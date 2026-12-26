#!/usr/bin/env python3
"""Interactive Mouse + Keyboard 2-Deck 6-Stem DJ Mixer + 4 Live Beat Adders.

Engine: mixer/tommyfi_mixer (C++17, zero deps, s16le 44.1 kHz stereo -> paplay)
Beats : up to 4 live beats/tommyfi_beats processes piped via private FIFOs,
        all synced to the single Master BPM adjuster!
Mouse : SGR 1006 + X10 fallback, explicit cursor positioning, modal ghost-clear.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import select
import shutil
import signal
import subprocess
import sys
import termios
import threading
import time
import tty
import unicodedata
from typing import Any, Callable, Optional

try:
    import audio_viz
except Exception:
    audio_viz = None  # type: ignore[assignment]

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
MIXER_BIN = os.path.join(SCRIPT_DIR, "mixer", "tommyfi_mixer")
BEATS_BIN = os.path.join(SCRIPT_DIR, "beats", "tommyfi_beats")
DATA_DIR = os.path.join(SCRIPT_DIR, "tommyfi_data")
STEMS_ROOT = os.path.join(DATA_DIR, "stems")
BEATS_SAVE_DIR = os.path.join(DATA_DIR, "beats")
MIX_RENDER_DIR = os.path.join(DATA_DIR, "mixes")

NUM_DECKS = 2
NUM_STEMS = 6
NUM_BEATS = 4
STEM_NAMES = ("vocals", "drums", "bass", "guitar", "piano", "other")
STEM_LABELS = ("Vocals", "Drums", "Bass", "Guitar", "Piano", "Other")
STEM_RGB = (
    (255, 120, 180),  # Vocals
    (255, 200, 75),   # Drums
    (110, 175, 255),  # Bass
    (95, 240, 160),   # Guitar
    (195, 140, 255),  # Piano
    (80, 235, 255),   # Other
)
BEAT_KITS = (
    "trap_808",
    "acid_303",
    "psy_goa",
    "boom_bap",
    "dnb_roller",
    "house_4x4",
    "indian_fusion",
)
_SGR_RE = re.compile(rb"^\x1b\[<(\d+);(\d+);(\d+)([mM])")


def disp_width(text: str) -> int:
    w = 0
    for ch in text:
        if unicodedata.combining(ch):
            continue
        w += 2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1
    return w


def trunc_w(text: str, max_w: int) -> str:
    if max_w <= 0:
        return ""
    if disp_width(text) <= max_w:
        return text
    if max_w == 1:
        return "…"
    out = []
    w = 0
    for ch in text:
        cw = 0 if unicodedata.combining(ch) else (2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1)
        if w + cw > max_w - 1:
            break
        out.append(ch)
        w += cw
    return "".join(out) + "…"


def fmt_time(sec: float) -> str:
    t = max(0, int(sec))
    m, s = divmod(t, 60)
    return f"{m:02d}:{s:02d}"


def term_size() -> tuple[int, int]:
    try:
        sz = os.get_terminal_size(sys.stdout.fileno())
        return max(1, sz.lines), max(1, sz.columns)
    except OSError:
        sz = shutil.get_terminal_size((104, 30))
        return max(1, sz.lines), max(1, sz.columns)


def fg_rgb(r: int, g: int, b: int, bold: bool = False) -> str:
    return f"\x1b[{'1;' if bold else ''}38;2;{r};{g};{b}m"


def bg_rgb(r: int, g: int, b: int) -> str:
    return f"\x1b[48;2;{r};{g};{b}m"


def list_stemmed_songs() -> list[tuple[str, str]]:
    """Return list of (display_title, stems_dir) for all cached 6-stem tracks."""
    out: list[tuple[str, str]] = []
    if not os.path.isdir(STEMS_ROOT):
        return out
    for name in sorted(os.listdir(STEMS_ROOT)):
        d = os.path.join(STEMS_ROOT, name)
        if not os.path.isdir(d):
            continue
        if not all(os.path.isfile(os.path.join(d, f"{s}.wav")) for s in STEM_NAMES):
            continue
        title = name
        meta_p = os.path.join(d, "meta.json")
        if os.path.isfile(meta_p):
            try:
                with open(meta_p, "r", encoding="utf-8") as f:
                    meta = json.load(f)
                title = str(meta.get("title") or name)
            except Exception:
                pass
        out.append((title, d))
    return out


def list_beat_choices() -> list[tuple[str, str, str]]:
    """Return list of (kind, label, payload) for saved JSON beats + starter kits."""
    out: list[tuple[str, str, str]] = []
    if os.path.isdir(BEATS_SAVE_DIR):
        for fn in sorted(os.listdir(BEATS_SAVE_DIR)):
            if fn.endswith(".json"):
                out.append(("json", f"{fn[:-5]}  [SAVED]", os.path.join(BEATS_SAVE_DIR, fn)))
    for kit in BEAT_KITS:
        out.append(("kit", f"{kit}  [KIT]", kit))
    return out


class MixerUI:
    def __init__(self, args: argparse.Namespace) -> None:
        self.args = args
        self.rows, self.cols = term_size()
        self.no_color = bool(os.environ.get("NO_COLOR"))
        self.running = True
        self.resized = False
        self.dirty = True
        self._stdin_buf = b""
        self._dragging_xf = False

        self.status_msg = "Click LOAD to pick stemmed songs · Drag Crossfader · +LOAD up to 4 live beats!"
        self.status_err = False
        self.status_until = time.monotonic() + 6.0

        # Modals: None | ("deck", 0|1) | ("beat", 0..3)
        self.modal: Optional[tuple[str, int]] = None
        self._last_modal: Optional[tuple[str, int]] = None
        self._modal_items: list[tuple[str, str, str]] = []
        self._modal_sel = 0
        self._modal_scroll = 0
        self._modal_rect: Optional[tuple[int, int, int, int]] = None

        self._hitboxes: list[tuple[int, int, int, Callable[[str, int, int], None]]] = []

        # Subprocess handles
        self._lock = threading.Lock()
        self._mx_proc: Optional[subprocess.Popen] = None
        self._pa_proc: Optional[subprocess.Popen] = None
        self._beat_procs: list[Optional[subprocess.Popen]] = [None] * NUM_BEATS
        self._beat_fifos: list[str] = [""] * NUM_BEATS
        self._fifo_seq = 0

        self.state: dict[str, Any] = {
            "xf": 0.0,
            "mvol": 0.90,
            "bpm": 128.0,
            "vu": [0.0, 0.0],
            "rec": False,
            "rec_sec": 0.0,
            "beat_solo": -1,
            "decks": [
                {
                    "loaded": False, "playing": False, "title": "", "pos": 0.0, "dur": 0.0,
                    "vol": 0.90, "speed": 1.00, "eq": [1.0, 1.0, 1.0], "flt": 0.0,
                    "solo": -1, "vu": 0.0, "muted": [False] * 6, "gains": [1.0] * 6,
                }
                for _ in range(NUM_DECKS)
            ],
            "beats": [
                {"active": False, "muted": False, "vol": 0.85, "vu": 0.0, "label": ""}
                for _ in range(NUM_BEATS)
            ],
        }

        self.show_viz = not args.no_viz and audio_viz is not None
        self.viz = None
        if self.show_viz and audio_viz is not None:
            try:
                self.viz = audio_viz.AudioVisualizer()
                self.viz.set_palette([(0, 230, 255), (255, 110, 210), (255, 200, 75)])
            except Exception:
                self.viz = None
                self.show_viz = False

    def _c(self, seq: str) -> str:
        return "" if self.no_color else seq

    def _write(self, data: bytes) -> None:
        try:
            sys.stdout.buffer.write(data)
            sys.stdout.buffer.flush()
        except OSError:
            pass

    def _set_status(self, msg: str, err: bool = False, dur: float = 3.5) -> None:
        self.status_msg = msg
        self.status_err = err
        self.status_until = time.monotonic() + dur
        self.dirty = True

    def _send(self, cmd: str) -> None:
        proc = self._mx_proc
        if proc is None or proc.stdin is None or proc.poll() is not None:
            return
        try:
            proc.stdin.write((cmd + "\n").encode("utf-8"))
            proc.stdin.flush()
        except OSError:
            pass

    def _send_beat(self, slot: int, cmd: str) -> None:
        proc = self._beat_procs[slot]
        if proc is None or proc.stdin is None or proc.poll() is not None:
            return
        try:
            proc.stdin.write((cmd + "\n").encode("utf-8"))
            proc.stdin.flush()
        except OSError:
            pass

    def _set_master_bpm(self, new_bpm: float) -> None:
        bpm = max(50.0, min(200.0, round(new_bpm, 1)))
        with self._lock:
            self.state["bpm"] = bpm
        self._send(f"BPM {bpm:.1f}")
        for s in range(NUM_BEATS):
            if self._beat_procs[s] is not None:
                self._send_beat(s, f"BPM {bpm:.1f}")
        self._set_status(f"Master BPM -> {bpm:.0f} (synced across all active beats)")

    # ---- Subprocess lifecycle ----
    def _start_engine(self) -> bool:
        if not os.path.isfile(MIXER_BIN):
            print(f"Mixer engine not built: {MIXER_BIN}\nRun: make -C mixer", file=sys.stderr)
            return False
        if not shutil.which("paplay"):
            print("paplay is required for live mixer playback.", file=sys.stderr)
            return False
        try:
            self._mx_proc = subprocess.Popen(
                [MIXER_BIN],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                bufsize=0,
            )
            assert self._mx_proc.stdout is not None
            self._pa_proc = subprocess.Popen(
                [
                    "paplay", "--raw", "--rate=44100", "--channels=2",
                    "--format=s16le", "--latency-msec=30", "--client-name=tommyfi-mixer",
                ],
                stdin=self._mx_proc.stdout,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            self._mx_proc.stdout.close()
        except OSError as exc:
            print(f"Failed to start mixer engine: {exc}", file=sys.stderr)
            return False

        threading.Thread(target=self._read_stderr_loop, daemon=True).start()
        if self.viz is not None:
            try:
                self.viz.start()
            except Exception:
                self.viz = None

        # Preload first two stemmed songs nicely if available!
        songs = list_stemmed_songs()
        if len(songs) >= 1:
            self._send(f"LOAD 0 {songs[0][1]} {songs[0][0]}")
        if len(songs) >= 2:
            self._send(f"LOAD 1 {songs[1][1]} {songs[1][0]}")
        return True

    def _stop_beat_slot(self, slot: int, notify_mx: bool = True) -> None:
        if notify_mx:
            self._send(f"BEAT_CLOSE {slot}")
        proc = self._beat_procs[slot]
        if proc is not None:
            try:
                if proc.stdin is not None:
                    proc.stdin.write(b"QUIT\n")
                    proc.stdin.flush()
                    proc.stdin.close()
            except OSError:
                pass
            try:
                proc.terminate()
                proc.wait(timeout=0.4)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass
            self._beat_procs[slot] = None
        fp = self._beat_fifos[slot]
        if fp:
            try:
                os.remove(fp)
            except OSError:
                pass
            self._beat_fifos[slot] = ""

    def _load_beat_slot(self, slot: int, kind: str, label: str, payload: str) -> None:
        if not os.path.isfile(BEATS_BIN):
            self._set_status("Beat engine missing (run: make -C beats)", err=True)
            return
        self._stop_beat_slot(slot, notify_mx=True)
        self._fifo_seq += 1
        fifo_path = f"/tmp/tommyfi_mxbeat_{os.getpid()}_{slot}_{self._fifo_seq}.fifo"
        try:
            os.mkfifo(fifo_path, 0o600)
        except OSError as exc:
            self._set_status(f"FIFO error: {exc}", err=True)
            return

        clean_lbl = label.split("  [", 1)[0]
        self._send(f"BEAT_OPEN {slot} {fifo_path} {clean_lbl}")
        time.sleep(0.05)

        json_data = None
        if kind == "json":
            try:
                with open(payload, "r", encoding="utf-8") as f:
                    json_data = json.load(f)
            except Exception as exc:
                self._set_status(f"Bad beat JSON: {exc}", err=True)
                try:
                    os.remove(fifo_path)
                except OSError:
                    pass
                return

        init_kit = payload if kind == "kit" else "empty"
        try:
            fw = open(fifo_path, "wb", buffering=0)
            proc = subprocess.Popen(
                [BEATS_BIN, "--kit", init_kit, "--autoplay"],
                stdin=subprocess.PIPE,
                stdout=fw,
                stderr=subprocess.DEVNULL,
                bufsize=0,
            )
            fw.close()
        except OSError as exc:
            self._set_status(f"Failed to start beat: {exc}", err=True)
            try:
                os.remove(fifo_path)
            except OSError:
                pass
            return

        self._beat_procs[slot] = proc
        self._beat_fifos[slot] = fifo_path

        if json_data is not None:
            for k, cmd in (
                ("swing", "SWING"), ("mvol", "MVOL"), ("mdrv", "MDRV"),
                ("rev", "REV"), ("dly", "DLY"), ("dly_div", "DLY_DIV"),
            ):
                if k in json_data:
                    self._send_beat(slot, f"{cmd} {json_data[k]}")
            for ti, tr in enumerate(json_data.get("tracks", [])[:8]):
                if "snd" in tr:
                    self._send_beat(slot, f"SOUND {ti} {tr['snd']}")
                for pk in ("vol", "pan", "pitch", "decay", "drive", "tone", "rev", "dly"):
                    if pk in tr:
                        self._send_beat(slot, f"TR {ti} {pk} {tr[pk]}")
                for si, st_item in enumerate(tr.get("steps", [])[:16]):
                    if isinstance(st_item, list) and len(st_item) >= 3:
                        self._send_beat(slot, f"STEP {ti} {si} {int(st_item[0])} {int(st_item[1])} {int(st_item[2])}")

        # Always lock beat to Master BPM!
        self._send_beat(slot, f"BPM {self.state['bpm']:.1f}")
        self._set_status(f"Beat {slot + 1} loaded: {clean_lbl} @ {int(self.state['bpm'])} BPM")

    def _stop_engine(self) -> None:
        for s in range(NUM_BEATS):
            self._stop_beat_slot(s, notify_mx=False)
        self._send("QUIT")
        for p in (self._mx_proc, self._pa_proc):
            if p is None:
                continue
            try:
                if p.poll() is None:
                    p.terminate()
                    p.wait(timeout=0.6)
            except Exception:
                try:
                    p.kill()
                except Exception:
                    pass
        self._mx_proc = None
        self._pa_proc = None
        if self.viz is not None:
            try:
                self.viz.stop()
            except Exception:
                pass

    def _read_stderr_loop(self) -> None:
        proc = self._mx_proc
        if proc is None or proc.stderr is None:
            return
        for raw in iter(proc.stderr.readline, b""):
            try:
                msg = json.loads(raw.decode("utf-8", errors="replace").strip())
            except Exception:
                continue
            with self._lock:
                for k in ("xf", "mvol", "bpm", "vu", "rec", "rec_sec", "beat_solo", "decks", "beats"):
                    if k in msg:
                        self.state[k] = msg[k]
                if msg.get("err"):
                    self._set_status(str(msg["err"]), err=True)
                elif msg.get("msg"):
                    self._set_status(str(msg["msg"]), err=False)
                self.dirty = True

    # ---- Input parsing (SGR 1006 + X10 mouse + keyboard) ----
    def _parse_events(self, data: bytes) -> list[tuple[str, Any]]:
        buf = self._stdin_buf + data
        events: list[tuple[str, Any]] = []
        i = 0
        n = len(buf)
        while i < n:
            b = buf[i]
            if b == 0x1B:
                if i + 1 >= n:
                    break
                if buf[i + 1] == ord("["):
                    if i + 2 < n and buf[i + 2] == ord("<"):
                        m = _SGR_RE.match(buf[i:])
                        if m:
                            btn, col, row = int(m.group(1)), int(m.group(2)), int(m.group(3))
                            kind = "press" if m.group(4) == b"M" else "release"
                            events.append(("mouse", (btn, col, row, kind)))
                            i += m.end()
                            continue
                        if n - i < 24 and b"M" not in buf[i:] and b"m" not in buf[i:]:
                            break
                    if i + 2 < n and buf[i + 2] == ord("M"):
                        if n - i < 6:
                            break
                        cb, cx, cy = buf[i + 3] - 32, buf[i + 4] - 32, buf[i + 5] - 32
                        if cx > 0 and cy > 0:
                            if (cb & 3) == 3 and not (cb & 64):
                                events.append(("mouse", (0, cx, cy, "release")))
                            else:
                                events.append(("mouse", (cb, cx, cy, "press")))
                        i += 6
                        continue
                    if i + 2 >= n:
                        break
                    code = buf[i + 2]
                    if code == ord("A"): events.append(("key", "UP")); i += 3; continue
                    if code == ord("B"): events.append(("key", "DOWN")); i += 3; continue
                    if code == ord("C"): events.append(("key", "RIGHT")); i += 3; continue
                    if code == ord("D"): events.append(("key", "LEFT")); i += 3; continue
                    j = i + 2
                    while j < n and not (0x40 <= buf[j] <= 0x7E):
                        j += 1
                    if j >= n:
                        break
                    i = j + 1
                    continue
                events.append(("key", "ESC"))
                i += 1
                continue
            if b in (13, 10):
                events.append(("key", "ENTER"))
            elif b == 3:
                events.append(("key", "CTRL_C"))
            elif b >= 32:
                try:
                    events.append(("key", buf[i:i + 1].decode("utf-8")))
                except UnicodeDecodeError:
                    pass
            i += 1
        self._stdin_buf = buf[i:]
        return events

    def _flush_esc(self) -> list[tuple[str, Any]]:
        if self._stdin_buf == b"\x1b":
            self._stdin_buf = b""
            return [("key", "ESC")]
        return []

    def _handle_mouse(self, btn: int, col: int, row: int, kind: str) -> None:
        if kind == "release":
            self._dragging_xf = False
            return
        is_motion = bool(btn & 32)
        base_btn = btn & 3
        if btn & 64:
            ev = "wheel_up" if (btn & 1) == 0 else "wheel_down"
        elif is_motion:
            if not self._dragging_xf:
                return
            ev = "drag"
        elif base_btn == 0:
            ev = "left"
        elif base_btn == 2:
            ev = "right"
        else:
            return

        for ry, x1, x2, cb in reversed(self._hitboxes):
            if row == ry and x1 <= col <= x2:
                cb(ev, col, row)
                return

        if self.modal is not None and self._modal_rect is not None and ev in ("left", "right"):
            y1, x1, y2, x2 = self._modal_rect
            if not (y1 <= row <= y2 and x1 <= col <= x2):
                self.modal = None
                self.dirty = True

    def _open_deck_picker(self, deck_idx: int) -> None:
        songs = list_stemmed_songs()
        self._modal_items = [("song", t, d) for t, d in songs]
        self._modal_sel = 0
        self._modal_scroll = 0
        self.modal = ("deck", deck_idx)
        self.dirty = True

    def _open_beat_picker(self, slot_idx: int) -> None:
        self._modal_items = list_beat_choices()
        self._modal_sel = 0
        self._modal_scroll = 0
        self.modal = ("beat", slot_idx)
        self.dirty = True

    def _toggle_rec(self) -> None:
        if self.state.get("rec"):
            self._send("REC_STOP")
        else:
            os.makedirs(MIX_RENDER_DIR, exist_ok=True)
            ts = time.strftime("%Y%m%d_%H%M%S")
            self._send(f"REC_START {os.path.join(MIX_RENDER_DIR, f'mix_{ts}.wav')}")

    def _handle_key(self, key: str) -> None:
        if key == "CTRL_C":
            self.running = False
            return

        if self.modal is not None:
            mkind, midx = self.modal
            items = self._modal_items
            if key in ("ESC", "q", "Q"):
                self.modal = None; self.dirty = True; return
            if key == "UP" and items:
                self._modal_sel = (self._modal_sel - 1) % len(items); self.dirty = True; return
            if key == "DOWN" and items:
                self._modal_sel = (self._modal_sel + 1) % len(items); self.dirty = True; return
            if key == "ENTER" and items:
                ik, lbl, pay = items[self._modal_sel]
                self.modal = None
                if mkind == "deck":
                    self._send(f"LOAD {midx} {pay} {lbl}")
                else:
                    self._load_beat_slot(midx, ik, lbl, pay)
                self.dirty = True
            return

        if key in ("q", "Q"):
            self.running = False
        elif key == "a":
            self._send("TOGGLE 0")
        elif key == "b":
            self._send("TOGGLE 1")
        elif key == "A":
            self._open_deck_picker(0)
        elif key == "B":
            self._open_deck_picker(1)
        elif key == "LEFT":
            self._send(f"XF {max(-1.0, self.state['xf'] - 0.1):.2f}")
        elif key == "RIGHT":
            self._send(f"XF {min(1.0, self.state['xf'] + 0.1):.2f}")
        elif key == "c":
            self._send("XF 0.0")
        elif key in ("-", "_"):
            self._set_master_bpm(self.state["bpm"] - 2)
        elif key in ("+", "="):
            self._set_master_bpm(self.state["bpm"] + 2)
        elif key == "v":
            self._send("VOC_ONLY 0")
        elif key == "V":
            self._send("VOC_ONLY 1")
        elif key == "i":
            self._send("INST_ONLY 0")
        elif key == "I":
            self._send("INST_ONLY 1")
        elif key in "1234":
            sl = int(key) - 1
            bs = self.state["beats"][sl]
            if bs["active"]:
                self._send(f"BEAT_MUTE {sl} {0 if bs['muted'] else 1}")
            else:
                self._open_beat_picker(sl)
        elif key == "z":
            self._send("SEEKREL 0 -5")
        elif key == "x":
            self._send("SEEKREL 0 5")
        elif key == "Z":
            self._send("SEEKREL 0 -15")
        elif key == "X":
            self._send("SEEKREL 0 15")
        elif key == ",":
            self._send("SEEKREL 1 -5")
        elif key == ".":
            self._send("SEEKREL 1 5")
        elif key == "<":
            self._send("SEEKREL 1 -15")
        elif key == ">":
            self._send("SEEKREL 1 15")
        elif key == "w":
            self._toggle_rec()
        elif key == "f":
            self.show_viz = not self.show_viz and self.viz is not None
            self.dirty = True

    # ---- Rendering ----
    def _add_btn(self, row: int, col: int, label: str, style: str, cb: Callable[[str, int, int], None]) -> tuple[str, int]:
        rst = self._c("\x1b[0m")
        w = disp_width(label)
        self._hitboxes.append((row, col, col + w - 1, cb))
        return f"\x1b[{row};{col}H{style}{label}{rst}", col + w

    def _bar(self, frac: float, width: int, col: str) -> str:
        rst = self._c("\x1b[0m")
        off = self._c("\x1b[38;2;55;62;72m")
        frac = max(0.0, min(1.0, frac))
        f = int(round(frac * width))
        return f"{col}{'━' * f}{off}{'─' * (width - f)}{rst}"

    def _render_deck(self, buf: list[str], d: int, x0: int, w: int, top_r: int, dk: dict[str, Any]) -> None:
        rst = self._c("\x1b[0m")
        dim = self._c("\x1b[38;2;125;138;154m")
        acc = self._c(fg_rgb(0, 225, 255, True) if d == 0 else fg_rgb(255, 130, 225, True))
        dk_name = "DECK A" if d == 0 else "DECK B"
        loaded = bool(dk["loaded"])
        playing = bool(dk["playing"])

        # Clear deck panel area
        for rr in range(top_r, top_r + 11):
            buf.append(f"\x1b[{rr};{x0}H{' ' * w}")

        # Header row: Deck badge + song title + [LOAD]
        x = x0
        b_lbl = f" {dk_name} "
        btn, x = self._add_btn(
            top_r, x, b_lbl,
            self._c((bg_rgb(0, 120, 150) if d == 0 else bg_rgb(135, 45, 120)) + fg_rgb(245, 250, 255, True)),
            lambda ev, c, ro, di=d: self._send(f"TOGGLE {di}") if ev == "left" else None,
        )
        buf.append(btn)
        title_max = max(6, w - (x - x0) - 9)
        title_s = trunc_w(dk["title"] if loaded else "(empty — load song)", title_max)
        buf.append(f"\x1b[{top_r};{x + 1}H{acc}{title_s}{rst}")
        ld_btn, _ = self._add_btn(
            top_r, x0 + w - 6, " LOAD ",
            self._c(bg_rgb(44, 54, 70) + fg_rgb(220, 232, 245, True)),
            lambda ev, c, ro, di=d: self._open_deck_picker(di) if ev == "left" else None,
        )
        buf.append(ld_btn)

        # Row 2: [|<] [<<] [PLAY/PAUSE] [>>] + clickable seek bar + time
        r = top_r + 1
        px = x0
        nav_st = self._c(bg_rgb(38, 46, 58) + fg_rgb(200, 215, 232, True))
        btn, px = self._add_btn(r, px, "|<", nav_st, lambda ev, c, ro, di=d: self._send(f"SEEK {di} 0") if ev == "left" else None)
        buf.append(btn)
        px += 1
        btn, px = self._add_btn(
            r, px, "<<", nav_st,
            lambda ev, c, ro, di=d: self._send(f"SEEKREL {di} {-15 if ev == 'right' else -5}") if ev in ("left", "right") else None,
        )
        buf.append(btn)
        px += 1
        pl_lbl = "||" if playing else " >"
        pl_st = self._c(bg_rgb(30, 118, 72) + fg_rgb(235, 255, 240, True)) if playing else self._c(bg_rgb(42, 50, 64) + fg_rgb(215, 225, 238))
        btn, px = self._add_btn(r, px, f" {pl_lbl} ", pl_st, lambda ev, c, ro, di=d: self._send(f"TOGGLE {di}") if ev == "left" else None)
        buf.append(btn)
        px += 1
        btn, px = self._add_btn(
            r, px, ">>", nav_st,
            lambda ev, c, ro, di=d: self._send(f"SEEKREL {di} {15 if ev == 'right' else 5}") if ev in ("left", "right") else None,
        )
        buf.append(btn)
        pos, dur = float(dk["pos"]), float(dk["dur"])
        t_lbl = f"{fmt_time(pos)}/{fmt_time(dur)}"
        bar_w = max(6, w - (px - x0) - len(t_lbl) - 3)
        frac = (pos / dur) if dur > 0 else 0.0
        bar_x = px + 1
        def _seek(ev: str, c: int, ro: int, di: int = d, bx: int = bar_x, bw: int = bar_w, dsec: float = dur) -> None:
            if dsec > 0 and ev == "left":
                self._send(f"SEEK {di} {max(0.0, min(dsec, ((c - bx) / max(1, bw - 1)) * dsec)):.2f}")
            elif ev == "wheel_up":
                self._send(f"SEEKREL {di} 5")
            elif ev == "wheel_down":
                self._send(f"SEEKREL {di} -5")
        s_bar, _ = self._add_btn(r, bar_x, self._bar(frac, bar_w, acc), "", _seek)
        # Replace hitbox with exact bar_w (ANSI escapes in _bar confuse disp_width!)
        self._hitboxes[-1] = (r, bar_x, bar_x + bar_w - 1, _seek)
        buf.append(s_bar)
        buf.append(f"\x1b[{r};{bar_x + bar_w + 1}H{dim}{t_lbl}{rst}")

        # Row 3: SPEED knob, VOL, FLT, VU
        r = top_r + 2
        cx = x0
        spd = float(dk["speed"])
        btn, cx = self._add_btn(
            r, cx, f"SPD:{spd:.2f}x",
            self._c(fg_rgb(255, 215, 100, True)),
            lambda ev, c, ro, di=d, cur=spd: self._send(f"SPEED {di} 1.0") if ev == "right" else self._send(f"SPEED {di} {max(0.5, min(1.5, cur + (0.05 if ev in ('left','wheel_up') else -0.05))):.2f}"),
        )
        buf.append(btn)
        cx += 2
        vol = float(dk["vol"])
        btn, cx = self._add_btn(
            r, cx, f"VOL:{int(round(vol*100)):3d}%",
            self._c(fg_rgb(215, 225, 238)),
            lambda ev, c, ro, di=d, cur=vol: self._send(f"VOL {di} {max(0.0, min(1.5, cur + (0.05 if ev in ('left','wheel_up') else -0.05))):.2f}"),
        )
        buf.append(btn)
        cx += 2
        flt = float(dk["flt"])
        flt_s = "FLT:0" if abs(flt) < 0.03 else (f"LPF:{int(-flt*100)}" if flt < 0 else f"HPF:{int(flt*100)}")
        btn, cx = self._add_btn(
            r, cx, flt_s,
            self._c(fg_rgb(255, 125, 180, True)) if abs(flt) >= 0.03 else dim,
            lambda ev, c, ro, di=d, cur=flt: self._send(f"FLT {di} 0.0") if ev == "right" else self._send(f"FLT {di} {max(-1.0, min(1.0, cur + (0.1 if ev in ('left','wheel_up') else -0.1))):.2f}"),
        )
        buf.append(btn)
        if cx + 7 < x0 + w:
            vu_col = self._c(fg_rgb(80, 240, 155, True)) if dk["vu"] < 0.78 else self._c(fg_rgb(255, 100, 110, True))
            buf.append(f"\x1b[{r};{cx + 2}H{self._bar(float(dk['vu']), min(8, x0 + w - cx - 3), vu_col)}")

        # Row 4: 3-band EQ Kill + Quick Isolate ([VOC] Acapella / [INST] Instrumental)
        r = top_r + 3
        cx = x0
        eq_vals = dk["eq"]
        for bi, blbl in enumerate(("LOW", "MID", "HI")):
            on = float(eq_vals[bi]) > 0.05
            st_e = self._c(bg_rgb(38, 52, 68) + fg_rgb(220, 232, 245)) if on else self._c(bg_rgb(135, 38, 48) + fg_rgb(255, 225, 225, True))
            btn, cx = self._add_btn(
                r, cx, f" {blbl} ", st_e,
                lambda ev, c, ro, di=d, b=bi, cur=float(eq_vals[bi]): self._send(f"EQ {di} {b} {0.0 if cur > 0.05 else 1.0}") if ev == "left" else self._send(f"EQ {di} {b} {max(0.0, min(1.5, cur + (0.1 if ev == 'wheel_up' else -0.1))):.2f}"),
            )
            buf.append(btn)
            cx += 1
        cx += 1
        voc_solo = (int(dk["solo"]) == 0)
        voc_st = self._c(bg_rgb(175, 65, 130) + fg_rgb(255, 240, 250, True)) if voc_solo else self._c(bg_rgb(44, 34, 58) + fg_rgb(220, 185, 245))
        btn, cx = self._add_btn(r, cx, " VOC ", voc_st, lambda ev, c, ro, di=d: self._send(f"VOC_ONLY {di}") if ev == "left" else None)
        buf.append(btn)
        cx += 1
        inst_on = bool(dk["muted"][0]) and int(dk["solo"]) < 0
        in_st = self._c(bg_rgb(35, 115, 125) + fg_rgb(235, 255, 255, True)) if inst_on else self._c(bg_rgb(34, 48, 58) + fg_rgb(175, 215, 225))
        btn, cx = self._add_btn(r, cx, " INST ", in_st, lambda ev, c, ro, di=d: self._send(f"INST_ONLY {di}") if ev == "left" else None)
        buf.append(btn)
        cx += 1
        any_off = (int(dk["solo"]) >= 0) or any(bool(m) for m in dk["muted"])
        all_st = self._c(bg_rgb(56, 74, 52) + fg_rgb(210, 250, 200, True)) if any_off else self._c(bg_rgb(34, 40, 50) + fg_rgb(125, 138, 154))
        btn, cx = self._add_btn(r, cx, " ALL ", all_st, lambda ev, c, ro, di=d: self._send(f"ALL_STEMS {di}") if ev == "left" else None)
        buf.append(btn)

        # Row 4b: tiny hint label
        buf.append(f"\x1b[{top_r + 4};{x0}H{dim}Click instrument name or [S] to isolate · [M] mute{rst}")

        # Rows 5..10: 6 Stems Isolate Mixer (click name OR [S] to isolate!)
        solo = int(dk["solo"])
        for si in range(NUM_STEMS):
            sr = top_r + 5 + si
            rgb = STEM_RGB[si]
            muted = bool(dk["muted"][si])
            gain = float(dk["gains"][si])
            is_solo = (solo == si)
            audible = is_solo or (solo < 0 and not muted)
            sc = self._c(fg_rgb(*rgb, bold=is_solo)) if audible else dim
            row_hi = self._c(bg_rgb(42, 54, 70)) if is_solo else ""

            if is_solo:
                buf.append(f"\x1b[{sr};{x0}H{row_hi}{' ' * w}{rst}")

            # Clickable instrument name -> instant ISOLATE / SOLO!
            name_lbl = f"{'>' if is_solo else ' '}{STEM_LABELS[si]:<6}"
            name_st = (row_hi + self._c(fg_rgb(*rgb, bold=True))) if is_solo else sc
            n_btn, mx = self._add_btn(
                sr, x0, name_lbl, name_st,
                lambda ev, c, ro, di=d, s=si: self._send(f"STEM_SOLO {di} {s}") if ev == "left" else (self._send(f"STEM_MUTE {di} {s} {0 if dk['muted'][s] else 1}") if ev == "right" else None),
            )
            buf.append(n_btn)
            mx += 1

            # Wider clickable [M] and [S] buttons (3 chars wide each!)
            m_st = self._c(bg_rgb(155, 42, 52) + fg_rgb(255, 235, 235, True)) if (muted and not is_solo) else self._c(bg_rgb(34, 40, 50) + fg_rgb(145, 155, 170))
            btn, mx = self._add_btn(sr, mx, " M ", m_st, lambda ev, c, ro, di=d, s=si, cur=muted: self._send(f"STEM_MUTE {di} {s} {0 if cur else 1}") if ev == "left" else None)
            buf.append(btn)
            mx += 1
            s_st = self._c(bg_rgb(205, 150, 22) + fg_rgb(12, 12, 10, True)) if is_solo else self._c(bg_rgb(34, 40, 50) + fg_rgb(160, 172, 188))
            btn, mx = self._add_btn(sr, mx, " S ", s_st, lambda ev, c, ro, di=d, s=si: self._send(f"STEM_SOLO {di} {s}") if ev == "left" else None)
            buf.append(btn)

            gx = mx + 1
            pct_s = f"{int(round(gain * 100)):3d}%"
            gbw = max(5, x0 + w - gx - len(pct_s) - 2)
            def _sg(ev: str, c: int, ro: int, di: int = d, s: int = si, x_s: int = gx, bw: int = gbw, cg: float = gain) -> None:
                if ev == "left":
                    val = max(0.0, min(2.0, ((c - x_s) / max(1, bw - 1)) * 1.5))
                    self._send(f"STEM_GAIN {di} {s} {val:.2f}")
                elif ev == "right":
                    self._send(f"STEM_GAIN {di} {s} 1.0")
                elif ev == "wheel_up":
                    self._send(f"STEM_GAIN {di} {s} {min(2.0, cg + 0.1):.2f}")
                elif ev == "wheel_down":
                    self._send(f"STEM_GAIN {di} {s} {max(0.0, cg - 0.1):.2f}")
            buf.append(f"\x1b[{sr};{gx}H{row_hi}{self._bar(gain / 1.5, gbw, sc)}")
            self._hitboxes.append((sr, gx, gx + gbw - 1, _sg))
            buf.append(f"\x1b[{sr};{gx + gbw + 1}H{row_hi}{dim}{pct_s}{rst}")

    def _render(self) -> None:
        rows, cols = self.rows, self.cols
        self._hitboxes = []
        self._modal_rect = None
        rst = self._c("\x1b[0m")
        dim = self._c("\x1b[38;2;125;138;154m")
        bdr = self._c("\x1b[38;2;52;60;74m")
        hdr_bg = self._c(bg_rgb(16, 20, 28))
        acc_a = self._c(fg_rgb(0, 230, 255, True))
        ok_col = self._c(fg_rgb(80, 240, 155, True))
        err_col = self._c(fg_rgb(255, 95, 110, True))

        with self._lock:
            st = json.loads(json.dumps(self.state))

        buf: list[str] = ["\x1b[H"]
        if self._last_modal != self.modal:
            if self._last_modal is not None:
                buf.append("\x1b[2J")
            self._last_modal = self.modal

        # Row 1: Top Master Bar (Master BPM adjuster + REC + MVOL + VU)
        buf.append(f"\x1b[1;1H{hdr_bg}\x1b[2K")
        x = 2
        t_lbl = "TOMMYFI MIXER"
        buf.append(f"\x1b[1;{x}H{hdr_bg}{acc_a}{t_lbl}{rst}")
        x += len(t_lbl) + 2

        rec_on = bool(st["rec"])
        r_lbl = f" REC {st['rec_sec']:.0f}s " if rec_on else " REC WAV "
        r_st = self._c((bg_rgb(165, 42, 42) + fg_rgb(255, 235, 235, True)) if rec_on else (bg_rgb(38, 46, 58) + fg_rgb(190, 200, 214)))
        btn, x = self._add_btn(1, x, r_lbl, r_st, lambda ev, c, ro: self._toggle_rec() if ev == "left" else None)
        buf.append(btn)
        x += 2

        bpm = float(st["bpm"])
        btn, x = self._add_btn(
            1, x, f" BPM:{bpm:3.0f} ",
            self._c(bg_rgb(56, 46, 22) + fg_rgb(255, 215, 95, True)),
            lambda ev, c, ro, cur=bpm: self._set_master_bpm(cur + (2 if ev in ("left", "wheel_up") else -2)),
        )
        buf.append(btn)
        x += 2

        mvol = float(st["mvol"])
        btn, x = self._add_btn(
            1, x, f"MVOL:{int(round(mvol*100)):3d}%",
            hdr_bg + self._c(fg_rgb(220, 230, 242)),
            lambda ev, c, ro, cur=mvol: self._send(f"MVOL {max(0.0, min(1.5, cur + (0.05 if ev in ('left','wheel_up') else -0.05))):.2f}"),
        )
        buf.append(btn)
        x += 2
        if x + 10 < cols:
            pk = max(float(st["vu"][0]), float(st["vu"][1]))
            vc = ok_col if pk < 0.78 else err_col
            buf.append(f"\x1b[1;{x}H{hdr_bg}{dim}VU {self._bar(pk, min(14, cols - x - 4), vc)}")

        buf.append(f"\x1b[2;1H\x1b[2K{bdr}{'─' * cols}{rst}")

        # Rows 3..13: Two Decks Side-by-Side
        deck_w = max(32, (cols - 5) // 2)
        left_x = 2
        div_x = left_x + deck_w + 1
        right_x = div_x + 2
        for rr in range(3, 14):
            buf.append(f"\x1b[{rr};1H\x1b[2K")
            buf.append(f"\x1b[{rr};{div_x}H{bdr}│{rst}")
        self._render_deck(buf, 0, left_x, deck_w, 3, st["decks"][0])
        self._render_deck(buf, 1, right_x, max(28, cols - right_x - 1), 3, st["decks"][1])

        # Row 14: Divider
        buf.append(f"\x1b[14;1H\x1b[2K{bdr}{'─' * cols}{rst}")

        # Row 15: THE CROSSFADER (click / drag / scroll / right-click center!)
        xf = float(st["xf"])
        buf.append(f"\x1b[15;1H\x1b[2K")
        xf_w = min(56, max(20, cols - 28))
        xf_x = max(12, (cols - xf_w) // 2)
        buf.append(f"\x1b[15;{xf_x - 8}H{acc_a}DECK A{rst}")
        buf.append(f"\x1b[15;{xf_x + xf_w + 2}H{self._c(fg_rgb(255, 130, 225, True))}DECK B{rst}")
        knob = int(round((xf + 1.0) * 0.5 * (xf_w - 1)))
        track = []
        for i in range(xf_w):
            if i == knob:
                track.append(self._c(bg_rgb(235, 242, 250) + fg_rgb(10, 14, 20, True)) + "█" + rst)
            elif i == xf_w // 2:
                track.append(self._c(fg_rgb(125, 138, 154)) + "┼" + rst)
            else:
                track.append(self._c(fg_rgb(72, 82, 98)) + "═" + rst)
        buf.append(f"\x1b[15;{xf_x}H{''.join(track)}")
        def _xf_cb(ev: str, c: int, ro: int, xs: int = xf_x, bw: int = xf_w, cur: float = xf) -> None:
            if ev == "right":
                self._send("XF 0.0")
            elif ev in ("left", "drag"):
                self._dragging_xf = True
                val = ((c - xs) / max(1, bw - 1)) * 2.0 - 1.0
                self._send(f"XF {max(-1.0, min(1.0, val)):.2f}")
            elif ev == "wheel_up":
                self._send(f"XF {min(1.0, cur + 0.08):.2f}")
            elif ev == "wheel_down":
                self._send(f"XF {max(-1.0, cur - 0.08):.2f}")
        self._hitboxes.append((15, xf_x - 2, xf_x + xf_w + 1, _xf_cb))

        # Row 16: Beat Adders Header
        buf.append(f"\x1b[16;1H\x1b[2K{bdr}{'─' * cols}{rst}")
        bh = f" LIVE BEAT ADDERS (4 simultaneous · synced to {int(bpm)} BPM) "
        buf.append(f"\x1b[16;3H{self._c(fg_rgb(255, 205, 90, True))}{bh}{rst}")

        # Rows 17..20: 4 Beat Slots!
        bsolo = int(st["beat_solo"])
        for bi in range(NUM_BEATS):
            br = 17 + bi
            bs = st["beats"][bi]
            act = bool(bs["active"])
            muted = bool(bs["muted"])
            is_s = (bsolo == bi)
            vol = float(bs["vol"])
            buf.append(f"\x1b[{br};1H\x1b[2K")
            bx = 2
            slot_lbl = f"B{bi + 1}"
            buf.append(f"\x1b[{br};{bx}H{self._c(fg_rgb(255, 205, 90, True) if act else dim)}{slot_lbl}{rst}")
            bx += 3
            ld_lbl = trunc_w(f" {bs['label']} ", 20) if act else " + LOAD BEAT "
            ld_st = self._c(bg_rgb(46, 40, 72) + fg_rgb(230, 195, 255, True)) if act else self._c(bg_rgb(36, 42, 54) + fg_rgb(165, 178, 196))
            btn, bx = self._add_btn(br, bx, ld_lbl, ld_st, lambda ev, c, ro, s=bi: self._open_beat_picker(s) if ev == "left" else None)
            buf.append(btn)
            bx += 2

            if act:
                m_st = self._c(bg_rgb(155, 42, 52) + fg_rgb(255, 235, 235, True)) if muted else self._c(bg_rgb(30, 118, 72) + fg_rgb(235, 255, 240, True))
                btn, bx = self._add_btn(br, bx, " MUTE " if muted else "  ON  ", m_st, lambda ev, c, ro, s=bi, cm=muted: self._send(f"BEAT_MUTE {s} {0 if cm else 1}") if ev == "left" else None)
                buf.append(btn)
                bx += 1
                so_st = self._c(bg_rgb(180, 132, 20) + fg_rgb(15, 15, 10, True)) if is_s else self._c(bg_rgb(38, 44, 56) + fg_rgb(175, 185, 200))
                btn, bx = self._add_btn(br, bx, " S ", so_st, lambda ev, c, ro, s=bi: self._send(f"BEAT_SOLO {s}") if ev == "left" else None)
                buf.append(btn)
                bx += 2
                vbw = min(14, max(6, cols - bx - 18))
                vcol = self._c(fg_rgb(255, 110, 210, True)) if not muted else dim
                buf.append(f"\x1b[{br};{bx}H{self._bar(vol / 1.5, vbw, vcol)}")
                def _bv(ev: str, c: int, ro: int, s: int = bi, xs: int = bx, bw: int = vbw, cv: float = vol) -> None:
                    if ev == "left":
                        self._send(f"BEAT_VOL {s} {max(0.0, min(1.5, ((c - xs) / max(1, bw - 1)) * 1.5)):.2f}")
                    elif ev == "wheel_up":
                        self._send(f"BEAT_VOL {s} {min(1.5, cv + 0.1):.2f}")
                    elif ev == "wheel_down":
                        self._send(f"BEAT_VOL {s} {max(0.0, cv - 0.1):.2f}")
                self._hitboxes.append((br, bx, bx + vbw - 1, _bv))
                bx += vbw + 1
                buf.append(f"\x1b[{br};{bx}H{dim}{int(round(vol*100)):3d}%{rst}")
                bx += 5
                x_btn, _ = self._add_btn(br, bx, " X ", self._c(bg_rgb(76, 36, 44) + fg_rgb(255, 185, 190)), lambda ev, c, ro, s=bi: self._stop_beat_slot(s) if ev == "left" else None)
                buf.append(x_btn)
                bx += 5
                if bx + 8 < cols:
                    buf.append(f"\x1b[{br};{bx}H{self._bar(float(bs['vu']), min(8, cols - bx - 1), ok_col)}")

        # Optional live FFT strip
        viz_start = 21
        viz_h = max(0, (rows - 2) - viz_start)
        used = 0
        if viz_h >= 2 and self.show_viz and self.viz is not None:
            try:
                vrows = min(3, viz_h)
                any_play = bool(st["decks"][0]["playing"]) or bool(st["decks"][1]["playing"]) or any(b["active"] and not b["muted"] for b in st["beats"])
                vlines = self.viz.render_lines(cols, vrows, paused=not any_play, no_color=self.no_color)
                for vi, vl in enumerate(vlines):
                    buf.append(f"\x1b[{viz_start + vi};1H\x1b[2K{vl}")
                used = len(vlines)
            except Exception:
                used = 0
        for y in range(viz_start + used, rows - 1):
            buf.append(f"\x1b[{y};1H\x1b[2K")

        # Footer
        if rows >= 3:
            buf.append(f"\x1b[{rows - 1};1H\x1b[2K{bdr}{'─' * cols}{rst}")
        if self.status_msg and time.monotonic() < self.status_until:
            sc = err_col if self.status_err else ok_col
            buf.append(f"\x1b[{rows};1H\x1b[2K {sc}{trunc_w(self.status_msg, cols - 2)}{rst}")
        else:
            hints = "[a/b] Play  [z/x] Seek A  [,/.] Seek B  [←/→] XF  [-/+] BPM  [v/V] Voc  [1-4] Beats  [w] Rec  [q] Quit"
            buf.append(f"\x1b[{rows};1H\x1b[2K {dim}{trunc_w(hints, cols - 2)}{rst}")

        if self.modal is not None:
            self._render_modal(buf, rows, cols)

        self._write("".join(buf).encode("utf-8"))

    def _render_modal(self, buf: list[str], rows: int, cols: int) -> None:
        assert self.modal is not None
        mkind, midx = self.modal
        rst = self._c("\x1b[0m")
        mbg = self._c(bg_rgb(20, 24, 34))
        bdr = self._c(fg_rgb(0, 215, 240))
        dim = self._c(fg_rgb(130, 142, 158))
        mw = min(60, max(34, cols - 6))
        mh = min(16, max(8, rows - 5))
        x0 = max(1, (cols - mw) // 2 + 1)
        y0 = max(1, (rows - mh) // 2 + 1)
        self._hitboxes = []
        self._modal_rect = (y0, x0, y0 + mh - 1, x0 + mw - 1)

        title = f" Load Stemmed Song -> Deck {'A' if midx == 0 else 'B'} " if mkind == "deck" else f" Load Beat -> Slot B{midx + 1} "
        buf.append(f"\x1b[{y0};{x0}H{mbg}{bdr}╭{'─' * (mw - 2)}╮{rst}")
        buf.append(f"\x1b[{y0};{x0 + 2}H{mbg}{self._c(fg_rgb(255, 220, 120, True))}{title}{rst}")
        x_btn, _ = self._add_btn(
            y0, x0 + mw - 5, " X ",
            self._c(bg_rgb(140, 40, 50) + fg_rgb(255, 235, 235, True)),
            lambda ev, c, ro: (setattr(self, "modal", None), setattr(self, "dirty", True)) if ev in ("left", "right") else None,
        )
        buf.append(x_btn)

        items = self._modal_items
        lh = mh - 3
        if self._modal_sel < self._modal_scroll:
            self._modal_scroll = self._modal_sel
        elif self._modal_sel >= self._modal_scroll + lh:
            self._modal_scroll = self._modal_sel - lh + 1
        max_sc = max(0, len(items) - lh)
        self._modal_scroll = max(0, min(self._modal_scroll, max_sc))

        for i in range(lh):
            ry = y0 + 1 + i
            buf.append(f"\x1b[{ry};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
            if not items and i == 0:
                buf.append(f"\x1b[{ry};{x0 + 2}H{mbg}{dim}(no stemmed songs found in tommyfi_data/stems/){rst}")
                continue
            idx = self._modal_scroll + i
            if idx < len(items):
                ik, lbl, pay = items[idx]
                sel = (idx == self._modal_sel)
                st_s = self._c(bg_rgb(44, 62, 86) + fg_rgb(235, 246, 255, True)) if sel else (mbg + self._c(fg_rgb(190, 204, 220)))
                def _pick(ev: str, c: int, ro: int, ik_=ik, lb_=lbl, py_=pay, ms=max_sc) -> None:
                    if ev == "wheel_up":
                        self._modal_scroll = max(0, self._modal_scroll - 2); self.dirty = True; return
                    if ev == "wheel_down":
                        self._modal_scroll = min(ms, self._modal_scroll + 2); self.dirty = True; return
                    if ev != "left":
                        return
                    self.modal = None
                    if mkind == "deck":
                        self._send(f"LOAD {midx} {py_} {lb_}")
                    else:
                        self._load_beat_slot(midx, ik_, lb_, py_)
                    self.dirty = True
                btn, _ = self._add_btn(ry, x0 + 2, trunc_w(f" {lbl}", mw - 4).ljust(mw - 4), st_s, _pick)
                buf.append(btn)

        fy = y0 + mh - 2
        buf.append(f"\x1b[{fy};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
        buf.append(f"\x1b[{fy};{x0 + 2}H{mbg}{dim}{trunc_w('Click/Enter: Load · Scroll: List · Esc/X: Close', mw - 4)}{rst}")
        buf.append(f"\x1b[{y0 + mh - 1};{x0}H{mbg}{bdr}╰{'─' * (mw - 2)}╯{rst}")

    # ---- Main loop ----
    def run(self) -> int:
        if not self._start_engine():
            return 1
        stdin_fd = sys.stdin.fileno()
        old_termios = termios.tcgetattr(stdin_fd)

        def on_winch(_s: int, _f: Any) -> None:
            self.resized = True

        prev_winch = signal.signal(signal.SIGWINCH, on_winch)
        try:
            tty.setcbreak(stdin_fd)
            self._write(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l\x1b[?1000h\x1b[?1002h\x1b[?1006h")
            last_render = 0.0
            while self.running:
                if self.resized:
                    self.resized = False
                    self.rows, self.cols = term_size()
                    self._write(b"\x1b[2J")
                    self.dirty = True

                now = time.monotonic()
                if self.dirty or (now - last_render) >= 0.045:
                    self._render()
                    self.dirty = False
                    last_render = now

                try:
                    wait_s = 0.015 if self._stdin_buf == b"\x1b" else 0.035
                    ready, _, _ = select.select([stdin_fd], [], [], wait_s)
                except InterruptedError:
                    continue
                if stdin_fd in ready:
                    try:
                        raw = os.read(stdin_fd, 256)
                    except OSError:
                        raw = b""
                    events = self._parse_events(raw)
                else:
                    events = self._flush_esc()
                for et, pay in events:
                    if et == "key":
                        self._handle_key(pay)
                    elif et == "mouse":
                        self._handle_mouse(*pay)
                    if not self.running:
                        break
        finally:
            signal.signal(signal.SIGWINCH, prev_winch)
            self._stop_engine()
            self._write(b"\x1b[?1006l\x1b[?1002l\x1b[?1000l\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
            termios.tcsetattr(stdin_fd, termios.TCSADRAIN, old_termios)
        return 0


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="tommyfi 2-Deck 6-Stem DJ Mixer + 4 Live Beat Adders")
    p.add_argument("--no-viz", action="store_true", help="Disable live FFT spectrum strip")
    return p.parse_args()


def main() -> int:
    return MixerUI(parse_args()).run()


if __name__ == "__main__":
    raise SystemExit(main())
