#!/usr/bin/env python3
"""Interactive Mouse + Keyboard Live Beat Maker TUI for tommyfi.

Engine: beats/tommyfi_beats (C++17 real-time 50-sound procedural groovebox)
Audio : stdout PCM (s16le 44.1 kHz stereo) piped straight into `paplay`
Mouse : SGR 1006 tracking (click/drag steps, right-click ratchet, scroll knobs/vel)
Spatial: Press [X] or click [3D] to bounce 6 stems & launch CUDA Spatial Stage!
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
BEATS_BIN = os.path.join(SCRIPT_DIR, "beats", "tommyfi_beats")
SPATIAL_BIN = os.path.join(SCRIPT_DIR, "spatial", "tommyfi_spatial")
SPATIAL_UI = os.path.join(SCRIPT_DIR, "spatial_ui.py")
DATA_DIR = os.path.join(SCRIPT_DIR, "tommyfi_data")
BEATS_SAVE_DIR = os.path.join(DATA_DIR, "beats")
BEATS_RENDER_DIR = os.path.join(BEATS_SAVE_DIR, "renders")
BEATS_STEMS_DIR = os.path.join(DATA_DIR, "stems")

NUM_TRACKS = 8
NUM_STEPS = 16
NUM_PATS = 4
KITS = (
    "trap_808",
    "acid_303",
    "psy_goa",
    "boom_bap",
    "dnb_roller",
    "house_4x4",
    "indian_fusion",
    "empty",
)
DLY_DIV_LABELS = {1: "1/4", 2: "1/8", 3: "1/8D", 4: "1/16"}
EUCLID_STEPS = (0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16)
TRACK_PARAMS = (
    ("vol", "VOL", 0.0, 1.5, 0.05),
    ("pan", "PAN", -1.0, 1.0, 0.10),
    ("pitch", "PIT", -12.0, 12.0, 1.0),
    ("decay", "DEC", 0.25, 2.5, 0.10),
    ("drive", "DRV", 0.0, 1.0, 0.05),
    ("tone", "TONE", 0.0, 1.0, 0.05),
    ("rev", "REV", 0.0, 1.0, 0.05),
    ("dly", "DLY", 0.0, 1.0, 0.05),
)

BANK_RGB = {
    "Kicks": (255, 110, 90),
    "Snares": (255, 200, 75),
    "Hats": (85, 230, 255),
    "Perc": (105, 240, 155),
    "World": (165, 240, 115),
    "Bass": (110, 165, 255),
    "Synth": (215, 135, 255),
    "FX": (255, 125, 195),
}
VEL_GLYPHS = ("·", "░", "▒", "▓", "█")
RATCHET_SUP = {1: "", 2: "²", 3: "³", 4: "⁴"}
_NOTE_NAMES = ("C", "C#", "D", "D#", "E", "F", "F#", "G", "G#", "A", "A#", "B")
_SGR_RE = re.compile(rb"^\x1b\[<(\d+);(\d+);(\d+)([mM])")


def fmt_semi(semi: int) -> str:
    if semi == 0:
        return " 0"
    if -9 <= semi <= 9:
        return f"{semi:+d}"
    return f"{semi:+d}"[:2]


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


def term_size() -> tuple[int, int]:
    try:
        sz = os.get_terminal_size(sys.stdout.fileno())
        return max(1, sz.lines), max(1, sz.columns)
    except OSError:
        sz = shutil.get_terminal_size((100, 30))
        return max(1, sz.lines), max(1, sz.columns)


def fg_rgb(r: int, g: int, b: int, bold: bool = False) -> str:
    return f"\x1b[{'1;' if bold else ''}38;2;{r};{g};{b}m"


def bg_rgb(r: int, g: int, b: int) -> str:
    return f"\x1b[48;2;{r};{g};{b}m"


class BeatMakerUI:
    def __init__(self, args: argparse.Namespace) -> None:
        self.args = args
        self.rows, self.cols = term_size()
        self.no_color = bool(os.environ.get("NO_COLOR"))
        self.running = True
        self.resized = False
        self.dirty = True
        self._stdin_buf = b""

        # Cursor / UI state
        self.sel_tr = 0
        self.sel_step = 0
        self.pitch_mode = False
        self.show_viz = not args.no_viz and audio_viz is not None
        self.status_msg = "Mouse + Keyboard ready! Click/drag steps · Right-click = Roll · 1-8 = Live Pads"
        self.status_err = False
        self.status_until = time.monotonic() + 6.0

        # Mouse drag painting state
        self._dragging = False
        self._drag_vel = 3
        self._last_drag_cell: Optional[tuple[int, int]] = None

        # Modals: None | "sounds" | "save" | "load"
        self.modal: Optional[str] = None
        self._last_modal: Optional[str] = None
        self.sound_bank_filter = "ALL"
        self.sound_sel = 0
        self.sound_scroll = 0
        self.save_name = ""
        self.load_files: list[str] = []
        self.load_sel = 0
        self._euclid_idx = [3] * NUM_TRACKS

        # Dynamic hitboxes rebuilt each render: (row_1b, col1_1b, col2_1b, handler)
        # handler(event_kind, col_1b, row_1b) where event_kind in ("left", "right", "mid", "drag", "wheel_up", "wheel_down")
        self._hitboxes: list[tuple[int, int, int, Callable[[str, int, int], None]]] = []
        self._modal_rect: Optional[tuple[int, int, int, int]] = None  # (y1, x1, y2, x2)

        # Engine state mirror
        self._lock = threading.Lock()
        self._eng_proc: Optional[subprocess.Popen] = None
        self._pa_proc: Optional[subprocess.Popen] = None
        self.sounds: list[dict[str, str]] = []
        self.state: dict[str, Any] = {
            "playing": False,
            "rec_step": False,
            "rec_wav": False,
            "rec_sec": 0.0,
            "step": 0,
            "bar": 0,
            "pat": 0,
            "qpat": -1,
            "kit": args.kit,
            "bpm": 140.0,
            "swing": 0.12,
            "mvol": 0.85,
            "mflt": 0.0,
            "mdrv": 0.12,
            "rev": 0.24,
            "dly": 0.22,
            "dly_div": 3,
            "solo": -1,
            "vu": [0.0, 0.0],
            "meters": [0.0] * NUM_TRACKS,
            "tracks": [
                {
                    "snd": "808_sub",
                    "label": f"Track {i + 1}",
                    "bank": "Kicks",
                    "wav": False,
                    "vol": 0.85,
                    "pan": 0.0,
                    "pitch": 0.0,
                    "decay": 1.0,
                    "drive": 0.0,
                    "tone": 0.5,
                    "rev": 0.1,
                    "dly": 0.0,
                    "muted": False,
                    "steps": [[0, 0, 1] for _ in range(NUM_STEPS)],
                }
                for i in range(NUM_TRACKS)
            ],
        }
        self._spatial_handoff: Optional[tuple[str, str]] = None  # (stems_dir, title)
        self.viz = None
        if self.show_viz and audio_viz is not None:
            try:
                self.viz = audio_viz.AudioVisualizer()
                self.viz.set_palette([(0, 235, 255), (120, 255, 165), (255, 200, 75), (255, 110, 160)])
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
        raw = getattr(self, "_eng_stdin_raw", None)
        if raw is None or self._eng_proc is None or self._eng_proc.poll() is not None:
            return
        try:
            raw.write((cmd + "\n").encode("utf-8"))
            raw.flush()
        except OSError:
            pass

    # ---- Process lifecycle ----
    def _start_engine(self) -> bool:
        if not os.path.isfile(BEATS_BIN):
            print(f"Beat engine not built: {BEATS_BIN}\nRun: make -C beats", file=sys.stderr)
            return False
        if not shutil.which("paplay"):
            print("paplay is required for live beat playback.", file=sys.stderr)
            return False

        eng_cmd = [BEATS_BIN, "--kit", self.args.kit]
        if self.args.autoplay:
            eng_cmd.append("--autoplay")

        try:
            self._eng_proc = subprocess.Popen(
                eng_cmd,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                bufsize=0,
                text=False,
            )
            assert self._eng_proc.stdout is not None
            # Wrap engine stdin writer as text cleanly
            self._eng_stdin_raw = self._eng_proc.stdin
            self._eng_proc.stdin = None  # handled via helper below
            self._pa_proc = subprocess.Popen(
                [
                    "paplay",
                    "--raw",
                    "--rate=44100",
                    "--channels=2",
                    "--format=s16le",
                    "--latency-msec=30",
                    "--client-name=tommyfi-beats",
                ],
                stdin=self._eng_proc.stdout,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            self._eng_proc.stdout.close()
        except OSError as exc:
            print(f"Failed to start beat engine: {exc}", file=sys.stderr)
            return False

        threading.Thread(target=self._read_stderr_loop, daemon=True).start()
        if self.viz is not None:
            try:
                self.viz.start()
            except Exception:
                self.viz = None
        return True

    def _stop_engine(self) -> None:
        self._send("QUIT")
        raw = getattr(self, "_eng_stdin_raw", None)
        if raw is not None:
            try:
                raw.close()
            except OSError:
                pass
            self._eng_stdin_raw = None
        for p in (self._eng_proc, self._pa_proc):
            if p is None:
                continue
            try:
                if p.poll() is None:
                    p.terminate()
                    p.wait(timeout=0.7)
            except Exception:
                try:
                    p.kill()
                except Exception:
                    pass
        self._eng_proc = None
        self._pa_proc = None
        if self.viz is not None:
            try:
                self.viz.stop()
            except Exception:
                pass

    def _read_stderr_loop(self) -> None:
        proc = self._eng_proc
        if proc is None or proc.stderr is None:
            return
        for raw_line in iter(proc.stderr.readline, b""):
            try:
                msg = json.loads(raw_line.decode("utf-8", errors="replace").strip())
            except Exception:
                continue
            mtype = msg.get("type")
            with self._lock:
                if mtype == "sounds":
                    self.sounds = msg.get("sounds", [])
                elif mtype == "exported":
                    self._spatial_handoff = (msg.get("dir", ""), msg.get("title", "tommyfi beat"))
                elif mtype in ("state", "tick"):
                    for k in (
                        "playing", "rec_step", "rec_wav", "rec_sec", "step", "bar",
                        "pat", "qpat", "kit", "bpm", "swing", "mvol", "mflt", "mdrv",
                        "rev", "dly", "dly_div", "solo", "vu", "meters",
                    ):
                        if k in msg:
                            self.state[k] = msg[k]
                    if "tracks" in msg:
                        self.state["tracks"] = msg["tracks"]
                    if msg.get("err"):
                        self._set_status(str(msg["err"]), err=True)
                    elif msg.get("msg"):
                        self._set_status(str(msg["msg"]), err=False)
                self.dirty = True

    # ---- Input parsing (keyboard + SGR 1006 mouse) ----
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
                    # SGR mouse sequence: ESC [ < btn ; x ; y (M|m)
                    if i + 2 < n and buf[i + 2] == ord("<"):
                        m = _SGR_RE.match(buf[i:])
                        if m:
                            btn = int(m.group(1))
                            col = int(m.group(2))
                            row = int(m.group(3))
                            kind = "press" if m.group(4) == b"M" else "release"
                            events.append(("mouse", (btn, col, row, kind)))
                            i += m.end()
                            continue
                        # Incomplete SGR sequence? Wait if under 24 bytes
                        if n - i < 24 and b"M" not in buf[i:] and b"m" not in buf[i:]:
                            break
                    # Legacy X10 / normal mouse sequence fallback: ESC [ M btn x y
                    if i + 2 < n and buf[i + 2] == ord("M"):
                        if n - i < 6:
                            break
                        cb = buf[i + 3] - 32
                        cx = buf[i + 4] - 32
                        cy = buf[i + 5] - 32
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
                    if code == ord("A"):
                        events.append(("key", "UP")); i += 3; continue
                    if code == ord("B"):
                        events.append(("key", "DOWN")); i += 3; continue
                    if code == ord("C"):
                        events.append(("key", "RIGHT")); i += 3; continue
                    if code == ord("D"):
                        events.append(("key", "LEFT")); i += 3; continue
                    # Skip other CSI (focus events, paste markers, etc.)
                    j = i + 2
                    while j < n and not (0x40 <= buf[j] <= 0x7E):
                        j += 1
                    if j >= n:
                        break
                    i = j + 1
                    continue
                if buf[i + 1] == ord("O") and i + 2 < n:
                    code = buf[i + 2]
                    if code == ord("P"): events.append(("key", "F1"))
                    elif code == ord("Q"): events.append(("key", "F2"))
                    elif code == ord("R"): events.append(("key", "F3"))
                    elif code == ord("S"): events.append(("key", "F4"))
                    i += 3
                    continue
                events.append(("key", "ESC"))
                i += 1
                continue
            if b in (127, 8):
                events.append(("key", "BS"))
            elif b in (13, 10):
                events.append(("key", "ENTER"))
            elif b == 9:
                events.append(("key", "TAB"))
            elif b == 3:
                events.append(("key", "CTRL_C"))
            elif b < 32:
                pass
            else:
                # Decode UTF-8 char
                try:
                    ch = buf[i:i + 1].decode("utf-8")
                    events.append(("key", ch))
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
            self._dragging = False
            self._last_drag_cell = None
            return

        # Classify event (ignore Shift/Alt/Ctrl bits 4,8,16 for wheel/buttons)
        is_motion = bool(btn & 32)
        base_btn = btn & 3
        if btn & 64:
            ev = "wheel_up" if (btn & 1) == 0 else "wheel_down"
        elif is_motion:
            if not self._dragging:
                return
            ev = "drag"
        elif base_btn == 0:
            ev = "left"
        elif base_btn == 1:
            ev = "mid"
        elif base_btn == 2:
            ev = "right"
        else:
            return

        for ry, x1, x2, cb in reversed(self._hitboxes):
            if row == ry and x1 <= col <= x2:
                cb(ev, col, row)
                return

        # Clicking outside an open modal closes it cleanly!
        if self.modal is not None and self._modal_rect is not None and ev in ("left", "right"):
            y1, x1, y2, x2 = self._modal_rect
            if not (y1 <= row <= y2 and x1 <= col <= x2):
                self.modal = None
                self.dirty = True

    # ---- Actions ----
    def _set_step(self, t: int, s: int, vel: int, pitch: Optional[int] = None, ratch: Optional[int] = None) -> None:
        with self._lock:
            st = self.state["tracks"][t]["steps"][s]
            nv = max(0, min(4, vel))
            np = st[1] if pitch is None else max(-24, min(24, pitch))
            nr = st[2] if ratch is None else max(1, min(4, ratch))
            self.state["tracks"][t]["steps"][s] = [nv, np, nr]
        self._send(f"STEP {t} {s} {nv} {np} {nr}")
        self.dirty = True

    def _toggle_step(self, t: int, s: int) -> None:
        with self._lock:
            cur_v = self.state["tracks"][t]["steps"][s][0]
        new_v = 0 if cur_v > 0 else 3
        self._drag_vel = new_v
        self._dragging = True
        self._last_drag_cell = (t, s)
        self.sel_tr = t
        self.sel_step = s
        self._set_step(t, s, new_v)
        if new_v > 0:
            self._send(f"TRIG {t} {new_v} {self.state['tracks'][t]['steps'][s][1]}")

    def _cycle_ratchet(self, t: int, s: int) -> None:
        with self._lock:
            v, p, r = self.state["tracks"][t]["steps"][s]
        if v == 0:
            v = 3
            nr = 2
        else:
            nr = (r % 4) + 1
        self.sel_tr = t
        self.sel_step = s
        self._set_step(t, s, v, p, nr)
        self._set_status(f"T{t+1} S{s+1}: roll {nr}x")

    def _cycle_vel(self, t: int, s: int, delta: int = 1) -> None:
        with self._lock:
            v, p, r = self.state["tracks"][t]["steps"][s]
        nv = (v + delta) % 5 if delta == 1 else max(0, min(4, v + delta))
        self.sel_tr = t
        self.sel_step = s
        self._set_step(t, s, nv, p, r)

    def _nudge_step_pitch(self, t: int, s: int, delta: int) -> None:
        with self._lock:
            v, p, r = self.state["tracks"][t]["steps"][s]
        if v == 0:
            v = 3
        np = max(-24, min(24, p + delta))
        self._set_step(t, s, v, np, r)
        self._set_status(f"T{t+1} S{s+1}: pitch {np:+d} st")

    def _adj_tr_param(self, t: int, key: str, lo: float, hi: float, delta: float) -> None:
        with self._lock:
            cur = float(self.state["tracks"][t][key])
            nxt = max(lo, min(hi, round(cur + delta, 3)))
            self.state["tracks"][t][key] = nxt
        self._send(f"TR {t} {key} {nxt}")
        self.dirty = True

    def _toggle_rec_wav(self) -> None:
        if self.state.get("rec_wav"):
            self._send("REC_STOP")
        else:
            os.makedirs(BEATS_RENDER_DIR, exist_ok=True)
            ts = time.strftime("%Y%m%d_%H%M%S")
            path = os.path.join(BEATS_RENDER_DIR, f"{self.state.get('kit', 'beat')}_{ts}.wav")
            self._send(f"REC_START {path}")

    def _export_to_spatial(self) -> None:
        if not os.path.isfile(SPATIAL_BIN) or not os.path.isfile(SPATIAL_UI):
            self._set_status("Spatial engine not built (run: make -C spatial).", err=True)
            return
        os.makedirs(BEATS_STEMS_DIR, exist_ok=True)
        out_dir = os.path.join(BEATS_STEMS_DIR, f"beat_{self.state.get('kit', 'custom')}")
        title = f"Beat: {self.state.get('kit', 'custom')} ({int(self.state.get('bpm', 120))} BPM)"
        self._set_status("Bouncing 6 stems for CUDA 3D Spatial Stage...")
        self._send(f"EXPORT_STEMS 4 {out_dir} {title}")

    def _launch_spatial_stage(self, stems_dir: str, title: str, orig_termios: Any) -> None:
        self._stop_engine()
        stdin_fd = sys.stdin.fileno()
        self._write(b"\x1b[?1006l\x1b[?1002l\x1b[?1000l\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
        termios.tcsetattr(stdin_fd, termios.TCSADRAIN, orig_termios)
        try:
            subprocess.run(
                [sys.executable, SPATIAL_UI, "--title", title, "--url", f"beat://{stems_dir}", "--stems-dir", stems_dir],
                check=False,
            )
        finally:
            tty.setcbreak(stdin_fd)
            self._write(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l\x1b[?1000h\x1b[?1002h\x1b[?1006h")
            self.rows, self.cols = term_size()
            self._start_engine()
            self._set_status("Back from 3D Spatial Stage!")

    def _save_pattern(self, name: str) -> None:
        clean = re.sub(r"[^A-Za-z0-9_-]+", "_", name.strip()).strip("_")
        if not clean:
            self._set_status("Invalid pattern name.", err=True)
            return
        os.makedirs(BEATS_SAVE_DIR, exist_ok=True)
        path = os.path.join(BEATS_SAVE_DIR, f"{clean}.json")
        with self._lock:
            payload = {
                "kit": self.state["kit"],
                "bpm": self.state["bpm"],
                "swing": self.state["swing"],
                "mvol": self.state["mvol"],
                "mdrv": self.state["mdrv"],
                "rev": self.state["rev"],
                "dly": self.state["dly"],
                "dly_div": self.state["dly_div"],
                "tracks": self.state["tracks"],
            }
        try:
            with open(path, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
            self._set_status(f"Saved -> tommyfi_data/beats/{clean}.json")
        except OSError as exc:
            self._set_status(f"Save failed: {exc}", err=True)

    def _list_saved(self) -> list[str]:
        if not os.path.isdir(BEATS_SAVE_DIR):
            return []
        return sorted(f for f in os.listdir(BEATS_SAVE_DIR) if f.endswith(".json"))

    def _load_pattern(self, fname: str) -> None:
        path = os.path.join(BEATS_SAVE_DIR, fname)
        try:
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
        except Exception as exc:
            self._set_status(f"Load failed: {exc}", err=True)
            return
        for k, cmd in (("bpm", "BPM"), ("swing", "SWING"), ("mvol", "MVOL"), ("mdrv", "MDRV"), ("rev", "REV"), ("dly", "DLY"), ("dly_div", "DLY_DIV")):
            if k in data:
                self._send(f"{cmd} {data[k]}")
        for ti, tr in enumerate(data.get("tracks", [])[:NUM_TRACKS]):
            if "snd" in tr:
                self._send(f"SOUND {ti} {tr['snd']}")
            for pk, _, _, _, _ in TRACK_PARAMS:
                if pk in tr:
                    self._send(f"TR {ti} {pk} {tr[pk]}")
            for si, st in enumerate(tr.get("steps", [])[:NUM_STEPS]):
                if isinstance(st, list) and len(st) >= 3:
                    self._send(f"STEP {ti} {si} {int(st[0])} {int(st[1])} {int(st[2])}")
        self._set_status(f"Loaded {fname}")

    def _filtered_sounds(self) -> list[dict[str, str]]:
        if self.sound_bank_filter == "ALL":
            return self.sounds
        return [s for s in self.sounds if s.get("bank") == self.sound_bank_filter]

    def _sound_banks(self) -> list[str]:
        banks = ["ALL"]
        for s in self.sounds:
            b = s.get("bank", "")
            if b and b not in banks:
                banks.append(b)
        return banks

    def _cycle_kit(self, step: int = 1) -> None:
        cur = self.state.get("kit", KITS[0])
        idx = KITS.index(cur) if cur in KITS else 0
        nxt = KITS[(idx + step) % len(KITS)]
        self._send(f"KIT {nxt}")

    def _handle_key(self, key: str) -> None:
        if key == "CTRL_C":
            self.running = False
            return

        # Modal input handling
        if self.modal == "sounds":
            items = self._filtered_sounds()
            banks = self._sound_banks()
            if key in ("ESC", "q", "p"):
                self.modal = None; self.dirty = True; return
            if key == "UP" and items:
                self.sound_sel = (self.sound_sel - 1) % len(items); self.dirty = True; return
            if key == "DOWN" and items:
                self.sound_sel = (self.sound_sel + 1) % len(items); self.dirty = True; return
            if key in ("LEFT", "RIGHT", "TAB"):
                ci = banks.index(self.sound_bank_filter) if self.sound_bank_filter in banks else 0
                ci = (ci + (-1 if key == "LEFT" else 1)) % len(banks)
                self.sound_bank_filter = banks[ci]
                self.sound_sel = 0
                self.sound_scroll = 0
                self.dirty = True
                return
            if key == " " and items:
                snd = items[self.sound_sel]
                self._send(f"SOUND {self.sel_tr} {snd['id']}")
                self._send(f"TRIG {self.sel_tr} 3 0")
                return
            if key == "ENTER" and items:
                snd = items[self.sound_sel]
                self._send(f"SOUND {self.sel_tr} {snd['id']}")
                self._send(f"TRIG {self.sel_tr} 3 0")
                self.modal = None
                self.dirty = True
                return
            return

        if self.modal == "save":
            if key == "ESC":
                self.modal = None; self.dirty = True; return
            if key == "ENTER":
                self._save_pattern(self.save_name or f"{self.state['kit']}_mix")
                self.modal = None; self.dirty = True; return
            if key == "BS":
                self.save_name = self.save_name[:-1]; self.dirty = True; return
            if len(key) == 1 and 32 <= ord(key) < 127:
                self.save_name += key; self.dirty = True
            return

        if self.modal == "load":
            if key in ("ESC", "q"):
                self.modal = None; self.dirty = True; return
            if key == "UP" and self.load_files:
                self.load_sel = (self.load_sel - 1) % len(self.load_files); self.dirty = True; return
            if key == "DOWN" and self.load_files:
                self.load_sel = (self.load_sel + 1) % len(self.load_files); self.dirty = True; return
            if key == "ENTER" and self.load_files:
                self._load_pattern(self.load_files[self.load_sel])
                self.modal = None; self.dirty = True
            return

        # Normal live mode
        if key == "ESC":
            if self._dragging:
                self._dragging = False
                self._last_drag_cell = None
            elif self.modal is not None:
                self.modal = None
                self.dirty = True
            else:
                self._set_status("Tip: press [q] to exit Beat Maker back to tommyfi")
        elif key in ("q", "Q"):
            self.running = False
        elif key == " ":
            self._send("TOGGLE")
        elif key in "12345678":
            ti = int(key) - 1
            self.sel_tr = ti
            self._send(f"TRIG {ti} 3 0")
            self.dirty = True
        elif key == "UP":
            self.sel_tr = (self.sel_tr - 1) % NUM_TRACKS; self.dirty = True
        elif key == "DOWN":
            self.sel_tr = (self.sel_tr + 1) % NUM_TRACKS; self.dirty = True
        elif key == "LEFT":
            self.sel_step = (self.sel_step - 1) % NUM_STEPS; self.dirty = True
        elif key == "RIGHT":
            self.sel_step = (self.sel_step + 1) % NUM_STEPS; self.dirty = True
        elif key == "ENTER":
            self._toggle_step(self.sel_tr, self.sel_step)
        elif key == "r":
            self._cycle_ratchet(self.sel_tr, self.sel_step)
        elif key == "v":
            self._cycle_vel(self.sel_tr, self.sel_step, 1)
        elif key == "[":
            self._nudge_step_pitch(self.sel_tr, self.sel_step, -1)
        elif key == "]":
            self._nudge_step_pitch(self.sel_tr, self.sel_step, 1)
        elif key == "m":
            m = 0 if self.state["tracks"][self.sel_tr]["muted"] else 1
            self._send(f"MUTE {self.sel_tr} {m}")
        elif key == "s":
            self._send(f"SOLO {self.sel_tr}")
        elif key == "p":
            self.modal = "sounds"
            self.sound_bank_filter = "ALL"
            cur_id = self.state["tracks"][self.sel_tr]["snd"]
            self.sound_sel = next((i for i, x in enumerate(self.sounds) if x["id"] == cur_id), 0)
            self.dirty = True
        elif key == "g":
            self._euclid_idx[self.sel_tr] = (self._euclid_idx[self.sel_tr] + 1) % len(EUCLID_STEPS)
            hits = EUCLID_STEPS[self._euclid_idx[self.sel_tr]]
            self._send(f"EUCLID {self.sel_tr} {hits} 0")
        elif key == "u":
            self._send(f"MUTATE {self.sel_tr}")
        elif key == "c":
            self._send(f"CLEAR_TR {self.sel_tr}")
        elif key == "C":
            self._send("CLEAR_PAT")
        elif key == "n":
            self.pitch_mode = not self.pitch_mode
            self._set_status("Grid mode: " + ("PITCH (semitones)" if self.pitch_mode else "VELOCITY + ROLLS"))
        elif key == "k":
            self._cycle_kit(1)
        elif key == "K":
            self._cycle_kit(-1)
        elif key in ("-", "_"):
            self._send(f"BPM {max(50, self.state['bpm'] - 2)}")
        elif key in ("+", "="):
            self._send(f"BPM {min(200, self.state['bpm'] + 2)}")
        elif key == "{":
            self._send(f"MFLT {max(-1.0, self.state['mflt'] - 0.1)}")
        elif key == "}":
            self._send(f"MFLT {min(1.0, self.state['mflt'] + 0.1)}")
        elif key == "0":
            self._send("MFLT 0.0")
        elif key == "R":
            self._send("REC_STEP")
        elif key == "w":
            self._toggle_rec_wav()
        elif key == "S":
            self.modal = "save"
            self.save_name = f"{self.state['kit']}_mix"
            self.dirty = True
        elif key == "O":
            self.load_files = self._list_saved()
            self.load_sel = 0
            self.modal = "load"
            self.dirty = True
        elif key == "X":
            self._export_to_spatial()
        elif key == "z":
            self.show_viz = not self.show_viz and self.viz is not None
            self.dirty = True
        elif key in ("a", "b", "d", "e"):
            pat_map = {"a": 0, "b": 1, "d": 2, "e": 3}
            self._send(f"PAT_QUEUE {pat_map[key]}")
        elif key in ("F1", "F2", "F3", "F4"):
            self._send(f"PAT_QUEUE {int(key[1]) - 1}")

    # ---- Rendering ----
    def _bar_str(self, frac: float, width: int, color: str, rst: str) -> str:
        frac = max(0.0, min(1.0, frac))
        filled = int(round(frac * width))
        return f"{color}{'━' * filled}{self._c('\x1b[38;2;55;62;72m')}{'─' * (width - filled)}{rst}"

    def _add_btn(self, row: int, col: int, label: str, style: str, cb: Callable[[str, int, int], None]) -> tuple[str, int]:
        rst = self._c("\x1b[0m")
        w = disp_width(label)
        self._hitboxes.append((row, col, col + w - 1, cb))
        # Explicit cursor positioning keeps clickable rects 100% locked to terminal columns!
        return f"\x1b[{row};{col}H{style}{label}{rst}", col + w

    def _render(self) -> None:
        rows, cols = self.rows, self.cols
        self._hitboxes = []
        self._modal_rect = None
        rst = self._c("\x1b[0m")
        dim = self._c("\x1b[38;2;120;132;148m")
        border = self._c("\x1b[38;2;52;60;72m")
        accent = self._c(fg_rgb(0, 235, 255, True))
        ok_col = self._c(fg_rgb(80, 240, 155, True))
        warn_col = self._c(fg_rgb(255, 200, 75, True))
        err_col = self._c(fg_rgb(255, 95, 110, True))
        sel_bg = self._c(bg_rgb(36, 46, 62))
        hdr_bg = self._c(bg_rgb(16, 20, 28))

        with self._lock:
            st = json.loads(json.dumps(self.state))

        buf: list[str] = ["\x1b[H"]
        # Clear any ghost modal rows whenever a modal closes or changes!
        if self._last_modal != self.modal:
            if self._last_modal is not None:
                buf.append("\x1b[2J")
            self._last_modal = self.modal

        # Row 1: Top Transport Bar (100% clickable!)
        r = 1
        x = 1
        parts: list[str] = [f"\x1b[{r};1H{hdr_bg}\x1b[2K"]
        title_s = " ◈ TOMMYFI BEATS "
        parts.append(f"{accent}{title_s}{rst}{hdr_bg}")
        x += disp_width(title_s)

        is_play = bool(st["playing"])
        play_lbl = " ■ STOP " if is_play else " ▶ PLAY "
        play_st = self._c(bg_rgb(30, 110, 68) + fg_rgb(235, 255, 240, True)) if is_play else self._c(bg_rgb(44, 52, 66) + fg_rgb(220, 230, 242, True))
        s_btn, x = self._add_btn(r, x, play_lbl, play_st, lambda ev, c, ro: self._send("TOGGLE") if ev == "left" else None)
        parts.append(s_btn + f"{hdr_bg} ")
        x += 1

        rec_step = bool(st["rec_step"])
        rs_st = self._c(bg_rgb(145, 35, 45) + fg_rgb(255, 230, 235, True)) if rec_step else self._c(bg_rgb(38, 44, 56) + fg_rgb(175, 185, 200))
        s_btn, x = self._add_btn(r, x, " ● REC ", rs_st, lambda ev, c, ro: self._send("REC_STEP") if ev == "left" else None)
        parts.append(s_btn + f"{hdr_bg} ")
        x += 1

        rec_wav = bool(st["rec_wav"])
        rw_lbl = f" ◉ WAV {st['rec_sec']:.0f}s " if rec_wav else " ○ WAV "
        rw_st = self._c(bg_rgb(160, 50, 40) + fg_rgb(255, 240, 220, True)) if rec_wav else self._c(bg_rgb(38, 44, 56) + fg_rgb(175, 185, 200))
        s_btn, x = self._add_btn(r, x, rw_lbl, rw_st, lambda ev, c, ro: self._toggle_rec_wav() if ev == "left" else None)
        parts.append(s_btn + f"{hdr_bg} ")
        x += 1

        # Pattern A B C D buttons
        for pi, plbl in enumerate(("A", "B", "C", "D")):
            active = (st["pat"] == pi)
            queued = (st["qpat"] == pi)
            if active:
                pst = self._c(bg_rgb(0, 145, 175) + fg_rgb(10, 18, 24, True))
            elif queued:
                pst = self._c(bg_rgb(175, 125, 20) + fg_rgb(15, 15, 10, True))
            else:
                pst = self._c(bg_rgb(32, 38, 50) + fg_rgb(160, 172, 188))
            s_btn, x = self._add_btn(r, x, f" {plbl} ", pst, lambda ev, c, ro, idx=pi: self._send(f"PAT_QUEUE {idx}") if ev == "left" else None)
            parts.append(s_btn + f"{hdr_bg}")
        parts.append(f"{hdr_bg} ")
        x += 1

        # Kit selector button
        if x + 16 < cols:
            kit_lbl = f" KIT:{st['kit']} ▾ "
            s_btn, x = self._add_btn(
                r, x, kit_lbl,
                self._c(bg_rgb(48, 38, 72) + fg_rgb(225, 185, 255, True)),
                lambda ev, c, ro: self._cycle_kit(1 if ev in ("left", "wheel_up") else -1),
            )
            parts.append(s_btn + f"{hdr_bg} ")
            x += 1

        # Right-side action buttons if space
        if x + 16 < cols:
            mode_lbl = " NOTE " if self.pitch_mode else " VEL "
            s_btn, x = self._add_btn(
                r, x, mode_lbl,
                self._c(bg_rgb(36, 56, 78) + fg_rgb(140, 225, 255, True)),
                lambda ev, c, ro: (setattr(self, "pitch_mode", not self.pitch_mode), setattr(self, "dirty", True)) if ev == "left" else None,
            )
            parts.append(s_btn + f"{hdr_bg} ")
            x += 1
        if x + 11 < cols:
            s_btn, x = self._add_btn(
                r, x, " 3D STAGE ",
                self._c(bg_rgb(32, 92, 108) + fg_rgb(150, 250, 255, True)),
                lambda ev, c, ro: self._export_to_spatial() if ev == "left" else None,
            )
            parts.append(s_btn + f"{hdr_bg}")
        parts.append(rst)
        buf.append("".join(parts))

        # Row 2: Global Groove & Master FX Bar (all scroll/clickable!)
        r = 2
        x = 2
        gparts = [f"\x1b[{r};1H\x1b[2K "]
        def add_glob(lbl: str, val_s: str, cb: Callable[[str, int, int], None], col_s: str = "") -> None:
            nonlocal x
            full = f"{lbl}:{val_s}"
            if x + len(full) + 2 > cols:
                return
            st_s = col_s or self._c(fg_rgb(220, 230, 240))
            btn, nx = self._add_btn(r, x, full, st_s, cb)
            gparts.append(btn + f"  ")
            x = nx + 2

        add_glob(
            "BPM", f"{st['bpm']:3.0f}",
            lambda ev, c, ro: self._send(f"BPM {st['bpm'] + (2 if ev in ('left','wheel_up') else -2)}"),
            self._c(fg_rgb(255, 210, 95, True)),
        )
        add_glob(
            "SWG", f"{int(round(st['swing']*100)):2d}%",
            lambda ev, c, ro: self._send(f"SWING {max(0.0, min(0.75, st['swing'] + (0.04 if ev in ('left','wheel_up') else -0.04)))}"),
            self._c(fg_rgb(150, 235, 190)),
        )
        mf = float(st["mflt"])
        mf_s = "FLT:OFF" if abs(mf) < 0.03 else (f"LPF:{int(-mf*100)}%" if mf < 0 else f"HPF:{int(mf*100)}%")
        add_glob(
            "DJ", mf_s,
            lambda ev, c, ro: self._send("MFLT 0.0" if ev == "right" else f"MFLT {max(-1.0, min(1.0, mf + (0.08 if ev in ('left','wheel_up') else -0.08)))}"),
            self._c(fg_rgb(255, 120, 175, True)) if abs(mf) >= 0.03 else dim,
        )
        add_glob(
            "REV", f"{int(round(st['rev']*100)):2d}%",
            lambda ev, c, ro: self._send(f"REV {max(0.0, min(1.0, st['rev'] + (0.05 if ev in ('left','wheel_up') else -0.05)))}"),
        )
        add_glob(
            "DLY", f"{int(round(st['dly']*100)):2d}%",
            lambda ev, c, ro: self._send(f"DLY {max(0.0, min(1.0, st['dly'] + (0.05 if ev in ('left','wheel_up') else -0.05)))}"),
        )
        add_glob(
            "DIV", DLY_DIV_LABELS.get(int(st["dly_div"]), "1/8D"),
            lambda ev, c, ro: self._send(f"DLY_DIV {(int(st['dly_div']) % 4) + 1}") if ev in ("left", "wheel_up") else None,
        )
        add_glob(
            "VOL", f"{int(round(st['mvol']*100)):3d}%",
            lambda ev, c, ro: self._send(f"MVOL {max(0.0, min(1.5, st['mvol'] + (0.05 if ev in ('left','wheel_up') else -0.05)))}"),
        )
        # Compact master stereo VU on right
        vu_l, vu_r = st["vu"][0], st["vu"][1]
        if x + 12 < cols:
            vu_w = min(10, cols - x - 4)
            peak = max(vu_l, vu_r)
            vcol = err_col if peak > 0.90 else (warn_col if peak > 0.70 else ok_col)
            gparts.append(f"VU {self._bar_str(peak, vu_w, vcol, rst)}")
        buf.append("".join(gparts))

        # Row 3: Step header ruler
        buf.append(f"\x1b[3;1H\x1b[2K{border}{'─' * cols}{rst}")
        name_col_w = 24 if cols >= 96 else (19 if cols >= 78 else 14)
        cell_w = 4 if (name_col_w + 1 + 16 * 4 + 6) <= cols else (3 if (name_col_w + 1 + 16 * 3 + 6) <= cols else 2)
        grid_start_x = name_col_w + 1

        r = 4
        hdr_parts = [f"\x1b[{r};1H\x1b[2K{dim}{' #  SOUND':<{name_col_w}}"]
        cur_play_step = int(st["step"])
        hx = grid_start_x
        for s in range(NUM_STEPS):
            if s > 0 and s % 4 == 0:
                hdr_parts.append(f"\x1b[{r};{hx}H{border}│{rst}")
                hx += 1
            is_ph = (s == cur_play_step and st["playing"])
            num_s = f"{s + 1:02d}".center(cell_w)
            if is_ph:
                hdr_parts.append(f"\x1b[{r};{hx}H{self._c(bg_rgb(0, 170, 200) + fg_rgb(8, 14, 20, True))}{num_s}{rst}")
            elif s % 4 == 0:
                hdr_parts.append(f"\x1b[{r};{hx}H{self._c(fg_rgb(200, 212, 226, True))}{num_s}{rst}")
            else:
                hdr_parts.append(f"\x1b[{r};{hx}H{dim}{num_s}{rst}")
            hx += cell_w
        hdr_parts.append(f"\x1b[{r};{hx + 2}H{dim}M S{rst}")
        buf.append("".join(hdr_parts))

        # Rows 5..12: 8 Tracks x 16 Steps
        for t in range(NUM_TRACKS):
            tr = st["tracks"][t]
            ry = 5 + t
            is_sel_tr = (t == self.sel_tr)
            muted = bool(tr["muted"])
            solo = (int(st["solo"]) == t)
            rgb = BANK_RGB.get(tr["bank"], (180, 190, 200))
            tr_col = self._c(fg_rgb(*rgb, bold=is_sel_tr))
            row_bg = sel_bg if is_sel_tr else ""
            meter = float(st["meters"][t]) if t < len(st["meters"]) else 0.0

            line_parts = [f"\x1b[{ry};1H{row_bg}\x1b[2K"]

            # Track selector / audition area (ASCII meter marker prevents width jitter)
            badge = ">" if meter > 0.14 else " "
            lbl_max = max(5, name_col_w - 4)
            lbl = trunc_w(tr["label"], lbl_max)
            name_txt = f"{t + 1}{badge}{lbl:<{lbl_max}} "
            if muted:
                name_style = self._c(fg_rgb(95, 100, 110))
            else:
                name_style = tr_col
            btn_t, _after_x = self._add_btn(
                ry, 1, name_txt,
                row_bg + name_style,
                lambda ev, c, ro, idx=t: (
                    (setattr(self, "sel_tr", idx), self._send(f"TRIG {idx} 3 0"), setattr(self, "dirty", True))
                    if ev == "left"
                    else (setattr(self, "sel_tr", idx), setattr(self, "modal", "sounds"), setattr(self, "sound_bank_filter", "ALL"), setattr(self, "dirty", True))
                    if ev == "right" else None
                ),
            )
            line_parts.append(btn_t)

            cx = grid_start_x
            # 16 Step cells (explicitly positioned at exact columns!)
            for s in range(NUM_STEPS):
                if s > 0 and s % 4 == 0:
                    line_parts.append(f"\x1b[{ry};{cx}H{row_bg}{border}│{rst}{row_bg}")
                    cx += 1
                vel, pitch, ratch = tr["steps"][s]
                is_ph = (s == cur_play_step and st["playing"])
                is_cur = (is_sel_tr and s == self.sel_step)

                if self.pitch_mode:
                    if vel == 0:
                        txt = "··"
                    else:
                        txt = fmt_semi(int(pitch))
                    txt = txt.center(cell_w)
                else:
                    if vel == 0:
                        txt = "·".center(cell_w)
                    else:
                        g = VEL_GLYPHS[min(4, max(0, int(vel)))]
                        sup = RATCHET_SUP.get(int(ratch), "")
                        inner = (g + sup) if (cell_w >= 3 and sup) else (g * min(2, cell_w - 1) if cell_w >= 3 else g)
                        txt = inner.center(cell_w)

                if is_ph and vel > 0:
                    cst = self._c(bg_rgb(rgb[0], rgb[1], rgb[2]) + fg_rgb(12, 16, 22, True))
                elif is_ph:
                    cst = self._c(bg_rgb(38, 66, 82) + fg_rgb(175, 220, 235))
                elif is_cur and vel > 0:
                    cst = self._c(bg_rgb(66, 80, 102) + fg_rgb(*rgb, bold=True))
                elif is_cur:
                    cst = self._c(bg_rgb(56, 68, 86) + fg_rgb(235, 242, 250))
                elif vel > 0:
                    dim_f = 0.42 if muted else (0.58 + 0.105 * vel)
                    cr = int(rgb[0] * dim_f)
                    cg = int(rgb[1] * dim_f)
                    cb = int(rgb[2] * dim_f)
                    cst = row_bg + self._c(fg_rgb(cr, cg, cb, bold=(vel >= 3)))
                else:
                    cst = row_bg + self._c(fg_rgb(72, 82, 96) if (s % 4 == 0) else fg_rgb(52, 60, 72))

                def _step_cb(ev: str, c: int, ro: int, ti: int = t, si: int = s) -> None:
                    if ev == "left":
                        self._toggle_step(ti, si)
                    elif ev == "drag":
                        if self._last_drag_cell != (ti, si):
                            self._last_drag_cell = (ti, si)
                            self.sel_tr, self.sel_step = ti, si
                            self._set_step(ti, si, self._drag_vel)
                    elif ev == "right":
                        self._cycle_ratchet(ti, si)
                    elif ev == "mid":
                        self._cycle_vel(ti, si, 1)
                    elif ev == "wheel_up":
                        if self.pitch_mode:
                            self._nudge_step_pitch(ti, si, 1)
                        else:
                            with self._lock:
                                cv = self.state["tracks"][ti]["steps"][si][0]
                            self._set_step(ti, si, min(4, cv + 1))
                    elif ev == "wheel_down":
                        if self.pitch_mode:
                            self._nudge_step_pitch(ti, si, -1)
                        else:
                            with self._lock:
                                cv = self.state["tracks"][ti]["steps"][si][0]
                            self._set_step(ti, si, max(0, cv - 1))

                s_btn, cx = self._add_btn(ry, cx, txt, cst, _step_cb)
                line_parts.append(s_btn)

            # M / S buttons (exact column positioning)
            cx += 2
            m_st = self._c(bg_rgb(155, 45, 55) + fg_rgb(255, 235, 235, True)) if muted else (row_bg + dim)
            s_btn, cx = self._add_btn(ry, cx, "M", m_st, lambda ev, c, ro, idx=t, cur_m=muted: self._send(f"MUTE {idx} {0 if cur_m else 1}") if ev == "left" else None)
            line_parts.append(s_btn)
            cx += 1
            so_st = self._c(bg_rgb(175, 130, 20) + fg_rgb(15, 15, 10, True)) if solo else (row_bg + dim)
            s_btn, cx = self._add_btn(ry, cx, "S", so_st, lambda ev, c, ro, idx=t: self._send(f"SOLO {idx}") if ev == "left" else None)
            line_parts.append(s_btn + rst)
            buf.append("".join(line_parts))

        # Row 13: Divider
        next_r = 5 + NUM_TRACKS
        buf.append(f"\x1b[{next_r};1H\x1b[2K{border}{'─' * cols}{rst}")

        # Row 14: Selected Track Parameter Strip (clickable/scrollable!)
        pr = next_r + 1
        if pr < rows - 1:
            sel_tr_obj = st["tracks"][self.sel_tr]
            rgb = BANK_RGB.get(sel_tr_obj["bank"], (0, 225, 255))
            pparts = [f"\x1b[{pr};1H\x1b[2K "]
            px = 2
            snd_btn, px = self._add_btn(
                pr, px,
                f" T{self.sel_tr+1}: {sel_tr_obj['label']} ▾ ",
                self._c(bg_rgb(38, 48, 66) + fg_rgb(*rgb, bold=True)),
                lambda ev, c, ro: (setattr(self, "modal", "sounds"), setattr(self, "sound_bank_filter", "ALL"), setattr(self, "dirty", True)) if ev == "left" else None,
            )
            pparts.append(snd_btn + "  ")
            px += 2
            for pk, plbl, lo, hi, step in TRACK_PARAMS:
                val = float(sel_tr_obj[pk])
                frac = (val - lo) / (hi - lo) if hi > lo else 0.0
                if pk == "pitch":
                    vtxt = f"{val:+.0f}"
                elif pk == "pan":
                    vtxt = "C" if abs(val) < 0.05 else (f"L{int(-val*10)}" if val < 0 else f"R{int(val*10)}")
                elif pk == "decay":
                    vtxt = f"{val:.1f}x"
                else:
                    vtxt = f"{int(round(val*100))}"
                item_s = f"{plbl}:{vtxt}"
                if px + len(item_s) + 1 >= cols:
                    break
                btn, npx = self._add_btn(
                    pr, px, item_s,
                    self._c(fg_rgb(205, 218, 232)) if frac > 0.01 or pk in ("pan", "pitch") else dim,
                    lambda ev, c, ro, key=pk, lo_=lo, hi_=hi, stp=step, ti=self.sel_tr: self._adj_tr_param(ti, key, lo_, hi_, stp if ev in ("left", "wheel_up") else -stp),
                )
                pparts.append(btn + "  ")
                px = npx + 2
            buf.append("".join(pparts))

        # Row 15: Quick Action Strip (all clickable!)
        ar = pr + 1
        if ar < rows - 1:
            aparts = [f"\x1b[{ar};1H\x1b[2K "]
            ax = 2
            actions = [
                (" + EUCLID ", bg_rgb(34, 72, 62), fg_rgb(135, 245, 195), lambda ev: (self._euclid_idx.__setitem__(self.sel_tr, (self._euclid_idx[self.sel_tr] + 1) % len(EUCLID_STEPS)), self._send(f"EUCLID {self.sel_tr} {EUCLID_STEPS[self._euclid_idx[self.sel_tr]]} 0"))),
                (" ↻ MUTATE ", bg_rgb(66, 48, 86), fg_rgb(220, 175, 255), lambda ev: self._send(f"MUTATE {self.sel_tr}")),
                (" ✕ CLR TRK ", bg_rgb(68, 38, 44), fg_rgb(255, 170, 175), lambda ev: self._send(f"CLEAR_TR {self.sel_tr}")),
                (" ♫ SOUNDS ", bg_rgb(38, 62, 86), fg_rgb(145, 225, 255), lambda ev: (setattr(self, "modal", "sounds"), setattr(self, "sound_bank_filter", "ALL"), setattr(self, "dirty", True))),
                (" 3D ↗ ", bg_rgb(32, 92, 108), fg_rgb(150, 250, 255), lambda ev: self._export_to_spatial()),
                (" SAVE ", bg_rgb(44, 52, 64), fg_rgb(215, 226, 238), lambda ev: (setattr(self, "modal", "save"), setattr(self, "save_name", f"{self.state['kit']}_mix"), setattr(self, "dirty", True))),
                (" LOAD ", bg_rgb(44, 52, 64), fg_rgb(215, 226, 238), lambda ev: (setattr(self, "load_files", self._list_saved()), setattr(self, "load_sel", 0), setattr(self, "modal", "load"), setattr(self, "dirty", True))),
            ]
            for lbl, bg, fg, fn in actions:
                if ax + disp_width(lbl) + 1 >= cols:
                    break
                btn, nax = self._add_btn(
                    ar, ax, lbl, self._c(bg + fg),
                    lambda ev, c, ro, f=fn: f(ev) if ev == "left" else None,
                )
                aparts.append(btn + " ")
                ax = nax + 1
            buf.append("".join(aparts))

        # Optional live FFT spectrum strip if vertical room (ALWAYS clear unused rows below!)
        viz_start = ar + 1
        viz_h = max(0, (rows - 2) - viz_start)
        used_viz = 0
        if viz_h >= 2 and self.show_viz and self.viz is not None:
            try:
                vrows = min(4, viz_h)
                vlines = self.viz.render_lines(cols, vrows, paused=not bool(st["playing"]), no_color=self.no_color)
                for vi, vl in enumerate(vlines):
                    buf.append(f"\x1b[{viz_start + vi};1H\x1b[2K{vl}")
                used_viz = len(vlines)
            except Exception:
                used_viz = 0
        for y in range(viz_start + used_viz, rows - 1):
            buf.append(f"\x1b[{y};1H\x1b[2K")

        # Bottom divider + status / hints
        if rows >= 3:
            buf.append(f"\x1b[{rows - 1};1H\x1b[2K{border}{'─' * cols}{rst}")
        if self.status_msg and time.monotonic() < self.status_until:
            sc = err_col if self.status_err else ok_col
            buf.append(f"\x1b[{rows};1H\x1b[2K {sc}{trunc_w(self.status_msg, cols - 2)}{rst}")
        else:
            hints = "[Space] Play  [Click/Drag] Steps  [R-Click/r] Roll  [1-8] Pads  [p] 50 Sounds  [g] Euclid  [u] Mutate  [w] Rec  [X] 3D  [q] Quit"
            buf.append(f"\x1b[{rows};1H\x1b[2K {dim}{trunc_w(hints, cols - 2)}{rst}")

        # Active Modal Overlay
        if self.modal == "sounds":
            self._render_sound_modal(buf, rows, cols)
        elif self.modal == "save":
            self._render_input_modal(buf, rows, cols, "Save Beat Pattern", f"Name: {self.save_name}_", "[Enter] Save  [Esc] Cancel")
        elif self.modal == "load":
            self._render_load_modal(buf, rows, cols)

        self._write("".join(buf).encode("utf-8"))

    def _render_sound_modal(self, buf: list[str], rows: int, cols: int) -> None:
        rst = self._c("\x1b[0m")
        mbg = self._c(bg_rgb(20, 25, 34))
        bdr = self._c(fg_rgb(0, 210, 235))
        dim = self._c(fg_rgb(130, 142, 158))
        mw = min(68, max(36, cols - 6))
        mh = min(18, max(10, rows - 4))
        x0 = max(1, (cols - mw) // 2 + 1)
        y0 = max(1, (rows - mh) // 2 + 1)

        # Clear modal hitboxes so clicks don't bleed through to grid
        self._hitboxes = []
        self._modal_rect = (y0, x0, y0 + mh - 1, x0 + mw - 1)
        items = self._filtered_sounds()
        banks = self._sound_banks()

        buf.append(f"\x1b[{y0};{x0}H{mbg}{bdr}╭{'─' * (mw - 2)}╮{rst}")
        title = f" 50-Sound Browser -> Track {self.sel_tr + 1} "
        buf.append(f"\x1b[{y0};{x0 + 2}H{mbg}{self._c(fg_rgb(255, 225, 130, True))}{title}{rst}")
        x_btn, _ = self._add_btn(
            y0, x0 + mw - 5, " X ",
            self._c(bg_rgb(135, 40, 50) + fg_rgb(255, 235, 235, True)),
            lambda ev, c, ro: (setattr(self, "modal", None), setattr(self, "dirty", True)) if ev in ("left", "right") else None,
        )
        buf.append(x_btn)

        # Bank tabs row
        by = y0 + 1
        bx = x0 + 2
        buf.append(f"\x1b[{by};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
        for bname in banks:
            if bx + len(bname) + 2 >= x0 + mw - 1:
                break
            act = (bname == self.sound_bank_filter)
            bst = self._c((bg_rgb(0, 145, 175) + fg_rgb(10, 16, 22, True)) if act else (bg_rgb(34, 42, 54) + fg_rgb(175, 188, 204)))
            def _pick_bank(ev: str, c: int, ro: int, bn: str = bname) -> None:
                if ev == "left":
                    self.sound_bank_filter = bn
                    self.sound_sel = 0
                    self.sound_scroll = 0
                    self.dirty = True
            btn, nbx = self._add_btn(by, bx, f" {bname} ", bst, _pick_bank)
            buf.append(f"{btn}{rst}")
            bx = nbx + 1

        list_h = mh - 4
        if self.sound_sel < self.sound_scroll:
            self.sound_scroll = self.sound_sel
        elif self.sound_sel >= self.sound_scroll + list_h:
            self.sound_scroll = self.sound_sel - list_h + 1
        max_scroll = max(0, len(items) - list_h)
        self.sound_scroll = max(0, min(self.sound_scroll, max_scroll))

        for i in range(list_h):
            ry = y0 + 2 + i
            buf.append(f"\x1b[{ry};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
            idx = self.sound_scroll + i
            if idx < len(items):
                snd = items[idx]
                is_sel = (idx == self.sound_sel)
                rgb = BANK_RGB.get(snd.get("bank", ""), (180, 190, 200))
                row_txt = f" {snd['label']:<18} [{snd['bank']:<6}] stem:{snd['stem']:<6}"
                row_txt = trunc_w(row_txt, mw - 4).ljust(mw - 4)
                st_s = self._c(bg_rgb(44, 62, 84) + fg_rgb(*rgb, bold=True)) if is_sel else (mbg + self._c(fg_rgb(*rgb)))
                def _pick_snd(ev: str, c: int, ro: int, sid: str = snd["id"], ii: int = idx, max_sc: int = max_scroll) -> None:
                    if ev == "wheel_up":
                        self.sound_scroll = max(0, self.sound_scroll - 2)
                        self.dirty = True
                        return
                    if ev == "wheel_down":
                        self.sound_scroll = min(max_sc, self.sound_scroll + 2)
                        self.dirty = True
                        return
                    if ev == "drag":
                        return
                    already = (self.sound_sel == ii and self.state["tracks"][self.sel_tr]["snd"] == sid)
                    self.sound_sel = ii
                    self._send(f"SOUND {self.sel_tr} {sid}")
                    self._send(f"TRIG {self.sel_tr} 3 0")
                    if ev == "right" or (ev == "left" and already):
                        self.modal = None
                    self.dirty = True
                btn, _ = self._add_btn(ry, x0 + 2, row_txt, st_s, _pick_snd)
                buf.append(f"{btn}{rst}")

        fy = y0 + mh - 2
        buf.append(f"\x1b[{fy};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
        end_i = min(len(items), self.sound_scroll + list_h)
        cnt_s = f"{self.sound_scroll + 1 if items else 0}-{end_i}/{len(items)}"
        hint = trunc_w(f"{cnt_s} · Click: Preview · 2nd Click/Enter/Esc/X: Close · Scroll: List", mw - 4)
        buf.append(f"\x1b[{fy};{x0 + 2}H{mbg}{dim}{hint}{rst}")
        buf.append(f"\x1b[{y0 + mh - 1};{x0}H{mbg}{bdr}╰{'─' * (mw - 2)}╯{rst}")
        # Close button area on border? Easy via Esc or q

    def _render_input_modal(self, buf: list[str], rows: int, cols: int, title: str, body: str, hint: str) -> None:
        rst = self._c("\x1b[0m")
        mbg = self._c(bg_rgb(20, 25, 34))
        bdr = self._c(fg_rgb(0, 210, 235))
        dim = self._c(fg_rgb(130, 142, 158))
        mw = min(56, max(32, cols - 6))
        x0 = max(1, (cols - mw) // 2 + 1)
        y0 = max(1, (rows - 5) // 2 + 1)
        self._hitboxes = []
        self._modal_rect = (y0, x0, y0 + 4, x0 + mw - 1)
        buf.append(f"\x1b[{y0};{x0}H{mbg}{bdr}╭{'─' * (mw - 2)}╮{rst}")
        buf.append(f"\x1b[{y0};{x0 + 2}H{mbg}{self._c(fg_rgb(255, 225, 130, True))} {title} {rst}")
        x_btn, _ = self._add_btn(
            y0, x0 + mw - 5, " X ",
            self._c(bg_rgb(135, 40, 50) + fg_rgb(255, 235, 235, True)),
            lambda ev, c, ro: (setattr(self, "modal", None), setattr(self, "dirty", True)) if ev == "left" else None,
        )
        buf.append(x_btn)
        buf.append(f"\x1b[{y0 + 1};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
        buf.append(f"\x1b[{y0 + 2};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
        buf.append(f"\x1b[{y0 + 2};{x0 + 2}H{mbg}{trunc_w(body, mw - 4)}{rst}")
        buf.append(f"\x1b[{y0 + 3};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
        buf.append(f"\x1b[{y0 + 3};{x0 + 2}H{mbg}{dim}{trunc_w(hint, mw - 4)}{rst}")
        buf.append(f"\x1b[{y0 + 4};{x0}H{mbg}{bdr}╰{'─' * (mw - 2)}╯{rst}")

    def _render_load_modal(self, buf: list[str], rows: int, cols: int) -> None:
        rst = self._c("\x1b[0m")
        mbg = self._c(bg_rgb(20, 25, 34))
        bdr = self._c(fg_rgb(0, 210, 235))
        dim = self._c(fg_rgb(130, 142, 158))
        mw = min(56, max(32, cols - 6))
        mh = min(14, max(7, rows - 6))
        x0 = max(1, (cols - mw) // 2 + 1)
        y0 = max(1, (rows - mh) // 2 + 1)
        self._hitboxes = []
        self._modal_rect = (y0, x0, y0 + mh - 1, x0 + mw - 1)
        buf.append(f"\x1b[{y0};{x0}H{mbg}{bdr}╭{'─' * (mw - 2)}╮{rst}")
        buf.append(f"\x1b[{y0};{x0 + 2}H{mbg}{self._c(fg_rgb(255, 225, 130, True))} Load Saved Pattern {rst}")
        x_btn, _ = self._add_btn(
            y0, x0 + mw - 5, " X ",
            self._c(bg_rgb(135, 40, 50) + fg_rgb(255, 235, 235, True)),
            lambda ev, c, ro: (setattr(self, "modal", None), setattr(self, "dirty", True)) if ev == "left" else None,
        )
        buf.append(x_btn)
        lh = mh - 3
        for i in range(lh):
            ry = y0 + 1 + i
            buf.append(f"\x1b[{ry};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
            if not self.load_files and i == 0:
                buf.append(f"\x1b[{ry};{x0 + 2}H{mbg}{dim}(no saved patterns yet — press S to save){rst}")
            elif i < len(self.load_files):
                fn = self.load_files[i]
                sel = (i == self.load_sel)
                st_s = self._c(bg_rgb(44, 62, 84) + fg_rgb(235, 245, 255, True)) if sel else (mbg + self._c(fg_rgb(185, 200, 216)))
                btn, _ = self._add_btn(
                    ry, x0 + 2, trunc_w(fn, mw - 4).ljust(mw - 4), st_s,
                    lambda ev, c, ro, f=fn: (self._load_pattern(f), setattr(self, "modal", None), setattr(self, "dirty", True)) if ev == "left" else None,
                )
                buf.append(f"\x1b[{ry};{x0 + 2}H{btn}{rst}")
        fy = y0 + mh - 2
        buf.append(f"\x1b[{fy};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
        buf.append(f"\x1b[{fy};{x0 + 2}H{mbg}{dim}[Click/Enter] Load · [Esc] Cancel{rst}")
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
            # Enable alt screen, hide cursor, and turn on SGR 1006 mouse tracking!
            self._write(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l\x1b[?1000h\x1b[?1002h\x1b[?1006h")
            last_render = 0.0

            while self.running:
                if self.resized:
                    self.resized = False
                    self.rows, self.cols = term_size()
                    self._write(b"\x1b[2J")
                    self.dirty = True

                # Check if user triggered 3D spatial handoff
                handoff = None
                with self._lock:
                    if self._spatial_handoff is not None:
                        handoff = self._spatial_handoff
                        self._spatial_handoff = None
                if handoff is not None:
                    self._launch_spatial_stage(handoff[0], handoff[1], old_termios)
                    continue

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

                for etype, payload in events:
                    if etype == "key":
                        self._handle_key(payload)
                    elif etype == "mouse":
                        self._handle_mouse(*payload)
                    if not self.running:
                        break
        finally:
            signal.signal(signal.SIGWINCH, prev_winch)
            self._stop_engine()
            # ALWAYS disable mouse tracking cleanly before restoring terminal!
            self._write(b"\x1b[?1006l\x1b[?1002l\x1b[?1000l\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
            termios.tcsetattr(stdin_fd, termios.TCSADRAIN, old_termios)
        return 0


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="tommyfi Live Beat Maker (50-sound procedural groovebox + mouse TUI)")
    p.add_argument("--kit", choices=KITS, default="trap_808", help="Starter kit/groove preset")
    p.add_argument("--autoplay", action="store_true", help="Start playing immediately")
    p.add_argument("--no-viz", action="store_true", help="Disable live FFT spectrum strip")
    return p.parse_args()


def main() -> int:
    return BeatMakerUI(parse_args()).run()


if __name__ == "__main__":
    raise SystemExit(main())
