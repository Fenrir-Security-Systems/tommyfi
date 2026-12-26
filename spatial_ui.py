#!/usr/bin/env python3
"""Interactive CUDA 3D Binaural Spatial Audio Stage TUI for tommyfi.

Workflow:
  1. Checks if 6 stems are cached via stem_separate.py; if not, separates with
     HTDemucs (htdemucs_6s) on the RTX GPU while displaying a live progress screen.
  2. Launches `spatial/tommyfi_spatial` (CUDA HRTF binaural mixer) piped into
     `paplay` for low-latency real-time headphone playback.
  3. Renders a live polar 3D stage radar where you can rotate, move closer/farther,
     mute, solo, change room reverb, switch presets, and watch stems orbit.
"""

from __future__ import annotations

import argparse
import errno
import json
import math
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
from typing import Optional

import audio_viz
import stem_separate
import thumbnail_ascii

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
SPATIAL_BIN = os.path.join(SCRIPT_DIR, "spatial", "tommyfi_spatial")
BEATS_BIN = os.path.join(SCRIPT_DIR, "beats", "tommyfi_beats")
BEATS_SAVE_DIR = os.path.join(SCRIPT_DIR, "tommyfi_data", "beats")

BEAT_KITS = (
    "trap_808",
    "acid_303",
    "psy_goa",
    "boom_bap",
    "dnb_roller",
    "house_4x4",
    "indian_fusion",
)

STEM_LABELS = ("Vocals", "Drums", "Bass", "Guitar", "Piano", "Other")
STEM_GLYPHS = ("V", "D", "B", "G", "K", "O")
BEAT_GLYPH = "@"
BEAT_COLOR = "\x1b[1;38;2;255;95;220m"
STEM_COLORS = (
    "\x1b[1;38;2;255;120;180m",  # Vocals: rose
    "\x1b[1;38;2;255;200;80m",   # Drums: amber
    "\x1b[1;38;2;110;175;255m",  # Bass: cobalt
    "\x1b[1;38;2;90;240;160m",   # Guitar: mint
    "\x1b[1;38;2;195;140;255m",  # Piano: violet
    "\x1b[1;38;2;80;235;255m",   # Other: cyan
)
PRESETS = ("studio", "concert", "intimate", "wide", "orbit")
_CTRL_RE = re.compile(r"[\x00-\x1f\x7f-\x9f]+")


def sanitize_text(text: str) -> str:
    return _CTRL_RE.sub(" ", text).strip()


def display_width(text: str) -> int:
    w = 0
    for ch in text:
        if unicodedata.combining(ch):
            continue
        w += 2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1
    return w


def truncate_width(text: str, max_width: int) -> str:
    if max_width <= 0:
        return ""
    if display_width(text) <= max_width:
        return text
    if max_width == 1:
        return "…"
    out = []
    w = 0
    for ch in text:
        cw = 0 if unicodedata.combining(ch) else (2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1)
        if w + cw > max_width - 1:
            break
        out.append(ch)
        w += cw
    return "".join(out) + "…"


def fmt_time(seconds: float) -> str:
    total = max(0, int(seconds))
    h, rem = divmod(total, 3600)
    m, s = divmod(rem, 60)
    if h > 0:
        return f"{h}:{m:02d}:{s:02d}"
    return f"{m:02d}:{s:02d}"


def get_term_size() -> tuple[int, int]:
    try:
        sz = os.get_terminal_size(sys.stdout.fileno())
        return max(1, sz.lines), max(1, sz.columns)
    except OSError:
        sz = shutil.get_terminal_size((80, 24))
        return max(1, sz.lines), max(1, sz.columns)


class SpatialStageUI:
    def __init__(self, args: argparse.Namespace) -> None:
        self.args = args
        self.title = sanitize_text(args.title) or os.path.basename(args.url) or "Unknown Track"
        self.rows, self.cols = get_term_size()
        self.no_color = bool(os.environ.get("NO_COLOR"))
        self.resized = False
        self.running = True
        self._stdin_buf = b""

        # Separation state
        self._sep_stage = "Checking stem cache..."
        self._sep_pct = 0
        self._sep_err = ""
        self._sep_done = False
        self._stems_dir = ""
        self._sep_proc: Optional[subprocess.Popen] = None

        # Playback state (mirrored from CUDA engine JSON telemetry)
        self._lock = threading.Lock()
        self._spatial_proc: Optional[subprocess.Popen] = None
        self._paplay_proc: Optional[subprocess.Popen] = None
        self.state = {
            "pos": 0.0,
            "dur": 0.0,
            "paused": False,
            "vol": 0.92,
            "room": 0.20,
            "orbit": False,
            "solo": -1,
            "preset": args.preset,
            "stems": [
                {"name": n.lower(), "az": az, "elev": el, "dist": d, "gain": g, "muted": False}
                for n, az, el, d, g in (
                    ("vocals", 0.0, 0.0, 1.0, 1.06),
                    ("drums", 0.0, 0.0, 1.5, 1.00),
                    ("bass", 0.0, -5.0, 1.2, 1.02),
                    ("guitar", -40.0, 0.0, 1.4, 1.00),
                    ("piano", 40.0, 0.0, 1.4, 1.00),
                    ("other", -75.0, 10.0, 1.8, 0.96),
                )
            ],
            "beat": {"active": False, "az": 0.0, "dist": 1.25, "gain": 0.90, "muted": False},
        }
        # Live piped beat state
        self._beat_proc: Optional[subprocess.Popen] = None
        self._beat_fifo = ""
        self._beat_fifo_seq = 0
        self._beat_name = ""
        self._beat_bpm = 140
        self._beat_playing = False
        self._beat_flt = 0.0
        self._beat_modal = False
        self._beat_choices: list[tuple[str, str, str]] = []  # (kind, label, payload)
        self._beat_sel = 0
        self._beat_scroll = 0
        self._beat_status = ""
        self._beat_status_until = 0.0

        self.sel = 0
        self.preset_idx = PRESETS.index(args.preset) if args.preset in PRESETS else 0
        self.viz_enabled = not args.no_viz
        self.viz = audio_viz.AudioVisualizer() if self.viz_enabled else None
        self._accent = audio_viz.DEFAULT_PALETTE[0]
        self._last_viz = 0.0
        self._dirty = True

    def _c(self, code: str) -> str:
        return "" if self.no_color else code

    def _write(self, data: bytes) -> None:
        if not data:
            return
        mv = memoryview(data)
        sent = 0
        while sent < len(mv):
            try:
                n = os.write(sys.stdout.fileno(), mv[sent:])
                sent += n
            except OSError as exc:
                if exc.errno in (errno.EAGAIN, errno.EWOULDBLOCK, errno.EINTR):
                    time.sleep(0.005)
                    continue
                break

    def _parse_keys(self, data: bytes) -> list[str]:
        self._stdin_buf += data
        keys = []
        i = 0
        buf = self._stdin_buf
        while i < len(buf):
            b = buf[i]
            if b == 0x1B:
                if i + 1 >= len(buf):
                    break
                if buf[i + 1] in (ord("["), ord("O")):
                    if i + 2 >= len(buf):
                        break
                    code = buf[i + 2]
                    if code == ord("A"):
                        keys.append("UP")
                    elif code == ord("B"):
                        keys.append("DOWN")
                    elif code == ord("C"):
                        keys.append("RIGHT")
                    elif code == ord("D"):
                        keys.append("LEFT")
                    i += 3
                    continue
                keys.append("ESC")
                i += 1
                continue
            keys.append(chr(b))
            i += 1
        self._stdin_buf = buf[i:]
        return keys

    def _flush_esc(self) -> list[str]:
        if self._stdin_buf == b"\x1b":
            self._stdin_buf = b""
            return ["ESC"]
        return []

    def _fetch_thumb_palette(self) -> None:
        def worker() -> None:
            img = thumbnail_ascii.load_thumbnail_image(self.args.url)
            if img is not None:
                pal = audio_viz.extract_viz_palette(img)
                if pal:
                    self._accent = pal[0]
                    if self.viz is not None:
                        self.viz.set_palette(pal)
                    self._dirty = True

        threading.Thread(target=worker, daemon=True).start()

    def _run_separator_thread(self) -> None:
        if getattr(self.args, "stems_dir", None) and os.path.isdir(self.args.stems_dir):
            self._stems_dir = self.args.stems_dir
            self._sep_pct = 100
            self._sep_done = True
            self._dirty = True
            return
        cached = stem_separate.get_cached_stems_dir(self.args.url)
        if cached and not self.args.force_separate:
            self._stems_dir = cached
            self._sep_pct = 100
            self._sep_done = True
            self._dirty = True
            return

        sep_script = os.path.join(SCRIPT_DIR, "stem_separate.py")
        cmd = [sys.executable, sep_script, self.args.url, "--title", self.title]
        if self.args.force_separate:
            cmd.append("--force")

        try:
            proc = subprocess.Popen(
                cmd,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
            )
            self._sep_proc = proc
            assert proc.stdout is not None
            for line in proc.stdout:
                line = line.strip()
                if line.startswith("STAGE "):
                    self._sep_stage = line[6:]
                elif line.startswith("PROGRESS "):
                    try:
                        self._sep_pct = int(line[9:])
                    except ValueError:
                        pass
                elif line.startswith(("DONE ", "CACHED ")):
                    self._stems_dir = line.split(" ", 1)[1].strip()
                    self._sep_pct = 100
                elif line.startswith("ERROR "):
                    self._sep_err = line[6:]
                self._dirty = True
            rc = proc.wait()
            if rc != 0 and not self._sep_err:
                self._sep_err = f"Stem separation failed (exit {rc})."
        except Exception as exc:
            self._sep_err = str(exc)
        finally:
            self._sep_proc = None
            self._sep_done = True
            self._dirty = True

    def _send_cmd(self, cmd: str) -> None:
        proc = self._spatial_proc
        if proc is None or proc.stdin is None or proc.poll() is not None:
            return
        try:
            proc.stdin.write((cmd + "\n").encode("utf-8"))
            proc.stdin.flush()
        except OSError:
            pass

    def _start_spatial_playback(self) -> bool:
        if not os.path.isfile(SPATIAL_BIN):
            self._sep_err = "CUDA engine not compiled (run: make -C spatial)."
            return False
        if not shutil.which("paplay"):
            self._sep_err = "paplay not found (install pulseaudio-utils / pipewire-pulse)."
            return False

        try:
            sp_proc = subprocess.Popen(
                [SPATIAL_BIN, "--stems-dir", self._stems_dir, "--preset", self.args.preset],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            pa_proc = subprocess.Popen(
                [
                    "paplay",
                    "--raw",
                    "--rate=44100",
                    "--format=s16le",
                    "--channels=2",
                    "--client-name=tommyfi-spatial",
                ],
                stdin=sp_proc.stdout,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            # Let paplay own the pipe end so SIGPIPE propagates cleanly.
            if sp_proc.stdout is not None:
                sp_proc.stdout.close()
        except OSError as exc:
            self._sep_err = f"Failed to launch spatial engine: {exc}"
            return False

        self._spatial_proc = sp_proc
        self._paplay_proc = pa_proc

        def read_telemetry() -> None:
            assert sp_proc.stderr is not None
            for raw in sp_proc.stderr:
                line = raw.decode("utf-8", errors="replace").strip()
                if not line.startswith("{"):
                    continue
                try:
                    data = json.loads(line)
                except json.JSONDecodeError:
                    continue
                with self._lock:
                    self.state = data
                    self._dirty = True

        threading.Thread(target=read_telemetry, daemon=True).start()
        return True

    def _stop_beat(self, close_spatial: bool = True) -> None:
        if close_spatial and self._spatial_proc is not None:
            self._send_cmd("BEAT_CLOSE")
        if self._beat_proc is not None:
            try:
                if self._beat_proc.stdin is not None:
                    self._beat_proc.stdin.write(b"QUIT\n")
                    self._beat_proc.stdin.flush()
                    self._beat_proc.stdin.close()
            except OSError:
                pass
            try:
                self._beat_proc.terminate()
                self._beat_proc.wait(timeout=0.5)
            except (OSError, subprocess.TimeoutExpired):
                try:
                    self._beat_proc.kill()
                except OSError:
                    pass
            self._beat_proc = None
        if self._beat_fifo:
            try:
                os.remove(self._beat_fifo)
            except OSError:
                pass
            self._beat_fifo = ""
        self._beat_name = ""
        self._beat_playing = False
        self._beat_flt = 0.0
        with self._lock:
            self.state["beat"] = {"active": False, "az": 0.0, "dist": 1.25, "gain": 0.90, "muted": False}
        self._dirty = True

    def _send_beat_cmd(self, cmd: str) -> None:
        proc = self._beat_proc
        if proc is None or proc.stdin is None or proc.poll() is not None:
            return
        try:
            proc.stdin.write((cmd + "\n").encode("utf-8"))
            proc.stdin.flush()
        except OSError:
            pass

    def _list_beat_choices(self) -> list[tuple[str, str, str]]:
        choices: list[tuple[str, str, str]] = []
        if self._beat_name:
            choices.append(("stop", "Stop / Clear Live Beat", ""))
        if os.path.isdir(BEATS_SAVE_DIR):
            for fn in sorted(os.listdir(BEATS_SAVE_DIR)):
                if fn.endswith(".json"):
                    choices.append(("json", f"{fn[:-5]}  [SAVED]", os.path.join(BEATS_SAVE_DIR, fn)))
        for kit in BEAT_KITS:
            choices.append(("kit", f"{kit}  [KIT]", kit))
        return choices

    def _set_beat_status(self, msg: str, dur: float = 3.0) -> None:
        self._beat_status = msg
        self._beat_status_until = time.monotonic() + dur
        self._dirty = True

    def _load_beat_choice(self, kind: str, label: str, payload: str) -> None:
        if kind == "stop":
            self._stop_beat(close_spatial=True)
            self._set_beat_status("Live beat stopped")
            return
        if not os.path.isfile(BEATS_BIN):
            self._set_beat_status("Beat engine missing (run: make -C beats)")
            return
        if self._spatial_proc is None:
            return

        # Tear down previous beat pipe cleanly
        self._stop_beat(close_spatial=True)

        self._beat_fifo_seq += 1
        fifo_path = f"/tmp/tommyfi_beat_{os.getpid()}_{self._beat_fifo_seq}.fifo"
        try:
            os.mkfifo(fifo_path, 0o600)
        except OSError as exc:
            self._set_beat_status(f"FIFO error: {exc}")
            return

        # Open read end non-blockingly in spatializer FIRST so write end won't block!
        self._send_cmd(f"BEAT_OPEN {fifo_path}")
        time.sleep(0.06)

        init_kit = payload if kind == "kit" else "empty"
        json_data = None
        if kind == "json":
            try:
                with open(payload, "r", encoding="utf-8") as f:
                    json_data = json.load(f)
            except Exception as exc:
                self._set_beat_status(f"Bad beat JSON: {exc}")
                try:
                    os.remove(fifo_path)
                except OSError:
                    pass
                return

        try:
            fifo_w = open(fifo_path, "wb", buffering=0)
            proc = subprocess.Popen(
                [BEATS_BIN, "--kit", init_kit, "--autoplay"],
                stdin=subprocess.PIPE,
                stdout=fifo_w,
                stderr=subprocess.DEVNULL,
                bufsize=0,
            )
            fifo_w.close()
        except OSError as exc:
            self._set_beat_status(f"Failed to start beat: {exc}")
            try:
                os.remove(fifo_path)
            except OSError:
                pass
            return

        self._beat_proc = proc
        self._beat_fifo = fifo_path
        self._beat_name = label.split("  [", 1)[0]
        self._beat_playing = True
        self._beat_flt = 0.0

        # Replay saved JSON pattern straight into tommyfi_beats stdin!
        if json_data is not None:
            for k, cmd in (
                ("bpm", "BPM"), ("swing", "SWING"), ("mvol", "MVOL"),
                ("mdrv", "MDRV"), ("rev", "REV"), ("dly", "DLY"), ("dly_div", "DLY_DIV"),
            ):
                if k in json_data:
                    self._send_beat_cmd(f"{cmd} {json_data[k]}")
            self._beat_bpm = int(round(float(json_data.get("bpm", 124))))
            for ti, tr in enumerate(json_data.get("tracks", [])[:8]):
                if "snd" in tr:
                    self._send_beat_cmd(f"SOUND {ti} {tr['snd']}")
                for pk in ("vol", "pan", "pitch", "decay", "drive", "tone", "rev", "dly"):
                    if pk in tr:
                        self._send_beat_cmd(f"TR {ti} {pk} {tr[pk]}")
                for si, st_item in enumerate(tr.get("steps", [])[:16]):
                    if isinstance(st_item, list) and len(st_item) >= 3:
                        self._send_beat_cmd(f"STEP {ti} {si} {int(st_item[0])} {int(st_item[1])} {int(st_item[2])}")
        else:
            default_bpms = {
                "trap_808": 140, "acid_303": 128, "psy_goa": 138,
                "boom_bap": 92, "dnb_roller": 174, "house_4x4": 124, "indian_fusion": 110,
            }
            self._beat_bpm = default_bpms.get(payload, 128)

        with self._lock:
            self.state["beat"] = {"active": True, "az": 0.0, "dist": 1.25, "gain": 0.90, "muted": False}
        self._set_beat_status(f"3D Beat ON: {self._beat_name} ({self._beat_bpm} BPM) — press [d] to swap drums!")

    def _stop_procs(self) -> None:
        self._stop_beat(close_spatial=False)
        if self._sep_proc is not None and self._sep_proc.poll() is None:
            try:
                self._sep_proc.terminate()
                self._sep_proc.wait(timeout=1.0)
            except (OSError, subprocess.TimeoutExpired):
                try:
                    self._sep_proc.kill()
                except OSError:
                    pass
        if self._spatial_proc is not None:
            self._send_cmd("QUIT")
            try:
                self._spatial_proc.wait(timeout=0.5)
            except (OSError, subprocess.TimeoutExpired):
                try:
                    self._spatial_proc.kill()
                except OSError:
                    pass
            self._spatial_proc = None
        if self._paplay_proc is not None:
            if self._paplay_proc.poll() is None:
                try:
                    self._paplay_proc.terminate()
                    self._paplay_proc.wait(timeout=0.4)
                except (OSError, subprocess.TimeoutExpired):
                    try:
                        self._paplay_proc.kill()
                    except OSError:
                        pass
            self._paplay_proc = None

    def _render_separating(self) -> None:
        rows, cols = self.rows, self.cols
        ar, ag, ab = self._accent
        acc = self._c(f"\x1b[1;38;2;{ar};{ag};{ab}m")
        cy = self._c("\x1b[36m")
        dim = self._c("\x1b[2;37m")
        rst = self._c("\x1b[0m")

        box_w = min(64, max(30, cols - 4))
        inner_w = box_w - 4
        bar_w = max(10, inner_w - 6)
        filled = int(round((max(0, min(100, self._sep_pct)) / 100.0) * bar_w))
        bar = f"[{'━' * filled}{'─' * (bar_w - filled)}] {self._sep_pct:3d}%"

        lines = [
            ("acc", "CUDA 6-Stem Spatial Audio Engine"),
            ("dim", truncate_width(self.title, inner_w)),
            ("blank", ""),
            ("cy", truncate_width(self._sep_stage, inner_w)),
            ("acc", bar),
            ("blank", ""),
            ("dim", "Cached once per track • [q / Esc] Cancel"),
        ]
        total_h = len(lines) + 2
        top = max(1, (rows - total_h) // 2)
        left = max(1, (cols - box_w) // 2 + 1)

        buf = ["\x1b[?25l\x1b[0m\x1b[2J"]
        buf.append(f"\x1b[{top};{left}H{acc}╭{'─' * (box_w - 2)}╮{rst}")
        for i, (style, text) in enumerate(lines):
            r = top + 1 + i
            t = truncate_width(text, inner_w)
            pl = max(0, (inner_w - display_width(t)) // 2)
            pr = max(0, inner_w - display_width(t) - pl)
            col = acc if style == "acc" else (cy if style == "cy" else dim)
            buf.append(f"\x1b[{r};{left}H{acc}│{rst} {' ' * pl}{col}{t}{rst}{' ' * pr} {acc}│{rst}")
        buf.append(f"\x1b[{top + 1 + len(lines)};{left}H{acc}╰{'─' * (box_w - 2)}╯{rst}")
        self._write("".join(buf).encode("utf-8"))
        self._dirty = False

    def _build_radar_lines(self, st: dict, width: int, height: int) -> list[str]:
        width = max(19, width)
        height = max(9, height)
        if width % 2 == 0:
            width -= 1
        if height % 2 == 0:
            height -= 1

        cx = width // 2
        cy = height // 2
        rx = max(6.0, (width - 6) / 2.0)
        ry = max(3.0, (height - 2) / 2.0)

        grid = [[" " for _ in range(width)] for _ in range(height)]
        color_grid = [["" for _ in range(width)] for _ in range(height)]

        # Draw elliptical room boundary ring
        ring_col = self._c("\x1b[2;37m")
        for deg in range(0, 360, 4):
            rad = math.radians(deg)
            x = int(round(cx + math.sin(rad) * rx))
            y = int(round(cy - math.cos(rad) * ry))
            if 0 <= x < width and 0 <= y < height and grid[y][x] == " ":
                grid[y][x] = "·"
                color_grid[y][x] = ring_col

        # Crosshair hints & listener head
        grid[cy][cx] = "●"
        color_grid[cy][cx] = self._c("\x1b[1;97m")
        front_lbl = "FRONT"
        fx = max(0, cx - len(front_lbl) // 2)
        for i, ch in enumerate(front_lbl):
            if 0 <= fx + i < width:
                grid[0][fx + i] = ch
                color_grid[0][fx + i] = self._c("\x1b[2;36m")
        back_lbl = "BACK"
        bx = max(0, cx - len(back_lbl) // 2)
        for i, ch in enumerate(back_lbl):
            if 0 <= bx + i < width:
                grid[height - 1][bx + i] = ch
                color_grid[height - 1][bx + i] = self._c("\x1b[2;37m")
        if width > 4:
            grid[cy][0] = "L"
            grid[cy][width - 1] = "R"
            color_grid[cy][0] = self._c("\x1b[2;36m")
            color_grid[cy][width - 1] = self._c("\x1b[2;36m")

        # Plot each of the 6 stems at polar (azimuth, distance), nudging overlaps.
        solo = st.get("solo", -1)
        stems = st.get("stems", [])
        occupied: set[tuple[int, int]] = {(cx, cy)}
        draw_order = [i for i in range(min(6, len(stems))) if i != self.sel]
        if 0 <= self.sel < min(6, len(stems)):
            draw_order.append(self.sel)
        for idx in draw_order:
            sm = stems[idx]
            az = math.radians(float(sm.get("az", 0.0)))
            dist = max(0.6, min(3.2, float(sm.get("dist", 1.4))))
            r_norm = min(0.95, 0.25 + (dist - 0.6) / 2.6 * 0.70)
            x = int(round(cx + math.sin(az) * rx * r_norm))
            y = int(round(cy - math.cos(az) * ry * r_norm))
            x = max(1, min(width - 2, x))
            y = max(1, min(height - 2, y))
            if (x, y) in occupied:
                for dx in (2, -2, 3, -3, 1, -1):
                    nx = max(1, min(width - 2, x + dx))
                    if (nx, y) not in occupied:
                        x = nx
                        break
            occupied.add((x, y))
            muted = bool(sm.get("muted", False)) or (solo >= 0 and solo != idx)
            glyph = STEM_GLYPHS[idx]
            if idx == self.sel:
                col = self._c("\x1b[1;30;48;2;255;255;255m")
            elif muted:
                col = self._c("\x1b[2;37m")
                glyph = glyph.lower()
            else:
                col = self._c(STEM_COLORS[idx])
            grid[y][x] = glyph
            color_grid[y][x] = col

        # Plot live piped 7th 3D source: BEAT (@)
        beat = st.get("beat") or {}
        if beat.get("active"):
            az = math.radians(float(beat.get("az", 0.0)))
            dist = max(0.6, min(3.2, float(beat.get("dist", 1.25))))
            r_norm = min(0.95, 0.25 + (dist - 0.6) / 2.6 * 0.70)
            x = max(1, min(width - 2, int(round(cx + math.sin(az) * rx * r_norm))))
            y = max(1, min(height - 2, int(round(cy - math.cos(az) * ry * r_norm))))
            if (x, y) in occupied:
                for dx in (2, -2, 3, -3, 1, -1):
                    nx = max(1, min(width - 2, x + dx))
                    if (nx, y) not in occupied:
                        x = nx
                        break
            occupied.add((x, y))
            b_muted = bool(beat.get("muted", False)) or (solo >= 0 and solo != 6)
            if self.sel == 6:
                bcol = self._c("\x1b[1;30;48;2;255;130;230m")
            elif b_muted:
                bcol = self._c("\x1b[2;37m")
            else:
                bcol = self._c(BEAT_COLOR)
            grid[y][x] = BEAT_GLYPH
            color_grid[y][x] = bcol

        rst = self._c("\x1b[0m")
        lines = []
        for y in range(height):
            parts = []
            for x in range(width):
                cg = color_grid[y][x]
                ch = grid[y][x]
                if cg:
                    parts.append(f"{cg}{ch}{rst}")
                else:
                    parts.append(ch)
            lines.append("".join(parts))
        return lines

    def _render_stage(self) -> None:
        with self._lock:
            st = json.loads(json.dumps(self.state))

        rows, cols = self.rows, self.cols
        ar, ag, ab = self._accent
        acc = self._c(f"\x1b[38;2;{ar};{ag};{ab}m")
        acc_b = self._c(f"\x1b[1;38;2;{ar};{ag};{ab}m")
        dim = self._c("\x1b[2;37m")
        wh = self._c("\x1b[1;97m")
        cy = self._c("\x1b[36m")
        sel_bg = self._c("\x1b[1;97;48;2;36;48;60m")
        rst = self._c("\x1b[0m")

        buf = ["\x1b[?25l\x1b[0m"]

        # Header
        hdr = f" ♪ {self.title}  │  CUDA 3D Binaural Stage"
        buf.append(f"\x1b[1;1H\x1b[2K{acc_b}{truncate_width(hdr, cols)}{rst}")
        buf.append(f"\x1b[2;1H\x1b[2K{acc}{'─' * cols}{rst}")

        # Reserve bottom 3 rows for progress + 2 key hint lines, plus optional 3-row viz strip.
        viz_h = 3 if (self.viz_enabled and self.viz is not None and rows >= 20) else 0
        footer_h = 4  # divider + progress + 2 key hint lines
        main_start = 3
        main_end = max(main_start, rows - footer_h - viz_h)
        main_h = max(1, main_end - main_start + 1)

        side_by_side = cols >= 66 and main_h >= 9
        if side_by_side:
            right_w = 34
            radar_w = max(21, cols - right_w - 3)
            radar_h = min(13, main_h)
            radar_lines = self._build_radar_lines(st, radar_w, radar_h)
            radar_top = main_start + max(0, (main_h - len(radar_lines)) // 2)

            solo = st.get("solo", -1)
            right_lines = [f"{cy}Stems + Live Beat (m=Mute s=Solo){rst}"]
            for idx, sm in enumerate(st.get("stems", [])[:6]):
                az = float(sm.get("az", 0.0))
                dist = float(sm.get("dist", 1.4))
                gain = int(round(float(sm.get("gain", 1.0)) * 100))
                muted = bool(sm.get("muted", False))
                flag = "S" if solo == idx else ("M" if muted else " ")
                txt = f"{'▸' if idx == self.sel else ' '} [{STEM_GLYPHS[idx]}] {STEM_LABELS[idx]:<6} {az:+4.0f}° {dist:.1f}m {gain:3d}% {flag}"
                if idx == self.sel:
                    right_lines.append(f"{sel_bg}{txt}{rst}")
                elif muted or (solo >= 0 and solo != idx):
                    right_lines.append(f"{dim}{txt}{rst}")
                else:
                    right_lines.append(f"{self._c(STEM_COLORS[idx])}{txt}{rst}")
            # 7th row: Live Piped Beat!
            beat = st.get("beat") or {}
            b_act = bool(beat.get("active"))
            if b_act:
                baz = float(beat.get("az", 0.0))
                bdist = float(beat.get("dist", 1.25))
                bgain = int(round(float(beat.get("gain", 0.90)) * 100))
                bm = bool(beat.get("muted", False))
                bflag = "S" if solo == 6 else ("M" if bm else ("P" if not self._beat_playing else " "))
                btxt = f"{'▸' if self.sel == 6 else ' '} [{BEAT_GLYPH}] Beat   {baz:+4.0f}° {bdist:.1f}m {bgain:3d}% {bflag}"
            else:
                btxt = f"{'▸' if self.sel == 6 else ' '} [{BEAT_GLYPH}] Beat   [press b to load]"
            if self.sel == 6:
                right_lines.append(f"{sel_bg}{btxt}{rst}")
            elif b_act and not (bool(beat.get("muted")) or (solo >= 0 and solo != 6)):
                right_lines.append(f"{self._c(BEAT_COLOR)}{btxt}{rst}")
            else:
                right_lines.append(f"{dim}{btxt}{rst}")

            right_lines.append("")
            right_lines.append(f"{wh}Preset:{rst} {cy}{st.get('preset','studio')}{rst}   {wh}Room:{rst} {int(round(st.get('room',0.2)*100))}%")
            beat_info = f"{self._beat_name} {self._beat_bpm}BPM" if b_act else "none"
            right_lines.append(f"{wh}Orbit:{rst}  {acc_b + 'ON' + rst if st.get('orbit') else dim + 'OFF' + rst}   {wh}Beat:{rst} {cy}{truncate_width(beat_info, 16)}{rst}")
            right_top = main_start + max(0, (main_h - len(right_lines)) // 2)

            for r in range(main_start, main_end + 1):
                buf.append(f"\x1b[{r};1H\x1b[2K")
                ri = r - radar_top
                if 0 <= ri < len(radar_lines):
                    buf.append(f"\x1b[{r};2H{radar_lines[ri]}")
                buf.append(f"\x1b[{r};{radar_w + 2}H{dim}│{rst}")
                li = r - right_top
                if 0 <= li < len(right_lines):
                    buf.append(f"\x1b[{r};{radar_w + 4}H{right_lines[li]}")
        else:
            # Compact stacked layout for narrow terminals
            solo = st.get("solo", -1)
            for r in range(main_start, main_end + 1):
                buf.append(f"\x1b[{r};1H\x1b[2K")
            info = [
                f"Preset: {st.get('preset','studio')} | Room: {int(round(st.get('room',0.2)*100))}% | Orbit: {'ON' if st.get('orbit') else 'OFF'}"
            ]
            for idx, sm in enumerate(st.get("stems", [])[:6]):
                az = float(sm.get("az", 0.0))
                dist = float(sm.get("dist", 1.4))
                gain = int(round(float(sm.get("gain", 1.0)) * 100))
                flag = "S" if solo == idx else ("M" if sm.get("muted") else " ")
                mark = "▸" if idx == self.sel else " "
                info.append(f"{mark} [{STEM_GLYPHS[idx]}] {STEM_LABELS[idx]:<6} {az:+4.0f}° {dist:.1f}m {gain:3d}% {flag}")
            for i, line in enumerate(info[:main_h]):
                buf.append(f"\x1b[{main_start + i};2H{truncate_width(line, cols - 2)}")

        # Optional live visualizer strip
        if viz_h > 0 and self.viz is not None:
            viz_start = main_end + 1
            vlines = self.viz.render_lines(
                max_cols=cols,
                num_rows=viz_h,
                paused=bool(st.get("paused", False)),
                no_color=self.no_color,
            )
            for i, vl in enumerate(vlines):
                buf.append(f"\x1b[{viz_start + i};1H\x1b[2K{vl}")
            self._last_viz = time.monotonic()

        # Footer
        f_div = rows - 3
        f_prog = rows - 2
        f_k1 = rows - 1
        f_k2 = rows

        buf.append(f"\x1b[{f_div};1H\x1b[2K{acc}{'─' * cols}{rst}")
        pos = float(st.get("pos", 0.0))
        dur = float(st.get("dur", 0.0))
        paused = bool(st.get("paused", False))
        vol = int(round(float(st.get("vol", 0.92)) * 100))
        pct = int(round((pos / dur) * 100)) if dur > 0 else 0
        left = f" {'⏸' if paused else '▶'} {fmt_time(pos)} / {fmt_time(dur)} "
        right = f" {pct:3d}%  Vol:{vol:3d}%  CUDA"
        bar_space = cols - display_width(left) - display_width(right) - 2
        if bar_space >= 8:
            bw = min(38, bar_space)
            filled = max(0, min(bw, int(round((pct / 100.0) * bw))))
            prog = f"{left}[{'━' * filled}{'─' * (bw - filled)}]{right}"
        else:
            prog = truncate_width(f"{left}{pct:3d}% {vol:3d}%", cols)
        buf.append(f"\x1b[{f_prog};1H\x1b[2K{wh}{prog}{rst}")

        k1 = " [↑/↓] Stem/Beat  [←/→] Rotate  [w/e] Dist  [+/-] Gain  [m] Mute  [s] Solo  [o] Orbit"
        if self._beat_status and time.monotonic() < self._beat_status_until:
            k2 = f" {self._beat_status}"
            k2_style = acc_b
        else:
            k2 = " [b] Load Beat  [d] Swap Drums  [t] Beat Play  [{/}] BPM  [f/F] Filter  [p] Preset  [q] Back"
            k2_style = dim
        buf.append(f"\x1b[{f_k1};1H\x1b[2K{dim}{truncate_width(k1, cols)}{rst}")
        buf.append(f"\x1b[{f_k2};1H\x1b[2K{k2_style}{truncate_width(k2, cols)}{rst}")

        if self._beat_modal:
            self._render_beat_modal(buf, rows, cols)

        self._write("".join(buf).encode("utf-8"))
        self._dirty = False

    def _render_beat_modal(self, buf: list[str], rows: int, cols: int) -> None:
        rst = self._c("\x1b[0m")
        bdr = self._c(BEAT_COLOR)
        mbg = self._c("\x1b[48;2;20;22;34m")
        sel_s = self._c("\x1b[1;97;48;2;68;34;76m")
        dim = self._c("\x1b[2;37m")
        mw = min(56, max(32, cols - 6))
        mh = min(15, max(8, rows - 5))
        x0 = max(1, (cols - mw) // 2 + 1)
        y0 = max(1, (rows - mh) // 2 + 1)
        items = self._beat_choices
        lh = mh - 3
        if self._beat_sel < self._beat_scroll:
            self._beat_scroll = self._beat_sel
        elif self._beat_sel >= self._beat_scroll + lh:
            self._beat_scroll = self._beat_sel - lh + 1

        buf.append(f"\x1b[{y0};{x0}H{mbg}{bdr}╭{'─' * (mw - 2)}╮{rst}")
        buf.append(f"\x1b[{y0};{x0 + 2}H{mbg}{bdr} Load Beat into 3D Stage {rst}")
        for i in range(lh):
            ry = y0 + 1 + i
            buf.append(f"\x1b[{ry};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
            idx = self._beat_scroll + i
            if idx < len(items):
                _, lbl, _ = items[idx]
                txt = truncate_width(f" {'▸ ' if idx == self._beat_sel else '  '}{lbl}", mw - 4).ljust(mw - 4)
                st_s = sel_s if idx == self._beat_sel else mbg
                buf.append(f"\x1b[{ry};{x0 + 2}H{st_s}{txt}{rst}")
        fy = y0 + mh - 2
        buf.append(f"\x1b[{fy};{x0}H{mbg}{bdr}│{' ' * (mw - 2)}│{rst}")
        buf.append(f"\x1b[{fy};{x0 + 2}H{mbg}{dim}{truncate_width('[↑/↓] Pick  [Enter] Load Live  [Esc/b] Close', mw - 4)}{rst}")
        buf.append(f"\x1b[{y0 + mh - 1};{x0}H{mbg}{bdr}╰{'─' * (mw - 2)}╯{rst}")

    def _handle_key(self, key: str) -> None:
        if self._beat_modal:
            if key in ("ESC", "q", "Q", "b", "B"):
                self._beat_modal = False
                self._write(b"\x1b[0m\x1b[2J")
                self._dirty = True
                return
            if key == "UP" and self._beat_choices:
                self._beat_sel = (self._beat_sel - 1) % len(self._beat_choices)
                self._dirty = True
                return
            if key == "DOWN" and self._beat_choices:
                self._beat_sel = (self._beat_sel + 1) % len(self._beat_choices)
                self._dirty = True
                return
            if key in ("\r", "\n") and self._beat_choices:
                k, lbl, pay = self._beat_choices[self._beat_sel]
                self._beat_modal = False
                self._write(b"\x1b[0m\x1b[2J")
                self._load_beat_choice(k, lbl, pay)
                self._dirty = True
                return
            return

        if key in ("\x03", "q", "Q", "ESC"):
            self.running = False
            return
        if self._spatial_proc is None:
            return

        with self._lock:
            st = self.state
            stems = st.get("stems", [])
            beat = st.get("beat") or {"active": False, "az": 0.0, "dist": 1.25, "gain": 0.90, "muted": False}
            sm = stems[self.sel] if 0 <= self.sel < len(stems) else None
            is_beat = (self.sel == 6)

        if key in ("b", "B"):
            self._beat_choices = self._list_beat_choices()
            self._beat_sel = 0
            self._beat_scroll = 0
            self._beat_modal = True
            self._dirty = True
        elif key in ("d", "D"):
            # Instant DJ Drum-Swap: mute song drums <-> unmute live beat!
            if not beat.get("active"):
                self._beat_choices = self._list_beat_choices()
                if self._beat_choices:
                    first_k, first_l, first_p = self._beat_choices[0]
                    self._load_beat_choice(first_k, first_l, first_p)
                self._send_cmd("MUTE 1 1")
                self._set_beat_status("DRUM SWAP: song drums MUTED · live beat ON!")
            else:
                drums_muted = bool(stems[1].get("muted")) if len(stems) > 1 else False
                if drums_muted:
                    self._send_cmd("MUTE 1 0")
                    self._send_cmd("MUTE 6 1")
                    self._set_beat_status("DRUM SWAP: back to original song drums")
                else:
                    self._send_cmd("MUTE 1 1")
                    self._send_cmd("MUTE 6 0")
                    self._set_beat_status("DRUM SWAP: song drums MUTED · live beat ON!")
        elif key in ("t", "T") and self._beat_proc is not None:
            self._beat_playing = not self._beat_playing
            self._send_beat_cmd("TOGGLE")
            self._set_beat_status(f"Beat {'PLAYING' if self._beat_playing else 'PAUSED'}")
        elif key == "{" and self._beat_proc is not None:
            self._beat_bpm = max(50, self._beat_bpm - 2)
            self._send_beat_cmd(f"BPM {self._beat_bpm}")
            self._set_beat_status(f"Beat BPM: {self._beat_bpm}")
        elif key == "}" and self._beat_proc is not None:
            self._beat_bpm = min(200, self._beat_bpm + 2)
            self._send_beat_cmd(f"BPM {self._beat_bpm}")
            self._set_beat_status(f"Beat BPM: {self._beat_bpm}")
        elif key == "f" and self._beat_proc is not None:
            self._beat_flt = max(-1.0, round(self._beat_flt - 0.12, 2))
            self._send_beat_cmd(f"MFLT {self._beat_flt}")
            self._set_beat_status(f"Beat DJ Filter: {int(self._beat_flt * 100):+d}%")
        elif key == "F" and self._beat_proc is not None:
            self._beat_flt = min(1.0, round(self._beat_flt + 0.12, 2))
            self._send_beat_cmd(f"MFLT {self._beat_flt}")
            self._set_beat_status(f"Beat DJ Filter: {int(self._beat_flt * 100):+d}%")
        elif key == "g" and self._beat_proc is not None:
            self._beat_flt = 0.0
            self._send_beat_cmd("MFLT 0.0")
            self._set_beat_status("Beat DJ Filter: OFF")
        elif key == "UP":
            self.sel = (self.sel - 1) % 7
            self._dirty = True
        elif key == "DOWN":
            self.sel = (self.sel + 1) % 7
            self._dirty = True
        elif key == "LEFT":
            if is_beat and beat.get("active"):
                self._send_cmd(f"POS 6 {float(beat['az']) - 10.0:.1f} {float(beat['dist']):.2f}")
            elif sm is not None:
                self._send_cmd(f"POS {self.sel} {float(sm['az']) - 10.0:.1f} {float(sm['dist']):.2f} {float(sm['elev']):.1f}")
        elif key == "RIGHT":
            if is_beat and beat.get("active"):
                self._send_cmd(f"POS 6 {float(beat['az']) + 10.0:.1f} {float(beat['dist']):.2f}")
            elif sm is not None:
                self._send_cmd(f"POS {self.sel} {float(sm['az']) + 10.0:.1f} {float(sm['dist']):.2f} {float(sm['elev']):.1f}")
        elif key == "w":
            if is_beat and beat.get("active"):
                self._send_cmd(f"POS 6 {float(beat['az']):.1f} {max(0.6, float(beat['dist']) - 0.25):.2f}")
            elif sm is not None:
                self._send_cmd(f"POS {self.sel} {float(sm['az']):.1f} {max(0.6, float(sm['dist']) - 0.25):.2f} {float(sm['elev']):.1f}")
        elif key == "e":
            if is_beat and beat.get("active"):
                self._send_cmd(f"POS 6 {float(beat['az']):.1f} {min(4.0, float(beat['dist']) + 0.25):.2f}")
            elif sm is not None:
                self._send_cmd(f"POS {self.sel} {float(sm['az']):.1f} {min(4.0, float(sm['dist']) + 0.25):.2f} {float(sm['elev']):.1f}")
        elif key in ("+", "="):
            if is_beat and beat.get("active"):
                self._send_cmd(f"GAIN 6 {min(2.0, float(beat['gain']) + 0.1):.2f}")
            elif sm is not None:
                self._send_cmd(f"GAIN {self.sel} {min(2.0, float(sm['gain']) + 0.1):.2f}")
        elif key in ("-", "_"):
            if is_beat and beat.get("active"):
                self._send_cmd(f"GAIN 6 {max(0.0, float(beat['gain']) - 0.1):.2f}")
            elif sm is not None:
                self._send_cmd(f"GAIN {self.sel} {max(0.0, float(sm['gain']) - 0.1):.2f}")
        elif key in ("m", "M"):
            if is_beat and beat.get("active"):
                self._send_cmd(f"MUTE 6 {0 if beat.get('muted') else 1}")
            elif sm is not None:
                self._send_cmd(f"MUTE {self.sel} {0 if sm.get('muted') else 1}")
        elif key in ("s", "S"):
            cur_solo = int(st.get("solo", -1))
            self._send_cmd(f"SOLO {-1 if cur_solo == self.sel else self.sel}")
        elif key in ("p", "P"):
            self.preset_idx = (self.preset_idx + 1) % len(PRESETS)
            self._send_cmd(f"PRESET {PRESETS[self.preset_idx]}")
        elif key == "r":
            self._send_cmd(f"ROOM {max(0.0, float(st.get('room', 0.2)) - 0.05):.2f}")
        elif key == "R":
            self._send_cmd(f"ROOM {min(1.0, float(st.get('room', 0.2)) + 0.05):.2f}")
        elif key in ("o", "O"):
            self._send_cmd(f"ORBIT {0 if st.get('orbit') else 1}")
        elif key == " ":
            self._send_cmd("TOGGLE")
        elif key == "[":
            self._send_cmd("SEEKREL -10")
        elif key == "]":
            self._send_cmd("SEEKREL 10")
        elif key == "9":
            self._send_cmd(f"VOL {max(0.0, float(st.get('vol', 0.92)) - 0.05):.2f}")
        elif key == "0":
            self._send_cmd(f"VOL {min(1.5, float(st.get('vol', 0.92)) + 0.05):.2f}")
        elif key in ("v", "V") and self.viz is not None:
            self.viz_enabled = not self.viz_enabled
            self._write(b"\x1b[0m\x1b[2J")
            self._dirty = True

    def run(self) -> int:
        stdin_fd = sys.stdin.fileno()
        old_termios = termios.tcgetattr(stdin_fd)

        def on_winch(_s, _f):
            self.resized = True

        prev_winch = signal.signal(signal.SIGWINCH, on_winch)
        try:
            tty.setcbreak(stdin_fd)
            self._write(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l")
            self._fetch_thumb_palette()
            threading.Thread(target=self._run_separator_thread, daemon=True).start()

            started_playback = False
            while self.running:
                if self.resized:
                    self.resized = False
                    self.rows, self.cols = get_term_size()
                    self._write(b"\x1b[0m\x1b[2J")
                    self._dirty = True

                if self._sep_done and not started_playback:
                    if self._sep_err:
                        break
                    if not self._start_spatial_playback():
                        break
                    if self.viz is not None:
                        self.viz.start()
                    started_playback = True
                    self._write(b"\x1b[0m\x1b[2J")
                    self._dirty = True

                if started_playback and self._spatial_proc is not None and self._spatial_proc.poll() is not None:
                    break

                if not started_playback:
                    if self._dirty:
                        self._render_separating()
                else:
                    now = time.monotonic()
                    if self._dirty or (self.viz_enabled and self.viz is not None and now - self._last_viz >= 0.04):
                        self._render_stage()

                try:
                    ready, _, _ = select.select([stdin_fd], [], [], 0.04)
                except InterruptedError:
                    continue

                if stdin_fd in ready:
                    try:
                        raw = os.read(stdin_fd, 64)
                    except OSError:
                        raw = b""
                    keys = self._parse_keys(raw)
                else:
                    keys = self._flush_esc()

                for k in keys:
                    self._handle_key(k)
                    if not self.running:
                        break
        finally:
            signal.signal(signal.SIGWINCH, prev_winch)
            self._stop_procs()
            if self.viz is not None:
                self.viz.stop()
            self._write(b"\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
            termios.tcsetattr(stdin_fd, termios.TCSADRAIN, old_termios)

        if self._sep_err:
            print(f"Spatial Audio Error: {self._sep_err}", file=sys.stderr)
            return 1
        return 0


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="tommyfi CUDA 3D Binaural Spatial Audio Stage")
    p.add_argument("--title", required=True)
    p.add_argument("--url", required=True)
    p.add_argument("--preset", choices=PRESETS, default="studio")
    p.add_argument("--stems-dir", default="", help="Use an existing 6-stem directory directly")
    p.add_argument("--force-separate", action="store_true")
    p.add_argument("--no-viz", action="store_true")
    return p.parse_args()


def main() -> int:
    return SpatialStageUI(parse_args()).run()


if __name__ == "__main__":
    raise SystemExit(main())
