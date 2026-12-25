#!/usr/bin/env python3
"""Split-screen terminal UI for tommyfi playback.

Displays the track's thumbnail as centered ASCII art in the upper pane while
pinning song details, EQ profile, live mpv progress (via JSON IPC), and key
controls to the bottom rows.
"""

import argparse
import errno
import json
import os
import re
import select
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import termios
import threading
import time
import tty
import unicodedata

import audio_viz
import thumbnail_ascii

PANEL_HEIGHT = 5  # 1 divider + 4 info/control rows
MIN_ART_ROWS = 3
VIZ_ROWS_FULL = 4
VIZ_ROWS_COMPACT = 2

_CTRL_RE = re.compile(r"[\x00-\x1f\x7f-\x9f]+")
_ANSI_RE = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")


def sanitize_text(text: str) -> str:
    """Strip control characters and newlines from display text."""
    return _CTRL_RE.sub(" ", text).strip()


def char_width(ch: str) -> int:
    if unicodedata.combining(ch):
        return 0
    if unicodedata.east_asian_width(ch) in ("W", "F"):
        return 2
    return 1


def display_width(text: str) -> int:
    return sum(char_width(ch) for ch in text)


def visible_len(ansi_text: str) -> int:
    return display_width(_ANSI_RE.sub("", ansi_text))


def truncate_width(text: str, max_width: int) -> str:
    if max_width <= 0:
        return ""
    if display_width(text) <= max_width:
        return text
    if max_width == 1:
        return "…"
    out = []
    w = 0
    target = max_width - 1
    for ch in text:
        cw = char_width(ch)
        if w + cw > target:
            break
        out.append(ch)
        w += cw
    return "".join(out) + "…"


def fmt_time(seconds) -> str:
    if seconds is None:
        return "--:--"
    try:
        total = max(0, int(seconds))
    except (TypeError, ValueError):
        return "--:--"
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


def write_reason(reason_file: str, reason: str) -> None:
    if not reason_file:
        return
    try:
        with open(reason_file, "w", encoding="utf-8") as f:
            f.write(reason)
    except OSError:
        pass


def norm_search(text: str) -> str:
    return "".join(ch.lower() for ch in text if ch.isalnum())


def load_favourites_list(fav_db: str) -> list[tuple[str, str]]:
    items: list[tuple[str, str]] = []
    if not fav_db or not os.path.isfile(fav_db):
        return items
    try:
        with open(fav_db, "r", encoding="utf-8", errors="replace") as f:
            for line in f:
                line = line.rstrip("\r\n")
                parts = line.split(";", 2)
                if len(parts) == 3 and parts[1] and parts[2]:
                    items.append((parts[1], parts[2]))
    except OSError:
        pass
    return items


def list_playlists(pl_dir: str) -> list[tuple[str, str, int]]:
    out: list[tuple[str, str, int]] = []
    if not pl_dir or not os.path.isdir(pl_dir):
        return out
    try:
        entries = sorted(os.listdir(pl_dir), key=lambda s: s.lower())
    except OSError:
        return out
    for name in entries:
        if not name.endswith(".csv"):
            continue
        path = os.path.join(pl_dir, name)
        if not os.path.isfile(path):
            continue
        tracks = load_favourites_list(path)
        out.append((name[:-4], path, len(tracks)))
    return out


def sanitize_tsv(text: str) -> str:
    return text.replace("\t", " ").replace("\r", "").replace("\n", "")


def write_action(action_file: str, action: str) -> None:
    if not action_file:
        return
    try:
        with open(action_file, "w", encoding="utf-8") as f:
            f.write(action)
    except OSError:
        pass


class MpvClient:
    """Thin JSON IPC client for mpv's Unix domain socket."""

    def __init__(self, sock_path: str) -> None:
        self.sock_path = sock_path
        self.sock: socket.socket | None = None
        self._buf = b""
        self._req_id = 1
        self.last_connect_attempt = 0.0

    def try_connect(self) -> bool:
        if self.sock is not None:
            return True
        now = time.monotonic()
        if now - self.last_connect_attempt < 0.1:
            return False
        self.last_connect_attempt = now
        if not os.path.exists(self.sock_path):
            return False
        s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        s.setblocking(False)
        try:
            s.connect(self.sock_path)
        except OSError:
            s.close()
            return False
        self.sock = s
        for obs_id, prop in (
            (1, "time-pos"),
            (2, "duration"),
            (3, "pause"),
            (4, "volume"),
            (5, "mute"),
            (6, "paused-for-cache"),
        ):
            self.send(["observe_property", obs_id, prop])
        return True

    def send(self, command: list) -> bool:
        if self.sock is None:
            return False
        payload = json.dumps({"command": command, "request_id": self._req_id}).encode("utf-8") + b"\n"
        self._req_id += 1
        try:
            self.sock.sendall(payload)
            return True
        except OSError:
            self.close()
            return False

    def poll_events(self) -> list[dict]:
        if self.sock is None:
            return []
        while True:
            try:
                chunk = self.sock.recv(8192)
                if not chunk:
                    self.close()
                    break
                self._buf += chunk
            except OSError as exc:
                if exc.errno in (errno.EAGAIN, errno.EWOULDBLOCK):
                    break
                self.close()
                break
        events = []
        while b"\n" in self._buf:
            line, self._buf = self._buf.split(b"\n", 1)
            if not line:
                continue
            try:
                events.append(json.loads(line.decode("utf-8", errors="replace")))
            except json.JSONDecodeError:
                continue
        return events

    def close(self) -> None:
        if self.sock is not None:
            try:
                self.sock.close()
            except OSError:
                pass
            self.sock = None
        self._buf = b""


class PlayerUI:
    def __init__(self, args: argparse.Namespace) -> None:
        self.args = args
        self.title = sanitize_text(args.title) or "Unknown Title"
        self.eq_name = sanitize_text(args.eq) or "off"
        self.context = sanitize_text(args.context) if args.context else ""
        self.rows, self.cols = get_term_size()
        self.resized = False

        mode = args.thumb_mode
        if os.environ.get("NO_COLOR") and mode in ("blocks", "color"):
            mode = "ascii"
        self.thumb_mode = mode
        self.thumb_source = args.thumb_source or args.url
        self._thumb_lock = threading.Lock()
        self._thumb_img = None
        self._thumb_status = "disabled" if args.no_thumb else "loading"
        self._art_dirty = True

        self.viz_enabled = not args.no_viz
        self.no_color = bool(os.environ.get("NO_COLOR"))
        self.viz = audio_viz.AudioVisualizer() if self.viz_enabled else None
        self._accent_rgb = audio_viz.DEFAULT_PALETTE[0]
        self._last_viz_render = 0.0

        self.state = {
            "time_pos": None,
            "duration": None,
            "pause": False,
            "volume": 100.0,
            "mute": False,
            "buffering": False,
            "status_note": "Connecting...",
        }
        self._panel_dirty = True
        self._stdin_buf = b""

        # Mini-search overlay state (runs while audio keeps playing)
        self._search_open = False
        self._search_mode = "input"  # input | results | yt_prompt | yt_loading | playlists | pl_tracks
        self._search_query = ""
        self._search_header = ""
        self._search_items: list[dict] = []
        self._search_sel = 0
        self._search_scroll = 0
        self._search_pl_name = ""
        self._search_lock = threading.Lock()
        self._search_gen = 0
        self._search_dirty = False
        self._pending_stop = None  # tuple(reason, action_str | None)

    def _start_thumb_fetch(self) -> None:
        if self.args.no_thumb:
            return

        def worker() -> None:
            img = thumbnail_ascii.load_thumbnail_image(self.thumb_source)
            palette = audio_viz.extract_viz_palette(img) if img is not None else None
            with self._thumb_lock:
                self._thumb_img = img
                self._thumb_status = "ready" if img is not None else "unavailable"
                if palette:
                    self._accent_rgb = palette[0]
                    if self.viz is not None:
                        self.viz.set_palette(palette)
                self._art_dirty = True
                self._panel_dirty = True

        t = threading.Thread(target=worker, daemon=True)
        t.start()

    def _viz_rows(self) -> int:
        if not self.viz_enabled or self.viz is None:
            return 0
        if self.rows >= 14:
            return VIZ_ROWS_FULL
        if self.rows >= 11:
            return VIZ_ROWS_COMPACT
        return 0

    def _art_rows(self) -> int:
        ar = self.rows - PANEL_HEIGHT - self._viz_rows()
        return ar if ar >= MIN_ART_ROWS else 0

    def _viz_start_row(self) -> int:
        return self._panel_start_row() - self._viz_rows()

    def _panel_start_row(self) -> int:
        return max(1, self.rows - PANEL_HEIGHT + 1)

    def _write_stdout(self, data: bytes) -> None:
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

    def render_art(self) -> None:
        art_rows = self._art_rows()
        cols = self.cols
        with self._thumb_lock:
            img = self._thumb_img
            status = self._thumb_status
            self._art_dirty = False

        if art_rows <= 0:
            return

        rendered: list[str] = []
        if img is not None:
            # Leave a 1-row top/bottom margin when there's plenty of room.
            pad_y = 1 if art_rows >= 10 else 0
            pad_x = 2 if cols >= 20 else 0
            rendered = thumbnail_ascii.render_image_lines(
                img,
                max_cols=max(1, cols - pad_x * 2),
                max_rows=max(1, art_rows - pad_y * 2),
                mode=self.thumb_mode,
            )
        elif status == "loading":
            rendered = ["\x1b[2;32m♪ Loading thumbnail...\x1b[0m"]
        elif status == "unavailable":
            rendered = ["\x1b[2;32m♪ No thumbnail available\x1b[0m"]
        else:
            rendered = ["\x1b[2;32m♪\x1b[0m"]

        buf = ["\x1b[?25l\x1b[0m"]
        for r in range(1, art_rows + 1):
            buf.append(f"\x1b[{r};1H\x1b[2K")

        if rendered:
            top_row = 1 + max(0, (art_rows - len(rendered)) // 2)
            for idx, line in enumerate(rendered):
                row_num = top_row + idx
                if 1 <= row_num <= art_rows:
                    lw = visible_len(line)
                    left_col = 1 + max(0, (cols - lw) // 2)
                    buf.append(f"\x1b[{row_num};{left_col}H{line}\x1b[0m")

        self._write_stdout("".join(buf).encode("utf-8"))
        if self._search_open:
            self._search_dirty = True

    def render_viz(self) -> None:
        viz_rows = self._viz_rows()
        if viz_rows <= 0 or self.viz is None:
            return
        start_row = self._viz_start_row()
        if start_row < 1:
            return
        lines = self.viz.render_lines(
            max_cols=self.cols,
            num_rows=viz_rows,
            paused=bool(self.state["pause"] or self.state["mute"]),
            no_color=self.no_color,
        )
        buf = ["\x1b[?25l\x1b[0m"]
        for i, line in enumerate(lines):
            row_num = start_row + i
            if 1 <= row_num <= self.rows:
                buf.append(f"\x1b[{row_num};1H\x1b[2K{line}")
        self._write_stdout("".join(buf).encode("utf-8"))
        self._last_viz_render = time.monotonic()

    def _open_search(self) -> None:
        self._search_open = True
        self._search_mode = "input"
        self._search_query = ""
        self._search_header = "Quick Search"
        self._search_items = []
        self._search_sel = 0
        self._search_scroll = 0
        self._search_dirty = True

    def _close_search(self) -> None:
        self._search_gen += 1
        self._search_open = False
        self._search_mode = "input"
        self._search_items = []
        self._search_dirty = False
        self._art_dirty = True
        self._panel_dirty = True

    def _start_yt_search(self, query: str) -> None:
        query = query.strip()
        if not query:
            self._search_mode = "input"
            self._search_header = "Enter YouTube search query"
            self._search_dirty = True
            return
        self._search_gen += 1
        gen = self._search_gen
        self._search_mode = "yt_loading"
        self._search_header = f"YouTube: {query}"
        self._search_items = []
        self._search_sel = 0
        self._search_scroll = 0
        self._search_dirty = True

        yt_script = self.args.yt_search

        def worker() -> None:
            items: list[dict] = []
            err = ""
            if not yt_script or not os.path.isfile(yt_script) or not os.access(yt_script, os.X_OK):
                err = "ytsearch.sh not found"
            else:
                try:
                    proc = subprocess.run(
                        [yt_script, "-n", "8", query],
                        stdout=subprocess.PIPE,
                        stderr=subprocess.DEVNULL,
                        text=True,
                        timeout=15,
                        check=False,
                    )
                    if proc.returncode != 0:
                        err = "YouTube search failed"
                    else:
                        for line in proc.stdout.splitlines():
                            parts = line.split("\t")
                            if len(parts) >= 5 and parts[4]:
                                label = f"{parts[1]} — {parts[2]} [{parts[3]}]"
                                items.append({
                                    "kind": "track",
                                    "label": label,
                                    "title": parts[1],
                                    "url": parts[4],
                                })
                except (subprocess.SubprocessError, OSError):
                    err = "YouTube search timed out"

            with self._search_lock:
                if gen != self._search_gen or not self._search_open:
                    return
                self._search_items = items
                self._search_sel = 0
                self._search_scroll = 0
                if err:
                    self._search_mode = "results"
                    self._search_header = f"YouTube: {err}"
                elif not items:
                    self._search_mode = "results"
                    self._search_header = f"No YouTube results for '{query}'"
                else:
                    self._search_mode = "results"
                    self._search_header = f"YouTube: {query}"
                self._search_dirty = True

        threading.Thread(target=worker, daemon=True).start()

    def _open_playlist_list(self) -> None:
        pls = list_playlists(self.args.playlists_dir)
        self._search_mode = "playlists"
        self._search_header = "Your Playlists"
        self._search_items = [
            {
                "kind": "open_pl",
                "label": f"{name} ({count} songs)",
                "name": name,
                "path": path,
            }
            for name, path, count in pls
        ]
        self._search_sel = 0
        self._search_scroll = 0
        self._search_dirty = True

    def _open_playlist_tracks(self, name: str, path: str) -> None:
        tracks = load_favourites_list(path)
        items: list[dict] = []
        if tracks:
            items.append({"kind": "play_pl", "label": "▶ Play all", "name": name, "idx": 0, "shuffle": 0})
            items.append({"kind": "play_pl", "label": "⇄ Shuffle playlist", "name": name, "idx": 0, "shuffle": 1})
            for idx, (title, _url) in enumerate(tracks):
                items.append({
                    "kind": "play_pl",
                    "label": f"{idx + 1:2d}) {title}",
                    "name": name,
                    "idx": idx,
                    "shuffle": 0,
                })
        self._search_pl_name = name
        self._search_mode = "pl_tracks"
        self._search_header = f"Playlist: {name}"
        self._search_items = items
        self._search_sel = 0
        self._search_scroll = 0
        self._search_dirty = True

    def _submit_search_query(self) -> None:
        raw = self._search_query.strip()
        if not raw:
            self._close_search()
            return

        if raw == "!yt":
            self._search_query = "!yt "
            self._search_header = "Type a YouTube search after !yt"
            self._search_dirty = True
            return
        if raw.startswith("!yt "):
            self._start_yt_search(raw[4:].strip())
            return

        if raw == "!pl":
            self._open_playlist_list()
            return
        if raw.startswith("!pl "):
            req = raw[4:].strip()
            target_norm = norm_search(req)
            pls = list_playlists(self.args.playlists_dir)
            for name, path, _count in pls:
                if name.lower() == req.lower() or (target_norm and norm_search(name) == target_norm):
                    self._open_playlist_tracks(name, path)
                    return
            # Not found locally — let the regular bash command create/open it.
            self._pending_stop = ("jump", f"cmd\t{sanitize_tsv(raw)}")
            return

        if raw.startswith("!") or raw == "log":
            self._pending_stop = ("jump", f"cmd\t{sanitize_tsv(raw)}")
            return

        q_norm = norm_search(raw)
        favs = load_favourites_list(self.args.fav_db)
        matches = [
            {"kind": "track", "label": title, "title": title, "url": url}
            for title, url in favs
            if q_norm and q_norm in norm_search(title)
        ]
        if matches:
            self._search_mode = "results"
            self._search_header = f"Favourites: {raw}"
            self._search_items = matches
            self._search_sel = 0
            self._search_scroll = 0
            self._search_dirty = True
        else:
            self._search_mode = "yt_prompt"
            self._search_header = f"No favourites matching '{raw}'"
            self._search_items = []
            self._search_dirty = True

    def _activate_search_item(self) -> None:
        if not self._search_items or not (0 <= self._search_sel < len(self._search_items)):
            return
        item = self._search_items[self._search_sel]
        kind = item["kind"]
        if kind == "track":
            t = sanitize_tsv(item["title"])
            u = sanitize_tsv(item["url"])
            self._pending_stop = ("jump", f"track\t{t}\t{u}")
        elif kind == "open_pl":
            self._open_playlist_tracks(item["name"], item["path"])
        elif kind == "play_pl":
            name = sanitize_tsv(item["name"])
            self._pending_stop = ("jump", f"playlist\t{name}\t{item['idx']}\t{item['shuffle']}")

    def _handle_search_key(self, key: str) -> None:
        if key == "ESC":
            if self._search_mode == "pl_tracks":
                self._open_playlist_list()
            elif self._search_mode in ("results", "yt_prompt", "yt_loading", "playlists"):
                self._search_gen += 1
                self._search_mode = "input"
                self._search_header = "Quick Search"
                self._search_items = []
                self._search_dirty = True
                self._art_dirty = True
            else:
                self._close_search()
            return

        if self._search_mode == "input":
            if key in ("\r", "\n"):
                self._submit_search_query()
            elif key in ("\x7f", "\x08"):
                self._search_query = self._search_query[:-1]
                self._search_dirty = True
            elif key == "\x15":  # Ctrl-U
                self._search_query = ""
                self._search_dirty = True
            elif len(key) == 1 and ord(key) >= 32:
                self._search_query += key
                self._search_dirty = True
            return

        if self._search_mode == "yt_prompt":
            if key in ("\r", "\n", "y", "Y"):
                self._start_yt_search(self._search_query)
            elif key in ("n", "N"):
                self._search_mode = "input"
                self._search_header = "Quick Search"
                self._search_dirty = True
                self._art_dirty = True
            return

        if self._search_mode == "yt_loading":
            return

        # List selection modes: results | playlists | pl_tracks
        if key == "UP" and self._search_items:
            self._search_sel = (self._search_sel - 1) % len(self._search_items)
            self._search_dirty = True
        elif key == "DOWN" and self._search_items:
            self._search_sel = (self._search_sel + 1) % len(self._search_items)
            self._search_dirty = True
        elif key in ("\r", "\n"):
            if self._search_items:
                self._activate_search_item()
            else:
                self._search_mode = "input"
                self._search_header = "Quick Search"
                self._search_dirty = True
                self._art_dirty = True
        elif key == "/":
            self._search_gen += 1
            self._search_mode = "input"
            self._search_header = "Quick Search"
            self._search_items = []
            self._search_dirty = True
            self._art_dirty = True

    def render_search_overlay(self) -> None:
        if not self._search_open:
            return
        with self._search_lock:
            mode = self._search_mode
            header = self._search_header
            query = self._search_query
            items = list(self._search_items)
            sel = self._search_sel
            self._search_dirty = False

        cols = self.cols
        max_avail_rows = max(3, self._panel_start_row() - self._viz_rows() - 1)
        if max_avail_rows < 3 or cols < 16:
            return

        box_w = min(max(28, cols - 4), 76)
        box_w = min(box_w, cols)
        inner_w = box_w - 4  # "│ " + text + " │"

        content: list[tuple[str, str]] = []  # (style, text)
        if mode == "input":
            content.append(("prompt", f"/ {query}_"))
            content.append(("dim", "favs | !yt <song> | !pl [name] | !eq | !shuffle"))
            content.append(("dim", "[Enter] Search / pipe to menu   [Esc] Cancel"))
        elif mode == "yt_prompt":
            content.append(("warn", f"No favourites matching '{query}'."))
            content.append(("hint", "[Enter / y] Search YouTube   [Esc] Back"))
        elif mode == "yt_loading":
            content.append(("warn", f"Searching YouTube for '{query}'..."))
            content.append(("dim", "Song keeps playing   [Esc] Cancel"))
        else:
            if not items:
                content.append(("dim", "(no matches)"))
                content.append(("hint", "[Enter/Esc] Back"))
            else:
                # Reserve 2 border lines + 1 footer hint line.
                max_list = max(1, max_avail_rows - 3)
                max_list = min(max_list, 10)
                if sel < self._search_scroll:
                    self._search_scroll = sel
                elif sel >= self._search_scroll + max_list:
                    self._search_scroll = sel - max_list + 1
                visible = items[self._search_scroll:self._search_scroll + max_list]
                for offset, item in enumerate(visible):
                    idx = self._search_scroll + offset
                    prefix = "▸ " if idx == sel else "  "
                    style = "sel" if idx == sel else "item"
                    content.append((style, f"{prefix}{item['label']}"))
                hint = "[↑/↓] Move  [Enter] Play  [Esc] Back"
                if mode == "pl_tracks":
                    hint = "[↑/↓] Move  [Enter] Select  [Esc] Playlists"
                content.append(("dim", hint))

        total_h = len(content) + 2
        start_col = 1 + max(0, (cols - box_w) // 2)
        # Anchor overlay neatly just above the visualizer/panel area.
        bottom_limit = max(1, self._panel_start_row() - self._viz_rows() - 1)
        start_row = max(1, bottom_limit - total_h + 1)

        ar, ag, ab = self._accent_rgb
        border_col = "" if self.no_color else f"\x1b[38;2;{ar};{ag};{ab}m"
        bg_reset = "" if self.no_color else "\x1b[48;2;16;18;24m"
        rst = "" if self.no_color else "\x1b[0m"

        title_txt = truncate_width(f" {sanitize_text(header)} ", max(1, box_w - 4))
        dash_fill = max(0, box_w - 3 - display_width(title_txt))
        top_border = f"┌─{title_txt}{'─' * dash_fill}┐"
        bot_border = f"└{'─' * (box_w - 2)}┘"

        buf = ["\x1b[?25l"]
        buf.append(f"\x1b[{start_row};{start_col}H{bg_reset}{border_col}{top_border}{rst}")

        for i, (style, raw_text) in enumerate(content):
            r = start_row + 1 + i
            txt = truncate_width(sanitize_text(raw_text), inner_w)
            pad = " " * max(0, inner_w - display_width(txt))
            if self.no_color:
                fg = ""
            elif style == "sel":
                fg = "\x1b[1;97;48;2;45;55;72m"
            elif style == "prompt":
                fg = "\x1b[1;92m"
            elif style == "warn":
                fg = "\x1b[33m"
            elif style == "hint":
                fg = "\x1b[36m"
            elif style == "dim":
                fg = "\x1b[2;37m"
            else:
                fg = "\x1b[97m"
            buf.append(
                f"\x1b[{r};{start_col}H{bg_reset}{border_col}│ {rst}{bg_reset}{fg}{txt}{pad}{rst}{bg_reset}{border_col} │{rst}"
            )

        end_r = start_row + 1 + len(content)
        buf.append(f"\x1b[{end_r};{start_col}H{bg_reset}{border_col}{bot_border}{rst}")
        self._write_stdout("".join(buf).encode("utf-8"))

    def render_panel(self) -> None:
        cols = self.cols
        rows = self.rows
        start_row = self._panel_start_row()
        ar, ag, ab = self._accent_rgb

        lines = []
        if rows >= PANEL_HEIGHT:
            divider = "─" * cols
            if self.no_color:
                lines.append((start_row, divider))
            else:
                lines.append((start_row, f"\x1b[38;2;{int(ar*0.65)};{int(ag*0.65)};{int(ab*0.65)}m{divider}\x1b[0m"))
            row_offset = 1
        else:
            row_offset = 0

        # Line 1: Song title
        title_line = truncate_width(f" ♪ {self.title}", cols)
        lines.append((start_row + row_offset, f"\x1b[1;92m{title_line}\x1b[0m"))

        # Line 2: Context + EQ profile
        eq_label = f"EQ: {self.eq_name}"
        ctx_left = f" ▸ {self.context}" if self.context else " ▸ Now Playing"
        if display_width(ctx_left) + 2 + display_width(eq_label) + 1 <= cols:
            gap = cols - display_width(ctx_left) - display_width(eq_label) - 1
            meta_line = f"{ctx_left}{' ' * gap}{eq_label} "
        else:
            meta_line = truncate_width(f"{ctx_left}  |  {eq_label}", cols)
        lines.append((start_row + row_offset + 1, f"\x1b[36m{meta_line}\x1b[0m"))

        # Line 3: Live progress bar / playback state
        t_pos = self.state["time_pos"]
        dur = self.state["duration"]
        vol = self.state["volume"]
        muted = self.state["mute"]
        paused = self.state["pause"]
        buffering = self.state["buffering"]
        note = self.state["status_note"]

        if t_pos is None and dur is None:
            prog_raw = f" … {note}"
            prog_color = "\x1b[33m"
        else:
            if paused:
                icon = "⏸"
                prog_color = "\x1b[33m"
            elif buffering:
                icon = "…"
                prog_color = "\x1b[33m"
            else:
                icon = "▶"
                prog_color = "\x1b[97m"

            time_str = f"{fmt_time(t_pos)} / {fmt_time(dur)}"
            vol_str = "[MUTE]" if muted else f"Vol:{int(round(vol if vol is not None else 100)):3d}%"
            pct_val = None
            if dur and dur > 0 and t_pos is not None:
                pct_val = max(0, min(100, int(round((t_pos / dur) * 100))))
            pct_str = f"{pct_val:3d}%" if pct_val is not None else " --%"

            left = f" {icon} {time_str} "
            right = f" {pct_str}  {vol_str}"
            bar_space = cols - display_width(left) - display_width(right) - 2
            if bar_space >= 10:
                bar_w = min(40, bar_space)
                filled = int(round((pct_val / 100.0) * bar_w)) if pct_val is not None else 0
                filled = max(0, min(bar_w, filled))
                bar = "━" * filled + "─" * (bar_w - filled)
                prog_raw = f"{left}[{bar}]{right}"
            else:
                prog_raw = truncate_width(f"{left}{pct_str} {vol_str}", cols)

        lines.append((start_row + row_offset + 2, f"{prog_color}{truncate_width(prog_raw, cols)}\x1b[0m"))

        # Line 4: Keybinding hint
        keys_full = " [/] Search  [x] 3D  [Space] Pause  [←/→] Seek  [9/0] Vol  [m] Mute  [v] Viz  [n/>] Next  [b/<] Prev  [q] Stop"
        keys_med = " [/] Search  [x] 3D  [Space] Pause  [←/→] Seek  [v] Viz  [n] Next  [b] Prev  [q] Stop"
        keys_short = " [/] Search  [x] 3D  [Space] Pause  [n] Next  [b] Prev  [q] Stop"
        if display_width(keys_full) <= cols:
            keys_line = keys_full
        elif display_width(keys_med) <= cols:
            keys_line = keys_med
        else:
            keys_line = truncate_width(keys_short, cols)
        lines.append((start_row + row_offset + 3, f"\x1b[2;37m{keys_line}\x1b[0m"))

        buf = ["\x1b[?25l\x1b[0m"]
        for row_num, content in lines:
            if 1 <= row_num <= rows:
                buf.append(f"\x1b[{row_num};1H\x1b[2K{content}")
        self._write_stdout("".join(buf).encode("utf-8"))
        self._panel_dirty = False

    def handle_resize(self) -> None:
        self.resized = False
        self.rows, self.cols = get_term_size()
        self._write_stdout(b"\x1b[0m\x1b[2J\x1b[H")
        self._art_dirty = True
        self._panel_dirty = True
        if self._search_open:
            self._search_dirty = True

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
                nxt = buf[i + 1]
                if nxt in (ord("["), ord("O")):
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

    def _flush_pending_esc(self) -> list[str]:
        if self._stdin_buf == b"\x1b":
            self._stdin_buf = b""
            return ["ESC"]
        return []

    def _build_mpv_cmd(self, ytdl_format: str, sock_path: str) -> list[str]:
        cmd = [
            "mpv",
            "--no-video",
            "--no-terminal",
            f"--ytdl-format={ytdl_format}",
            f"--input-ipc-server={sock_path}",
            f"--script={self.args.lua_script}",
            f"--script-opts=tommyfi_reason={self.args.reason_file}",
        ]
        if self.args.eq_af:
            cmd.append(f"--af={self.args.eq_af}")
        if self.args.use_node_js:
            cmd.append("--ytdl-raw-options=js-runtimes=node")
        cmd.append(self.args.url)
        return cmd

    def _handle_ipc_event(self, ev: dict) -> None:
        if ev.get("event") != "property-change":
            return
        name = ev.get("name")
        val = ev.get("data")
        changed = False
        if name == "time-pos" and val != self.state["time_pos"]:
            self.state["time_pos"] = val
            changed = True
        elif name == "duration" and val != self.state["duration"]:
            self.state["duration"] = val
            changed = True
        elif name == "pause" and val is not None and val != self.state["pause"]:
            self.state["pause"] = bool(val)
            changed = True
        elif name == "volume" and val is not None and val != self.state["volume"]:
            self.state["volume"] = val
            changed = True
        elif name == "mute" and val is not None and val != self.state["mute"]:
            self.state["mute"] = bool(val)
            changed = True
        elif name == "paused-for-cache" and val is not None and val != self.state["buffering"]:
            self.state["buffering"] = bool(val)
            changed = True
        if changed:
            self._panel_dirty = True

    def _run_mpv_attempt(
        self, ytdl_format: str, sock_path: str, stderr_file: str, status_note: str
    ) -> tuple[int, str | None, bool]:
        """Run one mpv attempt while updating thumbnail art, IPC, and keyboard input."""
        if os.path.exists(sock_path):
            try:
                os.unlink(sock_path)
            except OSError:
                pass

        self.state["time_pos"] = None
        self.state["duration"] = None
        self.state["pause"] = False
        self.state["buffering"] = False
        self.state["status_note"] = status_note
        self._panel_dirty = True
        self.render_panel()

        cmd = self._build_mpv_cmd(ytdl_format, sock_path)
        err_fh = open(stderr_file, "w", encoding="utf-8", errors="replace")
        proc = subprocess.Popen(
            cmd,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=err_fh,
        )
        ipc = MpvClient(sock_path)
        override_reason: str | None = None
        interrupted = False
        stdin_fd = sys.stdin.fileno()
        last_render = 0.0

        def stop_mpv(reason: str, is_sigint: bool = False) -> None:
            nonlocal override_reason, interrupted
            override_reason = reason
            if is_sigint:
                interrupted = True
            write_reason(self.args.reason_file, reason)
            if not ipc.send(["quit"]):
                try:
                    proc.terminate()
                except OSError:
                    pass
            elif self.state["time_pos"] is None and self.state["duration"] is None:
                try:
                    proc.terminate()
                except OSError:
                    pass

        try:
            while proc.poll() is None:
                if self.resized:
                    self.handle_resize()

                if self._art_dirty:
                    self.render_art()
                if self._search_open and self._search_dirty:
                    self.render_search_overlay()

                ipc.try_connect()
                for ev in ipc.poll_events():
                    self._handle_ipc_event(ev)

                rlist = [stdin_fd]
                if ipc.sock is not None:
                    rlist.append(ipc.sock)

                try:
                    ready, _, _ = select.select(rlist, [], [], 0.033 if self._viz_rows() > 0 else 0.05)
                except InterruptedError:
                    continue

                if ipc.sock in ready:
                    for ev in ipc.poll_events():
                        self._handle_ipc_event(ev)

                keys: list[str] = []
                if stdin_fd in ready:
                    try:
                        raw = os.read(stdin_fd, 64)
                    except OSError:
                        raw = b""
                    keys = self._parse_keys(raw)
                else:
                    keys = self._flush_pending_esc()

                for key in keys:
                    if key == "\x03":  # Ctrl-C
                        stop_mpv("quit", is_sigint=True)
                    elif self._search_open:
                        self._handle_search_key(key)
                    elif key == "/":
                        self._open_search()
                    elif key in ("x", "X"):
                        t = sanitize_tsv(self.title)
                        u = sanitize_tsv(self.args.url)
                        self._pending_stop = ("jump", f"spatial\t{t}\t{u}")
                    elif key in ("q", "Q"):
                        stop_mpv("quit")
                    elif key in ("n", ">"):
                        stop_mpv("next")
                    elif key in ("b", "<"):
                        stop_mpv("prev")
                    elif key in (" ", "p", "P"):
                        ipc.send(["cycle", "pause"])
                    elif key == "RIGHT":
                        ipc.send(["seek", 5, "relative"])
                    elif key == "LEFT":
                        ipc.send(["seek", -5, "relative"])
                    elif key == "UP":
                        ipc.send(["seek", 60, "relative"])
                    elif key == "DOWN":
                        ipc.send(["seek", -60, "relative"])
                    elif key in ("9", "-"):
                        ipc.send(["add", "volume", -2])
                    elif key in ("0", "+", "="):
                        ipc.send(["add", "volume", 2])
                    elif key in ("m", "M"):
                        ipc.send(["cycle", "mute"])
                    elif key in ("v", "V") and self.viz is not None:
                        self.viz_enabled = not self.viz_enabled
                        self._write_stdout(b"\x1b[0m\x1b[2J\x1b[H")
                        self._art_dirty = True
                        self._panel_dirty = True
                        self._last_viz_render = 0.0

                if self._pending_stop is not None:
                    reason_str, action_str = self._pending_stop
                    self._pending_stop = None
                    if action_str is not None:
                        write_action(self.args.action_file, action_str)
                    stop_mpv(reason_str)

                now = time.monotonic()
                if self._art_dirty:
                    self.render_art()
                if self._search_open and self._search_dirty:
                    self.render_search_overlay()
                viz_interval = 0.033 if not self.state["pause"] else 0.1
                if self._viz_rows() > 0 and (now - self._last_viz_render >= viz_interval):
                    self.render_viz()
                if self._panel_dirty and (now - last_render >= 0.05):
                    self.render_panel()
                    last_render = now

            rc = proc.wait()
            if override_reason is not None:
                write_reason(self.args.reason_file, override_reason)
            return rc, override_reason, interrupted
        finally:
            ipc.close()
            err_fh.close()
            if proc.poll() is None:
                try:
                    proc.terminate()
                    proc.wait(timeout=1.0)
                except (OSError, subprocess.TimeoutExpired):
                    try:
                        proc.kill()
                        proc.wait(timeout=1.0)
                    except OSError:
                        pass
            if os.path.exists(sock_path):
                try:
                    os.unlink(sock_path)
                except OSError:
                    pass

    def run(self) -> int:
        stdin_fd = sys.stdin.fileno()
        old_termios = termios.tcgetattr(stdin_fd)
        tmp_dir = tempfile.mkdtemp(prefix="tommyfi_ui_")
        sock_path = os.path.join(tmp_dir, "mpv.sock")
        stderr_file = os.path.join(tmp_dir, "mpv.stderr")

        def on_winch(_signum, _frame):
            self.resized = True

        prev_winch = signal.signal(signal.SIGWINCH, on_winch)
        mpv_rc = 0
        override_reason = None
        interrupted = False

        try:
            tty.setcbreak(stdin_fd)
            # Enter alternate screen, reset scroll region, clear, hide cursor.
            self._write_stdout(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l")

            self._start_thumb_fetch()
            if self.viz is not None:
                self.viz.start()
            self.render_art()
            self.render_viz()
            self.render_panel()

            mpv_rc, override_reason, interrupted = self._run_mpv_attempt(
                "bestaudio[acodec=opus]/bestaudio/best",
                sock_path,
                stderr_file,
                "Connecting...",
            )

            if mpv_rc == 2 and override_reason is None and not interrupted:
                write_reason(self.args.reason_file, "")
                mpv_rc, override_reason, interrupted = self._run_mpv_attempt(
                    "bestaudio[protocol^=m3u8]/bestaudio/best",
                    sock_path,
                    stderr_file,
                    "Retrying via HLS (m3u8)...",
                )
        finally:
            signal.signal(signal.SIGWINCH, prev_winch)
            if self.viz is not None:
                self.viz.stop()
            # Restore cursor, reset attributes/scroll region, leave alternate screen.
            self._write_stdout(b"\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
            termios.tcsetattr(stdin_fd, termios.TCSADRAIN, old_termios)

        if interrupted:
            mpv_rc = 130
        elif mpv_rc != 0 and override_reason is None:
            try:
                with open(stderr_file, "r", encoding="utf-8", errors="replace") as f:
                    err_lines = [ln.strip() for ln in f if ln.strip()]
                if err_lines:
                    print(f"mpv: {err_lines[-1]}", file=sys.stderr)
            except OSError:
                pass

        shutil.rmtree(tmp_dir, ignore_errors=True)
        return mpv_rc


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="tommyfi split-screen player UI")
    p.add_argument("--title", required=True)
    p.add_argument("--url", required=True)
    p.add_argument("--eq", default="off")
    p.add_argument("--context", default="")
    p.add_argument("--reason-file", required=True)
    p.add_argument("--lua-script", required=True)
    p.add_argument("--eq-af", default="")
    p.add_argument("--use-node-js", action="store_true")
    p.add_argument("--thumb-source", default="", help="Override URL or local path for thumbnail")
    p.add_argument(
        "--thumb-mode",
        choices=("blocks", "color", "ascii"),
        default="blocks",
        help="Thumbnail render mode (default: Unicode half-blocks)",
    )
    p.add_argument("--no-thumb", action="store_true", help="Disable thumbnail rendering")
    p.add_argument("--no-viz", action="store_true", help="Disable audio visualizer")
    p.add_argument("--fav-db", default="", help="Path to favourites.csv for mini-search")
    p.add_argument("--playlists-dir", default="", help="Path to user playlists directory")
    p.add_argument("--yt-search", default="", help="Path to ytsearch.sh")
    p.add_argument("--action-file", default="", help="Output file for selected track/playlist/command action")
    return p.parse_args()


def main() -> int:
    return PlayerUI(parse_args()).run()


if __name__ == "__main__":
    raise SystemExit(main())
