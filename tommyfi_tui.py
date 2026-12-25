#!/usr/bin/env python3
"""Full-screen TUI for tommyfi.

Reuses all existing tommyfi data files (favourites.csv, users.csv,
<user>.history, <user>.eq, playlists/<user>/*.csv, eq_profiles/*.eq),
ytsearch.sh, and nowplaying_ui.py for playback with half-block thumbnail art,
thumbnail-tinted audio visualizer, and live mini-search.
"""

from __future__ import annotations

import argparse
import errno
import os
import random
import re
import select
import shutil
import signal
import subprocess
import sys
import tempfile
import termios
import threading
import time
import tty
import unicodedata
from typing import Optional

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.join(SCRIPT_DIR, "tommyfi_data")
FAVOURITES_DB = os.path.join(DATA_DIR, "favourites.csv")
USERS_DB = os.path.join(DATA_DIR, "users.csv")
PLAYLISTS_ROOT = os.path.join(DATA_DIR, "playlists")
EQ_DIR = os.path.join(SCRIPT_DIR, "eq_profiles")
YT_SEARCH = os.path.join(SCRIPT_DIR, "ytsearch.sh")
SPATIAL_BIN = os.path.join(SCRIPT_DIR, "spatial", "tommyfi_spatial")
SPATIAL_UI = os.path.join(SCRIPT_DIR, "spatial_ui.py")
NOWPLAYING_UI = os.path.join(SCRIPT_DIR, "nowplaying_ui.py")

EQ_FREQS = (31, 62, 125, 250, 500, 1000, 2000, 4000, 8000, 16000)
EQ_BARS = "▁▂▃▄▅▆▇█"
TABS = ("Search", "Favourites", "Playlists", "History", "EQ")

MPV_REASON_LUA = """local reason_file = mp.get_opt("tommyfi_reason")
local override_reason = nil

local function write_reason(r)
    if not reason_file or reason_file == "" then return end
    local f = io.open(reason_file, "w")
    if f then
        f:write(r)
        f:close()
    end
end

local function skip_track(direction)
    override_reason = direction
    write_reason(direction)
    mp.command("quit")
end

mp.add_forced_key_binding("n", "tommyfi-next", function() skip_track("next") end)
mp.add_forced_key_binding(">", "tommyfi-next-gt", function() skip_track("next") end)
mp.add_forced_key_binding("b", "tommyfi-prev", function() skip_track("prev") end)
mp.add_forced_key_binding("<", "tommyfi-prev-lt", function() skip_track("prev") end)

mp.register_event("end-file", function(e)
    write_reason(override_reason or e.reason or "unknown")
end)
"""

_CTRL_RE = re.compile(r"[\x00-\x1f\x7f-\x9f]+")
_YT_ID_RE = (
    re.compile(r"[?&]v=([A-Za-z0-9_-]{11})"),
    re.compile(r"youtu\.be/([A-Za-z0-9_-]{11})"),
)


def sanitize_text(text: str) -> str:
    return _CTRL_RE.sub(" ", text).strip()


def sanitize_name(name: str) -> str:
    for ch in ("/", "\\", ";", "\t", "\r", "\n"):
        name = name.replace(ch, " ")
    name = name.strip()
    while name.startswith("."):
        name = name[1:]
    return name.strip()


def norm_search(text: str) -> str:
    return "".join(ch.lower() for ch in text if ch.isalnum())


def extract_yt_id(url: str) -> str:
    for pat in _YT_ID_RE:
        m = pat.search(url)
        if m:
            return m.group(1)
    return ""


def char_width(ch: str) -> int:
    if unicodedata.combining(ch):
        return 0
    if unicodedata.east_asian_width(ch) in ("W", "F"):
        return 2
    return 1


def display_width(text: str) -> int:
    return sum(char_width(ch) for ch in text)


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


def get_term_size() -> tuple[int, int]:
    try:
        sz = os.get_terminal_size(sys.stdout.fileno())
        return max(1, sz.lines), max(1, sz.columns)
    except OSError:
        sz = shutil.get_terminal_size((80, 24))
        return max(1, sz.lines), max(1, sz.columns)


# ---------------------------------------------------------------------------
# Data helpers (100% compatible with tommyfimusic_v2.sh CSV/flat files)
# ---------------------------------------------------------------------------

class DataStore:
    def __init__(self) -> None:
        os.makedirs(DATA_DIR, exist_ok=True)
        self.username = ""
        self.role = "user"
        self.favourites: list[tuple[str, str]] = []
        self.fav_map: dict[str, str] = {}
        self.active_eq = "off"
        self.active_eq_af = ""
        self.load_favourites()

    def known_users(self) -> list[str]:
        users: list[str] = []
        if os.path.isfile(USERS_DB):
            try:
                with open(USERS_DB, "r", encoding="utf-8", errors="replace") as f:
                    for line in f:
                        parts = line.strip().split(";", 1)
                        if parts and parts[0]:
                            users.append(parts[0])
            except OSError:
                pass
        return users

    def login(self, username: str) -> None:
        clean = sanitize_name(username) or "default"
        self.username = clean
        self.role = "user"
        if os.path.isfile(USERS_DB):
            try:
                with open(USERS_DB, "r", encoding="utf-8", errors="replace") as f:
                    for line in f:
                        parts = line.rstrip("\r\n").split(";")
                        if len(parts) >= 2 and parts[0] == clean:
                            self.role = parts[1].strip() or "user"
                            break
            except OSError:
                pass
        os.makedirs(self.playlists_dir(), exist_ok=True)
        hist = self.history_file()
        if not os.path.exists(hist):
            try:
                open(hist, "a", encoding="utf-8").close()
            except OSError:
                pass
        self.load_eq_state()

    def history_file(self) -> str:
        safe = sanitize_name(self.username) or "default"
        return os.path.join(DATA_DIR, f"{safe}.history")

    def eq_state_file(self) -> str:
        safe = sanitize_name(self.username) or "default"
        return os.path.join(DATA_DIR, f"{safe}.eq")

    def playlists_dir(self) -> str:
        safe = sanitize_name(self.username) or "default"
        return os.path.join(PLAYLISTS_ROOT, safe)

    def load_favourites(self) -> None:
        os.makedirs(DATA_DIR, exist_ok=True)
        if not os.path.exists(FAVOURITES_DB):
            open(FAVOURITES_DB, "a", encoding="utf-8").close()
        items: list[tuple[str, str]] = []
        fmap: dict[str, str] = {}
        try:
            with open(FAVOURITES_DB, "r", encoding="utf-8", errors="replace") as f:
                for line in f:
                    parts = line.rstrip("\r\n").split(";", 2)
                    if len(parts) == 3 and parts[1] and parts[2]:
                        items.append((parts[1], parts[2]))
                        fmap[parts[1]] = parts[2]
        except OSError:
            pass
        self.favourites = items
        self.fav_map = fmap

    def add_track_to_csv(self, csv_path: str, title: str, url: str) -> tuple[str, str]:
        """Return (status, msg) where status is 'added' | 'dup' | 'err'."""
        song_name = title.replace(";", " ").replace("\t", " ").replace("\r", "").replace("\n", "").strip()
        song_url = url.replace("\t", " ").replace("\r", "").replace("\n", "").strip()
        if not song_name or not song_url:
            return "err", "Title and URL cannot be empty."

        os.makedirs(os.path.dirname(csv_path), exist_ok=True)
        target_yt = extract_yt_id(song_url)
        max_id = 0
        if os.path.isfile(csv_path):
            try:
                with open(csv_path, "r", encoding="utf-8", errors="replace") as f:
                    for line in f:
                        parts = line.rstrip("\r\n").split(";", 2)
                        if parts and parts[0].isdigit():
                            max_id = max(max_id, int(parts[0]))
                        if len(parts) < 3:
                            continue
                        ex_title, ex_url = parts[1], parts[2]
                        if ex_title == song_name or (ex_url and ex_url == song_url):
                            return "dup", f"'{song_name}' already exists."
                        if target_yt and ex_url and extract_yt_id(ex_url) == target_yt:
                            return "dup", f"'{song_name}' already exists."
            except OSError:
                return "err", "Could not read CSV file."

        try:
            with open(csv_path, "a", encoding="utf-8") as f:
                f.write(f"{max_id + 1};{song_name};{song_url}\n")
        except OSError:
            return "err", "Could not write CSV file."

        if csv_path == FAVOURITES_DB:
            self.favourites.append((song_name, song_url))
            self.fav_map[song_name] = song_url
        return "added", f"Added '{song_name}'."

    def delete_favourite(self, title: str, url: str = "") -> bool:
        if not os.path.isfile(FAVOURITES_DB):
            return False
        kept: list[str] = []
        removed = False
        try:
            with open(FAVOURITES_DB, "r", encoding="utf-8", errors="replace") as f:
                for line in f:
                    raw = line.rstrip("\r\n")
                    parts = raw.split(";", 2)
                    if not removed and len(parts) == 3 and parts[1] == title and (not url or parts[2] == url):
                        removed = True
                        continue
                    if raw:
                        kept.append(raw)
            if not removed:
                return False
            tmp = f"{FAVOURITES_DB}.tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                for row in kept:
                    f.write(row + "\n")
            os.replace(tmp, FAVOURITES_DB)
        except OSError:
            return False
        self.load_favourites()
        return True

    def load_history(self) -> list[tuple[str, str, str]]:
        """Return list of (title, url, tag)."""
        path = self.history_file()
        # Fallback if an old unsanitized history file exists.
        if not os.path.isfile(path):
            raw_path = os.path.join(DATA_DIR, f"{self.username}.history")
            if os.path.isfile(raw_path):
                path = raw_path
        if not os.path.isfile(path):
            return []
        items: list[tuple[str, str, str]] = []
        try:
            with open(path, "r", encoding="utf-8", errors="replace") as f:
                for raw in f:
                    line = raw.rstrip("\r\n")
                    if not line:
                        continue
                    if "\t" in line:
                        t, u = line.split("\t", 1)
                        tag = "fav" if self.fav_map.get(t) == u else "yt"
                    else:
                        t = line
                        u = self.fav_map.get(t, "")
                        tag = "fav" if u else "no url"
                    items.append((t, u, tag))
        except OSError:
            pass
        return items

    def update_history(self, title: str, url: str) -> None:
        t = title.replace("\t", " ").replace("\r", "").replace("\n", "")
        u = url.replace("\t", " ").replace("\r", "").replace("\n", "")
        entry = f"{t}\t{u}" if u else t
        path = self.history_file()
        kept = [entry]
        if os.path.isfile(path):
            try:
                with open(path, "r", encoding="utf-8", errors="replace") as f:
                    for raw in f:
                        line = raw.rstrip("\r\n")
                        if not line:
                            continue
                        if "\t" in line:
                            ot, ou = line.split("\t", 1)
                        else:
                            ot, ou = line, ""
                        if ot == t:
                            continue
                        if u and ou and ou == u:
                            continue
                        kept.append(line)
                        if len(kept) >= 20:
                            break
            except OSError:
                pass
        try:
            tmp = f"{path}.tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                for row in kept:
                    f.write(row + "\n")
            os.replace(tmp, path)
        except OSError:
            pass

    def list_playlists(self) -> list[tuple[str, str, int]]:
        pdir = self.playlists_dir()
        os.makedirs(pdir, exist_ok=True)
        out: list[tuple[str, str, int]] = []
        try:
            names = sorted(os.listdir(pdir), key=lambda s: s.lower())
        except OSError:
            return out
        for name in names:
            if not name.endswith(".csv"):
                continue
            path = os.path.join(pdir, name)
            if not os.path.isfile(path):
                continue
            tracks = self.load_playlist_tracks(path)
            out.append((name[:-4], path, len(tracks)))
        return out

    def load_playlist_tracks(self, path: str) -> list[tuple[str, str]]:
        out: list[tuple[str, str]] = []
        if not os.path.isfile(path):
            return out
        try:
            with open(path, "r", encoding="utf-8", errors="replace") as f:
                for raw in f:
                    parts = raw.rstrip("\r\n").split(";", 2)
                    if len(parts) == 3 and parts[1] and parts[2]:
                        out.append((parts[1], parts[2]))
        except OSError:
            pass
        return out

    def create_playlist(self, raw_name: str) -> tuple[bool, str, str]:
        name = sanitize_name(raw_name)
        if not name:
            return False, "", "Playlist name cannot be empty."
        pdir = self.playlists_dir()
        os.makedirs(pdir, exist_ok=True)
        path = os.path.join(pdir, f"{name}.csv")
        if os.path.exists(path):
            return False, "", f"Playlist '{name}' already exists."
        try:
            open(path, "a", encoding="utf-8").close()
        except OSError:
            return False, "", "Could not create playlist file."
        return True, name, f"Created playlist '{name}'."

    def delete_playlist(self, path: str, name: str) -> tuple[bool, str]:
        try:
            os.remove(path)
            return True, f"Deleted playlist '{name}'."
        except OSError:
            return False, f"Could not delete '{name}'."

    def remove_track_from_playlist(self, path: str, index: int) -> Optional[str]:
        tracks = self.load_playlist_tracks(path)
        if not (0 <= index < len(tracks)):
            return None
        removed_title = tracks[index][0]
        del tracks[index]
        try:
            tmp = f"{path}.tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                for i, (t, u) in enumerate(tracks, 1):
                    f.write(f"{i};{t};{u}\n")
            os.replace(tmp, path)
            return removed_title
        except OSError:
            return None

    # ---- EQ profiles ----
    @staticmethod
    def _parse_eq_file(path: str) -> dict:
        info = {
            "name": os.path.splitext(os.path.basename(path))[0],
            "desc": "",
            "preamp_mode": "auto",
            "preamp_db": 0.0,
            "bs2b": False,
            "loudnorm": False,
            "bands": [0.0] * 10,
            "path": path,
        }
        try:
            with open(path, "r", encoding="utf-8", errors="replace") as f:
                for idx, raw in enumerate(f):
                    line = raw.rstrip("\r\n")
                    if idx == 0:
                        m = re.match(r"^#\s*tommyfi EQ profile:\s*(.+)$", line)
                        if m:
                            info["desc"] = m.group(1).strip()
                    stripped = line.strip()
                    if not stripped or stripped.startswith("#") or "=" not in stripped:
                        continue
                    k, v = stripped.split("=", 1)
                    k = k.strip()
                    v = v.strip()
                    if k == "preamp_mode":
                        info["preamp_mode"] = v
                    elif k == "preamp_db":
                        try:
                            info["preamp_db"] = max(-12.0, min(12.0, float(v)))
                        except ValueError:
                            pass
                    elif k == "bs2b":
                        info["bs2b"] = v != "0" and v != ""
                    elif k == "loudnorm":
                        info["loudnorm"] = v != "0" and v != ""
                    elif k == "bands":
                        vals = []
                        for tok in v.split()[:10]:
                            try:
                                vals.append(max(-12.0, min(12.0, float(tok))))
                            except ValueError:
                                vals.append(0.0)
                        while len(vals) < 10:
                            vals.append(0.0)
                        info["bands"] = vals
        except OSError:
            pass
        return info

    @classmethod
    def _build_eq_af(cls, info: dict) -> str:
        bands = info["bands"]
        if info["preamp_mode"] != "manual":
            maxb = max([0.0] + bands)
            preamp = -maxb if maxb > 0.0 else 0.0
        else:
            preamp = info["preamp_db"]

        parts = []
        if abs(preamp) > 0.05:
            parts.append(f"volume=volume={preamp:.2f}dB")
        for freq, gain in zip(EQ_FREQS, bands):
            if abs(gain) > 0.05:
                parts.append(f"equalizer=f={freq}:t=q:w=1.41:g={gain:.2f}")
        if info["bs2b"]:
            parts.append("bs2b")
        if info["loudnorm"]:
            parts.append("loudnorm")
        return f"lavfi=[{','.join(parts)}]" if parts else ""

    def list_eq_profiles(self) -> list[dict]:
        profiles = [
            {
                "name": "off",
                "desc": "off (bypass)",
                "preamp_mode": "auto",
                "preamp_db": 0.0,
                "bs2b": False,
                "loudnorm": False,
                "bands": [0.0] * 10,
                "path": "",
            }
        ]
        if os.path.isdir(EQ_DIR):
            for fname in sorted(os.listdir(EQ_DIR)):
                if fname.endswith(".eq"):
                    profiles.append(self._parse_eq_file(os.path.join(EQ_DIR, fname)))
        return profiles

    def set_eq_profile(self, name: str, persist: bool = True) -> tuple[bool, str]:
        norm = re.sub(r"[^a-z0-9_]", "", name.lower().replace(" ", "_").replace("-", "_"))
        if not norm or norm in ("off", "bypass", "none"):
            self.active_eq = "off"
            self.active_eq_af = ""
            if persist and self.username:
                try:
                    with open(self.eq_state_file(), "w", encoding="utf-8") as f:
                        f.write("off\n")
                except OSError:
                    pass
            return True, "EQ disabled (bypass)."

        path = os.path.join(EQ_DIR, f"{norm}.eq")
        if not os.path.isfile(path):
            return False, f"EQ profile '{name}' not found."
        info = self._parse_eq_file(path)
        self.active_eq = norm
        self.active_eq_af = self._build_eq_af(info)
        if persist and self.username:
            try:
                with open(self.eq_state_file(), "w", encoding="utf-8") as f:
                    f.write(f"{norm}\n")
            except OSError:
                pass
        return True, f"EQ set to '{norm}'."

    def load_eq_state(self) -> None:
        self.active_eq = "off"
        self.active_eq_af = ""
        path = self.eq_state_file()
        if os.path.isfile(path):
            try:
                with open(path, "r", encoding="utf-8", errors="replace") as f:
                    saved = f.readline().strip()
                if saved:
                    self.set_eq_profile(saved, persist=False)
            except OSError:
                pass


# ---------------------------------------------------------------------------
# Autoplay queue helper
# ---------------------------------------------------------------------------

def autoplay_key(title: str, url: str) -> str:
    yt_id = extract_yt_id(url)
    if yt_id:
        return f"yt:{yt_id}"
    if url:
        return f"url:{url}"
    return f"title:{title}"


def fetch_related_tracks(seed_title: str, seed_url: str, seen: set[str]) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    yt_id = extract_yt_id(seed_url)
    if yt_id and shutil.which("yt-dlp"):
        try:
            proc = subprocess.run(
                [
                    "yt-dlp",
                    "--flat-playlist",
                    "--no-warnings",
                    "--playlist-end",
                    "20",
                    "--print",
                    "%(id)s\t%(title|Unknown Title)s",
                    f"https://www.youtube.com/watch?v={yt_id}&list=RD{yt_id}",
                ],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                timeout=15,
                check=False,
            )
            for line in proc.stdout.splitlines():
                parts = line.split("\t", 1)
                if len(parts) == 2 and parts[0]:
                    url = f"https://www.youtube.com/watch?v={parts[0]}"
                    key = autoplay_key(parts[1], url)
                    if key not in seen:
                        out.append((parts[1], url))
        except (subprocess.SubprocessError, OSError):
            pass

    if not out and seed_title and os.path.isfile(YT_SEARCH) and os.access(YT_SEARCH, os.X_OK):
        try:
            proc = subprocess.run(
                [YT_SEARCH, "-n", "10", seed_title],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                timeout=15,
                check=False,
            )
            for line in proc.stdout.splitlines():
                parts = line.split("\t")
                if len(parts) >= 5 and parts[4]:
                    key = autoplay_key(parts[1], parts[4])
                    if key not in seen:
                        out.append((parts[1], parts[4]))
        except (subprocess.SubprocessError, OSError):
            pass
    return out


# ---------------------------------------------------------------------------
# Full-screen TUI Application
# ---------------------------------------------------------------------------

class TommyfiTUI:
    def __init__(self, initial_user: str = "") -> None:
        self.db = DataStore()
        self.initial_user = initial_user
        self.rows, self.cols = get_term_size()
        self.no_color = bool(os.environ.get("NO_COLOR"))
        self.resized = False
        self.dirty = True
        self.running = True
        self._stdin_buf = b""

        # State
        self.screen = "login"  # login | main
        self.tab = 0  # 0=Search 1=Favs 2=Playlists 3=History 4=EQ
        self.login_input = initial_user
        self.status_msg = ""
        self.status_is_err = False
        self.status_until = 0.0

        # Search tab state
        self.search_query = ""
        self.search_typing = True
        self.search_mode = "fav"  # fav | yt | yt_loading
        self.search_results: list[dict] = []
        self.search_gen = 0
        self._lock = threading.Lock()

        # Selection & scrolling per view
        self.sel = 0
        self.scroll = 0
        self.fav_filter = ""
        self.fav_filtering = False

        # Playlist view state
        self.pl_open_name = ""
        self.pl_open_path = ""
        self.pl_tracks: list[tuple[str, str]] = []
        self.pl_add_mode = ""  # "" | "yt" | "fav"

        # Modal input / confirm dialog
        # modal = None or dict(kind, title, prompt, value, on_submit, step, extra)
        self.modal: Optional[dict] = None

        # Temp Lua script for nowplaying_ui.py
        self._tmp_dir = tempfile.mkdtemp(prefix="tommyfi_tui_")
        self._lua_path = os.path.join(self._tmp_dir, "reason.lua")
        with open(self._lua_path, "w", encoding="utf-8") as f:
            f.write(MPV_REASON_LUA)
        self._use_node_js = (shutil.which("deno") is None) and (shutil.which("node") is not None)

        self._refresh_search_favs()

    def cleanup(self) -> None:
        shutil.rmtree(self._tmp_dir, ignore_errors=True)

    def _set_status(self, msg: str, err: bool = False, ttl: float = 3.5) -> None:
        self.status_msg = msg
        self.status_is_err = err
        self.status_until = time.monotonic() + ttl
        self.dirty = True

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

    def _c(self, code: str) -> str:
        return "" if self.no_color else code

    # ---- Key parsing ----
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
                    elif code == ord("Z"):
                        keys.append("SHIFT_TAB")
                    elif code in (ord("5"), ord("6")) and i + 3 < len(buf) and buf[i + 3] == ord("~"):
                        keys.append("PGUP" if code == ord("5") else "PGDN")
                        i += 4
                        continue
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

    # ---- Data refreshes ----
    def _refresh_search_favs(self) -> None:
        self.search_mode = "fav"
        q = norm_search(self.search_query)
        if not q:
            items = [{"title": t, "url": u, "tag": "fav"} for t, u in self.db.favourites]
        else:
            items = [
                {"title": t, "url": u, "tag": "fav"}
                for t, u in self.db.favourites
                if q in norm_search(t)
            ]
        self.search_results = items
        self.sel = 0
        self.scroll = 0
        self.dirty = True

    def _start_yt_search(self, query: str, target: str = "search") -> None:
        """target='search' populates Search tab; target='pl_add' opens selection modal."""
        q = query.strip()
        if not q:
            self._set_status("Enter a search query first.", err=True)
            return
        self.search_gen += 1
        gen = self.search_gen
        if target == "search":
            self.search_mode = "yt_loading"
            self.search_results = []
            self.sel = 0
            self.scroll = 0
            self.dirty = True
        else:
            self._set_status(f"Searching YouTube for '{q}'...", ttl=15.0)

        def worker() -> None:
            items: list[dict] = []
            err = ""
            if not os.path.isfile(YT_SEARCH) or not os.access(YT_SEARCH, os.X_OK):
                err = "ytsearch.sh not found or not executable"
            else:
                try:
                    proc = subprocess.run(
                        [YT_SEARCH, "-n", "12", q],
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
                                items.append({
                                    "title": parts[1],
                                    "channel": parts[2],
                                    "dur": parts[3],
                                    "url": parts[4],
                                    "tag": parts[3],
                                })
                except (subprocess.SubprocessError, OSError):
                    err = "YouTube search timed out"

            with self._lock:
                if gen != self.search_gen:
                    return
                if target == "search":
                    self.search_mode = "yt"
                    self.search_results = items
                    self.sel = 0
                    self.scroll = 0
                    if err:
                        self._set_status(err, err=True)
                    elif not items:
                        self._set_status(f"No YouTube results for '{q}'.", err=True)
                    else:
                        self._set_status(f"YouTube: {len(items)} results for '{q}'.")
                else:
                    if err or not items:
                        self._set_status(err or f"No YouTube results for '{q}'.", err=True)
                    else:
                        self.modal = {
                            "kind": "pick_add",
                            "title": f"Add from YouTube: {q}",
                            "items": items,
                            "sel": 0,
                            "scroll": 0,
                        }
                        self.status_msg = ""
                self.dirty = True

        threading.Thread(target=worker, daemon=True).start()

    def _filtered_favs(self) -> list[tuple[str, str]]:
        q = norm_search(self.fav_filter)
        if not q:
            return list(self.db.favourites)
        return [(t, u) for t, u in self.db.favourites if q in norm_search(t)]

    def _open_playlist(self, name: str, path: str) -> None:
        self.pl_open_name = name
        self.pl_open_path = path
        self.pl_tracks = self.db.load_playlist_tracks(path)
        self.sel = 0
        self.scroll = 0
        self.dirty = True

    def _close_playlist(self) -> None:
        self.pl_open_name = ""
        self.pl_open_path = ""
        self.pl_tracks = []
        self.sel = 0
        self.scroll = 0
        self.dirty = True

    def _switch_tab(self, idx: int) -> None:
        self.tab = idx % len(TABS)
        self.sel = 0
        self.scroll = 0
        self.fav_filtering = False
        if self.tab == 0:
            self.search_typing = True
        elif self.tab == 2:
            self._close_playlist()
        self.dirty = True

    def _launch_spatial(self, title: str, url: str) -> None:
        if not os.path.isfile(SPATIAL_BIN) or not os.path.isfile(SPATIAL_UI):
            self._set_status("CUDA spatial engine not built (run: make -C spatial).", err=True)
            return
        self.db.update_history(title, url)
        stdin_fd = sys.stdin.fileno()
        self._write_stdout(b"\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
        if self._orig_termios is not None:
            termios.tcsetattr(stdin_fd, termios.TCSADRAIN, self._orig_termios)
        prev_winch = signal.signal(signal.SIGWINCH, signal.SIG_DFL)
        rc = 0
        try:
            proc = subprocess.run(
                [sys.executable, SPATIAL_UI, "--title", title, "--url", url],
                check=False,
            )
            rc = proc.returncode
        finally:
            signal.signal(signal.SIGWINCH, prev_winch)
            tty.setcbreak(stdin_fd)
            self._write_stdout(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l")
            self.rows, self.cols = get_term_size()
            self.dirty = True
        if rc != 0:
            self._set_status("Spatial stage closed with an error.", err=True)
        else:
            self._set_status(f"Returned from 3D Spatial: '{title}'")

    # ---- Playback handoff to nowplaying_ui.py ----
    def _run_nowplaying(self, title: str, url: str, context: str) -> tuple[int, str, str]:
        reason_file = os.path.join(self._tmp_dir, "end_reason")
        action_file = os.path.join(self._tmp_dir, "action")
        for p in (reason_file, action_file):
            try:
                os.remove(p)
            except OSError:
                pass

        cmd = [
            sys.executable,
            NOWPLAYING_UI,
            "--title",
            title,
            "--url",
            url,
            "--eq",
            self.db.active_eq,
            "--context",
            context,
            "--reason-file",
            reason_file,
            "--lua-script",
            self._lua_path,
            "--fav-db",
            FAVOURITES_DB,
            "--playlists-dir",
            self.db.playlists_dir(),
            "--yt-search",
            YT_SEARCH,
            "--action-file",
            action_file,
        ]
        if self.db.active_eq_af:
            cmd.extend(["--eq-af", self.db.active_eq_af])
        if self._use_node_js:
            cmd.append("--use-node-js")

        # Temporarily restore terminal before handing control to nowplaying_ui.py.
        stdin_fd = sys.stdin.fileno()
        self._write_stdout(b"\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
        if self._orig_termios is not None:
            termios.tcsetattr(stdin_fd, termios.TCSADRAIN, self._orig_termios)
        prev_winch = signal.signal(signal.SIGWINCH, signal.SIG_DFL)

        rc = 0
        try:
            proc = subprocess.run(cmd, check=False)
            rc = proc.returncode
        finally:
            signal.signal(signal.SIGWINCH, prev_winch)
            tty.setcbreak(stdin_fd)
            self._write_stdout(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l")
            self.rows, self.cols = get_term_size()
            self.dirty = True

        reason = ""
        action = ""
        if os.path.isfile(reason_file):
            try:
                reason = open(reason_file, "r", encoding="utf-8").read().strip()
            except OSError:
                pass
        if os.path.isfile(action_file):
            try:
                action = open(action_file, "r", encoding="utf-8").read().strip()
            except OSError:
                pass
        return rc, reason, action

    def _play_session(
        self,
        pl_name: str,
        titles: list[str],
        urls: list[str],
        start_idx: int = 0,
        is_playlist: bool = True,
    ) -> None:
        if not titles or start_idx >= len(titles):
            return
        if not os.path.isfile(NOWPLAYING_UI):
            self._set_status("nowplaying_ui.py not found.", err=True)
            return

        # Iterative queue loop handles jump actions from mini-search cleanly.
        cur_pl_name = pl_name
        session_t = list(titles)
        session_u = list(urls)
        base_len = len(session_t)
        pos = start_idx
        cur_is_pl = is_playlist
        seen: set[str] = set()
        yt_queue: list[tuple[str, str]] = []
        consecutive_fails = 0
        last_t, last_u = session_t[pos], session_u[pos]

        while True:
            if pos >= len(session_t):
                if not yt_queue:
                    self._show_loading_banner("Finding next related track on YouTube...")
                    yt_queue = fetch_related_tracks(last_t, last_u, seen)
                nxt = None
                while yt_queue:
                    cand_t, cand_u = yt_queue.pop(0)
                    if autoplay_key(cand_t, cand_u) not in seen:
                        nxt = (cand_t, cand_u)
                        break
                if nxt is None:
                    self._set_status("Autoplay: no more related tracks found.")
                    return
                session_t.append(nxt[0])
                session_u.append(nxt[1])

            ct, cu = session_t[pos], session_u[pos]
            last_t, last_u = ct, cu
            seen.add(autoplay_key(ct, cu))

            if cur_is_pl and pos < base_len:
                ctx = f"Playlist '{cur_pl_name}' ({pos + 1}/{base_len})"
            elif pos > 0 or cur_is_pl:
                ctx = "YouTube Autoplay"
            else:
                ctx = "Now Playing"

            rc, reason, action = self._run_nowplaying(ct, cu, ctx)

            if reason == "jump" and action:
                self.db.update_history(ct, cu)
                kind, _, rest = action.partition("\t")
                if kind == "track":
                    nt, _, nu = rest.partition("\t")
                    if nt and nu:
                        cur_pl_name = ""
                        session_t = [nt]
                        session_u = [nu]
                        base_len = 1
                        pos = 0
                        cur_is_pl = False
                        seen = set()
                        yt_queue = []
                        consecutive_fails = 0
                        continue
                elif kind == "playlist":
                    parts = rest.split("\t")
                    req_pl = parts[0] if parts else ""
                    s_idx = int(parts[1]) if len(parts) > 1 and parts[1].isdigit() else 0
                    shuf = parts[2] == "1" if len(parts) > 2 else False
                    pl_path = os.path.join(self.db.playlists_dir(), f"{req_pl}.csv")
                    tracks = self.db.load_playlist_tracks(pl_path)
                    if tracks:
                        if shuf:
                            random.shuffle(tracks)
                            cur_pl_name = f"{req_pl} (shuffled)"
                            s_idx = 0
                        else:
                            cur_pl_name = req_pl
                        session_t = [t for t, _ in tracks]
                        session_u = [u for _, u in tracks]
                        base_len = len(session_t)
                        pos = min(s_idx, base_len - 1)
                        cur_is_pl = True
                        seen = set()
                        yt_queue = []
                        consecutive_fails = 0
                        continue
                    self._set_status(f"Playlist '{req_pl}' is empty or missing.", err=True)
                    return
                elif kind == "spatial":
                    nt, _, nu = rest.partition("\t")
                    if nt and nu:
                        self._launch_spatial(nt, nu)
                    return
                elif kind == "cmd":
                    self._handle_piped_cmd(rest)
                    return

            if rc == 0:
                if reason not in ("next", "prev", "jump", "quit", "stop"):
                    st, _ = self.db.add_track_to_csv(FAVOURITES_DB, ct, cu)
                    if st == "added":
                        self._set_status(f"Auto-saved '{ct}' to favourites.")
                self.db.update_history(ct, cu)
            else:
                self._set_status(f"Playback failed (mpv exit {rc}).", err=True)

            if reason in ("quit", "stop") or rc in (4, 130):
                return
            if reason == "prev":
                consecutive_fails = 0
                pos = max(0, pos - 1)
            elif reason == "next":
                consecutive_fails = 0
                pos += 1
            elif rc == 0 and reason == "eof":
                consecutive_fails = 0
                pos += 1
            elif rc == 0:
                return
            else:
                consecutive_fails += 1
                if consecutive_fails >= 3:
                    self._set_status("Stopped autoplay after 3 playback failures.", err=True)
                    return
                pos += 1

    def _handle_piped_cmd(self, raw: str) -> None:
        raw = raw.strip()
        if raw == "!shuffle":
            self._shuffle_favs()
        elif raw == "!eq":
            self._switch_tab(4)
        elif raw.startswith("!eq "):
            ok, msg = self.db.set_eq_profile(raw[4:].strip())
            self._set_status(msg, err=not ok)
        elif raw == "!history":
            self._switch_tab(3)
        elif raw == "!pl":
            self._switch_tab(2)
        elif raw.startswith("!pl "):
            self._switch_tab(2)
            req = raw[4:].strip()
            for name, path, _ in self.db.list_playlists():
                if name.lower() == req.lower():
                    self._open_playlist(name, path)
                    return
            self._open_create_playlist_modal(prefill=req)
        elif raw == "!add":
            self._switch_tab(1)
            self._open_add_fav_modal()
        elif raw == "!delete":
            self._switch_tab(1)
            self._set_status("Highlight a favourite and press [d] to delete.")
        elif raw == "log":
            self.screen = "login"
            self.login_input = ""
            self.dirty = True

    def _shuffle_favs(self) -> None:
        if not self.db.favourites:
            self._set_status("Your favourites list is empty.", err=True)
            return
        tracks = list(self.db.favourites)
        random.shuffle(tracks)
        self._play_session("Favourites (shuffled)", [t for t, _ in tracks], [u for _, u in tracks], 0, True)

    def _show_loading_banner(self, text: str) -> None:
        r = max(1, self.rows // 2)
        c = max(1, (self.cols - display_width(text)) // 2)
        self._write_stdout(f"\x1b[2J\x1b[{r};{c}H{self._c('\x1b[36m')}{text}{self._c('\x1b[0m')}".encode("utf-8"))

    # ---- Modals ----
    def _open_create_playlist_modal(self, prefill: str = "") -> None:
        self.modal = {
            "kind": "input",
            "title": "New Playlist",
            "prompt": "Name: ",
            "value": prefill,
            "action": "create_pl",
        }
        self.dirty = True

    def _open_add_fav_modal(self) -> None:
        if self.db.role != "admin":
            self._set_status("Permission denied: only admins can add favourites.", err=True)
            return
        self.modal = {
            "kind": "input",
            "title": "Add Favourite (1/2)",
            "prompt": "Title: ",
            "value": "",
            "action": "add_fav_title",
        }
        self.dirty = True

    def _handle_modal_key(self, key: str) -> None:
        m = self.modal
        if m is None:
            return
        if key == "ESC":
            self.modal = None
            self.dirty = True
            return

        kind = m["kind"]
        if kind == "confirm":
            if key in ("y", "Y", "\r", "\n"):
                act = m["action"]
                self.modal = None
                if act == "del_fav":
                    ok = self.db.delete_favourite(m["title_val"], m["url_val"])
                    self._set_status(
                        f"Deleted '{m['title_val']}'." if ok else "Could not delete song.",
                        err=not ok,
                    )
                    self._refresh_search_favs()
                elif act == "del_pl":
                    ok, msg = self.db.delete_playlist(m["path"], m["pl_name"])
                    self._set_status(msg, err=not ok)
                elif act == "del_pl_track":
                    rem = self.db.remove_track_from_playlist(m["path"], m["idx"])
                    self.pl_tracks = self.db.load_playlist_tracks(m["path"])
                    self.sel = min(self.sel, max(0, len(self.pl_tracks) + 1))
                    self._set_status(
                        f"Removed '{rem}'." if rem else "Could not remove track.",
                        err=rem is None,
                    )
                self.dirty = True
            elif key in ("n", "N"):
                self.modal = None
                self.dirty = True
            return

        if kind == "pick_add":
            items = m["items"]
            if key == "UP" and items:
                m["sel"] = (m["sel"] - 1) % len(items)
                self.dirty = True
            elif key == "DOWN" and items:
                m["sel"] = (m["sel"] + 1) % len(items)
                self.dirty = True
            elif key in ("\r", "\n") and items:
                chosen = items[m["sel"]]
                st, msg = self.db.add_track_to_csv(self.pl_open_path, chosen["title"], chosen["url"])
                self.pl_tracks = self.db.load_playlist_tracks(self.pl_open_path)
                self._set_status(msg if st != "added" else f"Added '{chosen['title']}' to '{self.pl_open_name}'.", err=(st == "err"))
                self.modal = None
                self.dirty = True
            return

        # Text input modal
        if key in ("\r", "\n"):
            val = m["value"].strip()
            act = m["action"]
            if act == "create_pl":
                ok, name, msg = self.db.create_playlist(val)
                self._set_status(msg, err=not ok)
                self.modal = None
                if ok:
                    self._open_playlist(name, os.path.join(self.db.playlists_dir(), f"{name}.csv"))
            elif act == "add_fav_title":
                if not val:
                    self._set_status("Title cannot be empty.", err=True)
                    self.modal = None
                else:
                    self.modal = {
                        "kind": "input",
                        "title": "Add Favourite (2/2)",
                        "prompt": "URL: ",
                        "value": "",
                        "action": "add_fav_url",
                        "song_title": val,
                    }
            elif act == "add_fav_url":
                st, msg = self.db.add_track_to_csv(FAVOURITES_DB, m["song_title"], val)
                self._set_status(msg, err=(st == "err"))
                self._refresh_search_favs()
                self.modal = None
            elif act == "pl_add_yt":
                self.modal = None
                self._start_yt_search(val, target="pl_add")
            elif act == "pl_add_fav":
                q = norm_search(val)
                matches = [
                    {"title": t, "url": u, "tag": "fav"}
                    for t, u in sorted(self.db.favourites, key=lambda x: x[0].lower())
                    if (not q) or q in norm_search(t)
                ]
                if not matches:
                    self._set_status(f"No favourites matching '{val}'.", err=True)
                    self.modal = None
                else:
                    self.modal = {
                        "kind": "pick_add",
                        "title": "Add from Favourites",
                        "items": matches,
                        "sel": 0,
                        "scroll": 0,
                    }
            self.dirty = True
        elif key in ("\x7f", "\x08"):
            m["value"] = m["value"][:-1]
            self.dirty = True
        elif key == "\x15":
            m["value"] = ""
            self.dirty = True
        elif len(key) == 1 and ord(key) >= 32:
            m["value"] += key
            self.dirty = True

    # ---- Key handling ----
    def _handle_key(self, key: str) -> None:
        if key == "\x03":  # Ctrl-C
            self.running = False
            return

        if self.screen == "login":
            if key in ("\r", "\n"):
                name = self.login_input.strip()
                if not name:
                    known = self.db.known_users()
                    name = known[0] if known else "default"
                self.db.login(name)
                self.screen = "main"
                self.tab = 0
                self.search_typing = True
                self._refresh_search_favs()
                self._set_status(f"Welcome, {self.db.username} ({self.db.role}) | EQ: {self.db.active_eq}")
            elif key in ("\x7f", "\x08"):
                self.login_input = self.login_input[:-1]
                self.dirty = True
            elif key == "\x15":
                self.login_input = ""
                self.dirty = True
            elif key == "ESC":
                self.running = False
            elif len(key) == 1 and ord(key) >= 32:
                self.login_input += key
                self.dirty = True
            return

        if self.modal is not None:
            self._handle_modal_key(key)
            return

        # Active text-entry modes
        if self.tab == 0 and self.search_typing:
            if key == "\t":
                self.search_typing = False
                self._switch_tab(self.tab + 1)
                return
            if key == "ESC":
                self.search_typing = False
                self.dirty = True
                return
            if key == "UP" and self.search_results:
                self.sel = (self.sel - 1) % len(self.search_results)
                self.dirty = True
                return
            if key == "DOWN" and self.search_results:
                self.sel = (self.sel + 1) % len(self.search_results)
                self.dirty = True
                return
            if key == "\x19":  # Ctrl-Y -> search YouTube directly
                q = self.search_query.strip()
                if q.startswith("!yt "):
                    q = q[4:].strip()
                self._start_yt_search(q, target="search")
                return
            if key in ("\r", "\n"):
                raw = self.search_query.strip()
                if raw.startswith("!"):
                    if raw == "!yt":
                        self.search_query = "!yt "
                        self._set_status("Type a song name after !yt and press Enter.")
                    elif raw.startswith("!yt "):
                        self._start_yt_search(raw[4:].strip(), target="search")
                    else:
                        self.search_query = ""
                        self._handle_piped_cmd(raw)
                    return
                if raw == "log":
                    self.search_query = ""
                    self._handle_piped_cmd("log")
                    return
                if self.search_results and 0 <= self.sel < len(self.search_results):
                    item = self.search_results[self.sel]
                    self._play_session("", [item["title"]], [item["url"]], 0, False)
                elif raw and self.search_mode == "fav":
                    self._start_yt_search(raw, target="search")
                return
            if key in ("\x7f", "\x08"):
                self.search_query = self.search_query[:-1]
                self._refresh_search_favs()
                return
            if key == "\x15":
                self.search_query = ""
                self._refresh_search_favs()
                return
            if len(key) == 1 and ord(key) >= 32:
                self.search_query += key
                self._refresh_search_favs()
                return
            return

        if self.tab == 1 and self.fav_filtering:
            if key in ("ESC", "\r", "\n"):
                self.fav_filtering = False
                self.dirty = True
            elif key in ("\x7f", "\x08"):
                self.fav_filter = self.fav_filter[:-1]
                self.sel = 0
                self.scroll = 0
                self.dirty = True
            elif key == "\x15":
                self.fav_filter = ""
                self.sel = 0
                self.scroll = 0
                self.dirty = True
            elif len(key) == 1 and ord(key) >= 32:
                self.fav_filter += key
                self.sel = 0
                self.scroll = 0
                self.dirty = True
            return

        # Global navigation shortcuts
        if key in ("q", "Q"):
            self.running = False
            return
        if key == "\t":
            self._switch_tab(self.tab + 1)
            return
        if key == "SHIFT_TAB":
            self._switch_tab(self.tab - 1)
            return
        if key in ("1", "2", "3", "4", "5"):
            self._switch_tab(int(key) - 1)
            return
        if key == "u":
            self.screen = "login"
            self.login_input = ""
            self.dirty = True
            return
        if key == "/":
            if self.tab == 1:
                self.fav_filtering = True
                self.dirty = True
            else:
                self._switch_tab(0)
            return

        # Tab-specific handling
        if self.tab == 0:
            if key == "UP" and self.search_results:
                self.sel = (self.sel - 1) % len(self.search_results)
                self.dirty = True
            elif key == "DOWN" and self.search_results:
                self.sel = (self.sel + 1) % len(self.search_results)
                self.dirty = True
            elif key in ("y", "Y"):
                q = self.search_query.strip()
                if q.startswith("!yt "):
                    q = q[4:].strip()
                self._start_yt_search(q, target="search")
            elif key in ("s", "S"):
                self._shuffle_favs()
            elif key in ("x", "X") and self.search_results:
                item = self.search_results[self.sel]
                self._launch_spatial(item["title"], item["url"])
            elif key in ("\r", "\n") and self.search_results:
                item = self.search_results[self.sel]
                self._play_session("", [item["title"]], [item["url"]], 0, False)

        elif self.tab == 1:
            favs = self._filtered_favs()
            if key == "UP" and favs:
                self.sel = (self.sel - 1) % len(favs)
                self.dirty = True
            elif key == "DOWN" and favs:
                self.sel = (self.sel + 1) % len(favs)
                self.dirty = True
            elif key == "PGUP" and favs:
                self.sel = max(0, self.sel - 10)
                self.dirty = True
            elif key == "PGDN" and favs:
                self.sel = min(len(favs) - 1, self.sel + 10)
                self.dirty = True
            elif key in ("x", "X") and favs:
                t, u = favs[self.sel]
                self._launch_spatial(t, u)
            elif key in ("\r", "\n") and favs:
                t, u = favs[self.sel]
                self._play_session("", [t], [u], 0, False)
            elif key in ("s", "S"):
                self._shuffle_favs()
            elif key in ("a", "A"):
                self._open_add_fav_modal()
            elif key in ("d", "D") and favs:
                if self.db.role != "admin":
                    self._set_status("Permission denied: only admins can delete favourites.", err=True)
                else:
                    t, u = favs[self.sel]
                    self.modal = {
                        "kind": "confirm",
                        "title": "Delete Favourite",
                        "prompt": f"Delete '{t}'? [y/N]",
                        "action": "del_fav",
                        "title_val": t,
                        "url_val": u,
                    }
                    self.dirty = True

        elif self.tab == 2:
            if self.pl_open_path:
                total = (2 + len(self.pl_tracks)) if self.pl_tracks else 0
                if key == "ESC":
                    self._close_playlist()
                elif key == "UP" and total:
                    self.sel = (self.sel - 1) % total
                    self.dirty = True
                elif key == "DOWN" and total:
                    self.sel = (self.sel + 1) % total
                    self.dirty = True
                elif key in ("\r", "\n") and total:
                    ts = [t for t, _ in self.pl_tracks]
                    us = [u for _, u in self.pl_tracks]
                    if self.sel == 0:
                        self._play_session(self.pl_open_name, ts, us, 0, True)
                    elif self.sel == 1:
                        paired = list(self.pl_tracks)
                        random.shuffle(paired)
                        self._play_session(
                            f"{self.pl_open_name} (shuffled)",
                            [t for t, _ in paired],
                            [u for _, u in paired],
                            0,
                            True,
                        )
                    else:
                        self._play_session(self.pl_open_name, ts, us, self.sel - 2, True)
                elif key in ("s", "S") and self.pl_tracks:
                    paired = list(self.pl_tracks)
                    random.shuffle(paired)
                    self._play_session(
                        f"{self.pl_open_name} (shuffled)",
                        [t for t, _ in paired],
                        [u for _, u in paired],
                        0,
                        True,
                    )
                elif key in ("y", "Y"):
                    self.modal = {
                        "kind": "input",
                        "title": f"Add from YouTube → {self.pl_open_name}",
                        "prompt": "Search: ",
                        "value": "",
                        "action": "pl_add_yt",
                    }
                    self.dirty = True
                elif key in ("f", "F"):
                    self.modal = {
                        "kind": "input",
                        "title": f"Add from Favourites → {self.pl_open_name}",
                        "prompt": "Filter (Enter=all): ",
                        "value": "",
                        "action": "pl_add_fav",
                    }
                    self.dirty = True
                elif key in ("x", "X") and self.pl_tracks and self.sel >= 2:
                    t, u = self.pl_tracks[self.sel - 2]
                    self._launch_spatial(t, u)
                elif key in ("d", "D") and self.pl_tracks and self.sel >= 2:
                    idx = self.sel - 2
                    t = self.pl_tracks[idx][0]
                    self.modal = {
                        "kind": "confirm",
                        "title": "Remove Track",
                        "prompt": f"Remove '{t}' from '{self.pl_open_name}'? [y/N]",
                        "action": "del_pl_track",
                        "path": self.pl_open_path,
                        "idx": idx,
                    }
                    self.dirty = True
            else:
                pls = self.db.list_playlists()
                if key == "UP" and pls:
                    self.sel = (self.sel - 1) % len(pls)
                    self.dirty = True
                elif key == "DOWN" and pls:
                    self.sel = (self.sel + 1) % len(pls)
                    self.dirty = True
                elif key in ("\r", "\n") and pls:
                    name, path, _ = pls[self.sel]
                    self._open_playlist(name, path)
                elif key in ("n", "N"):
                    self._open_create_playlist_modal()
                elif key in ("d", "D") and pls:
                    name, path, _ = pls[self.sel]
                    self.modal = {
                        "kind": "confirm",
                        "title": "Delete Playlist",
                        "prompt": f"Delete playlist '{name}'? [y/N]",
                        "action": "del_pl",
                        "path": path,
                        "pl_name": name,
                    }
                    self.dirty = True

        elif self.tab == 3:
            hist = self.db.load_history()
            if key == "UP" and hist:
                self.sel = (self.sel - 1) % len(hist)
                self.dirty = True
            elif key == "DOWN" and hist:
                self.sel = (self.sel + 1) % len(hist)
                self.dirty = True
            elif key in ("x", "X") and hist:
                t, u, _ = hist[self.sel]
                if u:
                    self._launch_spatial(t, u)
                else:
                    self._set_status("No URL saved for this history item.", err=True)
            elif key in ("\r", "\n") and hist:
                t, u, _ = hist[self.sel]
                if u:
                    self._play_session("", [t], [u], 0, False)
                else:
                    self._switch_tab(0)
                    self.search_query = t
                    self._start_yt_search(t, target="search")

        elif self.tab == 4:
            profiles = self.db.list_eq_profiles()
            if key == "UP" and profiles:
                self.sel = (self.sel - 1) % len(profiles)
                self.dirty = True
            elif key == "DOWN" and profiles:
                self.sel = (self.sel + 1) % len(profiles)
                self.dirty = True
            elif key in ("\r", "\n") and profiles:
                prof = profiles[self.sel]
                ok, msg = self.db.set_eq_profile(prof["name"], persist=True)
                self._set_status(msg, err=not ok)

    # ---- Rendering ----
    def _draw_box_line(self, row: int, inner_text: str, width: int, start_col: int, border_col: str, fg: str = "") -> str:
        rst = self._c("\x1b[0m")
        inner_w = max(1, width - 4)
        txt = truncate_width(inner_text, inner_w)
        pad = " " * max(0, inner_w - display_width(txt))
        return f"\x1b[{row};{start_col}H{border_col}│{rst} {fg}{txt}{pad}{rst} {border_col}│{rst}"

    def _render_login(self) -> None:
        rows, cols = self.rows, self.cols
        em = self._c("\x1b[1;92m")
        cy = self._c("\x1b[36m")
        dim = self._c("\x1b[2;37m")
        wh = self._c("\x1b[1;97m")
        rst = self._c("\x1b[0m")

        box_w = min(54, max(28, cols - 4))
        inner_w = box_w - 4
        known = self.db.known_users()
        hint_users = f"Known: {', '.join(known)}" if known else "Enter any tag to start"

        lines = [
            ("title", "♪  t o m m y f i"),
            ("dim", "Terminal Music Player  •  YouTube  •  EQ"),
            ("blank", ""),
            ("prompt", f"Tag: {self.login_input}_"),
            ("blank", ""),
            ("dim", hint_users),
            ("dim", "[Enter] Login   [Esc] Quit"),
        ]
        total_h = len(lines) + 2
        top = max(1, (rows - total_h) // 2)
        left = max(1, (cols - box_w) // 2 + 1)

        buf = ["\x1b[?25l\x1b[0m\x1b[2J"]
        buf.append(f"\x1b[{top};{left}H{em}╭{'─' * (box_w - 2)}╮{rst}")
        for idx, (style, text) in enumerate(lines):
            r = top + 1 + idx
            if style == "title":
                t = truncate_width(text, inner_w)
                pl = max(0, (inner_w - display_width(t)) // 2)
                pr = max(0, inner_w - display_width(t) - pl)
                buf.append(f"\x1b[{r};{left}H{em}│{rst} {' ' * pl}{em}{t}{rst}{' ' * pr} {em}│{rst}")
            elif style == "prompt":
                t = truncate_width(text, inner_w)
                pad = " " * max(0, inner_w - display_width(t))
                buf.append(f"\x1b[{r};{left}H{em}│{rst} {wh}{t}{pad}{rst} {em}│{rst}")
            elif style == "dim":
                t = truncate_width(text, inner_w)
                pl = max(0, (inner_w - display_width(t)) // 2)
                pr = max(0, inner_w - display_width(t) - pl)
                buf.append(f"\x1b[{r};{left}H{em}│{rst} {' ' * pl}{cy if 'Known' in text else dim}{t}{rst}{' ' * pr} {em}│{rst}")
            else:
                buf.append(f"\x1b[{r};{left}H{em}│{rst}{' ' * (box_w - 2)}{em}│{rst}")
        buf.append(f"\x1b[{top + 1 + len(lines)};{left}H{em}╰{'─' * (box_w - 2)}╯{rst}")
        self._write_stdout("".join(buf).encode("utf-8"))

    def _render_list(
        self,
        buf: list[str],
        start_row: int,
        num_rows: int,
        cols: int,
        rows_data: list[tuple[str, str]],  # (left, right_tag)
        active_marker: int = -1,
    ) -> None:
        if num_rows <= 0:
            return
        sel_bg = self._c("\x1b[1;97;48;2;32;52;48m")
        item_fg = self._c("\x1b[97m")
        tag_fg = self._c("\x1b[36m")
        act_fg = self._c("\x1b[1;92m")
        dim = self._c("\x1b[2;37m")
        rst = self._c("\x1b[0m")

        if not rows_data:
            buf.append(f"\x1b[{start_row};1H\x1b[2K  {dim}(empty){rst}")
            for r in range(start_row + 1, start_row + num_rows):
                buf.append(f"\x1b[{r};1H\x1b[2K")
            return

        self.sel = max(0, min(self.sel, len(rows_data) - 1))
        if self.sel < self.scroll:
            self.scroll = self.sel
        elif self.sel >= self.scroll + num_rows:
            self.scroll = self.sel - num_rows + 1

        inner_w = max(8, cols - 4)
        for i in range(num_rows):
            r = start_row + i
            idx = self.scroll + i
            if idx >= len(rows_data):
                buf.append(f"\x1b[{r};1H\x1b[2K")
                continue
            left_txt, right_txt = rows_data[idx]
            left_txt = sanitize_text(left_txt)
            is_sel = idx == self.sel
            prefix = "▸ " if is_sel else ("* " if idx == active_marker else "  ")
            tag_disp = f"[{right_txt}]" if right_txt else ""
            tag_w = display_width(tag_disp)
            avail_left = max(1, inner_w - display_width(prefix) - (tag_w + 1 if tag_disp else 0))
            trimmed_left = truncate_width(left_txt, avail_left)
            gap = max(0, inner_w - display_width(prefix) - display_width(trimmed_left) - tag_w)
            if is_sel:
                line = f"{prefix}{trimmed_left}{' ' * gap}{tag_disp}"
                pad_end = " " * max(0, cols - 2 - display_width(line))
                buf.append(f"\x1b[{r};1H\x1b[2K {sel_bg}{line}{pad_end}{rst}")
            else:
                lcol = act_fg if idx == active_marker else item_fg
                buf.append(f"\x1b[{r};1H\x1b[2K {lcol}{prefix}{trimmed_left}{rst}{' ' * gap}{tag_fg}{tag_disp}{rst}")

    def _render_eq_curve(self, prof: dict, width: int) -> tuple[str, str]:
        bands = prof["bands"]
        em = self._c("\x1b[38;2;56;224;176m")
        hi = self._c("\x1b[38;2;255;210;90m")
        lo = self._c("\x1b[36m")
        dim = self._c("\x1b[2;37m")
        rst = self._c("\x1b[0m")

        labels = [f"{freq // 1000}k" if freq >= 1000 else str(freq) for freq in EQ_FREQS]
        # 5-col cell per band -> 50 cols total (fits cleanly on 80-col & Termux screens)
        col_w = 5 if width >= 54 else 4
        bar_cells = []
        lbl_cells = []
        for lbl, gain in zip(labels, bands):
            lvl = max(0, min(len(EQ_BARS) - 1, int(round((gain + 6.0) / 12.0 * (len(EQ_BARS) - 1)))))
            bar = EQ_BARS[lvl]
            col = hi if gain > 2.0 else (lo if gain < -0.5 else em)
            val = f"{gain:+.0f}" if col_w == 4 else f"{gain:+.1f}"
            if col_w == 5:
                bar_cells.append(f"{col}{bar}{rst}{dim}{val:<4}{rst}")
            else:
                bar_cells.append(f"{col}{bar}{rst}{dim}{val:<3}{rst}")
            lbl_cells.append(f"{lbl:<{col_w}}")
        return f"{dim}{''.join(lbl_cells)}{rst}", "".join(bar_cells)

    def _render_modal(self, buf: list[str]) -> None:
        m = self.modal
        if m is None:
            return
        rows, cols = self.rows, self.cols
        em = self._c("\x1b[38;2;56;224;176m")
        wh = self._c("\x1b[1;97m")
        sel_bg = self._c("\x1b[1;97;48;2;32;52;48m")
        bg = self._c("\x1b[48;2;16;20;26m")
        dim = self._c("\x1b[2;37m")
        rst = self._c("\x1b[0m")

        box_w = min(max(32, cols - 6), 72)
        inner_w = box_w - 4
        lines: list[tuple[str, str]] = []

        if m["kind"] == "confirm":
            lines.append(("wh", m["prompt"]))
            lines.append(("dim", "[y] Confirm   [n / Esc] Cancel"))
        elif m["kind"] == "input":
            lines.append(("wh", f"{m['prompt']}{m['value']}_"))
            lines.append(("dim", "[Enter] Submit   [Esc] Cancel"))
        elif m["kind"] == "pick_add":
            items = m["items"]
            max_vis = max(1, min(10, rows - 8))
            sel = m["sel"]
            sc = m.get("scroll", 0)
            if sel < sc:
                sc = sel
            elif sel >= sc + max_vis:
                sc = sel - max_vis + 1
            m["scroll"] = sc
            for off, it in enumerate(items[sc:sc + max_vis]):
                idx = sc + off
                tag = f" [{it['tag']}]" if it.get("tag") else ""
                lbl = f"{'▸ ' if idx == sel else '  '}{it['title']}{tag}"
                lines.append(("sel" if idx == sel else "item", lbl))
            lines.append(("dim", "[↑/↓] Move   [Enter] Add   [Esc] Cancel"))

        total_h = len(lines) + 2
        top = max(2, (rows - total_h) // 2)
        left = max(1, (cols - box_w) // 2 + 1)

        title = truncate_width(f" {sanitize_text(m['title'])} ", max(1, box_w - 4))
        dash = max(0, box_w - 3 - display_width(title))
        buf.append(f"\x1b[{top};{left}H{bg}{em}╭─{title}{'─' * dash}╮{rst}")
        for i, (style, text) in enumerate(lines):
            r = top + 1 + i
            txt = truncate_width(sanitize_text(text), inner_w)
            pad = " " * max(0, inner_w - display_width(txt))
            if style == "sel":
                fg = sel_bg
            elif style == "wh":
                fg = wh
            elif style == "dim":
                fg = dim
            else:
                fg = self._c("\x1b[97m")
            buf.append(f"\x1b[{r};{left}H{bg}{em}│ {rst}{bg}{fg}{txt}{pad}{rst}{bg}{em} │{rst}")
        buf.append(f"\x1b[{top + 1 + len(lines)};{left}H{bg}{em}╰{'─' * (box_w - 2)}╯{rst}")

    def render(self) -> None:
        self.dirty = False
        if self.screen == "login":
            self._render_login()
            return

        rows, cols = self.rows, self.cols
        em = self._c("\x1b[1;92m")
        cy = self._c("\x1b[36m")
        dim = self._c("\x1b[2;37m")
        tab_act = self._c("\x1b[1;30;48;2;56;224;176m")
        border = self._c("\x1b[2;32m")
        err_fg = self._c("\x1b[1;31m")
        ok_fg = self._c("\x1b[33m")
        rst = self._c("\x1b[0m")

        buf = ["\x1b[?25l\x1b[0m"]

        # Row 1: Header bar
        brand = " ♪ tommyfi"
        user_info = f"{self.db.username} ({self.db.role}) │ EQ: {self.db.active_eq} "
        gap = max(1, cols - display_width(brand) - display_width(user_info))
        if display_width(brand) + 1 + display_width(user_info) > cols:
            hdr = truncate_width(f"{brand} • {self.db.username} | EQ:{self.db.active_eq}", cols)
            buf.append(f"\x1b[1;1H\x1b[2K{em}{hdr}{rst}")
        else:
            buf.append(f"\x1b[1;1H\x1b[2K{em}{brand}{rst}{' ' * gap}{cy}{user_info}{rst}")

        # Row 2: Tab strip
        tab_parts = [" "]
        for i, name in enumerate(TABS):
            lbl = f" {i + 1}:{name} "
            if i == self.tab:
                tab_parts.append(f"{tab_act}{lbl}{rst} ")
            else:
                tab_parts.append(f"{dim}{lbl}{rst} ")
        buf.append(f"\x1b[2;1H\x1b[2K{''.join(tab_parts)}")

        # Row 3: Divider
        buf.append(f"\x1b[3;1H\x1b[2K{border}{'─' * cols}{rst}")

        # Body rows: 4 .. (rows - 2)
        body_start = 4
        body_end = max(body_start, rows - 2)
        body_h = max(1, body_end - body_start + 1)

        # Render active tab content
        if self.tab == 0:
            mode_lbl = "YT searching..." if self.search_mode == "yt_loading" else ("YouTube" if self.search_mode == "yt" else "Favourites")
            cursor = "_" if self.search_typing else ""
            prompt_line = truncate_width(f" / {self.search_query}{cursor}   [{mode_lbl}]", cols)
            buf.append(f"\x1b[{body_start};1H\x1b[2K{em}{prompt_line}{rst}")
            buf.append(f"\x1b[{body_start + 1};1H\x1b[2K{dim} {'─' * max(0, cols - 2)}{rst}")
            rows_data = [
                (
                    f"{i + 1:2d}) {it['title']}" + (f" — {it['channel']}" if it.get("channel") else ""),
                    it.get("tag", ""),
                )
                for i, it in enumerate(self.search_results)
            ]
            self._render_list(buf, body_start + 2, max(0, body_h - 2), cols, rows_data)
            hints = "[Enter] Play/YT  [Ctrl-Y] YT  [Tab] Tabs  [Esc] Nav  [q] Quit"

        elif self.tab == 1:
            favs = self._filtered_favs()
            filt_hdr = f" Favourites ({len(favs)})"
            if self.fav_filtering or self.fav_filter:
                filt_hdr += f"  filter: {self.fav_filter}{'_' if self.fav_filtering else ''}"
            buf.append(f"\x1b[{body_start};1H\x1b[2K{cy}{truncate_width(filt_hdr, cols)}{rst}")
            rows_data = [(f"{i + 1:2d}) {t}", "fav") for i, (t, _) in enumerate(favs)]
            self._render_list(buf, body_start + 1, max(0, body_h - 1), cols, rows_data)
            hints = "[Enter] Play  [x] 3D  [s] Shuffle  [/] Filter  [a] Add  [d] Del  [q] Quit"

        elif self.tab == 2:
            if self.pl_open_path:
                buf.append(f"\x1b[{body_start};1H\x1b[2K{cy}{truncate_width(f' Playlist: {self.pl_open_name} ({len(self.pl_tracks)} songs)', cols)}{rst}")
                rows_data: list[tuple[str, str]] = []
                if self.pl_tracks:
                    rows_data.append(("▶ Play all", "all"))
                    rows_data.append(("⇄ Shuffle playlist", "shuf"))
                    for i, (t, _) in enumerate(self.pl_tracks):
                        rows_data.append((f"{i + 1:2d}) {t}", "pl"))
                self._render_list(buf, body_start + 1, max(0, body_h - 1), cols, rows_data)
                hints = "[Enter] Play  [s] Shuffle  [y] +YT  [f] +Fav  [d] Rm  [Esc] Back"
            else:
                pls = self.db.list_playlists()
                buf.append(f"\x1b[{body_start};1H\x1b[2K{cy} Your Playlists ({len(pls)}){rst}")
                rows_data = [(f"{i + 1:2d}) {name}", f"{cnt} songs") for i, (name, _, cnt) in enumerate(pls)]
                self._render_list(buf, body_start + 1, max(0, body_h - 1), cols, rows_data)
                hints = "[Enter] Open  [n] New  [d] Delete  [Tab] Tabs  [q] Quit"

        elif self.tab == 3:
            hist = self.db.load_history()
            buf.append(f"\x1b[{body_start};1H\x1b[2K{cy} Listening History ({len(hist)}){rst}")
            rows_data = [(f"{i + 1:2d}) {t}", tag) for i, (t, _, tag) in enumerate(hist)]
            self._render_list(buf, body_start + 1, max(0, body_h - 1), cols, rows_data)
            hints = "[Enter] Play  [Tab] Tabs  [/] Search  [u] User  [q] Quit"

        else:  # EQ tab
            profiles = self.db.list_eq_profiles()
            buf.append(f"\x1b[{body_start};1H\x1b[2K{cy} EQ Profiles (active: {self.db.active_eq}){rst}")
            active_idx = next((i for i, p in enumerate(profiles) if p["name"] == self.db.active_eq), 0)
            rows_data = [(f"{i}) {p['desc'] or p['name']}", "on" if i == active_idx else "") for i, p in enumerate(profiles)]
            list_h = max(1, body_h - 4) if body_h >= 7 else max(0, body_h - 1)
            self._render_list(buf, body_start + 1, list_h, cols, rows_data, active_marker=active_idx)
            if body_h >= 7 and profiles:
                cur_prof = profiles[min(self.sel, len(profiles) - 1)]
                curve_row = body_start + 1 + list_h
                buf.append(f"\x1b[{curve_row};1H\x1b[2K{border}{'─' * cols}{rst}")
                eq_lbl_row, eq_bar_row = self._render_eq_curve(cur_prof, max(10, cols - 2))
                extras = []
                if cur_prof["bs2b"]:
                    extras.append("bs2b")
                if cur_prof["loudnorm"]:
                    extras.append("loudnorm")
                extra_s = f"  [{', '.join(extras)}]" if extras else ""
                buf.append(f"\x1b[{curve_row + 1};1H\x1b[2K {eq_lbl_row}")
                buf.append(f"\x1b[{curve_row + 2};1H\x1b[2K {eq_bar_row}{cy}{extra_s}{rst}")
            hints = "[↑/↓] Preview  [Enter] Apply  [Tab] Tabs  [u] User  [q] Quit"

        # Bottom divider + status/keybar
        if rows >= 3:
            buf.append(f"\x1b[{rows - 1};1H\x1b[2K{border}{'─' * cols}{rst}")
        if self.status_msg and time.monotonic() < self.status_until:
            col = err_fg if self.status_is_err else ok_fg
            buf.append(f"\x1b[{rows};1H\x1b[2K {col}{truncate_width(self.status_msg, max(1, cols - 2))}{rst}")
        else:
            buf.append(f"\x1b[{rows};1H\x1b[2K {dim}{truncate_width(hints, max(1, cols - 2))}{rst}")

        if self.modal is not None:
            self._render_modal(buf)

        self._write_stdout("".join(buf).encode("utf-8"))

    # ---- Main loop ----
    def run(self) -> int:
        stdin_fd = sys.stdin.fileno()
        self._orig_termios = termios.tcgetattr(stdin_fd)

        def on_winch(_signum, _frame):
            self.resized = True

        prev_winch = signal.signal(signal.SIGWINCH, on_winch)
        try:
            tty.setcbreak(stdin_fd)
            self._write_stdout(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l")
            if self.initial_user:
                self.db.login(self.initial_user)
                self.screen = "main"
                self._refresh_search_favs()
                self._set_status(f"Welcome, {self.db.username} ({self.db.role}) | EQ: {self.db.active_eq}")

            while self.running:
                if self.resized:
                    self.resized = False
                    self.rows, self.cols = get_term_size()
                    self._write_stdout(b"\x1b[0m\x1b[2J")
                    self.dirty = True

                if self.status_msg and time.monotonic() >= self.status_until:
                    self.status_msg = ""
                    self.dirty = True

                if self.dirty:
                    self.render()

                try:
                    ready, _, _ = select.select([stdin_fd], [], [], 0.05)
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

                for key in keys:
                    self._handle_key(key)
                    if not self.running:
                        break
        finally:
            signal.signal(signal.SIGWINCH, prev_winch)
            self._write_stdout(b"\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
            termios.tcsetattr(stdin_fd, termios.TCSADRAIN, self._orig_termios)
            self.cleanup()
        return 0


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="tommyfi full-screen terminal UI")
    p.add_argument("-u", "--user", default="", help="Skip login prompt and sign in as this user")
    return p.parse_args()


def main() -> int:
    return TommyfiTUI(initial_user=parse_args().user).run()


if __name__ == "__main__":
    raise SystemExit(main())
