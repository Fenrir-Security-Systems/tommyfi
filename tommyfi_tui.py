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
import json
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
from typing import Any, Callable, Optional

try:
    import thumbnail_ascii
except Exception:
    thumbnail_ascii = None  # type: ignore[assignment]

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.join(SCRIPT_DIR, "tommyfi_data")
FAVOURITES_DB = os.path.join(DATA_DIR, "favourites.csv")
USERS_DB = os.path.join(DATA_DIR, "users.csv")
PLAYLISTS_ROOT = os.path.join(DATA_DIR, "playlists")
EQ_DIR = os.path.join(SCRIPT_DIR, "eq_profiles")
YT_SEARCH = os.path.join(SCRIPT_DIR, "ytsearch.sh")
SPATIAL_BIN = os.path.join(SCRIPT_DIR, "spatial", "tommyfi_spatial")
SPATIAL_UI = os.path.join(SCRIPT_DIR, "spatial_ui.py")
BEATS_BIN = os.path.join(SCRIPT_DIR, "beats", "tommyfi_beats")
BEATS_UI = os.path.join(SCRIPT_DIR, "beatmaker_ui.py")
MIXER_BIN = os.path.join(SCRIPT_DIR, "mixer", "tommyfi_mixer")
MIXER_UI = os.path.join(SCRIPT_DIR, "mixer_ui.py")
NOWPLAYING_UI = os.path.join(SCRIPT_DIR, "nowplaying_ui.py")

EQ_FREQS = (31, 62, 125, 250, 500, 1000, 2000, 4000, 8000, 16000)
EQ_BARS = "▁▂▃▄▅▆▇█"
TABS = ("Search", "Favourites", "Playlists", "History", "EQ", "Beats", "Mixer")
BEAT_KITS = (
    ("trap_808", "140 BPM", "808 sub boom, trap rolls, clap, bell & chord stab"),
    ("acid_303", "128 BPM", "909 4x4, squelchy TB-303 ladder acid, cowbell & stab"),
    ("psy_goa", "138 BPM", "Laser kick, rolling 16th psy bass & Indian tabla"),
    ("boom_bap", "92 BPM", "Swung dusty lofi drums, Rhodes EP & pluck bass"),
    ("dnb_roller", "174 BPM", "Tight breakbeat, Reese bass & crisp ride"),
    ("house_4x4", "124 BPM", "Warm 909 house, offbeat hats, FM bass & chords"),
    ("indian_fusion", "110 BPM", "Tabla baya/daya groove, Rhodes & 808 sub"),
    ("empty", "124 BPM", "Clean blank grid — build from scratch"),
)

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
_SGR_MOUSE_RE = re.compile(rb"^\x1b\[<(\d+);(\d+);(\d+)([mM])")
_MOUSE_ON = b"\x1b[?1000h\x1b[?1006h"
_MOUSE_OFF = b"\x1b[?1006l\x1b[?1000l"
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

    def recs_file(self) -> str:
        safe = sanitize_name(self.username) or "default"
        return os.path.join(DATA_DIR, f"{safe}.recs.json")

    def load_recs(self) -> list[dict[str, Any]]:
        path = self.recs_file()
        if not os.path.isfile(path):
            return []
        try:
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, list):
                return [
                    x for x in data
                    if isinstance(x, dict) and x.get("title") and x.get("url")
                ]
        except (OSError, ValueError):
            pass
        return []

    def add_recs(self, seed_title: str, new_tracks: list[tuple[str, str]], max_items: int = 60) -> int:
        """Merge newly fetched YouTube recommendations to front of user cache (deduped)."""
        if not new_tracks:
            return 0
        existing = self.load_recs()
        seen_keys: set[str] = set()
        merged: list[dict[str, Any]] = []
        now_ts = int(time.time())
        added = 0
        for t, u in new_tracks:
            t = sanitize_text(t)
            if not t or not u:
                continue
            k = autoplay_key(t, u)
            if k in seen_keys:
                continue
            seen_keys.add(k)
            merged.append({"title": t, "url": u, "seed": sanitize_text(seed_title), "ts": now_ts})
            added += 1
        for item in existing:
            k = autoplay_key(str(item.get("title", "")), str(item.get("url", "")))
            if k in seen_keys:
                continue
            seen_keys.add(k)
            merged.append(item)
            if len(merged) >= max_items:
                break
        merged = merged[:max_items]
        path = self.recs_file()
        tmp = f"{path}.tmp"
        try:
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(merged, f, indent=2)
            os.replace(tmp, path)
        except OSError:
            pass
        return added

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

        # Retro-cyberpunk FYP carousel state
        self.fyp_items: list[dict[str, Any]] = []
        self.fyp_sel = 0
        self._fyp_hitboxes: list[tuple[int, int, int, Callable[[str], None]]] = []
        self._fyp_img_cache: dict[str, Any] = {}  # url -> PIL Image | False
        self._fyp_art_cache: dict[tuple[str, int, int], list[str]] = {}
        self._fyp_inflight: set[str] = set()
        self._fyp_lock = threading.Lock()
        self._rec_inflight: set[str] = set()
        self._rec_fetched_seeds: set[str] = set()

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
                if nxt == ord("["):
                    if i + 2 < len(buf) and buf[i + 2] == ord("<"):
                        m = _SGR_MOUSE_RE.match(buf[i:])
                        if m:
                            btn, col, row = int(m.group(1)), int(m.group(2)), int(m.group(3))
                            kind = "press" if m.group(4) == b"M" else "release"
                            keys.append(f"MOUSE:{btn}:{col}:{row}:{kind}")
                            i += m.end()
                            continue
                        if len(buf) - i < 24 and b"M" not in buf[i:] and b"m" not in buf[i:]:
                            break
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
                if nxt == ord("O"):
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
        self._queue_rec_fetch(title, url)
        stdin_fd = sys.stdin.fileno()
        self._write_stdout(_MOUSE_OFF + b"\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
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
            self._write_stdout(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l" + _MOUSE_ON)
            self.rows, self.cols = get_term_size()
            self.dirty = True
        if rc != 0:
            self._set_status("Spatial stage closed with an error.", err=True)
        else:
            self._set_status(f"Returned from 3D Spatial: '{title}'")

    def _launch_beatmaker(self, kit: str = "trap_808", autoplay: bool = False) -> None:
        if not os.path.isfile(BEATS_BIN) or not os.path.isfile(BEATS_UI):
            self._set_status("Beat engine not built (run: make -C beats).", err=True)
            return
        stdin_fd = sys.stdin.fileno()
        self._write_stdout(_MOUSE_OFF + b"\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
        if self._orig_termios is not None:
            termios.tcsetattr(stdin_fd, termios.TCSADRAIN, self._orig_termios)
        prev_winch = signal.signal(signal.SIGWINCH, signal.SIG_DFL)
        rc = 0
        try:
            cmd = [sys.executable, BEATS_UI]
            if kit:
                cmd.extend(["--kit", kit])
            if autoplay:
                cmd.append("--autoplay")
            proc = subprocess.run(cmd, check=False)
            rc = proc.returncode
        finally:
            signal.signal(signal.SIGWINCH, prev_winch)
            tty.setcbreak(stdin_fd)
            self._write_stdout(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l" + _MOUSE_ON)
            self.rows, self.cols = get_term_size()
            self.dirty = True
        if rc != 0:
            self._set_status("Beat Maker closed with an error.", err=True)
        else:
            self._set_status("Returned from Live Beat Maker.")

    def _launch_mixer(self) -> None:
        if not os.path.isfile(MIXER_BIN) or not os.path.isfile(MIXER_UI):
            self._set_status("Mixer engine not built (run: make -C mixer).", err=True)
            return
        stdin_fd = sys.stdin.fileno()
        self._write_stdout(_MOUSE_OFF + b"\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
        if self._orig_termios is not None:
            termios.tcsetattr(stdin_fd, termios.TCSADRAIN, self._orig_termios)
        prev_winch = signal.signal(signal.SIGWINCH, signal.SIG_DFL)
        rc = 0
        try:
            proc = subprocess.run([sys.executable, MIXER_UI], check=False)
            rc = proc.returncode
        finally:
            signal.signal(signal.SIGWINCH, prev_winch)
            tty.setcbreak(stdin_fd)
            self._write_stdout(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l" + _MOUSE_ON)
            self.rows, self.cols = get_term_size()
            self.dirty = True
        if rc != 0:
            self._set_status("Mixer closed with an error.", err=True)
        else:
            self._set_status("Returned from DJ Mixer.")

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
        self._write_stdout(_MOUSE_OFF + b"\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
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
            self._write_stdout(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l" + _MOUSE_ON)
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
            self._queue_rec_fetch(ct, cu)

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
        elif raw == "!beats":
            self._launch_beatmaker()
        elif raw.startswith("!beats "):
            self._launch_beatmaker(raw[7:].strip() or "trap_808")
        elif raw == "!mixer":
            self._launch_mixer()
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
                self.screen = "home"
                self._refresh_search_favs()
                self._refresh_fyp(shuffle=False)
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

        if self.screen == "home":
            if key.startswith("MOUSE:"):
                _, b_s, c_s, r_s, kind = key.split(":")
                self._handle_home_mouse(int(b_s), int(c_s), int(r_s), kind)
                return
            if key in ("q", "Q", "ESC"):
                self.running = False
            elif key == "LEFT" and self.fyp_items:
                self.fyp_sel = (self.fyp_sel - 1) % len(self.fyp_items)
                self.dirty = True
            elif key == "RIGHT" and self.fyp_items:
                self.fyp_sel = (self.fyp_sel + 1) % len(self.fyp_items)
                self.dirty = True
            elif key in ("\r", "\n") and self.fyp_items:
                it = self.fyp_items[self.fyp_sel]
                self._play_session("FYP", [it["title"]], [it["url"]], 0, False)
                self._refresh_fyp(shuffle=False)
            elif key in ("x", "X") and self.fyp_items:
                it = self.fyp_items[self.fyp_sel]
                self._launch_spatial(it["title"], it["url"])
                self._refresh_fyp(shuffle=False)
            elif key in ("r", "R"):
                self._refresh_fyp(shuffle=True)
                self._set_status("FYP shuffled!")
            elif key == "/":
                self.screen = "main"
                self._switch_tab(0)
            elif key == "\t":
                self.screen = "main"
                self.dirty = True
            elif key in ("1", "2", "3", "4", "5", "6", "7"):
                self.screen = "main"
                self._switch_tab(int(key) - 1)
            elif key in ("u", "U"):
                self.screen = "login"
                self.login_input = ""
                self.dirty = True
            elif key in ("b", "B"):
                self._launch_beatmaker()
            elif key in ("m", "M"):
                self._launch_mixer()
            return

        if key.startswith("MOUSE:"):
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
        if key in ("1", "2", "3", "4", "5", "6", "7"):
            self._switch_tab(int(key) - 1)
            return
        if key in ("0", "h", "H"):
            self.screen = "home"
            self._refresh_fyp(shuffle=False)
            self.dirty = True
            return
        if key == "u":
            self.screen = "login"
            self.login_input = ""
            self.dirty = True
            return
        if key in ("b", "B"):
            self._launch_beatmaker()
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

        elif self.tab == 5:
            if key == "UP":
                self.sel = (self.sel - 1) % len(BEAT_KITS)
                self.dirty = True
            elif key == "DOWN":
                self.sel = (self.sel + 1) % len(BEAT_KITS)
                self.dirty = True
            elif key in ("\r", "\n"):
                kit_id = BEAT_KITS[self.sel][0]
                self._launch_beatmaker(kit=kit_id, autoplay=False)
            elif key in ("p", "P", " "):
                kit_id = BEAT_KITS[self.sel][0]
                self._launch_beatmaker(kit=kit_id, autoplay=True)

        elif self.tab == 6:
            if key in ("\r", "\n", " "):
                self._launch_mixer()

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

    def _queue_rec_fetch(self, seed_title: str, seed_url: str, force: bool = False) -> None:
        """Silently fetch & cache YouTube Mix/Radio recommendations in background."""
        yt_id = extract_yt_id(seed_url)
        if not yt_id:
            return
        with self._fyp_lock:
            if yt_id in self._rec_inflight:
                return
            if not force and yt_id in self._rec_fetched_seeds:
                return
            self._rec_inflight.add(yt_id)

        def _worker() -> None:
            try:
                hist_seen = {autoplay_key(t, u) for t, u, _ in self.db.load_history() if u}
                hist_seen.add(autoplay_key(seed_title, seed_url))
                cands = fetch_related_tracks(seed_title, seed_url, hist_seen)
                added = self.db.add_recs(seed_title, cands[:12], max_items=60)
                with self._fyp_lock:
                    self._rec_fetched_seeds.add(yt_id)
                if added > 0 and self.screen == "home":
                    self._refresh_fyp(shuffle=False, backfill=False)
            finally:
                with self._fyp_lock:
                    self._rec_inflight.discard(yt_id)
                    self.dirty = True

        threading.Thread(target=_worker, daemon=True).start()

    def _refresh_fyp(self, shuffle: bool = False, backfill: bool = True) -> None:
        """Build FYP carousel blending cached YT recommendations + past listening history."""
        stems_root = os.path.join(DATA_DIR, "stems")
        fav_urls = {u for _, u in self.db.favourites}
        seen_keys: set[str] = set()

        def _has_3d_stems(url: str) -> bool:
            yt_id = extract_yt_id(url)
            if not yt_id:
                return False
            d = os.path.join(stems_root, f"yt_{yt_id}")
            return os.path.isfile(os.path.join(d, "vocals.wav"))

        # 1. Cached YouTube recommendations (fresh discoveries!)
        rec_items: list[dict[str, Any]] = []
        raw_recs = self.db.load_recs()
        for r in raw_recs:
            t = str(r.get("title", ""))
            u = str(r.get("url", ""))
            k = autoplay_key(t, u)
            if not t or not u or k in seen_keys:
                continue
            seen_keys.add(k)
            rec_items.append({
                "title": t,
                "url": u,
                "has_3d": _has_3d_stems(u),
                "is_fav": u in fav_urls,
                "src": "REC",
                "seed": str(r.get("seed", "")),
            })

        # 2. Past listening history
        hist_items: list[dict[str, Any]] = []
        raw_hist = self.db.load_history()
        for title, url, _tag in raw_hist:
            if not url:
                continue
            k = autoplay_key(title, url)
            if k in seen_keys:
                continue
            seen_keys.add(k)
            hist_items.append({
                "title": title,
                "url": url,
                "has_3d": _has_3d_stems(url),
                "is_fav": url in fav_urls,
                "src": "HIST",
                "seed": "",
            })

        # Silently seed recommendation cache from most recent YT play on first run!
        if backfill and len(raw_recs) < 4:
            for htitle, hurl, _ in raw_hist:
                if extract_yt_id(hurl):
                    self._queue_rec_fetch(htitle, hurl)
                    break

        # Interleave fresh [REC] picks with past [HIST] plays
        items: list[dict[str, Any]] = []
        if rec_items and hist_items:
            ri = hi = 0
            while ri < len(rec_items) or hi < len(hist_items):
                if ri < len(rec_items):
                    items.append(rec_items[ri]); ri += 1
                if ri < len(rec_items):
                    items.append(rec_items[ri]); ri += 1
                if hi < len(hist_items):
                    items.append(hist_items[hi]); hi += 1
        else:
            items = rec_items + hist_items

        # Gently pad if still sparse
        if len(items) < 5:
            for title, url in self.db.favourites:
                k = autoplay_key(title, url)
                if not url or k in seen_keys:
                    continue
                seen_keys.add(k)
                items.append({
                    "title": title,
                    "url": url,
                    "has_3d": _has_3d_stems(url),
                    "is_fav": True,
                    "src": "FAV",
                    "seed": "",
                })
                if len(items) >= 10:
                    break

        if shuffle and len(items) > 1:
            random.shuffle(items)
            self.fyp_sel = 0
        else:
            self.fyp_sel = min(self.fyp_sel, max(0, len(items) - 1))
        self.fyp_items = items
        self.dirty = True

    def _get_fyp_art(self, url: str, tw: int, th: int) -> list[str]:
        """Return half-block album art lines (async cached) or synthwave fallback."""
        if tw <= 0 or th <= 0:
            return []
        key = (url, tw, th)
        with self._fyp_lock:
            cached_lines = self._fyp_art_cache.get(key)
            if cached_lines is not None:
                return cached_lines
            img = self._fyp_img_cache.get(url)
            need_fetch = (url not in self._fyp_img_cache) and (url not in self._fyp_inflight)
            if need_fetch:
                self._fyp_inflight.add(url)

        if img is not None and img is not False and thumbnail_ascii is not None:
            try:
                lines = thumbnail_ascii.render_image_lines(img, tw, th, mode="blocks")
                if lines:
                    with self._fyp_lock:
                        self._fyp_art_cache[key] = lines
                    return lines
            except Exception:
                pass

        if need_fetch and thumbnail_ascii is not None and not self.no_color:
            def _fetch(u: str = url) -> None:
                loaded = None
                try:
                    loaded = thumbnail_ascii.load_thumbnail_image(u, use_cache=True, timeout=3.5)
                except Exception:
                    loaded = None
                with self._fyp_lock:
                    self._fyp_inflight.discard(u)
                    self._fyp_img_cache[u] = loaded if loaded is not None else False
                self.dirty = True
            threading.Thread(target=_fetch, daemon=True).start()

        # Synthwave neon disc / waveform placeholder while loading or offline
        rst = self._c("\x1b[0m")
        bg_art = self._c("\x1b[48;2;18;12;34m")
        pink = self._c("\x1b[38;2;255;42;133m")
        cyan = self._c("\x1b[38;2;0;240;255m")
        vio = self._c("\x1b[38;2;115;78;170m")
        bars = "▁▂▃▄▅▆▇█▇▆▅▄▃▂"
        out: list[str] = []
        mid_r = th // 2
        for ri in range(th):
            if ri == mid_r:
                wave = "".join(bars[(ci + len(url)) % len(bars)] for ci in range(max(0, tw - 4)))
                line = f"  {cyan}{wave}{rst}"
                pad = max(0, tw - 2 - len(wave))
                out.append(f"{bg_art}{line}{bg_art}{' ' * pad}{rst}")
            elif ri == mid_r - 1:
                lbl = "◈ ◈ ◈"
                lp = max(0, (tw - len(lbl)) // 2)
                rp = max(0, tw - len(lbl) - lp)
                out.append(f"{bg_art}{' ' * lp}{pink}{lbl}{bg_art}{' ' * rp}{rst}")
            elif ri == mid_r + 1:
                lbl = "AUDIO"
                lp = max(0, (tw - len(lbl)) // 2)
                rp = max(0, tw - len(lbl) - lp)
                out.append(f"{bg_art}{' ' * lp}{vio}{lbl}{bg_art}{' ' * rp}{rst}")
            else:
                out.append(f"{bg_art}{' ' * tw}{rst}")
        return out

    def _handle_home_mouse(self, btn: int, col: int, row: int, kind: str) -> None:
        if kind != "press":
            return
        if btn & 64:
            if self.fyp_items:
                delta = -1 if (btn & 1) == 0 else 1
                self.fyp_sel = (self.fyp_sel + delta) % len(self.fyp_items)
                self.dirty = True
            return
        base_btn = btn & 3
        ev = "left" if base_btn == 0 else ("right" if base_btn == 2 else "")
        if not ev:
            return
        for ry, x1, x2, cb in reversed(self._fyp_hitboxes):
            if row == ry and x1 <= col <= x2:
                cb(ev)
                return

    def _wrap_card_title(self, text: str, width: int, max_lines: int = 2) -> list[str]:
        words = sanitize_text(text).split()
        if not words:
            return ["Untitled"]
        lines: list[str] = []
        cur = ""
        for w in words:
            cand = f"{cur} {w}".strip()
            if display_width(cand) <= width:
                cur = cand
            else:
                if cur:
                    lines.append(cur)
                    if len(lines) == max_lines - 1:
                        cur = w
                        break
                    cur = w
                else:
                    lines.append(truncate_width(w, width))
                    cur = ""
                    if len(lines) == max_lines:
                        break
        if len(lines) < max_lines and cur:
            lines.append(truncate_width(cur, width))
        while len(lines) < max_lines:
            lines.append("")
        return lines[:max_lines]

    def _render_home(self) -> None:
        """Retro-cyberpunk Homepage with horizontal FYP Neon Card Carousel."""
        rows, cols = self.rows, self.cols
        self._fyp_hitboxes = []
        rst = self._c("\x1b[0m")
        bg = self._c("\x1b[48;2;9;6;18m")
        card_bg_sel = self._c("\x1b[48;2;20;14;40m")
        card_bg = self._c("\x1b[48;2;14;10;28m")
        cyan = self._c("\x1b[1;38;2;0;240;255m")
        cyan_dim = self._c("\x1b[38;2;0;165;190m")
        pink = self._c("\x1b[1;38;2;255;42;133m")
        pink_soft = self._c("\x1b[38;2;195;38;118m")
        violet = self._c("\x1b[38;2;92;64;138m")
        amber = self._c("\x1b[1;38;2;255;209;102m")
        white = self._c("\x1b[1;38;2;240;244;255m")
        muted = self._c("\x1b[38;2;150;138;178m")
        grid_hi = self._c("\x1b[38;2;152;52;145m")
        grid_lo = self._c("\x1b[38;2;72;32;98m")

        buf: list[str] = ["\x1b[?25l\x1b[H"]

        # Deep midnight cyberpunk void backdrop
        for r in range(1, rows + 1):
            buf.append(f"\x1b[{r};1H{bg}\x1b[2K")

        if cols >= 20 and rows >= 12:
            inner_w = cols - 4
            # Outer neon frame
            buf.append(f"\x1b[1;2H{bg}{cyan}┏{pink}{'━' * inner_w}{cyan}┓{rst}")
            for r in range(2, rows - 1):
                edge_col = pink_soft if (r % 2 == 0) else violet
                buf.append(f"\x1b[{r};2H{bg}{edge_col}┃{rst}")
                buf.append(f"\x1b[{r};{cols - 1}H{bg}{edge_col}┃{rst}")
            buf.append(f"\x1b[{rows - 1};2H{bg}{cyan}┗{pink}{'━' * inner_w}{cyan}┛{rst}")

            # Header strip
            left_hdr = " ◈ TOMMYFI // HOME "
            eq_lbl = self.db.active_eq or "off"
            user_lbl = self.db.username or "guest"
            right_hdr = f" USR:{user_lbl} │ EQ:{eq_lbl} │ SYS:ON "
            if display_width(left_hdr) + display_width(right_hdr) + 2 < inner_w:
                buf.append(f"\x1b[2;3H{bg}{cyan}{left_hdr}{rst}")
                rx = cols - 2 - display_width(right_hdr)
                buf.append(f"\x1b[2;{rx}H{bg}{amber}{right_hdr}{rst}")
            else:
                buf.append(f"\x1b[2;3H{bg}{cyan}{truncate_width(left_hdr, inner_w)}{rst}")

            div_left = min(inner_w, max(6, inner_w // 2))
            div_right = inner_w - div_left
            buf.append(f"\x1b[3;3H{bg}{cyan_dim}{'─' * div_left}{pink_soft}{'─' * div_right}{rst}")

            # Horizon grid region at bottom
            has_grid = rows >= 22
            canvas_bot = (rows - 6) if has_grid else (rows - 2)
            if has_grid:
                horizon_r = rows - 5
                buf.append(f"\x1b[{horizon_r};3H{bg}{pink}{'─' * inner_w}{rst}")
                for step_i, gr in enumerate(range(horizon_r + 1, rows - 1)):
                    gcol = grid_hi if step_i == 0 else grid_lo
                    line_chars = [" "] * inner_w
                    mid = inner_w // 2
                    spread = 4 + step_i * 3
                    for k in range(-6, 7):
                        pos = mid + k * spread
                        if 0 <= pos < inner_w:
                            line_chars[pos] = "│" if k == 0 else ("╱" if k < 0 else "╲")
                    if step_i == 1:
                        for c_i in range(0, inner_w, 2):
                            if line_chars[c_i] == " ":
                                line_chars[c_i] = "─"
                    buf.append(f"\x1b[{gr};3H{bg}{gcol}{''.join(line_chars)}{rst}")

            # Section header inside canvas: // FOR YOU + live rec count + [SHUFFLE] button
            sec_r = 5
            rec_cnt = sum(1 for x in self.fyp_items if x.get("src") == "REC")
            with self._fyp_lock:
                syncing = bool(self._rec_inflight)
            if syncing:
                sub = "· SYNCING YT RECS..."
            elif rec_cnt > 0:
                sub = f"· {rec_cnt} NEW RECS + YOUR PLAYS"
            else:
                sub = "· BASED ON YOUR PLAYS"
            buf.append(f"\x1b[{sec_r};5H{bg}{pink}// FOR YOU{rst} {violet}{sub}{rst}")
            shuf_lbl = " [R] SHUFFLE "
            shuf_x = cols - 4 - len(shuf_lbl)
            if shuf_x > 36:
                buf.append(f"\x1b[{sec_r};{shuf_x}H{self._c('\x1b[48;2;42;18;58m')}{amber}{shuf_lbl}{rst}")
                self._fyp_hitboxes.append((
                    sec_r, shuf_x, shuf_x + len(shuf_lbl) - 1,
                    lambda ev: (self._refresh_fyp(shuffle=True), self._set_status("FYP shuffled!")) if ev == "left" else None,
                ))

            items = self.fyp_items
            if not items:
                msg = "No listening history yet — press [/] to search and play your first song!"
                buf.append(f"\x1b[{(sec_r + canvas_bot) // 2};{max(4, (cols - len(msg)) // 2)}H{bg}{muted}{truncate_width(msg, inner_w - 4)}{rst}")
            else:
                avail_w = inner_w - 10  # room for ◄ / ► arrows
                avail_h = max(8, canvas_bot - (sec_r + 1) - 3)  # room for dots + pills
                n_vis = 3 if avail_w >= 78 else (2 if avail_w >= 50 else 1)
                n_vis = min(n_vis, len(items))
                gap = 2
                card_w = max(20, min(30, (avail_w - gap * (n_vis - 1)) // n_vis))
                art_w = card_w - 4
                # Half-block art uses 1:1 visual aspect; keep card height crisp & balanced
                art_h = max(4, min(9, avail_h - 6))
                card_h = art_h + 6  # top + art + blank + 2 title + badges + bottom
                total_cards_w = n_vis * card_w + (n_vis - 1) * gap
                start_x = 3 + max(0, (inner_w - total_cards_w) // 2)
                card_top = sec_r + 1 + max(0, (avail_h - card_h) // 2)

                # Center window around self.fyp_sel
                half = n_vis // 2
                start_idx = max(0, min(len(items) - n_vis, self.fyp_sel - half))

                # Clickable ◄ / ► arrows flanking the carousel
                arrow_r = card_top + card_h // 2
                if len(items) > 1 and start_x >= 6:
                    lx = start_x - 4
                    buf.append(f"\x1b[{arrow_r};{lx}H{self._c('\x1b[48;2;24;16;46m')}{cyan} ◄ {rst}")
                    self._fyp_hitboxes.append((
                        arrow_r, lx, lx + 2,
                        lambda ev: (setattr(self, "fyp_sel", (self.fyp_sel - 1) % len(self.fyp_items)), setattr(self, "dirty", True)) if ev == "left" else None,
                    ))
                    rx_a = start_x + total_cards_w + 1
                    buf.append(f"\x1b[{arrow_r};{rx_a}H{self._c('\x1b[48;2;24;16;46m')}{cyan} ► {rst}")
                    self._fyp_hitboxes.append((
                        arrow_r, rx_a, rx_a + 2,
                        lambda ev: (setattr(self, "fyp_sel", (self.fyp_sel + 1) % len(self.fyp_items)), setattr(self, "dirty", True)) if ev == "left" else None,
                    ))

                # Draw visible neon track cards
                for vi in range(n_vis):
                    idx = start_idx + vi
                    it = items[idx]
                    is_sel = (idx == self.fyp_sel)
                    cx = start_x + vi * (card_w + gap)
                    cbg = card_bg_sel if is_sel else card_bg
                    if is_sel:
                        tl, tr, bl, br, hz, vt = "╔", "╗", "╚", "╝", "═", "║"
                        bcol = cyan
                    else:
                        tl, tr, bl, br, hz, vt = "┌", "┐", "└", "┘", "─", "│"
                        bcol = violet

                    # Top border (pink highlight stripe on selected card!)
                    if is_sel:
                        buf.append(f"\x1b[{card_top};{cx}H{cbg}{cyan}{tl}{pink}{hz * (card_w - 2)}{cyan}{tr}{rst}")
                    else:
                        buf.append(f"\x1b[{card_top};{cx}H{cbg}{bcol}{tl}{hz * (card_w - 2)}{tr}{rst}")

                    # Album art rows
                    art_lines = self._get_fyp_art(it["url"], art_w, art_h)
                    for ai in range(art_h):
                        ry = card_top + 1 + ai
                        buf.append(f"\x1b[{ry};{cx}H{cbg}{bcol}{vt}{cbg}{' ' * (card_w - 2)}{bcol}{vt}{rst}")
                        if ai < len(art_lines):
                            buf.append(f"\x1b[{ry};{cx + 2}H{art_lines[ai]}")

                    # Spacer row
                    sp_r = card_top + 1 + art_h
                    buf.append(f"\x1b[{sp_r};{cx}H{cbg}{bcol}{vt}{cbg}{' ' * (card_w - 2)}{bcol}{vt}{rst}")

                    # Title (2 lines)
                    tlines = self._wrap_card_title(it["title"], card_w - 4, max_lines=2)
                    tcol = white if is_sel else muted
                    for ti in range(2):
                        ry = sp_r + 1 + ti
                        tstr = tlines[ti]
                        pad = " " * max(0, (card_w - 4) - display_width(tstr))
                        buf.append(f"\x1b[{ry};{cx}H{cbg}{bcol}{vt}{cbg} {tcol}{tstr}{pad} {bcol}{vt}{rst}")

                    # Badges row
                    br_r = sp_r + 3
                    badge_parts = []
                    badge_vis_w = 0
                    if is_sel:
                        badge_parts.append(f"{pink}▶ PLAY{rst}")
                        badge_vis_w += 6
                    if it.get("src") == "REC":
                        if badge_parts:
                            badge_parts.append(f"{cbg} ")
                            badge_vis_w += 1
                        badge_parts.append(f"{pink}[REC]{rst}")
                        badge_vis_w += 5
                    if it.get("has_3d"):
                        if badge_parts and badge_vis_w + 5 <= card_w - 4:
                            badge_parts.append(f"{cbg} ")
                            badge_vis_w += 1
                            badge_parts.append(f"{cyan}[3D]{rst}")
                            badge_vis_w += 4
                        elif not badge_parts:
                            badge_parts.append(f"{cyan}[3D]{rst}")
                            badge_vis_w += 4
                    if it.get("is_fav") and badge_vis_w + 6 <= card_w - 4:
                        if badge_parts:
                            badge_parts.append(f"{cbg} ")
                            badge_vis_w += 1
                        badge_parts.append(f"{amber}[FAV]{rst}")
                        badge_vis_w += 5
                    if not badge_parts:
                        badge_parts.append(f"{violet}HIST{rst}")
                        badge_vis_w += 4
                    bpad = " " * max(0, (card_w - 4) - badge_vis_w)
                    buf.append(f"\x1b[{br_r};{cx}H{cbg}{bcol}{vt}{cbg} {''.join(badge_parts)}{cbg}{bpad} {bcol}{vt}{rst}")

                    # Bottom border
                    buf.append(f"\x1b[{card_top + card_h - 1};{cx}H{cbg}{bcol}{bl}{hz * (card_w - 2)}{br}{rst}")

                    # Register full-card clickable hitbox!
                    def _card_cb(ev: str, c_idx: int = idx, item: dict[str, Any] = it) -> None:
                        if ev == "right":
                            self.fyp_sel = c_idx
                            self._launch_spatial(item["title"], item["url"])
                            self._refresh_fyp(shuffle=False)
                        elif ev == "left":
                            if self.fyp_sel == c_idx:
                                self._play_session("FYP", [item["title"]], [item["url"]], 0, False)
                                self._refresh_fyp(shuffle=False)
                            else:
                                self.fyp_sel = c_idx
                                self.dirty = True

                    for ry in range(card_top, card_top + card_h):
                        self._fyp_hitboxes.append((ry, cx, cx + card_w - 1, _card_cb))

                # Glowing page dots below cards
                dot_r = card_top + card_h + 1
                if dot_r <= canvas_bot - 1:
                    max_dots = min(len(items), 12)
                    dot_start = max(0, min(len(items) - max_dots, self.fyp_sel - max_dots // 2))
                    dots_s = []
                    for di in range(max_dots):
                        ai = dot_start + di
                        dots_s.append(f"{pink}●{rst}" if ai == self.fyp_sel else f"{violet}·{rst}")
                    dots_joined = f"{bg} ".join(dots_s)
                    dots_w = max_dots * 2 - 1
                    dx = 3 + max(0, (inner_w - dots_w) // 2)
                    buf.append(f"\x1b[{dot_r};{dx}H{bg}{dots_joined}{rst}")

            # Clickable retro-cyberpunk quick-nav pills above horizon
            pill_r = canvas_bot - 1
            if pill_r >= sec_r + 12 or not items:
                pills = [
                    (" / SEARCH ", 0, cyan_dim),
                    (" FAVS ", 1, amber),
                    (" LISTS ", 2, violet),
                    (" BEATS ", 5, pink_soft),
                    (" MIXER ", 6, cyan),
                ]
                total_pw = sum(len(lbl) for lbl, _, _ in pills) + (len(pills) - 1) * 2
                if total_pw < inner_w - 2:
                    px = 3 + max(0, (inner_w - total_pw) // 2)
                    for lbl, t_idx, pcol in pills:
                        buf.append(f"\x1b[{pill_r};{px}H{self._c('\x1b[48;2;20;14;38m')}{pcol}{lbl}{rst}")
                        self._fyp_hitboxes.append((
                            pill_r, px, px + len(lbl) - 1,
                            lambda ev, ti=t_idx: (setattr(self, "screen", "main"), self._switch_tab(ti)) if ev == "left" else None,
                        ))
                        px += len(lbl) + 2

        # Bottom quiet cyberpunk status / key bar
        if self.status_msg and time.monotonic() < self.status_until:
            buf.append(f"\x1b[{rows};2H{bg}{amber}{truncate_width(self.status_msg, max(1, cols - 3))}{rst}")
        else:
            hints = " [Click/←→] Browse  [Click Selected/Enter] Play  [R-Click/x] 3D  [r] Shuffle  [/] Search  [Tab] Tabs  [q] Quit "
            buf.append(f"\x1b[{rows};2H{bg}{cyan_dim}{truncate_width(hints, max(1, cols - 3))}{rst}")

        self._write_stdout("".join(buf).encode("utf-8"))

    def render(self) -> None:
        self.dirty = False
        if self.screen == "login":
            self._render_login()
            return
        if self.screen == "home":
            self._render_home()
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
            nav_lbl = "  [NAV: press 1-6 or Tab, / to type]" if not self.search_typing else ""
            prompt_line = truncate_width(f" / {self.search_query}{cursor}   [{mode_lbl}]{nav_lbl}", cols)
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
            hints = "[Enter] Play/YT  [Ctrl-Y] YT  [!beats] Beat Maker  [Tab] Tabs  [Esc] Nav  [q] Quit"

        elif self.tab == 1:
            favs = self._filtered_favs()
            filt_hdr = f" Favourites ({len(favs)})"
            if self.fav_filtering or self.fav_filter:
                filt_hdr += f"  filter: {self.fav_filter}{'_' if self.fav_filtering else ''}"
            buf.append(f"\x1b[{body_start};1H\x1b[2K{cy}{truncate_width(filt_hdr, cols)}{rst}")
            rows_data = [(f"{i + 1:2d}) {t}", "fav") for i, (t, _) in enumerate(favs)]
            self._render_list(buf, body_start + 1, max(0, body_h - 1), cols, rows_data)
            hints = "[Enter] Play  [x] 3D  [b] Beats  [s] Shuffle  [/] Filter  [a] Add  [d] Del  [q] Quit"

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
                hints = "[Enter] Open  [n] New  [d] Delete  [b] Beats  [Tab] Tabs  [q] Quit"

        elif self.tab == 3:
            hist = self.db.load_history()
            buf.append(f"\x1b[{body_start};1H\x1b[2K{cy} Listening History ({len(hist)}){rst}")
            rows_data = [(f"{i + 1:2d}) {t}", tag) for i, (t, _, tag) in enumerate(hist)]
            self._render_list(buf, body_start + 1, max(0, body_h - 1), cols, rows_data)
            hints = "[Enter] Play  [b] Beats  [Tab] Tabs  [/] Search  [u] User  [q] Quit"

        elif self.tab == 4:  # EQ tab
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
            hints = "[↑/↓] Preview  [Enter] Apply  [b] Beats  [Tab] Tabs  [u] User  [q] Quit"

        elif self.tab == 5:  # Beats tab
            buf.append(f"\x1b[{body_start};1H\x1b[2K{cy} Live Beat Maker — 50 Sounds · Mouse + Keyboard · 3D Spatial Export{rst}")
            rows_data = [(f"{i + 1}) {kit:<14}  {desc}", bpm) for i, (kit, bpm, desc) in enumerate(BEAT_KITS)]
            list_h = max(1, body_h - 3) if body_h >= 6 else max(0, body_h - 1)
            self._render_list(buf, body_start + 1, list_h, cols, rows_data)
            if body_h >= 6:
                info_r = body_start + 1 + list_h
                buf.append(f"\x1b[{info_r};1H\x1b[2K{border}{'─' * cols}{rst}")
                buf.append(f"\x1b[{info_r + 1};1H\x1b[2K {dim}{truncate_width('Inside Beat Maker: Click/drag steps · Right-click = Roll · 1-8 Pads · p = 50 Sounds · X = 3D Stage', max(1, cols - 2))}{rst}")
            hints = "[↑/↓] Kit  [Enter] Open Beat Maker  [Space] Open & Autoplay  [Tab] Tabs  [q] Quit"

        else:  # Mixer tab
            buf.append(f"\x1b[{body_start};1H\x1b[2K{cy} DJ Stem Mixer — 2 Decks · Crossfader · BPM/Speed · 4 Live Beat Adders{rst}")
            stems_cnt = 0
            stems_dir = os.path.join(DATA_DIR, "stems")
            if os.path.isdir(stems_dir):
                stems_cnt = sum(1 for n in os.listdir(stems_dir) if os.path.isfile(os.path.join(stems_dir, n, "vocals.wav")))
            beats_dir = os.path.join(DATA_DIR, "beats")
            beats_cnt = 0
            if os.path.isdir(beats_dir):
                beats_cnt = sum(1 for n in os.listdir(beats_dir) if n.endswith(".json"))
            rows_data = [
                ("▶ Launch Live DJ Mixer (Deck A + Deck B + 4 Beat Slots)", "READY"),
                (f"  Cached Stemmed Songs available: {stems_cnt}", "stems"),
                (f"  Saved Beats available: {beats_cnt} (+ 7 built-in kits)", "beats"),
            ]
            self._render_list(buf, body_start + 1, max(1, body_h - 3), cols, rows_data)
            if body_h >= 6:
                info_r = body_start + 1 + max(1, body_h - 3)
                buf.append(f"\x1b[{info_r};1H\x1b[2K{border}{'─' * cols}{rst}")
                buf.append(f"\x1b[{info_r + 1};1H\x1b[2K {dim}{truncate_width('Inside Mixer: Click LOAD on A/B · Drag Crossfader · VOC/INST isolate · +LOAD 4 beats · BPM syncs all!', max(1, cols - 2))}{rst}")
            hints = "[Enter/Space] Open DJ Mixer  [Tab] Tabs  [q] Quit"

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
            self._write_stdout(b"\x1b[?1049h\x1b[r\x1b[0m\x1b[2J\x1b[?25l" + _MOUSE_ON)
            if self.initial_user:
                self.db.login(self.initial_user)
                self.screen = "home"
                self._refresh_search_favs()
                self._refresh_fyp(shuffle=False)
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
            self._write_stdout(_MOUSE_OFF + b"\x1b[r\x1b[0m\x1b[?25h\x1b[?1049l")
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
