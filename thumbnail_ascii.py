#!/usr/bin/env python3
"""Fetch a YouTube/local thumbnail and render it as terminal ASCII art.

Usable standalone from the command line or imported by nowplaying_ui.py.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import os
import re
import shutil
import subprocess
import sys
import urllib.error
import urllib.request
from typing import Optional

from PIL import Image, ImageEnhance

ASCII_RAMP = " .:-=+*#%@"
CHAR_ASPECT = 0.5  # Terminal cells are roughly twice as tall as they are wide.
USER_AGENT = "Mozilla/5.0 (X11; Linux x86_64) tommyfi/2.0"

_YT_ID_PATTERNS = (
    re.compile(r"[?&]v=([A-Za-z0-9_-]{11})"),
    re.compile(r"youtu\.be/([A-Za-z0-9_-]{11})"),
    re.compile(r"youtube\.com/(?:shorts|embed|live)/([A-Za-z0-9_-]{11})"),
)


def extract_yt_id(url: str) -> Optional[str]:
    for pat in _YT_ID_PATTERNS:
        m = pat.search(url)
        if m:
            return m.group(1)
    return None


def _cache_dir() -> Optional[str]:
    base = os.environ.get("XDG_CACHE_HOME") or os.path.join(os.path.expanduser("~"), ".cache")
    path = os.path.join(base, "tommyfi", "thumbs")
    try:
        os.makedirs(path, exist_ok=True)
        return path
    except OSError:
        return None


def _cache_path(key: str) -> Optional[str]:
    cdir = _cache_dir()
    if not cdir:
        return None
    safe = re.sub(r"[^A-Za-z0-9_-]", "", key) or hashlib.sha256(key.encode("utf-8")).hexdigest()[:16]
    return os.path.join(cdir, f"{safe}.img")


def _http_get_bytes(url: str, timeout: float = 4.0) -> Optional[bytes]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            if getattr(resp, "status", 200) != 200:
                return None
            data = resp.read(5 * 1024 * 1024)  # Cap at 5 MB
            return data if len(data) >= 512 else None
    except (urllib.error.URLError, TimeoutError, OSError, ValueError):
        return None


def _open_valid_image(data: bytes, min_width: int = 121) -> Optional[Image.Image]:
    try:
        img = Image.open(io.BytesIO(data))
        img.load()
        if img.width < min_width or img.height < 60:
            return None
        return img.convert("RGB")
    except Exception:
        return None


def _ytdlp_thumbnail_url(url: str, timeout: float = 8.0) -> Optional[str]:
    if not shutil.which("yt-dlp"):
        return None
    try:
        proc = subprocess.run(
            ["yt-dlp", "--no-warnings", "--skip-download", "--print", "thumbnail", url],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=timeout,
            check=False,
        )
    except (subprocess.SubprocessError, OSError):
        return None
    for line in proc.stdout.splitlines():
        line = line.strip()
        if line.startswith(("http://", "https://")):
            return line
    return None


def trim_letterbox(img: Image.Image, threshold: int = 14) -> Image.Image:
    """Trim near-black top/bottom letterbox bars (common on YouTube hqdefault)."""
    rgb = img.convert("RGB")
    w, h = rgb.size
    if h < 10:
        return rgb
    gray = rgb.convert("L")
    px = gray.load()
    max_trim = h // 3

    def row_is_black(y: int) -> bool:
        step = max(1, w // 48)
        for x in range(0, w, step):
            if px[x, y] > threshold:
                return False
        return True

    top = 0
    while top < max_trim and row_is_black(top):
        top += 1

    bottom = h - 1
    while h - 1 - bottom < max_trim and bottom > top and row_is_black(bottom):
        bottom -= 1

    if top == 0 and bottom == h - 1:
        return rgb
    return rgb.crop((0, top, w, bottom + 1))


def load_thumbnail_image(source: str, use_cache: bool = True, timeout: float = 4.0) -> Optional[Image.Image]:
    """Load a thumbnail PIL RGB Image from a local path or media URL."""
    if not source:
        return None

    # Local image file path.
    if os.path.isfile(source):
        try:
            with Image.open(source) as im:
                im.load()
                return trim_letterbox(im.convert("RGB"))
        except Exception:
            return None

    yt_id = extract_yt_id(source)
    cache_key = f"yt_{yt_id}" if yt_id else hashlib.sha256(source.encode("utf-8")).hexdigest()[:16]
    cpath = _cache_path(cache_key) if use_cache else None

    if cpath and os.path.isfile(cpath):
        try:
            with Image.open(cpath) as im:
                im.load()
                return trim_letterbox(im.convert("RGB"))
        except Exception:
            pass

    raw_data: Optional[bytes] = None
    img: Optional[Image.Image] = None

    if yt_id:
        for variant in ("maxresdefault.jpg", "sddefault.jpg", "hqdefault.jpg", "mqdefault.jpg"):
            thumb_url = f"https://i.ytimg.com/vi/{yt_id}/{variant}"
            data = _http_get_bytes(thumb_url, timeout=timeout)
            if not data:
                continue
            cand = _open_valid_image(data, min_width=121)
            if cand is not None:
                raw_data = data
                img = cand
                break

    if img is None:
        thumb_url = _ytdlp_thumbnail_url(source)
        if thumb_url:
            data = _http_get_bytes(thumb_url, timeout=timeout)
            if data:
                cand = _open_valid_image(data, min_width=64)
                if cand is not None:
                    raw_data = data
                    img = cand

    if img is None:
        return None

    if cpath and raw_data:
        try:
            tmp = f"{cpath}.tmp.{os.getpid()}"
            with open(tmp, "wb") as f:
                f.write(raw_data)
            os.replace(tmp, cpath)
        except OSError:
            pass

    return trim_letterbox(img)


def fit_size(
    img_w: int, img_h: int, max_cols: int, max_rows: int, char_aspect: float = CHAR_ASPECT
) -> tuple[int, int]:
    """Return (cols, rows) fitting inside (max_cols, max_rows) while preserving aspect."""
    if img_w <= 0 or img_h <= 0 or max_cols <= 0 or max_rows <= 0:
        return 0, 0
    # Effective visual ratio in terminal cell units.
    scale_w = max_cols / img_w
    scale_h = max_rows / (img_h * char_aspect)
    scale = min(scale_w, scale_h)
    cols = max(1, min(max_cols, int(round(img_w * scale))))
    rows = max(1, min(max_rows, int(round(img_h * char_aspect * scale))))
    return cols, rows


def _resample_filter():
    if hasattr(Image, "Resampling"):
        return Image.Resampling.LANCZOS
    return Image.LANCZOS


def render_image_lines(
    img: Image.Image,
    max_cols: int,
    max_rows: int,
    mode: str = "color",
    ramp: str = ASCII_RAMP,
) -> list[str]:
    """Render a PIL image into terminal lines (`color`, `ascii`, or `blocks`)."""
    if max_cols <= 0 or max_rows <= 0:
        return []

    if mode == "blocks":
        # Half-block uses 2 vertical pixels per terminal row -> 1:1 visual aspect.
        cols, char_rows = fit_size(img.width, img.height, max_cols, max_rows, char_aspect=0.5)
        px_h = char_rows * 2
        if cols <= 0 or px_h <= 0:
            return []
        resized = img.resize((cols, px_h), _resample_filter()).convert("RGB")
        resized = ImageEnhance.Color(resized).enhance(1.15)
        px = resized.load()
        lines: list[str] = []
        for y in range(0, px_h, 2):
            parts = []
            for x in range(cols):
                tr, tg, tb = px[x, y]
                br, bg, bb = px[x, y + 1] if y + 1 < px_h else (0, 0, 0)
                parts.append(f"\x1b[38;2;{tr};{tg};{tb};48;2;{br};{bg};{bb}m▀")
            parts.append("\x1b[0m")
            lines.append("".join(parts))
        return lines

    cols, rows = fit_size(img.width, img.height, max_cols, max_rows, char_aspect=CHAR_ASPECT)
    if cols <= 0 or rows <= 0:
        return []

    resized = img.resize((cols, rows), _resample_filter()).convert("RGB")
    if mode == "color":
        resized = ImageEnhance.Contrast(resized).enhance(1.15)
        resized = ImageEnhance.Color(resized).enhance(1.25)
    else:
        resized = ImageEnhance.Contrast(resized).enhance(1.2)

    gray = resized.convert("L")
    rgb_px = resized.load()
    gray_px = gray.load()
    ramp_last = len(ramp) - 1

    lines = []
    for y in range(rows):
        if mode == "ascii":
            chars = []
            for x in range(cols):
                lum = gray_px[x, y]
                idx = (lum * ramp_last) // 255
                chars.append(ramp[idx])
            lines.append("".join(chars))
        else:
            parts = []
            last_rgb = None
            for x in range(cols):
                lum = gray_px[x, y]
                idx = (lum * ramp_last) // 255
                ch = ramp[idx]
                rgb = rgb_px[x, y]
                if rgb != last_rgb:
                    parts.append(f"\x1b[38;2;{rgb[0]};{rgb[1]};{rgb[2]}m")
                    last_rgb = rgb
                parts.append(ch)
            parts.append("\x1b[0m")
            lines.append("".join(parts))
    return lines


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Fetch a thumbnail and render it as ASCII art")
    p.add_argument("source", help="YouTube URL or local image path")
    p.add_argument("-W", "--width", type=int, default=0, help="Max width in columns (default: terminal width)")
    p.add_argument("-H", "--height", type=int, default=0, help="Max height in rows (default: terminal height - 2)")
    p.add_argument(
        "-m",
        "--mode",
        choices=("blocks", "color", "ascii"),
        default="blocks",
        help="Render mode: Unicode half-blocks (default), truecolor ASCII, or monochrome ASCII",
    )
    p.add_argument("--no-color", action="store_true", help="Alias for --mode ascii")
    p.add_argument("--no-cache", action="store_true", help="Skip reading/writing the thumbnail cache")
    return p.parse_args()


def main() -> int:
    args = parse_args()
    sz = shutil.get_terminal_size((80, 24))
    max_cols = args.width if args.width > 0 else max(10, sz.columns)
    max_rows = args.height if args.height > 0 else max(5, sz.lines - 2)
    mode = "ascii" if (args.no_color or os.environ.get("NO_COLOR")) else args.mode

    img = load_thumbnail_image(args.source, use_cache=not args.no_cache)
    if img is None:
        print(f"Could not load thumbnail for: {args.source}", file=sys.stderr)
        return 1

    for line in render_image_lines(img, max_cols=max_cols, max_rows=max_rows, mode=mode):
        print(line)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
