#!/usr/bin/env python3
"""High-precision real-time audio spectrum visualizer for tommyfi.

Captures live monitor audio via `parecord` (PipeWire/PulseAudio), computes
overlapping Hann-windowed FFT bands with perceptual weighting, adaptive AGC,
gravity-smoothed ballistics, and peak-hold caps using NumPy, and renders
sub-cell Unicode bars tinted with a palette extracted from the track thumbnail.
"""

from __future__ import annotations

import colorsys
import math
import os
import shutil
import subprocess
import threading
import time
from typing import Optional

try:
    import numpy as np
except ImportError:  # pragma: no cover
    np = None  # type: ignore[assignment]

SAMPLE_RATE = 44100
FFT_SIZE = 4096
MIN_FREQ = 40.0
MAX_FREQ = 15500.0
BAR_CHARS = " ▁▂▃▄▅▆▇█"
DEFAULT_PALETTE: list[tuple[int, int, int]] = [
    (24, 184, 120),
    (56, 224, 176),
    (110, 238, 255),
]


def _clamp_u8(val: float) -> int:
    return max(0, min(255, int(round(val))))


def _lerp_rgb(
    a: tuple[int, int, int], b: tuple[int, int, int], t: float
) -> tuple[int, int, int]:
    t = max(0.0, min(1.0, t))
    return (
        _clamp_u8(a[0] + (b[0] - a[0]) * t),
        _clamp_u8(a[1] + (b[1] - a[1]) * t),
        _clamp_u8(a[2] + (b[2] - a[2]) * t),
    )


def _sample_gradient(palette: list[tuple[int, int, int]], t: float) -> tuple[int, int, int]:
    if not palette:
        return DEFAULT_PALETTE[0]
    if len(palette) == 1:
        return palette[0]
    t = max(0.0, min(1.0, t))
    scaled = t * (len(palette) - 1)
    idx = min(len(palette) - 2, int(scaled))
    frac = scaled - idx
    return _lerp_rgb(palette[idx], palette[idx + 1], frac)


def _enhance_for_dark_bg(rgb: tuple[int, int, int]) -> tuple[int, int, int]:
    r, g, b = rgb[0] / 255.0, rgb[1] / 255.0, rgb[2] / 255.0
    h, s, v = colorsys.rgb_to_hsv(r, g, b)
    s = min(0.92, max(0.45, s * 1.18)) if s > 0.08 else s
    v = min(0.98, max(0.62, v * 1.15))
    nr, ng, nb = colorsys.hsv_to_rgb(h, s, v)
    return _clamp_u8(nr * 255), _clamp_u8(ng * 255), _clamp_u8(nb * 255)


def extract_viz_palette(img, max_colors: int = 3) -> list[tuple[int, int, int]]:
    """Extract a vivid, cohesive RGB palette from a PIL thumbnail image."""
    if img is None:
        return list(DEFAULT_PALETTE)
    try:
        small = img.convert("RGB").resize((64, 64))
        pixels = list(small.getdata())
        # Filter out pure black, dull dark pixels, and washed-out whites.
        vivid = []
        for r, g, b in pixels:
            h, s, v = colorsys.rgb_to_hsv(r / 255.0, g / 255.0, b / 255.0)
            if v < 0.18:
                continue
            if v > 0.94 and s < 0.12:
                continue
            vivid.append((r, g, b))

        if len(vivid) < 32:
            return list(DEFAULT_PALETTE)

        from PIL import Image

        strip = Image.new("RGB", (len(vivid), 1))
        strip.putdata(vivid)
        method = getattr(getattr(Image, "Quantize", Image), "MEDIANCUT", 0)
        quant = strip.quantize(colors=6, method=method)
        raw_pal = quant.getpalette() or []
        counts = sorted(quant.getcolors() or [], key=lambda item: item[0], reverse=True)

        candidates = []
        total = max(1, len(vivid))
        for count, pal_idx in counts:
            base = pal_idx * 3
            if base + 2 >= len(raw_pal):
                continue
            rgb = (raw_pal[base], raw_pal[base + 1], raw_pal[base + 2])
            h, s, v = colorsys.rgb_to_hsv(rgb[0] / 255.0, rgb[1] / 255.0, rgb[2] / 255.0)
            # Favor saturated signature tones while respecting cluster size.
            score = (count / total) * (0.35 + 0.65 * s) * (0.5 + 0.5 * v)
            candidates.append((score, h, s, _enhance_for_dark_bg(rgb)))

        candidates.sort(key=lambda item: item[0], reverse=True)

        chosen: list[tuple[float, tuple[int, int, int]]] = []
        for _score, h, _s, rgb in candidates:
            # Prefer visually distinct hues when multiple clusters compete.
            if any(
                min(abs(h - ch), 1.0 - abs(h - ch)) < 0.08
                and sum(abs(rgb[i] - crgb[i]) for i in range(3)) < 75
                for ch, crgb in chosen
            ):
                continue
            chosen.append((h, rgb))
            if len(chosen) >= max_colors:
                break

        if not chosen:
            return list(DEFAULT_PALETTE)
        if len(chosen) == 1:
            base_rgb = chosen[0][1]
            h, s, v = colorsys.rgb_to_hsv(base_rgb[0] / 255.0, base_rgb[1] / 255.0, base_rgb[2] / 255.0)
            # Synthesize a harmonious analogous pair for subtle horizontal depth.
            alt_r, alt_g, alt_b = colorsys.hsv_to_rgb((h + 0.08) % 1.0, min(0.95, s * 1.05), min(1.0, v * 1.05))
            alt = (_clamp_u8(alt_r * 255), _clamp_u8(alt_g * 255), _clamp_u8(alt_b * 255))
            return [base_rgb, alt]

        chosen.sort(key=lambda item: item[0])
        return [rgb for _h, rgb in chosen]
    except Exception:
        return list(DEFAULT_PALETTE)


def _shade_vertical(rgb: tuple[int, int, int], level_frac: float) -> tuple[int, int, int]:
    """Deepen lower rows slightly and brighten upper peaks for visual depth."""
    f = max(0.0, min(1.0, level_frac))
    if f < 0.6:
        scale = 0.58 + (f / 0.6) * 0.42
        return (_clamp_u8(rgb[0] * scale), _clamp_u8(rgb[1] * scale), _clamp_u8(rgb[2] * scale))
    blend = (f - 0.6) / 0.4
    return _lerp_rgb(rgb, (250, 252, 255), blend * 0.42)


def _default_monitor_device() -> Optional[str]:
    if shutil.which("pactl"):
        try:
            proc = subprocess.run(
                ["pactl", "get-default-sink"],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                timeout=1.5,
                check=False,
            )
            sink = proc.stdout.strip()
            if sink:
                return f"{sink}.monitor"
        except (subprocess.SubprocessError, OSError):
            pass
    return None


class SpectrumAnalyzer:
    """Converts streaming mono PCM into smooth, musical frequency bars."""

    def __init__(
        self,
        sample_rate: int = SAMPLE_RATE,
        fft_size: int = FFT_SIZE,
        min_freq: float = MIN_FREQ,
        max_freq: float = MAX_FREQ,
    ) -> None:
        self.sample_rate = sample_rate
        self.fft_size = fft_size
        self.min_freq = min_freq
        self.max_freq = min(max_freq, sample_rate * 0.48)

        self._window = np.hanning(fft_size).astype(np.float32) if np is not None else None
        self._window_gain = float(np.sum(self._window)) * 0.5 if self._window is not None else 1.0
        self._freqs = np.fft.rfftfreq(fft_size, 1.0 / sample_rate) if np is not None else None

        self._band_count = 0
        self._band_edges = None
        self._band_weights = None
        self._levels = None
        self._vel = None
        self._peaks = None
        self._peak_hold = None
        self._peak_vel = None
        self._agc_ref = 0.08
        self._last_time = time.monotonic()

    def _ensure_bands(self, num_bars: int) -> None:
        if np is None or self._band_count == num_bars:
            return
        self._band_count = num_bars
        edges = np.geomspace(self.min_freq, self.max_freq, num_bars + 1)
        self._band_edges = edges
        # Pink-noise tilt (+3 dB/oct relative to 100 Hz) so mids/highs feel alive.
        centers = np.sqrt(edges[:-1] * edges[1:])
        self._band_weights = np.power(np.maximum(centers, 40.0) / 100.0, 0.36).astype(np.float32)

        self._levels = np.zeros(num_bars, dtype=np.float32)
        self._vel = np.zeros(num_bars, dtype=np.float32)
        self._peaks = np.zeros(num_bars, dtype=np.float32)
        self._peak_hold = np.zeros(num_bars, dtype=np.float32)
        self._peak_vel = np.zeros(num_bars, dtype=np.float32)

    def decay_only(self, num_bars: int, dt: Optional[float] = None) -> list[float]:
        if np is None or num_bars <= 0:
            return [0.0] * max(0, num_bars)
        self._ensure_bands(num_bars)
        now = time.monotonic()
        if dt is None:
            dt = max(0.005, min(0.1, now - self._last_time))
        self._last_time = now
        self._apply_ballistics(np.zeros(num_bars, dtype=np.float32), dt)
        return self._levels.tolist()

    def process(self, samples: "np.ndarray", num_bars: int, dt: Optional[float] = None) -> list[float]:
        if np is None or num_bars <= 0 or samples is None or len(samples) < self.fft_size:
            return self.decay_only(num_bars, dt=dt)
        self._ensure_bands(num_bars)
        now = time.monotonic()
        if dt is None:
            dt = max(0.005, min(0.1, now - self._last_time))
        self._last_time = now

        seg = samples[-self.fft_size:]
        rms = float(np.sqrt(np.mean(seg * seg)))
        if rms < 1.5e-4:
            self._apply_ballistics(np.zeros(num_bars, dtype=np.float32), dt)
            return self._levels.tolist()

        windowed = seg * self._window
        spectrum = np.abs(np.fft.rfft(windowed)) / max(1e-6, self._window_gain)

        raw = np.empty(num_bars, dtype=np.float32)
        edges = self._band_edges
        freqs = self._freqs
        for i in range(num_bars):
            lo, hi = edges[i], edges[i + 1]
            idx_lo = int(np.searchsorted(freqs, lo, side="left"))
            idx_hi = int(np.searchsorted(freqs, hi, side="right"))
            if idx_hi <= idx_lo:
                center = 0.5 * (lo + hi)
                raw[i] = float(np.interp(center, freqs, spectrum))
            else:
                # Blend RMS & peak so sharp transients and sustained notes both show clearly.
                band_slice = spectrum[idx_lo:idx_hi]
                band_rms = float(np.sqrt(np.mean(band_slice * band_slice)))
                band_peak = float(np.max(band_slice))
                raw[i] = 0.55 * band_peak + 0.45 * band_rms

        weighted = raw * self._band_weights

        # Adaptive AGC: fast upward tracking on drops, slow graceful recovery.
        frame_peak = float(np.percentile(weighted, 96)) if num_bars >= 4 else float(np.max(weighted))
        target_ref = max(0.015, min(1.8, frame_peak * 1.12))
        if target_ref > self._agc_ref:
            alpha = 1.0 - math.exp(-dt / 0.14)
        else:
            alpha = 1.0 - math.exp(-dt / 3.8)
        self._agc_ref += (target_ref - self._agc_ref) * alpha

        # Map normalized magnitude onto a musical 44 dB logarithmic curve.
        norm = weighted / max(1e-5, self._agc_ref)
        db = 20.0 * np.log10(np.maximum(norm, 1e-4))
        dyn_db = 44.0
        target = np.clip((db + dyn_db) / dyn_db, 0.0, 1.0)
        target = np.power(target, 1.35)

        # Light 3-tap spatial smoothing for liquid flow without losing definition.
        if num_bars >= 3:
            padded = np.pad(target, 1, mode="edge")
            target = 0.14 * padded[:-2] + 0.72 * padded[1:-1] + 0.14 * padded[2:]

        self._apply_ballistics(target.astype(np.float32), dt)
        return self._levels.tolist()

    def _apply_ballistics(self, target: "np.ndarray", dt: float) -> None:
        rise_alpha = 1.0 - math.exp(-dt / 0.022)
        gravity = 4.2
        levels = self._levels
        vel = self._vel
        peaks = self._peaks
        hold = self._peak_hold
        pvel = self._peak_vel

        for i in range(self._band_count):
            t = float(target[i])
            cur = float(levels[i])
            if t >= cur:
                levels[i] = cur + (t - cur) * rise_alpha
                vel[i] = 0.0
            else:
                v = float(vel[i]) + gravity * dt
                nxt = cur - v * dt
                if nxt <= t:
                    levels[i] = t
                    vel[i] = 0.0
                else:
                    levels[i] = nxt
                    vel[i] = v

            val = float(levels[i])
            pk = float(peaks[i])
            if val >= pk:
                peaks[i] = val
                hold[i] = 0.22
                pvel[i] = 0.0
            elif hold[i] > 0.0:
                hold[i] = max(0.0, float(hold[i]) - dt)
            else:
                pv = float(pvel[i]) + 1.85 * dt
                npk = max(val, pk - pv * dt)
                peaks[i] = npk
                pvel[i] = 0.0 if npk <= val else pv

    def get_peaks(self) -> list[float]:
        if self._peaks is None:
            return []
        return self._peaks.tolist()


class AudioVisualizer:
    """Captures monitor audio in a background thread and renders ANSI bar strips."""

    def __init__(self, sample_rate: int = SAMPLE_RATE, fft_size: int = FFT_SIZE) -> None:
        self.sample_rate = sample_rate
        self.fft_size = fft_size
        self.analyzer = SpectrumAnalyzer(sample_rate=sample_rate, fft_size=fft_size)
        self.palette: list[tuple[int, int, int]] = list(DEFAULT_PALETTE)
        self._lock = threading.Lock()
        self._ring = np.zeros(fft_size * 2, dtype=np.float32) if np is not None else None
        self._has_signal = False
        self._last_pcm_time = 0.0
        self._stop = threading.Event()
        self._thread: Optional[threading.Thread] = None
        self._proc: Optional[subprocess.Popen] = None
        self.status = "starting"  # starting | live | unavailable

    def set_palette(self, palette: list[tuple[int, int, int]]) -> None:
        if palette:
            self.palette = list(palette)

    def start(self) -> None:
        if np is None or not shutil.which("parecord"):
            self.status = "unavailable"
            return
        if self._thread is not None:
            return
        self._stop.clear()
        self._thread = threading.Thread(target=self._capture_loop, daemon=True)
        self._thread.start()

    def _capture_loop(self) -> None:
        chunk_samples = 512
        chunk_bytes = chunk_samples * 2  # s16le mono
        retry_delay = 0.4

        while not self._stop.is_set():
            device = "@DEFAULT_MONITOR@"
            proc = None
            for attempt in range(2):
                if attempt == 1:
                    alt = _default_monitor_device()
                    if not alt:
                        break
                    device = alt
                cmd = [
                    "parecord",
                    "--raw",
                    "-d",
                    device,
                    f"--rate={self.sample_rate}",
                    "--format=s16le",
                    "--channels=1",
                    "--latency-msec=20",
                    "-n",
                    "tommyfi-viz",
                ]
                try:
                    proc = subprocess.Popen(
                        cmd,
                        stdin=subprocess.DEVNULL,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.DEVNULL,
                    )
                except OSError:
                    proc = None
                    continue

                # Wait briefly to make sure parecord didn't immediately fail to connect.
                time.sleep(0.08)
                if proc.poll() is None:
                    break
                proc = None

            if proc is None or proc.stdout is None:
                self.status = "unavailable"
                if self._stop.wait(retry_delay):
                    break
                retry_delay = min(4.0, retry_delay * 1.5)
                continue

            self._proc = proc
            self.status = "live"
            retry_delay = 0.4
            read_buf = bytearray()

            try:
                while not self._stop.is_set() and proc.poll() is None:
                    data = proc.stdout.read1(chunk_bytes) if hasattr(proc.stdout, "read1") else proc.stdout.read(chunk_bytes)
                    if not data:
                        break
                    read_buf.extend(data)
                    usable = (len(read_buf) // 2) * 2
                    if usable < 2:
                        continue
                    samples = np.frombuffer(bytes(read_buf[:usable]), dtype="<i2").astype(np.float32) / 32768.0
                    del read_buf[:usable]
                    if len(samples) == 0:
                        continue
                    with self._lock:
                        n = len(samples)
                        if n >= len(self._ring):
                            self._ring[:] = samples[-len(self._ring):]
                        else:
                            self._ring[:-n] = self._ring[n:]
                            self._ring[-n:] = samples
                        self._has_signal = True
                        self._last_pcm_time = time.monotonic()
            except OSError:
                pass
            finally:
                self._terminate_proc(proc)
                self._proc = None

            if not self._stop.is_set():
                self.status = "unavailable"
                if self._stop.wait(retry_delay):
                    break

    @staticmethod
    def _terminate_proc(proc: Optional[subprocess.Popen]) -> None:
        if proc is None:
            return
        if proc.poll() is None:
            try:
                proc.terminate()
                proc.wait(timeout=0.3)
            except (OSError, subprocess.TimeoutExpired):
                try:
                    proc.kill()
                    proc.wait(timeout=0.3)
                except OSError:
                    pass

    def stop(self) -> None:
        self._stop.set()
        self._terminate_proc(self._proc)
        if self._thread is not None:
            self._thread.join(timeout=0.5)
            self._thread = None

    def _compute_layout(self, max_cols: int) -> tuple[int, int, int]:
        """Return (num_bars, gap, left_pad) for clean centered bar layout."""
        inner = max(1, max_cols - 2)
        if inner >= 50:
            gap = 1
            num_bars = min(64, (inner + gap) // (1 + gap))
            used = num_bars * 2 - 1
        else:
            gap = 0
            num_bars = min(48, inner)
            used = num_bars
        left_pad = max(0, (max_cols - used) // 2)
        return num_bars, gap, left_pad

    def render_lines(
        self, max_cols: int, num_rows: int, paused: bool = False, no_color: bool = False
    ) -> list[str]:
        if max_cols <= 0 or num_rows <= 0:
            return []

        num_bars, gap, left_pad = self._compute_layout(max_cols)
        now = time.monotonic()

        samples = None
        if not paused and np is not None:
            with self._lock:
                if self._has_signal and (now - self._last_pcm_time) < 0.25:
                    samples = self._ring[-self.fft_size:].copy()

        if samples is not None:
            levels = self.analyzer.process(samples, num_bars)
        else:
            levels = self.analyzer.decay_only(num_bars)
        peaks = self.analyzer.get_peaks()

        total_steps = num_rows * 8
        # Build row-major strings from top row down to bottom row.
        rows_out: list[str] = []
        pad_str = " " * left_pad
        gap_str = " " * gap
        bar_colors = [_sample_gradient(self.palette, i / max(1, num_bars - 1)) for i in range(num_bars)]

        for row_idx in range(num_rows):
            row_from_bottom = num_rows - 1 - row_idx
            base_step = row_from_bottom * 8
            level_frac = (row_from_bottom + 0.5) / num_rows
            parts = [pad_str]
            last_rgb: Optional[tuple[int, int, int]] = None

            for i in range(num_bars):
                val_steps = levels[i] * total_steps
                peak_step = (peaks[i] if i < len(peaks) else 0.0) * total_steps
                fill = val_steps - base_step

                ch = " "
                is_peak = False
                if fill >= 8.0:
                    ch = "█"
                elif fill > 0.35:
                    idx = max(1, min(8, int(round(fill))))
                    ch = BAR_CHARS[idx]
                elif row_from_bottom == 0:
                    # Subtle whisper baseline so the visualizer strip stays grounded.
                    ch = "▁"
                elif peak_step > base_step + 0.6 and peak_step <= base_step + 8.0 and peak_step > val_steps + 1.2:
                    ch = "▁" if (peak_step - base_step) < 4.5 else "▔"
                    is_peak = True

                if no_color:
                    parts.append(ch)
                elif ch == " ":
                    parts.append(" ")
                else:
                    base_rgb = bar_colors[i]
                    if is_peak:
                        rgb = _lerp_rgb(base_rgb, (255, 255, 255), 0.62)
                    elif ch == "▁" and fill <= 0.35:
                        rgb = (_clamp_u8(base_rgb[0] * 0.28), _clamp_u8(base_rgb[1] * 0.28), _clamp_u8(base_rgb[2] * 0.28))
                    else:
                        rgb = _shade_vertical(base_rgb, level_frac)
                    if rgb != last_rgb:
                        parts.append(f"\x1b[38;2;{rgb[0]};{rgb[1]};{rgb[2]}m")
                        last_rgb = rgb
                    parts.append(ch)

                if gap and i < num_bars - 1:
                    parts.append(gap_str)

            if not no_color and last_rgb is not None:
                parts.append("\x1b[0m")
            rows_out.append("".join(parts))

        return rows_out
