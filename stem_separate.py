#!/usr/bin/env python3
"""GPU-accelerated 6-stem audio separator for tommyfi (HTDemucs v4 / htdemucs_6s).

Downloads audio (if URL), decodes via ffmpeg to 44.1 kHz stereo float32, runs
pretrained `htdemucs_6s` on CUDA (RTX GPU), and caches the 6 WAV stems:
    vocals.wav, drums.wav, bass.wav, guitar.wav, piano.wav, other.wav
under `tommyfi_data/stems/<track_key>/` for real-time CUDA spatial playback.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Optional

import numpy as np

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
STEMS_ROOT = os.path.join(SCRIPT_DIR, "tommyfi_data", "stems")
STEM_NAMES = ("vocals", "drums", "bass", "guitar", "piano", "other")
SAMPLE_RATE = 44100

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


def track_key(source: str) -> str:
    yt_id = extract_yt_id(source)
    if yt_id:
        return f"yt_{yt_id}"
    return f"src_{hashlib.sha256(source.encode('utf-8')).hexdigest()[:14]}"


def get_stems_dir(source: str, stems_root: str = STEMS_ROOT) -> str:
    return os.path.join(stems_root, track_key(source))


def is_stems_cached(stems_dir: str) -> bool:
    if not os.path.isdir(stems_dir):
        return False
    for name in STEM_NAMES:
        p = os.path.join(stems_dir, f"{name}.wav")
        if not os.path.isfile(p) or os.path.getsize(p) < 1024:
            return False
    return True


def get_cached_stems_dir(source: str, stems_root: str = STEMS_ROOT) -> Optional[str]:
    d = get_stems_dir(source, stems_root)
    return d if is_stems_cached(d) else None


def _emit(line: str) -> None:
    print(line, flush=True)


def _download_audio(url: str, tmp_dir: str) -> str:
    if not shutil.which("yt-dlp"):
        raise RuntimeError("yt-dlp is not installed.")
    out_tmpl = os.path.join(tmp_dir, "source.%(ext)s")
    cmd = [
        "yt-dlp",
        "--no-warnings",
        "--no-playlist",
        "-f",
        "bestaudio[acodec=opus]/bestaudio/best",
        "-o",
        out_tmpl,
    ]
    if shutil.which("deno") is None and shutil.which("node") is not None:
        cmd.extend(["--js-runtimes", "node"])
    cmd.append(url)
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False)
    if proc.returncode != 0:
        err = (proc.stderr or proc.stdout or "").strip().splitlines()
        raise RuntimeError(f"yt-dlp failed: {err[-1] if err else 'unknown error'}")
    for fname in os.listdir(tmp_dir):
        if fname.startswith("source.") and not fname.endswith((".part", ".ytdl")):
            return os.path.join(tmp_dir, fname)
    raise RuntimeError("Downloaded audio file not found.")


def _decode_to_f32_stereo(audio_path: str, sr: int = SAMPLE_RATE) -> np.ndarray:
    """Decode any audio file to float32 array of shape (2, num_samples)."""
    if not shutil.which("ffmpeg"):
        raise RuntimeError("ffmpeg is not installed.")
    cmd = [
        "ffmpeg",
        "-v",
        "error",
        "-i",
        audio_path,
        "-f",
        "f32le",
        "-acodec",
        "pcm_f32le",
        "-ac",
        "2",
        "-ar",
        str(sr),
        "pipe:1",
    ]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    if proc.returncode != 0 or not proc.stdout:
        err = proc.stderr.decode("utf-8", errors="replace").strip().splitlines()
        raise RuntimeError(f"ffmpeg decode failed: {err[-1] if err else 'empty output'}")
    pcm = np.frombuffer(proc.stdout, dtype="<f4")
    usable = (len(pcm) // 2) * 2
    if usable == 0:
        raise RuntimeError("Decoded audio is empty.")
    stereo = pcm[:usable].reshape(-1, 2).T.copy()
    return stereo


def separate_to_cache(
    source: str,
    title: str = "",
    stems_root: str = STEMS_ROOT,
    model_name: str = "htdemucs_6s",
    shifts: int = 1,
    device_pref: str = "cuda",
    force: bool = False,
) -> str:
    stems_dir = get_stems_dir(source, stems_root)
    if not force and is_stems_cached(stems_dir):
        _emit(f"CACHED {stems_dir}")
        return stems_dir

    os.makedirs(stems_root, exist_ok=True)
    tmp_dir = tempfile.mkdtemp(prefix="tommyfi_sep_")
    tmp_out = tempfile.mkdtemp(prefix="tommyfi_stems_out_", dir=stems_root)

    try:
        t0 = time.monotonic()
        if os.path.isfile(source):
            audio_file = source
            _emit("STAGE Decoding local audio...")
        else:
            _emit("STAGE Downloading audio stream...")
            audio_file = _download_audio(source, tmp_dir)
            _emit("STAGE Decoding audio (44.1 kHz stereo)...")

        stereo = _decode_to_f32_stereo(audio_file, SAMPLE_RATE)
        duration = stereo.shape[1] / float(SAMPLE_RATE)

        import soundfile as sf
        import torch
        from demucs.apply import apply_model
        from demucs.pretrained import get_model

        if device_pref == "cuda" and torch.cuda.is_available():
            device = torch.device("cuda")
            torch.backends.cuda.matmul.allow_tf32 = True
            torch.backends.cudnn.allow_tf32 = True
            dev_label = torch.cuda.get_device_name(0)
        else:
            device = torch.device("cpu")
            dev_label = "CPU"

        _emit(f"STAGE Loading {model_name} on {dev_label}...")
        model = get_model(model_name)
        model.to(device)
        model.eval()

        # Normalize mix like Demucs CLI does for clean headroom
        wav = torch.from_numpy(stereo)
        ref = wav.mean(0)
        mean = ref.mean()
        std = ref.std() + 1e-8
        wav_norm = (wav - mean) / std

        _emit(f"STAGE Separating 6 stems on {dev_label} ({duration:.1f}s audio)...")

        last_pct = -1

        def on_progress(info: dict) -> None:
            nonlocal last_pct
            if info.get("state") == "end":
                seg_idx = info.get("segment_offset", 0)
                total_len = max(1, wav_norm.shape[-1])
                pct = min(99, int(round((seg_idx / total_len) * 100)))
                if pct >= last_pct + 5:
                    last_pct = pct
                    _emit(f"PROGRESS {pct}")

        with torch.no_grad():
            sources = apply_model(
                model,
                wav_norm.unsqueeze(0),
                shifts=shifts,
                split=True,
                overlap=0.25,
                device=device,
                progress=False,
                callback=on_progress,
            )[0]

        sources = (sources * std + mean).cpu().numpy()

        _emit("STAGE Saving 6 stem WAV files...")
        src_names = list(model.sources)
        for name in STEM_NAMES:
            if name in src_names:
                idx = src_names.index(name)
                data = np.clip(sources[idx], -1.0, 1.0).T  # (samples, 2)
            else:
                data = np.zeros((stereo.shape[1], 2), dtype=np.float32)
            sf.write(os.path.join(tmp_out, f"{name}.wav"), data, SAMPLE_RATE, subtype="PCM_16")

        meta = {
            "title": title or os.path.basename(source),
            "source": source,
            "model": model_name,
            "duration": round(duration, 2),
            "sample_rate": SAMPLE_RATE,
            "stems": list(STEM_NAMES),
            "elapsed_sec": round(time.monotonic() - t0, 2),
        }
        with open(os.path.join(tmp_out, "meta.json"), "w", encoding="utf-8") as f:
            json.dump(meta, f, indent=2)

        if os.path.isdir(stems_dir):
            shutil.rmtree(stems_dir, ignore_errors=True)
        os.replace(tmp_out, stems_dir)
        tmp_out = ""
        _emit(f"PROGRESS 100")
        _emit(f"DONE {stems_dir}")
        return stems_dir
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        if tmp_out and os.path.isdir(tmp_out):
            shutil.rmtree(tmp_out, ignore_errors=True)


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Separate audio into 6 stems using HTDemucs on CUDA")
    p.add_argument("source", help="YouTube URL or local audio file path")
    p.add_argument("--title", default="", help="Display title stored in meta.json")
    p.add_argument("--model", default="htdemucs_6s", help="Demucs model name (default: htdemucs_6s)")
    p.add_argument("--shifts", type=int, default=1, help="Random shift averaging count (default: 1)")
    p.add_argument("--device", choices=("cuda", "cpu"), default="cuda")
    p.add_argument("--force", action="store_true", help="Re-separate even if cached")
    p.add_argument("--out-root", default=STEMS_ROOT, help="Override stems cache directory")
    return p.parse_args()


def main() -> int:
    args = parse_args()
    try:
        separate_to_cache(
            source=args.source,
            title=args.title,
            stems_root=args.out_root,
            model_name=args.model,
            shifts=args.shifts,
            device_pref=args.device,
            force=args.force,
        )
        return 0
    except Exception as exc:
        _emit(f"ERROR {exc}")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
