/*
 * tommyfi_mixer — Real-Time 2-Deck 6-Stem DJ Mixer + 4 Live Beat Slots
 *
 * Features:
 *   - 2 independent 6-stem decks (Deck A & Deck B) loading cached stem folders
 *     (vocals, drums, bass, guitar, piano, other) with per-stem Mute/Solo/Gain
 *   - Smooth equal-power Crossfader (A <-> B)
 *   - Per-deck Speed knob (0.50x..1.50x varispeed with linear interpolation)
 *   - Per-deck 3-band EQ (Low/Mid/High kills) + resonant DJ Filter (LPF <-> HPF)
 *   - 4 simultaneous live Beat Slot FIFO inputs (non-blocking stereo ring buffers)
 *     so up to 4 tommyfi_beats instances can play in parallel with the mix
 *   - Master Volume, soft-knee tanh limiter, per-deck & master VU meters
 *   - Live WAV mix recorder (REC_START / REC_STOP)
 *   - Streams raw s16le 44.1 kHz stereo PCM to stdout (for paplay or piping)
 *   - Stdin command protocol + stderr JSON telemetry
 */

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#ifndef _WIN32
#include <fcntl.h>
#include <sys/select.h>
#include <unistd.h>
#endif

static constexpr int SAMPLE_RATE = 44100;
static constexpr float SR_F = 44100.0f;
static constexpr float INV_SR = 1.0f / SR_F;
static constexpr float PI_F = 3.14159265358979323846f;
static constexpr int BLOCK_FRAMES = 512;
static constexpr int NUM_DECKS = 2;
static constexpr int NUM_STEMS = 6;
static constexpr int NUM_BEATS = 4;

static const char* STEM_NAMES[NUM_STEMS] = {
    "vocals", "drums", "bass", "guitar", "piano", "other"
};

static inline float clampf(float x, float lo, float hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static std::string json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 4);
    for (char c : s) {
        switch (c) {
            case '"': out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\n': out += "\\n"; break;
            case '\r': out += "\\r"; break;
            case '\t': out += "\\t"; break;
            default:
                if (static_cast<unsigned char>(c) >= 32) out += c;
                break;
        }
    }
    return out;
}

// ---------------------------------------------------------------------------
// Minimal WAV reader & writer
// ---------------------------------------------------------------------------

static bool read_wav_stereo_f32(
    const std::string& path,
    std::vector<float>& out_l,
    std::vector<float>& out_r,
    int& out_sr
) {
    std::ifstream f(path, std::ios::binary);
    if (!f) return false;
    char riff[12];
    if (!f.read(riff, 12)) return false;
    if (std::memcmp(riff, "RIFF", 4) != 0 || std::memcmp(riff + 8, "WAVE", 4) != 0) return false;

    uint16_t audio_fmt = 0, num_ch = 0, bits = 0;
    uint32_t sr = 0;
    std::vector<uint8_t> raw;

    while (f) {
        char id[4];
        uint32_t sz = 0;
        if (!f.read(id, 4) || !f.read(reinterpret_cast<char*>(&sz), 4)) break;
        if (std::memcmp(id, "fmt ", 4) == 0) {
            std::vector<uint8_t> fmt(sz);
            if (!f.read(reinterpret_cast<char*>(fmt.data()), sz) || sz < 16) return false;
            std::memcpy(&audio_fmt, fmt.data() + 0, 2);
            std::memcpy(&num_ch, fmt.data() + 2, 2);
            std::memcpy(&sr, fmt.data() + 4, 4);
            std::memcpy(&bits, fmt.data() + 14, 2);
            if (audio_fmt == 0xFFFE && sz >= 40) {
                std::memcpy(&audio_fmt, fmt.data() + 24, 2);
            }
        } else if (std::memcmp(id, "data", 4) == 0) {
            raw.resize(sz);
            if (!f.read(reinterpret_cast<char*>(raw.data()), sz)) {
                raw.resize(static_cast<size_t>(f.gcount()));
            }
        } else {
            f.seekg(sz, std::ios::cur);
        }
        if (sz & 1) f.seekg(1, std::ios::cur);
    }

    if (raw.empty() || num_ch == 0 || sr == 0 || bits == 0) return false;
    size_t bps = bits / 8;
    size_t frame_bytes = bps * num_ch;
    if (frame_bytes == 0) return false;
    size_t frames = raw.size() / frame_bytes;
    if (frames == 0) return false;

    auto read_s = [&](size_t idx) -> float {
        const uint8_t* p = raw.data() + idx * bps;
        if (audio_fmt == 3 && bits == 32) {
            float v; std::memcpy(&v, p, 4); return v;
        } else if (audio_fmt == 1 && bits == 16) {
            int16_t v; std::memcpy(&v, p, 2); return v * (1.0f / 32768.0f);
        } else if (audio_fmt == 1 && bits == 24) {
            int32_t v = p[0] | (p[1] << 8) | (p[2] << 16);
            if (v & 0x800000) v |= 0xFF000000;
            return v * (1.0f / 8388608.0f);
        } else if (audio_fmt == 1 && bits == 32) {
            int32_t v; std::memcpy(&v, p, 4); return v * (1.0f / 2147483648.0f);
        }
        return 0.0f;
    };

    out_l.resize(frames);
    out_r.resize(frames);
    for (size_t i = 0; i < frames; ++i) {
        out_l[i] = read_s(i * num_ch);
        out_r[i] = (num_ch > 1) ? read_s(i * num_ch + 1) : out_l[i];
    }
    out_sr = static_cast<int>(sr);
    return true;
}

static void write_wav_header(FILE* f, uint32_t data_bytes) {
    uint32_t riff_sz = 36 + data_bytes;
    uint32_t fmt_sz = 16;
    uint16_t audio_fmt = 1, num_ch = 2, bits = 16, block_align = 4;
    uint32_t sr = SAMPLE_RATE, byte_rate = SAMPLE_RATE * 4;
    std::fseek(f, 0, SEEK_SET);
    std::fwrite("RIFF", 1, 4, f);
    std::fwrite(&riff_sz, 4, 1, f);
    std::fwrite("WAVE", 1, 4, f);
    std::fwrite("fmt ", 1, 4, f);
    std::fwrite(&fmt_sz, 4, 1, f);
    std::fwrite(&audio_fmt, 2, 1, f);
    std::fwrite(&num_ch, 2, 1, f);
    std::fwrite(&sr, 4, 1, f);
    std::fwrite(&byte_rate, 4, 1, f);
    std::fwrite(&block_align, 2, 1, f);
    std::fwrite(&bits, 2, 1, f);
    std::fwrite("data", 1, 4, f);
    std::fwrite(&data_bytes, 4, 1, f);
}

struct WavWriter {
    FILE* f = nullptr;
    uint32_t data_bytes = 0;
    std::string path;
    bool open(const std::string& p) {
        close();
        f = std::fopen(p.c_str(), "wb");
        if (!f) return false;
        path = p;
        data_bytes = 0;
        write_wav_header(f, 0);
        return true;
    }
    void write_pcm(const int16_t* pcm, size_t frames) {
        if (!f) return;
        size_t bytes = frames * 2 * sizeof(int16_t);
        std::fwrite(pcm, 1, bytes, f);
        data_bytes += static_cast<uint32_t>(bytes);
    }
    void close() {
        if (!f) return;
        write_wav_header(f, data_bytes);
        std::fclose(f);
        f = nullptr;
    }
    ~WavWriter() { close(); }
};

// ---------------------------------------------------------------------------
// Per-deck DSP: 3-Band Isolator EQ + Resonant DJ Filter (LPF <-> HPF)
// ---------------------------------------------------------------------------

struct SVF {
    float low = 0.0f, band = 0.0f;
    void reset() { low = band = 0.0f; }
    inline void process(float x, float cutoff_hz, float q, float& lp, float& bp, float& hp) {
        float fc = clampf(cutoff_hz, 20.0f, 18000.0f);
        float f = clampf(2.0f * std::sin(PI_F * fc * INV_SR), 0.001f, 0.85f);
        float damp = clampf(1.0f / std::max(0.5f, q), 0.08f, 2.0f);
        hp = x - low - damp * band;
        band += f * hp;
        low += f * band;
        band = clampf(band, -8.0f, 8.0f);
        low = clampf(low, -8.0f, 8.0f);
        lp = low;
        bp = band;
    }
};

struct ThreeBandEQ {
    // Simple phase-friendly Linkwitz-like 1-pole splits at 250 Hz & 2800 Hz
    float lp_low = 0.0f;
    float lp_high = 0.0f;
    const float a_low = 1.0f - std::exp(-2.0f * PI_F * 250.0f * INV_SR);
    const float a_high = 1.0f - std::exp(-2.0f * PI_F * 2800.0f * INV_SR);
    void reset() { lp_low = lp_high = 0.0f; }
    inline float process(float x, float g_low, float g_mid, float g_hi) {
        lp_low += a_low * (x - lp_low);
        lp_high += a_high * (x - lp_high);
        float low = lp_low;
        float mid = lp_high - lp_low;
        float hi = x - lp_high;
        return low * g_low + mid * g_mid + hi * g_hi;
    }
};

// ---------------------------------------------------------------------------
// 6-Stem Deck
// ---------------------------------------------------------------------------

struct Deck {
    bool loaded = false;
    bool playing = false;
    bool loop_enabled = true;
    std::string stems_dir;
    std::string title;

    std::vector<float> stem_l[NUM_STEMS];
    std::vector<float> stem_r[NUM_STEMS];
    size_t total_frames = 0;
    int stem_sr = SAMPLE_RATE;

    double pos = 0.0;        // current frame position (fractional for speed!)
    float vol = 0.90f;       // 0.0..1.5
    float speed = 1.00f;     // 0.50..1.50
    float eq_low = 1.0f;     // 0.0..1.5 (0 = kill!)
    float eq_mid = 1.0f;
    float eq_hi = 1.0f;
    float filter = 0.0f;     // -1.0 (LPF) .. 0.0 (flat) .. +1.0 (HPF)

    float stem_gain[NUM_STEMS] = {1.0f, 1.0f, 1.0f, 1.0f, 1.0f, 1.0f};
    bool stem_muted[NUM_STEMS] = {false, false, false, false, false, false};
    int stem_solo = -1;      // -1 = none, 0..5 = solo

    ThreeBandEQ eq_l, eq_r;
    SVF flt_l, flt_r;
    float vu = 0.0f;

    bool load_stems(const std::string& dir, const std::string& label) {
        std::vector<float> nl[NUM_STEMS], nr[NUM_STEMS];
        size_t max_len = 0;
        int sr = SAMPLE_RATE;
        for (int s = 0; s < NUM_STEMS; ++s) {
            std::string p = dir + "/" + STEM_NAMES[s] + ".wav";
            int s_sr = SAMPLE_RATE;
            if (!read_wav_stereo_f32(p, nl[s], nr[s], s_sr)) {
                return false;
            }
            sr = s_sr;
            max_len = std::max(max_len, nl[s].size());
        }
        for (int s = 0; s < NUM_STEMS; ++s) {
            stem_l[s] = std::move(nl[s]);
            stem_r[s] = std::move(nr[s]);
            stem_muted[s] = false;
            stem_gain[s] = 1.0f;
        }
        stems_dir = dir;
        title = label.empty() ? dir : label;
        total_frames = max_len;
        stem_sr = sr;
        pos = 0.0;
        loaded = true;
        playing = false;
        stem_solo = -1;
        eq_low = eq_mid = eq_hi = 1.0f;
        filter = 0.0f;
        eq_l.reset(); eq_r.reset();
        flt_l.reset(); flt_r.reset();
        return true;
    }

    void unload() {
        for (int s = 0; s < NUM_STEMS; ++s) {
            stem_l[s].clear();
            stem_r[s].clear();
        }
        loaded = false;
        playing = false;
        pos = 0.0;
        total_frames = 0;
        stems_dir.clear();
        title.clear();
        vu = 0.0f;
    }

    void seek_sec(double sec) {
        if (!loaded || total_frames == 0) return;
        double target = sec * static_cast<double>(stem_sr);
        pos = std::max(0.0, std::min(static_cast<double>(total_frames - 1), target));
        eq_l.reset(); eq_r.reset();
        flt_l.reset(); flt_r.reset();
    }

    inline void render_frame(float& out_l, float& out_r) {
        if (!loaded || !playing || total_frames < 2) {
            out_l = 0.0f; out_r = 0.0f;
            return;
        }
        size_t i0 = static_cast<size_t>(pos);
        if (i0 + 1 >= total_frames) {
            if (loop_enabled) {
                pos = 0.0;
                i0 = 0;
            } else {
                playing = false;
                out_l = 0.0f; out_r = 0.0f;
                return;
            }
        }
        float frac = static_cast<float>(pos - static_cast<double>(i0));

        float l = 0.0f, r = 0.0f;
        for (int s = 0; s < NUM_STEMS; ++s) {
            // Solo always overrides mute so clicking S on any stem immediately isolates it!
            if (stem_solo >= 0) {
                if (stem_solo != s) continue;
            } else if (stem_muted[s]) {
                continue;
            }
            size_t slen = stem_l[s].size();
            if (i0 + 1 >= slen) continue;
            float g = stem_gain[s];
            if (g <= 1e-4f) continue;
            float sl = stem_l[s][i0] * (1.0f - frac) + stem_l[s][i0 + 1] * frac;
            float sr = stem_r[s][i0] * (1.0f - frac) + stem_r[s][i0 + 1] * frac;
            l += sl * g;
            r += sr * g;
        }

        // Advance playback cursor (resample to output SR + Speed knob!)
        double sr_ratio = static_cast<double>(stem_sr) / static_cast<double>(SAMPLE_RATE);
        pos += static_cast<double>(clampf(speed, 0.25f, 2.0f)) * sr_ratio;

        // 3-band EQ isolator
        l = eq_l.process(l, eq_low, eq_mid, eq_hi);
        r = eq_r.process(r, eq_low, eq_mid, eq_hi);

        // Resonant DJ Filter Sweep
        if (filter < -0.02f) {
            float cut = 16000.0f * std::pow(0.008f, -filter);
            float lp, bp, hp;
            flt_l.process(l, cut, 2.0f, lp, bp, hp); l = lp;
            flt_r.process(r, cut, 2.0f, lp, bp, hp); r = lp;
        } else if (filter > 0.02f) {
            float cut = 35.0f * std::pow(120.0f, filter);
            float lp, bp, hp;
            flt_l.process(l, cut, 1.9f, lp, bp, hp); l = hp;
            flt_r.process(r, cut, 1.9f, lp, bp, hp); r = hp;
        }

        out_l = l * vol;
        out_r = r * vol;
    }
};

// ---------------------------------------------------------------------------
// Live Beat Slot FIFO Input (4 simultaneous beat adders!)
// ---------------------------------------------------------------------------

struct BeatSlot {
    static constexpr size_t RING_FRAMES = SAMPLE_RATE * 2;
    int fd = -1;
    bool active = false;
    bool muted = false;
    float vol = 0.85f;
    std::string label;
    std::string path;
    std::vector<float> ring_l, ring_r;
    size_t rpos = 0, wpos = 0, count = 0;
    std::vector<uint8_t> byte_rem;
    float vu = 0.0f;

    BeatSlot() : ring_l(RING_FRAMES, 0.0f), ring_r(RING_FRAMES, 0.0f) {}

    void close_pipe() {
#ifndef _WIN32
        if (fd >= 0) {
            close(fd);
            fd = -1;
        }
#endif
        active = false;
        muted = false;
        label.clear();
        path.clear();
        rpos = wpos = count = 0;
        byte_rem.clear();
        vu = 0.0f;
    }

    bool open_pipe(const std::string& p, const std::string& lbl) {
        close_pipe();
#ifndef _WIN32
        fd = open(p.c_str(), O_RDONLY | O_NONBLOCK);
        if (fd < 0) return false;
        path = p;
        label = lbl.empty() ? "beat" : lbl;
        active = true;
        muted = false;
        return true;
#else
        (void)p; (void)lbl;
        return false;
#endif
    }

    void drain() {
#ifndef _WIN32
        if (fd < 0) return;
        uint8_t tmp[8192];
        while (count + 512 < RING_FRAMES) {
            size_t space_bytes = (RING_FRAMES - count) * 4;
            size_t to_read = std::min(sizeof(tmp), space_bytes);
            ssize_t n = read(fd, tmp, to_read);
            if (n <= 0) break;
            std::vector<uint8_t> merged;
            const uint8_t* src = tmp;
            size_t avail = static_cast<size_t>(n);
            if (!byte_rem.empty()) {
                merged = byte_rem;
                merged.insert(merged.end(), tmp, tmp + n);
                src = merged.data();
                avail = merged.size();
                byte_rem.clear();
            }
            size_t frames = avail / 4;
            size_t rem = avail % 4;
            for (size_t i = 0; i < frames; ++i) {
                int16_t sl, sr;
                std::memcpy(&sl, src + i * 4, 2);
                std::memcpy(&sr, src + i * 4 + 2, 2);
                ring_l[wpos] = sl * (1.0f / 32768.0f);
                ring_r[wpos] = sr * (1.0f / 32768.0f);
                wpos = (wpos + 1) % RING_FRAMES;
                count++;
            }
            if (rem > 0) {
                byte_rem.assign(src + frames * 4, src + avail);
            }
        }
#endif
    }

    inline void pop(float& l, float& r) {
        if (count > 0) {
            l = ring_l[rpos];
            r = ring_r[rpos];
            rpos = (rpos + 1) % RING_FRAMES;
            count--;
        } else {
            l = 0.0f; r = 0.0f;
        }
    }

    ~BeatSlot() { close_pipe(); }
};

// ---------------------------------------------------------------------------
// Mixer State & Main Loop
// ---------------------------------------------------------------------------

struct Mixer {
    Deck decks[NUM_DECKS];
    BeatSlot beats[NUM_BEATS];
    int beat_solo = -1;       // -1 = none, 0..3 = solo beat slot
    float crossfader = 0.0f;  // -1.0 (A) .. 0.0 (center) .. +1.0 (B)
    float master_vol = 0.90f;
    float master_bpm = 128.0f;
    float vu_l = 0.0f, vu_r = 0.0f;

    WavWriter rec;
    bool recording = false;
    uint64_t rec_frames = 0;

    std::string last_msg;
    std::string last_err;
    bool dirty = true;

    void render_block(int frames, int16_t* out_pcm) {
        for (int b = 0; b < NUM_BEATS; ++b) {
            if (beats[b].active) beats[b].drain();
        }

        // Equal-power crossfader (-1=A, 0=both 0.707? Use smooth DJ full-center curve!)
        float xf = clampf(crossfader, -1.0f, 1.0f);
        float t = 0.5f * (xf + 1.0f); // 0..1
        // Full 1.0 at center blend, fading smoothly to 0 on opposite edge
        float gain_a = std::min(1.0f, std::cos(t * PI_F * 0.5f) * 1.41421356f);
        float gain_b = std::min(1.0f, std::sin(t * PI_F * 0.5f) * 1.41421356f);

        float peak_l = 0.0f, peak_r = 0.0f;
        float peak_d[NUM_DECKS] = {};
        float peak_b[NUM_BEATS] = {};

        for (int n = 0; n < frames; ++n) {
            float al = 0.0f, ar = 0.0f, bl = 0.0f, br = 0.0f;
            decks[0].render_frame(al, ar);
            decks[1].render_frame(bl, br);

            al *= gain_a; ar *= gain_a;
            bl *= gain_b; br *= gain_b;
            peak_d[0] = std::max(peak_d[0], std::max(std::fabs(al), std::fabs(ar)));
            peak_d[1] = std::max(peak_d[1], std::max(std::fabs(bl), std::fabs(br)));

            float ml = al + bl;
            float mr = ar + br;

            // Layer all 4 simultaneous live beat slots!
            for (int b = 0; b < NUM_BEATS; ++b) {
                if (!beats[b].active) continue;
                float xl = 0.0f, xr = 0.0f;
                beats[b].pop(xl, xr);
                bool aud = !beats[b].muted && (beat_solo < 0 || beat_solo == b);
                if (!aud) continue;
                xl *= beats[b].vol;
                xr *= beats[b].vol;
                peak_b[b] = std::max(peak_b[b], std::max(std::fabs(xl), std::fabs(xr)));
                ml += xl;
                mr += xr;
            }

            // Soft-knee limiter
            ml = std::tanh(ml * master_vol * 0.90f) * 0.96f;
            mr = std::tanh(mr * master_vol * 0.90f) * 0.96f;

            peak_l = std::max(peak_l, std::fabs(ml));
            peak_r = std::max(peak_r, std::fabs(mr));

            out_pcm[n * 2 + 0] = static_cast<int16_t>(clampf(ml, -1.0f, 1.0f) * 32767.0f);
            out_pcm[n * 2 + 1] = static_cast<int16_t>(clampf(mr, -1.0f, 1.0f) * 32767.0f);
        }

        vu_l = std::max(peak_l, vu_l * 0.78f);
        vu_r = std::max(peak_r, vu_r * 0.78f);
        for (int d = 0; d < NUM_DECKS; ++d) decks[d].vu = std::max(peak_d[d], decks[d].vu * 0.78f);
        for (int b = 0; b < NUM_BEATS; ++b) beats[b].vu = std::max(peak_b[b], beats[b].vu * 0.78f);

        if (recording) {
            rec.write_pcm(out_pcm, frames);
            rec_frames += frames;
        }
    }

    void emit_status() {
        std::ostringstream oss;
        oss << std::fixed << std::setprecision(3);
        oss << "{\"xf\":" << crossfader
            << ",\"mvol\":" << master_vol
            << ",\"bpm\":" << master_bpm
            << ",\"vu\":[" << vu_l << "," << vu_r << "]"
            << ",\"rec\":" << (recording ? "true" : "false")
            << ",\"rec_sec\":" << (static_cast<double>(rec_frames) / SAMPLE_RATE)
            << ",\"beat_solo\":" << beat_solo
            << ",\"decks\":[";
        for (int d = 0; d < NUM_DECKS; ++d) {
            const Deck& dk = decks[d];
            double pos_sec = (dk.stem_sr > 0) ? (dk.pos / dk.stem_sr) : 0.0;
            double dur_sec = (dk.stem_sr > 0) ? (static_cast<double>(dk.total_frames) / dk.stem_sr) : 0.0;
            if (d) oss << ",";
            oss << "{\"loaded\":" << (dk.loaded ? "true" : "false")
                << ",\"playing\":" << (dk.playing ? "true" : "false")
                << ",\"title\":\"" << json_escape(dk.title) << "\""
                << ",\"pos\":" << pos_sec
                << ",\"dur\":" << dur_sec
                << ",\"vol\":" << dk.vol
                << ",\"speed\":" << dk.speed
                << ",\"eq\":[" << dk.eq_low << "," << dk.eq_mid << "," << dk.eq_hi << "]"
                << ",\"flt\":" << dk.filter
                << ",\"solo\":" << dk.stem_solo
                << ",\"vu\":" << dk.vu
                << ",\"muted\":[";
            for (int s = 0; s < NUM_STEMS; ++s) {
                if (s) oss << ",";
                oss << (dk.stem_muted[s] ? "true" : "false");
            }
            oss << "],\"gains\":[";
            for (int s = 0; s < NUM_STEMS; ++s) {
                if (s) oss << ",";
                oss << dk.stem_gain[s];
            }
            oss << "]}";
        }
        oss << "],\"beats\":[";
        for (int b = 0; b < NUM_BEATS; ++b) {
            const BeatSlot& bs = beats[b];
            if (b) oss << ",";
            oss << "{\"active\":" << (bs.active ? "true" : "false")
                << ",\"muted\":" << (bs.muted ? "true" : "false")
                << ",\"vol\":" << bs.vol
                << ",\"vu\":" << bs.vu
                << ",\"label\":\"" << json_escape(bs.label) << "\"}";
        }
        oss << "]";
        if (!last_msg.empty()) oss << ",\"msg\":\"" << json_escape(last_msg) << "\"";
        if (!last_err.empty()) oss << ",\"err\":\"" << json_escape(last_err) << "\"";
        oss << "}\n";
        std::fputs(oss.str().c_str(), stderr);
        std::fflush(stderr);
        last_msg.clear();
        last_err.clear();
        dirty = false;
    }

    void handle_command(const std::string& line) {
        if (line.empty()) return;
        std::istringstream iss(line);
        std::string cmd;
        iss >> cmd;
        if (cmd.empty()) return;

        if (cmd == "LOAD") {
            int d; std::string dir;
            if ((iss >> d >> dir) && d >= 0 && d < NUM_DECKS) {
                std::string label;
                std::getline(iss >> std::ws, label);
                if (decks[d].load_stems(dir, label)) {
                    last_msg = std::string("Deck ") + (d == 0 ? "A" : "B") + " loaded: " + decks[d].title;
                } else {
                    last_err = "Failed to load stems: " + dir;
                }
                dirty = true;
            }
        } else if (cmd == "UNLOAD") {
            int d; if ((iss >> d) && d >= 0 && d < NUM_DECKS) { decks[d].unload(); dirty = true; }
        } else if (cmd == "PLAY") {
            int d; if ((iss >> d) && d >= 0 && d < NUM_DECKS && decks[d].loaded) { decks[d].playing = true; dirty = true; }
        } else if (cmd == "PAUSE") {
            int d; if ((iss >> d) && d >= 0 && d < NUM_DECKS) { decks[d].playing = false; dirty = true; }
        } else if (cmd == "TOGGLE") {
            int d; if ((iss >> d) && d >= 0 && d < NUM_DECKS && decks[d].loaded) { decks[d].playing = !decks[d].playing; dirty = true; }
        } else if (cmd == "SEEK") {
            int d; double sec;
            if ((iss >> d >> sec) && d >= 0 && d < NUM_DECKS) { decks[d].seek_sec(sec); dirty = true; }
        } else if (cmd == "SEEKREL") {
            int d; double dsec;
            if ((iss >> d >> dsec) && d >= 0 && d < NUM_DECKS && decks[d].loaded) {
                double cur = decks[d].pos / std::max(1, decks[d].stem_sr);
                decks[d].seek_sec(cur + dsec);
                dirty = true;
            }
        } else if (cmd == "XF") {
            float v; if (iss >> v) { crossfader = clampf(v, -1.0f, 1.0f); dirty = true; }
        } else if (cmd == "MVOL") {
            float v; if (iss >> v) { master_vol = clampf(v, 0.0f, 1.5f); dirty = true; }
        } else if (cmd == "BPM") {
            float v; if (iss >> v) { master_bpm = clampf(v, 50.0f, 200.0f); dirty = true; }
        } else if (cmd == "VOL") {
            int d; float v;
            if ((iss >> d >> v) && d >= 0 && d < NUM_DECKS) { decks[d].vol = clampf(v, 0.0f, 1.5f); dirty = true; }
        } else if (cmd == "SPEED") {
            int d; float v;
            if ((iss >> d >> v) && d >= 0 && d < NUM_DECKS) { decks[d].speed = clampf(v, 0.5f, 1.5f); dirty = true; }
        } else if (cmd == "EQ") {
            int d, band; float v;
            if ((iss >> d >> band >> v) && d >= 0 && d < NUM_DECKS && band >= 0 && band < 3) {
                float cv = clampf(v, 0.0f, 1.5f);
                if (band == 0) decks[d].eq_low = cv;
                else if (band == 1) decks[d].eq_mid = cv;
                else decks[d].eq_hi = cv;
                dirty = true;
            }
        } else if (cmd == "FLT") {
            int d; float v;
            if ((iss >> d >> v) && d >= 0 && d < NUM_DECKS) { decks[d].filter = clampf(v, -1.0f, 1.0f); dirty = true; }
        } else if (cmd == "STEM_MUTE") {
            int d, s, m;
            if ((iss >> d >> s >> m) && d >= 0 && d < NUM_DECKS && s >= 0 && s < NUM_STEMS) {
                decks[d].stem_muted[s] = (m != 0);
                dirty = true;
            }
        } else if (cmd == "STEM_GAIN") {
            int d, s; float g;
            if ((iss >> d >> s >> g) && d >= 0 && d < NUM_DECKS && s >= 0 && s < NUM_STEMS) {
                decks[d].stem_gain[s] = clampf(g, 0.0f, 2.0f);
                dirty = true;
            }
        } else if (cmd == "STEM_SOLO") {
            int d, s;
            if ((iss >> d >> s) && d >= 0 && d < NUM_DECKS) {
                if (s < 0 || s >= NUM_STEMS) {
                    decks[d].stem_solo = -1;
                    last_msg = std::string("Deck ") + (d == 0 ? "A" : "B") + ": ALL stems on";
                } else if (decks[d].stem_solo == s) {
                    decks[d].stem_solo = -1;
                    last_msg = std::string("Deck ") + (d == 0 ? "A" : "B") + ": un-soloed " + STEM_NAMES[s];
                } else {
                    decks[d].stem_solo = s;
                    last_msg = std::string("Deck ") + (d == 0 ? "A" : "B") + ": ISOLATED " + STEM_NAMES[s];
                }
                dirty = true;
            }
        } else if (cmd == "ALL_STEMS") {
            int d;
            if ((iss >> d) && d >= 0 && d < NUM_DECKS) {
                decks[d].stem_solo = -1;
                for (int s = 0; s < NUM_STEMS; ++s) decks[d].stem_muted[s] = false;
                last_msg = std::string("Deck ") + (d == 0 ? "A" : "B") + ": ALL stems reset";
                dirty = true;
            }
        } else if (cmd == "VOC_ONLY") {
            int d;
            if ((iss >> d) && d >= 0 && d < NUM_DECKS) {
                decks[d].stem_solo = (decks[d].stem_solo == 0) ? -1 : 0;
                decks[d].stem_muted[0] = false;
                dirty = true;
            }
        } else if (cmd == "INST_ONLY") {
            int d;
            if ((iss >> d) && d >= 0 && d < NUM_DECKS) {
                decks[d].stem_solo = -1;
                decks[d].stem_muted[0] = !decks[d].stem_muted[0];
                dirty = true;
            }
        } else if (cmd == "BEAT_OPEN") {
            int slot; std::string path;
            if ((iss >> slot >> path) && slot >= 0 && slot < NUM_BEATS) {
                std::string label;
                std::getline(iss >> std::ws, label);
                if (beats[slot].open_pipe(path, label)) {
                    last_msg = "Beat " + std::to_string(slot + 1) + " ON: " + beats[slot].label;
                } else {
                    last_err = "Failed to open beat pipe " + path;
                }
                dirty = true;
            }
        } else if (cmd == "BEAT_CLOSE") {
            int slot;
            if ((iss >> slot) && slot >= 0 && slot < NUM_BEATS) {
                beats[slot].close_pipe();
                if (beat_solo == slot) beat_solo = -1;
                dirty = true;
            }
        } else if (cmd == "BEAT_MUTE") {
            int slot, m;
            if ((iss >> slot >> m) && slot >= 0 && slot < NUM_BEATS) {
                beats[slot].muted = (m != 0);
                dirty = true;
            }
        } else if (cmd == "BEAT_VOL") {
            int slot; float v;
            if ((iss >> slot >> v) && slot >= 0 && slot < NUM_BEATS) {
                beats[slot].vol = clampf(v, 0.0f, 1.5f);
                dirty = true;
            }
        } else if (cmd == "BEAT_SOLO") {
            int slot;
            if (iss >> slot) {
                if (slot < 0 || slot >= NUM_BEATS) beat_solo = -1;
                else beat_solo = (beat_solo == slot) ? -1 : slot;
                dirty = true;
            }
        } else if (cmd == "REC_START") {
            std::string path;
            std::getline(iss >> std::ws, path);
            if (!path.empty() && rec.open(path)) {
                recording = true;
                rec_frames = 0;
                last_msg = "Recording mix -> " + path;
            } else {
                last_err = "Failed to start mix recording";
            }
            dirty = true;
        } else if (cmd == "REC_STOP") {
            if (recording) {
                std::string p = rec.path;
                rec.close();
                recording = false;
                last_msg = "Saved mix -> " + p;
            }
            dirty = true;
        }
    }
};

static bool poll_stdin(Mixer& mx, std::string& in_buf) {
#ifndef _WIN32
    fd_set rfds;
    FD_ZERO(&rfds);
    FD_SET(STDIN_FILENO, &rfds);
    timeval tv{0, 0};
    int rc = select(STDIN_FILENO + 1, &rfds, nullptr, nullptr, &tv);
    if (rc > 0 && FD_ISSET(STDIN_FILENO, &rfds)) {
        char buf[4096];
        ssize_t n = read(STDIN_FILENO, buf, sizeof(buf));
        if (n == 0) return false;
        if (n > 0) {
            in_buf.append(buf, static_cast<size_t>(n));
            size_t pos;
            while ((pos = in_buf.find('\n')) != std::string::npos) {
                std::string line = in_buf.substr(0, pos);
                in_buf.erase(0, pos + 1);
                while (!line.empty() && (line.back() == '\r' || line.back() == ' ')) line.pop_back();
                if (line == "QUIT") return false;
                mx.handle_command(line);
            }
        }
    }
#endif
    return true;
}

int main(int argc, char** argv) {
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "-h" || a == "--help") {
            std::printf(
                "Usage: tommyfi_mixer\n"
                "Real-time 2-deck 6-stem DJ mixer + 4 live beat slots.\n"
                "Streams raw s16le 44.1 kHz stereo PCM to stdout for paplay/piping.\n"
            );
            return 0;
        }
    }

#ifndef _WIN32
    int flags = fcntl(STDIN_FILENO, F_GETFL, 0);
    if (flags >= 0) fcntl(STDIN_FILENO, F_SETFL, flags | O_NONBLOCK);
#endif

    Mixer mx;
    mx.emit_status();

    std::string in_buf;
    std::vector<int16_t> pcm(BLOCK_FRAMES * 2);
    int tick = 0;

    auto next_tick = std::chrono::steady_clock::now();
    const auto block_dur = std::chrono::microseconds(
        static_cast<int64_t>(std::llround(1e6 * BLOCK_FRAMES / SAMPLE_RATE)));

    while (true) {
        if (!poll_stdin(mx, in_buf)) break;
        mx.render_block(BLOCK_FRAMES, pcm.data());

        size_t written = std::fwrite(pcm.data(), sizeof(int16_t), BLOCK_FRAMES * 2, stdout);
        if (written < static_cast<size_t>(BLOCK_FRAMES * 2)) break;
        std::fflush(stdout);

        if (mx.dirty || (++tick % 2) == 0) {
            mx.emit_status();
        }

        next_tick += block_dur;
        auto now = std::chrono::steady_clock::now();
        if (next_tick > now + std::chrono::milliseconds(1)) {
            std::this_thread::sleep_until(next_tick);
        } else if (now - next_tick > std::chrono::milliseconds(120)) {
            next_tick = now;
        }
    }

    if (mx.recording) mx.rec.close();
    return 0;
}
