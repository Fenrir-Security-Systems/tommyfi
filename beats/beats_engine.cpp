/*
 * tommyfi_beats — Real-Time Procedural Beat Maker & Groovebox Engine
 *
 * Features:
 *   - 50 handcrafted analog/FM/physical-modeled sounds across 7 banks:
 *       Kicks (8), Snares/Claps (8), Hats/Cymbals (8), Toms/Perc (8),
 *       World/Exotic (6), Bass/Acid (6), Keys/Pads/FX (6)
 *   - Optional custom WAV sample loading per track
 *   - 4 pattern banks (A/B/C/D) x 8 tracks x 16 steps
 *   - Sample-accurate step scheduling with Swing, Velocity (0..4),
 *     Per-step Pitch (-24..+24 st), Ratchets/Rolls (1..4x), Choke Groups
 *   - Euclidean Rhythm Generator & Smart Pattern Mutation
 *   - Per-track Pan, Volume, Pitch, Decay, Drive, SVF Tone, Reverb/Delay Send
 *   - Beat-synced Stereo Ping-Pong Delay + Lush Stereo Schroeder Reverb
 *   - Live Master DJ Filter Sweep (LPF <-> neutral <-> HPF) + Tape Limiter
 *   - Live WAV recording & instant 6-stem export compatible with
 *     spatial/tommyfi_spatial (direct 3D CUDA Spatial Stage handoff!)
 *   - Streams s16le 44.1 kHz stereo PCM to stdout (for paplay or piping)
 *   - Stdin text command protocol + stderr JSON telemetry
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
#include <sys/stat.h>
#include <unistd.h>
#endif

static constexpr int SAMPLE_RATE = 44100;
static constexpr float SR_F = 44100.0f;
static constexpr float INV_SR = 1.0f / SR_F;
static constexpr float PI_F = 3.14159265358979323846f;
static constexpr float TWO_PI_F = 6.28318530717958647692f;
static constexpr int BLOCK_FRAMES = 512;
static constexpr int NUM_TRACKS = 8;
static constexpr int NUM_STEPS = 16;
static constexpr int NUM_PATS = 4;
static constexpr int MAX_VOICES = 64;
static constexpr int NUM_STEM_BUSES = 6; // vocals, drums, bass, guitar, piano, other

static const char* STEM_NAMES[NUM_STEM_BUSES] = {
    "vocals", "drums", "bass", "guitar", "piano", "other"
};

// ---------------------------------------------------------------------------
// Fast deterministic RNG & DSP helpers
// ---------------------------------------------------------------------------

struct Rng {
    uint32_t s = 0x12345678u;
    inline float next_bipolar() {
        s ^= s << 13;
        s ^= s >> 17;
        s ^= s << 5;
        return (static_cast<int32_t>(s) * (1.0f / 2147483648.0f));
    }
    inline float next_uni() {
        return 0.5f * (next_bipolar() + 1.0f);
    }
};

static inline float clampf(float x, float lo, float hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static inline float midi_to_hz(float midi) {
    return 440.0f * std::pow(2.0f, (midi - 69.0f) * (1.0f / 12.0f));
}

static inline float soft_sat(float x, float drive) {
    if (drive <= 0.001f) return x;
    float k = 1.0f + drive * 8.0f;
    return std::tanh(x * k) / std::tanh(k);
}

static inline float poly_blep(float t, float dt) {
    if (t < dt) {
        t /= dt;
        return t + t - t * t - 1.0f;
    } else if (t > 1.0f - dt) {
        t = (t - 1.0f) / dt;
        return t * t + t + t + 1.0f;
    }
    return 0.0f;
}

static inline float blep_saw(float phase, float dt) {
    float v = 2.0f * phase - 1.0f;
    v -= poly_blep(phase, dt);
    return v;
}

static inline float blep_square(float phase, float dt, float pw = 0.5f) {
    float v = (phase < pw) ? 1.0f : -1.0f;
    v += poly_blep(phase, dt);
    float p2 = phase - pw;
    if (p2 < 0.0f) p2 += 1.0f;
    v -= poly_blep(p2, dt);
    return v;
}

// Chamberlin / stabilized SVF
struct SVF {
    float low = 0.0f;
    float band = 0.0f;
    inline void reset() { low = 0.0f; band = 0.0f; }
    inline void process(float x, float cutoff_hz, float q, float& out_lp, float& out_bp, float& out_hp) {
        float fc = clampf(cutoff_hz, 20.0f, 18000.0f);
        float f = 2.0f * std::sin(PI_F * fc * INV_SR);
        f = clampf(f, 0.001f, 0.85f);
        float damp = clampf(1.0f / std::max(0.5f, q), 0.08f, 2.0f);
        float hp = x - low - damp * band;
        band += f * hp;
        low += f * band;
        // Soft guard against blowup
        band = clampf(band, -8.0f, 8.0f);
        low = clampf(low, -8.0f, 8.0f);
        out_lp = low;
        out_bp = band;
        out_hp = hp;
    }
};

// Simple 4-pole ladder filter for juicy TB-303 acid squelch
struct LadderLPF {
    float s0 = 0.0f, s1 = 0.0f, s2 = 0.0f, s3 = 0.0f;
    inline void reset() { s0 = s1 = s2 = s3 = 0.0f; }
    inline float process(float x, float cutoff_hz, float res) {
        float fc = clampf(cutoff_hz, 35.0f, 16000.0f);
        float f = 2.0f * std::sin(PI_F * fc * INV_SR);
        f = clampf(f, 0.002f, 0.72f);
        float k = clampf(res, 0.0f, 3.85f);
        float inp = std::tanh(x - k * s3);
        s0 += f * (inp - s0);
        s1 += f * (s0 - s1);
        s2 += f * (s1 - s2);
        s3 += f * (s2 - s3);
        return s3;
    }
};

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
// 50 Modeled Sound Catalog
// ---------------------------------------------------------------------------

enum SoundId {
    // Bank 0: Kicks (8)
    SND_808_SUB = 0,
    SND_909_PUNCH,
    SND_TRAP_BOOM,
    SND_ACOUSTIC_KICK,
    SND_GABBER_DIST,
    SND_LOFI_THUMP,
    SND_DNB_TIGHT,
    SND_PSY_LASER,
    // Bank 1: Snares & Claps (8)
    SND_808_SNARE,
    SND_909_SNARE,
    SND_ACOUSTIC_SNARE,
    SND_TRAP_CRACK,
    SND_RIMSHOT,
    SND_CLAP_808,
    SND_CLAP_FAT,
    SND_LOFI_SNARE,
    // Bank 2: Hats & Cymbals (8)
    SND_HH_CLOSED_808,
    SND_HH_CLOSED_909,
    SND_HH_OPEN_808,
    SND_HH_OPEN_909,
    SND_HH_TRAP_TICK,
    SND_SHAKER,
    SND_RIDE,
    SND_CRASH,
    // Bank 3: Toms & Perc (8)
    SND_TOM_LOW,
    SND_TOM_MID,
    SND_TOM_HIGH,
    SND_CONGA_LOW,
    SND_CONGA_HIGH,
    SND_BONGO,
    SND_TABLA_BAYA,
    SND_COWBELL_808,
    // Bank 4: World & Exotic (6)
    SND_TABLA_DAYA,
    SND_CLAVE,
    SND_WOODBLOCK,
    SND_TAMBOURINE,
    SND_ZAP_PERC,
    SND_VINYL_POP,
    // Bank 5: Bass & Acid (6)
    SND_ACID_303,
    SND_SUB_808_BASS,
    SND_REESE_BASS,
    SND_FM_BASS,
    SND_PLUCK_BASS,
    SND_PSY_ROLL,
    // Bank 6: Keys, Pads & FX (6)
    SND_RHODES_EP,
    SND_STAB_CHORD,
    SND_BELL_FM,
    SND_PAD_WARM,
    SND_RISER_NOISE,
    SND_IMPACT_BOOM,
    NUM_SOUNDS = 50
};

struct SoundInfo {
    const char* id;
    const char* label;
    const char* bank;
    int stem_bus;    // 0=vocals/lead, 1=drums, 2=bass, 3=guitar/stab, 4=piano/keys, 5=other/fx
    int choke_group; // 0=none, 1=hihat choke
    int default_midi;
};

static const SoundInfo SOUND_CATALOG[NUM_SOUNDS] = {
    // Kicks (stem=drums)
    {"808_sub",       "808 Sub",       "Kicks",  1, 0, 36},
    {"909_punch",     "909 Punch",     "Kicks",  1, 0, 36},
    {"trap_boom",     "Trap Boom",     "Kicks",  1, 0, 36},
    {"acoustic_kick", "Acoustic Kick", "Kicks",  1, 0, 36},
    {"gabber_dist",   "Gabber Dist",   "Kicks",  1, 0, 36},
    {"lofi_thump",    "LoFi Thump",    "Kicks",  1, 0, 36},
    {"dnb_tight",     "DnB Tight",     "Kicks",  1, 0, 36},
    {"psy_laser",     "Psy Laser",     "Kicks",  1, 0, 36},
    // Snares & Claps (stem=drums)
    {"808_snare",     "808 Snare",     "Snares", 1, 0, 38},
    {"909_snare",     "909 Snare",     "Snares", 1, 0, 38},
    {"acoustic_snare","Acoust Snare",  "Snares", 1, 0, 38},
    {"trap_crack",    "Trap Crack",    "Snares", 1, 0, 38},
    {"rimshot",       "Rimshot",       "Snares", 1, 0, 37},
    {"clap_808",      "Clap 808",      "Snares", 1, 0, 39},
    {"clap_fat",      "Clap Fat",      "Snares", 1, 0, 39},
    {"lofi_snare",    "LoFi Snare",    "Snares", 1, 0, 38},
    // Hats & Cymbals (stem=drums)
    {"hh_closed_808", "HH Closed 808", "Hats",   1, 1, 42},
    {"hh_closed_909", "HH Closed 909", "Hats",   1, 1, 42},
    {"hh_open_808",   "HH Open 808",   "Hats",   1, 1, 46},
    {"hh_open_909",   "HH Open 909",   "Hats",   1, 1, 46},
    {"hh_trap_tick",  "HH Trap Tick",  "Hats",   1, 1, 42},
    {"shaker",        "Shaker",        "Hats",   1, 0, 70},
    {"ride",          "Ride Cymbal",   "Hats",   1, 0, 51},
    {"crash",         "Crash Cymbal",  "Hats",   5, 0, 49},
    // Toms & Perc
    {"tom_low",       "Tom Low",       "Perc",   1, 0, 41},
    {"tom_mid",       "Tom Mid",       "Perc",   1, 0, 45},
    {"tom_high",      "Tom High",      "Perc",   1, 0, 48},
    {"conga_low",     "Conga Low",     "Perc",   5, 0, 64},
    {"conga_high",    "Conga High",    "Perc",   5, 0, 63},
    {"bongo",         "Bongo",         "Perc",   5, 0, 60},
    {"tabla_baya",    "Tabla Baya",    "Perc",   2, 0, 40},
    {"cowbell_808",   "Cowbell 808",   "Perc",   5, 0, 56},
    // World & Exotic
    {"tabla_daya",    "Tabla Daya",    "World",  5, 0, 62},
    {"clave",         "Clave",         "World",  5, 0, 75},
    {"woodblock",     "Woodblock",     "World",  5, 0, 76},
    {"tambourine",    "Tambourine",    "World",  5, 0, 54},
    {"zap_perc",      "Zap Perc",      "World",  0, 0, 67},
    {"vinyl_pop",     "Vinyl Pop",     "World",  5, 0, 72},
    // Bass & Acid (stem=bass)
    {"acid_303",      "Acid 303",      "Bass",   2, 0, 33},
    {"sub_808_bass",  "Sub 808 Bass",  "Bass",   2, 0, 36},
    {"reese_bass",    "Reese Bass",    "Bass",   2, 0, 33},
    {"fm_bass",       "FM Bass",       "Bass",   2, 0, 36},
    {"pluck_bass",    "Pluck Bass",    "Bass",   2, 0, 38},
    {"psy_roll",      "Psy Roll Bass", "Bass",   2, 0, 38},
    // Keys, Pads & FX
    {"rhodes_ep",     "Rhodes EP",     "Synth",  4, 0, 60},
    {"stab_chord",    "Rave Stab",     "Synth",  3, 0, 57},
    {"bell_fm",       "FM Bell",       "Synth",  0, 0, 69},
    {"pad_warm",      "Warm Pad",      "Synth",  4, 0, 57},
    {"riser_noise",   "Riser Noise",   "FX",     5, 0, 60},
    {"impact_boom",   "Impact Boom",   "FX",     5, 0, 36},
};

static int find_sound_index(const std::string& name) {
    for (int i = 0; i < NUM_SOUNDS; ++i) {
        if (name == SOUND_CATALOG[i].id) return i;
    }
    // Check numeric index
    char* end = nullptr;
    long idx = std::strtol(name.c_str(), &end, 10);
    if (end && *end == '\0' && idx >= 0 && idx < NUM_SOUNDS) return static_cast<int>(idx);
    return -1;
}

// ---------------------------------------------------------------------------
// Minimal WAV reader & writer
// ---------------------------------------------------------------------------

struct WavSample {
    std::vector<float> l;
    std::vector<float> r;
    std::string path;
};

static bool read_wav_stereo(const std::string& path, WavSample& out) {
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
            if (!f.read(reinterpret_cast<char*>(fmt.data()), sz)) return false;
            if (sz < 16) return false;
            std::memcpy(&audio_fmt, fmt.data() + 0, 2);
            std::memcpy(&num_ch, fmt.data() + 2, 2);
            std::memcpy(&sr, fmt.data() + 4, 4);
            std::memcpy(&bits, fmt.data() + 14, 2);
        } else if (std::memcmp(id, "data", 4) == 0) {
            raw.resize(sz);
            if (!f.read(reinterpret_cast<char*>(raw.data()), sz)) return false;
        } else {
            f.seekg(sz, std::ios::cur);
        }
        if (sz & 1) f.seekg(1, std::ios::cur);
    }
    if (raw.empty() || num_ch == 0 || (audio_fmt != 1 && audio_fmt != 3)) return false;

    size_t bps = bits / 8;
    size_t frames = raw.size() / (bps * num_ch);
    if (frames == 0) return false;

    std::vector<float> tmp_l(frames), tmp_r(frames);
    auto read_s = [&](size_t idx) -> float {
        const uint8_t* p = raw.data() + idx * bps;
        if (audio_fmt == 3 && bits == 32) {
            float v;
            std::memcpy(&v, p, 4);
            return v;
        } else if (audio_fmt == 1 && bits == 16) {
            int16_t v;
            std::memcpy(&v, p, 2);
            return v * (1.0f / 32768.0f);
        } else if (audio_fmt == 1 && bits == 24) {
            int32_t v = (p[0] | (p[1] << 8) | (p[2] << 16));
            if (v & 0x800000) v |= 0xFF000000;
            return v * (1.0f / 8388608.0f);
        } else if (audio_fmt == 1 && bits == 32) {
            int32_t v;
            std::memcpy(&v, p, 4);
            return v * (1.0f / 2147483648.0f);
        }
        return 0.0f;
    };
    for (size_t i = 0; i < frames; ++i) {
        tmp_l[i] = read_s(i * num_ch);
        tmp_r[i] = (num_ch > 1) ? read_s(i * num_ch + 1) : tmp_l[i];
    }

    // Linear resample to 44.1 kHz if needed
    if (sr != static_cast<uint32_t>(SAMPLE_RATE) && sr > 0) {
        double ratio = static_cast<double>(sr) / SAMPLE_RATE;
        size_t new_frames = std::max<size_t>(1, static_cast<size_t>(frames / ratio));
        out.l.resize(new_frames);
        out.r.resize(new_frames);
        for (size_t i = 0; i < new_frames; ++i) {
            double pos = i * ratio;
            size_t i0 = static_cast<size_t>(pos);
            size_t i1 = std::min(frames - 1, i0 + 1);
            float frac = static_cast<float>(pos - i0);
            out.l[i] = tmp_l[i0] * (1.0f - frac) + tmp_l[i1] * frac;
            out.r[i] = tmp_r[i0] * (1.0f - frac) + tmp_r[i1] * frac;
        }
    } else {
        out.l = std::move(tmp_l);
        out.r = std::move(tmp_r);
    }
    out.path = path;
    return true;
}

static bool write_wav_header(FILE* f, uint32_t data_bytes) {
    uint32_t riff_sz = 36 + data_bytes;
    uint32_t fmt_sz = 16;
    uint16_t audio_fmt = 1;
    uint16_t num_ch = 2;
    uint32_t sr = SAMPLE_RATE;
    uint32_t byte_rate = SAMPLE_RATE * 2 * 2;
    uint16_t block_align = 4;
    uint16_t bits = 16;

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
    return true;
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
    void write_pcm(const int16_t* interleaved, size_t frames) {
        if (!f) return;
        size_t bytes = frames * 2 * sizeof(int16_t);
        std::fwrite(interleaved, 1, bytes, f);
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
// Data Structures: Step, Track, Pattern, Voice, FX
// ---------------------------------------------------------------------------

struct Step {
    uint8_t vel = 0;      // 0=off, 1=ghost, 2=med, 3=loud, 4=accent
    int8_t pitch = 0;     // -24..+24 semitones
    uint8_t ratchet = 1;  // 1..4 triggers within step
};

struct Track {
    int sound_id = 0;
    float vol = 0.85f;
    float pan = 0.0f;      // -1..+1
    float pitch = 0.0f;    // -12..+12 st
    float decay = 1.0f;    // 0.25..2.5x
    float drive = 0.0f;    // 0..1
    float tone = 0.5f;     // 0..1 (0..0.46 LPF, 0.46..0.54 flat, 0.54..1 HPF)
    float rev_send = 0.12f;
    float dly_send = 0.0f;
    bool muted = false;
    bool use_wav = false;
    WavSample wav;
    SVF tone_l, tone_r;
    float meter = 0.0f;
};

struct Pattern {
    Step steps[NUM_TRACKS][NUM_STEPS];
};

struct Voice {
    bool active = false;
    int track = 0;
    int sound_id = 0;
    int stem_bus = 1;
    int choke_group = 0;
    bool use_wav = false;
    uint64_t age = 0;

    float t = 0.0f;          // elapsed seconds
    float dur = 0.5f;        // max voice duration
    float base_hz = 110.0f;
    float vel_gain = 1.0f;
    float decay_scale = 1.0f;
    float drive = 0.0f;
    float pan_l = 0.707f, pan_r = 0.707f;
    float rev_send = 0.0f, dly_send = 0.0f;

    // Oscillator & filter states
    float p0 = 0.0f, p1 = 0.0f, p2 = 0.0f, p3 = 0.0f, p4 = 0.0f, p5 = 0.0f;
    float wav_pos = 0.0f;
    float wav_rate = 1.0f;
    SVF svf_l, svf_r;
    LadderLPF ladder;
    Rng rng;
};

// Stereo ping-pong delay (beat-synced)
struct PingPongDelay {
    static constexpr size_t MAX_BUF = SAMPLE_RATE * 2;
    std::vector<float> buf_l, buf_r;
    size_t idx = 0;
    float lp_l = 0.0f, lp_r = 0.0f;
    PingPongDelay() : buf_l(MAX_BUF, 0.0f), buf_r(MAX_BUF, 0.0f) {}
    void reset() {
        std::fill(buf_l.begin(), buf_l.end(), 0.0f);
        std::fill(buf_r.begin(), buf_r.end(), 0.0f);
        lp_l = lp_r = 0.0f;
        idx = 0;
    }
    inline void process(float in_l, float in_r, float delay_samples, float feedback, float& out_l, float& out_r) {
        size_t d = static_cast<size_t>(clampf(delay_samples, 64.0f, static_cast<float>(MAX_BUF - 2)));
        size_t ridx = (idx + MAX_BUF - d) % MAX_BUF;
        float dl = buf_l[ridx];
        float dr = buf_r[ridx];
        // Warm analog tape damping
        lp_l += 0.35f * (dl - lp_l);
        lp_r += 0.35f * (dr - lp_r);
        buf_l[idx] = clampf(in_l + lp_r * feedback, -4.0f, 4.0f);
        buf_r[idx] = clampf(in_r + lp_l * feedback, -4.0f, 4.0f);
        idx = (idx + 1) % MAX_BUF;
        out_l = lp_l;
        out_r = lp_r;
    }
};

// Lush stereo Schroeder reverb (matching spatializer vibe)
struct CombFilter {
    std::vector<float> buf;
    size_t idx = 0;
    float filterstore = 0.0f;
    void init(size_t n) { buf.assign(n, 0.0f); idx = 0; filterstore = 0.0f; }
    void reset() { std::fill(buf.begin(), buf.end(), 0.0f); idx = 0; filterstore = 0.0f; }
    inline float process(float x, float fb, float damp) {
        float y = buf[idx];
        filterstore = y * (1.0f - damp) + filterstore * damp;
        buf[idx] = x + filterstore * fb;
        idx = (idx + 1) % buf.size();
        return y;
    }
};

struct AllpassFilter {
    std::vector<float> buf;
    size_t idx = 0;
    void init(size_t n) { buf.assign(n, 0.0f); idx = 0; }
    void reset() { std::fill(buf.begin(), buf.end(), 0.0f); idx = 0; }
    inline float process(float x, float g = 0.5f) {
        float b = buf[idx];
        float y = -x + b;
        buf[idx] = x + b * g;
        idx = (idx + 1) % buf.size();
        return y;
    }
};

struct StereoReverb {
    CombFilter cl[4], cr[4];
    AllpassFilter al[2], ar[2];
    StereoReverb() {
        const size_t c_len[4] = {1557, 1617, 1491, 1422};
        const size_t a_len[2] = {225, 556};
        for (int i = 0; i < 4; ++i) {
            cl[i].init(c_len[i]);
            cr[i].init(c_len[i] + 23);
        }
        for (int i = 0; i < 2; ++i) {
            al[i].init(a_len[i]);
            ar[i].init(a_len[i] + 23);
        }
    }
    void reset() {
        for (int i = 0; i < 4; ++i) { cl[i].reset(); cr[i].reset(); }
        for (int i = 0; i < 2; ++i) { al[i].reset(); ar[i].reset(); }
    }
    inline void process(float in_l, float in_r, float room, float& out_l, float& out_r) {
        float x = (in_l + in_r) * 0.16f;
        float fb = 0.72f + clampf(room, 0.0f, 1.0f) * 0.18f;
        float damp = 0.34f;
        float sl = 0.0f, sr = 0.0f;
        for (int i = 0; i < 4; ++i) {
            sl += cl[i].process(x, fb, damp);
            sr += cr[i].process(x, fb, damp);
        }
        sl = al[1].process(al[0].process(sl));
        sr = ar[1].process(ar[0].process(sr));
        out_l = sl * 0.55f;
        out_r = sr * 0.55f;
    }
};

// ---------------------------------------------------------------------------
// Voice Synthesis (50 distinct physically/analog-modeled sounds)
// ---------------------------------------------------------------------------

static inline void render_voice_sample(Voice& v, const Track& tr, float& out_l, float& out_r) {
    float t = v.t;
    float dt = INV_SR;
    float dec = std::max(0.20f, v.decay_scale);
    float hz = v.base_hz;
    float l = 0.0f, r = 0.0f;

    if (v.use_wav && !tr.wav.l.empty()) {
        size_t i0 = static_cast<size_t>(v.wav_pos);
        if (i0 + 1 >= tr.wav.l.size()) {
            v.active = false;
            out_l = out_r = 0.0f;
            return;
        }
        float frac = v.wav_pos - static_cast<float>(i0);
        l = tr.wav.l[i0] * (1.0f - frac) + tr.wav.l[i0 + 1] * frac;
        r = tr.wav.r[i0] * (1.0f - frac) + tr.wav.r[i0 + 1] * frac;
        float env = std::exp(-t / std::max(0.05f, v.dur * 0.5f));
        l *= env * v.vel_gain;
        r *= env * v.vel_gain;
        v.wav_pos += v.wav_rate;
        v.t += dt;
        if (v.t >= v.dur) v.active = false;
        out_l = l; out_r = r;
        return;
    }

    auto phase_inc = [&](float& p, float freq) -> float {
        float inc = clampf(freq * dt, 0.0f, 0.48f);
        p += inc;
        if (p >= 1.0f) p -= std::floor(p);
        return inc;
    };

    auto metallic_bank = [&](float base_mult = 1.0f) -> float {
        static const float ratios[6] = {205.3f, 304.4f, 369.6f, 522.7f, 540.0f, 800.0f};
        float sum = 0.0f;
        float* ps[6] = {&v.p0, &v.p1, &v.p2, &v.p3, &v.p4, &v.p5};
        for (int i = 0; i < 6; ++i) {
            phase_inc(*ps[i], ratios[i] * base_mult);
            sum += (*ps[i] < 0.5f) ? 1.0f : -1.0f;
        }
        return sum * (1.0f / 6.0f);
    };

    float mono = 0.0f;
    bool is_stereo = false;

    switch (v.sound_id) {
        // ---- KICKS (0..7) ----
        case SND_808_SUB: {
            float f = hz * 0.72f + (hz * 2.4f) * std::exp(-t * 28.0f);
            phase_inc(v.p0, f);
            float env = std::exp(-t / (0.62f * dec));
            float click = std::exp(-t * 260.0f) * 0.25f;
            mono = std::tanh((std::sin(TWO_PI_F * v.p0) * 1.45f + click) * env);
            break;
        }
        case SND_909_PUNCH: {
            float f = hz * 0.85f + (hz * 3.8f) * std::exp(-t * 48.0f);
            phase_inc(v.p0, f);
            float env = std::exp(-t / (0.28f * dec));
            float click = v.rng.next_bipolar() * std::exp(-t * 420.0f) * 0.45f;
            float lp, bp, hp;
            v.svf_l.process(click, 3200.0f, 1.0f, lp, bp, hp);
            mono = std::tanh((std::sin(TWO_PI_F * v.p0) * 1.8f + bp) * env * 0.95f);
            break;
        }
        case SND_TRAP_BOOM: {
            float f = hz * 0.68f + (hz * 4.0f) * std::exp(-t * 36.0f);
            phase_inc(v.p0, f);
            float env = std::exp(-t / (0.78f * dec));
            float snap = std::sin(TWO_PI_F * t * 1800.0f) * std::exp(-t * 240.0f) * 0.35f;
            mono = std::tanh((std::sin(TWO_PI_F * v.p0) * 2.2f + snap) * env) * 0.92f;
            break;
        }
        case SND_ACOUSTIC_KICK: {
            float f = hz * 0.92f + (hz * 2.1f) * std::exp(-t * 38.0f);
            phase_inc(v.p0, f);
            float beater = v.rng.next_bipolar() * std::exp(-t * 190.0f);
            float lp, bp, hp;
            v.svf_l.process(beater, 2400.0f, 1.6f, lp, bp, hp);
            float env = std::exp(-t / (0.22f * dec));
            mono = (std::sin(TWO_PI_F * v.p0) * 1.15f + bp * 0.55f) * env;
            break;
        }
        case SND_GABBER_DIST: {
            float f = hz * 0.9f + (hz * 6.5f) * std::exp(-t * 32.0f);
            phase_inc(v.p0, f);
            float env = std::exp(-t / (0.34f * dec));
            float raw = std::sin(TWO_PI_F * v.p0) * 6.5f * env;
            float clipped = clampf(std::tanh(raw) * 1.15f, -0.95f, 0.95f);
            float lp, bp, hp;
            v.svf_l.process(clipped, 4200.0f, 1.5f, lp, bp, hp);
            mono = lp * 0.72f;
            break;
        }
        case SND_LOFI_THUMP: {
            float f = hz * 0.95f + (hz * 1.8f) * std::exp(-t * 42.0f);
            phase_inc(v.p0, f);
            float env = std::exp(-t / (0.20f * dec));
            float raw = (std::sin(TWO_PI_F * v.p0) + 0.15f * v.rng.next_bipolar() * std::exp(-t * 90.0f)) * env;
            float lp, bp, hp;
            v.svf_l.process(raw, 650.0f, 0.8f, lp, bp, hp);
            mono = std::tanh(lp * 1.8f) * 0.92f;
            break;
        }
        case SND_DNB_TIGHT: {
            float f = hz * 1.05f + (hz * 3.4f) * std::exp(-t * 72.0f);
            phase_inc(v.p0, f);
            float env = std::exp(-t / (0.14f * dec));
            float click = v.rng.next_bipolar() * std::exp(-t * 500.0f) * 0.35f;
            mono = std::tanh((std::sin(TWO_PI_F * v.p0) * 1.9f + click) * env);
            break;
        }
        case SND_PSY_LASER: {
            float f = hz * 0.78f + (hz * 11.0f) * std::exp(-t * 82.0f);
            phase_inc(v.p0, f);
            float env = std::exp(-t / (0.17f * dec));
            mono = std::tanh(std::sin(TWO_PI_F * v.p0) * 2.1f) * env * 0.95f;
            break;
        }

        // ---- SNARES & CLAPS (8..15) ----
        case SND_808_SNARE: {
            float f1 = hz * 2.3f;
            float f2 = hz * 1.15f;
            phase_inc(v.p0, f1 * (1.0f + 0.35f * std::exp(-t * 60.0f)));
            phase_inc(v.p1, f2 * (1.0f + 0.25f * std::exp(-t * 60.0f)));
            float body = (std::sin(TWO_PI_F * v.p0) * 0.45f + std::sin(TWO_PI_F * v.p1) * 0.45f) * std::exp(-t / (0.11f * dec));
            float n = v.rng.next_bipolar();
            float lp, bp, hp;
            v.svf_l.process(n, 2800.0f, 0.9f, lp, bp, hp);
            mono = body + hp * std::exp(-t / (0.16f * dec)) * 0.75f;
            break;
        }
        case SND_909_SNARE: {
            phase_inc(v.p0, hz * 1.4f * (1.0f + 0.9f * std::exp(-t * 85.0f)));
            float body = std::sin(TWO_PI_F * v.p0) * std::exp(-t / (0.10f * dec)) * 0.8f;
            float n = v.rng.next_bipolar();
            float lp, bp, hp;
            v.svf_l.process(n, 3600.0f, 1.1f, lp, bp, hp);
            mono = std::tanh(body + (bp * 0.55f + hp * 0.55f) * std::exp(-t / (0.20f * dec))) * 0.9f;
            break;
        }
        case SND_ACOUSTIC_SNARE: {
            phase_inc(v.p0, hz * 1.25f);
            phase_inc(v.p1, hz * 2.02f);
            float shell = (std::sin(TWO_PI_F * v.p0) * 0.5f + std::sin(TWO_PI_F * v.p1) * 0.28f) * std::exp(-t / (0.13f * dec));
            float n = v.rng.next_bipolar();
            float lp, bp, hp;
            v.svf_l.process(n, 4200.0f, 0.8f, lp, bp, hp);
            float wires = (hp * 0.65f + bp * 0.35f) * std::exp(-t / (0.22f * dec));
            mono = shell + wires * 0.72f;
            break;
        }
        case SND_TRAP_CRACK: {
            phase_inc(v.p0, hz * 1.85f * (1.0f + 1.2f * std::exp(-t * 110.0f)));
            float body = std::sin(TWO_PI_F * v.p0) * std::exp(-t / (0.065f * dec)) * 0.75f;
            float n = v.rng.next_bipolar();
            float lp, bp, hp;
            v.svf_l.process(n, 4800.0f, 1.2f, lp, bp, hp);
            mono = std::tanh((body + (hp * 0.6f + bp * 0.5f) * std::exp(-t / (0.13f * dec))) * 1.5f) * 0.82f;
            break;
        }
        case SND_RIMSHOT: {
            phase_inc(v.p0, hz * 2.25f);
            phase_inc(v.p1, hz * 6.40f);
            float e1 = std::exp(-t / (0.032f * dec));
            float e2 = std::exp(-t / (0.015f * dec));
            float raw = (std::sin(TWO_PI_F * v.p0) * e1 + std::sin(TWO_PI_F * v.p1) * 0.7f * e2);
            float lp, bp, hp;
            v.svf_l.process(raw + v.rng.next_bipolar() * 0.25f * e2, 2200.0f, 2.2f, lp, bp, hp);
            mono = std::tanh(bp * 2.4f) * 0.85f;
            break;
        }
        case SND_CLAP_808: {
            // Classic 3-burst micro-staggered slap + reverb tail
            float env = 0.0f;
            if (t < 0.010f) env += std::exp(-t * 280.0f);
            if (t >= 0.011f && t < 0.022f) env += std::exp(-(t - 0.011f) * 260.0f);
            if (t >= 0.022f && t < 0.033f) env += std::exp(-(t - 0.022f) * 240.0f);
            if (t >= 0.032f) env += 0.95f * std::exp(-(t - 0.032f) / (0.16f * dec));
            float n = v.rng.next_bipolar();
            float lp, bp, hp;
            v.svf_l.process(n, 1450.0f, 1.35f, lp, bp, hp);
            mono = std::tanh(bp * env * 2.2f) * 0.85f;
            break;
        }
        case SND_CLAP_FAT: {
            is_stereo = true;
            auto clap_env = [&](float off) -> float {
                float u = t - off;
                if (u < 0.0f) return 0.0f;
                float e = 0.0f;
                if (u < 0.012f) e += std::exp(-u * 240.0f);
                if (u >= 0.011f && u < 0.024f) e += std::exp(-(u - 0.011f) * 220.0f);
                if (u >= 0.023f) e += std::exp(-(u - 0.023f) / (0.20f * dec));
                return e;
            };
            float nl = v.rng.next_bipolar();
            float nr = v.rng.next_bipolar();
            float lp, bp_l, bp_r, hp;
            v.svf_l.process(nl, 1650.0f, 1.2f, lp, bp_l, hp);
            v.svf_r.process(nr, 1950.0f, 1.2f, lp, bp_r, hp);
            l = std::tanh(bp_l * clap_env(0.0f) * 2.0f) * 0.82f;
            r = std::tanh(bp_r * clap_env(0.004f) * 2.0f) * 0.82f;
            break;
        }
        case SND_LOFI_SNARE: {
            phase_inc(v.p0, hz * 1.15f);
            float raw = (std::sin(TWO_PI_F * v.p0) * 0.6f + v.rng.next_bipolar() * 0.8f) * std::exp(-t / (0.14f * dec));
            // Subtle bitcrush
            raw = std::round(raw * 10.0f) * 0.1f;
            float lp, bp, hp;
            v.svf_l.process(raw, 2100.0f, 0.9f, lp, bp, hp);
            mono = lp * 1.15f;
            break;
        }

        // ---- HATS & CYMBALS (16..23) ----
        case SND_HH_CLOSED_808: {
            float m = metallic_bank(1.0f);
            float lp, bp, hp;
            v.svf_l.process(m, 7600.0f, 1.4f, lp, bp, hp);
            mono = hp * std::exp(-t / (0.042f * dec)) * 0.68f;
            break;
        }
        case SND_HH_CLOSED_909: {
            float m = metallic_bank(1.18f) * 0.7f + v.rng.next_bipolar() * 0.35f;
            float lp, bp, hp;
            v.svf_l.process(m, 9200.0f, 1.2f, lp, bp, hp);
            mono = hp * std::exp(-t / (0.055f * dec)) * 0.65f;
            break;
        }
        case SND_HH_OPEN_808: {
            float m = metallic_bank(1.0f);
            float lp, bp, hp;
            v.svf_l.process(m, 7200.0f, 1.3f, lp, bp, hp);
            mono = hp * std::exp(-t / (0.34f * dec)) * 0.62f;
            break;
        }
        case SND_HH_OPEN_909: {
            float m = metallic_bank(1.22f) * 0.65f + v.rng.next_bipolar() * 0.42f;
            float lp, bp, hp;
            v.svf_l.process(m, 8600.0f, 1.1f, lp, bp, hp);
            mono = hp * std::exp(-t / (0.42f * dec)) * 0.58f;
            break;
        }
        case SND_HH_TRAP_TICK: {
            float m = metallic_bank(1.52f) * 0.6f + v.rng.next_bipolar() * 0.4f;
            float lp, bp, hp;
            v.svf_l.process(m, 10800.0f, 1.6f, lp, bp, hp);
            mono = hp * std::exp(-t / (0.025f * dec)) * 0.72f;
            break;
        }
        case SND_SHAKER: {
            float n = v.rng.next_bipolar();
            float att = std::min(1.0f, t / 0.014f);
            float env = att * std::exp(-std::max(0.0f, t - 0.014f) / (0.055f * dec));
            float lp, bp, hp;
            v.svf_l.process(n, 6400.0f, 1.8f, lp, bp, hp);
            mono = bp * env * 0.85f;
            break;
        }
        case SND_RIDE: {
            float m = metallic_bank(1.06f) * 0.7f;
            phase_inc(v.p0, hz * 3.1f);
            float bell = std::sin(TWO_PI_F * v.p0) * 0.35f * std::exp(-t / (0.28f * dec));
            float lp, bp, hp;
            v.svf_l.process(m, 6800.0f, 1.1f, lp, bp, hp);
            mono = (hp * std::exp(-t / (0.72f * dec)) * 0.55f + bell);
            break;
        }
        case SND_CRASH: {
            is_stereo = true;
            float m = metallic_bank(0.95f);
            float nl = m * 0.55f + v.rng.next_bipolar() * 0.5f;
            float nr = m * 0.55f + v.rng.next_bipolar() * 0.5f;
            float lp, bp, hp_l, hp_r;
            v.svf_l.process(nl, 5400.0f, 0.9f, lp, bp, hp_l);
            v.svf_r.process(nr, 6200.0f, 0.9f, lp, bp, hp_r);
            float env = std::exp(-t / (1.35f * dec));
            l = hp_l * env * 0.52f;
            r = hp_r * env * 0.52f;
            break;
        }

        // ---- TOMS & PERC (24..31) ----
        case SND_TOM_LOW:
        case SND_TOM_MID:
        case SND_TOM_HIGH: {
            float mult = (v.sound_id == SND_TOM_LOW) ? 1.0f : (v.sound_id == SND_TOM_MID ? 1.1f : 1.2f);
            float f = hz * mult * (1.0f + 0.75f * std::exp(-t * 28.0f));
            phase_inc(v.p0, f);
            float env = std::exp(-t / (0.28f * dec));
            float click = v.rng.next_bipolar() * std::exp(-t * 280.0f) * 0.18f;
            mono = std::tanh((std::sin(TWO_PI_F * v.p0) * 1.25f + click) * env) * 0.88f;
            break;
        }
        case SND_CONGA_LOW:
        case SND_CONGA_HIGH: {
            float bend = (v.sound_id == SND_CONGA_LOW) ? 0.35f : 0.42f;
            float f = hz * (1.0f + bend * std::exp(-t * 34.0f));
            phase_inc(v.p0, f);
            phase_inc(v.p1, f * 1.56f);
            float slap = v.rng.next_bipolar() * std::exp(-t * 260.0f) * 0.28f;
            float env = std::exp(-t / (0.22f * dec));
            mono = (std::sin(TWO_PI_F * v.p0) * 0.9f + std::sin(TWO_PI_F * v.p1) * 0.22f + slap) * env * 0.88f;
            break;
        }
        case SND_BONGO: {
            float f = hz * (1.0f + 0.55f * std::exp(-t * 58.0f));
            phase_inc(v.p0, f);
            float env = std::exp(-t / (0.11f * dec));
            mono = (std::sin(TWO_PI_F * v.p0) + 0.2f * v.rng.next_bipolar() * std::exp(-t * 340.0f)) * env * 0.9f;
            break;
        }
        case SND_TABLA_BAYA: {
            // Iconic Indian bass tabla with upward-then-downward "gumki" pitch bend!
            float bend = 0.85f * std::sin(std::min(PI_F, t * 14.0f)) * std::exp(-t * 3.8f);
            float f = hz * (1.0f + bend);
            phase_inc(v.p0, f);
            phase_inc(v.p1, f * 1.98f);
            float hit = v.rng.next_bipolar() * std::exp(-t * 220.0f) * 0.25f;
            float env = std::exp(-t / (0.42f * dec));
            mono = std::tanh((std::sin(TWO_PI_F * v.p0) * 1.35f + std::sin(TWO_PI_F * v.p1) * 0.35f + hit) * env) * 0.86f;
            break;
        }
        case SND_COWBELL_808: {
            phase_inc(v.p0, hz * 2.61f); // ~540 Hz at default
            phase_inc(v.p1, hz * 3.86f); // ~800 Hz at default
            float s1 = (v.p0 < 0.5f) ? 1.0f : -1.0f;
            float s2 = (v.p1 < 0.5f) ? 1.0f : -1.0f;
            float lp, bp, hp;
            v.svf_l.process((s1 + s2) * 0.5f, hz * 3.3f, 3.0f, lp, bp, hp);
            float env = 0.6f * std::exp(-t / (0.045f * dec)) + 0.55f * std::exp(-t / (0.28f * dec));
            mono = std::tanh(bp * env * 2.0f) * 0.72f;
            break;
        }

        // ---- WORLD & EXOTIC (32..37) ----
        case SND_TABLA_DAYA: {
            // Ringing harmonic treble tabla (Na / Tun)
            phase_inc(v.p0, hz);
            phase_inc(v.p1, hz * 1.50f);
            phase_inc(v.p2, hz * 2.01f);
            phase_inc(v.p3, hz * 2.99f);
            float env = std::exp(-t / (0.30f * dec));
            float atk = std::exp(-t * 160.0f) * v.rng.next_bipolar() * 0.32f;
            mono = (std::sin(TWO_PI_F * v.p0) * 0.65f +
                    std::sin(TWO_PI_F * v.p1) * 0.25f +
                    std::sin(TWO_PI_F * v.p2) * 0.32f +
                    std::sin(TWO_PI_F * v.p3) * 0.14f + atk) * env * 0.85f;
            break;
        }
        case SND_CLAVE: {
            phase_inc(v.p0, hz * 3.9f);
            phase_inc(v.p1, hz * 5.8f);
            float env = std::exp(-t / (0.032f * dec));
            mono = (std::sin(TWO_PI_F * v.p0) * 0.8f + std::sin(TWO_PI_F * v.p1) * 0.35f) * env * 0.85f;
            break;
        }
        case SND_WOODBLOCK: {
            float f = hz * (1.0f + 0.12f * std::exp(-t * 140.0f));
            phase_inc(v.p0, f);
            phase_inc(v.p1, f * 2.75f);
            float env = std::exp(-t / (0.052f * dec));
            mono = (std::sin(TWO_PI_F * v.p0) * 0.9f + std::sin(TWO_PI_F * v.p1) * 0.25f) * env * 0.82f;
            break;
        }
        case SND_TAMBOURINE: {
            float m = metallic_bank(1.45f) * 0.5f + v.rng.next_bipolar() * 0.55f;
            float lp, bp, hp;
            v.svf_l.process(m, 8200.0f, 1.5f, lp, bp, hp);
            float env = std::exp(-t / (0.14f * dec)) * (0.75f + 0.25f * std::sin(t * 120.0f));
            mono = hp * env * 0.65f;
            break;
        }
        case SND_ZAP_PERC: {
            float f = hz * (0.5f + 5.5f * std::exp(-t * 44.0f));
            phase_inc(v.p0, f);
            float env = std::exp(-t / (0.095f * dec));
            mono = std::tanh(std::sin(TWO_PI_F * v.p0) * 1.9f) * env * 0.72f;
            break;
        }
        case SND_VINYL_POP: {
            float env = std::exp(-t / (0.008f * dec));
            mono = (v.rng.next_bipolar() * 0.9f + std::sin(t * 2800.0f) * 0.35f) * env * 0.75f;
            break;
        }

        // ---- BASS & ACID (38..43) ----
        case SND_ACID_303: {
            float inc = phase_inc(v.p0, hz);
            float saw = blep_saw(v.p0, inc);
            float env_amp = std::exp(-t / (0.28f * dec));
            float env_flt = std::exp(-t / (0.16f * dec));
            float cut = 180.0f + (2600.0f + v.vel_gain * 2200.0f) * env_flt;
            float filtered = v.ladder.process(saw * 1.35f, cut, 3.15f);
            mono = std::tanh(filtered * 1.85f) * env_amp * 0.95f;
            break;
        }
        case SND_SUB_808_BASS: {
            float f = hz * (1.0f + 0.6f * std::exp(-t * 45.0f));
            phase_inc(v.p0, f);
            float env = std::min(1.0f, t / 0.004f) * std::exp(-t / (0.72f * dec));
            mono = std::tanh(std::sin(TWO_PI_F * v.p0) * 1.95f) * env * 0.92f;
            break;
        }
        case SND_REESE_BASS: {
            is_stereo = true;
            float inc1 = phase_inc(v.p0, hz * 0.992f);
            float inc2 = phase_inc(v.p1, hz * 1.008f);
            phase_inc(v.p2, hz * 0.5f);
            float s1 = blep_saw(v.p0, inc1) * 0.55f + std::sin(TWO_PI_F * v.p2) * 0.45f;
            float s2 = blep_saw(v.p1, inc2) * 0.55f + std::sin(TWO_PI_F * v.p2) * 0.45f;
            float env = std::min(1.0f, t / 0.006f) * std::exp(-t / (0.68f * dec));
            float cut = 360.0f + 950.0f * std::exp(-t / (0.35f * dec));
            float lp_l, lp_r, bp, hp;
            v.svf_l.process(s1, cut, 1.8f, lp_l, bp, hp);
            v.svf_r.process(s2, cut * 1.08f, 1.8f, lp_r, bp, hp);
            l = std::tanh(lp_l * 1.8f) * env * 0.85f;
            r = std::tanh(lp_r * 1.8f) * env * 0.85f;
            break;
        }
        case SND_FM_BASS: {
            phase_inc(v.p1, hz * 2.0f);
            float mod_idx = 3.2f * std::exp(-t / (0.09f * dec));
            phase_inc(v.p0, hz);
            float s = std::sin(TWO_PI_F * v.p0 + mod_idx * std::sin(TWO_PI_F * v.p1));
            float env = std::exp(-t / (0.32f * dec));
            mono = std::tanh(s * 1.35f) * env * 0.9f;
            break;
        }
        case SND_PLUCK_BASS: {
            float inc = phase_inc(v.p0, hz);
            float s = blep_saw(v.p0, inc) * 0.6f + blep_square(v.p0, inc, 0.5f) * 0.4f;
            float cut = 180.0f + 2400.0f * std::exp(-t / (0.08f * dec));
            float lp, bp, hp;
            v.svf_l.process(s, cut, 1.4f, lp, bp, hp);
            float env = std::exp(-t / (0.26f * dec));
            mono = lp * env * 1.1f;
            break;
        }
        case SND_PSY_ROLL: {
            float inc = phase_inc(v.p0, hz);
            float s = blep_saw(v.p0, inc);
            float cut = 220.0f + 2600.0f * std::exp(-t / (0.055f * dec));
            float filtered = v.ladder.process(s * 1.3f, cut, 1.9f);
            float env = std::min(1.0f, t / 0.002f) * std::exp(-t / (0.11f * dec));
            mono = std::tanh(filtered * 1.6f) * env * 1.0f;
            break;
        }

        // ---- KEYS, PADS & FX (44..49) ----
        case SND_RHODES_EP: {
            // Warm bell-tine minor 7th / root EP tone
            phase_inc(v.p0, hz);
            phase_inc(v.p1, hz * 4.0f);
            phase_inc(v.p2, hz * 1.1892f); // minor 3rd
            phase_inc(v.p3, hz * 1.4983f); // 5th
            float tine = std::sin(TWO_PI_F * v.p1) * std::exp(-t / (0.14f * dec)) * 0.25f;
            float body = (std::sin(TWO_PI_F * v.p0) * 0.55f +
                          std::sin(TWO_PI_F * v.p2) * 0.28f +
                          std::sin(TWO_PI_F * v.p3) * 0.28f);
            float env = std::min(1.0f, t / 0.006f) * std::exp(-t / (0.65f * dec));
            float trem = 0.88f + 0.12f * std::sin(TWO_PI_F * 4.5f * t);
            mono = (body + tine) * env * trem * 0.78f;
            break;
        }
        case SND_STAB_CHORD: {
            // Classic detuned minor rave/house chord stab!
            is_stereo = true;
            float i0 = phase_inc(v.p0, hz);
            float i1 = phase_inc(v.p1, hz * 1.1892f); // m3
            float i2 = phase_inc(v.p2, hz * 1.4983f); // P5
            float i3 = phase_inc(v.p3, hz * 1.7818f); // m7
            float s = (blep_saw(v.p0, i0) + blep_saw(v.p1, i1) + blep_saw(v.p2, i2) + blep_saw(v.p3, i3)) * 0.26f;
            float cut = 380.0f + 3800.0f * std::exp(-t / (0.14f * dec));
            float lp_l, lp_r, bp, hp;
            v.svf_l.process(s, cut, 1.5f, lp_l, bp, hp);
            v.svf_r.process(s, cut * 1.16f, 1.5f, lp_r, bp, hp);
            float env = std::min(1.0f, t / 0.003f) * std::exp(-t / (0.28f * dec));
            l = lp_l * env * 1.15f;
            r = lp_r * env * 1.15f;
            break;
        }
        case SND_BELL_FM: {
            phase_inc(v.p0, hz);
            phase_inc(v.p1, hz * 3.5f);
            float idx = 2.6f * std::exp(-t / (0.45f * dec));
            float s = std::sin(TWO_PI_F * v.p0 + idx * std::sin(TWO_PI_F * v.p1));
            float env = std::min(1.0f, t / 0.002f) * std::exp(-t / (0.85f * dec));
            mono = s * env * 0.65f;
            break;
        }
        case SND_PAD_WARM: {
            is_stereo = true;
            float i0 = phase_inc(v.p0, hz * 0.996f);
            float i1 = phase_inc(v.p1, hz * 1.004f);
            float i2 = phase_inc(v.p2, hz * 1.4983f);
            float i3 = phase_inc(v.p3, hz * 1.1892f);
            float sl = (blep_saw(v.p0, i0) + blep_saw(v.p2, i2)) * 0.35f;
            float sr = (blep_saw(v.p1, i1) + blep_saw(v.p3, i3)) * 0.35f;
            float lp_l, lp_r, bp, hp;
            v.svf_l.process(sl, 1100.0f, 0.9f, lp_l, bp, hp);
            v.svf_r.process(sr, 1250.0f, 0.9f, lp_r, bp, hp);
            float att = std::min(1.0f, t / 0.12f);
            float env = att * std::exp(-std::max(0.0f, t - 0.12f) / (1.15f * dec));
            l = lp_l * env * 0.75f;
            r = lp_r * env * 0.75f;
            break;
        }
        case SND_RISER_NOISE: {
            is_stereo = true;
            float prog = clampf(t / std::max(0.15f, 1.2f * dec), 0.0f, 1.0f);
            float cut = 280.0f + prog * prog * 9500.0f;
            float lp, bp_l, bp_r, hp;
            v.svf_l.process(v.rng.next_bipolar(), cut, 2.8f, lp, bp_l, hp);
            v.svf_r.process(v.rng.next_bipolar(), cut * 1.12f, 2.8f, lp, bp_r, hp);
            float env = prog * (1.0f - clampf((t - 1.2f * dec) * 8.0f, 0.0f, 1.0f));
            l = bp_l * env * 0.8f;
            r = bp_r * env * 0.8f;
            break;
        }
        case SND_IMPACT_BOOM: {
            is_stereo = true;
            float f = hz * 0.65f + (hz * 2.5f) * std::exp(-t * 18.0f);
            phase_inc(v.p0, f);
            float sub = std::sin(TWO_PI_F * v.p0) * std::exp(-t / (1.4f * dec));
            float nl = v.rng.next_bipolar();
            float nr = v.rng.next_bipolar();
            float lp_l, lp_r, bp, hp;
            v.svf_l.process(nl, 1200.0f * std::exp(-t * 1.2f) + 180.0f, 1.1f, lp_l, bp, hp);
            v.svf_r.process(nr, 1400.0f * std::exp(-t * 1.2f) + 180.0f, 1.1f, lp_r, bp, hp);
            float nenv = std::exp(-t / (1.1f * dec));
            l = std::tanh(sub * 1.4f + lp_l * nenv * 0.8f) * 0.9f;
            r = std::tanh(sub * 1.4f + lp_r * nenv * 0.8f) * 0.9f;
            break;
        }
        default: break;
    }

    if (!is_stereo) { l = mono; r = mono; }
    if (v.drive > 0.005f) {
        l = soft_sat(l, v.drive);
        r = soft_sat(r, v.drive);
    }
    l *= v.vel_gain;
    r *= v.vel_gain;

    v.t += dt;
    if (v.t >= v.dur) v.active = false;
    out_l = l;
    out_r = r;
}

static float sound_base_dur(int snd, float decay_scale) {
    float base = 0.45f;
    switch (snd) {
        case SND_808_SUB: case SND_TRAP_BOOM: base = 1.6f; break;
        case SND_CRASH: case SND_IMPACT_BOOM: base = 2.8f; break;
        case SND_PAD_WARM: case SND_RISER_NOISE: base = 2.4f; break;
        case SND_BELL_FM: case SND_RHODES_EP: case SND_RIDE: base = 1.9f; break;
        case SND_SUB_808_BASS: case SND_REESE_BASS: base = 1.4f; break;
        case SND_HH_CLOSED_808: case SND_HH_CLOSED_909: case SND_HH_TRAP_TICK:
        case SND_CLAVE: case SND_VINYL_POP: base = 0.22f; break;
        default: base = 0.75f; break;
    }
    return clampf(base * decay_scale, 0.08f, 4.5f);
}

// ---------------------------------------------------------------------------
// Euclidean Rhythm Generator (Bjorklund-style evenly spaced hits)
// ---------------------------------------------------------------------------

static void apply_euclidean(Pattern& pat, int tr, int hits, int rot, uint8_t vel = 3) {
    hits = std::max(0, std::min(NUM_STEPS, hits));
    rot = ((rot % NUM_STEPS) + NUM_STEPS) % NUM_STEPS;
    for (int s = 0; s < NUM_STEPS; ++s) {
        pat.steps[tr][s].vel = 0;
        pat.steps[tr][s].ratchet = 1;
    }
    if (hits == 0) return;
    int bucket = 0;
    for (int s = 0; s < NUM_STEPS; ++s) {
        bucket += hits;
        if (bucket >= NUM_STEPS) {
            bucket -= NUM_STEPS;
            int idx = (s + rot) % NUM_STEPS;
            pat.steps[tr][idx].vel = (s == 0) ? std::min<uint8_t>(4, vel + 1) : vel;
        }
    }
}

// ---------------------------------------------------------------------------
// Beat Engine State & Built-in Kits (8 killer starter grooves!)
// ---------------------------------------------------------------------------

struct Engine {
    Track tracks[NUM_TRACKS];
    Pattern pats[NUM_PATS];
    Voice voices[MAX_VOICES];
    uint64_t voice_age_counter = 1;

    int cur_pat = 0;
    int queued_pat = -1;
    std::string kit_name = "trap_808";
    bool playing = false;
    bool rec_step = false;
    float bpm = 140.0f;
    float swing = 0.14f;         // 0..0.75
    float master_vol = 0.85f;
    float master_filter = 0.0f;  // -1 (LPF) .. 0 (flat) .. +1 (HPF)
    float master_drive = 0.08f;  // 0..1
    float rev_mix = 0.24f;
    float dly_mix = 0.22f;
    float dly_fb = 0.42f;
    int dly_div = 3;             // 1=1/4, 2=1/8, 3=dot-8th, 4=1/16
    int solo_track = -1;

    // Sample-accurate sequencer clock
    int cur_step = 0;
    int bar_count = 0;
    double step_sample_pos = 0.0;
    uint64_t total_frames = 0;
    std::vector<double> pending_ratchets[NUM_TRACKS]; // countdown samples
    std::vector<Step> pending_ratchet_steps[NUM_TRACKS];

    // FX
    PingPongDelay delay;
    StereoReverb reverb;
    SVF master_svf_l, master_svf_r;
    Rng mut_rng;

    // Telemetry
    float vu_l = 0.0f, vu_r = 0.0f;
    WavWriter live_rec;
    bool live_recording = false;
    uint64_t live_rec_frames = 0;
    std::string last_msg;
    std::string last_err;
    bool state_dirty = true;
    bool emit_telemetry = true;

    Engine() {
        load_kit("trap_808");
    }

    void reset_patterns() {
        for (int p = 0; p < NUM_PATS; ++p)
            for (int t = 0; t < NUM_TRACKS; ++t)
                for (int s = 0; s < NUM_STEPS; ++s)
                    pats[p].steps[t][s] = Step{};
        for (int t = 0; t < NUM_TRACKS; ++t) {
            pending_ratchets[t].clear();
            pending_ratchet_steps[t].clear();
        }
    }

    void set_track(int t, const char* snd, float vol, float pan, float pitch, float decay, float drive, float tone, float rev, float dly) {
        int id = find_sound_index(snd);
        tracks[t].sound_id = (id >= 0) ? id : 0;
        tracks[t].vol = vol;
        tracks[t].pan = pan;
        tracks[t].pitch = pitch;
        tracks[t].decay = decay;
        tracks[t].drive = drive;
        tracks[t].tone = tone;
        tracks[t].rev_send = rev;
        tracks[t].dly_send = dly;
        tracks[t].muted = false;
        tracks[t].use_wav = false;
        tracks[t].wav.l.clear();
        tracks[t].wav.r.clear();
        tracks[t].wav.path.clear();
    }

    void set_steps(int p, int t, const char* pat_str, int pitch = 0) {
        for (int s = 0; s < NUM_STEPS && pat_str[s]; ++s) {
            char c = pat_str[s];
            uint8_t v = 0;
            uint8_t r = 1;
            if (c == '1' || c == 'o') v = 1;
            else if (c == '2' || c == 'x') v = 2;
            else if (c == '3' || c == 'X') v = 3;
            else if (c == '4' || c == 'A') v = 4;
            else if (c == 'r') { v = 2; r = 2; }
            else if (c == 'R') { v = 3; r = 3; }
            else if (c == 'T') { v = 3; r = 4; }
            pats[p].steps[t][s].vel = v;
            pats[p].steps[t][s].ratchet = r;
            pats[p].steps[t][s].pitch = static_cast<int8_t>(pitch);
        }
    }

    void set_melody(int p, int t, std::initializer_list<std::pair<int, int>> notes, uint8_t vel = 3) {
        for (const auto& [step, st_off] : notes) {
            if (step >= 0 && step < NUM_STEPS) {
                pats[p].steps[t][step].vel = vel;
                pats[p].steps[t][step].pitch = static_cast<int8_t>(st_off);
                pats[p].steps[t][step].ratchet = 1;
            }
        }
    }

    void load_kit(const std::string& name) {
        reset_patterns();
        solo_track = -1;
        master_filter = 0.0f;
        kit_name = name;
        cur_pat = 0;
        queued_pat = -1;

        if (name == "trap_808") {
            bpm = 140.0f; swing = 0.12f; rev_mix = 0.24f; dly_mix = 0.22f; dly_div = 3; master_drive = 0.12f;
            set_track(0, "trap_boom",    0.96f,  0.00f,  0.0f, 1.05f, 0.22f, 0.50f, 0.04f, 0.00f);
            set_track(1, "trap_crack",   0.82f,  0.00f,  0.0f, 0.90f, 0.12f, 0.52f, 0.24f, 0.12f);
            set_track(2, "clap_fat",     0.66f,  0.00f,  0.0f, 0.90f, 0.08f, 0.55f, 0.30f, 0.18f);
            set_track(3, "hh_trap_tick", 0.58f, -0.18f,  0.0f, 0.85f, 0.05f, 0.56f, 0.08f, 0.10f);
            set_track(4, "hh_open_808",  0.48f,  0.25f,  0.0f, 0.80f, 0.00f, 0.52f, 0.16f, 0.08f);
            set_track(5, "sub_808_bass", 0.88f,  0.00f, -2.0f, 1.15f, 0.24f, 0.44f, 0.00f, 0.00f);
            set_track(6, "bell_fm",      0.52f, -0.32f,  0.0f, 0.95f, 0.00f, 0.54f, 0.45f, 0.48f);
            set_track(7, "stab_chord",   0.46f,  0.28f,  0.0f, 0.80f, 0.10f, 0.48f, 0.42f, 0.36f);
            // Pattern A: hard 808 bounce
            set_steps(0, 0, "4..2..3...2..3..");
            set_steps(0, 1, "....4.......4...");
            set_steps(0, 2, "....3.......3...");
            set_steps(0, 3, "313131r131R131T1");
            set_steps(0, 4, "..............2.");
            set_melody(0, 5, {{0,0},{3,0},{6,3},{10,-2},{13,5}}, 3);
            set_melody(0, 6, {{0,0},{4,7},{8,3},{12,10}}, 2);
            set_melody(0, 7, {{0,0},{14,-2}}, 2);
            // Pattern B: variation
            set_steps(1, 0, "4..2..3.2...3.1.");
            set_steps(1, 1, "....4...1...4..2");
            set_steps(1, 2, "....3.......4...");
            set_steps(1, 3, "3r323131R131T2R1");
            set_steps(1, 4, "......2.......2.");
            set_melody(1, 5, {{0,0},{6,3},{8,3},{11,-5},{14,-2}}, 3);
            set_melody(1, 6, {{2,7},{6,12},{10,5},{14,3}}, 3);
            set_melody(1, 7, {{0,0},{8,3}}, 2);
        } else if (name == "acid_303") {
            bpm = 128.0f; swing = 0.08f; rev_mix = 0.28f; dly_mix = 0.30f; dly_div = 3; master_drive = 0.16f;
            set_track(0, "909_punch",    0.95f,  0.00f,  0.0f, 1.00f, 0.18f, 0.50f, 0.04f, 0.00f);
            set_track(1, "909_snare",    0.72f,  0.00f,  0.0f, 0.90f, 0.10f, 0.52f, 0.26f, 0.10f);
            set_track(2, "clap_808",     0.64f,  0.00f,  0.0f, 0.95f, 0.05f, 0.52f, 0.32f, 0.22f);
            set_track(3, "hh_closed_909",0.54f, -0.22f,  0.0f, 0.90f, 0.00f, 0.56f, 0.08f, 0.12f);
            set_track(4, "hh_open_909",  0.56f,  0.22f,  0.0f, 0.85f, 0.00f, 0.54f, 0.18f, 0.10f);
            set_track(5, "acid_303",     0.86f,  0.00f,  0.0f, 1.05f, 0.32f, 0.52f, 0.18f, 0.36f);
            set_track(6, "cowbell_808",  0.44f,  0.30f,  0.0f, 0.85f, 0.10f, 0.52f, 0.25f, 0.28f);
            set_track(7, "stab_chord",   0.46f, -0.28f,  0.0f, 0.90f, 0.08f, 0.50f, 0.44f, 0.38f);
            set_steps(0, 0, "4...4...4...4...");
            set_steps(0, 1, "....3.......3..1");
            set_steps(0, 2, "....3.......3...");
            set_steps(0, 3, "21122112211221r1");
            set_steps(0, 4, "..3...3...3...3.");
            set_melody(0, 5, {{0,0},{1,12},{3,0},{4,3},{6,7},{8,0},{9,12},{10,5},{12,3},{14,10},{15,7}}, 3);
            set_steps(0, 6, "..2...1..2..1..2");
            set_melody(0, 7, {{0,0},{11,3}}, 2);
            set_steps(1, 0, "4...4...4...4.2.");
            set_steps(1, 1, "....3...1...3.r.");
            set_steps(1, 2, "....4.......4...");
            set_steps(1, 3, "221222122212r2r1");
            set_steps(1, 4, "..3...3...3...3.");
            set_melody(1, 5, {{0,0},{2,12},{3,7},{4,5},{6,12},{8,0},{10,3},{11,10},{12,7},{14,12},{15,15}}, 4);
            set_steps(1, 6, "2..2..2...2.2...");
            set_melody(1, 7, {{0,0},{6,5},{12,3}}, 3);
        } else if (name == "psy_goa") {
            bpm = 138.0f; swing = 0.00f; rev_mix = 0.34f; dly_mix = 0.38f; dly_div = 3; master_drive = 0.14f;
            set_track(0, "psy_laser",    0.98f,  0.00f,  0.0f, 1.00f, 0.20f, 0.50f, 0.04f, 0.00f);
            set_track(1, "psy_roll",     0.86f,  0.00f, -2.0f, 0.92f, 0.22f, 0.48f, 0.05f, 0.00f);
            set_track(2, "hh_closed_909",0.52f, -0.25f,  2.0f, 0.80f, 0.00f, 0.58f, 0.12f, 0.18f);
            set_track(3, "hh_open_909",  0.50f,  0.25f,  0.0f, 0.72f, 0.00f, 0.55f, 0.20f, 0.18f);
            set_track(4, "tabla_baya",   0.70f, -0.15f,  0.0f, 1.00f, 0.08f, 0.48f, 0.28f, 0.25f);
            set_track(5, "tabla_daya",   0.62f,  0.24f,  0.0f, 1.00f, 0.06f, 0.52f, 0.34f, 0.36f);
            set_track(6, "zap_perc",     0.54f, -0.42f,  2.0f, 1.05f, 0.15f, 0.54f, 0.42f, 0.58f);
            set_track(7, "acid_303",     0.56f,  0.34f,  5.0f, 0.95f, 0.34f, 0.54f, 0.36f, 0.52f);
            // Rolling 16th K-B-B-B psytrance groove + Indian tabla!
            set_steps(0, 0, "4...4...4...4...");
            set_steps(0, 1, ".232.232.232.232");
            set_steps(0, 2, "1.2.1.2.1.2.1.2.");
            set_steps(0, 3, "..3...3...3...3.");
            set_steps(0, 4, "3..2..2...1..2..");
            set_steps(0, 5, ".1..2..3.1..2.r.");
            set_melody(0, 6, {{3,0},{11,7},{14,12}}, 3);
            set_melody(0, 7, {{2,0},{5,3},{10,7},{13,0},{15,10}}, 3);
            set_steps(1, 0, "4...4...4...4.2.");
            set_steps(1, 1, ".333.333.333.333");
            set_steps(1, 2, "212121212121r121");
            set_steps(1, 3, "..3...3...3...3.");
            set_steps(1, 4, "3...2..3.2..3...");
            set_steps(1, 5, "2.1.3.1.2.r.3.2.");
            set_melody(1, 6, {{1,12},{7,7},{12,5},{15,0}}, 3);
            set_melody(1, 7, {{0,0},{3,3},{6,7},{9,12},{12,10},{14,7}}, 4);
        } else if (name == "boom_bap") {
            bpm = 92.0f; swing = 0.42f; rev_mix = 0.28f; dly_mix = 0.16f; dly_div = 2; master_drive = 0.18f;
            set_track(0, "lofi_thump",    0.96f,  0.00f,  0.0f, 1.05f, 0.22f, 0.46f, 0.08f, 0.00f);
            set_track(1, "lofi_snare",    0.84f,  0.00f,  0.0f, 0.95f, 0.16f, 0.48f, 0.28f, 0.08f);
            set_track(2, "shaker",        0.54f, -0.25f,  0.0f, 0.90f, 0.00f, 0.50f, 0.16f, 0.10f);
            set_track(3, "hh_closed_808", 0.48f,  0.22f, -2.0f, 0.95f, 0.00f, 0.46f, 0.14f, 0.06f);
            set_track(4, "rimshot",       0.50f,  0.32f,  0.0f, 0.90f, 0.06f, 0.50f, 0.28f, 0.22f);
            set_track(5, "pluck_bass",    0.86f,  0.00f, -2.0f, 1.10f, 0.12f, 0.43f, 0.06f, 0.00f);
            set_track(6, "rhodes_ep",     0.64f, -0.18f,  0.0f, 1.15f, 0.06f, 0.46f, 0.42f, 0.26f);
            set_track(7, "vinyl_pop",     0.28f,  0.15f,  0.0f, 1.00f, 0.00f, 0.50f, 0.22f, 0.12f);
            set_steps(0, 0, "4..1...2..3.....");
            set_steps(0, 1, "....4.......4...");
            set_steps(0, 2, "1212121212121212");
            set_steps(0, 3, "2.2.2.2.2.2.2.2.");
            set_steps(0, 4, "..1.......2....1");
            set_melody(0, 5, {{0,0},{3,-2},{7,-5},{10,-5},{14,-2}}, 3);
            set_melody(0, 6, {{0,0},{6,3},{10,-2},{14,-5}}, 3);
            set_steps(0, 7, "1..1...1..1..1..");
        } else if (name == "dnb_roller") {
            bpm = 174.0f; swing = 0.04f; rev_mix = 0.22f; dly_mix = 0.20f; dly_div = 3; master_drive = 0.16f;
            set_track(0, "dnb_tight",     0.98f,  0.00f,  0.0f, 1.00f, 0.22f, 0.50f, 0.04f, 0.00f);
            set_track(1, "acoustic_snare",0.86f,  0.00f,  2.0f, 0.85f, 0.14f, 0.54f, 0.20f, 0.06f);
            set_track(2, "rimshot",       0.52f, -0.22f,  0.0f, 0.80f, 0.08f, 0.52f, 0.16f, 0.14f);
            set_track(3, "hh_closed_909", 0.54f,  0.22f,  1.0f, 0.85f, 0.00f, 0.56f, 0.08f, 0.08f);
            set_track(4, "ride",          0.42f, -0.35f,  0.0f, 0.72f, 0.00f, 0.54f, 0.24f, 0.10f);
            set_track(5, "reese_bass",    0.84f,  0.00f, -2.0f, 1.15f, 0.28f, 0.46f, 0.06f, 0.00f);
            set_track(6, "stab_chord",    0.46f,  0.30f,  2.0f, 0.80f, 0.10f, 0.52f, 0.36f, 0.34f);
            set_track(7, "crash",         0.40f,  0.00f,  0.0f, 0.90f, 0.00f, 0.52f, 0.40f, 0.20f);
            set_steps(0, 0, "4.........3.....");
            set_steps(0, 1, "....4..1.1..4..1");
            set_steps(0, 2, ".......2.1.....2");
            set_steps(0, 3, "2.2.2.2.2.2.2.r.");
            set_steps(0, 4, "2...2...2...2...");
            set_melody(0, 5, {{0,0},{6,3},{10,-2},{14,0}}, 3);
            set_melody(0, 6, {{0,0},{12,3}}, 2);
            set_steps(0, 7, "2...............");
        } else if (name == "house_4x4") {
            bpm = 124.0f; swing = 0.20f; rev_mix = 0.30f; dly_mix = 0.26f; dly_div = 3; master_drive = 0.10f;
            set_track(0, "909_punch",     0.94f,  0.00f, -1.0f, 1.00f, 0.14f, 0.48f, 0.05f, 0.00f);
            set_track(1, "clap_fat",      0.74f,  0.00f,  0.0f, 0.92f, 0.08f, 0.52f, 0.34f, 0.16f);
            set_track(2, "hh_closed_909", 0.52f, -0.20f,  0.0f, 0.85f, 0.00f, 0.54f, 0.10f, 0.10f);
            set_track(3, "hh_open_909",   0.56f,  0.22f,  0.0f, 0.78f, 0.00f, 0.53f, 0.18f, 0.08f);
            set_track(4, "conga_high",    0.52f,  0.34f,  0.0f, 0.95f, 0.05f, 0.50f, 0.24f, 0.24f);
            set_track(5, "fm_bass",       0.84f,  0.00f,  0.0f, 1.00f, 0.14f, 0.46f, 0.04f, 0.00f);
            set_track(6, "stab_chord",    0.58f, -0.28f,  0.0f, 0.95f, 0.08f, 0.50f, 0.42f, 0.36f);
            set_track(7, "rhodes_ep",     0.54f,  0.28f,  0.0f, 1.00f, 0.04f, 0.48f, 0.46f, 0.28f);
            set_steps(0, 0, "4...4...4...4...");
            set_steps(0, 1, "....3.......3...");
            set_steps(0, 2, "1.1.1.1.1.1.1.1.");
            set_steps(0, 3, "..3...3...3...3.");
            set_steps(0, 4, "...2..1...2...1.");
            set_melody(0, 5, {{0,0},{3,0},{6,3},{8,5},{11,3},{14,-2}}, 3);
            set_melody(0, 6, {{2,0},{10,3},{14,5}}, 3);
            set_melody(0, 7, {{0,0},{12,-2}}, 2);
        } else if (name == "indian_fusion") {
            bpm = 110.0f; swing = 0.18f; rev_mix = 0.34f; dly_mix = 0.28f; dly_div = 3; master_drive = 0.10f;
            set_track(0, "acoustic_kick", 0.92f,  0.00f, -1.0f, 1.05f, 0.12f, 0.48f, 0.08f, 0.00f);
            set_track(1, "clap_808",      0.66f,  0.00f,  0.0f, 0.95f, 0.06f, 0.52f, 0.32f, 0.16f);
            set_track(2, "tabla_baya",    0.84f, -0.16f,  0.0f, 1.15f, 0.08f, 0.48f, 0.28f, 0.22f);
            set_track(3, "tabla_daya",    0.76f,  0.22f,  2.0f, 1.05f, 0.06f, 0.52f, 0.34f, 0.28f);
            set_track(4, "shaker",        0.48f, -0.32f,  0.0f, 0.85f, 0.00f, 0.54f, 0.14f, 0.10f);
            set_track(5, "sub_808_bass",  0.80f,  0.00f,  0.0f, 1.15f, 0.14f, 0.44f, 0.04f, 0.00f);
            set_track(6, "rhodes_ep",     0.62f,  0.26f,  0.0f, 1.10f, 0.04f, 0.48f, 0.48f, 0.34f);
            set_track(7, "bell_fm",       0.48f, -0.30f,  2.0f, 1.00f, 0.00f, 0.52f, 0.52f, 0.44f);
            set_steps(0, 0, "4...2...3..2....");
            set_steps(0, 1, "....3.......3...");
            set_steps(0, 2, "3..2..3...2..2..");
            set_steps(0, 3, ".2.3..2.3.1.2.r.");
            set_steps(0, 4, "1212121212121212");
            set_melody(0, 5, {{0,0},{6,2},{8,5},{14,7}}, 3);
            set_melody(0, 6, {{0,0},{8,5}}, 3);
            set_melody(0, 7, {{2,7},{6,12},{10,9},{14,7}}, 2);
        } else {
            // empty clean slate
            bpm = 124.0f; swing = 0.0f; rev_mix = 0.22f; dly_mix = 0.18f; dly_div = 3; master_drive = 0.05f;
            set_track(0, "808_sub",       0.92f,  0.00f,  0.0f, 1.0f, 0.10f, 0.50f, 0.05f, 0.00f);
            set_track(1, "909_snare",     0.78f,  0.00f,  0.0f, 1.0f, 0.08f, 0.50f, 0.24f, 0.08f);
            set_track(2, "clap_808",      0.68f,  0.00f,  0.0f, 1.0f, 0.04f, 0.50f, 0.28f, 0.14f);
            set_track(3, "hh_closed_808", 0.56f, -0.20f,  0.0f, 1.0f, 0.00f, 0.50f, 0.08f, 0.08f);
            set_track(4, "hh_open_808",   0.52f,  0.22f,  0.0f, 1.0f, 0.00f, 0.50f, 0.16f, 0.08f);
            set_track(5, "acid_303",      0.80f,  0.00f,  0.0f, 1.0f, 0.20f, 0.50f, 0.16f, 0.28f);
            set_track(6, "tabla_baya",    0.72f, -0.18f,  0.0f, 1.0f, 0.06f, 0.50f, 0.24f, 0.20f);
            set_track(7, "rhodes_ep",     0.62f,  0.24f,  0.0f, 1.0f, 0.04f, 0.50f, 0.38f, 0.26f);
        }

        last_msg = "Loaded kit: " + kit_name;
        state_dirty = true;
    }

    double base_step_samples() const {
        return (60.0 / std::max(40.0, static_cast<double>(bpm))) * SAMPLE_RATE * 0.25;
    }

    double step_duration_samples(int step) const {
        double base = base_step_samples();
        double s = clampf(swing, 0.0f, 0.75f) * 0.66; // up to 2/3 triplet feel
        if ((step & 1) == 0) return base * (1.0 + s);
        return base * (1.0 - s);
    }

    float delay_time_samples() const {
        double beat = (60.0 / std::max(40.0, static_cast<double>(bpm))) * SAMPLE_RATE;
        switch (dly_div) {
            case 1: return static_cast<float>(beat * 1.0);
            case 2: return static_cast<float>(beat * 0.5);
            case 3: return static_cast<float>(beat * 0.75);
            case 4: return static_cast<float>(beat * 0.25);
            default: return static_cast<float>(beat * 0.75);
        }
    }

    void trigger_track(int tr_idx, int vel_level, int pitch_off, bool record_if_armed = false) {
        if (tr_idx < 0 || tr_idx >= NUM_TRACKS || vel_level <= 0) return;
        const Track& tr = tracks[tr_idx];
        const SoundInfo& info = SOUND_CATALOG[tr.sound_id];

        if (record_if_armed && rec_step && playing) {
            Step& st = pats[cur_pat].steps[tr_idx][cur_step];
            st.vel = static_cast<uint8_t>(std::min(4, std::max(1, vel_level)));
            st.pitch = static_cast<int8_t>(std::max(-24, std::min(24, pitch_off)));
            st.ratchet = 1;
            state_dirty = true;
        }

        // Choke group (e.g. closed hat cuts open hat cleanly!)
        if (info.choke_group > 0) {
            for (auto& v : voices) {
                if (v.active && v.choke_group == info.choke_group) {
                    v.active = false;
                }
            }
        }

        // Allocate voice (prefer free, else steal oldest)
        int pick = -1;
        uint64_t oldest = UINT64_MAX;
        for (int i = 0; i < MAX_VOICES; ++i) {
            if (!voices[i].active) { pick = i; break; }
            if (voices[i].age < oldest) { oldest = voices[i].age; pick = i; }
        }
        if (pick < 0) return;

        Voice& v = voices[pick];
        v = Voice{};
        v.active = true;
        v.track = tr_idx;
        v.sound_id = tr.sound_id;
        v.stem_bus = info.stem_bus;
        v.choke_group = info.choke_group;
        v.use_wav = tr.use_wav && !tr.wav.l.empty();
        v.age = ++voice_age_counter;
        v.t = 0.0f;
        v.decay_scale = tr.decay;
        v.drive = tr.drive;
        v.rev_send = tr.rev_send;
        v.dly_send = tr.dly_send;
        v.rng.s = static_cast<uint32_t>((voice_age_counter * 2654435761u) ^ 0x9e3779b9u);

        static const float VEL_MAP[5] = {0.0f, 0.30f, 0.62f, 0.90f, 1.18f};
        int vl = std::max(0, std::min(4, vel_level));
        v.vel_gain = VEL_MAP[vl] * tr.vol;

        float total_semi = tr.pitch + static_cast<float>(pitch_off);
        v.base_hz = midi_to_hz(static_cast<float>(info.default_midi) + total_semi);
        if (v.use_wav) {
            v.wav_pos = 0.0f;
            v.wav_rate = std::pow(2.0f, total_semi * (1.0f / 12.0f));
            v.dur = std::min(6.0f, (static_cast<float>(tr.wav.l.size()) / SR_F) / std::max(0.25f, v.wav_rate) * std::max(0.35f, tr.decay));
        } else {
            v.dur = sound_base_dur(tr.sound_id, tr.decay);
        }

        // Constant-power stereo pan
        float ang = (clampf(tr.pan, -1.0f, 1.0f) + 1.0f) * 0.25f * PI_F;
        v.pan_l = std::cos(ang);
        v.pan_r = std::sin(ang);
    }

    void fire_step(int step) {
        double sd = step_duration_samples(step);
        for (int t = 0; t < NUM_TRACKS; ++t) {
            const Step& st = pats[cur_pat].steps[t][step];
            if (st.vel == 0) continue;
            int r = std::max(1, std::min(4, static_cast<int>(st.ratchet)));
            trigger_track(t, st.vel, st.pitch, false);
            if (r > 1) {
                double sub = sd / static_cast<double>(r);
                for (int k = 1; k < r; ++k) {
                    Step sub_st = st;
                    sub_st.vel = static_cast<uint8_t>(std::max(1, static_cast<int>(st.vel) - (k == 1 ? 0 : 1)));
                    pending_ratchets[t].push_back(sub * k);
                    pending_ratchet_steps[t].push_back(sub_st);
                }
            }
        }
    }

    void smart_mutate(int tr_idx) {
        if (tr_idx < 0 || tr_idx >= NUM_TRACKS) return;
        const std::string bank = SOUND_CATALOG[tracks[tr_idx].sound_id].bank;
        for (int s = 0; s < NUM_STEPS; ++s) {
            Step& st = pats[cur_pat].steps[tr_idx][s];
            float roll = mut_rng.next_uni();
            if (bank == "Kicks") {
                if (s == 0) { st.vel = 4; st.ratchet = 1; }
                else if (s % 4 == 0) st.vel = (roll < 0.7f) ? 3 : 0;
                else if (roll < 0.16f) st.vel = 2;
                else if (roll < 0.30f) st.vel = 0;
            } else if (bank == "Hats") {
                if (roll < 0.25f) st.vel = (s % 2 == 0) ? 2 : 1;
                else if (roll < 0.36f) { st.vel = 3; st.ratchet = 2 + static_cast<uint8_t>(mut_rng.next_uni() * 2.0f); }
                else if (roll < 0.50f) { st.vel = 0; st.ratchet = 1; }
            } else if (bank == "Bass" || bank == "Synth") {
                static const int MINOR_SCALE[7] = {0, 2, 3, 5, 7, 10, 12};
                if (roll < 0.28f) {
                    st.vel = 2 + static_cast<uint8_t>(mut_rng.next_uni() * 2.0f);
                    st.pitch = static_cast<int8_t>(MINOR_SCALE[static_cast<int>(mut_rng.next_uni() * 7.0f) % 7]);
                } else if (roll < 0.44f) {
                    st.vel = 0;
                }
            } else {
                if (roll < 0.22f) st.vel = 1 + static_cast<uint8_t>(mut_rng.next_uni() * 3.0f);
                else if (roll < 0.42f) st.vel = 0;
            }
        }
        last_msg = "Mutated track " + std::to_string(tr_idx + 1);
        state_dirty = true;
    }

    void render_block(int frames, int16_t* out_master, float* out_stems[NUM_STEM_BUSES] = nullptr, bool advance_transport = true) {
        float peak_l = 0.0f, peak_r = 0.0f;
        float tr_peak[NUM_TRACKS] = {};
        float dly_samples = delay_time_samples();
        float flt_l_hz = 18000.0f;
        float flt_h_hz = 20.0f;
        bool use_lpf = (master_filter < -0.02f);
        bool use_hpf = (master_filter > 0.02f);
        if (use_lpf) {
            float amt = -master_filter; // 0..1
            flt_l_hz = 16000.0f * std::pow(0.008f, amt); // 16k -> ~128 Hz
        } else if (use_hpf) {
            float amt = master_filter;
            flt_h_hz = 35.0f * std::pow(120.0f, amt); // 35 Hz -> ~4.2 kHz
        }

        for (int n = 0; n < frames; ++n) {
            // 1. Sequencer sample-accurate tick
            if (advance_transport && playing) {
                if (step_sample_pos <= 0.0) {
                    if (cur_step == 0 && queued_pat >= 0 && queued_pat < NUM_PATS) {
                        cur_pat = queued_pat;
                        queued_pat = -1;
                        state_dirty = true;
                    }
                    fire_step(cur_step);
                    double sd = step_duration_samples(cur_step);
                    step_sample_pos += sd;
                    cur_step = (cur_step + 1) % NUM_STEPS;
                    if (cur_step == 0) bar_count++;
                }
                step_sample_pos -= 1.0;

                // Ratchets
                for (int t = 0; t < NUM_TRACKS; ++t) {
                    for (size_t k = 0; k < pending_ratchets[t].size();) {
                        pending_ratchets[t][k] -= 1.0;
                        if (pending_ratchets[t][k] <= 0.0) {
                            const Step& st = pending_ratchet_steps[t][k];
                            trigger_track(t, st.vel, st.pitch, false);
                            pending_ratchets[t].erase(pending_ratchets[t].begin() + k);
                            pending_ratchet_steps[t].erase(pending_ratchet_steps[t].begin() + k);
                        } else {
                            ++k;
                        }
                    }
                }
            }

            // 2. Render active voices -> per-track & stem buses + FX sends
            float mix_l = 0.0f, mix_r = 0.0f;
            float rev_in_l = 0.0f, rev_in_r = 0.0f;
            float dly_in_l = 0.0f, dly_in_r = 0.0f;
            float stem_l[NUM_STEM_BUSES] = {};
            float stem_r[NUM_STEM_BUSES] = {};

            for (int i = 0; i < MAX_VOICES; ++i) {
                Voice& v = voices[i];
                if (!v.active) continue;
                Track& tr = tracks[v.track];
                float vl = 0.0f, vr = 0.0f;
                render_voice_sample(v, tr, vl, vr);

                // Per-track mute/solo
                bool audible = !tr.muted && (solo_track < 0 || solo_track == v.track);
                if (!audible) continue;

                // Track SVF tone filter
                if (tr.tone < 0.46f) {
                    float cut = 180.0f * std::pow(90.0f, tr.tone / 0.46f);
                    float lp, bp, hp;
                    tr.tone_l.process(vl, cut, 0.9f, lp, bp, hp); vl = lp;
                    tr.tone_r.process(vr, cut, 0.9f, lp, bp, hp); vr = lp;
                } else if (tr.tone > 0.54f) {
                    float cut = 35.0f * std::pow(130.0f, (tr.tone - 0.54f) / 0.46f);
                    float lp, bp, hp;
                    tr.tone_l.process(vl, cut, 0.9f, lp, bp, hp); vl = hp;
                    tr.tone_r.process(vr, cut, 0.9f, lp, bp, hp); vr = hp;
                }

                float pl = vl * v.pan_l;
                float pr = vr * v.pan_r;
                float mag = std::max(std::fabs(pl), std::fabs(pr));
                if (mag > tr_peak[v.track]) tr_peak[v.track] = mag;

                mix_l += pl;
                mix_r += pr;
                rev_in_l += pl * v.rev_send;
                rev_in_r += pr * v.rev_send;
                dly_in_l += pl * v.dly_send;
                dly_in_r += pr * v.dly_send;
                if (out_stems) {
                    int b = v.stem_bus;
                    stem_l[b] += pl;
                    stem_r[b] += pr;
                }
            }

            // 3. Stereo ping-pong delay + Schroeder reverb
            float dl = 0.0f, dr = 0.0f;
            delay.process(dly_in_l, dly_in_r, dly_samples, dly_fb, dl, dr);
            float rl = 0.0f, rr = 0.0f;
            reverb.process(rev_in_l + dl * dly_mix * 0.25f, rev_in_r + dr * dly_mix * 0.25f, 0.58f, rl, rr);

            mix_l += dl * dly_mix + rl * rev_mix;
            mix_r += dr * dly_mix + rr * rev_mix;

            if (out_stems) {
                // Blend FX subtly into "other" stem so spatial stage keeps lush tail!
                stem_l[5] += dl * dly_mix * 0.7f + rl * rev_mix * 0.8f;
                stem_r[5] += dr * dly_mix * 0.7f + rr * rev_mix * 0.8f;
                for (int b = 0; b < NUM_STEM_BUSES; ++b) {
                    out_stems[b][n * 2 + 0] = std::tanh(stem_l[b] * master_vol * 0.92f) * 0.96f;
                    out_stems[b][n * 2 + 1] = std::tanh(stem_r[b] * master_vol * 0.92f) * 0.96f;
                }
            }

            // 4. Master DJ Filter Sweep
            if (use_lpf) {
                float lp, bp, hp;
                master_svf_l.process(mix_l, flt_l_hz, 2.1f, lp, bp, hp); mix_l = lp;
                master_svf_r.process(mix_r, flt_l_hz, 2.1f, lp, bp, hp); mix_r = lp;
            } else if (use_hpf) {
                float lp, bp, hp;
                master_svf_l.process(mix_l, flt_h_hz, 2.0f, lp, bp, hp); mix_l = hp;
                master_svf_r.process(mix_r, flt_h_hz, 2.0f, lp, bp, hp); mix_r = hp;
            }

            // 5. Master Drive + Soft-knee Limiter (clean punchy headroom!)
            mix_l = soft_sat(mix_l * master_vol * 0.52f, master_drive);
            mix_r = soft_sat(mix_r * master_vol * 0.52f, master_drive);
            mix_l = std::tanh(mix_l * 1.05f) * 0.94f;
            mix_r = std::tanh(mix_r * 1.05f) * 0.94f;

            float al = std::fabs(mix_l), ar = std::fabs(mix_r);
            if (al > peak_l) peak_l = al;
            if (ar > peak_r) peak_r = ar;

            out_master[n * 2 + 0] = static_cast<int16_t>(clampf(mix_l, -1.0f, 1.0f) * 32767.0f);
            out_master[n * 2 + 1] = static_cast<int16_t>(clampf(mix_r, -1.0f, 1.0f) * 32767.0f);
        }

        // Smooth meters
        vu_l = std::max(peak_l, vu_l * 0.80f);
        vu_r = std::max(peak_r, vu_r * 0.80f);
        for (int t = 0; t < NUM_TRACKS; ++t) {
            tracks[t].meter = std::max(tr_peak[t], tracks[t].meter * 0.78f);
        }
        total_frames += frames;
        if (live_recording) {
            live_rec.write_pcm(out_master, frames);
            live_rec_frames += frames;
        }
    }

    // Export current beat as 6 spatial-ready stems + meta.json OR single WAV!
    bool export_offline(const std::string& target_path, int bars, bool as_stems, const std::string& title) {
        bars = std::max(1, std::min(16, bars));
        // Save live state
        Engine snap = *this;
        snap.live_recording = false;
        snap.live_rec.f = nullptr;
        snap.playing = true;
        snap.cur_step = 0;
        snap.bar_count = 0;
        snap.step_sample_pos = 0.0;
        snap.queued_pat = -1;
        snap.delay.reset();
        snap.reverb.reset();
        snap.master_svf_l.reset();
        snap.master_svf_r.reset();
        for (auto& v : snap.voices) v.active = false;
        for (int t = 0; t < NUM_TRACKS; ++t) {
            snap.pending_ratchets[t].clear();
            snap.pending_ratchet_steps[t].clear();
        }

        double bar_samples = base_step_samples() * NUM_STEPS;
        size_t total_out = static_cast<size_t>(std::ceil(bar_samples * bars));
        // Add tiny 1.0s tail if exporting single wav? Keep exact loop for tight loops (or 0.25s tail for stems)
        size_t extra_tail = as_stems ? static_cast<size_t>(SAMPLE_RATE * 1.0) : 0;
        size_t render_total = total_out + extra_tail;

        std::vector<int16_t> block_m(BLOCK_FRAMES * 2);

        if (as_stems) {
            mkdir(target_path.c_str(), 0755);
            WavWriter writers[NUM_STEM_BUSES];
            std::vector<float> stem_bufs[NUM_STEM_BUSES];
            float* stem_ptrs[NUM_STEM_BUSES];
            for (int b = 0; b < NUM_STEM_BUSES; ++b) {
                std::string p = target_path + "/" + STEM_NAMES[b] + ".wav";
                if (!writers[b].open(p)) {
                    last_err = "Failed to open " + p;
                    return false;
                }
                stem_bufs[b].assign(BLOCK_FRAMES * 2, 0.0f);
                stem_ptrs[b] = stem_bufs[b].data();
            }
            std::vector<int16_t> stem_i16(BLOCK_FRAMES * 2);
            size_t done = 0;
            while (done < render_total) {
                int chunk = static_cast<int>(std::min<size_t>(BLOCK_FRAMES, render_total - done));
                bool adv = (done < total_out);
                snap.render_block(chunk, block_m.data(), stem_ptrs, adv);
                for (int b = 0; b < NUM_STEM_BUSES; ++b) {
                    for (int i = 0; i < chunk * 2; ++i) {
                        stem_i16[i] = static_cast<int16_t>(clampf(stem_bufs[b][i], -1.0f, 1.0f) * 32767.0f);
                    }
                    writers[b].write_pcm(stem_i16.data(), chunk);
                }
                done += chunk;
            }
            for (int b = 0; b < NUM_STEM_BUSES; ++b) writers[b].close();

            // Write meta.json compatible with spatial_ui.py
            std::ofstream mf(target_path + "/meta.json");
            double dur = static_cast<double>(render_total) / SAMPLE_RATE;
            mf << "{\n"
               << "  \"title\": \"" << json_escape(title) << "\",\n"
               << "  \"source\": \"tommyfi_beats:" << json_escape(kit_name) << "\",\n"
               << "  \"model\": \"tommyfi_beats_synth\",\n"
               << "  \"bpm\": " << bpm << ",\n"
               << "  \"bars\": " << bars << ",\n"
               << "  \"duration\": " << std::fixed << std::setprecision(2) << dur << ",\n"
               << "  \"sample_rate\": " << SAMPLE_RATE << ",\n"
               << "  \"stems\": [\"vocals\", \"drums\", \"bass\", \"guitar\", \"piano\", \"other\"]\n"
               << "}\n";
            last_msg = "Exported 6 stems -> " + target_path;
            return true;
        } else {
            WavWriter w;
            if (!w.open(target_path)) {
                last_err = "Failed to open " + target_path;
                return false;
            }
            size_t done = 0;
            while (done < total_out) {
                int chunk = static_cast<int>(std::min<size_t>(BLOCK_FRAMES, total_out - done));
                snap.render_block(chunk, block_m.data(), nullptr, true);
                w.write_pcm(block_m.data(), chunk);
                done += chunk;
            }
            w.close();
            last_msg = "Rendered WAV -> " + target_path;
            return true;
        }
    }

    // Emit JSON snapshot of sounds catalog (called once on LIST_SOUNDS)
    void emit_sounds_json() const {
        std::ostringstream oss;
        oss << "{\"type\":\"sounds\",\"sounds\":[";
        for (int i = 0; i < NUM_SOUNDS; ++i) {
            if (i) oss << ",";
            oss << "{\"id\":\"" << SOUND_CATALOG[i].id
                << "\",\"label\":\"" << SOUND_CATALOG[i].label
                << "\",\"bank\":\"" << SOUND_CATALOG[i].bank
                << "\",\"stem\":\"" << STEM_NAMES[SOUND_CATALOG[i].stem_bus] << "\"}";
        }
        oss << "]}\n";
        std::fputs(oss.str().c_str(), stderr);
        std::fflush(stderr);
    }

    // Emit compact JSON telemetry + optional full grid snapshot
    void emit_status(bool include_full = false) {
        if (!emit_telemetry) return;
        std::ostringstream oss;
        oss << std::fixed << std::setprecision(3);
        int disp_step = playing ? ((cur_step + NUM_STEPS - 1) % NUM_STEPS) : cur_step;
        oss << "{\"type\":\"" << (include_full ? "state" : "tick") << "\""
            << ",\"playing\":" << (playing ? "true" : "false")
            << ",\"rec_step\":" << (rec_step ? "true" : "false")
            << ",\"rec_wav\":" << (live_recording ? "true" : "false")
            << ",\"rec_sec\":" << (static_cast<double>(live_rec_frames) / SAMPLE_RATE)
            << ",\"step\":" << disp_step
            << ",\"bar\":" << bar_count
            << ",\"pat\":" << cur_pat
            << ",\"qpat\":" << queued_pat
            << ",\"kit\":\"" << json_escape(kit_name) << "\""
            << ",\"bpm\":" << bpm
            << ",\"swing\":" << swing
            << ",\"mvol\":" << master_vol
            << ",\"mflt\":" << master_filter
            << ",\"mdrv\":" << master_drive
            << ",\"rev\":" << rev_mix
            << ",\"dly\":" << dly_mix
            << ",\"dly_div\":" << dly_div
            << ",\"solo\":" << solo_track
            << ",\"vu\":[" << vu_l << "," << vu_r << "]"
            << ",\"meters\":[";
        for (int t = 0; t < NUM_TRACKS; ++t) {
            if (t) oss << ",";
            oss << tracks[t].meter;
        }
        oss << "]";
        if (!last_msg.empty()) oss << ",\"msg\":\"" << json_escape(last_msg) << "\"";
        if (!last_err.empty()) oss << ",\"err\":\"" << json_escape(last_err) << "\"";

        if (include_full) {
            oss << ",\"tracks\":[";
            for (int t = 0; t < NUM_TRACKS; ++t) {
                const Track& tr = tracks[t];
                const SoundInfo& info = SOUND_CATALOG[tr.sound_id];
                if (t) oss << ",";
                oss << "{\"snd\":\"" << info.id
                    << "\",\"label\":\"" << info.label
                    << "\",\"bank\":\"" << info.bank
                    << "\",\"wav\":" << (tr.use_wav ? "true" : "false")
                    << ",\"vol\":" << tr.vol
                    << ",\"pan\":" << tr.pan
                    << ",\"pitch\":" << tr.pitch
                    << ",\"decay\":" << tr.decay
                    << ",\"drive\":" << tr.drive
                    << ",\"tone\":" << tr.tone
                    << ",\"rev\":" << tr.rev_send
                    << ",\"dly\":" << tr.dly_send
                    << ",\"muted\":" << (tr.muted ? "true" : "false")
                    << ",\"steps\":[";
                for (int s = 0; s < NUM_STEPS; ++s) {
                    const Step& st = pats[cur_pat].steps[t][s];
                    if (s) oss << ",";
                    oss << "[" << int(st.vel) << "," << int(st.pitch) << "," << int(st.ratchet) << "]";
                }
                oss << "]}";
            }
            oss << "]";
        }
        oss << "}\n";
        std::fputs(oss.str().c_str(), stderr);
        std::fflush(stderr);
        last_msg.clear();
        last_err.clear();
        state_dirty = false;
    }

    void handle_command(const std::string& line) {
        if (line.empty()) return;
        std::istringstream iss(line);
        std::string cmd;
        iss >> cmd;
        if (cmd.empty()) return;

        if (cmd == "PLAY") {
            playing = true;
            state_dirty = true;
        } else if (cmd == "PAUSE" || cmd == "STOP") {
            playing = false;
            if (cmd == "STOP") { cur_step = 0; step_sample_pos = 0.0; }
            state_dirty = true;
        } else if (cmd == "TOGGLE") {
            playing = !playing;
            if (playing && step_sample_pos < 0.0) step_sample_pos = 0.0;
            state_dirty = true;
        } else if (cmd == "REC_STEP") {
            int on = -1;
            if (iss >> on) rec_step = (on != 0);
            else rec_step = !rec_step;
            state_dirty = true;
        } else if (cmd == "REC_START") {
            std::string path;
            std::getline(iss >> std::ws, path);
            if (!path.empty() && live_rec.open(path)) {
                live_recording = true;
                live_rec_frames = 0;
                last_msg = "Recording -> " + path;
            } else {
                last_err = "Failed to start recording";
            }
            state_dirty = true;
        } else if (cmd == "REC_STOP") {
            if (live_recording) {
                std::string p = live_rec.path;
                live_rec.close();
                live_recording = false;
                last_msg = "Saved recording -> " + p;
            }
            state_dirty = true;
        } else if (cmd == "BPM") {
            float v; if (iss >> v) { bpm = clampf(v, 50.0f, 200.0f); state_dirty = true; }
        } else if (cmd == "SWING") {
            float v; if (iss >> v) { swing = clampf(v, 0.0f, 0.75f); state_dirty = true; }
        } else if (cmd == "MVOL") {
            float v; if (iss >> v) { master_vol = clampf(v, 0.0f, 1.5f); state_dirty = true; }
        } else if (cmd == "MFLT") {
            float v; if (iss >> v) { master_filter = clampf(v, -1.0f, 1.0f); state_dirty = true; }
        } else if (cmd == "MDRV") {
            float v; if (iss >> v) { master_drive = clampf(v, 0.0f, 1.0f); state_dirty = true; }
        } else if (cmd == "REV") {
            float v; if (iss >> v) { rev_mix = clampf(v, 0.0f, 1.0f); state_dirty = true; }
        } else if (cmd == "DLY") {
            float v; if (iss >> v) { dly_mix = clampf(v, 0.0f, 1.0f); state_dirty = true; }
        } else if (cmd == "DLY_DIV") {
            int d; if (iss >> d) { dly_div = std::max(1, std::min(4, d)); state_dirty = true; }
        } else if (cmd == "PAT") {
            int p; if (iss >> p && p >= 0 && p < NUM_PATS) { cur_pat = p; queued_pat = -1; state_dirty = true; }
        } else if (cmd == "PAT_QUEUE") {
            int p; if (iss >> p && p >= 0 && p < NUM_PATS) {
                if (!playing || p == cur_pat) { cur_pat = p; queued_pat = -1; }
                else queued_pat = p;
                state_dirty = true;
            }
        } else if (cmd == "PAT_COPY") {
            int src, dst;
            if (iss >> src >> dst && src >= 0 && src < NUM_PATS && dst >= 0 && dst < NUM_PATS) {
                pats[dst] = pats[src];
                last_msg = "Copied pattern";
                state_dirty = true;
            }
        } else if (cmd == "KIT") {
            std::string k; if (iss >> k) load_kit(k);
        } else if (cmd == "SOUND") {
            int t; std::string s;
            if (iss >> t >> s && t >= 0 && t < NUM_TRACKS) {
                int id = find_sound_index(s);
                if (id >= 0) {
                    tracks[t].sound_id = id;
                    tracks[t].use_wav = false;
                    last_msg = std::string("T") + std::to_string(t + 1) + " -> " + SOUND_CATALOG[id].label;
                    state_dirty = true;
                }
            }
        } else if (cmd == "LOAD_WAV") {
            int t; std::string path;
            if (iss >> t && t >= 0 && t < NUM_TRACKS) {
                std::getline(iss >> std::ws, path);
                WavSample ws;
                if (read_wav_stereo(path, ws)) {
                    tracks[t].wav = std::move(ws);
                    tracks[t].use_wav = true;
                    last_msg = "Loaded WAV on T" + std::to_string(t + 1);
                } else {
                    last_err = "Failed to load WAV: " + path;
                }
                state_dirty = true;
            }
        } else if (cmd == "STEP") {
            int t, s, vel;
            int pitch = 0, ratch = 1;
            if (iss >> t >> s >> vel && t >= 0 && t < NUM_TRACKS && s >= 0 && s < NUM_STEPS) {
                if (!(iss >> pitch)) pitch = pats[cur_pat].steps[t][s].pitch;
                if (!(iss >> ratch)) ratch = pats[cur_pat].steps[t][s].ratchet;
                Step& st = pats[cur_pat].steps[t][s];
                st.vel = static_cast<uint8_t>(std::max(0, std::min(4, vel)));
                st.pitch = static_cast<int8_t>(std::max(-24, std::min(24, pitch)));
                st.ratchet = static_cast<uint8_t>(std::max(1, std::min(4, ratch)));
                state_dirty = true;
            }
        } else if (cmd == "TRIG") {
            int t; int vel = 3; int pitch = 0;
            if (iss >> t) {
                iss >> vel; iss >> pitch;
                trigger_track(t, vel, pitch, true);
            }
        } else if (cmd == "MUTE") {
            int t, m;
            if (iss >> t >> m && t >= 0 && t < NUM_TRACKS) {
                tracks[t].muted = (m != 0);
                state_dirty = true;
            }
        } else if (cmd == "SOLO") {
            int t;
            if (iss >> t) {
                if (t < 0 || t >= NUM_TRACKS) solo_track = -1;
                else solo_track = (solo_track == t) ? -1 : t;
                state_dirty = true;
            }
        } else if (cmd == "TR") {
            // TR <idx> <param> <val>
            int t; std::string p; float v;
            if (iss >> t >> p >> v && t >= 0 && t < NUM_TRACKS) {
                Track& tr = tracks[t];
                if (p == "vol") tr.vol = clampf(v, 0.0f, 1.5f);
                else if (p == "pan") tr.pan = clampf(v, -1.0f, 1.0f);
                else if (p == "pitch") tr.pitch = clampf(v, -12.0f, 12.0f);
                else if (p == "decay") tr.decay = clampf(v, 0.25f, 2.5f);
                else if (p == "drive") tr.drive = clampf(v, 0.0f, 1.0f);
                else if (p == "tone") tr.tone = clampf(v, 0.0f, 1.0f);
                else if (p == "rev") tr.rev_send = clampf(v, 0.0f, 1.0f);
                else if (p == "dly") tr.dly_send = clampf(v, 0.0f, 1.0f);
                state_dirty = true;
            }
        } else if (cmd == "CLEAR_TR") {
            int t;
            if (iss >> t && t >= 0 && t < NUM_TRACKS) {
                for (int s = 0; s < NUM_STEPS; ++s) pats[cur_pat].steps[t][s] = Step{};
                last_msg = "Cleared T" + std::to_string(t + 1);
                state_dirty = true;
            }
        } else if (cmd == "CLEAR_PAT") {
            for (int t = 0; t < NUM_TRACKS; ++t)
                for (int s = 0; s < NUM_STEPS; ++s)
                    pats[cur_pat].steps[t][s] = Step{};
            last_msg = "Cleared pattern";
            state_dirty = true;
        } else if (cmd == "EUCLID") {
            int t, hits; int rot = 0;
            if (iss >> t >> hits && t >= 0 && t < NUM_TRACKS) {
                iss >> rot;
                apply_euclidean(pats[cur_pat], t, hits, rot, 3);
                last_msg = "Euclid E(" + std::to_string(hits) + ",16) on T" + std::to_string(t + 1);
                state_dirty = true;
            }
        } else if (cmd == "MUTATE") {
            int t;
            if (iss >> t) smart_mutate(t);
        } else if (cmd == "EXPORT_WAV") {
            int bars = 4; std::string path;
            if (iss >> bars) {
                std::getline(iss >> std::ws, path);
                if (!path.empty()) export_offline(path, bars, false, kit_name);
                state_dirty = true;
            }
        } else if (cmd == "EXPORT_STEMS") {
            int bars = 4; std::string dir;
            if (iss >> bars >> dir) {
                std::string title;
                std::getline(iss >> std::ws, title);
                if (title.empty()) title = "Beat: " + kit_name;
                if (export_offline(dir, bars, true, title)) {
                    std::ostringstream oss;
                    oss << "{\"type\":\"exported\",\"dir\":\"" << json_escape(dir)
                        << "\",\"title\":\"" << json_escape(title) << "\"}\n";
                    std::fputs(oss.str().c_str(), stderr);
                    std::fflush(stderr);
                }
                state_dirty = true;
            }
        } else if (cmd == "LIST_SOUNDS") {
            emit_sounds_json();
        } else if (cmd == "DUMP_STATE") {
            emit_status(true);
        }
    }
};

// ---------------------------------------------------------------------------
// Main Loop
// ---------------------------------------------------------------------------

static bool poll_stdin(Engine& eng, std::string& in_buf) {
#ifndef _WIN32
    fd_set rfds;
    FD_ZERO(&rfds);
    FD_SET(STDIN_FILENO, &rfds);
    timeval tv{0, 0};
    int rc = select(STDIN_FILENO + 1, &rfds, nullptr, nullptr, &tv);
    if (rc > 0 && FD_ISSET(STDIN_FILENO, &rfds)) {
        char buf[4096];
        ssize_t n = read(STDIN_FILENO, buf, sizeof(buf));
        if (n == 0) return false; // EOF -> quit cleanly
        if (n > 0) {
            in_buf.append(buf, static_cast<size_t>(n));
            size_t pos;
            while ((pos = in_buf.find('\n')) != std::string::npos) {
                std::string line = in_buf.substr(0, pos);
                in_buf.erase(0, pos + 1);
                while (!line.empty() && (line.back() == '\r' || line.back() == ' ')) line.pop_back();
                if (line == "QUIT") return false;
                eng.handle_command(line);
            }
        }
    }
#endif
    return true;
}

int main(int argc, char** argv) {
    std::string init_kit = "trap_808";
    std::string out_wav;
    std::string out_stems;
    std::string title = "tommyfi beat";
    int render_bars = 4;
    bool list_sounds = false;
    bool autoplay = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--kit" && i + 1 < argc) init_kit = argv[++i];
        else if (a == "--out-wav" && i + 1 < argc) out_wav = argv[++i];
        else if (a == "--out-stems" && i + 1 < argc) out_stems = argv[++i];
        else if (a == "--bars" && i + 1 < argc) render_bars = std::atoi(argv[++i]);
        else if (a == "--title" && i + 1 < argc) title = argv[++i];
        else if (a == "--autoplay") autoplay = true;
        else if (a == "--list-sounds") list_sounds = true;
        else if (a == "-h" || a == "--help") {
            std::printf(
                "Usage: tommyfi_beats [--kit NAME] [--autoplay] [--list-sounds]\n"
                "                     [--out-wav FILE --bars N] [--out-stems DIR --bars N --title T]\n"
                "Streams raw s16le 44.1 kHz stereo PCM to stdout for paplay/piping.\n"
            );
            return 0;
        }
    }

    Engine eng;
    if (list_sounds) {
        eng.emit_sounds_json();
        return 0;
    }

    eng.load_kit(init_kit);

    // Offline single-shot export modes
    if (!out_stems.empty()) {
        eng.emit_telemetry = false;
        bool ok = eng.export_offline(out_stems, render_bars, true, title);
        return ok ? 0 : 1;
    }
    if (!out_wav.empty()) {
        eng.emit_telemetry = false;
        bool ok = eng.export_offline(out_wav, render_bars, false, title);
        return ok ? 0 : 1;
    }

    if (autoplay) eng.playing = true;

    // Emit sound catalog & full initial state to stderr
    eng.emit_sounds_json();
    eng.emit_status(true);

    // Non-blocking stdin
#ifndef _WIN32
    int flags = fcntl(STDIN_FILENO, F_GETFL, 0);
    if (flags >= 0) fcntl(STDIN_FILENO, F_SETFL, flags | O_NONBLOCK);
#endif

    std::string in_buf;
    std::vector<int16_t> pcm(BLOCK_FRAMES * 2);
    int block_counter = 0;

    // Real-time wallclock pacing keeps stdout smooth even if downstream buffers slightly
    auto next_tick = std::chrono::steady_clock::now();
    const auto block_dur = std::chrono::microseconds(
        static_cast<int64_t>(std::llround(1e6 * BLOCK_FRAMES / SAMPLE_RATE)));

    while (true) {
        if (!poll_stdin(eng, in_buf)) break;
        eng.render_block(BLOCK_FRAMES, pcm.data(), nullptr, true);

        size_t written = std::fwrite(pcm.data(), sizeof(int16_t), BLOCK_FRAMES * 2, stdout);
        if (written < static_cast<size_t>(BLOCK_FRAMES * 2)) break;
        std::fflush(stdout);

        if (eng.state_dirty) {
            eng.emit_status(true);
        } else if ((++block_counter % 2) == 0) {
            eng.emit_status(false);
        }

        // Gentle pacing (prevents runaway CPU if stdout is /dev/null or large pipe)
        next_tick += block_dur;
        auto now = std::chrono::steady_clock::now();
        if (next_tick > now + std::chrono::milliseconds(1)) {
            std::this_thread::sleep_until(next_tick);
        } else if (now - next_tick > std::chrono::milliseconds(120)) {
            next_tick = now;
        }
    }

    if (eng.live_recording) eng.live_rec.close();
    return 0;
}
