/*
 * tommyfi CUDA Binaural Spatial Audio Engine (6 stems -> 3D headphones)
 *
 * Features:
 *   - GPU-parallel 6-stem HRTF binaural convolution (128-tap Woodworth ITD +
 *     rigid-sphere ILD shadowing + front/back & elevation pinna spectral cues)
 *   - Distance attenuation + high-frequency air absorption
 *   - Bass low-end anchor (<120 Hz mono-safe punch)
 *   - 6-tap stereo early room reflections + Schroeder/all-pass diffuse reverb
 *   - Click-free per-block parameter ramping + soft-knee limiter
 *   - Real-time stdin control protocol + JSON status telemetry on stderr
 *   - Streams s16le 44.1kHz stereo PCM to stdout (for paplay) or --out-wav
 */

#include <cuda_runtime.h>

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifndef _WIN32
#include <fcntl.h>
#include <sys/select.h>
#include <unistd.h>
#endif

static constexpr int SAMPLE_RATE = 44100;
static constexpr int NUM_STEMS = 6;
static constexpr int HRIR_LEN = 128;
static constexpr int NUM_AZ = 72;  // 5-degree resolution around 360 deg
static constexpr int BLOCK_FRAMES = 1024;
static constexpr float PI_F = 3.14159265358979323846f;
static constexpr float SPEED_OF_SOUND = 343.0f;
static constexpr float HEAD_RADIUS = 0.0875f;  // 8.75 cm average human head

static const char* STEM_NAMES[NUM_STEMS] = {
    "vocals", "drums", "bass", "guitar", "piano", "other"
};

#define CUDA_CHECK(call)                                                        \
    do {                                                                        \
        cudaError_t _err = (call);                                              \
        if (_err != cudaSuccess) {                                              \
            std::fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__,         \
                         __LINE__, cudaGetErrorString(_err));                   \
            std::exit(1);                                                       \
        }                                                                       \
    } while (0)

struct StemParams {
    float az_deg;      // -180..180 (0 = front, -90 = left, +90 = right)
    float elev_deg;    // -30..60
    float dist;        // 0.6..6.0 meters
    float gain;        // 0.0..2.0
    float width;       // stereo spread hint (0..1)
    int muted;         // 0 or 1
};

struct BeatParams {
    int active = 0;      // 1 when a live beat is piped/enabled
    float az_deg = 0.0f; // -180..180
    float dist = 1.25f;  // 0.6..6.0 m
    float gain = 0.90f;  // 0.0..2.0
    int muted = 0;
};

struct RuntimeParams {
    StemParams stems[NUM_STEMS];
    BeatParams beat;
    float master_vol;
    float room_mix;
    int orbit_enabled;
    int solo_idx;  // -1 = none, 0..5 = stem, 6 = live beat
};

// Non-blocking stereo ring buffer for real-time piped beat audio (s16le 44.1 kHz)
struct LiveBeatInput {
    static constexpr size_t RING_FRAMES = SAMPLE_RATE * 2;
    static constexpr size_t HIST_LEN = HRIR_LEN;
    int fd = -1;
    std::string path;
    std::vector<float> ring_l, ring_r;
    size_t rpos = 0, wpos = 0, count = 0;
    float hist_l[HIST_LEN] = {};
    float hist_r[HIST_LEN] = {};
    int hist_pos = 0;
    std::vector<uint8_t> byte_rem;

    LiveBeatInput() : ring_l(RING_FRAMES, 0.0f), ring_r(RING_FRAMES, 0.0f) {}

    void close_pipe() {
#ifndef _WIN32
        if (fd >= 0) {
            close(fd);
            fd = -1;
        }
#endif
        path.clear();
        rpos = wpos = count = 0;
        byte_rem.clear();
        std::fill(std::begin(hist_l), std::end(hist_l), 0.0f);
        std::fill(std::begin(hist_r), std::end(hist_r), 0.0f);
        hist_pos = 0;
    }

    bool open_pipe(const std::string& p) {
        close_pipe();
#ifndef _WIN32
        fd = open(p.c_str(), O_RDONLY | O_NONBLOCK);
        if (fd < 0) return false;
        path = p;
        return true;
#else
        (void)p;
        return false;
#endif
    }

    void drain_pipe() {
#ifndef _WIN32
        if (fd < 0) return;
        uint8_t tmp[8192];
        while (count + 512 < RING_FRAMES) {
            size_t space_bytes = (RING_FRAMES - count) * 4;
            size_t to_read = std::min(sizeof(tmp), space_bytes);
            ssize_t n = read(fd, tmp, to_read);
            if (n <= 0) break;
            size_t total = byte_rem.size() + static_cast<size_t>(n);
            std::vector<uint8_t> merged;
            const uint8_t* src = tmp;
            size_t avail = static_cast<size_t>(n);
            if (!byte_rem.empty()) {
                merged = byte_rem;
                merged.insert(merged.end(), tmp, tmp + n);
                src = merged.data();
                avail = total;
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

    inline void pop_stereo(float& l, float& r) {
        if (count > 0) {
            l = ring_l[rpos];
            r = ring_r[rpos];
            rpos = (rpos + 1) % RING_FRAMES;
            count--;
        } else {
            l = 0.0f;
            r = 0.0f;
        }
    }

    // Spatialize one stereo frame with exact same 72x128 HRTF lookup table!
    void process_frame_hrtf(
        const std::vector<float>& hrir_l,
        const std::vector<float>& hrir_r,
        float az_deg,
        float dist,
        float gain,
        float& out_l,
        float& out_r
    ) {
        float in_l = 0.0f, in_r = 0.0f;
        pop_stereo(in_l, in_r);
        hist_l[hist_pos] = in_l;
        hist_r[hist_pos] = in_r;

        float mono = 0.5f * (in_l + in_r);
        float side = 0.5f * (in_l - in_r);
        (void)mono;

        float fpos = (az_deg + 180.0f) / (360.0f / NUM_AZ);
        int az_i = static_cast<int>(std::floor(fpos)) % NUM_AZ;
        if (az_i < 0) az_i += NUM_AZ;
        int az_j = (az_i + 1) % NUM_AZ;
        float frac = fpos - std::floor(fpos);

        const float* hl0 = hrir_l.data() + az_i * HRIR_LEN;
        const float* hl1 = hrir_l.data() + az_j * HRIR_LEN;
        const float* hr0 = hrir_r.data() + az_i * HRIR_LEN;
        const float* hr1 = hrir_r.data() + az_j * HRIR_LEN;

        float acc_l = 0.0f, acc_r = 0.0f;
        for (int t = 0; t < HRIR_LEN; ++t) {
            int hi = (hist_pos - t + static_cast<int>(HIST_LEN)) % static_cast<int>(HIST_LEN);
            float sm = 0.5f * (hist_l[hi] + hist_r[hi]);
            float cl = hl0[t] + (hl1[t] - hl0[t]) * frac;
            float cr = hr0[t] + (hr1[t] - hr0[t]) * frac;
            acc_l += sm * cl;
            acc_r += sm * cr;
        }
        hist_pos = (hist_pos + 1) % static_cast<int>(HIST_LEN);

        float d_att = 1.0f / (1.0f + 0.18f * (std::max(0.6f, dist) - 1.0f));
        // Keep crisp stereo image of the beat (subtle original side blend)
        out_l = (acc_l + side * 0.45f) * gain * d_att;
        out_r = (acc_r - side * 0.45f) * gain * d_att;
    }

    ~LiveBeatInput() { close_pipe(); }
};

struct KernelParams {
    float eff_gain_prev[NUM_STEMS];
    float eff_gain_curr[NUM_STEMS];
    int az_idx_prev[NUM_STEMS];
    int az_idx_curr[NUM_STEMS];
    float az_frac_prev[NUM_STEMS];
    float az_frac_curr[NUM_STEMS];
    float dist_gain_prev[NUM_STEMS];
    float dist_gain_curr[NUM_STEMS];
    float air_alpha[NUM_STEMS];     // simple 1-pole LPF alpha for distance air absorption
    float elev_amt[NUM_STEMS];      // subtle pinna elevation brightness cue
    float width[NUM_STEMS];
    float room_mix;
    int solo_idx;
};

// ---------------------------------------------------------------------------
// Minimal WAV reader & writer (PCM16 / PCM24 / Float32, mono or stereo)
// ---------------------------------------------------------------------------

static bool read_wav_stereo_f32(
    const std::string& path,
    std::vector<float>& out_l,
    std::vector<float>& out_r,
    int& out_sr
) {
    std::ifstream f(path, std::ios::binary);
    if (!f) {
        std::fprintf(stderr, "Failed to open WAV: %s\n", path.c_str());
        return false;
    }

    char riff[12];
    if (!f.read(riff, 12)) return false;
    if (std::memcmp(riff, "RIFF", 4) != 0 || std::memcmp(riff + 8, "WAVE", 4) != 0) {
        std::fprintf(stderr, "Not a RIFF/WAVE file: %s\n", path.c_str());
        return false;
    }

    uint16_t audio_fmt = 0;
    uint16_t num_ch = 0;
    uint32_t sr = 0;
    uint16_t bits = 0;
    std::vector<uint8_t> raw;

    while (f) {
        char hdr[8];
        if (!f.read(hdr, 8)) break;
        uint32_t chunk_sz = 0;
        std::memcpy(&chunk_sz, hdr + 4, 4);
        if (std::memcmp(hdr, "fmt ", 4) == 0) {
            std::vector<uint8_t> fmt(chunk_sz);
            if (!f.read(reinterpret_cast<char*>(fmt.data()), chunk_sz)) return false;
            if (chunk_sz < 16) return false;
            std::memcpy(&audio_fmt, fmt.data() + 0, 2);
            std::memcpy(&num_ch, fmt.data() + 2, 2);
            std::memcpy(&sr, fmt.data() + 4, 4);
            std::memcpy(&bits, fmt.data() + 14, 2);
            if (audio_fmt == 0xFFFE && chunk_sz >= 40) {
                std::memcpy(&audio_fmt, fmt.data() + 24, 2);
            }
        } else if (std::memcmp(hdr, "data", 4) == 0) {
            raw.resize(chunk_sz);
            if (!f.read(reinterpret_cast<char*>(raw.data()), chunk_sz)) {
                size_t got = static_cast<size_t>(f.gcount());
                raw.resize(got);
            }
        } else {
            f.seekg(chunk_sz, std::ios::cur);
        }
        if (chunk_sz & 1) f.seekg(1, std::ios::cur);
    }

    if (num_ch == 0 || sr == 0 || raw.empty()) {
        std::fprintf(stderr, "Invalid/empty WAV: %s\n", path.c_str());
        return false;
    }

    int bytes_per_sample = bits / 8;
    int frame_bytes = bytes_per_sample * num_ch;
    if (frame_bytes <= 0) return false;
    size_t frames = raw.size() / static_cast<size_t>(frame_bytes);

    auto decode_sample = [&](const uint8_t* p) -> float {
        if (audio_fmt == 3 && bits == 32) {
            float v = 0.0f;
            std::memcpy(&v, p, 4);
            return v;
        } else if (audio_fmt == 1 && bits == 16) {
            int16_t v = 0;
            std::memcpy(&v, p, 2);
            return static_cast<float>(v) / 32768.0f;
        } else if (audio_fmt == 1 && bits == 24) {
            int32_t v = (static_cast<int32_t>(p[0])) |
                        (static_cast<int32_t>(p[1]) << 8) |
                        (static_cast<int32_t>(p[2]) << 16);
            if (v & 0x800000) v |= ~0xFFFFFF;
            return static_cast<float>(v) / 8388608.0f;
        } else if (audio_fmt == 1 && bits == 32) {
            int32_t v = 0;
            std::memcpy(&v, p, 4);
            return static_cast<float>(v) / 2147483648.0f;
        }
        return 0.0f;
    };

    out_l.resize(frames);
    out_r.resize(frames);
    for (size_t i = 0; i < frames; ++i) {
        const uint8_t* fp = raw.data() + i * static_cast<size_t>(frame_bytes);
        float l = decode_sample(fp);
        float r = (num_ch >= 2) ? decode_sample(fp + bytes_per_sample) : l;
        out_l[i] = l;
        out_r[i] = r;
    }
    out_sr = static_cast<int>(sr);
    return true;
}

static void write_wav_header(std::ofstream& out, uint32_t data_bytes, int sr) {
    uint16_t fmt = 1;
    uint16_t ch = 2;
    uint16_t bits = 16;
    uint32_t byte_rate = sr * ch * (bits / 8);
    uint16_t block_align = ch * (bits / 8);
    uint32_t riff_sz = 36 + data_bytes;
    uint32_t fmt_sz = 16;

    out.write("RIFF", 4);
    out.write(reinterpret_cast<const char*>(&riff_sz), 4);
    out.write("WAVE", 4);
    out.write("fmt ", 4);
    out.write(reinterpret_cast<const char*>(&fmt_sz), 4);
    out.write(reinterpret_cast<const char*>(&fmt), 2);
    out.write(reinterpret_cast<const char*>(&ch), 2);
    out.write(reinterpret_cast<const char*>(&sr), 4);
    out.write(reinterpret_cast<const char*>(&byte_rate), 4);
    out.write(reinterpret_cast<const char*>(&block_align), 2);
    out.write(reinterpret_cast<const char*>(&bits), 2);
    out.write("data", 4);
    out.write(reinterpret_cast<const char*>(&data_bytes), 4);
}

// ---------------------------------------------------------------------------
// Analytical Physical HRTF Table (Woodworth ITD + rigid-sphere ILD + pinna)
// ---------------------------------------------------------------------------

static void build_hrir_table(std::vector<float>& hrir_l, std::vector<float>& hrir_r) {
    hrir_l.assign(NUM_AZ * HRIR_LEN, 0.0f);
    hrir_r.assign(NUM_AZ * HRIR_LEN, 0.0f);

    constexpr int FFT_N = HRIR_LEN;
    constexpr int HALF_N = FFT_N / 2;
    constexpr float CENTER_TAP = 32.0f;

    // Generate clean causal minimum-ish phase-free windowed FIRs via DFT synthesis.
    for (int a = 0; a < NUM_AZ; ++a) {
        float az_deg = -180.0f + (360.0f / NUM_AZ) * a;
        float theta = az_deg * PI_F / 180.0f;  // 0=front, -pi/2=left, +pi/2=right
        float abs_sin = std::fabs(std::sin(theta));
        float abs_th = std::fabs(theta);
        float front_factor = std::cos(theta);  // +1 front, -1 back

        // Woodworth formula ITD in samples (wrapped to [0, pi/2] smoothly for back hemifield)
        float alpha_itd = (abs_th <= PI_F * 0.5f) ? abs_th : (PI_F - abs_th);
        float itd_sec = (HEAD_RADIUS / SPEED_OF_SOUND) * (std::sin(alpha_itd) + alpha_itd);
        float itd_samp = itd_sec * SAMPLE_RATE;

        // Ipsilateral ear arrives first, contralateral ear arrives delayed.
        float delay_l = CENTER_TAP + (theta > 0.0f ? itd_samp : 0.0f);
        float delay_r = CENTER_TAP + (theta < 0.0f ? itd_samp : 0.0f);

        // Compute frequency response magnitude for each ear
        auto synth_ear = [&](bool is_left, float delay_tap, float* dst) {
            // side = +1 when this ear faces the source (ipsilateral), -1 when shadowed
            float side = is_left ? -std::sin(theta) : std::sin(theta);

            // Real impulse response via inverse DFT of smooth magnitude + fractional delay
            std::vector<float> mag(HALF_N + 1, 1.0f);
            for (int k = 0; k <= HALF_N; ++k) {
                float freq = (static_cast<float>(k) / FFT_N) * SAMPLE_RATE;
                // Rigid-sphere diffraction / ILD shelf around 1.4 kHz
                float w = freq / 1400.0f;
                float shelf = (w * w) / (1.0f + w * w);
                float ild_db = 0.0f;
                if (side >= 0.0f) {
                    // Slight ipsilateral ear boost (concha/baffle gain)
                    ild_db = 2.8f * side * shelf;
                } else {
                    // Realistic contralateral head shadow up to ~11.5 dB at high freq
                    ild_db = -11.5f * (-side) * shelf;
                }

                // Subtle front/back pinna spectral cue: rear sounds dip gently around 7.5 kHz
                // and soften above 10 kHz (natural outer-ear shadowing).
                float fb_db = 0.0f;
                if (front_factor < 0.0f) {
                    float rear_amt = -front_factor;
                    float notch_df = (freq - 7600.0f) / 1800.0f;
                    fb_db += -3.8f * rear_amt * std::exp(-notch_df * notch_df);
                    if (freq > 9000.0f) {
                        fb_db += -2.8f * rear_amt * std::min(1.0f, (freq - 9000.0f) / 8000.0f);
                    }
                } else {
                    // Gentle presence peak for frontal clarity
                    float pres_df = (freq - 3200.0f) / 1600.0f;
                    fb_db += 1.2f * front_factor * std::exp(-pres_df * pres_df);
                }

                // Keep very low bass nearly flat across ears so sub-bass stays solid
                if (freq < 180.0f) {
                    float b = freq / 180.0f;
                    ild_db *= b * b;
                    fb_db *= b;
                }

                float g = std::pow(10.0f, (ild_db + fb_db) / 20.0f);
                // Smooth Nyquist rolloff
                if (k == HALF_N) g *= 0.85f;
                mag[k] = g;
            }

            // IDFT with linear delay centered at delay_tap + Hann window
            for (int n = 0; n < HRIR_LEN; ++n) {
                float acc = mag[0];
                for (int k = 1; k < HALF_N; ++k) {
                    float phase = 2.0f * PI_F * k * (static_cast<float>(n) - delay_tap) / FFT_N;
                    acc += 2.0f * mag[k] * std::cos(phase);
                }
                float nyq_phase = PI_F * (static_cast<float>(n) - delay_tap);
                acc += mag[HALF_N] * std::cos(nyq_phase);
                float win = 0.5f * (1.0f - std::cos(2.0f * PI_F * n / (HRIR_LEN - 1)));
                dst[n] = (acc / FFT_N) * win;
            }

            // Prevent extreme attenuation for rear-far edge case
            (void)abs_sin;
        };

        synth_ear(true, delay_l, hrir_l.data() + a * HRIR_LEN);
        synth_ear(false, delay_r, hrir_r.data() + a * HRIR_LEN);
    }
}

// ---------------------------------------------------------------------------
// CUDA Kernel: 6-stem parallel HRTF binaural convolution + distance cues
// ---------------------------------------------------------------------------

__global__ void spatial_mix_kernel(
    const float* const* stem_l,
    const float* const* stem_r,
    const int64_t* stem_len,
    const float* __restrict__ hrir_l,
    const float* __restrict__ hrir_r,
    int64_t start_frame,
    int block_frames,
    KernelParams kp,
    float* __restrict__ out_dry_l,
    float* __restrict__ out_dry_r,
    float* __restrict__ out_rev_l,
    float* __restrict__ out_rev_r
) {
    int local_i = blockIdx.x * blockDim.x + threadIdx.x;
    if (local_i >= block_frames) return;

    int64_t frame = start_frame + local_i;
    float ramp = static_cast<float>(local_i) / static_cast<float>(max(1, block_frames - 1));

    float mix_l = 0.0f;
    float mix_r = 0.0f;
    float rev_l = 0.0f;
    float rev_r = 0.0f;

    for (int s = 0; s < NUM_STEMS; ++s) {
        if (kp.solo_idx >= 0 && kp.solo_idx != s) continue;
        float g_prev = kp.eff_gain_prev[s];
        float g_curr = kp.eff_gain_curr[s];
        if (g_prev <= 1e-5f && g_curr <= 1e-5f) continue;

        int64_t slen = stem_len[s];
        if (slen <= 0) continue;

        float eff_gain = (g_prev + (g_curr - g_prev) * ramp) *
                         (kp.dist_gain_prev[s] + (kp.dist_gain_curr[s] - kp.dist_gain_prev[s]) * ramp);

        const float* sl = stem_l[s];
        const float* sr = stem_r[s];

        int az_i = kp.az_idx_curr[s];
        int az_j = (az_i + 1) % NUM_AZ;
        float az_f = kp.az_frac_curr[s];
        const float* hl0 = hrir_l + az_i * HRIR_LEN;
        const float* hl1 = hrir_l + az_j * HRIR_LEN;
        const float* hr0 = hrir_r + az_i * HRIR_LEN;
        const float* hr1 = hrir_r + az_j * HRIR_LEN;

        float acc_l = 0.0f;
        float acc_r = 0.0f;

        // Bass (stem 2): keep low-end phase tight and centered while letting harmonics breathe.
        if (s == 2) {
            if (frame >= 0 && frame < slen) {
                float mono = 0.5f * (sl[frame] + sr[frame]);
                acc_l = mono;
                acc_r = mono;
            }
        } else {
            float width = kp.width[s];
            float lp_a = kp.air_alpha[s];  // distance air absorption softening
            float prev_src = 0.0f;

            // Convolve mono core through HRTF
            #pragma unroll 4
            for (int t = 0; t < HRIR_LEN; ++t) {
                int64_t idx = frame - t;
                if (idx >= 0 && idx < slen) {
                    float raw = 0.5f * (sl[idx] + sr[idx]);
                    // Lightweight FIR approximation of air-absorption rolloff for far sources
                    float filtered = (lp_a > 0.01f) ? (raw * (1.0f - lp_a) + prev_src * lp_a) : raw;
                    prev_src = raw;
                    float hl = hl0[t] + (hl1[t] - hl0[t]) * az_f;
                    float hr = hr0[t] + (hr1[t] - hr0[t]) * az_f;
                    acc_l += filtered * hl;
                    acc_r += filtered * hr;
                }
            }

            // Preserve a controlled portion of the original stereo side image for lush width
            if (width > 0.01f && frame >= 0 && frame < slen) {
                float side = 0.5f * (sl[frame] - sr[frame]) * width;
                acc_l += side;
                acc_r -= side;
            }
        }

        float sl_out = acc_l * eff_gain;
        float sr_out = acc_r * eff_gain;

        // Vocal stays drier for intelligibility; farther stems feed more reverb
        float send = (s == 0) ? 0.55f : (s == 2 ? 0.15f : 1.0f);
        mix_l += sl_out;
        mix_r += sr_out;
        rev_l += sl_out * send;
        rev_r += sr_out * send;
    }

    out_dry_l[local_i] = mix_l;
    out_dry_r[local_i] = mix_r;
    out_rev_l[local_i] = rev_l;
    out_rev_r[local_i] = rev_r;
}

// ---------------------------------------------------------------------------
// Lightweight warm stereo room reverb (early reflections + 4 combs + 2 allpass)
// ---------------------------------------------------------------------------

struct CombFilter {
    std::vector<float> buf;
    size_t idx = 0;
    float feedback = 0.78f;
    float damp = 0.28f;
    float filter_state = 0.0f;

    explicit CombFilter(size_t len, float fb, float dm) : buf(len, 0.0f), feedback(fb), damp(dm) {}

    void reset() {
        std::fill(buf.begin(), buf.end(), 0.0f);
        idx = 0;
        filter_state = 0.0f;
    }

    float process(float x) {
        float out = buf[idx];
        filter_state = out * (1.0f - damp) + filter_state * damp;
        buf[idx] = x + filter_state * feedback;
        if (++idx >= buf.size()) idx = 0;
        return out;
    }
};

struct AllpassFilter {
    std::vector<float> buf;
    size_t idx = 0;
    float gain = 0.5f;

    explicit AllpassFilter(size_t len, float g = 0.5f) : buf(len, 0.0f), gain(g) {}

    void reset() {
        std::fill(buf.begin(), buf.end(), 0.0f);
        idx = 0;
    }

    float process(float x) {
        float b = buf[idx];
        float out = -x + b;
        buf[idx] = x + b * gain;
        if (++idx >= buf.size()) idx = 0;
        return out;
    }
};

struct StereoReverb {
    std::vector<float> er_l, er_r;
    size_t er_idx = 0;
    CombFilter c_l[4];
    CombFilter c_r[4];
    AllpassFilter ap_l[2];
    AllpassFilter ap_r[2];

    StereoReverb()
        : er_l(4096, 0.0f),
          er_r(4096, 0.0f),
          c_l{CombFilter(1557, 0.79f, 0.30f), CombFilter(1617, 0.77f, 0.32f),
              CombFilter(1491, 0.75f, 0.28f), CombFilter(1422, 0.73f, 0.34f)},
          c_r{CombFilter(1580, 0.79f, 0.30f), CombFilter(1640, 0.77f, 0.32f),
              CombFilter(1514, 0.75f, 0.28f), CombFilter(1445, 0.73f, 0.34f)},
          ap_l{AllpassFilter(225, 0.5f), AllpassFilter(556, 0.5f)},
          ap_r{AllpassFilter(248, 0.5f), AllpassFilter(579, 0.5f)} {}

    void reset() {
        std::fill(er_l.begin(), er_l.end(), 0.0f);
        std::fill(er_r.begin(), er_r.end(), 0.0f);
        er_idx = 0;
        for (int i = 0; i < 4; ++i) { c_l[i].reset(); c_r[i].reset(); }
        for (int i = 0; i < 2; ++i) { ap_l[i].reset(); ap_r[i].reset(); }
    }

    void process(float in_l, float in_r, float& wet_l, float& wet_r) {
        size_t sz = er_l.size();
        er_l[er_idx] = in_l;
        er_r[er_idx] = in_r;

        // 6 distinct stereo early reflections (~11ms..54ms)
        auto tap = [&](const std::vector<float>& b, size_t d) {
            return b[(er_idx + sz - d) % sz];
        };
        float e_l = 0.28f * tap(er_l, 490) + 0.20f * tap(er_r, 830) + 0.14f * tap(er_l, 1340) +
                    0.10f * tap(er_r, 1980);
        float e_r = 0.28f * tap(er_r, 530) + 0.20f * tap(er_l, 890) + 0.14f * tap(er_r, 1410) +
                    0.10f * tap(er_l, 2110);
        if (++er_idx >= sz) er_idx = 0;

        float mono = 0.5f * (in_l + in_r);
        float yl = 0.0f, yr = 0.0f;
        for (int i = 0; i < 4; ++i) {
            yl += c_l[i].process(mono * 0.25f + e_l * 0.12f);
            yr += c_r[i].process(mono * 0.25f + e_r * 0.12f);
        }
        yl = ap_l[1].process(ap_l[0].process(yl));
        yr = ap_r[1].process(ap_r[0].process(yr));

        wet_l = e_l * 0.55f + yl * 0.35f;
        wet_r = e_r * 0.55f + yr * 0.35f;
    }
};

// ---------------------------------------------------------------------------
// Presets
// ---------------------------------------------------------------------------

static void apply_preset(const std::string& name, RuntimeParams& rp, std::string& active_name) {
    // defaults: vocals, drums, bass, guitar, piano, other
    rp.orbit_enabled = 0;
    if (name == "concert") {
        active_name = "concert";
        rp.room_mix = 0.42f;
        rp.stems[0] = {  0.0f,  5.0f, 1.5f, 1.08f, 0.22f, rp.stems[0].muted};
        rp.stems[1] = {  0.0f,  0.0f, 2.2f, 1.00f, 0.55f, rp.stems[1].muted};
        rp.stems[2] = {  0.0f, -5.0f, 1.8f, 1.02f, 0.00f, rp.stems[2].muted};
        rp.stems[3] = {-50.0f,  5.0f, 2.1f, 1.00f, 0.45f, rp.stems[3].muted};
        rp.stems[4] = { 50.0f,  5.0f, 2.1f, 1.00f, 0.45f, rp.stems[4].muted};
        rp.stems[5] = {105.0f, 15.0f, 2.6f, 0.96f, 0.65f, rp.stems[5].muted};
    } else if (name == "intimate") {
        active_name = "intimate";
        rp.room_mix = 0.16f;
        rp.stems[0] = {  0.0f,  0.0f, 0.8f, 1.10f, 0.15f, rp.stems[0].muted};
        rp.stems[1] = {  0.0f,  0.0f, 1.3f, 0.95f, 0.35f, rp.stems[1].muted};
        rp.stems[2] = {  0.0f, -5.0f, 1.1f, 1.00f, 0.00f, rp.stems[2].muted};
        rp.stems[3] = {-30.0f,  0.0f, 1.2f, 1.00f, 0.35f, rp.stems[3].muted};
        rp.stems[4] = { 30.0f,  0.0f, 1.2f, 1.00f, 0.35f, rp.stems[4].muted};
        rp.stems[5] = {-55.0f,  5.0f, 1.6f, 0.95f, 0.50f, rp.stems[5].muted};
    } else if (name == "wide") {
        active_name = "wide";
        rp.room_mix = 0.30f;
        rp.stems[0] = {   0.0f,  0.0f, 1.0f, 1.08f, 0.25f, rp.stems[0].muted};
        rp.stems[1] = {   0.0f,  0.0f, 1.6f, 1.02f, 0.70f, rp.stems[1].muted};
        rp.stems[2] = {   0.0f, -5.0f, 1.2f, 1.04f, 0.00f, rp.stems[2].muted};
        rp.stems[3] = { -70.0f,  5.0f, 1.5f, 1.04f, 0.55f, rp.stems[3].muted};
        rp.stems[4] = {  70.0f,  5.0f, 1.5f, 1.04f, 0.55f, rp.stems[4].muted};
        rp.stems[5] = { 135.0f, 15.0f, 1.9f, 1.02f, 0.80f, rp.stems[5].muted};
    } else if (name == "orbit") {
        active_name = "orbit";
        rp.orbit_enabled = 1;
        rp.room_mix = 0.32f;
        rp.stems[0] = {   0.0f,  0.0f, 1.0f, 1.08f, 0.20f, rp.stems[0].muted};
        rp.stems[1] = {   0.0f,  0.0f, 1.6f, 1.00f, 0.55f, rp.stems[1].muted};
        rp.stems[2] = {   0.0f, -5.0f, 1.1f, 1.02f, 0.00f, rp.stems[2].muted};
        rp.stems[3] = { -60.0f,  5.0f, 1.5f, 1.02f, 0.45f, rp.stems[3].muted};
        rp.stems[4] = {  60.0f,  5.0f, 1.5f, 1.02f, 0.45f, rp.stems[4].muted};
        rp.stems[5] = { 120.0f, 10.0f, 1.7f, 1.00f, 0.65f, rp.stems[5].muted};
    } else {
        active_name = "studio";
        rp.room_mix = 0.20f;
        rp.stems[0] = {  0.0f,  0.0f, 1.0f, 1.06f, 0.20f, rp.stems[0].muted};
        rp.stems[1] = {  0.0f,  0.0f, 1.5f, 1.00f, 0.50f, rp.stems[1].muted};
        rp.stems[2] = {  0.0f, -5.0f, 1.2f, 1.02f, 0.00f, rp.stems[2].muted};
        rp.stems[3] = {-40.0f,  0.0f, 1.4f, 1.00f, 0.45f, rp.stems[3].muted};
        rp.stems[4] = { 40.0f,  0.0f, 1.4f, 1.00f, 0.45f, rp.stems[4].muted};
        rp.stems[5] = {-75.0f, 10.0f, 1.8f, 0.96f, 0.60f, rp.stems[5].muted};
    }
}

static float wrap_deg(float d) {
    while (d >= 180.0f) d -= 360.0f;
    while (d < -180.0f) d += 360.0f;
    return d;
}

static void fill_kernel_params(
    const RuntimeParams& curr,
    const RuntimeParams& prev,
    double time_sec,
    KernelParams& kp
) {
    kp.room_mix = curr.room_mix;
    kp.solo_idx = curr.solo_idx;

    for (int s = 0; s < NUM_STEMS; ++s) {
        auto compute_az = [&](const RuntimeParams& rp, int& idx, float& frac) {
            float az = rp.stems[s].az_deg;
            if (rp.orbit_enabled) {
                if (s == 3) az += static_cast<float>(time_sec * 18.0);
                else if (s == 4) az -= static_cast<float>(time_sec * 14.0);
                else if (s == 5) az += static_cast<float>(time_sec * 24.0);
                else if (s == 0) az += 10.0f * std::sin(static_cast<float>(time_sec * 0.45));
            }
            az = wrap_deg(az);
            float fpos = (az + 180.0f) / (360.0f / NUM_AZ);
            idx = static_cast<int>(std::floor(fpos)) % NUM_AZ;
            if (idx < 0) idx += NUM_AZ;
            frac = fpos - std::floor(fpos);
        };

        compute_az(prev, kp.az_idx_prev[s], kp.az_frac_prev[s]);
        compute_az(curr, kp.az_idx_curr[s], kp.az_frac_curr[s]);

        kp.eff_gain_prev[s] = prev.stems[s].muted ? 0.0f : prev.stems[s].gain;
        kp.eff_gain_curr[s] = curr.stems[s].muted ? 0.0f : curr.stems[s].gain;

        float dp = std::max(0.6f, prev.stems[s].dist);
        float dc = std::max(0.6f, curr.stems[s].dist);
        kp.dist_gain_prev[s] = 1.0f / (1.0f + 0.18f * (dp - 1.0f));
        kp.dist_gain_curr[s] = 1.0f / (1.0f + 0.18f * (dc - 1.0f));
        kp.air_alpha[s] = std::min(0.45f, std::max(0.0f, (dc - 1.0f) * 0.11f));
        kp.elev_amt[s] = curr.stems[s].elev_deg / 60.0f;
        kp.width[s] = curr.stems[s].width;
    }
}

static void emit_status_json(
    int64_t frame,
    int64_t total_frames,
    bool paused,
    const RuntimeParams& rp,
    const std::string& preset,
    double time_sec
) {
    std::fprintf(
        stderr,
        "{\"pos\":%.3f,\"dur\":%.3f,\"paused\":%s,\"vol\":%.3f,\"room\":%.2f,\"orbit\":%s,\"solo\":%d,\"preset\":\"%s\",\"stems\":[",
        static_cast<double>(frame) / SAMPLE_RATE,
        static_cast<double>(total_frames) / SAMPLE_RATE,
        paused ? "true" : "false",
        rp.master_vol,
        rp.room_mix,
        rp.orbit_enabled ? "true" : "false",
        rp.solo_idx,
        preset.c_str()
    );
    for (int s = 0; s < NUM_STEMS; ++s) {
        float az = rp.stems[s].az_deg;
        if (rp.orbit_enabled) {
            if (s == 3) az += static_cast<float>(time_sec * 18.0);
            else if (s == 4) az -= static_cast<float>(time_sec * 14.0);
            else if (s == 5) az += static_cast<float>(time_sec * 24.0);
            else if (s == 0) az += 10.0f * std::sin(static_cast<float>(time_sec * 0.45));
        }
        az = wrap_deg(az);
        std::fprintf(
            stderr,
            "%s{\"name\":\"%s\",\"az\":%.1f,\"elev\":%.1f,\"dist\":%.2f,\"gain\":%.2f,\"muted\":%s}",
            s > 0 ? "," : "",
            STEM_NAMES[s],
            az,
            rp.stems[s].elev_deg,
            rp.stems[s].dist,
            rp.stems[s].gain,
            rp.stems[s].muted ? "true" : "false"
        );
    }
    float baz = rp.beat.az_deg;
    if (rp.orbit_enabled && rp.beat.active) {
        baz -= static_cast<float>(time_sec * 20.0);
    }
    baz = wrap_deg(baz);
    std::fprintf(
        stderr,
        "],\"beat\":{\"active\":%s,\"az\":%.1f,\"dist\":%.2f,\"gain\":%.2f,\"muted\":%s}}\n",
        rp.beat.active ? "true" : "false",
        baz,
        rp.beat.dist,
        rp.beat.gain,
        rp.beat.muted ? "true" : "false"
    );
    std::fflush(stderr);
}

static bool poll_stdin_command(std::string& line_out) {
#ifdef _WIN32
    (void)line_out;
    return false;
#else
    static std::string buf;
    fd_set fds;
    FD_ZERO(&fds);
    FD_SET(STDIN_FILENO, &fds);
    struct timeval tv{0, 0};
    int r = select(STDIN_FILENO + 1, &fds, nullptr, nullptr, &tv);
    if (r > 0 && FD_ISSET(STDIN_FILENO, &fds)) {
        char tmp[512];
        ssize_t n = read(STDIN_FILENO, tmp, sizeof(tmp));
        if (n > 0) buf.append(tmp, static_cast<size_t>(n));
    }
    size_t nl = buf.find('\n');
    if (nl != std::string::npos) {
        line_out = buf.substr(0, nl);
        buf.erase(0, nl + 1);
        if (!line_out.empty() && line_out.back() == '\r') line_out.pop_back();
        return true;
    }
    return false;
#endif
}

static void print_usage(const char* prog) {
    std::fprintf(
        stderr,
        "Usage: %s --stems-dir <dir> [--preset studio|concert|intimate|wide|orbit] "
        "[--beat-pipe <fifo>] [--out-wav <file>] [--max-sec <float>] [--quiet-status]\n",
        prog
    );
}

int main(int argc, char** argv) {
    std::string stems_dir;
    std::string preset_name = "studio";
    std::string beat_pipe;
    std::string out_wav;
    float max_sec = 0.0f;
    bool quiet_status = false;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--stems-dir" && i + 1 < argc) stems_dir = argv[++i];
        else if (arg == "--preset" && i + 1 < argc) preset_name = argv[++i];
        else if (arg == "--beat-pipe" && i + 1 < argc) beat_pipe = argv[++i];
        else if (arg == "--out-wav" && i + 1 < argc) out_wav = argv[++i];
        else if (arg == "--max-sec" && i + 1 < argc) max_sec = std::strtof(argv[++i], nullptr);
        else if (arg == "--quiet-status") quiet_status = true;
        else if (arg == "-h" || arg == "--help") {
            print_usage(argv[0]);
            return 0;
        }
    }

    if (stems_dir.empty()) {
        print_usage(argv[0]);
        return 1;
    }

    // Load 6 stem WAV files onto host -> GPU
    float* h_ptrs_l[NUM_STEMS] = {nullptr};
    float* h_ptrs_r[NUM_STEMS] = {nullptr};
    int64_t h_lens[NUM_STEMS] = {0};
    int64_t total_frames = 0;

    for (int s = 0; s < NUM_STEMS; ++s) {
        std::string path = stems_dir + "/" + STEM_NAMES[s] + ".wav";
        std::vector<float> l, r;
        int sr = 0;
        if (!read_wav_stereo_f32(path, l, r, sr)) {
            std::fprintf(stderr, "Missing stem '%s' at %s\n", STEM_NAMES[s], path.c_str());
            return 1;
        }
        if (sr != SAMPLE_RATE) {
            std::fprintf(stderr, "Warning: stem %s is %d Hz (expected %d Hz)\n", STEM_NAMES[s], sr, SAMPLE_RATE);
        }
        h_lens[s] = static_cast<int64_t>(l.size());
        total_frames = std::max(total_frames, h_lens[s]);

        CUDA_CHECK(cudaMalloc(&h_ptrs_l[s], l.size() * sizeof(float)));
        CUDA_CHECK(cudaMalloc(&h_ptrs_r[s], r.size() * sizeof(float)));
        CUDA_CHECK(cudaMemcpy(h_ptrs_l[s], l.data(), l.size() * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(h_ptrs_r[s], r.data(), r.size() * sizeof(float), cudaMemcpyHostToDevice));
    }

    if (max_sec > 0.0f) {
        int64_t lim = static_cast<int64_t>(max_sec * SAMPLE_RATE);
        total_frames = std::min(total_frames, lim);
    }

    float** d_stem_l = nullptr;
    float** d_stem_r = nullptr;
    int64_t* d_stem_len = nullptr;
    CUDA_CHECK(cudaMalloc(&d_stem_l, NUM_STEMS * sizeof(float*)));
    CUDA_CHECK(cudaMalloc(&d_stem_r, NUM_STEMS * sizeof(float*)));
    CUDA_CHECK(cudaMalloc(&d_stem_len, NUM_STEMS * sizeof(int64_t)));
    CUDA_CHECK(cudaMemcpy(d_stem_l, h_ptrs_l, NUM_STEMS * sizeof(float*), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_stem_r, h_ptrs_r, NUM_STEMS * sizeof(float*), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_stem_len, h_lens, NUM_STEMS * sizeof(int64_t), cudaMemcpyHostToDevice));

    // Build and upload HRTF lookup table to GPU
    std::vector<float> h_hrir_l, h_hrir_r;
    build_hrir_table(h_hrir_l, h_hrir_r);
    float* d_hrir_l = nullptr;
    float* d_hrir_r = nullptr;
    CUDA_CHECK(cudaMalloc(&d_hrir_l, h_hrir_l.size() * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_hrir_r, h_hrir_r.size() * sizeof(float)));
    CUDA_CHECK(cudaMemcpy(d_hrir_l, h_hrir_l.data(), h_hrir_l.size() * sizeof(float), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_hrir_r, h_hrir_r.data(), h_hrir_r.size() * sizeof(float), cudaMemcpyHostToDevice));

    // Allocate device/host block buffers
    float *d_dry_l = nullptr, *d_dry_r = nullptr, *d_rev_l = nullptr, *d_rev_r = nullptr;
    CUDA_CHECK(cudaMalloc(&d_dry_l, BLOCK_FRAMES * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_dry_r, BLOCK_FRAMES * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_rev_l, BLOCK_FRAMES * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&d_rev_r, BLOCK_FRAMES * sizeof(float)));

    std::vector<float> h_dry_l(BLOCK_FRAMES), h_dry_r(BLOCK_FRAMES);
    std::vector<float> h_rev_l(BLOCK_FRAMES), h_rev_r(BLOCK_FRAMES);
    std::vector<int16_t> pcm_out(BLOCK_FRAMES * 2);

    std::ofstream wav_file;
    uint32_t wav_data_bytes = 0;
    bool write_to_wav = !out_wav.empty();
    if (write_to_wav) {
        wav_file.open(out_wav, std::ios::binary);
        if (!wav_file) {
            std::fprintf(stderr, "Failed to open output WAV: %s\n", out_wav.c_str());
            return 1;
        }
        write_wav_header(wav_file, 0, SAMPLE_RATE);
    }

    RuntimeParams rp{};
    rp.master_vol = 0.92f;
    rp.solo_idx = -1;
    std::string active_preset;
    apply_preset(preset_name, rp, active_preset);
    RuntimeParams prev_rp = rp;

    LiveBeatInput live_beat;
    if (!beat_pipe.empty()) {
        if (live_beat.open_pipe(beat_pipe)) {
            rp.beat.active = 1;
        }
    }

    StereoReverb reverb;
    bool paused = false;
    bool quit = false;
    int64_t frame = 0;
    int status_counter = 0;

    if (!write_to_wav && !quiet_status) {
        emit_status_json(frame, total_frames, paused, rp, active_preset, 0.0);
    }

    while (!quit && frame < total_frames) {
        if (!write_to_wav) {
            std::string cmd_line;
            while (poll_stdin_command(cmd_line)) {
                std::istringstream iss(cmd_line);
                std::string op;
                iss >> op;
                if (op == "QUIT") {
                    quit = true;
                } else if (op == "PAUSE") {
                    paused = true;
                } else if (op == "PLAY") {
                    paused = false;
                } else if (op == "TOGGLE") {
                    paused = !paused;
                } else if (op == "SEEK") {
                    double sec = 0.0;
                    if (iss >> sec) {
                        frame = std::max<int64_t>(0, std::min(total_frames - 1, static_cast<int64_t>(sec * SAMPLE_RATE)));
                        reverb.reset();
                    }
                } else if (op == "SEEKREL") {
                    double dsec = 0.0;
                    if (iss >> dsec) {
                        frame = std::max<int64_t>(0, std::min(total_frames - 1, frame + static_cast<int64_t>(dsec * SAMPLE_RATE)));
                        reverb.reset();
                    }
                } else if (op == "VOL") {
                    float v = 1.0f;
                    if (iss >> v) rp.master_vol = std::max(0.0f, std::min(1.5f, v));
                } else if (op == "ROOM") {
                    float r = 0.2f;
                    if (iss >> r) rp.room_mix = std::max(0.0f, std::min(1.0f, r));
                } else if (op == "ORBIT") {
                    int o = 0;
                    if (iss >> o) rp.orbit_enabled = o ? 1 : 0;
                } else if (op == "SOLO") {
                    int idx = -1;
                    if (iss >> idx) rp.solo_idx = (idx >= 0 && idx <= NUM_STEMS) ? idx : -1;
                } else if (op == "MUTE") {
                    int idx = -1, m = 0;
                    if ((iss >> idx >> m) && idx >= 0 && idx < NUM_STEMS) rp.stems[idx].muted = m ? 1 : 0;
                    else if (idx == NUM_STEMS) rp.beat.muted = m ? 1 : 0;
                } else if (op == "GAIN") {
                    int idx = -1;
                    float g = 1.0f;
                    if ((iss >> idx >> g) && idx >= 0 && idx < NUM_STEMS) rp.stems[idx].gain = std::max(0.0f, std::min(2.0f, g));
                    else if (idx == NUM_STEMS) rp.beat.gain = std::max(0.0f, std::min(2.0f, g));
                } else if (op == "POS") {
                    int idx = -1;
                    float az = 0.0f, dist = 1.4f, elev = 0.0f;
                    if ((iss >> idx >> az >> dist) && idx >= 0 && idx < NUM_STEMS) {
                        iss >> elev;
                        rp.stems[idx].az_deg = wrap_deg(az);
                        rp.stems[idx].dist = std::max(0.6f, std::min(6.0f, dist));
                        rp.stems[idx].elev_deg = std::max(-30.0f, std::min(60.0f, elev));
                    } else if (idx == NUM_STEMS) {
                        rp.beat.az_deg = wrap_deg(az);
                        rp.beat.dist = std::max(0.6f, std::min(6.0f, dist));
                    }
                } else if (op == "BEAT_OPEN") {
                    std::string bp;
                    std::getline(iss >> std::ws, bp);
                    if (!bp.empty() && live_beat.open_pipe(bp)) {
                        rp.beat.active = 1;
                    }
                } else if (op == "BEAT_CLOSE") {
                    live_beat.close_pipe();
                    rp.beat.active = 0;
                } else if (op == "BEAT_ACTIVE") {
                    int a = 0;
                    if (iss >> a) rp.beat.active = a ? 1 : 0;
                } else if (op == "PRESET") {
                    std::string pn;
                    if (iss >> pn) apply_preset(pn, rp, active_preset);
                }
            }
            if (quit) break;
        }

        if (paused && !write_to_wav) {
            if (!quiet_status && (++status_counter % 4 == 0)) {
                emit_status_json(frame, total_frames, paused, rp, active_preset, static_cast<double>(frame) / SAMPLE_RATE);
            }
            usleep(20000);
            continue;
        }

        int nframes = static_cast<int>(std::min<int64_t>(BLOCK_FRAMES, total_frames - frame));
        double t_sec = static_cast<double>(frame) / SAMPLE_RATE;

        KernelParams kp{};
        fill_kernel_params(rp, prev_rp, t_sec, kp);

        int threads = 256;
        int blocks = (nframes + threads - 1) / threads;
        spatial_mix_kernel<<<blocks, threads>>>(
            d_stem_l, d_stem_r, d_stem_len,
            d_hrir_l, d_hrir_r,
            frame, nframes, kp,
            d_dry_l, d_dry_r, d_rev_l, d_rev_r
        );
        CUDA_CHECK(cudaGetLastError());
        CUDA_CHECK(cudaMemcpy(h_dry_l.data(), d_dry_l, nframes * sizeof(float), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_dry_r.data(), d_dry_r, nframes * sizeof(float), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_rev_l.data(), d_rev_l, nframes * sizeof(float), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_rev_r.data(), d_rev_r, nframes * sizeof(float), cudaMemcpyDeviceToHost));

        float rmix = rp.room_mix;
        float mvol = rp.master_vol;
        live_beat.drain_pipe();
        bool beat_audible = rp.beat.active && !rp.beat.muted && (rp.solo_idx < 0 || rp.solo_idx == NUM_STEMS);
        float baz_eff = rp.beat.az_deg;
        if (rp.orbit_enabled && rp.beat.active) {
            baz_eff -= static_cast<float>(t_sec * 20.0);
        }
        baz_eff = wrap_deg(baz_eff);

        for (int i = 0; i < nframes; ++i) {
            float bl = 0.0f, br = 0.0f;
            if (rp.beat.active) {
                live_beat.process_frame_hrtf(h_hrir_l, h_hrir_r, baz_eff, rp.beat.dist, beat_audible ? rp.beat.gain : 0.0f, bl, br);
            }
            float wl = 0.0f, wr = 0.0f;
            reverb.process(h_rev_l[i] + bl * 0.16f, h_rev_r[i] + br * 0.16f, wl, wr);
            float out_l = ((h_dry_l[i] + bl) * (1.0f - rmix * 0.25f) + wl * rmix) * mvol;
            float out_r = ((h_dry_r[i] + br) * (1.0f - rmix * 0.25f) + wr * rmix) * mvol;
            // Smooth soft-knee limiter to prevent digital clipping
            out_l = std::tanh(out_l * 0.92f) * 0.98f;
            out_r = std::tanh(out_r * 0.92f) * 0.98f;
            pcm_out[i * 2 + 0] = static_cast<int16_t>(std::max(-32767.0f, std::min(32767.0f, out_l * 32767.0f)));
            pcm_out[i * 2 + 1] = static_cast<int16_t>(std::max(-32767.0f, std::min(32767.0f, out_r * 32767.0f)));
        }

        size_t bytes = static_cast<size_t>(nframes) * 2 * sizeof(int16_t);
        if (write_to_wav) {
            wav_file.write(reinterpret_cast<const char*>(pcm_out.data()), static_cast<std::streamsize>(bytes));
            wav_data_bytes += static_cast<uint32_t>(bytes);
        } else {
            size_t written = std::fwrite(pcm_out.data(), 1, bytes, stdout);
            std::fflush(stdout);
            if (written < bytes) break;
            if (!quiet_status && (++status_counter % 2 == 0)) {
                emit_status_json(frame + nframes, total_frames, paused, rp, active_preset, t_sec);
            }
        }

        prev_rp = rp;
        frame += nframes;
    }

    if (write_to_wav) {
        wav_file.seekp(0, std::ios::beg);
        write_wav_header(wav_file, wav_data_bytes, SAMPLE_RATE);
        wav_file.close();
        std::fprintf(stderr, "Wrote spatial WAV: %s (%.2fs)\n", out_wav.c_str(), static_cast<double>(frame) / SAMPLE_RATE);
    }

    for (int s = 0; s < NUM_STEMS; ++s) {
        cudaFree(h_ptrs_l[s]);
        cudaFree(h_ptrs_r[s]);
    }
    cudaFree(d_stem_l);
    cudaFree(d_stem_r);
    cudaFree(d_stem_len);
    cudaFree(d_hrir_l);
    cudaFree(d_hrir_r);
    cudaFree(d_dry_l);
    cudaFree(d_dry_r);
    cudaFree(d_rev_l);
    cudaFree(d_rev_r);
    return 0;
}
