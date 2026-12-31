// Observe only the four explicitly registered launches in our own test process.
#include <roctracer/roctracer.h>
#include <hip/hip_runtime.h>
#include <hip/amd_detail/hip_prof_str.h>
#include <cstdint>
#include <cstring>
#include <mutex>
#include <string>

namespace {
std::string wanted[4];
std::mutex lock;
unsigned observed[4][12]{};
unsigned count{};
hipStream_t first_stream{};
bool ordered{}, shared_stream{};
struct Tensor {
    uint64_t ptr, row, head;
};
Tensor outputs[4]{};
Tensor inputs[4][4]{};
unsigned fields[4][4]{};
uint64_t statistics[4][2]{};
unsigned dot_abi{}, dot_width{}, dot_pitch{};

// The 896-byte device-side causal forward segment includes hidden
// arguments. Only its 640-byte by-value prefix exists at HIP API entry.
struct Argument {
    const unsigned char *data;
    unsigned size;
};
bool invalid_field{};
unsigned forward_flags{}, zero_window{}, normalization{}, stat_inputs{};
unsigned gains[4]{};

template <typename T> T read_field(Argument arg, unsigned offset) {
    if (offset > arg.size || sizeof(T) > arg.size-offset) {
        invalid_field = true;
        return T{};
    }
    T value;
    std::memcpy(&value, arg.data + offset, sizeof(T));
    return value;
}

void observe(uint32_t domain, uint32_t id, const void *payload, void *) {
    if (domain != ACTIVITY_DOMAIN_HIP_API || id != HIP_API_ID_hipLaunchKernel || !payload) return;
    const auto &call = *static_cast<const hip_api_data_t *>(payload);
    if (call.phase != ACTIVITY_API_PHASE_ENTER) return;
    const auto &launch = call.args.hipLaunchKernel;
    const char *name = hipKernelNameRefByPtr(launch.function_address, launch.stream);
    if (!name || !launch.args || !launch.args[0]) return;
    for (unsigned i = 0; i < 4; i++) {
        if (wanted[i] != name) continue;
        const Argument arg{static_cast<const unsigned char *>(launch.args[0]),
                           i == 0 ? 640u : 816u};
        const auto g = launch.numBlocks;
        const auto b = launch.dimBlocks;
        std::lock_guard<std::mutex> guard(lock);
        auto *row = observed[i];
        if (count == 0) first_stream = launch.stream;
        ordered &= count == i;
        shared_stream &= first_stream == launch.stream;
        ++count;
        ++row[0];
        row[1] = g.x; row[2] = g.y; row[3] = g.z;
        row[4] = b.x; row[5] = b.y; row[6] = b.z;
        row[7] = read_field<uint32_t>(arg,0xb4);
        row[8] = read_field<uint32_t>(arg,0xb8);
        row[9] = read_field<uint64_t>(arg,0x138) == 0;
        row[10] = read_field<uint64_t>(arg,0x148) == 0;
        row[11] = read_field<uint64_t>(arg,0x158) == 0;
        auto tensor = [arg](unsigned ptr, unsigned row, unsigned head) {
            return Tensor{read_field<uint64_t>(arg,ptr),
                          read_field<uint64_t>(arg,row),
                          read_field<uint64_t>(arg,head)};
        };
        if (i != 1) {
            if (read_field<uint32_t>(arg,0x1d8)==0) zero_window |= 1u << i;
            for (unsigned j=0; j<3; ++j)
                inputs[i][j] = tensor(j*8, 0x30+j*8, 0x48+j*8);
            if (i >= 2) inputs[i][3] = tensor(0x280, 0x2c0, 0x2c8);
            statistics[i][0] = read_field<uint64_t>(arg,0xa0);
            if (i>=2) statistics[i][1] = read_field<uint64_t>(arg,0x318);
            fields[i][0] = read_field<uint32_t>(arg,0x68);
            fields[i][1] = read_field<uint32_t>(arg,0x228);
            fields[i][2] = read_field<uint32_t>(arg,0xc4);
            fields[i][3] = read_field<uint32_t>(arg,0xd4);
        }
        if (i == 2 || i == 3) {
            gains[i-2] = read_field<uint32_t>(arg,0xdc);
            gains[i] = read_field<uint32_t>(arg,0xd8);
            unsigned bits = (read_field<uint32_t>(arg,0x60) == 2)
                | ((fields[i][1] == 0) << 1)
                | ((fields[i][2] == 256) << 2)
                | ((row[7] == 129) << 3)
                | ((read_field<uint64_t>(arg,0x128) == 0) << 4)
                | ((g.x == (i == 2 ? 2u : 1u) && g.y == 2 && g.z == 1) << 5)
                | ((b.x == 256 && b.y == 1 && b.z == 1) << 6);
            stat_inputs |= bits << (7*(i-2));
        }
        if (i == 1) {
            inputs[1][0] = tensor(0x280, 0x2c0, 0x2c8);
            inputs[1][1] = tensor(0x70, 0x88, 0x90);
            statistics[1][1] = read_field<uint64_t>(arg,0x318);
            dot_width = read_field<uint32_t>(arg,0x238);
            dot_pitch = read_field<uint32_t>(arg,0xc4);
            dot_abi = (read_field<uint64_t>(arg,0x128)==0)
                    | ((read_field<uint32_t>(arg,0x228)==0)<<1)
                    | ((read_field<uint32_t>(arg,0x1c4)==0x3f800000u)<<3);
        }
        if (i == 0) {
            outputs[0] = tensor(0x70, 0x88, 0x90);
            const auto &o = outputs[0];
            // Check the grid through numBlocks. Byte 0x288 is supplied by
            // the runtime in the hidden segment, never by this host struct.
            // PC 5 loads s[62:63] for the comparison at 1427.
            // PC 14 supplies s49 for PC 1526. Compare the FP32 bits
            // for 1/sqrt(128) without recording any host pointer.
            normalization = (read_field<uint64_t>(arg,0x230)==0)
                | ((read_field<uint32_t>(arg,0xd8)==0x3db504f3u) << 1);
            forward_flags =
                (!read_field<uint64_t>(arg,0x128) && !read_field<uint64_t>(arg,0x130))
                | ((row[9] && row[10] && row[11]) << 1)
                | ((read_field<uint32_t>(arg,0x1d8)==0) << 2)
                | ((read_field<uint32_t>(arg,0x20c)&1) << 3)
                | ((read_field<uint32_t>(arg,0x228)==0) << 4)
                | ((g.x==2 && g.y==1 && g.z==3) << 5)
                | ((o.row==256 && o.head==128) << 6)
                | ((o.ptr && o.ptr%16==0 && o.ptr<=UINT64_MAX-66048) << 7);
        }
        if (i == 2) {
            outputs[1] = tensor(0x290, 0x2f0, 0x308);
            outputs[2] = tensor(0x298, 0x2f8, 0x310);
        }
        if (i == 3) outputs[3] = tensor(0x288, 0x2e8, 0x300);
    }
}
}

extern "C" int begin_probe(const char *const *symbols) {
    {
        std::lock_guard<std::mutex> guard(lock);
        std::memset(observed, 0, sizeof(observed));
        std::memset(outputs, 0, sizeof(outputs));
        std::memset(inputs, 0, sizeof(inputs));
        std::memset(fields, 0, sizeof(fields));
        std::memset(statistics, 0, sizeof(statistics));
        for (auto &word : gains) word = 0;
        count = forward_flags = zero_window = normalization = stat_inputs = 0;
        invalid_field = false;
        ordered = shared_stream = true;
        dot_abi = dot_width = dot_pitch = 0;
        for (unsigned i = 0; i < 4; i++) wanted[i] = symbols[i];
    }
    return roctracer_enable_op_callback(ACTIVITY_DOMAIN_HIP_API,
        HIP_API_ID_hipLaunchKernel, observe, nullptr);
}
extern "C" int end_probe(unsigned *out) {
    auto status = roctracer_disable_op_callback(ACTIVITY_DOMAIN_HIP_API,
        HIP_API_ID_hipLaunchKernel);
    std::lock_guard<std::mutex> guard(lock);
    if (invalid_field) return -1;
    std::memcpy(out, observed, sizeof(observed));
    return status;
}

// Record only validated shape fields and address predicates. The caller
// keeps the input tensors live for each individual dispatch.
extern "C" void input_layout(unsigned *out) {
    std::lock_guard<std::mutex> guard(lock);
    for (unsigned i : {0u,2u,3u}) {
        for (unsigned v : fields[i]) *out++ = v;
        unsigned stat = 0;
        for (unsigned j=0; j<2; ++j) {
            auto a = statistics[i][j];
            if (a && a%16==0 && a<=UINT64_MAX-1024) stat |= 1u << j;
        }
        if (i>=2) {
            auto l=statistics[i][0], d=statistics[i][1];
            if ((l < d ? d-l : l-d) >= 1024) stat |= 4;
            if (l == statistics[0][0]) stat |= 8;
        }
        *out++ = stat;
        for (unsigned j=0; j<4; ++j) {
            const auto &t = inputs[i][j];
            unsigned flag = (t.row==128) | ((t.head==64)<<1);
            if (t.ptr && t.ptr%16==0 && t.ptr<=UINT64_MAX-32768) flag |= 4;
            auto ptr = outputs[i==0 ? 0 : i==2 ? 1 : 3].ptr;
            if ((ptr<t.ptr ? t.ptr-ptr : ptr-t.ptr) >= 32768) flag |= 8;
            if (i==2) {
                ptr = outputs[2].ptr;
                if ((ptr<t.ptr ? t.ptr-ptr : ptr-t.ptr) >= 32768) flag |= 16;
            }
            *out++ = (i==0 && j==3) ? 0 : flag;
        }
    }
}

// Return only predicates on addresses, never device addresses. Call after
// end_probe on one of the two pinned BF16 dispatches.
static unsigned check_outputs(unsigned width, unsigned bytes) {
    std::lock_guard<std::mutex> guard(lock);
    unsigned flags = 0;
    for (unsigned i = 0; i < 4; ++i) {
        const auto &t = outputs[i];
        if (t.row == 2*width) flags |= 1u << i;
        if (t.head == width) flags |= 1u << (4+i);
        if (!t.ptr || t.ptr % 4 || t.ptr > UINT64_MAX - (bytes-1)) continue;
        flags |= 1u << (8+i);
        bool separate = true;
        for (unsigned j = 0; j < i; ++j) {
            auto p = outputs[j].ptr;
            if ((p < t.ptr ? t.ptr - p : p - t.ptr) < bytes) separate = false;
        }
        if (separate) flags |= 1u << (12+i);
    }
    return flags;
}

// Return only predicates, never addresses. These observations narrow the
// launch assumptions for the two BF16 instances of the dot proof.
static unsigned check_dot(unsigned width, unsigned pitch, unsigned input_bytes) {
    std::lock_guard<std::mutex> guard(lock);
    auto flags = dot_abi | ((dot_width==width)<<2) | ((dot_pitch==pitch)<<4);
    const auto delta = statistics[1][1];
    if (delta && delta % 16 == 0 && delta <= UINT64_MAX - 8*pitch &&
        delta == statistics[2][1] && delta == statistics[3][1]) flags |= 32;
    if (inputs[1][1].ptr && inputs[1][1].ptr == outputs[0].ptr) flags |= 64;
    if (inputs[1][0].ptr && inputs[1][0].ptr == inputs[2][3].ptr &&
        inputs[1][0].ptr == inputs[3][3].ptr) flags |= 128;
    for (unsigned j = 0; j < 2; ++j) {
        const auto &t = inputs[1][j];
        if (t.row == 2*width && t.head == width) flags |= 256u << j;
        if (t.ptr && t.ptr % 16 == 0 && t.ptr <= UINT64_MAX-input_bytes &&
            (delta < t.ptr ? t.ptr-delta >= 8*pitch : delta-t.ptr >= input_bytes))
            flags |= 1024u << j;
    }
    return flags;
}

extern "C" unsigned causal_stat_inputs() {
    std::lock_guard<std::mutex> guard(lock);
    return invalid_field || count != 4 ? 0 : stat_inputs;
}

// The causal forward kernel stores one FP32 LSE for each (head,row).
// Check that this exact byte interval survives the selected launches.
// These are host-side predicates, not a device pointer or allocation dump.
extern "C" unsigned causal_normalization() {
    std::lock_guard<std::mutex> guard(lock);
    return invalid_field || count != 4 ? 0 : normalization;
}

extern "C" unsigned causal_lse_layout() {
    std::lock_guard<std::mutex> guard(lock);
    if (invalid_field || count != 4) return 0;
    constexpr uint64_t size = 2*129*4;
    uint64_t a = statistics[0][0];
    if (!a || a%4 || a > UINT64_MAX-size) return 0;
    auto away = [a](uint64_t p, uint64_t bytes) {
        return p && p%4==0 && p<=UINT64_MAX-bytes &&
               (a < p ? p-a >= size : a-p >= bytes);
    };
    unsigned flags = 1;
    if (a == statistics[2][0] && a == statistics[3][0]) flags |= 2;
    if (fields[0][1] == 0 && observed[0][7] == 129) flags |= 4;
    if (away(statistics[1][1], 2*256*4) &&
        statistics[1][1] == statistics[2][1] && statistics[1][1] == statistics[3][1]) flags |= 8;
    for (unsigned i=0; i<4; ++i) {
        if (away(outputs[i].ptr, 66048)) flags |= 16u << i;
        const auto &v = i == 3 ? inputs[1][0] : inputs[0][i];
        if (v.row == 256 && v.head == 128 && away(v.ptr, 66048)) flags |= 256u << i;
    }
    return flags;
}

extern "C" unsigned causal_zero_window() {
    std::lock_guard<std::mutex> guard(lock);
    return invalid_field ? 0 : zero_window;
}

extern "C" unsigned causal_forward_layout() {
    std::lock_guard<std::mutex> guard(lock);
    return forward_flags;
}

extern "C" unsigned output_layout() { return check_outputs(64,32768); }
extern "C" unsigned causal_output_layout() { return check_outputs(128,66048); }
extern "C" unsigned dot_layout() { return check_dot(64, 128, 32768); }
extern "C" unsigned causal_dot_layout() { return check_dot(128, 256, 66048); }

// Compare only the four selected launches. The stream handle never
// leaves the callback library. Unrelated work is outside this check.
extern "C" unsigned sequence() {
    std::lock_guard<std::mutex> guard(lock);
    bool same = true;
    for (unsigned j=0; j<3; ++j)
        same &= inputs[0][j].ptr && inputs[0][j].ptr == inputs[2][j].ptr &&
                inputs[0][j].ptr == inputs[3][j].ptr;
    bool lse = statistics[0][0] && statistics[0][0] == statistics[2][0] &&
               statistics[0][0] == statistics[3][0];
    return (count == 4) | (ordered << 1) | (shared_stream << 2) | (same << 3) | (lse << 4);
}

extern "C" unsigned causal_gain(unsigned index) {
    std::lock_guard<std::mutex> guard(lock);
    return invalid_field || count != 4 || index >= 4 ? 0 : gains[index];
}
