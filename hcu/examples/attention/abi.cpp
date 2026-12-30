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
struct Tensor {
    uint64_t ptr, row, head;
};
Tensor outputs[4]{};

template <typename T> T read_field(const void *arg, unsigned offset) {
    T value;
    std::memcpy(&value, static_cast<const unsigned char *>(arg) + offset, sizeof(T));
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
        const auto *arg = launch.args[0];
        const auto g = launch.numBlocks;
        const auto b = launch.dimBlocks;
        std::lock_guard<std::mutex> guard(lock);
        auto *row = observed[i];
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
        if (i == 0) outputs[0] = tensor(0x70, 0x88, 0x90);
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
        for (unsigned i = 0; i < 4; i++) wanted[i] = symbols[i];
    }
    return roctracer_enable_op_callback(ACTIVITY_DOMAIN_HIP_API,
        HIP_API_ID_hipLaunchKernel, observe, nullptr);
}
extern "C" int end_probe(unsigned *out) {
    auto status = roctracer_disable_op_callback(ACTIVITY_DOMAIN_HIP_API,
        HIP_API_ID_hipLaunchKernel);
    std::lock_guard<std::mutex> guard(lock);
    std::memcpy(out, observed, sizeof(observed));
    return status;
}

// Return only predicates on addresses, never device addresses. Call after
// end_probe and only for the pinned non-varlen [128,2,64] BF16 dispatch.
extern "C" unsigned output_layout() {
    std::lock_guard<std::mutex> guard(lock);
    unsigned flags = 0;
    for (unsigned i = 0; i < 4; ++i) {
        const auto &t = outputs[i];
        if (t.row == 128) flags |= 1u << i;
        if (t.head == 64) flags |= 1u << (4+i);
        if (!t.ptr || t.ptr % 4 || t.ptr > UINT64_MAX - 32767) continue;
        flags |= 1u << (8+i);
        bool separate = true;
        for (unsigned j = 0; j < i; ++j) {
            auto p = outputs[j].ptr;
            if ((p < t.ptr ? t.ptr - p : p - t.ptr) < 32768) separate = false;
        }
        if (separate) flags |= 1u << (12+i);
    }
    return flags;
}
