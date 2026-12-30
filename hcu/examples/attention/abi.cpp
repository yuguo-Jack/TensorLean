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
    }
}
}

extern "C" int begin_probe(const char *const *symbols) {
    for (unsigned i = 0; i < 4; i++) wanted[i] = symbols[i];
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
