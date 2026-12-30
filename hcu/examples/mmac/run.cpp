// Print one observed output slot per input pair. -1 means no change.
#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <vector>

#define HIP(call) do { hipError_t err = (call); if (err != hipSuccess) { \
    fprintf(stderr, "%s failed: %s\n", #call, hipGetErrorString(err)); return 2; \
} } while (0)

int main(int argc, char **argv) {
    if (argc != 2 || !getenv("HIP_VISIBLE_DEVICES")) return 2;
    std::ifstream stream(argv[1], std::ios::binary);
    std::vector<char> data((std::istreambuf_iterator<char>(stream)), {});
    if (data.size() < 64 || stream.bad()) return 2;
    int count = 0;
    HIP(hipGetDeviceCount(&count));
    if (count != 1) return 2;
    HIP(hipSetDevice(0));
    char bus[64] = {};
    HIP(hipDeviceGetPCIBusId(bus, sizeof(bus), 0));
    hipModule_t module;
    hipFunction_t func;
    HIP(hipModuleLoadData(&module, data.data()));
    HIP(hipModuleGetFunction(&func, module, "basis"));
    constexpr unsigned slots = 256, pairs = slots * slots;
    std::vector<float> result(pairs * slots);
    size_t bytes = result.size() * sizeof(float);
    float *out;
    HIP(hipMalloc(&out, bytes));
    HIP(hipMemset(out, 0xff, bytes));  // unwritten cells fail the check
    void *args[] = {&out};
    HIP(hipModuleLaunchKernel(func, pairs,1,1, 64,1,1, 0, nullptr, args, nullptr));
    HIP(hipDeviceSynchronize());
    HIP(hipMemcpy(result.data(), out, bytes, hipMemcpyDeviceToHost));
    HIP(hipFree(out));
    HIP(hipModuleUnload(module));
    printf("a,b,d\n");
    int changed = 0;
    for (unsigned i = 0; i < pairs; ++i) {
        int hit = -1;
        for (unsigned j = 0; j < slots; ++j) {
            float got = result[i*slots+j];
            if (got == j+0.5f) continue;
            if (hit != -1 || got != j+6.5f) {
                fprintf(stderr, "unexpected delta pair=%u slot=%u got=%g previous=%d\n",
                        i, j, got, hit);
                return 1;
            }
            hit = static_cast<int>(j);
        }
        if (hit != -1) ++changed;
        printf("%u,%u,%d\n", i/slots, i%slots, hit);
    }
    fprintf(stderr, "bus=%s pairs=%u changed=%d checked=%zu\n", bus, pairs, changed, result.size());
    return 0;
}
