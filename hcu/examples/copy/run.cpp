// Load the exact unbundled object used by the offline check. Use only self-built objects.
#include <hip/hip_runtime.h>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <vector>

#define HIP(call) do { hipError_t err = (call); if (err != hipSuccess) { \
    fprintf(stderr, "%s failed: %s\n", #call, hipGetErrorString(err)); return 2; \
} } while (0)

template<int Block>
int run(const char *file, long n) {
    using Words = std::array<uint32_t, Block + 2>;

    std::ifstream stream(file, std::ios::binary);
    std::vector<char> data((std::istreambuf_iterator<char>(stream)), {});
    if (stream.bad() || data.size() < 64) return 2;
    int count = 0;
    HIP(hipGetDeviceCount(&count));
    if (count != 1) return 2;
    HIP(hipSetDevice(0));
    char bus[64] = {};
    HIP(hipDeviceGetPCIBusId(bus, sizeof(bus), 0));
    hipModule_t mod;
    hipFunction_t f;
    HIP(hipModuleLoadData(&mod, data.data()));
    HIP(hipModuleGetFunction(&f, mod, "copy_words"));
    uint32_t *xb, *yb;
    HIP(hipMalloc(&xb, sizeof(Words)));
    HIP(hipMalloc(&yb, sizeof(Words)));
    uint32_t *x = xb + 1, *y = yb + 1;
    void *args[] = {&x, &y};
    int mismatches = 0, first = -1;
    for (unsigned test = 0; test < 4; ++test) {
        Words in{}, initial{}, gotX{}, gotY{};
        for (unsigned j = 0; j < in.size(); ++j) {
            in[j] = test == 0 ? j : test == 1 ? 0u : test == 2 ? ~0u : 0x9e3779b9u * j;
            initial[j] = ~in[j];
        }
        HIP(hipMemcpy(xb, in.data(), sizeof(in), hipMemcpyHostToDevice));
        HIP(hipMemcpy(yb, initial.data(), sizeof(initial), hipMemcpyHostToDevice));
        HIP(hipModuleLaunchKernel(f, 1,1,1, Block,1,1, 0, nullptr, args, nullptr));
        HIP(hipDeviceSynchronize());
        HIP(hipMemcpy(gotX.data(), xb, sizeof(in), hipMemcpyDeviceToHost));
        HIP(hipMemcpy(gotY.data(), yb, sizeof(initial), hipMemcpyDeviceToHost));
        if (in != gotX || initial[0] != gotY[0] || initial.back() != gotY.back()) {
            fprintf(stderr, "Source or guard changed\n");
            return 3;
        }
        for (int i = 0; i < Block; ++i) {
            if (gotY[i+1] != (i < n ? in[i+1] : initial[i+1])) {
                if (!mismatches) first = i;
                ++mismatches;
            }
        }
    }
    printf("bus=%s entry=copy_words grid=1 block=%d expected=%ld cases=4 mismatches=%d first=%d guards=ok source=ok\n",
           bus, Block, n, mismatches, first);
    HIP(hipFree(xb));
    HIP(hipFree(yb));
    HIP(hipModuleUnload(mod));
    return mismatches ? 1 : 0;
}

int main(int argc, char **argv) {
    if (argc != 4 || !getenv("HIP_VISIBLE_DEVICES")) {
        fprintf(stderr, "Pin one idle device, then run probe FILE.co EXPECTED_LENGTH BLOCK_SIZE\n");
        return 2;
    }
    char *end = nullptr;
    long n = strtol(argv[2], &end, 10);
    if (*end || end == argv[2] || n < 0) return 2;
    long block = strtol(argv[3], &end, 10);
    if (*end || n > block) return 2;
    if (block == 64) return run<64>(argv[1], n);
    if (block == 128) return run<128>(argv[1], n);
    return 2;
}
