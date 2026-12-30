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
    HIP(hipModuleGetFunction(&func, module, "pingpong"));
    constexpr unsigned capacity = 64*257;
    std::vector<unsigned> input(capacity), output(capacity+2), check(capacity);
    unsigned *x, *base;
    HIP(hipMalloc(&x, input.size()*sizeof(unsigned)));
    HIP(hipMalloc(&base, output.size()*sizeof(unsigned)));
    unsigned *y = base + 1;
    for (unsigned n : {0u, 1u, 2u, 3u, 4u, 5u, 7u, 8u, 9u, 17u, 257u}) {
        for (unsigned seed = 0; seed < 8; ++seed) {
            for (unsigned j = 0; j < capacity; ++j)
                input[j] = 0x10000000u | (seed << 25) | (n << 15) | j;
            HIP(hipMemcpy(x, input.data(), capacity*sizeof(unsigned), hipMemcpyHostToDevice));
            HIP(hipMemset(base, 0xff, output.size()*sizeof(unsigned)));
            void *args[] = {&x, &y, &n};
            HIP(hipModuleLaunchKernel(func, 1,1,1, 128,1,1, 0, nullptr, args, nullptr));
            HIP(hipDeviceSynchronize());
            HIP(hipMemcpy(output.data(), base, output.size()*sizeof(unsigned), hipMemcpyDeviceToHost));
            HIP(hipMemcpy(check.data(), x, capacity*sizeof(unsigned), hipMemcpyDeviceToHost));
            if (input != check || output.front() != ~0u || output.back() != ~0u) return 3;
            for (unsigned j = 0; j < capacity; ++j) {
                unsigned source = (j%64 == 63) ? j-63 : j+1;
                unsigned want = j < n*64 ? input[source] : ~0u;
                if (output[j+1] != want) {
                    fprintf(stderr, "rounds=%u seed=%u index=%u got=%x want=%x\n",
                            n, seed, j, output[j+1], want);
                    return 1;
                }
            }
        }
        printf("bus=%s rounds=%u patterns=8 source=ok guards=ok versions=ok\n", bus, n);
    }
    HIP(hipFree(x));
    HIP(hipFree(base));
    HIP(hipModuleUnload(module));
    return 0;
}
