#include <hip/hip_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <vector>

#define HIP(call) do { hipError_t err = (call); if (err != hipSuccess) { \
    fprintf(stderr, "%s failed: %s\n", #call, hipGetErrorString(err)); return 2; \
} } while (0)

static uint32_t bits(float x) {
    uint32_t b;
    std::memcpy(&b, &x, sizeof b);
    return b;
}
static float bf(uint16_t x) {
    uint32_t b = uint32_t(x) << 16;
    float f;
    std::memcpy(&f, &b, sizeof f);
    return f;
}

#include "scan.hpp"

int main(int argc, char **argv) {
    if ((argc != 2 && (argc != 3 || std::strcmp(argv[2],"scan"))) || !getenv("HIP_VISIBLE_DEVICES")) return 2;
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
    HIP(hipModuleGetFunction(&func, module, "tile"));
    constexpr int len = 32*16;
    std::vector<uint16_t> a(len), b(len), check(len);
    std::vector<float> output(1026);
    uint16_t *x, *y;
    float *base;
    HIP(hipMalloc(&x, len*2));
    HIP(hipMalloc(&y, len*2));
    HIP(hipMalloc(&base, output.size()*4));
    if (argc == 3) {
        int rc=scan(func,x,y,base);
        HIP(hipFree(x));
        HIP(hipFree(y));
        HIP(hipFree(base));
        HIP(hipModuleUnload(module));
        return rc;
    }
    float *d = base+1;
    uint32_t rng = 1789;
    auto random = [&]() {
        rng = 1664525u*rng + 1013904223u;
        return int((rng >> 16) % 31) - 15;
    };
    // After the exact tests, record raw responses to cancellation, a
    // subnormal input, infinities and a NaN. No fast-math CPU oracle.
    const uint16_t probes[][3] = {
        {0x4c00, 0x3f80, 0xcc00}, {0x4c00, 0xcc00, 0x3f80},
        {0x0001, 0, 0}, {0x8001, 0, 0}, {0x7f80, 0, 0},
        {0xff80, 0x7f80, 0}, {0x7fc1, 0, 0}, {0x8000, 0x8000, 0x8000},
    };
    for (unsigned seed = 0; seed < 32 + sizeof(probes)/sizeof(*probes); ++seed) {
        for (int i = 0; i < len; ++i) {
            int u = random(), v = random();
            if (seed < 16) u = i%16 == seed ? i/16 - 16 : 0;
            a[i] = bits(float(u)) >> 16;
            b[i] = bits(float(v)) >> 16;
            if (seed >= 32) {
                a[i] = i%16 < 3 ? probes[seed-32][i%16] : 0;
                b[i] = 0x3f80;
            }
        }
        HIP(hipMemcpy(x, a.data(), len*2, hipMemcpyHostToDevice));
        HIP(hipMemcpy(y, b.data(), len*2, hipMemcpyHostToDevice));
        HIP(hipMemset(base, 0xff, output.size()*4));
        void *args[] = {&x, &y, &d};
        HIP(hipModuleLaunchKernel(func, 1,1,1, 256,1,1, 0, nullptr, args, nullptr));
        HIP(hipDeviceSynchronize());
        HIP(hipMemcpy(output.data(), base, output.size()*4, hipMemcpyDeviceToHost));
        HIP(hipMemcpy(check.data(), x, len*2, hipMemcpyDeviceToHost));
        if (check != a) return 3;
        HIP(hipMemcpy(check.data(), y, len*2, hipMemcpyDeviceToHost));
        if (check != b || bits(output.front()) != ~0u || bits(output.back()) != ~0u) return 3;
        for (int j = 0; j < 32; ++j) for (int i = 0; i < 32; ++i) {
            float got = output[1+i+32*j];
            if (seed >= 32) {
                if (bits(got) != bits(output[1])) return 4;
                continue;
            }
            int want = 0;
            for (int k = 0; k < 16; ++k)
                want += int(bf(a[16*i+k])) * int(bf(b[16*j+k]));
            if (got != want) {
                fprintf(stderr, "seed=%u i=%d j=%d got=%g want=%d\n", seed,i,j,got,want);
                return 1;
            }
        }
        if (seed >= 32)
            printf("A=%04x,%04x,%04x D=%08x\n", a[0],a[1],a[2],bits(output[1]));
    }
    printf("bus=%s exact=32x1024 uniform=8x1024 source=ok guards=ok\n",bus);
    HIP(hipFree(x));
    HIP(hipFree(y));
    HIP(hipFree(base));
    HIP(hipModuleUnload(module));
}
