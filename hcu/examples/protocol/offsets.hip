// Never dereference the addresses under test. Use unsigned arithmetic
// followed by bit-cast so the negative controls do not invoke signed UB.
#include <hip/hip_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using W = uint64_t;
using U = uint32_t;
constexpr unsigned lanes = 64;
struct Case { W base; U a, b, extra, length, stride; };
struct Trace { W narrow, wide, step, signedGuard, wideGuard; };

__global__ void offsets(const Case* in, Trace* out) {
    U t = threadIdx.x;
    Case c = in[t];
    U i = c.a * c.b + c.extra;
    W j = W(c.a) * c.b + c.extra;
    int s = __builtin_bit_cast(int, i);
    int step = __builtin_bit_cast(int, 0u - 128u * c.stride);
    out[t] = {c.base + 4 * W(s), c.base + 4 * j, W(step) * 2,
              W(int64_t(s) < int64_t(c.length)), W(j < c.length)};
    return;
}

#define CHECK(cmd) do { auto e = (cmd); if (e != hipSuccess) { \
    fprintf(stderr, "%s failed: %s\n", #cmd, hipGetErrorString(e)); return 1; } } while (0)
int main() {
    Case in[lanes];
    Trace out[lanes];
    for (U t = 0; t < lanes; ++t) {
        U stride = (1u << 24) - 32 + t;
        if (t < 16) in[t] = {32768,32768,65536,t*65472,65536,stride};
        else if (t < 32) in[t] = {17592186044416ull,2147483520u,1,97+t,128,stride};
        else if (t < 48) in[t] = {4096,2164802,992,32+(t-32)*4,2147483585u,stride};
        else in[t] = {24576,0,1,t-48,1,stride};
    }
    Case* a;
    Trace* b;
    CHECK(hipMalloc(&a,sizeof(in)));
    CHECK(hipMalloc(&b,sizeof(out)));
    CHECK(hipMemcpy(a,in,sizeof(in),hipMemcpyHostToDevice));
    hipLaunchKernelGGL(offsets,dim3(1),dim3(lanes),0,0,a,b);
    CHECK(hipGetLastError());
    CHECK(hipMemcpy(out,b,sizeof(out),hipMemcpyDeviceToHost));
    for (auto v : out)
        printf("%llu %llu %llu %llu %llu\n", (unsigned long long)v.narrow,
               (unsigned long long)v.wide, (unsigned long long)v.step,
               (unsigned long long)v.signedGuard, (unsigned long long)v.wideGuard);
    CHECK(hipFree(b));
    CHECK(hipFree(a));
}
