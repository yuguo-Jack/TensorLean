#include <hip/hip_runtime.h>

using Load = unsigned long long;
using Acc = float __attribute__((ext_vector_type(4)));

// Exactly one 256-thread block. A is row major, B and D column major.
// A and B contain little endian BF16 values, four per Load.
extern "C" __global__ void tile(const Load *a, const Load *b, float *d) {
    unsigned t = threadIdx.x;
    unsigned row = (t & 15) + (t & 64) / 4;
    unsigned col = (t & 15) + (t & 128) / 8;
    unsigned part = (t >> 4) & 3;
    Load x = a[4 * row + part];
    Load y = b[4 * col + part];
    Acc z = {};
    asm volatile("s_nop 0\n\ts_nop 0\n\t"
                 "v_mmac_f32_16x16x16_bf16 %0, %1, %2, %0\n\t"
                 "s_nop 0\n\ts_nop 0\n\ts_nop 0"
                 : "+v"(z) : "v"(x), "v"(y));
    for (unsigned i = 0; i < 4; ++i)
        d[row + 32 * ((t & 128) / 8 + part + 4*i)] = z[i];
    return;
}
