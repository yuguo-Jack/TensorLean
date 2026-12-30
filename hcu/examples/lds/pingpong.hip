// Exactly one block of 128 threads. The main loop publishes one generation
// while the second wave consumes the previous generation from the other slot.
#include <hip/hip_runtime.h>

extern "C" __global__ void pingpong(const unsigned *x, unsigned *y, unsigned rounds) {
    __shared__ unsigned cells[2][64];
    const unsigned t = threadIdx.x, lane = t & 63;
    const unsigned owner = (lane+1) & 63;
#pragma unroll 1
    for (unsigned g = 0; g < rounds; ++g) {
        if (t < 64) {
            cells[g & 1][lane] = x[64*g+lane];
        } else if (g > 0) {
            y[64*(g-1)+lane] = cells[(g-1) & 1][owner];
        }
        __syncthreads();
    }
    if (t >= 64 && rounds > 0)
        y[64*(rounds-1)+lane] = cells[(rounds-1) & 1][owner];
    return;
}
