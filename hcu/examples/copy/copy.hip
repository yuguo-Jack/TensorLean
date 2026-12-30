// Use full waves. Allocate both buffers for the entire block, including masked lanes.
#include <hip/hip_runtime.h>

#ifndef LIMIT
#define LIMIT 33
#endif

extern "C" __global__ void copy_words(const unsigned *__restrict__ x,
                                      unsigned *__restrict__ y) {
    unsigned i = threadIdx.x;
    if (i < LIMIT)
        y[i] = x[i];
    return;
}
