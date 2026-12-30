// One 64-lane wave per ordered pair of physical input slots.
// No matrix-layout formula is used to choose the destination.
#include <hip/hip_runtime.h>

using V4 = float __attribute__((ext_vector_type(4)));

extern "C" __global__ void basis(float *out) {
    unsigned lane = threadIdx.x;
    unsigned pair = blockIdx.x;
    unsigned aSlot = pair >> 8, bSlot = pair & 255;
    // +2 and +3 in one halfword of one lane per operand.
#ifdef TEST_F16
    constexpr unsigned long long three = 0x4200ull;
#else
    constexpr unsigned long long three = 0x4040ull;
#endif
    unsigned long long a = (aSlot / 4 == lane) ? 0x4000ull << (16*(aSlot % 4)) : 0;
    unsigned long long b = (bSlot / 4 == lane) ? three << (16*(bSlot % 4)) : 0;
    float base = 4*lane + 0.5f;
    V4 c = {base, base+1, base+2, base+3};
    // Inline assembly is opaque to the scheduler. Leave two wait states
    // between the last VALU input producer and the MMAC reader on gfx938.
    asm volatile("s_nop 0\n\t"
                 "s_nop 0\n\t"
#ifdef TEST_F16
                 "v_mmac_f32_16x16x16_f16 %0, %1, %2, %0"
#else
                 "v_mmac_f32_16x16x16_bf16 %0, %1, %2, %0"
#endif
                 : "+v"(c) : "v"(a), "v"(b));
    for (int j = 0; j < 4; ++j)
        out[pair*256 + lane*4 + j] = c[j];
    return;
}
