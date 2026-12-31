// gfx938: compare the two packed FMA lanes and scalar mul, then exp2.
// Probe a masked score with finite, exactly zero max correction.
#include <hip/hip_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#define CHECK(x) do { if ((x) != hipSuccess) return 2; } while (0)
using W = uint32_t;
using P = uint64_t;
#ifndef GAP
#define GAP 0
#endif
#if GAP == 0
#define DELAY ""
#elif GAP == 1
#define DELAY "s_nop 0\n\t"
#elif GAP == 4
#define DELAY "s_nop 3\n\t"
#else
#error unsupported delay
#endif
__global__ void mask_scale(W* out, const W* raw, P bias) {
    W i = threadIdx.x;
    W scale = raw[i%8], masked = 0xff800000u;
    P pair = P(scale) | (P(raw[(i+1)%8]) << 32);
    P scores = P(masked)*0x100000001ull;
    using F = float __attribute__((ext_vector_type(2)));
    W prod, p, q, lo, hi;
    auto y = __builtin_elementwise_fma(__builtin_bit_cast(F,scores),
                                      __builtin_bit_cast(F,pair),
                                      __builtin_bit_cast(F,bias));
    P fused = __builtin_bit_cast(P,y);
    // Same packed encoding as the archived forward kernel. DTK's
    // textual assembler does not accept explicit op_sel_hi on gfx938.
    // Use fixed, declared scratch registers and check the disassembly.
    asm volatile("v_mov_b32 v2, %2\n\t"
                 "v_mov_b32 v3, %2\n\t"
                 "v_mov_b32 v4, %3\n\t"
                 "v_mov_b32 v5, %4\n\t"
                 "v_mov_b32 v6, 0\n\t"
                 "v_mov_b32 v7, 0\n\t"
                 ".long 0xd3934008,0x1c1a0902\n\t"
                 "v_mov_b32 %0, v8\n\t"
                 "v_mov_b32 %1, v9"
                 : "=v"(lo), "=v"(hi) : "v"(masked), "v"(scale), "v"(W(pair>>32))
                 : "v2","v3","v4","v5","v6","v7","v8","v9");
    asm volatile("v_mul_f32_e32 %0, %3, %4\n\t"
                 DELAY
                 "v_exp_f32_e32 %1, %0\n\t"
                 "v_exp_f32_e32 %2, %5\n\t"
                 : "=&v"(prod), "=&v"(p), "=&v"(q) : "v"(masked), "v"(scale), "v"(lo));
#ifdef PLANAR
    volatile W *dst = out;
    dst[i] = prod;
    dst[i+64] = W(fused);
    dst[i+128] = W(fused>>32);
    dst[i+192] = p;
    dst[i+256] = q;
    dst[i+320] = lo;
    dst[i+384] = hi;
#else
    out[i*7] = prod;
    out[i*7+1] = W(fused);
    out[i*7+2] = W(fused>>32);
    out[i*7+3] = p;
    out[i*7+4] = q;
    out[i*7+5] = lo;
    out[i*7+6] = hi;
#endif
    return;
}

int main() {
    if (!getenv("HIP_VISIBLE_DEVICES")) return 2;
    int n;
    CHECK(hipGetDeviceCount(&n));
    if (n!=1) return 2;
    hipDeviceProp_t prop{};
    CHECK(hipGetDeviceProperties(&prop,0));
    if (std::strncmp(prop.gcnArchName,"gfx938",6)) return 2;
    W scales[8]={0x3f800000,0xbf800000,0,0x80000000,1,0x80000001,0x00800000,0x80800000};
    W *in,*out;
    W y[448];
    CHECK(hipMalloc(&in,sizeof scales));
    CHECK(hipMalloc(&out,sizeof y));
    CHECK(hipMemcpy(in,scales,sizeof scales,hipMemcpyHostToDevice));
    CHECK(hipMemset(out,0xa5,sizeof y));
    mask_scale<<<1,64>>>(out,in,0);
    CHECK(hipGetLastError());
    CHECK(hipDeviceSynchronize());
    CHECK(hipMemcpy(y,out,sizeof y,hipMemcpyDeviceToHost));
#ifdef PLANAR
    W copy[448];
    std::memcpy(copy, y, sizeof y);
    for (int i=0;i<64;++i)
        for (int j=0;j<7;++j) y[i*7+j]=copy[i+64*j];
#endif
    int bad=0;
    for (int i=0;i<64;++i) {
        if (std::memcmp(y+i*7,y+(i%8)*7,7*sizeof(W))) {
            fprintf(stderr,"lane %d differs\n",i);
            bad++;
        }
    }
    for (int i=0;i<(bad?64:8);++i) {
        printf("%08x %08x %08x %08x %08x %08x %08x %08x\n",
            scales[i%8],y[i*7],y[i*7+1],y[i*7+2],y[i*7+3],y[i*7+4],y[i*7+5],y[i*7+6]);
    }
    CHECK(hipFree(in));
    CHECK(hipFree(out));
    return bad ? 3 : 0;
}
