// Isolate the D128 KV two-pass block arithmetic and last-writer behavior.
// This is a litmus test. It does not instrument or run a modified vendor kernel.
#include <hip/hip_runtime.h>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>

using U = uint32_t;
constexpr U words = 129*2*64;
constexpr U guard = 32;
constexpr U trials = 128;

__global__ void visit(U *out, U *audit, U length, U run) {
    const U x = blockIdx.x, h = blockIdx.y, tid = threadIdx.x;
    U scratch, a, b, v, w, y, first, second, skip;
    // Preserve the two spill indices and the arithmetic dependencies.
    asm volatile(
        "s_lshl_b32 %6, %9, 6\n\t"
        "v_writelane_b32 %0, %10, 48\n\t"
        "v_writelane_b32 %0, %9, 50\n\t"
        "v_readlane_b32 %1, %0, 50\n\t"
        "v_readlane_b32 %2, %0, 48\n\t"
        "s_cmp_eq_u32 %1, -1\n\t"
        "s_cselect_b32 %8, 1, 0\n\t"
        "s_add_i32 %3, %2, 63\n\t"
        "s_ashr_i32 %4, %3, 31\n\t"
        "s_lshr_b32 %4, %4, 26\n\t"
        "s_add_i32 %3, %3, %4\n\t"
        "s_not_b32 %4, %1\n\t"
        "s_ashr_i32 %5, %3, 6\n\t"
        "s_add_i32 %5, %5, %4\n\t"
        "s_lshl_b32 %7, %5, 6"
        : "=&v"(scratch), "=&s"(a), "=&s"(b), "=&s"(v), "=&s"(w),
          "=&s"(y), "=&s"(first), "=&s"(second), "=&s"(skip)
        : "s"(x), "s"(length) : "scc");
    const bool bad = a != x || b != length || skip || first != 64*x || second != 64*(2-x);
    if (!(tid%64)) audit[run*16 + (2*h+x)*4 + tid/64] = bad;
    if (bad) return;
    const U row = 16*(tid/64)+tid%16, lane = tid/16%4;
    // Same work-item and byte offset in both passes on the middle tile.
    // Explicit stores, no software fence between the first and second pass.
    #pragma unroll
    for (U pass=0;pass<2;pass++) {
        const U i = (pass ? second : first)+row;
        if (i>=129) continue;
        #pragma unroll
        for (U k=0;k<16;k++) {
            const U j = 128*i+64*h+lane+4*k;
            U value = ((pass+1)<<24) | (run<<16) | j;
            asm volatile("global_store_dword %0, %1, off"
                         : : "v"(out+guard+run*words+j), "v"(value) : "memory");
        }
    }
}

#define HIP(expr) do { auto e = (expr); if (e!=hipSuccess) { \
    std::fprintf(stderr,"%s %s\n",#expr,hipGetErrorString(e)); return 2; }} while(0)

int main() {
    int n=0;
    if (!std::getenv("HIP_VISIBLE_DEVICES")) return 2;
    HIP(hipGetDeviceCount(&n));
    if (n!=1) return 2;
    hipDeviceProp_t dev{};
    HIP(hipGetDeviceProperties(&dev,0));
    if (std::strncmp(dev.gcnArchName,"gfx938",6) || dev.warpSize!=64) return 2;
    std::vector<U> out(words*trials+2*guard), audit(16*trials);
    U *d,*a;
    HIP(hipMalloc(&d,out.size()*sizeof(U)));
    HIP(hipMalloc(&a,audit.size()*sizeof(U)));
    HIP(hipMemset(d,0xff,out.size()*sizeof(U)));
    HIP(hipMemset(a,0xff,audit.size()*sizeof(U)));
    for (U run=0;run<trials;run++)
        visit<<<dim3(2,2),256>>>(d,a,129,run);
    HIP(hipGetLastError());
    HIP(hipDeviceSynchronize());
    HIP(hipMemcpy(out.data(),d,out.size()*sizeof(U),hipMemcpyDeviceToHost));
    HIP(hipMemcpy(audit.data(),a,audit.size()*sizeof(U),hipMemcpyDeviceToHost));
    U failed=0, middle=0, stale=0, bad=0, outside=0;
    for (auto x : audit) failed += x!=0;
    for (U i=0;i<guard;i++)
        outside += (out[i]!=UINT32_MAX) + (out[out.size()-1-i]!=UINT32_MAX);
    for (U run=0;run<trials;run++) for (U j=0;j<words;j++) {
        U i=j/128, x=out[guard+run*words+j];
        if (64<=i && i<128) { ++middle; stale += (x>>24)==1; }
        const U expected=((i<64?1u:2u)<<24) | (run<<16) | j;
        if (x!=expected) ++bad;
    }
    std::printf("trials=%u waves=%zu failed=%u words=%u bad=%u middle=%u stale=%u outside=%u\n",
                trials,audit.size(),failed,trials*words,bad,middle,stale,outside);
    HIP(hipFree(a));
    HIP(hipFree(d));
    return failed || bad || outside;
}
