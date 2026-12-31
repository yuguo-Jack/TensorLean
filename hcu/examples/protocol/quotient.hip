// Probe the unsigned reciprocal quotient projection at PCs 104..112,
// 120..128 and 203..212 in the public 256x256x64 BF16 kernel.
#include <hip/hip_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using U = uint32_t;
struct Trial { U numerator, divisor; };
struct Result { U flag, estimate, rem; };

// The public CO reads only the first lane of a uniform wave. Keep the
// operand classes and register reuse of its quotient path, and compare
// them against lane-varying controls. Gap is after the first conversion.
template<int mode>
__global__ void sample(const Trial *in, Result *out, U count) {
    const U i = mode < 2 ? blockIdx.x*64+threadIdx.x : blockIdx.x;
    if (i >= count) return;
    const auto a = in[i].numerator, d = in[i].divisor;
    U inv, q, r;
    if constexpr (mode < 2) {
#define VARY(gap) asm volatile( \
        "v_cvt_f32_u32_e32 %0, %4\n\t" gap \
        "v_rcp_iflag_f32_e32 %0, %0\n\t" \
        "v_cvt_f32_u32_e32 %2, %3\n\t" \
        "v_mul_f32_e32 %1, %0, %2\n\t" \
        "v_cvt_u32_f32_e32 %1, %1\n\t" \
        "v_mul_u32_u24_e32 %2, %1, %4\n\t" \
        "v_sub_u32_e32 %2, %3, %2" \
        : "=&v"(inv), "=&v"(q), "=&v"(r) : "v"(a), "v"(d))
        if constexpr (mode == 0) VARY("");
        else VARY("s_nop 3\n\t");
#undef VARY
    } else if constexpr (mode == 4) {
        // Whole wave only. CMPX partitions lanes, the MOV restores
        // all 64 before both scalar reads, matching PCs 203..215.
        U x, y, first, rest;
        asm volatile(
            "v_cvt_f32_u32_e32 %0, %5\n\t"
            "v_rcp_iflag_f32_e32 %0, %0\n\t"
            "v_cvt_f32_u32_e32 %1, %4\n\t"
            "v_mul_f32_e32 %0, %0, %1\n\t"
            "v_cvt_u32_f32_e32 %0, %0\n\t"
            "v_mul_u32_u24_e64 %1, %0, %5\n\t"
            "v_sub_u32_e32 %1, %4, %1\n\t"
            "v_cmpx_eq_u32_e64 exec, %1, %5\n\t"
            "v_add_u32_e32 %0, 1, %0\n\t"
            "v_mov_b32_e32 %1, 0\n\t"
            "s_mov_b64 exec, -1\n\t"
            "v_readfirstlane_b32 %2, %0\n\t"
            "v_readfirstlane_b32 %3, %1"
            : "=&v"(x),"=&v"(y),"=&s"(first),"=&s"(rest) : "s"(a),"s"(d));
        inv = __ballot(x != first || y != rest) != 0;
        if (threadIdx.x != 0) return;
        q = first;
        r = rest;
    } else if constexpr (mode == 5) {
        U x, y, z, t, first;
        asm volatile(
            "v_mov_b32_e32 %0, 0x100\n\t"
            "v_mov_b32_e32 %1, %5\n\t"
            "v_cvt_f32_u32_e32 %2, %0\n\t"
            "v_rcp_iflag_f32_e32 %2, %2\n\t"
            "v_cvt_f32_u32_e32 %3, %1\n\t"
            "v_mul_f32_e32 %2, %2, %3\n\t"
            "v_cvt_u32_f32_e32 %2, %2\n\t"
            "v_mul_u32_u24_e32 %3, %2, %0\n\t"
            "v_sub_u32_e32 %3, %1, %3\n\t"
            "v_cmp_ne_u32_e64 vcc, %3, 0\n\t"
            "v_addc_co_u32_e64 %2, vcc, %2, 0, vcc\n\t"
            "v_readfirstlane_b32 %4, %2"
            : "=&v"(x),"=&v"(y),"=&v"(z),"=&v"(t),"=&s"(first) : "s"(a) : "vcc");
        inv = __ballot(z != first) != 0;
        if (threadIdx.x != 0) return;
        q = first;
        r = a%256;
    } else {
        // 64 threads per group. Both operands are uniform. Extract
        // the raw quotient before the masked correction in the CO.
#define UNIFORM(gap) asm volatile( \
        "v_cvt_f32_u32_e32 %0, %3\n\t" gap \
        "v_rcp_iflag_f32_e32 %0, %0\n\t" \
        "v_cvt_f32_u32_e32 %1, %2\n\t" \
        "v_mul_f32_e32 %0, %0, %1\n\t" \
        "v_cvt_u32_f32_e32 %0, %0\n\t" \
        "v_mul_u32_u24_e64 %1, %0, %3\n\t" \
        "v_sub_u32_e32 %1, %2, %1" \
        : "=&v"(q),"=&v"(r) : "s"(a),"s"(d))
        if constexpr (mode == 2) UNIFORM("");
        else UNIFORM("s_nop 3\n\t");
#undef UNIFORM
        inv = 0;
        const U first = __builtin_amdgcn_readfirstlane(q);
        const U rest = __builtin_amdgcn_readfirstlane(r);
        // Record any lane disagreement separately from first-lane errors.
        inv = __ballot(q != first || r != rest) != 0;
        if (threadIdx.x != 0) return;
        q = first;
        r = rest;
    }
    out[i] = {inv,q,r};
}

#define HIP(expr) do { auto err=(expr); if(err!=hipSuccess) { \
    std::fprintf(stderr,"%s %s\n", #expr,hipGetErrorString(err)); return 2; }} while(0)
int main() {
    if (!std::getenv("HIP_VISIBLE_DEVICES")) return 2;
    int count=0;
    HIP(hipGetDeviceCount(&count));
    if (count!=1) return 2;
    hipDeviceProp_t dev{};
    HIP(hipGetDeviceProperties(&dev,0));
    if (std::strncmp(dev.gcnArchName,"gfx938",6) || dev.warpSize!=64) return 2;
    std::vector<Trial> xs;
    // All last-stripe numerators and all divisors, including full stripes.
    for(U d=1;d<=8;d++) for(U a=0;a<16*d;a++) xs.push_back({a,d});
    // Every x-grid numerator through 128 row tiles and around powers of 2.
    for (U m=1;m<=4097;m++) {
        if (m>128 && (m&(m-1)) && ((m-1)&(m-2)) && ((m+1)&m)) continue;
        xs.push_back({m*256,256});
        for(U b=0;b<16*m;b++){
            xs.push_back({b,16*m});
            xs.push_back({b,16});
        }
    }
    Trial *a;
    Result *b;
    std::vector<Result> ys(xs.size());
    HIP(hipMalloc(&a,sizeof(Trial)*xs.size()));
    HIP(hipMalloc(&b,sizeof(Result)*ys.size()));
    HIP(hipMemcpy(a,xs.data(),sizeof(Trial)*xs.size(),hipMemcpyHostToDevice));
    int status = 0;
    for (int mode=0; mode<6; ++mode) {
        HIP(hipMemset(b,0xff,sizeof(Result)*ys.size()));
        U n=U(xs.size());
        if (mode==0) sample<0><<<(n+63)/64,64>>>(a,b,n);
        if (mode==1) sample<1><<<(n+63)/64,64>>>(a,b,n);
        if (mode==2) sample<2><<<n,64>>>(a,b,n);
        if (mode==3) sample<3><<<n,64>>>(a,b,n);
        if (mode==4) sample<4><<<n,64>>>(a,b,n);
        if (mode==5) sample<5><<<n,64>>>(a,b,n);
        HIP(hipGetLastError());
        HIP(hipDeviceSynchronize());
        HIP(hipMemcpy(ys.data(),b,sizeof(Result)*ys.size(),hipMemcpyDeviceToHost));
        U bad=0, adjusted=0, first=0, split=0, stripes=0;
        for (size_t i=0;i<xs.size();i++){
            const auto [num,d] = xs[i];
            const auto [flag,q,r] = ys[i];
            const uint64_t product = uint64_t(q)*d;
            const bool correct = r==d;
            const U finalQ = q + correct, finalR = correct ? 0 : r;
            const bool mismatch = mode==5 ? q!=(num+255)/256 :
                mode==4 ? (q!=num/d || r!=num%d) :
                (product>num || num>product+d || product+r!=num ||
                 finalQ!=num/d || finalR!=num%d);
            if (mismatch){
                if (bad<2) std::printf("mode=%d i=%zu a=%u d=%u flag=%08x q=%u r=%u\n",
                                      mode,i,num,d,flag,q,r);
                bad++;
                first += (mode>=2 || i%64==0);
                stripes += i<576;
            }
            adjusted+=mode<4 && correct;
            split+=mode>=2 && flag!=0;
        }
        std::printf("mode=%d trials=%zu adjusted=%u bad=%u first_bad=%u stripe_bad=%u split=%u\n",
                    mode,xs.size(),adjusted,bad,first,stripes,split);
        if (mode>=2 && bad) status=1;
    }
    HIP(hipFree(a));
    HIP(hipFree(b));
    return status;
}
