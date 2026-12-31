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
struct Result { U reciprocal, estimate, rem; };

__global__ void estimate(const Trial *in, Result *out, U count) {
    U i = blockDim.x*blockIdx.x + threadIdx.x;
    if (i >= count) return;
    auto t = in[i];
    U inv, q, tmp;
    asm volatile(
        "v_cvt_f32_u32_e32 %0, %4\n\t"
        "v_rcp_iflag_f32_e32 %0, %0\n\t"
        "v_cvt_f32_u32_e32 %2, %3\n\t"
        "v_mul_f32_e32 %1, %0, %2\n\t"
        "v_cvt_u32_f32_e32 %1, %1\n\t"
        "v_mul_u32_u24_e32 %2, %1, %4\n\t"
        "v_sub_u32_e32 %2, %3, %2"
        : "=&v"(inv), "=&v"(q), "=&v"(tmp)
        : "v"(t.numerator), "v"(t.divisor));
    out[i] = {inv,q,tmp};
    return;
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
    HIP(hipMemset(b,0xff,sizeof(Result)*ys.size()));
    estimate<<<(xs.size()+255)/256,256>>>(a,b,U(xs.size()));
    HIP(hipGetLastError());
    HIP(hipDeviceSynchronize());
    HIP(hipMemcpy(ys.data(),b,sizeof(Result)*ys.size(),hipMemcpyDeviceToHost));
    HIP(hipFree(a));
    HIP(hipFree(b));
    U bad=0, adjusted=0;
    for(size_t i=0;i<xs.size();i++){
        const auto [num,d] = xs[i];
        const auto [inv,q,r] = ys[i];
        const uint64_t product = uint64_t(q)*d;
        const bool correct = r==d;
        const U finalQ = q + correct, finalR = correct ? 0 : r;
        if(product>num || num>product+d || product+r!=num || finalQ!=num/d || finalR!=num%d){
            if (bad<8) std::printf("a=%u d=%u inv=%08x q=%u r=%u\n",num,d,inv,q,r);
            ++bad;
        }
        adjusted+=correct;
    }
    std::printf("trials=%zu adjusted=%u bad=%u\n",xs.size(),adjusted,bad);
    return bad!=0;
}
