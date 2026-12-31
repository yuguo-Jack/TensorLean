// The contiguous W16A16 kernel sets M0[18:17] = producer wave.
// Test each of the 4 codes in every 1 KiB region of two 32 KiB pages.
// Independent reads in a different wave inspect every dword.
#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
using U = uint32_t;
using V = U __attribute__((ext_vector_type(4)));
constexpr U blocks=8, rounds=8, words=blocks*rounds*16384;

__global__ void stream(const U* x, U* out, U phase) {
    U t=threadIdx.x, b=blockIdx.x;
    auto a=reinterpret_cast<uintptr_t>(x+b*rounds*16384);
    V desc{U(a),U(a>>32),rounds*65536,0x20000};
    U w=__builtin_amdgcn_readfirstlane(t>>6);
    U m=(w<<10) | (((w+phase)&3)<<17);
    U peer=((t+64)&192)|((t+13)&63);
    #pragma unroll 1
    for(U r=0;r<rounds;r++){
        #pragma unroll 1
        for(U j=0;j<16;j++){
            U p=65536*r+4096*j+16*t;
            U q=4096*j+16*peer;
            V v;
            asm volatile("s_waitcnt vmcnt(0) lgkmcnt(0)\n\t"
                "s_mov_b32 m0, %2\n\t"
                "buffer_load_dwordx4 %3, %1, 0 offen lds\n\t"
                "s_waitcnt vmcnt(0)\n\ts_mov_b32 m0, -1\n\ts_barrier\n\t"
                "ds_read_b128 %0, %4\n\ts_waitcnt lgkmcnt(0)\n\ts_barrier"
                : "=&v"(v) : "s"(desc),"s"(m+4096*j),"v"(p),"v"(q) : "memory","m0");
            reinterpret_cast<V*>(out+16384*(b*rounds+r)+1024*j)[t]=v;
        }
    }
    return;
}
#define HIP(expr) do { auto err=(expr); if(err!=hipSuccess) { \
    std::fprintf(stderr,"%s %s\n", #expr,hipGetErrorString(err)); return 2; }} while(0)
int main(){
    if(!std::getenv("HIP_VISIBLE_DEVICES")) return 2;
    int count=0;
    HIP(hipGetDeviceCount(&count));
    if(count!=1) return 2;
    hipDeviceProp_t dev{};
    HIP(hipGetDeviceProperties(&dev,0));
    if(std::strncmp(dev.gcnArchName,"gfx938",6)||dev.warpSize!=64) return 2;
    std::vector<U> x(words+32), y(words+32);
    U *a,*b;
    HIP(hipMalloc(&a,4*x.size()));
    HIP(hipMalloc(&b,4*y.size()));
    int bad=0;
    for(U pass=0;pass<4;pass++){
        for(U i=0;i<x.size();i++) x[i]=(i*0x9e3779b9u)^(pass*0x1234567u);
        HIP(hipMemcpy(a,x.data(),4*x.size(),hipMemcpyHostToDevice));

        HIP(hipMemset(b,0xa5,4*y.size()));
        stream<<<blocks,256,65536>>>(a+16,b+16,pass);
        HIP(hipGetLastError());
        HIP(hipDeviceSynchronize());
        HIP(hipMemcpy(y.data(),b,4*y.size(),hipMemcpyDeviceToHost));
        U errors[4]={}, direct[4]={};
        for(U i=0;i<y.size();i++){
            if(i<16||i>=16+words){if(y[i]!=0xa5a5a5a5u) return 3;continue;}
            U j=i-16, t=j/4%256;
            U peer=((t+64)&192)|((t+13)&63);
            U code=((peer>>6)+pass)&3;
            U source=(peer&192)|((peer-2*code)&63);
            if(y[i]!=x[i-4*t+4*source]) errors[code]++;
            if(y[i]!=x[i-4*t+4*peer]) direct[code]++;
        }
        for(U k=0;k<4;k++){
            std::printf("phase=%u rotation=%u words=%u mismatches=%u linear=%u\n",
                         pass,k,words/4,errors[k],direct[k]);
            bad+=errors[k]!=0||direct[k]!=(k?words/4:0);
        }
        HIP(hipMemcpy(y.data(),a,4*y.size(),hipMemcpyDeviceToHost));
        if(x!=y) return 3;
    }
    HIP(hipFree(a)); HIP(hipFree(b));
    return bad!=0;
}
