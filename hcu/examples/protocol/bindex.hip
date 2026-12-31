// Isolate the B prefetch descriptor used by gfx938 W16A16.
// All possible test addresses, including the disabled final prefetch,
// point inside a tagged allocation. No invalid pointers are used.
#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
using U = uint32_t;
using Pair = U __attribute__((ext_vector_type(2)));
using Quad = U __attribute__((ext_vector_type(4)));
constexpr U guard=64, threads=512, slots=4, words=threads*slots*4;
constexpr U allocated=4*1024*1024;
__global__ void __launch_bounds__(threads) fetch(const U* data, U* out, U gen, U limit) {
    const U t=threadIdx.x, wave=t/64, l=t%64;
    const auto addr=reinterpret_cast<uintptr_t>(data+guard-4+32*gen);
    Quad desc{U(addr),U(addr>>32)|0x50000000u,limit,0x20000u};
    #pragma unroll
    for (U s=0;s<slots;++s) {
        Pair idx{2*(l%16+32*wave+16*(s/2)),16+16*(l/16)+64*(s%2)};
        Quad value;
        asm volatile("buffer_load_dwordx4 %0, %1, %2, 0 idxen offen\n\t"
                     "s_waitcnt vmcnt(0)" : "=&v"(value) : "v"(idx),"s"(desc) : "memory");
        reinterpret_cast<Quad*>(out+guard)[s*threads+t]=value;
    }
    return;
}
#define HIP(expr) do {auto err=(expr); if(err!=hipSuccess){ \
    std::fprintf(stderr,"%s %s\n",#expr,hipGetErrorString(err)); return 2;}} while(0)
int main() {
    if(!std::getenv("HIP_VISIBLE_DEVICES")) return 2;
    int count=0;
    HIP(hipGetDeviceCount(&count));
    if(count!=1) return 2;
    hipDeviceProp_t dev{};
    HIP(hipGetDeviceProperties(&dev,0));
    if(std::strncmp(dev.gcnArchName,"gfx938",6) || dev.warpSize!=64) return 2;
    hipFuncAttributes attr{};
    HIP(hipFuncGetAttributes(&attr,reinterpret_cast<const void*>(fetch)));
    if(attr.maxThreadsPerBlock < int(threads) || dev.maxThreadsPerBlock < int(threads)) return 2;
    std::printf("arch=gfx938 threads=%u wave=%d bound=%d\n",threads,dev.warpSize,attr.maxThreadsPerBlock);
    std::vector<U> tags(allocated), check(allocated), got(words+2*guard);
    for(U i=0;i<allocated;++i) tags[i]=0x40000000u+i;
    U *in,*out;
    HIP(hipMalloc(&in,4*tags.size()));
    HIP(hipMalloc(&out,4*got.size()));
    HIP(hipMemcpy(in,tags.data(),4*tags.size(),hipMemcpyHostToDevice));
    U bad=0;
    for(U gen : {0u,1u,63u,64u}) for(U limit : {0u,1u,255u,256u,257u,510u,511u,512u,5632u}) {
        HIP(hipMemset(out,0xa5,4*got.size()));
        fetch<<<1,threads>>>(in,out,gen,limit);
        HIP(hipGetLastError()); HIP(hipDeviceSynchronize());
        HIP(hipMemcpy(got.data(),out,4*got.size(),hipMemcpyDeviceToHost));
        U errors=0,zeros=0,unbounded=0;
        for(U j=0;j<got.size();++j) {
            if(j<guard || j>=guard+words) { if(got[j]!=0xa5a5a5a5u) return 3; continue; }
            // Independent inverse map. Each row contributes 32 words,
            // distributed over two 4-DWORD bursts and four lane groups.
            U z=j-guard,t=z/4%threads,s=z/4/threads;
            U row=(t/64)*32+(s>=2?16:0)+(t&15);
            U col=(s&1)*16+((t/16)&3)*4+(z&3);
            U source=guard+2048*row+32*gen+col;
            U raw=tags.at(source);
            U expected=2*row<limit?raw:0u;
            zeros+=got[j]==0;
            unbounded+=got[j]!=raw;
            if(got[j]!=expected) {
                if(errors++==0) std::fprintf(stderr,"g=%u limit=%u row=%u col=%u got=%08x expected=%08x\n",
                                               gen,limit,row,col,got[j],expected);
            }
        }
        std::printf("g=%u limit=%u words=%u zero=%u mismatch=%u unbounded=%u\n",
                    gen,limit,words,zeros,errors,unbounded);
        bad+=errors;
    }
    HIP(hipMemcpy(check.data(),in,4*tags.size(),hipMemcpyDeviceToHost));
    if(check!=tags) return 3;
    HIP(hipFree(in)); HIP(hipFree(out));
    std::printf("guards=ok inputs=ok mismatch=%u\n",bad);
    return bad!=0;
}
