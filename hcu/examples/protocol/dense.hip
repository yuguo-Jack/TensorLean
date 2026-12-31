// Two 4K and four 2K packets, 4 waves. Cross-wave consumption of
// every dword under the dense forward VM waits and a fully drained control.
#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
using U = uint32_t;
using V = U __attribute__((ext_vector_type(4)));
using D = U __attribute__((ext_vector_type(2)));
constexpr U blocks=32, rounds=16, words=blocks*rounds*4096;

template<bool Drain>
__global__ void stream(const U* x, U* out) {
    U t=threadIdx.x, b=blockIdx.x;
    auto a=reinterpret_cast<uintptr_t>(x+b*rounds*4096);
    V desc{U(a),U(a>>32)|0x41000000u,rounds*16384+16,0x20000};
    U m=__builtin_amdgcn_readfirstlane((t&192)*16);
    U n=__builtin_amdgcn_readfirstlane((t&192)*8)+8192;
    U other=((t+64)&192)|((t+13)&63);
    #pragma unroll 1
    for (U r=0;r<rounds;r++) {
        U p=16384*r+16*((17*t+29)&255);
        U q=16384*r+8192+8*((17*t+29)&255);
        V x0,x1;
        D x2,x3,x4,x5;
#define ISSUE(size, dst, src) \
        "s_mov_b32 m0, %" #dst "\n\t" \
        "buffer_load_dwordx" #size " %" #src ", %6, 0 offen lds\n\t"
#define TAKE(wait, reg, size, addr, off) \
        "s_waitcnt vmcnt(" #wait ")\n\ts_barrier\n\t" \
        "ds_read_b" #size " %" #reg ", %" #addr " offset:" #off "\n\t" \
        "s_waitcnt lgkmcnt(0)\n\t"
#define RUN(a,b,c,d,e) \
        asm volatile("s_waitcnt vmcnt(0)\n\ts_waitcnt lgkmcnt(0)\n\t" \
            ISSUE(4,7,13) ISSUE(4,8,14) ISSUE(2,9,15) ISSUE(2,10,16) \
            ISSUE(2,11,17) ISSUE(2,12,18) "s_mov_b32 m0, -1\n\t" \
            TAKE(a,0,128,19,0) TAKE(b,1,128,19,4096) \
            TAKE(c,2,64,20,8192) TAKE(d,3,64,20,10240) \
            TAKE(e,4,64,20,12288) TAKE(0,5,64,20,14336) "s_barrier" \
            : "=&v"(x0),"=&v"(x1),"=&v"(x2),"=&v"(x3),"=&v"(x4),"=&v"(x5) \
            : "s"(desc),"s"(m),"s"(m+4096),"s"(n),"s"(n+2048),"s"(n+4096), \
              "s"(n+6144),"v"(p),"v"(p+4096),"v"(q),"v"(q+2048),"v"(q+4096), \
              "v"(q+6144),"v"(16*other),"v"(8*other) : "memory","m0")
        if constexpr (Drain) { RUN(0,0,0,0,0); }
        else { RUN(5,4,3,2,1); }
        U* y=out+4096*(b*rounds+r);
        reinterpret_cast<V*>(y)[t]=x0;
        reinterpret_cast<V*>(y+1024)[t]=x1;
        reinterpret_cast<D*>(y+2048)[t]=x2;
        reinterpret_cast<D*>(y+2560)[t]=x3;
        reinterpret_cast<D*>(y+3072)[t]=x4;
        reinterpret_cast<D*>(y+3584)[t]=x5;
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
        for(U drain=0;drain<2;drain++){
            HIP(hipMemset(b,0xa5,4*y.size()));
            if(drain) stream<true><<<blocks,256,16384>>>(a+16,b+16);
            else stream<false><<<blocks,256,16384>>>(a+16,b+16);
            HIP(hipGetLastError());
            HIP(hipDeviceSynchronize());
            HIP(hipMemcpy(y.data(),b,4*y.size(),hipMemcpyDeviceToHost));
            U errors[6]={};
            for(U i=0;i<y.size();i++){
                if(i<16||i>=16+words){if(y[i]!=0xa5a5a5a5u) return 3;continue;}
                U j=i-16, w=j%4096<2048?4:2, t=j/w%256;
                U peer=((t+64)&192)|((t+13)&63);
                U expected=x[i-t*w+w*((peer*17+29)&255)];
                if(y[i]!=expected) errors[w==4?j/1024%2:2+j/512%4]++;
            }
            std::printf("pass=%u drain=%u words=%u bad=",pass,drain,words);
            for(U e:errors){bad+=e!=0;std::printf(" %u",e);}
            std::puts("");
        }
        HIP(hipMemcpy(y.data(),a,4*y.size(),hipMemcpyDeviceToHost));
        if(x!=y) return 3;
    }
    HIP(hipFree(a)); HIP(hipFree(b));
    return bad!=0;
}
