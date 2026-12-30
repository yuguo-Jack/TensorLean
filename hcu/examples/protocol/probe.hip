// gfx938-only differential probes. All 4 waves take every barrier together.
// The DS-only test changes exactly the drain before the workgroup barrier.
#include <hip/hip_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using U = uint32_t;
using V = U __attribute__((ext_vector_type(4)));
constexpr unsigned BLOCKS = 32, THREADS = 256, ROUNDS = 32;
#define HIP(expr) do { auto err=(expr); if (err!=hipSuccess) { \
    std::fprintf(stderr,"%s: %s\n", #expr, hipGetErrorString(err)); return 2; } } while(0)

__device__ inline V resource(const U* p, U size, U mode=0) {
    uintptr_t a = reinterpret_cast<uintptr_t>(p);
    return V{U(a), U(a>>32)|mode, size, 0x20000};
}

template<bool Direct, bool Drain>
__global__ void publish(const U* x, V* out) {
    const U t = threadIdx.x, b = blockIdx.x;
    const U peer = ((t+64)&192) | ((t+13)&63);
    const auto desc = resource(x+b*ROUNDS*1024, ROUNDS*4096+16, 0x41000000);
    #pragma unroll 1
    for (U r=0;r<ROUNDS;r++) {
        const U tile = (r%2)*16384 + (r/2%4)*4096;
        const U src = 4096*r+16*((t*17+29)&255);
        const U self = tile+16*t, other = tile+16*peer;
        if constexpr (Direct) {
            U m = __builtin_amdgcn_readfirstlane(self & ~1023u);
            asm volatile("s_mov_b32 m0, %0\n\t"
                         "s_nop 0\n\t"
                         "buffer_load_dwordx4 %1, %2, 0 offen lds\n\t"
                         "s_waitcnt vmcnt(0)\n\t"
                         "s_mov_b32 m0, -1\n\t"
                         "s_barrier" :: "s"(m),"v"(src),"s"(desc) : "memory","m0");
        } else {
            const V data = reinterpret_cast<const V*>(x+b*ROUNDS*1024)[src/16];
            asm volatile("s_waitcnt vmcnt(0)\n\tds_write_b128 %0, %1"
                         :: "v"(self),"v"(data) : "memory");
            if constexpr (Drain)
                asm volatile("s_waitcnt lgkmcnt(0)" ::: "memory");
            asm volatile("s_waitcnt vmcnt(0)\n\ts_barrier" ::: "memory");
        }
        V got;
        asm volatile("ds_read_b128 %0, %1\n\t"
                     "s_waitcnt lgkmcnt(0)\n\t"
                     "s_barrier" : "=&v"(got) : "v"(other) : "memory");
        out[(b*ROUNDS+r)*256+t]=got;
    }
}

// Keep results in explicitly clobbered VGPRs so no compiler-generated
// memory operation can slip between the partial wait and its consumers.
#define STR1(x) #x
#define STR(x) STR1(x)
#define LOAD(lo,hi,off) "buffer_load_dwordx4 v[" STR(lo) ":" STR(hi) "], %0, %1, 0 offen offset:" STR(off) "\n\t"
#define STORE(lo,hi,off) "buffer_store_dwordx4 v[" STR(lo) ":" STR(hi) "], %0, %2, 0 offen offset:" STR(off) "\n\t"
#define GROUPS(OP) OP(16,19,0) OP(20,23,256) OP(24,27,512) OP(28,31,768) \
    OP(32,35,1024) OP(36,39,1280) OP(40,43,1536) OP(44,47,1792) \
    OP(48,51,2048) OP(52,55,2304) OP(56,59,2560) OP(60,63,2816) \
    OP(64,67,3072) OP(68,71,3328) OP(72,75,3584) OP(76,79,3840)
#define XOR(i) "v_xor_b32_e32 v" STR(i) ", -1, v" STR(i) "\n\t"
#define REG(i) "v" STR(i)
#define A(X) X(16) X(17) X(18) X(19) X(20) X(21) X(22) X(23) X(24) X(25) X(26) X(27) X(28) X(29) X(30) X(31)
#define B(X) X(32) X(33) X(34) X(35) X(36) X(37) X(38) X(39) X(40) X(41) X(42) X(43) X(44) X(45) X(46) X(47)
#define C(X) X(48) X(49) X(50) X(51) X(52) X(53) X(54) X(55) X(56) X(57) X(58) X(59) X(60) X(61) X(62) X(63)
#define D(X) X(64) X(65) X(66) X(67) X(68) X(69) X(70) X(71) X(72) X(73) X(74) X(75) X(76) X(77) X(78) X(79)
#define CLOBBER(i) , REG(i)
template<bool Full, bool Small=false>
__global__ void waits(const U* x, U* out) {
    U off = (blockIdx.x*256+threadIdx.x)*4096;
    // Compare identical addresses with the descriptor bits of small_m.
    auto in = resource(x,1u<<31, Small ? 0x40800000u : 0u);
    auto dst = resource(out,BLOCKS*256*4096);
#define TEST(first,second,third) \
    asm volatile("s_waitcnt vmcnt(0)\n\t" GROUPS(LOAD) \
        "s_waitcnt vmcnt(" STR(first) ")\n\t" A(XOR) \
        "s_waitcnt vmcnt(" STR(second) ")\n\t" B(XOR) \
        "s_waitcnt vmcnt(" STR(third) ")\n\t" C(XOR) \
        "s_waitcnt vmcnt(0)\n\t" D(XOR) GROUPS(STORE) "s_waitcnt vmcnt(0)" \
        :: "v"(off),"s"(in),"s"(dst) : "memory" A(CLOBBER) B(CLOBBER) C(CLOBBER) D(CLOBBER))
    if constexpr (Full) { TEST(0,0,0); }
    else { TEST(12,8,4); }
}

constexpr U words = BLOCKS*THREADS*1024;
constexpr U marker = 0xa5a5a5a5;
int main() {
    if(!std::getenv("HIP_VISIBLE_DEVICES"))return 2;
    int count=0;
    HIP(hipGetDeviceCount(&count));
    if(count!=1)return 2;
    hipDeviceProp_t p{};
    HIP(hipGetDeviceProperties(&p,0));
    if(std::strncmp(p.gcnArchName,"gfx938",6) || p.warpSize!=64)return 2;
    std::vector<U> x(words+32), y(words+32);
    U *a,*b;
    HIP(hipMalloc(&a,4*x.size()));
    HIP(hipMalloc(&b,4*x.size()));
    int failures=0;
    for(U pass=0;pass<4;pass++) {
        for(U i=0;i<x.size();i++)x[i]=(i*0x9e3779b9u) ^ (pass*0x1234567u);
        HIP(hipMemcpy(a,x.data(),4*x.size(),hipMemcpyHostToDevice));
        for(U mode=0;mode<6;mode++) {
            HIP(hipMemset(b,0xa5,4*x.size()));
            V* dst = reinterpret_cast<V*>(b+16);
            if(mode==0)publish<false,true><<<BLOCKS,256,32768>>>(a+16,dst);
            if(mode==1)publish<false,false><<<BLOCKS,256,32768>>>(a+16,dst);
            if(mode==2)publish<true,false><<<BLOCKS,256,32768>>>(a+16,dst);
            if(mode==3)waits<true><<<BLOCKS,256>>>(a+16,b+16);
            if(mode==4)waits<false><<<BLOCKS,256>>>(a+16,b+16);
            if(mode==5)waits<true,true><<<BLOCKS,256>>>(a+16,b+16);
            HIP(hipGetLastError());
            HIP(hipDeviceSynchronize());
            HIP(hipMemcpy(y.data(),b,4*y.size(),hipMemcpyDeviceToHost));
            U bad=0, checked=0;
            for(U i=0;i<y.size();i++) {
                U want=marker,j=i-16;
                if(mode<3 && j<BLOCKS*ROUNDS*1024) {
                    U t=j/4%256;
                    U peer=64*((t/64+1)%4)+(t%64+13)%64;
                    want=x[16+j/1024*1024+4*((peer*17+29)%256)+j%4];
                    checked++;
                } else if(mode>=3 && j<words && j%64<4) {
                    want=~x[i];
                    checked++;
                }
                if(y[i]!=want) {
                    if(!bad)std::printf("first %u %08x %08x\n",i,y[i],want);
                    bad++;
                }
            }
            failures+=bad!=0;
            std::printf("pass=%u mode=%u checked=%u bad=%u\n",pass,mode,checked,bad);
        }
        HIP(hipMemcpy(y.data(),a,4*y.size(),hipMemcpyDeviceToHost));
        if(x!=y)return 3;
    }
    HIP(hipFree(a));
    HIP(hipFree(b));
    return failures!=0;
}
