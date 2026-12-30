#include <hip/hip_runtime.h>
using U2 = unsigned __attribute__((ext_vector_type(2)));
using U4 = unsigned __attribute__((ext_vector_type(4)));
using U8 = unsigned __attribute__((ext_vector_type(8)));

// One legal wait for the four explicit scalar requests. The outputs are
// disjoint per lane, and every returned dword is consumed.
extern "C" __global__ void scalar(const unsigned *x, unsigned *y) {
    unsigned a;
    U2 b;
    U4 c;
    U8 d;
    asm volatile("s_load_dword %0, %4, 0\n\t"
                 "s_load_dwordx2 %1, %4, 8\n\t"
                 "s_load_dwordx4 %2, %4, 16\n\t"
                 "s_load_dwordx8 %3, %4, 32\n\t"
                 "s_waitcnt lgkmcnt(0)"
                 : "=&s"(a),"=&s"(b),"=&s"(c),"=&s"(d) : "s"(x) : "memory");
    unsigned *p=y+threadIdx.x*15;
    p[0]=a;
    for (int j=0;j<2;++j) p[1+j]=b[j];
    for (int j=0;j<4;++j) p[3+j]=c[j];
    for (int j=0;j<8;++j) p[7+j]=d[j];
    return;
}

// A partial wait is observed in the code but never relied on by a consumer.
extern "C" __global__ void vector_io(const unsigned *x, unsigned *y) {
    const unsigned *p=x+threadIdx.x*8;
    unsigned *q=y+threadIdx.x*8;
    U4 a,b;
    asm volatile("global_load_dwordx4 %0, %2, off\n\t"
                 "global_load_dwordx4 %1, %2, off offset:16\n\t"
                 "s_waitcnt vmcnt(1)\n\t"
                 "s_waitcnt vmcnt(0)\n\t"
                 "global_store_dwordx4 %3, %0, off\n\t"
                 "global_store_dwordx4 %3, %1, off offset:16\n\t"
                 "s_waitcnt vmcnt(0)"
                 : "=&v"(a),"=&v"(b) : "v"(p),"v"(q) : "memory");
    return;
}

// Both waves publish tagged values and read from the opposite wave.
// One barrier protects publication, the second protects reuse.
extern "C" __global__ void exchange(const unsigned *x, unsigned *y) {
    __shared__ unsigned words[128];
    const unsigned t=threadIdx.x;
    const unsigned peer=((t^64)&64) | ((t+1)&63);
#pragma unroll 1
    for (unsigned g=0;g<257;++g) {
        words[t]=x[128*g+t];
        __syncthreads();
        unsigned value=words[peer];
        __syncthreads();
        y[128*g+t]=value;
    }
    return;
}
