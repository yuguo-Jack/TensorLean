// Independent gfx938 reference kernels for TensorLean smxx_layout. Inputs
// to packing are positive, normal, exact powers of two encoded as FP32.
#include <hip/hip_runtime.h>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

using Word = uint32_t;
#define HIP(expr) do { auto err=(expr); if (err!=hipSuccess) { \
    std::fprintf(stderr,"%s: %s\n", #expr, hipGetErrorString(err)); return 2; } } while(0)

template<bool Pack, bool Transpose>
__global__ void scales(const Word* in, Word* out, unsigned groups,
                       unsigned m, unsigned k) {
    const size_t tid = size_t(blockIdx.x)*blockDim.x + threadIdx.x;
    const size_t chunks = Pack ? (size_t(k)+3)/4 : k;
    const size_t stride = Transpose ? (size_t(m)+3)/4*4 : m;
    if (tid >= groups*chunks*m) return;
    const size_t g = tid / m / chunks, row = tid % m, col = tid/m%chunks;
    Word w=0;
    #pragma unroll
    for (unsigned i=0; i<(Pack?4:1); ++i) {
        const size_t j = Pack ? 4*col+i : col;
        if (j < k) {
            const Word v=in[Transpose ? (g*m+row)*k+j : j*m+row];
            if constexpr(Pack) w |= ((v>>23)&255u) << (8*i);
            else w=v;
        }
    }
    out[(g*chunks+col)*stride+row]=w;
}

template<bool Pack, bool Transpose>
int check(unsigned groups, unsigned m, unsigned k) {
    if (!Transpose && groups!=1) return 3;
    constexpr Word sentinel=0xfeedc0de;
    size_t src=groups*m*k, padded=Transpose?(m+3)/4*4:m;
    size_t rows=Pack?(k+3)/4:k, dst=groups*padded*rows;
    std::vector<Word> x(src+16,sentinel), y(dst+16,sentinel), want(y), original;
    for(size_t i=0;i<src;++i)x[8+i]=Word(Pack ? (i*73+19)%254+1 : 111+(i*7)%10)<<23;
    original=x;
    for(size_t g=0;g<groups;++g)for(size_t r=0;r<m;++r)for(size_t j=0;j<k;++j){
        size_t a=Transpose?(g*m+r)*k+j:j*m+r;
        size_t b=8+(g*rows+(Pack?j/4:j))*padded+r;
        if constexpr(Pack){
            if(j%4==0)want[b]=0;
            want[b]+=Word((a*73+19)%254+1)<<(8*(j%4));
        } else want[b]=x[8+a];
    }
    Word *a,*b;
    HIP(hipMalloc(&a,4*x.size()));
    HIP(hipMalloc(&b,4*y.size()));
    HIP(hipMemcpy(a,x.data(),4*x.size(),hipMemcpyHostToDevice));
    HIP(hipMemcpy(b,y.data(),4*y.size(),hipMemcpyHostToDevice));
    scales<Pack,Transpose><<<(groups*m*rows+127)/128,128>>>(a+8,b+8,groups,m,k);
    HIP(hipGetLastError());
    HIP(hipDeviceSynchronize());
    HIP(hipMemcpy(y.data(),b,4*y.size(),hipMemcpyDeviceToHost));
    HIP(hipMemcpy(x.data(),a,4*x.size(),hipMemcpyDeviceToHost));
    HIP(hipFree(a));
    HIP(hipFree(b));
    if(x!=original || y!=want)return 1;
    std::printf("pack=%d transpose=%d g=%u m=%u k=%u elements=%zu padding=%zu guards=ok\n",
        int(Pack),int(Transpose),groups,m,k,src,groups*(padded-m)*rows);
    return 0;
}

int main() {
    if(!std::getenv("HIP_VISIBLE_DEVICES"))return 2;
    int count=0;
    HIP(hipGetDeviceCount(&count));
    if(count!=1)return 2;
    hipDeviceProp_t p{};
    HIP(hipGetDeviceProperties(&p,0));
    if(std::strncmp(p.gcnArchName,"gfx938",6))return 2;
    for(unsigned m:{1,3,4,64,65,127,128})for(unsigned k:{1,2,3,4,5,15,16,17,32}){
        if(check<false,true>(2,m,k) || check<true,true>(2,m,k) ||
           check<true,false>(1,m,k))return 1;
    }
}
