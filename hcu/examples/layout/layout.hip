// Independent gfx938 reference kernels for TensorLean smxx_layout. Inputs
// to packing are positive, normal, exact powers of two encoded as FP32.
#include <hip/hip_runtime.h>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <limits>

using Word = uint32_t;
#define HIP(expr) do { auto err=(expr); if (err!=hipSuccess) { \
    std::fprintf(stderr,"%s: %s\n", #expr, hipGetErrorString(err)); return 2; } } while(0)

static_assert(sizeof(size_t) == 8);

__host__ __device__ inline size_t sourceIndex(bool transpose, size_t g, size_t row,
                                             size_t j, size_t m, size_t k) {
    return transpose ? (g*m+row)*k+j : j*m+row;
}
__host__ __device__ inline size_t targetIndex(size_t g, size_t col, size_t row,
                                             size_t chunks, size_t stride) {
    return (g*chunks+col)*stride+row;
}

// Issue 490 shapes. Compute only indices. No large buffer or wild access.
__global__ void offsets(size_t *values, unsigned m, unsigned k, unsigned row) {
    values[0]=sourceIndex(false,0,0,452,m,453);
    values[1]=targetIndex(0,31,row,32,(size_t(k)+3)/4*4);
}

int checkOffsets() {
    size_t *d, v[2];
    HIP(hipMalloc(&d,sizeof(v)));
    offsets<<<1,1>>>(d,9523212,134217732,134217604);
    HIP(hipGetLastError());
    HIP(hipDeviceSynchronize());
    HIP(hipMemcpy(v,d,sizeof(v),hipMemcpyDeviceToHost));
    HIP(hipFree(d));
    if(v[0]!=4304491824ULL || v[1]!=4294967296ULL)return 1;
    std::printf("word indices pack=%zu transpose=%zu\n",v[0],v[1]);
    return 0;
}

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
            const Word v=in[sourceIndex(Transpose,g,row,j,m,k)];
            if constexpr(Pack) w |= ((v>>23)&255u) << (8*i);
            else w=v;
        }
    }
    out[targetIndex(g,col,row,chunks,stride)]=w;
}

template<bool Pack, bool Transpose>
int check(unsigned groups, unsigned m, unsigned k) {
    if (!Transpose && groups!=1) return 3;
    constexpr Word sentinel=0xfeedc0de;
    if (!groups || !m || !k) return 3;
    // Convert before multiplication. Even a single expert can require
    // more than 2^32 words. Include both canaries in each byte budget.
    const size_t padded=Transpose?(size_t(m)+3)/4*4:m;
    const size_t rows=Pack?(size_t(k)+3)/4:k;
    const size_t cap=std::numeric_limits<size_t>::max()/sizeof(Word)-16;
    if(size_t(groups)>cap/m/k || size_t(groups)>cap/padded/rows) return 3;
    const size_t src=size_t(groups)*m*k, dst=size_t(groups)*padded*rows;
    const size_t blocks=(size_t(groups)*rows*m+127)/128;
    if(blocks>0x7fffffff) return 3;
    // Issue 518: exercise a scalar-aligned subview off a 16-byte boundary.
    const size_t start=9;
    std::vector<Word> x(src+16,sentinel), y(dst+16,sentinel), want(y), original;
    for(size_t i=0;i<src;++i)x[start+i]=Word(Pack ? (i*73+19)%254+1 : 111+(i*7)%10)<<23;
    original=x;
    for(size_t g=0;g<groups;++g)for(size_t r=0;r<m;++r)for(size_t j=0;j<k;++j){
        size_t a=Transpose?(g*m+r)*k+j:j*m+r;
        size_t b=start+(g*rows+(Pack?j/4:j))*padded+r;
        if constexpr(Pack){
            if(j%4==0)want[b]=0;
            want[b]+=Word((a*73+19)%254+1)<<(8*(j%4));
        } else want[b]=x[start+a];
    }
    Word *a,*b;
    HIP(hipMalloc(&a,4*x.size()));
    HIP(hipMalloc(&b,4*y.size()));
    HIP(hipMemcpy(a,x.data(),4*x.size(),hipMemcpyHostToDevice));
    HIP(hipMemcpy(b,y.data(),4*y.size(),hipMemcpyHostToDevice));
    if(reinterpret_cast<uintptr_t>(a+start)%16!=4 || reinterpret_cast<uintptr_t>(b+start)%16!=4) return 3;
    scales<Pack,Transpose><<<blocks,128>>>(a+start,b+start,groups,m,k);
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
    if(checkOffsets())return 1;
    for(unsigned m:{1,3,4,64,65,127,128})for(unsigned k:{1,2,3,4,5,15,16,17,32}){
        if(check<false,true>(2,m,k) || check<true,true>(2,m,k) ||
           check<true,false>(1,m,k))return 1;
    }
}
