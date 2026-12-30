// Each wave replicates one dot across every row and column. Capture FP32
// directly, without a second MMAC or an intervening BF16 conversion.
#include <hip/hip_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <vector>

using U64 = unsigned long long;
using V4 = float __attribute__((ext_vector_type(4)));
struct Sample {
    U64 a[4], b[4];
    uint32_t c, padding;
};
static_assert(sizeof(Sample) == 72);

extern "C" __global__ void arithmetic(const Sample *inputs, V4 *dst) {
    unsigned lane = threadIdx.x;
    const auto &row = inputs[blockIdx.x];
    U64 a = row.a[lane / 16], b = row.b[lane / 16];
    float seed = __uint_as_float(row.c);
    V4 c = {seed,seed,seed,seed};
    asm volatile("s_nop 0\n\t"
                 "s_nop 0\n\t"
                 "v_mmac_f32_16x16x16_bf16 %0, %1, %2, %0\n\t"
                 "s_nop 7\n\t" : "+v"(c) : "v"(a), "v"(b));
    dst[64*blockIdx.x+lane] = c;
    return;
}

#define HIP(call) do { auto rc = (call); if (rc != hipSuccess) { \
    std::fprintf(stderr, "%s: %s\n", #call, hipGetErrorString(rc)); return 1; } } while(0)

int main(int argc, char **argv) {
    const char *dev = std::getenv("HIP_VISIBLE_DEVICES");
    if (argc != 3 || !dev || std::strlen(dev)!=1 || *dev<'0' || *dev>'9') return 2;
    std::ifstream in(argv[1],std::ios::binary|std::ios::ate);
    if (!in || in.tellg() <= 0 || in.tellg()>65536*72 || in.tellg()%72 != 0) return 2;
    std::size_t n = static_cast<std::size_t>(in.tellg())/72;
    std::vector<Sample> rows(n);
    in.seekg(0);
    if (!in.read(reinterpret_cast<char*>(rows.data()),n*72)) return 2;
    int count;
    HIP(hipGetDeviceCount(&count));
    if (count!=1) return 2;
    hipDeviceProp_t props{};
    HIP(hipGetDeviceProperties(&props,0));
    if (std::strncmp(props.gcnArchName,"gfx938",6)!=0 || props.warpSize!=64) return 2;
    Sample *samples;
    V4 *dst;
    HIP(hipMalloc(&samples,n*72));
    HIP(hipMalloc(&dst,n*1024));
    HIP(hipMemcpy(samples,rows.data(),n*72,hipMemcpyHostToDevice));
    HIP(hipMemset(dst,0xff,n*1024));
    hipLaunchKernelGGL(arithmetic, dim3(n), dim3(64), 0, 0, samples, dst);
    HIP(hipGetLastError());
    HIP(hipDeviceSynchronize());
    std::vector<uint32_t> raw(n*256), words(n);
    HIP(hipMemcpy(raw.data(),dst,n*1024,hipMemcpyDeviceToHost));
    HIP(hipFree(dst));
    HIP(hipFree(samples));
    for (std::size_t i=0; i<n; ++i) {
        words[i]=raw[256*i];
        for (unsigned j=1; j<256; ++j) {
            if (words[i]!=raw[256*i+j]) {
                std::fprintf(stderr,"nonuniform wave at %zu slot %u\n",i,j);
                return 3;
            }
        }
    }
    std::ofstream out(argv[2],std::ios::binary);
    if (!out.write(reinterpret_cast<char*>(words.data()),n*4).flush()) return 4;
}
