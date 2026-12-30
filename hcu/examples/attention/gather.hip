// Single-wave, diagnostic only. No cross-workgroup communication.
#include <hip/hip_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using U = uint32_t;
using V = U __attribute__((ext_vector_type(4)));
using Mask = unsigned long long;

#define HIP(x) do { auto e = (x); if (e != hipSuccess) { \
    std::fprintf(stderr, "%s: %s\n", #x, hipGetErrorString(e)); return 2; } } while (0)

__global__ void gather(U* out, Mask active) {
    const U lane = threadIdx.x, peer = lane ^ (blockIdx.x & 63);
    const U low = (blockIdx.x / 64) & 3, hi = (blockIdx.x / 256) * 256;
    const U addr = hi + 4 * peer + low;
    U dest = 0xdead0000 + lane;
    Mask saved;
    asm volatile("s_and_saveexec_b64 %1, %2\n\t"
                 "ds_bpermute_b32 %0, %3, %4\n\t"
                 "s_waitcnt lgkmcnt(0)\n\t"
                 "s_mov_b64 exec, %1" :
                 "+&v"(dest), "=&s"(saved) :
                 "s"(active), "v"(addr), "v"(0xbeef0000 + lane) : "scc","memory");
    out[blockIdx.x * 64 + lane] = dest;
}

__global__ void matrix(V* out) {
    U t = threadIdx.x, b = blockIdx.x;
    // Every LDS halfword is tagged by its one-based index. Reserve 8192 bytes.
    for (U i = t; i < 2048; i += 64) {
        U data = (i * 2 + 1) | ((i * 2 + 2) << 16);
        asm volatile("ds_write_b32 %0, %1" :: "v"(i * 4),"v"(data) : "memory");
    }
    asm volatile("s_waitcnt lgkmcnt(0)\n\ts_barrier" ::: "memory");
    V result;
    U addr = (t ^ (b & 63)) * 16;
    if (b < 64) {
        asm volatile("ds_read_m32x16_b16_alt %0, %1\n\ts_waitcnt lgkmcnt(0)"
                     : "=v"(result) : "v"(addr) : "memory");
    } else {
        asm volatile("ds_read_m32x16_b16_alt %0, %1 offset:1024\n\ts_waitcnt lgkmcnt(0)"
                     : "=v"(result) : "v"(addr) : "memory");
    }
    out[64 * b + t] = result;
}

int main() {
    hipDeviceProp_t props{};
    HIP(hipGetDeviceProperties(&props, 0));
    if (props.warpSize != 64 || std::strncmp(props.gcnArchName,"gfx938",6) != 0) return 3;
    const Mask masks[] = {~0ull, 0, 1, 1ull<<63, 0xaaaaaaaaaaaaaaaaull,
                          0xffffffff, 0x13579bdf2468ace0ull, ~0x100000002ull};
    constexpr U count = 512 * 64;
    U* d = nullptr;
    HIP(hipMalloc(&d, count * sizeof(U)));
    std::vector<U> h(count);
    for (Mask mask : masks) {
        gather<<<512,64>>>(d, mask);
        HIP(hipGetLastError());
        HIP(hipMemcpy(h.data(), d, count * sizeof(U), hipMemcpyDeviceToHost));
        U bins[4] = {};
        for (U i = 0; i < count; ++i) {
            U t = i % 64, src = t ^ ((i / 64) % 64);
            U kind = !(mask >> t & 1) ? 0 : !(mask >> src & 1) ? 1 : 2;
            U expected = kind == 0 ? 0xdead0000 + t : kind == 1 ? 0 : 0xbeef0000 + src;
            ++bins[h[i] == expected ? kind : 3];
        }
        std::printf("gather %016llx %u %u %u %u\n", mask, bins[0], bins[1], bins[2], bins[3]);
    }
    matrix<<<128, 64, 8192>>>(reinterpret_cast<V*>(d));
    HIP(hipGetLastError());
    HIP(hipMemcpy(h.data(), d, count * sizeof(U), hipMemcpyDeviceToHost));
    HIP(hipFree(d));
    FILE* f = std::fopen("matrix.bin", "wb");
    if (!f || std::fwrite(h.data(), sizeof(U), count, f) != count) return 4;
    return std::fclose(f);
}
