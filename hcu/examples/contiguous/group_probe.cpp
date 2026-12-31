// Differential probe of HYGON-AI/deepgemm-das 36a6ce44 MODE 1000.
// Run via run.sh on a pre-checked idle gfx938 only. No invalid group head.
#include <hip/hip_runtime.h>
#include <hip/hip_ext.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#define HIP(call) do { hipError_t e = (call); if (e != hipSuccess) { \
    std::fprintf(stderr, "%s: %s\n", #call, hipGetErrorString(e)); return 2; \
} } while (0)

using B = uint16_t;
constexpr int K=4096, N=4096, E=4, MAX_M=512, PAD=8192;
constexpr B sentinel=0xbf80; // -1
B bits(int n) {
    float f=n;
    uint32_t x;
    std::memcpy(&x,&f,4);
    return B(x>>16); // all probe values exactly representable
}

#pragma pack(push,1)
struct Table {
    uint32_t n, m, batch, k;
    B *out, *old, *weight, *token;
    uint32_t strides[8];
    float alpha[4], beta[4];
    float *wscale, *xscale;
};
struct Header {
    uint32_t count;
    Table *external, *internal;
    uint32_t wgm, split;
    int32_t *layout, *debug;
};
#pragma pack(pop)
static_assert(sizeof(Header)==44 && sizeof(Table)==128);

int main(int argc, char **argv) {
    if (argc!=2 || !std::getenv("HIP_VISIBLE_DEVICES")) return 2;
    int devices=0;
    HIP(hipGetDeviceCount(&devices));
    if (devices!=1) return 2;
    hipDeviceProp_t prop{};
    HIP(hipGetDeviceProperties(&prop,0));
    if (std::strncmp(prop.gcnArchName,"gfx938",6)) return 2;
    constexpr auto symbol="DeepGemm_W16A16_BF16_PERCHANNEL_ASM_TN_MT256X256X64_BF16";
    hipModule_t mod;
    hipFunction_t fn;
    HIP(hipModuleLoad(&mod,argv[1]));
    HIP(hipModuleGetFunction(&fn,mod,symbol));
    std::vector<B> weights(E*N*K+2*PAD,bits(1)), token(MAX_M*K+2*PAD,bits(1));
    std::vector<B> out(MAX_M*N+2*PAD);
    std::vector<int32_t> rows(MAX_M+PAD);
    std::vector<float> ones(E*N+PAD,1.f);
    B *w, *x, *d;
    float *sw, *sx;
    int32_t *layout;
    Table *table;
    HIP(hipMalloc(&w,2*weights.size()));
    HIP(hipMalloc(&x,2*token.size()));
    HIP(hipMalloc(&d,2*out.size()));
    HIP(hipMalloc(&layout,4*rows.size()));
    HIP(hipMalloc(&sw,4*ones.size()));
    HIP(hipMalloc(&sx,4*ones.size()));
    HIP(hipMalloc(&table,sizeof(Table)));
    HIP(hipMemcpy(x,token.data(),2*token.size(),hipMemcpyHostToDevice));
    HIP(hipMemcpy(sw,ones.data(),4*ones.size(),hipMemcpyHostToDevice));
    HIP(hipMemcpy(sx,ones.data(),4*ones.size(),hipMemcpyHostToDevice));
    for (int g=0;g<E;++g) std::fill_n(weights.data()+PAD+g*N*K,N*K,bits(g+1));
    HIP(hipMemcpy(w,weights.data(),2*weights.size(),hipMemcpyHostToDevice));
    for (const auto &probe : {"uniform0","uniform1","aligned256","padding1","tail128","switch128","reverse128"}) {
        const auto is=[&](const char *s) { return std::strcmp(s,probe)==0; };
        const unsigned m=is("aligned256")?512:256;
        std::fill(rows.begin(),rows.end(),0);
        if (is("uniform1")) std::fill_n(rows.begin(),m,1);
        if (is("aligned256")) std::fill_n(rows.begin()+256,256,1);
        if (is("padding1")) rows[1]=-1;
        if (is("tail128")) std::fill_n(rows.begin()+128,128,-1);
        if (is("switch128")) std::fill_n(rows.begin()+128,128,1);
        if (is("reverse128")) std::fill_n(rows.begin(),128,1);
        std::fill(out.begin(),out.end(),sentinel);
        HIP(hipMemcpy(layout,rows.data(),4*rows.size(),hipMemcpyHostToDevice));
        HIP(hipMemcpy(d,out.data(),2*out.size(),hipMemcpyHostToDevice));
        Table args={N,m,1,K,d+PAD,d+PAD,w+PAD,x+PAD,{N,N*m,N,N*m,K,N*K,K,K*m},
                    {1.f},{0.f},sw,sx};
        HIP(hipMemcpy(table,&args,sizeof(args),hipMemcpyHostToDevice));
        // The wrapper passes 44 bytes. Back it with the full 144-byte metadata extent.
        alignas(8) std::array<unsigned char,144> buffer{};
        Header header{1,table,nullptr,1,1,layout,nullptr};
        std::memcpy(buffer.data(),&header,sizeof(header));
        size_t size=sizeof(header);
        void *config[]={HIP_LAUNCH_PARAM_BUFFER_POINTER,buffer.data(),
                        HIP_LAUNCH_PARAM_BUFFER_SIZE,&size,HIP_LAUNCH_PARAM_END};
        unsigned groups=(m/256)*(N/256);
        HIP(hipExtModuleLaunchKernel(fn,groups*768,1,1,768,1,1,0,nullptr,nullptr,config,0,0,0));
        HIP(hipDeviceSynchronize());
        HIP(hipMemcpy(out.data(),d,2*out.size(),hipMemcpyDeviceToHost));
        int bad=0,head_bad=0,first=-1,pad_zero=0,pad_old=0,pad_other=0,guard=0;
        for (unsigned i=0;i<out.size();++i) {
            const B got=out[i];
            if (i<PAD || i>=PAD+m*N) { guard+=got!=sentinel; continue; }
            const unsigned row=(i-PAD)/N;
            const int g=rows[row];
            if (g<0) {
                if ((got&0x7fff)==0) ++pad_zero;
                else if (got==sentinel) ++pad_old;
                else ++pad_other;
            } else {
                if (got!=bits(K*(g+1))) { ++bad; if (first<0) first=int(i-PAD); }
                head_bad+=got!=bits(K*(1+rows[row/256*256]));
            }
        }
        std::printf("%s rows=%u wrong_row=%d wrong_head=%d first=%d pad_zero=%d pad_old=%d pad_other=%d guard=%d r0=%04x r1=%04x r128=%04x\n",
            probe,m,bad,head_bad,first,pad_zero,pad_old,pad_other,guard,
            out[PAD],out[PAD+N],out[PAD+128*N]);
        std::fflush(stdout);
        if (guard || ((is("uniform0") || is("uniform1") || is("aligned256")) && bad)) return 3;
    }
    HIP(hipFree(w)); HIP(hipFree(x)); HIP(hipFree(d)); HIP(hipFree(layout));
    HIP(hipFree(sw)); HIP(hipFree(sx)); HIP(hipFree(table));
    HIP(hipModuleUnload(mod));
}
