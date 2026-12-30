// Direct-module differential test for the explicit 4-pointer + 7-int
// BF16 masked prefetch ABI. Run only on a trusted, locally built object.
#include <hip/hip_runtime.h>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <vector>

#define HIP(call) do { hipError_t err = (call); if (err != hipSuccess) { \
    fprintf(stderr, "%s failed: %s\n", #call, hipGetErrorString(err)); return 2; \
} } while (0)

using B = uint16_t;

// Reference uses exact signed integers. Conversion rounds ties to even.
static B bf(int x) {
    float f = x;
    uint32_t u;
    std::memcpy(&u, &f, sizeof u);
    return (u + 0x7fff + ((u >> 16) & 1)) >> 16;
}

static int packed(int j, int k, int n) {
    const int q = (j/32)*32 + (j%2)*16 + (j%8)/2*4 + (j%32)/8;
    return (((k/32*(n/16) + q/16)*4 + (k%32)/8)*16 + q%16)*8 + k%8;
}

struct Shape { int m,n,k,active0,active1; };
// First four calibration, then two fixed holdouts. Include an empty expert,
// a full block, tails in different experts, and reuse of the first LDS slot.
constexpr Shape cases[] = {{64,256,128,0,64}, {65,256,128,1,65},
    {64,512,256,63,32}, {128,256,384,128,0},
    {129,512,640,129,67}, {96,256,4096,79,17},
    {127,512,256,127,113}, {191,256,512,159,190}};

// #492 / #514, with distinct exact products for every expert. A and D
// have room for a whole stray tile even after the final expert. A zero
// B component is unnecessary: the reference is independent of packing.
static int spill(hipFunction_t func) {
    int e=4, m=200, n=4096, k=4096, tiles=n/256, zero=0;
    const size_t guard=64*n;
    std::vector<B> a((e*m+64)*k, bf(-1)), b(e*n*k, bf(1));
    std::vector<B> d(e*m*n+2*guard), check;
    for (int g=0; g<e; ++g)
        std::fill_n(a.begin()+g*m*k,m*k,bf(g+1));
    B *da,*db,*base;
    int *dm;
    HIP(hipMalloc(&da,2*a.size()));
    HIP(hipMalloc(&db,2*b.size()));
    HIP(hipMalloc(&base,2*d.size()));
    HIP(hipMalloc(&dm,4*sizeof(int)));
    HIP(hipMemcpy(da,a.data(),2*a.size(),hipMemcpyHostToDevice));
    HIP(hipMemcpy(db,b.data(),2*b.size(),hipMemcpyHostToDevice));
    B *out=base+guard;
    for (int active : {1,2}) {
        int mask[]={m,active==2 ? m : 0,0,0}, copy[4];
        void *args[]={&da,&db,&out,&dm,&e,&m,&n,&k,&tiles,&zero,&zero};
        HIP(hipMemcpy(dm,mask,sizeof mask,hipMemcpyHostToDevice));
        std::fill(d.begin(),d.end(),0x7fc1);
        HIP(hipMemcpy(base,d.data(),2*d.size(),hipMemcpyHostToDevice));
        HIP(hipModuleLaunchKernel(func,128,1,1,256,1,1,32768,nullptr,args,nullptr));
        HIP(hipDeviceSynchronize());
        HIP(hipMemcpy(d.data(),base,2*d.size(),hipMemcpyDeviceToHost));
        HIP(hipMemcpy(copy,dm,sizeof mask,hipMemcpyDeviceToHost));
        if (std::memcmp(mask,copy,sizeof mask)) return 3;
        check.resize(a.size());
        HIP(hipMemcpy(check.data(),da,2*a.size(),hipMemcpyDeviceToHost));
        if (check!=a) return 3;
        check.resize(b.size());
        HIP(hipMemcpy(check.data(),db,2*b.size(),hipMemcpyDeviceToHost));
        if (check!=b) return 3;
        for (size_t i=0;i<guard;++i)
            if (d[i]!=0x7fc1 || d[d.size()-1-i]!=0x7fc1) return 3;
        int bad=0, changed=0;
        for (int g=0; g<e; ++g) for (int i=0; i<m*n; ++i) {
            B got=d[guard+g*m*n+i];
            if (g<active) bad+=got!=bf((g+1)*k);
            else changed+=got!=0x7fc1;
        }
        printf("rows=200,%d,0,0 cells=%d D[1,0,0]=%04x bad=%d inactive_changed=%d inputs=ok guards=ok\n",
               mask[1],e*m*n,d[guard+m*n],bad,changed);
        if (bad || changed) return 1;
    }
    HIP(hipFree(da));
    HIP(hipFree(db));
    HIP(hipFree(base));
    HIP(hipFree(dm));
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 4 || !getenv("HIP_VISIBLE_DEVICES")) return 2;
    const bool holdout = std::strcmp(argv[3], "holdout") == 0;
    const bool persistent = std::strcmp(argv[3], "persistent") == 0;
    const bool wide = std::strcmp(argv[3], "spill") == 0;
    if (!wide && !persistent && !holdout && std::strcmp(argv[3], "base")) return 2;
    std::ifstream stream(argv[1], std::ios::binary);
    std::vector<char> data((std::istreambuf_iterator<char>(stream)), {});
    if (data.size() < 64 || stream.bad()) return 2;
    int count = 0;
    HIP(hipGetDeviceCount(&count));
    if (count != 1) return 2;
    HIP(hipSetDevice(0));
    hipDeviceProp_t prop{};
    HIP(hipGetDeviceProperties(&prop, 0));
    if (std::strncmp(prop.gcnArchName, "gfx938", 6)) return 2;
    // Exercise grid-stride updates within and across experts in a single CTA.
    int grid = wide ? 128 : (persistent ? 1 : 2*prop.multiProcessorCount);
    hipModule_t module;
    hipFunction_t func;
    HIP(hipModuleLoadData(&module, data.data()));
    HIP(hipModuleGetFunction(&func, module, argv[2]));
    printf("entry=%s grid=%d block=256 dynamic_lds=32768\n", argv[2],grid);
    if (wide) {
        int result = spill(func);
        HIP(hipModuleUnload(module));
        return result;
    }
    const int begin = persistent ? 6 : (holdout ? 4 : 0);
    const int end = persistent ? 8 : (holdout ? 6 : 4);
    for (int id=begin; id<end; ++id) {
        auto [m,n,k,l0,l1]=cases[id];
        int e=2, tiles=n/256, zero=0;
        int mask[]={l0,l1}, checkMask[2];
        std::vector<B> a(e*m*k), b(e*n*k), d(e*m*n+16,0x7fc1), check;
        std::vector<int8_t> x(a.size()), y(b.size());
        std::vector<bool> seen(n*k);
        uint32_t seed = 314159 + id;
        auto small = [&]() {
            seed = 1664525u*seed+1013904223u;
            return int((seed>>16)%7)-3;
        };
        for (size_t i=0; i<a.size(); ++i) a[i]=bf(x[i]=small());
        for (int g=0;g<e;++g) for (int j=0;j<n;++j) for (int l=0;l<k;++l) {
            int pos=packed(j,l,n);
            if (pos<0 || pos>=n*k || (g==0 && seen[pos])) return 3;
            seen[pos]=true;
            b[g*n*k+pos]=bf(y[(g*n+j)*k+l]=small());
        }
        B *da,*db,*base;
        int *dm;
        HIP(hipMalloc(&da,2*a.size()));
        HIP(hipMalloc(&db,2*b.size()));
        HIP(hipMalloc(&base,2*d.size()));
        HIP(hipMalloc(&dm,sizeof mask));
        B *out=base+8;
        HIP(hipMemcpy(da,a.data(),2*a.size(),hipMemcpyHostToDevice));
        HIP(hipMemcpy(db,b.data(),2*b.size(),hipMemcpyHostToDevice));
        HIP(hipMemcpy(base,d.data(),2*d.size(),hipMemcpyHostToDevice));
        HIP(hipMemcpy(dm,mask,sizeof mask,hipMemcpyHostToDevice));
        void *args[]={&da,&db,&out,&dm,&e,&m,&n,&k,&tiles,&zero,&zero};
        HIP(hipModuleLaunchKernel(func,grid,1,1,256,1,1,32768,nullptr,args,nullptr));
        HIP(hipDeviceSynchronize());
        HIP(hipMemcpy(d.data(),base,2*d.size(),hipMemcpyDeviceToHost));
        HIP(hipMemcpy(checkMask,dm,sizeof mask,hipMemcpyDeviceToHost));
        if (std::memcmp(mask,checkMask,sizeof mask)) return 3;
        for (int i=0;i<8;++i) if (d[i]!=0x7fc1 || d[d.size()-1-i]!=0x7fc1) return 3;
        check.resize(a.size());
        HIP(hipMemcpy(check.data(),da,2*a.size(),hipMemcpyDeviceToHost));
        if (check!=a) return 3;
        check.resize(b.size());
        HIP(hipMemcpy(check.data(),db,2*b.size(),hipMemcpyDeviceToHost));
        if (check!=b) return 3;
        int bad=0, changed=0, padding=0;
        for (int g=0;g<e;++g) for (int i=0;i<m;++i) for (int j=0;j<n;++j) {
            int dot=0;
            if (i<mask[g]) for (int l=0;l<k;++l)
                dot+=int(x[(g*m+i)*k+l])*int(y[(g*n+j)*k+l]);
            // A scheduled tail tile explicitly zero-fills its padding.
            // Other tiles are never scheduled. Count violations of the
            // stronger "all inactive rows unchanged" contract separately.
            bool padded=i>=mask[g] && i/64 < (mask[g]+63)/64;
            padding+=padded;
            B want=i<mask[g] ? bf(dot) : (padded ? 0 : 0x7fc1);
            B got=d[8+(g*m+i)*n+j];
            changed+=i>=mask[g] && got!=0x7fc1;
            if (got!=want && ++bad<=3)
                fprintf(stderr,"case=%d e=%d i=%d j=%d dot=%d want=%04x got=%04x\n",
                        id,g,i,j,dot,want,got);
        }
        printf("case=%d E=2 M=%d N=%d K=%d rows=%d,%d active=%d masked=%d padding=%d inactive_changed=%d bad=%d inputs=ok guards=ok\n",
               id,m,n,k,l0,l1,(l0+l1)*n,(2*m-l0-l1)*n,padding,changed,bad);
        HIP(hipFree(da));
        HIP(hipFree(db));
        HIP(hipFree(base));
        HIP(hipFree(dm));
        if (bad) return 1;
    }
    HIP(hipModuleUnload(module));
    return 0;
}
