#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <vector>

#define HIP(call) do { hipError_t err = (call); if (err != hipSuccess) { \
    fprintf(stderr, "%s failed: %s\n", #call, hipGetErrorString(err)); return 2; \
} } while (0)

int main(int argc, char **argv) {
    if (argc != 2 || !getenv("HIP_VISIBLE_DEVICES")) return 2;
    std::ifstream stream(argv[1], std::ios::binary);
    std::vector<char> data((std::istreambuf_iterator<char>(stream)), {});
    if (data.size() < 64 || stream.bad()) return 2;
    int count = 0;
    HIP(hipGetDeviceCount(&count));
    if (count != 1) return 2;
    HIP(hipSetDevice(0));
    char bus[64] = {};
    HIP(hipDeviceGetPCIBusId(bus, sizeof(bus), 0));
    hipModule_t module;
    HIP(hipModuleLoadData(&module, data.data()));
    for (int op=0;op<3;++op) {
        const char *name=op==0 ? "scalar" : (op==1 ? "vector_io" : "exchange");
        hipFunction_t func;
        HIP(hipModuleGetFunction(&func,module,name));
        unsigned lanes=op==2 ? 128 : 64;
        unsigned len=op==0 ? 960 : (op==1 ? 512 : 128*257);
        std::vector<unsigned> in(len), out(len+8), check(len);
        unsigned *x,*base;
        HIP(hipMalloc(&x,len*4));
        HIP(hipMalloc(&base,out.size()*4));
        unsigned *y=base+4;
        void *args[]={&x,&y};
        for (unsigned seed=0;seed<4;++seed) {
            for (unsigned i=0;i<len;++i) in[i]=i | ((seed+1)<<20);
            HIP(hipMemcpy(x,in.data(),len*4,hipMemcpyHostToDevice));
            HIP(hipMemset(base,0xff,out.size()*4));
            HIP(hipModuleLaunchKernel(func,1,1,1,lanes,1,1,0,nullptr,args,nullptr));
            HIP(hipDeviceSynchronize());
            HIP(hipMemcpy(out.data(),base,out.size()*4,hipMemcpyDeviceToHost));
            HIP(hipMemcpy(check.data(),x,len*4,hipMemcpyDeviceToHost));
            if (in!=check) return 3;
            for (unsigned i=0;i<4;++i)
                if (out[i]!=~0u || out[4+len+i]!=~0u) return 3;
            for (unsigned i=0;i<len;++i) {
                unsigned src=i;
                if (op==0) src=i%15==0 ? 0 : i%15+1;
                if (op==2) src=i/128*128+(i%128<64 ? 64 : 0)+(i+1)%64;
                if (out[4+i]!=in[src]) {
                    fprintf(stderr,"%s index=%u got=%u want=%u\n",name,i,out[4+i],in[src]);
                    return 1;
                }
            }
        }
        printf("bus=%s entry=%s words=%u seeds=4 source=ok guards=ok\n",bus,name,len);
        HIP(hipFree(x));
        HIP(hipFree(base));
    }
    HIP(hipModuleUnload(module));
    return 0;
}
