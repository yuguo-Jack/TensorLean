#pragma once
#include <algorithm>
#include <array>

struct Triple { int plus, tiny, minus, power, sign; };

// Reuse the exact same tile object. Batch 32 rows per launch. B is all
// ones, so the three nonzero products are +1, ±2^-p, -1 respectively.
static int scan(hipFunction_t func, uint16_t *x, uint16_t *y, float *base) {
    std::vector<Triple> cases;
    for (int i=0;i<16;++i) for (int j=0;j<16;++j) for (int k=0;k<16;++k)
        if (i!=j && i!=k && j!=k) cases.push_back({i,j,k,24,1});
    for (int p=10;p<=50;++p) for (int sign: {-1,1}) {
        std::array<int,3> pos={0,7,8};
        do {
            cases.push_back({pos[0],pos[1],pos[2],p,sign});
        } while (std::next_permutation(pos.begin(),pos.end()));
    }
    std::vector<uint16_t> a(512), b(512,0x3f80), check(512);
    std::vector<float> d(1026);
    float *out=base+1;
    void *args[] = {&x,&y,&out};
    HIP(hipMemcpy(y,b.data(),1024,hipMemcpyHostToDevice));
    printf("id,plus,tiny,minus,p,sign,bits\n");
    for (size_t start=0;start<cases.size();start+=32) {
        size_t valid=std::min(size_t(32),cases.size()-start);
        std::fill(a.begin(),a.end(),0);
        for (size_t r=0;r<valid;++r) {
            auto t=cases[start+r];
            a[r*16+t.plus]=0x3f80;
            a[r*16+t.tiny]=((127-t.power)<<7) | (t.sign<0 ? 0x8000 : 0);
            a[r*16+t.minus]=0xbf80;
        }
        HIP(hipMemcpy(x,a.data(),1024,hipMemcpyHostToDevice));
        HIP(hipMemset(base,0xff,d.size()*4));
        HIP(hipModuleLaunchKernel(func,1,1,1,256,1,1,0,nullptr,args,nullptr));
        HIP(hipDeviceSynchronize());
        HIP(hipMemcpy(d.data(),base,d.size()*4,hipMemcpyDeviceToHost));
        HIP(hipMemcpy(check.data(),x,1024,hipMemcpyDeviceToHost));
        if (a!=check || bits(d.front())!=~0u || bits(d.back())!=~0u) return 3;
        for (size_t r=0;r<valid;++r) {
            auto t=cases[start+r];
            for (int j=1;j<32;++j)
                if (bits(d[1+r+32*j])!=bits(d[1+r])) return 4;
            printf("%zu,%d,%d,%d,%d,%d,%08x\n",start+r,t.plus,t.tiny,t.minus,
                   t.power,t.sign,bits(d[1+r]));
        }
    }
    HIP(hipMemcpy(check.data(),y,1024,hipMemcpyDeviceToHost));
    return b==check ? 0 : 3;
}
