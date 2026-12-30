// Keep the upstream dispatch, validation, grid selection and both kernels intact.
#include <ATen/hip/HIPContext.h>
#include "dispatch.inc.cuh"

PYBIND11_MODULE(hcu_masked_dispatch, m) {
    m.def("launch", &deepgemm::grouped_bf16_gemm_nt_masked_bm64_bn256_bk128::launch);
}
