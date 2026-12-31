# 按 NV 证明入口对齐 gfx938

[逐特化核对 202 个文件与 925 项导出](CASES.md)

运行 `python tools/inventory.py` 校验本文与固定版本，生成 `hygon_tmp/nv-inventory.json`。逐入口记录含 Git 对象、特化、声明名、证据路径和待补项。直接读取 Goal 的 #check，只有 import 的反例入口继续读其 Disproof 导出的 #print axioms。

169 个 Goal 和 33 个 BugDisproof 按文件计数，同一特化可能同时出现。共 36 类。每个 Goal 至少列出结构、数据竞争、终止及写回范围四组目标。个别目标本身是反例。下表关联相近 HCU 工作，没有一个条目据此标成完整等价。

| 组 | 上游内核 | Goal | 反例入口 | 已有 HCU 证据 | 仍需补齐 |
|---|---|---:|---:|---|---|
| DeepGEMM | `pack_fp32_into_ue8m0` | 2 | 2 | [布局定理、64 位索引、标量指令、对齐探针](integration/Layout.lean) | 目标库分派与机器地址等价 |
| DeepGEMM | `sm100_bf16_gemm_impl` | 3 | 1 | [9 次掩码执行和 2 次四专家启动，连续分组 64 种深度的符号寻址、K 置换、内块精确表达式及写互斥](integration/Masked.lean) | 6 个普通或连续分组特化、任意浮点输入 |
| DeepGEMM | `sm100_bmn_bnk_mn_gemm_impl` | 1 | 0 | [批次与 K 轴双射重排，原值只加一次](integration/Split.lean) | 物理布局、指令与浮点顺序 |
| DeepGEMM | `sm100_fp8_fp4_gemm_1d1d_impl` | 3 | 1 | [普通累加，128 项一组的 UE8M0 解包与缩放](integration/Scale.lean) | 其他模式、低比特编码、指令与误差 |
| DeepGEMM | `sm100_mqa_logits` | 0 | 1 | [有效查询行的双版本一致性及区间外保留](integration/Logits.lean) | FP8/FP4 读写、填充行和分片 |
| DeepGEMM | `sm100_paged_mqa_logits` | 0 | 1 | [单 token 末页的有效分数与尾部保留差异](integration/Logits.lean) | 页表有效性、物理缓存与量化 |
| DeepGEMM | `sm100_tf32_hc_prenorm_gemm_impl` | 1 | 0 | [不等长 K 分片的点积和平方和还原](integration/Split.lean) | TF32 分解、机器指令与舍入 |
| DeepGEMM | `sm90_bf16_gemm_impl` | 3 | 1 | [9 次掩码执行和 2 次四专家启动，连续分组 64 种深度的符号寻址、K 置换、内块精确表达式及写互斥](integration/Masked.lean) | 6 个普通或连续分组特化、任意浮点输入 |
| DeepGEMM | `sm90_bmn_bnk_mn_gemm_impl` | 1 | 0 | [批次与 K 轴双射重排，原值只加一次](integration/Split.lean) | 物理布局、指令与浮点顺序 |
| DeepGEMM | `sm90_fp8_gemm_1d1d_impl` | 0 | 1 | [普通累加，逐行缩放与 K 尾组还原](integration/Scale.lean) | 其他模式、编码、溢出与舍入 |
| DeepGEMM | `sm90_fp8_gemm_1d2d_impl` | 0 | 3 | [普通覆盖写，B 分块缩放与 K 尾组还原](integration/Scale.lean) | 其他模式、编码、溢出与舍入 |
| DeepGEMM | `sm90_fp8_mqa_logits` | 0 | 1 | [有效查询行的双版本一致性及区间外保留](integration/Logits.lean) | FP8/FP4 读写、填充行和分片 |
| DeepGEMM | `sm90_fp8_paged_mqa_logits` | 0 | 1 | [单 token 末页的有效分数与尾部保留差异](integration/Logits.lean) | 页表有效性、物理缓存与量化 |
| DeepGEMM | `sm90_tf32_hc_prenorm_gemm_impl` | 0 | 1 | [不等长 K 分片的点积和平方和还原](integration/Split.lean) | TF32 分解、机器指令与舍入 |
| DeepGEMM | `transpose_and_pack_fp32_into_ue8m0` | 2 | 2 | [布局定理、64 位索引、标量指令、对齐探针](integration/Layout.lean) | 目标库分派与机器地址等价 |
| DeepGEMM | `transpose_fp32` | 2 | 2 | [布局定理、64 位索引、标量指令、对齐探针](integration/Layout.lean) | 目标库分派与机器地址等价 |
| FA2 | `flash_bwd_convert_dq_kernel` | 4 | 0 | [跨版本 dQ 分片、转置与缩放](integration/Backward.lean) | 实际读写、布局与转换精度 |
| FA2 | `flash_bwd_dot_do_o_kernel` | 8 | 1 | [D64 联合，D128 长度 129，两个实例的字节写互斥和归约误差，三个变体的等待](integration/Dot.lean) | 其他变体的寻址、动态掩码与浮点误差 |
| FA2 | `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` | 8 | 1 | [密集两轮累加和统计量，因果 D128 另有 K 循环、工作组屏障与八组梯度写回投影](integration/Chain.lean) | 其余特化、指令语义完备性和局部误差界 |
| FA2 | `flash_fwd_kernel` | 12 | 4 | [密集两轮累加、分母、写回和 LSE 唯一写者，另有因果 D128 控制流投影](integration/Chain.lean) | 其余特化、空行与局部误差界 |
| FA2 | `flash_fwd_splitkv_combine_kernel` | 14 | 1 | [FA2 分片还原、合并与 LSE](integration/Combine.lean) | 分片归属、缓存和机器读写 |
| FA2 | `flash_fwd_splitkv_kernel` | 8 | 2 | [复用在线 softmax 恒等式](integration/Attention.lean) | 掩码与分片、ISA 和容差 |
| FA3 | `FlashAttnBwdPostprocessConvertdQ` | 3 | 0 | [跨版本 dQ 分片、转置与缩放](integration/Backward.lean) | 实际读写、布局与转换精度 |
| FA3 | `FlashAttnBwdPreprocess` | 2 | 1 | [行点积、清零与可选梯度](integration/Backward.lean) | 额外输出、地址与实际清零 |
| FA3 | `FlashAttnBwdSm90` | 8 | 0 | [复用固定掩码的方向导数](integration/Attention.lean) | 反向全图、归约竞争与精度 |
| FA3 | `FlashAttnFwdCombine` | 54 | 2 | [直接对接输出与 LSE](integration/Combine.lean) | 分片调度、机器读写和精度 |
| FA3 | `FlashAttnFwdSm90` | 1 | 2 | [复用在线 softmax 恒等式](integration/Attention.lean) | 掩码与分片、ISA 和容差 |
| FA3 | `prepare_varlen_num_blocks_kernel` | 12 | 1 | [Q/K 分块边界、计数清零，FA3 限未排序](integration/Schedule.lean) | 排序、动态分片策略与同步 |
| FA4 | `BlockSparsityKernel` | 2 | 0 | [稀疏块秩反演、掩码列表写回与尾部保留](integration/Schedule.lean) | 物理掩码采样、并行扫描与回写 |
| FA4 | `CuSeqlensToBlocksKernel` | 4 | 0 | [变长块与分片前缀递推及批次不重叠](integration/Schedule.lean) | 扫描指令、排序有效性和溢出 |
| FA4 | `FlashAttentionBackwardPostprocess` | 3 | 0 | [跨版本 dQ 分片、转置与缩放](integration/Backward.lean) | 实际读写、布局与转换精度 |
| FA4 | `FlashAttentionBackwardPreprocess` | 2 | 0 | [行点积、清零与可选梯度](integration/Backward.lean) | 额外输出、地址与实际清零 |
| FA4 | `FlashAttentionBackwardSm90` | 1 | 0 | [复用固定掩码的方向导数](integration/Attention.lean) | 反向全图、归约竞争与精度 |
| FA4 | `FlashAttentionForwardCombine` | 2 | 0 | [直接对接输出与 LSE](integration/Combine.lean) | 分片调度、机器读写和精度 |
| FA4 | `FlashAttentionForwardSm90` | 1 | 0 | [复用在线 softmax 恒等式](integration/Attention.lean) | 掩码与分片、ISA 和容差 |
| FA4 | `FlashPrepareScheduler` | 2 | 0 | [Q/K 分块边界、计数清零，FA3 限未排序](integration/Schedule.lean) | 排序、动态分片策略与同步 |
