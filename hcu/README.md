# HCU-TensorLean · gfx938

从 DTK 导出的设备 ELF 出发，检查 Copy、双 wave LDS 和 BF16 MMAC，重放[海光公开版 DeepGEMM](#复现海光公开版-deepgemm) 的两个内核，验证 [FlashAttention 的主核累加链与归约](#flashattention-的实测与重放)。[NV 对照表](PARITY.md) 按上游入口列出进度。先看[验收记录](STATUS.md)，了解哪些结论由 Lean 检查，哪些只是特定硬件的观测。

**从干净仓库开始。** 所有命令以仓库的 `hcu/` 目录为工作目录，明确写出 `cd hcu` 的片段从仓库根目录开始。`hygon_tmp/` 只保存生成文件，已由 Git 忽略。默认离线测试所需输入都在 `tests/`。可选的 `--contiguous` 和 `--attention-isa` 需要按下文另取公开 CO 和本机扩展反汇编。

## 一条命令复查本版

从空目录执行以下命令。已在 `hcu/` 下可直接跳过前两行。需要 Python 3.10+、requirements.txt 中的两个库和仓库指定的 Lean 工具链。检查器不会运行输入对象。

```sh
git clone --branch hcu/gfx938 https://github.com/yuguo-Jack/TensorLean.git
cd TensorLean/hcu
python -m pip install -r requirements.txt
python tools/accept.py --deepgemm --attention
```

命令在全新目录写出 `acceptance.json`。只有构建、测试、三个小程序和所选的独立重放都成功才写收据。`--deepgemm` 和 `--attention` 可以单独启用。两者都省略时运行基础套件。给定 `--out` 时路径必须尚不存在。已准备好原仓依赖和 proofs 子模块时，加 `--upstream` 检查原仓版本、KernelSpec、DeepGEMM 和 Attention 适配定理与有条件的累加误差界。离线通过不代表完成设备实测。

| 入口 | 结论 | 检查位置 |
|---|---|---|
| copy_words | 给定长度的搬运与越界反例，任意提交顺序 | [Copy](Hcu/Check/Copy.lean) |
| pingpong | 按机器字解出全 wave 路径，检查循环、屏障顺序和槽来源 | [PingPong](Hcu/Check/PingPong.lean) |
| tile | 32×32 输出的唯一写者、读写范围、理想整数点积及写回反证 | [Tile](Hcu/Check/Tile.lean) |
| masked prefetch | 真实预取内核的八组离线重放、条件性整核证书 | [Reduction](Hcu/Check/Reduction.lean) 和 [MaskedLoop](Hcu/Check/MaskedLoop.lean) |
| masked small_m | 分派记录、一个形状和不同的等待协议 | [分派检查](hcu_verify/dispatch.py) |
| FlashAttention | 实测分派、反向归约和在线 softmax 数学 | [蝶形归约](Hcu/Check/Butterfly.lean) 和 [合并](integration/Combine.lean) |

自带夹具可这样拆开检查。生成的十六进制夹具只供离线读取，禁止将变异程序提交设备。

```sh
python tests/fixture.py
python -m hcu_verify.kernels check pingpong hygon_tmp/fixture-pingpong.co hygon_tmp/check-lds
python -m hcu_verify.kernels replay pingpong hygon_tmp/fixture-pingpong.co hygon_tmp/check-lds
python -m hcu_verify.kernels check tile hygon_tmp/fixture-tile.co hygon_tmp/check-tile
python -m hcu_verify.kernels replay tile hygon_tmp/fixture-tile.co hygon_tmp/check-tile
```

`check` 生成证明。重放从独立给出的设备文件和规格重新构造 Lean 源码，逐字节核对保存的证据，只执行自己生成的源代码。进程退出码 0、1、2、3 分别对应模型内证明、模型内反证、支持范围外、记录不一致或工具失败。LDS 和 Tile 的编译器调度及操作数形式很受限，未匹配时不发放证明。

## 先用一份真实程序复查结论

一次启动有 64 个线程，只让前 33 个把 X 复制到 Y。线程 32 访问偏移 128，线程 33 应保持沉默。即使两个数组碰巧相等，多写一次仍然违反访问规格。

在本目录下执行。需要 Python 3.10 以上版本和仓库锁定的 Lean 4.34.1。独立检查器使用 Std。以下命令完全离线分析设备程序，不需要 HCU，首次安装依赖需要网络。

```sh
python -m pip install -r requirements.txt
lake build
python -m unittest discover -s tests -v
python tests/fixture.py
python -m hcu_verify capture hygon_tmp/example --image hygon_tmp/fixture.co --entry copy_words --length 33
python -m hcu_verify check hygon_tmp/example
python -m hcu_verify replay hygon_tmp/example --image hygon_tmp/fixture.co --entry copy_words --length 33
python -m hcu_verify report hygon_tmp/example
```

每次 capture 使用新目录。修改规格可用同一个镜像、新目录和 `--length 32`，应在下标 32 得到反例。两组 wave 使用 `--block 128`，capture 和 replay 的入参必须一致。report 仅查看已有记录。复核时应独立提供可信的原始镜像、入口、启动规模和规格，不能从待验报告倒推出目标。

| 退出码 | check 和 replay 的含义 |
|---|---|
| 0 | Lean 证明了模型下的 `Verified` |
| 1 | Lean 证明了模型下的 `¬ Verified`，附具体的错误访问 |
| 2 | 超出已支持的前提、解码或就绪规则，或命令用法错误 |
| 3 | 证据不一致、构建或工具失败 |

### 从设备代码到定理

1. [capture.py](hcu_verify/capture.py) 校验动态符号、加载段、入口相对描述符、参数偏移、目标和波宽。当前只接收已测的 gfx938 描述符形式。每个输出目录保留输入副本、规格和镜像摘要。
2. [decode.py](hcu_verify/decode.py) 识别明确支持的操作数形式。[analyze.py](hcu_verify/analyze.py) 按 wave 模拟比较、EXEC、标量与向量请求，给出每个工作项的源和目标字节偏移。引擎不读取预期复制长度。分析出的步长和等待位置供诊断。
3. [emit.py](hcu_verify/emit.py) 把原始机器字、独立规格和逐项记录写入 `Root.lean`。Lean [重新解码](Hcu/ISA/Decode.lean)，执行[受限模型](Hcu/Sem/Wave.lean)，用内核归约逐项核对，检测遗漏和错绑。反例必须执行到正常退出并违反规格。
4. [Copy.sound](Hcu/Check/Copy.lean) 从核对过的记录证明精确访问范围、对齐、无回绕、无交叠及取值。[reconstruct](Hcu/Reconstruct/Commit.lean) 再证明任意写入排列均满足结果要求，且每个前缀之后所有源值仍不变。
5. [pipeline.py](hcu_verify/pipeline.py) 从原始输入重建材料，逐字节对比并重新调用 Lean。不会执行证据目录中提供的 Lean 源文件。只有固定定理模板和整数进入检查器。允许的公理限于 `propext`、`Quot.sound` 和 `Classical.choice`。

`program.json` 的 PC 相对函数入口，以字节计。`analysis.json` 保存分支和各轮等待。`events.jsonl` 按绝对线程号列出 wave、lane 和读写。空记录表示该线程无访问。`report.json` 给出判定、适用范围与错误见证。

**信任边界。** Lean 定理从导入的机器字开始。ELF 元数据与入口提取、启动契约、加载器未改变相关机器字、ISA 模型适用性仍需外部依据。调用必须是一维单个工作组，64 或 128 个工作项，初始完整 EXEC，v0 为工作项编号，s[4:5] 指向两个 64 位指针构成的参数区。两数组均按 4 字节对齐、容量覆盖整个工作组、互不重叠且没有外部写入。按零阈值等待保证读完成并假定最终存储提交。模型只处理每线程至多一读一写、值未修改的形式。定理覆盖该模型中的有限执行和任意完成写入顺序，不能推出真实设备的调度公平性或通用内存一致性。

## 与原 TensorLean 对接

初始化主仓固定的 proofs 子模块。以下命令仍在 `hcu/` 下执行。

```sh
git -C .. submodule update --init proofs
python tools/inventory.py
python ../proofs/tools/verify.py
lake -d ../lean exe cache get Mathlib.Tactic Mathlib.Data.Int.Log
python tools/integrate.py
```

[完整对照](PARITY.md)按算子列出数学结论和仍缺的设备证据。分片、调度、稀疏列表、分页 MQA、低比特分组缩放的证明边界见[对应说明](STATUS.md#对照其他-nv-规格)。

[适配定理](integration/CopySpec.lean) 使用上游真实的 `Spec.Tensor`、`Spec.KernelSpec` 和 `@[kernel]`。X、原始 Y 都是长度为 cap 的张量。`f_math` 从头定义应保留或复制的元素。工具还将该通用定理实例化到测试镜像的 Copy33 机器字。`tools/inventory.py` 按 Git 树及 gitlink 查版本漂移，输出 `hygon_tmp/nv-inventory.json`。上游完整构建另见[原仓说明](../README.md)。

## 在设备上复现

以下在带 DTK 的 Linux 容器中执行。只编译和加载自行审阅的示例。构建阶段屏蔽 GPU，显式解开 `hipv4-amdgcn-amd-amdhsa--gfx938`。反汇编器路径可用 `OBJDUMP` 指定。

```sh
source /opt/dtk/env.sh
bash examples/copy/build.sh
bash examples/mmac/build.sh
bash examples/mmac/build.sh f16
bash examples/lds/build.sh
bash examples/tile/build.sh
bash examples/memory/build.sh
```

每批运行前用 `hy-smi`、`hy-smi --showmeminfo vram`、`hy-smi --healthcheck` 和宿主机的 `hy-smi --showpids` 复核。只有确认设备健康、无对应进程和工作负载且显存处于空闲基线，才将 `IDLE_DEVICE` 设为该卡号。共享节点若状态变化先停止。下列片段一次运行一个例子。注意检查已选设备的 PCI 地址。

```sh
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/copy/probe hygon_tmp/copy/copy33.co 33 64
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/copy/probe hygon_tmp/copy/copy65.co 65 128
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/mmac/probe hygon_tmp/mmac/basis.co > hygon_tmp/mmac/pairs.csv
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/mmac-f16/probe hygon_tmp/mmac-f16/basis.co > hygon_tmp/mmac-f16/pairs.csv
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/lds/probe hygon_tmp/lds/pingpong.co
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/tile/probe hygon_tmp/tile/tile.co
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/tile/probe hygon_tmp/tile/tile.co scan > hygon_tmp/tile/scan.csv
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/memory/probe hygon_tmp/memory/memory.co
```

把对应产物按相对路径同步到本地，核对 SHA256 后运行以下命令。flow 命令给出诊断，正式证明用 kernels 命令。

```sh
python -m tests.live hygon_tmp/copy hygon_tmp/checked
python -m hcu_verify.mmac hygon_tmp/mmac/pairs.csv
python -m hcu_verify.mmac hygon_tmp/mmac-f16/pairs.csv
python -m hcu_verify.flow hygon_tmp/lds/pingpong.co hygon_tmp/lds/pingpong.asm --entry pingpong
python -m hcu_verify.kernels check pingpong hygon_tmp/lds/pingpong.co hygon_tmp/real-lds
python -m hcu_verify.kernels replay pingpong hygon_tmp/lds/pingpong.co hygon_tmp/real-lds
python -m hcu_verify.kernels check tile hygon_tmp/tile/tile.co hygon_tmp/real-tile
python -m hcu_verify.kernels replay tile hygon_tmp/tile/tile.co hygon_tmp/real-tile
python -m hcu_verify.numerics hygon_tmp/tile/scan.csv
```

[示例夹具](tests/fixture.py) 由本项目的 Copy33、Tile 和 PingPong 设备对象生成，只将不在任何加载段内的编译器注释区置零，便于脱离节点复查。它与原始文件摘要不同，不能互换证书。可用 `python tests/fixture.py hygon_tmp/copy/copy33.co` 核对首次构建。工具链不同导致对象变化时重新 capture。不要把内部镜像、原始日志或运行数据提交到公开仓库。


## 复现海光公开版 DeepGEMM

上游选取 [HYGON-AI/deepgemm-das 固定提交的内核文件](https://github.com/HYGON-AI/deepgemm-das/blob/36a6ce44f6f6738c853e6e56ae12300fef2f46ea/csrc/arch/gfx936_gfx938_shared/m_grouped_bf16_gemm_nt_masked/bm64_bn256_bk128_prefetch.inc.cuh)。完整文件的 Git blob 为 `193379fed55563c9972ac758c66dc00dd456e966`。选用 `grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernel`，两个专家、分组掩码、打包 B、4 个 wave64、32 KiB LDS 和两级预取。第一条路径绕过 PyTorch 主机封装，独立生成 HIP 设备翻译单元，直接加载该对象。第二条路径用公开 C++ 分派同时检查它和同目录的 small_m。两者的证据分别生成，支持的形状见各自报告。

### 无 GPU，无 DTK

在装好依赖的干净检出中执行下面的命令。无需自备 `hygon_tmp` 或设置环境变量。

```sh
cd hcu
python -m pip install -r requirements.txt
python tools/deepgemm.py offline
```

脚本读取仓库里的[离线输入与许可](tests/deepgemm/README.md)，构建 Lean，从入口解释 8 组，生成 `Machine.lean`、`Whole.lean`、每组 `Trace*.json` 与 `Grid*.lean`，再独立重做并比对。末行显示新建报告目录。用于静态分析的 ELF 仅清空了非加载段 `.comment`，不能把它当成运行对象。三份原始记录绑定实测对象。用 `compare` 可检查二者间的确切变换。重新计算证明不等于重新上卡。

`Machine.lean` 从 ELF 函数体的指令字执行到退出，逐包证明最终来源。两个分派目标使用相同执行器。见[整核证明与信任边界](STATUS.md#怎么看整核证据)。需要可构建 Lake 共享库的原生 Lean 工具链。静态译码和通用定理由 Lean 内核检查，闭合网格计算单独使用 `native_decide`，依赖编译器与运行时。收据的 `execution` 同时给出代码哈希和两组公理。

### 重新构建和采集

以下仍从 `hcu/` 执行。第一步只需 Python，可在联网机器完成，再将生成的 `kernel.hip` 按相对路径同步到有 DTK 的 Linux 环境。也可向 `prepare.py` 传入 `--source 路径` 使用固定版本的本地原文件。两种方式都校验完整文件及剥离主机代码后的 SHA-256。

```sh
python examples/masked/prepare.py
source /opt/dtk/env.sh
bash examples/masked/build.sh
python tools/deepgemm.py compare --inputs hygon_tmp/masked
```

实测 DCC 26.04.0-0，gfx938，64 CU。设备对象 SHA-256 为 `608cf22bf1080cc17ed832f3add56f4a85a3a53ea00e0ea6b83f4e41f7192c8a`。编译器对上游 void 函数给出缺少显式 return 的警告。不同工具链输出变化时停止，先重新审查。只运行自己刚构建的驱动。每一批前都按上文核对空卡状态，逐条执行。脚本拒绝覆盖已有记录，如需重复测试，可在 prepare、build、run 中指定同一新输出目录。

```sh
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} bash examples/masked/run.sh base
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} bash examples/masked/run.sh holdout
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} bash examples/masked/run.sh persistent
```

将上述输出中的 `kernel.co`、`kernel.asm`、`base.txt`、`holdout.txt`、`persistent.txt` 同步至装有 Lean 的本地机器的同一目录，然后运行

```sh
python tools/deepgemm.py collected --inputs hygon_tmp/masked
```

上面两种重放都会独立执行两次分析。若需要分别保存和验证证据，使用 `python -m hcu_verify.whole check hygon_tmp/masked hygon_tmp/run1`，第二次将 `check` 改为 `replay`。入口名已固定。前两批使用 128 个工作组，第三批用一个工作组反复取任务，覆盖跨专家切换。手动指定的工作组数与框架实际选择无关。输入、写回区、保护字、整核模型和反例见[验收记录](STATUS.md)。

### 两个内核的分派和独立重放

在同一 [dispatch.inc.cuh](https://github.com/HYGON-AI/deepgemm-das/blob/36a6ce44f6f6738c853e6e56ae12300fef2f46ea/csrc/arch/gfx936_gfx938_shared/m_grouped_bf16_gemm_nt_masked/dispatch.inc.cuh) 中，模式 2000 根据 `expected_m_per_group` 选择内核。对相同的 M=129、N=512、K=640、有效行 129 和 67，提示值 64 选 `small_m`，65 选 `prefetch`。2001、2002 分别强制选前者和后者。[测试](examples/masked/dispatch_probe.py) 从 C++ 入口发起四次调用，用实际 HIP 事件检查分派。完整符号名中的前缀均为 `grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_`，后缀分别为 `small_m_kernel` 和 `prefetch_kernel`。

`python tools/accept.py --deepgemm` 已含这个检查。要单独重放，在本目录执行以下命令，使用新目录名。

```sh
lake build Hcu
python -m hcu_verify.dispatch hygon_tmp/new-dispatch
```

要从头重建，先在有网络的机器执行第一行，或加 `--source` 指向完整预取头文件并在其旁边放置另外两个原文件。将新生成的三个头文件按相同路径放到 Linux。示例使用 DTK、带 HIP 的 PyTorch 和 hipprof。扩展只为调用上游 C++ 分派增加 Python 绑定并替换两个 CUDA 头文件路径。这里未调用上游整包的 Python 自动调优。每次启动前都要按[设备检查要求](#在设备上复现)确认空闲卡，旧记录请单独保留。

```sh
python examples/masked/prepare.py --dispatcher
source /opt/dtk/env.sh
bash examples/masked/extension.sh
cd hygon_tmp/masked
mkdir -p profiles
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hipprof -d ./profiles -o ./dispatch --output-type 0 --hip-trace python -B ../../examples/masked/dispatch_probe.py
cd ../..
```

把 `hcu_masked_dispatch.so`、`launches.json`、`dispatch.json` 从这个目录同步至本地同一相对路径。在已经构建 Hcu 的机器执行以下命令。它核对归档与实际设备对象的关系、调用顺序和结果，重做一次检查。动态库只按字节读取。

```sh
python -m hcu_verify.dispatch hygon_tmp/new-choice --inputs hygon_tmp/masked
```

### 用真实内核区分舍入模型

单条 BF16 MMAC 的新实验可直接用 `python examples/mmac/arithmetic.py` 重放。它用整数比较原始 FP32 和分组模型，并检查每条指令的误差。包含[推翻无条件 8+8 模型的三项样本及 Lean 证明说明](STATUS.md#单条-mmac-的反例与替代误差前提)。如需重新采集，先在带 DTK 的环境里编译并核对输出的唯一 MMAC，然后在确认空闲的单卡上执行探针。将下方 DEVICE 设置成选定的物理编号。

```bash
bash examples/mmac/arithmetic.sh
python examples/mmac/arithmetic.py --input hygon_tmp/arith/sample.bin
HIP_VISIBLE_DEVICES="${DEVICE:?select idle GPU}" hygon_tmp/arith/probe hygon_tmp/arith/sample.bin hygon_tmp/arith/sample.raw
python examples/mmac/arithmetic.py --read hygon_tmp/arith/sample.raw
sha256sum hygon_tmp/arith/sample.*
```

离线只需在本目录执行 `python -m hcu_verify.round_bounds`。它读取 [1,024 列原始 BF16 位串](tests/deepgemm/rounds.json)，逐列比较 6 个候选模型，并用有理数重算 [Lean 给出的误差界](integration/Accumulation.lean)。`accept.py --deepgemm` 会把这份比较放进验收文件的 `cancellation` 字段。

重新采集需要上一步刚编译的相同 Torch 扩展，工具会检查其完整摘要。先检查卡，再在有 DTK 的 Linux 环境执行。若本地做分析，仅需同步新生成的 `rounds.json`。

```sh
cd hygon_tmp/masked
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} python -B ../../examples/masked/round_probe.py
cd ../..
python -m hcu_verify.round_bounds hygon_tmp/masked/rounds.json
```

探针将同一组消去样本分别交给模式 2001 和 2002。每个专家的 A 各行均为全一向量，便于验证所有有效行逐位一致后仅存一行。两内核或同行间不一致、输入及保护区改变、尾部政策不符时停止。这个实验考察累加与写回，不能用来验证任意 A 行地址。

## 布局与同步实验

不接卡可执行 `python examples/protocol/check.py --archived`。它校验[已提交的设备代码、反汇编和日志](tests/protocol/)，检查直接写入 LDS、DS 屏障、B 的部分等待和 small_m 描述符对照。六种模式各四轮。离线验收 `--deepgemm` 会把校验结果写入收据的 `protocol` 字段。重新上卡需编译主机程序。

布局探针的离线入口是 `python -m hcu_verify.layout`。它校验 189 组预期日志与实测摘要、两个大索引、三个函数的完整符号字节及 Lean 证明。添加 `--image` 会对比重新编译的三个符号，编译器变化可能导致不匹配。

以下命令在带 DTK 的 Linux 环境中执行。编译时屏蔽设备。两条实际运行命令各自需要复查空卡。若本地运行检查器，将相应目录按相同路径同步回来。

```sh
source /opt/dtk/env.sh
mkdir -p hygon_tmp/layout
HIP_VISIBLE_DEVICES=-1 hipcc -std=c++17 --offload-arch=gfx938 -O3 examples/layout/layout.hip -o hygon_tmp/layout/probe
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/layout/probe > hygon_tmp/layout/run.txt
/opt/dtk/aillvm/bin/llvm-objcopy --dump-section .hip_fatbin=hygon_tmp/layout/obj.bundle hygon_tmp/layout/probe hygon_tmp/layout/inspect
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
    --input=hygon_tmp/layout/obj.bundle --output=hygon_tmp/layout/probe.co
python -m hcu_verify.layout hygon_tmp/layout/run.txt --image hygon_tmp/layout/probe.co

bash examples/protocol/build.sh
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/protocol/probe > hygon_tmp/protocol/run.txt
python -B examples/protocol/check.py hygon_tmp/protocol
```

## FlashAttention 的实测与重放

离线执行 `python tools/accept.py --attention`。仓库的[实测摘要](tests/attention.json)包含 6 组输入规格、4 路误差统计、24 次启动对应的函数摘要和反向 dO·O 局部配对。检查器重算各路元素数，核对误差记录、特化与读写顺序，再生成和重放 `Dot.lean`。[主核数据](tests/attention_main.json) 记录 12 个前向、dQ、dK/dV 函数的指令依赖，生成 `Main.lean`。[控制流投影](tests/attention_sync.json) 另生成 `Synchrony.lean`，按函数体列出仍需证明组内一致的条件分支。[dense 标量投影](tests/attention_dense.json) 生成 `Dense.lean`，对长度 128 的前向、dK/dV 和 dQ 检查退出、每次 MMAC 和屏障顺序，任意 wave 交错在该事件模型中的进展，以及[给定入口寄存器、布局及互不重叠前提下的全网格逐字节唯一性](Hcu/Check/Output.lean)。[写回数据投影](tests/attention_pairs.json) 生成 `Payload.lean`，核对 56 个主输出存储对应的高低半字。私有模式还从[三个尾段重建每条主输出的 64 位地址表达式](Hcu/Check/Address.lean)，核对[EXEC 恢复](Hcu/Check/Exec.lean)、转换和打包所用的指令字及寄存器是否被覆盖。[入口追踪](Hcu/Check/Entry.lean) 从第 0 条开始，在 dense 形状下推导上述寄存器来源。[联合检查](Hcu/Check/StoreJoin.lean) 按每个坐标核对地址和实际载荷，将 112 个半字追到最后的 MMAC 槽位及后续缩放。在 dense BF16 特化上，[逐项寻址](Hcu/Check/ReductionInput.lean)还将每个 MMAC 的 16 项映射到实际转置包。与 `--upstream` 联用时，同一份私有证明应用[数值定理](integration/Dense.lean)对照 FA2 的 O、dQ、dK、dV。详见[前提和误差公式](STATUS.md#dense-主核到-fa2-数值规格)。用 `hcu_verify.main_isa` 将私有环境的实际指令与这些依赖比对，要求相同版本的库和 DTK。与原始采集生成的证明和归约报告逐字节相同。该路径信任已导出的配对和统计，无法从摘要重新执行设备指令或重算逐元素误差。

上游数学接口用 `python tools/integrate.py` 检查。实机部分还需要 gfx938 对应的 HIP PyTorch、FlashAttention 和 hipprof。实测版本见[验收记录](STATUS.md)。仓库没有分发厂商运行库。以下命令从安装环境采集六组前反向结果，检查实际分派的入口并提取用于逐条检查的反汇编。首次运行前确认空闲卡，选择一个空的记录目录。

```sh
source /opt/dtk/env.sh
mkdir -p hygon_tmp/fa1/tmp
cd hygon_tmp/fa1
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hipprof -d ./tmp -o ./dispatch --output-type 0 --hip-trace python -B ../../examples/attention/probe.py
HIP_VISIBLE_DEVICES=-1 python -B ../../examples/attention/inspect_dispatch.py --main
cd ../..
```

另可从 `hcu/` 复核第一组 dense 的[启动记录](tests/attention_launch.json)。需要 DTK 的 roctracer 头文件和库、g++、Python msgpack。前两步在不使用设备的情况下检查扩展摘要、ELF 符号、参数及工作组描述符，并构建观察器。第三步按上述设备检查流程重新选空卡后运行。它只在当前进程的测试期间注册回调，按四个已核对的符号筛选调用，记录网格、长度和三个指针是否为空。同时检查四个输出地址字段均四字节对齐、32 KiB 内不回绕、区间互不相交，且行、头步长分别是 128、64 个元素。字段检查失败就退出。只输出核对结果，地址和参数块不会写入文件。

```sh
HIP_VISIBLE_DEVICES=-1 python -B examples/attention/abi.py --metadata-only
g++ -std=c++17 -fPIC -shared -D__HIP_PLATFORM_AMD__ -I/opt/dtk/include examples/attention/abi.cpp -L/opt/dtk/lib -lroctracer64 -lamdhip64 -o hygon_tmp/fa1/observe.so
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} python -B examples/attention/abi.py --library hygon_tmp/fa1/observe.so --out hygon_tmp/fa1/launch.json
cmp tests/attention_launch.json hygon_tmp/fa1/launch.json
```

把 `observations.json`、`dispatch.json`、`objects.json`、`dot-*.asm`、`main-*.asm` 同步回本地的 `hygon_tmp/fa1/`。构建完成后，`attention` 核对观测和分派，`dot` 从指令中追踪加载、局部乘加与跨 lane 归约的配对关系，`export` 将这次运行的摘要写入新文件。不同启动的原始记录散列通常不同。

```sh
lake build Hcu
python -m hcu_verify.attention check hygon_tmp/fa1 hygon_tmp/fa1/bound
python -m hcu_verify.attention replay hygon_tmp/fa1 hygon_tmp/fa1/bound
python -m hcu_verify.main_isa hygon_tmp/fa1
python tools/accept.py --deepgemm --attention-isa hygon_tmp/fa1 --dot-root hygon_tmp/fa1 --wide-dot --upstream
python -m hcu_verify.dot check hygon_tmp/fa1 hygon_tmp/fa1/linked
python -m hcu_verify.dot replay hygon_tmp/fa1 hygon_tmp/fa1/linked
python -m hcu_verify.attention_archive export hygon_tmp/fa1/public.json --from-run hygon_tmp/fa1
```

同时提供 `--dot-root` 和 `--upstream` 时，额外执行[四核联合定理](integration/Chain.lean)。`--dot-root` 指向 `dot-*.asm` 所在目录，可与主核目录不同。省略它就不会检查 Δ 的实际生产者。`--wide-dot` 还要求同一目录包含头维 128、长度 129 的 BF16 行点积反汇编，用来检查有效行与填充写。新增的 `dot_layout` 回调要求 O、dO、Δ 跨核指针一致、点积比例为 1 且布局正确。密集和因果用例均已再次上卡通过 12 项检查。`--attention-isa` 本身还检查因果 D128 三个主核的 144 个 BF16 写点，详见[验证范围](STATUS.md#因果-d128-的写回打包)。复测时需要重新编译观察器。

私有实码回放还会对 412 条链的 1648 个累加分量追溯清零、搬运、缩放与上轮结果。六个 BF16 主核另检查 200 条写指令的 400 个半字如何由同一次执行的累加结果得到。详见[初值与递推](STATUS.md#attention-累加器从哪里开始)、[写回表达式](STATUS.md#attention-从累加器到-bf16-写回)和[逐坐标的动态回溯与行点积交接](STATUS.md#attention-每个输出坐标对应哪次写入)。

使用 `--attention-isa` 时还会在内存里把完整的指令字交给 Lean 核对，两次计算必须一致。原始汇编不会写入验收目录。记录中 `private` 标明该步骤额外的编译器信任。去掉该选项并使用 `--attention` 即只运行可公开重放的部分。

单独复现实机交换实验时，在 `hcu/` 下执行。构建不使用设备。启动前连续检查两次进程、利用率、显存和健康状态，只把确认空闲的物理卡号赋给 `IDLE_DEVICE`。使用新的输出目录或先保留原始记录。

```sh
bash examples/attention/gather.sh
(cd hygon_tmp/gather && HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} ./probe > observed.txt)
python examples/attention/exchange.py hygon_tmp/gather
```

没有硬件时执行 `python examples/attention/exchange.py`，根据候选映射生成所有标签的期望摘要并核对[观测记录](tests/exchange.json)。

### 连续分组 BF16 的取数、点积、缩放与写回

在 `hcu/` 下运行 `python -m hcu_verify.contiguous --fetch`。只读入[固定版本的海光公开 CO](https://github.com/HYGON-AI/deepgemm-das/blob/36a6ce44f6f6738c853e6e56ae12300fef2f46ea/deepgemm/hsa/gfx938/DeepGemm_W16A16_BF16_PERCHANNEL_ASM_TN_MT256X256X64_BF16.co)，不会加载执行。也可以把这个文件保存为 `contiguous.co` 后离线执行。下列第一条仅在额外比对 DTK 输出时需要。

```sh
/opt/dtk/aillvm/bin/llvm-objdump -d --mcpu=gfx938 contiguous.co > contiguous.asm
python -m hcu_verify.contiguous --image contiguous.co --asm contiguous.asm
python tools/accept.py --deepgemm --contiguous contiguous.co
```

省略 `--asm` 时使用[行宽位图](tests/contiguous.widths)，位 1 表示第 i 行占两个 DWORD，最低位在前。CO、位图均校验 SHA-256。统一验收对这份 CO 独立重放两次，范围见[验证状态](STATUS.md#连续分组的内块控制流)、[逐项取数示例](STATUS.md#连续分组的输入与缩放)和[三种真实机器字入口回放](STATUS.md#连续分组从入口到退出)。[输入读取证明](STATUS.md#连续分组从入口文件到物理乘积流)从生产与消费 wave 的入口寄存器计算每对输入的地址，再独立反解半字所属的张量坐标。

先按上游集成步骤准备依赖。用 `python -m hcu_verify.contiguous --image contiguous.co --upstream` 把同一 CO 的整块网格证明接到四个普通和两个连续分组 BF16 入口的数学规格。也可执行 `python tools/accept.py --upstream --contiguous contiguous.co`。回执的 `nv_bf16_contract` 指明已实例化[条件比较及填充差异](STATUS.md#连续分组的工作组分派及上游对照)。它不改变 [CASES.md](CASES.md) 里尚未闭合的声明。

#### 检查一份实际的专家行表

先准备上游 Lean 依赖。下面两条命令均在 `hcu/` 运行，`--layout` 隐含 `--upstream`。已有 CO 时可把 `--fetch` 换成 `--image contiguous.co`。

```sh
python -m hcu_verify.contiguous --fetch --layout examples/contiguous/switch128.json
python -m hcu_verify.contiguous --fetch --layout examples/contiguous/aligned.json
```

第一条预期退出 1，`routing.first` 给出零起始坐标、两个专家号和可区分两者的点积，`routing.conflicting_rows` 为 128 到 255。第二条预期退出 0，只说明有效行的专家路由一致。固定反例 `active_switch` 与用户传入的 `routing` 分开报告。统一验收的 PASS 表示成功复现所列结论，包括明确显示的 REFUTED。详见[反例和实测](STATUS.md#连续分组在第-128-行切换专家)。

输入文件为一维 JSON 整数数组，长度 M 取 256 至 2816 之间的 256 的整数倍，N=K=4096。有效专家为 0 到 3，填充为 -1。每 256 行的首行必须有效。超出当前模型的输入以退出码 2 报告，不能算通过。冲突表示存在能区分专家的输入。相同权重可能掩盖现象。另看 `layout_tolerance.nonunit_scales`，它固定所有专家的权重和 token 为 1，独立检查尺度选择是否出错。详见[两次乘法和舍入区间](STATUS.md#非单位尺度能否区分选错专家)。

要复测设备，使用装有 gfx938 DTK、匹配的 PyTorch 和 ninja 的 Linux 环境。从 `hcu/` 开始。准备阶段从固定提交获取六个文件并逐个检查 SHA-256。若运行环境不能联网，可先用 `python /path/to/dispatch_probe.py fetch` 在可联网机器的空目录取齐，按原文件名放入工作目录。

```sh
src="$PWD/examples/contiguous"
work=$(mktemp -d "$PWD/contiguous-run.XXXXXX")
cd "$work"
bash "$src/run.sh" prepare
```

每次启动前均需间隔检查两次 `hy-smi`、`hy-smi --showpids`、`hy-smi --showmeminfo vram` 和 `hy-smi --healthcheck`。有未归属进程或无法确认空闲时停止。仅将已确认健康、无进程、无负载且显存空闲的一张卡的编号赋给 `IDLE_DEVICE`。下面三次启动分开执行，各自重新确认。

```sh
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} bash "$src/run.sh" direct
diff -u "$src/direct.txt" direct.txt
```

```sh
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} bash "$src/run.sh" dispatch
```

```sh
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} bash "$src/run.sh" scales
```

`scales` 直接调用 C++ 接口，用完全相同的专家权重单独区分尺度来源，输出 [scales.json](examples/contiguous/scales.json)。[三组记录的解释与局限](STATUS.md#连续分组写回前的第二次行表读取)包括第 128 行切换测试和最后一行切换测试。离线验收会读取并检查归档，复测如有变化应保留新旧差异。

`direct` 直接加载 CO。`dispatch` 在隔离的绑定中执行公开 Python 函数和编译后的 C++ 分派，输出 `dispatch.json`，不包含整包初始化逻辑。[分派记录](examples/contiguous/dispatch.json)与[直接启动](examples/contiguous/direct.txt)均检查有效行与哨兵。保留新观测与原始记录的差异，尤其是第 128 行换专家的两个方向。

#### 独立硬件探针

M0 轮转的[独立探针](examples/protocol/rotate.hip)在 gfx938 的 DTK 环境下用 `bash examples/protocol/rotate.sh` 编译。这条命令禁用设备执行并打印 LDS 加载、等待、屏障和读取的反汇编。确认目标卡无进程、空闲、显存无占用且健康，间隔后复查，再只暴露该卡运行 `HIP_VISIBLE_DEVICES="$idle" hygon_tmp/rotate/probe`。idle 应为检查过的单个设备号。若轮转模型吻合，16 行输出均应有 mismatches=0，rotation 为 0 时 linear=0，非零时 linear=262144。探针不执行公开 CO。DTK 对保留寄存器 m0 的 clobber 会给出警告，请核对内联汇编中设置和恢复 m0 的指令。

[估商探针](examples/protocol/quotient.hip) 用 `bash examples/protocol/quotient.sh` 编译。确认所选卡再次通过两次空闲检查后运行 `HIP_VISIBLE_DEVICES="$idle" hygon_tmp/quotient/probe`。每种模式覆盖全部条带高度和 144 种网格，共 1,030,896 组输入。模式 0 故意让不同 lane 使用不同输入且指令紧邻，实测出现错误。模式 1 加 `s_nop 3` 作对照。模式 2–5 复核同一 wave 使用相同输入时首 lane 的值，任何 `bad` 非零都会导致失败。`split` 非零表示其他 lane 有分歧。见[六组观测和首 lane 的证明条件](STATUS.md#估商对首个活跃-lane-的依赖)。

### 因果行点积的实机启动检查

用上述 `abi.cpp` 重新编译观察器。先在无卡模式核对 896 字节的前向参数段和三个 816 字节的反向参数段。确认所选卡空闲后，再运行第二条。若有同机器字的别名，必须匹配实际启动符号的摘要。

```sh
HIP_VISIBLE_DEVICES=-1 python -B examples/attention/abi.py --metadata-only --wide-dot
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} python -B examples/attention/abi.py --wide-dot --library hygon_tmp/fa1/observe.so --out hygon_tmp/fa1/causal-launch.json
cmp tests/attention_causal_launch.json hygon_tmp/fa1/causal-launch.json
```

新回调还在终端报告 `causal forward flags 255` 和 `causal output flags 65535`，检查前向 2×1×3 网格和四个输出的布局。复测前请重新编译回调。见[反向八组写回及数值传递](STATUS.md#因果反向的寄存器与写回)。见[尾块写入及跨核读取](STATUS.md#因果前向的最后一行)。[行点积记录](tests/attention_causal_launch.json) 的网格为 2×1×2，块为 256×1×1。12 项标志覆盖点积比例、参数、地址范围、跨核 O/dO/Δ 对应关系、行跨度 256 和头跨度 128。两个 66,048 字节的输入区间均与 2,048 字节的 Δ 区间分离。O、dQ、dK 和 dV 各 33,024 个元素，本次运行均在脚本的回归阈值内。另加的 `sequence` 检查四个选定符号的提交顺序、流句柄和 Q/K/V、LSE 地址是否相同。旧版回执不含该字段，现将终端复测结果单独保存在[设备观测](tests/gfx938_protocol.json)的 `abi` 中。它不能证明异步执行完成或者中间没有其他写入。

[因果反向重访探针](examples/protocol/kv_visit.hip) 用 `bash examples/protocol/kv_visit.sh` 离线编译并检查指令。确认目标卡健康、无进程或显存占用、负载为零，间隔后再检查一次，随后仅对该卡运行 `HIP_VISIBLE_DEVICES="${idle:?}" hygon_tmp/kv_visit/probe`。输出和 [kv_visit.txt](tests/kv_visit.txt) 对比。[写回与顺序证明](STATUS.md#因果反向的行分派与重复写入)在 `--attention-isa` 下随实码回放。

[因果前向 LSE 的寄存器来源和误差界](STATUS.md#lse-是怎样算出来的)说明如何把实际写出的 v72 与 NV 的行对数规格对照，并用改变一次跨 lane 取数的变体验证检查器。

[反向 dQ 的统计量地址](STATUS.md#dq-如何读取前向统计量)和 [dK/dV 的倒序预取](STATUS.md#dk-和-dv-的倒序预取)说明了两种不同的行跨度以及两个偏移错误的离线反例。新版 D128 观察器加查前向空指针与缩放字、两次反向的布局和网格。[实机归档](tests/attention_causal_launch.json) 中 `normalization=3` 和 `stat_inputs=16383`，标准重放强制检查两个字段。旧记录仍可用 `attention_archive.launches` 单独查看，此时 `statistic_inputs_observed=false`。

[从 Δ 到反向 MMAC 的 BF16 输入](STATUS.md#从-δ-到反向-mmac-的-bf16-输入)继续检查请求完成、行号、减法、乘法和两种精度的舍入。两例同时改指令和数据流的错误仍能通过局部解码，Lean 能证明选错行使局部结果从 0 变成 128。

[dQ 使用前向 LSE 的证明](STATUS.md#dq-如何把-lse-传到概率和-ds)从真实换底指令追到反向 MMAC 的 BF16 输入，包含改一位符号的局部反例及误差前提。

[dK 和 dV 的跨轮概率证明](STATUS.md#dk-和-dv-如何在同一轮取到概率)说明反向预取、Δ 的访问次数和两个半字如何关联，以及同时改动两条指令后为什么会读错一行。

[反向指数换底和加载偏移反例](STATUS.md#反向换底系数来自哪个字段)给出 D128 两次反向启动的四个实测字、等待与广播路径、独立 NV 分数和 FP32 系数差异。

[dP 的八次 MMAC](STATUS.md#dp-的八次-mmac-如何进入-ds-的误差界)从减法操作数回到 128 对输入，分别统计乘积差与各次累加误差。

[反向 QK 分数与掩码](STATUS.md#qk-分数从哪个寄存器来)追踪两条分支的 MMAC 来源，核对 dK 和 dV 的坐标和可见性，并说明改错寄存器或索引时的后果。

[dQ 的掩码与 LDS 取数](STATUS.md#dq-的掩码和-lds-读取如何交叉检查)从 MMAC 选 lane 推导键列，分别注入掩码和取数错误。

[反向掩码选择与 NV 可见性](STATUS.md#选择位怎样决定进入-fma-的分数)把实际分支、每次比较和分数来源接起来，并用同一条指令的两个错误选择检验规格。
