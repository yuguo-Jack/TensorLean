# HCU-TensorLean · gfx938

从 DTK 导出的设备 ELF 出发，检查 Copy、双 wave LDS 和 BF16 MMAC 三种受限程序。另有[海光公开版 DeepGEMM 复现入口](#复现海光公开版-deepgemm)。先看[验收记录](STATUS.md)，了解哪些结论由 Lean 检查，哪些只是特定硬件的观测。

**从干净仓库开始。** 所有命令以仓库的 `hcu/` 目录为工作目录，明确写出 `cd hcu` 的片段从仓库根目录开始。`hygon_tmp/` 只保存生成文件，已由 Git 忽略。离线测试所需输入都在 `tests/`，带卡命令的输入由对应构建脚本生成。

## 一条命令复查本版

在本目录执行，需要 Python 3.10+、requirements.txt 中的两个库和仓库指定的 Lean 工具链。检查器不会运行输入对象。

```sh
python -m pip install -r requirements.txt
python tools/accept.py --deepgemm
```

命令在全新目录写出 `acceptance.json`。只有构建、测试、三个小程序和选中的 DeepGEMM 独立重放都成功才写收据。省略 `--deepgemm` 可只跑基础套件。给定 `--out` 时路径必须尚不存在。已准备好原仓依赖和 proofs 子模块时，加 `--upstream` 检查原仓版本、三个 KernelSpec 实例和有条件的累加误差界。离线通过不代表完成设备实测。

| 入口 | 结论 | 检查位置 |
|---|---|---|
| copy_words | 给定长度的搬运与越界反例，任意提交顺序 | [Copy](Hcu/Check/Copy.lean) |
| pingpong | 按机器字解出全 wave 路径，检查循环、屏障顺序和槽来源 | [PingPong](Hcu/Check/PingPong.lean) |
| tile | 32×32 输出的唯一写者、读写范围、理想整数点积及写回反证 | [Tile](Hcu/Check/Tile.lean) |
| masked prefetch | 真实预取内核的八组离线重放、条件性整核证书 | [Reduction](Hcu/Check/Reduction.lean) 和 [MaskedLoop](Hcu/Check/MaskedLoop.lean) |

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

[适配定理](integration/CopySpec.lean) 使用上游真实的 `Spec.Tensor`、`Spec.KernelSpec` 和 `@[kernel]`。X、原始 Y 都是长度为 cap 的张量。`f_math` 从头定义应保留或复制的元素。工具还将该通用定理实例化到测试镜像的 Copy33 机器字。`tools/inventory.py` 按 Git 树及 gitlink 查版本漂移，输出 `hygon_tmp/nv-inventory.json`。上游完整构建另见[原仓说明](../README.md)。

## 在设备上复现

以下在带 DTK 的 Linux 容器中执行。只编译和加载自行审阅的示例。构建阶段屏蔽 GPU，显式解开 `hipv4-amdgcn-amd-amdhsa--gfx938`。反汇编器路径可用 `OBJDUMP` 指定。

```sh
source /opt/dtk/env.sh
bash examples/copy/build.sh
bash examples/mmac/build.sh
bash examples/lds/build.sh
bash examples/tile/build.sh
bash examples/memory/build.sh
```

每批运行前用 `hy-smi`、`hy-smi --showmeminfo vram`、`hy-smi --healthcheck` 和宿主机的 `hy-smi --showpids` 复核。只有确认设备健康、无对应进程和工作负载且显存处于空闲基线，才将 `IDLE_DEVICE` 设为该卡号。共享节点若状态变化先停止。下列片段一次运行一个例子。注意检查已选设备的 PCI 地址。

```sh
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/copy/probe hygon_tmp/copy/copy33.co 33 64
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/copy/probe hygon_tmp/copy/copy65.co 65 128
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/mmac/probe hygon_tmp/mmac/basis.co > hygon_tmp/mmac/pairs.csv
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/lds/probe hygon_tmp/lds/pingpong.co
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/tile/probe hygon_tmp/tile/tile.co
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/tile/probe hygon_tmp/tile/tile.co scan > hygon_tmp/tile/scan.csv
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/memory/probe hygon_tmp/memory/memory.co
```

把对应产物按相对路径同步到本地，核对 SHA256 后运行以下命令。flow 命令给出诊断，正式证明用 kernels 命令。

```sh
python -m tests.live hygon_tmp/copy hygon_tmp/checked
python -m hcu_verify.mmac hygon_tmp/mmac/pairs.csv
python -m hcu_verify.flow hygon_tmp/lds/pingpong.co hygon_tmp/lds/pingpong.asm --entry pingpong
python -m hcu_verify.kernels check pingpong hygon_tmp/lds/pingpong.co hygon_tmp/real-lds
python -m hcu_verify.kernels replay pingpong hygon_tmp/lds/pingpong.co hygon_tmp/real-lds
python -m hcu_verify.kernels check tile hygon_tmp/tile/tile.co hygon_tmp/real-tile
python -m hcu_verify.kernels replay tile hygon_tmp/tile/tile.co hygon_tmp/real-tile
python -m hcu_verify.numerics hygon_tmp/tile/scan.csv
```

[示例夹具](tests/fixture.py) 由本项目的 Copy33、Tile 和 PingPong 设备对象生成，只将不在任何加载段内的编译器注释区置零，便于脱离节点复查。它与原始文件摘要不同，不能互换证书。可用 `python tests/fixture.py hygon_tmp/copy/copy33.co` 核对首次构建。工具链不同导致对象变化时重新 capture。不要把内部镜像、原始日志或运行数据提交到公开仓库。


## 复现海光公开版 DeepGEMM

上游选取 [HYGON-AI/deepgemm-das 固定提交的内核文件](https://github.com/HYGON-AI/deepgemm-das/blob/36a6ce44f6f6738c853e6e56ae12300fef2f46ea/csrc/arch/gfx936_gfx938_shared/m_grouped_bf16_gemm_nt_masked/bm64_bn256_bk128_prefetch.inc.cuh)。完整文件的 Git blob 为 `193379fed55563c9972ac758c66dc00dd456e966`。选用 `grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernel`，两个专家、分组掩码、打包 B、4 个 wave64、32 KiB LDS 和两级预取。在 Python 侧绕过 PyTorch 主机封装，独立生成 HIP 设备翻译单元。硬件记录来自直接加载该对象。框架分派、其他内核及任意 M/N/K 均超出本证书范围。

### 无 GPU，无 DTK

在装好依赖的干净检出中执行下面的命令。无需自备 `hygon_tmp` 或设置环境变量。

```sh
cd hcu
python -m pip install -r requirements.txt
python tools/deepgemm.py offline
```

脚本读取仓库里的[离线输入与许可](tests/deepgemm/README.md)，构建 Lean，从入口解释 8 组，生成 `Whole.lean`、每组 `Trace*.json` 与 `Grid*.lean`，再独立重做并比对。末行显示新建报告目录。用于静态分析的 ELF 仅清空了非加载段 `.comment`，不能把它当成运行对象。三份原始记录绑定实测对象。用 `compare` 可检查二者间的确切变换。重新计算证明不等于重新上卡。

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
