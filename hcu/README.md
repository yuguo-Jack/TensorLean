# HCU-TensorLean · gfx938

从 DTK 导出的设备 ELF 出发，检查 Copy、双 wave LDS 和 BF16 MMAC 三种受限程序。另有真实 masked GEMM 计算段及 K 循环的条件证明。先看[验收记录](STATUS.md)，了解哪些结论由 Lean 检查，哪些只是特定硬件的观测。

## 一条命令复查本版

在本目录执行，需要 Python 3.10+、requirements.txt 中的两个库和仓库指定的 Lean 工具链。检查器不会运行输入对象。

```sh
python -m pip install -r requirements.txt
python tools/accept.py
```

命令在全新目录写出 `acceptance.json`。只有构建、测试、三份证明及独立重放都成功才写收据。给定 `--out` 时路径必须尚不存在。已准备好原仓依赖和 proofs 子模块时，加 `--upstream` 检查原仓版本、三个 KernelSpec 实例和有条件的累加误差界。离线通过不代表完成设备实测。

| 入口 | 结论 | 检查位置 |
|---|---|---|
| copy_words | 给定长度的搬运与越界反例，任意提交顺序 | [Copy](Hcu/Check/Copy.lean) |
| pingpong | 按机器字解出全 wave 路径，检查循环、屏障顺序和槽来源 | [PingPong](Hcu/Check/PingPong.lean) |
| tile | 32×32 输出的唯一写者、读写范围、理想整数点积及写回反证 | [Tile](Hcu/Check/Tile.lean) |
| masked prefetch | 寄存器、部分等待、双槽循环和精确前缀和。真实对象需另供 | [Reduction](Hcu/Check/Reduction.lean) 和 [MaskedLoop](Hcu/Check/MaskedLoop.lean) |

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


## 真实 masked BF16 计算段

需要同一份受信任的 gfx938 预取设备对象、DTK 反汇编文本和设备入口名。位置从函数入口开始计字节。分析器用 ELF 动态符号、描述符以及函数原始字节核对反汇编，构造基本块并检查候选区间没有内部跳转入口。随后将指令分组与原始机器字送入 Lean。只在能找到规定的 16 次缓冲加载、128 次 MMAC 及对应等待时使用。

```sh
python -m hcu_verify.survey "$CO" "$ASM" --entry "$ENTRY"
python -m hcu_verify.reduction check "$CO" "$ASM" hygon_tmp/k-slice --entry "$ENTRY"
python -m hcu_verify.reduction replay "$CO" "$ASM" hygon_tmp/k-slice --entry "$ENTRY"
```

`conditional_register_slice` 只覆盖记录中的半开区间。反汇编器、区间选择、ABI 和装载过程在 Lean 之外。在 check 和 replay 两条命令末尾都加 `--loop`，可对匹配的特化继续证明 K 循环，生成 `conditional_k_loop`。两种报告须使用不同目录。控制流、条件和反例详见[验收记录](STATUS.md#k-循环如何复核)。

真实业务侧需另行提供分派记录。请勿将 `survey.json` 的结构统计当作执行证明。

[差分测试驱动](examples/masked/run.cpp) 使用 4 个指针、7 个 int 的特定 ABI。只应加载已审查且匹配该约定的已知程序。先构建主机端。每次实际运行前按上文单独检查空闲状态。先运行 base，在固定测试程序和设备对象后再运行 holdout。

```sh
mkdir -p hygon_tmp/masked
HIP_VISIBLE_DEVICES=-1 hipcc --offload-arch=gfx938 -std=c++17 -O3 examples/masked/run.cpp -o hygon_tmp/masked/probe
# 把经审查的设备对象和对应反汇编放在 hygon_tmp/masked/kernel.co 和 kernel.asm。
# ENTRY 为该对象中精确的设备入口名。在此目录分别执行以下两次，并在每次前检查空闲。
cd hygon_tmp/masked
sha256sum kernel.co probe > base.txt
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} ./probe kernel.co "$ENTRY" base >> base.txt
sha256sum kernel.co probe > holdout.txt
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} ./probe kernel.co "$ENTRY" holdout >> holdout.txt
```

`bad` 对照有效点积、已调度块内清零和块外保留。`inactive_changed` 对照全部无效行保持原值这一更强要求。后者非零时，要求保留旧值的调用方不能直接接受该实现。线上 ABI、生产源码、对象和原始运行日志均不随仓库分发。

同步目录后，在本地 hcu 目录复核两组日志、描述符、网格、调度范围和 K 循环。以下命令已启用循环检查。默认网格为 128，其他设备应根据独立获取的 CU 数量，在两条命令中用 `--expected-grid` 指定其两倍。若文件名、入口、驱动摘要、形状、掩码或检查结果对不上，命令失败。日志内容由主机提供，这些检查不会验证日志的真实性，也不检查业务进程是否实际选择该对象。

```sh
D=hygon_tmp/masked
python -m hcu_verify.masked check "$D/kernel.co" "$D/kernel.asm" "$D/base.txt" "$D/holdout.txt" "$D/checked" --entry "$ENTRY"
python -m hcu_verify.masked replay "$D/kernel.co" "$D/kernel.asm" "$D/base.txt" "$D/holdout.txt" "$D/checked" --entry "$ENTRY"
```
