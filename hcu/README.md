# HCU-TensorLean · gfx938

This backend checks a restricted family of masked copies using a device ELF and Lean 4. It also includes an optional TensorLean spec adapter, a BF16 MMAC basis experiment and a two-wave LDS experiment. See [current scope](STATUS.md).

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
lake -d ../lean exe cache get Mathlib.Algebra.Field.Defs Mathlib.Order.WithBot Mathlib.Data.Fin.Basic Mathlib.Data.Int.Log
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
```

每批运行前用 `hy-smi`、`hy-smi --showmeminfo vram`、`hy-smi --healthcheck` 和宿主机的 `hy-smi --showpids` 复核。只有确认设备健康、无对应进程和工作负载且显存处于空闲基线，才将 `IDLE_DEVICE` 设为该卡号。共享节点若状态变化先停止。下列片段一次运行一个例子。注意检查已选设备的 PCI 地址。

```sh
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/copy/probe hygon_tmp/copy/copy33.co 33 64
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/copy/probe hygon_tmp/copy/copy65.co 65 128
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/mmac/probe hygon_tmp/mmac/basis.co > hygon_tmp/mmac/pairs.csv
HIP_VISIBLE_DEVICES=${IDLE_DEVICE:?} hygon_tmp/lds/probe hygon_tmp/lds/pingpong.co
```

把三份产物目录按相对路径同步到本地，核对 SHA256 后运行以下命令。MMAC 与 LDS 当前只生成实验或结构诊断，不能用作 Copy 证明的输入。

```sh
python -m tests.live hygon_tmp/copy hygon_tmp/checked
python -m hcu_verify.mmac hygon_tmp/mmac/pairs.csv
python -m hcu_verify.flow hygon_tmp/lds/pingpong.co hygon_tmp/lds/pingpong.asm --entry pingpong
```

[示例夹具](tests/fixture.py) 由自己的 Copy33 设备对象生成，只将不在任何加载段内的编译器注释区置零，便于脱离节点复查。它与原始文件摘要不同，不能互换证书。可用 `python tests/fixture.py hygon_tmp/copy/copy33.co` 核对首次构建。工具链不同导致对象变化时重新 capture。不要把内部镜像、原始日志或运行数据提交到公开仓库。
