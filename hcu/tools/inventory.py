"""Audit NV trees and enumerate parity work. Counts are not proof results."""

import collections
import argparse
import re
import json
from pathlib import Path
import subprocess

HCU = Path(__file__).resolve().parents[1]
REPO = HCU.parent
BASE = {
    "lean": "b11d331f1ca81866c92c98bf4b195f46a8ed3395",
    "specs": "89cc4fcc38116c1d2506ffaddce1237cc15bebad",
    "proofs": "948dc9e985b96bd908e6a716c627393b2a728504",
}
LAYERS = {
    "lean/PtxSem/Semantics": "Hcu/ISA + Hcu/Sem",
    "lean/PtxSem/Symbolic": "hcu_verify/analyze.py + Hcu/Check",
    "lean/Reconstruct": "Hcu/Reconstruct + Hcu/Check",
    "lean/Spec": "Hcu/Spec + integration",
    "lean/Frontend": "hcu_verify/capture.py + decode.py",
    "specs": "per-kernel mathematical specification",
    "proofs": "per-kernel theorem or counterexample",
}


def git(repo, *args):
    return subprocess.check_output(
        ["git", "-c", "core.quotePath=false", *args], cwd=repo, encoding="utf8"
    ).strip()


def inventory():
    for key, expected in BASE.items():
        if git(REPO, "rev-parse", "HEAD:" + key) != expected:
            raise SystemExit(
                f"{key} revision drift: review affected paths and update baseline"
            )
    if git(REPO / "proofs", "rev-parse", "HEAD") != BASE["proofs"]:
        raise SystemExit("initialize proofs at the pinned gitlink")
    if git(REPO, "status", "--porcelain", "--", *BASE):
        raise SystemExit(
            "modified upstream inputs: inspect git status before comparison"
        )
    for directory in BASE:
        submodule = directory == "proofs"
        repo = REPO / "proofs" if submodule else REPO
        for line in git(repo, "ls-tree", "-r", BASE[directory]).splitlines():
            header, rel = line.split("\t", 1)
            if not rel.endswith(".lean"):
                continue
            kind = "module"
            if submodule:
                if Path(rel).name not in ("Goal.lean", "BugDisproof.lean"):
                    continue
                kind = Path(rel).stem
            path = directory + "/" + rel
            layer = next(
                (
                    value
                    for prefix, value in LAYERS.items()
                    if path.startswith(prefix + "/")
                ),
                "library entry point",
            )
            record = {
                "path": path,
                "oid": header.split()[2],
                "kind": kind,
                "review_with": layer,
                "hcu_parity": "not certified",
            }
            if submodule:
                record.update(goals(REPO / path))
                classify(record)
            yield record


def goals(path):
    fam, kernel, variant = path.parts[-4:-1]
    body = path.read_text(encoding="utf8")
    names = re.findall(r"^#check\s+@?(\S+)", body, re.M)
    source = path
    if not names and path.stem == "BugDisproof":
        (module,) = re.findall(r"^import\s+(\S+)", body, re.M)
        source = path.parent / "Internal/Disproof/Disproof.lean"
        if module != ".".join((*path.parts[-4:-1], "Internal.Disproof.Disproof")):
            raise ValueError(path)
        text = source.read_text(encoding="utf8")
        namespace = re.findall(r"^namespace (\S+)", text, re.M)[-1]
        names = [
            namespace + "." + n for n in re.findall(r"^#print axioms (\S+)", text, re.M)
        ]
    if not names:
        raise ValueError("empty export " + str(path))
    groups = [name.split(".")[-2] for name in names]
    if path.stem == "Goal" and not {"Structural", "DRF", "DLF", "Concrete"} <= set(
        groups
    ):
        raise ValueError(path)
    return dict(
        family=fam,
        kernel=kernel,
        variant=variant,
        exports=names,
        roles=groups,
        export_file=source.relative_to(REPO).as_posix(),
        evidence=evidence(kernel),
    )


def evidence(kernel):
    if kernel in {"sm90_bf16_gemm_impl", "sm100_bf16_gemm_impl"}:
        return (
            "Masked",
            "9 次掩码执行和 2 次四专家启动，连续分组 64 种深度的符号寻址、K 置换、内块精确表达式及写互斥",
            "6 个普通或连续分组特化、任意浮点输入",
        )
    if kernel in {
        "pack_fp32_into_ue8m0",
        "transpose_and_pack_fp32_into_ue8m0",
        "transpose_fp32",
    }:
        return "Layout", "布局定理、64 位索引、标量指令、对齐探针", "目标库分派与机器地址等价"
    if kernel == "flash_bwd_dot_do_o_kernel":
        return (
            "Dot",
            "D64 联合，D128 长度 129，两个实例的字节写互斥和归约误差，三个变体的等待",
            "其他变体的寻址、动态掩码与浮点误差",
        )
    if kernel in {"FlashAttnFwdCombine", "FlashAttentionForwardCombine"}:
        return "Combine", "直接对接输出与 LSE", "分片调度、机器读写和精度"
    if kernel in {
        "FlashAttnFwdSm90",
        "FlashAttentionForwardSm90",
        "flash_fwd_splitkv_kernel",
    }:
        return "Attention", "复用在线 softmax 恒等式", "掩码与分片、ISA 和容差"
    if kernel in {
        "FlashAttnBwdSm90",
        "FlashAttentionBackwardSm90",
    }:
        return "Attention", "复用固定掩码的方向导数", "反向全图、归约竞争与精度"
    if kernel == "flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel":
        return (
            "Chain",
            "密集两轮累加和统计量，因果 D128 另有 K 循环、工作组屏障与八组梯度写回投影",
            "其余特化、指令语义完备性和局部误差界",
        )
    if kernel == "flash_fwd_kernel":
        return "Chain", "密集两轮累加、分母、写回和 LSE 唯一写者，另有因果 D128 控制流投影", "其余特化、空行与局部误差界"
    if kernel == "flash_fwd_splitkv_combine_kernel":
        return "Combine", "FA2 分片还原、合并与 LSE", "分片归属、缓存和机器读写"
    if "paged" in kernel:
        return (
            "Logits",
            "单 token 末页的有效分数与尾部保留差异",
            "页表有效性、物理缓存与量化",
        )
    if "logits" in kernel:
        return (
            "Logits",
            "有效查询行的双版本一致性及区间外保留",
            "FP8/FP4 读写、填充行和分片",
        )
    if kernel == "sm100_fp8_fp4_gemm_1d1d_impl":
        return (
            "Scale",
            "普通累加，128 项一组的 UE8M0 解包与缩放",
            "其他模式、低比特编码、指令与误差",
        )
    if kernel == "sm90_fp8_gemm_1d1d_impl":
        return "Scale", "普通累加，逐行缩放与 K 尾组还原", "其他模式、编码、溢出与舍入"
    if kernel == "sm90_fp8_gemm_1d2d_impl":
        return (
            "Scale",
            "普通覆盖写，B 分块缩放与 K 尾组还原",
            "其他模式、编码、溢出与舍入",
        )
    if "prenorm" in kernel:
        return "Split", "不等长 K 分片的点积和平方和还原", "TF32 分解、机器指令与舍入"
    if "bmn" in kernel:
        return "Split", "批次与 K 轴双射重排，原值只加一次", "物理布局、指令与浮点顺序"
    if "sparsity" in kernel.lower():
        return (
            "Schedule",
            "稀疏块秩反演、掩码列表写回与尾部保留",
            "物理掩码采样、并行扫描与回写",
        )
    if kernel == "CuSeqlensToBlocksKernel":
        return (
            "Schedule",
            "变长块与分片前缀递推及批次不重叠",
            "扫描指令、排序有效性和溢出",
        )
    if kernel in ("prepare_varlen_num_blocks_kernel", "FlashPrepareScheduler"):
        return (
            "Schedule",
            "Q/K 分块边界、计数清零，FA3 限未排序",
            "排序、动态分片策略与同步",
        )
    if "preprocess" in kernel.lower():
        return "Backward", "行点积、清零与可选梯度", "额外输出、地址与实际清零"
    if "convert" in kernel.lower() or "postprocess" in kernel.lower():
        return "Backward", "跨版本 dQ 分片、转置与缩放", "实际读写、布局与转换精度"
    return None, "", "尚未分类，需单独核对上游规格"


# Apply exclusions to individual claims. Some PTX-specific disproofs
# share their entry point with a portable bounds or numeric claim.
PTX_ONLY = {
    "uncommitted_tcCp_smem_war_race_issue528": "tcgen05.cp 提交",
    "ptx_unfenced_cross_proxy_war_issue547": "PTX 跨代理 WAR",
    "refill_value_execution_valid_issue547": "PTX 跨代理重填执行",
    "unfenced_not_drf_cond_issue547": "PTX 跨代理 fence 条件",
}
NEEDS = {
    "DRF": "并发读写互斥",
    "DLF": "所有工作组完成",
    "Concrete": "真实访存范围及未写区",
    "Numerics": "写回误差规格",
    "Functional": "最终值等价",
    "Structural": "结构前提与地址约束",
}
BF16 = {"sm90_bf16_gemm_impl", "sm100_bf16_gemm_impl"}


OFFSET_CHECKS = {
    "overread_inf_scale_poisons_zero_score_nan": ("poison", "对齐扩大的尺度表与零乘无穷"),
    "not_terminates_issue3193": ("issue3193", "抽象末端等待环，只比较相位与会合顺序"),
    "not_distinct_cta_writers_issue492": ("groupTail", "FP8 路径 208 行的 D 地址碰撞"),
    "not_distinct_cta_writers_issue514": ("groupTail", "FP8 路径 200 行的 D 地址碰撞"),
    "not_writes_land_issue3162": ("issue3162", "dPsum 或 LSE 窄写地址与设备对照"),
    "not_read_events_land_issue3162": ("issue3162", "LSE 第 65472 行窄读地址与设备对照"),
    "not_read_events_land_issue3096": ("issue3096", "128 行回退步长界与设备对照"),
    "not_writes_land_issue3190": ("issue3190", "单行 LSE 越界与尾块裁剪"),
    "not_writes_land_batch_idx_overflow": ("batchOverflow", "调度器最后一块有符号比较与设备对照"),
    "not_reads_land_issue3075": ("issue3075", "左填充后第 79 行跨入下个批次"),
    "not_bounds_checked_issue3097": ("issue3097", "先检查映射表长度再取缓存地址"),
    "t_119927_positive_col_bias_issue3001": ("issue3001", "按斜率单位计算因果对角线偏差"),
    "disproof_sliding_window_right_seqlen_q": ("windowRight", "非方阵右窗口裁剪条件"),
    "disproof_kvcache_gqa_swap_out_and_knew": ("overCapacity", "追加容量边界"),
    "not_seqused_ignored_flash_bwd_seqused_varlen": ("seqUsed", "反向实际有效行检查"),
    "not_writes_combine_num_splits_one": ("oneSplit", "单分片需要直接复制"),
    "not_append_kv_varlen_zero_seqlen_q_issue3136": ("issue3136", "零查询与追加行数分离"),
    "not_cuts_hold_issue3184": ("issue3184", "零块调度会产生零除数"),
}

PREFLIGHT = {
    "masked_flips_posInf_neg_scale_issue3191": ("safeScale", "负无穷掩码的缩放反例及实机指令探针"),
    "not_null_safe_zero_headdim_bwd_crash": ("emptyInputs", "头维为零时拒绝空地址"),
    "not_launch_fits_zero_seqlen_k_bwd": ("launch", "零键长拒绝启动与正网格边界"),
    "not_one_writer_issue3104": ("issue3104", "LSE 批间步长与写者冲突"),
    "not_context_lens_reads_in_bounds_zero_context_oob": ("zeroContext", "零工作量末项拒绝读取"),
    "not_reads_land_paged_kv_seqlen_k_int32_overflow": ("pagedOverflow", "分页有符号溢出与末页界"),
    "not_accumulating_einsum_spec_issue476": ("issue476", "累加和覆盖的等价条件"),
}


def obligation(record, name):
    role, key = name.split(".")[-2:]
    negative = record["kind"] == "BugDisproof" or key.startswith("not_")
    status = "open"
    target = NEEDS.get(role, key)
    path = ""
    if key in PTX_ONLY:
        status = "ptx-specific"
        target = PTX_ONLY[key] + " 仅排除原机制，保留 LDS 复用检查"
    elif key in {"not_distinct_cta_writers_issue492",
                 "not_distinct_cta_writers_issue514"} and record["kernel"] in BF16:
        status = "checked-instance"
        target = "四专家掩码，两种启动的写互斥与空组保留"
        path = "Hcu/Gfx/Spill.lean"
    elif key.endswith(("issue490", "issue518")):
        status = "reference"
        target = ("64 位索引与 32 位截断反例" if key.endswith("490")
                  else "标量访问和 4 字节对齐反例")
        path = "Hcu/Check/LayoutGrid.lean"
    elif negative and (key in PREFLIGHT or key in OFFSET_CHECKS):
        status = "reference"
        if key in PREFLIGHT:
            theorem, target = PREFLIGHT[key]
            path = "Hcu/Check/Preflight.lean"
        else:
            theorem, target = OFFSET_CHECKS[key]
            path = "Hcu/Check/Counterexamples.lean"
        if f"theorem {theorem} " not in (HCU / path).read_text(encoding="utf8"):
            raise ValueError(theorem)
    elif negative:
        target = key
    elif record["family"] == "FA2" and "clear_dq" in record.get("fa2", {}):
        # The original universally quantified goal stays open. This link
        # describes which part has a D128 instance on the gfx938 launch.
        evidence = {
            "DRF": ("Hcu/Check/DotGrid.lean", "disjoint", "任意两个访存的字节互斥"),
            "DLF": ("Hcu/Check/DotGrid.lean", "safe", "投影路径有限且不发生组内阻塞"),
            "Concrete": ("Hcu/Check/DotGrid.lean", "frame", "任意访存事件排列的最终字节与保留区"),
            "Functional": ("integration/WideDot.lean", "value", "有效行公式与唯一写者"),
            "Numerics": ("integration/WideTransfer.lean", "transfer", "BF16 写回和逐 PC 舍入传至实数点积的条件界"),
        }
        path, theorem, note = evidence[role]
        if f"theorem {theorem} " not in (HCU / path).read_text(encoding="utf8"):
            raise ValueError(theorem)
        target = f"长度 129 的行点积部分 {theorem} 证明{note}。待覆盖原形状域及 ISA 条件"
        if record["fa2"]["clear_dq"]:
            target += "，还缺 dQ 清零"
    elif record["family"] == "FA2" and record["kernel"] in {
        "flash_fwd_kernel", "flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel"
    }:
        # The causal model is useful evidence for control and ownership
        # even when the NV path has different mask flags or tile sizes.
        # Keep every universally quantified specialization open.
        backward = record["kernel"].startswith("flash_bwd")
        evidence = {
            "DLF": ("CausalK", "joint", "循环进展与四 wave 屏障对齐，等待视为本地步骤"),
            "DRF": (("CausalGrid", "disjoint", "梯度写入线程间字节互斥，允许同线程重访")
                    if backward else ("CausalTail", "ownership", "有效输出半字写者唯一")),
            "Concrete": (("CausalK", "backward", "有序写回的末次写点与输出地址")
                         if backward else ("CausalK", "forward", "输出地址与逐半字写点")),
        }
        if role in evidence:
            module, theorem, note = evidence[role]
            path = f"Hcu/Check/{module}.lean"
            if f"theorem {theorem} " not in (HCU / path).read_text(encoding="utf8"):
                raise ValueError(theorem)
            target = f"仅长度 129 的因果投影，{theorem} 证明{note}。尚缺原特化掩码、形状域和完整访存。{target}"
    elif record.get("mode"):
        case = record["bf16"]
        lemma = "grouped" if case["groups"] == 4 else "ordinary"
        evidence = {
            "DRF": ("Hcu/Check/Dispatch.lean", "raceFree", "全块网格短写不相交，缺输入及工作区间隔"),
            "DLF": ("Hcu/Check/Contiguous.lean", "certify", "固定深度范围的分阶段进展，依赖退休条件"),
            "Structural": ("Hcu/Check/GridEntry.lean", "cell", "三种形状从入口到读写与物理 K 对应，缺一般启动域"),
            "Concrete": ("Hcu/Check/Dispatch.lean", "covers", "全块网格字节覆盖，缺完整访存日志"),
            "Numerics": ("integration/Contiguous.lean", lemma, "单位缩放的精确值条件，缺浮点误差界"),
        }
        if case["groups"] == 4:
            evidence["Numerics"] = ("integration/GridTolerance.lean", "within",
                                    "活跃行在局部误差条件下满足两份规格的容差，缺硬件界及填充行")
        path, theorem, note = evidence[role]
        if f"theorem {theorem} " not in (HCU / path).read_text(encoding="utf8"):
            raise ValueError(theorem)
        target = f"{record['mode']} N=K=4096，{theorem} 证明{note}。{case['condition']}。{target}"
    if path and not (HCU / path).is_file():
        raise ValueError(path)
    return dict(name=name, role=role, negative=negative, status=status,
                target=target, witness=path)


def fa2_specialization(root, kernel):
    """A PTX bundle contains several entries. Bind the symbol used by Lean."""
    source = root / "Internal/Structural/Structural.lean"
    with source.open(encoding="utf8") as stream:
        (symbol,) = re.findall(r"^open (_Z\S+)$", stream.read(8192), re.M)
    if kernel + "I" not in symbol or "bfloat16_t" not in symbol:
        raise ValueError(f"unexpected FA2 symbol in {source}")
    ptx = root / "kernel.ptx"
    if ptx.exists() and not re.search(
        r"\.entry\s+" + re.escape(symbol) + r"\s*\(", ptx.read_text(encoding="utf8")
    ):
        raise ValueError(f"unbound FA2 entry in {source}")
    (shape,) = re.findall(r"Flash_(?:bwd|fwd)_kernel_traitsI((?:Li\d+E){4,})", symbol)
    dim, m, n, warps, *others = map(int, re.findall(r"Li(\d+)E", shape))
    data = dict(symbol=symbol, dimension=dim, dtype="bf16", block_m=m, block_n=n,
                warps=warps, other_int_params=others)
    if kernel == "flash_bwd_dot_do_o_kernel":
        (flag,) = re.findall(r"dot_do_o_kernelILb([01])E", symbol)
        data["clear_dq"] = flag == "1"
    return data


def classify(record):
    root = (REPO / record["path"]).parent
    if record["kernel"] in BF16 and record["kind"] == "Goal":
        text = (root / "Internal/Structural/Structural.lean").read_text(encoding="utf8")
        (record["mode"],) = set(re.findall(r"\.(normal|mGrouped\w+)\b", text))
        fields = {}
        for label, var in (("n", "N"), ("k", "K"), ("groups", "G"), ("accum", "accumulate")):
            values = set(re.findall(rf"sz\.{var}\s*=\s*(true|false|[0-9]+)\b", text))
            if len(values) != 1:
                raise ValueError((root, var, values))
            value, = values
            fields[label] = value == "true" if label == "accum" else int(value)
        if fields["n"] != 4096 or fields["k"] != 4096:
            raise ValueError(root)
        if record["mode"] == "mGroupedContiguous" and fields["groups"] == 4 and not fields["accum"]:
            fields["condition"] = "两种块首行选同一专家，填充行点积为零"
        elif record["mode"] == "normal" and fields["groups"] == 1:
            fields["condition"] = "单专家、无填充" + ("，累加还要求旧 D 为零" if fields["accum"] else "，覆盖写")
        else:
            raise ValueError(root)
        record["bf16"] = fields
    if record["family"] == "FA2" and record["kind"] == "Goal":
        record["fa2"] = fa2_specialization(root, record["kernel"])
    record["has_ptx"] = (root / "kernel.ptx").is_file()
    record["obligations"] = [obligation(record, name) for name in record["exports"]]
    if len(set(record["exports"])) != len(record["exports"]):
        raise ValueError(record["path"])


def cases(records):
    entries = [r for r in records if "obligations" in r]
    claims = [o for r in entries for o in r["obligations"]]
    counts = collections.Counter(o["status"] for o in claims)
    mixed = sum(0 < sum(o["status"] == "ptx-specific" for o in r["obligations"])
                < len(r["exports"]) for r in entries)
    if (len(entries), len(claims), mixed) != (202, 925, 2):
        raise ValueError("review changed exports or mixed exclusions")
    lines = [
        "# 按特化核对上游声明",
        "",
        "从 [总表](PARITY.md) 进入具体文件。链接指向固定 proofs 子仓。"
        "命令 `python tools/inventory.py` 逐声明校验，并在本地生成含全限定名、状态、见证和待证命题的 JSON。",
        "",
        "169 个 Goal 中 58 个含结构反例。33 个 BugDisproof 有 50 项导出。"
        "正向声明按原文件列出，列名中的 DRF、DLF、Concrete、Numerics、Functional 分别涉及"
        "数据竞争、终止、访存范围、数值和最终值。反例保留原命题名。"
        "未勾销的义务都保留，不能从同族数学定理推出某个特化通过。",
        "",
        f"925 项声明中，{counts['checked-instance']} 项有对应 gfx938 整核实例，"
        f"{counts['reference']} 项有参考实现证据，{counts['ptx-specific']} 项只排除原 PTX 机制，"
        f"{counts['open']} 项待对应。两份混合文件仍保留独立的越界或数值问题。",
        "",
        "参考证据只复核标注的表达式、调度条件或抽象反例。没有据此认定同名 HCU 内核存在缺陷。"
        "设备数值见[偏移探针](tests/offsets.txt)，对应[复验方法](STATUS.md#偏移与分派反例)。",
        "",
        "上游六个 BF16 Goal 均为 N=K=4096。各链接是部分证据。[SM90 与 SM100 的实数规格对照](integration/Contiguous.lean)采用单位缩放和精确整数输入。"
        "四专家连续分组有[入口到退出](Hcu/Check/GridEntry.lean)和[活跃行条件容差](integration/GridTolerance.lean)的额外证据。同一 HCU 块内含两个有效专家时，`switchCase` 与 `disagree` 给出满足上游 Pre 且容差区间分离的 HCU 反例，未计入上游 BugDisproof。"
        "两个掩码反例使用独立的整核执行。连续分组的[控制流切片](Hcu/Check/Contiguous.lean)、[输入与点积](Hcu/Check/Feed.lean)及[内块写回](Hcu/Check/Interior.lean)仍依赖 M0 轮转、分派和数值前提。"
        "FP8、FP4、TF32 及其他库没有仅凭名称被排除。",
    ]
    specializations = [r["fa2"] for r in entries if "fa2" in r]
    clear = collections.Counter(s["clear_dq"] for s in specializations if "clear_dq" in s)
    if (len(specializations) != 54 or {s["dimension"] for s in specializations} != {128}
            or clear != {False: 4, True: 4}):
        raise ValueError("FA2 specialization inventory changed")
    main = [r for r in entries if "fa2" in r and r["kernel"] in {
        "flash_fwd_kernel", "flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel"
    }]
    if collections.Counter(r["kernel"] for r in main) != {
        "flash_fwd_kernel": 12, "flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel": 8
    }:
        raise ValueError("FA2 main kernel entries changed")
    for r in main:
        links = {o["role"] for o in r["obligations"] if not o["negative"] and o["witness"]}
        if links != {"DLF", "Concrete", "DRF"} or not any(
            o["role"] == "Structural" and o["negative"] for o in r["obligations"]
        ):
            raise ValueError(f"review causal evidence and counterexamples for {r['path']}")
    lines += ["", "FA2 54 个 Goal 均为 BF16、头维 128。按 Structural 实际引用的符号核对，"
              "表中 M×N 来自对应 kernel_traits。8 个行点积入口按是否清零 dQ 累加区分为 4+4。"
              "头维 128 的 [gfx938 行点积](integration/WideDot.lean) 对照长度 129 的有效行数学值和填充写范围，"
              "[前向](Hcu/Check/CausalTail.lean)写回逐半字接到 Δ 的读取，[反向](Hcu/Check/CausalGrad.lean)在给定块起点下覆盖八组地址和掩码。"
              "12 个前向和 8 个反向主核入口的 DLF、Concrete、DRF 分别链接到[因果循环与屏障](Hcu/Check/CausalK.lean)、写点和写者证明。"
              "这 20 个入口的 Structural 都是反例，单独保留其见证。[分支推导](Hcu/Check/CausalChoice.lean)不覆盖这些反例。"
              "这些证据只对相应问题提供长度 129 的投影，未认定掩码、分派、分块与上游实例相同。"
              "正向列链接到对应的 HCU 部分证据，均不替代任意长度或清零义务。头维 64 的[联合证明](integration/Chain.lean)独立列示。"]
    for kind in ("BugDisproof", "Goal"):
        lines += ["", "## " + kind, "", "| 上游特化 | 正向导出 | 反例、范围及证据 |",
                  "|---|---|---|"]
        for r in entries:
            if r["kind"] != kind:
                continue
            label = f"{r['family']} / {r['kernel']} / {r['variant']}"
            link = f"[{label}](../{r['path']})"
            positive, notes = [], []
            if r.get("mode"):
                f = r["bf16"]
                gap = ("三种启动投影与活跃行条件容差。[128 行换专家的有效行反例](STATUS.md#连续分组在第-128-行切换专家)。缺硬件界和尾块"
                       if f["groups"] == 4 else "缺普通核物理分派、尾块与浮点容差")
                notes.append(f"{r['mode']}，N=K=4096，G={f['groups']}。{f['condition']}。{gap}")
            if "fa2" in r:
                cfg = r["fa2"]
                notes.append(f'BF16 D{cfg["dimension"]}，M×N={cfg["block_m"]}×{cfg["block_n"]}')
                if "clear_dq" in cfg:
                    notes.append("另需清零 dQ" if cfg["clear_dq"] else "无清零 dQ 要求")
            if not r["has_ptx"]:
                notes.append("上游无 kernel.ptx，保留声明")
            for o in r["obligations"]:
                name = o["name"].split(".")[-1]
                if not o["negative"]:
                    label = o["role"] + "." + name
                    if o["witness"]:
                        label = f"[{label}]({o['witness']})"
                    positive.append(label)
                    continue
                detail = f"`{name}`"
                if o["status"] == "ptx-specific":
                    detail += " " + o["target"]
                elif o["witness"]:
                    detail += f" [{o['target']}]({o['witness']})"
                else:
                    detail += " 待核"
                notes.append(detail)
            lines.append(f"| {link} | {' · '.join(positive) or '—'} | "
                         f"{'<br>'.join(notes) or '待对应'} |")
    return "\n".join(lines) + "\n"


def markdown(records):
    rows = collections.defaultdict(list)
    for r in records:
        if "family" in r:
            rows[r["family"], r["kernel"]].append(r)
    if len(rows) != 36:
        raise ValueError("kernel family count")
    lines = [
        "# 按 NV 证明入口对齐 gfx938",
        "",
        "[逐特化核对 202 个文件与 925 项导出](CASES.md)",
        "",
        "运行 `python tools/inventory.py` 校验本文与固定版本，生成 `hygon_tmp/nv-inventory.json`。"
        "逐入口记录含 Git 对象、特化、声明名、证据路径和待补项。"
        "直接读取 Goal 的 #check，只有 import 的反例入口继续读其 Disproof 导出的 #print axioms。",
        "",
        "169 个 Goal 和 33 个 BugDisproof 按文件计数，同一特化可能同时出现。"
        "共 36 类。每个 Goal 至少列出结构、数据竞争、终止及写回范围四组目标。"
        "个别目标本身是反例。下表关联相近 HCU 工作，没有一个条目据此标成完整等价。",
        "",
        "| 组 | 上游内核 | Goal | 反例入口 | 已有 HCU 证据 | 仍需补齐 |",
        "|---|---|---:|---:|---|---|",
    ]
    for (family, kernel), members in sorted(rows.items()):
        goals = sum(r["kind"] == "Goal" for r in members)
        path, label, gap = evidence(kernel)
        link = "尚无对应证明"
        if path:
            rel = f"integration/{path}.lean"
            if not (HCU / rel).is_file():
                raise ValueError(rel)
            link = f"[{label}]({rel})"
        lines.append(
            f"| {family} | `{kernel}` | {goals} | {len(members) - goals} | {link} | {gap} |"
        )
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="regenerate PARITY.md")
    args = parser.parse_args()
    records = list(inventory())
    counts = collections.Counter(
        r["kind"] if r["kind"] != "module" else r["path"].split("/")[0] for r in records
    )
    roles = collections.Counter(role for r in records for role in r.get("roles", []))
    print(dict(counts), dict(roles))
    if counts != {"lean": 140, "specs": 36, "Goal": 169, "BugDisproof": 33}:
        raise SystemExit("unexpected NV inventory")
    for filename, make in (("PARITY.md", markdown), ("CASES.md", cases)):
        content = make(records)
        dest = HCU / filename
        if args.write:
            dest.write_bytes(content.encode())
        elif content != dest.read_text(encoding="utf8"):
            raise SystemExit(f"stale {filename}; inspect before regenerating with --write")
    out = HCU / "hygon_tmp" / "nv-inventory.json"
    out.parent.mkdir(exist_ok=True)
    out.write_text(
        json.dumps(
            {"trees": BASE, "roles": roles, "entries": records},
            indent=2,
            ensure_ascii=False,
        ),
        encoding="utf8",
    )
    print(out)
