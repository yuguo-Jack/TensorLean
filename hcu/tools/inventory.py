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
            "双目标 9 次机器字执行、逐元素规格比较与尾行反例",
            "其他模式、任意浮点误差和通用调度",
        )
    if kernel in {
        "pack_fp32_into_ue8m0",
        "transpose_and_pack_fp32_into_ue8m0",
        "transpose_fp32",
    }:
        return "Layout", "布局定理和独立 HIP 参考实现", "真实分派、地址宽度与向量对齐"
    if kernel == "flash_bwd_dot_do_o_kernel":
        return (
            "Dot",
            "FA2 行点积，三个变体的局部配对和跨 lane 归约",
            "加载地址、缩放、掩码边界与帧条件",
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
            "Backward",
            "dQ、dK/dV 累加链、dS 切片与分片重组",
            "实际寻址、竞争与精度",
        )
    if kernel == "flash_fwd_kernel":
        return "Combine", "主核累加链、指数切片、在线前向与空行 LSE", "全路径寻址、掩码、同步与容差"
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
    dest = HCU / "PARITY.md"
    content = markdown(records)
    if args.write:
        dest.write_bytes(content.encode())
    elif content != dest.read_text(encoding="utf8"):
        raise SystemExit(
            "stale parity matrix; inspect changes before regenerating with --write"
        )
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
