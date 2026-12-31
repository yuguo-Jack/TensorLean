"""Build the real upstream Spec dependencies and elaborate the HCU adapter."""

import os
import re
import sys
from pathlib import Path
import subprocess

HCU = Path(__file__).resolve().parents[1]
UPSTREAM = HCU.parent / "lean"


def main():
    versions = [(d / "lean-toolchain").read_text().strip() for d in (HCU, UPSTREAM)]
    if versions[0] != versions[1]:
        raise SystemExit(f"Lean toolchain mismatch: {versions}")
    subprocess.run(["lake", "build", "Hcu"], cwd=HCU, check=True)
    subprocess.run(
        [
            "lake",
            "build",
            "Spec.SpecDefinition",
            "Spec.Attribute",
            "Spec.TensorOps.Reduction",
            "Mathlib.Analysis.SpecialFunctions.ExpDeriv",
            "Mathlib.Analysis.Calculus.Deriv.Inv",
            "Mathlib.Tactic.FieldSimp",
            "Mathlib.Tactic.Ring",
            "Mathlib.Tactic.Linarith",
            "Mathlib.Tactic.Positivity",
            "Mathlib.Data.Rat.Floor",
            "Reconstruct.Numerics.Fold",
            "Reconstruct.Numerics.StandardModel",
            "Spec.Numerics.FloatFormat",
        ],
        cwd=UPSTREAM,
        check=True,
    )
    env = os.environ.copy()
    env["LEAN_PATH"] = str(HCU / ".lake/build/lib/lean")
    sys.path.insert(0, str(HCU))
    from hcu_verify.pipeline import ALLOWED
    from hcu_verify import machine

    specs = HCU.parent / "specs"
    if (specs / "lean-toolchain").read_text().strip() != versions[0]:
        raise SystemExit("specs toolchain mismatch")
    subprocess.run(
        [
            "lake",
            "build",
            "CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template",
            "CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template",
            "CUDA.flash_attention_3.src.hopper.flash_bwd_preprocess_kernel",
            "CUDA.flash_attention_3.src.hopper.flash_bwd_postprocess_kernel",
            "CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_preprocess",
            "CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess",
            "CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel",
            "CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_combine",
            "CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm",
            "CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm",
            "CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout",
            "CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d1d",
            "CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d2d",
            "CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_fp8_fp4_gemm_1d1d",
            "CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_mqa_logits",
            "CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler",
            "CuTe.flash_attention_4.src.flash_attn.cute.prepare_scheduler",
            "CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel",
            "CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity",
            "CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn",
            "CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bmk_bnk_mn",
            "CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_tf32_hc_prenorm_gemm",
            "Mathlib.Tactic.LinearCombination",
        ],
        cwd=specs,
        check=True,
    )

    def elaborate(source, required, project=UPSTREAM):
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input=source,
            encoding="utf8",
            cwd=project,
            env=env,
            capture_output=True,
        )
        print(proc.stdout, end="")
        if proc.stderr:
            print(proc.stderr, file=sys.stderr, end="")
        proc.check_returncode()
        groups = re.findall(
            r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", proc.stdout, re.M
        )
        if {name for name, _ in groups} != set(required):
            raise RuntimeError("missing or unexpected #print axioms response")
        for name, deps in groups:
            if not set(filter(None, deps.split(", "))) <= ALLOWED:
                raise RuntimeError(f"unapproved axioms for {name}: {deps}")

    from hcu_verify.main_isa import chain_source

    elaborate(
        chain_source(),
        ["Hcu.Attention." + name for name in (
            "equivalent", "empty", "backward", "queryKey",
            "Fold.forward", "Fold.keyValue", "Fold.query", "Fold.chain", "Fold.transfer",
            "Delta.value", "Wide.value", "Wide.transfer", "DotTree.fit", "DotTree.wideFit",
            "LogStatistic.rounded", "LogStatistic.evaluation", "LogStatistic.compare", "LogStatistic.distinguish",
            "LogStatistic.post", "LogStatistic.causal", "LogStatistic.reference", "LogStatistic.against",
            "LogStatistic.scheduled", "LogStatistic.margin", "LogStatistic.fault",
            "GainScore.certify", "DirectCost.certify", "LogitCost.certify", "KVVisibility.certify",
            "QueryVisibility.certify", "SelectedCost.certify", "SelectedCost.fault",
            "KVProbability.fault", "KVProbability.consume", "KVProbability.schedule",
            "QueryProbability.probability", "QueryProbability.separate", "QueryProbability.fault",
            "QueryProbability.schedule",
            "ScheduledGradient.arithmetic", "ScheduledGradient.lookup", "ScheduledGradient.accuracy",
            "ScheduledGradient.used", "ScheduledGradient.schedule", "ScheduledGradient.distinct",
            "ScheduledGradient.contrast", "ScheduledGradient.fault",
            "ScheduledDot.accumulate", "ScheduledDot.compare", "ScheduledDot.schedule", "ScheduledDot.signFlip", "ScheduledDot.fault",
        )] + ["Hcu.Butterfly.dot", "Hcu.Butterfly.fromLoads"],
        specs,
    )
    attention = (HCU / "integration/Attention.lean").read_text(encoding="utf8")
    combine = (HCU / "integration/Combine.lean").read_text(encoding="utf8")
    marker = "-- Insert the checked Attention.lean definitions after imports when elaborating."
    if combine.count(marker) != 1:
        raise RuntimeError("missing combine integration marker")
    elaborate(
        combine.replace(marker, attention),
        [
            "Hcu.Attention." + name
            for name in (
                "equivalent",
                "empty",
                "backward",
                "queryKey",
                "forward2",
                "combine2",
                "splitRestore",
                "combine3",
                "combine4",
                "lse3",
                "lse4",
            )
        ],
        specs,
    )
    backward = (HCU / "integration/Backward.lean").read_text(encoding="utf8")
    elaborate(
        backward,
        ["Hcu.Backward." + n for n in ("padded", "ragged", "parallel", "post")],
        specs,
    )
    split = (HCU / "integration/Split.lean").read_text(encoding="utf8")
    elaborate(split, ["Hcu.Split.batched", "Hcu.Split.prenorm"], specs)
    elaborate(
        (HCU / "integration/Schedule.lean").read_text(encoding="utf8"),
        ["Hcu.Schedule." + n for n in ["v3", "v4", "batches", "compact", "sparse"]],
        specs,
    )
    elaborate(
        (HCU / "integration/Logits.lean").read_text(encoding="utf8"),
        ["Hcu.Logits." + n for n in ["dense", "paged"]],
        specs,
    )
    elaborate(
        (HCU / "integration/Scale.lean").read_text(encoding="utf8"),
        ["Hcu.Scale." + n for n in ["rowScale", "tileScale", "packedScale"]],
        specs,
    )
    elaborate(
        (HCU / "integration/Flow.lean").read_text(encoding="utf8"),
        ["Hcu.Attention.pdS", "Hcu.Attention.maskedPdS"],
        specs,
    )
    elaborate(
        (HCU / "integration/Matrix.lean").read_text(encoding="utf8"),
        [
            "Hcu.Attention.Matrix." + n
            for n in ("fromRegisters", "dot", "oneStripe", "qk", "pv", "dP", "grads")
        ],
        specs,
    )
    from hcu_verify import contiguous

    elaborate(
        contiguous.bridge(),
        ["Hcu.Contiguous.NV." + n for n in
         ("joined", "checked", "comparison", "ordinary", "grouped", "preconditions", "padding", "switchCase", "routing", "audited")]
        + ["Hcu.Contiguous.Budget." + n for n in ("scaled", "within", "certify", "disagree", "readResult", "padding", "quantizedZero", "gridResult", "audited")]
        + ["Hcu.Masked.Packet.storedBound"]
        + ["Hcu.Contiguous.GridBytes." + n for n in ("completed", "supplied", "exactZero", "certify", "audited")]
        + ["Hcu.Contiguous.Scaled." + n for n in
           ("completed", "supplied", "tagError", "disjoint", "certify", "audited")],
        specs,
    )
    masked = (HCU / "integration/Masked.lean").read_text(encoding="utf8")
    elaborate(
        masked,
        [
            "Hcu.Masked.NV." + n
            for n in (
                "comparison",
                "tailMismatch",
                "tensorWriteback",
                "decoded",
                "decodedActive",
            )
        ],
        specs,
    )
    layout = (HCU / "integration/Layout.lean").read_text(encoding="utf8")
    elaborate(
        layout, ["Hcu.Layout.NV." + n for n in ("packed", "both", "transposed")], specs
    )
    numeric = (HCU / "integration/Accumulation.lean").read_text(encoding="utf8")
    packet = (HCU / "integration/Packet.lean").read_text(encoding="utf8")
    marker = "-- Insert the checked Accumulation.lean definitions here."
    if packet.count(marker) != 1:
        raise RuntimeError("missing packet integration marker")
    elaborate(
        packet.replace(marker, numeric + "\n" + machine.cast_source()),
        [
            "Hcu.Accumulation." + n
            for n in ("rounded", "groupedError", "traceError", "lostBit", "distinguish", "Alignment.witness", "Alignment.trace")
        ]
        + [
            "Hcu.Masked.Packet." + n
            for n in (
                "decodedError",
                "eight",
                "inactive",
                "finiteEight",
                "finiteTrace",
                "storedBound",
                "physicalSlot",
                "finiteWord",
                "finiteAligned",
                "edgeCases",
            )
        ],
        specs,
    )
    # Check both the general refinement and its application to the shipped
    # machine words. Source is regenerated from the known fixture, not a run.
    from hcu_verify.analyze import analyze
    from hcu_verify.capture import capture
    from hcu_verify.emit import emit
    from tests.fixture import fixture

    words = capture(fixture(), "copy_words")["words"]
    proof = emit(words, 33, analyze(words)["lanes"])
    adapter = (HCU / "integration/CopySpec.lean").read_text(encoding="utf8")
    source = adapter + "\n" + proof.removeprefix("import Hcu.Reconstruct.Commit\n")
    source += """
open Hcu.Copy.Upstream in
theorem copy33_tensorlean {x y : Nat} (layout : Hcu.Copy.Layout 64 x y)
    (m : Memory) (order : List Move) (perm : order.Perm (moves 33 x y)) :
    let inputs : Inputs 64 := ⟨view 64 x m, view 64 y m⟩
    (copySpec 64 33).Pre () inputs ∧
    view 64 y (finish order m) = (copySpec 64 33).f_math () inputs :=
  Hcu.Copy.Upstream.refines result layout m order perm
#print axioms copy33_tensorlean
"""
    elaborate(source, ["Hcu.Copy.Upstream.refines", "result", "copy33_tensorlean"])
    from hcu_verify.kernels import proof

    adapters = (HCU / "integration/KernelSpecs.lean").read_text(encoding="utf8")
    for name, ns in [("tile", "Tile32"), ("pingpong", "PingPong")]:
        blob = bytes.fromhex((HCU / f"tests/{name}.hex").read_text())
        ws = capture(blob, name, name)["words"]
        source = adapters + "\n" + proof(name, ws).split("\n", 1)[1]
        source += f"""
#check @Hcu.{ns}.Upstream.refines image result
#print axioms Hcu.{ns}.Upstream.refines
"""
        elaborate(source, ["result", f"Hcu.{ns}.Upstream.refines"])


if __name__ == "__main__":
    main()
