"""Build the real upstream Spec dependencies and elaborate the HCU adapter."""

import os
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
            "Reconstruct.Numerics.Fold",
            "Reconstruct.Numerics.StandardModel",
            "Spec.Numerics.FloatFormat",
        ],
        cwd=UPSTREAM,
        check=True,
    )
    env = os.environ.copy()
    env["LEAN_PATH"] = str(HCU / ".lake/build/lib/lean")
    numeric = (HCU / "integration/Accumulation.lean").read_text(encoding="utf8")
    subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=numeric,
        encoding="utf8",
        cwd=UPSTREAM,
        env=env,
        check=True,
    )
    # Check both the general refinement and its application to the shipped
    # machine words. Source is regenerated from the known fixture, not a run.
    sys.path.insert(0, str(HCU))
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
    subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=source,
        encoding="utf8",
        cwd=UPSTREAM,
        env=env,
        check=True,
    )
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
        subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input=source,
            encoding="utf8",
            cwd=UPSTREAM,
            env=env,
            check=True,
        )


if __name__ == "__main__":
    main()
