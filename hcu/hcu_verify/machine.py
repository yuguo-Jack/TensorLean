"""Regenerate closed gfx938 executions from the ELF bytes, independent of operand text.

The ordinary kernel-only policy in pipeline.py is unchanged. Whole-grid
execution uses an explicitly separate compiler-backed computation step.
"""

from hashlib import sha256
from io import BytesIO
import re
import struct
import subprocess
import sys

from elftools.elf.elffile import ELFFile

from .capture import require, symbol
from .pipeline import ALLOWED, ROOT, Invalid


def cast_source():
    """Share finite-word semantics across Attention and GEMM."""
    root = ROOT / "integration"
    return "\n".join((root / name).read_text(encoding="utf8") for name in ("Word.lean", "Cast.lean"))


def backend():
    """Use only a freshly built project library, never an evidence directory."""
    subprocess.run(
        ["lake", "build", "Hcu:shared"],
        check=True,
        cwd=ROOT,
        stdout=subprocess.DEVNULL,
    )
    prefix, suffix = {
        "win32": ("", ".dll"),
        "darwin": ("lib", ".dylib"),
        "linux": ("lib", ".so"),
    }[sys.platform]
    path = ROOT / ".lake/build/lib" / (prefix + "HcuTensorLean_Hcu" + suffix)
    require(path.is_file(), "missing Lean execution library")
    return ["lake", "env", "lean", "--load-dynlib=" + str(path), "--stdin"]


def body(image, entry):
    _, _, data = symbol(ELFFile(BytesIO(image)), entry, "STT_FUNC", 6)
    require(len(data) % 4 == 0, "partial instruction")
    return data


def source(data, launches, small):
    words = [v for (v,) in struct.iter_unpack("<I", data)]
    lines = [
        "import Hcu.Gfx.Correct",
        "open Hcu.Gfx Hcu.Masked.Grid",
        "set_option maxRecDepth 32768",
        "set_option maxHeartbeats 48000000",
        f"def program : List Nat := {words}",
    ]
    checks = []
    claims = []
    for idx, run in enumerate(launches):
        m, n, k, v, w = run["shape"]
        grid = run["grid"]
        require(
            all(type(x) is int and 0 <= x <= 4096 for x in (m, n, k, v, w, grid))
            and n % 256 == k % 128 == 0,
            "bad machine launch",
        )
        jobs = []
        for job in run["tiles"]:
            require(
                len(job) == 5 and all(type(x) is int and 0 <= x <= 256 for x in job),
                "non-numeric job",
            )
            jobs.append(tuple(job))
        shape = f"⟨{m},{n // 256},{k // 128},{v},{w},{grid}⟩"
        lines.append(f"def input{idx} : Input := ⟨{shape},{str(bool(small)).lower()},false⟩")
        lines.append(f"def jobs{idx} : List Tile := {jobs}")
        args = f"program input{idx} jobs{idx}"
        checks.append("check " + args)
        claims.append("Correct " + args)
    require(checks, "empty execution batch")
    lines.extend(
        [
            "def accepted : Bool := " + " &&\n    ".join(checks),
            "theorem sound (ok : accepted = true) : "
            + " ∧\n    ".join(claims)
            + " := by",
            "  simp only [accepted, Bool.and_eq_true] at ok"
            if len(checks) > 1
            else "  unfold accepted at ok",
        ]
    )
    if len(checks) > 1:
        pat = "a0"
        for j in range(1, len(checks)):
            pat = f"⟨{pat},a{j}⟩"
        lines.extend(
            [
                f"  obtain {pat} := ok",
                "  exact ⟨"
                + ",".join(f"certify a{i}" for i in range(len(checks)))
                + "⟩",
            ]
        )
    else:
        lines.append("  exact certify ok")
    lines.extend(
        [
            "#print axioms sound",
            "-- This separate closed instance trusts the Lean evaluator.",
            "theorem result : " + " ∧\n    ".join(claims) + " :=",
            "  sound (by native_decide)",
            "#print axioms result",
        ]
    )
    return "\n".join(lines) + "\n"


def dependencies(stdout):
    groups = re.fullmatch(
        r"'sound' depends on axioms: \[([^\]]*)\]\s+"
        r"'result' depends on axioms: \[([^\]]*)\]",
        stdout.strip(),
    )
    if not groups:
        raise Invalid("unexpected machine proof diagnostics: " + stdout[:480])
    sound, result = [set(x.split(", ")) for x in groups.groups()]
    if not sound <= ALLOWED or result != sound | {
        "result._native.native_decide.ax_1_1"
    }:
        raise Invalid("unexpected machine trust dependencies: " + stdout[:480])
    return sorted(sound), sorted(result)


def certify(image, entry, launches, small):
    data = body(image, entry)
    proof = source(data, launches, small)
    p = subprocess.run(
        backend(),
        input=proof,
        cwd=ROOT,
        capture_output=True,
        encoding="utf8",
        timeout=1200,
    )
    if p.returncode:
        raise Invalid(
            "whole-grid Lean execution failed: " + (p.stdout + p.stderr)[:900]
        )
    sound, closed = dependencies(p.stdout)
    meta = dict(
        source=sha256(proof.encode()).hexdigest(),
        code=sha256(data).hexdigest(),
        launches=len(launches),
        workgroups=sum(r["grid"] for r in launches),
        wave_segments=4
        * sum(
            r["grid"] + len(r["tiles"]) * (1 + r["shape"][2] // 128) for r in launches
        ),
        concurrency="all wave instruction interleavings between joins and concurrent CTA generations under snapshot semantics, unique output writers and common exit",
        soundness_axioms=sound,
        closed_instance_axioms=closed,
        evaluation="Lean native_decide; trusts the compiler and runtime",
        requires=[
            "ELF selection, shape and launch ABI, representative aligned virtual addresses",
            "gfx938 instruction and descriptor model, wave64 MMAC lane layout and ideal dot semantics",
            "issue-order counter retirement within modeled queues, m0 + lane*16 direct LDS placement",
            "immutable inputs, wave-private pending writes, workgroup publication at barriers, host visibility at completion",
        ],
        scope="entry-to-halt four-wave abstract ISA, complete symbolic BF16 packets and ideal pre-rounding dots",
    )
    return proof.encode(), meta
