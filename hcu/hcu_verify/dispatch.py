"""Review two exact public DeepGEMM dispatch targets, with optional fresh HIPOPS input."""

import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import struct
from elftools.elf.elffile import ELFFile

from . import machine
from .capture import require, symbol
from .flow import parse
from .masked import CASES
from .pipeline import check_lean, save, compare, encode
from .wave import ARCHIVE, project_rows
from .whole import ENTRY, trace

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "tests/deepgemm"
SMALL = (
    ENTRY.replace("53grouped", "52grouped")
    .replace("60grouped", "59grouped")
    .replace("prefetch", "small_m")
)
SMALL_TEXT = "5c61e23c43e8650a2344395389b0e84339e8220f85b877754e1f494a83110292"
EXT = "5ec6609061a911068acf7959f1d7859053b3dc2275eabe1f9a0e4f7afbeea45e"
MODES = [(2000, 64), (2000, 65), (2001, 65), (2002, 64)]


def dispatch(meta):
    require(
        meta["probe"]
        == sha256(
            (ROOT / "examples/masked/dispatch_probe.py").read_bytes()
        ).hexdigest(),
        "probe changed",
    )
    rows = []
    for (mode, expected), case, name in zip(
        MODES, meta["cases"], meta["names"], strict=True
    ):
        require(
            case == dict(mode=mode, expected_m=expected, valid=0, tail=0, untouched=0),
            "dispatch result",
        )
        target = (
            "small_m" if mode == 2001 or mode == 2000 and expected <= 64 else "prefetch"
        )
        family = "grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_" + target
        sig = "(__hip_bfloat16 const*, __hip_bfloat16 const*, __hip_bfloat16*, int const*, int, int, int, int, int, int, int)"
        require(
            name == f"deepgemm::{family}::{family}_kernel" + sig,
            "different kernel selected",
        )
        rows.append((mode, expected, 1 if target == "small_m" else 0))
    return rows


def fresh(root, image):
    from examples.attention.inspect_dispatch import images

    ext = (root / "hcu_masked_dispatch.so").read_bytes()
    meta = json.loads((root / "launches.json").read_bytes())
    require(meta["ext"] == sha256(ext).hexdigest(), "extension changed")
    ((_, blob),) = images(ext)
    note = ELFFile(BytesIO(blob)).get_section_by_name(".comment")
    require(
        note and not note["sh_flags"] & 2 and note.data_size == 145,
        "unexpected comment",
    )
    start = note["sh_offset"]
    require(
        blob[:start] + bytes(145) + blob[start + 145 :] == image,
        "extension object changed",
    )
    events = json.loads((root / "dispatch.json").read_bytes())["traceEvents"]
    hits = sorted(
        (
            e
            for e in events
            if e.get("cat") == "HIPOPS" and e["name"].startswith("deepgemm::")
        ),
        key=lambda e: int(e["args"]["BeginNs"]),
    )
    require(
        len(
            {
                (e["pid"], e["tid"], e["args"]["queueId"], e["args"]["devId"])
                for e in hits
            }
        )
        == 1
        and all(e["ph"] == "X" and int(e["args"]["DurationNs"]) > 0 for e in hits),
        "ambiguous launches",
    )
    meta["names"] = [e["name"] for e in hits]
    return meta


def body(image, entry):
    elf = ELFFile(BytesIO(image))
    pc, _, code = symbol(elf, entry, "STT_FUNC", 6)
    kd, _, desc = symbol(elf, entry + ".kd", "STT_OBJECT", 2)
    require(
        len(desc) == 64 and kd + struct.unpack_from("<q", desc, 16)[0] == pc,
        "entry descriptor",
    )
    return code, desc[:16] + desc[24:]


def load(root):
    image = bytes.fromhex((DATA / "extension.hex").read_text())
    reference = bytes.fromhex((DATA / "kernel.hex").read_text())
    require(
        sha256(image).hexdigest() == EXT and sha256(reference).hexdigest() == ARCHIVE,
        "fixture changed",
    )
    require(
        body(image, ENTRY) == body(reference, ENTRY),
        "prefetch body or descriptor drift",
    )
    meta = (
        fresh(root, image)
        if root
        else json.loads((DATA / "launches.json").read_bytes())
    )
    modes = dispatch(meta)
    asm = (DATA / "small.asm").read_text()
    code, info = project_rows(image, asm, SMALL, SMALL_TEXT)
    _, rows = parse(asm, SMALL, limit=65536)
    return image, meta, modes, code, info, rows


def source(rows, result, modes):
    words = [w for row in rows.values() for w in row.words]
    ins = [list(row.words) for pc, row in rows.items() if 0xB8C <= pc < 0x11F4]
    return f"""import Hcu.Check.SmallM
import Hcu.Check.Writeback
import Hcu.Gfx.Decode
open Hcu.Masked Hcu.Masked.SmallM
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
def ws : List Nat := {words}
def ins : List (List Nat) := {ins}
def input : Grid.Shape := ⟨129,2,5,129,67,128⟩
def jobs : List Grid.Tile := {result["tiles"]}
def phases : List Epoch.Phase := {result["phases"]}
def choices : List (Nat × Nat × Nat) := {modes}
def selected (p : Nat × Nat × Nat) := p.2.2 == (if selectsSmall p.1 p.2.1 then 1 else 0)
theorem registers : codeOK ws ins = true := by decide +kernel
theorem launch : Epoch.Launch input jobs (phases.map normalize) :=
  Epoch.launch (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem result : Hcu.Gfx.Parsed 1284 ws ∧ choices.all selected = true ∧ codeOK ws ins = true ∧
    Control ws input.depth ∧ Epoch.Launch input jobs (phases.map normalize) ∧
    (Store.Correct ws true ∧ Writeback.Linked ws true ∧ Writeback.Covers ws true) ∧ SmallDot.Exact input jobs :=
  ⟨Hcu.Gfx.parseSound (by decide +kernel), by decide +kernel, registers,control registers _ (by decide +kernel),
    launch,Writeback.certify (by decide +kernel),SmallDot.exactDot launch.1.1.1 (by decide +kernel)⟩
#print axioms result
"""


def verify(target, root=None, replay=False):
    image, meta, modes, code, info, rows = load(root)
    result = trace(code, CASES[4], 128, barriers=(0x570, 0x92C, 0x1B0))
    proof = source(rows, result, modes)
    program, execution = machine.certify(image, SMALL, [result], True)
    report = dict(
        execution=execution,
        observations=meta,
        archived=root is None,
        proof=sha256(proof.encode()).hexdigest(),
        axioms=check_lean(proof),
        small=sha256(body(image, SMALL)[0]).hexdigest(),
        prefetch=sha256(body(image, ENTRY)[0]).hexdigest(),
        visited=len(result["pcs"]),
        instructions=info["instructions"],
        requires=[
            "auxiliary trace statistics trust Python projection; Machine.lean derives jobs independently from ELF words",
            "VM and LGKM zero retirement, LDS mapping, barrier publication and global store visibility",
            "standalone store lemmas assume register inputs; Machine.lean computes them in its abstract ISA",
            "exact integer products and intermediate sums up to magnitude 36864 for the small-integer result",
        ],
        scope="four C++ dispatch calls; static function bodies and projected small_m trace on shape 4, not runtime memory attestation or full Python autotuning",
    )
    files = {
        "report.json": encode(report),
        "Trace.json": encode(result),
        "Machine.lean": program,
        "Small.lean": proof.encode(),
    }
    if replay:
        compare(target, files)
    else:
        target.mkdir(parents=True)
        save(target, files)
    print(
        "dispatch",
        modes,
        "small_m",
        report["visited"],
        "/",
        report["instructions"],
        "PCs",
    )
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("target", type=Path)
    cli.add_argument("--inputs", type=Path)
    args = cli.parse_args()
    verify(args.target, args.inputs)
    verify(args.target, args.inputs, True)
