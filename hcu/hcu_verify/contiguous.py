"""Verify projected launch, routing and stores of the pinned public gfx938 W16A16 CO."""
import argparse
import os
import re
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import struct
import subprocess
from urllib.request import urlopen

from elftools.elf.elffile import ELFFile

from . import machine
from .capture import require

REV = "36a6ce44f6f6738c853e6e56ae12300fef2f46ea"
ENTRY = "DeepGemm_W16A16_BF16_PERCHANNEL_ASM_TN_MT256X256X64_BF16"
URL = f"https://raw.githubusercontent.com/HYGON-AI/deepgemm-das/{REV}/deepgemm/hsa/gfx938/{ENTRY}.co"
IMAGE = "dd8aba6f6d81802fc850e24e541b44d76dafaf9f35c44d7bed7d8b158b7875d9"
WIDTHS = "f3fdbc9dce735ea8f18a2962c549c6881d75b18da9fe12deefc4e4430de625be"
EDITS = [(145, 1), (474, 256), (479, 1), (482, 1 << 32), (498, 256),
         (511, 1), (514, 1), (516, 1), (550, 1), (689, 1), (701, 1),
         (719, 1), (752, 1 << 32), (812, 1 << 41), (900, 1 << 50),
         (1063, 1), (1245, 1), (1426, 1), (1444, 1), (1538, 1),
         (2374, 1 << 40), (2633, 1)]

ENTRY_EDITS = [5, 40, 74, 137, 138, 139, 140, 301, 303, 306, 307, 308, 351, 355,
               364, 365, 370, 371, 373, 374, 376, 377, 378, 380, 382, 383, 385,
               386, 388, 395, 408, 410, 412, 416, 417, 425, 428, 435, 437, 442,
               443, 444, 451, 457, 458, 472, 473]

GRID_EDITS = [0, 7, 19, 34, 49, 53, 64, 73, 78, 91, 102, 105, 114, 121, 127,
              131, 135, 186, 189, 192, 200, 202, 204, 208, 211, 216, 217, 227, 230]

FEED_EDITS = [137, 151, 165, 172, 181, 239, 258, 278, 305, 328, 345, 462,
              469, 471, 481, 495, 505, 685, 692, 702, 716, 787, 794, 805,
              883, 975, 1065, 1160, 1246, 1338, 1349, 1421, 1493, 1502, 1505, 1536,
              1537, 1540, 1553, 1555, 1570, 1571, 1584, 1613, 1668, 1698]

TAIL_EDITS = [521, 529, 535, 539, 545, 549, 1699, 1700, 1701, 1702, 1703, 1704, 1705,
              2340, 2341, 2358, 2362, 2367, 2373, 2374, 2378, 2498, 2505, 2506, 2507,
              2508, 2627, 2631]


def split(image, asm=None):
    require(sha256(image).hexdigest() == IMAGE, "unreviewed contiguous image")
    elf = ELFFile(BytesIO(image))
    text = elf.get_section_by_name(".text")
    sym, = elf.get_section_by_name(".dynsym").get_symbol_by_name(ENTRY)
    require(sym["st_value"] == text["sh_addr"] == 0x1e00 and text.data_size == 76136,
            "contiguous text extent")
    widths = bytes.fromhex((machine.ROOT / "tests/contiguous.widths").read_text())
    require(sha256(widths).hexdigest() == WIDTHS, "changed DTK row split")
    words = text.data()
    rows = []
    off = 0
    for i in range(11400):
        two = (widths[i//8] >> (i%8)) & 1
        lo, *hi = struct.unpack_from("<II" if two else "<I", words, off)
        rows.append(lo + (((hi[0]+1) << 32) if two else 0))
        off += 4*(1+two)
    require(off == len(words) and rows[-1] == 0xbf810000, "unconsumed text")
    if asm is not None:
        cursor = count = 0
        for line in asm.splitlines():
            if "//" not in line:
                continue
            address, args = line.split("//", 1)[1].split(":", 1)
            data = [int(x, 16) for x in args.split("<", 1)[0].split()]
            require(1 <= len(data) <= 2 and int(address, 16) == 0x1e00 + cursor,
                    "noncontiguous disassembly")
            lo, *hi = data
            word = lo + (((hi[0]+1) << 32) if hi else 0)
            require(count < len(rows) and rows[count] == word, "DTK word mismatch")
            cursor += 4*len(data)
            count += 1
        require(count == len(rows) and cursor == len(words), "incomplete disassembly")
    return rows[:2634]


def bridge():
    """Elaborate the adapters in specs with the audited MMAC model."""
    root = machine.ROOT / "integration"
    grid = (root / "Contiguous.lean").read_text(encoding="utf8")
    model = (root / "Accumulation.lean").read_text(encoding="utf8")
    numeric = (root / "GridTolerance.lean").read_text(encoding="utf8")
    marker = "-- Insert the audited real and grid definitions here."
    require(numeric.count(marker) == 1 and grid.count("noncomputable section") == 1,
            "missing contiguous integration marker")
    model = re.sub(r"^#print axioms .*?$", "", model, flags=re.M)
    return numeric.replace(marker, grid.replace("noncomputable section", model + "\nnoncomputable section"))


def source(rows, upstream=False):
    checks = []
    for pc, flip in EDITS:
        checks.append(f"!accepted (code.set! {pc} (code[{pc}]! ^^^ {flip})) 3")
    for pc in TAIL_EDITS:
        checks.append(f"!Interior.check (code.set! {pc} (code[{pc}]! ^^^ 1))")
    for pc in FEED_EDITS:
        checks.append(f"!Feed.check (code.set! {pc} (code[{pc}]! ^^^ 1))")
    for pc in GRID_EDITS:
        checks.append(f"!Dispatch.guards (code.set! {pc} (code[{pc}]! ^^^ 1))")
    checks.append(f"({ENTRY_EDITS} : List Nat).all (Entry.lost code)")
    header = "import Hcu.Check.GridEntry"
    proof = "theorem sound (ok : verify = true) : Claims"
    close = "theorem result : Claims := sound (by native_decide)"
    if upstream:
        adapter = bridge()
        header = re.sub(r"^#print axioms .*?$", "", adapter, flags=re.M)
        proof = "theorem proveTile (ok : verify = true) : Claims"
        close = "theorem result : ComparedTile := sound (by native_decide)"
    bind = """def ComparedTile := Claims ∧ Budget.Tolerated code
theorem sound (yes : verify = true) : ComparedTile :=
  let h := proveTile yes
  ⟨h,Budget.certify h.2.2.1⟩
""" if upstream else ""
    return f"""{header}
open Hcu.Contiguous
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
def code : Hcu.Attention.Raw.Code := #{rows}
def negatives := {" && ".join(checks)}
def verify := Dispatch.guards code && Feed.check code && Interior.check code && ((List.range 64).all fun j => accepted code (j+1)) && (Entry.check code && negatives)
def Claims := Interior.Stores code ∧ (∀ n, 0 < n → n ≤ 64 → Dispatch.Grid code n) ∧ Entry.Whole code ∧ Entry.FirstLane ∧ negatives = true
{proof} := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  have grid (n : Nat) (lo : 0 < n) (hi : n ≤ 64) : Dispatch.Grid code n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Dispatch.grid ok.1.1.1.1
      (Feed.refineTile ok.1.1.1.2 (certify (ok.1.2 k (by omega))) (Interior.stores ok.1.1.2))
  exact ⟨Interior.stores ok.1.1.2,grid,Entry.certify ok.2.1 (grid 64 (by decide) (by decide)),Entry.sufficient,ok.2.2⟩
{bind}#print axioms sound
{close}
#print axioms result
"""


def verify(image, asm=None, upstream=False):
    proof = source(split(image, asm), upstream)
    cwd, env = machine.ROOT, os.environ.copy()
    if upstream:
        cwd = machine.ROOT.parent / "specs"
        env["LEAN_PATH"] = str(machine.ROOT / ".lake/build/lib/lean")
    proc = subprocess.run(machine.backend(), input=proof, capture_output=True, cwd=cwd, env=env,
                          encoding="utf8", timeout=600)
    require(proc.returncode == 0, "contiguous proof failed: " + (proc.stdout + proc.stderr)[:800])
    clean, closed = machine.dependencies(proc.stdout)
    return dict(nv_bf16_contract=upstream, image=IMAGE, widths=WIDTHS, source=sha256(proof.encode()).hexdigest(),
                scaled_tolerance=(dict(relative="88/1000", floor="2^-126", align_max="2^-18",
                                       requires="matching active expert, unit scales, both MMAC halves "
                                                "satisfy Alignment.Run, finite BF16 store bound")
                                  if upstream else None),
                soundness_axioms=clean, closed_instance_axioms=closed,
                tile=[256, 256, 64], waves=12, depths=64, negative_edits=len(EDITS) + len(TAIL_EDITS) + len(FEED_EDITS) + len(GRID_EDITS) + len(ENTRY_EDITS),
                entry=dict(m=[256, 2048, 2816], n=4096, k=4096, modes=2, experts=4, wave_runs=30720,
                           scalar_nop_rejections=len(ENTRY_EDITS), fixed_virtual_bases=True),
                scope="PC 0-2633 for the three entry shapes; core 474-2633 with setup slices, K=64..4096 step 64, interior, alpha=1, beta=0, "
                      "projected branches, operand order, phase progress, DS and B routing, 256x256 stores, BF16 pack, "
                      "exact integer per-channel expression, K permutation, grid writers N=4096 M=256*m",
                requires="DTK row split and live-ins, phase barriers with retirement; "
                         "one GEMM, batch=split=1, lane-zero estimates within correction domain, full EXEC at readfirstlane; M0 bits 18:17 rotate 32B units in each KiB; wave64 MMAC layout; "
                         "projected descriptor, ALU, packed scales, pitch and no-wrap conditions; "
                         "no full memory, floating-point value, unrestricted dispatch or device execution claim")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group(required=True)
    group.add_argument("--image", type=Path)
    group.add_argument("--fetch", action="store_true", help="read the pinned public CO in memory")
    cli.add_argument("--asm", type=Path, help="also compare all 11,400 DTK rows")
    cli.add_argument("--upstream", action="store_true",
                     help="also instantiate the SM90/100 exact BF16 comparisons at N=K=4096")
    args = cli.parse_args()
    if args.fetch:
        with urlopen(URL, timeout=30) as response:
            image = response.read(88257)
    else:
        image = args.image.read_bytes()
    print(verify(image, args.asm.read_text() if args.asm else None, args.upstream))
