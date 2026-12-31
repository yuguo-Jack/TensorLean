"""Verify projected launch, routing and stores of the pinned public gfx938 W16A16 CO."""
import argparse
import json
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
    shared = machine.cast_source()
    output = (root / "GridBytes.lean").read_text(encoding="utf8")
    checked = numeric.replace(marker, grid.replace("noncomputable section", model + "\nnoncomputable section"))
    scaled = (root / "ScaledGrid.lean").read_text(encoding="utf8")
    return "\n".join((checked, shared, output, scaled))


HEIGHTS = tuple(range(1, 12))
BLOCK_ROWS = sum(HEIGHTS)


def routing(layout):
    """Build row witnesses from m_indices. The generated Lean theorem also
    checks completeness of this list against the supplied signed labels."""
    require(type(layout) is list and len(layout) in {256*m for m in HEIGHTS},
            "expected a multiple of 256 from 256 to 2816")
    require(all(type(g) is int and -1 <= g < 4 for g in layout),
            "m_indices must contain only -1 or an expert in [0,4)")
    require(all(g >= 0 for g in layout[::256]),
            "padding at a 256-row block head is outside the proved entry model")
    bad = [i for i, r in enumerate(layout) if r >= 0 and layout[i//256*256] != r]
    first = None
    if bad:
        i = bad[0]
        e, r = layout[i//256*256], layout[i]
        first = dict(row=i, column=0, block_expert=e, row_expert=r,
                     projected=4096*(e+1), reference=4096*(r+1))
    return dict(status="refuted_in_projection" if bad else "proved_active_routing",
                first=first, conflicting_rows=bad, padding_rows=layout.count(-1),
                witness="token and scales 1, weight[e]=1+e, overwrite, N=K=4096",
                scope="exact integer routing of active rows in the external table model")


def scale_diagnostic(audit):
    """Interval centers and radii in Scaled.AtTag. Centers are pre-rounding."""
    example = None
    if audit["first"]:
        x = audit["first"]
        i, j = x["row"], x["column"]

        def band(e):
            d = (1 + j % 31 + 32*e)*(1 + i % 17)
            return dict(center=4096*d, radius=380*d)

        example = dict(row=i, column=j, selected=band(x["block_expert"]),
                       reference=band(x["row_expert"]))
    return dict(first=example, outside_row_band=len(audit["conflicting_rows"])*4096,
                witness="X=W=1, scaleA[e,j]=1+j%31+32*e, scaleB[i]=1+i%17",
                band="|y-4096*d| <= 380*d for d=scaleA*scaleB on active rows",
                padded_exact_zero=True, exists_for_every_initial_memory=True,
                requires="8+8 MMAC relation, two RNE FP32 multiplies without overflow or FTZ, finite BF16")


def source(rows, upstream=False, layout=None):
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
    checks.append("Entry.labelEdits code")
    checks.append("GridScale.edits code")
    checks.append("GridLDS.rejects code")
    checks.append("GridRegs.rejects code")
    checks.append("GridBuffer.extra code")
    checks.append("GridProducer.controls code")
    header = "import Hcu.Check.WriteQueue\nimport Hcu.Check.CastReplay"
    proof = "theorem sound (ok : core = true) : Claims"
    close = "theorem result : Claims := sound (by native_decide)"
    if upstream:
        adapter = bridge()
        header = re.sub(r"^#print axioms .*?$", "", adapter, flags=re.M)
        proof = "theorem proveTile (ok : core = true) : Claims"
        close = "theorem result : ComparedTile := sound (by native_decide)"
    extra, test, claim, term = "", "", "", ""
    if layout is not None:
        require(upstream, "layout audit requires the upstream adapter")
        bad = routing(layout)["conflicting_rows"]
        labels = [g if g >= 0 else 0xffffffff for g in layout]
        extra = (f"def groups : Array Nat := #{labels}\ndef conflicts : List Nat := {bad}\n"
                 f"def blocks : Nat := {len(layout)//256}\n")
        test = " && NV.audit groups conflicts blocks"
        claim = " ∧ NV.Audited code groups conflicts blocks ∧ Budget.Audit code groups conflicts blocks"
        claim += " ∧ GridBytes.AuditBytes code groups conflicts blocks ∧ Scaled.Audit code groups conflicts blocks"
        term = ",NV.audited (NV.routing h.2.2.1) yes.2,Budget.audited reads written yes.2"
        term += ",GridBytes.audited bytes (Budget.audited reads written yes.2) yes.2,Scaled.audited scaled yes.2"
    bind = f"""def ComparedTile := Claims ∧ Budget.Tolerated code ∧ Budget.Disagreement code ∧ Budget.ReadResult code ∧ Budget.GridResult code ∧ GridBytes.Certified code ∧ Scaled.Certified code ∧ NV.Routing code{claim}
theorem sound (yes : verify = true) : ComparedTile := by
  {"rw [verify,Bool.and_eq_true] at yes" if layout is not None else ""}
  let h := proveTile {"yes.1" if layout is not None else "yes"}
  have reads := Budget.readResult h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  have written := Budget.gridResult reads h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.1
  have bytes := GridBytes.certify reads written h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
  have scaled := Scaled.certify reads written h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
  exact ⟨h,Budget.certify h.2.2.1,Budget.disagree h.2.2.1,reads,written,bytes,scaled,NV.routing h.2.2.1{term}⟩
""" if upstream else ""
    return f"""{header}
open Hcu.Contiguous
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
def code : Hcu.Attention.Raw.Code := #{rows}
def negatives := {" && ".join(checks)}
{extra}def core := Dispatch.guards code && Feed.check code && Interior.check code && ((List.range 64).all fun j => accepted code (j+1)) && (Entry.check code && GridScale.check code && (GridScale.separated && negatives && (GridRegs.aliasCheck code && GridBuffer.check code && (GridBuffer.negative code && GridProducer.check code && (GridProducer.hazard code && GridWrite.check code && (GridWrite.changed code && CastReplay.check code && CastReplay.flipped code))))))
def verify := core{test}
def Claims := Interior.Stores code ∧ (∀ n, 0 < n → n ≤ 64 → Dispatch.Grid code n) ∧ Entry.Whole code ∧ Entry.Reading code ∧ GridMemory.Supplied code ∧ GridScale.Certified code ∧ GridProducer.Supplied code ∧ GridWrite.Certified code ∧ CastReplay.Trace code ∧ CastReplay.WrongTie code ∧ GridWrite.Aliased code ∧ GridProducer.Mapped code ∧ GridProducer.Altered code ∧ GridBuffer.Core code ∧ GridBuffer.Supplied code ∧ GridBuffer.Edited code ∧ (∀ n, 0 < n → n ≤ 64 → GridBuffer.Ordered code n ∧ GridBuffer.AtIssue code n) ∧ GridScale.Observed code ∧ (∀ n, 0 < n → n ≤ 64 → GridLDS.Certified code n) ∧ GridLDS.Delivery code ∧ (∀ n, 0 < n → n ≤ 64 → GridFold.Audited code n) ∧ GridRegs.Delivered code ∧ GridRegs.WrongBank code ∧ Entry.FirstLane ∧ WriteQueue.Certified code ∧ negatives = true
{proof} := by
  simp only [core,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  have grid (n : Nat) (lo : 0 < n) (hi : n ≤ 64) : Dispatch.Grid code n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Dispatch.grid ok.1.1.1.1
      (Feed.refineTile ok.1.1.1.2 (certify (ok.1.2 k (by omega))) (Interior.stores ok.1.1.2))
  have whole := Entry.certify ok.2.1.1 (grid 64 (by decide) (by decide))
  have stream := GridMemory.supplied (Entry.reading whole)
  have scales := GridScale.certify ok.2.1.2 whole
  have aligned := (grid 64 (by decide) (by decide)).2.1.2.2.1
  have loads := GridBuffer.full ok.2.2.2.1.2 aligned (Entry.reading whole)
  have packets := GridProducer.mapped ok.2.2.2.2.1.2 aligned (Entry.reading whole)
  have writes := GridWrite.certify ok.2.2.2.2.2.1.2 (Entry.reading whole)
  have tail := ok.2.2.2.2.2.2
  exact ⟨Interior.stores ok.1.1.2,grid,whole,Entry.reading whole,stream,scales,
    GridProducer.supplied (Entry.reading whole) loads packets,
    writes,CastReplay.trace tail.1.2,CastReplay.wrongTie tail.1.2 tail.2,GridWrite.aliased tail.1.1,
    packets,GridProducer.altered ok.2.2.2.2.2.1.1,
    loads,GridBuffer.supplied (Entry.reading whole) loads,GridBuffer.edited ok.2.2.2.2.1.1,
    fun n lo hi => ⟨GridBuffer.ordered (grid n lo hi).2.1.1,GridBuffer.atIssue (grid n lo hi).2.1.1⟩,
    GridScale.observed scales stream ok.2.2.1.1,
    fun n lo hi => GridLDS.certify (grid n lo hi).2.1.1,
    GridLDS.delivery (Entry.reading whole),
    fun n lo hi => GridFold.audit (grid n lo hi).2.1.1,
    GridRegs.deliver (Entry.reading whole),GridRegs.aliasWitness ok.2.2.2.1.1,
    Entry.sufficient,WriteQueue.certify writes,ok.2.2.1.2⟩
{bind}#print axioms sound
{close}
#print axioms result
"""


def verify(image, asm=None, upstream=False, layout=None):
    proof = source(split(image, asm), upstream, layout)
    audit = routing(layout) if layout is not None else None
    cwd, env = machine.ROOT, os.environ.copy()
    if upstream:
        cwd = machine.ROOT.parent / "specs"
        env["LEAN_PATH"] = str(machine.ROOT / ".lake/build/lib/lean")
    proc = subprocess.run(machine.backend(), input=proof, capture_output=True, cwd=cwd, env=env,
                          encoding="utf8", timeout=600)
    require(proc.returncode == 0, "contiguous proof failed: " + (proc.stdout + proc.stderr)[:800])
    clean, closed = machine.dependencies(proc.stdout)
    return dict(nv_bf16_contract=upstream, image=IMAGE, widths=WIDTHS, source=sha256(proof.encode()).hexdigest(),
                routing=audit,
                conversion=dict(start=1699, end_inclusive=2340, registers=128,
                                tie_edit=dict(pc=1700, before=32767, after=32768,
                                              fp32="3f808000", original="3f80", edited="3f81")),
                write_queue=dict(per_block=65536, bytes_per_request=2,
                                 steps_upper_bound_per_256_rows=2097152,
                                 frame="pending, retired and outside D, arbitrary issue and retire order",
                                 confluence="for identical per-request data", byte_refinement=upstream),
                layout_tolerance=(dict(
                    failing_elements=len(audit["conflicting_rows"])*4096,
                    active_elements=(len(layout)-layout.count(-1))*4096,
                    padded_elements=layout.count(-1)*4096,
                    relative="88/1000", absolute="2^-126", local_u_max="2^-18",
                    padded_abs_max="2^-134", padded_zero_if_bf16=True,
                    reference="per-row tag 4096*(1+expert), not an NV Pre check",
                    nonunit_scales=scale_diagnostic(audit),
                    finite_queue=dict(exists_for_every_initial_memory=True, padded_exact_zero=True,
                                      requests=len(layout)*4096, diagnostic_only=True,
                                      requires="8+8 MMAC error relation, finite representable scaled FP32 and finite BF16"),
                    scope="all completed diagnostic runs with a common byte memory, conditional MMAC model")
                    if layout is not None else None),
                active_switch=(dict(
                    status="refuted_in_projection", alignment=128, first_row=128,
                    affected_elements=128*4096, projected=4096, reference=8192,
                    disjoint_tolerance=True, padding=False, input_stream_from_flat_reads=True,
                    arithmetic_model_inhabited=True, common_output_image=True,
                    scope="NV SM90/100 grouped Pre with two consecutive 128-row experts, "
                          "unit token and scales, weight[e]=1+e, compared to the pinned HCU CO")
                    if upstream else None),
                scaled_tolerance=(dict(relative="88/1000", floor="2^-126", align_max="2^-18",
                                       requires="matching active expert, unit scales, both MMAC halves "
                                                "satisfy Alignment.Run, finite BF16 store bound")
                                  if upstream else None),
                soundness_axioms=clean, closed_instance_axioms=closed,
                tile=[256, 256, 64], waves=12, depths=64, negative_edits=len(EDITS) + len(TAIL_EDITS) + len(FEED_EDITS) + len(GRID_EDITS) + len(ENTRY_EDITS) + 7 + 7 + 9 + 11 + 11 + 8 + 2,
                output_descriptor=dict(lane_runs=16*512, scalar_runs=BLOCK_ROWS,
                                       stores_per_run=128, offset_edits=[2378,2506],
                                       exact_writer_per_half=True,
                                       numeric_image="per-cell and final BF16 byte bounds for active block heads, including nonunit scales"
                                       if upstream else None),
                a_descriptor=dict(states=4*16*4*64, panels_per_wave=8, counter_exit=64,
                                  edits=8, dead_borrow_control=502, same_lds_after_edit=483,
                                  missed_carry=500, wrong_page=505, address_65536=[506, 508],
                                  assumption="offen byte limit and M0 rotation"),
                b_descriptor=dict(states=BLOCK_ROWS*2*65, scalar_events=5+6*64, disabled_prefetch=64,
                                  edits=11, changed_requests=[dict(pc=809, wave=3, row=128),
                                                              dict(pc=1172, wave=7, row=256)],
                                  assumption="gfx938 idxen offen, 48-bit base, stride bits 61:48, index < bound"),
                register_inputs=dict(ready="latest completed packet", drains=5, bank_edits=6,
                                     alias=dict(pc=795, vgpr=196, issue=95, use=107),
                                     events_per_wave_at_k4096=5+167*64, consumed_b_tiles=64,
                                     unused_b_prefetch=1),
                lds=dict(pages=2, bytes_per_page=32768, drain_nops=9, unique_last_writer=True,
                         source="producer entry registers", depths=64),
                entry=dict(m=[256*m for m in HEIGHTS], n=4096, k=4096, modes=2, experts=4, wave_runs=16*BLOCK_ROWS*2*12*4,
                           scalar_nop_rejections=len(ENTRY_EDITS), fixed_virtual_bases=True,
                           scale_loads=dict(pcs=[1498, 1500, 1502], flag_pc=1539, waves=8,
                                            scale_tag_pairs=4*4*17*31, unit_dot=4096,
                                            changed_operands=2, rejections=7, row_mask=0xffffffff),
                           flat_inputs=dict(byte_addressed=True, half_bytes=2, terms_per_output=4096,
                                            consumes_entry_files=True, inverse_address_check=True),
                           table_load=dict(pc=227, transfer_pc=230, rejections=7,
                                           changed_expert=2, from_memory=True)),
                scope="PC 0-2633 for the three entry shapes; core 474-2633 with setup slices, K=64..4096 step 64, interior, alpha=1, beta=0, "
                      "projected branches, operand order, phase progress, DS and B routing, 256x256 stores, BF16 pack, "
                      "exact integer per-channel expression, K permutation, grid writers N=4096 M=256*m",
                requires="DTK row split and live-ins, phase barriers with retirement, VM/LGKM drain, register-packet completion and coherent LDS bytes; "
                         "one GEMM, batch=split=1, lane-zero estimates within correction domain, full EXEC at readfirstlane; M0 bits 18:17 rotate 32B units in each KiB; wave64 MMAC layout; "
                         "descriptor interpretation, ALU, packed scales, pitch and no-wrap conditions; "
                         "no full memory, floating-point value, unrestricted dispatch or device execution claim")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group(required=True)
    group.add_argument("--image", type=Path)
    group.add_argument("--fetch", action="store_true", help="read the pinned public CO in memory")
    cli.add_argument("--asm", type=Path, help="also compare all 11,400 DTK rows")
    cli.add_argument("--upstream", action="store_true",
                     help="also instantiate the SM90/100 exact BF16 comparisons at N=K=4096")
    cli.add_argument("--layout", type=Path,
                     help="JSON array of m_indices. Implies --upstream. Exit 1 for active row conflicts.")
    args = cli.parse_args()
    try:
        if args.fetch:
            with urlopen(URL, timeout=30) as response:
                image = response.read(88257)
        else:
            image = args.image.read_bytes()
        labels = None
        if args.layout is not None:
            labels = json.loads(args.layout.read_bytes())
            if labels is None:
                cli.error("expected a JSON array of m_indices")
        report = verify(image, args.asm.read_text() if args.asm else None,
                        args.upstream or labels is not None, labels)
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))
    if labels is None:
        print(report)
    else:
        print(json.dumps(report, indent=2))
        if report["routing"]["conflicting_rows"]:
            raise SystemExit(1)
