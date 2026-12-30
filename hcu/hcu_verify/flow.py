"""Untrusted direct CFG and counter checks for the gfx938 pingpong experiment.

Use disassembly for instruction boundaries/labels and raw SOPP words for edges.
No path-feasibility pruning. This diagnostic deliberately cannot certify a kernel.
"""
import argparse
from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
from struct import pack

from elftools.elf.elffile import ELFFile

from . import Unsupported
from .capture import symbol

BRANCH = {0xbf82: "s_branch", 0xbf84: "s_cbranch_scc0", 0xbf85: "s_cbranch_scc1",
          0xbf86: "s_cbranch_vccz", 0xbf87: "s_cbranch_vccnz",
          0xbf88: "s_cbranch_execz", 0xbf89: "s_cbranch_execnz"}
STOPS = {"global_load_dword": ("vm", "ds_write_b32"),
         "ds_write_b32": ("lgkm", "s_barrier"),
         "ds_read_b32": ("lgkm", "global_store_dword")}
WAITS = {0xbf8cc07f: {"lgkm"}, 0xbf8c0f70: {"vm"}, 0xbf8c0070: {"vm", "lgkm"}}
PLAIN = set("""s_load_dwordx4 s_load_dword v_add_u32_e32 v_and_b32_e32 s_mov_b32
s_cmp_eq_u32 v_cmp_lt_u32_e32 v_lshlrev_b32_e32 v_mov_b32_e32 s_or_b64 s_add_i32
s_and_saveexec_b64 s_xor_b64 s_and_b32 v_lshl_or_b32 v_subrev_u32_e32
v_lshlrev_b64 v_add_co_u32_e64 v_addc_co_u32_e64 s_andn2_saveexec_b64
s_cmp_lg_u32 s_cselect_b64 s_and_b64 v_add_co_u32_e32 v_addc_co_u32_e32
ds_write_b32 ds_read_b32 global_store_dword global_load_dword""".split())


@dataclass(frozen=True)
class Row:
    pc: int
    op: str
    words: tuple[int, ...]

    def edges(self):
        w = self.words[0]
        opcode = w >> 16
        after = self.pc + 4*len(self.words)
        if opcode in BRANCH:
            if self.op != BRANCH[opcode] or len(self.words) != 1:
                raise Unsupported(f"branch decode at {self.pc:#x}")
            disp = (w & 0x7fff) - (w & 0x8000)
            target = after + 4*disp
            return [target] if opcode == 0xbf82 else [after, target]
        if self.op == "s_endpgm" and self.words == (0xbf810000,):
            return []
        if opcode & 0xff80 == 0xbf80:
            known = {0xbf800000: "s_nop", 0xbf8a0000: "s_barrier",
                     **dict.fromkeys(WAITS, "s_waitcnt")}
            if self.op != known.get(w) or len(self.words) != 1:
                raise Unsupported(f"unknown SOPP at {self.pc:#x}")
        elif self.op not in PLAIN:
            raise Unsupported(f"unexpected {self.op} at {self.pc:#x}")
        return [after]


def parse(text, entry, *, limit=4096):
    base = None
    rows = {}
    size = 0
    active = False
    for line in text.splitlines():
        header = re.fullmatch(r"([0-9a-fA-F]+) <([^>]+)>:", line.strip())
        if header:
            active = header[2] == entry
            if active:
                if base is not None:
                    raise Unsupported("duplicate symbol")
                base = int(header[1], 16)
            continue
        if not active or not line.strip():
            continue
        match = re.search(r"//\s*([\da-fA-F]+):\s+([\da-fA-F ]+)", line)
        if not match or int(match[1], 16) != base + size:
            raise Unsupported(f"bad disassembly row at {size:#x}")
        words = tuple(int(w, 16) for w in match[2].split())
        if not 1 <= len(words) <= 2 or any(w >= 2**32 for w in words):
            raise Unsupported("unexpected instruction width")
        rows[size] = Row(size, line.split()[0], words)
        size += 4*len(words)
    if not rows or size > limit:
        raise Unsupported("missing function or outside small CFG profile")
    return base, rows


def bind(image, entry, base, rows):
    elf = ELFFile(BytesIO(image))
    pc, _, code = symbol(elf, entry, "STT_FUNC", 6)
    if (elf["e_flags"] != 0xd84 or pc != base or
            b"".join(pack("<I", w) for row in rows.values() for w in row.words) != code):
        raise Unsupported("disassembly differs from gfx938 function bytes")


def graph(rows):
    edges = {pc: row.edges() for pc, row in rows.items()}
    pred = {pc: set() for pc in rows}
    seen, todo = set(), [0]
    while todo:
        pc = todo.pop()
        if pc in seen:
            continue
        seen.add(pc)
        for dst in edges[pc]:
            if dst not in pred:
                raise Unsupported(f"{pc:#x} branches outside function or into literal at {dst:#x}")
            pred[dst].add(pc)
            todo.append(dst)
    if seen != rows.keys() or not any(not targets for targets in edges.values()):
        raise Unsupported("unreachable instructions or missing exit")
    dom = {pc: set(rows) if pc else {0} for pc in rows}
    changed = True
    while changed:
        changed = False
        for pc in rows:
            if pc:
                new = {pc} | set.intersection(*(dom[p] for p in pred[pc]))
                if new != dom[pc]:
                    dom[pc] = new
                    changed = True
    backedges = [(p, q) for p, successors in edges.items() for q in successors if q in dom[p]]
    return edges, backedges


def first_waits(rows, edges, issue, counter, stop):
    # If we reach the dependent access without a wait, return its shortest path.
    queue = [(q, [issue, q]) for q in edges[issue]]
    seen, waits = set(), set()
    for pc, path in queue:
        if pc in seen:
            continue
        seen.add(pc)
        row = rows[pc]
        if row.op == "s_waitcnt" and counter in WAITS.get(row.words[0], ()):
            waits.add(pc)
        elif row.op == stop or not edges[pc] or pc == issue:
            raise Unsupported(f"missing {counter} zero wait on " + " -> ".join(map(hex, path)))
        else:
            queue.extend((q, path+[q]) for q in edges[pc])
    if not waits:
        raise Unsupported("no reachable zero wait")
    return sorted(waits)


def diagnose(rows):
    edges, backedges = graph(rows)
    checks = []
    for pc, row in rows.items():
        if row.op in STOPS:
            counter, stop = STOPS[row.op]
            checks.append({"issue": pc, "counter": counter, "before": stop,
                           "waits": first_waits(rows, edges, pc, counter, stop)})
    if not backedges or not set(STOPS).issubset({r.op for r in rows.values()}):
        raise Unsupported("expected a pingpong loop with data movement")
    return {"status": "structural diagnostic only", "backedges": backedges, "waits": checks,
            "barriers": [pc for pc, r in rows.items() if r.op == "s_barrier"], "cfg": edges}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("image", type=Path)
    cli.add_argument("assembly", type=Path)
    cli.add_argument("--entry", required=True)
    args = cli.parse_args()
    address, instructions = parse(args.assembly.read_text(encoding="utf8"), args.entry)
    blob = args.image.read_bytes()
    bind(blob, args.entry, address, instructions)
    print(json.dumps(dict(sha256=sha256(blob).hexdigest(), **diagnose(instructions)), indent=2))
