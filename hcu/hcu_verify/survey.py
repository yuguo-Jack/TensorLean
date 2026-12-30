"""Inspect a masked BF16 prefetch image. Structural evidence only, never a proof."""

import argparse
from collections import Counter
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from struct import unpack_from

from elftools.elf.elffile import ELFFile
import msgpack

from .capture import one, require, symbol, unique_map
from .flow import BRANCH, bind, parse


def blocks(rows):
    heads = {0}
    for pc, row in rows.items():
        op = row.words[0] >> 16
        require(
            not row.op.startswith(("s_setpc", "s_swappc", "s_call", "s_rfe", "s_trap")),
            f"unmodeled control transfer at {pc:#x}",
        )
        if op in BRANCH or row.op.startswith(("s_branch", "s_cbranch", "s_endpgm")):
            targets = row.edges()
            require(all(q in rows for q in targets), f"invalid branch at {pc:#x}")
            heads.update(targets)
            if pc + 4 in rows:
                heads.add(pc + 4)
    groups = {}
    for pc, row in rows.items():
        if pc in heads:
            begin = pc
            groups[begin] = []
        groups[begin].append(row)
    pred = {h: set() for h in heads}
    edges = {}
    for h, group in groups.items():
        end = group[-1]
        if end.words[0] >> 16 in BRANCH or end.op == "s_endpgm":
            edges[h] = end.edges()
        else:
            edges[h] = [end.pc + 4 * len(end.words)]
        for q in edges[h]:
            require(q in heads, f"invalid fallthrough at {end.pc:#x}")
            pred[q].add(h)
    live, todo = set(), [0]
    while todo:
        h = todo.pop()
        if h not in live:
            live.add(h)
            todo.extend(edges[h])
    require(any(not edges[h] for h in live), "no reachable halt")
    dom = {h: {0} if not h else set(live) for h in live}
    changed = True
    while changed:
        changed = False
        for h in sorted(live - {0}):
            current = {h} | set.intersection(*(dom[p] for p in pred[h] & live))
            if current != dom[h]:
                dom[h] = current
                changed = True
    loops = []
    for latch in sorted(live):
        for head in edges[latch]:
            if head not in dom[latch]:
                continue
            members, work = {head}, [latch]
            while work:
                b = work.pop()
                if b not in members:
                    members.add(b)
                    work.extend(pred[b] & live)
            ops = Counter(r.op for m in members for r in groups[m])
            loops.append(
                {
                    "head": head,
                    "latch": groups[latch][-1].pc,
                    "blocks": sorted(members),
                    "mmac": sum(v for op, v in ops.items() if op.startswith("v_mmac")),
                    "barriers": ops["s_barrier"],
                    "waits": ops["s_waitcnt"],
                }
            )
    return edges, loops, sorted(heads - live)


def survey(image, asm, entry):
    elf = ELFFile(BytesIO(image))
    base, rows = parse(asm, entry, limit=65536)
    bind(image, entry, base, rows)
    note = one(
        (
            n
            for s in elf.iter_sections()
            if s["sh_type"] == "SHT_NOTE"
            for n in s.iter_notes()
            if n["n_name"] == "AMDGPU" and n["n_type"] == 32
        ),
        "AMDGPU note",
    )
    meta = msgpack.unpackb(note["n_desc"], raw=False, object_pairs_hook=unique_map)
    kernel = one((k for k in meta["amdhsa.kernels"] if k[".name"] == entry), "kernel")
    kd, _, desc = symbol(elf, entry + ".kd", "STT_OBJECT", 2)
    require(
        len(desc) == 64 and kd + unpack_from("<q", desc, 16)[0] == base, "wrong kernel descriptor"
    )
    args = [(a[".offset"], a[".size"], a[".value_kind"]) for a in kernel[".args"]]
    public = [(i * 8, 8, "global_buffer") for i in range(4)] + [
        (32 + i * 4, 4, "by_value") for i in range(7)
    ]
    require(
        args[:11] == public and all(kind.startswith("hidden_") for _, _, kind in args[11:]),
        "expected four pointers and seven integers",
    )
    require(
        kernel[".wavefront_size"] == 64 and kernel[".max_flat_workgroup_size"] >= 256,
        "wrong launch profile",
    )
    edges, loops, unreachable = blocks(rows)
    waits = [
        dict(pc=r.pc, vm=r.words[0] % 16)
        for r in rows.values()
        if 0xBF8C0F70 < r.words[0] <= 0xBF8C0F7F
    ]
    return {
        "status": "structural_only",
        "sha256": sha256(image).hexdigest(),
        "entry": entry,
        "entry_va": base,
        "arguments": args,
        "blocks": edges,
        "loops": loops,
        "unreachable_blocks": unreachable,
        "partial_vm_waits": waits,
        "bytes": sum(4 * len(r.words) for r in rows.values()),
        "instructions": len(rows),
        "opcodes": dict(Counter(r.op for r in rows.values())),
        "open": [
            "runtime dispatch and executable identity",
            "instruction semantics",
            "partial counter retirement and LDS visibility",
            "numeric bounds",
        ],
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("image", type=Path)
    cli.add_argument("assembly", type=Path)
    cli.add_argument("--entry", required=True)
    args = cli.parse_args()
    print(
        json.dumps(survey(args.image.read_bytes(), args.assembly.read_text(), args.entry), indent=2)
    )


if __name__ == "__main__":
    main()
