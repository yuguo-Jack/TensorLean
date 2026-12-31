"""All-path certificates for asynchronous register availability.

The importer is restricted to the twelve pinned main programs. It follows
both successors of a conditional, including loop backedges, and does not
require any particular branch outcome. Direct-to-LDS packets have no
explicit destination register and do not shorten a register wait.
"""
from dataclasses import dataclass, replace
from hashlib import sha256
import re

from hcu_verify import main_isa, dot_wait
from hcu_verify.capture import require
from hcu_verify import Unsupported


@dataclass(frozen=True)
class Issue:
    refs: int
    dest: tuple
    kind: int
    vm: int
    lg: int
    successors: tuple


def project(lines):
    parents = main_isa.edges(lines)
    children = [[] for _ in lines]
    for i, ps in enumerate(parents):
        for p in ps:
            children[p].append(i)
    result = []
    for pc, line in enumerate(lines):
        text = line.split("//")[0].strip()
        op = text.split()[0]
        regs = dot_wait.regs(text)
        # Every explicit reference counts, including a later overwrite.
        refs = sum(1 << i for i in set(regs))
        kind = 0
        if op.startswith("global_load_"):
            kind = 1
        elif op in {"ds_read_b128", "ds_read_m32x16_b16_alt", "ds_bpermute_b32"}:
            kind = 2
        elif op.startswith("s_load_dword"):
            kind = 3
        elif op.startswith("buffer_load_"):
            require(text.endswith("lds"), "unrecognized buffer read")
        elif ("load" in op or op.startswith(("ds_", "s_swappc", "s_setpc", "s_rfe"))
              or "atomic" in op):
            raise ValueError("unrecognized issue")
        dest = tuple(dot_wait.regs(text.split(",", 1)[0])) if kind else ()
        require(not kind or (dest and dest == tuple(range(dest[0], dest[0]+len(dest)))),
                "noncontiguous register write")
        vm = lg = 16
        if op == "s_waitcnt":
            word, = main_isa.words(line)
            require(word >> 16 == 0xbf8c, "unknown waitcnt")
            vm, lg = ((word >> 14) & 3) * 16 + (word & 15), (word >> 8) & 15
            require((word & 0x30f0) == 0x70 and (vm < 16 or vm == 63),
                    "unreviewed wait counter range")
            require(vm == int((re.findall(r"vmcnt\((\d+)\)", text) or ["63"])[0])
                    and lg == int((re.findall(r"lgkmcnt\((\d+)\)", text) or ["15"])[0]),
                    "waitcnt text and bits disagree")
            vm = 16 if vm == 63 else vm
            lg = 16 if lg == 15 else lg
        result.append(Issue(refs, dest, kind, vm, lg, tuple(sorted(set(children[pc])))))
    return result


class Conflict(Unsupported):
    def __init__(self, writer, path):
        super().__init__(f"register may still be pending: {writer} -> {path[-1]}")
        self.writer, self.path = writer, path


def ranks(rows):
    # For each asynchronous writer, find a lower bound on the number
    # of younger same-class issues on every still-pending path to a PC.
    table = [{} for _ in rows]
    for p, start in enumerate(rows):
        if not start.dest:
            continue
        stack = [(j, 0, ()) for j in start.successors]
        mask = sum(1 << i for i in start.dest)
        while stack:
            i, age, path = stack.pop()
            row = rows[i]
            if table[i].get(p, 16) <= age:
                continue
            table[i][p] = age
            if row.refs & mask:
                raise Conflict(p, path + (i,))
            if age >= (row.vm if start.kind == 1 else row.lg):
                continue
            next_age = min(15, age + int(start.kind == row.kind))
            stack.extend((j, next_age, path + (i,)) for j in row.successors)
    return table


def encode(i, row, incoming):
    # Low 51 bits are the schedule, then 512 explicit register bits,
    # then (12-bit issuer PC, 4-bit lower bound) entries.
    other = [j+1 for j in row.successors if j != i+1]
    require(len(other) <= 1 and all(0 < t < 4096 for t in other) and
            len(incoming) < 4096 and len(row.dest) < 32 and row.refs < 1 << 512, "queue shape")
    x = len(incoming) | ((other or [0])[0] << 12) | ((i+1 in row.successors) << 24)
    x |= row.kind << 25 | row.vm << 27 | row.lg << 32
    x |= (row.dest[0] if row.dest else 0) << 37 | len(row.dest) << 46 | row.refs << 51
    for j, (pc, rank) in enumerate(sorted(incoming.items())):
        require(pc < 4096 and 0 <= rank < 16, "queue entry")
        x |= (pc*16 + rank) << (563 + 16*j)
    return x


# Each digest is for the DTK opcode and operand text of the fixed
# function, excluding spacing and the separately bound address/word column.
TEXT = {
  "012d46a4c738cafb863e1996e18ddb1e7f6d390bcf7112486d51e432c65b2ce8": "b45bbd445e9bbd984e344b5c977b36be489b5e6eb5240d21af7fa1f66b2212af",
  "1d0ded6486acc8765c4346e66b81cba65b5235057702462da64e3aaaf24ce593": "7387e3cccda9722c4c2d6098a7057da46479644b8d3bfed756a0e3af7bf38a59",
  "2ed12a8ba08eab5d998314735320cb17492144c3c6bb6c962d92b93d4b52246d": "3c383463fb305bac6bd1a897c30436e9a860a4c93a14635a32f378cf81babdf6",
  "33ec02f21a8a920d1c9861bc064dc723aadc2d31e6397479ecfd215609260c3c": "b1f8bb0d11080a8036bb1ad45ea7bef5636bfddceda8b99ecc938b3e1468273c",
  "513130859ccc4948b74a28e1db3c9e1d539314cfa7f0a1e14b0bee56e75ded5b": "e55929adcb8183be44a4cda62a76b514257c8854b3fe0128a42e1c63a3d9d9c4",
  "53df5a5b1879ba49f68f7478cf6c63844ebf3e3d18777aac15525929a6e15415": "db817ffadd2d2ebc66cdc2102f3f2945ad231dfa7f79a3a6ddf6a8c489c95bde",
  "5f3f3a664d66952858fd83a1c142ec65f4ef7b4104b7f453db123561f8678585": "3a877237c5e688160c45108999996976e8b783d57fd8587cd251839a1df77b9e",
  "61241a9e04a5de1e333f9904c974d5ad1cd85b56961cbfeb21696fc93c14708a": "aac0119a55165610ce27328c31444ddee43383ba98b271344eba43f3ab837cf1",
  "66ccafb2090ad6c08465b1ca1bf3ed7ebeca8f2e846e660a00c44a6d9c77c85c": "adbb13d0657874f4bfadbc8d703354234bf52c43586141b9d57161b51e8b660c",
  "77204921ff4abde9ce828015120c0bbd6a4ef74b64b57adfd9cea81379022543": "491a0a76c74a3434e8d90b9e9b4c9fc11af32f4df6ec717415b9e83e5445cb6a",
  "b57e9a00e10a526ea1cdba08188b516136c81a38f66e615053cade51ae0900ef": "4d1b3af1e1fd1c3d3085efd9b9b6c7896f051f5cebc3a037aac67765e7cd5bf3",
  "e63b77df82512b90e09d81c5b1d97d9626fc315881be0efd3afa5d48bc27f212": "bb526802ce4b6e071c8b69cb0aaadf350d6b0075eb8a0fe7bd0ce7a2651b32e0"
}


def certificate(lines, name, key):
    normalized = "\n".join(" ".join(l.split("//")[0].split()) for l in lines).encode()
    require(key in TEXT and sha256(normalized).hexdigest() == TEXT[key],
            "changed main register projection")
    rows = project(lines)
    require(len(rows) < 4096, "oversized queue projection")
    table = ranks(rows)
    words = [hex(encode(i, row, table[i])) for i, row in enumerate(rows)]
    drains = [(i, p, rank) for i, row in enumerate(rows)
              for p, rank in table[i].items()
              if rank >= (row.vm if rows[p].kind == 1 else row.lg)]
    require(drains, "no observed drains")
    stats = dict(text_sha256=TEXT[key], rows=len(rows), edges=sum(len(r.successors) for r in rows),
                 backedges=sum(j <= i for i, r in enumerate(rows) for j in r.successors),
                 issues=[sum(r.kind == k for r in rows) for k in (1, 2, 3)],
                 witnesses=sum(map(len, table)), waits_with_live_destinations=len({i for i, _, _ in drains}),
                 max_pending=max(map(len, table)), max_rank=max(rank for _, _, rank in drains))
    src = f"def {name} := QueueAge.decode #[{','.join(words)}]"
    examples = []
    removed = []
    for pc, row in enumerate(rows):
        if row.vm == row.lg == 16:
            continue
        weaker = rows[:]
        weaker[pc] = replace(row, vm=16, lg=16)
        try:
            ranks(weaker)
        except Conflict as conflict:
            require(pc in conflict.path, "unrelated wait hazard")
            j, *tail = conflict.path
            examples.append(f"⟨{pc},{conflict.writer},{j},{tail}⟩")
            removed.append(pc)
    stats["wait_sites"] = sum(r.vm != 16 or r.lg != 16 for r in rows)
    stats["unsafe_after_removal"] = removed
    paths = f"def {name}Edits : List QueueAge.Witness := [{','.join(examples)}]"
    return [src, paths], stats
