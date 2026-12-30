"""Independent record-level diagnostics. No successful diagnostic confers proof status."""

from fractions import Fraction

from . import Unsupported
from .pipeline import Invalid


def need(fact, subject):
    if not fact:
        raise Unsupported(subject)


def insist(fact, witness):
    if not fact:
        raise Invalid(witness)


def dispatch(program, record):
    need(record is not None, "no runtime dispatch record")
    for key in ("sha256", "entry", "arguments"):
        need(key in record, f"missing dispatch {key}")
        insist(program[key] == record[key], f"dispatch {key} differs from ELF")
    need(record.get("bytes") is not None, "runtime object copy length unavailable")
    insist(
        record["bytes"] >= program["file_offset"] + program["size"], "loaded range truncates code"
    )


def mask(initial, transitions):
    need(initial is not None, "unknown initial participants")
    active, stack = initial, []
    for pc, op, value in transitions:
        if op == "and_saveexec":
            stack.append(active)
            active &= value
        elif op == "restore":
            insist(stack, f"restore without save at {pc:#x}")
            expected = stack.pop()
            insist(expected == value, f"EXEC at {pc:#x}: got {value:#x}, expected {expected:#x}")
            active = value
        else:
            raise Unsupported(f"unmodeled EXEC update at {pc:#x}")
    need(not stack, "unresolved EXEC merge")
    return active


def footprint(stores, capacity, mode="global"):
    need(mode == "global", f"unsupported address descriptor {mode}")
    need(capacity is not None, "allocation bounds unavailable")
    occupied = {}
    for pc, addr, width in stores:
        insist(
            0 < width and 0 <= addr <= capacity - width,
            f"{pc:#x}: [{addr},{addr + width}) outside {capacity} bytes",
        )
        for b in range(addr, addr + width):
            insist(b not in occupied, f"byte {b} written by {occupied.get(b)} and {pc}")
            occupied[b] = pc


def versions(writes, reads, complete=True, visible=True):
    """One LDS word per slot. Times are successful completion times for writes."""
    need(complete, "partial counter cannot identify the completed request")
    need(visible, "no inter-wave publication rule")
    for gen, start, end in reads:
        candidates = [(t, g) for g, t in writes if g % 2 == gen % 2 and t < start]
        need(candidates, f"no known writer before generation {gen}")
        t, source = max(candidates)
        insist(source == gen, f"read {gen} selected stale generation {source} at {t}")
        for other, t in writes:
            insist(
                other % 2 != gen % 2 or not start <= t <= end,
                f"read {gen} overlaps overwrite by {other} at {t}",
            )


def progress(blocked, external):
    """Finite mandatory all-of waits. Each nonblocked or externally released wave can run."""
    todo = set(blocked) - set(external)
    while todo:
        enabled = {w for w in todo if not (set(blocked[w]) & todo)}
        insist(enabled, f"closed mandatory wait set {sorted(todo)}")
        todo -= enabled


def dot(terms, i, j, k, observed, tolerance, local_bounds):
    """Operands are ((row, k, value), (k, col, value)) records in logical order."""
    insist(len(terms) == k, f"D[{i},{j}] has {len(terms)} terms, expected {k}")
    need(observed is not None, "special value outside finite arithmetic domain")
    total = 0
    for index, (a, b) in enumerate(terms):
        insist(
            a[:2] == (i, index) and b[:2] == (index, j), f"D[{i},{j}] k={index}: A{a[:2]}, B{b[:2]}"
        )
        total += a[2] * b[2]
    error = abs(Fraction(observed) - total)
    insist(error <= tolerance, f"D[{i},{j}] exact error {error} exceeds {tolerance}")
    for index in range(k):
        need(index in local_bounds, f"D[{i},{j}] missing rounding bound at k={index}")
        insist(local_bounds[index] >= 0, f"negative error budget at k={index}")
    need(
        sum(local_bounds[index] for index in range(k)) <= tolerance,
        "composed error budget does not establish tolerance",
    )


def coverage(rows, recorded, supported, preserved):
    """Re-traverse the graph, independently of the set reported by the analyzer."""
    todo, seen = [0], set()
    while todo:
        pc = todo.pop()
        if pc in seen:
            continue
        seen.add(pc)
        need(rows[pc].op in supported, f"missing rule for {rows[pc].op} at {pc:#x}")
        edges = rows[pc].edges()
        insist(
            pc in recorded and sorted(edges) == sorted(recorded[pc]),
            f"CFG successors inconsistent at {pc:#x}",
        )
        todo.extend(edges)
    need(preserved, "loop preservation obligation remains open")
    insist(seen == set(recorded), "extra unreachable instruction records")
