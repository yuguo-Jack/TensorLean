"""Replay archived aggregate observations, separately from the Lean verdict."""
import json
import struct

from .capture import require
from .contiguous import REV


def _bits(value):
    return struct.unpack(">I", struct.pack(">f", value))[0]


def _bf16(value):
    word = _bits(value)
    return (word + 32767 + ((word >> 16) & 1)) >> 16


def _projection(rows, scaled):
    """Use two independent expert selectors on the same label sequence."""
    require(len(rows) % 256 == 0, "partial tile in observation")
    wrong, first, got, expected = 0, None, None, None
    for i, e in enumerate(rows):
        if e < 0:
            continue
        head = rows[i//256*256]
        if head == e:
            continue
        for j in range(31 if scaled else 1):
            def value(selector):
                return 4096 * ((1+i%17)*(1+j+32*selector) if scaled else selector+1)
            if _bf16(value(e)) == _bf16(value(head)):
                continue
            wrong += len(range(j, 4096, 31)) if scaled else 4096
            if first is None:
                first = [i, j]
                got, expected = value(head), value(e)
                require(not ((_bits(got) | _bits(expected)) & 65535),
                        "first witness not exactly BF16")
    report = dict(first=first, wrong_row=wrong, wrong_head=0, guard=0)
    if scaled:
        report.update(first_value=got, first_expected=expected, padding_nonzero=0)
    else:
        report.update(row128=0 if rows[128] == -1 else 4096*(1+rows[0]),
                      padding_zero=4096*rows.count(-1))
    return report


def validate(direct, dispatch, scales):
    unit = dict(uniform0=[0]*256, uniform1=[1]*256, aligned256=[0]*256+[1]*256,
                padding1=[0,-1]+[0]*254, tail128=[0]*128+[-1]*128,
                switch128=[0]*128+[1]*128, reverse128=[1]*128+[0]*128)
    tagged = dict(uniform3=[3]*256, aligned256=[2]*256+[1]*256,
                  switch128=unit["switch128"], reverse128=unit["reverse128"],
                  last=[0]*255+[3], padding1=[2,-1]+[2]*254)
    for record, table, scaled in [(dispatch, unit, False), (scales, tagged, True)]:
        require(record["rev"] == REV and record["torch"], "dispatch provenance mismatch")
        require(set(record["cases"]) == set(table), "dispatch cases changed")
        for name, labels in table.items():
            require(record["cases"][name] == _projection(labels, scaled),
                    f"dispatch observation changed: {name} scaled={scaled}")
    seen = set()
    for line in direct.splitlines():
        name, *fields = line.split()
        require(name in unit and name not in seen, "direct probe case changed")
        seen.add(name)
        obs = dispatch["cases"][name]
        rows = unit[name]
        first = obs["first"]
        expected = dict(rows=len(rows), wrong_row=obs["wrong_row"], wrong_head=obs["wrong_head"],
                        first=first[0]*4096+first[1] if first else -1, pad_zero=obs["padding_zero"],
                        pad_old=0, pad_other=0, guard=obs["guard"])
        for i in (0, 1, 128):
            ref = 0 if rows[i] == -1 else 4096*(1+rows[i//256*256])
            expected[f"r{i}"] = f"{_bf16(ref):04x}"
        require(fields == [f"{k}={v}" for k, v in expected.items()],
                f"direct and dispatch disagree: {name}")
    require(seen == set(unit), "missing direct probe case")
    return dict(source="archived gfx938 observations, no device execution during replay",
                revision=REV, torch=dispatch["torch"], direct=len(seen), dispatch=len(unit),
                nonuniform_cpp=len(tagged), scale_torch=scales["torch"],
                unit_switch=dispatch["cases"]["switch128"],
                scale_switch=scales["cases"]["switch128"],
                scope="isolated original Python function and C++ dispatch; no package initialization")


def replay(folder):
    return validate((folder/"direct.txt").read_text(encoding="ascii"),
                    json.loads((folder/"dispatch.json").read_bytes()),
                    json.loads((folder/"scales.json").read_bytes()))
