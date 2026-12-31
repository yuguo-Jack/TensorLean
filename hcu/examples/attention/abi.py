"""Observe the dense launch ABI with a HIP callback in the test process.

The --metadata-only path does not load the HIP runtime. Use it before
device testing. This file must be run in an installation matching the
pinned FlashAttention extension and the DTK headers used for abi.cpp.
"""

import argparse
import ctypes
import json
import mmap
import os
import struct

import msgpack
from pathlib import Path
from importlib.metadata import distribution
from hashlib import sha256
from inspect_dispatch import sections, images, symbols


def note(blob):
    for name, s, _ in sections(blob):
        if s[1] != 7:
            continue
        o = s[4]
        end = o + s[5]
        while o + 12 <= end:
            n, k, t = struct.unpack_from("<III", blob, o)
            o += 12
            label = blob[o : o + n].rstrip(b"\x00")
            o += (n + 3) & ~3
            if o + k > end:
                raise ValueError("note beyond section")
            if t == 32 and label == b"AMDGPU":
                yield from msgpack.unpackb(blob[o : o + k], raw=False)["amdhsa.kernels"]
            o += (k + 3) & ~3


def descriptors(blob):
    out = {}
    for name, row, headers in sections(blob):
        if name != b".dynsym":
            continue
        strings = headers[row[6]][4]
        for off in range(row[4], row[4] + row[5], row[9]):
            key, _, _, index, addr, size = struct.unpack_from("<IBBHQQ", blob, off)
            if not index or size != 64:
                continue
            sym = blob[strings + key : blob.index(b"\0", strings + key)]
            if not sym.endswith(b".kd"):
                continue
            section = headers[index]
            pos = section[4] + addr - section[3]
            if (
                not section[4]
                <= pos
                < pos + size
                <= section[4] + section[5]
                <= len(blob)
            ):
                raise ValueError("descriptor outside ELF section")
            code = addr + struct.unpack_from("<q", blob, pos + 16)[0]
            rsrc2, properties, preload = struct.unpack_from("<IHH", blob, pos + 52)
            out[sym[:-3].decode()] = (code, rsrc2, properties, preload)
    return out


# Several symbols in the pinned extension have identical instruction
# bytes. Bind the exact launch names of the profiled causal case as well.
CAUSAL_NAMES = (
    "b6c1f432c9aa30d2069dbe439eca4a982fb65e2b7bd49d91c0e555f7df58b3d9",
    "a90448ff2d513cead3c945c212fa7aa7a3109455f8384d8c623a39f77f0423f8",
    "8027d821acc17bd801617c8630aea99fa59f56c9391e6f7651d96c905307f747",
    "97fb59639ba830f147dfa1140c427b8132064e8307f804201d610529905e726c",
)


def metadata(fixture, wide=False):
    d = distribution("flash_attn")
    (lib,) = [
        Path(d.locate_file(x))
        for x in d.files
        if x.name.startswith("flash_attn_2_cuda.") and x.suffix == ".so"
    ]
    keys = fixture["calls"][int(wide)]
    wanted = {}
    with lib.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if sha256(data).hexdigest() != fixture["extension"]:
            raise ValueError("extension differs from the archived code")
        for off, blob in images(data):
            names = dict(symbols(blob))
            desc = descriptors(blob)
            for entry in note(blob):
                key = entry[".name"]
                if key not in names:
                    continue
                digest = sha256(names[key][1]).hexdigest()
                if digest not in keys:
                    continue
                if wide and sha256(key.encode()).hexdigest() != CAUSAL_NAMES[keys.index(digest)]:
                    continue
                # DTK AMDHSAKernelDescriptor.h: 6 user SGPRs, XYZ enabled,
                # private segment + kernarg pointers, no preload.
                if desc.get(key) != (names[key][0], 0x38C, 0x9, 0):
                    raise ValueError("wrong kernel descriptor or entry address")
                size = 640 if digest == keys[0] else 816
                args = [{".offset": 0, ".size": size, ".value_kind": "by_value"}]
                if wide and digest == keys[0]:
                    for name, base, width in [("block_count", 640, 4), ("group_size", 652, 2),
                                              ("remainder", 658, 2), ("global_offset", 680, 8)]:
                        for j, axis in enumerate("xyz"):
                            args.append({".offset": base+j*width, ".size": width,
                                         ".value_kind": f"hidden_{name}_{axis}"})
                    args += [{".offset": 704, ".size": 2, ".value_kind": "hidden_grid_dims"},
                             {".offset": 760, ".size": 4, ".value_kind": "hidden_dynamic_lds_size"}]
                    size = 896
                if (
                    entry[".args"] != args
                    or entry[".kernarg_segment_size"] != size
                    or entry[".wavefront_size"] != 64
                ):
                    raise ValueError("unexpected kernarg structure")
                if wanted.setdefault(digest, key) != key:
                    raise ValueError("ambiguous symbol")
    if set(wanted) != set(keys):
        raise ValueError("missing symbols")

    return [wanted[k].encode() for k in keys]


def observe(symbols, lib, wide=False):
    import probe

    callback = ctypes.CDLL(str(lib.resolve(strict=True)))
    names = (ctypes.c_char_p * 4)(*symbols)
    out = (ctypes.c_uint * 48)()
    callback.begin_probe.argtypes = [ctypes.POINTER(ctypes.c_char_p)]
    callback.end_probe.argtypes = [ctypes.POINTER(ctypes.c_uint)]
    callback.output_layout.restype = ctypes.c_uint
    if callback.begin_probe(names):
        raise RuntimeError("cannot start launch observer")
    try:
        result = (probe.run("causal", [129], [129], 2, 2, 128, True) if wide else
                  probe.run("dense", [128], [128], 2, 2, 64, False))
        probe.torch.cuda.synchronize()
    finally:
        if callback.end_probe(out):
            raise RuntimeError("cannot finish launch observer")
    if any(r["violations"] for r in result["checks"].values()):
        raise ValueError("numeric mismatch")
    callback.sequence.restype = ctypes.c_uint
    seq = callback.sequence()
    if seq != 31:
        raise ValueError(f"unexpected order/stream/QKV/LSE flags {seq:02x}")
    print("matched launch order, stream handle, QKV and LSE identity")
    if wide:
        callback.causal_dot_layout.restype = ctypes.c_uint
        flags = callback.causal_dot_layout()
        rows = [list(out[12*i:12*i+12]) for i in range(4)]
        if flags != 0xfff or any(row[0] != 1 for row in rows) or rows[1][1:9] != [
                2, 1, 2, 256, 1, 1, 129, 129]:
            raise ValueError(f"unexpected D128 dot flags {flags:03x} or launch {rows}")
        callback.causal_forward_layout.restype = ctypes.c_uint
        forward = callback.causal_forward_layout()
        if forward != 0xff or rows[0][4:] != [256, 1, 1, 129, 129, 1, 1, 1]:
            raise ValueError(f"unexpected D128 forward flags {forward:02x} or launch {rows[0]}")
        callback.causal_output_layout.restype = ctypes.c_uint
        outputs = callback.causal_output_layout()
        if outputs != 0xffff or rows[2][1:] != [2, 2, 1, 256, 1, 1, 129, 129, 1, 1, 1] or (
                rows[3][1:] != [1, 2, 1, 256, 1, 1, 129, 129, 1, 1, 1]):
            raise ValueError(f"unexpected D128 output flags {outputs:04x} or launches {rows[2:]}")
        callback.causal_stat_inputs.restype = ctypes.c_uint
        stat_inputs = callback.causal_stat_inputs()
        if stat_inputs != 0x3fff:
            raise ValueError(f"unexpected D128 dK/dV and dQ statistics layout {stat_inputs:04x}")
        callback.causal_normalization.restype = ctypes.c_uint
        norm = callback.causal_normalization()
        if norm != 3:
            raise ValueError(f"unexpected D128 normalization flags {norm:02b}")
        print("normalization flags", norm, "null at 0x230, scale at 0xd8")
        callback.causal_lse_layout.restype = ctypes.c_uint
        lse = callback.causal_lse_layout()
        if lse != 0xfff:
            raise ValueError(f"unexpected D128 LSE flags {lse:03x}")
        print("causal LSE flags", lse, "1032 bytes, O and gradients, Q/K/V/dO and dot intervals checked")
        callback.causal_zero_window.restype = ctypes.c_uint
        window = callback.causal_zero_window()
        if window != 0b1101:
            raise ValueError(f"unexpected zero window flags {window:04b}")
        print("zero window flags", window, "checked at 0x1d8 in O, dK/dV and dQ")
        print("causal forward flags", forward, "grid from HIP, hidden packet unobserved")
        print("causal output flags", outputs, "O, dK, dV, dQ intervals checked")
        callback.causal_gain.restype = ctypes.c_uint
        callback.causal_gain.argtypes = [ctypes.c_uint]
        gains = [callback.causal_gain(i) for i in range(4)]
        if gains != [0x3e0293ee, 0x3e0293ee, 0x3db504f3, 0x3db504f3]:
            raise ValueError("unexpected D128 backward gain or scale")
        print("observed words", [hex(x) for x in gains])
        return rows, [flags, lse, forward, outputs, window, seq, norm, stat_inputs, gains]
    info = (ctypes.c_uint * 27)()
    callback.input_layout.argtypes = [ctypes.POINTER(ctypes.c_uint)]
    callback.input_layout.restype = None
    callback.input_layout(info)
    print("dense input observations", list(info))
    if list(info) != [1, 0, 256, 0, 1, 15, 15, 15, 0,
                      1, 0, 128, 0, 15, 31, 31, 31, 31,
                      1, 0, 128, 0, 15, 15, 15, 15, 15]:
        raise ValueError("mismatched input strides, statistic pointers or layout")
    callback.dot_layout.restype = ctypes.c_uint
    dot = callback.dot_layout()
    if dot != 0xfff:
        raise ValueError(f"unexpected dot launch flags {dot:03x}")
    print("dot unit scale, O/dO/Delta identity, dense guards and strides verified")
    observed = callback.output_layout()
    if observed != 0xFFFF:
        raise ValueError(f"unexpected dense output layout flags {observed:04x}")
    print("all four output fields: row=128, head=64, aligned, separate, no wrap")
    return [list(out[12 * i : 12 * i + 12]) for i in range(4)], list(info)


def validate(rows, keys):
    records = {}
    if len(rows) != 4:
        raise ValueError("expected four dense kernels")
    for i, (key, row) in enumerate(zip(keys, rows, strict=True)):
        if len(row) != 12 or row[0] != 1 or min(row[1:7]) < 1:
            raise ValueError(f"expected exactly one dispatch for {key[:8]}: {row}")
        if row[7:] != [128, 128, 1, 1, 1]:
            raise ValueError(f"unexpected dense fields for {key[:8]}: {row[7:]}")
        expected = [[2, 2, 1], [1, 1, 2], [2, 2, 1], [1, 2, 1]][i]
        if row[1:4] != expected or row[4:7] != [256, 1, 1]:
            raise ValueError(
                f"unexpected main kernel grid or incomplete waves: {row[1:7]}"
            )
        records[key] = dict(
            grid=row[1:4], block=row[4:7], lengths=row[7:9], null=row[9:]
        )
    return records


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--wide-dot", action="store_true", help="observe the 129-row causal case")
    cli.add_argument("--metadata-only", action="store_true")
    cli.add_argument("--library", type=Path)
    cli.add_argument("--out", type=Path)
    args = cli.parse_args()
    fixture = json.loads(
        (Path(__file__).resolve().parents[2] / "tests/attention.json").read_bytes()
    )
    names = metadata(fixture, args.wide_dot)
    if args.metadata_only:
        print(
            f"module metadata matches: forward {896 if args.wide_dot else 640}, dot/dK-dV/dQ 816 bytes, wave64"
        )
    else:
        if not os.environ.get("HIP_VISIBLE_DEVICES", "").isdigit():
            cli.error("require a single pre-checked idle device")
        if not args.library or not args.out:
            cli.error("--library and --out are required")
        rows, info = observe(names, args.library, args.wide_dot)
        print("launch observations", rows)
        if args.wide_dot:
            records = dict(key=fixture["calls"][1][1], flags=info[0],
                           lse=info[1], normalization=info[6], stat_inputs=info[7],
                           gain_words=info[8], forward=info[2], outputs=info[3], window=info[4], sequence=info[5],
                           grid=rows[1][1:4],
                           block=rows[1][4:7], lengths=rows[1][7:9])
        else:
            records = validate(rows, fixture["calls"][0])
            for idx, j in enumerate((0, 2, 3)):
                records[fixture["calls"][0][j]]["inputs"] = info[idx * 9 : idx * 9 + 9]
        with args.out.open("x") as stream:
            json.dump(records, stream, indent=2)
            stream.write("\n")
