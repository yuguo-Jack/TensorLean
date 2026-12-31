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


def metadata(fixture):
    d = distribution("flash_attn")
    (lib,) = [
        Path(d.locate_file(x))
        for x in d.files
        if x.name.startswith("flash_attn_2_cuda.") and x.suffix == ".so"
    ]
    keys = fixture["calls"][0]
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
                # DTK AMDHSAKernelDescriptor.h: 6 user SGPRs, XYZ enabled,
                # private segment + kernarg pointers, no preload.
                if desc.get(key) != (names[key][0], 0x38C, 0x9, 0):
                    raise ValueError("wrong kernel descriptor or entry address")
                size = 640 if digest == keys[0] else 816
                if (
                    entry[".args"]
                    != [{".offset": 0, ".size": size, ".value_kind": "by_value"}]
                    or entry[".kernarg_segment_size"] != size
                    or entry[".wavefront_size"] != 64
                ):
                    raise ValueError("unexpected kernarg structure")
                if wanted.setdefault(digest, key) != key:
                    raise ValueError("ambiguous symbol")
    if set(wanted) != set(keys):
        raise ValueError("missing symbols")

    return [wanted[k].encode() for k in keys]


def observe(symbols, lib):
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
        result = probe.run("dense", [128], [128], 2, 2, 64, False)
        probe.torch.cuda.synchronize()
    finally:
        if callback.end_probe(out):
            raise RuntimeError("cannot finish launch observer")
    if any(r["violations"] for r in result["checks"].values()):
        raise ValueError("numeric mismatch")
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
    cli.add_argument("--metadata-only", action="store_true")
    cli.add_argument("--library", type=Path)
    cli.add_argument("--out", type=Path)
    args = cli.parse_args()
    fixture = json.loads(
        (Path(__file__).resolve().parents[2] / "tests/attention.json").read_bytes()
    )
    names = metadata(fixture)
    if args.metadata_only:
        print(
            "dense module metadata matches: forward 640, dot/dK-dV/dQ 816 bytes, wave64"
        )
    else:
        if not os.environ.get("HIP_VISIBLE_DEVICES", "").isdigit():
            cli.error("require a single pre-checked idle device")
        if not args.library or not args.out:
            cli.error("--library and --out are required")
        rows, info = observe(names, args.library)
        print("dense launch observations", rows)
        records = validate(rows, fixture["calls"][0])
        for idx, j in enumerate((0, 2, 3)):
            records[fixture["calls"][0][j]]["inputs"] = info[idx * 9 : idx * 9 + 9]
        with args.out.open("x") as stream:
            json.dump(records, stream, indent=2)
            stream.write("\n")
