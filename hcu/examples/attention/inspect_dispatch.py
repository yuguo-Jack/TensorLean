"""Match HIPOPS demangled names to candidate symbols in the installed extension.

Run in the private trace directory. This only observes the installed file,
not runtime code relocation or the contents of device memory.
"""

from collections import Counter
from hashlib import sha256
from importlib.metadata import distribution
import json
import mmap
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import sys

DUMP = "/opt/dtk/aillvm/bin/llvm-objdump"
FILT = "/opt/dtk/llvm/bin/llvm-cxxfilt"
MAGIC = b"__CLANG_OFFLOAD_BUNDLE__"


def sections(data):
    table = struct.unpack_from("<Q", data, 40)[0]
    width, n, names = struct.unpack_from("<HHH", data, 58)
    if data[:6] != b"\x7fELF\x02\x01" or width != 64 or not names < n:
        raise ValueError("expected ELF64 LE section headers")
    headers = [
        struct.unpack_from("<IIQQQQIIQQ", data, table + i * width) for i in range(n)
    ]
    strings = headers[names][4]
    for row in headers:
        pos = strings + row[0]
        stop = data.find(b"\0", pos)
        if stop < 0:
            raise ValueError("unterminated section name")
        name = data[pos:stop]
        yield name, row, headers


def images(data):
    (section,) = [r for name, r, _ in sections(data) if name == b".hip_fatbin"]
    pos = section[4]
    end = pos + section[5]
    while pos < end:
        start = data.find(MAGIC, pos, end)
        if start < 0:
            break
        off = start + len(MAGIC)
        count = struct.unpack_from("<Q", data, off)[0]
        if not 0 < count < 256:
            raise ValueError("bad offload table")
        off += 8
        stop = start + 1
        for _ in range(count):
            rel, size, n = struct.unpack_from("<QQQ", data, off)
            off += 24
            tag = data[off : off + n]
            off += n
            stop = max(stop, start + rel + size)
            if stop > end or off > end:
                raise ValueError("out of bounds bundle")
            if tag.split(b":")[0].endswith(b"gfx938"):
                yield start + rel, data[start + rel : start + rel + size]
        pos = stop


def symbols(blob):
    for name, row, headers in sections(blob):
        if name != b".dynsym":
            continue
        strings = headers[row[6]][4]
        for off in range(row[4], row[4] + row[5], row[9]):
            key, typ, _, idx, addr, size = struct.unpack_from("<IBBHQQ", blob, off)
            if (typ & 15) != 2 or not idx:
                continue
            pos = strings + key
            symbol = blob[pos : blob.index(b"\0", pos)]
            if b"flash_" not in symbol:
                continue
            section = headers[idx]
            start = section[4] + addr - section[3]
            if not 0 <= start < start + size <= len(blob):
                raise ValueError("invalid function")
            yield symbol.decode(), (addr, blob[start : start + size])


def summarize(path, symbol, addr, code):
    asm = subprocess.check_output(
        [DUMP, "-d", "--mcpu=gfx938", "--disassemble-symbols=" + symbol, str(path)],
        text=True,
    )
    if "dot_do_o" in symbol:
        Path("dot-" + sha256(code).hexdigest() + ".asm").write_text(asm)
    elif "--main" in sys.argv:
        Path("main-" + sha256(code).hexdigest() + ".asm").write_text(asm)
    counts = Counter()
    offsets = set()
    jumps = []
    raw = bytearray()
    for line in asm.splitlines():
        m = re.search(r"//\s*([a-fA-F0-9]+):\s+([A-F0-9 ]+)", line)
        if not m:
            continue
        pc = int(m[1], 16)
        # llvm-objdump may print padding up to the next aligned symbol.
        if pc >= addr + len(code):
            continue
        if pc != addr + len(raw):
            raise ValueError(f"noncontiguous instruction at {pc:x}")
        offsets.add(pc)
        words = [int(w, 16) for w in m[2].split()]
        raw.extend(b"".join(struct.pack("<I", w) for w in words))
        op = line.split()[0]
        counts[op] += 1
        if op.startswith(("s_branch", "s_cbranch")):
            jumps.append((pc, pc + 4 + 4 * struct.unpack("<h", raw[-4:-2])[0]))
    if raw != code or any(q not in offsets for _, q in jumps):
        raise ValueError(
            f"function bytes or branch target mismatch {len(raw)} / {len(code)}"
        )
    return dict(
        bytes=len(code),
        sha256=sha256(code).hexdigest(),
        instructions=sum(counts.values()),
        branches=len(jumps),
        backward_edges=sum(q <= pc for pc, q in jumps),
        opcodes=counts,
    )


def main():
    d = distribution("flash_attn")
    (lib,) = [
        Path(d.locate_file(x))
        for x in d.files
        if x.name.startswith("flash_attn_2_cuda.") and x.suffix == ".so"
    ]
    events = json.loads(Path("dispatch.json").read_bytes())["traceEvents"]
    wanted = Counter(
        x["name"]
        for x in events
        if x.get("cat") == "HIPOPS" and x["name"].startswith("void flash_")
    )
    if not wanted:
        raise ValueError("no flash launches")

    # DTK and the HIP profiler spell nested template closers as >> and > >.
    def canonical(text):
        return re.sub(r">\s+(?=>)", ">", text)

    lookup = {canonical(name): name for name in wanted}
    if len(lookup) != len(wanted):
        raise ValueError("ambiguous profiler names")
    records = {}
    with lib.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        digest = sha256(data).hexdigest()
        for offset, blob in images(data):
            if b"flash_" not in blob:
                continue
            entries = dict(symbols(blob))
            if not entries:
                continue
            names = subprocess.check_output(
                [FILT], input="\n".join(entries) + "\n", text=True
            ).splitlines()
            for symbol, name in zip(entries, names, strict=True):
                name = lookup.get(canonical(name))
                if name is None:
                    continue
                module = {
                    "offset": offset,
                    "module": sha256(blob).hexdigest(),
                    "symbol": symbol,
                }
                variants = records.setdefault(
                    name, {"calls": wanted[name], "variants": {}}
                )["variants"]
                digest_code = sha256(entries[symbol][1]).hexdigest()
                if digest_code in variants:
                    variants[digest_code]["modules"].append(module)
                    continue
                with tempfile.NamedTemporaryFile(dir=".", suffix=".co") as tmp:
                    tmp.write(blob)
                    tmp.flush()
                    summary = summarize(tmp.name, symbol, *entries[symbol])
                variants[digest_code] = dict(modules=[module], **summary)
                print(
                    "matched", name.split("<")[0], summary["instructions"], flush=True
                )
    if set(records) != set(wanted):
        raise ValueError(f"matched {len(records)}/{len(wanted)} distinct kernels")
    Path("objects.json").write_text(
        json.dumps(dict(extension=digest, kernels=records), indent=2) + "\n"
    )


if __name__ == "__main__":
    main()
