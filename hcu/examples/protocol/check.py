"""Check the compiled probe instruction windows and the full comparison log."""

import argparse
import hashlib
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "attention"))
from inspect_dispatch import images, sections  # noqa: E402


def need(fact, what):
    if not fact:
        raise ValueError(what)


def windows(text, image):
    (hdr,) = [h for name, h, _ in sections(image) if name == b".text"]
    base = hdr[3] - hdr[4]
    groups = {}
    code = None
    for line in text.splitlines():
        header = re.match(r"^[0-9a-f]+ <_Z\d+(publish|waits|stream)I([Lb01E]+)v", line)
        if header:
            key = header.group(1) + "".join(re.findall("Lb([01])", header.group(2)))
            need(key not in groups, key)
            cursor = int(line.split()[0], 16)
            code = groups[key] = []
        elif code is not None and "//" in line:
            op, data = line.split("//", 1)
            addr, raw = data.split(":")
            binary = b"".join(
                int(w, 16).to_bytes(4, "little") for w in raw.split("<")[0].split()
            )
            need(
                cursor == int(addr, 16) and len(binary) in (4, 8, 12),
                "nonconsecutive disassembly",
            )
            pc = cursor - base
            cursor += len(binary)
            need(image[pc : pc + len(binary)] == binary, "code bytes")
            code.append(op.strip())
            if op.strip() == "s_endpgm":
                code = None
    return groups


def inspect(text, image, original=False):
    groups = windows(text, image)
    publish = {"publish00", "publish01", "publish10"}
    if original:
        need(set(groups) == publish | {"waits0", "waits1"}, "original probe set")
        groups["waits00"] = groups.pop("waits0")
        groups["waits10"] = groups.pop("waits1")
    else:
        need(set(groups) == publish | {"waits00", "waits10", "waits11"}, "probe set")
    for name, ops in groups.items():
        if name.startswith("publish"):
            b = ops.index("s_barrier")
            need(
                ops.count("s_barrier") == 2
                and ops[b + 1].startswith("ds_read_b128 ")
                and ops[b + 2 : b + 4] == ["s_waitcnt lgkmcnt(0)", "s_barrier"],
                "cross-wave read",
            )
            if name == "publish10":
                setup = [
                    "s_add_u32 s8, s0, s8",
                    "s_addc_u32 s0, s1, s9",
                    "s_or_b32 s9, s0, 0x41000000",
                ]
                need(
                    any(ops[k : k + 3] == setup for k in range(b - 7))
                    and ops[b - 3] == "buffer_load_dwordx4 v2, s[8:11], 0 offen lds",
                    "LDS descriptor",
                )
                need(
                    ops[b - 5].startswith("s_mov_b32 m0, ")
                    and ops[b - 4] == "s_nop 0"
                    and ops[b - 2 : b] == ["s_waitcnt vmcnt(0)", "s_mov_b32 m0, -1"],
                    "direct",
                )
            else:
                drain = ["s_waitcnt lgkmcnt(0)"] if name == "publish01" else []
                i = b - 2 - len(drain)
                need(
                    ops[i].startswith("ds_write_b128 ")
                    and ops[i + 1 : b] == drain + ["s_waitcnt vmcnt(0)"],
                    "DS drain",
                )
            continue
        i = next(i for i, x in enumerate(ops) if x.startswith("buffer_load_dwordx4 "))
        # Bind the device code to the descriptor flags chosen by each variant.
        high = (
            ["s_or_b32 s5, s1, 4.0", "s_mov_b32 s4, s0"]
            if name == "waits11"
            else ["s_mov_b32 s4, s0", "s_mov_b32 s5, s1"]
        )
        need(
            ops[:i]
            == [
                "s_load_dwordx4 s[0:3], s[4:5], 0x0",
                "v_lshlrev_b32_e32 v0, 12, v0",
                "s_mov_b32 s7, 0x20000",
                "v_lshl_or_b32 v0, s6, 20, v0",
                "s_brev_b32 s6, 1",
                "s_waitcnt lgkmcnt(0)",
                *high,
                "s_brev_b32 s10, 64",
                "s_mov_b32 s8, s2",
                "s_mov_b32 s9, s3",
                "s_mov_b32 s11, s7",
                "s_waitcnt vmcnt(0)",
            ],
            "buffer descriptor setup",
        )
        for kind in ("load", "store"):
            for j in range(16):
                r = 16 + 4 * j
                suffix = f" offset:{j * 256}" if j else ""
                resource = "s[4:7]" if kind == "load" else "s[8:11]"
                need(
                    ops[i]
                    == f"buffer_{kind}_dwordx4 v[{r}:{r + 3}], v0, {resource}, 0 offen{suffix}",
                    "vector stream",
                )
                i += 1
            if kind == "load":
                for g, n in enumerate(
                    (12, 8, 4, 0) if name == "waits00" else (0, 0, 0, 0)
                ):
                    need(ops[i] == f"s_waitcnt vmcnt({n})", "wait depth")
                    i += 1
                    for v in range(16 + 16 * g, 32 + 16 * g):
                        need(
                            ops[i] == f"v_xor_b32_e32 v{v}, -1, v{v}",
                            "immediate consumer",
                        )
                        i += 1
        need(ops[i] == "s_waitcnt vmcnt(0)", "store drain")


def log(lines, original=False):
    modes = 5 if original else 6
    expected = [
        f"pass={p} mode={m} checked={1048576 if m < 3 else 524288} bad=0"
        for p in range(4)
        for m in range(modes)
    ]
    need(lines == expected, "unexpected comparison results")
    return 4 * (3 * 1048576 + (modes - 3) * 524288)


def archived():
    """Validate the six observed modes offline. No executable is loaded."""
    root = Path(__file__).resolve().parents[2] / "tests/protocol"
    image = bytes.fromhex((root / "gfx938.hex").read_text(encoding="ascii"))
    asm = (root / "hip.asm").read_text(encoding="ascii")
    digest = hashlib.sha256(image).hexdigest()
    need(
        digest == "d1dc2b454bbe642581db600d48f6671520bf5037e292f72d9270c4515638cd0f",
        "archived device image",
    )
    need(
        hashlib.sha256(asm.encode()).hexdigest()
        == "5f393629be614a47a00b551a0f4a2a40b418ab7595ef4ea3d6a4a22ac30855d2",
        "archived disassembly",
    )
    inspect(asm, image)
    words = log((root / "run.txt").read_text(encoding="ascii").splitlines())
    return {"device_sha256": digest, "modes": 6, "passes": 4, "observed_words": words}


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("run", type=Path, nargs="?")
    cli.add_argument("--archived", action="store_true")
    cli.add_argument("--static", action="store_true")
    args = cli.parse_args()
    if args.archived:
        if args.run or args.static:
            cli.error("--archived requires no other arguments")
        print(archived())
        sys.exit(0)
    if not args.run:
        cli.error("supply a probe directory or --archived")
    binary = (args.run / "probe").read_bytes()
    ((_, image),) = images(binary)
    need(image == (args.run / "hip.co").read_bytes(), "bundle")
    digest = hashlib.sha256(binary).hexdigest()
    # A five-mode log cannot satisfy a new six-mode test run.
    original = (
        digest == "40bae3fc5fbcb039159152ed8aa9fd440a43a9557dbfcbdd8920957ff528b709"
    )
    inspect((args.run / "hip.asm").read_text(), image, original)
    print("checked windows", digest, "original" if original else "with small_m")
    if not args.static:
        lines = (args.run / "run.txt").read_text().splitlines()
        print("observed words", log(lines, original))
