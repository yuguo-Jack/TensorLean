"""Bind the gfx938 index probe to its image and check all 36 observations."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import struct

if __package__:
    from .check import images, need, sections
else:
    from check import images, need, sections

TEXT = "642c96c46f0ee05118eb56a01aea55c7e09ec45b0ba121ab621b6319317a607e"
LIMITS = (0, 1, 255, 256, 257, 510, 511, 512, 5632)


def inspect(image):
    (section,) = [h for name, h, _ in sections(image) if name == b".text"]
    code = image[section[4]:section[4]+section[5]]
    return inspect_text(code)


def inspect_text(code):
    need(len(code) == 280, "unexpected fetch body")
    words = struct.unpack("<70I", code)
    need(words[17:20] == (0xB00000E0, 0xD2010001, 0x04040102),
         "missing thread bit 8 or changed index computation")
    op = [i for i, word in enumerate(words) if word == 0xE05C3000]
    need(op == [29, 42, 52, 61] and
         [words[i+1] for i in op] == [0x80010105, 0x80010007, 0x80010005, 0x80010005] and
         all(words[i+2] == 0xBF8C0F70 for i in op), "changed idxen offen loads or waits")
    need(sha256(code).hexdigest() == TEXT, "unreviewed probe text")
    return TEXT


def log(lines):
    # Each of the 256 rows is tested at even index 2*r, with 32
    # distinct nonzero tags. Disabled rows must return all zeros.
    need(len(lines) == 38, "incomplete index probe")
    header = re.fullmatch(r"arch=gfx938 threads=512 wave=64 bound=(\d+)", lines[0])
    need(header and int(header[1]) >= 512, "invalid launch geometry")
    cursor = 1
    for g in (0, 1, 63, 64):
        for limit in LIMITS:
            zero = 32 * (256 - min(256, (limit+1)//2))
            expected = (f"g={g} limit={limit} words=8192 zero={zero} "
                        f"mismatch=0 unbounded={zero}")
            need(lines[cursor] == expected, f"index probe disagreement at g={g} limit={limit}")
            cursor += 1
    need(lines[cursor] == "guards=ok inputs=ok mismatch=0", "guards or tags not verified")
    return 36*8192


def archive(folder):
    """Recheck the recorded summary and device text, without running a GPU."""
    text = bytes.fromhex((folder / "bindex.text.hex").read_text(encoding="ascii"))
    rows = (folder / "bindex.run.txt").read_text(encoding="ascii").splitlines()
    size = log(rows)
    return dict(text=inspect_text(text), observed_words=size, cases=len(rows)-2,
                observed_zero=sum(int(line.split("unbounded=")[1]) for line in rows[1:-1]),
                evidence="gfx938 returned words and guards, no physical request visibility")


def verify(root, static=False):
    ((_, image),) = images((root / "probe").read_bytes())
    need(image == (root / "hip.co").read_bytes(), "unexpected embedded image")
    report = dict(text=inspect(image), image=sha256(image).hexdigest())
    if not static:
        report["observed_words"] = log((root / "run.txt").read_text().splitlines())
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("run", type=Path)
    cli.add_argument("--static", action="store_true")
    args = cli.parse_args()
    print(verify(args.run, args.static))
