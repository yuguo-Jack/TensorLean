"""Validate the two wave-to-wave stream windows against the executable."""
from pathlib import Path
if __package__:
    from .check import images, need, windows
else:
    from check import images, need, windows
import argparse
import hashlib
import re


def inspect(text, image):
    groups = windows(text, image)
    need(set(groups) == {"stream0", "stream1"}, "wrong entry points")
    for key, code in groups.items():
        start, *rest = [i for i, op in enumerate(code) if op.startswith("buffer_load")]
        need(rest == list(range(start+2, start+11, 2)), "noncontiguous stream")
        need(code[start-3:start-1] == ["s_waitcnt vmcnt(0)", "s_waitcnt lgkmcnt(0)"],
             "initial drain")
        for i in range(6):
            j = start + 2*i
            n = 4 if i < 2 else 2
            need(code[j-1].startswith("s_mov_b32 m0, s") and
                 code[j].startswith(f"buffer_load_dwordx{n} ") and
                 code[j].endswith("0 offen lds"), "wrong M0 or load")
        need(code[start+11] == "s_mov_b32 m0, -1", "M0 restore")
        for i, off in enumerate([0, 4096, 8192, 10240, 12288, 14336]):
            j = start + 12 + 4*i
            bound = 5-i if key == "stream0" else 0
            size = 128 if i < 2 else 64
            suffix = f" offset:{off}" if off else ""
            need(code[j:j+2] == [f"s_waitcnt vmcnt({bound})", "s_barrier"]
                 and re.fullmatch(rf"ds_read_b{size} v\[\d+:\d+\], v\d+{suffix}", code[j+2])
                 and code[j+3] == "s_waitcnt lgkmcnt(0)", "consumer")
        need(code[start+36] == "s_barrier", "reuse")


def log(lines):
    expected = [
        f"pass={p} drain={d} words=2097152 bad= 0 0 0 0 0 0"
        for p in range(4) for d in range(2)
    ]
    need(lines == expected, "stream mismatch or incomplete test")
    return len(lines)*2097152


def archive(root):
    image = bytes.fromhex((root / "gfx938.hex").read_text())
    text = (root / "hip.asm").read_bytes()
    need(hashlib.sha256(image).hexdigest() ==
         "b15b130a54c93cf90ea42a8bc9d07b97c363c8b16108638c07e811585adc9d45", "image")
    need(hashlib.sha256(text).hexdigest() ==
         "8550cb45ffb654f62393cc8b3b859d436cf6803e506c91ea228dc0e1d961cf7b", "asm")
    inspect(text.decode(), image)
    return log((root / "run.txt").read_text().splitlines())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("run", type=Path, nargs="?")
    cli.add_argument("--static", action="store_true")
    args = cli.parse_args()
    if args.run is None:
        print("observed words", archive(Path(__file__).resolve().parents[2] / "tests/dense-stream"))
    else:
        ((_, image),) = images((args.run / "probe").read_bytes())
        need(image == (args.run / "hip.co").read_bytes(), "bundle")
        inspect((args.run / "hip.asm").read_text(), image)
        print("checked image", hashlib.sha256(image).hexdigest())
        if not args.static:
            print("observed words", log((args.run / "run.txt").read_text().splitlines()))
