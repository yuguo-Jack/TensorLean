"""Create an offline test input from a self-built ELF; never execute fixtures."""

from hashlib import sha256
from io import BytesIO
from pathlib import Path
import sys

from elftools.elf.elffile import ELFFile

PATH = Path(__file__).parent / "copy33.hex"
ORIGINAL = "72ae62e7e70e44cf279a55fb463e8389d68b1212b817e27d1c187e1a52537e0e"


def redact(image):
    elf = ELFFile(BytesIO(image))
    section = elf.get_section_by_name(".comment")
    start, size = section["sh_offset"], section["sh_size"]
    end = start + size
    if section["sh_flags"] & 2 or end > len(image):
        raise ValueError("expected a non-allocated comment")
    for seg in elf.iter_segments():
        if (
            seg["p_type"] == "PT_LOAD"
            and seg["p_offset"] < end
            and (seg["p_offset"] + seg["p_filesz"] > start)
        ):
            raise ValueError("comment intersects loadable data")
    return image[:start] + bytes(size) + image[end:]


def fixture():
    return bytes.fromhex(PATH.read_text(encoding="ascii"))


ORIGINALS = {
    "copy33": ORIGINAL,
    "tile": "8b5a2fde21a383d45c172d42d8ef1e7a77b4ecc0a08f0641bb3c2587a8f21f0c",
    "pingpong": "7eb659e5524dcef102031d67221dae572998183bd133fb2fe665e513dd396d37",
}


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for name in ORIGINALS:
            dest = (
                PATH.parent.parent
                / "hygon_tmp"
                / ("fixture.co" if name == "copy33" else "fixture-" + name + ".co")
            )
            dest.parent.mkdir(exist_ok=True)
            data = bytes.fromhex(PATH.with_name(name + ".hex").read_text(encoding="ascii"))
            if dest.exists() and dest.read_bytes() != data:
                raise SystemExit(f"refusing to overwrite {dest}")
            dest.write_bytes(data)
            print(dest)
    else:
        for filename in sys.argv[1:]:
            original = Path(filename).read_bytes()
            digest = sha256(original).hexdigest()
            name = next((k for k, v in ORIGINALS.items() if v == digest), None)
            if not name or redact(original) != bytes.fromhex(
                PATH.with_name(name + ".hex").read_text()
            ):
                raise SystemExit(f"{filename} differs from the first capture")
            print(f"{name} original SHA256 and every byte outside .comment verified.")
