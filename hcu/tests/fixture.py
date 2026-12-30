"""Create an offline test input from a self-built Copy33 ELF; never execute fixtures."""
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
        if seg["p_type"] == "PT_LOAD" and seg["p_offset"] < end and (
            seg["p_offset"] + seg["p_filesz"] > start
        ):
            raise ValueError("comment intersects loadable data")
    return image[:start] + bytes(size) + image[end:]


def fixture():
    return bytes.fromhex(PATH.read_text(encoding="ascii"))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        dest = PATH.parent.parent / "hygon_tmp" / "fixture.co"
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes(fixture())
        print(dest)
    else:
        original = Path(sys.argv[1]).read_bytes()
        if sha256(original).hexdigest() != ORIGINAL or redact(original) != fixture():
            raise SystemExit("object differs from the first capture")
        print("Original SHA256 and every byte outside .comment verified.")
