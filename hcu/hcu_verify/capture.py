"""Small trusted import boundary for DTK device objects. Never executes input."""
from hashlib import sha256
from io import BytesIO
from struct import unpack_from

import msgpack
from elftools.elf.elffile import ELFFile
from elftools.common.exceptions import ELFError

from . import Unsupported


def require(condition, message):
    if not condition:
        raise Unsupported(message)


def one(candidates, label):
    items = list(candidates)
    require(len(items) == 1, f"expected one {label}, found {len(items)}")
    return items[0]


def symbol(elf, name, kind, flags):
    table = one((s for s in elf.iter_sections() if s["sh_type"] == "SHT_DYNSYM"),
                "dynamic symbol table")
    sym = one((s for s in table.iter_symbols() if s.name == name), name)
    require(sym["st_info"]["type"] == kind and sym["st_info"]["bind"] == "STB_GLOBAL",
            f"wrong type or linkage for {name}")
    addr, size = sym["st_value"], sym["st_size"]
    idx = sym["st_shndx"]
    require(isinstance(idx, int) and 0 < idx < elf.num_sections(), "missing section")
    section = elf.get_section(idx)
    delta = addr - section["sh_addr"]
    require(section["sh_type"] == "SHT_PROGBITS" and section["sh_flags"] == flags
            and size > 0 and 0 <= delta <= section["sh_size"] - size,
            f"{name} outside expected section")
    offset = section["sh_offset"] + delta
    seg = one((p for p in elf.iter_segments() if p["p_type"] == "PT_LOAD"
               and p["p_vaddr"] < addr + size and addr < p["p_vaddr"] + p["p_memsz"]),
              f"load segment for {name}")
    relative = addr - seg["p_vaddr"]
    require(seg["p_flags"] == (5 if flags == 6 else 4)
            and seg["p_offset"] + relative == offset
            and 0 <= relative <= min(seg["p_filesz"], seg["p_memsz"]) - size,
            f"{name} not backed by an unambiguous load segment")
    data = section.data()[delta:delta + size]
    require(len(data) == size, f"truncated {name}")
    return addr, offset, data


def unique_map(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate metadata key")
        result[key] = value
    return result


def capture(image: bytes, entry: str, profile="copy") -> dict:
    """Only the measured ABI profile is enabled. Reject variations until modeled."""
    require(image[:9] == b"\x7fELF\x02\x01\x01\x40\x03", "need a v4 HSA ELF64LE, unbundle first")
    try:
        return _capture(image, entry, profile)
    except Unsupported:
        raise
    except (ELFError, KeyError, IndexError, TypeError, ValueError, OverflowError) as exc:
        raise Unsupported(f"malformed device object: {exc}") from exc


def _capture(image, entry, profile):
    elf = ELFFile(BytesIO(image))
    require(elf["e_machine"] == "EM_AMDGPU" and elf["e_type"] == "ET_DYN"
            and elf["e_flags"] == 0xd84, "unrecognized gfx938 ELF flags or type")
    require(not any(s["sh_type"] in ("SHT_RELA", "SHT_REL", "SHT_RELR")
                    for s in elf.iter_sections()), "relocations not supported")
    note = one((n for s in elf.iter_sections() if s["sh_type"] == "SHT_NOTE"
                for n in s.iter_notes() if n["n_name"] == "AMDGPU" and n["n_type"] == 32),
               "AMDGPU metadata note")
    metadata = msgpack.unpackb(note["n_desc"], raw=False, object_pairs_hook=unique_map)
    target = metadata["amdhsa.target"]
    require(target == "amdgcn-amd-amdhsa--gfx938:sramecc+" and
            metadata["amdhsa.version"] == [1, 2], "unsupported target or metadata version")
    kernel = one((k for k in metadata["amdhsa.kernels"] if k[".name"] == entry), "kernel entry")
    require(kernel[".symbol"] == entry + ".kd", "descriptor name mismatch")
    require(profile in ("copy", "tile", "pingpong"), "unsupported ABI profile")
    sizes, group, block = {
        "copy": ((8, 8), 0, 64),
        "tile": ((8, 8, 8), 0, 256),
        "pingpong": ((8, 8, 4), 512, 128),
    }[profile]
    require(kernel[".wavefront_size"] == 64 and kernel[".max_flat_workgroup_size"] >= block
            and kernel[".kernarg_segment_size"] == sum(sizes)
            and kernel[".kernarg_segment_align"] == 8
            and kernel[".group_segment_fixed_size"] == group
            and kernel[".private_segment_fixed_size"] == 0,
            "unsupported wave or argument layout")
    args = kernel[".args"]
    require(len(args) == len(sizes) and kernel.get(".unfolded_args", args) == args,
            "unexpected arguments")
    for i, (arg, size) in enumerate(zip(args, sizes)):
        require(arg[".offset"] == 8*i and arg[".size"] == size, f"ABI argument {i}")
        if size == 4:
            require(arg[".value_kind"] == "by_value", "expected scalar count")
        else:
            require(arg[".address_space"] == "global" and
                    arg[".value_kind"] == "global_buffer", f"ABI buffer {i}")
        if profile == "copy":
            require(arg[".actual_access"] == ("read_only", "write_only")[i], f"access {i}")
    pc, offset, code = symbol(elf, entry, "STT_FUNC", 6)
    kd, kd_offset, desc = symbol(elf, entry + ".kd", "STT_OBJECT", 2)
    require(len(desc) == 64 and kd % 64 == 0 and pc % 256 == 0
            and kd + unpack_from("<q", desc, 16)[0] == pc, "wrong descriptor entry")
    # Exact observed descriptor profile, except the relative entry address.
    # In particular do not silently change initial SGPR/EXEC or scratch setup.
    rsrc = "40" if profile == "copy" else "42"
    require(desc[:16] == group.to_bytes(8, "little") + sum(sizes).to_bytes(8, "little")
            and desc[24:] == bytes(20) + bytes.fromhex(
                f"1e000000{rsrc}00af008c0000000900000000000000"),
            "unknown kernel descriptor profile")
    require(len(code) % 4 == 0 and len(code) <= 4096, "malformed or oversized function")
    return {"format": 1, "target": target, "sha256": sha256(image).hexdigest(),
            "entry": entry, "entry_va": pc, "file_offset": offset, "size": len(code),
            "descriptor_offset": kd_offset, "descriptor_hex": desc.hex(), "arguments": args,
            "wave": 64, "words": list(unpack_from(f"<{len(code)//4}I", code))}
