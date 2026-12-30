"""Check and independently replay fixed-ABI gfx938 profiles, without using a device."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from . import Unsupported
from .capture import capture
from .pipeline import ROOT, Invalid, check_lean, compare, encode, save


PROFILES = {
    "pingpong": (
        "PingPong",
        "PingPong",
        128,
        [
            "0 <= n <= 2^26, X and Y contain 64*n aligned words",
            "both waves make progress, matching workgroup barriers order participating waves",
            "zero counter waits retire relevant requests, completed LDS writes visible at release",
            "latest completed same-address writer supplies each read; no races from outside",
        ],
    ),
    "tile": (
        "Tile",
        "Tile32",
        256,
        [
            "A row-major and B column-major 32x16 and 16x32 BF16, 8-byte aligned",
            "D column-major 32x32 F32, 4-byte aligned",
            "full-wave BF16 MMAC interpreted as an ideal integer dot, not an FP theorem",
            "two independent states before MMAC, three after, zero vector wait completes loads",
        ],
    ),
}


def proof(profile, words):
    module, namespace, _, _ = PROFILES[profile]
    return f"""import Hcu.Check.{module}
open Hcu.{namespace}
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def image : List Nat := {words}
theorem result : Correct image := checked (by decide +kernel)
#print axioms result
"""


def verify(directory, profile, image, *, replay=False):
    """Replay takes the caller's independent profile and object, never a stored script."""
    _, _, block, assumptions = PROFILES[profile]
    program = capture(image, profile, profile)
    spec = {
        "profile": f"gfx938-{profile}-v1",
        "entry": profile,
        "grid": [1, 1, 1],
        "block": [block, 1, 1],
        "assumptions": [
            "v0=threadIdx.x, full EXEC, s[4:5]=kernarg",
            "disjoint buffers, stable sources, no address overflow",
            "no interference; synchronized successful completion",
            *assumptions,
        ],
    }
    source = proof(profile, program["words"])
    if not replay and directory.exists():
        raise Invalid("run exists; use replay or choose an unused directory")
    # Do not ask a failing proof tactic to pretty-print a large reduced term.
    # The fast path may only reject. Every accepted input is checked a second
    # time by the kernel using the actual theorem above.
    decision = (
        "if decide (Paths image) then 1 else 0"
        if profile == "pingpong"
        else "if decide (lift image = some standard) then 1 else if badStores image then 2 else 0"
    )
    diagnostic = source.split("theorem result")[0] + f"#eval {decision}\n"
    fast = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=diagnostic,
        cwd=ROOT,
        capture_output=True,
        encoding="utf8",
        timeout=30,
    )
    verdict = fast.stdout.strip()
    if fast.returncode or verdict not in ("0", "1", "2"):
        raise Invalid("profile check failed: " + (fast.stdout + fast.stderr)[:512])
    if verdict == "0":
        raise Unsupported("code outside the proved instruction or schedule profile")
    status = "proved_in_model"
    if verdict == "2":
        if profile != "tile":
            raise Invalid("unexpected negative claim")
        status = "refuted_in_model"
        source = source.replace(
            "result : Correct image := checked", "result : ¬ Correct image := refute"
        )
    files = {
        "image.co": image,
        "spec.json": encode(spec),
        "manifest.json": encode(program),
        "Root.lean": source.encode(),
    }
    if replay:
        compare(directory, files)
    axioms = check_lean(source)
    report = {
        "profile": spec["profile"],
        "status": status,
        "object": program["sha256"],
        "code_bytes": program["size"],
        "axioms": axioms,
        "proof_sha256": sha256(files["Root.lean"]).hexdigest(),
        "scope": assumptions,
    }
    if status == "refuted_in_model":
        report["reason"] = "decoded store components or byte displacements violate the tile profile"
    files["report.json"] = encode(report)
    if replay:
        compare(directory, files)
    else:
        directory.mkdir(parents=True)
        save(directory, files)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["check", "replay"])
    parser.add_argument("profile", choices=PROFILES)
    parser.add_argument("image", type=Path)
    parser.add_argument("run", type=Path)
    args = parser.parse_args()
    try:
        report = verify(
            args.run, args.profile, args.image.read_bytes(), replay=args.action == "replay"
        )
        print(json.dumps(report, indent=2))
        return int(report["status"] == "refuted_in_model")
    except Unsupported as exc:
        print(f"unknown: {exc}")
        return 2
    except (Invalid, OSError, ValueError, subprocess.TimeoutExpired) as exc:
        print(f"invalid evidence or tool error: {exc}")
        return 3


if __name__ == "__main__":
    raise SystemExit(main())
