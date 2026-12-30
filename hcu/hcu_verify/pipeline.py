"""Capture, check and replay. Input files are data, never executable proof scripts."""
from __future__ import annotations

import json
import re
import subprocess
from hashlib import sha256
from pathlib import Path

from . import Unsupported
from .analyze import analyze, difference
from .capture import capture
from .emit import emit

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PROFILE = "gfx938-wave64-copy-v1"


class Invalid(Exception):
    """Evidence does not describe this object or proof checking failed."""


def encode(data):
    return (json.dumps(data, sort_keys=True, indent=2) + "\n").encode()


def inputs(image, entry, length):
    if type(length) is not int or not 0 <= length <= 64:
        raise Unsupported("requested length must be in [0, 64]")
    if not isinstance(entry, str) or not entry:
        raise Unsupported("explicit entry required")
    program = capture(image, entry)
    spec = {"profile": PROFILE, "entry": entry, "length": length,
            "grid": [1, 1, 1], "block": [64, 1, 1], "capacity": 64,
            "assumptions": ["v0 = lane", "s[4:5] = kernarg", "full initial EXEC",
                            "X, Y aligned and disjoint, no wrap, no external writers",
                            "zero waits complete matching reads; stores commit by host synchronization"]}
    return {"image.co": image, "spec.json": encode(spec), "manifest.json": encode(program)}


def save(directory, files):
    for name, data in files.items():
        (directory / name).write_bytes(data)


def compare(directory, files):
    for name, data in files.items():
        path = directory / name
        if not path.is_file() or path.read_bytes() != data:
            raise Invalid(f"{name}: missing or inconsistent evidence")


def start(directory, image, entry, length):
    files = inputs(image, entry, length)
    directory.mkdir(parents=True, exist_ok=False)
    save(directory, files)


def check_lean(source):
    # Lean's cwd and imports are always from this trusted checkout. Even on
    # replay the source is generated from scratch, never loaded from the run.
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                          cwd=ROOT, capture_output=True, encoding="utf8", timeout=120)
    match = re.fullmatch(r"'result' depends on axioms: \[([^\]]*)\]", proc.stdout.strip())
    if proc.returncode or not match:
        raise Invalid("Lean failed or unexpected diagnostics: " + (proc.stdout + proc.stderr)[:900])
    axioms = set(filter(None, match.group(1).split(", ")))
    if not axioms <= ALLOWED:
        raise Invalid("unapproved axiom dependency: " + str(axioms - ALLOWED))
    return sorted(axioms)


def artifacts(program, length):
    analysis = analyze(program["words"])
    code = analysis.pop("instructions")
    lanes = analysis.pop("lanes")
    failure = difference(lanes, length)
    source = emit(program["words"], length, lanes)
    report = {"status": "refuted_in_model" if failure else "proved_in_model",
              "profile": PROFILE, "object": program["sha256"], "length": length,
              "entry": program["entry"], "witness": failure,
              "reads": sum(row["src"] is not None for row in lanes),
              "writes": sum(row["dst"] is not None for row in lanes),
              "load_pc": analysis["load_pc"], "store_pc": analysis["store_pc"],
              "scope": "decoded words under spec.json assumptions, not hardware conformance"}
    return {"program.json": encode(code), "analysis.json": encode(analysis),
            "events.jsonl": b"".join((json.dumps(r, sort_keys=True) + "\n").encode() for r in lanes),
            "Root.lean": source.encode()}, report


def verify(directory, *, against=None):
    """Check once, or replay against an independent (image, entry, length)."""
    replay = against is not None
    if not replay:
        spec = json.loads((directory / "spec.json").read_bytes())
        against = ((directory / "image.co").read_bytes(), spec["entry"], spec["length"])
    base = inputs(*against)
    compare(directory, base)
    program = json.loads(base["manifest.json"])
    files, report = artifacts(program, against[2])
    if replay:
        compare(directory, files)
    else:
        if any((directory / name).exists() for name in [*files, "report.json"]):
            raise Invalid("run already checked; replay it or capture in a new directory")
    report["axioms"] = check_lean(files["Root.lean"].decode())
    report["proof_sha256"] = sha256(files["Root.lean"]).hexdigest()
    files["report.json"] = encode(report)
    if replay:
        compare(directory, {"report.json": files["report.json"]})
    else:
        save(directory, files)
    return report
