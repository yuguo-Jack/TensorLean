"""Audit NV trees and enumerate parity work. Counts are not proof results."""
import collections
import json
from pathlib import Path
import subprocess

HCU = Path(__file__).resolve().parents[1]
REPO = HCU.parent
BASE = {
    "lean": "b11d331f1ca81866c92c98bf4b195f46a8ed3395",
    "specs": "89cc4fcc38116c1d2506ffaddce1237cc15bebad",
    "proofs": "948dc9e985b96bd908e6a716c627393b2a728504",
}
LAYERS = {
    "lean/PtxSem/Semantics": "Hcu/ISA + Hcu/Sem",
    "lean/PtxSem/Symbolic": "hcu_verify/analyze.py + Hcu/Check",
    "lean/Reconstruct": "Hcu/Reconstruct + Hcu/Check",
    "lean/Spec": "Hcu/Spec + integration",
    "lean/Frontend": "hcu_verify/capture.py + decode.py",
    "specs": "per-kernel mathematical specification",
    "proofs": "per-kernel theorem or counterexample",
}


def git(repo, *args):
    return subprocess.check_output(["git", "-c", "core.quotePath=false", *args],
                                   cwd=repo, encoding="utf8").strip()


def inventory():
    for key, expected in BASE.items():
        if git(REPO, "rev-parse", "HEAD:" + key) != expected:
            raise SystemExit(f"{key} revision drift: review affected paths and update baseline")
    if git(REPO / "proofs", "rev-parse", "HEAD") != BASE["proofs"]:
        raise SystemExit("initialize proofs at the pinned gitlink")
    if git(REPO, "status", "--porcelain", "--", *BASE):
        raise SystemExit("modified upstream inputs: inspect git status before comparison")
    for directory in BASE:
        submodule = directory == "proofs"
        repo = REPO / "proofs" if submodule else REPO
        for line in git(repo, "ls-tree", "-r", BASE[directory]).splitlines():
            header, rel = line.split("\t", 1)
            if not rel.endswith(".lean"):
                continue
            kind = "module"
            if submodule:
                if Path(rel).name not in ("Goal.lean", "BugDisproof.lean"):
                    continue
                kind = Path(rel).stem
            path = directory + "/" + rel
            layer = next((value for prefix, value in LAYERS.items()
                          if path.startswith(prefix + "/")), "library entry point")
            yield {"path": path, "oid": header.split()[2], "kind": kind,
                   "review_with": layer, "hcu_parity": "not certified"}


if __name__ == "__main__":
    records = list(inventory())
    counts = collections.Counter(r["kind"] if r["kind"] != "module"
                                 else r["path"].split("/")[0] for r in records)
    print(dict(counts))
    if counts != {"lean": 140, "specs": 36, "Goal": 169, "BugDisproof": 33}:
        raise SystemExit("unexpected NV inventory")
    out = HCU / "hygon_tmp" / "nv-inventory.json"
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps({"trees": BASE, "entries": records}, indent=2), encoding="utf8")
    print(out)
