"""Build, test, regenerate and independently replay the three offline profiles."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from hcu_verify import kernels, pipeline  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--deepgemm",
        action="store_true",
        help="also interpret and replay the public gfx938 fixture",
    )
    parser.add_argument(
        "--attention",
        action="store_true",
        help="also replay the archived FlashAttention summary and dot proof",
    )
    parser.add_argument(
        "--upstream",
        action="store_true",
        help="also check the pinned NV inventory and KernelSpec adapters",
    )
    parser.add_argument(
        "--out",
        type=Path,
        help="new evidence directory (default: fresh directory under hygon_tmp)",
    )
    args = parser.parse_args()
    if args.out:
        target = args.out.resolve()
        target.mkdir(parents=True)
    else:
        parent = ROOT / "hygon_tmp"
        parent.mkdir(exist_ok=True)
        target = Path(tempfile.mkdtemp(prefix="accept-", dir=parent))

    def call(*command):
        subprocess.run(command, cwd=ROOT, check=True)

    call("lake", "build")
    call(
        sys.executable, "-X", "utf8", "-m", "unittest", "discover", "-s", "tests", "-v"
    )
    results = {}
    for name in ("copy33", "pingpong", "tile"):
        image = bytes.fromhex(
            (ROOT / "tests" / (name + ".hex")).read_text(encoding="ascii")
        )
        run = target / name
        if name == "copy33":
            against = (image, "copy_words", 33, 64)
            pipeline.start(run, *against)
            report = pipeline.verify(run)
            again = pipeline.verify(run, against=against)
        else:
            report = kernels.verify(run, name, image)
            again = kernels.verify(run, name, image, replay=True)
        if report != again or report["status"] != "proved_in_model":
            raise SystemExit("failed replay: " + name)
        results[name] = report
    if args.deepgemm:
        from deepgemm import reproduce
        from examples.protocol.check import archived as protocol
        from hcu_verify.dispatch import verify
        from hcu_verify.round_bounds import archived

        results["deepgemm"] = reproduce(target / "deepgemm")
        results["dispatch"] = verify(target / "dispatch")
        if results["dispatch"] != verify(target / "dispatch", replay=True):
            raise SystemExit("dispatch replay mismatch")
        numeric = archived()
        print("grouped rounding", numeric["mismatches"])
    if args.attention:
        from examples.attention.exchange import archived as exchange
        from hcu_verify.attention_archive import verify as attention

        observations = exchange()
        results["attention"] = attention(target / "attention")
        if results["attention"] != attention(target / "attention", replay=True):
            raise SystemExit("attention replay mismatch")
        results["attention"]["exchange"] = observations
    if args.upstream:
        call(sys.executable, "-X", "utf8", "tools/inventory.py")
        call(sys.executable, "-X", "utf8", "tools/integrate.py")
    receipt = {
        "profiles": results,
        "upstream_adapters": args.upstream,
        "scope": "offline only; no device execution or production certification",
    }
    if args.deepgemm:
        receipt["cancellation"] = numeric
        receipt["protocol"] = protocol()
    dest = target / "acceptance.json"
    dest.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf8")
    print("PASS: independent replay of", list(results), "Receipt:", dest)


if __name__ == "__main__":
    main()
