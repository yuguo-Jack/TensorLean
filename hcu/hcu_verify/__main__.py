import argparse
import json
import subprocess
from pathlib import Path

from . import Unsupported
from .pipeline import Invalid, start, verify


def main():
    parser = argparse.ArgumentParser(description="Verify a gfx938 copy in Lean")
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("capture", "check", "replay", "report"):
        cmd = commands.add_parser(name)
        cmd.add_argument("run", type=Path)
        if name in ("capture", "replay"):
            cmd.add_argument("--image", type=Path, required=True)
            cmd.add_argument("--entry", required=True)
            cmd.add_argument("--length", type=int, required=True)
            cmd.add_argument("--block", type=int, choices=[64, 128], default=64)
    args = parser.parse_args()
    try:
        if args.command == "capture":
            start(args.run, args.image.read_bytes(), args.entry, args.length, args.block)
            print("Captured input. No proof yet.")
            return 0
        if args.command == "report":
            print("Stored report only. Use replay with independent inputs to validate it.")
            print((args.run / "report.json").read_text(encoding="utf8"))
            return 0
        against = None
        if args.command == "replay":
            against = (args.image.read_bytes(), args.entry, args.length, args.block)
        report = verify(args.run, against=against)
        print(json.dumps(report, indent=2))
        return int(report["status"] == "refuted_in_model")
    except Unsupported as exc:
        print(f"unknown: {exc}")
        return 2
    except (Invalid, OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as exc:
        print(f"invalid evidence or tool error: {exc}")
        return 3


if __name__ == "__main__":
    raise SystemExit(main())
