"""Offline verification of all seven device files, with one extra grid and a negative.

Run as "python -m tests.live OBJECTS NEW_OUTPUT" in hcu/. This never submits GPU work.
"""
import argparse
import json

from pathlib import Path
from hcu_verify.pipeline import start, verify


def main():
    args = argparse.ArgumentParser()
    args.add_argument("objects", type=Path)
    args.add_argument("output", type=Path)
    config = args.parse_args()
    config.output.mkdir(parents=True, exist_ok=False)
    cases = [(n, 64, n) for n in (31, 32, 33, 34, 63, 64)]
    cases.extend([(64, 128, 64), (65, 128, 65), (34, 64, 33)])
    results = []
    for compiled, capacity, target in cases:
        image = config.objects / f"copy{compiled}.co"
        trial = config.output / f"copy{compiled}-{capacity}-want{target}"
        start(trial, image.read_bytes(), "copy_words", target, capacity)
        first = verify(trial)
        report = verify(trial, against=(image.read_bytes(), "copy_words", target, capacity))
        expected = "proved_in_model" if compiled == target else "refuted_in_model"
        if first != report or report["status"] != expected or report["writes"] != compiled:
            raise RuntimeError(f"unexpected result for {trial}")
        if compiled != target and report["witness"]["index"] != 33:
            raise RuntimeError("wrong counterexample")
        print(trial.name, report["status"], report["object"], flush=True)
        results.append(report)
    (config.output / "results.json").write_text(json.dumps(results, indent=2), encoding="utf8")


if __name__ == "__main__":
    main()
