"""Offline consistency checks of observations, never a hardware axiom."""
import json
from pathlib import Path
import unittest

DATA = json.loads(Path(__file__).with_name("gfx938_protocol.json").read_bytes())


class DeviceProtocol(unittest.TestCase):
    def test_rotation(self):
        rows = DATA["rotation"]
        self.assertEqual([(r["phase"], r["rotation"]) for r in rows],
                         [(p, w) for p in range(4) for w in range(4)])
        for r in rows:
            self.assertEqual((r["words"], r["mismatches"]), (262144, 0))
            self.assertEqual(r["linear"], 262144 if r["rotation"] else 0)

    def test_first_lane(self):
        # Reconstruction of examples/protocol/quotient.hip's trial domain.
        sizes = sorted(set(range(1, 129)) |
                       {2**k + j for j in (-1, 0, 1) for k in range(7, 13)})
        trials = sum(d*16 for d in range(1, 9)) + sum(1+32*m for m in sizes)
        rows = DATA["division"]
        self.assertEqual([r["mode"] for r in rows], list(range(6)))
        for r in rows:
            self.assertEqual((r["trials"], r["first_bad"]), (trials, 0))
        self.assertGreater(rows[0]["bad"], 0)
        self.assertGreater(rows[0]["stripe_bad"], 0)
        for r in rows[1:]:
            self.assertEqual(r["bad"], 0)
        for m in (2, 4, 5):
            self.assertGreater(rows[m]["split"], 0)
        self.assertEqual(rows[3]["split"], 0)
        self.assertEqual(rows[2]["adjusted"], rows[3]["adjusted"])
        self.assertGreater(rows[2]["adjusted"], 0)

    def test_sequence(self):
        for tag, length, width in (("dense", 128, 64), ("causal", 129, 128)):
            data = DATA["abi"][tag]
            self.assertTrue(data["sequence"])
            if tag == "causal":
                self.assertEqual(data["forward_flags"], 255)
                self.assertEqual(data["zero_window_flags"], (1 << 0) | (1 << 2) | (1 << 3))
                self.assertEqual(data["output_flags"], 65535)
                self.assertEqual([r[1:4] for r in data["launches"][2:]], [[2, 2, 1], [1, 2, 1]])
                self.assertEqual(data["launches"][0][1:4], [2, 1, 3])
            self.assertEqual(len(data["launches"]), 4)
            for count, x, y, z, *fields in data["launches"]:
                self.assertEqual(count, 1)
                self.assertEqual(fields, [256, 1, 1, length, length, 1, 1, 1])
            self.assertEqual(set(data["checks"]), {"out", "dq", "dk", "dv"})
            for result in data["checks"].values():
                self.assertEqual(result["count"], length*width*2)
                self.assertEqual(result["violations"], 0)
