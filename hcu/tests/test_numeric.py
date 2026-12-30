from pathlib import Path
from struct import iter_unpack
import unittest

from hcu_verify.numerics import cases, predict, read_csv, summarize


class Cancellation(unittest.TestCase):
    def test_measured_bits(self):
        data = bytes.fromhex(Path(__file__).with_name("cancel.hex").read_text())
        values = [x for (x,) in iter_unpack(">I", data)]
        results = summarize(values)
        self.assertEqual(results["position"]["zero"], 448)
        self.assertEqual(
            results["position"]["mismatches"],
            {"serial": 672, "single": 448, "two_pass": 0, "two_rounded_halves": 448},
        )
        self.assertEqual(
            results["precision"]["mismatches"],
            {"serial": 0, "single": 212, "two_pass": 0, "two_rounded_halves": 0},
        )
        for (i, j, k, _, _), got in zip(cases(), values[:3360]):
            self.assertEqual(got, 0 if i < 8 and j < 8 and k >= 8 else 0x33800000)

    def test_models_and_input_integrity(self):
        self.assertEqual(predict(0, 7, 8, 24, 1)["two_pass"], 0)
        self.assertEqual(predict(0, 1, 2, 24, 1)["two_pass"], 0x33800000)
        with self.assertRaises(ValueError):
            read_csv("id,plus,tiny,minus,p,sign,bits\n")
        with self.assertRaises(ValueError):
            summarize([0] * 3359)
