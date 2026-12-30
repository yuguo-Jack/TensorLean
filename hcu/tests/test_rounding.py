import json
import unittest

from hcu_verify import rounding as r
from hcu_verify.round_bounds import archived, review


class Cancellation(unittest.TestCase):
    def test_archived(self):
        result = archived()
        self.assertEqual(
            result["mismatches"],
            {
                "1": 84,
                "8": 0,
                "16": 196,
                "two_halves_then_c": 116,
                "sixteen_then_c": 256,
                "single": 252,
            },
        )
        self.assertEqual(result["bound_violations"], [])
        self.assertEqual(result["first"]["16"], [8, "0000", "3380"])
        self.assertEqual(sorted(map(r.logical, range(r.K))), list(range(r.K)))
        x = list(r.vectors())[8]
        self.assertEqual(
            [(r.logical(i), v) for i, v in enumerate(x) if v],
            [(0, 1), (1, 2**-24), (16, -1)],
        )

    def test_corrupt(self):
        meta = json.loads(r.ARCHIVE.read_bytes())
        data = bytearray.fromhex(meta["words"])
        data[16:18] = bytes.fromhex("803f")
        meta["words"] = data.hex()
        report = review(json.dumps(meta).encode())
        self.assertEqual(report["mismatches"]["8"], 1)
        self.assertEqual(report["bound_violations"], [8])
        for key in ["probe", "vectors", "ext", "words", "modes", "shape", "checked"]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                r.check(dict(meta, **{key: ""}))
