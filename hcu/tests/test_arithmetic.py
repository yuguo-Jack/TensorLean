import struct
import unittest
from hashlib import sha256
from examples.mmac import arithmetic as probe


class Arithmetic(unittest.TestCase):
    def test_capture(self):
        raw = probe.archive()
        self.assertEqual(
            sha256(raw).hexdigest(),
            "29319e4e52af22316286c81d0b0d5a2cadf8f7c2376f6f4a5f3b81e5044c1fe1",
        )
        result = probe.replay(raw)
        self.assertEqual(sum(result["cases"].values()), 13349)
        self.assertEqual(
            {k: v[8] for k, v in result["mismatches"].items() if v[8]},
            dict(wide=3, cancel=408, seed_cancel=408, align=2457),
        )
        self.assertEqual(result["trace_failures"], {23: 0, 24: 54})
        self.assertEqual(
            result["first"]["cancel"], (5592, "0x27800000", 1 << 217, 1 << 218)
        )
        self.assertEqual(probe.units(0x27000000), 1 << 217)
        _, a, b, c = list(probe.cases())[5592]
        self.assertEqual(
            (a, b, c),
            (
                [probe.ONE, 0xBF80, 103 << 7] + [0] * 13,
                [probe.ONE] * 2 + [102 << 7] + [probe.ONE] * 13,
                0,
            ),
        )

    def test_invalid_results(self):
        with self.assertRaises(ValueError):
            probe.replay(b"")
        with self.assertRaises(ValueError):
            probe.replay(struct.pack("<I", 0x7F800000))
        with self.assertRaises(struct.error):
            probe.replay(b"123")

    def test_halfway(self):
        self.assertEqual(probe.rne(1 << 116), 0)
        self.assertEqual(probe.rne(-3 << 116), -2 << 117)
        self.assertEqual(probe.rne((1 << 266) + (1 << 242)), 1 << 266)
