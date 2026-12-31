from pathlib import Path
import unittest

from examples.protocol import bindex_check as probe


class IndexProbe(unittest.TestCase):
    def test_launch_index_and_waits(self):
        code = bytes.fromhex(Path(__file__).with_name("bindex.text.hex").read_text())
        self.assertEqual(probe.inspect_text(code), probe.TEXT)
        for pos in (17, 29, 31, 44, 54, 63, 69):
            damaged = bytearray(code)
            damaged[4*pos] ^= 128
            with self.assertRaises(ValueError):
                probe.inspect_text(damaged)

    def test_device_archive(self):
        r = probe.archive(Path(__file__).parent)
        self.assertEqual((r["cases"], r["observed_words"], r["observed_zero"]),
                         (36, 294912, 114560))
        self.assertEqual(r["text"], probe.TEXT)

    def test_synthetic_log_validation(self):
        # A parser fixture only. These lines are not recorded device data.
        rows = ["arch=gfx938 threads=512 wave=64 bound=512"]
        for g in [0, 1, 63, 64]:
            for limit in [0, 1, 255, 256, 257, 510, 511, 512, 5632]:
                zeros = sum(32 for r in range(256) if 2*r >= limit)
                rows.append(f"g={g} limit={limit} words=8192 zero={zeros} mismatch=0 unbounded={zeros}")
        rows.append("guards=ok inputs=ok mismatch=0")
        self.assertEqual(probe.log(rows), 294912)
        invalid = [rows[1:], rows[:-1], rows[::-1], [rows[0][:-3]+"256"]+rows[1:],
                   [s.replace("mismatch=0", "mismatch=1") for s in rows],
                   [s.replace("zero=4096", "zero=4095") for s in rows],
                   [s.replace("unbounded=8192", "unbounded=0") for s in rows]]
        for sample in invalid:
            with self.assertRaises(ValueError):
                probe.log(sample)
