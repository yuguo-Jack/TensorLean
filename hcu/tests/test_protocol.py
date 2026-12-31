"""Offline controls for the gfx938 protocol microbenchmarks."""

from pathlib import Path
import unittest

from examples.protocol import check, dense_check


ROOT = Path(__file__).with_name("protocol")


class ProtocolTests(unittest.TestCase):
    def test_dense_stream(self):
        root = ROOT.with_name("dense-stream")
        self.assertEqual(dense_check.archive(root), 16_777_216)
        asm = (root / "hip.asm").read_text(encoding="ascii")
        image = bytes.fromhex((root / "gfx938.hex").read_text(encoding="ascii"))
        with self.assertRaisesRegex(ValueError, "consumer"):
            dense_check.inspect(asm.replace("vmcnt(5)", "vmcnt(6)"), image)
        with self.assertRaisesRegex(ValueError, "code bytes"):
            dense_check.inspect(asm.replace("BF8C0F75", "BF8C0F76"), image)
        with self.assertRaisesRegex(ValueError, "incomplete"):
            dense_check.log((root / "run.txt").read_text().splitlines()[:-1])

    def test_archived(self):
        self.assertEqual(check.archived()["observed_words"], 18_874_368)

    def test_missing_or_bad_sample(self):
        lines = (ROOT / "run.txt").read_text(encoding="ascii").splitlines()
        for altered in (
            [x for x in lines if "mode=5" not in x],
            lines[1:] + lines[:1],
            lines[:-1] + [lines[-1].replace("bad=0", "bad=1")],
        ):
            with self.assertRaisesRegex(ValueError, "comparison results"):
                check.log(altered)

    def test_descriptor_wait_and_bytes(self):
        asm = (ROOT / "hip.asm").read_text(encoding="ascii")
        image = bytes.fromhex((ROOT / "gfx938.hex").read_text(encoding="ascii"))
        for before, after, reason in (
            ("s_or_b32 s9, s0, 0x41000000", "s_mov_b32 s9, s0", "LDS descriptor"),
            ("s_or_b32 s5, s1, 4.0", "s_mov_b32 s5, s1", "descriptor setup"),
            ("s_waitcnt vmcnt(12)", "s_waitcnt vmcnt(13)", "wait depth"),
            ("8705F601", "8705F600", "code bytes"),
        ):
            with self.subTest(before=before), self.assertRaisesRegex(ValueError, reason):
                check.inspect(asm.replace(before, after, 1), image)
