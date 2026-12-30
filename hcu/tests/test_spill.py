import unittest

from hcu_verify import Unsupported, spill


class Spill(unittest.TestCase):
    def test_boundary(self):
        data = (spill.dispatch.DATA / "spill.txt").read_bytes()
        spill.observation(data)
        for old, new in [
            (b"7fc1", b"0000"),
            (b"4600", b"4580"),
            (b"bad=0", b"bad=1"),
            (b"grid=128", b"grid=64"),
            (b"inactive_changed=0", b"inactive_changed=1"),
        ]:
            with self.assertRaises(Unsupported):
                spill.observation(data.replace(old, new))

    def test_selected_bytes(self):
        image = bytes.fromhex((spill.dispatch.DATA / "kernel.hex").read_text())
        data = spill.machine.body(image, spill.dispatch.ENTRY)
        offset = image.index(data)
        bad = bytearray(image)
        bad[offset + 476] ^= 1
        for two in (False, True):
            self.assertIn("Protected program", spill.source(image, two))
            with self.assertRaises(Unsupported):
                spill.source(bytes(bad), two)
