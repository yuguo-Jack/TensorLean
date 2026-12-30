from pathlib import Path
import tempfile
import unittest

from hcu_verify import Unsupported
from hcu_verify.capture import capture
from hcu_verify.kernels import verify
from hcu_verify.pipeline import ROOT, Invalid


def sample(name):
    return bytes.fromhex(Path(__file__).with_name(name + ".hex").read_text(encoding="ascii"))


def replace(image, profile, offset, word):
    start = (
        capture(image, profile, "copy" if profile == "copy_words" else profile)["file_offset"]
        + offset
    )
    return image[:start] + word.to_bytes(4, "little") + image[start + 4 :]


class ProfileTests(unittest.TestCase):
    def setUp(self):
        tmp = ROOT / "hygon_tmp"
        tmp.mkdir(exist_ok=True)
        scratch = tempfile.TemporaryDirectory(dir=tmp)
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)

    def test_kernel_replay(self):
        for profile in ("tile", "pingpong"):
            original = sample(profile)
            path = self.root / profile
            result = verify(path, profile, original)
            self.assertEqual(result["status"], "proved_in_model")
            self.assertEqual(result, verify(path, profile, original, replay=True))
            with self.assertRaises(Invalid):
                verify(path, profile, original)
            for file in ("image.co", "spec.json", "Root.lean", "manifest.json", "report.json"):
                item = path / file
                before = item.read_bytes()
                item.write_bytes(before + b" ")
                with self.assertRaisesRegex(Invalid, file):
                    verify(path, profile, original, replay=True)
                item.write_bytes(before)

    def test_machine_mutations(self):
        # No altered object is ever launched. Include branch displacement,
        # literal words, store component/stride, masks and wait dependencies.
        for profile, changes in {
            "pingpong": [
                (0x40, 0xBF820010),
                (0x54, 0xBF800000),
                (0x58, 0xBF800000),
                (0x104, 0xBF82FFCE),
                (0x84, 0x04111001),
                (0x158, 0xBF800000),
            ],
            "tile": [
                (0x6C, 0xBF800000),
                (0x74, 0x7E060300),
                (0x7C, 0x04021104),
                (0x80, 0x28081509),
            ],
        }.items():
            for offset, word in changes:
                mutated = replace(sample(profile), profile, offset, word)
                with self.subTest(profile=profile, pc=offset), self.assertRaises(Unsupported):
                    verify(self.root / "bad", profile, mutated)
                self.assertFalse((self.root / "bad").exists())

    def test_disprove_store_mutations(self):
        for offset, word in [(0xA4, 0xDC708100), (0xA8, 0x00060004), (0xAC, 0xDC708200)]:
            with self.subTest(pc=offset):
                mutated = replace(sample("tile"), "tile", offset, word)
                run = self.root / str(offset)
                report = verify(run, "tile", mutated)
                self.assertEqual(report["status"], "refuted_in_model")
                self.assertEqual(report, verify(run, "tile", mutated, replay=True))
                self.assertIn("¬ Correct image", (run / "Root.lean").read_text(encoding="utf8"))
