import json
from pathlib import Path
import tempfile
import unittest

from tests.fixture import fixture
from hcu_verify import Unsupported
from hcu_verify.analyze import analyze, difference
from hcu_verify.capture import capture
from hcu_verify.decode import decode
from hcu_verify.emit import emit
from hcu_verify.pipeline import ROOT, Invalid, check_lean, start, verify

IMAGE = fixture()
ENTRY = "copy_words"
PROGRAM = capture(IMAGE, ENTRY)
WORDS = PROGRAM["words"]
CODE = PROGRAM["file_offset"]
KD = PROGRAM["descriptor_offset"]


def edit(index, word):
    return WORDS[:index] + [word] + WORDS[index+1:]


def replace_at(offset, data):
    return IMAGE[:offset] + data + IMAGE[offset + len(data):]


class ImportTests(unittest.TestCase):
    def test_descriptor(self):
        self.assertEqual((PROGRAM["entry_va"], PROGRAM["size"]), (0x1700, 52))
        self.assertEqual([a[".offset"] for a in PROGRAM["arguments"]], [0, 8])
        self.assertEqual(CODE, 0x700)
        self.assertEqual(WORDS[0], 0x7d9800a1)
        self.assertEqual(len(decode(WORDS)), 10)

    def test_wrong_object_or_abi(self):
        for data in (b"__CLANG_OFFLOAD_BUNDLE__", IMAGE[:100],
                     IMAGE.replace(b"gfx938", b"gfx936"),
                     replace_at(48, bytes(4)), replace_at(KD+16, bytes(8)),
                     replace_at(KD+56, bytes(2)),
                     IMAGE.replace(b".offset\x08", b".offset\x00")):
            with self.subTest(size=len(data)), self.assertRaises(Unsupported):
                capture(data, ENTRY)
        with self.assertRaisesRegex(Unsupported, "kernel entry"):
            capture(IMAGE, "other")

    def test_bad_code(self):
        for words in ([], WORDS[:-1], WORDS[:4], edit(8, 0), edit(10, 0xff000000),
                      edit(2, 0xbf880001), edit(2, 0xbf88ffff), edit(2, 0xbf8800ff),
                      edit(5, 0xffffffff), edit(0, 0xbf810000), WORDS + [0xbf800000]):
            with self.subTest(words=words), self.assertRaises(Unsupported):
                analyze(words)

    def test_infer_without_spec(self):
        actual = analyze(WORDS)
        self.assertEqual(actual["waves"][0]["path"][1]["exec_after"], "0x00000001ffffffff")
        self.assertEqual(actual["instructions"][2]["successors"], [12, 48])
        self.assertEqual(actual["waves"][0]["dependencies"], [
            {"issue": 12, "wait": 24, "counter": "lgkm"},
            {"issue": 28, "wait": 36, "counter": "vm"}])
        for field in ("x_offset", "y_offset"):
            self.assertEqual(actual[field], {"byte_stride": 4, "intercept": 0})
        self.assertEqual(actual["lanes"][32], {"index": 32, "wave": 0, "lane": 32, "src": 128, "dst": 128})
        self.assertEqual(actual["lanes"][33], {"index": 33, "wave": 0, "lane": 33, "src": None, "dst": None})
        for n in range(65):
            lanes = analyze(edit(0, 0x7d980080+n))["lanes"]
            self.assertIsNone(difference(lanes, n))
        self.assertEqual(analyze(edit(0, 0x7d980080))["waves"][0]["path"][2]["next"], 48)

    def test_waits_fail_closed(self):
        for idx, msg in ((6, "lgkmcnt"), (9, "vmcnt")):
            with self.assertRaisesRegex(Unsupported, msg):
                analyze(edit(idx, 0xbf800000))

    def test_noncanonical_shift(self):
        rows = analyze(edit(5, 0x24000081))["lanes"]
        self.assertEqual(difference(rows, 33)["lane"], 1)
        self.assertEqual(rows[1]["dst"], 2)


class ProofTests(unittest.TestCase):
    def setUp(self):
        tmpdir = ROOT / "hygon_tmp"
        tmpdir.mkdir(exist_ok=True)
        self.scratch = tempfile.TemporaryDirectory(dir=tmpdir)
        self.addCleanup(self.scratch.cleanup)
        self.run_dir = Path(self.scratch.name) / "trial"

    def test_check_and_replay(self):
        start(self.run_dir, IMAGE, ENTRY, 33)
        report = verify(self.run_dir)
        self.assertEqual(report["status"], "proved_in_model")
        self.assertEqual(report["writes"], 33)
        self.assertEqual(verify(self.run_dir, against=(IMAGE, ENTRY, 33)), report)
        with self.assertRaises(Invalid):
            verify(self.run_dir)
        for other in [(IMAGE, ENTRY, 32), (replace_at(CODE, b"\xa2"), ENTRY, 33)]:
            with self.assertRaises(Invalid):
                verify(self.run_dir, against=other)
        for name in ("manifest.json", "program.json", "events.jsonl", "Root.lean", "analysis.json",
                     "report.json", "spec.json", "image.co"):
            path = self.run_dir / name
            saved = path.read_bytes()
            if name == "events.jsonl":
                corrupted = b"".join(line for line in saved.splitlines(True)
                                     if json.loads(line)["lane"] != 32)
            else:
                corrupted = saved + b"!"
            path.write_bytes(corrupted)
            with self.subTest(name=name), self.assertRaises(Invalid):
                verify(self.run_dir, against=(IMAGE, ENTRY, 33))
            path.write_bytes(saved)

    def test_negative_is_a_proof_of_the_opposite(self):
        start(self.run_dir, replace_at(CODE, b"\xa2"), ENTRY, 33)
        report = verify(self.run_dir)
        self.assertEqual(report["status"], "refuted_in_model")
        self.assertEqual(report["witness"]["lane"], 33)
        self.assertEqual(report["witness"]["dst"], 132)
        self.assertIn("¬ Root", (self.run_dir / "Root.lean").read_text(encoding="utf8"))

    def test_lean_rejects_lying_generator(self):
        # Keep the certificate and the claim fixed. Change the program behind
        # the generator's back. No Python analyzer gets to see the mutation.
        src = emit(WORDS, 33, analyze(WORDS)["lanes"])
        for before, after in (("0x7d9800a1", "0x7d9800a2"), ("0xbf8c0f70", "0xbf800000"),
                              ("0xbf880009", "0xbf880001"), ("0x24000082", "0x24000081"),
                              ("some 128, some 128", "none, none")):
            with self.subTest(mutation=before), self.assertRaises(Invalid):
                check_lean(src.replace(before, after))

    def test_second_wave(self):
        # Same suffix, but the 65 bound needs s_movk then a register comparison.
        words = [0xb0000041, 0x7d980000, *WORDS[1:]]
        a = analyze(words, 128)
        self.assertEqual(a["waves"][1]["path"][-1]["exec_after"], "0x0000000000000001")
        self.assertEqual(a["lanes"][64], dict(index=64, wave=1, lane=0, src=256, dst=256))
        self.assertIsNone(a["lanes"][65]["dst"])
        check_lean(emit(words, 65, a["lanes"]))
        limit64 = edit(0, 0x7d9800c0)
        a = analyze(limit64, 128)
        self.assertEqual([s["pc"] for s in a["waves"][1]["path"]], [0, 4, 8, 48])
        check_lean(emit(limit64, 64, a["lanes"]))
        with self.assertRaisesRegex(Unsupported, "unknown s0"):
            analyze(words[1:], 128)
        with self.assertRaises(Unsupported):
            analyze(words, 65)

    def test_untaken_body_and_full_wave(self):
        for n in (0, 64):
            words = edit(0, 0x7d980080+n)
            check_lean(emit(words, n, analyze(words)["lanes"]))


if __name__ == "__main__":
    unittest.main()
