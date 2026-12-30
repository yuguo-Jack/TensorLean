import json
import unittest

from hcu_verify import Unsupported
from hcu_verify.attention_archive import DATA, validate


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        self.data = json.loads(DATA.read_bytes())

    def test_calls(self):
        r = validate(self.data)
        self.assertEqual((r["functions"], r["calls"]), (15, 24))
        self.assertEqual(sum(r["counts"].values()), 427776)
        calls = self.data["calls"]
        calls[0][1], calls[1][1] = calls[1][1], calls[0][1]
        with self.assertRaisesRegex(Unsupported, "specialization"):
            validate(self.data)

    def test_reordered_output(self):
        row = self.data["calls"][0]
        row[-2], row[-1] = row[-1], row[-2]
        with self.assertRaisesRegex(Unsupported, "roles"):
            validate(self.data)

    def test_invalid_reduction(self):
        dot = self.data["dots"][self.data["calls"][1][1]]
        dot["reductions"][2]["offset"] = 128
        with self.assertRaisesRegex(Unsupported, "schedule"):
            validate(self.data)

    def test_bad_gradient(self):
        self.data["observations"]["cases"][5]["checks"]["dv"]["violations"] = 1
        with self.assertRaisesRegex(Unsupported, "element mismatch"):
            validate(self.data)
