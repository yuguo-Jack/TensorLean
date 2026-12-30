import unittest
from pathlib import Path

from hcu_verify import Unsupported
from hcu_verify.flow import Row, diagnose, graph, parse


class PingPongTests(unittest.TestCase):
    def setUp(self):
        text = Path(__file__).with_name("pingpong.asm").read_text(encoding="ascii")
        self.base, self.rows = parse(text, "pingpong")

    def test_backedge_is_not_necessarily_a_negative_displacement(self):
        result = diagnose(self.rows)
        self.assertEqual(result["cfg"][0x104], [0x44])
        self.assertEqual(result["cfg"][0xc4], [0xc8, 0x44])
        self.assertEqual(result["backedges"], [(0x60, 0x64)])
        self.assertEqual(result["barriers"], [0x58])
        self.assertEqual([(r["issue"], r["waits"]) for r in result["waits"]],
                         [(0x88, [0xb4]), (0xe4, [0xf8]), (0xfc, [0x54]), (0x130, [0x158])])

    def test_nop_each_wait_only_offline(self):
        for pc in [0x54, 0xb4, 0xf8, 0x158]:
            rows = dict(self.rows)
            rows[pc] = Row(pc, "s_nop", (0xbf800000,))
            with self.subTest(pc=pc), self.assertRaisesRegex(Unsupported, "missing"):
                diagnose(rows)

    def test_bad_target_and_spelling(self):
        # The first variant targets +0x84, the second word of v_lshl_or_b32.
        # The second contradicts the reported mnemonic.
        for word in (0xbf820010, 0xbf880000):
            rows = dict(self.rows)
            rows[0x40] = Row(0x40, "s_branch", (word,))
            with self.assertRaises(Unsupported):
                graph(rows)
