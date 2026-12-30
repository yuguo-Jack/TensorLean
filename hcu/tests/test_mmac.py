import unittest

from hcu_verify.mmac import check, expected
from examples.mmac.check_spacing import inspect


def inputs():
    # Generate in logical order, independently of the inverse in expected().
    for r in range(16):
        for c in range(16):
            for k in range(16):
                for other in range(16):
                    a = 64*(k//4) + 4*r + k%4
                    b = 64*(other//4) + 4*c + other%4
                    d = 64*(c%4) + 4*r + c//4 if k == other else -1
                    yield a, b, d


class LayoutTest(unittest.TestCase):
    def test_synthetic_sweep(self):
        self.assertEqual(expected(65, 73), 128)
        self.assertEqual(expected(65, 74), -1)
        self.assertEqual(check(inputs()), (65536, 4096))

    def test_wait_states_count_instructions_not_words(self):
        def segment(n):
            rows = ["1600 <basis>:", "v_add_f32 // 1600: 020600FF 40400000"]
            for j in range(n):
                rows.append(f"s_nop 0 // {0x1608 + 4*j:x}: BF800000")
            rows.append(f"v_mmac // {0x1608 + 4*n:x}: FFD40000 04020D04")
            return "\n".join(rows)

        self.assertEqual(inspect(segment(2)), (16, 2))
        fp16 = segment(2).replace("FFD40000", "FFD00000")
        self.assertEqual(inspect(fp16, "f16"), (16, 2))
        with self.assertRaises(ValueError):
            inspect(fp16)
        with self.assertRaises(ValueError):
            inspect(segment(2), "f16")
        for n in (0, 1):
            with self.assertRaisesRegex(ValueError, "two explicit"):
                inspect(segment(n))
        with self.assertRaisesRegex(ValueError, "gap"):
            inspect(segment(2).replace("160c:", "160e:"))

    def test_reject_incomplete_or_incorrect(self):
        for bad in ([], [(0, 0, 0)]*2, [(65, 73, 129)], [(65, 74, 128)], [(256, 0, 0)]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check(bad)
