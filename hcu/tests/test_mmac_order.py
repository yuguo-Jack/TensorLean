import itertools
import unittest

from examples.mmac import order, halves
from hcu_verify.pipeline import check_lean


class PhysicalOrder(unittest.TestCase):
    def test_order(self):
        raw = order.recorded()
        stats = order.replay(raw)
        self.assertEqual(stats["changed"], 14560)
        self.assertEqual(stats["inverted"], 5040)
        self.assertEqual(stats["failures48"], 0)
        self.assertEqual(stats["failures50"], 224)
        self.assertEqual(stats["candidate_swaps"], 0)
        self.assertFalse(stats["no_witness"])
        self.assertEqual(stats["candidate_other"], [
            ("wide", i) for i in (4036, 4124, 4155, 4247, 4634, 4678, 4684)
        ])
        self.assertEqual(stats["sign_pair"], [0x27800000, 0xa7800000])
        with self.assertRaises(ValueError):
            order.replay(raw[:-4])

    def test_split(self):
        mid, out = halves.recorded()
        result = halves.replay(mid, out)
        self.assertEqual(result["rows"], 13349)
        self.assertEqual(result["split_differences"], 0)
        self.assertEqual(result["candidate_failures"], [
            [3984, 4247, 4634, 4684], [4036, 4124, 4155, 4678]
        ])
        self.assertEqual(result["failures48"], 0)
        self.assertEqual(result["failures50"], 0)
        with self.assertRaises(ValueError):
            halves.replay(mid, out[:-4])
        with self.assertRaises(ValueError):
            halves.second(mid[:-4])

    def test_contradiction(self):
        rows = list(itertools.islice(order.swaps(), 490, 492))
        y, z = order.words(order.recorded())[490:492]
        coeffs = []
        for (a, b, c), word in zip(rows, (y, z), strict=True):
            self.assertEqual(b, [order.ONE]*16)
            self.assertEqual(c, 0)
            coeffs.append(order.values(a, b))
            value = order.units(word)
            witness = order.fit(a, b, c, value, 48)
            self.assertTrue(order.verify(a, b, c, value, witness, 48))
            self.assertFalse(order.verify(a, b, c, value, (0, 0, 0), 48))
            self.assertFalse(order.verify(a, b, c, value, None, 48))
        # The identity of the measured words is supplied by the archive.
        # The contradiction concerns any function only of the exact sum.
        check_lean(f"""import Std
def a : List Int := {coeffs[0]}
def b : List Int := {coeffs[1]}
theorem result : a.sum = 0 ∧ b.sum = 0 ∧
    ({order.units(y)} : Int) = 2^218 ∧ ({order.units(z)} : Int) = -(2^218) ∧
    ¬ ∃ f : Int → Int, f a.sum = {order.units(y)} ∧ f b.sum = {order.units(z)} := by
  have ha : a.sum = 0 := by decide +kernel
  have hb : b.sum = 0 := by decide +kernel
  refine ⟨ha,hb,by decide +kernel,by decide +kernel,?_⟩
  rw [ha,hb]
  rintro ⟨f,h,k⟩
  omega
#print axioms result
""")
