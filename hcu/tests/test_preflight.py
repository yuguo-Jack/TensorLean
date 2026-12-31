import hashlib
from pathlib import Path
import unittest

from hcu_verify.pipeline import check_lean


class MaskTests(unittest.TestCase):
    def test_gfx938_scale_words(self):
        """Check both packed lanes and distinguish the observed timing hazard."""
        def load(tag, sha):
            data = Path(__file__).with_name(f"masked-{tag}.txt").read_bytes()
            self.assertEqual(hashlib.sha256(data).hexdigest(), sha)
            return [[int(v, 16) for v in ln.split()] for ln in data.splitlines()]

        spaced = load("spaced", "ad48dafe0c6f95ab409875c1fa38bc6e24ae97043336d3dda04e9296b0ac5313")
        adjacent = load("adjacent", "051e58850ae1ce7ca330f08a111372891ebe1f0da88c3ca6518c4c4919815a48")
        self.assertEqual(len(adjacent), 64)
        self.assertEqual(len(spaced), 8)
        inf, neg, nan = 0x7f800000, 0xff800000, 0xffc00000
        expected = [neg, inf, nan, nan, neg, inf, neg, inf]
        differences = 0
        for i, row in enumerate(adjacent):
            word = expected[i % 8]
            high = expected[(i + 1) % 8]
            scale = [0x3f800000, 0xbf800000, 0, 1<<31, 1, (1<<31)+1, 1<<23, 0x80800000][i%8]
            ex = 0 if word == neg else word
            self.assertEqual(spaced[i%8], [scale, word, word, high, ex, ex, word, high])
            observed = 0 if i%16 >= 8 else ex
            self.assertEqual(row, [scale, word, word, high, observed, ex, word, high])
            differences += ex != observed
        self.assertEqual(differences, 20)

    def test_raw_hazard_and_safe_inputs(self):
        check_lean("""import Hcu.Check.Preflight
import Hcu.Check.Raw
open Hcu.Preflight Hcu.Attention.Raw
theorem result :
    separated #[0x0a181f11,0x7e10410c] = false ∧
    separated #[0x0a181f11,0xbf800000,0x7e10410c] = true ∧
    separated #[0x0a181f11,0x7e10410a] = true ∧
    weight false 1 = .zero ∧ weight true 1 = .nan ∧
    bwd 128 0 64 4096 = none ∧ bwd 128 129 64 4096 = some 2 ∧
    lastPage 0 = none ∧ lastPage 177 = some 4100 ∧
    context 0 1 1 = none ∧ finish true 3 5 ≠ finish false 3 5 := by decide +kernel
#print axioms result
""")

    def test_device_offsets(self):
        data = Path(__file__).with_name("offsets.txt").read_text()
        rows = [[int(w) for w in line.split()] for line in data.splitlines()]
        self.assertEqual(len(rows), 64)
        self.assertEqual(sum(a != b for a, b, *_ in rows), 25)
        self.assertEqual(sum(x != y for *_, x, y in rows), 25)
        self.assertEqual(check_lean(f"""import Hcu.Check.Counterexamples
open Hcu.Preflight.Offsets
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem result : (List.range 64).map trace = {rows} := by decide +kernel
#print axioms result
"""), [])

    def test_lse_producer(self):
        check_lean("""import Hcu.Check.LSE
open Hcu.Attention Hcu.Attention.LSE
theorem result :
    Active 1 207 ∧ ¬ Active 1 208 ∧ position 1 207 = 127 ∧
    address (2^32 - 4) 1 1 207 = 2^32 + 1016 ∧
    Written (2^64 - 1024) 1 (2^64 - 4) ∧
    Entry.maskTag (Entry.pairTag (Array.replicate 128 .lost) 126 .selected) 126 = .selected ∧
    Entry.statBranch (Entry.pairTag (Array.replicate 128 .lost) 126 .selected) 0xbf880016 =
      some false ∧
    Entry.statBranch (Array.replicate 128 .lost) 0xbf880016 = none := by
  refine ⟨by unfold Active; decide +kernel, by unfold Active; decide +kernel,
    by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact covered (r := 127) (by decide) (by decide) (by decide)
#print axioms result
""")
