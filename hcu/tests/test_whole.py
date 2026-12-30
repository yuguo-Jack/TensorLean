import unittest

from hcu_verify import Unsupported
from hcu_verify.pipeline import check_lean
from hcu_verify.whole import grid_source
from hcu_verify.wave import A, B, OUT, FULL, Group, Wave, Dot, alu

CASE = (65, 256, 128, 1, 65)
TILES = [(0, 0, 0, 0, 0), (1, 0, 0, 0, 1), (1, 1, 0, 0, 2)]


class WholeTests(unittest.TestCase):
    def setUp(self):
        self.g = Group(CASE, 0, 1, set())
        self.w = Wave(self.g, 0)

    def test_valid_and_mutated_grid(self):
        proof = grid_source(CASE, 1, TILES, [(0x598, 0, 1), (0x1A4, 1, 0)])
        check_lean(proof)
        preamble = proof.split("theorem result")[0]
        invalid = [
            TILES[1:],
            TILES + TILES[:1],
            TILES[:2] + [(1, 1, 0, 0, 3)],
            TILES + [(0, 1, 0, 0, 3)],
            TILES[:2] + [(1, 1, 0, 1, 2)],
        ]
        claims = " ∧ ".join(f"gridOK shape {tiles} = false" for tiles in invalid)
        check_lean(
            preamble
            + f"theorem result : {claims} := by decide +kernel\n#print axioms result\n"
        )

    def test_slot_mutations(self):
        self.assertEqual(Group.footprint(range(16384, 32768, 16)), 2)
        with self.assertRaises(Unsupported):
            Group.footprint(range(16, 16400, 16))
        self.g.lds[0] = [0] * 4
        self.g.read_lds(0, 1)
        with self.assertRaises(Unsupported):
            self.g.read_lds(0, 1)
        check_lean("""import Hcu.Check.Epoch
open Hcu.Masked.Epoch
theorem result :
    accepts 2 [(0x598,0,1),(0x944,1,2),(0x1a4,2,0)] = true ∧
    accepts 2 [(0x598,0,1),(0x944,1,1),(0x1a4,1,0)] = false ∧
    accepts 2 [(0x598,0,1),(0x944,1,2),(0x1a4,1,0)] = false ∧
    accepts 2 [(0x598,0,1),(0x1a4,1,2),(0x1a4,2,0)] = false := by decide +kernel
#print axioms result
""")

    def test_store_value_flow(self):
        def output(j):
            value = Dot(0, 0, j, (1 << 128) - 1)
            biased = alu("v_add3_u32", [value, alu("v_bfe_u32", [value, 16, 1]), 32767])
            return alu("v_lshrrev_b32", [16, biased])

        vec = [
            alu("v_perm_b32", [output(i + 1), output(i), 0x05040100])
            for i in range(0, 8, 2)
        ]
        with self.assertRaises(Unsupported):
            self.g.store(OUT, vec[::-1], 0, 0, 0x13C0, 57)
        with self.assertRaises(Unsupported):
            self.g.store(OUT, vec, 0, 1, 0x13C0, 57)
        with self.assertRaises(Unsupported):
            self.g.store(OUT + 512, vec, 0, 1, 0x13C0, 57)
        with self.assertRaises(Unsupported):
            self.g.store(OUT + 64 * 512, [(0, 0)] * 4, 0, 0, 0x13C0, 57)
        self.g.store(OUT, vec, 0, 0, 0x13C0, 57)
        with self.assertRaises(Unsupported):
            self.g.store(OUT, vec, 0, 0, 0x13C0, 57)

    def test_masked_store_owner(self):
        # Identical all-zero data and lane. A packet for column 128 must
        # still be rejected if it was emitted by the column-0 instruction.
        zeros = [(0, 0)] * 4
        for final_pc, delta in ((0x1A4, 0), (0x1B0, 0x30)):
            g = Group(CASE, 0, 1, set(), final_pc)
            addr = OUT + 512 + 256
            for pc, base in ((0x13C0, 57), (0x1508, 57), (0x13C0, 49)):
                with self.assertRaisesRegex(Unsupported, "packet source"):
                    g.store(addr, zeros, 0, 1, pc - delta, base)
            g.store(addr, zeros, 0, 1, 0x1508 - delta, 49)

    def test_lds_and_register_readiness(self):
        self.g.write_lds(0, self.g.fetch(A, A))
        with self.assertRaises(Unsupported):
            self.g.read_lds(0)
        with self.assertRaises(Unsupported):
            self.g.write_lds(0, [0] * 4)
        self.w.v[2] = [0] * 64
        self.w.issue(self.w.vm, "v", 2, 1)
        self.w.issue(self.w.vm, "v", 3, 1)
        with self.assertRaises(Unsupported):
            self.w.vec("v2")
        self.w.wait(self.w.vm, 1)
        self.assertEqual(self.w.vec("v2"), [0] * 64)
        with self.assertRaises(Unsupported):
            self.w.vec("v3")

    def test_resource(self):
        for lds, base, extent in [(True, A, 128 * self.g.k + 16), (False, B, 1 << 31)]:
            desc = [
                base & 0xFFFFFFFF,
                (base >> 32) | (0x41000000 if lds else 0),
                extent,
                0x20000,
            ]
            self.w.s.update(enumerate(desc, 28))
            self.assertEqual(self.w.descriptor("s[28:31]", lds), (base, extent))
            for pos, mask in [(29, 1 << 16), (29, 0x41000000), (30, 16), (31, 1)]:
                self.w.s[pos] ^= mask
                with self.assertRaises(Unsupported):
                    self.w.descriptor("s[28:31]", lds)
                self.w.s[pos] ^= mask
            self.w.issue(self.w.lg, "s", 30, 1)
            with self.assertRaises(Unsupported):
                self.w.descriptor("s[28:31]", lds)
            self.w.wait(self.w.lg, 0)
        small = Wave(Group(CASE, 0, 1, set(), 0x1B0), 0)
        small.s.update(self.w.s)
        with self.assertRaises(Unsupported):
            small.descriptor("s[28:31]", False)
        small.s[29] |= 0x40800000
        self.assertEqual(small.descriptor("s[28:31]", False), (B, 1 << 31))
        for arg in ["s[29:32]", "s[28:29]", "v[28:31]"]:
            with self.assertRaises(Unsupported):
                self.w.descriptor(arg, False)

    def test_mmac_provenance(self):
        for d, base in ((4, A), (6, B)):
            for i in range(2):
                self.w.v[d + i] = [
                    (base, 0, lane % 16, 8 * (lane // 16) + 2 * i) for lane in range(64)
                ]
        for i in range(4):
            self.w.v[i] = [0] * 64
        args = ["v[0:3]", "v[4:5]", "v[6:7]", "v[0:3]"]
        self.w.mmac(args)
        self.assertEqual(self.w.v[2][17], Dot(0, 1, 9, 0x0F0F0F0F))
        with self.assertRaises(Unsupported):
            self.w.mmac(args)
        self.w.s["exec"] = FULL - 1
        with self.assertRaises(Unsupported):
            self.w.mmac(args)

    def test_saveexec(self):
        self.w.put("s[2:3]", 0x8000000000000001)
        self.w.salu("s_and_saveexec_b64", ["s[4:5]", "s[2:3]"])
        self.assertEqual(self.w.lanes(), [0, 63])
        self.w.salu("s_or_b64", ["exec", "exec", "s[4:5]"])
        self.assertEqual(self.w.s["exec"], FULL)
