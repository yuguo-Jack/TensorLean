import unittest

from hcu_verify.flow import Row
from hcu_verify.pipeline import check_lean
from hcu_verify.reduction import source
from hcu_verify.survey import blocks


def fragment():
    # Synthetic register stream. No external library object is distributed.
    bs = [65] + [117 + 4 * i for i in range(15)]
    program = [[0xE05C1000, 0x80070000 + (r << 8)] for r in bs]
    for group in range(4):
        program.append([0xBF8C0F70 + 12 - 4 * group])
        for strip in range(4):
            a = 65 if group else 177
            program += [[0xD9FE0000, a << 24], [0xBF8CC07F]]
            for pair in range(4):
                d = 61 - 16 * strip - 4 * pair
                b = bs[4 * group + pair]
                for half in (0, 2):
                    program.append(
                        [
                            0xFFD40000 | d,
                            (0x100 + d) << 18 | (0x100 + b + half) << 9 | (0x100 + a + half),
                        ]
                    )
    return program


class ReductionTests(unittest.TestCase):
    def test_independent_instruction_stream(self):
        check_lean(source(fragment()))

    def test_reject_relaxed_wait_and_wrong_operands(self):
        variants = []
        for row, word, delta in [
            (16, 0, 1),
            (19, 1, 512),
            (17, 1, 1 << 24),
            (0, 1, 256),
            (25, 0, 4),
        ]:
            data = fragment()
            data[row][word] += delta
            variants.append(data)
        prefix = source([]).split("def instructions")[0]
        for i, data in enumerate(variants):
            prefix += f"def bad{i} : List (List Nat) := {data}\n"
        test = " ∧ ".join(f"run bad{i} = none" for i in range(len(variants)))
        check_lean(prefix + f"theorem result : {test} := by decide +kernel\n#print axioms result\n")

    def test_structural_cfg(self):
        rows = {
            0: Row(0, "s_nop", (0xBF800000,)),
            4: Row(4, "s_cbranch_scc1", (0xBF85FFFE,)),
            8: Row(8, "s_endpgm", (0xBF810000,)),
        }
        cfg, loops, dead = blocks(rows)
        self.assertEqual((cfg, dead), ({0: [8, 0], 8: []}, []))
        self.assertEqual((loops[0]["head"], loops[0]["latch"]), (0, 4))
