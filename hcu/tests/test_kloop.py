import unittest

from hcu_verify import Unsupported, kloop
from hcu_verify.pipeline import check_lean
from tests.test_reduction import fragment


def synthetic():
    # Sparse projection only, filled with independent no-ops. Never launch.
    words = [0xBF800000] * (0x1230 // 4)
    sites = {
        0x7F0: [0xBEC50081],
        0x824: [0xB0480080],
        0x838: [0xBEC90080, 0xBECB0080],
        0x93C: [0xBF82001C, 0xBF8C0F70, 0xBF8A0000],
        0x98C: [0x81C94981, 0x81C54581, 0x8130FF48, 128],
        0x9A4: [0xBECB0048, 0xBEC80030, 0xBF880222],
        0x9B0: [0xBF041B48, 0x85B080C1, 0xBF031B48, 0xBF850076],
        0x9C8: [0x8E0C8E45, 0x814C800C, 0x810CFF48, 128],
        0xB9C: [0x8F0C854B],
        0x1224: [0xBF8F0000, 0x89EA307E, 0xBF86FDC4],
    }
    ins = fragment()
    ins[17:17] = [[0xBF800000]] * 34 + [[0x8E0C8E49]] + [[0xBF800000]] * 36
    sites[0xBB8] = [w for group in ins for w in group]
    assert len(sites[0xBB8]) * 4 == 0x1224 - 0xBB8
    for offset, data in sites.items():
        start = offset // 4
        words[start : start + len(data)] = data
    return words, ins


class LoopTests(unittest.TestCase):
    def test_nested_or_ambiguous(self):
        inner = {"blocks": [3, 4], "mmac": 128}
        outer = {"blocks": [1, 2, 3, 4], "mmac": 128}
        other = {"blocks": [1, 2], "mmac": 128}
        self.assertEqual(kloop.innermost([outer, inner]), inner)
        with self.assertRaises(Unsupported):
            kloop.innermost([outer, inner, other])

    def test_reconvergence(self):
        graph = {4: [8, 12], 8: [12]}
        self.assertEqual(kloop.paths_to_compute(graph, 4, 12), 2)
        for changed in [[], [4], [8], [12, 16]]:
            with self.assertRaises(Unsupported):
                kloop.paths_to_compute({**graph, 8: changed}, 4, 12)

    def test_projected_control(self):
        ws, ins = synthetic()
        proof = kloop.source(ws, ins)
        check_lean(proof)
        changed = {
            0x940: 0xBF8C0F71,  # vmcnt(1) instead of vmcnt(0)
            0x944: 0xBF800000,  # remove barrier
            0x98C: 0x81C94581,  # wrong slot register
            0x998: 64,  # wrong stride
            0x9BC: 0xBF850075,  # drain into middle of previous block
            0xCC4: 0x8E0C8D49,  # wrong LDS slot size
            0x122C: 0xBF86FDC5,  # skip wait on back path
        }
        claims = [
            f"Loop.decode (program.set {pc // 4} {word}) = none"
            for pc, word in changed.items()
        ]
        prefix = proof.split("theorem result")[0]
        check_lean(
            prefix
            + "theorem result : "
            + " ∧ ".join(claims)
            + " := by decide +kernel\n#print axioms result\n"
        )
