import json
import unittest

from hcu_verify import Unsupported
from hcu_verify.dispatch import DATA, MODES, dispatch, load, source
from hcu_verify.pipeline import check_lean


class PublicDispatch(unittest.TestCase):
    def test_modes(self):
        def logs():
            return json.loads((DATA / "launches.json").read_bytes())

        self.assertEqual([r[2] for r in dispatch(logs())], [1, 0, 1, 0])
        for i in range(len(MODES)):
            m = logs()
            m["cases"][i]["tail"] = 1
            with self.assertRaises(Unsupported):
                dispatch(m)
            m = logs()
            m["names"][i] = m["names"][(i + 1) % 4]
            with self.assertRaises(Unsupported):
                dispatch(m)

    def test_small_wait(self):
        _, _, choices, _, _, rows = load(None)
        self.assertEqual(rows[0xBC0].words[0], 0xBF8C0F70)
        prefix = source(rows, dict(tiles=[], phases=[]), choices).split("def input :")[
            0
        ]
        proof = (
            prefix
            + """
theorem result :
    codeOK ws ins = true ∧
    ins[7]? = some [0xbf8c0f70] ∧
    codeOK (ws.set (0xbc0/4) 0xbf8c0f71)
      (ins.set 7 [0xbf8c0f71]) = false ∧
    codeOK (ws.set (0x92c/4) 0xbf800000) ins = false := by decide +kernel
#print axioms result
"""
        )
        check_lean(proof)
