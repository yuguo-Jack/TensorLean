import unittest

from hcu_verify import Unsupported
from hcu_verify.layout import cases, check


class Layout(unittest.TestCase):
    def test_grid(self):
        rows = [line.encode() for line, _, _ in cases()]
        self.assertEqual(len(set(rows)), 189)
        result = check(b"\n".join(rows))
        self.assertEqual(result["by_input_domain"]["transpose_pre"], 63)
        self.assertEqual(result["by_input_domain"]["pack_pre"], 27)
        self.assertEqual(result["by_input_domain"]["transpose_pack_pre"], 39)
        for bad in [
            rows[1:],
            rows[::-1],
            rows + rows[-1:],
            [rows[1]] + rows[1:],
            [rows[0].replace(b"ok", b"bad")] + rows[1:],
        ]:
            with self.assertRaises(Unsupported):
                check(b"\n".join(bad))
