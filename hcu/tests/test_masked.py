import unittest
from hcu_verify.masked import check_run
from hcu_verify.pipeline import Invalid


class LaunchRecords(unittest.TestCase):
    def test_masked_tail(self):
        image, probe = "a" * 64, "b" * 64
        text = (
            f"{image}  kernel.co\n{probe}  probe\n"
            "entry=masked grid=128 block=256 dynamic_lds=32768\n"
            "case=1 E=2 M=65 N=256 K=128 rows=1,65 active=16896 masked=16384 "
            "padding=16128 inactive_changed=16128 bad=0 inputs=ok guards=ok\n"
        )
        p, g, rows = check_run(text, image, "masked", [1])
        self.assertEqual((p, g, rows[0]["preserved"]), (probe, 128, 256))
        for bad in [
            text.replace("inactive_changed=16128", "inactive_changed=0"),
            text.replace("bad=0", "bad=1"),
            text.replace("entry=masked", "entry=other"),
            text.replace(image, probe),
            text.replace("block=256", "block=128"),
            text.replace("grid=128", "grid=126"),
            text + text,
        ]:
            with self.assertRaises(Invalid):
                check_run(bad, image, "masked", [1])
