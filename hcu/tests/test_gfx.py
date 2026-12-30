"""The trusted checker must not accept decoder holes as instructions."""

import subprocess
import unittest

from hcu_verify import Unsupported, machine
from hcu_verify.dispatch import DATA, ENTRY

from hcu_verify.pipeline import check_lean


class GfxTests(unittest.TestCase):
    def test_decoder(self):
        check_lean("""import Hcu.Gfx.Decode
open Hcu.Gfx
theorem result :
    stream 1 [0xc00a0602,32] = true ∧
    stream 2 [0xc00a0602,32] = false ∧
    stream 1 [0xc00a0602] = false ∧
    stream 1 [0xbebc00ff] = false ∧
    stream 1 [0xffffffff] = false ∧
    stream 1 [0xffd4003d,0x04f683b1] = true ∧
    stream 1 [0xffd4003d,0x04f283b1] = false ∧
    target 10 65525 = some 0 ∧ target 10 65524 = none ∧
    (parse #[0xbf820001,0xc00a0602,32,0xbf810000]).toOption.isNone = true ∧
    (parse #[0xbf820002,0xc00a0602,32,0xbf810000]).toOption.isSome = true := by
  decide +kernel
#print axioms result
""")

    def test_closed_execution(self):
        code = machine.body(bytes.fromhex((DATA / "kernel.hex").read_text()), ENTRY)
        launch = dict(shape=[64, 256, 128, 0, 64], grid=128, tiles=[[1, 0, 0, 0, 0]])
        src = machine.source(code, [launch], False).split("theorem sound")[0]
        # Mutate real instructions on the K=128 path, including a validly
        # encoded substitution of the second A fragment for the first.
        for pc, before, after in (
            (0x2208, 0xBF8CC07F, 0xBF8C017F),
            (0x2794, 0xBF8C0F70, 0xBF8C0F71),
            (0x2798, 0xBF8A0000, 0xBF8C0F70),
            (0x2EDC, 0xBF8CC07F, 0xBF8CC17F),
            (0x2EEC, 0x04F683B1, 0x04F683B3),
        ):
            i = pc - 0x2200
            self.assertEqual(int.from_bytes(code[i : i + 4], "little"), before)
            src += f"#guard !check (program.set {i // 4} {after}) input0 jobs0\n"
        src += "#guard accepted\n#guard !check program input0 []\n"
        src += "#guard !check program input0 [(0,0,0,0,0)]\n"
        proc = subprocess.run(
            machine.backend(),
            input=src,
            cwd=machine.ROOT,
            capture_output=True,
            encoding="utf8",
            timeout=180,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_reject_extra_axioms(self):
        for dep in ("sorryAx", "other._native.native_decide.ax_1_1", "propext"):
            with self.assertRaises(machine.Invalid):
                machine.dependencies(
                    "'sound' depends on axioms: [propext]\n"
                    f"'result' depends on axioms: [propext, {dep}]"
                )

    def test_reject_source_injection(self):
        bad = dict(shape=[64, 256, 128, 0, 64], grid=128, tiles=[["0] --", 0, 0, 0, 0]])
        with self.assertRaises(Unsupported):
            machine.source(b"", [bad], False)
