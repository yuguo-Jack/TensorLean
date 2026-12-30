"""Mutate both store schedules offline. No mutated input is launched."""

import unittest

from hcu_verify.dispatch import DATA, ENTRY, load
from hcu_verify.flow import parse
from hcu_verify.pipeline import check_lean


class StoreTests(unittest.TestCase):
    def test_writeback_projection(self):
        _, prefetch = parse((DATA / "kernel.asm").read_text(), ENTRY, limit=65536)
        small = load(None)[-1]
        for variant, rows in [("false", prefetch), ("true", small)]:
            ws = [word for row in rows.values() for word in row.words]
            delta = 0 if variant == "false" else 48
            constant = 0x100 if not delta else 0x10C
            # Replace a whole instruction word or an operand word. Check
            # the affected packet directly to avoid relying on a file hash.
            probes = [
                (0, 0x12A0, 1),  # EXEC skip target
                (0, 0x12A8, 1),  # source for tie bit
                (0, 0x12B0, 1 << 18),  # bias constant
                (0, 0x130C, 1),  # shift distance
                (0, 0x1330, 1 << 18),  # predicate register
                (0, 0x135C, 1 << 9),  # low half source
                (0, 0x13C4, 1 << 8),  # store register
                (1, 0x1508, 256),  # store displacement
                (7, 0x1D8C, 256),  # short address add, last packet
            ]
            claims = [
                f"check ws {variant} = true",
                f"check (ws.set {constant // 4} 0xb03b7ffe) {variant} = false",
            ]
            for j, pc, bit in probes:
                idx = (pc - delta) // 4
                claims.append(
                    f"project (ws.set {idx} {ws[idx] ^ bit}) {variant} {j} "
                    f"≠ some (packet {j})"
                )
            proof = f"""import Hcu.Check.Store
open Hcu.Masked.Store
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
def ws : List Nat := {ws}
theorem result : {" ∧ ".join(claims)} := by decide +kernel
#print axioms result
"""
            with self.subTest(small=variant):
                check_lean(proof)
