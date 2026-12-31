from dataclasses import replace
import unittest

from hcu_verify import Unsupported, queue_age
from hcu_verify.pipeline import check_lean


class QueueAge(unittest.TestCase):
    def test_backedge(self):
        # The first producer reaches a reference after one younger
        # global load. The second one must be drained before looping.
        rows = [
            queue_age.Issue(1, (0,), 1, 16, 16, (1,)),
            queue_age.Issue(2, (1,), 1, 16, 16, (2,)),
            queue_age.Issue(0, (), 0, 1, 16, (3,)),
            queue_age.Issue(1, (), 0, 16, 16, (4,)),
            queue_age.Issue(0, (), 0, 0, 16, (0, 5)),
            queue_age.Issue(2, (), 0, 16, 16, ()),
        ]
        table = queue_age.ranks(rows)
        self.assertEqual(table[2], {0: 1, 1: 0})
        self.assertEqual(table[3], {1: 0})
        self.assertEqual(table[0], {})
        for pc, patch in [(2, dict(vm=2)), (1, dict(kind=2)), (4, dict(vm=1))]:
            bad = rows[:]
            bad[pc] = replace(rows[pc], **patch)
            with self.assertRaises(queue_age.Conflict):
                queue_age.ranks(bad)
        # Incorrectly marking a skipped load as retired cannot pass
        # the local check, even if the Python annotation is modified.
        words = [queue_age.encode(i, r, table[i]) for i, r in enumerate(rows)]
        check_lean(f"""import Hcu.Check.QueueAge
open Hcu.Attention.QueueAge
def rows := decode #{words}
def counter : Witness := ⟨2,0,1,[2,3]⟩
def missing := rows.set! 2 {{ rows[2]! with pending := [(0,1)] }}
def bad := rows.set! 2 {{ rows[2]! with vm := 2 }}
theorem result : Checked rows [counter] ∧ check missing = false ∧ check bad = false ∧
    rows[4]!.next = [5,0] ∧ rows[2]!.vm = 1 ∧ rows[1]!.dest = 2 ∧
    violates rows {{ counter with erase := 4 }} = false := by
  exact ⟨certify (by decide +kernel),by decide +kernel⟩
#print axioms result
""")

    def test_wait_encoding(self):
        lines = ["s_waitcnt vmcnt(1) lgkmcnt(3) // 100: BF8C0371",
                 "s_endpgm // 104: BF810000"]
        self.assertEqual(queue_age.project(lines)[0].vm, 1)
        for bad in ("BF8C0372", "BF8C0471", "BF8C4371", "BF8C0301"):
            with self.assertRaises(Unsupported):
                queue_age.project([lines[0].replace("BF8C0371", bad), lines[1]])
        with self.assertRaises(Unsupported):
            queue_age.certificate(lines, "row", next(iter(queue_age.TEXT)))

    def test_omitted_class_is_never_a_wait(self):
        empty = queue_age.Issue(0, (), 0, 16, 16, ())
        rows = [replace(empty, refs=1 << i, dest=(i,), kind=2, successors=(i+1,))
                for i in range(32)] + [replace(empty, refs=1)]
        with self.assertRaises(queue_age.Conflict) as failure:
            queue_age.ranks(rows)
        self.assertEqual(failure.exception.writer, 0)
        self.assertEqual(failure.exception.path, tuple(range(1, 33)))
