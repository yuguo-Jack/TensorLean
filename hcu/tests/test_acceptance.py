"""Six groups with 3 contradictions and 2 insufficient-evidence cases each."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from hcu_verify import Unsupported
from hcu_verify import evidence as ev
from hcu_verify.analyze import analyze
from hcu_verify.capture import capture
from hcu_verify.flow import parse, graph, bind
from hcu_verify.pipeline import ROOT, Invalid, start, verify
from tests.fixture import fixture
from tests.test_profiles import sample, replace


class Acceptance(unittest.TestCase):
    def setUp(self):
        tmp = ROOT / "hygon_tmp"
        tmp.mkdir(exist_ok=True)
        temp = TemporaryDirectory(dir=tmp)
        self.addCleanup(temp.cleanup)
        self.run = Path(temp.name) / "run"

    def check_group(self, bad, missing):
        self.assertEqual((len(bad), len(missing)), (3, 2))
        for cases, error in ((bad, Invalid), (missing, Unsupported)):
            for pattern, run in cases:
                with self.subTest(reason=pattern):
                    with self.assertRaisesRegex(error, pattern):
                        run()

    def test_dispatch(self):
        image = fixture()
        p = capture(image, "copy_words")
        record = dict(p, bytes=len(image))
        ev.dispatch(p, record)
        wrong = [dict(p["arguments"][0], **{".value_kind": "by_value"}), p["arguments"][1]]
        self.check_group(
            [
                (
                    "sha256",
                    lambda: ev.dispatch(
                        p, dict(record, sha256=capture(sample("tile"), "tile", "tile")["sha256"])
                    ),
                ),
                ("entry", lambda: ev.dispatch(p, dict(record, entry="pingpong"))),
                ("arguments", lambda: ev.dispatch(p, dict(record, arguments=wrong))),
            ],
            [
                ("no runtime", lambda: ev.dispatch(p, None)),
                ("copy length", lambda: ev.dispatch(p, dict(record, bytes=None))),
            ],
        )

    def test_exec(self):
        full, prefix = 2**64 - 1, 2**33 - 1
        ops = [(0x64, "and_saveexec", prefix)]
        self.assertEqual(ev.mask(full, ops + [(0x44, "restore", full)]), full)

        # A genuine Lean counterexample, not a failed positive tactic.
        def check_lane(threshold):
            img = replace(fixture(), "copy_words", 0, 0x7D980080 + threshold)
            path = self.run / str(threshold)
            start(path, img, "copy_words", 33)
            result = verify(path)
            self.assertEqual(result, verify(path, against=(img, "copy_words", 33)))
            if result["status"] == "refuted_in_model":
                raise Invalid(f"lane {result['witness']['index']} disagrees")

        check_lane(33)
        self.check_group(
            [
                ("lane 33", lambda: check_lane(34)),
                ("lane 32", lambda: check_lane(32)),
                ("EXEC at 0x44", lambda: ev.mask(full, ops + [(0x44, "restore", prefix)])),
            ],
            [
                ("unmodeled EXEC", lambda: ev.mask(full, [(0, "unknown", 0)])),
                ("participants", lambda: ev.mask(None, ops)),
            ],
        )

    def test_addresses(self):
        rows = analyze(capture(fixture(), "copy_words")["words"])["lanes"]
        stores = [(r["index"], r["dst"], 4) for r in rows if r["dst"] is not None]
        ev.footprint(stores, 132)
        self.check_group(
            [
                ("byte 2 ", lambda: ev.footprint([(i, x // 2, w) for i, x, w in stores], 132)),
                ("outside", lambda: ev.footprint(stores, 131)),
                ("byte 128 ", lambda: ev.footprint(stores + [(33, 128, 4)], 256)),
            ],
            [
                ("descriptor", lambda: ev.footprint(stores, 132, "buffer")),
                ("bounds", lambda: ev.footprint(stores, None)),
            ],
        )

    def test_order(self):
        writes, reads = [(0, 1), (1, 4), (2, 8)], [(0, 3, 5), (1, 6, 7), (2, 10, 11)]
        ev.versions(writes, reads)
        waits = {0: [1], 1: [0]}
        ev.progress(waits, {1})
        self.check_group(
            [
                ("stale generation 0", lambda: ev.versions(writes[:-1], reads)),
                ("overwrite by 2", lambda: ev.versions(writes[:-1] + [(2, 5)], reads)),
                ("closed mandatory", lambda: ev.progress(waits, set())),
            ],
            [
                ("partial counter", lambda: ev.versions(writes, reads, complete=False)),
                ("publication", lambda: ev.versions(writes, reads, visible=False)),
            ],
        )

    def test_numeric(self):
        terms = [((5, k, k - 7), (k, 2, 1)) for k in range(16)]
        bounds = dict.fromkeys(range(16), 0)

        def audit(ts=terms, got=8, local=bounds):
            ev.dot(ts, 5, 2, 16, got, 0, local)

        audit()
        self.check_group(
            [
                ("k=0", lambda: audit([(a, (2, b[0], 1)) for a, b in terms])),
                ("15 terms", lambda: audit(terms[:-1])),
                ("exact error 1", lambda: audit(got=9)),
            ],
            [
                ("k=15", lambda: audit(local=dict.fromkeys(range(15), 0))),
                ("special value", lambda: audit(got=None)),
            ],
        )

    def test_integrity(self):
        addr, rows = parse(Path(__file__).with_name("pingpong.asm").read_text(), "pingpong")
        bind(sample("pingpong"), "pingpong", addr, rows)
        edges, _ = graph(rows)
        rules = {r.op for r in rows.values()}
        ev.coverage(rows, edges, rules, True)
        args = (fixture(), "copy_words", 33)
        start(self.run, *args)
        verify(self.run)
        verify(self.run, against=args)

        def tamper(name, convert):
            path = self.run / name
            data = path.read_bytes()
            try:
                path.write_bytes(convert(data))
                verify(self.run, against=args)
            finally:
                path.write_bytes(data)

        def other_proof(_):
            from hcu_verify.kernels import proof

            return proof("tile", capture(sample("tile"), "tile", "tile")["words"]).encode()

        self.check_group(
            [
                (
                    "events.jsonl",
                    lambda: tamper("events.jsonl", lambda data: data.split(b"\n", 1)[1]),
                ),
                ("Root.lean", lambda: tamper("Root.lean", other_proof)),
                ("0x6c", lambda: ev.coverage(rows, {**edges, 0x6C: [0x70]}, rules, True)),
            ],
            [
                ("missing rule", lambda: ev.coverage(rows, edges, rules - {"ds_read_b32"}, True)),
                ("preservation", lambda: ev.coverage(rows, edges, rules, False)),
            ],
        )
