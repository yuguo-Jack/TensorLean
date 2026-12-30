from hashlib import sha256
import unittest

from hcu_verify import Unsupported
from hcu_verify.attention import bind_objects, check, CASES, FAMILIES


def sample():
    cases = []
    events = []
    kernels = {}
    for name, qs, ks, h, hk, d, causal in CASES:
        half = name == "local"
        checks = {
            key: dict(
                count=(sum(qs) * h if key in ("out", "dq") else sum(ks) * hk) * d,
                maximum=0.01,
                rms=0.001,
                violations=0,
            )
            for key in ("out", "dq", "dk", "dv")
        }
        cases.append(
            dict(
                name=name,
                qs=qs,
                ks=ks,
                h=h,
                hk=hk,
                d=d,
                causal=causal,
                dtype="torch.float16" if half else "torch.bfloat16",
                window=[11, 3] if half else [-1, -1],
                checks=checks,
            )
        )
        for family in FAMILIES:
            dtype = "half_t" if half else "bfloat16_t"
            symbol = f"void {family}<{d},hytlass::{dtype}>"
            events.append(
                dict(
                    name=symbol,
                    cat="HIPOPS",
                    ph="X",
                    pid=7,
                    tid="Stream0",
                    args=dict(devId=1, queueId=0, DurationNs=1, BeginNs=len(events)),
                )
            )
            variant = {
                "a" * 64: dict(
                    sha256="a" * 64,
                    bytes=4,
                    instructions=1,
                    opcodes={"s_endpgm": 1},
                    modules=[dict(symbol="_Z5dummy", module="b" * 64)],
                )
            }
            kernels.setdefault(symbol, dict(calls=0, variants=variant))["calls"] += 1
    return (
        dict(
            source=sha256(b"x").hexdigest(),
            version="fixture",
            torch="fixture",
            cases=cases,
        ),
        events,
        dict(kernels=kernels, extension="c" * 64),
    )


class Attention(unittest.TestCase):
    def test_bind(self):
        obs, events, objects = sample()
        report = check(obs, events, b"x")
        self.assertEqual(sum(report["counts"].values()), 427776)
        self.assertEqual(bind_objects(report, objects)["instructions"], 12)
        with self.assertRaises(Unsupported):
            check(obs, events, b"other")
        with self.assertRaises(Unsupported):
            check(obs, events[:-1], b"x")
        events[0]["args"]["devId"] = 4
        with self.assertRaises(Unsupported):
            check(obs, events, b"x")
        events[0]["args"]["devId"] = 1
        obs["cases"][4]["checks"]["dk"]["violations"] = 1
        with self.assertRaises(Unsupported):
            check(obs, events, b"x")
        next(iter(objects["kernels"].values()))["variants"]["d" * 64] = {}
        with self.assertRaises(Unsupported):
            bind_objects(report, objects)
