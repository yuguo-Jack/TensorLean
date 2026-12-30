"""Render only typed integers and fixed syntax. Never splice names or proof text."""
from .analyze import difference


def nat(value):
    if type(value) is not int or not 0 <= value < 2**32:
        raise ValueError("expected unsigned dword")
    return str(value)


def field(value):
    return "none" if value is None else "some " + nat(value)


def trace(row):
    return "⟨" + field(row["src"]) + ", " + field(row["dst"]) + "⟩"


def emit(words, length, lanes):
    if len(lanes) != 64 or any(row["lane"] != i for i, row in enumerate(lanes)):
        raise ValueError("incomplete or unordered lane list")
    failure = difference(lanes, length)
    code = ", ".join(f"0x{int(nat(w)):08x}" for w in words)
    header = f"""import Hcu.Check.Copy
open Hcu.Gfx938 Hcu.Copy
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def program : List Nat := [{code}]
def requested : Nat := {nat(length)}
"""
    if failure is None:
        rows = ",\n  ".join("some " + trace(row) for row in lanes)
        body = f"""def certificate : List (Option Trace) := [
  {rows}]
theorem result : Root program requested :=
  sound program requested (by decide) certificate (by decide +kernel) (by decide +kernel)
"""
    else:
        body = f"""theorem result : ¬ Root program requested :=
  refute program requested {nat(failure['lane'])} {trace(failure)}
    (by decide) (by decide +kernel) (by decide +kernel)
"""
    return header + body + "#print axioms result\n"
