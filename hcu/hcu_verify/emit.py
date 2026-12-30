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
    if len(lanes) not in (64, 128) or any(row["index"] != i for i, row in enumerate(lanes)):
        raise ValueError("incomplete or unordered lane list")
    failure = difference(lanes, length)
    code = ", ".join(f"0x{int(nat(w)):08x}" for w in words)
    header = f"""import Hcu.Reconstruct.Commit
open Hcu.Gfx938 Hcu.Copy
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def program : List Nat := [{code}]
def capacity : Nat := {len(lanes)}
def requested : Nat := {nat(length)}
"""
    if failure is None:
        rows = ",\n  ".join("some " + trace(row) for row in lanes)
        body = f"""def certificate : List (Option Trace) := [
  {rows}]
theorem result : Verified program capacity requested :=
  reconstruct (sound program capacity requested (by decide) (by decide)
    certificate (by decide +kernel) (by decide +kernel))
"""
    else:
        body = f"""theorem notRoot : ¬ Root program capacity requested :=
  refute program capacity requested {nat(failure['index'])} {trace(failure)}
    (by decide) (by decide +kernel) (by decide +kernel)
theorem result : ¬ Verified program capacity requested := fun h => notRoot h.toRoot
"""
    return header + body + "#print axioms result\n"
