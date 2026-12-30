"""Offline gfx938 inspection and generation of independently checked Lean terms."""


class Unsupported(ValueError):
    """The current model cannot conclude anything for this input."""
