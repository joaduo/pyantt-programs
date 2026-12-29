import sys
from pathlib import Path

# The `auth/` package is checked by pyantt with flat module names
# (`import wrappers`, `from credentials import …`), so tests put the
# package directory itself on sys.path — the same namespace the
# verifier sees.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "auth"))

import pyantt

# Contract-only names (`pa.len`, `pa.sum`, `pa.is_none`, …) are read
# from the AST by the checker and have no runtime placeholder — a
# module that names one in a decorator argument isn't importable as-is.
# Install the same `_Symbol` placeholders `pa.antt`/`pa.var` already are
# so the verified modules import for testing. (The decorators are
# no-ops at runtime; the real bodies underneath are what these tests
# exercise.)
_Sym = type(pyantt.var)
for _name in (
    "sum",
    "range",
    "is_none",
    "is_some",
    "some",
    "none",
    "abs",
    "min",
    "max",
    "old",
):
    if not hasattr(pyantt, _name):
        setattr(pyantt, _name, _Sym(f"pa.{_name}"))


def _dual_len(x):
    # `pa.len` doubles as `len` inside `pa.contract`'s own body — a bare
    # `_Symbol` placeholder would break the decorator itself.
    try:
        return len(x)
    except TypeError:
        return _Sym("pa.len")


if not hasattr(pyantt, "len"):
    pyantt.len = _dual_len
