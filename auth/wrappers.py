"""Trusted crypto wrappers — the boundary between verified and believed.

Each function here is an ordinary `@pa.contract` whose `ensures` is a
proposition declared in the hand-written `auth_specs/` AnTT library and
whose spec proof is a named hole (`?trusted_*`), admitted under
`pyantt check --allow-holes`. The bodies are stand-ins the frontend can
lower; they are never executed. PyAnTT only lowers `@pa.contract`
bodies, so the real implementations live in plain `def`s at the bottom
of the module and are installed by rebinding — `tests/test_auth.py`
exercises them for real.

The trust boundary is the spec, not the body: a wrong spec would let
every caller verify anyway. Runtime callers must go through the module
attribute (`wrappers.hash_password(…)`) so the rebind below reaches
them — `from wrappers import hash_password` would bind the stand-in.

Passwords ride as `list[int]` (code points), not `str`, so the model
(`List ℤ` elements) and the runtime (ints) agree — `str` iterates as
one-character strings in Python but code-point `ℤ`s in the model.
"""

import pyantt as pa

v = pa.var


@pa.contract(
    ensures=pa.antt("auth_specs/src/crypto.antt", "hash_ok")(v.pw, v.result),
    tactics=pa.tactics(term="?trusted_hash_password"),
)
def hash_password(pw: list[int]) -> int:
    """TRUSTED wrapper — `hash_of pw`, an uninterpreted oracle.

    The spec says only "the result is whatever `hash_of` returns".
    Determinism comes free (an oracle is a function); collision-
    resistance is the separate `hash_injective_hyp` hole in the
    library — stated, never proven.
    """
    return 0


@pa.contract(
    requires=v.now >= 0,
    ensures=pa.antt("auth_specs/src/crypto.antt", "token_ok")(v.now, v.result),
    tactics=pa.tactics(term="?trusted_mint_token"),
)
def mint_token(now: int) -> int:
    """TRUSTED wrapper — `minted now`, an uninterpreted oracle.

    "Freshness/uniqueness" is the separate `minted_fresh_hyp` hole in
    the library: tokens are not unguessable here, the hypothesis is
    trusted vocabulary for callers that need it.
    """
    return 0


# ---------------------------------------------------------------------
# Real implementations — pyantt never lowers plain `def`s, so real
# (non-cryptographic, demo-grade) code lives here and is installed by
# rebinding. Runtime behavior is the trusted base: it is tested
# (tests/test_auth.py), not verified.
# ---------------------------------------------------------------------


def _hash_password_impl(pw: list[int]) -> int:
    """djb2-style mix over code points, mod 2**64. Deterministic and
    *not* cryptographic — the honest stand-in for `hash_of`."""
    h = 5381
    for c in pw:
        h = ((h << 5) + h + c) % (1 << 64)
    return h


def _mint_token_impl(now: int) -> int:
    """A fresh random token. Runtime uses `secrets`, but unguessability
    is a runtime property — the verified side knows only `minted`."""
    import secrets

    return secrets.randbits(63)


hash_password = _hash_password_impl
mint_token = _mint_token_impl
