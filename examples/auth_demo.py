"""Runtime demo — the `auth/` protocol over its real wrapper
implementations.

`uv run pyantt check auth/ --allow-holes` verifies the protocol
(policy, register/login lockout, session expiry) against the *admitted*
specs in `auth/auth_specs/`; this script runs the same code for real,
with `wrappers.hash_password`/`mint_token` rebound to the plain-Python
implementations at the bottom of `auth/wrappers.py` (djb2-style mixing
and `secrets.randbits` — demo-grade, not cryptographic: the verified
side knows only the `hash_of`/`minted` oracles).

Run: `uv run python examples/auth_demo.py`
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "auth"))

import pyantt

# Same placeholder shim as tests/conftest.py — contract-only `pa.*`
# names are AST-read and otherwise missing at import time.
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
    try:
        return len(x)
    except TypeError:
        return _Sym("pa.len")


if not hasattr(pyantt, "len"):
    pyantt.len = _dual_len

import credentials
import policy
import sessions
import wrappers


def cp(s: str) -> list[int]:
    return [ord(c) for c in s]


def main() -> None:
    pol = policy.PasswordPolicy(
        min_len=4, max_len=16,
        require_digit=True, require_upper=True, require_symbol=True,
    )

    ok, rec = credentials.register(7, cp("Blue-Rabbit9"), pol)
    print(f"register(Abc1-style pw)   -> ok={ok} rec={rec}")
    ok, _ = credentials.register(8, cp("nope"), pol)
    print(f"register(weak pw)         -> ok={ok}")

    rec, pw = rec, cp("Blue-Rabbit9")
    ok, rec = credentials.login(rec, cp("wrong"), 3)
    print(f"login(wrong pw)           -> ok={ok} fails={rec.failed_attempts}")
    ok, rec = credentials.login(rec, pw, 3)
    print(f"login(right pw)           -> ok={ok} fails={rec.failed_attempts}")

    for _ in range(2):
        ok, rec = credentials.login(rec, cp("wrong"), 2)
        print(f"login(wrong pw, max=2)    -> ok={ok} fails={rec.failed_attempts} locked={rec.locked}")

    ok, rec2 = credentials.login(rec, pw, 3)
    print(f"login(locked record)      -> ok={ok} fails={rec2.failed_attempts} locked={rec2.locked}")

    ok, rec, sess = sessions.login_and_session(rec, pw, 3, now=1000, ttl=300)
    print(f"login_and_session(locked) -> ok={ok}")

    rec = credentials.UserRecord(7, wrappers.hash_password(pw), 0, False)
    ok, rec, sess = sessions.login_and_session(rec, pw, 3, now=1000, ttl=300)
    print(f"login_and_session         -> ok={ok} sess={sess}")
    print(f"validate(token, now=1200) -> {sessions.validate_session(sess, sess.token, 1200)}")
    print(f"validate(token, now=1300) -> {sessions.validate_session(sess, sess.token, 1300)}  (expired)")
    print(f"validate(token+1, now)    -> {sessions.validate_session(sess, sess.token + 1, 1200)}  (bad token)")


if __name__ == "__main__":
    main()
