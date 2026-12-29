"""Runtime tests for the trusted base — the parts of `auth/` the
verifier never runs.

The trust model: `wrappers.hash_password`/`wrappers.mint_token` carry
specs that are *admitted* (named holes under `--allow-holes`), and their
contract bodies are stand-ins — the real implementations are plain
`def`s rebound at the bottom of `wrappers.py`. These tests exercise the
rebound implementations and the end-to-end protocol flow through them;
`uv run pyantt check auth/ --allow-holes` covers the verified side.

Passwords are `list[int]` code points — the `cp` helper does `str →
list[int]` at the runtime boundary (verified bodies can't iterate
`str`).
"""

import credentials
import policy
import sessions
import wrappers


def cp(s: str) -> list[int]:
    return [ord(c) for c in s]


POL = policy.PasswordPolicy(
    min_len=4, max_len=16, require_digit=True, require_upper=True,
    require_symbol=False,
)

LEN_ONLY = policy.PasswordPolicy(
    min_len=8, max_len=64, require_digit=False, require_upper=False,
    require_symbol=False,
)


# ---------------------------------------------------------------------
# Trusted wrappers — the admitted specs' runtime side
# ---------------------------------------------------------------------


def test_hash_password_deterministic():
    pw = cp("hunter2")
    assert wrappers.hash_password(pw) == wrappers.hash_password(pw)
    assert isinstance(wrappers.hash_password(pw), int)


def test_hash_password_distinct_passwords_differ():
    # Not a guarantee — just that the demo hash isn't constant.
    assert wrappers.hash_password(cp("aaaa")) != wrappers.hash_password(
        cp("aaab")
    )


def test_mint_token_is_int_and_fresh():
    t1 = wrappers.mint_token(100)
    t2 = wrappers.mint_token(100)
    assert isinstance(t1, int) and t1 >= 0
    assert t1 != t2  # same `now`, still fresh at runtime


# ---------------------------------------------------------------------
# Policy — pure, verified, but exercised end-to-end here
# ---------------------------------------------------------------------


def test_policy_accepts_good_password():
    assert policy.satisfies_policy(cp("Abcdefg1"), POL)


def test_policy_rejects_short():
    assert not policy.satisfies_policy(cp("Ab1"), POL)


def test_policy_rejects_missing_digit():
    assert not policy.satisfies_policy(cp("Abcdefgh"), POL)


def test_policy_rejects_missing_upper():
    assert not policy.satisfies_policy(cp("abcdefg1"), POL)


def test_policy_symbol_requirement():
    pol = policy.PasswordPolicy(
        min_len=4, max_len=16, require_digit=False, require_upper=False,
        require_symbol=True,
    )
    assert policy.satisfies_policy(cp("abc!"), pol)
    assert not policy.satisfies_policy(cp("abcd"), pol)


def test_policy_max_len():
    assert not policy.satisfies_policy(cp("A1" + "x" * 20), POL)


# ---------------------------------------------------------------------
# Register / login — the verified protocol, run for real
# ---------------------------------------------------------------------


def test_register_rejects_weak_password():
    ok, _ = credentials.register(7, cp("weak"), POL)
    assert not ok


def test_register_accept_stores_hash():
    pw = cp("Abcdefg1")
    ok, rec = credentials.register(7, pw, POL)
    assert ok
    assert rec.user_id == 7
    assert rec.pw_hash == wrappers.hash_password(pw)
    assert rec.failed_attempts == 0
    assert not rec.locked


def _registered(user=7):
    pw = cp("Abcdefg1")
    ok, rec = credentials.register(user, pw, POL)
    assert ok
    return rec, pw


def test_login_success():
    rec, pw = _registered()
    ok, rec2 = credentials.login(rec, pw, 3)
    assert ok
    assert rec2.failed_attempts == 0
    assert not rec2.locked


def test_login_miss_increments():
    rec, _ = _registered()
    ok, rec2 = credentials.login(rec, cp("Wrongpass1"), 3)
    assert not ok
    assert rec2.failed_attempts == 1
    assert not rec2.locked


def test_login_locks_at_max_attempts():
    rec, _ = _registered()
    ok, rec2 = credentials.login(rec, cp("Wrongpass1"), 2)
    assert not ok and rec2.failed_attempts == 1 and not rec2.locked
    ok, rec3 = credentials.login(rec2, cp("Wrongpass1"), 2)
    assert not ok and rec3.failed_attempts == 2 and rec3.locked


def test_login_locked_record_never_authenticates():
    locked = credentials.UserRecord(7, wrappers.hash_password(cp("x")), 5, True)
    ok, rec2 = credentials.login(locked, cp("x"), 3)
    assert not ok
    assert rec2 == locked  # unchanged: no counter bump while locked


def test_login_success_resets_counter():
    rec, pw = _registered()
    _, rec2 = credentials.login(rec, cp("Wrongpass1"), 3)
    assert rec2.failed_attempts == 1
    ok, rec3 = credentials.login(rec2, pw, 3)
    assert ok and rec3.failed_attempts == 0 and not rec3.locked


# ---------------------------------------------------------------------
# Sessions
# ---------------------------------------------------------------------


def test_issue_session_fields():
    rec, _ = _registered()
    s = sessions.issue_session(rec, now=1000, ttl=300)
    assert s.user_id == rec.user_id
    assert s.issued_at == 1000
    assert s.expires_at == 1300


def test_validate_session():
    rec, _ = _registered()
    s = sessions.issue_session(rec, now=1000, ttl=300)
    assert sessions.validate_session(s, s.token, now=1200)
    assert not sessions.validate_session(s, s.token + 1, now=1200)  # bad token
    assert not sessions.validate_session(s, s.token, now=1300)  # expired
    assert not sessions.validate_session(s, s.token, now=2000)


def test_login_and_session_end_to_end():
    rec, pw = _registered()
    ok, rec2, s = sessions.login_and_session(rec, pw, 3, now=1000, ttl=300)
    assert ok
    assert not rec2.locked
    assert sessions.validate_session(s, s.token, now=1100)


def test_login_and_session_failure_yields_no_valid_session():
    rec, _ = _registered()
    ok, rec2, _ = sessions.login_and_session(
        rec, cp("Wrongpass1"), 3, now=1000, ttl=300
    )
    assert not ok
    assert rec2.failed_attempts == 1
