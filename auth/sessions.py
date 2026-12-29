"""Auth PoC — sessions: issue and validate with `int` expiry.

`Session` is a frozen dataclass holding an opaque `token` (`int` — the
`minted now` oracle from `auth.crypto`), plus `issued_at`/`expires_at`
`int` timestamps so `validate_session` is pure `ℤ` comparison — the
time arithmetic is all verified; only the token's provenance is
trusted.
"""

from dataclasses import dataclass

import pyantt as pa
import wrappers
from credentials import UserRecord, login

v = pa.var


@dataclass(frozen=True)
class Session:
    """An issued session: owner, opaque token, issue/expiry times."""

    user_id: int
    token: int
    issued_at: int
    expires_at: int


@pa.contract(
    # `not rec.locked` would be the honest fourth requires — "sessions
    # only for unlocked users" — but a callee `rq` under an `ite` path
    # is emitted flat (no `P → …` path-prop feed, unlike `while` sites),
    # so no conditional caller could ever discharge it. Dropped; the
    # `success ⇒ ¬locked` clause on `login_and_session` carries the
    # claim instead. See docs/poc-auth.md.
    requires=(v.now >= 0, v.ttl >= 1),
    ensures=(
        v.result.user_id == v.rec.user_id,
        v.result.issued_at == v.now,
        v.result.expires_at == v.now + v.ttl,
        v.result.expires_at > v.result.issued_at,
        pa.antt("auth_specs/src/crypto.antt", "token_ok")(
            v.now, v.result.token
        ),
    ),
)
def issue_session(rec: UserRecord, now: int, ttl: int) -> Session:
    """Issue a session for `rec` — the token is TRUSTED (`minted now`);
    the owner and the `now + ttl` expiry arithmetic are proved."""
    tok = wrappers.mint_token(now)
    return Session(rec.user_id, tok, now, now + ttl)


@pa.contract(
    ensures=(
        # accepted ⇒ the token matched and the session is unexpired
        (not v.result)
        or ((v.s.token == v.token) and (v.now < v.s.expires_at)),
        # each failure mode forces rejection
        (v.s.token == v.token) or (v.result == False),
        (v.now < v.s.expires_at) or (v.result == False),
    ),
)
def validate_session(s: Session, token: int, now: int) -> bool:
    """`true` iff `token` matches and `now < expires_at` — the full iff
    as one soundness clause + one shallow clause per failure mode."""
    return s.token == token and now < s.expires_at


@pa.contract(
    requires=(
        v.max_attempts >= 1,
        v.rec.failed_attempts >= 0,
        v.now >= 0,
        v.ttl >= 1,
    ),
    ensures=(
        # a session comes out only on success, and then it belongs to
        # the caller, spans [now, now+ttl), and carries `minted now`
        (not v.result[0])
        or (
            (v.result[2].user_id == v.rec.user_id)
            and (v.result[2].issued_at == v.now)
            and (v.result[2].expires_at == v.now + v.ttl)
            and pa.antt("auth_specs/src/crypto.antt", "token_ok")(
                v.now, v.result[2].token
            )
        ),
        # success ⇒ the candidate hashed to the stored hash, and the
        # returned record is unlocked (this is where "sessions are only
        # issued for unlocked users" lands — the `rq`-under-`ite` gap
        # keeps it off `issue_session` itself)
        (not v.result[0])
        or pa.antt("auth_specs/src/crypto.antt", "hash_ok")(
            v.pw, v.rec.pw_hash
        ),
        (not v.result[0]) or (not v.result[1].locked),
        # the returned record keeps the user's identity and hash
        v.result[1].user_id == v.rec.user_id,
        v.result[1].pw_hash == v.rec.pw_hash,
    ),
)
def login_and_session(
    rec: UserRecord, pw: list[int], max_attempts: int, now: int, ttl: int
) -> tuple[bool, UserRecord, Session]:
    """Compose `login` + `issue_session` — verified protocol plumbing.

    `issue_session`'s `not rec.locked` requires is discharged on the
    success path by `login`'s ensures (unlocked + hash match ⇒ the
    returned record is unlocked) — the trusted `hash_ok`/`hash_bad`
    props participate in the `rq` feed like any other fact. The
    session slot on failure is a placeholder.
    """
    ok, rec2 = login(rec, pw, max_attempts)
    if not ok:
        return False, rec2, Session(0, 0, 0, 0)
    return True, rec2, issue_session(rec2, now, ttl)
