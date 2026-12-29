"""Auth PoC — credentials: the `UserRecord` and register/login.

`UserRecord` is a frozen dataclass (an AnTT `record`): the password
hash rides as `int` because integer `==`/`!=` work in verified bodies
where `list`/`str` equality is contract-only — `login` can *compare*
`h != rec.pw_hash` for real. `register`/`login` return
`tuple[bool, UserRecord]`: `ok` stands in for `Option` (bodies can't
extract an `Option` payload) and the record slot on failure is a
placeholder.

`wrappers.` is imported as a module and called by attribute so the
runtime rebind in `wrappers.py` reaches these callers — a
`from wrappers import hash_password` would bind the stand-in stub.

The crypto inside is TRUSTED (`hash_ok`/`hash_bad` are `auth.crypto`
props over the `hash_of` oracle); everything else — policy validation,
the lockout counter, the reset-on-success — is proved for real.
"""

from dataclasses import dataclass

import pyantt as pa
import wrappers
from policy import PasswordPolicy, policy_holds, satisfies_policy

v = pa.var


@dataclass(frozen=True)
class UserRecord:
    """A stored user: id, password hash (`int`), failure counter,
    lockout flag."""

    user_id: int
    pw_hash: int
    failed_attempts: int
    locked: bool


@pa.contract(
    requires=(v.pol.min_len >= 0, v.pol.min_len <= v.pol.max_len),
    ensures=(
        # accepted ⇒ a fresh unlocked record holding `hash_of pw`, and
        # the password really did satisfy the policy
        (not v.result[0])
        or (
            (v.result[1].user_id == v.user_id)
            and (v.result[1].failed_attempts == 0)
            and (not v.result[1].locked)
            and pa.antt("auth_specs/src/crypto.antt", "hash_ok")(
                v.pw, v.result[1].pw_hash
            )
            and policy_holds(v.pol, v.pw)
        ),
    ),
)
def register(
    user_id: int, pw: list[int], pol: PasswordPolicy
) -> tuple[bool, UserRecord]:
    """Register — `(ok, record)`.

    Soundness direction only: `satisfies_policy`'s spec implies
    `policy fails ⇒ reject` (each failure mode forces `False`) and
    `accept ⇒ policy_holds`, but not `reject ⇒ policy failed` — that
    direction is the deep-`⊎` goal `grind`'s case-split depth can't
    reach (see docs/poc-auth.md), so `¬policy_holds` on the rejected
    branch isn't derivable from `en` and is left unstated.
    """
    if not satisfies_policy(pw, pol):
        return False, UserRecord(0, 0, 0, True)
    h = wrappers.hash_password(pw)
    return True, UserRecord(user_id, h, 0, False)


@pa.contract(
    requires=(v.max_attempts >= 1, v.rec.failed_attempts >= 0),
    ensures=(
        # a locked record never authenticates and never changes
        (not v.rec.locked)
        or ((not v.result[0]) and (v.result[1] == v.rec)),
        # success ⇒ the candidate hashed to the stored hash
        (not v.result[0])
        or pa.antt("auth_specs/src/crypto.antt", "hash_ok")(
            v.pw, v.rec.pw_hash
        ),
        # unlocked + match ⇒ success and a reset, unlocked record
        v.rec.locked
        or pa.antt("auth_specs/src/crypto.antt", "hash_bad")(
            v.pw, v.rec.pw_hash
        )
        or (
            v.result[0]
            and (v.result[1].failed_attempts == 0)
            and (not v.result[1].locked)
        ),
        # … and the two halves of that again, shallow — a caller's `rq`
        # (e.g. `issue_session`'s `not locked`) extracts them without
        # descending the `⊎` above, which outlives `grind`'s case-split
        # depth once `hash_bad` has to be eliminated through `hash_ok`
        (not v.result[0]) or (v.result[1].failed_attempts == 0),
        (not v.result[0]) or (not v.result[1].locked),
        # unlocked + miss ⇒ failure with the counter incremented
        v.rec.locked
        or pa.antt("auth_specs/src/crypto.antt", "hash_ok")(
            v.pw, v.rec.pw_hash
        )
        or (
            (not v.result[0])
            and (v.result[1].failed_attempts == v.rec.failed_attempts + 1)
        ),
        # unlocked + miss + counter reaching the bound ⇒ locked
        v.rec.locked
        or pa.antt("auth_specs/src/crypto.antt", "hash_ok")(
            v.pw, v.rec.pw_hash
        )
        or (v.rec.failed_attempts + 1 < v.max_attempts)
        or v.result[1].locked,
        # unlocked + miss + counter below the bound ⇒ still unlocked
        v.rec.locked
        or pa.antt("auth_specs/src/crypto.antt", "hash_ok")(
            v.pw, v.rec.pw_hash
        )
        or (v.rec.failed_attempts + 1 >= v.max_attempts)
        or (not v.result[1].locked),
        # identity fields never change
        v.result[1].user_id == v.rec.user_id,
        v.result[1].pw_hash == v.rec.pw_hash,
    ),
)
def login(
    rec: UserRecord, pw: list[int], max_attempts: int
) -> tuple[bool, UserRecord]:
    """Login — `(ok, record')`. `max_attempts` is the lockout bound:
    the record locks when `failed_attempts` *reaches* it.

    The two `hash_ok`/`hash_bad` props are the trusted boundary; the
    Bool `≡`-valued `locked` flag can't sit in a `Prop` clause, so
    "locks exactly at the bound" is stated as the two one-way clauses
    above rather than `locked ≡ (fails+1 ≥ max)`.
    """
    if rec.locked:
        return False, rec
    h = wrappers.hash_password(pw)
    if h != rec.pw_hash:
        fails = rec.failed_attempts + 1
        return (
            False,
            UserRecord(rec.user_id, rec.pw_hash, fails, fails >= max_attempts),
        )
    return True, UserRecord(rec.user_id, rec.pw_hash, 0, False)
