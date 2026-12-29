<!-- project: pyantt-programs -->

# Auth library: verified protocol + trusted crypto wrappers

# Auth library: verified protocol logic + trusted crypto wrappers

> **Status: DONE** — `auth/` package (`wrappers`/`policy`/`credentials`/
> `sessions`) + `auth/auth_specs/` `auth` library; `uv run pyantt check
> auth/ --allow-holes` verifies all 25 generated decls + 11 lib decls
> with exactly 6 holes (2 wrapper spec proofs, 2 oracles, 2 hypothesis
> decls); `tests/` 20 runtime tests green; `docs/poc-auth.md` records
> the verdict and 8 upstream findings (incl. `rq`-under-`ite` has no
> path-prop feed; deep `⊎`-of-`⊎` exceeds grind's split depth).

## Goal

A small authentication library in `pyantt-programs` where the *protocol*
(register, login with lockout, session issue/validate) is genuinely
verified by pyantt, while the cryptographic core (password hashing,
token generation) is delegated to trusted `.antt` specs — the same
pattern landed for I/O in pyantt (`examples/io_specs`,
`docs/subset.md` "Trusted wrappers").

## Scope

Verified (pure subset, no trusted assumptions beyond the wrappers):

- `PasswordPolicy` — length bounds, required character classes over
  `str`/`list[int]` code points.
- `Credential` / `UserRecord` frozen-dataclass records: user id,
  password hash (as `int` — integer equality works in verified bodies,
  unlike list/str equality), failed-attempt counter, lockout state.
- `register` — validates policy, stores `hash_password(pw)` result.
- `login` — hashes the candidate via the trusted wrapper, compares
  ints, increments failures, locks after N attempts, resets on success.
- `Session` / `issue_session` / `validate_session` — token as an
  opaque int/record + `issued_at`/`expires_at` arithmetic on `int`.

Trusted (hand-written `.antt` specs, admitted via `pa.antt` /
`--allow-holes`, never proven — the implementation is plain Python the
verifier never runs):

- `hash_password(pw) -> int` — spec only (e.g. deterministic,
  collision-resistance stated as a hypothesis, NOT a real guarantee).
- `random_token() -> int` or `mint_token(user, now) -> Session` —
  freshness/uniqueness as trusted hypotheses.

## Honest labeling

This is a *protocol* verification demo, not real security: the hash is
not cryptographic, tokens are not unguessable. Docs and docstrings must
say so plainly — same trust model as Rattle's unconfined/IO contracts.

## Layout

- `src/auth/` (or flat modules per repo convention — check existing
  PoC layout first): `policy.py`, `credentials.py`, `sessions.py`,
  `wrappers.py` (the trusted-boundary Python), plus `auth_specs/`
  antt library skeleton modeled on pyantt's `examples/specs` +
  `examples/io_specs` (`Lib.antt` `pub mod` chain, `?`-holed oracle
  decls where needed).
- `docs/poc-auth.md` following the existing PoC doc style: what
  verifies, what's trusted, semantic deltas hit.
- Runtime pytest proving wrappers do real work (hash deterministic,
  sessions expire) — tests the trusted base, outside the verifier.

## Steps

1. Read `pyantt-programs` README + an existing PoC (`poc-banking`)
   for conventions; read pyantt `docs/subset.md` "Trusted wrappers"
   and `examples/io_specs` for the spec-lib pattern.
2. Spike: confirm a pyantt-programs module can `pa.antt`-reference a
   local antt lib and verify under `--allow-holes`/`--allow-axioms`.
3. Author `auth_specs` library + wrappers.
4. Implement policy → credentials/login → sessions, each with
   `@pa.contract` specs; iterate until `pyantt check` passes (strict
   where possible, `--allow-holes` only at trusted decls).
5. Demo script + runtime tests + `docs/poc-auth.md`.
6. `uv run pytest` green; note any new pyantt gaps discovered (file
   them, don't fix pyantt from this repo).

## Out of scope

- Real crypto (SHA/HMAC/PBKDF2) — needs bitwise ops the subset rejects;
  would be a pyantt expressiveness stage, not this plan.
- `with`/`try` desugaring, JWT, password reset flows, persistence.

