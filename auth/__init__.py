"""Verified authentication PoC — protocol logic over trusted crypto.

Modules:
- `policy`      — `PasswordPolicy` and code-point class counting.
- `credentials` — `UserRecord`, `register`, `login` with lockout.
- `sessions`    — `Session` issue/validate with expiry arithmetic.
- `wrappers`    — the trusted boundary: `hash_password`, `mint_token`.

The protocol verifies; the crypto is trusted. `wrappers`' contract
functions carry specs declared in the hand-written `auth_specs/` AnTT
library (`pa.antt` escape hatch) whose proofs are named holes —
`uv run pyantt check auth/ --allow-holes` admits them by signature.
This is a *protocol* verification demo, not real security: the hash is
not cryptographic and tokens are not unguessable — nothing anywhere
proves the wrappers satisfy their specs. Findings are documented in
`docs/poc-auth.md`.
"""
