# PoC findings — verified auth protocol over trusted crypto wrappers

Companion to `auth/` — a four-module authentication package where the
*protocol* (password policy, register, login with lockout, session
issue/validate) is verified, while the cryptographic core
(`hash_password`, `mint_token`) is delegated to trusted `.antt` specs —
the same pattern as pyantt's `examples/io_demo.py` + `examples/io_specs`
(`docs/subset.md` "Trusted wrappers"). Verified with
`uv run pyantt check auth/ --allow-holes` on pyantt 0.3.1 (PyPI);
verdicts originally produced at commit `34c8026` and unchanged.

**Verdict: `policy.antt` 11/0, `credentials.antt` 5/0,
`sessions.antt` 7/0, `wrappers.antt` 2/0 — all 25 generated decls
admitted; the `auth` spec library 11/0. The trusted surface is exactly
6 holes** (`--allow-holes` admits them by signature; strict `check`
refuses): two in the generated project (`?trusted_hash_password`,
`?trusted_mint_token` — the wrappers' spec proofs) and four in
`auth/crypto.antt` (the `hash_of`/`minted` oracles plus the
`hash_injective_hyp`/`minted_fresh_hyp` hypothesis statements). Every
other decl — the counters' fold characterizations, the policy iff, the
lockout clauses, the session arithmetic — is proved for real.

## Honest labeling

This is a *protocol* verification demo, **not real security**. The hash
is not cryptographic, tokens are not unguessable, and nothing anywhere
proves the wrappers satisfy their specs — `--goals` shows the admitted
goals verbatim:

```
⊢ hash_ok pw (hash_password pw)   (unfolded: Path ℤ (of_nat 0) (hash_of pw))
⊢ token_ok now (mint_token now)   (unfolded: Path ℤ (of_nat 0) (minted now))
```

The admitted hole literally claims the *stand-in* body (`return 0`)
equals the oracle — a wrong spec that every caller verifies anyway.
That is the trust model (same as Rattle's unconfined I/O contracts):
the spec is the boundary, and the runtime side gets its own evidence
(`tests/test_auth.py` exercises the rebound implementations).

## What verifies

| decl | what it proves |
|---|---|
| `count_in_range` | `result ≡ range_count pw lo hi` — the `for`-fold connects to the library `foldr` via `count_in_range_n_fold` + `unfolds=` (`count_nl`/`newline_count` pattern) |
| `policy_holds` (@pa.spec) | `abbrev` proposition: length window + required classes present |
| `satisfies_policy` | **full iff**: `accept ⇒ policy_holds`, plus five shallow clauses — each failure mode (short / long / required-class-absent) forces `reject` |
| `register` | `ok ⇒` fresh unlocked `UserRecord` whose `pw_hash` is `hash_of pw`, and `policy_holds` really held (callee-`en` of `satisfies_policy` used cross-clause) |
| `login` | the whole lockout protocol: `locked ⇒ (false, rec)`; `success ⇒ hash_ok`; `match ⇒ reset + unlocked`; `miss ⇒ fails+1`; `miss + reaching bound ⇒ locked`; `miss + below ⇒ unlocked`; id/hash preserved |
| `issue_session` | owner/`issued_at`/`expires_at = now + ttl`, `expires_at > issued_at` (from `ttl ≥ 1`), `token_ok now token` |
| `validate_session` | iff: `ok ⇒ match ∧ unexpired`; token-miss or expiry each force `false` |
| `login_and_session` | composition: `ok ⇒` session for the user spanning `[now, now+ttl)` with `minted now`, `hash_ok` held, returned record unlocked; identity fields preserved |

## The trusted surface

`auth/wrappers.py` — contract stubs whose spec proofs are named holes
(`tactics=pa.tactics(term="?trusted_*")`), rebound at module bottom to
plain-Python implementations the verifier never parses. Runtime callers
must go through the module attribute (`wrappers.hash_password(…)`) so
the rebind reaches them — `from wrappers import …` would bind the stub.

`auth/auth_specs/` — the `auth` library (`antt-project.json` +
`src/{Lib,crypto,policy_lib}.antt`), mounted via `pa.antt`:

- `crypto.antt`: `hash_of`/`minted` oracle holes; `hash_ok`/`token_ok`/
  `hash_bad` prop abbreviations over them; `hash_injective_hyp`/
  `minted_fresh_hyp` — collision-resistance and freshness *stated as
  hypothesis holes, never proven* (nothing applies them; they show
  where a stronger spec surface would hang its assumptions).
- `policy_lib.antt`: pure vocabulary — `in_range`/`range_count` (the
  `foldr` step matching the frontend's lowering), `has_range`/
  `no_range`, `symbol_count` (`len − digit − upper − lower` counts)/
  `has_symbol`/`no_symbol`. Nothing holed here — every decl is a real
  definition.

## Semantic deltas hit (E14-style)

- **`str` as `List ℤ`** — passwords ride as `list[int]` code points
  throughout (`cp`/`ord` at the runtime boundary): `str` iterates as
  one-char strings in Python but `ℤ`s in the model (same constraint as
  `io_demo`).
- **No `Option` payload in bodies** — `register`/`login` return
  `tuple[bool, UserRecord]`, `login_and_session` a 3-tuple; the record/
  session slot on failure is a placeholder.
- **Record equality is contract-only… but `int` equality works in
  bodies** — `pw_hash` is `int` precisely so `h != rec.pw_hash` is a
  real body comparison (this was the plan's `int`-hash motivation and
  it pays off: `login` needs no trusted comparator).
- **No semantic-delta warnings fire** — no `//`/`%`/`/`/`raise`/`str`
  annotations anywhere.

## Upstream findings / gaps (filed, not fixed)

1. **Callee `rq` lets under `ite` paths get no path-condition feed.**
   `while`-loop sites emit `rq`/`en` in implication shape (`P → …`
   with `_bool_prop` path props); plain `call` sites emit
   `let rq : <requires> = first_of(omega, grind)` flat — the `if`-branch
   hypothesis that makes the requires provable never reaches the proof
   context. Concretely: `issue_session`'s natural fourth requires
   `not rec.locked` could never be discharged by
   `login_and_session` — `¬rec2.locked` only holds on the `ok` path, and
   the `ok ≡ true` path fact isn't in `rq5`'s context (it's derivable
   from `login`'s `en` plus the path, but the path isn't fed). The
   requires is dropped; the claim lands on `login_and_session`'s own
   ensures (`success ⇒ ¬locked`), which *can* case-split the body
   `cond`. This is a real hole in the callee-requires story — the same
   `_group_call_paths`/`_bool_prop` machinery `f_size_i` uses would
   close it.
2. **Deep `⊎`-of-`⊎` goals outlive `grind`'s case-split depth.**
   `satisfies_policy` originally stated `rejected ⇒ named failure` as
   one 5-way disjunction (and `login`'s "match ⇒ reset" needed the
   `hash_bad`-eliminating `⊎` descent for callers). Both hit "grind
   stopped at its own limit of depth for a case split" at the 12.8M
   step cap. Restating as *shallow per-mode clauses* (`premise ∨
   result ≡ false`, 2-3 `⊎` deep each) verifies in seconds — the total
   logical content is the same, but the checker can only spend depth
   per-clause. This is now the repo's standing advice for iff-ish Bool
   specs: one clause per failure mode, not one disjunction.
   Corollary: `rejected ⇒ ¬policy_holds` on `register` stays
   *unstatable* — its derivation needs `holds ⇒ accept` (the deep
   `¬holds ⊎ result` direction), so `register` carries soundness only.
3. **`Bool ≡ Prop` is not a statable clause** — `locked ≡ (fails+1 ≥
   max)` mixes `Bool` and `≤`-prop; stated as the two one-way `⊎`
   clauses instead.
4. **`std.List.length` vs `native.List.length`** — hand-written libs
   must import `length` from `native.List` (returns
   `Prim.Native.Nat.ℕ`, matching generated code); `std.List`'s returns
   `std.Nat.ℕ` and `of_nat` rejects it (TypeMismatch in the lib).
5. **`unfolds=` must not re-name `pa.antt` decls** — they're already
   auto-added to the `unfolding` line; naming one again is a `Scope`
   error ("named twice").
6. **Contract-only `pa.*` names have no runtime placeholders** —
   `pa.len`/`pa.sum`/`pa.is_none`/`pa.some`/`pa.old`/… are read from the
   AST and undefined on the module, so `import banking.account` (or any
   module naming them in a decorator arg) crashes at import.
   `tests/conftest.py` installs `_Symbol` placeholders; `pa.len`
   additionally doubles as `len` inside `pa.contract`'s own body, so it
   needs a real-`len`-or-symbol shim (a bare `_Symbol` breaks the
   decorator itself).
7. **`grind` chose-data note on `login_spec`** — `grind` discharged the
   spec by building an `inl`/`inr` data term for a `⊎` goal and antt
   notes the term "is data, where another term would mean something
   else". Kernel-admitted; cosmetic.
8. **`mint_token`'s `now ≥ 0` `rq` discharges cross-module** — the
   callee-requires feed works fine *through* trusted wrappers at
   ℤ-level (the banking ▸-feed bug is ℚ-specific): `issue_session`'s
   `𝟘 ≤ now` lands as `rq` inside `login_and_session_spec`'s
   let-script.

## Layout

- `auth/wrappers.py` — trusted boundary (stub bodies + rebound impls).
- `auth/policy.py` — `PasswordPolicy`, `count_in_range`,
  `policy_holds`, `satisfies_policy`.
- `auth/credentials.py` — `UserRecord`, `register`, `login`.
- `auth/sessions.py` — `Session`, `issue_session`, `validate_session`,
  `login_and_session`.
- `auth/auth_specs/` — the `auth` AnTT library (`crypto.antt` oracles +
  hypotheses; `policy_lib.antt` pure vocabulary). `auth/auth_specs/lib`
  is a machine-local symlink into the bundled AnTT home
  (`_ensure_lib_mounts`), gitignored.
- `tests/test_auth.py` — runtime suite for the trusted base (20 tests).
- `examples/auth_demo.py` — `uv run python examples/auth_demo.py`.

## Reproduce

```sh
uv run pyantt check auth/ --allow-holes           # 25 decls, 2 admitted holes
uv run pyantt check auth/ --allow-holes --goals   # prints the trusted surface
uv run pyantt check auth/                         # strict: refuses the holes —
                                                  # the wrapper specs are rejected and
                                                  # their dependents (register/login/
                                                  # issue_session/login_and_session)
                                                  # get DependsOnUnadmitted; the pure
                                                  # decls still verify
uv run pytest tests/ -q                           # 20 runtime tests
uv run python examples/auth_demo.py               # end-to-end demo

# inspection iteration:
uv run pyantt emit auth/ -o /tmp/auth-out
uv run pyantt check --project /tmp/auth-out --allow-holes
```
