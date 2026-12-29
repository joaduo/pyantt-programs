# PoC findings — verified banking (Fraction money)

Companion to `banking/` — a two-module package exercising
`Fraction` (`native.Rat`, E12), frozen-dataclass records (E7),
cross-module contracts (E8), bounded quantifiers (E4), the
`@pa.lemma(proof=…)` external-decl channel (E3), and semantic-delta
warnings (E14). Verified with `uv run pyantt check banking/` (pyantt is
the editable path dep at `../pyantt-stable`).

**Verdict: fully green — 49 declarations admitted, 0 rejected
(`account.antt` 16, `ledger.antt` 30, `banking/specs/src/rat.antt` 3);
`verified 19 function(s)`.** Every spec closes — including
`withdraw`'s balance-floor invariant, `transfer`'s conservation of
funds, and `pay`'s two-leg specs. The rational-order goals still lean
on the external `.antt` lemma decls (below), but since stage-E those
proofs are *expressible from Python* (`unfolds=` + `tactics=term=`);
the `specs/` project remains the cleaner packaging.

## What verifies end-to-end

| decl | what it proves |
|---|---|
| `open_account` | all four ensures refl-level |
| `deposit` | balance `+ amount`; `solvent` via `rat_add_nonneg` |
| `withdraw` | balance `− amount`; `solvent` via `rat_sub_nonneg` |
| `try_withdraw` | `Option` contract (`is_none ∨ result ≡ some …`) — `raise → none` |
| `transfer` | composes `withdraw`+`deposit` specs; per-leg balances, currencies, `solvent` on both legs, **conservation** `r0.b + r1.b ≡ s.b + d.b` via `rat_move_cons` |
| `total_funds`, `count` | refl-level `≡` |
| `scale` | `len` preserved under a pointwise `t * factor` map — `E_length` induction applied via `tactics=` |
| `deposits_only` | filter body verifies; `all(t ≥ 0)` requires (E4) |
| `net_flow` | **`Fraction` accumulator over `for t in txns`** — sort-generic folds; verifies trivially, the Σ-spec stays unstatable (below) |
| `pay` | cross-module call sites: withdraw `amount + fee`, deposit `amount`; both legs `solvent` via the same `rat_*` decls — and the `𝟘 ≤ amount+fee` callee requires now closes inside the `rq` cascade (lemma entries), no caller boilerplate |
| `share` | `total / parts` — total division, warning documented |

## The headline finding: `rle` goals are cascade-invisible

`solvent a` is `a.balance ≥ 0` — an `rle` prop (`◌≤◌` on ℚ). None of
the default tactics can *construct* one:

- **`omega` refuses the whole goal** — any goal containing a ℚ `≡` or
  `rle` conjunct is "a path with ends in ℚ, not between native
  numbers"; it reads `rle` *hypotheses* not at all.
- **`grind` can't instantiate** `add_mono`/`≤_trans` — the witness
  (`neg a`) must be invented; `search` can't split `×` goals either.
- **`tactics=` only replaces the final `first_of` list** — which
  admits tactic calls only, so a raw `subst`-chain term needs
  `pa.tactics(term=…)` (stage-E addition). The matching `unfolds=`
  channel (`pa.unfolds("native.Rat.computes")`) extends the spec's
  `unfolding` line, letting `≡`-congruence propagate into the
  `≤`-prop under `computes` — the two together make the `rat_*`
  proofs below expressible inline, without a `specs/` project.

Consequence: the `rle`-reasoning kernels were hand-proved in
`banking/specs/src/rat.antt` and registered through
`@pa.lemma(proof="specs/src/rat.antt#…")` — the *designed* escape
hatch, since `proof=` decls join every generated proof's tactic list
as always-on entries. Three lemmas carry all the rational work:

- `rat_sub_nonneg : a ≤ b → of_int 𝟘 ≤ b − a` — one `subst` through
  `add-neg` over `add_mono`.
- `rat_add_nonneg : 𝟘 ≤ a → 𝟘 ≤ b → 𝟘 ≤ a + b` — `≤_trans` + `subst`.
- `rat_move_cons : (s − a) + (d + a) ≡ s + d` — an `add_assoc`/
  `add_comm`/`add-neg`/`add-zero` chain with `ap` congruence steps.

Two tricks make the consumer side zero-effort:

1. **Codomains are spelled `of_int 𝟘`** — the *generated* spelling of
   `Fraction(0)`/`≥ 0` — so lemma instances match `solvent`-goals
   textually; no unfolding needed at the use site.
2. **`unfolding computes`** on each lemma — the proofs need `of_int`,
   `◌//◌`, `fraction`, `up`, `down`, `of_nat` *all* unfolded to
   reconcile the two zero spellings. Stage-E's `unfolds=` carries this
   into generated `unfolding` lines, so the same shape works as an
   inline `pa.tactics(term=…)` proof.

### `specs/` setup quirk (resolved upstream)

`examples/specs/` and `poc/specs/` mount `"std": "lib"` relative to a
generated project that has no `lib` dir. Stage-E's
`_ensure_lib_mounts` auto-symlinks a missing relative mount into the
AnTT home, and mounts unify across the project graph anyway — the
relative `lib` symlink `banking/specs/` ships is harmless now rather
than load-bearing.

## Features that carried the load

- **Records (E7)**: `Account` as a nominal `record`; field projections
  and `record {…}` literals make `solvent`/`currency` clauses trivial.
- **Cross-module (E8)**: `ledger.pay`'s call sites generate `rq`
  let-subgoals for `withdraw`/`deposit` requires and consume their
  `en` facts — the composition is real, and callee specs fire across
  the module boundary.
- **`proof=` lemmas (E3)**: the only way `rle` goals close — the
  external channel isn't optional here, it's the whole story.
- **`tactics=`**: `scale`'s `len`-preservation proof applies the
  generated `scale_t_length` fold induction with a `(λ x. refl)`
  argument — the shadow-`E` names *are* nameable from `tactics=` text.

## Semantic-delta warnings fired (E14)

- `str` as `List ℤ` — `account.py:27` (field), `:95` (param). The
  `currency` field is contract-compareable only.
- `raise → none` — `account.py:161,163` (`try_withdraw`): both failure
  branches collapse to `none`; the model can't distinguish "frozen"
  from "insufficient funds".
- Fraction `/` total — `ledger.py:122` (`share`): `x / 0` computes
  junk `𝟘`; a `parts != 0` requires would suppress it.

## Load-bearing boilerplate (retired)

`pay` used to carry `v.amount + v.fee >= 0` beside `v.amount >= 0`,
`v.fee >= 0` — the `rq` let-subgoals at call sites ran a fixed default
cascade that couldn't derive `𝟘 ≤ a + f`. `rq` subgoals now list the
module's lemma entries, so `add_nonneg` closes it inside the cascade
and the redundant clause is deleted.

## Ensures must match the body syntactically

`pay` first stated `result[0].balance == src.balance - amount - fee`;
rejected. Restated `src.balance - (amount + fee)` — the body's
`withdraw(src, amount + fee)` instantiates the callee's ensures at
`s.b − (a+f)`, and `≡`-congruence needs the identical term shape.
Commutative/associative reshuffling is *not* free.

## Inexpressible (kept as comments in `ledger.py`)

- **`post_all`'s spec — Σ over a `list[Fraction]`**: `net_flow` itself
  now computes (sort-generic folds), and `post_all` would lower the
  same way — but "statement sum equals final balance" still can't be
  *stated*: the loop total is an unnamed generated shadow `E`, and no
  `Σ`/`sum` prim exists to name from contract position.
- **`frozen_count` — conditional `int` delta**: `if` inside a
  `for x in xs` may only guard appends, not integer increments.

## Concrete gaps (status after stage-E)

Landed:

- ~~2. `unfolding` extension from Python~~ — `unfolds=`/`pa.unfolds`
  plus `pa.tactics(term=…)` for raw proof terms; `subst`/`ap`/`∙` and
  the `rat_*` lemma names are importable from tactic/term text.
- ~~3. Rational accumulator sorts in `for x in xs`~~ — sort-generic
  folds landed (stage-C); `net_flow` computes live above. What remains
  is the *spec* side: no `Σ`/shadow-`E` name from contract position.
- ~~4. Callee-requires normalization~~ — `rq` subgoals list lemma
  entries; `pay`'s `a + f ≥ 0` boilerplate is deleted.
- ~~6. `examples/specs`/`poc/specs` mount fix~~ — `_ensure_lib_mounts`
  auto-repairs missing relative mounts; graph-wide mount unification
  made it benign anyway.

Still open (follow-up plans in pyantt `.plans/`):

1. **`rle` reasoning in the cascade** — a `rat`-aware `omega`
   (`≤_prop`/`≡` on ℚ to LIA over numerator·denominator) or
   `grind`-visible `add_mono`/`≤_trans` instances would retire the
   entire external-lib workaround for linear rational goals.
5. **`ensures` up-to-congruence checking** — β/ι-normalize both sides
   before the `≡`-congruence test; would make
   `s.b − a − f ≡ s.b − (a+f)` free.
7. **Naming fold results in contracts** — a `sum`-prim or shadow-`E`
   binding so `result ≡ acc.balance + Σtxns` is statable.

## Reproduce

```sh
uv run pyantt check banking/
# banking/specs/src/rat.antt: 3 decls admitted
# src/account.antt: 16 decls, src/ledger.antt: 30 decls — all admitted
# verified 19 function(s)

# manual-proof iteration (re-emit wipes src/*.antt):
uv run pyantt emit banking/ -o /tmp/bank-out
# hand-edit /tmp/bank-out/src/*.antt, then:
uv run pyantt check --project /tmp/bank-out
```
