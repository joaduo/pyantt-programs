# PoC findings — verified banking (Fraction money)

Companion to `banking/` — a two-module package exercising
`Fraction` (`native.Rat`, E12), frozen-dataclass records (E7),
cross-module contracts (E8), bounded quantifiers (E4), the
`@pa.lemma(proof=…)` external-decl channel (E3), and semantic-delta
warnings (E14). Verified with `uv run pyantt check banking/` (pyantt is
the editable path dep at `../pyantt-stable`).

**Verdict: fully green — 42 declarations admitted, 0 rejected
(`account.antt` 16, `ledger.antt` 26), plus 3 hand-proved decls in
`banking/specs/src/rat.antt`; `verified 18 function(s)`.** Every spec
closes — including `withdraw`'s balance-floor invariant, `transfer`'s
conservation of funds, and `pay`'s two-leg specs — but the rational-
order goals needed an external `.antt` lemma library: they are *true*
goals the generated cascade structurally cannot close (below).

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
| `pay` | cross-module call sites: withdraw `amount + fee`, deposit `amount`; both legs `solvent` via the same `rat_*` decls |
| `share` | `total / parts` — total division, warning documented |

## The headline finding: `rle` goals are cascade-invisible

`solvent a` is `a.balance ≥ 0` — an `rle` prop (`◌≤◌` on ℚ). None of
the default tactics can *construct* one:

- **`omega` refuses the whole goal** — any goal containing a ℚ `≡` or
  `rle` conjunct is "a path with ends in ℚ, not between native
  numbers"; it reads `rle` *hypotheses* not at all.
- **`grind` can't instantiate** `add_mono`/`≤_trans` — the witness
  (`neg a`) must be invented; `search` can't split `×` goals either.
- **`tactics=` only replaces the final `first_of` list** — and even a
  hand-written applied term (`add_mono a b (neg a) h`) fails because
  `rle` isn't on the generated `unfolding` line, so `≡`-congruence
  never propagates into the `≤`-prop. The `unfolding` line itself is
  not extendable from Python.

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
   reconcile the two zero spellings; `computes` is nameable in
   `.antt` but not in generated `unfolding` lines.

### `specs/` setup quirk (worth fixing upstream)

`examples/specs/` and `poc/specs/` in the pyantt checkout mount
`"std": "lib"` — a directory that **doesn't exist in the checkout**, so
both shipped examples fail to check on this machine. The working
pattern (from `test_e2e.py`) mounts absolute paths into
`~/.local/share/pyantt/lib`. `banking/specs/` uses a relative `lib`
symlink (`../../../../.local/share/pyantt/lib`) — works, keeps the
repo free of user paths, but it's an unmerged upstream assumption
rather than a documented convention.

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
  generated `scale_loop_1_e1_length` induction with a `(λ x. refl)`
  argument — the shadow-`E` names *are* nameable from `tactics=` text.

## Semantic-delta warnings fired (E14)

- `str` as `List ℤ` — `account.py:27` (field), `:95` (param). The
  `currency` field is contract-compareable only.
- `raise → none` — `account.py:161,163` (`try_withdraw`): both failure
  branches collapse to `none`; the model can't distinguish "frozen"
  from "insufficient funds".
- Fraction `/` total — `ledger.py:122` (`share`): `x / 0` computes
  junk `𝟘`; a `parts != 0` requires would suppress it.

## Load-bearing boilerplate found

`pay`'s requires carries `v.amount + v.fee >= 0` *and* `v.amount >= 0`,
`v.fee >= 0` — the `rq` let-subgoals at call sites always run the
default cascade, which can't derive `𝟘 ≤ a + f` from `𝟘 ≤ a`, `𝟘 ≤ f`
(same `add_mono`-instantiation gap). Callers must pre-state every
`rle` clause shape a callee will ask for. This is a usability tax:
semantically redundant, structurally mandatory.

## Ensures must match the body syntactically

`pay` first stated `result[0].balance == src.balance - amount - fee`;
rejected. Restated `src.balance - (amount + fee)` — the body's
`withdraw(src, amount + fee)` instantiates the callee's ensures at
`s.b − (a+f)`, and `≡`-congruence needs the identical term shape.
Commutative/associative reshuffling is *not* free.

## Inexpressible (kept as comments in `ledger.py`)

- **`net_flow`/`post_all` — summing a `list[Fraction]`**: `for x in xs`
  accumulators are `int`/list-sorted only; a `Fraction` accumulator is
  rejected outright. No `while` rescue — no body-level `xs[i]` exists.
  The plan's "statement sum equals final balance" is doubly dead: the
  sum isn't computable, and even where a loop total *is* computed it's
  an unnamed generated shadow `E`, unstatable from contract position.
- **`frozen_count` — conditional `int` delta**: `if` inside a
  `for x in xs` may only guard appends, not integer increments.

## Concrete gaps exposed (ordered by leverage)

1. **`rle` reasoning in the cascade** — a `rat`-aware `omega`
   (`≤_prop`/`≡` on ℚ to LIA over numerator·denominator) or
   `grind`-visible `add_mono`/`≤_trans` instances would retire the
   entire external-lib workaround for linear rational goals.
2. **`unfolding` extension from Python** — `pa.tactics` or a
   `pa.unfolds(...)` channel that can name `computes`/decl-level
   unfoldables would let `tactics=` term-proofs close `rle` goals
   without a `specs/` project at all.
3. **Rational accumulator sorts in `for x in xs`** — `E`-folds over ℚ
   are representable (shadow decls already abstract over the delta);
   unlocks `net_flow`, `post_all`, statement reconstruction.
4. **Callee-requires normalization** — `rq` subgoals could retry with
   the caller's lemma entries (they're module-scoped already) instead
   of a fixed cascade; would delete the `a + f ≥ 0` boilerplate.
5. **`ensures` up-to-congruence checking** — β/ι-normalize both sides
   before the `≡`-congruence test; would make
   `s.b − a − f ≡ s.b − (a+f)` free.
6. **`examples/specs`/`poc/specs` mount fix** — ship the `lib` mount or
   resolve `lib` relative to the bundled `pyantt` home.

## Reproduce

```sh
uv run pyantt check banking/
# banking/specs/src/rat.antt: 3 decls admitted
# src/account.antt: 16 decls, src/ledger.antt: 26 decls — all admitted
# verified 18 function(s)

# manual-proof iteration (re-emit wipes src/*.antt):
uv run pyantt emit banking/ -o /tmp/bank-out
# hand-edit /tmp/bank-out/src/*.antt, then:
uv run pyantt check --project /tmp/bank-out
```
