# PoC findings — verified banking (Fraction money)

Companion to `banking/` — a two-module package exercising
`Fraction` (`native.Rat`, E12), frozen-dataclass records (E7),
cross-module contracts (E8), bounded quantifiers (E4), fold
aggregates via `pa.sum` (stage G), and semantic-delta warnings
(E14). Verified with `uv run pyantt check banking/`; pyantt is the
editable path dep and the verdicts below were produced at pyantt
commit `34c8026` (post-stages-A–G).

**Verdict: `account.antt` 13 admitted / 1 rejected,
`ledger.antt` 36 admitted / 1 rejected** — the two rejections
(`transfer_spec`, `pay_spec`) are one upstream emission bug in the
`with ℚ_algebra` callee-requires feed (below), not missing lemmas.
**All manual proof scaffolding is retired**: no `@pa.lemma(proof=…)`,
no `tactics=`, and `banking/specs/` is deleted — stage F's rational
channel closes every `rle`/`≡`-on-ℚ goal directly from the requires
feed.

## What verifies end-to-end

| decl | what it proves |
|---|---|
| `open_account` | all four ensures refl-level |
| `deposit` | balance `+ amount`; `solvent` — the ℚ-channel `lin` derives `𝟘 ≤ a+b` from the `𝟘 ≤ b`, `𝟘 ≤ a` requires feed |
| `withdraw` | balance `− amount`; `solvent` — `lin` derives `𝟘 ≤ b−a` from `a ≤ b` |
| `try_withdraw` | `Option` contract (`is_none ∨ result ≡ some …`) — `raise → none` |
| `total_funds`, `count` | refl-level `≡` / closed-form `int` delta |
| `scale` | `len` preserved under a pointwise `t * factor` map — the spec's let-script now instantiates `scale_t_length`'s `∀x. len d ≡ 𝟙` premise itself (`λ _a. grind (linear, lengths)`); the `tactics=` application this needed is retired |
| `deposits_only` | `len result ≤ len txns` — verifies via `deposits_only_t_lenle`, a generated spine induction the earlier subset didn't emit |
| `net_flow` | **`result ≡ pa.sum txns`** — `Fraction` accumulator over `for t in txns`; `pa.sum` (stage G) names the aggregate and the generated `net_flow_total_fold_char` fold characterization closes it |
| `post_all` | `result.balance ≡ acc.balance + pa.sum txns` — verified in the sum-from-`0` body shape (see below) |
| `transfer` | body composes `withdraw`+`deposit`; `transfer_spec` **rejected** at a callee-requires `rq` step — the bug below |
| `pay` | cross-module call sites; `pay_spec` **rejected** — same bug |

## Retired scaffolding (what stage F/G replaced)

Pre-stage-F, every `rle` goal needed a hand-proved `.antt` lemma
registered through `@pa.lemma(proof="specs/src/rat.antt#…")` —
three decls carried all the rational work:

- `rat_sub_nonneg` (`a ≤ b → 𝟘 ≤ b − a`) — now a `lin` consequence
  of the requires feed in `withdraw`'s spec.
- `rat_add_nonneg` (`𝟘 ≤ a → 𝟘 ≤ b → 𝟘 ≤ a+b`) — same, in `deposit`.
- `rat_move_cons` (`(s−a)+(d+a) ≡ s+d`) — now a `to_≡ (lin …)`
  conjunct proof inside `transfer`'s ensures.

Also retired:

- `pay`'s caller boilerplate `v.amount + v.fee >= 0`: the generated
  `rq` `with`-term derives `𝟘 ≤ a+f` from the fed `𝟘 ≤ a` / `𝟘 ≤ f`
  hypotheses by `lin`.
- `scale`'s `tactics=` override applying `scale_t_length` by hand —
  the generated let-script does it.
- `banking/specs/` (the whole `rat.antt` side-project) — deleted;
  nothing references it.

## `pa.sum` — aggregates are now nameable

`net_flow`'s spec `result ≡ pa.sum txns` is the headline: `pa.sum`
maps a `list[Fraction]` to `foldl radd 𝟘 xs`, and the backend emits a
`*_fold_char` characterization equating the loop's `foldl` shadow to
`pa.sum txns` — the goal closes by congruence.

`post_all` verifies in the *sum-from-`0`* shape: the body computes
`net = Σtxns` then returns `Account(acc.balance + net, …)`, so the
`pa.sum` identity applies verbatim. The alternative seeded-fold shape

```python
bal = acc.balance
for t in txns:
    bal += t
return Account(bal, acc.currency, acc.frozen)
```

keeps its goal off the `pa.sum` channel — the accumulator is an
`lfold` shadow and closing the spec needs the seed-shift lemma
`foldl step bal xs ≡ bal ⊕ foldl step 0 xs`, which nothing emits.
Documented gap, not patched: the committed body is the honest
working form.

## Upstream bug found — ▸-feed reification in `with ℚ_algebra` `rq`-lets

`transfer_spec` and `pay_spec` fail with the same `TypeMismatch`:

```
TypeMismatch: in `transfer_spec`: expected type `Holds {?ℓ7}
(?4 src dst amount h h1 h2 h3 h4 h5 ρ e0 q0 q1 q2 q3) …`
```

Mechanism (emitted `account.antt`): each callee-requires clause is
discharged by a `with`-term, e.g. `transfer`'s first `rq`:

```
let rq1 : solvent src =
  with ℚ_algebra [ (src).balance ] λ ρ e0.
    h3 ▸ h2 ▸ h1 ▸ h ▸ rw (e0)
      (simp (reify, …) λ q0 q1 q2 q3. lin (q0 & q1 & q2 & q3) …)
```

The `with` list reifies only the clause's own atoms
(`src.balance`), but the ▸-feed pushes *every* requires hypothesis —
including `h3 : amount ≤ src.balance`, which mixes the listed atom
`src.balance` with the unlisted `amount`. `simp(reify …)` maps
`amount` to a `Poly.var` index that `ρ` (the one-atom `with`
environment) doesn't cover, so the resulting `q`-conjunct can't type
as a `Holds` — `lin (q0 & q1 & q2 & q3)` is a `TypeMismatch`.

Minimal repro (`/tmp/qrepro`-shaped):

```python
# core.py
@dataclass(frozen=True)
class Box:
    amount: Fraction

@pa.contract(
    requires=(v.a >= 0, v.a <= v.b.amount),
    ensures=v.result.amount == v.b.amount - v.a,
)
def take(b: Box, a: Fraction) -> Box:
    return Box(b.amount - a)

# user.py — caller requires BOTH clauses too, then calls take
@pa.contract(
    requires=(v.a >= 0, v.a <= v.b.amount),
    ensures=v.result.amount == v.b.amount - v.a,
)
def use_take(b: Box, a: Fraction) -> Box:
    return take(b, a)
```

`use_take_spec` fails with the `TypeMismatch`. Bisected: a single
`rle` clause, or two clauses over independent atoms, both pass — the
trigger is a fed hypothesis whose atoms straddle the `with` list.
Upstream `pytest tests/` is fully green at `34c8026`, so this is an
untested configuration, not a known failure.

## Inexpressible (kept as comments in `ledger.py`)

- **`frozen_count` — conditional `int` delta**: `if` inside a
  `for x in xs` may only guard `append`s — frontend rejection,
  unchanged.
- **`deposits_only`'s per-element spec**: `∀ i. result[i] ≥ 0` —
  a pointwise fact about the shadow fold that nothing names.
  `len result ≤ len txns` (above) is the statable part and verifies.
- **`post_all`'s seeded-fold shape**: needs the `foldl` seed-shift
  lemma (above).

## Semantic-delta warnings fired (E14)

- `str` as `List ℤ` — `currency` is contract-comparable only.
- `raise → none` — `try_withdraw`: "frozen" vs "insufficient funds"
  collapse to one `none`.
- Fraction `/` total — `share`: `x / 0` computes junk `𝟘`; a
  `parts != 0` requires would suppress it.

## Ensures must match the body syntactically

Still true: `pay` states `src.balance - (amount + fee)` because the
body's `withdraw(src, amount + fee)` instantiates the callee's
ensures at `s.b − (a+f)` — commutative/associative reshuffling
(`s.b − a − f`) is not free.

## Concrete gaps (status after stages A–G)

Landed since the previous refresh:

- ~~`unfolding`/`tactics` channels~~ (E) — now unused here.
- ~~Rational accumulators in `for`~~ (C) — `net_flow`/`post_all`.
- ~~`rle` reasoning in the cascade~~ (F) — the whole `specs/`
  workaround is deleted.
- ~~Naming fold results in contracts~~ (G) — `pa.sum`.
- ~~Callee-requires boilerplate~~ — `rq` `with`-terms derive
  `𝟘 ≤ a+f` inline.

Still open:

1. **▸-feed reification over mixed-atom hypotheses** — the
   `transfer_spec`/`pay_spec` blocker above; the `with` environment
   should either cover every fed atom or the feed should filter to
   clauses it can reify.
2. **Seed-shift for `lfold` shadows** —
   `foldl step bal xs ≡ bal ⊕ foldl step 0 xs` would close the
   natural `post_all` shape.
3. **`ensures` up-to-congruence** — β/ι-normalize before the
   `≡`-congruence test so `s.b − a − f ≡ s.b − (a+f)` is free.
4. **Conditional `int` deltas in `for x in xs`** — `frozen_count`.
5. **Pointwise facts about shadow folds** — `∀ i. result[i] ≥ 0` for
   filtered outputs.

## Reproduce

```sh
uv run pyantt check banking/
# src/account.antt: 13 admitted, 1 rejected (transfer_spec)
# src/ledger.antt: 36 admitted, 1 rejected (pay_spec)
# both rejections are the ▸-feed TypeMismatch above

# manual-proof / inspection iteration (re-emit wipes src/*.antt):
uv run pyantt emit banking/ -o /tmp/bank-out
uv run pyantt check --project /tmp/bank-out
```

Dependency note: `pyproject.toml` installs `pyantt` from the public
repo `github.com/joaduo/pyantt`, pinned at `34c8026` (post-stages-A–G)
— the commit these verdicts were produced at. Any pyantt checkout at
≥ `34c8026` with stages A–G merged reproduces them; for local pyantt
development, switch the `[tool.uv.sources]` entry to a path dep.
