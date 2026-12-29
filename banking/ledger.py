"""Banking PoC, module 2 — ledgers: queries and statement transforms.

Everything here consumes `account.py` across the module boundary:
the `Account` record type, the `solvent`/`same_currency` spec
abbreviations, the `withdraw`/`deposit` contract functions whose
requires are discharged cross-module at each call site, and the same
`banking/specs/` lemma decls (lemma entries are per-module, so the
`@pa.lemma`s are re-declared here pointing at the same proofs).

The headline inexpressibility: `for x in xs` accumulators are
restricted to `int`/list sorts, so *summing a `list[Fraction]` is not
writable at all* — `net_flow` below is a comment, and the plan's
"statement sum equals final balance" property is unstatable even where
a sum could be computed (the generated shadow `E` is unnameable from
contract position). See `docs/poc-banking.md`.
"""

from fractions import Fraction

import pyantt as pa
from account import Account, deposit, same_currency, solvent, withdraw

v = pa.var


@pa.lemma(proof="specs/src/rat.antt#rat_sub_nonneg")
def sub_nonneg(a: Fraction, b: Fraction):
    """`a ≤ b → 𝟘 ≤ b − a` — same external proof as account.sub_nonneg."""
    return v.b - v.a >= 0


@pa.lemma(proof="specs/src/rat.antt#rat_add_nonneg")
def add_nonneg(a: Fraction, b: Fraction):
    """`𝟘 ≤ a → 𝟘 ≤ b → 𝟘 ≤ a + b` — same proof as account.add_nonneg."""
    return v.a + v.b >= 0


@pa.contract(ensures=v.result == v.a.balance + v.b.balance)
def total_funds(a: Account, b: Account) -> Fraction:
    """Combined balance of two accounts — refl-level `≡`."""
    return a.balance + b.balance


@pa.contract(ensures=v.result == pa.len(v.txns))
def count(txns: list[Fraction]) -> int:
    """Transaction count — element-free `int` delta, closed form."""
    n = 0
    for t in txns:
        n += 1
    return n


@pa.contract(
    ensures=pa.len(v.result) == pa.len(v.txns),
    tactics=pa.tactics(
        "omega (linear, lengths, ap length en1, "
        "scale_loop_1_e1_length txns factor (λ x. refl))",
        "grind (linear, lengths, elements, ap length en1, "
        "scale_loop_1_e1_length txns factor (λ x. refl))",
    ),
)
def scale(txns: list[Fraction], factor: Fraction) -> list[Fraction]:
    """Scale every transaction by `factor` — a shadow-`E` map.

    `len` preservation needs the generated `E_length` induction, applied
    via `tactics=` (its `∀x. len d ≡ 𝟙` premise is `refl`: each delta
    `[t * factor]` is a singleton).
    """
    return [t * factor for t in txns]


@pa.contract(
    requires=all(v.t >= 0 for v.t in v.txns),
    ensures=True,
)
def deposits_only(txns: list[Fraction]) -> list[Fraction]:
    """Keep non-negative transactions — `if`-guarded append filter.

    The `all(...)` requires is statable (bounded quantification, E4) but
    nothing interesting about `result` is provable: `len ≤ len xs` would
    need a `len (ite …) ≤ 𝟙` variant of `E_length` that isn't generated,
    and per-element `∀ i. result[i] ≥ 0` is a pointwise shadow fact.
    """
    return [t for t in txns if t >= 0]


@pa.contract(
    requires=(
        solvent(v.src),
        solvent(v.dst),
        v.amount >= 0,
        v.fee >= 0,
        v.amount + v.fee >= 0,
        v.amount + v.fee <= v.src.balance,
        not v.src.frozen,
        same_currency(v.src, v.dst),
    ),
    ensures=(
        v.result[0].balance == v.src.balance - (v.amount + v.fee),
        v.result[1].balance == v.dst.balance + v.amount,
        solvent(v.result[0]),
        solvent(v.result[1]),
    ),
)
def pay(
    src: Account, dst: Account, amount: Fraction, fee: Fraction
) -> tuple[Account, Account]:
    """Ledger-level payment: withdraw `amount + fee`, deposit `amount`.

    The `v.amount + v.fee >= 0` requires is *load-bearing boilerplate*:
    `withdraw`'s `amount' ≥ 0` subgoal is instantiated at
    `amount + fee` and the `rq` cascade can't do `rle` arithmetic
    (`𝟘 ≤ a` ∧ `𝟘 ≤ f` ⊢ `𝟘 ≤ a+f` needs `radd_mono`), so the caller
    must carry exactly the clause shape the callee will ask for.

    `solvent` on the legs comes from the module-local `rat_*` lemma
    entries — same external decls account.py registers.
    """
    return withdraw(src, amount + fee), deposit(dst, amount)


@pa.contract(ensures=v.result == v.total / v.parts)
def share(total: Fraction, parts: Fraction) -> Fraction:
    """`total / parts` — `native.Rat`'s *total* division.

    `x / 0` computes a junk `𝟘` where Python raises
    `ZeroDivisionError`; the semantic-delta warning fires here because
    `parts` is unguarded (a `parts != 0` requires would suppress it).
    """
    return total / parts


# ---------------------------------------------------------------------
# INEXPRESSIBLE (kept as documentation, not code)
# ---------------------------------------------------------------------
#
#   def net_flow(txns: list[Fraction]) -> Fraction:
#       total = Fraction(0)
#       for t in txns:
#           total += t
#       return total
#
#   rejected at the `for`: "loop variable `total` must be int, list,
#   str or bytes — Fraction accumulators are not supported in
#   `for x in xs`". The spine-analysis engine is int/list-only; a
#   `while` can't rescue it because no body-level `xs[i]` exists.
#
#   def post_all(acc: Account, txns: list[Fraction]) -> Account:
#       bal = acc.balance
#       for t in txns:
#           bal += t
#       return Account(bal, acc.currency, acc.frozen)
#
#   same rejection — and even if the sum computed, the plan's "statement
#   sum equals final balance" spec can't be stated: the loop's total is
#   an unnamed generated shadow `E`, so `result.balance ≡ acc.balance +
#   Σtxns` has no `Σ` to name from contract position.
#
#   def frozen_count(accs: list[Account]) -> int:
#       n = 0
#       for a in accs:
#           if a.frozen:
#               n += 1
#       return n
#
#   rejected: `if` inside `for x in xs` may only guard `append`s —
#   `if`-conditional int deltas are outside the invariant engine.
