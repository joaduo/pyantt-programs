"""Banking PoC, module 2 — ledgers: queries and statement transforms.

Everything here consumes `account.py` across the module boundary:
the `Account` record type, the `solvent`/`same_currency` spec
abbreviations, and the `withdraw`/`deposit` contract functions whose
requires are discharged cross-module at each call site. No manual
proofs: stage F's ℚ channel closes every `rle` goal, and `pa.sum`
(stage G) names the `for`-fold aggregates — `net_flow`'s
`result ≡ pa.sum txns` is the headline.

See `docs/poc-banking.md` for the residual gaps (`post_all`'s
seed-shift lemma) and the upstream ▸-feed bug blocking `pay_spec`.
"""

from fractions import Fraction

import pyantt as pa
from account import Account, deposit, same_currency, solvent, withdraw

v = pa.var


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
)
def scale(txns: list[Fraction], factor: Fraction) -> list[Fraction]:
    """Scale every transaction by `factor` — a shadow-`E` map.

    `len` preservation applies the generated `scale_t_length` fold
    induction — the spec's let-script now instantiates its
    `∀x. len d ≡ 𝟙` premise itself (`λ _a. grind (linear, lengths)`);
    the `tactics=` application this used to need is retired.
    """
    return [t * factor for t in txns]


@pa.contract(
    requires=all(v.t >= 0 for v.t in v.txns),
    ensures=pa.len(v.result) <= pa.len(v.txns),
)
def deposits_only(txns: list[Fraction]) -> list[Fraction]:
    """Keep non-negative transactions — `if`-guarded append filter.

    `len result ≤ len txns` closes via `deposits_only_t_lenle`, a
    generated spine induction the earlier subset didn't emit. Still
    unstatable: per-element `∀ i. result[i] ≥ 0` — a pointwise fact
    about the shadow fold that nothing names.
    """
    return [t for t in txns if t >= 0]


@pa.contract(ensures=v.result == pa.sum(v.txns))
def net_flow(txns: list[Fraction]) -> Fraction:
    """Sum a transaction list — `Fraction` accumulator over `for`.

    `pa.sum` (stage G) names the fold's aggregate from contract
    position: the generated `lfold` characterization equates the
    accumulator's `foldl` to `pa.sum txns`.
    """
    total = Fraction(0)
    for t in txns:
        total += t
    return total


@pa.contract(
    requires=(
        solvent(v.src),
        solvent(v.dst),
        v.amount >= 0,
        v.fee >= 0,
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

    `withdraw`'s `amount' ≥ 0` requires, instantiated at `amount + fee`,
    is discharged inside the generated `rq` `with`-term — `lin` derives
    `𝟘 ≤ a+f` from the fed `𝟘 ≤ a` / `𝟘 ≤ f` hypotheses; no caller
    boilerplate and no lemma entries.

    BLOCKED upstream (same as `transfer_spec`): a ▸-fed requires
    hypothesis mixing a `with`-listed atom with unlisted ones
    (`amount + fee ≤ src.balance` in `solvent src`'s rq goal) fails to
    reify into a `Holds` conjunct — TypeMismatch in the emitted
    `lin (q0 & …)`. See docs/poc-banking.md.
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


@pa.contract(
    ensures=v.result.balance == v.acc.balance + pa.sum(v.txns),
)
def post_all(acc: Account, txns: list[Fraction]) -> Account:
    """Post every transaction to `acc` — final balance is `balance + Σtxns`.

    The honest spec verifies because the body sums from `0` and adds
    `acc.balance` afterwards: `pa.sum` *is* `foldl … (of_int 𝟘)`, so
    the `en` facts close the goal by congruence. The alternative shape
    `bal = acc.balance; for t: bal += t` (seed folded in) stays open —
    it needs `foldl step bal xs ≡ bal ⊕ foldl step 0 xs`, a seed-shift
    lemma for the generated fold shadow that nothing emits.
    """
    net = Fraction(0)
    for t in txns:
        net += t
    return Account(acc.balance + net, acc.currency, acc.frozen)


# ---------------------------------------------------------------------
# INEXPRESSIBLE (kept as documentation, not code)
# ---------------------------------------------------------------------
#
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
