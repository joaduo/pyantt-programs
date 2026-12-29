"""Banking PoC, module 1 — the `Account` record and its operations.

Money is `fractions.Fraction` — exact `native.Rat` (`ℚ`) arithmetic, no
floats. `Account` is a frozen dataclass (a nominal AnTT `record`):
`balance` + a `currency` code (`str` — a code-point `List ℤ`, so it can
only be *compared in contracts*, never in bodies) + a `frozen` flag.

The `@pa.lemma`s below point at hand-proved decls in `banking/specs/`:
`rle`-goal proofs need `≡`-transport (`subst`) under `computes`-level
unfolding, neither of which the generated tactic lists can express.
Findings are documented in `docs/poc-banking.md`.
"""

from dataclasses import dataclass
from fractions import Fraction

import pyantt as pa

v = pa.var


@dataclass(frozen=True)
class Account:
    """An account: exact rational balance, currency code, frozen flag."""

    balance: Fraction
    currency: str
    frozen: bool


# ---------------------------------------------------------------------
# Lemmas — statements live in `banking/specs/src/rat.antt` (proof=)
# ---------------------------------------------------------------------
#
# The Python-side `return` is the abbrev emitted for contract use; the
# *proof* is the external decl, which may carry the premise the contract
# grammar can't state (no `→` connective exists). These register as
# always-on entries in every generated proof of this module.


@pa.lemma(proof="specs/src/rat.antt#rat_sub_nonneg")
def sub_nonneg(a: Fraction, b: Fraction):
    """`a ≤ b → 𝟘 ≤ b − a` — powers `solvent` after `withdraw`."""
    return v.b - v.a >= 0


@pa.lemma(proof="specs/src/rat.antt#rat_add_nonneg")
def add_nonneg(a: Fraction, b: Fraction):
    """`𝟘 ≤ a → 𝟘 ≤ b → 𝟘 ≤ a + b` — powers `solvent` after `deposit`."""
    return v.a + v.b >= 0


@pa.lemma(proof="specs/src/rat.antt#rat_move_cons")
def move_cons(s: Fraction, d: Fraction, a: Fraction):
    """`(s − a) + (d + a) ≡ s + d` — transfer conservation of funds."""
    return v.s - v.a + (v.d + v.a) == v.s + v.d


# ---------------------------------------------------------------------
# Specs
# ---------------------------------------------------------------------


@pa.spec
def solvent(a: Account):
    """The balance invariant every op preserves: never negative.

    `>=` on a `Fraction` is an `rle` prop — the default cascade can't
    read it, so `solvent` *goals* close only by exact hypothesis match
    or through the `rat_*` lemma entries above.
    """
    return v.a.balance >= 0


@pa.spec
def same_currency(a: Account, b: Account):
    """Both legs of a transfer settle in the same currency."""
    return v.a.currency == v.b.currency


# ---------------------------------------------------------------------
# Operations
# ---------------------------------------------------------------------


@pa.contract(
    requires=v.initial >= 0,
    ensures=(
        v.result.balance == v.initial,
        v.result.currency == v.currency,
        not v.result.frozen,
        solvent(v.result),
    ),
)
def open_account(initial: Fraction, currency: str) -> Account:
    """Open an account — every ensures clause is refl-level."""
    return Account(initial, currency, False)


@pa.contract(
    requires=(solvent(v.acc), v.amount >= 0),
    ensures=(
        v.result.balance == v.acc.balance + v.amount,
        solvent(v.result),
        v.result.currency == v.acc.currency,
        v.result.frozen == v.acc.frozen,
    ),
)
def deposit(acc: Account, amount: Fraction) -> Account:
    """Deposit into an account (deposits stay allowed when frozen).

    `solvent(result)` is `𝟘 ≤ b + a` from `𝟘 ≤ b`, `𝟘 ≤ a` — discharged
    by the `rat_add_nonneg` lemma entry.
    """
    return Account(acc.balance + amount, acc.currency, acc.frozen)


@pa.contract(
    requires=(
        solvent(v.acc),
        v.amount >= 0,
        v.amount <= v.acc.balance,
        not v.acc.frozen,
    ),
    ensures=(
        v.result.balance == v.acc.balance - v.amount,
        solvent(v.result),
        v.result.currency == v.acc.currency,
        v.result.frozen == v.acc.frozen,
    ),
)
def withdraw(acc: Account, amount: Fraction) -> Account:
    """Withdraw — requires sufficient funds and an unfrozen account.

    `solvent(result)` is `𝟘 ≤ b − a` from `a ≤ b` — discharged by the
    `rat_sub_nonneg` lemma entry (`rle` reasoning the cascade can't do).
    """
    return Account(acc.balance - amount, acc.currency, acc.frozen)


@pa.contract(
    requires=(
        solvent(v.acc),
        v.amount >= 0,
    ),
    ensures=(
        pa.is_none(v.result)
        or v.result
        == pa.some(Account(v.acc.balance - v.amount, v.acc.currency, v.acc.frozen)),
    ),
)
def try_withdraw(acc: Account, amount: Fraction) -> Account | None:
    """Withdraw, or `None` on frozen / insufficient funds.

    `raise` inside a `T | None` return lowers to `none` — the
    semantic-delta warning fires twice below: the subset keeps only
    "this path produced no value", so the two failure reasons are
    indistinguishable.
    """
    if acc.frozen:
        raise ValueError("frozen")
    if amount > acc.balance:
        raise ValueError("insufficient funds")
    return Account(acc.balance - amount, acc.currency, acc.frozen)


@pa.contract(
    requires=(
        solvent(v.src),
        solvent(v.dst),
        v.amount >= 0,
        v.amount <= v.src.balance,
        not v.src.frozen,
        same_currency(v.src, v.dst),
    ),
    ensures=(
        v.result[0].balance == v.src.balance - v.amount,
        v.result[1].balance == v.dst.balance + v.amount,
        solvent(v.result[0]),
        solvent(v.result[1]),
        v.result[0].currency == v.src.currency,
        v.result[1].currency == v.dst.currency,
        v.result[0].balance + v.result[1].balance
        == v.src.balance + v.dst.balance,
    ),
)
def transfer(
    src: Account, dst: Account, amount: Fraction
) -> tuple[Account, Account]:
    """Move `amount` from `src` to `dst` — composes withdraw+deposit.

    Conservation (`r0.b + r1.b ≡ s.b + d.b`): the callee `en` facts
    rewrite the call-result balances, then the `rat_move_cons` lemma
    entry discharges `(s − a) + (d + a) ≡ s + d`.
    """
    return withdraw(src, amount), deposit(dst, amount)
