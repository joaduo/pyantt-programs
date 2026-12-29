<!-- project: pyantt-programs -->

# PoC — banking module: accounts with Fraction arithmetic

## Context

This repo (`pyantt-programs`) holds programs written in the
PyAnTT-verified Python subset. PyAnTT itself is **not** developed
here: it is a path dependency (`../pyantt-stable`, editable install)
tracking `main` of the pyantt repo. Run the checker with
`uv run pyantt check <file-or-dir>`; the subset documentation lives in
the pyantt checkout at `../pyantt-stable/docs/subset.md` (read it
before writing contracts — especially §1 for the contract surface and
§3.3 for semantic deltas).

Proof-of-concept for the stated end goal: a practically useful
verified library — banking/financial math first. Exercises the
highest-value landed features: `Fraction` → `native.Rat` (E12),
records via dataclass/NamedTuple (E7), cross-module (E8), quantifiers
(E4), lemmas (E3), solver-backed nonlinear arithmetic (E6),
semantic-delta warnings (E14).

## Task

Create a `banking/` package in this repo — multi-module to stress
E8 (cross-module contracts):

```
banking/
  __init__.py
  account.py    # Account record, deposit/withdraw/transfer
  ledger.py     # balance queries, statements over transaction lists
```

- Money as `fractions.Fraction` — exact arithmetic, no floats.
- `Account` as frozen dataclass or NamedTuple (E7): balance +
  currency label or frozen flag.
- Contracts: `withdraw` requires sufficient funds and returns updated
  account; `transfer` composes `withdraw`+`deposit` specs cross-module
  (E8); ledger sums use `for`/comprehension + lemmas where needed.
- Invariants worth stating: balance never negative after ops;
  transfer preserves total funds (`a.balance + b.balance` unchanged);
  statement sum equals final balance (needs list facts/quantifiers —
  E9 territory, attempt it).
- Run `uv run pyantt check banking/` — expect semantic warnings
  (E14) on any divergent constructs; document them.

## Deliverable

- The package at best achievable verification + `docs/poc-banking.md`
  findings: what verified end-to-end, which features carried the
  load, what needed `pa.antt`/holes, which warnings fired.

## Verification

This repo has no test suite of its own — verification is the
`pyantt check` verdict, documented honestly:

`uv run pyantt check banking/`
