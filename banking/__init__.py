"""Verified banking PoC — account records over exact rational balances.

Modules:
- `account` — the `Account` record and deposit/withdraw/transfer ops.
- `ledger`  — balance queries and statement transforms over transaction
  lists, exercising cross-module contracts.

Check the whole package: `uv run pyantt check banking/`.
Findings are documented in `docs/poc-banking.md`.
"""
