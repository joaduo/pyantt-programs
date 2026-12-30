# pyantt-programs

Proof-of-concept programs written in the [PyAnTT](https://github.com/joaduo/pyantt)
verified Python subset: ordinary-looking Python annotated with
`@pa.contract` / `@pa.spec`, compiled to AnTT and discharged by the
`antt` proof checker. The point of this repo is not working code — it
is a record of **what the subset can and cannot verify today**, with
every open goal documented.

## Contents

| path | what it exercises |
|---|---|
| `examples/advanced/sorting.py` | verified sorting: `sorted` spec, `insert`, `partition_sort`, `insertion_sort` (fold + `match` recursion), `merge`, `merge_sort` |
| `banking/` | two-module package: frozen-dataclass `Account` records, `Fraction` (`native.Rat`/`ℚ`) money, cross-module contracts, `pa.sum` aggregates — fully verified |
| `auth/` | four-module auth protocol (password policy, register, login+lockout, sessions) verified over trusted `.antt` crypto wrappers — the `io_demo` trust-boundary pattern |
| `tests/` | runtime pytest suite for the trusted auth base (20 tests) |
| `examples/auth_demo.py` | end-to-end runtime demo of the auth package |
| `docs/poc-sorting.md` | findings: what verifies, the one remaining frontier (pointwise facts about generated fold/shadow decls) |
| `docs/poc-banking.md` | findings: fully verified on 0.3.1; the ▸-feed bug that used to block `transfer_spec`/`pay_spec`, and the remaining gaps |
| `docs/poc-auth.md` | findings: the trusted-wrapper pattern, admitted holes, semantic deltas, upstream gaps |

## Dependency: pyantt

Everything here depends on **`pyantt`** — the compiler that parses
these `.py` files (AST only; they are never imported or executed),
lowers them to AnTT, and runs `antt check`. It is on PyPI; the
dependency floor in `pyproject.toml` is:

```toml
dependencies = ["pyantt>=0.3.1"]
```

`0.3.1` contains all the subset stages (A–G) these PoCs were built
against — including the fix for the ▸-feed reification bug that used
to reject `transfer_spec`/`pay_spec`.
Source: [`joaduo/pyantt`](https://github.com/joaduo/pyantt). To hack
on pyantt itself, clone it next to this repo and add a path source:

```toml
[tool.uv.sources]
pyantt = { path = "../pyantt", editable = true }
```

### The `antt` checker

`pyantt check` shells out to the **AnTT** checker plus its `std` /
`native` libraries. The PyPI wheel bundles the libraries at
`pyantt/_native/` (resolved as `ANTT_HOME` automatically); the `antt`
binary itself resolves via `--antt-bin` / `ANTT_BIN` → `antt` on
PATH → `<ANTT_HOME>/target/release/antt` → `~/.local/share/pyantt/
bin/antt`. On a machine with none of those, build `antt` from an
[anthropics/rattle](https://github.com/anthropics/rattle) checkout
(`cargo build --release -p antt` in `rattle/antt`) and export
`ANTT_BIN`/`ANTT_HOME`. See pyantt's `verify.py` and `AGENTS.md` for
the full resolution order.

## Install

```sh
git clone <this repo>
cd pyantt-programs
uv sync        # installs pyantt>=0.3.1 from PyPI
```

Requires Python ≥ 3.10 and [`uv`](https://docs.astral.sh/uv/).

## Validate the examples

```sh
# Banking package — cross-module contracts, Fraction money, pa.sum
# Fully verified on pyantt 0.3.1 — exits 0.
uv run pyantt check banking/
#   src/account.antt: 14 admitted, 0 rejected
#   src/ledger.antt:  37 admitted, 0 rejected

# Sorting PoC — insertion/merge sort targets
uv run pyantt check examples/advanced/sorting.py
#   src/sorting.antt: 56 declaration(s) admitted, 10 rejected

# Auth protocol — trusted crypto wrappers admitted as holes
uv run pyantt check auth/ --allow-holes
#   policy.antt 11/0, wrappers.antt 2/0 (+2 holes),
#   credentials.antt 5/0, sessions.antt 7/0 — exits 0
#   (strict `check` without --allow-holes refuses the trusted specs)

# Runtime tests for the trusted auth base
uv run pytest tests/ -q        # 20 passed
uv run python examples/auth_demo.py
```

The banking and auth checks exit 0. The sorting check **exits 1 —
that is the expected result**: the 10 rejections are the documented
open goals (`docs/poc-sorting.md`), not setup failures — pointwise
facts about generated fold/shadow decls that nothing emitted can
yet state.

For manual-proof iteration, emit the AnTT project and re-check it
after hand-editing the spec declarations (re-emitting wipes
`src/*.antt`):

```sh
uv run pyantt emit banking/ -o /tmp/bank-out
uv run pyantt check --project /tmp/bank-out
uv run pyantt emit examples/advanced/sorting.py -o /tmp/sort-out
uv run pyantt check --project /tmp/sort-out
```

`pyantt check --help` exposes `--goals` (print open goals),
`--allow-holes`, `--step-limit`, `-j`. See `docs/poc-*.md` for the
full verdict tables and reproduction notes.
