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
| `banking/` | two-module package: frozen-dataclass `Account` records, `Fraction` (`native.Rat`/`ℚ`) money, cross-module contracts, `pa.sum` aggregates |
| `docs/poc-sorting.md` | findings: what verifies, the one remaining frontier (pointwise facts about generated fold/shadow decls) |
| `docs/poc-banking.md` | findings: what verifies, the upstream ▸-feed bug blocking `transfer_spec`/`pay_spec` |

## Dependency: pyantt

Everything here depends on **`pyantt`** — the compiler that parses
these `.py` files (AST only; they are never imported or executed),
lowers them to AnTT, and runs `antt check`. It is **not on PyPI
yet**; the public install path is the git repo
[`joaduo/pyantt`](https://github.com/joaduo/pyantt), wired up in
`pyproject.toml`:

```toml
[tool.uv.sources]
pyantt = { git = "https://github.com/joaduo/pyantt.git", rev = "34c8026…" }
```

The `rev` is pinned to the commit the verdicts in `docs/` were
produced at (post-stages-A–G). To hack on pyantt itself, clone it
next to this repo and switch the source to a path dep, e.g.
`pyantt = { path = "../pyantt", editable = true }`.

### The `antt` checker

`pyantt check` shells out to the **AnTT** checker plus its `std` /
`native` libraries. Resolution order (see pyantt's `verify.py` and
`AGENTS.md` for details):

1. `--antt-home` flag / `PYANTT_ANTT_HOME` / `ANTT_HOME` → a dir with
   `lib/antt-project.json` (repo root, `lib/`, or `lib/native/` of an
   [anthropics/rattle](https://github.com/anthropics/rattle) checkout).
2. A vendored `pyantt/_native/` payload — shipped inside the
   platform wheels CI builds; **absent in git installs**.
3. A bundled copy at `~/.local/share/pyantt/` (`lib/` + `bin/antt`).

The `antt` binary resolves via `--antt-bin` / `ANTT_BIN` → `antt` on
PATH → `<ANTT_HOME>/target/release/antt` → vendored/bundled
`bin/antt`. So a fresh machine needs one of: `antt` on PATH, an
`ANTT_HOME` pointing at a rattle checkout (`cargo build --release
-p antt` in `rattle/antt`), or a staged payload copied to
`~/.local/share/pyantt/` (`scripts/stage_native.py` in the pyantt
repo produces one).

## Install

```sh
git clone <this repo>
cd pyantt-programs
uv sync        # resolves pyantt from github.com/joaduo/pyantt @ 34c8026
```

Requires Python ≥ 3.10 and [`uv`](https://docs.astral.sh/uv/).

## Validate the examples

```sh
# Banking package — cross-module contracts, Fraction money, pa.sum
uv run pyantt check banking/
#   src/account.antt: 13 admitted, 1 rejected  (transfer_spec — upstream bug)
#   src/ledger.antt:  36 admitted, 1 rejected  (pay_spec — same bug)

# Sorting PoC — insertion/merge sort targets
uv run pyantt check examples/advanced/sorting.py
#   src/sorting.antt: 56 declaration(s) admitted, 10 rejected
```

**Both commands exit 1 — that is the expected result.** The
rejections are the documented open goals (`docs/poc-*.md`), not
setup failures: `transfer_spec`/`pay_spec` hit an upstream ▸-feed
reification bug, and the sorting rejections are pointwise facts
about generated shadow decls that nothing emitted can yet state.
Everything that is supposed to verify does.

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
