<!-- project: pyantt-programs -->

# PoC — verified sorting: insertion sort and merge sort

## Context

This repo (`pyantt-programs`) holds programs written in the
PyAnTT-verified Python subset. PyAnTT itself is **not** developed
here: it is a path dependency (`../pyantt-stable`, editable install)
tracking `main` of the pyantt repo. Run the checker with
`uv run pyantt check <file-or-dir>`; the subset documentation lives in
the pyantt checkout at `../pyantt-stable/docs/subset.md` (read it
before writing contracts — especially §1 for the contract surface and
§3.3 for semantic deltas).

Proof-of-concept for the next expressiveness frontier: sorting with a
machine-checked `sorted(result)` postcondition. Functional sorts only
— pyantt has no mutation, so in-place bubblesort/quicksort-in-place
are out; we write pure functions returning new lists.

User request: insertion sort and merge sort first (quicksort later —
partition recursion is heavier). Target directory:
`examples/advanced/` in this repo.

Available machinery (stages E1–E14, all merged on pyantt main):
quantifiers (`all(... for i in pa.range(...))`), `while` +
invariants, `@pa.spec`/`@pa.lemma`, `pa.antt` external proofs, list
append/concat, recursion via `decreases=`, solver-backed nonlinear
arithmetic, semantic-delta warnings.

## The sortedness spec

`sorted(xs)` should be expressible via E4 quantifiers over adjacent
pairs, e.g.:

```python
all(xs[i] <= xs[i + 1] for i in pa.range(pa.len(xs) - 1))
```

(Adjust to whatever the landed E4 syntax actually is — read
`../pyantt-stable/docs/subset.md` and the E4 implementation first.)
Also worth stating: `len(result) == len(input)` and, if feasible,
permutation (element-multiset preservation — likely too hard;
document if so).

## Task

Create `examples/advanced/sorting.py` in this repo implementing BOTH:

1. **Insertion sort** — the gentler target. Functional shape:
   `sort(xs) = fold(insert, xs, [])` or recursion
   `insert(head, sort(tail))`. Known constraint: body-level `xs[i]`
   indexing is rejected — lists are only traversed via `for x in xs`
   or contract-level `getelem`. Head/tail extraction and the insert
   loop will need `for`+append patterns or `while`; discover what the
   subset actually allows and iterate.
2. **Merge sort** — split + merge. List splitting (halves) is the
   likely hard part: no `take`/`drop` in bodies; may need a
   counter-based `for`/`while` building two lists, or recursion on
   length. Merge of two sorted lists via the same traversal
   constraints.

For each sort: `@pa.contract` with `requires` (element type int),
`ensures` = sortedness + length preservation. Prove what's provable;
use `@pa.spec` for the sorted predicate, `@pa.lemma` for reusable
facts (e.g. "insert into sorted keeps sorted", "merge of sorted is
sorted"), `pa.antt` for inductions the cascade can't close, and the
manual/`?`-hole channel where needed — all consistent with the
decision that generated `.antt` is ephemeral and hand proofs live in
Python surface or stable external files.

## Deliverable

- `examples/advanced/sorting.py` at best achievable verification.
- `docs/poc-sorting.md` findings: which sort got furthest, exactly
  where each engine/feature broke (for-analysis limits, missing list
  ops, induction depth), what `pa.antt` lemmas were needed, and a
  concrete list of subset gaps this exposed — this feeds the next
  expressiveness stage in the pyantt repo.

## Verification

This repo has no test suite of its own — verification is the
`pyantt check` verdict, documented honestly (verified / holes /
rejected, with the failing decl names):

`uv run pyantt check examples/advanced/sorting.py`

## Status

Completed. `uv run pyantt check examples/advanced/sorting.py`:
33 declarations admitted, 3 rejected — `insert_spec`,
`partition_sort_rec_spec` (both open ∀-sortedness joins over
generated shadow decls), and `partition_sort_spec`
(DependsOnUnadmitted, downstream). `partition_sort` termination
verifies (both `partition_sort_size_*` decls). Insertion sort and
merge sort are inexpressible in the subset — findings and the
concrete gap list are in `docs/poc-sorting.md`.
