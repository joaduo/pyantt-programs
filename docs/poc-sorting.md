# PoC findings — verified sorting

Companion to `examples/advanced/sorting.py`. Goal per the plan:
insertion sort and merge sort with a machine-checked
`sorted(result)` postcondition in the PyAnTT subset (`uv run
pyantt check examples/advanced/sorting.py`). Verdicts below were
produced at pyantt commit `34c8026` (post-stages-A–G) and are
unchanged on pyantt 0.3.1 (PyPI).

**Verdict: `56 declarations admitted, 10 rejected`** — every sort the
plan targeted now *expresses* (insertion sort in both fold and
`match`-recursion shapes, `merge`, `merge_sort`); every open goal is
a *true* statement sitting on one frontier: pointwise facts about
generated fold/shadow decls.

| decl | verdict |
|---|---|
| `sorted` (spec), `sort_trivial`, `sort_pair` (+ specs/shadows) | admitted |
| `insert` body + `insert_loop_*` shadows, `insert_lo`/`insert_hi` `_fold`/`_length`/`_lenle`, `insert_lensum` | admitted |
| `insert_spec` | **rejected** — `sorted` conjunct open (below) |
| `partition_sort` + `partition_sort_size_{1,2}` (termination), `partition_sort_lensum`, `…_y{,_1,_2}` shadows | admitted |
| `partition_sort_rec_spec` | **rejected** — sortedness join open |
| `partition_sort_spec` | not checked — `DependsOnUnadmitted` |
| `insertion_sort` + `insertion_sort_out_fold{,_char}`, `…_loop_x_spec` | admitted |
| `insertion_sort_spec` | **rejected** — `sorted (foldl insert [] xs)` open |
| `insertion_sort_rec` + `insertion_sort_rec_size_1` (termination) | admitted |
| `insertion_sort_rec_rec_spec`, `insertion_sort_rec_spec` | not checked — `DependsOnUnadmitted` on `insert_spec` |
| `merge` + `merge_size_{1,2}` (termination) | admitted |
| `merge_rec_spec` | **rejected** — `sorted (drop 1 a)` IH premise open |
| `merge_spec`, `merge_sort_rec_spec`, `merge_sort_spec` | not checked — `DependsOnUnadmitted` |
| `merge_sort` + `merge_sort_size_{1,2}` (termination) | admitted |

## What stages A–G unlocked here

- **Stage A (`if`-merge fix)**: `partition_sort` no longer needs its
  load-bearing dead `return []`s — a last-statement-`if` inside a
  `match` arm now merges correctly (verified: the `_rec` calls
  survive in the emitted `suc` clause without the dead returns).
- **Stage B (named shadows + ∀-feed)**: generated decls now carry
  readable names — `insert_lo`/`insert_hi` with
  `_fold`/`_length`/`_lenle`, `insert_lensum`,
  `partition_sort_lensum` (`len lo + len eq + len hi ≡ len xs`),
  `insertion_sort_out_fold_char` — and are ▸-fed into the proofs.
  The *length* side of every spec now has real support where it
  previously had none.
- **Stage C (general folds + `match` destructuring)**:
  `insertion_sort`'s `out = insert(x, out)` fold compiles (was a
  non-affine self-read rejection); `insertion_sort_rec` and the new
  match-pivot `partition_sort` destructure via `case [h, *t]` (was:
  no head/tail at all).
- **Stage D (slicing + two-list traversal)**: `merge` walks two
  lists by *nested* `match` (`decreases=len a + len b`);
  `merge_sort` halves by `xs[:k]`/`xs[k:]` → `take`/`drop`.
- **Termination verifies everywhere** — `partition_sort_size_*`,
  `insertion_sort_rec_size_1`, `merge_size_*`, `merge_sort_size_*`
  all close by `omega`/`length-take`/`length-drop` + `division` from
  the guard/`match`-arm hypotheses.

## The one remaining frontier: pointwise shadow facts

All 10 rejections reduce to the same class — pointwise/`∀` facts
about generated `foldr`/`foldl`/`drop` shadow decls that nothing
emitted states and nothing surface-level can name:

- **`insert_spec`**: `sorted (lo ++ [x] ++ hi)` needs
  `sorted(lo)`/`sorted(hi)` ("a filter of a sorted list is sorted")
  and the elementwise separation `∀ e ∈ lo. e ≤ x`,
  `∀ e ∈ hi. e > x`. The `len` conjunct now has `insert_lensum` +
  the `…_lenle` bounds ▸-fed — sortedness is the missing half.
  (`omega`'s refusal: the goal's `lget_or (insert x ys)` atoms
  "do not follow from what it read".)
- **`partition_sort_rec_spec`**: `sorted (sort lo ++ eq ++ sort hi)` —
  IHs give `sorted` of the recursive results; still needs
  `sorted eq` and `lo ≤ p ≤ hi` elementwise.
- **`insertion_sort_spec`**: `sorted (foldl insert [] xs)` needs a
  fold-invariant induction — "insert into sorted preserves
  sortedness" is `insert_spec` itself, applied pointwise along the
  fold.
- **`merge_rec_spec`**: the `suc` clause needs `sorted (drop 1 a)`
  from `sorted a` — ∀-instantiation at `i+1` under the arm's
  `len ≥ 1` test — plus separation of the interleave.
- **IH entries are tactic-opaque**: `omega` does not read
  `*_rec_spec k (drop …)` applications in its entry list
  (`TacticRefused`), so even the hypotheses that *do* exist can't be
  instantiated.

`sort_pair` remains the largest end-to-end-verified sort: its
result is a list *literal* under a Bool split `grind` case-splits on
`x ≤ y`.

## Retired obstacles (previously documented gaps that landed)

1. ~~Adjacent-pair `sorted` formulation~~ (E) — `xs[i+1]` under a
   bound `i` reads `get_or`; in use since the previous refresh.
2. ~~Head/tail destructuring~~ (C) — `match [h, *t]` binds head
   (`get_or`) and tail (`drop 1`).
3. ~~General folds~~ (C) — `a = f(a, x)` with `x` the loop element.
4. ~~`take`/`drop` slicing~~ (D) — `merge_sort`'s halving split.
5. ~~Two-list traversal~~ (D) — `merge`'s nested `match`.
6. ~~Last-statement-`if` term drop~~ (A) — the frontend quirk that
   silently deadified `partition_sort`'s recursive calls is fixed.

## Still-open gaps, in unlock order

1. **Pointwise facts about generated shadows** — membership,
   elementwise separation, `sorted` of `drop`/`foldr`/`foldl`
   outputs, "filter of sorted is sorted". Closes `insert_spec`,
   `merge_rec_spec`, `partition_sort_rec_spec`,
   `insertion_sort_spec` — i.e. every rejection here.
2. **∀-requires instantiation in the cascade** — `grind`/`omega`
   still don't instantiate `sorted ys` (`∀ i. …`) at goal witnesses,
   nor read IH applications.
3. **Conditional `int` deltas** — `if`-guarded non-append
   updates inside `for x in xs` are still a frontend rejection
   (`frozen_count` in banking). (For contrast: `m = min(m, x)`
   *compiles* now under general folds — its `∀`-ensures just joins
   the same pointwise frontier.)

## Reproduce

```sh
uv run pyantt check examples/advanced/sorting.py
# src/sorting.antt: 56 declaration(s) admitted, 10 rejected
#   insert_spec              — sorted conjunct (open)
#   partition_sort_rec_spec  — sortedness join (open)
#   insertion_sort_spec      — fold-invariant induction (open)
#   merge_rec_spec           — sorted (drop 1 a) IH premise (open)
#   + 6 DependsOnUnadmitted downstream:
#     partition_sort_spec, insertion_sort_rec_rec_spec,
#     insertion_sort_rec_spec, merge_spec, merge_sort_rec_spec,
#     merge_sort_spec

uv run pyantt emit examples/advanced/sorting.py -o /tmp/sort-out
uv run pyantt check --project /tmp/sort-out
```
