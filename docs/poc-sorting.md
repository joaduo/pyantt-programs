# PoC findings — verified sorting

Companion to `examples/advanced/sorting.py`. Goal per the plan:
insertion sort and merge sort with a machine-checked
`sorted(result)` postcondition in the PyAnTT subset (pyantt is the
editable path dep at `../pyantt-stable`; everything below was
verified with `uv run pyantt check examples/advanced/sorting.py`).

**Verdict: `40 declarations admitted, 3 rejected`** — `sorted` now
states adjacent pairs (`xs[i] ≤ xs[i+1]`); the pairwise form was the
workaround for gap item 7 below, which has since landed upstream.

| decl | verdict |
|---|---|
| `sorted` (spec), `sort_trivial`, `sort_pair` (+ their specs/shadows) | admitted |
| `insert` | admitted (body); `insert_spec` **rejected** |
| `partition_sort` + both `partition_sort_size_*` (termination) | admitted |
| `partition_sort_rec_spec` | **rejected** |
| `partition_sort_spec` | not checked (`DependsOnUnadmitted` on `rec_spec`) |
| `insertion_sort`, `merge`, `merge_sort` | inexpressible — no formulation passes the frontend |

Every rejected decl is a *true* goal the cascade cannot close — no
counterexample exists; they are open holes, documented below.

## Which sort got furthest

**`partition_sort`** — a quicksort-shaped 3-way partition by value —
is the furthest: its *termination* is fully machine-checked (the two
`partition_sort_size_*` shrink goals close by `omega` from the
`len(lo) < len(xs)` / `len(hi) < len(xs)` guard hypotheses), and only
the sortedness/length join at `rec_spec` stays open.

Neither planned sort is expressible at all:

- **Insertion sort** dies at the fold: `out = insert(x, out)` inside
  `for x in xs` is a coupled/non-affine accumulator update — the
  `for`-append engine only accepts `a ⊕ d(x)` deltas where `d` is
  free of loop-carried names. The recursive shape dies earlier: no
  head/tail (`xs[0]`/`xs[1:]` are rejected at the frontend — "indexing
  a list is a proposition").
- **Merge sort** dies at *both* ends: `merge` needs simultaneous
  two-list traversal (nothing in the subset walks two spines), and the
  halving split needs `take`/`drop`/slicing or a counting guard that
  reads an accumulator — all rejected.

`partition_sort` exists because partition *by value* is the one list
decomposition the `for`-append engine gives you: `if`-guarded appends
whose guard mentions only the element and captured constants.

## Exactly where each engine/feature broke

### `sorted` spec — contract indexing

The spec is the natural adjacent-pairs form
`all(xs[i] <= xs[i+1] for i in pa.range(len(xs)-1))` — under a
quantifier binder a bound-index subscript with a literal offset reads
the `get_or` payload (`xs[i ± k]` / `xs[k + i]`; anything else
mentioning the bound name is rejected). The earlier pairwise form
`∀ i. ∀ j ∈ [i, len). xs[i] ≤ xs[j]` was the workaround while only a
bare bound var read the payload — equivalent by transitivity, and
still accepted.

### `for`-analysis limits

- **Coupled accumulators**: any loop-carried var whose delta reads
  another loop-carried name (or itself non-affinely) is rejected.
  This kills insertion sort's fold, `min`/`max` extraction
  (`m = min(m, x)`), and parity-flag alternating deals.
- **List accumulators**: only `for x in xs` element loops carry list
  accumulators; `for i in range` loops carry `int` accumulators only.
- **No structural access**: no body-level `xs[i]`, no slicing, no
  head/tail/cons — so structural recursion on lists is impossible and
  `insert` had to be written partition-style (`lo ++ [x] ++ hi` via
  two guarded appends in one pass).

### Induction/proof depth — the real frontier

Even where bodies compile, `∀`-goals over *computed* lists exceed the
cascade:

- `insert_spec` fails: proving `sorted(lo ++ [x] ++ hi)` needs
  "a filter of a sorted list is sorted", elementwise separation
  (`∀ e ∈ lo. e ≤ x`, `∀ e ∈ hi. e > x`), and partition length
  complementarity (`len lo + len hi = len ys`). All are pointwise
  facts about the *generated shadow decls* (`insert_loop_1_e1`/`_e2`)
  that realize the guarded appends — and nothing generated states
  them (`E_length` wants `len d ≡ 𝟙`, false for `ite`-deltas).
- `partition_sort_rec_spec` fails the same way: the IHs hand over
  `sorted` of each recursive result, but the join still needs
  `sorted eq`, `lo ≤ p ≤ hi` elementwise, and
  `len lo + len eq + len hi = len xs`.
- **Instantiation gap**: `omega`/`grind` do not instantiate the `∀`
  requires (e.g. `sorted ys` → `∀ i j. ys[i] ≤ ys[j]`) at the needed
  witnesses, and cannot reason compositionally through `++` over
  opaque shadow outputs.
- **Literal inputs don't help**: even `∀`-sortedness goals over
  concrete computed lists are refused; `sort_pair` only verifies
  because its result is a list *literal* under a Bool split that
  `grind` reduces by case-splitting `x ≤ y`.

### `pa.antt` lemmas: needed but unreachable

None could be wired in. The `chunks_rows.py` pattern (hand-prove an
opaque invariant prop in a stable `.antt` lib, register via
`@pa.lemma(proof=…)`) doesn't transfer: the missing facts here are
about *generated* decls (`loop_*_e*` folds, `E_fold` shadows) that
cannot be named from the Python surface or from a hand `.antt` file.
The unnameability is the gap — not the proof difficulty.

### Frontend quirk found (worth fixing upstream)

An `if` whose only returning branch is the *last statement of its
block* with no `else` silently drops the returned term —
`combine(ret_t, cont.term)` in `body.py:_if` gets `cont.term=None`
and returns `None`, deadifying the call. In `partition_sort` this
made the recursive calls vanish entirely (emitted body was
`cond (len≤1) xs []`, no `_rec`/`_size` decls). Workaround used: keep
a `return []` after the inner `if` inside the outer body.

## Concrete subset gaps exposed

Ordered by how much each unlocks:

1. **Naming generated shadow decls** — a surface/`pa.antt` channel to
   state facts about `loop_*_e*` folds (membership, elementwise
   separation, `len` complementarity, "filter of sorted is sorted").
   This one channel would close `insert_spec` and
   `partition_sort_rec_spec`.
2. **`∀` instantiation in the cascade** — `grind`/`omega` need to
   instantiate `∀`-requires at goal witnesses and reason about
   `sorted`/`∀` over `++`.
3. **Head/tail or cons-pattern destructuring** — unlocks structural
   recursion on lists (insertion sort's natural form).
4. **General folds** (`a = f(a, x)` or at least `a = g(a, d(x))`) —
   unlocks insertion sort's fold form, `min`/`max`, and counting
   accumulators.
5. **`take`/`drop`/`splitAt` or body indexing** — unlocks merge
   sort's halving split; combined with (4) a counting deal works.
6. **Two-list traversal or `zip`** — unlocks `merge` itself.
7. ~~**Adjacent-pair `sorted` formulation**~~ — **landed**: `xs[i ± k]`
   / `xs[k + i]` under a bound `i` read `get_or` (the spec above uses
   it); complex offsets are a loud frontend error.
8. **Frontend hardening** — reject (or correctly `ite`-merge) the
   last-statement-`if`-without-else shape instead of silently
   dropping the returned term.

## Reproduce

```sh
uv run pyantt check examples/advanced/sorting.py
# src/sorting.antt: 40 declaration(s) admitted, 3 rejected
#   insert_spec            — sortedness preservation (open)
#   partition_sort_rec_spec — sortedness join (open)
#   partition_sort_spec     — DependsOnUnadmitted (downstream)
```
