"""PoC — verified sorting: insertion sort and merge sort targets.

Findings are documented in `docs/poc-sorting.md`; the summary:

- `sorted` (the sortedness spec below) verifies — but only in its
  pairwise form `∀ i. ∀ j ∈ [i, len). xs[i] ≤ xs[j]`. The natural
  adjacent-pairs form `xs[i] <= xs[i+1]` is rejected: under an `all`
  binder only a bare bound-var subscript reads the `get_or` payload;
  `xs[i+1]` lowers to `get_elem?` (an `Option`), which can't compare.
- `insert` is expressible (two `if`-guarded `append` accumulators in
  one `for`, concatenated around `[x]`); its honest spec is open at
  `insert_spec` — the ∀-sortedness goal over shadow-built lists needs
  pointwise induction the cascade can't do.
- `partition_sort` (the only decomposable sort the subset can write —
  see below) verifies its *termination*: the `len(lo) < len(xs)` /
  `len(hi) < len(xs)` guards feed the `…_size` goals the shrink facts
  they need. Its sortedness join stays open at
  `partition_sort_rec_spec`.
- `insertion_sort` is *inexpressible*: its fold `out = insert(x, out)`
  is a coupled update (`out`'s delta reads `out`), and no head/tail
  destructuring exists for the recursive form — see the commented
  attempts below.
- `merge`/`merge_sort` is *inexpressible*: no two-list traversal
  exists (merge needs interleaving), and no split primitive
  (`take`/`drop`, counting guards, parity) exists — see below.
"""

import pyantt as pa

v = pa.var


@pa.spec
def sorted(xs: list[int]):
    """Sortedness: `∀ i. ∀ j ∈ [i, len xs). xs[i] ≤ xs[j]`.

    Pairwise (non-adjacent) form — equivalent to adjacent-pairs by
    transitivity of `≤`, and the only form the subset can state:
    `xs[i + 1]` under a bound `i` is `get_elem?`-`Option`-sorted, not
    the `get_or` element payload (only the bare bound var is)."""
    return all(
        all(v.xs[i] <= v.xs[j] for j in pa.range(i, pa.len(v.xs)))
        for i in pa.range(pa.len(v.xs))
    )


# ---------------------------------------------------------------------
# What verifies
# ---------------------------------------------------------------------


@pa.contract(
    requires=pa.len(v.xs) <= 1,
    ensures=sorted(v.result) and pa.len(v.result) == pa.len(v.xs),
)
def sort_trivial(xs: list[int]) -> list[int]:
    """Every list of length ≤ 1 is sorted: the nested-∀ goal is vacuous
    (`i < len ≤ 1` forces `i = j = 0`), so the quantifier machinery
    closes it alone. Verified."""
    return xs


@pa.contract(ensures=sorted(v.result) and pa.len(v.result) == 2)
def sort_pair(x: int, y: int) -> list[int]:
    """The largest fully verified sort: two elements via `cond`. The
    result is a list *literal* under a Bool split — `grind` reduces the
    ∀-goal by case-splitting `x ≤ y`. Verified."""
    if x <= y:
        return [x, y]
    return [y, x]


# ---------------------------------------------------------------------
# `insert` — expressible; honest spec open at `insert_spec`
# ---------------------------------------------------------------------


@pa.contract(
    requires=sorted(v.ys),
    ensures=sorted(v.result) and pa.len(v.result) == pa.len(v.ys) + 1,
)
def insert(x: int, ys: list[int]) -> list[int]:
    """Insertion into a sorted list, written the only way the subset
    allows: a `for y in ys` with two `if`-guarded `append` accumulators
    (`lo`/`hi` get `ite`-guarded `[y]`-deltas — two generated shadow
    functions `insert_loop_1_e1`/`_e2`), concatenated around `[x]`.

    For sorted `ys` this is correct insertion: `lo` is the ≤-x prefix,
    `hi` the >-x suffix. What `insert_spec` cannot prove:

    - `sorted result`: needs `sorted(lo)`/`sorted(hi)` ("a filter of a
      sorted list is sorted") and the elementwise separation
      `∀ e ∈ lo. e ≤ x`, `∀ e ∈ hi. e > x` — all pointwise facts about
      the opaque generated shadows; no generated scaffold states them
      (`E_length` needs `len d ≡ 𝟙`, false for `ite`-deltas) and no
      Python-surface or stable-`.antt` artifact can name a generated
      `loop_*_e*` decl.
    - `len result ≡ len ys + 1`: needs `len lo + len hi ≡ len ys`
      (partition complementarity) — the same class of fact."""
    lo: list[int] = []
    hi: list[int] = []
    for y in ys:
        if y <= x:
            lo.append(y)
        else:
            hi.append(y)
    return lo + [x] + hi


# ---------------------------------------------------------------------
# `partition_sort` — the only decomposable sort the subset can write
# ---------------------------------------------------------------------


@pa.contract(
    ensures=sorted(v.result) and pa.len(v.result) == pa.len(v.xs),
    decreases=pa.len(v.xs),
)
def partition_sort(xs: list[int]) -> list[int]:
    """Quicksort-shaped sort: pivot = last element, 3-way partition by
    filtered comprehensions, recurse on the strict sublists.

    Why this is the only expressible recursive sort: the *only* list
    decomposition primitive is the `if`-guarded `for`-append, whose
    guard may mention just the element and captured constants — i.e.
    partition *by value*. There is no indexing, slicing, take/drop, or
    head/tail destructuring, so neither insertion-style structural
    recursion nor merge-style halving splits can be written at all.

    - `p`: the last element — the *only* element extractable from a
      list (a "recomputed" loop variable `p = x` gets the closed form
      `get_or xs (len xs - 1)`).
    - `decreases=pa.len(xs)` and the calls guarded by
      `len(lo) < len(xs)` / `len(hi) < len(xs)`: the guard conditions
      become hypotheses of the `partition_sort_size_*` goals, so the
      shrink obligations close by `omega` — **termination verifies**.
      (The guards always hold — `p ∈ xs` forces `eq` nonempty — but
      that membership fact is itself an unnameable shadow property, so
      the dead `return []`s stay: their `sorted []` goals are provable,
      keeping every open goal a *true* statement. The inner
      `return []` is also load-bearing syntactically: an `if` whose
      only returning branch is the *last* statement of its block and
      has no `else` gets its returned term silently dropped by the
      body compiler — without it the whole `partition_sort(lo) ++ …`
      call vanishes from the emitted function.)
    - What stays open (`partition_sort_rec_spec`, then
      `partition_sort_spec` downstream): `sorted (sort lo ++ eq ++
      sort hi)` needs the sortedness join — `sorted` of each recursive
      result (the IHs give it), `sorted eq` and the elementwise
      separation `lo ≤ p ≤ hi` (pointwise shadow facts — unreachable),
      plus `len lo + len eq + len hi ≡ len xs` for length
      preservation."""
    if len(xs) <= 1:
        return xs
    p = 0
    for x in xs:
        p = x
    lo = [y for y in xs if y < p]
    eq = [y for y in xs if y == p]
    hi = [y for y in xs if y > p]
    if len(lo) < len(xs):
        if len(hi) < len(xs):
            return partition_sort(lo) + eq + partition_sort(hi)
        return []
    return []


# ---------------------------------------------------------------------
# `insertion_sort` — INEXPRESSIBLE (kept as documentation, not code)
# ---------------------------------------------------------------------
#
#   def insertion_sort(xs: list[int]) -> list[int]:
#       out: list[int] = []
#       for x in xs:
#           out = insert(x, out)
#       return out
#
#   rejected at the `for`: "loop accumulator `out`'s update is not
#   affine — it must have the shape `out = out ± <delta>`". The `for`
#   engines accept only `a ⊕ d(x)` accumulator deltas (`d` free of
#   loop-carried names) — a general fold `a = f(a, x)` has no surface.
#
#   def insertion_sort_rec(xs: list[int]) -> list[int]:
#       if len(xs) <= 1:
#           return xs
#       return insert(xs[0], insertion_sort_rec(xs[1:]))
#
#   rejected at `xs[0]`/`xs[1:]`: "indexing a list/str/bytes value is a
#   proposition in PyAnTT — `xs[i]` exists only in contracts". No
#   head/tail destructuring exists, so no structural recursion on lists.
#
#   `while` can't rescue either form: `while` bodies may not contain
#   `for` loops, contract calls, or (for indexing) `xs[i]` at all.


# ---------------------------------------------------------------------
# `merge` / `merge_sort` — INEXPRESSIBLE
# ---------------------------------------------------------------------
#
#   def merge(a: list[int], b: list[int]) -> list[int]: ...
#
#   No formulation exists: merging needs a simultaneous traversal of
#   two lists; `for x in xs` walks exactly one spine, `while` cannot
#   index `a[i]`/`b[j]`, and there is no cons-pattern. Concatenation
#   `a ++ b` is the only two-list operator and it isn't a merge.
#
#   def merge_sort(xs: list[int]) -> list[int]:
#       if len(xs) <= 1:
#           return xs
#       left, right = xs[: len(xs) // 2], xs[len(xs) // 2 :]
#       return merge(merge_sort(left), merge_sort(right))
#
#   rejected at the slices; and even the alternatives fail: a
#   counting/`for` split needs a guard reading an accumulator
#   ("accumulator `out` reads another loop-carried variable"), an
#   alternating deal needs a parity flag (a coupled update), and a
#   partition *by value* is not a halving split — it's quicksort (i.e.
#   `partition_sort` above).
#
#   Corollary: `min`/`max` of a list are also inexpressible —
#   `m = min(m, x)` inside `for` is the same non-affine self-read, so
#   even selection-style building blocks are out of reach.
