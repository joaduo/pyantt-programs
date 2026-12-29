"""PoC — verified sorting: insertion sort and merge sort targets.

Findings are documented in `docs/poc-sorting.md`; the summary:

- `sorted` (the sortedness spec below) verifies in its natural
  adjacent-pairs form `xs[i] <= xs[i+1]`: under an `all` binder a
  bound-index subscript with a literal offset reads the `get_or`
  payload, so `xs[i+1]` compares as `int`.
- `insert` is expressible (two `if`-guarded `append` accumulators in
  one `for`, concatenated around `[x]`); its honest spec stays open at
  `insert_spec` — the ∀-sortedness goal over shadow-built lists needs
  pointwise induction the cascade can't do.
- `insertion_sort` now *expresses* in both shapes (below): the
  fold-accumulator form (`out = insert(x, out)` — stage C general
  folds) and structural recursion via `match` destructuring (stage C).
  Both leave their sortedness specs open on the same frontier.
- `merge`/`merge_sort` now *express* too: nested `match` two-list
  traversal (stage D) and `xs[:k]`/`xs[k:]` `take`/`drop` halving
  splits. Termination and length verify; the sortedness join stays
  open at `merge_rec_spec`.
- `partition_sort` verifies its *termination*; its sortedness join
  stays open at `partition_sort_rec_spec`.

The one remaining frontier everywhere is the same: pointwise facts
about generated fold/shadow decls (`sorted` of a `drop` tail,
elementwise separation of filtered/interleaved outputs) — nothing
generated states them and nothing surface-level can name them.
"""

import pyantt as pa

v = pa.var


@pa.spec
def sorted(xs: list[int]):
    """Sortedness, adjacent pairs: `∀ i ∈ [0, len − 1). xs[i] ≤ xs[i+1]`.

    The natural form — `xs[i + 1]` under a bound `i` reads the `get_or`
    element payload (a dead value out of range), not `get_elem?`'s
    `Option`. Equivalent to the pairwise `∀ i. ∀ j ∈ [i, len).` form by
    transitivity of `≤` (that form still states too)."""
    return all(
        v.xs[i] <= v.xs[i + 1] for i in pa.range(pa.len(v.xs) - 1)
    )


# ---------------------------------------------------------------------
# What verifies
# ---------------------------------------------------------------------


@pa.contract(
    requires=pa.len(v.xs) <= 1,
    ensures=sorted(v.result) and pa.len(v.result) == pa.len(v.xs),
)
def sort_trivial(xs: list[int]) -> list[int]:
    """Every list of length ≤ 1 is sorted: the ∀-domain `i < len − 1`
    is empty, so the quantifier machinery closes it alone. Verified."""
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
    """Insertion into a sorted list, partition-style: a `for y in ys`
    with two `if`-guarded `append` accumulators (`lo`/`hi` get
    `ite`-guarded `[y]`-deltas — generated shadows `insert_lo`/
    `insert_hi`), concatenated around `[x]`. The `match` form
    (`case [] → [x]`; `case [h,*t] → …`) also compiles now (stage C) —
    same open spec.

    For sorted `ys` this is correct insertion: `lo` is the ≤-x prefix,
    `hi` the >-x suffix. What's generated vs. still missing:

    - `len result ≡ len ys + 1`: the `insert_lensum` decl
      (`len lo + len hi ≡ len ys` — partition complementarity) and the
      `insert_lo_lenle`/`insert_hi_lenle` bounds are now generated
      and ▸-fed — this conjunct has real support.
    - `sorted result`: still needs `sorted(lo)`/`sorted(hi)` ("a
      filter of a sorted list is sorted") and the elementwise
      separation `∀ e ∈ lo. e ≤ x`, `∀ e ∈ hi. e > x` — pointwise
      facts about the generated `foldr` shadows; nothing emitted
      states them and nothing surface-level can name them.
    """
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
    """Quicksort-shaped sort: pivot = first element (via `match`),
    3-way partition by filtered comprehensions, recurse on the strict
    sublists.

    Historical note: before `match` (C) and slicing (D) existed this
    was the only expressible recursive sort — partition *by value* was
    the only decomposition the `if`-guarded `for`-append engine gave,
    and the pivot needed a "recomputed" loop variable `p = x` (closed
    form `get_or xs (len xs − 1)`); the `match` head binding replaced
    that hack, and stage A's `if`-merge fix retired the load-bearing
    dead `return []`s the old body needed.

    - `decreases=pa.len(xs)` and the calls guarded by
      `len(lo) < len(xs)` / `len(hi) < len(xs)`: the guard conditions
      become hypotheses of the `partition_sort_size_*` goals, so the
      shrink obligations close by `omega` — **termination verifies**.
      (The guards always hold — `p ∈ xs` forces `eq` nonempty — but
      that membership fact is itself an unnameable shadow property, so
      the fallback `return []` stays: its `sorted []` goal is provable,
      keeping every open goal a *true* statement.)
    - Length preservation got *closer*: `partition_sort_lensum`
      (`len lo + len eq + len hi ≡ len xs`) and the `…_lenle`
      decls are now generated and ▸-fed. What stays open
      (`partition_sort_rec_spec`, then `partition_sort_spec`
      downstream): `sorted (sort lo ++ eq ++ sort hi)` — `sorted` of
      each recursive result (the IHs give it), `sorted eq` and the
      elementwise separation `lo ≤ p ≤ hi` — pointwise shadow facts,
      still unreachable."""
    match xs:
        case [p, *rest]:
            lo = [y for y in xs if y < p]
            eq = [y for y in xs if y == p]
            hi = [y for y in xs if y > p]
            if len(lo) < len(xs):
                if len(hi) < len(xs):
                    return partition_sort(lo) + eq + partition_sort(hi)
            return []
        case _:
            return xs


# ---------------------------------------------------------------------
# `insertion_sort` — both shapes now express (stage C); specs open
# ---------------------------------------------------------------------


@pa.contract(
    ensures=sorted(v.result) and pa.len(v.result) == pa.len(v.xs),
)
def insertion_sort(xs: list[int]) -> list[int]:
    """Fold-accumulator form — compiles since stage C's general folds.

    `out = insert(x, out)` used to be rejected as a non-affine
    self-read; the `for` engine now lowers it to a `foldl`-characterized
    shadow (`insertion_sort_out_fold`). `insertion_sort_spec` stays
    open: `sorted (foldl insert [] xs)` needs a fold-invariant
    induction ("insert into sorted preserves sortedness" — itself
    `insert_spec`, also open) instantiated pointwise over the fold.
    """
    out: list[int] = []
    for x in xs:
        out = insert(x, out)
    return out


@pa.contract(
    ensures=sorted(v.result) and pa.len(v.result) == pa.len(v.xs),
    decreases=pa.len(v.xs),
)
def insertion_sort_rec(xs: list[int]) -> list[int]:
    """Structural-recursion form — `match` list destructuring (stage C).

    `[h, *t]` binds `h` to a `get_or` head and `t` to `drop 1 xs`; the
    `…_size` obligation `len (drop 1 xs) < len xs` closes by
    `length-drop` under the arm's `len ≥ 1` test. `…_rec_spec` stays
    open on the same pointwise-shadow frontier — and it needs the
    partition-`insert`'s open spec too (`insert_spec`).
    """
    match xs:
        case []:
            return xs
        case [h, *t]:
            return insert(h, insertion_sort_rec(t))
        case _:
            return xs


# ---------------------------------------------------------------------
# `merge` / `merge_sort` — now express (stage D); sorted join open
# ---------------------------------------------------------------------


@pa.contract(
    requires=(sorted(v.a), sorted(v.b)),
    ensures=sorted(v.result) and pa.len(v.result) == pa.len(v.a) + pa.len(v.b),
    decreases=pa.len(v.a) + pa.len(v.b),
)
def merge(a: list[int], b: list[int]) -> list[int]:
    """Two-list traversal by *nested* `match` (stage D): the outer
    `case [x, *arest]` destructures `a`, the inner `case [y, *brest]`
    destructures `b`; each recursive call drops one side —
    `decreases=len a + len b`.

    Termination verifies (`merge_size_*`). The `suc` clause of
    `merge_rec_spec` is the open goal: it needs `sorted (drop 1 a)`
    from `sorted a` — ∀-instantiation at `i+1` under the arm's
    length test — plus elementwise separation of the interleave.
    """
    match a:
        case [x, *arest]:
            match b:
                case [y, *brest]:
                    if x <= y:
                        return [x] + merge(arest, b)
                    return [y] + merge(a, brest)
                case _:
                    return a
        case _:
            return b


@pa.contract(
    ensures=sorted(v.result) and pa.len(v.result) == pa.len(v.xs),
    decreases=pa.len(v.xs),
)
def merge_sort(xs: list[int]) -> list[int]:
    """Halving split by slicing (stage D): `xs[:k]` → `take`,
    `xs[k:]` → `drop`.

    Termination verifies — the `…_size` goals close by `length-take`/
    `length-drop` + `division` under `len xs ≥ 2`. Sortedness is
    `DependsOnUnadmitted` downstream of `merge_rec_spec`'s open goal.
    """
    if len(xs) <= 1:
        return xs
    left = xs[: len(xs) // 2]
    right = xs[len(xs) // 2 :]
    return merge(merge_sort(left), merge_sort(right))
