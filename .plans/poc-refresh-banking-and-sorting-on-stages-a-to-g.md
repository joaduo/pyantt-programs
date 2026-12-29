<!-- project: pyantt-programs -->

# poc-refresh-banking-and-sorting-on-stages-a-to-g

# PoC refresh — banking + sorting on the post-stages-A–G subset

## Context

Stages A–G landed on pyantt `main` (A–F merged; G published on
`stage-g-named-aggregates-sum-in-contract` — **merge it first**). The
two PoCs in this repo still reflect the pre-stage subset:

- `banking/` carries the manual-proof scaffolding from before the
  rational cascade (`@pa.lemma(proof="specs/src/rat.antt#…")` for
  `sub_nonneg`/`add_nonneg`/`move_cons`, `tactics=` overrides). Stage F
  made linear-ℚ goals cascade-closable and stage G added `pa.sum` —
  `net_flow` can now name its aggregate.
- `examples/advanced/sorting.py` still has `insertion_sort`, `merge`,
  `merge_sort` commented out as inexpressible — written before folds
  (C), list destructuring (C), `take`/`drop`/slicing (D), two-list
  traversal (D), named loop shadows + ∀-instantiation (B), and
  adjacent-pair `sorted` (E) existed.

## Dependency

The path dep points at `../pyantt-stable` (branch `main-stable`), a
stable snapshot that lags `main`. First step: fast-forward
`pyantt-stable` to pyantt `main` HEAD **after** stage-g is merged
(or repoint the dep at the stage-g branch temporarily — prefer the
merge). Record the pyantt sha the verdicts were produced against.

## Workstream 1 — banking

1. Re-run `uv run pyantt check banking/` on the synced dep; record the
   baseline.
2. For each `@pa.lemma(proof=…)` in `banking/account.py` and
   `banking/ledger.py`: try dropping `proof=` so the statement gets a
   generated cascade proof. Keep `proof=` only where the goal still
   needs the hand proof — and say why in `docs/poc-banking.md`.
3. Rewrite specs that used `tactics=` workarounds to the default
   cascade where it now suffices (stage F's `rle` channel); keep
   `tactics=`/`term=` only where genuinely needed.
4. `net_flow`: state `ensures=result == pa.sum(txns)` (Fraction arm
   of the new primitive); apply `pa.sum` anywhere else an aggregate
   was previously unnameable.
5. Update `docs/poc-banking.md`: new verdict counts, which manual
   proofs survived and why, refreshed gap list (expected: empty or
   near-empty).

## Workstream 2 — sorting

1. Re-run `uv run pyantt check examples/advanced/sorting.py`; record
   baseline (was 40 admitted / 3 rejected).
2. Attempt `insertion_sort` in both shapes now available: the
   fold-accumulator form (`out = insert(x, out)` — likely still
   non-affine/rejected, verify) and structural recursion via `match`
   destructuring (stage C). Keep whichever expresses; document the
   other.
3. Attempt `merge` (two-list traversal, stage D) and `merge_sort`
   (`take`/`drop` halving split). Specs use the adjacent-pairs `sorted`
   form already in the file.
4. `insert_spec` / `partition_sort_rec_spec`: retry — stage B's
   ∀-instantiation + named shadows may close them now. If still open,
   state precisely which fact is missing (e.g. elementwise separation
   of shadow-built lists) rather than a vague "cascade can't".
5. Update `docs/poc-sorting.md`: new verdict table, which sorts now
   verify end-to-end, exact remaining open goals, refreshed reproduce
   block.

## Constraints

- English-only artifacts; specs must stay honest — never weaken a
  `sorted`/balance postcondition to make a decl pass; an unstatable or
  unprovable spec is a documented gap, not a deleted one.
- No changes to pyantt itself — this is a programs-repo refresh. If a
  PoC exposes a compiler bug, report it in the doc and stop that
  workstream rather than patching around it silently.
- `pa.sum` is only on stage-g — do not start before that merge lands.

## Done when

- `uv run pyantt check` green-or-documented on both PoCs against the
  synced dep; `docs/poc-banking.md` and `docs/poc-sorting.md` carry
  the new verdicts and a precise residual gap list.

## Status — completed

- **Dep**: stage G was already merged to pyantt `main`; `main-stable`
  couldn't fast-forward (no write access to `../pyantt-stable` on this
  machine), so the dep is repointed at `../pyantt-stable-ff`, a
  detached worktree pinned at sha `34c8026` — the recorded verdict
  basis.
- **Banking**: all `@pa.lemma(proof=…)` decls, `tactics=` overrides,
  and `banking/specs/` retired (stage F ℚ channel); `pa.sum` specs
  on `net_flow`/`post_all`; `deposits_only` len bound. Verdict
  `account.antt` 13/1 + `ledger.antt` 36/1 — the two rejections
  (`transfer_spec`, `pay_spec`) are an upstream ▸-feed reification
  `TypeMismatch` bug, minimal-repro'd and documented in
  `docs/poc-banking.md` (per constraints: reported, not patched).
- **Sorting**: 56 admitted / 10 rejected (was 40/3). `insertion_sort`
  (fold + match forms), `merge`, `merge_sort` all express now;
  termination verifies everywhere; all 10 rejections sit on the
  pointwise-shadow-facts frontier — documented per-decl in
  `docs/poc-sorting.md`.
