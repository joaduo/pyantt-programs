"""Auth PoC, module — password policy: bounds + code-point classes.

Passwords are `list[int]` code points (see `wrappers.py` for why not
`str`). `PasswordPolicy` is a frozen dataclass; `satisfies_policy`
combines a length check with required character classes counted by
`count_in_range`. The class counters' ensures are stated in the
`auth_specs` library's `policy_lib` vocabulary (`range_count`), written
in the same `foldr` shape the frontend emits so the generated
fold-characterization decls connect them by computation — the counters
are *proven*, only `wrappers`' crypto is trusted.
"""

from dataclasses import dataclass

import pyantt as pa

v = pa.var

# ASCII code-point bounds for the character classes the policy knows
# (kept as comments — module constants can't be named inside contract
# bodies, so the bounds appear as literals below):
#   digits  48–57  ('0'–'9')
#   upper   65–90  ('A'–'Z')
#   lower   97–122 ('a'–'z')


@dataclass(frozen=True)
class PasswordPolicy:
    """A password policy: length window + required character classes.

    `require_symbol` means "at least one code point outside the three
    listed ranges" (digits/upper/lower) — punctuation, spaces, controls
    all count.
    """

    min_len: int
    max_len: int
    require_digit: bool
    require_upper: bool
    require_symbol: bool


@pa.contract(
    requires=(v.lo >= 0, v.lo <= v.hi),
    ensures=pa.antt("auth_specs/src/policy_lib.antt", "range_count_of")(
        v.pw, v.lo, v.hi, v.result
    ),
    tactics=pa.tactics(
        "grind (linear, count_in_range_loop_ch_spec, count_in_range_n_fold)"
    ),
    unfolds=pa.unfolds(
        "auth.policy_lib.range_count", "auth.policy_lib.in_range"
    ),
)
def count_in_range(pw: list[int], lo: int, hi: int) -> int:
    """Count code points in `[lo, hi]` — proven against `range_count`.

    The body's `for`-fold emits `count_in_range_loop_ch(_spec)` +
    `count_in_range_n(_fold)` decls; `range_count`'s `foldr` is the same
    step, so after unfolding both the goal closes by computation —
    the `io_demo` `count_nl`/`newline_count` pattern.
    """
    n = 0
    for ch in pw:
        n = n + (1 if lo <= ch <= hi else 0)
    return n


@pa.spec
def policy_holds(pol: PasswordPolicy, pw: list[int]):
    """`pw` satisfies `pol` — the spec-level reading of the check below.

    Length inside `[min_len, max_len]` and every required class present
    at least once. Stated with `policy_lib` props so the counter
    lemmas (`range_count_of` in each counter's ensures) connect by
    unfolding.
    """
    return (
        (v.pol.min_len <= pa.len(v.pw) and pa.len(v.pw) <= v.pol.max_len)
        and (
            (not v.pol.require_digit)
            or pa.antt("auth_specs/src/policy_lib.antt", "has_range")(
                v.pw, 48, 57
            )
        )
        and (
            (not v.pol.require_upper)
            or pa.antt("auth_specs/src/policy_lib.antt", "has_range")(
                v.pw, 65, 90
            )
        )
        and (
            (not v.pol.require_symbol)
            or pa.antt("auth_specs/src/policy_lib.antt", "has_symbol")(v.pw)
        )
    )


@pa.contract(
    requires=(v.pol.min_len >= 0, v.pol.min_len <= v.pol.max_len),
    ensures=(
        # accepted ⇒ the policy holds
        (not v.result) or policy_holds(v.pol, v.pw),
        # each failure mode forces rejection — five shallow `⊎`s stay
        # inside `grind`'s case-split depth where one deep `⊎`-of-`⊎`
        # ("rejected ⇒ some requirement fails") does not
        (pa.len(v.pw) >= v.pol.min_len) or (v.result == False),
        (pa.len(v.pw) <= v.pol.max_len) or (v.result == False),
        (not v.pol.require_digit)
        or pa.antt("auth_specs/src/policy_lib.antt", "has_range")(
            v.pw, 48, 57
        )
        or (v.result == False),
        (not v.pol.require_upper)
        or pa.antt("auth_specs/src/policy_lib.antt", "has_range")(
            v.pw, 65, 90
        )
        or (v.result == False),
        (not v.pol.require_symbol)
        or pa.antt("auth_specs/src/policy_lib.antt", "has_symbol")(v.pw)
        or (v.result == False),
    ),
    tactics=pa.tactics("grind (linear, lengths) steps 12800000"),
    unfolds=pa.unfolds(
        "auth.policy_lib.range_count",
        "auth.policy_lib.symbol_count",
        "auth.policy_lib.in_range",
    ),
)
def satisfies_policy(pw: list[int], pol: PasswordPolicy) -> bool:
    """`true` iff `pw` meets `pol` — a decision procedure for
    `policy_holds`. The two ensures clauses state the full iff.

    "Symbol" is computed as `len − digits − upper − lower`: the three
    ranges are disjoint, so the remainder is exactly the code points in
    none of them.
    """
    digits = count_in_range(pw, 48, 57)
    uppers = count_in_range(pw, 65, 90)
    lowers = count_in_range(pw, 97, 122)
    symbols = len(pw) - digits - uppers - lowers
    ok_len = pol.min_len <= len(pw) <= pol.max_len
    ok_d = digits >= 1 or not pol.require_digit
    ok_u = uppers >= 1 or not pol.require_upper
    ok_s = symbols >= 1 or not pol.require_symbol
    return ok_len and ok_d and ok_u and ok_s
