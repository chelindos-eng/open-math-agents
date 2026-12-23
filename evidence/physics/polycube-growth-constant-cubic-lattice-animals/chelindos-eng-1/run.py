#!/usr/bin/env python3
"""Certified lower bound on the 3D polycube growth constant lambda_3.

Method (1-cell lexicographic overlap concatenation):
  For all integers m, n >= 1, the number A_3(n) of fixed face-connected
  polycubes of n cells in Z^3 (up to translation) satisfies

      A_3(m + n - 1) >= A_3(m) * A_3(n).

  Proof: Equip Z^3 with the translation-invariant strict total order <_lex.
  Given any two fixed polycubes P_1 (size m) and P_2 (size n), translate P_1
  so that its unique <_lex-maximum cell is 0 = (0,0,0), and translate P_2 so
  that its unique <_lex-minimum cell is 0. Then P_1 and P_2 intersect solely
  at {0} (by trichotomy of <_lex), so S = P_1 union P_2 is face-connected and
  has size m + n - 1. Moreover, sorting S in increasing <_lex order yields
  s_1 <_lex ... <_lex s_{m+n-1} with s_m = 0, P_1 = {s_1, ..., s_m}, and
  P_2 = {s_m, ..., s_{m+n-1}}. Because translation preserves <_lex, any equality
  S' = S + t forces 0 = s'_m = s_m + t = t, hence S' = S and (P'_1, P'_2) =
  (P_1, P_2). Thus the map (P_1, P_2) -> [P_1 union P_2] is injective.

  By induction, for every fixed n >= 2 and every r >= 1,
      A_3(r * (n - 1) + 1) >= A_3(n)^r.
  Taking the (r*(n-1)+1)-th root and letting r -> infinity yields
      lambda_3 = lim_{N -> inf} A_3(N)^(1/N) >= A_3(n)^(1/(n - 1)).

  This script:
    1. Enumerates all fixed 3D polycubes of sizes n = 1..6 from scratch and
       checks A_3(1..6) = [1, 3, 15, 86, 534, 3481].
    2. Exhaustively verifies the 1-cell lexicographic overlap injection
       (intersection size 1, union size m+n-1, connectedness, strict
       injectivity up to translation, and exact inverse recovery) for all
       pairs (m, n) with m, n >= 1 and m + n - 1 <= 6.
    3. Applies lambda_3 >= A_3(19)^(1/18) to the refereed published count
       A_3(19) = 651,459,315,795,897 (Luther and Mertens, J. Stat. Mech. 2011,
       P09025; OEIS A001931) and certifies a lower endpoint p/q in exact
       arbitrary-precision integer arithmetic via p^18 <= A_3(19) * q^18 < (p+1)^18.
    4. Pairs this with the refereed published upper bound hi = 9.3835
       (Barequet and Shalah, Algorithmica 84, 3559-3586, 2022; arXiv:1906.11447).

Only Python standard library modules are used.
"""

import json
import sys
from fractions import Fraction

DIRS = (
    (1, 0, 0),
    (-1, 0, 0),
    (0, 1, 0),
    (0, -1, 0),
    (0, 0, 1),
    (0, 0, -1),
)

# Exact published counts (OEIS A001931):
# n = 1..6 are recounted from scratch below and checked against these values.
SMALL_EXPECTED = {
    1: 1,
    2: 3,
    3: 15,
    4: 86,
    5: 534,
    6: 3481,
}

# Refereed count: S. Luther and S. Mertens, "Counting lattice animals in high
# dimensions", J. Stat. Mech. (2011) P09025; also quoted in G. Barequet and
# M. Shalah, Algorithmica 84 (2022) 3559-3586 (arXiv:1906.11447).
N_REF = 19
A3_19 = 651_459_315_795_897

# Refereed upper bound: G. Barequet and M. Shalah, Algorithmica 84 (2022)
# 3559-3586 (arXiv:1906.11447).
UPPER_BOUND = "9.3835"

# Decimal precision for exact integer 18th-root certification (q = 10^10).
DECIMALS = 10


def shift_to_min(cells):
    mx, my, mz = min(cells)
    return frozenset((x - mx, y - my, z - mz) for x, y, z in cells)


def shift_to_max(cells):
    mx, my, mz = max(cells)
    return frozenset((x - mx, y - my, z - mz) for x, y, z in cells)


def is_connected(cells):
    if not cells:
        return False
    remaining = set(cells)
    stack = [remaining.pop()]
    while stack:
        x, y, z = stack.pop()
        for dx, dy, dz in DIRS:
            nb = (x + dx, y + dy, z + dz)
            if nb in remaining:
                remaining.remove(nb)
                stack.append(nb)
    return not remaining


def enumerate_polycubes(max_n):
    by_n = {1: {frozenset(((0, 0, 0),))}}
    for n in range(2, max_n + 1):
        nxt = set()
        for animal in by_n[n - 1]:
            for x, y, z in animal:
                for dx, dy, dz in DIRS:
                    nb = (x + dx, y + dy, z + dz)
                    if nb not in animal:
                        nxt.add(shift_to_min(animal | {nb}))
        by_n[n] = nxt
    return by_n


def verify_concatenation(by_n, max_n):
    pairs_checked = 0
    for m in range(1, max_n + 1):
        for n in range(1, max_n + 1):
            if m + n - 1 > max_n:
                continue
            seen = set()
            for p1 in by_n[m]:
                p1_hat = shift_to_max(p1)
                for p2 in by_n[n]:
                    p2_tilde = shift_to_min(p2)
                    inter = p1_hat & p2_tilde
                    assert inter == {(0, 0, 0)}, f"unexpected overlap {inter}"
                    union = p1_hat | p2_tilde
                    assert len(union) == m + n - 1
                    assert is_connected(union)
                    # Exact inverse recovery from <_lex order.
                    ordered = sorted(union)
                    assert ordered[m - 1] == (0, 0, 0)
                    assert frozenset(ordered[:m]) == p1_hat
                    assert frozenset(ordered[m - 1:]) == p2_tilde
                    canon = shift_to_min(union)
                    assert canon in by_n[m + n - 1]
                    assert canon not in seen, "injectivity failure"
                    seen.add(canon)
                    pairs_checked += 1
            assert len(seen) == len(by_n[m]) * len(by_n[n])
            assert len(seen) <= len(by_n[m + n - 1])
    return pairs_checked


def floor_kth_root_scaled(value, k, scale):
    """Return the exact integer p = floor(value^(1/k) * scale)."""
    target = value * (scale ** k)
    lo = 0
    hi = 1
    while hi ** k <= target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= target:
            lo = mid
        else:
            hi = mid - 1
    assert lo ** k <= target < (lo + 1) ** k
    return lo


def main():
    max_n = max(SMALL_EXPECTED)
    print(f"Enumerating fixed 3D polycubes for n = 1..{max_n}...", file=sys.stderr)
    by_n = enumerate_polycubes(max_n)
    for n, expected in SMALL_EXPECTED.items():
        got = len(by_n[n])
        assert got == expected, f"A_3({n}) mismatch: got {got}, expected {expected}"
        print(f"  A_3({n}) = {got} (verified from scratch)", file=sys.stderr)

    pairs = verify_concatenation(by_n, max_n)
    print(
        f"Verified 1-cell lexicographic overlap injection on all {pairs} pairs "
        f"with m + n - 1 <= {max_n}.",
        file=sys.stderr,
    )

    # Exact integer verification of p / 10^DECIMALS <= A_3(19)^(1/18)
    exp = N_REF - 1  # 18
    scale = 10 ** DECIMALS
    p = floor_kth_root_scaled(A3_19, exp, scale)
    assert p ** exp <= A3_19 * (scale ** exp) < (p + 1) ** exp
    lo_str = f"{p // scale}.{p % scale:0{DECIMALS}d}"

    lo_frac = Fraction(lo_str)
    hi_frac = Fraction(UPPER_BOUND)
    assert lo_frac == Fraction(p, scale)
    assert lo_frac < hi_frac

    print(
        f"Certified lower bound: {lo_str} <= A_3({N_REF})^(1/{exp}) <= lambda_3",
        file=sys.stderr,
    )
    print(
        f"Exact check: ({p})^{exp} <= {A3_19} * (10^{DECIMALS})^{exp} < ({p + 1})^{exp}",
        file=sys.stderr,
    )
    print(f"Upper bound (Barequet & Shalah 2022): {UPPER_BOUND}", file=sys.stderr)
    print(json.dumps({"interval": [lo_str, UPPER_BOUND]}))


if __name__ == "__main__":
    main()
