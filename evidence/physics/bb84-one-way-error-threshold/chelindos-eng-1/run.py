#!/usr/bin/env python3
"""Exact-rational certificate for a lower bound on the one-way BB84 threshold.

Proves p* >= 1311510107/10000000000 = 0.1311510107 (and trivially p* <= 1/2)
using the m-bit noisy repetition code (Smith, Renes, Smolin 2008) with
local independent flip probability q = 499999/1000000 and exact integer /
Fraction interval arithmetic (no floating point, no external packages).

Summary of the certified proof (full derivation in README.md):
1. Worst-case Bell-diagonal state: for the m-bit noisy repetition code with
   flip probability q in (0, 1/2), announcing U = (X~_1 xor X~_2, ...,
   X~_1 xor X~_m) and keeping V = X~_1, the asymptotic one-way key rate
   satisfies (Smith, Renes, Smolin, PRL 100, 170502, 2008, Theorem 1)
       r(p) >= (1/m) * (H(V | E^m) - H(V | Y^m U)),
   where E^m consists of m independent copies of rho_0 (for V = 0) or
   rho_1 = Z rho_0 Z (for V = 1), with
       rho_0 = [[1 - p, (1 - 2q) sqrt(p(1 - p))],
                [(1 - 2q) sqrt(p(1 - p)), p]].
2. Bob's conditional entropy satisfies (via h(x) <= 2 sqrt(x(1-x)))
       H(V | Y^m U) <= B(p, q)^m,   B(p, q)^2 = 4 p~ (1 - p~),
   where p~ = p(1 - q) + (1 - p)q.
3. Eve's conditional entropy satisfies (via operator monotonicity of log
   and Klein's inequality, plus a self-contained Nussbaum-Szkola lower
   bound on minimum-error discrimination of rho_0^{otimes m}, rho_1^{otimes m})
       H(V | E^m) >= -log2(1 - p_err) >= p_err / ln(2) >= p_err
                  >= (w / sqrt(2 m)) * Q(p, q)^m,
   where w = sqrt(q(1 - q) p(1 - p)) and
       Q(p, q) = Tr(rho_0^{1/2} rho_1^{1/2})
               = ((1 - 2p)^2 + 16 (1 - 2q)^2 p(1 - p) w) / (1 - 16 w^2).
4. Therefore r(p) > 0 holds whenever there exists an integer m >= 1 with
       (Q(p, q)^2 / B(p, q)^2)^m > 2 m / w^2.
   We verify this inequality in exact rational arithmetic using a certified
   lower bound w_lo <= w, giving Q_lo <= Q(p, q), and rounded-down
   fixed-point binary exponentiation for (Q_lo^2 / B^2)^m.
"""
import json
import math
import sys
from fractions import Fraction


def sqrt_lower(x: Fraction, bits: int = 280) -> Fraction:
    """Return a rational w_lo > 0 (when x > 0) with w_lo^2 <= x."""
    assert x >= 0
    scale = 1 << bits
    num = (x.numerator << (2 * bits)) // x.denominator
    k = math.isqrt(num)
    w_lo = Fraction(k, scale)
    # Exact verification of the enclosure w_lo^2 <= x < (w_lo + 1/2^bits)^2.
    assert w_lo * w_lo <= x
    hi = Fraction(k + 1, scale)
    assert x < hi * hi
    return w_lo


def pow_lower(x: Fraction, exp: int, scale_bits: int = 280) -> Fraction:
    """Return a certified rational lower bound on x^exp for x >= 1, exp >= 0.

    Uses fixed-point arithmetic with scale S = 2^scale_bits; every floor
    division and right-shift rounds strictly toward zero, so the output is
    guaranteed <= x^exp.
    """
    assert x >= 1 and exp >= 0
    S = 1 << scale_bits
    base = (x.numerator * S) // x.denominator
    acc = S
    e = exp
    while e > 0:
        if e & 1:
            acc = (acc * base) >> scale_bits
        e >>= 1
        if e:
            base = (base * base) >> scale_bits
    return Fraction(acc, S)


def main() -> None:
    p = Fraction(1311510107, 10000000000)
    q = Fraction(499999, 1000000)
    assert Fraction(0) < p < Fraction(1, 2)
    assert Fraction(0) < q < Fraction(1, 2)

    # Bob's Bhattacharyya base squared: B^2 = 4 * p~ * (1 - p~).
    p_tilde = p * (1 - q) + (1 - p) * q
    B2 = 4 * p_tilde * (1 - p_tilde)
    assert Fraction(0) < B2 < Fraction(1)

    # Eve's quantum Chernoff coefficient lower bound Q_lo <= Q(p, q).
    w2 = q * (1 - q) * p * (1 - p)
    assert Fraction(0) < 16 * w2 < Fraction(1)
    w_lo = sqrt_lower(w2, bits=280)
    assert w_lo > 0

    q_num = (1 - 2 * p) ** 2 + 16 * (1 - 2 * q) ** 2 * p * (1 - p) * w_lo
    q_den = 1 - 16 * w2
    Q_lo = q_num / q_den
    assert Fraction(0) < Q_lo < Fraction(1)

    # Strict inequality Q_lo^2 > B^2 proves the asymptotic gap exists.
    Q_lo2 = Q_lo * Q_lo
    assert Q_lo2 > B2, "Q_lo^2 must strictly exceed B^2"
    ratio2 = Q_lo2 / B2
    assert ratio2 > 1

    # Find an explicit finite block length m certifying (Q_lo^2 / B^2)^m > 2m / w_lo^2.
    # Note w_lo <= w, so 2m / w_lo^2 >= 2m / w^2.
    w_lo2 = w_lo * w_lo
    m = 1
    found = False
    for _ in range(120):
        lhs = pow_lower(ratio2, m, scale_bits=280)
        rhs = Fraction(2 * m, 1) / w_lo2
        if lhs > rhs:
            found = True
            break
        m *= 2
    assert found, "Failed to find certifying block length m"

    diff = Q_lo2 - B2
    sys.stderr.write(
        f"p = {p}\n"
        f"q = {q}\n"
        f"m = {m}\n"
        f"Q_lo^2 > B^2 (exact rational diff numerator bits: {diff.numerator.bit_length()}, "
        f"den bits: {diff.denominator.bit_length()})\n"
        f"lhs > rhs verified in exact fixed-point / Fraction arithmetic.\n"
    )

    print(json.dumps({"interval": [f"{p.numerator}/{p.denominator}", "1/2"]}))


if __name__ == "__main__":
    main()
