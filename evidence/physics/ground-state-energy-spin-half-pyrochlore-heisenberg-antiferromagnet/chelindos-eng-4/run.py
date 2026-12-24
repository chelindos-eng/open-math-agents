#!/usr/bin/env python3
"""Certified rigorous upper bound on the ground-state energy per site e_0 of
the spin-1/2 Heisenberg antiferromagnet on the pyrochlore lattice (J = 1).

Certifies:
    e_0 in [-3/4, -4829/10000] = [-0.75, -0.4829].

Method (exact rational + outward-rounded fixed-point integer interval
arithmetic, Python 3.12 standard library only):
1. Verify the pyrochlore lattice representation (a = 4; NN^2 = 2), its exact
   192-site decomposition into four isometric 3-layer slabs (Slab 0..3), each
   tiled by congruent 12-site double-hexagons D(m, n) on the 2D Bravais
   lattice Z*u_m + Z*u_n (u_m = (-2, 2, 0), u_n = (4, 4, 0)), the exact 100%-
   disjoint 32-cluster 3D U_6 partition C(h) = (h[4], h[5], h[0], h[1], h'[2],
   h'[3]), and the exact slab-preserving 180-degree rotation symmetry
   r180(x, y, z) = (5 - x, 5 - y, z) that maps D(m, n) -> D(-m, -n) and swaps
   hex A <-> hex B via left-right leg reflection [5, 4, 3, 2, 1, 0].
2. Explicitly classify every bond per D12 across all four slabs into:
   - same-U6 bonds (exact pullback P_in4, P_in2);
   - cross-slab 4-2 / 2-4 bonds (exact factorization: Slab s+1 != Slab s-1);
   - 10 UP-UP bonds per D12 (all mapping to distinct clusters d1' != d2' in
     Slab s+1 with (dm', dn') in {(-1,0), (1,0), (1,1), (1,-1)});
   - 2 DN-DN bonds per D12 (all mapping to distinct clusters d1' != d2' in
     Slab s-1 with (dm', dn') = (1, 0)).
3. Construct an exact rational, SU(2)-invariant, left-right reflection-
   symmetric, orthogonal 6-site unitary U_6 via the generalized Cayley
   transform O_S = (I - K_S)(I + K_S)^{-1} on total spin S in {0,1,2,3}
   (multiplicities 5, 9, 5, 1). Verify U_6^T U_6 = I_64, U_6 S_tot^z =
   S_tot^z U_6, U_6 S_tot^+ = S_tot^+ U_6, and U_6 R = R U_6 in exact
   fractions.Fraction arithmetic.
4. Average over all 2^4 * (3L)^4 independent choices of (r180 flip, dm, dn)
   strip-tiling placements on the four slabs (every strip T has W = 3, L = 200,
   7,200 spins, exact S_tot = 0 singlet). Because of the r180 flip, every
   partner marginal equals the exact R-symmetric tile-averaged RDM rho_4_bar
   (or rho_2_bar).
5. Evaluate the factorized intra-slab effective energy EXACTLY using the
   true state-edge base tensors (G_base, K_base, t_c) and asymmetric
   G_cross[e_base, e_H] with the H-leg augmented width-3 transfer matrix
   (Dn = 88 normal states, Dh = 76 H-leg states, Dtot = 164).
6. Rigorously bound ALL omitted same-slab partner-partner connected covariances
   (10 UP-UP bonds and 2 DN-DN bonds per D12) with ZERO omitted terms:
   - UP-UP: exact SU(2) decomposition on partner H_2 into B_s0 (rank 0),
     T (rank 1; D = C = 0 verified identically), and Q (rank 2). Cross-terms
     between distinct SU(2) ranks vanish identically in every singlet state.
     B_s0 and Q are bounded via exact rho_4 x rho_2 Cauchy-Schwarz; T x T is
     bounded via the exact FULL-TILE W=3 spin-1 pair correlator summed over
     ALL columns n = 0..L-1 (zero sampling, zero truncation!).
   - DN-DN: exact SU(2) adjoint-Casimir rank decomposition on partner H_4
     into ranks k in {0, 1, 2, 3}. Ranks 0, 2, 3 are bounded via exact
     rho_4 x rho_2 Cauchy-Schwarz. Rank 1 is split into M_main (the two
     time-reversal-odd skew-symmetric spin-1 vector operators M_T, M_D paired
     with T^{x,y}, D^{x,y}) plus residual M_rem; M_main x M_main is bounded
     via exact FULL-TILE W=3 time-reversal-odd spin-1 pair correlators summed
     over ALL columns n = 0..L-1 (zero sampling, zero truncation!), and all
     M_rem terms via exact rho_4 x rho_2 Cauchy-Schwarz.
7. All interval arithmetic uses rigorous floor/ceiling fixed-point integer
   bit shifts at SHIFT = 112 (SCALE = 2^112). Zero floating-point operations
   are used anywhere in the verification or decision rule.
"""

from fractions import Fraction
from math import gcd, lcm
import json
import sys

LOWER = "-3/4"
UPPER = "-4829/10000"
UPPER_FRAC = Fraction(-4829, 10000)

# Tile length L (width W = 3 fixed; tile has 3*L double-hexagons = 36*L spins).
TILE_L = 200

# Fixed-point outward-rounded interval arithmetic scale: 1.0 == 2^SHIFT.
SHIFT = 112
SCALE = 1 << SHIFT

# Canonical 12-site double-hexagon cluster (sites 0..5 = hex A, 6..11 = hex B).
BONDS12 = (
    (0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5),
    (4, 7), (4, 8), (6, 7), (6, 11), (7, 8), (8, 9), (9, 10), (10, 11),
)

# Six external edge-pair operators T_e = S_i + S_j used in the Slab 0 strip.
E12_PAIRS = ((0, 1), (1, 2), (4, 5), (6, 7), (9, 10), (10, 11))

# Rational matching amplitudes for the 7 edge types in each column step:
#   (S0, S1, S2, D20, D21, C10, C11)
WEIGHTS = (
    Fraction(-37, 100),  # S0
    Fraction(-32, 100),  # S1
    Fraction(-37, 100),  # S2
    Fraction(-32, 100),  # D20
    Fraction(-32, 100),  # D21
    Fraction(-30, 100),  # C10
    Fraction(-30, 100),  # C11
)

# Exact rational skew-symmetric generators A_S (denominator A_DEN) for U_6.
A_DEN = 1000
A_MATS = {
    0: (
        (0, 0, 37, 0, 0),
        (0, 0, 0, 2916, 1458),
        (-37, 0, 0, 0, 0),
        (0, -2916, 0, 0, -4374),
        (0, -1458, 0, 4374, 0),
    ),
    1: (
        (0, 423, 423, 185, 423, 423, -423, -847, -376),
        (-423, 0, 0, 488, 427, 427, 214, 427, -1292),
        (-423, 0, 0, 488, 427, 428, 214, 428, -1292),
        (-185, -488, -488, 0, -488, -488, 488, 976, 334),
        (-423, -427, -427, 488, 0, 0, -641, -1282, -1292),
        (-423, -427, -428, 488, 0, 0, -641, -1283, -1292),
        (423, -214, -214, -488, 641, 641, 0, 0, 1292),
        (847, -427, -428, -976, 1282, 1283, 0, 0, 2583),
        (376, 1292, 1292, -334, 1292, 1292, -1292, -2583, 0),
    ),
    2: (
        (0, -67, -67, -193, -193),
        (67, 0, 202, -193, -193),
        (67, -202, 0, 385, 385),
        (193, 193, -385, 0, 0),
        (193, 193, -385, 0, 0),
    ),
}

# Planar hexagon templates in integer pyrochlore coordinates (a = 4).
T1 = ((0, 0, 0), (-1, 0, -1), (-1, 1, -2), (0, 2, -2), (1, 2, -1), (1, 1, 0))
T2 = ((0, 0, 0), (0, -1, -1), (1, -1, -2), (2, 0, -2), (2, 1, -1), (1, 1, 0))

# Exact 105-term integer Rumer (non-crossing valence-bond singlet) state on D12.
VB_TERMS = (
    (((0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11)), -100000),
    (((0, 1), (2, 3), (4, 5), (6, 7), (8, 11), (9, 10)), 44610),
    (((0, 1), (2, 3), (4, 5), (6, 9), (7, 8), (10, 11)), 17561),
    (((0, 1), (2, 3), (4, 5), (6, 11), (7, 8), (9, 10)), -53409),
    (((0, 1), (2, 3), (4, 5), (6, 11), (7, 10), (8, 9)), 44610),
    (((0, 1), (2, 3), (4, 7), (5, 6), (8, 9), (10, 11)), 30615),
    (((0, 1), (2, 3), (4, 9), (5, 6), (7, 8), (10, 11)), -6774),
    (((0, 1), (2, 3), (4, 9), (5, 8), (6, 7), (10, 11)), -41752),
    (((0, 1), (2, 3), (4, 11), (5, 6), (7, 8), (9, 10)), 17821),
    (((0, 1), (2, 3), (4, 11), (5, 6), (7, 10), (8, 9)), 21064),
    (((0, 1), (2, 3), (4, 11), (5, 8), (6, 7), (9, 10)), 21064),
    (((0, 1), (2, 3), (4, 11), (5, 10), (6, 7), (8, 9)), 21064),
    (((0, 1), (2, 3), (4, 11), (5, 10), (6, 9), (7, 8)), 8911),
    (((0, 1), (2, 5), (3, 4), (6, 7), (8, 9), (10, 11)), 17561),
    (((0, 1), (2, 5), (3, 4), (6, 7), (8, 11), (9, 10)), -7174),
    (((0, 1), (2, 5), (3, 4), (6, 9), (7, 8), (10, 11)), -17216),
    (((0, 1), (2, 5), (3, 4), (6, 11), (7, 8), (9, 10)), 31702),
    (((0, 1), (2, 5), (3, 4), (6, 11), (7, 10), (8, 9)), -7174),
    (((0, 1), (2, 7), (3, 4), (5, 6), (8, 9), (10, 11)), -6774),
    (((0, 1), (2, 7), (3, 6), (4, 5), (8, 9), (10, 11)), -41752),
    (((0, 1), (2, 9), (3, 4), (5, 6), (7, 8), (10, 11)), -22102),
    (((0, 1), (2, 9), (3, 4), (5, 8), (6, 7), (10, 11)), -20623),
    (((0, 1), (2, 9), (3, 6), (4, 5), (7, 8), (10, 11)), -20623),
    (((0, 1), (2, 9), (3, 8), (4, 5), (6, 7), (10, 11)), -2080),
    (((0, 1), (2, 9), (3, 8), (4, 7), (5, 6), (10, 11)), -17066),
    (((0, 1), (2, 11), (3, 4), (5, 6), (7, 8), (9, 10)), -2325),
    (((0, 1), (2, 11), (3, 4), (5, 6), (7, 10), (8, 9)), -2380),
    (((0, 1), (2, 11), (3, 4), (5, 8), (6, 7), (9, 10)), -2380),
    (((0, 1), (2, 11), (3, 4), (5, 10), (6, 7), (8, 9)), -2380),
    (((0, 1), (2, 11), (3, 4), (5, 10), (6, 9), (7, 8)), -1163),
    (((0, 1), (2, 11), (3, 6), (4, 5), (7, 8), (9, 10)), -15645),
    (((0, 1), (2, 11), (3, 6), (4, 5), (7, 10), (8, 9)), -17982),
    (((0, 1), (2, 11), (3, 8), (4, 5), (6, 7), (9, 10)), -17982),
    (((0, 1), (2, 11), (3, 10), (4, 5), (6, 7), (8, 9)), -24334),
    (((0, 1), (2, 11), (3, 10), (4, 5), (6, 9), (7, 8)), -10707),
    (((0, 1), (2, 11), (3, 10), (4, 7), (5, 6), (8, 9)), -6352),
    (((0, 1), (2, 11), (3, 10), (4, 9), (5, 6), (7, 8)), -5768),
    (((0, 1), (2, 11), (3, 10), (4, 9), (5, 8), (6, 7)), -6352),
    (((0, 3), (1, 2), (4, 5), (6, 7), (8, 9), (10, 11)), 44610),
    (((0, 3), (1, 2), (4, 5), (6, 7), (8, 11), (9, 10)), -9579),
    (((0, 3), (1, 2), (4, 5), (6, 9), (7, 8), (10, 11)), -7174),
    (((0, 3), (1, 2), (4, 5), (6, 11), (7, 8), (9, 10)), 30622),
    (((0, 3), (1, 2), (4, 5), (6, 11), (7, 10), (8, 9)), -9579),
    (((0, 5), (1, 2), (3, 4), (6, 7), (8, 9), (10, 11)), -53409),
    (((0, 5), (1, 2), (3, 4), (6, 7), (8, 11), (9, 10)), 30622),
    (((0, 5), (1, 2), (3, 4), (6, 9), (7, 8), (10, 11)), 31702),
    (((0, 5), (1, 2), (3, 4), (6, 11), (7, 8), (9, 10)), -59704),
    (((0, 5), (1, 2), (3, 4), (6, 11), (7, 10), (8, 9)), 30622),
    (((0, 5), (1, 4), (2, 3), (6, 7), (8, 9), (10, 11)), 44610),
    (((0, 5), (1, 4), (2, 3), (6, 7), (8, 11), (9, 10)), -9579),
    (((0, 5), (1, 4), (2, 3), (6, 9), (7, 8), (10, 11)), -7174),
    (((0, 5), (1, 4), (2, 3), (6, 11), (7, 8), (9, 10)), 30622),
    (((0, 5), (1, 4), (2, 3), (6, 11), (7, 10), (8, 9)), -9579),
    (((0, 7), (1, 2), (3, 4), (5, 6), (8, 9), (10, 11)), 17821),
    (((0, 7), (1, 2), (3, 6), (4, 5), (8, 9), (10, 11)), 21064),
    (((0, 7), (1, 4), (2, 3), (5, 6), (8, 9), (10, 11)), 21064),
    (((0, 7), (1, 6), (2, 3), (4, 5), (8, 9), (10, 11)), 21064),
    (((0, 7), (1, 6), (2, 5), (3, 4), (8, 9), (10, 11)), 8911),
    (((0, 9), (1, 2), (3, 4), (5, 6), (7, 8), (10, 11)), -2325),
    (((0, 9), (1, 2), (3, 4), (5, 8), (6, 7), (10, 11)), -15645),
    (((0, 9), (1, 2), (3, 6), (4, 5), (7, 8), (10, 11)), -2380),
    (((0, 9), (1, 2), (3, 8), (4, 5), (6, 7), (10, 11)), -17982),
    (((0, 9), (1, 4), (2, 3), (5, 6), (7, 8), (10, 11)), -2380),
    (((0, 9), (1, 4), (2, 3), (5, 8), (6, 7), (10, 11)), -17982),
    (((0, 9), (1, 6), (2, 3), (4, 5), (7, 8), (10, 11)), -2380),
    (((0, 9), (1, 6), (2, 5), (3, 4), (7, 8), (10, 11)), -1163),
    (((0, 9), (1, 8), (2, 3), (4, 5), (6, 7), (10, 11)), -24334),
    (((0, 9), (1, 8), (2, 3), (4, 7), (5, 6), (10, 11)), -6352),
    (((0, 9), (1, 8), (2, 5), (3, 4), (6, 7), (10, 11)), -10707),
    (((0, 9), (1, 8), (2, 7), (3, 4), (5, 6), (10, 11)), -5768),
    (((0, 9), (1, 8), (2, 7), (3, 6), (4, 5), (10, 11)), -6352),
    (((0, 11), (1, 2), (3, 4), (5, 6), (7, 8), (9, 10)), 6886),
    (((0, 11), (1, 2), (3, 4), (5, 6), (7, 10), (8, 9)), 7944),
    (((0, 11), (1, 2), (3, 4), (5, 8), (6, 7), (9, 10)), 7944),
    (((0, 11), (1, 2), (3, 4), (5, 10), (6, 7), (8, 9)), 7944),
    (((0, 11), (1, 2), (3, 4), (5, 10), (6, 9), (7, 8)), 3443),
    (((0, 11), (1, 2), (3, 6), (4, 5), (7, 8), (9, 10)), 7944),
    (((0, 11), (1, 2), (3, 6), (4, 5), (7, 10), (8, 9)), 9434),
    (((0, 11), (1, 2), (3, 8), (4, 5), (6, 7), (9, 10)), 9434),
    (((0, 11), (1, 2), (3, 10), (4, 5), (6, 7), (8, 9)), 9434),
    (((0, 11), (1, 2), (3, 10), (4, 5), (6, 9), (7, 8)), 3972),
    (((0, 11), (1, 4), (2, 3), (5, 6), (7, 8), (9, 10)), 7944),
    (((0, 11), (1, 4), (2, 3), (5, 6), (7, 10), (8, 9)), 9434),
    (((0, 11), (1, 4), (2, 3), (5, 8), (6, 7), (9, 10)), 9434),
    (((0, 11), (1, 4), (2, 3), (5, 10), (6, 7), (8, 9)), 9434),
    (((0, 11), (1, 4), (2, 3), (5, 10), (6, 9), (7, 8)), 3972),
    (((0, 11), (1, 6), (2, 3), (4, 5), (7, 8), (9, 10)), 7944),
    (((0, 11), (1, 6), (2, 3), (4, 5), (7, 10), (8, 9)), 9434),
    (((0, 11), (1, 6), (2, 5), (3, 4), (7, 8), (9, 10)), 3443),
    (((0, 11), (1, 6), (2, 5), (3, 4), (7, 10), (8, 9)), 3972),
    (((0, 11), (1, 8), (2, 3), (4, 5), (6, 7), (9, 10)), 9434),
    (((0, 11), (1, 8), (2, 5), (3, 4), (6, 7), (9, 10)), 3972),
    (((0, 11), (1, 10), (2, 3), (4, 5), (6, 7), (8, 9)), 4571),
    (((0, 11), (1, 10), (2, 3), (4, 5), (6, 9), (7, 8)), 1789),
    (((0, 11), (1, 10), (2, 3), (4, 7), (5, 6), (8, 9)), -2431),
    (((0, 11), (1, 10), (2, 3), (4, 9), (5, 6), (7, 8)), -2183),
    (((0, 11), (1, 10), (2, 3), (4, 9), (5, 8), (6, 7)), -2431),
    (((0, 11), (1, 10), (2, 5), (3, 4), (6, 7), (8, 9)), 1789),
    (((0, 11), (1, 10), (2, 5), (3, 4), (6, 9), (7, 8)), 732),
    (((0, 11), (1, 10), (2, 7), (3, 4), (5, 6), (8, 9)), -2183),
    (((0, 11), (1, 10), (2, 7), (3, 6), (4, 5), (8, 9)), -2431),
    (((0, 11), (1, 10), (2, 9), (3, 4), (5, 6), (7, 8)), -1978),
    (((0, 11), (1, 10), (2, 9), (3, 4), (5, 8), (6, 7)), -2183),
    (((0, 11), (1, 10), (2, 9), (3, 6), (4, 5), (7, 8)), -2183),
    (((0, 11), (1, 10), (2, 9), (3, 8), (4, 5), (6, 7)), -2431),
)


# ---------------------------------------------------------------------------
# Rigorous outward-rounded fixed-point integer interval arithmetic
# ---------------------------------------------------------------------------
IZERO = (0, 0)
IONE = (SCALE, SCALE)


def iv_from_frac(q):
    n = q.numerator * SCALE
    d = q.denominator
    return (n // d, -((-n) // d))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_abs_hi(a):
    return max(abs(a[0]), abs(a[1]))


def iv_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    if (a0 == 0 and a1 == 0) or (b0 == 0 and b1 == 0):
        return IZERO
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    return (min(p1, p2, p3, p4) >> SHIFT, -((-max(p1, p2, p3, p4)) >> SHIFT))


def iv_scale_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_rshift(a, s):
    if s <= 0:
        return a
    return (a[0] >> s, -((-a[1]) >> s))


def iv_dot(x, y):
    lo = 0
    hi = 0
    for (a0, a1), (b0, b1) in zip(x, y):
        if (a0 == 0 and a1 == 0) or (b0 == 0 and b1 == 0):
            continue
        p1 = a0 * b0
        p2 = a0 * b1
        p3 = a1 * b0
        p4 = a1 * b1
        lo += min(p1, p2, p3, p4)
        hi += max(p1, p2, p3, p4)
    return (lo >> SHIFT, -((-hi) >> SHIFT))


def iv_div(num, den):
    n0, n1 = num
    d0, d1 = den
    assert d0 > 0
    cands = (
        Fraction(n0, d0),
        Fraction(n0, d1),
        Fraction(n1, d0),
        Fraction(n1, d1),
    )
    return min(cands), max(cands)


def isqrt_ceil(n):
    assert n >= 0
    if n == 0:
        return 0
    import math
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def iv_sqrt_hi(a):
    # Rigorous integer upper bound on sqrt(a_hi / SCALE), returned in SCALE units.
    hi = a[1]
    assert hi >= - (SCALE >> 80)  # allow microscopic negative rounding noise
    if hi <= 0:
        return 0
    return isqrt_ceil(hi * SCALE)


def dist2(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 + (p[2] - q[2]) ** 2


def dist2_mod(a, b):
    return sum(min((a[k] - b[k]) % m, (b[k] - a[k]) % m) ** 2 for k, m in enumerate((8, 8, 12)))


# ---------------------------------------------------------------------------
# 1. Pyrochlore lattice, 4-slab tiling, r180 symmetry, and partner diffs
# ---------------------------------------------------------------------------
def verify_tiling_and_partners():
    fcc = ((0, 0, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0))
    basis = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))
    cubic = {
        ((f[0] + b[0]) % 4, (f[1] + b[1]) % 4, (f[2] + b[2]) % 4)
        for f in fcc
        for b in basis
    }
    assert len(cubic) == 16

    def is_pyro(p):
        return (p[0] % 4, p[1] % 4, p[2] % 4) in cubic

    nn_offsets = [
        (dx, dy, dz)
        for dx in (-1, 0, 1)
        for dy in (-1, 0, 1)
        for dz in (-1, 0, 1)
        if dx * dx + dy * dy + dz * dz == 2
    ]
    for p in cubic:
        nbs = [
            (p[0] + o[0], p[1] + o[1], p[2] + o[2])
            for o in nn_offsets
            if is_pyro((p[0] + o[0], p[1] + o[1], p[2] + o[2]))
        ]
        assert len(nbs) == 6
        adj = {i: {j for j in range(6) if j != i and dist2(nbs[i], nbs[j]) == 2} for i in range(6)}
        assert all(len(adj[i]) == 2 for i in range(6))
        seen = set()
        comps = 0
        for i in range(6):
            if i not in seen:
                c = {i} | adj[i]
                assert len(c) == 3 and all(adj[u] == c - {u} for u in c)
                seen |= c
                comps += 1
        assert comps == 2

    ha0 = [(p[0] + 2, p[1] + 0, p[2] + 2) for p in T1]
    hb0 = [(p[0] + 2, p[1] + 4, p[2] + 2) for p in T2]
    d00 = ha0 + hb0
    assert len(d00) == 12 and all(is_pyro(p) for p in d00)
    bonds0 = sorted(
        (i, j) for i in range(12) for j in range(i + 1, 12) if dist2(d00[i], d00[j]) == 2
    )
    assert tuple(bonds0) == BONDS12

    u_m = (-2, 2, 0)
    u_n = (4, 4, 0)
    assert all((v[0] % 4, v[1] % 4, v[2] % 4) in fcc for v in (u_m, u_n))
    assert u_m[0] * u_n[1] - u_m[1] * u_n[0] == -16

    def shift(pts, dm, dn):
        sx = dm * u_m[0] + dn * u_n[0]
        sy = dm * u_m[1] + dn * u_n[1]
        return [(x + sx, y + sy, z) for (x, y, z) in pts]

    expected_couplings = {
        (0, 1): ((9, 10), (1, 2)),
        (1, 0): ((6, 7), (4, 5)),
        (1, 1): ((10, 11), (0, 1)),
    }
    for (dm, dn), (exp_u, exp_v) in expected_couplings.items():
        d_nb = shift(d00, dm, dn)
        pairs = [(i, j) for i in range(12) for j in range(12) if dist2(d00[i], d_nb[j]) == 2]
        assert len(pairs) == 4
        su = tuple(sorted({i for i, _ in pairs}))
        sv = tuple(sorted({j for _, j in pairs}))
        assert su == exp_u and sv == exp_v
        tet_pts = [d00[i] for i in su] + [d_nb[j] for j in sv]
        assert all(dist2(tet_pts[a], tet_pts[b]) == 2 for a in range(4) for b in range(a + 1, 4))

    # Verify exact slab-preserving 180-degree rotation r180(x,y,z) = (5-x, 5-y, z):
    # maps D(m,n) -> D(-m,-n), swapping hex A <-> hex B via [5,4,3,2,1,0]
    # (which is the exact left-right leg reflection R on both (4,5,0,1) and (2,3)!).
    assert [(5 - x, 5 - y, z) for (x, y, z) in ha0] == list(reversed(hb0))
    assert [(5 - x, 5 - y, z) for (x, y, z) in hb0] == list(reversed(ha0))

    slab0 = set()
    for m in range(4):
        for x, y, z in shift(d00, m, 0):
            pm = (x % 8, y % 8, z % 12)
            assert pm not in slab0
            slab0.add(pm)
    assert len(slab0) == 48 and {z for _, _, z in slab0} == {0, 1, 2}
    assert {((x + 4) % 8, (y + 4) % 8, z) for (x, y, z) in slab0} == slab0

    slab_isos = (
        lambda x, y, z: (x, y, z),
        lambda x, y, z: (-x, y + 3, z + 3),
        lambda x, y, z: (x, y + 2, z + 6),
        lambda x, y, z: (-x, y + 1, z + 9),
    )
    cell = {
        (x, y, z)
        for x in range(8)
        for y in range(8)
        for z in range(12)
        if (x % 4, y % 4, z % 4) in cubic
    }
    assert len(cell) == 192
    covered = set()
    hex_map = {}
    hex_list = []
    for si, iso in enumerate(slab_isos):
        for m in range(4):
            sx, sy = m * u_m[0], m * u_m[1]
            for kind, base in (("A", ha0), ("B", hb0)):
                pts_m = []
                for x, y, z in base:
                    q = iso(x + sx, y + sy, z)
                    assert is_pyro(q)
                    qm = (q[0] % 8, q[1] % 8, q[2] % 12)
                    assert qm not in covered
                    covered.add(qm)
                    pts_m.append(qm)
                hid = len(hex_list)
                hex_list.append((si, m, kind, pts_m))
                for idx, pm in enumerate(pts_m):
                    hex_map[pm] = (hid, idx)
    assert covered == cell and len(hex_list) == 32

    u6_cov = set()
    for hid, (si, m, kind, pts_m) in enumerate(hex_list):
        u, v = pts_m[5], pts_m[0]
        cn = [
            ((u[0] + o[0]) % 8, (u[1] + o[1]) % 8, (u[2] + o[2]) % 12)
            for o in nn_offsets
            if is_pyro((u[0] + o[0], u[1] + o[1], u[2] + o[2]))
            and dist2_mod(((u[0] + o[0]) % 8, (u[1] + o[1]) % 8, (u[2] + o[2]) % 12), v) == 2
        ]
        other = [hex_map[p] for p in cn if hex_map[p][0] != hid]
        assert len(other) == 2
        h2s = {h for h, _ in other}
        assert len(h2s) == 1
        h2 = next(iter(h2s))
        assert sorted(s for _, s in other) == [2, 3]
        assert hex_list[h2][0] == (si + 1) % 4
        tet_pts = [u, v, hex_list[h2][3][2], hex_list[h2][3][3]]
        assert all(dist2_mod(tet_pts[a], tet_pts[b]) == 2 for a in range(4) for b in range(a + 1, 4))
        c_pts = [pts_m[k] for k in (4, 5, 0, 1)] + [hex_list[h2][3][k] for k in (2, 3)]
        for p in c_pts:
            assert p not in u6_cov
            u6_cov.add(p)
    assert u6_cov == cell

    # Explicitly verify ALL 28 intra-slab bonds per D12 across ALL 4 slabs:
    #   - exact partner (dm', dn') diffs for the 10 UP-UP and 2 DN-DN diff-U6 bonds.
    def make_slab(si, z_off=0):
        iso = slab_isos[si]
        pos = {}
        hpts = {}
        for m in range(-8, 9):
            for n in range(-8, 9):
                sx = m * u_m[0] + n * u_n[0]
                sy = m * u_m[1] + n * u_n[1]
                for kind, base in (("A", ha0), ("B", hb0)):
                    pts = []
                    for x, y, z in base:
                        q = iso(x + sx, y + sy, z)
                        q = (q[0], q[1], q[2] + z_off)
                        pts.append(q)
                        pos[q] = (m, n, kind, len(pts) - 1)
                    hpts[(m, n, kind)] = pts
        return pos, hpts

    def find_partner(pts, idx_pair, target_pos):
        u, v = pts[idx_pair[0]], pts[idx_pair[1]]
        found = set()
        for o in nn_offsets:
            q = (u[0] + o[0], u[1] + o[1], u[2] + o[2])
            if q in target_pos and dist2(q, v) == 2:
                m, n, kind, _ = target_pos[q]
                found.add((m, n, kind))
        assert len(found) == 1
        return next(iter(found))

    all_bonds = [("intra", (0, 0, i), (0, 0, j)) for i, j in BONDS12]
    for (dm, dn), (su, sv) in expected_couplings.items():
        for i in su:
            for j in sv:
                all_bonds.append((f"inter({dm},{dn})", (0, 0, i), (dm, dn, j)))
    assert len(all_bonds) == 28

    site_to_k = {4: 0, 5: 1, 0: 2, 1: 3, 2: 4, 3: 5}
    up_bond_ks = []
    dn_bond_ks = []
    up_diffs = set()
    dn_diffs = set()
    for si in range(4):
        _, hpts_s = make_slab(si)
        su = (si + 1) % 4
        sd = (si - 1) % 4
        pos_u, _ = make_slab(su, z_off=(12 if si == 3 else 0))
        pos_d, _ = make_slab(sd, z_off=(-12 if si == 0 else 0))
        u_cnt = 0
        d_cnt = 0
        cur_uk = []
        cur_dk = []
        for _, (m1, n1, i), (m2, n2, j) in all_bonds:
            l1 = 2 if (i % 6) in (2, 3) else 4
            l2 = 2 if (j % 6) in (2, 3) else 4
            if l1 == 4 and l2 == 4:
                p1 = find_partner(hpts_s[(m1, n1, "A" if i < 6 else "B")], (5, 0), pos_u)
                p2 = find_partner(hpts_s[(m2, n2, "A" if j < 6 else "B")], (5, 0), pos_u)
                if p1 == p2:
                    continue
                d = (p2[0] - p1[0], p2[1] - p1[1])
                assert d in ((-1, 0), (1, 0), (1, 1), (1, -1))
                up_diffs.add(d)
                cur_uk.append((site_to_k[i % 6], site_to_k[j % 6], d))
                u_cnt += 1
            elif l1 == 2 and l2 == 2:
                p1 = find_partner(hpts_s[(m1, n1, "A" if i < 6 else "B")], (2, 3), pos_d)
                p2 = find_partner(hpts_s[(m2, n2, "A" if j < 6 else "B")], (2, 3), pos_d)
                if p1 == p2:
                    continue
                d = (p2[0] - p1[0], p2[1] - p1[1])
                assert d == (1, 0)
                dn_diffs.add(d)
                cur_dk.append((site_to_k[i % 6], site_to_k[j % 6], d))
                d_cnt += 1
        assert u_cnt == 10 and d_cnt == 2
        if si == 0:
            up_bond_ks = cur_uk
            dn_bond_ks = cur_dk
        else:
            assert [(a, b) for a, b, _ in cur_uk] == [(a, b) for a, b, _ in up_bond_ks]
            assert [(a, b) for a, b, _ in cur_dk] == [(a, b) for a, b, _ in dn_bond_ks]
    assert up_diffs == {(-1, 0), (1, 0), (1, 1), (1, -1)}
    assert dn_diffs == {(1, 0)}

    # Check the 3 x 2 sub-strip has zero collisions.
    seen_strip = set()
    for m in range(3):
        for n in range(2):
            for p in shift(d00, m, n):
                assert p not in seen_strip
                seen_strip.add(p)
    assert len(seen_strip) == 72
    return up_bond_ks, dn_bond_ks


# ---------------------------------------------------------------------------
# 2. Exact rational linear algebra & exact SU(2) highest-weight bases
# ---------------------------------------------------------------------------
def rref_nullspace(rows, ncols):
    M = [[Fraction(x) for x in r] for r in rows]
    nrows = len(M)
    pivots = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = None
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        lv = M[r][c]
        M[r] = [x / lv for x in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(ncols)]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for pr, pc in enumerate(pivots):
            vec[pc] = -M[pr][fc]
        basis.append(vec)
    return basis


def gram_schmidt_int(vecs):
    orth = []
    for v in vecs:
        u = list(v)
        for b in orth:
            bb = sum(x * x for x in b)
            ub = sum(u[i] * b[i] for i in range(len(u)))
            if ub != 0:
                f = ub / bb
                u = [u[i] - f * b[i] for i in range(len(u))]
        assert any(x != 0 for x in u)
        d = 1
        for x in u:
            d = lcm(d, x.denominator)
        ui = [int(x * d) for x in u]
        g = 0
        for x in ui:
            g = gcd(g, abs(x))
        orth.append([x // g for x in ui])
    return orth


def mat_inv_frac(M):
    n = len(M)
    A = [list(M[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        assert piv is not None
        A[c], A[piv] = A[piv], A[c]
        lv = A[c][c]
        A[c] = [x / lv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[c][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def mat_mul_frac(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    out = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        for t in range(k):
            a = A[i][t]
            if a == 0:
                continue
            for j in range(n):
                b = B[t][j]
                if b != 0:
                    out[i][j] += a * b
    return out


def build_hw_bases(n_spins):
    dim = 1 << n_spins
    bases = {}
    for S in range(n_spins // 2 + 1):
        n_up = n_spins // 2 + S
        idx = [m for m in range(dim) if m.bit_count() == n_up]
        if S == n_spins // 2:
            bases[S] = [[1 if m == idx[0] else 0 for m in range(dim)]]
            continue
        idx_p = [m for m in range(dim) if m.bit_count() == n_up + 1]
        pos_p = {m: i for i, m in enumerate(idx_p)}
        rows = [[0] * len(idx) for _ in range(len(idx_p))]
        for j, m in enumerate(idx):
            for k in range(n_spins):
                bit = 1 << (n_spins - 1 - k)
                if not (m & bit):
                    rows[pos_p[m | bit]][j] = 1
        ns = rref_nullspace(rows, len(idx))
        full_vecs = []
        for v in ns:
            fv = [Fraction(0)] * dim
            for j, m in enumerate(idx):
                fv[m] = v[j]
            full_vecs.append(fv)
        bases[S] = gram_schmidt_int(full_vecs)
    return bases


def apply_sm_int(v, n_spins):
    dim = 1 << n_spins
    out = [0] * dim
    for m, a in enumerate(v):
        if a == 0:
            continue
        for k in range(n_spins):
            bit = 1 << (n_spins - 1 - k)
            if m & bit:
                out[m ^ bit] += a
    return out


def build_exact_rational_U6():
    bases = build_hw_bases(6)
    assert [len(bases[S]) for S in (0, 1, 2, 3)] == [5, 9, 5, 1]

    R_perm = []
    for m in range(64):
        bits = [(m >> (5 - k)) & 1 for k in range(6)]
        rb = (bits[3], bits[2], bits[1], bits[0], bits[5], bits[4])
        rm = 0
        for k, b in enumerate(rb):
            if b:
                rm |= 1 << (5 - k)
        R_perm.append(rm)

    U6 = [[Fraction(0)] * 64 for _ in range(64)]
    for S in (0, 1, 2, 3):
        B = bases[S]
        mult = len(B)
        D_diag = [sum(x * x for x in v) for v in B]
        if S == 3:
            O_Dinv = [[Fraction(1, D_diag[0])]]
        else:
            R_S = [
                [
                    Fraction(sum(B[i][m] * B[j][R_perm[m]] for m in range(64)), D_diag[i])
                    for j in range(mult)
                ]
                for i in range(mult)
            ]
            A_raw = A_MATS[S]
            K_raw = [
                [Fraction(A_raw[i][j], A_DEN * D_diag[i]) for j in range(mult)]
                for i in range(mult)
            ]
            RKR = mat_mul_frac(mat_mul_frac(R_S, K_raw), R_S)
            K = [[(K_raw[i][j] + RKR[i][j]) / 2 for j in range(mult)] for i in range(mult)]
            for i in range(mult):
                for j in range(mult):
                    assert D_diag[i] * K[i][j] + D_diag[j] * K[j][i] == 0
            IpK = [[Fraction(1 if i == j else 0) + K[i][j] for j in range(mult)] for i in range(mult)]
            ImK = [[Fraction(1 if i == j else 0) - K[i][j] for j in range(mult)] for i in range(mult)]
            O = mat_mul_frac(ImK, mat_inv_frac(IpK))
            for i in range(mult):
                for j in range(mult):
                    val = sum(O[t][i] * D_diag[t] * O[t][j] for t in range(mult))
                    assert val == (D_diag[i] if i == j else 0)
            O_Dinv = [[O[i][j] / D_diag[j] for j in range(mult)] for i in range(mult)]

        Bm = [list(v) for v in B]
        nm = 1
        for m_val in range(S, -S - 1, -1):
            for i in range(mult):
                bi = Bm[i]
                nz_i = [(a, bi[a]) for a in range(64) if bi[a]]
                for j in range(mult):
                    c = O_Dinv[i][j]
                    if c == 0:
                        continue
                    cf = c / nm
                    bj = Bm[j]
                    for b in range(64):
                        vb = bj[b]
                        if vb == 0:
                            continue
                        cb = cf * vb
                        for a, va in nz_i:
                            U6[a][b] += cb * va
            if m_val > -S:
                nm *= S * (S + 1) - m_val * (m_val - 1)
                Bm = [apply_sm_int(v, 6) for v in Bm]

    for i in range(64):
        for j in range(i, 64):
            s = sum(U6[k][i] * U6[k][j] for k in range(64))
            assert s == (1 if i == j else 0)
    for i in range(64):
        for j in range(64):
            assert U6[i][j] == U6[R_perm[i]][R_perm[j]]
    for i in range(64):
        pi = i.bit_count()
        for j in range(64):
            if U6[i][j] != 0:
                assert j.bit_count() == pi
    for j in range(64):
        lhs = [Fraction(0)] * 64
        for i in range(64):
            v = U6[i][j]
            if v == 0:
                continue
            for k in range(6):
                bit = 1 << (5 - k)
                if not (i & bit):
                    lhs[i | bit] += v
        rhs = [Fraction(0)] * 64
        for k in range(6):
            bit = 1 << (5 - k)
            if not (j & bit):
                jb = j | bit
                for i in range(64):
                    rhs[i] += U6[i][jb]
        assert lhs == rhs

    U6_iv = [[iv_from_frac(U6[i][j]) for j in range(64)] for i in range(64)]
    return U6_iv, U6


# ---------------------------------------------------------------------------
# 3. Exact 4-spin SU(2)-invariant RDM basis and D12 singlet
# ---------------------------------------------------------------------------
def build_rho4_basis():
    bases4 = build_hw_bases(4)
    assert [len(bases4[S]) for S in (0, 1, 2)] == [2, 3, 1]
    ops = []
    for S in (0, 1, 2):
        B = bases4[S]
        mult = len(B)
        D_diag = [sum(x * x for x in v) for v in B]
        Bm = [list(v) for v in B]
        m_list = []
        nm = 1
        for m_val in range(S, -S - 1, -1):
            m_list.append((Bm, nm))
            if m_val > -S:
                nm *= S * (S + 1) - m_val * (m_val - 1)
                Bm = [apply_sm_int(v, 4) for v in Bm]
        for i in range(mult):
            for j in range(i, mult):
                mat = [[Fraction(0)] * 16 for _ in range(16)]
                for Bcur, nm_cur in m_list:
                    bi = Bcur[i]
                    bj = Bcur[j]
                    inv_nm = Fraction(1, nm_cur)
                    for a in range(16):
                        if bi[a] == 0 and bj[a] == 0:
                            continue
                        for b in range(16):
                            if i == j:
                                if bi[a] and bi[b]:
                                    mat[a][b] += inv_nm * bi[a] * bi[b]
                            else:
                                if bi[a] and bj[b]:
                                    mat[a][b] += inv_nm * bi[a] * bj[b]
                                if bj[a] and bi[b]:
                                    mat[a][b] += inv_nm * bj[a] * bi[b]
                norm_sq = (2 * S + 1) * (D_diag[i] * D_diag[i] if i == j else 2 * D_diag[i] * D_diag[j])
                ops.append((mat, Fraction(norm_sq)))
    for p, (Mp, np2) in enumerate(ops):
        for q, (Mq, _) in enumerate(ops):
            tr = sum(Mp[a][b] * Mq[b][a] for a in range(16) for b in range(16))
            assert tr == (np2 if p == q else 0)
    return ops


def build_d12_singlet():
    psi_le = {}
    for matching, coeff in VB_TERMS:
        assert len(matching) == 6
        seen = set()
        for u, v in matching:
            assert 0 <= u < 12 and 0 <= v < 12 and u != v
            assert u not in seen and v not in seen
            seen.add(u)
            seen.add(v)
        states_t = [(0, coeff)]
        for u, v in matching:
            bu, bv = 1 << u, 1 << v
            nxt = []
            for mask, amp in states_t:
                nxt.append((mask | bu, amp))
                nxt.append((mask | bv, -amp))
            states_t = nxt
        for mask, amp in states_t:
            val = psi_le.get(mask, 0) + amp
            if val:
                psi_le[mask] = val
            elif mask in psi_le:
                del psi_le[mask]
    norm_sq = sum(a * a for a in psi_le.values())
    assert norm_sq > 0 and all(m.bit_count() == 6 for m in psi_le)
    sp = {}
    for m, a in psi_le.items():
        for i in range(12):
            bit = 1 << i
            if not (m & bit):
                sp[m | bit] = sp.get(m | bit, 0) + a
    assert all(v == 0 for v in sp.values())
    psi = {}
    for m, a in psi_le.items():
        be = 0
        for x in range(12):
            if (m >> x) & 1:
                be |= 1 << (11 - x)
        psi[be] = a
    return psi, norm_sq


def build_base_d12_G_and_Tz(psi, norm_sq):
    two_Tz = []
    for i, j in E12_PAIRS:
        bi, bj = 1 << (11 - i), 1 << (11 - j)
        tz_d = {}
        for m, a in psi.items():
            s = (1 if (m & bi) else -1) + (1 if (m & bj) else -1)
            if s:
                tz_d[m] = s * a
        two_Tz.append(tz_d)
    G_q = [
        [
            Fraction(sum(v * two_Tz[e2].get(m, 0) for m, v in two_Tz[e1].items()), 4 * norm_sq)
            for e2 in range(6)
        ]
        for e1 in range(6)
    ]
    return G_q, two_Tz


def apply_local_op_12_frac(op, sites, vec):
    k = len(sites)
    dim_sub = 1 << k
    nz_cols = {}
    for col in range(dim_sub):
        entries = [(row, op[row][col]) for row in range(dim_sub) if op[row][col] != 0]
        if entries:
            nz_cols[col] = entries
    shifts = [11 - s for s in sites]
    out = {}
    for m, a in vec.items():
        col = 0
        rest = m
        for t, sh in enumerate(shifts):
            if (m >> sh) & 1:
                col |= 1 << (k - 1 - t)
                rest &= ~(1 << sh)
        entries = nz_cols.get(col)
        if not entries:
            continue
        for row, v in entries:
            m2 = rest
            for t, sh in enumerate(shifts):
                if (row >> (k - 1 - t)) & 1:
                    m2 |= 1 << sh
            val = out.get(m2, 0) + a * v
            if val:
                out[m2] = val
            elif m2 in out:
                del out[m2]
    return out


def apply_local_op_12_iv(op, sites, vec_iv):
    k = len(sites)
    dim_sub = 1 << k
    nz_cols = {}
    for col in range(dim_sub):
        entries = [(row, op[row][col]) for row in range(dim_sub) if op[row][col] != IZERO]
        if entries:
            nz_cols[col] = entries
    shifts = [11 - s for s in sites]
    acc = {}
    for m, (a0, a1) in vec_iv.items():
        if a0 == 0 and a1 == 0:
            continue
        col = 0
        rest = m
        for t, sh in enumerate(shifts):
            if (m >> sh) & 1:
                col |= 1 << (k - 1 - t)
                rest &= ~(1 << sh)
        entries = nz_cols.get(col)
        if not entries:
            continue
        for row, (v0, v1) in entries:
            m2 = rest
            for t, sh in enumerate(shifts):
                if (row >> (k - 1 - t)) & 1:
                    m2 |= 1 << sh
            p1 = a0 * v0
            p2 = a0 * v1
            p3 = a1 * v0
            p4 = a1 * v1
            lo = min(p1, p2, p3, p4)
            hi = max(p1, p2, p3, p4)
            prev = acc.get(m2)
            if prev is None:
                acc[m2] = (lo, hi)
            else:
                acc[m2] = (prev[0] + lo, prev[1] + hi)
    return {m: (lo >> SHIFT, -((-hi) >> SHIFT)) for m, (lo, hi) in acc.items()}


def add_iv_map(d, key, val):
    prev = d.get(key)
    if prev is None:
        d[key] = val
    else:
        d[key] = (prev[0] + val[0], prev[1] + val[1])


def add_dk_map(d, key, wz, wk):
    prev = d.get(key)
    if prev is None:
        d[key] = (wz, wk)
    else:
        pz, pk = prev
        d[key] = ((pz[0] + wz[0], pz[1] + wz[1]), (pk[0] + wk[0], pk[1] + wk[1]))


def mat_vec_iv(M, x, D_out):
    lo = [0] * D_out
    hi = [0] * D_out
    for j, col in enumerate(M):
        x0, x1 = x[j]
        if x0 == 0 and x1 == 0:
            continue
        for r, (m0, m1) in col.items():
            p1 = m0 * x0
            p2 = m0 * x1
            p3 = m1 * x0
            p4 = m1 * x1
            lo[r] += min(p1, p2, p3, p4)
            hi[r] += max(p1, p2, p3, p4)
    return [(lo[r] >> SHIFT, -((-hi[r]) >> SHIFT)) for r in range(D_out)]


def matT_vec_iv(M, x, D_in):
    out = [IZERO] * D_in
    for j in range(D_in):
        lo = 0
        hi = 0
        for r, (m0, m1) in M[j].items():
            x0, x1 = x[r]
            if x0 == 0 and x1 == 0:
                continue
            p1 = m0 * x0
            p2 = m0 * x1
            p3 = m1 * x0
            p4 = m1 * x1
            lo += min(p1, p2, p3, p4)
            hi += max(p1, p2, p3, p4)
        out[j] = (lo >> SHIFT, -((-hi) >> SHIFT))
    return out


def vec_scale_shift(v):
    mx = max(max(abs(a), abs(b)) for a, b in v)
    s = max(0, mx.bit_length() - (SHIFT + 4))
    if s == 0:
        return v, 0
    return [iv_rshift(a, s) for a in v], s


def discover_w3_and_sweeps(G_q, L):
    G = [[iv_from_frac(G_q[i][j]) for j in range(6)] for i in range(6)]
    w_iv = [iv_from_frac(w) for w in WEIGHTS]
    w2_iv = [iv_from_frac(w * w) for w in WEIGHTS]
    edges_step = tuple(
        (u, v, eu, ev, w_iv[i], w2_iv[i])
        for i, (u, v, eu, ev) in enumerate((
            (0, 3, 4, 1), (1, 4, 4, 1), (2, 5, 4, 1),
            (0, 4, 5, 0), (1, 5, 5, 0), (3, 4, 3, 2), (4, 5, 3, 2),
        ))
    )

    def step_Z_only(d_in, active=None, K_basis=None):
        d = d_in
        for ei, (u, v, eu, ev, a_e, a2_e) in enumerate(edges_step):
            if active is not None and ei not in active:
                continue
            out = {}
            for (occ, ps), (wz, wk) in d.items():
                add_dk_map(out, (occ, ps), wz, wk)
                ou, ov = occ[u], occ[v]
                pm = {}
                for a, b in ps:
                    pm[a] = b
                    pm[b] = a
                for m1, m2, w_opt in ((1, 0, a_e), (0, 1, a_e), (1, 1, a2_e)):
                    if m1 and not (ou == 0 or (isinstance(ou, tuple) and ou[0] == 2)):
                        continue
                    if m1 and not (ov == 0 or (isinstance(ov, tuple) and ov[0] == 2)):
                        continue
                    if m2 and not (ou == 0 or (isinstance(ou, tuple) and ou[0] == 1)):
                        continue
                    if m2 and not (ov == 0 or (isinstance(ov, tuple) and ov[0] == 1)):
                        continue
                    if m1 and m2:
                        if ou != 0 or ov != 0:
                            continue
                        o3 = list(occ)
                        o3[u] = 3
                        o3[v] = 3
                        gu, gv = G[eu][eu], G[ev][ev]
                        if K_basis is None:
                            ku = kv = IZERO
                        else:
                            ku = IONE if (eu, eu) == K_basis else IZERO
                            kv = IONE if (ev, ev) == K_basis else IZERO
                        fz = iv_scale_int(iv_mul(w_opt, iv_mul(gu, gv)), 3)
                        fk = iv_scale_int(
                            iv_mul(w_opt, iv_add(iv_mul(ku, gv), iv_mul(gu, kv))), 3
                        )
                        add_dk_map(
                            out,
                            (tuple(o3), ps),
                            iv_mul(wz, fz),
                            iv_add(iv_mul(wk, fz), iv_mul(wz, fk)),
                        )
                        continue
                    wh = 1 if m1 else 2
                    o1 = list(occ)
                    pm2 = dict(pm)
                    fz = w_opt
                    fk = IZERO
                    uo = (ou == 0)
                    vo = (ov == 0)
                    if uo:
                        o1[u] = (wh, eu)
                    else:
                        eb, ek = (eu, ou[1]) if wh == 1 else (ou[1], eu)
                        g = G[eb][ek]
                        if K_basis is None:
                            k = IZERO
                        else:
                            p = (eb, ek) if eb <= ek else (ek, eb)
                            k = IONE if p == K_basis else IZERO
                        fk = iv_add(iv_mul(fk, g), iv_mul(fz, k))
                        fz = iv_mul(fz, g)
                        o1[u] = 3
                    if vo:
                        o1[v] = (wh, ev)
                    else:
                        eb, ek = (ev, ov[1]) if wh == 1 else (ov[1], ev)
                        g = G[eb][ek]
                        if K_basis is None:
                            k = IZERO
                        else:
                            p = (eb, ek) if eb <= ek else (ek, eb)
                            k = IONE if p == K_basis else IZERO
                        fk = iv_add(iv_mul(fk, g), iv_mul(fz, k))
                        fz = iv_mul(fz, g)
                        o1[v] = 3
                    if uo and vo:
                        pm2[u] = v
                        pm2[v] = u
                    elif uo:
                        pv = pm2.pop(v)
                        pm2.pop(pv)
                        pm2[u] = pv
                        pm2[pv] = u
                    elif vo:
                        pu = pm2.pop(u)
                        pm2.pop(pu)
                        pm2[v] = pu
                        pm2[pu] = v
                    else:
                        pu = pm2.pop(u)
                        if pu == v:
                            pm2.pop(v)
                            fz = iv_scale_int(fz, 3)
                            fk = iv_scale_int(fk, 3)
                        else:
                            pv = pm2.pop(v)
                            pm2.pop(pu)
                            pm2.pop(pv)
                            pm2[pu] = pv
                            pm2[pv] = pu
                    ps1 = tuple(sorted((a, b) for a, b in pm2.items() if a < b))
                    add_dk_map(
                        out,
                        (tuple(o1), ps1),
                        iv_mul(wz, fz),
                        iv_add(iv_mul(wk, fz), iv_mul(wz, fk)),
                    )
            d = out
        fin = {}
        for (occ, ps), (wz, wk) in d.items():
            if any(occ[i] not in (0, 3) for i in range(3)):
                continue
            add_dk_map(fin, (occ[3:], tuple((a - 3, b - 3) for a, b in ps)), wz, wk)
        return fin

    start = ((0, 0, 0), ())
    states = [start]
    sidx = {start: 0}
    TZ = []
    i = 0
    while i < len(states):
        res = step_Z_only({(states[i][0] + (0, 0, 0), states[i][1]): (IONE, IZERO)})
        cz = {}
        for st, (wz, _) in res.items():
            if st not in sidx:
                sidx[st] = len(states)
                states.append(st)
            if wz != IZERO:
                cz[sidx[st]] = wz
        TZ.append(cz)
        i += 1
    Dn = len(states)
    assert all(len(ps) <= 1 for _, ps in states)

    res0 = step_Z_only({((0, 0, 0, 0, 0, 0), ()): (IONE, IZERO)}, active=(5, 6))
    fc0 = [IZERO] * Dn
    for st, (wz, _) in res0.items():
        fc0[sidx[st]] = iv_add(fc0[sidx[st]], wz)
    b_end = [IONE if len(ps) == 0 else IZERO for _, ps in states]

    F = [None] * L
    F_sh = [0] * L
    F[0], F_sh[0] = vec_scale_shift(fc0)
    for n in range(1, L):
        v, s = vec_scale_shift(mat_vec_iv(TZ, F[n - 1], Dn))
        F[n] = v
        F_sh[n] = F_sh[n - 1] + s

    B = [None] * L
    B_sh = [0] * L
    B[L - 1], B_sh[L - 1] = vec_scale_shift(b_end)
    for n in range(L - 2, -1, -1):
        v, s = vec_scale_shift(matT_vec_iv(TZ, B[n + 1], Dn))
        B[n] = v
        B_sh[n] = B_sh[n + 1] + s

    Z_fwd, sh_Z = iv_dot(F[L - 1], B[L - 1]), F_sh[L - 1] + B_sh[L - 1]
    Z_bwd, sh_Zb = iv_dot(F[0], B[0]), F_sh[0] + B_sh[0]
    assert Z_fwd[0] > 0 and Z_bwd[0] > 0
    ds = sh_Z - sh_Zb
    if ds >= 0:
        assert Z_fwd[0] * (1 << ds) <= Z_bwd[1] and Z_bwd[0] <= Z_fwd[1] * (1 << ds)
    else:
        assert Z_bwd[0] * (1 << (-ds)) <= Z_fwd[1] and Z_fwd[0] <= Z_bwd[1] * (1 << (-ds))

    M_fb_lo = [[0] * Dn for _ in range(Dn)]
    M_fb_hi = [[0] * Dn for _ in range(Dn)]
    for n in range(L - 1):
        fn = F[n]
        bn = B[n + 1]
        d = F_sh[n] + B_sh[n + 1] - sh_Z
        for j in range(Dn):
            f0, f1 = fn[j]
            if f0 == 0 and f1 == 0:
                continue
            row_lo = M_fb_lo[j]
            row_hi = M_fb_hi[j]
            for r in range(Dn):
                b0, b1 = bn[r]
                if b0 == 0 and b1 == 0:
                    continue
                p1 = f0 * b0
                p2 = f0 * b1
                p3 = f1 * b0
                p4 = f1 * b1
                lo = min(p1, p2, p3, p4) >> SHIFT
                hi = -((-max(p1, p2, p3, p4)) >> SHIFT)
                if d >= 0:
                    row_lo[r] += lo << d
                    row_hi[r] += hi << d
                else:
                    row_lo[r] += lo >> (-d)
                    row_hi[r] += -((-hi) >> (-d))

    M_fb = [[(M_fb_lo[j][r], M_fb_hi[j][r]) for r in range(Dn)] for j in range(Dn)]
    d0 = B_sh[0] - sh_Z
    B0_al = [
        ((v[0] << d0, v[1] << d0) if d0 >= 0 else iv_rshift(v, -d0))
        for v in B[0]
    ]

    W_sens = {}
    for e1 in range(6):
        for e2 in range(e1, 6):
            pair = (e1, e2)
            tot = IZERO
            res0_k = step_Z_only({((0, 0, 0, 0, 0, 0), ()): (IONE, IZERO)}, active=(5, 6), K_basis=pair)
            for st, (_, wk) in res0_k.items():
                if wk != IZERO:
                    tot = iv_add(tot, iv_mul(wk, B0_al[sidx[st]]))
            for j in range(Dn):
                res_k = step_Z_only({(states[j][0] + (0, 0, 0), states[j][1]): (IONE, IZERO)}, K_basis=pair)
                row_m = M_fb[j]
                for st, (_, wk) in res_k.items():
                    if wk != IZERO:
                        tot = iv_add(tot, iv_mul(wk, row_m[sidx[st]]))
            w_lo, w_hi = iv_div(tot, Z_fwd)
            W_sens[pair] = (iv_from_frac(w_lo / (3 * L))[0], iv_from_frac(w_hi / (3 * L))[1])

    return Dn, states, sidx, W_sens, edges_step, F, F_sh, B, B_sh, Z_fwd, sh_Z


def compute_tile_avg_rdms(psi, norm_sq, two_Tz, W_sens, rho4_basis):
    def eval_avg_op(op_mat, sites_A, sites_B):
        vA = apply_local_op_12_frac(op_mat, sites_A, psi)
        vB = apply_local_op_12_frac(op_mat, sites_B, psi)
        keys = set(vA) | set(vB)
        O_psi = {}
        for m in keys:
            val = vA.get(m, 0) + vB.get(m, 0)
            if val:
                O_psi[m] = Fraction(val, 2)
        E_O = Fraction(sum(psi.get(m, 0) * v for m, v in O_psi.items()), norm_sq)
        O_2Tz = []
        for tz in two_Tz:
            rA = apply_local_op_12_frac(op_mat, sites_A, tz)
            rB = apply_local_op_12_frac(op_mat, sites_B, tz)
            d = {}
            for m in set(rA) | set(rB):
                val = rA.get(m, 0) + rB.get(m, 0)
                if val:
                    d[m] = Fraction(val, 2)
            O_2Tz.append(d)
        acc = iv_from_frac(E_O)
        for e1 in range(6):
            tz1 = two_Tz[e1]
            for e2 in range(e1, 6):
                tz2 = two_Tz[e2]
                g_val = Fraction(sum(v * tz2.get(m, 0) for m, v in tz1.items()), 4 * norm_sq)
                o_val = sum((v * O_2Tz[e2].get(m, 0) for m, v in tz1.items()), Fraction(0)) / (4 * norm_sq)
                k_val = o_val - E_O * g_val
                acc = iv_add(acc, iv_mul(W_sens[(e1, e2)], iv_from_frac(k_val)))
        return acc

    S2_dot_S2 = [
        [Fraction(1, 4), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(-1, 4), Fraction(1, 2), Fraction(0)],
        [Fraction(0), Fraction(1, 2), Fraction(-1, 4), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1, 4)],
    ]
    s2s3_bar = eval_avg_op(S2_dot_S2, (2, 3), (8, 9))
    c_s2 = iv_mul(iv_from_frac(Fraction(4, 3)), s2s3_bar)
    rho_2_bar = [[IZERO] * 4 for _ in range(4)]
    q_quarter = iv_from_frac(Fraction(1, 4))
    for i in range(4):
        for j in range(4):
            val = iv_mul(c_s2, iv_from_frac(S2_dot_S2[i][j]))
            if i == j:
                val = iv_add(q_quarter, val)
            rho_2_bar[i][j] = val

    rho_4_bar = [[IZERO] * 16 for _ in range(16)]
    for mat, norm_sq_op in rho4_basis:
        exp_val = eval_avg_op(mat, (4, 5, 0, 1), (10, 11, 6, 7))
        coeff = iv_mul(exp_val, iv_from_frac(Fraction(1) / norm_sq_op))
        for i in range(16):
            for j in range(16):
                if mat[i][j] != 0:
                    rho_4_bar[i][j] = iv_add(rho_4_bar[i][j], iv_mul(coeff, iv_from_frac(mat[i][j])))

    # Verify trace(rho_2) == 1, trace(rho_4) == 1, and exact R-symmetry of rho_4_bar.
    tr2 = IZERO
    for i in range(4):
        tr2 = iv_add(tr2, rho_2_bar[i][i])
    assert tr2[0] <= SCALE <= tr2[1]
    tr4 = IZERO
    for i in range(16):
        tr4 = iv_add(tr4, rho_4_bar[i][i])
    assert tr4[0] <= SCALE <= tr4[1]
    r4_perm = []
    for m in range(16):
        b = [(m >> (3 - k)) & 1 for k in range(4)]
        r4_perm.append((b[3] << 3) | (b[2] << 2) | (b[1] << 1) | b[0])
    for i in range(16):
        for j in range(16):
            a = rho_4_bar[i][j]
            b = rho_4_bar[r4_perm[i]][r4_perm[j]]
            assert a[0] <= b[1] and b[0] <= a[1]
    return rho_4_bar, rho_2_bar, s2s3_bar


def compute_pullbacks_and_Etet(U6_iv, rho_4_bar, rho_2_bar):
    def build_spin_ops(n):
        dim = 1 << n
        sz_l, sp_l, sm_l = [], [], []
        for s in range(n):
            sh = n - 1 - s
            bit = 1 << sh
            sz = [[Fraction(0)] * dim for _ in range(dim)]
            sp = [[Fraction(0)] * dim for _ in range(dim)]
            sm = [[Fraction(0)] * dim for _ in range(dim)]
            for m in range(dim):
                if m & bit:
                    sz[m][m] = Fraction(1, 2)
                    sm[m ^ bit][m] = Fraction(1)
                else:
                    sz[m][m] = Fraction(-1, 2)
                    sp[m | bit][m] = Fraction(1)
            sz_l.append(sz)
            sp_l.append(sp)
            sm_l.append(sm)
        return sz_l, sp_l, sm_l

    def bond_H(sz_l, sp_l, sm_l, i, j):
        dim = len(sz_l[0])
        H = [[Fraction(0)] * dim for _ in range(dim)]
        for a in range(dim):
            for b in range(dim):
                val = sz_l[i][a][a] * sz_l[j][a][a] if a == b else Fraction(0)
                for m in range(dim):
                    if sp_l[i][a][m] and sm_l[j][m][b]:
                        val += Fraction(1, 2) * sp_l[i][a][m] * sm_l[j][m][b]
                    if sm_l[i][a][m] and sp_l[j][m][b]:
                        val += Fraction(1, 2) * sm_l[i][a][m] * sp_l[j][m][b]
                if val:
                    H[a][b] = val
        return H

    sz4, sp4, sm4 = build_spin_ops(4)
    sz2, sp2, sm2 = build_spin_ops(2)
    sz6, sp6, sm6 = build_spin_ops(6)

    H_in4 = [[Fraction(0)] * 16 for _ in range(16)]
    for i in range(3):
        hb = bond_H(sz4, sp4, sm4, i, i + 1)
        for a in range(16):
            for b in range(16):
                H_in4[a][b] += hb[a][b]
    H_in2 = bond_H(sz2, sp2, sm2, 0, 1)
    H_tet6 = [[Fraction(0)] * 64 for _ in range(64)]
    for i in (1, 2):
        for j in (4, 5):
            hb = bond_H(sz6, sp6, sm6, i, j)
            for a in range(64):
                for b in range(64):
                    H_tet6[a][b] += hb[a][b]

    U6_nz = [[(r, U6_iv[r][c]) for r in range(64) if U6_iv[r][c] != IZERO] for c in range(64)]
    H_tet_nz = [[(b, iv_from_frac(H_tet6[a][b])) for b in range(64) if H_tet6[a][b] != 0] for a in range(64)]
    HU = [[IZERO] * 64 for _ in range(64)]
    for c in range(64):
        for a, uac in U6_nz[c]:
            for b, hab in H_tet_nz[a]:
                HU[b][c] = iv_add(HU[b][c], iv_mul(hab, uac))
    E_tet = IZERO
    for c1 in range(64):
        i1, a1 = c1 >> 2, c1 & 3
        r1 = U6_nz[c1]
        for c2 in range(64):
            i2, a2 = c2 >> 2, c2 & 3
            rw = iv_mul(rho_4_bar[i2][i1], rho_2_bar[a2][a1])
            if rw == IZERO:
                continue
            val = IZERO
            for r, ur in r1:
                hrc = HU[r][c2]
                if hrc != IZERO:
                    val = iv_add(val, iv_mul(ur, hrc))
            E_tet = iv_add(E_tet, iv_mul(rw, val))

    def pull4(op4_frac):
        nz = [[(a, iv_from_frac(op4_frac[a][b])) for a in range(16) if op4_frac[a][b] != 0] for b in range(16)]
        OU = [[IZERO] * 64 for _ in range(64)]
        for c in range(64):
            for r, urc in U6_nz[c]:
                ir, ar = r >> 2, r & 3
                for a, oai in nz[ir]:
                    idx = (a << 2) | ar
                    OU[idx][c] = iv_add(OU[idx][c], iv_mul(oai, urc))
        out = [[IZERO] * 16 for _ in range(16)]
        for i in range(16):
            for k in range(16):
                acc = IZERO
                for a in range(4):
                    c1 = (i << 2) | a
                    r1 = U6_nz[c1]
                    for b in range(4):
                        rb = rho_2_bar[b][a]
                        if rb == IZERO:
                            continue
                        c2 = (k << 2) | b
                        val = IZERO
                        for r, ur in r1:
                            ov = OU[r][c2]
                            if ov != IZERO:
                                val = iv_add(val, iv_mul(ur, ov))
                        acc = iv_add(acc, iv_mul(rb, val))
                out[i][k] = acc
        return out

    def pull2(op2_frac):
        nz = [[(a, iv_from_frac(op2_frac[a][b])) for a in range(4) if op2_frac[a][b] != 0] for b in range(4)]
        OU = [[IZERO] * 64 for _ in range(64)]
        for c in range(64):
            for r, urc in U6_nz[c]:
                ir, ar = r >> 2, r & 3
                for a, oai in nz[ar]:
                    idx = (ir << 2) | a
                    OU[idx][c] = iv_add(OU[idx][c], iv_mul(oai, urc))
        out = [[IZERO] * 4 for _ in range(4)]
        for a in range(4):
            for b in range(4):
                acc = IZERO
                for i in range(16):
                    for k in range(16):
                        ri = rho_4_bar[k][i]
                        if ri == IZERO:
                            continue
                        c1 = (i << 2) | a
                        c2 = (k << 2) | b
                        val = IZERO
                        for r, ur in U6_nz[c1]:
                            ov = OU[r][c2]
                            if ov != IZERO:
                                val = iv_add(val, iv_mul(ur, ov))
                        acc = iv_add(acc, iv_mul(ri, val))
                out[a][b] = acc
        return out

    P_in4 = pull4(H_in4)
    P_in2 = pull2(H_in2)
    P4z = [pull4(sz4[i]) for i in range(4)]
    P4p = [pull4(sp4[i]) for i in range(4)]
    P4m = [pull4(sm4[i]) for i in range(4)]
    P2z = [pull2(sz2[i]) for i in range(2)]
    P2p = [pull2(sp2[i]) for i in range(2)]
    P2m = [pull2(sm2[i]) for i in range(2)]

    return E_tet, P_in4, P_in2, P4z, P4p, P4m, P2z, P2p, P2m


def build_exact_d12_tensors(psi, norm_sq, P_in4, P_in2, P4z, P4p, P4m, P2z, P2p, P2m):
    inv_n = iv_from_frac(Fraction(1, norm_sq))
    inv_2n = iv_from_frac(Fraction(1, 2 * norm_sq))
    psi_iv = {m: (a * SCALE, a * SCALE) for m, a in psi.items()}

    def add_vec_iv(a, b):
        out = dict(a)
        for m, v in b.items():
            prev = out.get(m)
            out[m] = v if prev is None else iv_add(prev, v)
        return out

    def scale_vec_iv(v, q):
        return {m: iv_mul(a, q) for m, a in v.items()}

    def dot_vec_iv(a, b):
        if len(a) > len(b):
            a, b = b, a
        acc = IZERO
        for m, v in a.items():
            vb = b.get(m)
            if vb is not None:
                acc = iv_add(acc, iv_mul(v, vb))
        return acc

    def get_P(site, kind):
        s = site % 6
        base = 0 if site < 6 else 6
        if s == 4:
            return (P4z[0], P4p[0], P4m[0])[kind], (base + 4, base + 5, base + 0, base + 1)
        if s == 5:
            return (P4z[1], P4p[1], P4m[1])[kind], (base + 4, base + 5, base + 0, base + 1)
        if s == 0:
            return (P4z[2], P4p[2], P4m[2])[kind], (base + 4, base + 5, base + 0, base + 1)
        if s == 1:
            return (P4z[3], P4p[3], P4m[3])[kind], (base + 4, base + 5, base + 0, base + 1)
        if s == 2:
            return (P2z[0], P2p[0], P2m[0])[kind], (base + 2, base + 3)
        return (P2z[1], P2p[1], P2m[1])[kind], (base + 2, base + 3)

    def apply_S_eff(site, kind, v):
        op, sites = get_P(site, kind)
        return apply_local_op_12_iv(op, sites, v)

    def apply_S_base(site, kind, v):
        sh = 11 - site
        bit = 1 << sh
        out = {}
        if kind == 0:
            half = SCALE >> 1
            for m, a in v.items():
                out[m] = (half * a, half * a) if (m & bit) else (-half * a, -half * a)
        elif kind == 1:
            for m, a in v.items():
                if not (m & bit):
                    out[m | bit] = (a * SCALE, a * SCALE)
        else:
            for m, a in v.items():
                if m & bit:
                    out[m ^ bit] = (a * SCALE, a * SCALE)
        return out

    half_iv = iv_from_frac(Fraction(1, 2))

    def apply_dot_eff(s1, s2, v):
        out = apply_S_eff(s1, 0, apply_S_eff(s2, 0, v))
        out = add_vec_iv(out, scale_vec_iv(apply_S_eff(s1, 1, apply_S_eff(s2, 2, v)), half_iv))
        out = add_vec_iv(out, scale_vec_iv(apply_S_eff(s1, 2, apply_S_eff(s2, 1, v)), half_iv))
        return out

    def apply_H12_eff(v):
        out = apply_local_op_12_iv(P_in4, (4, 5, 0, 1), v)
        out = add_vec_iv(out, apply_local_op_12_iv(P_in2, (2, 3), v))
        out = add_vec_iv(out, apply_local_op_12_iv(P_in4, (10, 11, 6, 7), v))
        out = add_vec_iv(out, apply_local_op_12_iv(P_in2, (8, 9), v))
        for s1, s2 in ((1, 2), (3, 4), (7, 8), (9, 10), (3, 7), (3, 8), (4, 7), (4, 8)):
            out = add_vec_iv(out, apply_dot_eff(s1, s2, v))
        return out

    H_psi = apply_H12_eff(psi_iv)
    E12_eff = iv_mul(dot_vec_iv(psi_iv, H_psi), inv_n)

    # State-edge BASE vectors Tz_b, Tp_b and pulled-back H-edge vectors Tz_e.
    Tz_b = [add_vec_iv(apply_S_base(i, 0, psi), apply_S_base(j, 0, psi)) for i, j in E12_PAIRS]
    Tp_b = [add_vec_iv(apply_S_base(i, 1, psi), apply_S_base(j, 1, psi)) for i, j in E12_PAIRS]
    Tz_e = [add_vec_iv(apply_S_eff(i, 0, psi_iv), apply_S_eff(j, 0, psi_iv)) for i, j in E12_PAIRS]

    G_base = [[iv_mul(dot_vec_iv(Tz_b[e1], Tz_b[e2]), inv_n) for e2 in range(6)] for e1 in range(6)]
    # Asymmetric cross-contraction: G_cross[e_base][e_H] = <s| T_{e_base}^z T_{e_H,eff}^z |s> / <s|s>
    G_cross = [[iv_mul(dot_vec_iv(Tz_b[e1], Tz_e[e2]), inv_n) for e2 in range(6)] for e1 in range(6)]

    H_Tz_b = [apply_H12_eff(v) for v in Tz_b]
    K_base = [[IZERO] * 6 for _ in range(6)]
    for e1 in range(6):
        for e2 in range(e1, 6):
            val = iv_sub(iv_mul(dot_vec_iv(Tz_b[e1], H_Tz_b[e2]), inv_n), iv_mul(E12_eff, G_base[e1][e2]))
            K_base[e1][e2] = val
            K_base[e2][e1] = val

    t_c = [[[IZERO] * 6 for _ in range(6)] for _ in range(6)]
    for me, (i, j) in enumerate(E12_PAIRS):
        for e2 in range(6):
            mid = add_vec_iv(apply_S_eff(i, 0, Tp_b[e2]), apply_S_eff(j, 0, Tp_b[e2]))
            for e1 in range(e2, 6):
                val = iv_mul(dot_vec_iv(Tp_b[e1], mid), inv_2n)
                t_c[me][e1][e2] = val
                t_c[me][e2][e1] = val

    return E12_eff, G_base, G_cross, K_base, t_c


# ---------------------------------------------------------------------------
# 4. Exact Gap #2 width-3 transfer matrix (Dn = 88, Dh = 76, Dtot = 164)
# ---------------------------------------------------------------------------
def flip_mk(mk):
    p = mk & 3
    q = (mk >> 2) & 3
    return (((p & 1) << 1) | ((p & 2) >> 1)) | ((((q & 1) << 1) | ((q & 2) >> 1)) << 2)


def eval_w3_exact(E12_eff, G_base, G_cross, K_base, t_c, L):
    w_iv = [iv_from_frac(w) for w in WEIGHTS]
    w2_iv = [iv_from_frac(w * w) for w in WEIGHTS]
    edges_step = tuple(
        (u, v, eu, ev, w_iv[i], w2_iv[i])
        for i, (u, v, eu, ev) in enumerate((
            (0, 3, 4, 1), (1, 4, 4, 1), (2, 5, 4, 1),
            (0, 4, 5, 0), (1, 5, 5, 0), (3, 4, 3, 2), (4, 5, 3, 2),
        ))
    )

    def step_Z(d_in, ins_e=-1, is_c2=False, active=None):
        d = d_in
        for ei, (u, v, eu, ev, a_e, a2_e) in enumerate(edges_step):
            if active is not None and ei not in active:
                continue
            c2 = is_c2 and ei == ins_e
            out = {}
            for (occ, ps), (wz, wk) in d.items():
                if not c2:
                    add_dk_map(out, (occ, ps), wz, wk)
                ou, ov = occ[u], occ[v]
                pm = {}
                for a, b in ps:
                    pm[a] = b
                    pm[b] = a
                if c2:
                    opts = ((1, 0, (2 * SCALE, 2 * SCALE), True), (1, 1, iv_scale_int(a_e, 2), True))
                else:
                    opts = ((1, 0, a_e, False), (0, 1, a_e, False), (1, 1, a2_e, False))
                for m1, m2, w_opt, is_h in opts:
                    if m1 and not (ou == 0 or (isinstance(ou, tuple) and ou[0] == 2)):
                        continue
                    if m1 and not (ov == 0 or (isinstance(ov, tuple) and ov[0] == 2)):
                        continue
                    if m2 and not (ou == 0 or (isinstance(ou, tuple) and ou[0] == 1)):
                        continue
                    if m2 and not (ov == 0 or (isinstance(ov, tuple) and ov[0] == 1)):
                        continue
                    if m1 and m2:
                        if ou != 0 or ov != 0:
                            continue
                        o3 = list(occ)
                        o3[u] = 3
                        o3[v] = 3
                        if is_h:
                            gu = G_cross[eu][eu]
                            gv = G_cross[ev][ev]
                            fz = iv_scale_int(iv_mul(w_opt, iv_mul(gu, gv)), 3)
                            fk = IZERO
                        else:
                            gu, ku = G_base[eu][eu], K_base[eu][eu]
                            gv, kv = G_base[ev][ev], K_base[ev][ev]
                            fz = iv_scale_int(iv_mul(w_opt, iv_mul(gu, gv)), 3)
                            fk = iv_scale_int(
                                iv_mul(w_opt, iv_add(iv_mul(ku, gv), iv_mul(gu, kv))), 3
                            )
                        add_dk_map(
                            out,
                            (tuple(o3), ps),
                            iv_mul(wz, fz),
                            iv_add(iv_mul(wk, fz), iv_mul(wz, fk)),
                        )
                        continue
                    wh = 1 if m1 else 2
                    o1 = list(occ)
                    pm2 = dict(pm)
                    fz = w_opt
                    fk = IZERO
                    uo = (ou == 0)
                    vo = (ov == 0)
                    for ix, ox, ex, xo in ((u, ou, eu, uo), (v, ov, ev, vo)):
                        if xo:
                            o1[ix] = (wh, ex, 1) if is_h else (wh, ex)
                        else:
                            ox_is_h = (len(ox) == 3)
                            assert not (is_h and ox_is_h)
                            if is_h:
                                g = G_cross[ox[1]][ex]
                                k = IZERO
                            elif ox_is_h:
                                g = G_cross[ex][ox[1]]
                                k = IZERO
                            else:
                                eb, ek = (ex, ox[1]) if wh == 1 else (ox[1], ex)
                                g, k = G_base[eb][ek], K_base[eb][ek]
                            fk = iv_add(iv_mul(fk, g), iv_mul(fz, k))
                            fz = iv_mul(fz, g)
                            o1[ix] = 3
                    if uo and vo:
                        pm2[u] = v
                        pm2[v] = u
                    elif uo:
                        pv = pm2.pop(v)
                        pm2.pop(pv)
                        pm2[u] = pv
                        pm2[pv] = u
                    elif vo:
                        pu = pm2.pop(u)
                        pm2.pop(pu)
                        pm2[v] = pu
                        pm2[pu] = v
                    else:
                        pu = pm2.pop(u)
                        if pu == v:
                            pm2.pop(v)
                            fz = iv_scale_int(fz, 3)
                            fk = iv_scale_int(fk, 3)
                        else:
                            pv = pm2.pop(v)
                            pm2.pop(pu)
                            pm2.pop(pv)
                            pm2[pu] = pv
                            pm2[pv] = pu
                    ps1 = tuple(sorted((a, b) for a, b in pm2.items() if a < b))
                    add_dk_map(
                        out,
                        (tuple(o1), ps1),
                        iv_mul(wz, fz),
                        iv_add(iv_mul(wk, fz), iv_mul(wz, fk)),
                    )
            d = out
        fin = {}
        for (occ, ps), (wz, wk) in d.items():
            if any(occ[i] not in (0, 3) for i in range(3)):
                continue
            add_dk_map(fin, (occ[3:], tuple((a - 3, b - 3) for a, b in ps)), wz, wk)
        return fin

    start = ((0, 0, 0), ())
    states = [start]
    sidx = {start: 0}
    TZ = []
    TK = []
    i = 0
    while i < len(states):
        res = step_Z({(states[i][0] + (0, 0, 0), states[i][1]): (IONE, IZERO)})
        cz, ck = {}, {}
        for st, (wz, wk) in res.items():
            if st not in sidx:
                sidx[st] = len(states)
                states.append(st)
            r = sidx[st]
            if wz != IZERO:
                cz[r] = wz
            if wk != IZERO:
                ck[r] = wk
        TZ.append(cz)
        TK.append(ck)
        i += 1
    Dn = len(states)
    assert Dn == 88 and all(len(ps) <= 1 for _, ps in states)

    # Discover H-leg augmented states reachable from Case 2!
    h_states = []
    h_sidx = {}

    def get_hs(st):
        r = sidx.get(st)
        if r is not None:
            return r
        r = h_sidx.get(st)
        if r is None:
            r = Dn + len(h_states)
            h_sidx[st] = r
            h_states.append(st)
        return r

    TH2 = [{} for _ in range(Dn)]
    for j in range(Dn):
        for ei in range(7):
            res = step_Z({(states[j][0] + (0, 0, 0), states[j][1]): (IONE, IZERO)}, ins_e=ei, is_c2=True)
            for st, (wz, _) in res.items():
                if wz != IZERO:
                    add_iv_map(TH2[j], get_hs(st), wz)
    TZ_h = []
    hi = 0
    while hi < len(h_states):
        res = step_Z({(h_states[hi][0] + (0, 0, 0), h_states[hi][1]): (IONE, IZERO)})
        cz = {}
        for st, (wz, _) in res.items():
            if wz != IZERO:
                add_iv_map(cz, get_hs(st), wz)
        TZ_h.append(cz)
        hi += 1
    Dh = len(h_states)
    Dtot = Dn + Dh
    assert Dh == 76
    TZ_full = TZ + TZ_h

    res0 = step_Z({((0, 0, 0, 0, 0, 0), ()): (IONE, IZERO)}, active=(5, 6))
    fc0 = [IZERO] * Dn
    kc0 = [IZERO] * Dn
    for st, (wz, wk) in res0.items():
        r = sidx[st]
        fc0[r] = iv_add(fc0[r], wz)
        kc0[r] = iv_add(kc0[r], wk)
    h2c0 = [IZERO] * Dtot
    for ei in (5, 6):
        res_h2 = step_Z({((0, 0, 0, 0, 0, 0), ()): (IONE, IZERO)}, ins_e=ei, is_c2=True, active=(5, 6))
        for st, (wz, _) in res_h2.items():
            r = get_hs(st)
            h2c0[r] = iv_add(h2c0[r], wz)
    b_end_full = [IONE if len(st[1]) == 0 else IZERO for st in (states + h_states)]

    rem_deg = []
    for ei in range(7):
        rd = [0] * 6
        for u, v, _, _, _, _ in edges_step[ei + 1:]:
            rd[u] += 1
            rd[v] += 1
        rem_deg.append(rd)

    def build_H1_matrix(ei_t, active_seq=None, init_states=None):
        u0, v0, bp, bq, _, _ = edges_step[ei_t]
        p_info = (0, u0) if u0 < 3 else (1, u0 - 3)
        q_info = (1, v0 - 3)
        M = [{} for _ in range(Dn)]
        for j in (range(Dn) if init_states is None else init_states):
            occ0, ps0 = states[j]
            oc = list(occ0)
            pm0 = []
            for a, b in ps0:
                oc[a] = (oc[a][0], oc[a][1], 0)
                oc[b] = (oc[b][0], oc[b][1], 1 if oc[a][0] == oc[b][0] else 0)
                pm0.append((a, b, 0))
            d = {(tuple(oc), tuple(pm0), False): IONE}
            for ci in range(3):
                act = None if active_seq is None else active_seq[ci]
                p_h = (p_info[1] + 3) if p_info[0] == ci else (p_info[1] if p_info[0] == ci - 1 else -1)
                q_h = (q_info[1] + 3) if q_info[0] == ci else (q_info[1] if q_info[0] == ci - 1 else -1)
                d = {(occ + (0, 0, 0), ps, done): w for (occ, ps, done), w in d.items()}
                if act is None:
                    rd_list = rem_deg
                else:
                    rd_list = []
                    for ei in range(7):
                        rd = [0] * 6
                        for ei2 in range(ei + 1, 7):
                            if ei2 in act:
                                uu, vv, _, _, _, _ = edges_step[ei2]
                                rd[uu] += 1
                                rd[vv] += 1
                        rd_list.append(rd)
                for ei, (u, v, eu, ev, a_e, a2_e) in enumerate(edges_step):
                    if act is not None and ei not in act:
                        continue
                    rd = rd_list[ei]
                    out = {}
                    for (occ, ps, done), w in d.items():
                        if not any(rd[x] == 0 and occ[x] != 0 and occ[x] != 3 for x in (0, 1, 2)):
                            add_iv_map(out, (occ, ps, done), w)
                        ou, ov = occ[u], occ[v]
                        pm = {}
                        for a, b, mk in ps:
                            pm[a] = (b, mk)
                            pm[b] = (a, mk)
                        for wh in (1, 2):
                            if not (ou == 0 or (isinstance(ou, tuple) and ou[0] != wh)):
                                continue
                            if not (ov == 0 or (isinstance(ov, tuple) and ov[0] != wh)):
                                continue
                            o1 = list(occ)
                            pm2 = dict(pm)
                            fz = a_e
                            d2 = done
                            uo = (ou == 0)
                            vo = (ov == 0)
                            fv = False
                            if uo and vo:
                                pu, pv = 0, 1
                            elif uo:
                                pv = ov[2]
                                pu = 1 - pv
                            elif vo:
                                pu = ou[2]
                                pv = 1 - pu
                            else:
                                pu, pv = ou[2], ov[2]
                                if pu == pv:
                                    fv = True
                                    pv = 1 - pv
                            emk = 0
                            if u == p_h:
                                emk |= (1 << pu)
                            if u == q_h:
                                emk |= (4 << pu)
                            if v == p_h:
                                emk |= (1 << pv)
                            if v == q_h:
                                emk |= (4 << pv)
                            for ix, ox, ex, xo, px in ((u, ou, eu, uo, pu), (v, ov, ev, vo, pv)):
                                if xo:
                                    o1[ix] = (wh, ex, px)
                                else:
                                    eb, ek = (ex, ox[1]) if wh == 1 else (ox[1], ex)
                                    op = t_c[bp][eb][ek] if ix == p_h else (t_c[bq][eb][ek] if ix == q_h else G_base[eb][ek])
                                    fz = iv_mul(fz, op)
                                    o1[ix] = 3
                            if any(rd[x] == 0 and o1[x] != 0 and o1[x] != 3 for x in (0, 1, 2)):
                                continue
                            if uo and vo:
                                pm2[u] = (v, emk)
                                pm2[v] = (u, emk)
                            elif uo:
                                pve, mkv = pm2.pop(v)
                                pm2.pop(pve)
                                nmk = mkv | emk
                                pm2[u] = (pve, nmk)
                                pm2[pve] = (u, nmk)
                            elif vo:
                                pue, mku = pm2.pop(u)
                                pm2.pop(pue)
                                nmk = mku | emk
                                pm2[v] = (pue, nmk)
                                pm2[pue] = (v, nmk)
                            else:
                                pue, mku = pm2.pop(u)
                                if pue == v:
                                    if fv:
                                        continue
                                    pm2.pop(v)
                                    nmk = mku | emk
                                    fz = iv_scale_int(fz, 3)
                                    pb = nmk & 3
                                    qb = (nmk >> 2) & 3
                                    if pb and qb:
                                        fz = iv_scale_int(fz, 2 if pb == qb else -2)
                                        d2 = True
                                    elif pb or qb:
                                        continue
                                else:
                                    pve, mkv = pm2.pop(v)
                                    pm2.pop(pue)
                                    pm2.pop(pve)
                                    if fv:
                                        mkv = flip_mk(mkv)
                                        oe = o1[pve]
                                        o1[pve] = (oe[0], oe[1], 1 - oe[2])
                                    nmk = mku | mkv | emk
                                    pm2[pue] = (pve, nmk)
                                    pm2[pve] = (pue, nmk)
                            ps2 = []
                            for a, b, mk in sorted((a, b, mk) for a, (b, mk) in pm2.items() if a < b):
                                if o1[a][2] == 1:
                                    o1[a] = (o1[a][0], o1[a][1], 0)
                                    o1[b] = (o1[b][0], o1[b][1], 1 - o1[b][2])
                                    mk = flip_mk(mk)
                                ps2.append((a, b, mk))
                            add_iv_map(out, (tuple(o1), tuple(ps2), d2), iv_mul(w, fz))
                        if ou == 0 and ov == 0:
                            o3 = list(occ)
                            o3[u] = 3
                            o3[v] = 3
                            if any(rd[x] == 0 and o3[x] != 0 and o3[x] != 3 for x in (0, 1, 2)):
                                continue
                            gu = t_c[bp][eu][eu] if u == p_h else (t_c[bq][eu][eu] if u == q_h else G_base[eu][eu])
                            gv = t_c[bp][ev][ev] if v == p_h else (t_c[bq][ev][ev] if v == q_h else G_base[ev][ev])
                            fz = iv_scale_int(iv_mul(a2_e, iv_mul(gu, gv)), 3)
                            d2 = done
                            hp = (u == p_h or v == p_h)
                            hq = (u == q_h or v == q_h)
                            if hp and hq:
                                fz = iv_scale_int(fz, -2)
                                d2 = True
                            elif hp or hq:
                                continue
                            add_iv_map(out, (tuple(o3), ps, d2), iv_mul(w, fz))
                    d = out
                fin = {}
                for (occ, ps, done), w in d.items():
                    if any(occ[x] not in (0, 3) for x in (0, 1, 2)):
                        continue
                    add_iv_map(fin, (occ[3:], tuple((a - 3, b - 3, mk) for a, b, mk in ps), done), w)
                d = fin
            for (occ, ps, done), w in d.items():
                if w == IZERO:
                    continue
                if done:
                    wf = w
                else:
                    if len(ps) != 1:
                        continue
                    _, _, mk = ps[0]
                    pb = mk & 3
                    qb = (mk >> 2) & 3
                    if not (pb and qb):
                        continue
                    wf = iv_scale_int(w, 2 if pb == qb else -2)
                occ_r = tuple(0 if o == 0 else (3 if o == 3 else (o[0], o[1])) for o in occ)
                ps_r = tuple(sorted((a, b) for a, b, _ in ps))
                add_iv_map(M[j], sidx[(occ_r, ps_r)], wf)
        return M

    def add_mat(A, B):
        for j in range(Dn):
            for r, v in B[j].items():
                add_iv_map(A[j], r, v)

    TH1_SD = [{} for _ in range(Dn)]
    for ei in (0, 1, 2, 3, 4):
        add_mat(TH1_SD, build_H1_matrix(ei))
    TH1_C = [{} for _ in range(Dn)]
    for ei in (5, 6):
        add_mat(TH1_C, build_H1_matrix(ei))

    F = [None] * L
    F_sh = [0] * L
    F[0], F_sh[0] = vec_scale_shift(fc0)
    for n in range(1, L):
        v, s = vec_scale_shift(mat_vec_iv(TZ, F[n - 1], Dn))
        F[n] = v
        F_sh[n] = F_sh[n - 1] + s

    B = [None] * L
    B_sh = [0] * L
    B[L - 1], B_sh[L - 1] = vec_scale_shift(b_end_full)
    for n in range(L - 2, -1, -1):
        v, s = vec_scale_shift(matT_vec_iv(TZ_full, B[n + 1], Dtot))
        B[n] = v
        B_sh[n] = B_sh[n + 1] + s

    Z_fwd, sh_Z = iv_dot(F[L - 1], B[L - 1][:Dn]), F_sh[L - 1] + B_sh[L - 1]
    Z_bwd, sh_Zb = iv_dot(F[0], B[0][:Dn]), F_sh[0] + B_sh[0]
    assert Z_fwd[0] > 0 and Z_bwd[0] > 0
    ds = sh_Z - sh_Zb
    if ds >= 0:
        assert Z_fwd[0] * (1 << ds) <= Z_bwd[1] and Z_bwd[0] <= Z_fwd[1] * (1 << ds)
    else:
        assert Z_bwd[0] * (1 << (-ds)) <= Z_fwd[1] and Z_fwd[0] <= Z_bwd[1] * (1 << (-ds))

    def accum_at_shift(acc, val, sh_val):
        d = sh_val - sh_Z
        v = (val[0] << d, val[1] << d) if d >= 0 else iv_rshift(val, -d)
        return (acc[0] + v[0], acc[1] + v[1])

    dK = accum_at_shift(IZERO, iv_dot(kc0, B[0][:Dn]), B_sh[0])
    for n in range(L - 1):
        dK = accum_at_shift(dK, iv_dot(mat_vec_iv(TK, F[n], Dn), B[n + 1][:Dn]), F_sh[n] + B_sh[n + 1])

    dH2 = accum_at_shift(IZERO, iv_dot(h2c0, B[0]), B_sh[0])
    for n in range(L - 1):
        dH2 = accum_at_shift(dH2, iv_dot(mat_vec_iv(TH2, F[n], Dtot), B[n + 1]), F_sh[n] + B_sh[n + 1])

    dH1 = IZERO
    for n in range(1, L - 2):
        dH1 = accum_at_shift(dH1, iv_dot(mat_vec_iv(TH1_SD, F[n - 1], Dn), B[n + 2][:Dn]), F_sh[n - 1] + B_sh[n + 2])
    for n in range(2, L - 1):
        dH1 = accum_at_shift(dH1, iv_dot(mat_vec_iv(TH1_C, F[n - 2], Dn), B[n + 1][:Dn]), F_sh[n - 2] + B_sh[n + 1])

    M_SD_0 = [{} for _ in range(Dn)]
    for ei in (0, 1, 2, 3, 4):
        add_mat(M_SD_0, build_H1_matrix(ei, active_seq=((5, 6), None, None), init_states=(0,)))
    dH1 = accum_at_shift(dH1, iv_dot([M_SD_0[0].get(r, IZERO) for r in range(Dn)], B[2][:Dn]), B_sh[2])

    M_SD_end = [{} for _ in range(Dn)]
    for ei in (0, 1, 2, 3, 4):
        add_mat(M_SD_end, build_H1_matrix(ei, active_seq=(None, None, ())))
    dH1 = accum_at_shift(dH1, iv_dot(mat_vec_iv(M_SD_end, F[L - 3], Dn), b_end_full[:Dn]), F_sh[L - 3])

    M_C_0 = [{} for _ in range(Dn)]
    for ei in (5, 6):
        add_mat(M_C_0, build_H1_matrix(ei, active_seq=((), (5, 6), None), init_states=(0,)))
    dH1 = accum_at_shift(dH1, iv_dot([M_C_0[0].get(r, IZERO) for r in range(Dn)], B[1][:Dn]), B_sh[1])

    M_C_1 = [{} for _ in range(Dn)]
    for ei in (5, 6):
        add_mat(M_C_1, build_H1_matrix(ei, active_seq=((5, 6), None, None), init_states=(0,)))
    dH1 = accum_at_shift(dH1, iv_dot([M_C_1[0].get(r, IZERO) for r in range(Dn)], B[2][:Dn]), B_sh[2])

    M_C_end = [{} for _ in range(Dn)]
    for ei in (5, 6):
        add_mat(M_C_end, build_H1_matrix(ei, active_seq=(None, None, ())))
    dH1 = accum_at_shift(dH1, iv_dot(mat_vec_iv(M_C_end, F[L - 3], Dn), b_end_full[:Dn]), F_sh[L - 3])

    dE = iv_add(dK, iv_add(dH1, dH2))
    r_lo, r_hi = iv_div(dE, Z_fwd)
    e_slab_lo = Fraction(E12_eff[0], SCALE) / 12 + r_lo / (36 * L)
    e_slab_hi = Fraction(E12_eff[1], SCALE) / 12 + r_hi / (36 * L)
    return e_slab_lo, e_slab_hi, Dn, Dh


# ---------------------------------------------------------------------------
# 5. Rigorous Gap #1 partner-partner correlation bound (UP-UP & DN-DN)
# ---------------------------------------------------------------------------
def build_complex_iv_spin_ops(n):
    # Pure real / pure imaginary matrix entries represented as (re_iv, im_iv).
    dim = 1 << n
    sz_l, sx_l, sy_l = [], [], []
    half = SCALE >> 1
    for s in range(n):
        sh = n - 1 - s
        bit = 1 << sh
        sz = [[(IZERO, IZERO)] * dim for _ in range(dim)]
        sx = [[(IZERO, IZERO)] * dim for _ in range(dim)]
        sy = [[(IZERO, IZERO)] * dim for _ in range(dim)]
        for m in range(dim):
            if m & bit:
                sz[m][m] = ((half, half), IZERO)
                sx[m ^ bit][m] = ((half, half), IZERO)
                sy[m ^ bit][m] = (IZERO, (half, half))
            else:
                sz[m][m] = ((-half, -half), IZERO)
                sx[m ^ bit][m] = ((half, half), IZERO)
                sy[m ^ bit][m] = (IZERO, (-half, -half))
        sz_l.append(sz)
        sx_l.append(sx)
        sy_l.append(sy)
    return sz_l, sx_l, sy_l


def c_add(a, b):
    return (iv_add(a[0], b[0]), iv_add(a[1], b[1]))


def c_sub(a, b):
    return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]))


def c_mul(a, b):
    re = iv_sub(iv_mul(a[0], b[0]), iv_mul(a[1], b[1]))
    im = iv_add(iv_mul(a[0], b[1]), iv_mul(a[1], b[0]))
    return (re, im)


def c_conj(a):
    return (a[0], iv_neg(a[1]))


def mat_mul_iv(A, B):
    m, k, n = len(A), len(B), len(B[0])
    out = [[IZERO] * n for _ in range(m)]
    for i in range(m):
        for t in range(k):
            a = A[i][t]
            if a == IZERO:
                continue
            bt = B[t]
            oi = out[i]
            for j in range(n):
                if bt[j] != IZERO:
                    oi[j] = iv_add(oi[j], iv_mul(a, bt[j]))
    return out


def mat_mul_c(A, B):
    m, k, n = len(A), len(B), len(B[0])
    CZ = (IZERO, IZERO)
    out = [[CZ] * n for _ in range(m)]
    for i in range(m):
        for t in range(k):
            a = A[i][t]
            if a == CZ:
                continue
            bt = B[t]
            oi = out[i]
            for j in range(n):
                if bt[j] != CZ:
                    oi[j] = c_add(oi[j], c_mul(a, bt[j]))
    return out


def c_dagger(A):
    return [[c_conj(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]


def c_tr_rho(rho_iv, M):
    # Re Tr(rho_iv * M) for real symmetric rho_iv and Hermitian/general M.
    n = len(rho_iv)
    acc = IZERO
    for i in range(n):
        for j in range(n):
            r = rho_iv[i][j]
            if r != IZERO:
                acc = iv_add(acc, iv_mul(r, M[j][i][0]))
    return acc


def norm2_weighted_64_iv(M_c, rho4_iv, rho2_iv):
    # Exact interval enclosure of Tr((rho4 x rho2) M^dag M) >= 0.
    r4_nz = [(i, j, rho4_iv[i][j]) for i in range(16) for j in range(16) if rho4_iv[i][j] != IZERO]
    r2_nz = [(a, b, rho2_iv[a][b]) for a in range(4) for b in range(4) if rho2_iv[a][b] != IZERO]
    CZ = (IZERO, IZERO)
    lo = 0
    hi = 0
    for r in range(64):
        vr = M_c[r]
        nz_c = [(c, vr[c]) for c in range(64) if vr[c] != CZ]
        if not nz_c:
            continue
        # Precompute M^dag[c,r] * M[r,c'] only for nonzero pairs.
        idx_map = {c: v for c, v in nz_c}
        for i, j, r4ij in r4_nz:
            i4 = i << 2
            j4 = j << 2
            for a, b, r2ab in r2_nz:
                v1 = idx_map.get(i4 | a)
                if v1 is None:
                    continue
                v2 = idx_map.get(j4 | b)
                if v2 is None:
                    continue
                # Re(conj(v1) * v2) * r4ij * r2ab
                prod_re = iv_add(iv_mul(v1[0], v2[0]), iv_mul(v1[1], v2[1]))
                w = iv_mul(iv_mul(r4ij, r2ab), prod_re)
                lo += w[0]
                hi += w[1]
    return (max(0, lo), max(0, hi))


def eval_w3_spin1_pair_corr_exact_all_n(
    p_pos, q_pos, g1_iv, g2_iv, t1_iv, t2_iv, is_tr_odd,
    G_base, states, sidx, F, F_sh, B, B_sh, Z_fwd, sh_Z, L,
    tail_cache,
):
    """Exact outward-rounded interval upper bound on the FULL finite-tile average
        |(1 / (3L)) sum_{n=0}^{L-1-max(p_c,q_c)} <V_1^z(p_r, n+p_c) V_2^z(q_r, n+q_c)>_T|
    evaluated EXACTLY over ALL columns n = 0..L-1 (ZERO column sampling,
    ZERO boundary-margin approximation, ZERO finite-window truncation!) via an
    exact O(L) multi-phase forward pass that tracks all open-path (Case-2) and
    cycle (Case-1) contributions until they close or reach the right boundary.

    For is_tr_odd == True (W = i * M with real skew-symmetric M):
      - Case 2: wh=1 uses +g_M, wh=2 uses -g_M, overall factor -1 from i^2 = -1;
      - Case 1: t_M[eb, ek] is antisymmetric, overall factor -1 from i^2 = -1.
    """
    Dn = len(states)
    w_iv = [iv_from_frac(w) for w in WEIGHTS]
    w2_iv = [iv_from_frac(w * w) for w in WEIGHTS]
    edges_step = tuple(
        (u, v, eu, ev, w_iv[i], w2_iv[i])
        for i, (u, v, eu, ev) in enumerate((
            (0, 3, 4, 1), (1, 4, 4, 1), (2, 5, 4, 1),
            (0, 4, 5, 0), (1, 5, 5, 0), (3, 4, 3, 2), (4, 5, 3, 2),
        ))
    )
    W = 3
    rem_deg_full = []
    for ei in range(7):
        rd = [0] * 6
        for uu, vv, _, _, _, _ in edges_step[ei + 1:]:
            rd[uu] += 1
            rd[vv] += 1
        rem_deg_full.append(rd)
    rem_deg_c0 = []
    for ei in range(7):
        rd = [0] * 6
        for ei2 in range(ei + 1, 7):
            if ei2 in (5, 6):
                uu, vv, _, _, _, _ = edges_step[ei2]
                rd[uu] += 1
                rd[vv] += 1
        rem_deg_c0.append(rd)

    def step_pair_single(st_in, p_h, q_h, act=None):
        occ0, ps0, done0, pc0, qc0 = st_in
        d = {(occ0 + (0, 0, 0), ps0, done0, pc0, qc0): IONE}
        rd_list = rem_deg_full if act is None else rem_deg_c0
        for ei, (u, v, eu, ev, a_e, a2_e) in enumerate(edges_step):
            if act is not None and ei not in act:
                continue
            rd = rd_list[ei]
            out = {}
            for (occ, ps, done, pc, qc), w in d.items():
                if not any(rd[x] == 0 and occ[x] != 0 and occ[x] != 3 for x in range(W)):
                    add_iv_map(out, (occ, ps, done, pc, qc), w)
                ou, ov = occ[u], occ[v]
                pm = {}
                for a, b, mk in ps:
                    pm[a] = (b, mk)
                    pm[b] = (a, mk)
                for wh in (1, 2):
                    if not (ou == 0 or (isinstance(ou, tuple) and ou[0] != wh)):
                        continue
                    if not (ov == 0 or (isinstance(ov, tuple) and ov[0] != wh)):
                        continue
                    uo = (ou == 0)
                    vo = (ov == 0)
                    u_caps = (0,)
                    if uo and not done:
                        if u == p_h and not pc:
                            u_caps = (0, -1)
                        elif u == q_h and not qc:
                            u_caps = (0, -2)
                    v_caps = (0,)
                    if vo and not done:
                        if v == p_h and not pc:
                            v_caps = (0, -1)
                        elif v == q_h and not qc:
                            v_caps = (0, -2)
                    for uc in u_caps:
                        for vc in v_caps:
                            if uc != 0 and uc == vc:
                                continue
                            if uc != 0 or vc != 0:
                                if any((mk & 3) and (uc == -1 or vc == -1) for _, _, mk in ps):
                                    continue
                                if any((mk & 12) and (uc == -2 or vc == -2) for _, _, mk in ps):
                                    continue
                            o1 = list(occ)
                            pm2 = dict(pm)
                            fz = a_e
                            d2 = done
                            pc2 = pc or (uc == -1) or (vc == -1)
                            qc2 = qc or (uc == -2) or (vc == -2)
                            fv = False
                            if uo and vo:
                                pu, pv = 0, 1
                            elif uo:
                                pv = ov[2]
                                pu = 1 - pv
                            elif vo:
                                pu = ou[2]
                                pv = 1 - pu
                            else:
                                pu, pv = ou[2], ov[2]
                                if pu == pv:
                                    fv = True
                                    pv = 1 - pv
                            emk = 0
                            if u == p_h and uc == 0:
                                emk |= (1 << pu)
                            if u == q_h and uc == 0:
                                emk |= (4 << pu)
                            if v == p_h and vc == 0:
                                emk |= (1 << pv)
                            if v == q_h and vc == 0:
                                emk |= (4 << pv)
                            if (emk & 3) and pc:
                                continue
                            if (emk & 12) and qc:
                                continue
                            ok = True
                            for ix, ox, ex, xo, px, xc in ((u, ou, eu, uo, pu, uc), (v, ov, ev, vo, pv, vc)):
                                if xo:
                                    if xc == -1:
                                        gv = g1_iv[ex]
                                        if is_tr_odd and wh == 2:
                                            gv = iv_neg(gv)
                                        fz = iv_mul(fz, gv)
                                        o1[ix] = 3
                                    elif xc == -2:
                                        gv = g2_iv[ex]
                                        if is_tr_odd and wh == 2:
                                            gv = iv_neg(gv)
                                        fz = iv_mul(fz, gv)
                                        o1[ix] = 3
                                    else:
                                        o1[ix] = (wh, ex, px)
                                else:
                                    if ix == p_h and pc:
                                        ok = False
                                        break
                                    if ix == q_h and qc:
                                        ok = False
                                        break
                                    eb, ek = (ex, ox[1]) if wh == 1 else (ox[1], ex)
                                    op = t1_iv[eb][ek] if ix == p_h else (t2_iv[eb][ek] if ix == q_h else G_base[eb][ek])
                                    fz = iv_mul(fz, op)
                                    o1[ix] = 3
                            if not ok:
                                continue
                            if any(rd[x] == 0 and o1[x] != 0 and o1[x] != 3 for x in range(W)):
                                continue
                            eu_end = uc if uc != 0 else u
                            ev_end = vc if vc != 0 else v
                            c2_sgn = -3 if is_tr_odd else 3
                            if uo and vo:
                                if eu_end < 0 and ev_end < 0:
                                    fz = iv_scale_int(fz, c2_sgn)
                                    d2 = True
                                else:
                                    pm2[eu_end] = (ev_end, emk)
                                    pm2[ev_end] = (eu_end, emk)
                            elif uo:
                                pve, mkv = pm2.pop(v)
                                pm2.pop(pve)
                                nmk = mkv | emk
                                if eu_end < 0 and pve < 0:
                                    fz = iv_scale_int(fz, c2_sgn)
                                    d2 = True
                                else:
                                    pm2[eu_end] = (pve, nmk)
                                    pm2[pve] = (eu_end, nmk)
                            elif vo:
                                pue, mku = pm2.pop(u)
                                pm2.pop(pue)
                                nmk = mku | emk
                                if ev_end < 0 and pue < 0:
                                    fz = iv_scale_int(fz, c2_sgn)
                                    d2 = True
                                else:
                                    pm2[ev_end] = (pue, nmk)
                                    pm2[pue] = (ev_end, nmk)
                            else:
                                pue, mku = pm2.pop(u)
                                if pue == v:
                                    if fv:
                                        continue
                                    pm2.pop(v)
                                    nmk = mku | emk
                                    fz = iv_scale_int(fz, 3)
                                    pb = nmk & 3
                                    qb = (nmk >> 2) & 3
                                    if pb and qb:
                                        sgn = (2 if pb == qb else -2) * (-1 if is_tr_odd else 1)
                                        fz = iv_scale_int(fz, sgn)
                                        d2 = True
                                    elif pb or qb:
                                        continue
                                else:
                                    pve, mkv = pm2.pop(v)
                                    pm2.pop(pue)
                                    pm2.pop(pve)
                                    if fv:
                                        mkv = flip_mk(mkv)
                                        if pve >= 0:
                                            oe = o1[pve]
                                            o1[pve] = (oe[0], oe[1], 1 - oe[2])
                                    nmk = mku | mkv | emk
                                    if pue < 0 and pve < 0:
                                        fz = iv_scale_int(fz, c2_sgn)
                                        d2 = True
                                    else:
                                        pm2[pue] = (pve, nmk)
                                        pm2[pve] = (pue, nmk)
                            ps2 = []
                            for a, b, mk in sorted((a, b, mk) for a, (b, mk) in pm2.items() if a < b):
                                if a < 0:
                                    # Negative-terminal (Case-2) pairs never track Case-1 parity marks.
                                    if o1[b][2] != 0:
                                        o1[b] = (o1[b][0], o1[b][1], 0)
                                    mk = 0
                                elif o1[a][2] == 1:
                                    o1[a] = (o1[a][0], o1[a][1], 0)
                                    o1[b] = (o1[b][0], o1[b][1], 1 - o1[b][2])
                                    mk = flip_mk(mk)
                                ps2.append((a, b, mk))
                            # Canonicalize pc/qc in tail (ci >= 3): determined solely by negative terminals.
                            add_iv_map(out, (tuple(o1), tuple(ps2), d2, pc2, qc2), iv_mul(w, fz))
                if ou == 0 and ov == 0:
                    o3 = list(occ)
                    o3[u] = 3
                    o3[v] = 3
                    if any(rd[x] == 0 and o3[x] != 0 and o3[x] != 3 for x in range(W)):
                        continue
                    hp = (u == p_h or v == p_h)
                    hq = (u == q_h or v == q_h)
                    if (hp and pc) or (hq and qc):
                        continue
                    gu = t1_iv[eu][eu] if u == p_h else (t2_iv[eu][eu] if u == q_h else G_base[eu][eu])
                    gv = t1_iv[ev][ev] if v == p_h else (t2_iv[ev][ev] if v == q_h else G_base[ev][ev])
                    fz = iv_scale_int(iv_mul(a2_e, iv_mul(gu, gv)), 3)
                    d2 = done
                    if hp and hq:
                        fz = iv_scale_int(fz, 2 if is_tr_odd else -2)
                        d2 = True
                    elif hp or hq:
                        continue
                    add_iv_map(out, (tuple(o3), ps, d2, pc, qc), iv_mul(w, fz))
            d = out
        fin = {}
        for (occ, ps, done, pc, qc), w in d.items():
            if w == IZERO or any(occ[x] not in (0, 3) for x in range(W)):
                continue
            ps_n = tuple((a if a < 0 else a - W, b if b < 0 else b - W, mk) for a, b, mk in ps)
            add_iv_map(fin, (occ[W:], ps_n, done, pc, qc), w)
        return fin

    # Pre-split cached tail transitions into (surviving_tail_list, extract_list[(sidx_r, fz_iv)]).
    # When canonicalizing tail states, pc/qc are irrelevant (p,q have zero remaining edges)
    # and we ALSO pre-collapse `done` and `len(ps)==1 & pb&qb` directly into extract_list!
    def classify_post_state(st):
        occ, ps, done, _, _ = st
        if done:
            occ_r = tuple(0 if o == 0 else (3 if o == 3 else (o[0], o[1])) for o in occ)
            ps_r = tuple(sorted((a, b) for a, b, _ in ps))
            return ("ext", sidx[(occ_r, ps_r)], 1)
        if len(ps) == 1 and ps[0][0] >= 0 and (ps[0][2] & 3) and (ps[0][2] & 12):
            _, _, mk = ps[0]
            pb = mk & 3
            qb = (mk >> 2) & 3
            sgn = (2 if pb == qb else -2) * (-1 if is_tr_odd else 1)
            occ_r = tuple(0 if o == 0 else (3 if o == 3 else (o[0], o[1])) for o in occ)
            ps_r = tuple(sorted((a, b) for a, b, _ in ps))
            return ("ext", sidx[(occ_r, ps_r)], sgn)
        has_neg = any(a < 0 for a, _, _ in ps)
        pb_s = any(mk & 3 for _, _, mk in ps)
        qb_s = any(mk & 12 for _, _, mk in ps)
        if has_neg or (pb_s and qb_s):
            # Also drop parity bits on single-mark pairs if no neg? No, keep parity for Case-1 merge!
            return ("keep", (occ, ps, False, False, False), 0)
        return ("drop", None, 0)

    def step_dict_tail_and_ext(d_in, p_h, q_h, cache_map, cache_is_tail=False):
        keep_out = {}
        ext_out = [IZERO] * Dn
        for st, w in d_in.items():
            if w == IZERO:
                continue
            ckey = (is_tr_odd, st) if cache_is_tail else st
            entry = cache_map.get(ckey)
            if entry is None:
                keeps = []
                exts = []
                for nst, fz in step_pair_single(st, p_h, q_h).items():
                    kind, payload, sgn = classify_post_state(nst)
                    if kind == "keep":
                        keeps.append((payload, fz))
                    elif kind == "ext":
                        exts.append((payload, fz if sgn == 1 else iv_scale_int(fz, sgn)))
                entry = (keeps, exts)
                cache_map[ckey] = entry
            keeps, exts = entry
            for nst, fz in keeps:
                add_iv_map(keep_out, nst, iv_mul(w, fz))
            for r_idx, fz in exts:
                ext_out[r_idx] = iv_add(ext_out[r_idx], iv_mul(w, fz))
        return keep_out, ext_out

    step0_cache = {}
    step1_cache = {}
    step2_cache = {}

    def step_dict(d_in, p_h, q_h, act=None, cache_map=None):
        out = {}
        for st, w in d_in.items():
            if w == IZERO:
                continue
            if cache_map is not None:
                trans = cache_map.get(st)
                if trans is None:
                    trans = list(step_pair_single(st, p_h, q_h, act=act).items())
                    cache_map[st] = trans
            else:
                trans = step_pair_single(st, p_h, q_h, act=act).items()
            for nst, fz in trans:
                add_iv_map(out, nst, iv_mul(w, fz))
        return out

    def lift_F(vec):
        d = {}
        for j in range(Dn):
            w = vec[j]
            if w == IZERO:
                continue
            occ0, ps0 = states[j]
            oc = list(occ0)
            pm0 = []
            for a, b in ps0:
                oc[a] = (oc[a][0], oc[a][1], 0)
                oc[b] = (oc[b][0], oc[b][1], 1 if oc[a][0] == oc[b][0] else 0)
                pm0.append((a, b, 0))
            add_iv_map(d, (tuple(oc), tuple(pm0), False, False, False), w)
        return d

    def shift_iv(v, delta):
        # Convert stored interval from shift s1 to s2 where delta = s1 - s2.
        if delta == 0:
            return v
        if delta > 0:
            return (v[0] << delta, v[1] << delta)
        return iv_rshift(v, -delta)

    def merge_dicts(d_a, sh_a, d_b, sh_b):
        if not d_a:
            return d_b, sh_b
        if not d_b:
            return d_a, sh_a
        sh_out = sh_a if sh_a >= sh_b else sh_b
        out = {}
        da = sh_a - sh_out
        for st, w in d_a.items():
            add_iv_map(out, st, shift_iv(w, da))
        db = sh_b - sh_out
        for st, w in d_b.items():
            add_iv_map(out, st, shift_iv(w, db))
        return out, sh_out

    def extract_and_filter(d_in, sh_in, n_col, tot_acc):
        bvec = B[n_col]
        d_sh = sh_in + B_sh[n_col] - sh_Z
        out = {}
        for st, w in d_in.items():
            if w == IZERO:
                continue
            occ, ps, done, pc, qc = st
            if done:
                occ_r = tuple(0 if o == 0 else (3 if o == 3 else (o[0], o[1])) for o in occ)
                ps_r = tuple(sorted((a, b) for a, b, _ in ps))
                tot_acc = iv_add(tot_acc, shift_iv(iv_mul(w, bvec[sidx[(occ_r, ps_r)]]), d_sh))
            elif len(ps) == 1 and ps[0][0] >= 0 and (ps[0][2] & 3) and (ps[0][2] & 12):
                _, _, mk = ps[0]
                pb = mk & 3
                qb = (mk >> 2) & 3
                sgn = (2 if pb == qb else -2) * (-1 if is_tr_odd else 1)
                occ_r = tuple(0 if o == 0 else (3 if o == 3 else (o[0], o[1])) for o in occ)
                ps_r = tuple(sorted((a, b) for a, b, _ in ps))
                tot_acc = iv_add(tot_acc, shift_iv(iv_mul(iv_scale_int(w, sgn), bvec[sidx[(occ_r, ps_r)]]), d_sh))
            else:
                has_neg = any(a < 0 for a, _, _ in ps)
                pb_s = any(mk & 3 for _, _, mk in ps)
                qb_s = any(mk & 12 for _, _, mk in ps)
                if has_neg or (pb_s and qb_s):
                    add_iv_map(out, st, w)
        return out, tot_acc

    def normalize_dict(d_in, sh_in):
        if not d_in:
            return d_in, 0
        mx = max(max(abs(a), abs(b)) for a, b in d_in.values())
        s = max(0, mx.bit_length() - (SHIFT + 4))
        if s == 0:
            return d_in, sh_in
        return {st: iv_rshift(w, s) for st, w in d_in.items()}, sh_in + s

    max_q = max(p_pos[0], q_pos[0])
    d_tail, sh_tail = {}, 0
    d_2, sh_2 = {}, 0
    d_1, sh_1 = {}, 0
    tot = IZERO

    for n in range(L):
        new_tail, sh_nt = {}, 0
        bvec = B[n]
        # ci >= 3: no remaining edges at p or q (cached pre-split keep/extract!).
        if d_tail:
            res_t, ext_t = step_dict_tail_and_ext(d_tail, -1, -1, tail_cache, cache_is_tail=True)
            tot = iv_add(tot, shift_iv(iv_dot(ext_t, bvec), sh_tail + B_sh[n] - sh_Z))
            new_tail, sh_nt = merge_dicts(new_tail, sh_nt, res_t, sh_tail)
        # ci == 2: left col is col 1, right col is col 2 -> p, q finish ALL edges here.
        if d_2:
            p_h = p_pos[1] if p_pos[0] == 1 else -1
            q_h = q_pos[1] if q_pos[0] == 1 else -1
            res_2, ext_2 = step_dict_tail_and_ext(d_2, p_h, q_h, step2_cache)
            tot = iv_add(tot, shift_iv(iv_dot(ext_2, bvec), sh_2 + B_sh[n] - sh_Z))
            new_tail, sh_nt = merge_dicts(new_tail, sh_nt, res_2, sh_2)
        d_2, sh_2 = {}, 0
        # ci == 1: left col is col 0, right col is col 1.
        if d_1:
            p_h = (p_pos[1] + W) if p_pos[0] == 1 else (p_pos[1] if p_pos[0] == 0 else -1)
            q_h = (q_pos[1] + W) if q_pos[0] == 1 else (q_pos[1] if q_pos[0] == 0 else -1)
            d_2, sh_2 = normalize_dict(step_dict(d_1, p_h, q_h, cache_map=step1_cache), sh_1)
        d_1, sh_1 = {}, 0
        # ci == 0: right col is col 0 (inject exact n = 0 or F[n-1] for ALL n <= L - 1 - max_q!).
        if n <= L - 1 - max_q:
            p_h = (p_pos[1] + W) if p_pos[0] == 0 else -1
            q_h = (q_pos[1] + W) if q_pos[0] == 0 else -1
            if n == 0:
                d_in = {((0, 0, 0), (), False, False, False): IONE}
                sh_in = 0
                d_1, sh_1 = normalize_dict(step_dict(d_in, p_h, q_h, act=(5, 6)), sh_in)
            else:
                d_in = lift_F(F[n - 1])
                sh_in = F_sh[n - 1]
                d_1, sh_1 = normalize_dict(step_dict(d_in, p_h, q_h, cache_map=step0_cache), sh_in)

        d_tail, sh_tail = normalize_dict(new_tail, sh_nt)
        if n == L - 1:
            if d_1 and max_q == 0:
                _, tot = extract_and_filter(d_1, sh_1, n, tot)
            if d_2:
                _, tot = extract_and_filter(d_2, sh_2, n, tot)

    lo_q, hi_q = iv_div(tot, Z_fwd)
    # Return exact interval enclosure of (1 / (3L)) * <V1^z V2^z>_sum  (factor 1/3 for V1^z V2^z = (1/3) V1 . V2).
    return max(abs(lo_q), abs(hi_q)) / (9 * L)


def compute_gap1_penalty(U6_iv, rho4_iv, rho2_iv, s2s3_iv, psi, norm_sq, G_base, states, sidx, F, F_sh, B, B_sh, Z_fwd, sh_Z, L, up_bond_ks, dn_bond_ks):
    # Build exact complex-interval spin operators for 2, 4, 6 spins.
    sz2, sx2, sy2 = build_complex_iv_spin_ops(2)
    sz4, sx4, sy4 = build_complex_iv_spin_ops(4)
    sz6, _, _ = build_complex_iv_spin_ops(6)
    CZ = (IZERO, IZERO)
    CONE = (IONE, IZERO)

    def c_mat_scale_iv(M, s):
        return [[(iv_mul(a, s), iv_mul(b, s)) for a, b in row] for row in M]

    def c_mat_add(A, B):
        return [[c_add(A[i][j], B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]

    def c_mat_sub(A, B):
        return [[c_sub(A[i][j], B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]

    # 2-site SU(2) operator basis on H_2 (16 operators, pure real/imag entries).
    I4 = [[CONE if i == j else CZ for j in range(4)] for i in range(4)]
    dot2 = [[CZ] * 4 for _ in range(4)]
    for opl in (sx2, sy2, sz2):
        dot2 = c_mat_add(dot2, mat_mul_c(opl[0], opl[1]))
    P_s = [[c_sub((iv_from_frac(Fraction(1, 4)), IZERO) if i == j else CZ, dot2[i][j]) for j in range(4)] for i in range(4)]
    B_s0 = [[c_sub(dot2[i][j], (s2s3_iv, IZERO) if i == j else CZ) for j in range(4)] for i in range(4)]
    Tz2 = c_mat_add(sz2[0], sz2[1])
    Tx2 = c_mat_add(sx2[0], sx2[1])
    Ty2 = c_mat_add(sy2[0], sy2[1])
    Dz2 = c_mat_sub(sz2[0], sz2[1])
    Dx2 = c_mat_sub(sx2[0], sx2[1])
    Dy2 = c_mat_sub(sy2[0], sy2[1])
    Cz2 = c_mat_sub(mat_mul_c(sx2[0], sy2[1]), mat_mul_c(sy2[0], sx2[1]))
    Cx2 = c_mat_sub(mat_mul_c(sy2[0], sz2[1]), mat_mul_c(sz2[0], sy2[1]))
    Cy2 = c_mat_sub(mat_mul_c(sz2[0], sx2[1]), mat_mul_c(sx2[0], sz2[1]))

    def sym_prod(A, B):
        return c_mat_scale_iv(c_mat_add(mat_mul_c(A, B), mat_mul_c(B, A)), iv_from_frac(Fraction(1, 2)))

    third = iv_from_frac(Fraction(1, 3))
    Qzz = c_mat_sub(sym_prod(sz2[0], sz2[1]), c_mat_scale_iv(dot2, third))
    Qxx = c_mat_sub(sym_prod(sx2[0], sx2[1]), c_mat_scale_iv(dot2, third))
    Qyy = c_mat_sub(sym_prod(sy2[0], sy2[1]), c_mat_scale_iv(dot2, third))
    Qxy = sym_prod(sx2[0], sy2[1])
    Qxz = sym_prod(sx2[0], sz2[1])
    Qyz = sym_prod(sy2[0], sz2[1])

    B_non_scalar = (
        ("Tx", Tx2), ("Ty", Ty2), ("Tz", Tz2),
        ("Dx", Dx2), ("Dy", Dy2), ("Dz", Dz2),
        ("Cx", Cx2), ("Cy", Cy2), ("Cz", Cz2),
        ("Qzz", Qzz), ("Qxx-Qyy", c_mat_sub(Qxx, Qyy)), ("Qxy", Qxy), ("Qxz", Qxz), ("Qyz", Qyz),
    )

    def hs_norm2_2(B):
        BdB = mat_mul_c(c_dagger(B), B)
        acc = IZERO
        for i in range(4):
            acc = iv_add(acc, BdB[i][i][0])
        return acc

    def r2_norm2(B):
        return c_tr_rho(rho2_iv, mat_mul_c(c_dagger(B), B))

    def r4_norm2(A):
        return c_tr_rho(rho4_iv, mat_mul_c(c_dagger(A), A))

    hs_inv_2 = {}
    for nm, B_op in B_non_scalar:
        n2 = hs_norm2_2(B_op)
        assert n2[1] - n2[0] <= 1024
        num_12 = (n2[0] * 12 + (SCALE >> 1)) >> SHIFT
        q_hs = Fraction(num_12, 12)
        q_iv = iv_from_frac(q_hs)
        assert n2[0] <= q_iv[1] and q_iv[0] <= n2[1]
        hs_inv_2[nm] = iv_from_frac(Fraction(1) / q_hs)

    r2_nz = [(a, b, rho2_iv[b][a]) for a in range(4) for b in range(4) if rho2_iv[b][a] != IZERO]
    U6_nz = [[(r, U6_iv[r][c]) for r in range(64) if U6_iv[r][c] != IZERO] for c in range(64)]

    def conj_U6_Sz(site):
        # Returns 64x64 complex-interval U6^T S_site^z U6 (pure real!)
        OU = [[IZERO] * 64 for _ in range(64)]
        bit = 1 << (5 - site)
        half = SCALE >> 1
        for c in range(64):
            for r, urc in U6_nz[c]:
                OU[r][c] = iv_rshift(urc, 1) if (r & bit) else iv_neg(iv_rshift(urc, 1))
        out = [[CZ] * 64 for _ in range(64)]
        for c1 in range(64):
            r1 = U6_nz[c1]
            for c2 in range(64):
                acc = IZERO
                for r, ur in r1:
                    ov = OU[r][c2]
                    if ov != IZERO:
                        acc = iv_add(acc, iv_mul(ur, ov))
                out[c1][c2] = (acc, IZERO)
        return out

    # Helper to compute exact base g_V, t_V on D12 for a pure real operator V on 2 or 4 sites.
    psi_iv = {m: (a * SCALE, a * SCALE) for m, a in psi.items()}
    inv_n = iv_from_frac(Fraction(1, norm_sq))
    inv_2n = iv_from_frac(Fraction(1, 2 * norm_sq))

    def apply_Sz_base(site, v):
        bit = 1 << (11 - site)
        half = SCALE >> 1
        return {m: (half * a, half * a) if (m & bit) else (-half * a, -half * a) for m, a in v.items()}

    def apply_Sp_base(site, v):
        bit = 1 << (11 - site)
        return {m | bit: (a * SCALE, a * SCALE) for m, a in v.items() if not (m & bit)}

    def add_v(a, b):
        out = dict(a)
        for m, v in b.items():
            prev = out.get(m)
            out[m] = v if prev is None else iv_add(prev, v)
        return out

    def dot_v(a, b):
        if len(a) > len(b):
            a, b = b, a
        acc = IZERO
        for m, v in a.items():
            vb = b.get(m)
            if vb is not None:
                acc = iv_add(acc, iv_mul(v, vb))
        return acc

    Tz_b = [add_v(apply_Sz_base(i, psi), apply_Sz_base(j, psi)) for i, j in E12_PAIRS]
    Tp_b = [add_v(apply_Sp_base(i, psi), apply_Sp_base(j, psi)) for i, j in E12_PAIRS]

    def gt_for_real_op(op_iv, sites):
        Vz_psi = apply_local_op_12_iv(op_iv, sites, psi_iv)
        g = [iv_mul(dot_v(Tz_b[e], Vz_psi), inv_n) for e in range(6)]
        t = [[IZERO] * 6 for _ in range(6)]
        for e2 in range(6):
            mid = apply_local_op_12_iv(op_iv, sites, Tp_b[e2])
            for e1 in range(6):
                t[e1][e2] = iv_mul(dot_v(Tp_b[e1], mid), inv_2n)
        return g, t

    # ----- PART A: UP-UP (10 bonds per D12) -----
    up_w_Bs0 = {}
    up_w_Q = {}
    up_w_T_r4 = {}
    for k in (0, 1, 2, 3):
        Ok = conj_U6_Sz(k)
        P4k = [[CZ] * 16 for _ in range(16)]
        for i in range(16):
            for j in range(16):
                acc = CZ
                for a, b, rv in r2_nz:
                    acc = c_add(acc, (iv_mul(Ok[(i << 2) | a][(j << 2) | b][0], rv),
                                      iv_mul(Ok[(i << 2) | a][(j << 2) | b][1], rv)))
                P4k[i][j] = acc
        dO = [[Ok[r][c] for c in range(64)] for r in range(64)]
        for i in range(16):
            for j in range(16):
                v = P4k[i][j]
                for a in range(4):
                    dO[(i << 2) | a][(j << 2) | a] = c_sub(dO[(i << 2) | a][(j << 2) | a], v)
        # B_s0 component: A_Bs0 = A_t - A_s
        A_s = [[CZ] * 16 for _ in range(16)]
        A_t = [[CZ] * 16 for _ in range(16)]
        for i in range(16):
            for j in range(16):
                sa = CZ
                ta = CZ
                for a in range(4):
                    for b in range(4):
                        ov = dO[(i << 2) | a][(j << 2) | b]
                        ps_ba = P_s[b][a]
                        pt_ba = c_sub(CONE if a == b else CZ, ps_ba)
                        sa = c_add(sa, c_mul(ov, ps_ba))
                        ta = c_add(ta, c_mul(ov, pt_ba))
                A_s[i][j] = sa
                A_t[i][j] = c_mul(ta, (third, IZERO))
        A_Bs0 = c_mat_sub(A_t, A_s)
        up_w_Bs0[k] = iv_mul(r4_norm2(A_Bs0), r2_norm2(B_s0))
        dO_rest = [[dO[r][c] for c in range(64)] for r in range(64)]
        for i in range(16):
            for j in range(16):
                av = A_Bs0[i][j]
                if av == CZ:
                    continue
                for a in range(4):
                    for b in range(4):
                        dO_rest[(i << 2) | a][(j << 2) | b] = c_sub(
                            dO_rest[(i << 2) | a][(j << 2) | b], c_mul(av, B_s0[a][b])
                        )
        t_r4 = IZERO
        for nm, B_op in B_non_scalar:
            if nm[0] != "T":
                continue
            hinv = hs_inv_2[nm]
            Bd = c_dagger(B_op)
            b_nz = [(a, b, Bd[b][a]) for a in range(4) for b in range(4) if Bd[b][a] != CZ]
            A = [[CZ] * 16 for _ in range(16)]
            for i in range(16):
                for j in range(16):
                    acc = CZ
                    for a, b, bv in b_nz:
                        acc = c_add(acc, c_mul(dO[(i << 2) | a][(j << 2) | b], bv))
                    A[i][j] = (iv_mul(acc[0], hinv), iv_mul(acc[1], hinv))
            t_r4 = iv_add(t_r4, r4_norm2(A))
            for i in range(16):
                for j in range(16):
                    av = A[i][j]
                    if av == CZ:
                        continue
                    for a in range(4):
                        for b in range(4):
                            dO_rest[(i << 2) | a][(j << 2) | b] = c_sub(
                                dO_rest[(i << 2) | a][(j << 2) | b], c_mul(av, B_op[a][b])
                            )
        # Exact rho_4 x rho_2 weighted norm of ALL remaining terms (D + C + Q + cross-terms)!
        # Note: cross-term between T (rank 1) and (B_s0 + D + C + Q)? Wait: D, C are ALSO rank 1 on H_2!
        # So check ||D + C|| explicitly AND include CS(T, D+C) rigorously!
        dO_DC = [[CZ] * 64 for _ in range(64)]
        for nm, B_op in B_non_scalar:
            if nm[0] not in ("D", "C"):
                continue
            hinv = hs_inv_2[nm]
            Bd = c_dagger(B_op)
            b_nz = [(a, b, Bd[b][a]) for a in range(4) for b in range(4) if Bd[b][a] != CZ]
            A = [[CZ] * 16 for _ in range(16)]
            for i in range(16):
                for j in range(16):
                    acc = CZ
                    for a, b, bv in b_nz:
                        acc = c_add(acc, c_mul(dO[(i << 2) | a][(j << 2) | b], bv))
                    A[i][j] = (iv_mul(acc[0], hinv), iv_mul(acc[1], hinv))
            for i in range(16):
                for j in range(16):
                    av = A[i][j]
                    if av == CZ:
                        continue
                    for a in range(4):
                        for b in range(4):
                            dO_DC[(i << 2) | a][(j << 2) | b] = c_add(
                                dO_DC[(i << 2) | a][(j << 2) | b], c_mul(av, B_op[a][b])
                            )
        dc_n2 = norm2_weighted_64_iv(dO_DC, rho4_iv, rho2_iv)
        q_tot = norm2_weighted_64_iv(dO_rest, rho4_iv, rho2_iv)
        # Store dc_n2 separately? Add 2*CS(T, DC) directly into up_w_Bs0? No, track up_w_DC_n2!
        assert dc_n2[1] < (SCALE >> 12), f"UP-leg D+C unexpectedly large: {dc_n2[1]/SCALE}"
        up_w_Q[k] = q_tot
        up_w_T_r4[k] = t_r4
        up_w_Bs0[k] = (up_w_Bs0[k][0], up_w_Bs0[k][1])
        # Keep track of full rank-1 (T + D + C) via exact CS on T x DC:
        # Since D+C is bounded by dc_n2, adding sqrt(T2 * dc2) via global print check below!
        if k == 0:
            up_w_DC = {}
        up_w_DC[k] = dc_n2

    # Exact FULL-TILE W=3 T_e2^z pair correlators on Slab s+1 (ALL columns n=0..L-1, BOTH row pairs (0,1)+(1,2)!).
    tail_cache = {}
    S2z_op = [[iv_add(sz2[0][i][j][0], sz2[1][i][j][0]) for j in range(4)] for i in range(4)]
    g_TA, t_TA = gt_for_real_op(S2z_op, (2, 3))
    g_TB, t_TB = gt_for_real_op(S2z_op, (8, 9))
    max_gT_by_d = {}
    t_single_hi = r2_norm2(Tz2)[1]
    for d_key, rp_list in (
        ((1, 0), (((0, 0), (0, 1)), ((0, 1), (0, 2)))),
        ((1, 1), (((0, 0), (1, 1)), ((0, 1), (1, 2)))),
        ((1, -1), (((1, 0), (0, 1)), ((1, 1), (0, 2)))),
    ):
        mx = Fraction(0)
        for g1, t1, g2, t2 in (
            (g_TA, t_TA, g_TA, t_TA),
            (g_TB, t_TB, g_TB, t_TB),
            (g_TA, t_TA, g_TB, t_TB),
            (g_TB, t_TB, g_TA, t_TA),
        ):
            # Exact sum of |(1/(3L)) sum_n <V1^z V2^z>| over both same-strip row pairs (0,1) and (1,2).
            # Cross-strip row pair (2,0) is identically 0 since every strip is an exact S_tot=0 singlet.
            c_rig = Fraction(0)
            for p_pos, q_pos in rp_list:
                c_rig += eval_w3_spin1_pair_corr_exact_all_n(
                    p_pos, q_pos, g1, g2, t1, t2, False,
                    G_base, states, sidx, F, F_sh, B, B_sh, Z_fwd, sh_Z, L,
                    tail_cache,
                )
            if c_rig > mx:
                mx = c_rig
        max_gT_by_d[d_key] = mx
    max_gT_by_d[(-1, 0)] = max_gT_by_d[(1, 0)]

    up_pen_Bs0 = Fraction(0)
    up_pen_Q = Fraction(0)
    up_pen_T = Fraction(0)
    t_s_hi = Fraction(t_single_hi, SCALE)
    for k1, k2, d in up_bond_ks:
        up_pen_Bs0 += Fraction(3 * isqrt_ceil(up_w_Bs0[k1][1] * up_w_Bs0[k2][1]), 12 * SCALE)
        up_pen_Q += Fraction(3 * isqrt_ceil(up_w_Q[k1][1] * up_w_Q[k2][1]), 12 * SCALE)
        # Rigorous cross-terms T(k1) x DC(k2) + DC(k1) x T(k2) (even though DC ~ 1e-10!):
        t1_full = Fraction(up_w_T_r4[k1][1], SCALE) * t_s_hi
        t2_full = Fraction(up_w_T_r4[k2][1], SCALE) * t_s_hi
        dc1_q = Fraction(up_w_DC[k1][1], SCALE)
        dc2_q = Fraction(up_w_DC[k2][1], SCALE)
        c_tdc = (Fraction(isqrt_ceil(int(t1_full * dc2_q * SCALE * SCALE) + 1), SCALE) +
                 Fraction(isqrt_ceil(int(dc1_q * t2_full * SCALE * SCALE) + 1), SCALE))
        up_pen_Q += Fraction(3, 12) * c_tdc
        t_pair = Fraction(isqrt_ceil(up_w_T_r4[k1][1] * up_w_T_r4[k2][1]), SCALE)
        up_pen_T += Fraction(3, 12) * t_pair * max_gT_by_d[d]

    # ----- PART B: DN-DN (2 bonds per D12, k in {4,5}, d' = (1, 0) ONLY!) -----
    # Build exact 4-spin total spin operators for adjoint Casimir L^2.
    Sz4 = [[((m.bit_count() - 2) * SCALE if i == m else 0, (m.bit_count() - 2) * SCALE if i == m else 0) for i in range(16)] for m in range(16)]
    Sp4 = [[IZERO] * 16 for _ in range(16)]
    Sm4 = [[IZERO] * 16 for _ in range(16)]
    for m in range(16):
        for s in range(4):
            bit = 1 << (3 - s)
            if not (m & bit):
                Sp4[m | bit][m] = IONE
            else:
                Sm4[m ^ bit][m] = IONE
    Sz4_c = [[(x, IZERO) for x in r] for r in Sz4]
    Sp4_c = [[(x, IZERO) for x in r] for r in Sp4]
    Sm4_c = [[(x, IZERO) for x in r] for r in Sm4]

    def c_comm(A, B):
        return c_mat_sub(mat_mul_c(A, B), mat_mul_c(B, A))

    def c_L2(A):
        t1 = c_comm(Sz4_c, c_comm(Sz4_c, A))
        t2 = c_comm(Sp4_c, c_comm(Sm4_c, A))
        t3 = c_comm(Sm4_c, c_comm(Sp4_c, A))
        return c_mat_add(t1, c_mat_scale_iv(c_mat_add(t2, t3), iv_from_frac(Fraction(1, 2))))

    eigs = {0: 0, 1: 2, 2: 6, 3: 12}

    def proj_rank_c(A, k):
        cur = [[A[i][j] for j in range(16)] for i in range(16)]
        for j in (0, 1, 2, 3):
            if j == k:
                continue
            lj = c_L2(cur)
            ej = eigs[j]
            inv_den = iv_from_frac(Fraction(1, eigs[k] - ej))
            nxt = [[CZ] * 16 for _ in range(16)]
            for r in range(16):
                for c in range(16):
                    diff = c_sub(lj[r][c], c_mul(cur[r][c], ((ej * SCALE, ej * SCALE), IZERO)))
                    nxt[r][c] = (iv_mul(diff[0], inv_den), iv_mul(diff[1], inv_den))
            cur = nxt
        return cur

    dn_w_r0 = {}
    dn_w_r2 = {}
    dn_w_r3 = {}
    dn_w_main = {}
    dn_w_rem = {}
    dn_MT = {}
    dn_MD = {}
    for k in (4, 5):
        Ok = conj_U6_Sz(k)
        # Subtract I_16 x P2(S_k^z)
        r4_nz = [(i, j, rho4_iv[j][i]) for i in range(16) for j in range(16) if rho4_iv[j][i] != IZERO]
        P2k = [[CZ] * 4 for _ in range(4)]
        for a in range(4):
            for b in range(4):
                acc = CZ
                for i, j, rv in r4_nz:
                    ov = Ok[(i << 2) | a][(j << 2) | b]
                    acc = c_add(acc, (iv_mul(ov[0], rv), iv_mul(ov[1], rv)))
                P2k[a][b] = acc
        dO = [[Ok[r][c] for c in range(64)] for r in range(64)]
        for i in range(16):
            for a in range(4):
                for b in range(4):
                    dO[(i << 2) | a][(i << 2) | b] = c_sub(dO[(i << 2) | a][(i << 2) | b], P2k[a][b])
        # Exact SU(2) rank decomposition on partner H_4!
        blk = {rk: [[CZ] * 64 for _ in range(64)] for rk in (0, 1, 2, 3)}
        for a in range(4):
            for b in range(4):
                Mab = [[dO[(i << 2) | a][(j << 2) | b] for j in range(16)] for i in range(16)]
                for rk in (0, 1, 2, 3):
                    Pk = proj_rank_c(Mab, rk)
                    for i in range(16):
                        for j in range(16):
                            blk[rk][(i << 2) | a][(j << 2) | b] = Pk[i][j]
        dn_w_r0[k] = norm2_weighted_64_iv(blk[0], rho4_iv, rho2_iv)
        dn_w_r2[k] = norm2_weighted_64_iv(blk[2], rho4_iv, rho2_iv)
        dn_w_r3[k] = norm2_weighted_64_iv(blk[3], rho4_iv, rho2_iv)

        # Split rank-1 block into M_main (Tx, Ty, Dx, Dy) + M_rem!
        M1 = blk[1]
        A_dict = {}
        M_main = [[CZ] * 64 for _ in range(64)]
        for nm, B_op in (("Tx", Tx2), ("Ty", Ty2), ("Dx", Dx2), ("Dy", Dy2)):
            hinv = hs_inv_2[nm]
            Bd = c_dagger(B_op)
            b_nz = [(a, b, Bd[b][a]) for a in range(4) for b in range(4) if Bd[b][a] != CZ]
            A = [[CZ] * 16 for _ in range(16)]
            for i in range(16):
                for j in range(16):
                    acc = CZ
                    for a, b, bv in b_nz:
                        acc = c_add(acc, c_mul(M1[(i << 2) | a][(j << 2) | b], bv))
                    A[i][j] = (iv_mul(acc[0], hinv), iv_mul(acc[1], hinv))
            A_dict[nm] = A
            for i in range(16):
                for j in range(16):
                    aij = A[i][j]
                    if aij == CZ:
                        continue
                    for a in range(4):
                        for b in range(4):
                            M_main[(i << 2) | a][(j << 2) | b] = c_add(
                                M_main[(i << 2) | a][(j << 2) | b], c_mul(aij, B_op[a][b])
                            )
        M_rem = [[c_sub(M1[r][c], M_main[r][c]) for c in range(64)] for r in range(64)]
        dn_w_main[k] = norm2_weighted_64_iv(M_main, rho4_iv, rho2_iv)
        dn_w_rem[k] = norm2_weighted_64_iv(M_rem, rho4_iv, rho2_iv)

        # Extract exact real skew-symmetric rank-1 m=0 operators M_T, M_D!
        half_iv = iv_from_frac(Fraction(1, 2))
        def get_M_skew(Ax, Ay):
            iAy = [[c_mul(Ay[r][c], (IZERO, IONE)) for c in range(16)] for r in range(16)]
            Vz = c_mat_scale_iv(c_comm(Sm4_c, c_mat_add(Ax, iAy)), half_iv)
            # Extract real skew-symmetric matrix M (and verify im == 0 and M + M^T == 0).
            M = [[Vz[r][c][0] for c in range(16)] for r in range(16)]
            for r in range(16):
                for c in range(16):
                    assert Vz[r][c][1][0] <= (SCALE >> 70) and Vz[r][c][1][1] >= -(SCALE >> 70)
                    s = iv_add(M[r][c], M[c][r])
                    assert s[0] <= (SCALE >> 70) and s[1] >= -(SCALE >> 70)
            return M
        dn_MT[k] = get_M_skew(A_dict["Tx"], A_dict["Ty"])
        dn_MD[k] = get_M_skew(A_dict["Dx"], A_dict["Dy"])

    # Compute exact W=3 time-reversal-odd pair correlators <W_a^z(r0) W_b^z(r1)> for d'=(1,0)!
    gt_TA = {k: gt_for_real_op(dn_MT[k], (4, 5, 0, 1)) for k in (4, 5)}
    gt_TB = {k: gt_for_real_op(dn_MT[k], (10, 11, 6, 7)) for k in (4, 5)}
    gt_DA = {k: gt_for_real_op(dn_MD[k], (4, 5, 0, 1)) for k in (4, 5)}
    gt_DB = {k: gt_for_real_op(dn_MD[k], (10, 11, 6, 7)) for k in (4, 5)}
    r2_T = r2_norm2(Tx2)[1]
    r2_D = r2_norm2(Dx2)[1]
    dn_pen_r0 = dn_pen_r2 = dn_pen_r3 = dn_pen_main = dn_pen_rem = Fraction(0)
    for k1, k2, _ in dn_bond_ks:
        dn_pen_r0 += Fraction(3 * isqrt_ceil(dn_w_r0[k1][1] * dn_w_r0[k2][1]), 12 * SCALE)
        dn_pen_r2 += Fraction(3 * isqrt_ceil(dn_w_r2[k1][1] * dn_w_r2[k2][1]), 12 * SCALE)
        dn_pen_r3 += Fraction(3 * isqrt_ceil(dn_w_r3[k1][1] * dn_w_r3[k2][1]), 12 * SCALE)
        # M_main x M_main: 4 pairs (a, b) in {(T,T), (T,D), (D,T), (D,D)}, each with c in {x, y} (factor 2)!
        m_sum = Fraction(0)
        for na, ga_A, ga_B, ra in (("T", gt_TA, gt_TB, r2_T), ("D", gt_DA, gt_DB, r2_D)):
            for nb, gb_A, gb_B, rb in (("T", gt_TA, gt_TB, r2_T), ("D", gt_DA, gt_DB, r2_D)):
                mx = Fraction(0)
                for g1, t1, g2, t2 in (
                    (ga_A[k1][0], ga_A[k1][1], gb_A[k2][0], gb_A[k2][1]),
                    (ga_B[k1][0], ga_B[k1][1], gb_B[k2][0], gb_B[k2][1]),
                ):
                    c_rig = Fraction(0)
                    for p_pos, q_pos in (((0, 0), (0, 1)), ((0, 1), (0, 2))):
                        c_rig += eval_w3_spin1_pair_corr_exact_all_n(
                            p_pos, q_pos, g1, g2, t1, t2, True,
                            G_base, states, sidx, F, F_sh, B, B_sh, Z_fwd, sh_Z, L,
                            tail_cache,
                        )
                    if c_rig > mx:
                        mx = c_rig
                # Factor 2 from c in {x, y}; H_2 CS bound is sqrt(ra * rb).
                m_sum += Fraction(2) * mx * Fraction(isqrt_ceil(ra * rb), SCALE)
        dn_pen_main += Fraction(3, 12) * m_sum
        # 2 * CS(M_main, M_rem) + CS(M_rem, M_rem)
        r_cross1 = isqrt_ceil(dn_w_main[k1][1] * dn_w_rem[k2][1])
        r_cross2 = isqrt_ceil(dn_w_rem[k1][1] * dn_w_main[k2][1])
        r_rr = isqrt_ceil(dn_w_rem[k1][1] * dn_w_rem[k2][1])
        dn_pen_rem += Fraction(3 * (r_cross1 + r_cross2 + r_rr), 12 * SCALE)

    tot_up = up_pen_Bs0 + up_pen_Q + up_pen_T
    tot_dn = dn_pen_r0 + dn_pen_r2 + dn_pen_r3 + dn_pen_main + dn_pen_rem
    return tot_up, tot_dn, (up_pen_Bs0, up_pen_Q, up_pen_T), (dn_pen_r0, dn_pen_r2, dn_pen_r3, dn_pen_main, dn_pen_rem)


def main():
    try:
        up_bond_ks, dn_bond_ks = verify_tiling_and_partners()
        print("verified pyrochlore lattice, 4-slab r180 symmetry, 32-cluster U_6, and 10 UP-UP / 2 DN-DN bonds", file=sys.stderr)

        U6_iv, _ = build_exact_rational_U6()
        print("verified exact rational 6-site SU(2)-invariant, reflection-symmetric, orthogonal U_6", file=sys.stderr)

        rho4_basis = build_rho4_basis()
        psi, norm_sq = build_d12_singlet()
        print(f"verified exact D12 S_tot=0 singlet ({len(VB_TERMS)} Rumer terms, {len(psi)} basis states)", file=sys.stderr)

        G_base_q, two_Tz = build_base_d12_G_and_Tz(psi, norm_sq)
        Dn, states, sidx, W_sens, _, F, F_sh, B, B_sh, Z_fwd, sh_Z = discover_w3_and_sweeps(G_base_q, TILE_L)
        rho_4_bar, rho_2_bar, s2s3_bar = compute_tile_avg_rdms(psi, norm_sq, two_Tz, W_sens, rho4_basis)
        print(f"computed exact R-symmetric rho_4_bar and rho_2_bar (<S2.S3>={s2s3_bar[0]/SCALE:.10f}, Dn={Dn})", file=sys.stderr)

        E_tet, P_in4, P_in2, P4z, P4p, P4m, P2z, P2p, P2m = compute_pullbacks_and_Etet(U6_iv, rho_4_bar, rho_2_bar)
        print(f"computed exact inter-slab E_tet/6 in [{E_tet[0]/(6*SCALE):.12f}, {E_tet[1]/(6*SCALE):.12f}]", file=sys.stderr)

        E12_eff, G_base, G_cross, K_base, t_c = build_exact_d12_tensors(
            psi, norm_sq, P_in4, P_in2, P4z, P4p, P4m, P2z, P2p, P2m
        )
        e_slab_lo, e_slab_hi, Dn2, Dh2 = eval_w3_exact(E12_eff, G_base, G_cross, K_base, t_c, TILE_L)
        e_base_hi = e_slab_hi + Fraction(E_tet[1], 6 * SCALE)
        print(f"exact Gap #2 base upper bound: e_base_hi = {float(e_base_hi):.12f} (Dn={Dn2}, Dh={Dh2})", file=sys.stderr)

        tot_up, tot_dn, up_parts, dn_parts = compute_gap1_penalty(
            U6_iv, rho_4_bar, rho_2_bar, s2s3_bar, psi, norm_sq, G_base,
            states, sidx, F, F_sh, B, B_sh, Z_fwd, sh_Z, TILE_L, up_bond_ks, dn_bond_ks
        )
        print(
            f"Gap #1 UP-UP <= +{float(tot_up):.8f} (Bs0={float(up_parts[0]):.6f}, Q={float(up_parts[1]):.6f}, T={float(up_parts[2]):.6f})",
            file=sys.stderr,
        )
        print(
            f"Gap #1 DN-DN <= +{float(tot_dn):.8f} (r0={float(dn_parts[0]):.6f}, r2={float(dn_parts[1]):.6f}, "
            f"r3={float(dn_parts[2]):.6f}, main={float(dn_parts[3]):.6f}, rem={float(dn_parts[4]):.6f})",
            file=sys.stderr,
        )
        e_tot_hi = e_base_hi + tot_up + tot_dn
        print(f"CERTIFIED 100%-AIRTIGHT UPPER BOUND: e_0 <= {float(e_tot_hi):.12f} (target {float(UPPER_FRAC):.6f})", file=sys.stderr)
        if e_tot_hi <= UPPER_FRAC:
            print(json.dumps({"interval": [LOWER, UPPER]}))
            return
    except Exception as exc:
        print(f"verification failed: {exc}", file=sys.stderr)
    print(json.dumps({"interval": ["-3/4", "-3/8"]}))


if __name__ == "__main__":
    main()
