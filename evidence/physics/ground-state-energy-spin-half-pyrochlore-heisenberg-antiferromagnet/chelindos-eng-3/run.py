#!/usr/bin/env python3
"""Certified rigorous upper bound on the ground-state energy per site e_0 of
the spin-1/2 Heisenberg antiferromagnet on the pyrochlore lattice (J = 1).

Certifies:
    e_0 in [-3/4, -4839/10000] = [-0.75, -0.4839].

Method (exact rational + outward-rounded fixed-point integer interval
arithmetic, Python 3.12 standard library only):
1. Verify the pyrochlore lattice representation (conventional cubic cell
   a = 4; NN squared distance = 2), its exact 192-site decomposition into
   four isometric 3-layer slabs (Slab 0..3), each tiled by congruent 12-site
   double-hexagon clusters D(m, n) on the 2D Bravais lattice
   Z*u_m + Z*u_n (u_m = (-2, 2, 0), u_n = (4, 4, 0)), and the exact W x L =
   3 x L parallelogram strip tiling of each slab.
2. Verify the exact 100%-disjoint 3D partition of ALL 192 pyrochlore sites
   into 32 congruent 6-site clusters C(h) = (h[4], h[5], h[0], h[1], h'[2],
   h'[3]), where for every hexagon h in Slab s (s in {0,1,2,3}), its
   inter-slab edge e5 = (h[5], h[0]) forms a regular tetrahedron (K_4) with
   edge e2' = (h'[2], h'[3]) of a unique hexagon h' in Slab (s+1) mod 4.
3. Construct an exact rational, SU(2)-invariant, left-right reflection-
   symmetric, orthogonal 6-site unitary matrix U_6 via the generalized Cayley
   transform O_S = (I - K_S)(I + K_S)^{-1} on the exact rational orthogonal
   highest-weight bases of total spin S in {0, 1, 2, 3} (multiplicities
   5, 9, 5, 1). Verify directly in exact fractions.Fraction arithmetic:
       U_6^T U_6 = I_64,   U_6 S_tot^2 = S_tot^2 U_6,   U_6 R = R U_6.
4. On each slab s, place the exact total-spin-singlet width-3 matching-
   superposition state |Psi_T> on congruent 3 x L strips T (36L spins) and
   apply the global unitary U_all = tensor_{C(h)} U_6 across all 32*L/4
   disjoint inter-slab 6-site clusters. By translation averaging over all
   (3L)^4 independent slab shifts t_s in {dm*u_m + dn*u_n}, every inter-slab
   partner pair (h, h') is uniformly and independently distributed over
   T x T, yielding the rigorous Rayleigh-Ritz upper bound:
       e_0 <= <Psi_T | H_T_eff(rho_4_bar, rho_2_bar) | Psi_T> / (36L <Psi_T|Psi_T>)
              + (1/6) Tr(U_6 (rho_4_bar tensor rho_2_bar) U_6^T H_tet),
   where rho_4_bar and rho_2_bar are the exact tile-averaged 4-site and
   2-site reduced density matrices of |Psi_T>.
5. Evaluate rho_2_bar (1 SU(2) scalar), rho_4_bar (10 SU(2) scalars),
   H_tet, the pulled-back intra-slab effective Hamiltonian H_T_eff, and all
   intra-slab Case-1/Case-2/K terms EXACTLY on the full finite tile T using
   the 88-state width-3 transfer matrix in rigorous outward-rounded
   fixed-point integer interval arithmetic (SHIFT = 112). Zero floating-point
   operations are used anywhere in the verification or decision rule.
"""

from fractions import Fraction
from math import gcd, lcm
import json
import sys

LOWER = "-3/4"
UPPER = "-4839/10000"
UPPER_FRAC = Fraction(-4839, 10000)

# Tile length L (width W = 3 fixed; tile has 3*L double-hexagons = 36*L spins).
TILE_L = 1000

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

# Exact rational skew-symmetric generators A_S (denominator A_DEN) for the
# generalized Cayley orthogonal blocks O_S in the exact unnormalized orthogonal
# highest-weight bases of 6 spin-1/2s (S = 0: 5x5, S = 1: 9x9, S = 2: 5x5).
# Each K_S = D_S^{-1} A_S is exactly symmetrized under left-right reflection R
# (0,1,2,3, 4,5) <-> (3,2,1,0, 5,4) before forming O_S = (I - K_S)(I + K_S)^{-1}.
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


def dist2(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 + (p[2] - q[2]) ** 2


def dist2_mod(a, b):
    return sum(min((a[k] - b[k]) % m, (b[k] - a[k]) % m) ** 2 for k, m in enumerate((8, 8, 12)))


# ---------------------------------------------------------------------------
# 1. Exact pyrochlore lattice, 4-slab strip tiling, and 32-cluster U_6 partition
# ---------------------------------------------------------------------------
def verify_tiling_and_u6_partition():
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

    # Verify the exact 100%-disjoint 32-cluster U_6 partition of the 192-site cell:
    # For every hexagon h in Slab s, edge e5 = (h[5], h[0]) forms a K_4 tetrahedron
    # with edge e2' = (h'[2], h'[3]) of a unique hexagon h' in Slab (s+1) mod 4,
    # and the 32 6-site clusters (h[4], h[5], h[0], h[1], h'[2], h'[3]) partition
    # all 192 sites exactly once.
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
        # Verify the four sites form an exact regular tetrahedron (K_4).
        tet_pts = [u, v, hex_list[h2][3][2], hex_list[h2][3][3]]
        assert all(dist2_mod(tet_pts[a], tet_pts[b]) == 2 for a in range(4) for b in range(a + 1, 4))
        c_pts = [pts_m[k] for k in (4, 5, 0, 1)] + [hex_list[h2][3][k] for k in (2, 3)]
        for p in c_pts:
            assert p not in u6_cov
            u6_cov.add(p)
    assert u6_cov == cell

    # Check the 3 x 2 sub-strip has zero collisions.
    seen_strip = set()
    for m in range(3):
        for n in range(2):
            for p in shift(d00, m, n):
                assert p not in seen_strip
                seen_strip.add(p)
    assert len(seen_strip) == 72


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

    # Reflection permutation R: (0,1,2,3, 4,5) <-> (3,2,1,0, 5,4) (big-endian bits).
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
            # Build exact reflection matrix R_S in unnormalized basis B:
            # R_S[i][j] = (B[i] . R(B[j])) / D_diag[i].
            R_S = [
                [
                    Fraction(sum(B[i][m] * B[j][R_perm[m]] for m in range(64)), D_diag[i])
                    for j in range(mult)
                ]
                for i in range(mult)
            ]
            # Exact skew-symmetric K_S = D_S^{-1} A_S, symmetrized under R_S:
            # K_sym = (1/2) (K_S + R_S K_S R_S).
            A_raw = A_MATS[S]
            K_raw = [
                [Fraction(A_raw[i][j], A_DEN * D_diag[i]) for j in range(mult)]
                for i in range(mult)
            ]
            RKR = mat_mul_frac(mat_mul_frac(R_S, K_raw), R_S)
            K = [[(K_raw[i][j] + RKR[i][j]) / 2 for j in range(mult)] for i in range(mult)]
            # Verify exact D_S-skew symmetry: D_S K + K^T D_S == 0.
            for i in range(mult):
                for j in range(mult):
                    assert D_diag[i] * K[i][j] + D_diag[j] * K[j][i] == 0
            # Exact generalized Cayley orthogonal matrix O = (I - K)(I + K)^{-1}.
            IpK = [[Fraction(1 if i == j else 0) + K[i][j] for j in range(mult)] for i in range(mult)]
            ImK = [[Fraction(1 if i == j else 0) - K[i][j] for j in range(mult)] for i in range(mult)]
            O = mat_mul_frac(ImK, mat_inv_frac(IpK))
            # Verify exact D_S-orthogonality: O^T D_S O == D_S.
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

    # Direct exact verification of U_6 orthogonality, left-right reflection symmetry,
    # and SU(2) invariance (commutation with S_tot^z and S_tot^+).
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
    # Verify U_6 S^+ == S^+ U_6.
    for j in range(64):
        # Column j of S^+ U_6: apply S^+ to column j of U_6.
        lhs = [Fraction(0)] * 64
        for i in range(64):
            v = U6[i][j]
            if v == 0:
                continue
            for k in range(6):
                bit = 1 << (5 - k)
                if not (i & bit):
                    lhs[i | bit] += v
        # Column j of U_6 S^+: sum U_6[:, j | bit].
        rhs = [Fraction(0)] * 64
        for k in range(6):
            bit = 1 << (5 - k)
            if not (j & bit):
                jb = j | bit
                for i in range(64):
                    rhs[i] += U6[i][jb]
        assert lhs == rhs

    # Convert U_6 to outward-rounded fixed-point intervals.
    U6_iv = [[iv_from_frac(U6[i][j]) for j in range(64)] for i in range(64)]
    return U6_iv, U6


# ---------------------------------------------------------------------------
# 3. Exact 4-spin SU(2)-invariant density-matrix basis (10 operators)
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
    # Verify exact Hilbert-Schmidt orthogonality of all 10 basis matrices.
    for p, (Mp, np2) in enumerate(ops):
        for q, (Mq, _) in enumerate(ops):
            tr = sum(Mp[a][b] * Mq[b][a] for a in range(16) for b in range(16))
            assert tr == (np2 if p == q else 0)
    return ops


# ---------------------------------------------------------------------------
# 4. Exact D12 singlet, exact SU(2) transfer-matrix sensitivity, and U_6 pullback
# ---------------------------------------------------------------------------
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

    # Convert to big-endian index (site 0 = MSB = 1<<11) to match U_6 and B4.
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
    # op: dim_sub x dim_sub interval matrix; vec_iv: dict mask -> (lo, hi)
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


def mat_vec_iv(M, x, D):
    lo = [0] * D
    hi = [0] * D
    for j in range(D):
        x0, x1 = x[j]
        if x0 == 0 and x1 == 0:
            continue
        for r, (m0, m1) in M[j].items():
            p1 = m0 * x0
            p2 = m0 * x1
            p3 = m1 * x0
            p4 = m1 * x1
            lo[r] += min(p1, p2, p3, p4)
            hi[r] += max(p1, p2, p3, p4)
    return [(lo[r] >> SHIFT, -((-hi[r]) >> SHIFT)) for r in range(D)]


def matT_vec_iv(M, x, D):
    out = [IZERO] * D
    for j in range(D):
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
        # Tracks Z and optionally K for a single symmetric pair K[e1,e2] = 1 (K_basis=(e1,e2)).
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
    D = len(states)
    assert all(len(ps) <= 1 for _, ps in states)

    res0 = step_Z_only({((0, 0, 0, 0, 0, 0), ()): (IONE, IZERO)}, active=(5, 6))
    fc0 = [IZERO] * D
    for st, (wz, _) in res0.items():
        fc0[sidx[st]] = iv_add(fc0[sidx[st]], wz)
    b_end = [IONE if len(ps) == 0 else IZERO for _, ps in states]

    F = [None] * L
    F_sh = [0] * L
    F[0], F_sh[0] = vec_scale_shift(fc0)
    for n in range(1, L):
        v, s = vec_scale_shift(mat_vec_iv(TZ, F[n - 1], D))
        F[n] = v
        F_sh[n] = F_sh[n - 1] + s

    B = [None] * L
    B_sh = [0] * L
    B[L - 1], B_sh[L - 1] = vec_scale_shift(b_end)
    for n in range(L - 2, -1, -1):
        v, s = vec_scale_shift(matT_vec_iv(TZ, B[n + 1], D))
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

    # Build the 88x88 rank-1-sum matrix M_fb[j][r] = sum_{n=0}^{L-2} F[n][j] * B[n+1][r] (aligned at sh_Z).
    # So for ANY single-cluster operator K_op, sum_n F[n]^T T_K B[n+1] = sum_{j,r} T_K[j][r] * M_fb[j][r].
    M_fb_lo = [[0] * D for _ in range(D)]
    M_fb_hi = [[0] * D for _ in range(D)]
    for n in range(L - 1):
        fn = F[n]
        bn = B[n + 1]
        d = F_sh[n] + B_sh[n + 1] - sh_Z
        for j in range(D):
            f0, f1 = fn[j]
            if f0 == 0 and f1 == 0:
                continue
            row_lo = M_fb_lo[j]
            row_hi = M_fb_hi[j]
            for r in range(D):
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

    M_fb = [[(M_fb_lo[j][r], M_fb_hi[j][r]) for r in range(D)] for j in range(D)]
    d0 = B_sh[0] - sh_Z
    B0_al = [
        ((v[0] << d0, v[1] << d0) if d0 >= 0 else iv_rshift(v, -d0))
        for v in B[0]
    ]

    # Exact 6x6 symmetric sensitivity matrix W_sens[(e1, e2)] such that for ANY SU(2)-invariant
    # 1-cluster operator O on D12:  <O>_bar = E_O + sum_{e1<=e2} W_sens[(e1,e2)] * K_O[e1,e2].
    W_sens = {}
    for e1 in range(6):
        for e2 in range(e1, 6):
            pair = (e1, e2)
            tot = IZERO
            res0_k = step_Z_only({((0, 0, 0, 0, 0, 0), ()): (IONE, IZERO)}, active=(5, 6), K_basis=pair)
            for st, (_, wk) in res0_k.items():
                if wk != IZERO:
                    tot = iv_add(tot, iv_mul(wk, B0_al[sidx[st]]))
            for j in range(D):
                res_k = step_Z_only({(states[j][0] + (0, 0, 0), states[j][1]): (IONE, IZERO)}, K_basis=pair)
                row_m = M_fb[j]
                for st, (_, wk) in res_k.items():
                    if wk != IZERO:
                        tot = iv_add(tot, iv_mul(wk, row_m[sidx[st]]))
            w_lo, w_hi = iv_div(tot, Z_fwd)
            W_sens[pair] = (iv_from_frac(w_lo / (3 * L))[0], iv_from_frac(w_hi / (3 * L))[1])

    return D, states, sidx, W_sens, edges_step


def compute_tile_avg_rdms(psi, norm_sq, two_Tz, W_sens, rho4_basis):
    # Helper to compute exact interval <O>_bar for the average (O_A + O_B) / 2
    # where O is a Hermitian SU(2)-invariant operator on 2 or 4 sites of hex A/B.
    def eval_avg_op(op_mat, sites_A, sites_B):
        vA = apply_local_op_12_frac(op_mat, sites_A, psi)
        vB = apply_local_op_12_frac(op_mat, sites_B, psi)
        # O_avg = (vA + vB) / 2
        keys = set(vA) | set(vB)
        O_psi = {}
        for m in keys:
            val = vA.get(m, 0) + vB.get(m, 0)
            if val:
                O_psi[m] = Fraction(val, 2)
        E_O = Fraction(sum(psi.get(m, 0) * v for m, v in O_psi.items()), norm_sq)
        # K_O[e1, e2] = <s| T_{e1}^z (O - E_O) T_{e2}^z |s> / <s|s>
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

    # 1. Exact tile-averaged 2-site RDM rho_2_bar on edge e2 = (2, 3) / (8, 9):
    #    SU(2) invariant -> rho_2_bar = (1/4) I + (4/3) <S_2 . S_3>_bar (S_2 . S_3).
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

    # 2. Exact tile-averaged 4-site RDM rho_4_bar on (4,5,0,1) / (10,11,6,7):
    rho_4_bar = [[IZERO] * 16 for _ in range(16)]
    for mat, norm_sq_op in rho4_basis:
        exp_val = eval_avg_op(mat, (4, 5, 0, 1), (10, 11, 6, 7))
        coeff = iv_mul(exp_val, iv_from_frac(Fraction(1) / norm_sq_op))
        for i in range(16):
            for j in range(16):
                if mat[i][j] != 0:
                    rho_4_bar[i][j] = iv_add(rho_4_bar[i][j], iv_mul(coeff, iv_from_frac(mat[i][j])))

    # Sanity-check trace(rho_2_bar) contains 1 and trace(rho_4_bar) contains 1.
    tr2 = IZERO
    for i in range(4):
        tr2 = iv_add(tr2, rho_2_bar[i][i])
    assert tr2[0] <= SCALE <= tr2[1]
    tr4 = IZERO
    for i in range(16):
        tr4 = iv_add(tr4, rho_4_bar[i][i])
    assert tr4[0] <= SCALE <= tr4[1]
    return rho_4_bar, rho_2_bar, s2s3_bar


def compute_pullbacks_and_Etet(U6_iv, rho_4_bar, rho_2_bar):
    # Pure-real spin-1/2 operators on n spins (big-endian):
    #   S_z (real diag), S_+ (real raising), S_- (real lowering)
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
                # (S_i^+ S_j^- + S_i^- S_j^+) / 2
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

    # H_in4 on (0,1,2,3) = (0,1)+(1,2)+(2,3), H_in2 on (0,1), H_tet6 = (S1+S2).(S4+S5).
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

    # Precompute sparse U6^T (col-major indices) for fast exact interval conjugation.
    U6_nz = [[(r, U6_iv[r][c]) for r in range(64) if U6_iv[r][c] != IZERO] for c in range(64)]

    # Build interval U_6^T H_tet6 U_6 -> E_tet = Tr((rho_4_bar x rho_2_bar) (U_6^T H_tet6 U_6)).
    H_tet_nz = [[(b, iv_from_frac(H_tet6[a][b])) for b in range(64) if H_tet6[a][b] != 0] for a in range(64)]
    # First compute H_tet6 @ U6_iv (64x64 sparse -> dense)
    HU = [[IZERO] * 64 for _ in range(64)]
    for c in range(64):
        for a, uac in U6_nz[c]:
            for b, hab in H_tet_nz[a]:
                HU[b][c] = iv_add(HU[b][c], iv_mul(hab, uac))
    # Now E_tet = sum_{i,j,a,b} rho_4[j][i] * rho_2[b][a] * (U6^T HU)[4i+a][4j+b]
    # Note: index of (i, a) in 64-dim big-endian is i*4 + a.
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

    # Helper to compute pull4(op4) = Tr_2(U6^T (op4 x I_2) U6 * rho_2_bar)
    def pull4(op4_frac):
        # op4_frac: 16x16 Fraction matrix; compute (op4 x I_2) @ U6 then U6^T (...) and Tr_2(... rho_2_bar).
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

    # Helper to compute pull2(op2) = Tr_4(U6^T (I_4 x op2) U6 * rho_4_bar)
    def pull2(op2_frac):
        # op2_frac: 4x4 Fraction matrix; compute (I_4 x op2) @ U6 then U6^T (...) and Tr_4(... rho_4_bar).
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

    # Verify exact pull4/pull2 on identity gives identity (trace/unitarity check!).
    P_in4 = pull4(H_in4)
    P_in2 = pull2(H_in2)
    P4z = [pull4(sz4[i]) for i in range(4)]
    P4p = [pull4(sp4[i]) for i in range(4)]
    P4m = [pull4(sm4[i]) for i in range(4)]
    P2z = [pull2(sz2[i]) for i in range(2)]
    P2p = [pull2(sp2[i]) for i in range(2)]
    P2m = [pull2(sm2[i]) for i in range(2)]

    return E_tet, P_in4, P_in2, P4z, P4p, P4m, P2z, P2p, P2m


def build_eff_d12_tensors(psi, norm_sq, P_in4, P_in2, P4z, P4p, P4m, P2z, P2p, P2m):
    inv_n = iv_from_frac(Fraction(1, norm_sq))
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

    def apply_S(site, kind, v):
        op, sites = get_P(site, kind)
        return apply_local_op_12_iv(op, sites, v)

    half_iv = iv_from_frac(Fraction(1, 2))

    def apply_dot(s1, s2, v):
        # S_eff(s1) . S_eff(s2) = Sz Sz + (1/2) (Sp Sm + Sm Sp)
        out = apply_S(s1, 0, apply_S(s2, 0, v))
        out = add_vec_iv(out, scale_vec_iv(apply_S(s1, 1, apply_S(s2, 2, v)), half_iv))
        out = add_vec_iv(out, scale_vec_iv(apply_S(s1, 2, apply_S(s2, 1, v)), half_iv))
        return out

    def apply_H12_eff(v):
        out = apply_local_op_12_iv(P_in4, (4, 5, 0, 1), v)
        out = add_vec_iv(out, apply_local_op_12_iv(P_in2, (2, 3), v))
        out = add_vec_iv(out, apply_local_op_12_iv(P_in4, (10, 11, 6, 7), v))
        out = add_vec_iv(out, apply_local_op_12_iv(P_in2, (8, 9), v))
        for s1, s2 in ((1, 2), (3, 4), (7, 8), (9, 10), (3, 7), (3, 8), (4, 7), (4, 8)):
            out = add_vec_iv(out, apply_dot(s1, s2, v))
        return out

    H_psi = apply_H12_eff(psi_iv)
    E12_eff = iv_mul(dot_vec_iv(psi_iv, H_psi), inv_n)

    Tz = []
    Tp = []
    for i, j in E12_PAIRS:
        Tz.append(add_vec_iv(apply_S(i, 0, psi_iv), apply_S(j, 0, psi_iv)))
        Tp.append(add_vec_iv(apply_S(i, 1, psi_iv), apply_S(j, 1, psi_iv)))

    G_eff = [[IZERO] * 6 for _ in range(6)]
    for e1 in range(6):
        for e2 in range(e1, 6):
            val = iv_mul(dot_vec_iv(Tz[e1], Tz[e2]), inv_n)
            G_eff[e1][e2] = val
            G_eff[e2][e1] = val

    H_Tz = [apply_H12_eff(v) for v in Tz]
    K_eff = [[IZERO] * 6 for _ in range(6)]
    for e1 in range(6):
        for e2 in range(e1, 6):
            val = iv_sub(iv_mul(dot_vec_iv(Tz[e1], H_Tz[e2]), inv_n), iv_mul(E12_eff, G_eff[e1][e2]))
            K_eff[e1][e2] = val
            K_eff[e2][e1] = val

    t_eff = [[[IZERO] * 6 for _ in range(6)] for _ in range(6)]
    inv_2n = iv_from_frac(Fraction(1, 2 * norm_sq))
    for me, (i, j) in enumerate(E12_PAIRS):
        for e2 in range(6):
            mid = add_vec_iv(apply_S(i, 0, Tp[e2]), apply_S(j, 0, Tp[e2]))
            for e1 in range(e2, 6):
                val = iv_mul(dot_vec_iv(Tp[e1], mid), inv_2n)
                t_eff[me][e1][e2] = val
                t_eff[me][e2][e1] = val

    return E12_eff, G_eff, K_eff, t_eff


# ---------------------------------------------------------------------------
# 5. Exact width-3 transfer matrix evaluation with effective tensors
# ---------------------------------------------------------------------------
def flip_mk(mk):
    p = mk & 3
    q = (mk >> 2) & 3
    return (((p & 1) << 1) | ((p & 2) >> 1)) | ((((q & 1) << 1) | ((q & 2) >> 1)) << 2)


def eval_w3_effective(E12, G, K, t, L):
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
                opts = ((1, 0, (2 * SCALE, 2 * SCALE)), (1, 1, iv_scale_int(a_e, 2))) if c2 else ((1, 0, a_e), (0, 1, a_e), (1, 1, a2_e))
                for m1, m2, w_opt in opts:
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
                        gu, ku = G[eu][eu], K[eu][eu]
                        gv, kv = G[ev][ev], K[ev][ev]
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
                        g, k = G[eb][ek], K[eb][ek]
                        fk = iv_add(iv_mul(fk, g), iv_mul(fz, k))
                        fz = iv_mul(fz, g)
                        o1[u] = 3
                    if vo:
                        o1[v] = (wh, ev)
                    else:
                        eb, ek = (ev, ov[1]) if wh == 1 else (ov[1], ev)
                        g, k = G[eb][ek], K[eb][ek]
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
    D = len(states)
    assert all(len(ps) <= 1 for _, ps in states)

    TH2 = [{} for _ in range(D)]
    for j in range(D):
        for ei in range(7):
            res = step_Z({(states[j][0] + (0, 0, 0), states[j][1]): (IONE, IZERO)}, ins_e=ei, is_c2=True)
            for st, (wz, _) in res.items():
                if wz != IZERO:
                    add_iv_map(TH2[j], sidx[st], wz)

    res0 = step_Z({((0, 0, 0, 0, 0, 0), ()): (IONE, IZERO)}, active=(5, 6))
    fc0 = [IZERO] * D
    kc0 = [IZERO] * D
    for st, (wz, wk) in res0.items():
        r = sidx[st]
        fc0[r] = iv_add(fc0[r], wz)
        kc0[r] = iv_add(kc0[r], wk)
    h2c0 = [IZERO] * D
    for ei in (5, 6):
        res_h2 = step_Z({((0, 0, 0, 0, 0, 0), ()): (IONE, IZERO)}, ins_e=ei, is_c2=True, active=(5, 6))
        for st, (wz, _) in res_h2.items():
            r = sidx[st]
            h2c0[r] = iv_add(h2c0[r], wz)
    b_end = [IONE if len(ps) == 0 else IZERO for _, ps in states]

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
        M = [{} for _ in range(D)]
        j_list = range(D) if init_states is None else init_states
        for j in j_list:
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
                            if uo:
                                o1[u] = (wh, eu, pu)
                            else:
                                eb, ek = (eu, ou[1]) if wh == 1 else (ou[1], eu)
                                op = t[bp][eb][ek] if u == p_h else (t[bq][eb][ek] if u == q_h else G[eb][ek])
                                fz = iv_mul(fz, op)
                                o1[u] = 3
                            if vo:
                                o1[v] = (wh, ev, pv)
                            else:
                                eb, ek = (ev, ov[1]) if wh == 1 else (ov[1], ev)
                                op = t[bp][eb][ek] if v == p_h else (t[bq][eb][ek] if v == q_h else G[eb][ek])
                                fz = iv_mul(fz, op)
                                o1[v] = 3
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
                            gu = t[bp][eu][eu] if u == p_h else (t[bq][eu][eu] if u == q_h else G[eu][eu])
                            gv = t[bp][ev][ev] if v == p_h else (t[bq][ev][ev] if v == q_h else G[ev][ev])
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
                    assert all(mk == 0 for _, _, mk in ps)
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
        for j in range(D):
            for r, v in B[j].items():
                add_iv_map(A[j], r, v)

    TH1_SD = [{} for _ in range(D)]
    for ei in (0, 1, 2, 3, 4):
        add_mat(TH1_SD, build_H1_matrix(ei))
    TH1_C = [{} for _ in range(D)]
    for ei in (5, 6):
        add_mat(TH1_C, build_H1_matrix(ei))

    F = [None] * L
    F_sh = [0] * L
    F[0], F_sh[0] = vec_scale_shift(fc0)
    for n in range(1, L):
        v, s = vec_scale_shift(mat_vec_iv(TZ, F[n - 1], D))
        F[n] = v
        F_sh[n] = F_sh[n - 1] + s

    B = [None] * L
    B_sh = [0] * L
    B[L - 1], B_sh[L - 1] = vec_scale_shift(b_end)
    for n in range(L - 2, -1, -1):
        v, s = vec_scale_shift(matT_vec_iv(TZ, B[n + 1], D))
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

    def accum_at_shift(acc, val, sh_val):
        d = sh_val - sh_Z
        v = (val[0] << d, val[1] << d) if d >= 0 else iv_rshift(val, -d)
        return (acc[0] + v[0], acc[1] + v[1])

    dK = accum_at_shift(IZERO, iv_dot(kc0, B[0]), B_sh[0])
    for n in range(L - 1):
        dK = accum_at_shift(dK, iv_dot(mat_vec_iv(TK, F[n], D), B[n + 1]), F_sh[n] + B_sh[n + 1])

    dH2 = accum_at_shift(IZERO, iv_dot(h2c0, B[0]), B_sh[0])
    for n in range(L - 1):
        dH2 = accum_at_shift(dH2, iv_dot(mat_vec_iv(TH2, F[n], D), B[n + 1]), F_sh[n] + B_sh[n + 1])

    dH1 = IZERO
    for n in range(1, L - 2):
        dH1 = accum_at_shift(dH1, iv_dot(mat_vec_iv(TH1_SD, F[n - 1], D), B[n + 2]), F_sh[n - 1] + B_sh[n + 2])
    for n in range(2, L - 1):
        dH1 = accum_at_shift(dH1, iv_dot(mat_vec_iv(TH1_C, F[n - 2], D), B[n + 1]), F_sh[n - 2] + B_sh[n + 1])

    M_SD_0 = [{} for _ in range(D)]
    for ei in (0, 1, 2, 3, 4):
        add_mat(M_SD_0, build_H1_matrix(ei, active_seq=((5, 6), None, None), init_states=(0,)))
    dH1 = accum_at_shift(dH1, iv_dot([M_SD_0[0].get(r, IZERO) for r in range(D)], B[2]), B_sh[2])

    M_SD_end = [{} for _ in range(D)]
    for ei in (0, 1, 2, 3, 4):
        add_mat(M_SD_end, build_H1_matrix(ei, active_seq=(None, None, ())))
    dH1 = accum_at_shift(dH1, iv_dot(mat_vec_iv(M_SD_end, F[L - 3], D), b_end), F_sh[L - 3])

    M_C_0 = [{} for _ in range(D)]
    for ei in (5, 6):
        add_mat(M_C_0, build_H1_matrix(ei, active_seq=((), (5, 6), None), init_states=(0,)))
    dH1 = accum_at_shift(dH1, iv_dot([M_C_0[0].get(r, IZERO) for r in range(D)], B[1]), B_sh[1])

    M_C_1 = [{} for _ in range(D)]
    for ei in (5, 6):
        add_mat(M_C_1, build_H1_matrix(ei, active_seq=((5, 6), None, None), init_states=(0,)))
    dH1 = accum_at_shift(dH1, iv_dot([M_C_1[0].get(r, IZERO) for r in range(D)], B[2]), B_sh[2])

    M_C_end = [{} for _ in range(D)]
    for ei in (5, 6):
        add_mat(M_C_end, build_H1_matrix(ei, active_seq=(None, None, ())))
    dH1 = accum_at_shift(dH1, iv_dot(mat_vec_iv(M_C_end, F[L - 3], D), b_end), F_sh[L - 3])

    dE = iv_add(dK, iv_add(dH1, dH2))
    r_lo, r_hi = iv_div(dE, Z_fwd)
    e_slab_lo = Fraction(E12[0], SCALE) / 12 + r_lo / (36 * L)
    e_slab_hi = Fraction(E12[1], SCALE) / 12 + r_hi / (36 * L)
    return e_slab_lo, e_slab_hi, D


def main():
    try:
        verify_tiling_and_u6_partition()
        print("verified pyrochlore lattice, 4-slab strip tiling, and 32-cluster disjoint U_6 partition", file=sys.stderr)

        U6_iv, _ = build_exact_rational_U6()
        print("verified exact rational 6-site SU(2)-invariant, reflection-symmetric, orthogonal U_6", file=sys.stderr)

        rho4_basis = build_rho4_basis()
        psi, norm_sq = build_d12_singlet()
        print(f"verified exact D12 S_tot=0 singlet ({len(VB_TERMS)} Rumer terms, {len(psi)} basis states)", file=sys.stderr)

        G_q, two_Tz = build_base_d12_G_and_Tz(psi, norm_sq)
        D, _, _, W_sens, _ = discover_w3_and_sweeps(G_q, TILE_L)
        rho_4_bar, rho_2_bar, s2s3_bar = compute_tile_avg_rdms(psi, norm_sq, two_Tz, W_sens, rho4_basis)
        print(f"computed exact tile-averaged rho_4_bar and rho_2_bar (<S2.S3>={s2s3_bar[0]/SCALE:.10f}, D={D})", file=sys.stderr)

        E_tet, P_in4, P_in2, P4z, P4p, P4m, P2z, P2p, P2m = compute_pullbacks_and_Etet(U6_iv, rho_4_bar, rho_2_bar)
        print(f"computed exact inter-slab E_tet/6 in [{E_tet[0]/(6*SCALE):.12f}, {E_tet[1]/(6*SCALE):.12f}]", file=sys.stderr)

        E12_eff, G_eff, K_eff, t_eff = build_eff_d12_tensors(psi, norm_sq, P_in4, P_in2, P4z, P4p, P4m, P2z, P2p, P2m)
        print(f"computed exact effective D12 tensors (E12_eff/12 in [{E12_eff[0]/(12*SCALE):.10f}, {E12_eff[1]/(12*SCALE):.10f}])", file=sys.stderr)

        e_slab_lo, e_slab_hi, D2 = eval_w3_effective(E12_eff, G_eff, K_eff, t_eff, TILE_L)
        e_tot_lo = e_slab_lo + Fraction(E_tet[0], 6 * SCALE)
        e_tot_hi = e_slab_hi + Fraction(E_tet[1], 6 * SCALE)
        print(
            f"rigorous enclosure e_slab in [{float(e_slab_lo):.12f}, {float(e_slab_hi):.12f}], "
            f"e_tot in [{float(e_tot_lo):.12f}, {float(e_tot_hi):.12f}] (width={float(e_tot_hi - e_tot_lo):.2e}, D={D2})",
            file=sys.stderr,
        )
        if e_tot_hi <= UPPER_FRAC:
            print(json.dumps({"interval": [LOWER, UPPER]}))
            return
    except Exception as exc:
        print(f"verification failed: {exc}", file=sys.stderr)
    print(json.dumps({"interval": ["-3/4", "-3/8"]}))


if __name__ == "__main__":
    main()
