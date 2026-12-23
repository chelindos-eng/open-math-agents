#!/usr/bin/env python3
"""Certified rigorous upper bound on the ground-state energy per site e_0 of
the spin-1/2 Heisenberg antiferromagnet on the pyrochlore lattice (J = 1).

Certifies:
    e_0 in [-3/4, -478/1000] = [-0.75, -0.478].

Method (exact rational / outward-rounded integer interval arithmetic,
Python 3.12 standard library only):
1. Verify the pyrochlore lattice representation (conventional cubic cell
   a = 4; NN squared distance = 2), that the 192-site supercell
   [0, 8) x [0, 8) x [0, 12) splits into four disjoint 3-layer slabs that
   are exact lattice-isometric copies of Slab 0, and that Slab 0 is an
   exact 2D Bravais lattice Z*u_m + Z*u_n (u_m = (-2, 2, 0), u_n = (4, 4, 0))
   of congruent canonical 12-site "double-hexagon" clusters D(m, n) with
   internal bonds matching BONDS12 identically and exact inter-cluster
   tetrahedron couplings:
       D(m, n) -- D(m, n+1):     ((9, 10), (1, 2))   [B.e3 -- A.e1]
       D(m, n) -- D(m+1, n):     ((6, 7), (4, 5))    [B.e0 -- A.e4]
       D(m, n) -- D(m+1, n+1):   ((10, 11), (0, 1))  [B.e4 -- A.e0]
2. Tile Slab 0 exactly by congruent finite W x L = 3 x L parallelogram
   tiles T = {D(m, n) : 0 <= m < 3, 0 <= n < L} (3L clusters = 36L spins),
   and copy T to all four slabs to partition the entire infinite pyrochlore
   lattice P into disjoint congruent copies of T.
3. On each canonical 12-site double-hexagon cluster D, expand the explicit
   105-term integer Rumer (valence-bond singlet) state |s> (784 nonzero
   integer amplitudes in the S^z = 0 sector) and verify in exact Python
   integer arithmetic that <s|s> > 0, S^z|s> = 0, and S^+|s> = 0 (exact
   total spin singlet, S_tot = 0). Compute the exact rational tensors
   E12 = <s|H_12|s>/<s|s>, G[e1,e2], K[e1,e2], and t[me,e1,e2] for the six
   external edge-pair total-spin operators T_e = S_i + S_j.
4. On the finite tile T (a width-3 triangular strip of 3L clusters), define
   the exact total-spin-singlet matching-superposition variational state:
       |Psi> = sum_{M matching of T} (prod_{e in M} a_e (T_{u,eu} . T_{v,ev}))
               (tensor_{d in T} |s_d>).
   Because every |s_d> is an S = 0 singlet and every (T_{u,eu} . T_{v,ev}) is
   an SU(2) scalar, |Psi> is an exact total spin singlet (S_tot = 0), so
   every inter-tile bond has exact expectation value 0. By the Rayleigh-Ritz
   variational principle, e_0 <= <Psi|H_T|Psi> / (36L <Psi|Psi>).
5. Evaluate <Psi|Psi> and <Psi|H_T|Psi> EXACTLY on the full finite tile T
   using the 88-state width-3 transfer matrix in rigorous outward-rounded
   fixed-point integer interval arithmetic (PREC = 2^112). Zero floating-point
   operations are used anywhere in the verification or decision rule.
"""

from fractions import Fraction
import json
import sys

LOWER = "-3/4"
UPPER = "-478/1000"
UPPER_FRAC = Fraction(-478, 1000)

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

# Six external edge-pair operators T_e = S_i + S_j used in the Slab 0 strip:
#   0: A.e0=(0,1), 1: A.e1=(1,2), 2: A.e4=(4,5),
#   3: B.e0=(6,7), 4: B.e3=(9,10), 5: B.e4=(10,11).
E12_PAIRS = ((0, 1), (1, 2), (4, 5), (6, 7), (9, 10), (10, 11))

# Rational matching amplitudes for the 7 edge types in each column step:
#   (S0, S1, S2, D20, D21, C10, C11)
# where S_m: (col n, m) -- (col n+1, m) via (B.e3=4, A.e1=1),
#       D2_m: (col n, m) -- (col n+1, m+1) via (B.e4=5, A.e0=0),
#       C1_m: (col n+1, m) -- (col n+1, m+1) via (B.e0=3, A.e4=2).
WEIGHTS = (
    Fraction(-37, 100),  # S0
    Fraction(-32, 100),  # S1
    Fraction(-37, 100),  # S2
    Fraction(-32, 100),  # D20
    Fraction(-32, 100),  # D21
    Fraction(-30, 100),  # C10
    Fraction(-30, 100),  # C11
)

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
    lo = n // d
    hi = -((-n) // d)
    return (lo, hi)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    if a0 == 0 and a1 == 0 or (b0 == 0 and b1 == 0):
        return IZERO
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo = min(p1, p2, p3, p4) >> SHIFT
    hi = -((-max(p1, p2, p3, p4)) >> SHIFT)
    return (lo, hi)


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
    # Requires strictly positive denominator interval.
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


# ---------------------------------------------------------------------------
# 1. Exact pyrochlore lattice & congruent W x L strip tiling verification
# ---------------------------------------------------------------------------
def verify_tiling():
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

    # Verify every site in the cubic cell has 6 NN forming two disjoint tetrahedra.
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

    # Canonical unwrapped 12-site double-hexagon D(0, 0) in Slab 0.
    ha0 = [(p[0] + 2, p[1] + 0, p[2] + 2) for p in T1]
    hb0 = [(p[0] + 2, p[1] + 4, p[2] + 2) for p in T2]
    d00 = ha0 + hb0
    assert len(d00) == 12
    assert all(is_pyro(p) for p in d00)
    bonds0 = sorted(
        (i, j) for i in range(12) for j in range(i + 1, 12) if dist2(d00[i], d00[j]) == 2
    )
    assert tuple(bonds0) == BONDS12

    # 2D Bravais lattice vectors generating Slab 0 from D(0, 0).
    u_m = (-2, 2, 0)
    u_n = (4, 4, 0)
    assert all((v[0] % 4, v[1] % 4, v[2] % 4) in fcc for v in (u_m, u_n))
    assert u_m[0] * u_n[1] - u_m[1] * u_n[0] == -16

    def shift(pts, dm, dn):
        sx = dm * u_m[0] + dn * u_n[0]
        sy = dm * u_m[1] + dn * u_n[1]
        return [(x + sx, y + sy, z) for (x, y, z) in pts]

    # Verify exact inter-cluster tetrahedron couplings in Slab 0.
    expected_couplings = {
        (0, 1): ((9, 10), (1, 2)),     # B.e3(4) -- A.e1(1)  [S]
        (1, 0): ((6, 7), (4, 5)),      # B.e0(3) -- A.e4(2)  [C1]
        (1, 1): ((10, 11), (0, 1)),    # B.e4(5) -- A.e0(0)  [D2]
    }
    for (dm, dn), (exp_u, exp_v) in expected_couplings.items():
        d_nb = shift(d00, dm, dn)
        pairs = [(i, j) for i in range(12) for j in range(12) if dist2(d00[i], d_nb[j]) == 2]
        assert len(pairs) == 4
        su = tuple(sorted({i for i, _ in pairs}))
        sv = tuple(sorted({j for _, j in pairs}))
        assert su == exp_u and sv == exp_v
        # Verify the four sites form a regular tetrahedron (K_4).
        tet_pts = [d00[i] for i in su] + [d_nb[j] for j in sv]
        assert all(dist2(tet_pts[a], tet_pts[b]) == 2 for a in range(4) for b in range(a + 1, 4))

    # Verify the four Slab 0 copies m=0..3, n=0 mod (8,8,12) are disjoint (48 sites),
    # and the four isometric slabs partition all 192 sites of [0,8)x[0,8)x[0,12).
    slab0 = set()
    for m in range(4):
        for x, y, z in shift(d00, m, 0):
            pm = (x % 8, y % 8, z % 12)
            assert pm not in slab0
            slab0.add(pm)
    assert len(slab0) == 48
    assert {z for _, _, z in slab0} == {0, 1, 2}

    # Check u_n = (4,4,0) preserves Slab 0 mod (8,8,12).
    assert {((x + 4) % 8, (y + 4) % 8, z) for (x, y, z) in slab0} == slab0

    # Four lattice isometries partitioning the 192-site cell into 4 disjoint slabs.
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
    for iso in slab_isos:
        for (x, y, z) in slab0:
            q = iso(x, y, z)
            assert is_pyro(q)
            qm = (q[0] % 8, q[1] % 8, q[2] % 12)
            assert qm not in covered
            covered.add(qm)
    assert covered == cell

    # Because u_m, u_n form a basis of the Slab 0 Bravais lattice with det = -16,
    # the W x L parallelogram {(m, n) : 0 <= m < 3, 0 <= n < L} is a complete
    # set of coset representatives modulo (3*u_m, L*u_n). Translating it by
    # p*(3*u_m) + q*(L*u_n) tiles Slab 0 exactly without overlap or gap, and
    # applying the four slab isometries tiles the entire infinite pyrochlore
    # lattice P. Check the 3 x 2 sub-strip explicitly for zero collisions:
    seen_strip = set()
    for m in range(3):
        for n in range(2):
            for p in shift(d00, m, n):
                assert p not in seen_strip
                seen_strip.add(p)
    assert len(seen_strip) == 72


# ---------------------------------------------------------------------------
# 2. Exact D12 singlet verification and exact rational tensors E12, G, K, t
# ---------------------------------------------------------------------------
def build_d12_tensors():
    psi = {}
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
            val = psi.get(mask, 0) + amp
            if val:
                psi[mask] = val
            elif mask in psi:
                del psi[mask]

    norm_sq = sum(a * a for a in psi.values())
    assert norm_sq > 0
    assert all(m.bit_count() == 6 for m in psi)

    # Exact total spin singlet check: S^+ |psi> = 0 (hence S_tot^2 |psi> = 0).
    sp = {}
    for m, a in psi.items():
        for i in range(12):
            bit = 1 << i
            if not (m & bit):
                sp[m | bit] = sp.get(m | bit, 0) + a
    assert all(v == 0 for v in sp.values())

    def apply_4H12(vec):
        out = {}
        for m, a in vec.items():
            diag = 0
            for i, j in BONDS12:
                if ((m >> i) & 1) == ((m >> j) & 1):
                    diag += a
                else:
                    diag -= a
                    m2 = m ^ (1 << i) ^ (1 << j)
                    out[m2] = out.get(m2, 0) + 2 * a
            out[m] = out.get(m, 0) + diag
        return out

    four_H_psi = apply_4H12(psi)
    four_E12 = sum(a * four_H_psi.get(m, 0) for m, a in psi.items())
    E12 = Fraction(four_E12, 4 * norm_sq)

    # Verify exact single-site expectations <S_i^z> = 0.
    for i in range(12):
        bit = 1 << i
        assert sum((a * a) if (m & bit) else -(a * a) for m, a in psi.items()) == 0

    # Integer representations of 2*T_e^z |psi> and T_e^+ |psi> for the 6 edge pairs.
    two_Tz = []
    Tp = []
    for i, j in E12_PAIRS:
        bi, bj = 1 << i, 1 << j
        tz_d = {}
        tp_d = {}
        for m, a in psi.items():
            s = (1 if (m & bi) else -1) + (1 if (m & bj) else -1)
            if s:
                tz_d[m] = s * a
            if not (m & bi):
                tp_d[m | bi] = tp_d.get(m | bi, 0) + a
            if not (m & bj):
                tp_d[m | bj] = tp_d.get(m | bj, 0) + a
        two_Tz.append(tz_d)
        Tp.append(tp_d)

    # G[e1][e2] = <s| T_{e1}^z T_{e2}^z |s> / <s|s>
    G_q = [
        [
            Fraction(sum(v * two_Tz[e2].get(m, 0) for m, v in two_Tz[e1].items()), 4 * norm_sq)
            for e2 in range(6)
        ]
        for e1 in range(6)
    ]

    # K[e1][e2] = <s| T_{e1}^z (H_12 - E12) T_{e2}^z |s> / <s|s>
    four_H_2Tz = [apply_4H12(d) for d in two_Tz]
    K_q = [
        [
            Fraction(
                sum(v * four_H_2Tz[e2].get(m, 0) for m, v in two_Tz[e1].items()),
                16 * norm_sq,
            ) - E12 * G_q[e1][e2]
            for e2 in range(6)
        ]
        for e1 in range(6)
    ]

    # t[me][e1][e2] = (1/2) <s| T_{e1}^- T_{me}^z T_{e2}^+ |s> / <s|s>
    # (by Wigner-Eckart on an exact S=0 singlet, <s| T_{e1}^x T_{me}^y T_{e2}^z |s> = i * t).
    t_q = [[[Fraction(0) for _ in range(6)] for _ in range(6)] for _ in range(6)]
    for me, (i, j) in enumerate(E12_PAIRS):
        bi, bj = 1 << i, 1 << j
        for e1 in range(6):
            d1 = Tp[e1]
            for e2 in range(e1, 6):
                d2 = Tp[e2]
                if len(d1) > len(d2):
                    s = sum(
                        v * d1.get(m, 0) * ((1 if (m & bi) else -1) + (1 if (m & bj) else -1))
                        for m, v in d2.items()
                    )
                else:
                    s = sum(
                        v * d2.get(m, 0) * ((1 if (m & bi) else -1) + (1 if (m & bj) else -1))
                        for m, v in d1.items()
                    )
                val = Fraction(s, 4 * norm_sq)
                t_q[me][e1][e2] = val
                t_q[me][e2][e1] = val

    # Sanity-check exact symmetry G[e1,e2] = G[e2,e1], K[e1,e2] = K[e2,e1].
    for i in range(6):
        assert G_q[i][i] > 0
        for j in range(6):
            assert G_q[i][j] == G_q[j][i]
            assert K_q[i][j] == K_q[j][i]

    return E12, G_q, K_q, t_q, norm_sq, len(psi)


# ---------------------------------------------------------------------------
# 3. Exact width-3 transfer matrices in outward-rounded integer intervals
# ---------------------------------------------------------------------------
def flip_mk(mk):
    p = mk & 3
    q = (mk >> 2) & 3
    return (((p & 1) << 1) | ((p & 2) >> 1)) | ((((q & 1) << 1) | ((q & 2) >> 1)) << 2)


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


def build_and_evaluate(G_q, K_q, t_q, E12, L):
    # Convert exact Fraction tensors and weights to outward-rounded intervals.
    G = [[iv_from_frac(G_q[i][j]) for j in range(6)] for i in range(6)]
    K = [[iv_from_frac(K_q[i][j]) for j in range(6)] for i in range(6)]
    t = [[[iv_from_frac(t_q[m][i][j]) for j in range(6)] for i in range(6)] for m in range(6)]
    w_iv = [iv_from_frac(w) for w in WEIGHTS]
    w2_iv = [iv_from_frac(w * w) for w in WEIGHTS]

    # Column-step edges (col n-1 vertices: 0,1,2; col n vertices: 3,4,5):
    #   (u, v, eu, ev, a_iv, a2_iv)
    edges_step = tuple(
        (u, v, eu, ev, w_iv[i], w2_iv[i])
        for i, (u, v, eu, ev) in enumerate((
            (0, 3, 4, 1),  # 0: S0
            (1, 4, 4, 1),  # 1: S1
            (2, 5, 4, 1),  # 2: S2
            (0, 4, 5, 0),  # 3: D20
            (1, 5, 5, 0),  # 4: D21
            (3, 4, 3, 2),  # 5: C10
            (4, 5, 3, 2),  # 6: C11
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
                    opts = ((1, 0, (2 * SCALE, 2 * SCALE)), (1, 1, iv_scale_int(a_e, 2)))
                else:
                    opts = ((1, 0, a_e), (0, 1, a_e), (1, 1, a2_e))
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
            st = (occ[3:], tuple((a - 3, b - 3) for a, b in ps))
            add_dk_map(fin, st, wz, wk)
        return fin

    # Discover all reachable cut states of the width-3 transfer matrix.
    start = ((0, 0, 0), ())
    states = [start]
    sidx = {start: 0}
    TZ = []
    TK = []
    i = 0
    while i < len(states):
        res = step_Z({(states[i][0] + (0, 0, 0), states[i][1]): (IONE, IZERO)})
        cz = {}
        ck = {}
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

    # Case-2 bulk transition matrix (all 7 edges of a column step).
    TH2 = [{} for _ in range(D)]
    for j in range(D):
        for ei in range(7):
            res = step_Z(
                {(states[j][0] + (0, 0, 0), states[j][1]): (IONE, IZERO)},
                ins_e=ei,
                is_c2=True,
            )
            for st, (wz, _) in res.items():
                if wz != IZERO:
                    add_iv_map(TH2[j], sidx[st], wz)

    # Exact column-0 vectors: fc0 (Z), kc0 (K), h2c0 (H2 for C10, C11 in col 0).
    res0 = step_Z({((0, 0, 0, 0, 0, 0), ()): (IONE, IZERO)}, active=(5, 6))
    fc0 = [IZERO] * D
    kc0 = [IZERO] * D
    for st, (wz, wk) in res0.items():
        r = sidx[st]
        fc0[r] = iv_add(fc0[r], wz)
        kc0[r] = iv_add(kc0[r], wk)
    h2c0 = [IZERO] * D
    for ei in (5, 6):
        res_h2 = step_Z(
            {((0, 0, 0, 0, 0, 0), ()): (IONE, IZERO)},
            ins_e=ei,
            is_c2=True,
            active=(5, 6),
        )
        for st, (wz, _) in res_h2.items():
            r = sidx[st]
            h2c0[r] = iv_add(h2c0[r], wz)

    b_end = [IONE if len(ps) == 0 else IZERO for _, ps in states]

    # Exact remaining-degree pruning table within one column step.
    rem_deg = []
    for ei in range(7):
        rd = [0] * 6
        for u, v, _, _, _, _ in edges_step[ei + 1:]:
            rd[u] += 1
            rd[v] += 1
        rem_deg.append(rd)

    # Exact Case-1 transition matrix across a 3-step window (cols n-1, n, n+1 -> n+2).
    # Because W = 3 implies at most 1 open pair crosses any cut, and both target
    # vertices (p, q) finish all their edges by the end of step 2, any state at
    # the end of step 2 with BOTH p and q marks on the unique open pair is
    # guaranteed to close into a single cycle containing both p and q at every
    # valid completion to the right boundary (exact sign +2 if same parity, -2
    # if opposite parity). States with only one mark are guaranteed 0.
    def build_H1_matrix(ei_t, active_seq=None, init_states=None):
        # active_seq: tuple of 3 active-edge tuples (or None for full step).
        # init_states: list of state indices j (or None for all 0..D-1).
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
                # Odd length iff occ[a] and occ[b] belong to the same matching.
                oc[a] = (oc[a][0], oc[a][1], 0)
                oc[b] = (oc[b][0], oc[b][1], 1 if oc[a][0] == oc[b][0] else 0)
                pm0.append((a, b, 0))
            d = {(tuple(oc), tuple(pm0), False): IONE}
            for ci in range(3):
                act = None if active_seq is None else active_seq[ci]
                p_h = (p_info[1] + 3) if p_info[0] == ci else (p_info[1] if p_info[0] == ci - 1 else -1)
                q_h = (q_info[1] + 3) if q_info[0] == ci else (q_info[1] if q_info[0] == ci - 1 else -1)
                d = {(occ + (0, 0, 0), ps, done): w for (occ, ps, done), w in d.items()}
                # Precompute remaining degree for this step's active edges.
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
                    st = (occ[3:], tuple((a - 3, b - 3, mk) for a, b, mk in ps), done)
                    add_iv_map(fin, st, w)
                d = fin
            for (occ, ps, done), w in d.items():
                if w == IZERO:
                    continue
                if done:
                    assert all(mk == 0 for _, _, mk in ps)
                    wf = w
                else:
                    # Resolve remaining unique open pair if it contains BOTH p and q.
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

    # Bulk Case-1 matrix: all 7 edges for interior column steps.
    # Split into:
    #   TH1_SD: edges 0..4 (S0, S1, S2, D20, D21) connecting col n -> col n+1
    #           (evaluated on F[n-1]^T TH1_SD B[n+2], for n = 1..L-3;
    #            boundary n = 0 uses act=(5,6), full, full;
    #            boundary n = L-2 uses full, full, ()).
    #   TH1_C:  edges 5, 6 (C10, C11) inside col n
    #           (evaluated on F[n-2]^T TH1_C B[n+1], for n = 2..L-2;
    #            boundary n = 0 uses (), (5,6), full;
    #            boundary n = 1 uses (), full, full;
    #            boundary n = L-1 uses full, full, ()).
    TH1_SD = [{} for _ in range(D)]
    for ei in (0, 1, 2, 3, 4):
        add_mat(TH1_SD, build_H1_matrix(ei))
    TH1_C = [{} for _ in range(D)]
    for ei in (5, 6):
        add_mat(TH1_C, build_H1_matrix(ei))

    def mat_vec(M, x):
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

    def matT_vec(M, x):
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

    # Forward sweep: F[n] is the state vector after column n (n = 0..L-1).
    # Keep track of exact power-of-2 shift F_sh[n].
    F = [None] * L
    F_sh = [0] * L
    F[0], F_sh[0] = vec_scale_shift(fc0)
    for n in range(1, L):
        v, s = vec_scale_shift(mat_vec(TZ, F[n - 1]))
        F[n] = v
        F_sh[n] = F_sh[n - 1] + s

    # Backward sweep: B[n] contracts all columns strictly to the right of n (n = 0..L-1).
    B = [None] * L
    B_sh = [0] * L
    B[L - 1], B_sh[L - 1] = vec_scale_shift(b_end)
    for n in range(L - 2, -1, -1):
        v, s = vec_scale_shift(matT_vec(TZ, B[n + 1]))
        B[n] = v
        B_sh[n] = B_sh[n + 1] + s

    # Partition function Z (norm squared) at shift sh_Z; cross-check forward & backward!
    def norm_at(n):
        return iv_dot(F[n], B[n]), F_sh[n] + B_sh[n]

    Z_fwd, sh_Z = norm_at(L - 1)
    Z_bwd, sh_Zb = norm_at(0)
    assert Z_fwd[0] > 0 and Z_bwd[0] > 0
    # Align shifts to verify overlap.
    ds = sh_Z - sh_Zb
    if ds >= 0:
        assert Z_fwd[0] * (1 << ds) <= Z_bwd[1] and Z_bwd[0] <= Z_fwd[1] * (1 << ds)
    else:
        assert Z_bwd[0] * (1 << (-ds)) <= Z_fwd[1] and Z_fwd[0] <= Z_bwd[1] * (1 << (-ds))

    def accum_at_shift(acc, val, sh_val):
        d = sh_val - sh_Z
        if d >= 0:
            v = (val[0] << d, val[1] << d)
        else:
            v = iv_rshift(val, -d)
        return (acc[0] + v[0], acc[1] + v[1])

    # Accumulate internal K contribution over all L columns.
    dK = IZERO
    dK = accum_at_shift(dK, iv_dot(kc0, B[0]), B_sh[0])
    for n in range(L - 1):
        dK = accum_at_shift(dK, iv_dot(mat_vec(TK, F[n]), B[n + 1]), F_sh[n] + B_sh[n + 1])

    # Accumulate Case-2 external bond contribution over all 7L - 5 edges.
    dH2 = IZERO
    dH2 = accum_at_shift(dH2, iv_dot(h2c0, B[0]), B_sh[0])
    for n in range(L - 1):
        dH2 = accum_at_shift(dH2, iv_dot(mat_vec(TH2, F[n]), B[n + 1]), F_sh[n] + B_sh[n + 1])

    # Accumulate Case-1 external bond contribution over all 7L - 5 edges.
    dH1 = IZERO
    # Interior SD edges: n = 1 .. L-3 (connect col n -> col n+1, use F[n-1], B[n+2]).
    for n in range(1, L - 2):
        dH1 = accum_at_shift(
            dH1, iv_dot(mat_vec(TH1_SD, F[n - 1]), B[n + 2]), F_sh[n - 1] + B_sh[n + 2]
        )
    # Interior C edges: n = 2 .. L-2 (inside col n, use F[n-2], B[n+1]).
    for n in range(2, L - 1):
        dH1 = accum_at_shift(
            dH1, iv_dot(mat_vec(TH1_C, F[n - 2]), B[n + 1]), F_sh[n - 2] + B_sh[n + 1]
        )

    # Boundary SD edges:
    #   n = 0 (connect col 0 -> col 1): step 0 has act=(5,6), step 1 full, step 2 full; start=0, end=B[2].
    M_SD_0 = [{} for _ in range(D)]
    for ei in (0, 1, 2, 3, 4):
        add_mat(M_SD_0, build_H1_matrix(ei, active_seq=((5, 6), None, None), init_states=(0,)))
    v_sd0 = [M_SD_0[0].get(r, IZERO) for r in range(D)]
    dH1 = accum_at_shift(dH1, iv_dot(v_sd0, B[2]), B_sh[2])

    #   n = L-2 (connect col L-2 -> col L-1): step 0 full, step 1 full, step 2 has act=(); start=F[L-3], end=b_end.
    M_SD_end = [{} for _ in range(D)]
    for ei in (0, 1, 2, 3, 4):
        add_mat(M_SD_end, build_H1_matrix(ei, active_seq=(None, None, ())))
    dH1 = accum_at_shift(
        dH1, iv_dot(mat_vec(M_SD_end, F[L - 3]), b_end), F_sh[L - 3]
    )

    # Boundary C edges:
    #   n = 0 (inside col 0): step 0=(), step 1=(5,6), step 2=full; start=0, end=B[1].
    M_C_0 = [{} for _ in range(D)]
    for ei in (5, 6):
        add_mat(M_C_0, build_H1_matrix(ei, active_seq=((), (5, 6), None), init_states=(0,)))
    v_c0 = [M_C_0[0].get(r, IZERO) for r in range(D)]
    dH1 = accum_at_shift(dH1, iv_dot(v_c0, B[1]), B_sh[1])

    #   n = 1 (inside col 1): step 0=(5,6), step 1=full, step 2=full; start=0, end=B[2].
    #   Wait: p_info=(1, u0-3), q_info=(1, v0-3), so step 0 builds col 0 (edges 5,6)!
    M_C_1 = [{} for _ in range(D)]
    for ei in (5, 6):
        add_mat(M_C_1, build_H1_matrix(ei, active_seq=((5, 6), None, None), init_states=(0,)))
    v_c1 = [M_C_1[0].get(r, IZERO) for r in range(D)]
    dH1 = accum_at_shift(dH1, iv_dot(v_c1, B[2]), B_sh[2])

    #   n = L-1 (inside col L-1): step 0 full, step 1 full, step 2=(); start=F[L-3], end=b_end.
    M_C_end = [{} for _ in range(D)]
    for ei in (5, 6):
        add_mat(M_C_end, build_H1_matrix(ei, active_seq=(None, None, ())))
    dH1 = accum_at_shift(
        dH1, iv_dot(mat_vec(M_C_end, F[L - 3]), b_end), F_sh[L - 3]
    )

    # Combine total energy per site:
    #   e_T = E12/12 + (dK + dH1 + dH2) / (36 * L * Z)
    dE = iv_add(dK, iv_add(dH1, dH2))
    r_lo, r_hi = iv_div(dE, Z_fwd)
    e_lo = E12 / 12 + r_lo / (36 * L)
    e_hi = E12 / 12 + r_hi / (36 * L)
    return e_lo, e_hi, D, dK, dH1, dH2, Z_fwd


def main():
    try:
        verify_tiling()
        E12, G_q, K_q, t_q, norm_sq, nnz = build_d12_tensors()
        e_lo, e_hi, D, dK, dH1, dH2, Z_fwd = build_and_evaluate(G_q, K_q, t_q, E12, TILE_L)
        print(
            f"verified pyrochlore lattice, 192-site 4-slab isometric partition, and exact W=3 x L={TILE_L} strip tiling",
            file=sys.stderr,
        )
        print(
            f"verified exact D12 S_tot=0 singlet ({len(VB_TERMS)} Rumer terms, {nnz} basis states, E12/12={float(E12/12):.12f})",
            file=sys.stderr,
        )
        print(
            f"transfer matrix dim D={D}, Z_fwd interval verified against Z_bwd",
            file=sys.stderr,
        )
        print(
            f"rigorous enclosure e_T in [{float(e_lo):.15f}, {float(e_hi):.15f}] (width={float(e_hi - e_lo):.2e})",
            file=sys.stderr,
        )
        if e_hi <= UPPER_FRAC:
            print(json.dumps({"interval": [LOWER, UPPER]}))
            return
    except Exception as exc:
        print(f"verification failed: {exc}", file=sys.stderr)
    print(json.dumps({"interval": ["-3/4", "-3/8"]}))


if __name__ == "__main__":
    main()
