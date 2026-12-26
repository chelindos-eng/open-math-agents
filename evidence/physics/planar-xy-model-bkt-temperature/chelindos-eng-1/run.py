"""Rigorous enclosure for planar-xy-model-bkt-temperature.

For the free-box square-lattice XY model with unit coupling.
Adapted from 0thomas (#352652, commit 82d05362ed0810b266ba9c629c10a4f708004b21)
under Apache-2.0.

Part I raises the lower bound on T_c from 72/125 = 0.576 to
11521/20000 = 0.57605 by assigning separate strictly increasing degree-9
Bernstein clocks (CK0, CK2, CK3) to the empty, CE, and CN transitions on the
target cell (0, -1, 0), together with exact Bernstein derivative dominance
checks ensuring the same 145 planar adverse masks apply, exact check of
residual-mass nonnegativity at every control point, and updated rational
parameters. Part I builds on the triangular reflection framework of PRabahy
(#335607) and qadmium (#334926), and the diagonal comparison and joint
series argument of pavel-voronin (#352762), under Apache-2.0.

Part II is adapted from 0thomas (#352652, commit 82d05362ed0810b266ba9c629c10a4f708004b21),
building on detochenko (#314618, 566080d4), treybeathard-jpg (#302858,
d633dd25), and nikcron-1 (#270384) under Apache-2.0, certifying
T_c <= 125/137.

See README.md for the proof, exact changes, and all sources.
"""

import gc
import json
import math
import os
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb

# Make each contraction single-threaded before loading NumPy.
for _var in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "BLIS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[_var] = "1"

import numpy as np  # noqa: E402

# Part I. Exact pivotal comparisons.
BETA = F(20000, 11521)  # 1 / 0.57605
CUTOFF = 37
GRID = 10**28


def need(test, message):
    if not test:
        raise ArithmeticError(str(message))


class Box:
    """Closed interval [lo/GRID, hi/GRID] with directed rounding."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        need(lo <= hi, "empty interval")
        self.lo, self.hi = lo, hi

    def __add__(a, b):
        return Box(a.lo + b.lo, a.hi + b.hi)

    def __sub__(a, b):
        return Box(a.lo - b.hi, a.hi - b.lo)

    def __mul__(a, b):
        if a.lo >= 0 and b.lo >= 0:
            return Box(a.lo * b.lo // GRID, -(-a.hi * b.hi // GRID))
        t = a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi
        return Box(min(t) // GRID, -(-max(t) // GRID))

    def __truediv__(a, b):
        need(b.lo > 0, "nonpositive denominator")
        return Box(
            a.lo * GRID // (b.hi if a.lo >= 0 else b.lo),
            -(-a.hi * GRID // (b.lo if a.hi >= 0 else b.hi)),
        )


def rat(n, d=1):
    f = F(n, d) * GRID
    return Box(f.numerator // f.denominator, -(-f.numerator // f.denominator))


def lower(*xs):
    return Box(min(x.lo for x in xs), min(x.hi for x in xs))


def upper(*xs):
    return Box(max(x.lo for x in xs), max(x.hi for x in xs))


def not_less(a, b, label):
    need(a.lo >= b.hi, label)


ZERO, ONE, TWO = rat(0), rat(1), rat(2)


def bessel(arg):
    # rho_n = arg / (2(n+1) + arg*rho_(n+1)).  Start with 0 <= rho_100 <= 1.
    x = rat(arg)
    ratios = [None] * 100 + [Box(0, GRID)]
    for i in reversed(range(100)):
        ratios[i] = x / (rat(2 * i + 2) + x * ratios[i + 1])
    weight = [ONE]
    for v in ratios[: 2 * CUTOFF + 3]:
        weight.append(weight[-1] * v)
    return ratios, weight


R, U = bessel(BETA)

r = R[0]
T = (
    ONE / r - r,
    rat(718603, 1000000),
    rat(606745, 1000000),
) + (rat(557987, 1000000),) * 70
V = [ONE]
for v in T:
    V.append(V[-1] * v)
s = T[0]
f, g = r * r, ONE - r * r


def dec(n):
    return rat(n, 100000)


Q1, Q2 = ONE - r / s, ONE - r / T[1]
LOSS = Q1 - U[2]
A0_RAW = R[1] * (T[1] - r)
B0_RAW = r * (T[1] - R[1])
A0_I = int(A0_RAW.lo * 100000 // GRID)
B0_I = int(B0_RAW.lo * 100000 // GRID)
A0, B0 = dec(A0_I), dec(B0_I)
A1, B1 = dec(534), dec(2872)
FEE = dec(600)
LEAVE = dec(1673)
D2H_END = dec(15514)
D21_END = dec(93)
P12, P21 = dec(42014), dec(57986)
DEC1220 = dec(1274)
HALF = rat(1, 2)
CORNER = dec(14900)
START = (dec(12000), dec(14000), dec(19000))
UP = (dec(43500), dec(53000), dec(60000))
DOWN = (dec(56500), dec(46500), dec(40000))
FAR = rat(10)
NEAR = rat(29, 10)
FIRST, SECOND = dec(15805), dec(3300)
FRAC_M0_I = 91008
SP_21_C_I = 8420
SP_21_1_I = 0
SP_M0_I = 22555
CAP = 16


@lru_cache(None)
def reflected(h):
    """x_i is for the edge opposite i. Site order is corner, end, end."""
    m = tuple(-v if v <= 0 else v - 1 for v in h)
    x = []
    for i, w in enumerate((V, U, U)):
        a, b = m[i - 1], m[(i + 1) % 3]
        x.append(w[a + b + 1] / w[abs(a - b)])
    return tuple(x)


@lru_cache(None)
def all_nonpositive(h):
    # Order is empty, the three pairs indexed by the omitted vertex, all.
    need(max(h) <= 0, "signs")
    x = reflected(h)
    b = tuple(x[i - 1] * x[(i + 1) % 3] for i in range(3))
    d = lower(*b)

    def proper(i):
        # The largest x_i gives a minimum b_i. Equal ends give x_1=x_2.
        if all(j == i or (i * j > 0 and h[1] == h[2]) or x[i].lo >= x[j].hi for j in range(3)):
            return ZERO
        return upper(ZERO, b[i] - d)

    return (d, *(proper(i) for i in range(3)), ONE - sum(b, ZERO) + TWO * d)


def original(h, i):
    x = reflected(h)
    return upper(ZERO, ONE - x[i] / upper(x[i - 1], x[(i + 1) % 3]))


D2H = dec(int(all_nonpositive((0, -2, 0))[0].lo * 100000 // GRID))
D21 = dec(int(all_nonpositive((0, -1, -2))[0].lo * 100000 // GRID))

# Separate degree-9 Bernstein clocks on the target cell (0, -1, 0):
# CK0 for empty, CK2 for CE, CK3 for CN (with residual probability in all).
CK0_I = (11112, 22224, 33335, 44585, 55558, 66669, 77830, 88890)
CK2_I = (10094, 20000, 31609, 42740, 53857, 64799, 76481, 87588)
CK3_I = (11111, 22222, 33333, 44444, 55556, 66667, 77778, 88889)


def make_clock(ints, denom=100000):
    ck = [ZERO] + [rat(j, denom) for j in ints] + [ONE]
    dv = [rat(9) * (q - p) for p, q in zip(ck, ck[1:])]
    need(all(x.lo > 0 for x in dv), "clock monotonicity")
    return ck, dv


CK0, DV0 = make_clock(CK0_I, 100000)
CK2, DV2 = make_clock(CK2_I, 100000)
CK3, DV3 = make_clock(CK3_I, 100000)

CLOCKS = {(-1, -1): (9432, 17062, 25055, 32861, 46656, 46855, 64514, 67865), (-1, 1): (9233, 18500, 30583, 33055, 57181, 57381, 79340, 79890), (-2, -1): (15068, 40310, 55131, 67021, 72902, 74149, 80811, 95579), (-1, 2): (13398, 43565, 83847, 96511, 98850, 99498, 99676, 99800)}


def check_diagonal():
    # Multiply the geometric Fourier series by 1 - 2*t*x + t*t.
    a, b, c, t = T[:4]
    aa = (ONE + t * t) * (ONE - TWO * a * b) + TWO * a * b * c * t
    bb = TWO * a * (ONE + t * t) - TWO * t * (ONE - TWO * a * b) - rat(6) * a * b * c
    cc = rat(4) * a * b * (ONE + t * t) - rat(4) * a * t - rat(4) * a * b * c * t
    dd = rat(8) * a * b * (c - t)
    slope = sum((i * max(abs(v.lo), abs(v.hi)) for i, v in enumerate((aa, bb, cc, dd))))
    N = 65536
    for z in range(-N, N + 1):
        x = rat(z, N)
        need((aa + x * (bb + x * (cc + x * dd))).lo * (2 * N) > slope, ("diagonal", z))
    for delta in (t, c - t, b - c, a - b, ONE - a, b - a * a * a, a * c - b * b, b * t - c * c):
        need(delta.lo > 0, "diagonal curvature")
    need(BETA**2 / 4 < F(4, 5), "Bessel convexity")
    for j in range(3):
        not_less(R[j + 1], R[j] * (R[j] * R[j] if j == 0 else R[j] / R[j - 1]), "Bessel ratio")


def same_sign(h, b):
    # Return the four masses preceding all-together.
    m = -min(h)
    if m == 0:
        return [f, ZERO, g - f, g - f]
    a, c = sorted(h[1:])
    if h[0] == 0 and c == 0:
        k = h.index(-m)
        v = [ZERO] * 4
        if m == 1:
            v[0] = Q1 if b else U[2]
            v[k + 1] = A1 if b else A0
            v[4 - k] = B1 if b else B0
        elif m == 2:
            v[0] = D2H_END if b else D2H
        elif m <= CAP and not b:
            v[0] = rat(FRAC_M0_I, 100000) * R[m] * T[m]
        return v
    if h[0] == 0 and c == -1:
        if m == 1:
            v = LEAVE if b else all_nonpositive(h)[0]
        elif m == 2:
            if b:
                return [D21_END, ZERO, ZERO, ZERO]
            old = all_nonpositive(h)
            return [D21] + list(old[1:4])
        elif m <= CAP:
            v = (rat(7, 20) if b else rat(3, 4)) * all_nonpositive(h)[0]
        else:
            v = ZERO
        return [v, ZERO, ZERO, ZERO]
    if m >= 3:
        return [ZERO] * 4
    old = all_nonpositive(h)
    v = list(old[:4])
    if h[0] == 0:
        need((a, c) == (-2, -2), "two negative ends")
        v = [ZERO if b else q * HALF for q in v]
    elif h[0] == -1 and min(h) == -2 and max(h) == 0:
        i = 4 - h.index(-2)
        v[i] = v[i] * rat(24, 1000)
    return v


def band(m, n):
    # Comparison with the two breakpoints for m>n>=1, m>=3.
    a = R[n]
    for cut, value in ((NEAR, FIRST), (FAR, SECOND)):
        z = cut * R[m - 1]
        if a.hi <= z.lo:
            return value
        need(a.lo > z.hi, "unresolved band")
    return ZERO


def pair(h, i, b):
    # Single positive site i with height n.
    n, m = h[i], -min(h)
    if m == 0:
        if i == 0:
            return (CORNER if b else rat(11, 100)) if n == 1 else ZERO
        return Q1 if n == 1 else Q2 if n == 2 else ZERO
    if 0 in h:
        if i == 0:
            return (UP if b else START)[min(m, 3) - 1] if n == 1 else ZERO
        if h[0] == 0:
            if m == n == 1:
                return HALF if b else original(h, i)
            if (m, n) == (1, 2):
                return P12 if b else DEC1220
            if (m, n) == (2, 1):
                return P21 if b else original(h, i)
            if max(m, n) <= 2:
                return original(h, i)
            if m > n:
                return ONE if b else ONE - band(m, n)
            return HALF if m == n else ZERO
        if max(m, n) <= 2:
            return original(h, i)
        return DOWN[2] if m == 1 else ONE
    if max(m, n) <= 2:
        if h[0] != 1:
            return original(h, i)
        if m == 1:
            return rat(92, 100) if b else rat(25, 100)
        return rat(76, 100) if b else original(h, i)
    if h[0] >= 2:
        if max(h[1:]) == -1:
            return ZERO
        if n == 2:
            return ONE
        return original(h, i)
    if h[0] == 1:
        return rat(69, 100) if max(h[1:]) == -1 else ONE
    if h[0] == -1:
        if m > n:
            return ONE
        if m == n:
            return rat(913, 1000)
        return rat(76, 100) if m == 1 else rat(86, 100)
    return ONE


def extra_checks():
    for m in range(3, CAP + 1):
        not_less(all_nonpositive((0, -m, 0))[0], rat(FRAC_M0_I, 100000) * R[m] * T[m], "zero law")
    not_less(all_nonpositive((0, -1, -2))[0], D21, "empty")
    not_less(D21, D21_END, "D21 order")
    not_less(D2H, D2H_END, "D2H order")
    not_less(D2H_END, Q2, "zero end")
    for h in ((1, 0, 0), (1, -1, -1), (1, -1, -2), (1, -2, -2)):
        if -min(h) < 2:
            not_less(pair(h, 0, 0), original(h, 0), "corner law")
        not_less(pair(h, 0, 1), pair(h, 0, 0), "corner slope")
    c = (R[1] / r) * (R[3] / R[2])
    not_less(c, NEAR * FIRST, "near band")
    not_less(c, FAR * SECOND, "far band")
    need(R[1].lo > (FAR * R[29]).hi, "last representative")
    not_less(R[1], T[2] * T[3] * T[3], "diagonal comparison")
    need(R[2].lo > (FAR * R[35]).hi, "band endpoint")
    need(R[1].hi < (NEAR * R[2]).lo, "first representative")
    need((NEAR * R[6]).hi < R[1].lo and R[1].hi < (FAR * R[6]).lo, "second representative")
    need(min(A1.lo, B1.lo, D21_END.lo) > 0, "retained pairs")
    need(SP_21_C_I >= 0 and SP_21_1_I >= 0 and SP_21_C_I + SP_21_1_I <= 100000, "split 21")
    need(0 <= SP_M0_I <= 100000, "split m0")
    # Exact Bernstein derivative dominance on (0, -1, 0) for all alpha in [0, 1]:
    # ensures the zero-end derivative is negative only when F_0=0 and F_2=F_3=1.
    for j in range(9):
        not_less((A0 - A1) * DV2[j], LOSS * DV0[j], ("ck2 dom", j))
        not_less((B0 - B1 - FEE) * DV3[j], LOSS * DV0[j], ("ck3 dom", j))


@lru_cache(None)
def law(h, b):
    if max(h) <= 0:
        v = same_sign(h, b)
        return (*v, ONE - sum(v, ZERO))
    v = [ONE, ZERO, ZERO, ZERO, ZERO]
    if sum(t > 0 for t in h) == 1:
        i = h.index(max(h))
        v[i + 1] = pair(h, i, b)
        v[0] = ONE - v[i + 1]
    return tuple(v)


def final_pair(h, i):
    n, m = h[i], -min(h)
    if m == 0:
        return pair(h, i, 1)
    if 0 not in h:
        return ONE
    if h[0] == 0:
        if m == n:
            return HALF
        if (m, n) == (1, 2):
            return P12
        if (m, n) == (2, 1):
            return P21
        return ONE if m > n else ZERO
    if h[0] > 0:
        return UP[min(m, 3) - 1] if n == 1 else ZERO
    return DOWN[min(n, 3) - 1] if m == 1 else ONE


def final_law(h):
    if max(h) > 0:
        if sum(t > 0 for t in h) > 1:
            return (ONE, ZERO, ZERO, ZERO, ZERO)
        v = [ZERO] * 5
        i = h.index(max(h))
        v[i + 1] = final_pair(h, i)
        v[0] = ONE - v[i + 1]
        return tuple(v)
    if min(h) == 0:
        return law(h, 1)
    d = ZERO
    if h.count(0) == 2:
        d = final_pair(tuple(-x for x in h), h.index(min(h)))
    return (d, ZERO, ZERO, ZERO, ONE - d)


def first_checks():
    check_diagonal()
    extra_checks()
    z = law((0, 0, 0), 0)
    for a, b in (
        (s, r),
        (T[1], r),
        (r, T[2]),
        (T[3], R[1]),
        (R[1], R[2]),
        (g, f),
        (f * z[4], (g - f) * (g - f)),
        (z[4] + g - f, Q1),
        (z[4], CORNER),
        (f, Q1),
        (f, CORNER),
        (Q1, Q2),
        (Q2, ZERO),
        (ONE - Q1, HALF),
        (ONE - Q1, DOWN[0]),
        (ONE - CORNER, UP[0]),
        (ONE - D2H, P21),
        (ONE - D2H, DOWN[1]),
        (LOSS, ZERO),
        (U[2], ZERO),
        (A0_RAW, A0),
        (B0_RAW, B0),
        (B0 - B1, FEE),
        (all_nonpositive((0, 0, -2))[0], D2H),
        (D2H, Q2),
        (all_nonpositive((-1, 0, 0))[0], CORNER),
        (all_nonpositive((0, -1, -1))[0], LEAVE),
        (HALF, original((0, -1, 1), 2)),
        (T[1], R[1]),
        (r, T[3]),
        (U[3], rat(24, 100) * V[4] / s),
        (R[1], V[4] / s),
        (R[2], V[5]),
        (R[3] * s * TWO, V[6]),
        (rat(2, 5), T[3] * T[3]),
        (U[4] / U[1], rat(14, 100) * V[5]),
        (U[5] / U[2], rat(87, 1000) * V[6] / s),
        (R[4], rat(87, 1000) * R[1]),
        (T[3] * T[3] * T[3], U[3]),
        (T[3] * T[3] * T[3], rat(31, 100) * R[1]),
        (R[1], T[2] * (ONE - DOWN[2])),
        (T[3], r * (ONE - START[2])),
    ):
        not_less(a, b, "parameter comparison")
    for h in (
        (0, -1, 1),
        (0, -1, 2),
        (0, -2, 1),
        (0, -2, 2),
        (-1, 0, 1),
        (-1, 0, 2),
        (1, 0, -1),
        (1, 0, -2),
        (2, 0, -1),
        (2, 0, -2),
    ):
        i = h.index(max(h))
        if h[0] > 0 or h == (0, -1, 2):
            not_less(pair(h, i, 0), original(h, i), ("mixed initial", h))
        if h[0] <= 0 and h != (0, -1, 2):
            not_less(final_pair(h, i), original(h, i), ("mixed final", h))
    for j in range(3):
        not_less(ONE, UP[j] + DOWN[j], "overlap")
        not_less(UP[j], START[j], "side increase")
    for a, b in ((Q1, UP[0]), (Q1, DOWN[0])):
        not_less(ONE - a, b, "edge order")
    for p, q in (
        (UP[1], UP[0]),
        (UP[2], UP[1]),
        (UP[0], CORNER),
        (DOWN[0], DOWN[1]),
        (DOWN[1], DOWN[2]),
        (DOWN[0], Q1),
        (P12, Q2),
        (HALF, Q1),
    ):
        not_less(p, q, "mixed order")
    for h in product(range(-17, 6), repeat=3):
        for v in (law(h, 0), law(h, 1), final_law(h)):
            need(min(q.lo for q in v) >= 0, ("negative mass", h))
            mass = sum(v, ZERO)
            need(mass.lo <= GRID <= mass.hi, "normalisation")


# Store Bernstein coefficients times their binomial factors as
# integers in base 2^384. Products then give the coefficients
# of the product polynomial, with the same binomial convention.
BITS = 384
BASE = 1 << BITS
DEG = 26


def packed(terms):
    need(all(0 <= t < 10**7 * GRID for t in terms), "coefficient range")
    return sum(t << (BITS * i) for i, t in enumerate(terms))


@lru_cache(8192)
def unpacked(total):
    out = []
    half = BASE >> 1
    mask = BASE - 1
    for i in range(DEG + 1):
        digit = ((total + half) & mask) - half
        total = (total - digit) >> BITS
        out.append(digit)
    need(total == 0, "polynomial range")
    return tuple(out)


def transfers(h, i):
    sides = tuple(sorted(h[1:]))
    if h[0] == 0 and sides == (-1, 0):
        k = h.index(-1)
        if i == 0:
            return ()
        if i == k:
            return ((4 - k, 4, FEE),)
        return ((0, 4, ZERO - LOSS), (k + 1, 4, A0 - A1), (4 - k, 4, B0 - B1 - FEE))
    a, b = law(h, 0), law(h, 1)
    if h[0] == 0:
        m = -sides[0]
        if sides == (-1, -1):
            return ((0, 4, (a[0] - LEAVE) * HALF),) if i else ()
        if sides == (-2, -1):
            sp = SP_21_C_I if i == 0 else SP_21_1_I if h[i] == -1 else (100000 - SP_21_C_I - SP_21_1_I)
            s_r = rat(sp, 100000)
            return tuple((j, 4, (a[j] - b[j]) * s_r) for j in range(4) if a[j].hi > 0)
        if sides[1] == 0 and 2 <= m <= CAP:
            if h[i] < 0:
                return ()
            s_r = rat(70000 if m == 2 else SP_M0_I, 100000)
            return ((0, 4, (a[0] - b[0]) * (s_r if i else ONE - s_r)),)
        if sides[1] == -1 and 3 <= m <= CAP:
            if h[i] < -1:
                return ()
            return ((0, 4, (a[0] - b[0]) * rat(12 if i else 88, 100)),)
        if sides == (-2, 1):
            if h[i] < 0:
                return ()
            k = 1 + h.index(1)
            return ((0, k, (b[k] - a[k]) * rat(3 if i else 1, 4)),)
        if sides in ((-1, 1), (-1, 2)):
            return ((0, i + 1, b[i + 1] - a[i + 1]),) if h[i] > 0 else ()
        if i != 0:
            return ()
        if sides == (-2, -2):
            return tuple((j, 4, w) for j, w in enumerate(a[:4]) if w.lo > 0)
        if m >= 3 and 0 < sides[1] < m:
            return ((0, 1 + h.index(sides[1]), a[0]),)
    if i == 0 and h[0] == 1 and sides[1] <= 0 and (sides[1] == 0 or sides[0] >= -2):
        return ((0, 1, b[1] - a[1]),)
    return ()


@lru_cache(None)
def layer(h, i, freeze, factor_lo, factor_hi):
    factor = Box(factor_lo, factor_hi)
    sides = tuple(sorted(h[1:]))
    start = law(h, 0)
    end = law(h, 1)
    if h[0] == 0 and sides == (-1, 0):
        k = h.index(-1)
        if freeze:
            need(i != h.index(0, 1), "frozen zero end")
            masses = []
            for p_idx, (a, b) in enumerate(zip(start, end)):
                if p_idx == 4 - k:
                    poly = [(a - x * FEE) * factor * rat(comb(9, j)) for j, x in enumerate(CK3)]
                elif p_idx == 4:
                    poly = [(a + x * FEE) * factor * rat(comb(9, j)) for j, x in enumerate(CK3)]
                else:
                    poly = [a * factor * rat(comb(9, j)) for j in range(10)]
                masses.append((packed([c.lo for c in poly]), packed([c.hi for c in poly])))
            rates = []
            if i == k:
                terms = [factor * FEE * q * rat(comb(8, jj)) for jj, q in enumerate(DV3)]
                rates.append(((i, 4 - k, 4), False, packed([q.lo for q in terms])))
            return masses, rates
        m0 = [((ONE - x) * start[0] + x * end[0]) for x in CK0]
        mk = [((ONE - x) * start[k + 1] + x * end[k + 1]) for x in CK2]
        mn = [((ONE - x) * start[4 - k] + x * end[4 - k]) for x in CK3]
        m4 = [ONE - m0[j] - mk[j] - mn[j] for j in range(10)]
        need(all(v.lo >= 0 for v in m4), "residual mass nonnegative")
        cols = [None] * 5
        cols[0] = m0
        cols[1] = [ZERO] * 10
        cols[k + 1] = mk
        cols[4 - k] = mn
        cols[4] = m4
        masses = []
        for col in cols:
            poly = [v * factor * rat(comb(9, j)) for j, v in enumerate(col)]
            masses.append((packed([c.lo for c in poly]), packed([c.hi for c in poly])))
        rates = []
        if i == k:
            terms = [factor * FEE * q * rat(comb(8, jj)) for jj, q in enumerate(DV3)]
            rates.append(((i, 4 - k, 4), False, packed([q.lo for q in terms])))
        elif i != 0:
            for (j, k_to, c, dv) in (
                (0, 4, ZERO - LOSS, DV0),
                (k + 1, 4, A0 - A1, DV2),
                (4 - k, 4, B0 - B1 - FEE, DV3),
            ):
                neg = c.hi < 0
                cc = ZERO - c if neg else c
                need(cc.lo >= 0, "slope sign")
                terms = [factor * cc * q * rat(comb(8, jj)) for jj, q in enumerate(dv)]
                rates.append(((i, j, k_to), neg, packed([q.hi if neg else q.lo for q in terms])))
        return masses, rates

    if h[0] == 0 and sides in CLOCKS:
        clock, deriv = make_clock(CLOCKS[sides], 100000)
    else:
        clock = [rat(j, 9) for j in range(10)]
        deriv = [rat(9) * (q - p) for p, q in zip(clock, clock[1:])]
    masses = []
    for a, b in zip(start, end):
        poly = [((ONE - x) * a + x * b) * factor * rat(comb(9, j)) for j, x in enumerate(clock)]
        masses.append((packed([c.lo for c in poly]), packed([c.hi for c in poly])))
    rates = []
    for j, k, c in transfers(h, i):
        if c.hi == c.lo == 0:
            continue
        neg = c.hi < 0
        if neg:
            need(i != 0 and h[i] == 0 and sides == (-1, 0), "adverse transfer")
            c = ZERO - c
        need(c.lo >= 0, "slope sign")
        terms = [factor * c * q * rat(comb(8, jj)) for jj, q in enumerate(deriv)]
        rates.append(((i, j, k), neg, packed([q.hi if neg else q.lo for q in terms])))
    return masses, rates


def row(i, a, b, freeze=False, factors=None):
    out = []
    for n, j in enumerate((0, -1, 1, -2, 2)):
        if factors is not None and n >= 3:
            break
        h = ((j, a, b), (a, j, b), (a, b, j))[i]
        if factors is not None:
            v = factors[n]
        elif not j:
            v = ONE
        else:
            w = V if i else U
            v = U[abs(a - j)] / U[abs(a)] * (w[abs(b - j)] / w[abs(b)])
        out.append(layer(h, i, freeze, v.lo, v.hi))
    return out


def profiles(side):
    def plain(a, b, fr=False):
        return (a, b, fr), ONE, ONE, row(side, a, b, fr)

    for a, b in product(range(-2, 3), repeat=2):
        if side or a <= b:
            yield plain(a, b)
    if side:
        yield plain(0, 0, True)
        for a, b in product(range(-2, 3), (-5, -4, -3, 3, 4, 5)):
            yield plain(a, b)
        for j in range(6, 37):
            yield plain(0, -j)
    else:
        yield plain(-1, 0, True)
        for j in range(3, CAP + 1):
            yield plain(-j, 0)
            yield plain(-j, -1)

    def tail(a, b, l, u, k=None):
        if k is None:
            return ("tail", a, b), ONE, ONE, row(side, a, b, False, (ONE, l, u))
        return ("tail", a, b), l, u, row(side, a, b, False, (ONE, ONE, k))

    c1, c2, c3 = (R[i] / R[i - 1] for i in (1, 2, 3))
    if side:
        k = c3 * s * s
        yield tail(3, 0, ZERO, R[3] / T[3], k)
        yield tail(-3, 0, T[3] / R[2], None, k)
        yield tail(-3, 1, T[3] / R[2], None, k)
    else:
        yield tail(-CAP - 1, 0, r / R[CAP], None, c3 * f)
        yield tail(-CAP - 1, -1, ONE / (r * R[CAP]), None, c3 * c1)
        yield tail(-3, -2, ONE / (R[1] * R[2]), None, c3 * c2)
        yield tail(0, 3, ZERO, r * R[3], c3 * f)
        yield tail(1, 3, ZERO, R[1] * R[3], c3 * c1)
        yield tail(-3, 1, ONE, NEAR, c3 * c1)
        yield tail(-7, 1, NEAR, FAR, c3 * c1)
        yield tail(-30, 1, FAR, None, c3 * c1)
        yield tail(-3, 3, c3, c3)
        yield tail(-1, 3, ZERO, R[3] / r, c3 * c1)
        yield tail(-2, 3, ZERO, ONE, c3 * c2)


def wirings(labels=()):
    # 7 and 8 label the terminal blocks. Other blocks are numbered
    # consecutively by order of first appearance among sites 0..5.
    if len(labels) == 6:
        yield labels
        return
    m = max((x for x in labels if x < 6), default=-1)
    for k in (7, 8, *range(m + 2)):
        yield from wirings(labels + (k,))


def merge(w, block):
    if not block:
        return w
    ids = {w[i] for i in block}
    v = min(ids)
    return tuple(v if x in ids else x for x in w)


def options(cell):
    a, b, c = cell
    return ((), (b, c), (a, c), (a, b), (a, b, c))


def planar(labels, order):
    # Outer hexagon of the six neighbors. No linked pair of disjoint classes.
    ring = [labels[i] for i in order]
    for i in range(6):
        for j in range(i + 1, 6):
            if ring[i] == ring[j]:
                continue
            for k in range(j + 1, 6):
                if ring[k] == ring[i] and ring[j] in ring[k + 1 :]:
                    return False
    return True


def masks():
    C = options((0, 1, 6))
    Y = options((6, 2, 3))
    Z = options((4, 6, 5))
    seen = set()
    for wiring in wirings():
        # Both Y orders since we sort heights at its ends.
        if not (planar(wiring, (0, 1, 2, 3, 5, 4)) or planar(wiring, (0, 1, 3, 2, 5, 4))):
            continue
        table = {}
        for i, j, k in product(range(5), repeat=3):
            labels = merge(merge(merge(wiring + (6, 7, 8), C[i]), Y[j]), Z[k])
            table[i, j, k] = int(labels[7] == labels[8])
        # Include every table allowing a loss in C. If only Z can lose,
        # the same group occurs with the two end cells interchanged.
        if not any(
            table[2, j, k] and table[3, j, k] and not table[0, j, k]
            for j, k in product(range(5), repeat=2)
        ):
            continue
        key = tuple(table.values())
        if key in seen:
            continue
        seen.add(key)
        yield table


def indices(tables, i, start, end):
    pairs = list(product(range(5), repeat=2))

    # Site roles i=0,1,2 correspond to cells Y,Z,C. The table uses C,Y,Z.
    # The other cells are in their order of appearance in the table.
    def place(q, j, k):
        return ((j, q, k), (j, k, q), (q, j, k))[i]

    return [
        tuple(
            n
            for n, (j, k) in enumerate(pairs)
            if table[place(end, j, k)] > table[place(start, j, k)]
        )
        for table in tables
    ]


def on_range(A, B, d, l, u):
    # A*x+B/x >= d, x>0 in [l,u]. The three coefficients share a positive factor.
    if d <= 0 or 4 * A * B >= d * d:
        return True
    if l > 0 and A * l * l >= B * GRID * GRID:
        return A * l * l + B * GRID * GRID >= d * l * GRID
    if u is not None and A * u * u <= B * GRID * GRID:
        return A * u * u + B * GRID * GRID >= d * u * GRID
    return False


def split(p):
    # Substitute (2X+Y,Y) into the homogeneous form of degree DEG.
    return tuple(
        sum(p[j] * comb(DEG - j, i - j) for j in range(i + 1)) << (DEG - i)
        for i in range(DEG + 1)
    )


@lru_cache(32768)
def positive(rows, l=GRID, u=GRID, depth=0):
    if len(rows) == 1:
        if min(rows[0]) >= 0:
            return True
    else:
        for C, A, B in zip(*rows):
            need(A >= 0 and B >= 0, "gain")
            if not on_range(A, B, -C, l, u):
                break
        else:
            return True
    if depth == 7:
        return False
    return positive(tuple(map(split, rows)), l, u, depth + 1) and positive(
        tuple(split(row[::-1])[::-1] for row in rows), l, u, depth + 1
    )


# If all ordinary base digits fit in the positive halves, they
# are already the unique centred digits of this polynomial.
SIGN_MASK = sum((BASE >> 1) << (j * BITS) for j in range(DEG + 1))


def positive_digits(value):
    return value >= 0 and value.bit_length() <= (DEG + 1) * BITS and not (value & SIGN_MASK)


def pivotal():
    yrows, zrows = list(profiles(0)), list(profiles(1))
    target = row(2, 0, -1)
    patterns = list(masks())
    need((len(yrows), len(zrows), len(patterns)) == (55, 90, 145), "table counts")

    @lru_cache(None)
    def project(action):
        by_choice = {}
        for n, ids in enumerate(indices(patterns, *action)):
            if ids:
                by_choice.setdefault(ids, []).append(n)
        return tuple(by_choice.items())

    def combine(c, y, z):
        out = [0] * len(patterns)
        for (_, rates), first, second in ((c, y, z), (y, c, z), (z, c, y)):
            for action, neg, coeff in rates:
                # The coefficient of an adverse transfer is an upper
                # bound on its magnitude. Its two other masses use upper bounds.
                a = [coeff * p[neg] for p in first[0]]
                t = [v * q[neg] for v in a for q in second[0]]
                if neg:
                    t = [-x for x in t]
                for ids, which in project(action):
                    contribution = sum(t[j] for j in ids)
                    if contribution:
                        for n in which:
                            out[n] += contribution
        return out

    for (hy, ly, uy, y), (hz, lz, uz, z) in product(yrows, zrows):
        l = (ly * lz).lo
        u = None if uy is None or uz is None else (uy * uz).hi
        need(l >= 0 and (u is None or (u > 0 and u >= l)), "ratio enclosure")
        if hy[0] != "tail" and hz[0] != "tail":
            # All five terms have exact weight ratios.
            total = [sum(row) for row in zip(*(combine(*group) for group in zip(target, y, z)))]
            for idx, val in enumerate(total):
                need(positive_digits(val) or positive((unpacked(val),)), ("central", hy, hz, idx))
        else:
            # Drop nonnegative contributions from the two outer heights.
            terms = [combine(target[i], y[i], z[i]) for i in range(3)]
            for idx, (mid, minus, plus) in enumerate(zip(*terms)):
                if positive_digits(mid):
                    continue
                need(
                    positive(tuple(map(unpacked, (mid, minus, plus))), l, u),
                    ("tail", hy, hz, idx),
                )
    return len(yrows) * len(zrows) * len(patterns)


def lower_temperature():
    first_checks()
    print("Side profiles and exterior tables verified:", pivotal())
    return 1 / BETA




# Part II. Diagonal strip and spectral certificates.
Q = 8
UNIT = F(1000001, 1000000)


def require(cond, msg="certificate inequality failed"):
    if not cond:
        raise ArithmeticError(msg)


def fac(n):
    return math.factorial(n)


def up(x):
    return F(int(x * 2**60) + 1, 2**60)


def root(x):
    require(x >= 0, "negative radicand")
    return F(math.isqrt(int(x * 2**120)) + 1, 2**60)


def compute_constants(d_edges, tilt):
    def log_bounds(r):
        x = r - 1
        require(0 < x < 1, "log series domain")
        lo = hi = F(0)
        for k in range(1, 22):
            term = (-1) ** (k - 1) * x**k / k
            if k % 2:
                hi = lo + term
            else:
                lo = hi + term
        return lo, hi

    def atan_bounds(x, terms):
        lo = hi = F(0)
        for k in range(terms):
            term = (-1) ** k * x ** (2 * k + 1) / (2 * k + 1)
            if k % 2 == 0:
                hi = lo + term
            else:
                lo = hi + term
        return lo, hi

    _, a1_hi = atan_bounds(F(1, 5), 14)
    a2_lo, _ = atan_bounds(F(1, 239), 6)
    pi_hi = 4 * (4 * a1_hi - a2_lo)
    log_lo, _ = log_bounds(tilt)
    require(log_lo > 0 and pi_hi > 0, "positive log/pi")

    x_e = d_edges * log_lo**2 / pi_hi
    require(0 < x_e < 1, "x_e out of (0,1)")
    e_lo = sum(x_e**k / fac(k) for k in range(15))
    e_bound = F(int(e_lo * 10**15), 10**15)
    require(0 < e_bound < e_lo, "E enclosure")

    return e_bound


# ---- Untrusted single-site power sweeps ----
_a = 2 * np.pi * np.outer(np.arange(8), np.arange(8)) / 8
_k = [0, 4, 1, 2, 3]
_f = np.concatenate(
    (np.cos(_a[_k]), -np.sin(_a[1:4]))
)  # rows: Re f0, Re f4, Re f1..f3, Im f1..f3
_f = np.where(np.abs(_f) < 1e-12, 0, _f)
_g = (_f * np.array([1, 1] + [2] * 6)[:, None]).T / 8
FW = {np.dtype(t): _f.astype(t) for t in (np.float32, np.float64)}
BW = {np.dtype(t): _g.astype(t) for t in (np.float32, np.float64)}


def rf(a):
    if a.strides[1] < a.strides[2] and a.shape[2] > 1:
        return Tr((FW[a.dtype] @ Tr(a).reshape(8, -1)).reshape(Tr(a).shape))
    return (FW[a.dtype] @ a.reshape(8, -1)).reshape(a.shape)  # real transform over Z_8


def irf(a):
    return (BW[a.dtype] @ a.reshape(8, -1)).reshape(a.shape)


def cj(a):
    a = a.copy()
    a[5:] *= -1
    return a


def mul(a, b):  # product of two transforms: 2 + 3*3 real products
    out = np.empty((8, a.shape[1], b.shape[2]), a.dtype)
    np.matmul(a[:2], b[:2], out=out[:2])
    p, q = a[2:5] @ b[2:5], a[5:] @ b[5:]
    r = (a[2:5] + a[5:]) @ (b[2:5] + b[5:])
    out[2:5] = p - q
    out[5:] = r - p - q
    return out


def Tr(a):
    return a.transpose(0, 2, 1)


def rev(v):
    return [Tr(g) for g in v[::-1]]


def cast(v, t):
    return [g.astype(t) for g in v]


def ov(a, b):
    x = np.ones((1, 1))
    for g, h in zip(a, b):
        x = (Tr(g) @ x @ h).sum(0)
    return float(x[0, 0])


def lqr(a):
    s = a.shape
    m = a.reshape(s[0] * s[1], s[2])
    if m.shape[0] > m.shape[1] > 8:
        try:
            b = m.astype(np.float64)
            g = b.T @ b
            d = 1 / np.sqrt(np.diag(g) + 1e-300)
            g = g * d * d[:, None]
            z = np.linalg.inv(np.linalg.cholesky(g)).T
            t = np.abs(z).max()
            z *= d[:, None]
            if t < 30:
                return (m @ z.astype(a.dtype)).reshape(s)
            if t < 3e5:
                return (b @ z).astype(a.dtype).reshape(s)
        except np.linalg.LinAlgError:
            pass
    q, _ = np.linalg.qr(m)
    return q.reshape(s[0], s[1], -1)


def sweep(v, w, y=None, srcs=(), back=False):
    """one single-site update of y ~ T_w v + sum c*s over (s, c) in srcs, left to right (and back); returns rev(y)/|y|, |y|"""
    K = len(v)
    dt = v[K // 2].dtype
    w = w.astype(dt)
    W = w[:, None, None]
    y = rev(v) if y is None else y
    n = len(srcs)
    tg = [rev(s) for s, _ in srcs]
    R = [None] * (K + 1)
    # Store partial states in transformed coordinates.
    WD = (FW[dt] * w) @ BW[dt]

    def middle(x):
        return (WD @ x.reshape(Q, -1)).reshape(x.shape)

    R[K] = rf(W.copy())

    def coeff(j):
        return rf(v[j])

    right_source = [[None] * (K + 1) for _ in srcs]
    for k in range(n):
        right_source[k][K] = np.ones((1, 1), dt)

    def rstep(j):
        return middle(mul(coeff(j), middle(mul(R[j + 1], rf(Tr(y[j]))))))

    def ostep(j):
        for k in range(n):
            right_source[k][j] = ((tg[k][j] @ right_source[k][j + 1]) @ Tr(y[j])).sum(0)

    for j in range(K - 1, 0, -1):
        R[j] = rstep(j)
        ostep(j)
    L = [None] * (K + 1)
    L[0] = rf(W.copy())
    r = [[None] * (K + 1) for _ in srcs]
    for k in range(n):
        r[k][0] = np.array([[srcs[k][1]]], dt)

    def center(j):
        F = middle(mul(L[j], cj(coeff(j))))
        p = irf(mul(F, cj(R[j + 1])))
        b = [r[k][j] @ tg[k][j] for k in range(n)]
        for k in range(n):
            p = p + b[k] @ right_source[k][j + 1]
        return F, p, b

    for j in range(K - 1):
        F, p, b = center(j)
        y[j] = lqr(p)
        yt = Tr(y[j])
        L[j + 1] = middle(mul(cj(rf(yt)), F))
        for k in range(n):
            r[k][j + 1] = (yt @ b[k]).sum(0)
        if not back:
            R[j + 1] = None
            L[j] = None
    F, p, b = center(K - 1)
    j = K - 1
    if back:
        for j in range(K - 1, 0, -1):
            if j < K - 1:
                F, p, b = center(j)
            y[j] = Tr(lqr(Tr(p)))
            R[j] = rstep(j)
            ostep(j)
        F, p, b = center(0)
        j = 0
    sc = float(np.linalg.norm(p.astype(np.float64)))
    y[j] = p / dt.type(sc)
    return rev(y), sc


def nodes(n, th):  # shifts of a Chebyshev cycle on [-th, th], the largest first
    return sorted(
        (th * np.cos(np.pi * (2 * i + 1) / (2 * n)) for i in range(n)), key=lambda x: -abs(x)
    )


# ---- Certified circulant Gram enclosure ----
# certified Loewner enclosure of || T_w v + sum_k c_k u_k ||^2 using the block-circulant reduction
UU = 1.02 * 2.0**-53
_q = np.arange(Q)
_SUM = (_q[:, None] - _q[None, :]) % Q  # [l, s] = l - s


def cnt(m, nb):
    c = -(-m // nb)
    return -(-m // c) + c - 1  # roundings per path of mm with inner dimension m


def mm(a, b, nb):  # a @ b, the inner sum split into parts of length at most nb
    m = a.shape[-1]
    c = -(-m // nb)
    if c == 1:
        return a @ b
    e = [m * i // c for i in range(c + 1)]
    out = a[..., : e[1]] @ b[..., : e[1], :]
    for i in range(1, c):
        out += a[..., e[i] : e[i + 1]] @ b[..., e[i] : e[i + 1], :]
    return out


def conv(a, b, nb):  # c[l] = sum_s a[l-s] @ b[s]
    p, m, e = a.shape[1], a.shape[2], b.shape[2]
    x = mm(a.reshape(Q * p, m), b.transpose(1, 0, 2).reshape(m, Q * e), nb).reshape(Q, p, Q, e)
    out = np.zeros((Q, p, e))
    for s in range(Q):
        out += x[_SUM[:, s], :, s]
    return out


def conv_two(a, b, nb):
    p, m, e = a.shape[1], a.shape[2], b.shape[2]
    A = np.empty((4, m, 4, e))

    def contract(g, h, negative):
        for i in range(4):
            for j in range(4):
                if negative and i > j:
                    A[i, :, j] = -h[j - i + 4]
                else:
                    A[i, :, j] = h[j - i]
        return (
            mm(g.transpose(1, 0, 2).reshape(p, 4 * m), A.reshape(4 * m, 4 * e), nb)
            .reshape(p, 4, e)
            .transpose(1, 0, 2)
        )

    c = contract(a[:4] + a[4:], b[:4] + b[4:], False)
    d = contract(a[:4] - a[4:], b[:4] - b[4:], True)
    return np.concatenate((c + d, c - d)) * 0.5


def conv_split(
    a, b
):  # the same through x^8-1 = (x-1)(x+1)(x^2+1)(x^4+1): 22 block products instead of 64
    p, m, e = a.shape[1], a.shape[2], b.shape[2]
    a4, b4, a3, b3 = a[:4] - a[4:], b[:4] - b[4:], a[:4] + a[4:], b[:4] + b[4:]
    a2, b2, a1, b1 = a3[:2] - a3[2:], b3[:2] - b3[2:], a3[:2] + a3[2:], b3[:2] + b3[2:]
    c0 = ((a1[0] + a1[1]) @ (b1[0] + b1[1])) * 0.125
    c1 = ((a1[0] - a1[1]) @ (b1[0] - b1[1])) * 0.125
    A = np.empty((2, p, 2, m))
    A[0, :, 0] = a2[0]
    A[1, :, 1] = a2[0]
    A[1, :, 0] = a2[1]
    A[0, :, 1] = -a2[1]
    c2 = (A.reshape(2 * p, 2 * m) @ b2.reshape(2 * m, e)).reshape(2, p, e) * 0.25
    A = np.empty((4, p, 4, m))
    for i in range(4):
        for j in range(4):
            A[i, :, j] = a4[i - j] if i >= j else -a4[i - j + 4]
    c4 = (A.reshape(4 * p, 4 * m) @ b4.reshape(4 * m, e)).reshape(4, p, e) * 0.5
    s0, s1 = c0 + c1, c0 - c1
    lo = np.stack((s0 + c2[0], s1 + c2[1], s0 - c2[0], s1 - c2[1]))
    return np.concatenate((lo + c4, lo - c4))


def check_cores(tr, k):
    require(len(tr) == k, "train length")
    prev = 1
    for g in tr:
        require(
            isinstance(g, np.ndarray) and g.ndim == 3 and g.dtype in (np.float32, np.float64),
            "core type",
        )
        require(g.shape[0] == Q and g.shape[1] == prev and 0 < g.shape[2] <= 2400, "core shape")
        require(np.isfinite(g).all() and np.abs(g).max() < 1e15, "core entries")
        prev = g.shape[2]
    require(prev == 1, "last bond")


def check_weights(w):
    require(
        isinstance(w, np.ndarray) and w.shape == (Q,) and w.dtype == np.float64,
        "weight shape/dtype",
    )
    require(np.isfinite(w).all() and (w > 1e-3).all() and (w < 1.0).all(), "weight range")


def gram_circ(v_tr, w, extras=(), side=1, fast=False, nb=112, matrix=False):
    """Enclose the Gram matrix of T_w v_tr and scaled extra trains.

    The stored leading block is block circulant. Mixed blocks need two
    cyclic convolutions per site. The initial weights bound each exact
    weight with relative allowance 2^-51. See README Sections 14.3-5.
    By default bound the squared norm of the sum of all the vectors.
    """
    require(side in (-1, 1), "side")
    check_weights(w)
    n = len(extras)
    K_ = len(v_tr)
    for tr in [v_tr] + [u for u, _ in extras]:
        check_cores(tr, K_)
    require(
        all(math.isfinite(float(c)) and abs(float(c)) < 1e15 for _, c in extras), "coefficients"
    )
    W3 = w[:, None, None]
    cv = conv_split if fast else (lambda a, b: conv(a, b, nb))
    half = (not fast) and nb >= 256
    if half:
        cv = lambda a, b: conv_two(a, b, 128)
    wm = float(w.max())
    ct = (lambda m: 4 * m) if fast else (lambda m: cnt(m, nb))
    if half:
        ct = lambda m: cnt(4 * m, 128)
    kap = np.array(
        [
            [
                [
                    np.sum(w[(e + _q) % Q] * w[(e + _q + d) % Q] * w[_q] * w[(_q - m) % Q])
                    for m in range(Q)
                ]
                for d in range(Q)
            ]
            for e in range(Q)
        ]
    )
    kz = np.zeros((Q, Q, Q))  # [b, m, a] -> kap[e, d, m], b = e+m, a = e+d
    wt3 = np.zeros((Q, Q, Q, Q))  # [s, b, t, a] -> w[b+t], a = s-b-t
    for e in range(Q):
        for d in range(Q):
            for m in range(Q):
                kz[(e + m) % Q, m, (e + d) % Q] = kap[e, d, m]
    for b in range(Q):
        for t in range(Q):
            for a in range(Q):
                wt3[(a + b + t) % Q, b, t, a] = w[(b + t) % Q]
    wbt = w[(_q[:, None] + _q[None, :]) % Q]  # [b, t] = w[b+t]
    if half:
        # Absolute paths over a residue class modulo four.
        wt3 = wt3 + np.roll(wt3, 4, axis=0)
        wt3 = wt3 + np.roll(wt3, 4, axis=1)
        wbt = wbt + np.roll(wbt, 4, axis=0)
    pick = (_q[:, None] + _q[None, :]) % Q
    C = np.array([float(np.sum(w * np.roll(w, -d))) for d in range(Q)])[:, None, None]
    # The exact correlation is even. The two independent floating
    # sums can differ by one ulp, so impose the symmetry before padding.
    for d in (1, 2, 3):
        C[Q - d] = C[d]
    r0 = np.full(1, 32 * UU * float(C.sum()))  # error row sums of the leading block
    Y0 = [np.full((Q, 1, 1), float(c)) for _, c in extras]
    M = [[np.full((1, 1), float(a) * float(b)) for _, b in extras] for _, a in extras]
    ag = None
    an = [None] * n
    di = 1

    def left_maj(k):  # sum_j w_j 1^T |Y0k[j]| majorant
        if ag is None:
            return (Q if fast else 1) * (W3 * np.abs(Y0[k])).sum((0, 1))
        if fast:
            return (
                Q * wm * wm * (ag.sum((0, 1)) @ an[k].sum(0))
            )  # the split products are bounded shift by shift, hence Q
        a1 = ag.sum(1)
        return np.einsum("ti,tie->e", (wbt * w[None, :]).T @ a1, an[k])

    for s in range(K_):
        us = [np.asarray(u[s], np.float64) for u, _ in extras]
        ab = [np.abs(u) for u in us]
        rows = np.zeros((Q, C.shape[1]))
        pads = [np.zeros(u.shape[2]) for u in us]
        nk = []
        # Complete each mixed block and form both its row and column allowances.
        for k in range(n):
            u1 = ab[k].sum(2)
            c = (ct(di) + ct(us[k].shape[1]) + 64) * UU
            if fast:
                R = (
                    wm * np.abs(Y0[k]).sum((0, 1))
                    if ag is None
                    else wm * wm * (ag.sum(0) @ (an[k].sum(0) @ u1.sum(0)))
                )[None] * (u1.sum() if ag is None else 1.0)
            elif ag is None:
                R = np.stack(
                    [
                        sum(w[j] * (np.abs(Y0[k][j]) @ u1[(t - j) % Q]) for j in range(Q))
                        for t in range(Q)
                    ]
                )
            else:
                V = (an[k] @ u1.T) * W3  # [t, i, a]
                B = (
                    ag.reshape(-1, ag.shape[2]) @ V.transpose(1, 0, 2).reshape(ag.shape[2], Q * Q)
                ).reshape(Q, -1, Q, Q)
                R = wt3.reshape(Q, -1) @ B.transpose(0, 2, 3, 1).reshape(Q**3, -1)
            if half and ag is None:
                R = R + np.roll(R, 4, axis=0)
            rows += c * R
            pads[k] += c * (2 if half else 1) * (left_maj(k) @ ab[k].sum(0))
            nk.append(Tr(cv(Tr(us[k]), Tr(Y0[k] * W3))))
        for k in range(n):
            for left in range(k, n):
                am = np.abs(M[k][left])
                c = (us[k].shape[1] + us[left].shape[1] + 24) * UU
                pads[k] += c * np.einsum("zie,zi->e", ab[k], ab[left].sum(2) @ am.T)
                if left > k:
                    pads[left] += c * np.einsum("zie,zi->e", ab[left], ab[k].sum(2) @ am)
                M[k][left] = (Tr(us[k]) @ M[k][left] @ us[left]).sum(0)
            M[k][k] = (M[k][k] + M[k][k].T) * 0.5
        # A common diagonal on every leading residue preserves the cyclic form.
        p0 = (r0 + rows.max(0)) * (1 + 1e-9) + 1e-135
        require(np.isfinite(p0).all() and p0.min() >= 0, "row sums")
        C[0].flat[:: C.shape[1] + 1] += side * p0
        for k in range(n):
            require(np.isfinite(pads[k]).all() and pads[k].min() >= 0, "row sums")
            M[k][k].flat[:: M[k][k].shape[0] + 1] += side * (pads[k] * (1 + 1e-9) + 1e-135)
            require(
                np.isfinite(nk[k]).all()
                and all(np.isfinite(M[k][left]).all() for left in range(k, n)),
                "extras range",
            )
        require(np.isfinite(C).all() and np.abs(C).max() < 1e100, "C range")
        require(
            all(
                np.abs(nk[k]).max() < 1e100
                and all(np.abs(M[k][left]).max() < 1e100 for left in range(k, n))
                for k in range(n)
            ),
            "extras size",
        )
        g = np.asarray(v_tr[K_ - 1 - s], np.float64)
        ro, ri = g.shape[1], g.shape[2]
        ag = np.abs(g)
        # Leading recurrence (24) and its absolute row majorant.
        G = mm(g.reshape(Q * ro, ri), C.transpose(1, 0, 2).reshape(ri, Q * ri), nb).reshape(
            Q, ro, Q, ri
        )
        X = (np.abs(C) @ ag.sum(1).T).transpose(1, 0, 2).reshape(ri, Q * Q)  # [i, (m, a)]
        Z = (
            (ag.reshape(Q * ro, ri) @ X)
            .reshape(Q, ro, Q, Q)
            .transpose(1, 0, 2, 3)
            .reshape(ro, -1)
        )
        r0 = (2 * cnt(ri, nb) + 64) * UU * (Z @ kz.reshape(-1))
        Cn = np.zeros((Q, ro, ro))
        gt = Tr(g)
        for e in range(Q):
            Se = (kap[e, :5] @ G[pick[e], :, _q].reshape(Q, -1)).reshape(5, ro, ri)
            Cn[:5] += mm(Se, gt[pick[e, :5]], nb)
        Cn[0] = (Cn[0] + Cn[0].T) * 0.5
        Cn[4] = (Cn[4] + Cn[4].T) * 0.5
        for d in (1, 2, 3):
            Cn[8 - d] = Cn[d].T
        for k in range(n):
            an[k] = np.abs(nk[k])
            Y0[k] = cv(g, nk[k] * W3)
        C = Cn
        di = ri
    # Keep a Gram bound for arbitrary terminal combinations.
    G = [[F(0) for _ in range(n + 1)] for _ in range(n + 1)]

    def pad(value):
        return F(float(value)) * F(1000001, 1000000) + F(1, 10**130)

    G[0][0] = sum((F(float(v)) for v in C.flat), F(0)) + side * pad(r0[0])
    for k in range(n):
        for other in range(k, n):
            G[k + 1][other + 1] = G[other + 1][k + 1] = F(float(M[k][other][0, 0]))
        G[0][k + 1] = G[k + 1][0] = sum(
            F(float(y)) * F(float(wq)) for y, wq in zip(Y0[k][:, 0, 0], w)
        )
        p = pad((ct(di) + 64) * UU * float(left_maj(k)[0]))
        G[0][0] += side * p
        G[k + 1][k + 1] += side * p
    if matrix:
        return G
    return sum(map(sum, G))


def short(K, w, j):
    """Unrounded C_j precursor by positive contraction across the time layers."""
    require(j in (9, 10) and 1 <= K <= 512 and Q == 8, "short geometry")
    check_weights(w)
    require(min(w) > 1e-3 and max(w) < 1 and np.array_equal(w, w[(-_q) % Q]), "untilted weights")
    h = j // 2
    W = w[(_q[:, None] - _q) % Q]

    def forward(t):
        # Even time indices (high to low) to odd ones.
        t = t.reshape(Q, -1)
        if j % 2:
            t = np.broadcast_to(t[:, :, None], (*t.shape, Q)).copy()
        for i in range(h, 0, -1):
            t = t.reshape(Q, -1)
            if i < h or j % 2:
                t = (t.reshape(Q, -1, Q) * W[:, None, :]).reshape(Q, -1)
            t = t.T @ W
        return t * w

    def backward(t):
        # Transpose with its initial multiplication by w already performed.
        for i in range(1, h + 1):
            t = W @ t.reshape(-1, Q).T
            if i < h or j % 2:
                t = t.reshape(Q, -1, Q) * W[:, None, :]
        if j % 2:
            t = t.sum(axis=2)
        return t

    t = np.ones(Q**h)
    for _ in range(K):
        t = backward(forward(t) * w) * 0.5
        require(t.min() > 1e-160 and t.max() < 1e100, "short exponent bound")
    value = float(forward(t).sum())
    require(0 < value < 1e120, "short contraction")
    return F(value)


def temperature_upper():
    require(np.finfo(np.float64).eps == 2.0**-52, "binary64 eps required")
    require(Q == 8, "Q=8 required")
    K, beta, tilt, c_scale = 202, F("1.096"), F("1.00735"), F(".69641")
    w_low = 96
    ranks = (
        (48, (-2, 15, -3)),
        (80, (-3, 14, -2, 8, -2)),
        (128, (-1, 6, -2)),
        (176, (-2, 4, -1)),
        (288, (-2,)),
    )
    alpha, theta, n_sl = 0.00016, 0.985, 176
    t_start = time.time()

    def log(*a):
        print("[%5.1f s]" % (time.time() - t_start), *a, file=sys.stderr, flush=True)

    d_edges = 2 * K + 1
    e_bound = compute_constants(d_edges, tilt)

    i_og, j_og = np.ogrid[:Q, :Q]
    plus = (i_og + j_og) % Q
    minus = (i_og - j_og) % Q

    def coefficients(z):
        require(z > 0, "tilt positive")
        lo = [F(0)] * Q
        hi = [F(0)] * Q
        for n in range(-30, 31):
            a = abs(n)
            s_val = sum((beta / 2) ** (a + 2 * j) / (fac(j) * fac(a + j)) for j in range(24))
            rem = 2 * (beta / 2) ** (a + 48) / (fac(24) * fac(a + 24))
            t_pow = z**n
            lo[n % Q] += s_val * t_pow
            hi[n % Q] += (s_val + rem) * t_pow
        tail = 8 * (beta * max(z, 1 / z) / 2) ** 31 / fac(31)
        out = np.empty(Q, dtype=np.float64)
        for d in range(Q):
            l_val = c_scale * lo[d]
            u_val = c_scale * (hi[d] + tail)
            val = float((l_val + u_val) / 2)
            require(math.isfinite(val) and 1e-3 < val < 1.0, "weight range")
            v_f = F(val)
            require(
                v_f * (1 - F(1, 2**51)) <= l_val and u_val <= v_f * (1 + F(1, 2**51)),
                "weight rational enclosure",
            )
            out[d] = val
        return out

    def balance(
        v, dt=np.float64
    ):  # diagonal rescaling of the bonds; the represented vector stays a free trial choice
        x = np.ones((1, 1))
        s0 = np.ones(1)
        out = []
        for g in v:
            g = np.asarray(g, np.float64)
            x = (Tr(g) @ (x @ g)).sum(0)
            s1 = np.maximum(np.diag(x), 1e-30) ** 0.25
            out.append((g * s0[None, :, None] / s1[None, None, :]).astype(dt))
            s0 = s1
        out[-1] = (out[-1] * s0[0]).astype(dt)
        return out

    w0 = coefficients(F(1))
    wt = coefficients(tilt)

    def check_train(tr, max_entry=1e15, nonneg=False, max_bond=2048):
        require(len(tr) == K, "train length")
        prev = 1
        for g in tr:
            require(
                isinstance(g, np.ndarray) and g.ndim == 3 and g.dtype == np.float64,
                "core type/ndim",
            )
            require(
                g.shape[0] == Q and g.shape[1] == prev and 0 < g.shape[2] <= max_bond,
                "core bond shape",
            )
            require(np.isfinite(g).all(), "non-finite core")
            if nonneg:
                require(g.min() >= 0.0 and g.max() < max_entry, "nonneg core range")
            else:
                require(np.abs(g).max() < max_entry, "core entry range")
            prev = g.shape[2]
        require(prev == 1, "trailing bond != 1")

    def product(x):
        arr = np.asarray(x, dtype=np.float64)
        require(arr.shape == (Q,) and np.isfinite(arr).all(), "product vector")
        return [arr[:, None, None].copy() for _ in range(K)]

    def reverse(v):
        return [g.transpose(0, 2, 1) for g in v[::-1]]

    def plain(v):
        yield np.ones((1, 1, 1), dtype=np.float64)
        for g in v:
            yield np.asarray(g, np.float64)
        yield np.ones((1, 1, 1), dtype=np.float64)

    def combined_plain(a, b, coeff):  # the train a + coeff*b, one core at a time
        for i, (x, y) in enumerate(zip(a, b, strict=True)):
            if i == 0:
                yield np.concatenate((x, coeff * y), axis=2)
            elif i == K + 1:
                yield np.concatenate((x, y), axis=1)
            else:
                z = np.zeros(
                    (x.shape[0], x.shape[1] + y.shape[1], x.shape[2] + y.shape[2]),
                    dtype=np.float64,
                )
                z[:, : x.shape[1], : x.shape[2]] = x
                z[:, x.shape[1] :, x.shape[2] :] = y
                yield z

    def image(v, w):
        out = []
        for g in v:
            r, c = g.shape[1], g.shape[2]
            t = np.empty((Q, Q, r, Q, c), dtype=np.float64)
            for z in range(Q):
                t[z] = (w[plus[z]] * w)[None, None, :, None] * g[minus[:, plus[z]]].transpose(
                    0, 2, 1, 3
                )
            out.append(t.reshape(Q, Q * r, Q * c))
        out[0] = (w @ out[0].reshape(Q, Q, -1))[:, None, :]
        out[-1] = out[-1].reshape(Q, -1, Q).sum(2)[:, :, None]
        return reverse(out)

    def gram_plain(cores, side=1):
        require(side in (-1, 1), "gram_plain args")
        count = 0
        x = np.ones((1, 1), dtype=np.float64)
        for idx, c in enumerate(cores):
            count += 1
            require(
                isinstance(c, np.ndarray)
                and c.ndim == 3
                and c.dtype == np.float64
                and np.isfinite(c).all(),
                "gram_plain core",
            )
            q_dim, m, n = c.shape
            require(q_dim == (1 if idx in (0, K + 1) else Q), "gram_plain physical dim")
            require(0 < m <= 2400 and 0 < n <= 2400 and x.shape == (m, m), "gram_plain shape")
            require(np.abs(c).max() < 1e15 and np.abs(x).max() < 1e100, "gram_plain range")
            v = np.abs(c)
            r = (v.transpose(0, 2, 1) @ (np.abs(x) @ v.sum(2)[..., None])).sum(0)[:, 0]
            require(np.isfinite(r).all() and (r >= 0.0).all(), "gram_plain row sum")
            x = (c.transpose(0, 2, 1) @ x @ c).sum(0)
            x = (x + x.T) * 0.5
            x.flat[:: n + 1] += side * ((m + 32) * 2.0**-51 * r + 1e-135)
            require(np.isfinite(x).all() and np.abs(x).max() < 1e100, "gram_plain x range")
        require(
            count == K + 2 and x.shape == (1, 1) and np.isfinite(x.item()), "gram_plain terminal"
        )
        val = F(float(x.item()))
        if side == 1:
            require(val >= 0, "gram_plain negative upper")
        return val

    def norm(v):
        check_train(v)
        return root(gram_plain(plain(v), side=1))

    def lower_dot(a, b):
        check_train(a)
        check_train(b)
        p_lo = gram_plain(combined_plain(plain(a), plain(b), 1.0), side=-1)

        m_hi = gram_plain(combined_plain(plain(a), plain(b), -1.0), side=1)
        return (p_lo - m_hi) / 4

    def scale_pos(cores):
        check_train(cores, max_entry=1e10, nonneg=True, max_bond=64)
        _, n_est = compress(cores, max(g.shape[2] for g in cores))
        require(math.isfinite(n_est) and n_est > 0.0, "n_est range")
        s_core = float(n_est ** (1.0 / K)) * (1.0 + 1e-7 / K + 1e-10)
        require(math.isfinite(s_core) and 0.05 < s_core < 10.0, "s_core range")
        scaled = [g / s_core for g in cores]
        check_train(scaled, max_entry=1e10, nonneg=True, max_bond=64)
        for g in scaled:
            nz = g[g > 0.0]
            require(nz.size > 0 and float(nz.min()) > 1e-200, "scale_pos underflow guard")
        return scaled, F(s_core) ** K

    def compress(v, rank):
        left = []
        carry = np.ones((1, 1), dtype=np.float64)
        for g in v:
            a = carry @ g
            x, carry = np.linalg.qr(a.reshape(-1, a.shape[2]))
            left.append(x.reshape(Q, -1, x.shape[1]))
        right = []
        for g in left[:0:-1]:
            a = (g @ carry).transpose(1, 0, 2).reshape(g.shape[1], -1)
            u, s, vt = np.linalg.svd(a, full_matrices=False)
            carry = u[:, :rank] * s[:rank]
            right.append(vt[:rank].reshape(-1, Q, a.shape[1] // Q).transpose(1, 0, 2).copy())
        top = left[0] @ carry
        sc = float(np.linalg.norm(top))
        return [top / sc] + right[::-1], sc

    rng = np.random.default_rng(7)
    f32, f64 = np.float32, np.float64

    def rank_profile(rank, j, K):
        if rank <= 96:
            return rank
        return min(rank, max(32, 16 * round(rank * (math.sin(math.pi * j / K) ** 0.25) / 16)))

    def padded(
        v, rank, dt, eps
    ):  # v with bonds enlarged to at most rank, small noise in the new entries
        d = (
            [1]
            + [
                max(g.shape[2], min(rank_profile(rank, i + 1, K), Q ** min(i + 1, K - 1 - i, 5)))
                for i, g in enumerate(v[:-1])
            ]
            + [1]
        )
        out = []
        for i, g in enumerate(v):
            a = np.zeros((Q, d[i], d[i + 1]), dt)
            if a.shape != g.shape:
                a += (eps * rng.standard_normal(a.shape) / math.sqrt(Q * d[i])).astype(dt)
                a[:, : g.shape[1], : g.shape[2]] = 0
            a[:, : g.shape[1], : g.shape[2]] += g
            out.append(a)
        return out

    def grow(v, w, rank, dt=np.float32, **kw):  # one sweep with a randomly enlarged output space
        y = padded(rev(v), rank, dt, 1e-3)
        return cast(sweep(cast(v, dt), w, y=y, **kw)[0], f32)

    def relax(v, w, cycles, src=None, al=0.0):
        """Chebyshev cycles (n > 0) and plain steps (n < 0) for (sigma - T_w) v = al*src, |v| = 1; untrusted"""
        sig = None
        s0 = () if src is None else ((src, al),)
        for n in cycles:
            for x in nodes(n, theta) if n > 0 and sig else [0.0] * abs(n):
                v, s = sweep(v, w, srcs=s0 + (((v, -x * sig),) if x else ()))
                sig = s + (x * sig if x else 0.0)
        return v, sig

    delta = product(np.eye(Q)[0])
    free = product(np.full(Q, 0.5))

    def half_corr(w):
        return np.array([w @ np.roll(w, -j) for j in range(Q)], dtype=np.float64) * 0.5

    def first(w):  # T_w applied to the product vector 1/2
        u = product(half_corr(w))
        u[0] = u[0] * float(w.sum())
        return u

    # 1. positive short products: first cap on lambda_0
    C9, C10 = short(K, w0, 9), short(K, w0, 10)
    c10_lo = C10 * (1 - F(1, 10**7))
    cap_cur = up((1 + F(1, 10**7)) * C10 / C9)
    log("cap %.5f E %.6f" % (float(cap_cur), float(e_bound)))

    # 2. lower bound on lambda_0
    v = compress(image(first(wt), wt), 8)[0]
    v = grow(v, wt, 36, f64)
    v, lt = relax(v, wt, (-3, 14, -2, 12, -3))
    z, _ = relax(v, w0, (-2, 12, -2))
    z, _ = relax(grow(z, w0, w_low), w0, (-1, 12, -3))
    z, _ = relax(grow(z, w0, 136), w0, (-2,))
    z = balance(cast(z, f64))
    z2 = gram_plain(plain(z))
    y2 = gram_circ(z, w0, side=-1)
    require(z2 > 0 and y2 > 0, "z2/y2 positivity")
    low = F(int(math.sqrt(float(y2 / z2)) * 10**11) - 1, 10**11)
    require(low > 0 and y2 > low**2 * z2, "LOW bound failed")
    l_target = e_bound * low
    log(
        "LOW=%.7f L=%.7f lam_t(36)=%.7f gap(36)=%.3e"
        % (float(low), float(l_target), lt, float(l_target) / lt - 1)
    )

    # 3. certified chains: T v_{i-1} - x_i v_{i-1} = l_i (v_i + r_i), |r_i| <= e_i, |v_i| <= UNIT
    def chain(initial, w, is_free, spec, keep):
        data = [(initial if 0 in keep else None, F(1), F(0), F(0))]
        old = initial
        k_ex = 3 if is_free else 2
        lam = float(low)
        for i, (x, r) in enumerate(spec, 1):
            fast = r < 0
            r = abs(r)
            x = x * lam
            if i <= k_ex:
                require(x == 0, "prefix")
                vv, sc = scale_pos(first(w) if is_free and i == 1 else image(old, w))
                err = F(1, 10**9) if i == k_ex else F(0)  # one combined exact step
            else:
                y = None
                src = ((old, -x),) if x else ()
                b = old[K // 2].shape[2]
                if b != r:
                    y = rev(compress(old, r)[0] if b > r else padded(old, r, f64, 1e-4))
                if i <= 6:
                    tr, s_f = sweep(old, w, y=y, srcs=src, back=i <= 6 or y is not None or x != 0)
                else:
                    old32 = cast(old, f32)
                    tr, s_f = sweep(
                        old32,
                        w,
                        y=None if y is None else cast(y, f32),
                        srcs=((old32, -x),) if x else (),
                        back=y is not None or x != 0,
                    )
                    tr = cast(tr, f64)
                if i <= 3:
                    tr, s_f = sweep(old, w, y=rev(tr), back=True)
                require(math.isfinite(s_f) and s_f > 0, "positive trial scale")
                vv = balance(tr)
                nn = math.sqrt(ov(vv, vv))
                vv[0] = vv[0] / nn
                s_f *= nn
                sc = F(s_f)
                err = up(root(gram_circ(old, w, ((vv, -s_f),) + src, fast=fast, nb=72)) / sc)
            require(sc > 0 and norm(vv) <= UNIT, "unit norm bound")
            data.append((vv if i in keep else None, sc, err, F(x)))
            old = vv
        return data

    def rnd(x, side, bits=160):  # relative outward rounding of an exact rational
        k = bits - x.numerator.bit_length() + x.denominator.bit_length()
        y = x * F(2) ** k
        return F(math.floor(y) if side < 0 else math.ceil(y)) / F(2) ** k

    def power(data, i, cap):  # plain steps: T^i v_0 = size (v_i + s), |s| <= e
        size, e = F(1), F(0)
        require(data[i][2] > 0, "inside the exact prefix")
        for _, sc, err, x in data[1 : i + 1]:
            require(x == 0, "plain step")
            size *= sc
            e = rnd(err + cap * e / sc, 1)
        return size, e

    def start_above(data, lam):  # <p, v_0> <= result whenever T p = lam' p, |p| = 1, lam' >= lam
        q = UNIT
        for _, sc, err, x in reversed(data[1:]):
            require(lam > x, "shift")
            q = rnd(sc * (q + err) / (lam - x), 1)
        return q

    def end_below(
        data, lam, q
    ):  # <p, v_N> >= result whenever p T = lam' p, |p| = 1, lam' >= lam, <p, v_0> >= q
        for _, sc, err, x in data[1:]:
            require(lam > x, "shift")
            q = rnd((lam - x) * q / sc - err, -1)
            require(q > 0, "overlap lost")
        return q

    plain_a = (1, 1) + (64,) * 6 + (48,) * 5 + (-56,) * 9 + (-64,) * 11
    tail_a = ()
    plain_b = (1, 1, 1) + (48,) * 5 + (40,) * 5 + (-48,) * 17 + (-56,) * 12
    plain_u = (1, 1, 1) + (40,) * 5 + (44,) * 4
    tail_u = (
        (-0.985, -80),
        (0.95, -80),
        (-0.9, -80),
        (0, -80),
        (-0.985, -80),
        (0.8, -80),
        (0, -80),
        (0.0, -80),
        (0.79, -80),
        (0.0, -80),
    )
    ia, ib = len(plain_a), len(plain_b)

    def pl(t):
        return [(0.0, r) for r in t]

    pairs = [(0, 10), (8, 8), (12, 12), (ib // 2, ib // 2)]  # (0,10) uses the positive C10
    da = chain(delta, w0, False, pl(plain_a) + list(tail_a), {a for a, _ in pairs[1:]} | {ia})
    log("chain a", " ".join("%.0e" % float(d[2]) for d in da[3:9] + da[12::4]))
    db = chain(free, w0, True, pl(plain_b), {b for _, b in pairs[1:]} | {ib})
    log("chain b", " ".join("%.0e" % float(d[2]) for d in db[4::4]))

    def c_low(ra, rb, d, cap):
        (s, e), (t, g) = power(da, ra, cap), power(db, rb, cap)
        return s * t * (d - UNIT * (e + g) - e * g)

    for ra, rb in pairs:
        j = ra + rb
        c = c10_lo if ra == 0 else c_low(ra, rb, lower_dot(da[ra][0], db[rb][0]), cap_cur)
        if c <= 0:
            log("pair", ra, rb, "no use")
            continue
        s, e = power(db, j, cap_cur)
        p0 = rnd(c / (s * (UNIT + e)), -1)
        lo_m, hi_m = 1.0, float(cap_cur / low)
        best = None
        for _ in range(14):
            mid = 0.5 * (lo_m + hi_m)
            m = F(int(float(low) * mid * 10**6) + 1, 10**6)
            if m < cap_cur and start_above(da, m) < p0:
                best, hi_m = m, mid
            else:
                lo_m = mid
        if best is not None:
            cap_cur = best
        log("pair", ra, rb, "cap/LOW %.5f" % float(cap_cur / low))

    def smooth(a, b, theta0, rank=112, steps=(-3, 20, -2)):
        # Approximate an untilted resolvent by heavy-ball iterations. Only
        # the final check of the returned cores has a role in the proof.
        A, B = cast(a, f32), cast(b, f32)
        m = 800.0
        sigma = float(low) * (1 + 1 / m)
        y = cast(compress(a, rank)[0], f32) if a[K // 2].shape[2] > rank else grow(a, w0, rank)
        y[0] *= -1
        n_h = (
            math.sqrt(max(1.0e-10, 1 + theta0**2 - 2 * theta0 * float(d_mid)))
            * m
            / (m * 0.05 + 1)
        )
        prev, hh = y, n_h
        for n in steps:
            for _ in range(abs(n)):
                mom = 0.0 if n < 0 else 0.69
                alpha = (1 + mom) / sigma
                srcs = ((B, float(low) / n_h), (A, -float(low) * theta0 / n_h))
                if mom:
                    srcs = srcs + ((prev, -(mom / alpha) * hh / n_h),)
                yy, ss = sweep(y, w0, srcs=srcs, back=False)
                prev, hh = y, n_h
                y, n_h = yy, n_h * alpha * ss
        u = balance(cast(y, f64))
        u[0] *= (n_h / float(low)) * 1.07
        return u

    def floor_root(x):
        require(x >= 0, "square root")
        return F(math.isqrt(int(x * 2**120)), 2**60)

    a, b = da[ia][0], db[ib][0]
    d_mid = lower_dot(a, b)
    if ov(b, z) < 0:
        z[0] = -z[0]
    # Lower bound on (z,T0 z)/(z,z) from ||T0 z|| and ||(T0-eta I) z||.
    eta = float(low)
    zgram = gram_circ(z, w0, ((z, -eta),), nb=64, matrix=True)
    delta_z = root(sum(map(sum, zgram)))
    zlo = gram_plain(plain(z), side=-1)
    require(zlo > 0, "positive trial norm")
    zray_hi = root(zgram[0][0] / zlo)

    require(y2 > delta_z**2, "trial defect")
    ray = rnd((y2 - delta_z**2) / (2 * F(eta) * z2) + F(eta) / 2, -1)
    cb = rnd(lower_dot(b, z) / root(z2), -1)

    def triple(a, b, z, c):
        # b+k a-cz with all scalars on dummy leading sites
        for g in combined_plain(combined_plain(plain(b), plain(a), ksum), plain(z), -c):
            yield g

    ksum, offs = 0.78125, 1.15625
    dz = root(gram_plain(triple(a, b, z, offs)))

    # Section 12, equation (18) at n = 0.
    def shrink_cap(cap):
        errA = power(da, ia, cap)[1]
        errB = power(db, ib, cap)[1]
        q = d_mid - UNIT * (errA + errB) - errA * errB
        if q <= 0:
            return cap
        pole = (2 * floor_root(q * F(ksum)) - dz - F(ksum) * errA - errB) / F(offs)
        if pole <= 0:
            return cap
        return min(cap, up(zray_hi + root(max(F(0), 1 - pole**2 / z2)) * delta_z / pole))

    for _ in range(3):
        cap_cur = shrink_cap(cap_cur)
    log(
        "new cap %.9f, cb %.4f, ray %.8f defect %.5g distance %.4g"
        % (float(cap_cur / low), float(cb), float(ray), float(delta_z), float(dz))
    )
    del z
    th = 1.191
    u = smooth(a, b, 1.168)
    su = norm(u)
    td = F(th)
    app_norm = root((1 + td**2) * UNIT**2 - 2 * td * d_mid)
    ug = gram_circ(u, w0, ((u, -eta), (a, -th), (b, 1.0)), nb=64, matrix=True)
    eu = root(sum(map(sum, ug)))
    omega = F("0.03")

    def work(r):
        r0 = (r + omega) / F(eta)
        return (ug[0][0] + 2 * r0 * ug[0][1] + r0**2 * ug[1][1]) / (4 * omega)

    log("test vector norm %.4f err %.5g" % (float(su), float(eu)))
    del u

    def trial_err(s):
        x = (1, s / F(eta), 1, 1)
        return root(sum(x[i] * ug[i][j] * x[j] for i, j in product_indices()))

    def product_indices():
        return ((i, j) for i in range(4) for j in range(4))

    # Equation (21), using an independently certified resolvent trial.
    def projected(left, r):
        (_, ea), (size, eb) = power(da, ia, r), power(db, ib, r)
        res = max(trial_err(left), trial_err(r))
        energy = min(work(r), su * (app_norm + res))
        require(r >= ray, "Rayleigh lower bound")
        correction = root((r - ray) * energy)
        p2 = max(F(0), cb - eb - correction) ** 2 - (res + eb + td * ea) ** 2
        ge = delta_z**2
        gmax = root(ge * z2 / (ge + max(F(0), left - zray_hi) ** 2 * z2))
        v = dz + F(offs) * gmax + F(ksum) * ea + eb
        q = d_mid - UNIT * (ea + eb) - ea * eb
        add = (v - root(max(0, v**2 - 4 * F(ksum) * q))) / 2
        return rnd(max(add, floor_root(max(p2, 0))) * size / r**ib, -1)

    du = chain(free, wt, True, pl(plain_u) + list(tail_u), {len(plain_u) + len(tail_u)})
    log("chain u", " ".join("%.0e" % float(d[2]) for d in du[4:]))
    slices = []
    h = du[-1][0]
    cut = [low + (cap_cur - low) * F(i, n_sl) ** 2 for i in range(n_sl + 1)]
    for i in range(n_sl):
        left, r = cut[i], cut[i + 1]
        c = c_low(ia, ib, d_mid, r)
        require(c > 0, "center overlap")
        a0 = start_above(da, left)
        f0 = rnd(c / (r ** (ia + ib) * a0), -1)
        f0 = max(f0, projected(left, r))
        p = end_below(du, e_bound * left, f0)
        if i % 20 == 0:
            log("bound %d relative %.7f P %.5f" % (i, float(left / low), float(p)))
        if i in (0, n_sl - 1):
            log(
                "slice",
                i,
                "P %.5f; <p0,f> >= %.4e; p0(0) <= %.4e d_mid %.5f accs %.4f %.4f"
                % (
                    float(p),
                    float(f0),
                    float(a0),
                    float(d_mid),
                    float(power(da, ia, r)[1]),
                    float(power(db, ib, r)[1]),
                ),
            )
        slices.append((left, f0, p))
    del a, b
    log("cap/LOW=%.5f P=%.5f" % (float(cap_cur / low), float(slices[0][2])))
    da.clear()
    db.clear()
    gc.collect()

    # 4. trial vector of the inhomogeneous equation
    src = cast(
        (compress(h, 72)[0] if h[K // 2].shape[2] > 72 else h), f32
    )  # cheaper source for the untrusted sweeps
    if ov(h, v) < 0:
        v[0] = -v[0]
    for r, cyc in ranks:
        if v[K // 2].shape[2] < r:
            v = grow(v, wt, r, srcs=((src, alpha),))
        v, mu = relax(v, wt, cyc, src, alpha)
        if r <= 128 and ov(h, v) < 0:
            v[0] = -v[0]
        log("rank", r, "sigma %.7f" % mu)
    v = balance(v, f32)
    gc.collect()

    # 5. All residual tests by projecting against one upper Gram matrix.
    # A small exact scaling of the source is removed after contraction.
    s = 4096
    matrix = gram_circ(v, wt, ((v, 1.0), (h, 1.0 / s)), nb=512, matrix=True)
    return final_test(matrix, s, du, slices, e_bound, end_below, log, beta)


def final_test(matrix, s, du, slices, e_bound, end_below, log, beta):
    """Exclude the whole half-line in (23), one untilted slice at a time."""
    G = [[matrix[i][j] * a * b for j, b in enumerate((1, 1, s))] for i, a in enumerate((1, 1, s))]
    worst = F(0)
    count = 0
    for left, f0, first in slices:
        x = left * e_bound
        for j in range(120):
            P = first if j == 0 else end_below(du, x, f0)
            P = min(P, F(9, 10))
            H = G[2][2] - P * P
            require(P > 0 and H > 0, "projection denominator")
            # a*t^2 + b*t + c is the necessary determinant D_P(t).
            a = H * G[1][1] - G[1][2] ** 2
            b = -2 * (H * G[0][1] - G[1][2] * G[0][2])
            c = H * G[0][0] - G[0][2] ** 2

            def check_point(t):
                nonlocal worst
                m = t * G[1][2] - G[0][2]
                D = (a * t + b) * t + c
                require(m > 0, "direction")
                worst = max(worst, 1 + D / (m * m))
                if D >= 0:
                    log(
                        "projection ratio squared",
                        float(1 + D / (m * m)),
                        "point",
                        float(t),
                        "P",
                        float(P),
                    )
                require(D < 0, "quadratic projection")

            count += 1
            check_point(x)
            if a <= 0 and 2 * a * x + b <= 0:
                break
            if a < 0:
                check_point(-b / (2 * a))
            x += F(1, 4000)
            check_point(x)
        else:
            raise ArithmeticError("final ray")
    log("projection %.6f (%d intervals)" % (float(worst), count))
    return 1 / beta


if __name__ == "__main__":
    lo = lower_temperature()
    # No lower-bound memo tables are needed during the strip contraction.
    positive.cache_clear()
    layer.cache_clear()
    unpacked.cache_clear()
    law.cache_clear()
    reflected.cache_clear()
    all_nonpositive.cache_clear()
    hi = temperature_upper()
    print(json.dumps({"interval": [str(lo), str(hi)]}))
