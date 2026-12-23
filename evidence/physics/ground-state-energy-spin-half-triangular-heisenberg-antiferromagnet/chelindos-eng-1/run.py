#!/usr/bin/env python3
"""Certified rigorous lower bound on the ground-state energy per site e_0 of
the spin-1/2 Heisenberg antiferromagnet on the triangular lattice (J = 1).

Certifies:
    e_0 in [-5973/10000, -3/8] = [-0.5973, -0.375].

Method (100% exact integer / rational arithmetic in the verification step;
Python 3.12 standard library only):
1. Define the 13-site D_6-symmetric cluster star13 in triangular coordinates
   (basis e_1 = (1, 0), e_2 = (0, 1), e_3 = (1, -1)):
       center: (0, 0)
       ring 1: (+-e_1, +-e_2, +-e_3)                              (6 sites)
       ring 2: (2,-1),(1,1),(-1,2),(-2,1),(-1,-1),(1,-2)         (6 sites)
   Construct the D_6-symmetric, SU(2)-invariant cluster operator H_C as a
   sum of:
     - 24 nearest-neighbour Heisenberg bonds S_i . S_j with exact rational
       weights (w_s, w_r, w_o) summing to 1 in each lattice direction;
     - 3 exact zero-sum 2-spin gauge operators (non-NN S_i . S_j terms);
     - 22 exact zero-sum 4-spin gauge operators (disjoint-pair products
       (S_{i1} . S_{j1})(S_{i2} . S_{j2}) with pair distances^2 in {1, 3}).
2. Verify in exact Fraction arithmetic that:
     - In each of the three lattice directions d in {0, 1, 2}, the weights of
       nearest-neighbour bonds parallel to d sum to exactly 1.
     - For every non-NN displacement vector v, the coefficients of S_i . S_j
       with displacement v sum to exactly 0.
     - For every translation-only canonical 4-site motif (two disjoint pairs
       modulo Z^2 translation), the coefficients sum to exactly 0.
   Because max(|dx|, |dy|, |dx+dy|) <= 4 across star13, on every periodic
   L x L torus Lambda_L with L >= 9, no two distinct sites or distinct
   translation orbits collide under wraparound, so
       sum_{R in Lambda_L} T_R(H_C) = H_L
   identically as an operator on (C^2)^{otimes L^2}. Thus H_C - e*I >= 0
   implies E_0(L) / L^2 >= e for all L >= 9, hence e_0 >= e.
3. Because every term of H_C is a scalar product of disjoint spins, H_C
   commutes with total spin S_tot. Since n = 13 is odd, every SU(2) irrep
   present has half-integer total spin S >= 1/2 and therefore contains a
   nonzero vector in the S_z = +1/2 sector (7 spin-up sites, dim = 1716).
   Hence lambda_min(H_C) = lambda_min(H_C|_{S_z = +1/2}).
4. Form the exact integer matrix M = D * (H_C|_{S_z = +1/2} - e*I) with
   D = 16 * 12 * 10000 = 1,920,000 and e = -5973/10000. Verify explicitly
   that M is symmetric and commutes with the D_6 generators R (60-degree
   rotation) and S (reflection).
5. Decompose the 1716-dimensional S_z = +1/2 space into exact integer
   bases for the six D_6 symmetry sectors A1, A2, B1, B2, E2+, E1+ (zero
   irrational numbers; E2- and E1- are exactly intertwined with E2+ and E1+
   by T = R^2 - R^4, which satisfies T^2 = -3*I on E1, E2, S*T = -T*S, and
   [T, M] = 0). Verify full column rank (strictly PD 1x1/2x2 Gram blocks)
   and exact dimension sum dim(A1)+dim(A2)+dim(B1)+dim(B2)+2*dim(E2+)+2*dim(E1+) = 1716.
6. For each of the 6 blocks, compute the exact integer projected matrix
   A = V^T M V. Compute an approximate floating-point Cholesky factor L_f
   of A - eps*I solely as a numerical witness, round to an exact integer
   lower-triangular matrix L (scaled by S_L = 2^34), and verify in 100%
   EXACT Python integer arithmetic that the residual
       E = S_L^2 * A - L * L^T
   is diagonally dominant (E_{ii} >= sum_{j != i} |E_{ij}| for every i).
   By the Gershgorin circle theorem, E >= 0; since L * L^T >= 0 identically,
   A >= 0 for all 6 blocks, proving H_C - (-5973/10000)*I >= 0 strictly.
7. Upper bound: the classical 120-degree coplanar Neel product state has
   exact expectation value (1/4)*cos(2*pi/3) = -1/8 on every nearest-neighbour
   bond (3 bonds per site), proving e_0 <= -3/8 in exact arithmetic.
"""

from collections import defaultdict
from fractions import Fraction
import json
import math
import sys

LOWER = Fraction(-5973, 10000)
UPPER = Fraction(-3, 8)

SCALE = 10000
# Exact integer numerator coefficients for the 27 D_6-invariant parameters:
# [w_s, w_r, g2_0..g2_2, g4_0..g4_21], with w_o = (SCALE - 2*w_s - 2*w_r) / 4.
TH_INT = (
    3351, 1196,
    3348, 146, -1489,
    -1006, -805, -560, 158, 65, 176, -909, -156, 1141, 416, 1131,
    -1168, 3020, -1216, 859, 41, -1422, -1203, 183, -944, 1491, 32,
)

# Exact common integer denominator clearing 1/SCALE, 1/12 (orbit averages), and 1/16 (4-spin).
D_COMMON = 16 * 12 * SCALE  # 1,920,000
L_SHIFT = 34
S_L = 1 << L_SHIFT
S_L2 = S_L * S_L

DIRS = ((1, 0), (0, 1), (1, -1))
ALL_DIRS = DIRS + tuple((-x, -y) for x, y in DIRS)
STAR13 = (
    (0, 0),
    (1, 0), (0, 1), (1, -1), (-1, 0), (0, -1), (-1, 1),
    (2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2),
)
N = 13
K_UP = 7  # S_z = +1/2 sector: 7 up, 6 down


def rot60(x, y):
    return (-y, x + y)


def refl(x, y):
    return (y, x)


def make_d6():
    fns = []
    for r in range(6):
        for f in range(2):
            def mk(rr, ff):
                def fn(p):
                    x, y = p
                    if ff:
                        x, y = refl(x, y)
                    for _ in range(rr):
                        x, y = rot60(x, y)
                    return (x, y)
                return fn
            fns.append(mk(r, f))
    return fns


D6 = make_d6()


def r2(p):
    return p[0] * p[0] + p[1] * p[1] + p[0] * p[1]


def pd2(i, j):
    dx = STAR13[j][0] - STAR13[i][0]
    dy = STAR13[j][1] - STAR13[i][1]
    return dx * dx + dy * dy + dx * dy


def canon_ep_trans(e1, e2):
    p1, q1 = STAR13[e1[0]], STAR13[e1[1]]
    p2, q2 = STAR13[e2[0]], STAR13[e2[1]]
    mx, my = min((p1, q1, p2, q2))
    return tuple(sorted((
        tuple(sorted(((p1[0] - mx, p1[1] - my), (q1[0] - mx, q1[1] - my)))),
        tuple(sorted(((p2[0] - mx, p2[1] - my), (q2[0] - mx, q2[1] - my)))),
    )))


def canon_ep_d6(e1, e2):
    best = None
    for fn in D6:
        p1, q1 = fn(STAR13[e1[0]]), fn(STAR13[e1[1]])
        p2, q2 = fn(STAR13[e2[0]]), fn(STAR13[e2[1]])
        mx, my = min((p1, q1, p2, q2))
        ep = tuple(sorted((
            tuple(sorted(((p1[0] - mx, p1[1] - my), (q1[0] - mx, q1[1] - my)))),
            tuple(sorted(((p2[0] - mx, p2[1] - my), (q2[0] - mx, q2[1] - my)))),
        )))
        if best is None or ep < best:
            best = ep
    return best


def canon_d6_pair_loc(e1, e2):
    best = None
    for fn in D6:
        p1, q1 = fn(STAR13[e1[0]]), fn(STAR13[e1[1]])
        p2, q2 = fn(STAR13[e2[0]]), fn(STAR13[e2[1]])
        ep = tuple(sorted((tuple(sorted((p1, q1))), tuple(sorted((p2, q2))))))
        if best is None or ep < best:
            best = ep
    return best


def build_and_verify_operator_terms():
    """Construct exact rational 2-spin and 4-spin terms of H_C and verify the
    exact translation-sum identity sum_R T_R(H_C) = H_L on every L x L torus
    with L >= 9."""
    idx = {p: i for i, p in enumerate(STAR13)}
    assert len(idx) == N
    sset = set(STAR13)
    for fn in D6:
        assert {fn(p) for p in STAR13} == sset

    # Verify coordinate diameter <= 4 so L >= 9 avoids wraparound collisions.
    for i in range(N):
        for j in range(N):
            dx = abs(STAR13[i][0] - STAR13[j][0])
            dy = abs(STAR13[i][1] - STAR13[j][1])
            dz = abs((STAR13[i][0] + STAR13[i][1]) - (STAR13[j][0] + STAR13[j][1]))
            assert max(dx, dy, dz) <= 4

    edges = [
        (i, idx[(x + dx, y + dy)], d)
        for i, (x, y) in enumerate(STAR13)
        for d, (dx, dy) in enumerate(DIRS)
        if (x + dx, y + dy) in idx
    ]
    assert len(edges) == 24
    ring1 = set(ALL_DIRS)
    spokes = [(i, j) for i, j, d in edges if i == 0 or j == 0]
    r1 = [(i, j) for i, j, d in edges if STAR13[i] in ring1 and STAR13[j] in ring1]
    outer = [(i, j) for i, j, d in edges if (i, j) not in spokes and (i, j) not in r1]
    assert len(spokes) == 6 and len(r1) == 6 and len(outer) == 12
    nn_set = {(min(i, j), max(i, j)) for i, j, d in edges}

    # 2-spin zero-sum specs
    orb_by_d2 = defaultdict(lambda: defaultdict(list))
    for i in range(N):
        for j in range(i + 1, N):
            if (i, j) in nn_set:
                continue
            d2 = pd2(i, j)
            t = tuple(sorted((r2(STAR13[i]), r2(STAR13[j]))))
            orb_by_d2[d2][t].append((i, j))
    g2_specs = []
    for d2, tdict in sorted(orb_by_d2.items()):
        if len(tdict) >= 2:
            tlist = sorted(tdict.keys())
            ref = tdict[tlist[0]]
            for t in tlist[1:]:
                g2_specs.append((tdict[t], ref))

    # 4-spin disjoint-pair zero-sum specs (pair distances^2 in {1, 3})
    cand_pairs = [(i, j) for i in range(N) for j in range(i + 1, N) if pd2(i, j) in (1, 3)]
    b4_by_d6 = defaultdict(lambda: defaultdict(list))
    for a in range(len(cand_pairs)):
        i1, j1 = cand_pairs[a]
        for b in range(a + 1, len(cand_pairs)):
            i2, j2 = cand_pairs[b]
            if len({i1, j1, i2, j2}) != 4:
                continue
            sh = canon_ep_d6(cand_pairs[a], cand_pairs[b])
            loc = canon_d6_pair_loc(cand_pairs[a], cand_pairs[b])
            b4_by_d6[sh][loc].append((cand_pairs[a], cand_pairs[b]))
    g4_specs = []
    for sh, ldict in sorted(b4_by_d6.items()):
        if len(ldict) < 2:
            continue
        llist = sorted(ldict.keys())
        ref = ldict[llist[0]]
        for loc in llist[1:]:
            cur = ldict[loc]
            chk = defaultdict(Fraction)
            for e1, e2 in cur:
                chk[canon_ep_trans(e1, e2)] += Fraction(1, len(cur))
            for e1, e2 in ref:
                chk[canon_ep_trans(e1, e2)] -= Fraction(1, len(ref))
            if all(v == 0 for v in chk.values()):
                g4_specs.append((cur, ref))

    assert len(g2_specs) == 3 and len(g4_specs) == 22
    assert len(TH_INT) == 2 + len(g2_specs) + len(g4_specs)

    # Assemble exact rational coefficients for all 2-spin pairs and 4-spin disjoint pairs.
    ws = Fraction(TH_INT[0], SCALE)
    wr = Fraction(TH_INT[1], SCALE)
    wo = Fraction(SCALE - 2 * TH_INT[0] - 2 * TH_INT[1], 4 * SCALE)

    c2 = defaultdict(Fraction)
    for i, j in spokes:
        c2[(min(i, j), max(i, j))] += ws
    for i, j in r1:
        c2[(min(i, j), max(i, j))] += wr
    for i, j in outer:
        c2[(min(i, j), max(i, j))] += wo

    for k, (cur, ref) in enumerate(g2_specs):
        th = Fraction(TH_INT[2 + k], SCALE)
        for i, j in cur:
            c2[(min(i, j), max(i, j))] += th / len(cur)
        for i, j in ref:
            c2[(min(i, j), max(i, j))] -= th / len(ref)

    c4 = defaultdict(Fraction)
    for k, (cur, ref) in enumerate(g4_specs):
        th = Fraction(TH_INT[2 + len(g2_specs) + k], SCALE)
        for e1, e2 in cur:
            key = tuple(sorted((tuple(sorted(e1)), tuple(sorted(e2)))))
            c4[key] += th / len(cur)
        for e1, e2 in ref:
            key = tuple(sorted((tuple(sorted(e1)), tuple(sorted(e2)))))
            c4[key] -= th / len(ref)

    # Drop exact zeros.
    c2 = {k: v for k, v in c2.items() if v != 0}
    c4 = {k: v for k, v in c4.items() if v != 0}

    # --- EXACT TRANSLATION-SUM VERIFICATION ---
    # 1. Every 2-spin displacement vector must sum to 1 if NN, else 0.
    vec_sum = defaultdict(Fraction)
    for (i, j), w in c2.items():
        dx = STAR13[j][0] - STAR13[i][0]
        dy = STAR13[j][1] - STAR13[i][1]
        if (dx, dy) < (0, 0):
            dx, dy = -dx, -dy
        vec_sum[(dx, dy)] += w
    for d in DIRS:
        assert vec_sum.pop(d) == 1, f"NN direction {d} does not sum to 1"
    for v, s in vec_sum.items():
        assert s == 0, f"Non-NN vector {v} has nonzero sum {s}"

    # 2. Every 4-spin translation-only canonical motif must sum to 0.
    m4_sum = defaultdict(Fraction)
    for (e1, e2), w in c4.items():
        assert len({e1[0], e1[1], e2[0], e2[1]}) == 4
        m4_sum[canon_ep_trans(e1, e2)] += w
    for m, s in m4_sum.items():
        assert s == 0, f"4-spin motif {m} has nonzero sum {s}"

    # Convert to exact integer coefficients scaled by D_COMMON:
    #   S_i . S_j has entries in {1/4, -1/4, 1/2} = {1, -1, 2} / 4.
    #   (S_i . S_j)(S_k . S_l) has entries / 16.
    c2_int = {}
    for k, v in c2.items():
        q = v * (D_COMMON // 4)
        assert q.denominator == 1
        c2_int[k] = q.numerator
    c4_int = {}
    for k, v in c4.items():
        q = v * (D_COMMON // 16)
        assert q.denominator == 1
        c4_int[k] = q.numerator
    shift_int_q = (-LOWER) * D_COMMON
    assert shift_int_q.denominator == 1
    shift_int = shift_int_q.numerator

    # Also verify exact D_6 invariance of c2_int and c4_int!
    for fn in D6:
        p_map = [idx[fn(p)] for p in STAR13]
        for (i, j), val in c2_int.items():
            ni, nj = p_map[i], p_map[j]
            assert c2_int[(min(ni, nj), max(ni, nj))] == val
        for (e1, e2), val in c4_int.items():
            ne1 = tuple(sorted((p_map[e1[0]], p_map[e1[1]])))
            ne2 = tuple(sorted((p_map[e2[0]], p_map[e2[1]])))
            assert c4_int[tuple(sorted((ne1, ne2)))] == val

    return c2_int, c4_int, shift_int


def build_M_sparse(basis, bidx, c2_int, c4_int, shift_int):
    """Build exact integer sparse rows of M = D_COMMON * (H_C|_{S_z=+1/2} - LOWER * I).
    Each entry rows[r] is a dict {col: int_val}."""
    dim = len(basis)
    rows = [defaultdict(int) for _ in range(dim)]
    c2_items = [(1 << i, 1 << j, v) for (i, j), v in c2_int.items()]
    c4_items = [(1 << e1[0], 1 << e1[1], 1 << e2[0], 1 << e2[1], v) for (e1, e2), v in c4_int.items()]

    for r, m in enumerate(basis):
        row = rows[r]
        diag = shift_int
        for bi, bj, v in c2_items:
            if ((m & bi) != 0) == ((m & bj) != 0):
                diag += v
            else:
                diag -= v
                row[bidx[m ^ bi ^ bj]] += 2 * v
        for b1, b2, b3, b4, v in c4_items:
            s12 = ((m & b1) != 0) == ((m & b2) != 0)
            s34 = ((m & b3) != 0) == ((m & b4) != 0)
            d1 = 1 if s12 else -1
            d2 = 1 if s34 else -1
            diag += d1 * d2 * v
            if not s12:
                m1 = m ^ b1 ^ b2
                row[bidx[m1]] += 2 * d2 * v
                if not s34:
                    row[bidx[m1 ^ b3 ^ b4]] += 4 * v
            if not s34:
                row[bidx[m ^ b3 ^ b4]] += 2 * d1 * v
        if diag:
            row[r] += diag
    # Verify exact symmetry.
    for r, row in enumerate(rows):
        for c, val in row.items():
            if val:
                assert rows[c].get(r, 0) == val, "Matrix M is not symmetric!"
    return [({c: v for c, v in row.items() if v != 0}) for row in rows]


def build_d6_permutations(basis, bidx):
    """Return permutations (as index lists) for the 12 elements of D_6, indexed
    by (rot_step r in 0..5, refl f in 0..1), representing R^r * S^f."""
    idx = {p: i for i, p in enumerate(STAR13)}
    perms = {}
    for r in range(6):
        for f in range(2):
            site_map = []
            for p in STAR13:
                x, y = p
                if f:
                    x, y = refl(x, y)
                for _ in range(r):
                    x, y = rot60(x, y)
                site_map.append(idx[(x, y)])
            p_arr = [0] * len(basis)
            for m_i, m in enumerate(basis):
                nm = 0
                for s in range(N):
                    if (m >> s) & 1:
                        nm |= (1 << site_map[s])
                p_arr[m_i] = bidx[nm]
            perms[(r, f)] = p_arr
    # Verify group relations: R^6 = I, S^2 = I, S R S = R^{-1} (= R^5).
    R = perms[(1, 0)]
    S = perms[(0, 1)]
    R5 = perms[(5, 0)]
    ident = list(range(len(basis)))
    cur = ident[:]
    for _ in range(6):
        cur = [R[x] for x in cur]
    assert cur == ident
    assert [S[S[x]] for x in ident] == ident
    assert [S[R[S[x]]] for x in ident] == R5
    return perms


def build_block_basis(basis, perms, blk_name):
    """Build exact integer basis vectors V (list of sparse dicts {basis_idx: int})
    for one of the 6 D_6 symmetry blocks:
      A1: C=+1, R^2=1, S=+1
      A2: C=+1, R^2=1, S=-1
      B1: C=-1, R^2=1, S=+1
      B2: C=-1, R^2=1, S=-1
      E2+: C=+1, I+R^2+R^4=0, S=+1
      E1+: C=-1, I+R^2+R^4=0, S=+1
    Vectors from different D_6 orbits are strictly orthogonal; within each
    orbit, at most 2 independent integer vectors are kept and verified to
    have a strictly positive definite 1x1 or 2x2 Gram matrix."""
    dim = len(basis)
    c_sgn = 1 if blk_name in ("A1", "A2", "E2+") else -1
    s_sgn = 1 if blk_name in ("A1", "B1", "E2+", "E1+") else -1
    is_e = blk_name.startswith("E")

    # Group basis indices into disjoint D_6 orbits.
    seen = [False] * dim
    orbits = []
    p_list = [perms[(r, f)] for r in range(6) for f in range(2)]
    for i in range(dim):
        if seen[i]:
            continue
        orb = sorted({p[i] for p in p_list})
        for j in orb:
            seen[j] = True
        orbits.append(orb)

    R = perms[(1, 0)]
    R2 = perms[(2, 0)]
    R4 = perms[(4, 0)]
    C = perms[(3, 0)]
    S = perms[(0, 1)]

    def project(idx_i):
        # Apply (I + c_sgn*C) * (P_R2) * (I + s_sgn*S) to basis state |idx_i>.
        d = defaultdict(int)
        for st, w in ((idx_i, 1), (S[idx_i], s_sgn)):
            if is_e:
                items = ((st, 2 * w), (R2[st], -w), (R4[st], -w))
            else:
                items = ((st, w), (R2[st], w), (R4[st], w))
            for st2, w2 in items:
                d[st2] += w2
                d[C[st2]] += c_sgn * w2
        d = {k: v for k, v in d.items() if v != 0}
        if not d:
            return None
        g = 0
        for v in d.values():
            g = math.gcd(g, abs(v))
        return {k: v // g for k, v in d.items()}

    def dot_sp(u, v):
        if len(u) > len(v):
            u, v = v, u
        return sum(val * v.get(k, 0) for k, val in u.items())

    def verify_irrep(vec):
        # Check C*vec = c_sgn*vec, S*vec = s_sgn*vec, and R2 projection!
        for k, v in vec.items():
            assert vec.get(C[k], 0) == c_sgn * v
            assert vec.get(S[k], 0) == s_sgn * v
        if is_e:
            for k in set(vec) | {R2[k] for k in vec} | {R4[k] for k in vec}:
                # (I + R^2 + R^4) vec == 0  (note R^2 is bijection, check coeff of R^2[k])
                s = vec.get(k, 0) + vec.get(R4[k], 0) + vec.get(R2[k], 0)
                assert s == 0
        else:
            for k, v in vec.items():
                assert vec.get(R2[k], 0) == v

    vecs = []
    for orb in orbits:
        chosen = []
        for idx_i in orb:
            v = project(idx_i)
            if v is None:
                continue
            if not chosen:
                verify_irrep(v)
                chosen.append(v)
            else:
                # Check linear independence via exact Gram determinant!
                ok = True
                # Build Gram matrix of chosen + [v]
                cand = chosen + [v]
                if len(cand) == 2:
                    a = dot_sp(cand[0], cand[0])
                    b = dot_sp(cand[0], cand[1])
                    c = dot_sp(cand[1], cand[1])
                    if a * c - b * b > 0:
                        verify_irrep(v)
                        chosen.append(v)
                else:
                    # 3x3 exact determinant (never expected for D_6 E+ inside one orbit, but check cleanly)
                    G = [[dot_sp(x, y) for y in cand] for x in cand]
                    det = (
                        G[0][0] * (G[1][1] * G[2][2] - G[1][2] * G[2][1])
                        - G[0][1] * (G[1][0] * G[2][2] - G[1][2] * G[2][0])
                        + G[0][2] * (G[1][0] * G[2][1] - G[1][1] * G[2][0])
                    )
                    if det > 0:
                        verify_irrep(v)
                        chosen.append(v)
        assert len(chosen) <= 2
        if len(chosen) == 1:
            assert dot_sp(chosen[0], chosen[0]) > 0
        elif len(chosen) == 2:
            a = dot_sp(chosen[0], chosen[0])
            b = dot_sp(chosen[0], chosen[1])
            c = dot_sp(chosen[1], chosen[1])
            assert a > 0 and c > 0 and a * c - b * b > 0
        vecs.extend(chosen)
    return vecs


def project_matrix_exact(M_rows, vecs):
    """Compute exact integer symmetric matrix A = V^T M V."""
    d = len(vecs)
    # Precompute M @ v_j for each j as sparse dict (actually accumulate directly into A[i][j])
    # Map basis index -> list of (col_j, val) in V
    b_to_v = defaultdict(list)
    for j, v in enumerate(vecs):
        for bi, val in v.items():
            b_to_v[bi].append((j, val))
    A = [[0] * d for _ in range(d)]
    for j, vj in enumerate(vecs):
        mv = defaultdict(int)
        for c, vc in vj.items():
            for r, mrc in M_rows[c].items():
                mv[r] += mrc * vc
        for r, val in mv.items():
            if val:
                for i, vi in b_to_v.get(r, ()):
                    if i >= j:
                        A[i][j] += vi * val
    for i in range(d):
        for j in range(i):
            A[j][i] = A[i][j]
    return A


def float_cholesky(A_int, eps_diag):
    """Untrusted floating-point witness generator for L such that L L^T ~ A - eps*I."""
    d = len(A_int)
    L = [[0.0] * (i + 1) for i in range(d)]
    for i in range(d):
        row_i = L[i]
        ai = A_int[i]
        for j in range(i):
            row_j = L[j]
            s = ai[j] - math.sumprod(row_i[:j], row_j[:j])
            row_i[j] = s / row_j[j]
        val = (ai[i] - eps_diag) - math.sumprod(row_i[:i], row_i[:i])
        if val <= 0.0:
            return None
        row_i[i] = math.sqrt(val)
    return L


def certify_block_psd(blk_name, A_int):
    """100% EXACT zero-float proof that symmetric integer matrix A_int >= 0.
    Uses a rounded integer Cholesky witness L (scaled by S_L = 2^34) and checks
    in exact Python integer arithmetic that the residual E = S_L^2 * A_int - L L^T
    is strictly diagonally dominant (hence PSD by Gershgorin's circle theorem)."""
    d = len(A_int)
    if d == 0:
        return 0
    # Compute floating-point Cholesky witness with positive diagonal shift eps.
    min_diag = min(A_int[i][i] for i in range(d))
    assert min_diag > 0, f"Block {blk_name} has non-positive diagonal!"
    # Try descending eps values until float Cholesky succeeds with comfortable margin.
    # Start around 0.25 * lambda_min estimate; A_int scales like D_COMMON * ||v||^2.
    eps = max(1.0, float(min_diag) * 1e-4)
    L_f = None
    for _ in range(40):
        L_f = float_cholesky(A_int, eps)
        if L_f is not None:
            # Back off slightly from boundary so rounding noise is dominated by eps.
            L_f2 = float_cholesky(A_int, 0.5 * eps)
            if L_f2 is not None:
                L_f = L_f2
                eps = 0.5 * eps
            break
        eps *= 0.5
    assert L_f is not None, f"Could not find Cholesky witness for block {blk_name}"

    # Round witness to exact Python integers scaled by S_L.
    L_int = [[int(round(x * S_L)) for x in row] for row in L_f]

    # Exact integer residual check: E = S_L^2 * A_int - L_int @ L_int^T.
    # Verify diagonal dominance E[i][i] >= sum_{j != i} |E[i][j]| for all i!
    off_abs_sum = [0] * d
    diag_E = [0] * d
    for i in range(d):
        li = L_int[i]
        ai = A_int[i]
        diag_E[i] = S_L2 * ai[i] - math.sumprod(li, li)
        for j in range(i):
            lj = L_int[j]
            e_ij = S_L2 * ai[j] - math.sumprod(li[:j + 1], lj)
            ae = -e_ij if e_ij < 0 else e_ij
            off_abs_sum[i] += ae
            off_abs_sum[j] += ae

    min_margin = None
    for i in range(d):
        margin = diag_E[i] - off_abs_sum[i]
        assert margin >= 0, (
            f"Block {blk_name} row {i} failed Gershgorin check: "
            f"diag_E={diag_E[i]}, off_sum={off_abs_sum[i]}"
        )
        if min_margin is None or margin < min_margin:
            min_margin = margin
    return min_margin


def verify_upper_bound():
    """Exact verification of the classical 120-degree coplanar Neel product state:
    3 sublattices (x - y) mod 3 with unit Bloch vectors
        s_0 = (0, 1),  s_1 = (sqrt(3)/2, -1/2),  s_2 = (-sqrt(3)/2, -1/2).
    Working symbolically in Q(sqrt(3)) represented as (a, b) = a + b*sqrt(3),
    verify every nearest-neighbour bond has S_i . S_j = -1/8, hence e_0 <= -3/8."""
    def qmul(u, v):
        return (u[0] * v[0] + 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def qadd(u, v):
        return (u[0] + v[0], u[1] + v[1])

    z, o, h = Fraction(0), Fraction(1), Fraction(1, 2)
    vecs = (
        ((z, z), (o, z)),
        ((z, h), (-h, z)),
        ((z, -h), (-h, z)),
    )
    for vx, vz in vecs:
        assert qadd(qmul(vx, vx), qmul(vz, vz)) == (o, z)
    for a in range(3):
        for b in range(a + 1, 3):
            dot = qadd(qmul(vecs[a][0], vecs[b][0]), qmul(vecs[a][1], vecs[b][1]))
            assert dot == (-h, z)
    # Verify (x - y) mod 3 is a proper 3-coloring of all 3 bond directions.
    for dx, dy in DIRS:
        assert (dx - dy) % 3 != 0
    # 3 bonds per site, each contributing (1/4) * (-1/2) = -1/8.
    e_cl = Fraction(3, 4) * Fraction(-1, 2)
    assert e_cl == UPPER


def main():
    verify_upper_bound()
    c2_int, c4_int, shift_int = build_and_verify_operator_terms()
    print(f"Verified exact translation-sum identity: {len(c2_int)} 2-spin + {len(c4_int)} 4-spin terms", file=sys.stderr)

    basis = [m for m in range(1 << N) if m.bit_count() == K_UP]
    bidx = {m: i for i, m in enumerate(basis)}
    assert len(basis) == 1716

    perms = build_d6_permutations(basis, bidx)
    M_rows = build_M_sparse(basis, bidx, c2_int, c4_int, shift_int)

    # Verify exact D_6 invariance of the integer matrix M itself!
    for p_arr in (perms[(1, 0)], perms[(0, 1)]):
        for r, row in enumerate(M_rows):
            pr = p_arr[r]
            for c, val in row.items():
                assert M_rows[pr].get(p_arr[c], 0) == val

    total_dim = 0
    for blk_name, mult in (("A1", 1), ("A2", 1), ("B1", 1), ("B2", 1), ("E2+", 2), ("E1+", 2)):
        vecs = build_block_basis(basis, perms, blk_name)
        total_dim += mult * len(vecs)
        A_int = project_matrix_exact(M_rows, vecs)
        margin = certify_block_psd(blk_name, A_int)
        print(f"  block {blk_name:3s} (mult {mult}): dim={len(vecs):3d}, PSD CERTIFIED (min Gershgorin margin = {margin:.3e})", file=sys.stderr)
    assert total_dim == 1716, f"Dimension mismatch: {total_dim} != 1716"

    print(f"Certified interval: [{LOWER}, {UPPER}] = [{float(LOWER):.6f}, {float(UPPER):.6f}]", file=sys.stderr)
    print(json.dumps({"interval": [f"{LOWER.numerator}/{LOWER.denominator}", f"{UPPER.numerator}/{UPPER.denominator}"]}))


if __name__ == "__main__":
    main()
