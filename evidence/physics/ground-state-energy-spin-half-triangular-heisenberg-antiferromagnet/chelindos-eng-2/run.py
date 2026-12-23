#!/usr/bin/env python3
"""Certified rigorous bounds on the ground-state energy per site e_0 of the
spin-1/2 Heisenberg antiferromagnet on the triangular lattice (J = 1).

Certifies (100% exact integer / rational arithmetic; Python 3.12 stdlib only):
    e_0 in [LOWER, UPPER]  (strictly improving past -0.5973 and -3/8).

Method:
1. Define the 15-site D_3-symmetric triangular cluster tri15:
       tri15 = {(x, y) in Z^2 : x >= -1, y >= -1, x + y <= 2}
   (side-5 triangle: 30 nearest-neighbour bonds, 10 per lattice direction,
   16 elementary triangles, coordinate diameter max(|dx|,|dy|,|dx+dy|) = 4).
   Construct the D_3-symmetric, SU(2)-invariant cluster operator H_C as a sum of:
     - Uniform baseline (1/10) * sum_{<i,j> in tri15} S_i . S_j;
     - 5 exact zero-sum nearest-neighbour bond-weight gauge operators (differences
       of normalized D_3 orbit averages, zero in every lattice direction);
     - 9 exact zero-sum non-NN 2-spin gauge operators (differences of normalized
       D_3 orbit averages of S_i . S_j);
     - 69 exact zero-sum 4-spin gauge operators (differences of normalized D_3
       orbit averages of disjoint-pair products (S_{i1}.S_{j1})(S_{i2}.S_{j2})
       with pair squared distances in {1, 3}).
2. Verify in exact Fraction arithmetic that:
     - For every NN lattice direction d in {(1,0), (0,1), (1,-1)}, the bond
       weights sum to exactly 1.
     - For every non-NN displacement vector v, the coefficients of S_i . S_j
       with displacement v sum to exactly 0.
     - For every translation-only canonical 4-site motif (two disjoint pairs
       modulo Z^2 translation), the coefficients sum to exactly 0.
   Because max(|dx|, |dy|, |dx+dy|) <= 4 across tri15, no distinct sites or
   translation motifs collide on any periodic L x L torus Lambda_L with L >= 9,
   so sum_{R in Lambda_L} T_R(H_C) = H_L identically. Thus H_C - e*I >= 0
   implies E_0(L)/L^2 >= e for all L >= 9, hence e_0 >= e.
3. Verify exact D_3 invariance of c2_int and c4_int under the D_3 generators
   R(x,y) = (1-x-y, x) (120-deg rotation) and S(x,y) = (y, x) (reflection),
   which guarantees [H_C, R] = [H_C, S] = 0.
4. Because every term of H_C is a scalar product of disjoint spins, H_C commutes
   with total spin S_tot. Since n = 15 is odd, every SU(2) irrep has half-integer
   S >= 1/2 and therefore contains a nonzero weight vector with S_z = +1/2
   (8 spin-up, 7 spin-down, dim = C(15,8) = 6435). Thus
       lambda_min(H_C) = lambda_min(H_C|_{S_z = +1/2}).
5. Build exact integer bases for the three D_3 symmetry blocks A1, A2, E+ of the
   6435-dimensional S_z = +1/2 space (no irrational numbers). On E, T = R - R^2
   satisfies T^2 = -3*I, S*T = -T*S, and [T, M] = 0, intertwining E+ with E-.
   Verify group relations, irrep eigenvalue equations on every basis vector,
   strict PD of every 1x1 / 2x2 orbit Gram block (full column rank), and
       dim(A1) + dim(A2) + 2*dim(E+) = 6435.
6. Stream the exact integer matrix M = D_COMMON * (H_C|_{S_z=+1/2} - LOWER*I)
   row-by-row in a single pass directly into the three exact integer symmetric
   projected matrices A_b = V_b^T M V_b (verifying exact symmetry of every A_b).
7. For each block A_b, compute an untrusted floating-point Cholesky witness
   L_f of A_b - eps*I, round to an exact integer lower-triangular matrix L
   scaled by S_L = 2^L_SHIFT, and verify in 100% EXACT Python integer arithmetic
   (math.sumprod) that the residual E = S_L^2 * A_b - L * L^T is diagonally
   dominant (E_{ii} >= sum_{j != i} |E_{ij}| for every i). By Gershgorin's
   circle theorem, E >= 0; since L * L^T >= 0 identically, A_b >= 0 on all
   blocks, proving H_C - LOWER * I >= 0 with zero floating-point error.
8. Upper bound: tile the periodic L x L torus (for any L divisible by 12) with
   disjoint copies of the open 3 x 4 parallelogram (12 sites, 23 NN bonds)
   carrying independently SU(2)-averaged copies of a nonzero state |psi> in
   S_z = 0 (dim = 924). Inter-cluster bonds vanish identically by SU(2)
   invariance (tr(rho S_i) = 0), and an exact integer Rayleigh quotient check
   proves e_0 <= <psi|H_{3x4}|psi> / (12 <psi|psi>) <= UPPER.
"""

from collections import defaultdict
from fractions import Fraction
import json
import math
import sys
import time

LOWER = Fraction(-5860, 10000)
UPPER = Fraction(-4726, 10000)

SCALE = 10000
# 83 exact integer numerators (divided by SCALE): 5 nn + 9 g2 + 69 g4 (d2 <= 3).
TH_INT = (
    -2095, -972, 3029, 3078, 3078, -555, 545, 150, -300, -720, -1069, -334,
    1316, -523, 379, -1258, -325, 802, 1554, -260, 508, 498, 738, -577,
    -2634, 881, -493, -156, 150, -349, -11, -200, 932, 249, -1267, 96,
    264, -255, 407, 496, 302, 1984, -349, -2679, 114, 205, -148, -516,
    85, 738, 233, -178, 425, -11, 201, -535, 805, -270, 490, -150,
    1282, 411, -839, 657, 665, -486, 745, -1195, 285, -764, 690, -94,
    -295, -88, -430, 317, 171, 475, -522, -496, 622, -1335, 856,
)

# D_COMMON clears SCALE=10000, orbit averages (lcm(3,6)=6), baseline 1/10, and 4-spin 1/16.
D_COMMON = 16 * 6 * SCALE  # 960,000
L_SHIFT = 28
S_L = 1 << L_SHIFT
S_L2 = S_L * S_L

DIRS = ((1, 0), (0, 1), (1, -1))
TRI15 = tuple(sorted(
    (x, y) for x in range(-3, 4) for y in range(-3, 4)
    if x >= -1 and y >= -1 and (1 - x - y) >= -1
))
N = 15
K_UP = 8  # S_z = +1/2: 8 up, 7 down


def rot120(x, y):
    return (1 - x - y, x)


def refl(x, y):
    return (y, x)


def make_d3():
    fns = []
    for r in range(3):
        for f in range(2):
            def mk(rr, ff):
                def fn(p):
                    x, y = p
                    if ff:
                        x, y = refl(x, y)
                    for _ in range(rr):
                        x, y = rot120(x, y)
                    return (x, y)
                return fn
            fns.append(mk(r, f))
    return fns


D3 = make_d3()


def pd2(pts, i, j):
    dx = pts[j][0] - pts[i][0]
    dy = pts[j][1] - pts[i][1]
    return dx * dx + dy * dy + dx * dy


def canon_pairs_trans(pts, pairs):
    mx, my = min(pts[a] for e in pairs for a in e)
    return tuple(sorted(
        tuple(sorted(((pts[a][0] - mx, pts[a][1] - my), (pts[b][0] - mx, pts[b][1] - my))))
        for a, b in pairs
    ))


def canon_pairs_g_trans(pts, pairs):
    best = None
    for fn in D3:
        tp = tuple((fn(pts[a]), fn(pts[b])) for a, b in pairs)
        mx, my = min(p for e in tp for p in e)
        ep = tuple(sorted(
            tuple(sorted(((p[0] - mx, p[1] - my), (q[0] - mx, q[1] - my))))
            for p, q in tp
        ))
        if best is None or ep < best:
            best = ep
    return best


def canon_pairs_g_loc(pts, pairs):
    best = None
    for fn in D3:
        ep = tuple(sorted(
            tuple(sorted((fn(pts[a]), fn(pts[b]))))
            for a, b in pairs
        ))
        if best is None or ep < best:
            best = ep
    return best


def build_and_verify_operator_terms():
    """Construct exact rational 2-spin and 4-spin terms of H_C on tri15 and verify
    the exact translation-sum identity sum_R T_R(H_C) = H_L on every L x L torus
    with L >= 9, plus exact D_3 invariance."""
    assert len(TRI15) == N
    idx = {p: i for i, p in enumerate(TRI15)}
    pset = set(TRI15)
    for fn in D3:
        assert {fn(p) for p in TRI15} == pset

    # Verify coordinate diameter <= 4 so L >= 9 avoids all wraparound collisions.
    for i in range(N):
        for j in range(N):
            dx = abs(TRI15[i][0] - TRI15[j][0])
            dy = abs(TRI15[i][1] - TRI15[j][1])
            dz = abs((TRI15[i][0] + TRI15[i][1]) - (TRI15[j][0] + TRI15[j][1]))
            assert max(dx, dy, dz) <= 4

    nn_orbs = defaultdict(list)
    nn_set = set()
    for i, (x, y) in enumerate(TRI15):
        for dx, dy in DIRS:
            if (x + dx, y + dy) in idx:
                j = idx[(x + dx, y + dy)]
                e = (min(i, j), max(i, j))
                nn_set.add(e)
                nn_orbs[canon_pairs_g_loc(TRI15, (e,))].append((e,))

    assert len(nn_set) == 30
    olist = sorted(nn_orbs.keys())
    specs2 = []
    ref_nn = nn_orbs[olist[0]]
    for loc in olist[1:]:
        specs2.append((nn_orbs[loc], ref_nn))

    # Non-NN 2-spin specs
    by_sh2 = defaultdict(lambda: defaultdict(list))
    for i in range(N):
        for j in range(i + 1, N):
            if (i, j) in nn_set:
                continue
            ps = ((i, j),)
            by_sh2[canon_pairs_g_trans(TRI15, ps)][canon_pairs_g_loc(TRI15, ps)].append(ps)
    for sh, ldict in sorted(by_sh2.items()):
        if len(ldict) < 2:
            continue
        llist = sorted(ldict.keys())
        ref = ldict[llist[0]]
        for loc in llist[1:]:
            cur = ldict[loc]
            chk = defaultdict(int)
            for ps in cur:
                chk[canon_pairs_trans(TRI15, ps)] += len(ref)
            for ps in ref:
                chk[canon_pairs_trans(TRI15, ps)] -= len(cur)
            if all(v == 0 for v in chk.values()):
                specs2.append((cur, ref))

    # 4-spin disjoint-pair specs with pair squared distances in {1, 3}
    cand4 = [(i, j) for i in range(N) for j in range(i + 1, N) if pd2(TRI15, i, j) in (1, 3)]
    by_sh4 = defaultdict(lambda: defaultdict(list))
    for a in range(len(cand4)):
        s1 = (1 << cand4[a][0]) | (1 << cand4[a][1])
        for b in range(a + 1, len(cand4)):
            if s1 & ((1 << cand4[b][0]) | (1 << cand4[b][1])):
                continue
            ps = (cand4[a], cand4[b])
            by_sh4[canon_pairs_g_trans(TRI15, ps)][canon_pairs_g_loc(TRI15, ps)].append(ps)
    specs4 = []
    for sh, ldict in sorted(by_sh4.items()):
        if len(ldict) < 2:
            continue
        llist = sorted(ldict.keys())
        ref = ldict[llist[0]]
        for loc in llist[1:]:
            cur = ldict[loc]
            chk = defaultdict(int)
            for ps in cur:
                chk[canon_pairs_trans(TRI15, ps)] += len(ref)
            for ps in ref:
                chk[canon_pairs_trans(TRI15, ps)] -= len(cur)
            if all(v == 0 for v in chk.values()):
                specs4.append((cur, ref))

    assert len(specs2) == 14 and len(specs4) == 69
    assert len(TH_INT) == len(specs2) + len(specs4)

    # Assemble exact rational coefficients
    c2 = defaultdict(Fraction)
    for e in sorted(nn_set):
        c2[e] += Fraction(1, 10)
    for k, (cur, ref) in enumerate(specs2):
        th = Fraction(TH_INT[k], SCALE)
        for (e,) in cur:
            c2[e] += th / len(cur)
        for (e,) in ref:
            c2[e] -= th / len(ref)

    c4 = defaultdict(Fraction)
    off = len(specs2)
    for k, (cur, ref) in enumerate(specs4):
        th = Fraction(TH_INT[off + k], SCALE)
        for e1, e2 in cur:
            key = tuple(sorted((tuple(sorted(e1)), tuple(sorted(e2)))))
            c4[key] += th / len(cur)
        for e1, e2 in ref:
            key = tuple(sorted((tuple(sorted(e1)), tuple(sorted(e2)))))
            c4[key] -= th / len(ref)

    c2 = {k: v for k, v in c2.items() if v != 0}
    c4 = {k: v for k, v in c4.items() if v != 0}

    # --- EXACT TRANSLATION-SUM VERIFICATION ---
    vec_sum = defaultdict(Fraction)
    for (i, j), w in c2.items():
        dx = TRI15[j][0] - TRI15[i][0]
        dy = TRI15[j][1] - TRI15[i][1]
        if (dx, dy) < (0, 0):
            dx, dy = -dx, -dy
        vec_sum[(dx, dy)] += w
    for d in DIRS:
        assert vec_sum.pop(d) == 1, f"NN direction {d} does not sum to 1"
    for v, s in vec_sum.items():
        assert s == 0, f"Non-NN vector {v} has nonzero sum {s}"

    m4_sum = defaultdict(Fraction)
    for (e1, e2), w in c4.items():
        assert len({e1[0], e1[1], e2[0], e2[1]}) == 4
        m4_sum[canon_pairs_trans(TRI15, (e1, e2))] += w
    for m, s in m4_sum.items():
        assert s == 0, f"4-spin motif {m} has nonzero sum {s}"

    # Scale to exact integers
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
    shift_q = (-LOWER) * D_COMMON
    assert shift_q.denominator == 1
    shift_int = shift_q.numerator

    # Verify exact D_3 invariance of c2_int and c4_int (guarantees [M, R] = [M, S] = 0).
    for fn in D3:
        p_map = [idx[fn(p)] for p in TRI15]
        for (i, j), val in c2_int.items():
            ni, nj = p_map[i], p_map[j]
            assert c2_int[(min(ni, nj), max(ni, nj))] == val
        for (e1, e2), val in c4_int.items():
            ne1 = tuple(sorted((p_map[e1[0]], p_map[e1[1]])))
            ne2 = tuple(sorted((p_map[e2[0]], p_map[e2[1]])))
            assert c4_int[tuple(sorted((ne1, ne2)))] == val

    return c2_int, c4_int, shift_int


def build_d3_permutations(basis, bidx):
    idx = {p: i for i, p in enumerate(TRI15)}
    perms = {}
    for r in range(3):
        for f in range(2):
            fn = D3[2 * r + f]
            smap = [idx[fn(p)] for p in TRI15]
            parr = [0] * len(basis)
            for mi, m in enumerate(basis):
                nm = 0
                for s in range(N):
                    if (m >> s) & 1:
                        nm |= (1 << smap[s])
                parr[mi] = bidx[nm]
            perms[(r, f)] = parr
    R = perms[(1, 0)]
    R2 = perms[(2, 0)]
    S = perms[(0, 1)]
    ident = list(range(len(basis)))
    assert [R[R[R[x]]] for x in ident] == ident
    assert [S[S[x]] for x in ident] == ident
    assert [S[R[S[x]]] for x in ident] == R2
    return perms


def build_d3_block_basis(basis, perms, blk_name):
    """Build exact integer basis vectors for D_3 irreps A1, A2, E+."""
    dim = len(basis)
    s_sgn = 1 if blk_name in ("A1", "E+") else -1
    is_e = blk_name == "E+"
    R1 = perms[(1, 0)]
    R2 = perms[(2, 0)]
    S = perms[(0, 1)]
    p_list = [perms[(r, f)] for r in range(3) for f in range(2)]

    seen = [False] * dim
    orbits = []
    for i in range(dim):
        if seen[i]:
            continue
        orb = sorted({p[i] for p in p_list})
        for j in orb:
            seen[j] = True
        orbits.append(orb)

    def project(st0):
        d = defaultdict(int)
        for st, w in ((st0, 1), (S[st0], s_sgn)):
            if is_e:
                d[st] += 2 * w
                d[R1[st]] -= w
                d[R2[st]] -= w
            else:
                d[st] += w
                d[R1[st]] += w
                d[R2[st]] += w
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
        for k, v in vec.items():
            assert vec.get(S[k], 0) == s_sgn * v
        if is_e:
            keys = set(vec) | {R1[k] for k in vec} | {R2[k] for k in vec}
            for k in keys:
                assert vec.get(k, 0) + vec.get(R1[k], 0) + vec.get(R2[k], 0) == 0
        else:
            for k, v in vec.items():
                assert vec.get(R1[k], 0) == v

    vecs = []
    for orb in orbits:
        chosen = []
        for st0 in orb:
            v = project(st0)
            if v is None:
                continue
            if not chosen:
                verify_irrep(v)
                chosen.append(v)
            else:
                a = dot_sp(chosen[0], chosen[0])
                b = dot_sp(chosen[0], v)
                c = dot_sp(v, v)
                if a * c - b * b > 0:
                    verify_irrep(v)
                    chosen.append(v)
                    break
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


def stream_project_blocks(basis, bidx, c2_int, c4_int, shift_int, blk_vecs_list):
    """Stream exact integer operator M = D_COMMON * (H_C - LOWER*I) row-by-row
    directly into A_b = V_b^T M V_b for all blocks in a single pass (~50 MB RAM)."""
    dim = len(basis)
    nb = len(blk_vecs_list)
    b_to_v = []
    As = []
    for vecs in blk_vecs_list:
        d = len(vecs)
        As.append([[0] * d for _ in range(d)])
        mp = [[] for _ in range(dim)]
        for j, v in enumerate(vecs):
            for bi, val in v.items():
                mp[bi].append((j, val))
        b_to_v.append([tuple(x) for x in mp])

    c2_items = [(1 << i, 1 << j, v, 2 * v) for (i, j), v in c2_int.items()]
    c4_items = [
        (1 << e1[0], 1 << e1[1], 1 << e2[0], 1 << e2[1], v, 2 * v, 4 * v)
        for (e1, e2), v in c4_int.items()
    ]

    for c, m in enumerate(basis):
        # Compute sparse column M[:, c]
        mv = defaultdict(int)
        diag = shift_int
        for bi, bj, v, v2 in c2_items:
            if ((m & bi) != 0) == ((m & bj) != 0):
                diag += v
            else:
                diag -= v
                mv[bidx[m ^ bi ^ bj]] += v2
        for b1, b2, b3, b4, v, v2, v4 in c4_items:
            s12 = ((m & b1) != 0) == ((m & b2) != 0)
            s34 = ((m & b3) != 0) == ((m & b4) != 0)
            d1 = 1 if s12 else -1
            d2 = 1 if s34 else -1
            diag += d1 * d2 * v
            if not s12:
                m1 = m ^ b1 ^ b2
                mv[bidx[m1]] += v2 * d2
                if not s34:
                    mv[bidx[m1 ^ b3 ^ b4]] += v4
            if not s34:
                mv[bidx[m ^ b3 ^ b4]] += v2 * d1
        if diag:
            mv[c] += diag

        # Accumulate into each block A_b (both triangles, then verify exact symmetry).
        mv_items = [(r, val) for r, val in mv.items() if val]
        for b in range(nb):
            col_hits = b_to_v[b][c]
            if not col_hits:
                continue
            Ab = As[b]
            mp_b = b_to_v[b]
            for r, val in mv_items:
                row_hits = mp_b[r]
                if not row_hits:
                    continue
                for j, vj in col_hits:
                    vv = val * vj
                    for i, vi in row_hits:
                        Ab[i][j] += vi * vv

    for b, Ab in enumerate(As):
        d = len(Ab)
        for i in range(d):
            row_i = Ab[i]
            for j in range(i):
                assert row_i[j] == Ab[j][i], f"Block {b} asymmetric at ({i},{j})!"
    return As


def float_cholesky(A_int, eps_diag):
    """Untrusted floating-point witness generator for L L^T ~ A_int - eps*I."""
    d = len(A_int)
    L_off = []
    L_diag = [0.0] * d
    sumprod = math.sumprod
    sqrt = math.sqrt
    for i in range(d):
        ai = A_int[i]
        row_i = [0.0] * i
        for j in range(i):
            s = ai[j] - sumprod(row_i[:j], L_off[j])
            row_i[j] = s / L_diag[j]
        val = (ai[i] - eps_diag) - sumprod(row_i, row_i)
        if val <= 0.0:
            return None
        L_diag[i] = sqrt(val)
        L_off.append(row_i)
    return [L_off[i] + [L_diag[i]] for i in range(d)]


def certify_block_psd(blk_name, A_int):
    """100% exact Python integer PSD proof via rounded Cholesky witness + Gershgorin."""
    d = len(A_int)
    min_diag = min(A_int[i][i] for i in range(d))
    assert min_diag > 0, f"Block {blk_name} has non-positive diagonal {min_diag}"
    tc = time.time()
    eps = max(1.0, float(min_diag) * 1e-4)
    L_f = None
    for _ in range(30):
        L_f = float_cholesky(A_int, eps)
        if L_f is not None:
            break
        eps *= 0.5
    if L_f is None:
        raise AssertionError(f"Could not find Cholesky witness for block {blk_name}")
    dt_chol = time.time() - tc

    tg = time.time()
    sumprod = math.sumprod
    L_int = [[round(x * S_L) for x in row] for row in L_f]
    diag_E = [0] * d
    off_abs_sum = [0] * d
    for i in range(d):
        li = L_int[i]
        ai = A_int[i]
        diag_E[i] = S_L2 * ai[i] - sumprod(li, li)
        for j in range(i):
            e_ij = S_L2 * ai[j] - sumprod(li[:j + 1], L_int[j])
            ae = -e_ij if e_ij < 0 else e_ij
            off_abs_sum[i] += ae
            off_abs_sum[j] += ae
    min_margin = min(diag_E[i] - off_abs_sum[i] for i in range(d))
    assert min_margin >= 0, f"Block {blk_name} failed Gershgorin check (min_margin={min_margin})"
    dt_g = time.time() - tg
    print(f"    [{blk_name}] chol={dt_chol:.2f}s, exact_gersh={dt_g:.2f}s", file=sys.stderr)
    return min_margin


def verify_upper_bound():
    """Exact rational upper bound from tiling the periodic L x L torus (12 | L)
    with disjoint copies of the open 3 x 4 parallelogram (12 sites, 23 NN bonds)
    carrying independently SU(2)-averaged copies of a nonzero integer vector in
    S_z = 0 (dim = 924). Inter-tile bonds vanish identically by SU(2) invariance."""
    pts = [(x, y) for x in range(3) for y in range(4)]
    idx = {p: i for i, p in enumerate(pts)}
    edges = [
        (i, idx[(x + dx, y + dy)])
        for i, (x, y) in enumerate(pts)
        for dx, dy in DIRS
        if (x + dx, y + dy) in idx
    ]
    assert len(edges) == 23
    basis = [m for m in range(1 << 12) if m.bit_count() == 6]
    bidx = {m: i for i, m in enumerate(basis)}
    dim = len(basis)
    assert dim == 924
    ebits = [(1 << i, 1 << j) for i, j in edges]

    def apply_4H(v):
        out = [0] * dim
        for r, m in enumerate(basis):
            vr = v[r]
            if not vr:
                continue
            diag = 0
            for bi, bj in ebits:
                if ((m & bi) != 0) == ((m & bj) != 0):
                    diag += 1
                else:
                    diag -= 1
                    out[bidx[m ^ bi ^ bj]] += 2 * vr
            out[r] += diag * vr
        return out

    # Power iteration solely to construct an untrusted witness vector |psi>.
    v = [1.0 if sum((((m >> i) & 1) * 2 - 1) * ((x - y) % 3 - 1) for i, (x, y) in enumerate(pts)) == 0 else 0.1
         for m in basis]
    for _ in range(160):
        hv = apply_4H(v)
        nv = [40.0 * v[i] - hv[i] for i in range(dim)]
        nrm = math.sqrt(math.sumprod(nv, nv))
        v = [x / nrm for x in nv]
    vi = [round(x * 10000) for x in v]
    norm2 = math.sumprod(vi, vi)
    assert norm2 > 0
    num = math.sumprod(vi, apply_4H(vi))
    # Exact check: num / (4 * 12 * norm2) <= UPPER
    assert num * UPPER.denominator <= UPPER.numerator * (4 * 12 * norm2)
    return Fraction(num, 4 * 12 * norm2)


def main():
    t0 = time.time()
    q_up = verify_upper_bound()
    print(f"Upper bound certified (rhomb12 SU(2)-avg tiling): {float(q_up):.6f} <= {UPPER} ({time.time()-t0:.2f}s)", file=sys.stderr)

    c2_int, c4_int, shift_int = build_and_verify_operator_terms()
    print(f"Verified exact translation-sum identity on tri15: {len(c2_int)} 2-spin + {len(c4_int)} 4-spin terms ({time.time()-t0:.2f}s)", file=sys.stderr)

    basis = [m for m in range(1 << N) if m.bit_count() == K_UP]
    bidx = {m: i for i, m in enumerate(basis)}
    assert len(basis) == 6435

    perms = build_d3_permutations(basis, bidx)
    blk_meta = (("A1", 1), ("A2", 1), ("E+", 2))
    blk_vecs = [build_d3_block_basis(basis, perms, name) for name, _ in blk_meta]
    total_dim = sum(mult * len(v) for (_, mult), v in zip(blk_meta, blk_vecs))
    assert total_dim == 6435, f"Dimension mismatch: {total_dim} != 6435"
    print(f"Built exact integer D_3 bases {[len(v) for v in blk_vecs]} (total={total_dim}) ({time.time()-t0:.2f}s)", file=sys.stderr)

    As = stream_project_blocks(basis, bidx, c2_int, c4_int, shift_int, blk_vecs)
    print(f"Stream-projected exact integer matrices A_b ({time.time()-t0:.2f}s)", file=sys.stderr)

    for (name, mult), A_int in zip(blk_meta, As):
        tb = time.time()
        margin = certify_block_psd(name, A_int)
        print(f"  block {name:2s} (mult {mult}): dim={len(A_int):4d}, PSD CERTIFIED (min Gershgorin margin = {margin:.3e}, {time.time()-tb:.2f}s)", file=sys.stderr)

    print(f"Certified interval: [{LOWER}, {UPPER}] = [{float(LOWER):.6f}, {float(UPPER):.6f}] (total {time.time()-t0:.2f}s)", file=sys.stderr)
    print(json.dumps({"interval": [f"{LOWER.numerator}/{LOWER.denominator}", f"{UPPER.numerator}/{UPPER.denominator}"]}))


if __name__ == "__main__":
    main()
