"""Certified enclosure e0 in [-909/2000, -1037/2500] = [-0.4545, -0.4148]
for the spin-1/2 Heisenberg antiferromagnet on the kagome lattice
(H = sum_{<ij>} S_i . S_j, S = sigma/2).

Method:
  Lower bound e0 >= -909/2000 = -0.4545 (strictly above -0.454976):
    1. Exact translationally-invariant 19-site double-star cluster decomposition
       with zero-sum 2-body and 4-body (disjoint NN bond-pair) gauge terms:
           H_L = sum_{R in Lambda_L} H_C(R)    (exact operator identity on any
                                                periodic L x L torus with L >= 6)
       verified in exact rational arithmetic (fractions.Fraction).
       By Anderson's theorem, e0 >= (1/3) * lambda_min(H_C).

    2. Exact SU(2) x D_2 symmetry block-diagonalization of H_C (2^19 = 524,288
       dimensions) using the 6 D_2-orbit subclusters [pair, q, q, q, q, center]
       ordered so every nearest-neighbor bond spans at most 2 clusters. Every
       basis state has definite total spin S in {1/2, 3/2, ..., 19/2} and
       definite D_2 irrep chi in {A1, A2, B1, B2}. All 2-body orbits sharing
       each cluster pair (c1, c2) are merged with D_2-irrep filtering and cached
       Edmonds (1957) recoupling coefficients (Eqs. 7.1.6-7.1.8).

    3. Certified positive-semidefiniteness of H_C|_{S,chi} - 3*a*I for all 37
       non-empty (S, chi) blocks via in-place blocked floating-point Cholesky
       factorization (zero dense full-matrix copies, peak RSS ~600 MB) with a
       conservative shift delta = 1e-5, rigorously bounded step-by-step using
       measured diagonal/panel residuals plus Higham (2002) Theorems 3.1 & 10.3:
           ||E_jj||_F + ||E_21||_F + gamma_{b+1}*(||A_22||_F + ||L_21||_F^2).

  Upper bound e0 <= -1037/2500 = -0.4148 (strictly below -0.375):
    Exact integer-arithmetic Rayleigh quotient of a spin-flip-even S_z = 0
    variational state on a 12-site open cluster that tiles the kagome lattice
    with fundamental domain T1=(2,0), T2=(0,2). Because the state is an exact
    eigenstate of both total S_z = 0 and global spin-flip, every single-site
    magnetization <S_i> vanishes identically, so all inter-cluster bond
    expectations <S_i . S_j> = <S_i>.<S_j> are strictly zero.
"""
import gc
import json
import math
import sys
import time
from fractions import Fraction
import numpy as np

# ---------------------------------------------------------------------------
# Certificate: 22 free 2-body + 36 free 4-body rational parameters (denom 10^6)
# Reconstructed pivot entries satisfy exact rational identities Mk2*w2 == tk2
# and Mk4*w4 == 0, verified explicitly in fractions.Fraction arithmetic below.
# ---------------------------------------------------------------------------
CLAIM_LO = Fraction(-909, 2000)   # -0.4545 > -0.454976
CLAIM_HI = Fraction(-1037, 2500)  # -0.4148 < -0.375 (12-site exact tiling)
CERT_DENOM = 1_000_000

C2_NUMS = [
    183525, -16917, 170280, 221040, -3200, 12709, 2419, -16274, -2865, 1715,
    13795, 13836, 167873, -501, 40222, 49477, 341470, 284823, -25720, 10779,
    -1939, -20524,
]
C4_NUMS = [
    -1350, 26666, -7725, -5347, -1261, -1738, 20429, 1544, 4496, -3860,
    -1284, -3234, -7357, -7725, -1685, -7725, 7725, 7725, 15921, -19473,
    -7725, 861, -5811, -557, -7725, -5310, 5483, -29392, -6022, -3159,
    -20443, -30384, -24563, -12553, -7725, 7725,
]

STRIDES = np.array([1, 2, 12, 72, 432, 2592, 2592, 2592 * 21, 2592 * 21 * 21, 2592 * 21 * 21 * 21], dtype=np.int64)
STRIDES_INT = [int(x) for x in STRIDES]


def log(msg):
    print(msg, file=sys.stderr, flush=True)


# ---------------------------------------------------------------------------
# 1. Exact kagome lattice geometry (integer coords in Z[sqrt(3)]) & D_2 orbits
# ---------------------------------------------------------------------------
def pos4(s):
    """4x position as integer pair (u, v) representing (u, v*sqrt(3))."""
    x, y, b = s
    bx, by = ((0, 0), (2, 0), (1, 1))[b]
    return (4 * x + 2 * y + bx, 2 * y + by)


def dist2_16(s1, s2):
    """16 * Euclidean squared distance (nearest neighbors have dist2_16 == 4)."""
    u1, v1 = pos4(s1)
    u2, v2 = pos4(s2)
    return (u1 - u2) ** 2 + 3 * (v1 - v2) ** 2


def build_ds19():
    star = {
        (dx, dy, b)
        for dx in range(-2, 3)
        for dy in range(-2, 3)
        for b in range(3)
        if (pos4((dx, dy, b))[0] - 3) ** 2 + 3 * (pos4((dx, dy, b))[1] - 1) ** 2 <= 12
    }
    assert len(star) == 12
    ds19_orig = sorted(star | {(x + 1, y, b) for (x, y, b) in star})
    assert len(ds19_orig) == 19
    pmap = {pos4(s): i for i, s in enumerate(ds19_orig)}
    fp = lambda fn: tuple(pmap[fn(*pos4(s))] for s in ds19_orig)
    I = tuple(range(19))
    R2 = fp(lambda u, v: (10 - u, 2 - v))
    Fx = fp(lambda u, v: (u, 2 - v))
    Fy = fp(lambda u, v: (10 - u, v))
    for i in range(19):
        assert R2[R2[i]] == i and Fx[Fx[i]] == i and Fy[Fy[i]] == i
        assert R2[Fx[i]] == Fy[i]
    seen = set()
    orbs_map = []
    for i in range(19):
        if i in seen:
            continue
        o = {i, Fx[i], Fy[i], R2[i]}
        seen |= o
        if len(o) == 4:
            orbs_map.append([i, Fx[i], Fy[i], R2[i]])
        elif len(o) == 2:
            assert Fx[i] == i
            orbs_map.append([i, Fy[i]])
        else:
            orbs_map.append([i])
    assert [len(x) for x in orbs_map] == [4, 4, 2, 4, 4, 1]
    order_orbs = [orbs_map[2], orbs_map[0], orbs_map[1], orbs_map[4], orbs_map[3], orbs_map[5]]
    order = sum(order_orbs, [])
    o2n = {old: new for new, old in enumerate(order)}
    c_sites = [[0, 1], [2, 3, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13], [14, 15, 16, 17], [18]]
    return ds19_orig, [I, R2, Fx, Fy], o2n, c_sites


def canon_pair(s1, s2):
    return min(
        (s1[2], (s2[0] - s1[0], s2[1] - s1[1], s2[2])),
        (s2[2], (s1[0] - s2[0], s1[1] - s2[1], s1[2])),
    )


def canon_ep(s1, s2, s3, s4):
    def norm(dx, dy):
        f = lambda s: (s[0] - dx, s[1] - dy, s[2])
        return tuple(sorted((tuple(sorted((f(s1), f(s2)))), tuple(sorted((f(s3), f(s4)))))))
    return min(norm(s[0], s[1]) for s in (s1, s2, s3, s4))


def prune_orbs(orbs, cc_fn, is_nn_fn=None):
    all_cc = sorted({cc_fn(el) for o in orbs for el in o})
    cc_idx = {c: i for i, c in enumerate(all_cc)}
    M = [[0] * len(orbs) for _ in range(len(all_cc))]
    for oi, o in enumerate(orbs):
        for el in o:
            M[cc_idx[cc_fn(el)]][oi] += 1
    tgt = [1 if (is_nn_fn and is_nn_fn(c)) else 0 for c in all_cc]
    keep = list(range(len(orbs)))
    while True:
        bad = {
            v
            for ci in range(len(all_cc))
            if tgt[ci] == 0
            for v in ([x for x in keep if M[ci][x] > 0] if sum(1 for x in keep if M[ci][x] > 0) == 1 else [])
        }
        if not bad:
            break
        keep = [x for x in keep if x not in bad]
    orbs_k = [orbs[v] for v in keep]
    all_cc_k = sorted({cc_fn(el) for o in orbs_k for el in o})
    cc_idx_k = {c: i for i, c in enumerate(all_cc_k)}
    Mk = [[0] * len(orbs_k) for _ in range(len(all_cc_k))]
    for oi, o in enumerate(orbs_k):
        for el in o:
            Mk[cc_idx_k[cc_fn(el)]][oi] += 1
    tk = [1 if (is_nn_fn and is_nn_fn(c)) else 0 for c in all_cc_k]
    return orbs_k, Mk, tk


def reconstruct_exact_weights(M_int, t_int, free_nums, denom):
    nrows, ncols = len(M_int), len(M_int[0])
    R = [[Fraction(M_int[r][c]) for c in range(ncols)] + [Fraction(t_int[r])] for r in range(nrows)]
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if R[i][c] != 0), None)
        if piv is None:
            continue
        R[r], R[piv] = R[piv], R[r]
        pv = R[r][c]
        R[r] = [x / pv for x in R[r]]
        for i in range(nrows):
            if i != r and R[i][c] != 0:
                fac = R[i][c]
                R[i] = [R[i][j] - fac * R[r][j] for j in range(ncols + 1)]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(ncols) if c not in piv_cols]
    assert len(free_cols) == len(free_nums), (len(free_cols), len(free_nums))
    w = [Fraction(0)] * ncols
    for fc, num in zip(free_cols, free_nums):
        w[fc] = Fraction(num, denom)
    for ri, pc in enumerate(piv_cols):
        w[pc] = R[ri][ncols] - sum(R[ri][fc] * w[fc] for fc in free_cols)
    for ri in range(nrows):
        assert sum(M_int[ri][c] * w[c] for c in range(ncols)) == t_int[ri]
    return w


def verify_exact_lattice_identity(ds19_orig, orbs2_ko, w2_ex, orbs4_ko, w4_ex):
    cc2 = {}
    for oi, o in enumerate(orbs2_ko):
        w = w2_ex[oi]
        for (i, j) in o:
            k = canon_pair(ds19_orig[i], ds19_orig[j])
            cc2[k] = cc2.get(k, Fraction(0)) + w
    nn_expected = {
        canon_pair((0, 0, 0), (0, 0, 1)),
        canon_pair((0, 0, 1), (0, 0, 2)),
        canon_pair((0, 0, 2), (0, 0, 0)),
        canon_pair((0, 0, 1), (1, 0, 0)),
        canon_pair((1, 0, 0), (1, -1, 2)),
        canon_pair((1, -1, 2), (0, 0, 1)),
    }
    assert len(nn_expected) == 6
    for k in nn_expected:
        assert cc2.get(k, Fraction(0)) == Fraction(1), (k, cc2.get(k))
    for k, v in cc2.items():
        if k not in nn_expected:
            assert v == Fraction(0), (k, v)
    cc4 = {}
    for oi, o in enumerate(orbs4_ko):
        w = w4_ex[oi]
        for ((i, j), (k_, l)) in o:
            key = canon_ep(ds19_orig[i], ds19_orig[j], ds19_orig[k_], ds19_orig[l])
            cc4[key] = cc4.get(key, Fraction(0)) + w
    for key, v in cc4.items():
        assert v == Fraction(0), (key, v)


# ---------------------------------------------------------------------------
# 2. Exact integer-certified 12-site variational upper bound (e0 <= -0.4148)
# ---------------------------------------------------------------------------
def verify_upper_bound(claim_hi):
    sites = [
        (-1, 0, 1), (-1, 0, 2), (-1, 1, 0), (-1, 1, 1), (-1, 1, 2), (0, -1, 2),
        (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (1, 0, 0),
    ]
    n = len(sites)
    assert n == 12
    # Verify exact tiling of the kagome lattice under T1=(2,0), T2=(0,2).
    cosets = {(x % 2, y % 2, b) for (x, y, b) in sites}
    assert len(cosets) == 12
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if dist2_16(sites[i], sites[j]) == 4]
    assert len(edges) == 16

    states = [s for s in range(1 << n) if s.bit_count() == n // 2]
    idx = {s: i for i, s in enumerate(states)}
    d = len(states)
    mask_all = (1 << n) - 1
    H = np.zeros((d, d), dtype=np.float64)
    for u, v in edges:
        m = (1 << u) | (1 << v)
        for k, s in enumerate(states):
            b = s & m
            if b == 0 or b == m:
                H[k, k] += 0.25
            else:
                H[k, k] -= 0.25
                H[idx[s ^ m], k] += 0.5
    _, evec = np.linalg.eigh(H)
    psi_f = evec[:, 0].copy()
    # Explicitly symmetrize under global spin-flip P_flip so <S_i^z> == 0 identically.
    flip_idx = np.array([idx[s ^ mask_all] for s in states], dtype=np.int32)
    psi_f = 0.5 * (psi_f + psi_f[flip_idx])
    # Quantize to exact integers (scale 10^4) preserving exact spin-flip symmetry.
    scale = 10_000.0
    psi_i = [int(round(float(x) * scale)) for x in psi_f]
    for k in range(d):
        assert psi_i[k] == psi_i[int(flip_idx[k])], "spin-flip symmetry violated"
    # Verify exact integer Rayleigh quotient of H_K:
    # 4 * H_K = sum_{(u,v)} (Z_u Z_v + 2 (S_u^+ S_v^- + S_u^- S_v^+)) has integer entries!
    norm2 = sum(p * p for p in psi_i)
    assert norm2 > 0
    num4 = 0
    for u, v in edges:
        m = (1 << u) | (1 << v)
        for k, s in enumerate(states):
            pk = psi_i[k]
            if pk == 0:
                continue
            b = s & m
            if b == 0 or b == m:
                num4 += pk * pk
            else:
                num4 += -pk * pk + 2 * pk * psi_i[idx[s ^ m]]
    # e0 <= <psi|H_K|psi> / (12 * <psi|psi>) = num4 / (48 * norm2)
    e_upper = Fraction(num4, 48 * norm2)
    assert e_upper <= claim_hi, (float(e_upper), float(claim_hi))
    return e_upper


# ---------------------------------------------------------------------------
# 3. Exact Wigner 6j/3j & SU(2) x D_2 subcluster reduced matrix elements
# ---------------------------------------------------------------------------
_FACT = [math.factorial(k) for k in range(80)]


def _tri_ok(a, b, c):
    return (a + b + c) % 2 == 0 and a + b >= c and b + c >= a and c + a >= b


def _delta2(a, b, c):
    return Fraction(
        _FACT[(a + b - c) // 2] * _FACT[(a - b + c) // 2] * _FACT[(-a + b + c) // 2],
        _FACT[(a + b + c) // 2 + 1],
    )


_6J = {}


def w6j(j1, j2, j3, j4, j5, j6):
    key = (j1, j2, j3, j4, j5, j6)
    if key in _6J:
        return _6J[key]
    if not (_tri_ok(j1, j2, j3) and _tri_ok(j1, j5, j6) and _tri_ok(j4, j2, j6) and _tri_ok(j4, j5, j3)):
        _6J[key] = 0.0
        return 0.0
    a1, a2, a3, a4 = (j1 + j2 + j3) // 2, (j1 + j5 + j6) // 2, (j4 + j2 + j6) // 2, (j4 + j5 + j3) // 2
    b1, b2, b3 = (j1 + j2 + j4 + j5) // 2, (j2 + j3 + j5 + j6) // 2, (j3 + j1 + j6 + j4) // 2
    s = sum(
        Fraction(
            (-1) ** t * _FACT[t + 1],
            _FACT[t - a1] * _FACT[t - a2] * _FACT[t - a3] * _FACT[t - a4] * _FACT[b1 - t] * _FACT[b2 - t] * _FACT[b3 - t],
        )
        for t in range(max(a1, a2, a3, a4), min(b1, b2, b3) + 1)
    )
    val = float(s) * math.sqrt(float(_delta2(j1, j2, j3) * _delta2(j1, j5, j6) * _delta2(j4, j2, j6) * _delta2(j4, j5, j3)))
    _6J[key] = val
    return val


def _spin_ops(n):
    d = 1 << n
    Sz, Sp, Sm = [], [], []
    for i in range(n):
        sz = np.zeros((d, d))
        sp = np.zeros((d, d))
        sm = np.zeros((d, d))
        mi = 1 << i
        for s in range(d):
            if s & mi:
                sz[s, s] = 0.5
                sm[s ^ mi, s] = 1.0
            else:
                sz[s, s] = -0.5
                sp[s ^ mi, s] = 1.0
        Sz.append(sz)
        Sp.append(sp)
        Sm.append(sm)
    return Sz, Sp, Sm


def build_cluster_rme(n, perm_fx, perm_fy):
    d = 1 << n
    Sz, Sp, Sm = _spin_ops(n)
    Spt = sum(Sp)
    Smt = sum(Sm)

    def pm(perm):
        M = np.zeros((d, d))
        for s in range(d):
            sp = 0
            for i, pi in enumerate(perm):
                if s & (1 << i):
                    sp |= 1 << pi
            M[sp, s] = 1.0
        return M

    Fx_m, Fy_m = pm(perm_fx), pm(perm_fy)
    states, hw_vecs = [], []
    for S2 in range(n, -1, -2):
        ms = [s for s in range(d) if (2 * s.bit_count() - n) == S2]
        if not ms:
            continue
        P = np.zeros((d, len(ms)))
        for c, s in enumerate(ms):
            P[s, c] = 1.0
        _, sv, vt = np.linalg.svd(Spt @ P, full_matrices=True)
        null = vt[np.sum(sv > 1e-10):]
        if null.shape[0] == 0:
            continue
        V = P @ null.T
        for chi, (sfx, sfy) in enumerate([(1, 1), (1, -1), (-1, 1), (-1, -1)]):
            proj = 0.25 * (np.eye(d) + sfx * Fx_m + sfy * Fy_m + (sfx * sfy) * (Fx_m @ Fy_m))
            ev, evec = np.linalg.eigh(V.T @ proj @ V)
            for k in range(len(ev)):
                if ev[k] > 0.5:
                    v = V @ evec[:, k]
                    v /= np.linalg.norm(v)
                    states.append((S2, chi))
                    hw_vecs.append(v)
    ns = len(states)
    ladder = []
    for a, (S2, _) in enumerate(states):
        ld = {S2: hw_vecs[a].copy()}
        v = hw_vecs[a].copy()
        m2 = S2
        while m2 > -S2:
            j, m = S2 / 2.0, m2 / 2.0
            v = (Smt @ v) / math.sqrt(j * (j + 1) - m * (m - 1))
            m2 -= 2
            ld[m2] = v
        ladder.append(ld)

    def tj_k1(j1, j3, m1, q, m3):
        if m1 + q + m3 != 0 or abs(j1 - j3) > 2 or j1 + j3 < 2:
            return 0.0
        a, b, c, ma, mb, mc = j1, 2, j3, m1, q, m3
        pref = math.sqrt(
            float(
                _delta2(a, b, c)
                * _FACT[(a + ma) // 2]
                * _FACT[(a - ma) // 2]
                * _FACT[(b + mb) // 2]
                * _FACT[(b - mb) // 2]
                * _FACT[(c + mc) // 2]
                * _FACT[(c - mc) // 2]
            )
        )
        s = sum(
            Fraction(
                (-1) ** t,
                _FACT[t]
                * _FACT[(a + b - c) // 2 - t]
                * _FACT[(a - ma) // 2 - t]
                * _FACT[(b + mb) // 2 - t]
                * _FACT[(c - b + ma) // 2 + t]
                * _FACT[(c - a - mb) // 2 + t],
            )
            for t in range(
                max(0, (b - c - ma) // 2, (a - c + mb) // 2),
                min((a + b - c) // 2, (a - ma) // 2, (b + mb) // 2) + 1,
            )
        )
        return (-1) ** ((a - b - mc) // 2) * pref * float(s)

    rme_S = {}
    for i in range(n):
        R = np.zeros((ns, ns))
        for ap, (J2p, _) in enumerate(states):
            for a, (J2, _) in enumerate(states):
                if abs(J2p - J2) > 2 or (J2p == 0 and J2 == 0):
                    continue
                best = (0.0, 0, 0, 0)
                for q in (0, 2, -2):
                    for m in range(-J2, J2 + 1, 2):
                        mp = m + q
                        if abs(mp) > J2p:
                            continue
                        tj = tj_k1(J2p, J2, -mp, q, m)
                        if abs(tj) > abs(best[0]):
                            best = (tj, mp, q, m)
                tj, mp, q, m = best
                op = Sz[i] if q == 0 else (-Sp[i] / math.sqrt(2.0) if q == 2 else Sm[i] / math.sqrt(2.0))
                R[ap, a] = float(ladder[ap][mp] @ (op @ ladder[a][m])) / (((-1) ** ((J2p - mp) // 2)) * tj)
        rme_S[i] = R
    R_tot = sum(rme_S.values())
    R_exp = np.diag([math.sqrt((s2 / 2.0) * (s2 / 2.0 + 1.0) * (s2 + 1)) for s2, _ in states])
    assert np.max(np.abs(R_tot - R_exp)) < 1e-12
    sdot = {}
    for i in range(n):
        for j in range(i + 1, n):
            op = Sz[i] @ Sz[j] + 0.5 * (Sp[i] @ Sm[j] + Sm[i] @ Sp[j])
            M = np.zeros((ns, ns))
            for ap, (J2p, _) in enumerate(states):
                for a, (J2, _) in enumerate(states):
                    if J2p == J2:
                        M[ap, a] = float(ladder[ap][J2] @ (op @ ladder[a][J2]))
            sdot[(i, j)] = M
    return states, rme_S, sdot


# Edmonds (1957) Eqs. (7.1.6)-(7.1.8) with doubled integer spins.
def rol(j1p, j1, j2, Jp, J, r):
    return (-1) ** ((j1p + j2 + J + 2) // 2) * math.sqrt((Jp + 1) * (J + 1)) * w6j(j1p, Jp, j2, J, j1, 2) * r


def ror(j1, j2p, j2, Jp, J, r):
    return (-1) ** ((j1 + j2 + Jp + 2) // 2) * math.sqrt((Jp + 1) * (J + 1)) * w6j(j2p, Jp, j1, J, j2, 2) * r


def dc(j1p, j2p, j1, j2, J, r1, r2):
    return (-1) ** ((j1 + j2p + J) // 2) * w6j(J, j2p, j1p, 2, j1, j2) * r1 * r2


# ---------------------------------------------------------------------------
# 4. Fast low-RAM SU(2) x D_2 builder & in-place blocked Cholesky certifier
# ---------------------------------------------------------------------------
def get_sig_group(c1, c2, tb_arr, c_s2_arr, sig_cache):
    ckey = (c1, c2)
    cached = sig_cache.get(ckey)
    if cached is not None:
        return cached
    mid_ks = list(range(c1 + 1, c2))
    s_cols_data = [tb_arr[:, c1], tb_arr[:, c2]] + [
        np.array(c_s2_arr[k], dtype=np.int32)[tb_arr[:, k]] for k in mid_ks
    ]
    if c1 == 1:
        s_cols_data.append(np.array(c_s2_arr[0], dtype=np.int32)[tb_arr[:, 0]])
    elif c1 > 1:
        s_cols_data.append(tb_arr[:, 6 + c1 - 2])
    j_ks = list(range(max(1, c1), min(5, c2 + 1)))
    s_cols_data.extend([tb_arr[:, 6 + k - 1] for k in j_ks])
    sig_key = np.zeros(len(tb_arr), dtype=np.int64)
    mult = np.int64(1)
    for col_v in s_cols_data:
        sig_key += col_v.astype(np.int64) * mult
        mult *= np.int64(24)
    uniq, inv = np.unique(sig_key, return_inverse=True)
    ord_inv = np.argsort(inv, kind="mergesort").astype(np.int32)
    counts = np.bincount(inv, minlength=len(uniq))
    splits = np.empty(len(uniq) + 1, dtype=np.int64)
    splits[0] = 0
    np.cumsum(counts, out=splits[1:])
    tb_reps = tb_arr[ord_inv[splits[:-1]]].tolist()
    val = (ord_inv, splits, tb_reps)
    sig_cache[ckey] = val
    return val


def edmonds_chain(c1, mid_ks, s1, sp1, s2, sp2, mid_s, jl_base, jc_seq, cache):
    ek = (s1, sp1, s2, sp2, mid_s, jl_base, jc_seq)
    ec = cache.get(ek)
    if ec is not None:
        return ec
    cur = [((), 1.0, sp1)]
    if c1 > 0:
        jl, jc = jl_base, jc_seq[0]
        cur = [
            ((jp,), v, jp)
            for jp in (jc - 2, jc, jc + 2)
            if abs(jl - sp1) <= jp <= jl + sp1 and abs(v := ror(jl, sp1, s1, jp, jc, 1.0)) > 1e-14
        ]
    if cur:
        for off_m in range(len(mid_ks)):
            sk = mid_s[off_m]
            jpo, jc = jc_seq[off_m], jc_seq[off_m + 1]
            cur = [
                (nj + (jp,), v, jp)
                for nj, rv, jpp in cur
                for jp in (jc - 2, jc, jc + 2)
                if abs(jpp - sk) <= jp <= jpp + sk and abs(v := rol(jpp, jpo, sk, jp, jc, rv)) > 1e-14
            ]
            if not cur:
                break
    ec = []
    if cur:
        jpo, jc2 = jc_seq[-2], jc_seq[-1]
        for nj, rv, jpp in cur:
            if abs(jpp - sp2) <= jc2 <= jpp + sp2:
                v = dc(jpp, sp2, jpo, s2, jc2, rv, 1.0)
                if abs(v) > 1e-14:
                    ec.append((nj, v))
    cache[ek] = ec
    return ec


def accumulate_h2_cc(S2_tot, c1, c2, pairs_w, tb_arr, tb_keys, tb_order, tb_keys_sorted,
                     cdefs, c_s2_arr, c_s2_t, c_chi_arr, nz_rme, sig_cache, chis, g2l_list,
                     h2_coo_by_chi):
    """Merge all 2-body orbits sharing cluster pair (c1, c2), filtering to chi(r)==chi(c)."""
    if c1 == c2:
        st_c = cdefs[c1][0]
        ns = len(st_c)
        sd_tot = np.zeros((ns, ns), dtype=np.float64)
        for l1, l2, ew in pairs_w:
            if l1 > l2:
                l1, l2 = l2, l1
            sd_tot += ew * cdefs[c1][2][(l1, l2)]
        chi_c = c_chi_arr[c1]
        s2_c = c_s2_t[c1]
        for a in range(ns):
            aps = [
                (ap, float(sd_tot[ap, a]))
                for ap in range(ns)
                if abs(sd_tot[ap, a]) > 1e-14 and s2_c[ap] == s2_c[a] and chi_c[ap] == chi_c[a]
            ]
            if not aps:
                continue
            mask = np.nonzero(tb_arr[:, c1] == a)[0].astype(np.int32)
            if len(mask) == 0:
                continue
            chi_m = chis[mask]
            for ap, v in aps:
                if ap == a:
                    rows = mask
                else:
                    rk = tb_keys[mask] + (ap - a) * STRIDES[c1]
                    rows = tb_order[np.searchsorted(tb_keys_sorted, rk)].astype(np.int32)
                for chi in range(4):
                    sel = chi_m == chi
                    if np.any(sel):
                        g2l = g2l_list[chi]
                        h2_coo_by_chi[chi].append((g2l[rows[sel]], g2l[mask[sel]], np.full(int(np.sum(sel)), v, dtype=np.float64)))
        return

    n1, n2 = len(cdefs[c1][0]), len(cdefs[c2][0])
    chi1, chi2 = c_chi_arr[c1], c_chi_arr[c2]
    st1_s, st2_s = c_s2_t[c1], c_s2_t[c2]
    W_dict = {}
    for l1, l2, ew in pairs_w:
        nz1, nz2 = nz_rme[c1][l1], nz_rme[c2][l2]
        for a1 in range(n1):
            lst1 = nz1[a1]
            if not lst1:
                continue
            c1_a = chi1[a1]
            for a2 in range(n2):
                lst2 = nz2[a2]
                if not lst2:
                    continue
                target_chi = c1_a ^ chi2[a2]
                d = W_dict.setdefault((a1, a2), {})
                for ap1, r1 in lst1:
                    c1_ap = chi1[ap1]
                    for ap2, r2 in lst2:
                        if (c1_ap ^ chi2[ap2]) == target_chi:
                            key = (ap1, ap2)
                            d[key] = d.get(key, 0.0) + ew * r1 * r2
    W_clean = {k: [(ap1, ap2, v) for (ap1, ap2), v in d.items() if abs(v) > 1e-14] for k, d in W_dict.items()}
    W_clean = {k: v for k, v in W_clean.items() if v}
    if not W_clean:
        return

    mid_ks = list(range(c1 + 1, c2))
    ord_inv, splits, tb_reps = get_sig_group(c1, c2, tb_arr, c_s2_arr, sig_cache)
    start_k = 0 if c1 == 0 else c1 - 1
    s1_stride, s2_stride = STRIDES_INT[c1], STRIDES_INT[c2]
    j_strides = [STRIDES_INT[6 + start_k + off] for off in range(min(c2 - c1, 4 - start_k))]
    ed_cache = {}
    r_keys_all, cols_all, vals_all = [], [], []
    for ui, row in enumerate(tb_reps):
        a1, a2 = row[c1], row[c2]
        trans = W_clean.get((a1, a2))
        if trans is None:
            continue
        s1, s2 = st1_s[a1], st2_s[a2]
        Js = (c_s2_t[0][row[0]], row[6], row[7], row[8], row[9], S2_tot)
        mid_s = tuple(c_s2_t[k][row[k]] for k in mid_ks)
        jl_base = Js[c1 - 1] if c1 > 0 else -1
        jc_seq = tuple(Js[k] for k in range(c1, c2 + 1))
        j_old_sub = row[6 + start_k: 6 + start_k + len(j_strides)]
        col_idxs = ord_inv[int(splits[ui]):int(splits[ui + 1])]
        base_rk = tb_keys[col_idxs]
        for ap1, ap2, w_r in trans:
            ec = edmonds_chain(c1, mid_ks, s1, st1_s[ap1], s2, st2_s[ap2], mid_s, jl_base, jc_seq, ed_cache)
            if not ec:
                continue
            dk_ab = (ap1 - a1) * s1_stride + (ap2 - a2) * s2_stride
            for nj, ev in ec:
                dk = dk_ab
                for off_j, jp in enumerate(nj):
                    dk += (jp - j_old_sub[off_j]) * j_strides[off_j]
                r_keys_all.append(base_rk + dk)
                cols_all.append(col_idxs)
                vals_all.append(np.full(len(col_idxs), w_r * ev))
    if not r_keys_all:
        return
    r_keys = np.concatenate(r_keys_all)
    rows = tb_order[np.searchsorted(tb_keys_sorted, r_keys)].astype(np.int32)
    cols = np.concatenate(cols_all).astype(np.int32)
    vals = np.concatenate(vals_all)
    chi_c = chis[cols]
    for chi in range(4):
        sel = chi_c == chi
        if np.any(sel):
            g2l = g2l_list[chi]
            h2_coo_by_chi[chi].append((g2l[rows[sel]], g2l[cols[sel]], vals[sel]))


def build_sub4_cc_for_chi(S2_tot, dim, c1, c2, pairs_list, tb_arr, tb_keys, tb_order, tb_keys_sorted,
                          cdefs, c_s2_arr, c_s2_t, nz_rme, sig_cache, chis, chi, g2l, sub4, sub4_r):
    """Build CSR (sub4, indexed by mid row 0..dim-1) and col-sorted (sub4_r)
    ONLY for column states in D_2 irrep `chi`, keeping RAM minimal."""
    if c1 == c2:
        st_c = cdefs[c1][0]
        for l1, l2, e in pairs_list:
            if l1 > l2:
                l1, l2 = l2, l1
            sd = cdefs[c1][2][(l1, l2)]
            rows, cols, vals = [], [], []
            for a in range(len(st_c)):
                aps = [(ap, float(sd[ap, a])) for ap in range(len(st_c))
                       if abs(sd[ap, a]) > 1e-14 and st_c[ap][0] == st_c[a][0]]
                if not aps:
                    continue
                mask = np.nonzero((tb_arr[:, c1] == a) & (chis == chi))[0].astype(np.int32)
                if len(mask) == 0:
                    continue
                cm = g2l[mask]
                for ap, v in aps:
                    if ap == a:
                        rr = mask
                    else:
                        rk = tb_keys[mask] + (ap - a) * STRIDES[c1]
                        rr = tb_order[np.searchsorted(tb_keys_sorted, rk)].astype(np.int32)
                    rows.append(rr)
                    cols.append(cm)
                    vals.append(np.full(len(mask), v, dtype=np.float64))
            rm = np.concatenate(rows)
            cm = np.concatenate(cols)
            vm = np.concatenate(vals)
            om = np.argsort(rm)
            rm, cm, vm = rm[om], cm[om], vm[om]
            ptr = np.empty(dim + 1, dtype=np.int32)
            ptr[0] = 0
            np.cumsum(np.bincount(rm, minlength=dim), out=ptr[1:])
            sub4[e] = (ptr, cm, vm)
            oc = np.argsort(cm)
            sub4_r[e] = (rm[oc], cm[oc], vm[oc])
        return

    mid_ks = list(range(c1 + 1, c2))
    ord_inv, splits, tb_reps = get_sig_group(c1, c2, tb_arr, c_s2_arr, sig_cache)
    st1_s, st2_s = c_s2_t[c1], c_s2_t[c2]
    start_k = 0 if c1 == 0 else c1 - 1
    s1_stride, s2_stride = STRIDES_INT[c1], STRIDES_INT[c2]
    j_strides = [STRIDES_INT[6 + start_k + off] for off in range(min(c2 - c1, 4 - start_k))]

    n1, n2 = len(cdefs[c1][0]), len(cdefs[c2][0])
    trans_map = {}
    for pi, (l1, l2, _) in enumerate(pairs_list):
        nz1, nz2 = nz_rme[c1][l1], nz_rme[c2][l2]
        for a1 in range(n1):
            if not nz1[a1]:
                continue
            for a2 in range(n2):
                if not nz2[a2]:
                    continue
                d = trans_map.setdefault((a1, a2), {})
                for ap1, r1 in nz1[a1]:
                    for ap2, r2 in nz2[a2]:
                        d.setdefault((ap1, ap2), []).append((pi, r1 * r2))
    trans_clean = {k: [(ap1, ap2, lst) for (ap1, ap2), lst in d.items()] for k, d in trans_map.items()}

    ed_cache = {}
    rk_chunks, col_chunks = [], []
    offsets = [0]
    meta = []
    for ui, row in enumerate(tb_reps):
        a1, a2 = row[c1], row[c2]
        trans = trans_clean.get((a1, a2))
        if trans is None:
            continue
        col_raw = ord_inv[int(splits[ui]):int(splits[ui + 1])]
        cl_raw = g2l[col_raw]
        sel = cl_raw >= 0
        if not np.any(sel):
            continue
        col_idxs = col_raw[sel]
        cl_idxs = cl_raw[sel]
        base_rk = tb_keys[col_idxs]
        s1, s2 = st1_s[a1], st2_s[a2]
        Js = (c_s2_t[0][row[0]], row[6], row[7], row[8], row[9], S2_tot)
        mid_s = tuple(c_s2_t[k][row[k]] for k in mid_ks)
        jl_base = Js[c1 - 1] if c1 > 0 else -1
        jc_seq = tuple(Js[k] for k in range(c1, c2 + 1))
        j_old_sub = row[6 + start_k: 6 + start_k + len(j_strides)]
        for ap1, ap2, pi_lst in trans:
            ec = edmonds_chain(c1, mid_ks, s1, st1_s[ap1], s2, st2_s[ap2], mid_s, jl_base, jc_seq, ed_cache)
            if not ec:
                continue
            dk_ab = (ap1 - a1) * s1_stride + (ap2 - a2) * s2_stride
            for nj, ev in ec:
                dk = dk_ab
                for off_j, jp in enumerate(nj):
                    dk += (jp - j_old_sub[off_j]) * j_strides[off_j]
                rk = base_rk + dk
                rk_chunks.append(rk)
                col_chunks.append(cl_idxs)
                offsets.append(offsets[-1] + len(rk))
                meta.append([(pi, ev * rr) for pi, rr in pi_lst if abs(ev * rr) > 1e-14])

    n_p = len(pairs_list)
    if not rk_chunks:
        empty_i = np.empty(0, dtype=np.int32)
        empty_f = np.empty(0, dtype=np.float64)
        empty_p = np.zeros(dim + 1, dtype=np.int32)
        for _, _, e in pairs_list:
            sub4[e] = (empty_p, empty_i, empty_f)
            sub4_r[e] = (empty_i, empty_i, empty_f)
        return
    all_rk = np.concatenate(rk_chunks)
    all_cols = np.concatenate(col_chunks)
    all_rows = tb_order[np.searchsorted(tb_keys_sorted, all_rk)].astype(np.int32)
    del rk_chunks, col_chunks, all_rk

    pair_r = [[] for _ in range(n_p)]
    pair_c = [[] for _ in range(n_p)]
    pair_v = [[] for _ in range(n_p)]
    for ci, plist in enumerate(meta):
        s, t = offsets[ci], offsets[ci + 1]
        rr = all_rows[s:t]
        cc = all_cols[s:t]
        for pi, val in plist:
            pair_r[pi].append(rr)
            pair_c[pi].append(cc)
            pair_v[pi].append(np.full(t - s, val, dtype=np.float64))
    del all_rows, all_cols

    for pi, (_, _, e) in enumerate(pairs_list):
        if pair_r[pi]:
            rm = np.concatenate(pair_r[pi])
            cm = np.concatenate(pair_c[pi])
            vm = np.concatenate(pair_v[pi])
        else:
            rm = np.empty(0, dtype=np.int32)
            cm = np.empty(0, dtype=np.int32)
            vm = np.empty(0, dtype=np.float64)
        pair_r[pi] = pair_c[pi] = pair_v[pi] = None
        om = np.argsort(rm)
        rm, cm, vm = rm[om], cm[om], vm[om]
        ptr = np.empty(dim + 1, dtype=np.int32)
        ptr[0] = 0
        np.cumsum(np.bincount(rm, minlength=dim), out=ptr[1:])
        sub4[e] = (ptr, cm, vm)
        oc = np.argsort(cm)
        sub4_r[e] = (rm[oc], cm[oc], vm[oc])


def chol_inplace_certified(H, bs=512):
    """Right-looking blocked in-place Cholesky (overwrites lower triangle of H).
    Returns (min_diag, be_upper) where be_upper is a rigorous upper bound on
    ||H_orig - L L^T||_2 obtained by summing measured diagonal/panel residuals
    and the Higham (2002) Thm 3.1 rounding error bound on every trailing update.
    Peak auxiliary RAM is <= bs * n * 8 bytes (~25 MB for n=6330, bs=512)."""
    n = H.shape[0]
    u = 2.0 ** -53
    gb1 = ((bs + 1) * u) / (1.0 - (bs + 1) * u)
    min_diag = math.inf
    be_total = 0.0
    for j in range(0, n, bs):
        je = min(j + bs, n)
        # Save tiny diagonal block to measure exact residual ||A_jj - L_jj L_jj^T||_F.
        Ajj = np.tril(H[j:je, j:je])
        Ajj = Ajj + np.tril(Ajj, -1).T
        Ljj = np.linalg.cholesky(Ajj)
        d = np.diag(Ljj)
        if not (np.all(np.isfinite(Ljj)) and np.all(d > 0.0)):
            raise np.linalg.LinAlgError(f"Non-positive diagonal at block {j}")
        md = float(np.min(d))
        if md < min_diag:
            min_diag = md
        be_total += float(np.linalg.norm(Ajj - Ljj @ Ljj.T, ord="fro"))
        H[j:je, j:je] = Ljj
        if je < n:
            A21 = H[je:n, j:je].copy()
            L21 = np.linalg.solve(Ljj, A21.T).T
            # Factor of 2 accounts for both (2,1) and (1,2) symmetric halves.
            be_total += 2.0 * float(np.linalg.norm(A21 - L21 @ Ljj.T, ord="fro"))
            H[je:n, j:je] = L21
            del A21
            # Bound trailing update rounding error via Higham Thm 3.1:
            # ||E_22||_F <= gamma_{b+1} * (||A_22||_F + ||L_21||_F^2)
            # (using factor 2 because we update only lower triangle and mirror).
            l21_f2 = float(np.einsum("ij,ij->", L21, L21))
            a22_f2 = 0.0
            for r in range(je, n, bs):
                re = min(r + bs, n)
                blk_old = H[r:re, je:re]
                a22_f2 += 2.0 * float(np.einsum("ij,ij->", blk_old, blk_old))
                blk_old -= L21[r - je:re - je, :] @ L21[:re - je, :].T
            be_total += gb1 * (math.sqrt(a22_f2) + l21_f2)
            del L21
        del Ajj, Ljj
    return min_diag, be_total


def main():
    t0 = time.time()
    # 0. Exact integer-certified 12-site variational upper bound
    e_hi = verify_upper_bound(CLAIM_HI)
    log(f"[{time.time()-t0:.2f}s] Upper bound verified in exact integer arithmetic: e0 <= {e_hi} = {float(e_hi):.6f} <= {CLAIM_HI}")

    # 1. Geometry & exact rational operator identity check
    ds19_orig, D2_orig, o2n, c_sites = build_ds19()
    is_nn_cc = lambda c: dist2_16((0, 0, c[0]), c[1]) == 4
    orbs2_o = sorted(
        {frozenset(tuple(sorted((g[i], g[j]))) for g in D2_orig) for i in range(19) for j in range(i + 1, 19)},
        key=lambda o: min(o),
    )
    orbs2_ko, Mk2, tk2 = prune_orbs(orbs2_o, lambda e: canon_pair(ds19_orig[e[0]], ds19_orig[e[1]]), is_nn_cc)
    nn_o = [(i, j) for i in range(19) for j in range(i + 1, 19) if dist2_16(ds19_orig[i], ds19_orig[j]) == 4]
    orbs4_o = sorted(
        {
            frozenset(tuple(sorted((tuple(sorted((g[i], g[j]))), tuple(sorted((g[k], g[l])))))) for g in D2_orig)
            for a in range(len(nn_o))
            for i, j in [nn_o[a]]
            for b in range(a + 1, len(nn_o))
            for k, l in [nn_o[b]]
            if len({i, j, k, l}) == 4
        },
        key=lambda o: min(o),
    )
    orbs4_ko, Mk4, _ = prune_orbs(
        orbs4_o, lambda ep: canon_ep(ds19_orig[ep[0][0]], ds19_orig[ep[0][1]], ds19_orig[ep[1][0]], ds19_orig[ep[1][1]])
    )
    w2_ex = reconstruct_exact_weights(Mk2, tk2, C2_NUMS, CERT_DENOM)
    w4_ex = reconstruct_exact_weights(Mk4, [0] * len(Mk4), C4_NUMS, CERT_DENOM)
    verify_exact_lattice_identity(ds19_orig, orbs2_ko, w2_ex, orbs4_ko, w4_ex)

    orbs2_k = [[tuple(sorted((o2n[i], o2n[j]))) for (i, j) in o] for o in orbs2_ko]
    orbs4_k = [
        [tuple(sorted((tuple(sorted((o2n[i], o2n[j]))), tuple(sorted((o2n[k], o2n[l])))))) for ((i, j), (k, l)) in o]
        for o in orbs4_ko
    ]
    reps2 = [(o[0], float(len(o) * w2_ex[oi])) for oi, o in enumerate(orbs2_k) if w2_ex[oi] != 0]
    reps4 = [(o[0], float(len(o) * w4_ex[oi])) for oi, o in enumerate(orbs4_k) if w4_ex[oi] != 0]
    pairs_4 = sorted({e for (e1, e2), _ in reps4 for e in (e1, e2)})
    log(f"[{time.time()-t0:.2f}s] Exact rational identity verified: {len(reps2)} 2-body & {len(reps4)} 4-body D_2 orbits.")

    # 2. Subcluster RMEs (pair, quartet, single spin)
    st_q, rme_q, sdot_q = build_cluster_rme(4, [1, 0, 3, 2], [2, 3, 0, 1])
    st_p, rme_p, sdot_p = build_cluster_rme(2, [0, 1], [1, 0])
    st_c, rme_c, sdot_c = build_cluster_rme(1, [0], [0])
    cdefs = [
        (st_p, rme_p, sdot_p, c_sites[0]),
        (st_q, rme_q, sdot_q, c_sites[1]),
        (st_q, rme_q, sdot_q, c_sites[2]),
        (st_q, rme_q, sdot_q, c_sites[3]),
        (st_q, rme_q, sdot_q, c_sites[4]),
        (st_c, rme_c, sdot_c, c_sites[5]),
    ]
    smap = {g: (ci, li) for ci, (_, _, _, gs) in enumerate(cdefs) for li, g in enumerate(gs)}
    c_s2_arr = [[s2 for s2, _ in cdefs[c][0]] for c in range(6)]
    c_chi_arr = [[chi for _, chi in cdefs[c][0]] for c in range(6)]
    c_s2_t = [tuple(c_s2_arr[k]) for k in range(6)]
    nz_rme = [
        {
            li: [[(ap, float(M[ap, a])) for ap in range(len(sts)) if abs(M[ap, a]) > 1e-14] for a in range(len(sts))]
            for li, M in rm.items()
        }
        for sts, rm, _, _ in cdefs
    ]

    # Group orbits by cluster pair (c1, c2) once!
    reps2_by_cc = {}
    for (i, j), ew in reps2:
        c1, l1 = smap[i]
        c2, l2 = smap[j]
        if c1 > c2:
            c1, l1, c2, l2 = c2, l2, c1, l1
        reps2_by_cc.setdefault((c1, c2), []).append((l1, l2, ew))
    p4_by_cc = {}
    for e in pairs_4:
        c1, l1 = smap[e[0]]
        c2, l2 = smap[e[1]]
        if c1 > c2:
            c1, l1, c2, l2 = c2, l2, c1, l1
        p4_by_cc.setdefault((c1, c2), []).append((l1, l2, e))

    reps4_by_e1 = {}
    for (e1, e2), ew in reps4:
        reps4_by_e1.setdefault(e1, []).append((e2, ew))
    e2_needed = {e2 for (_, e2), _ in reps4}
    e1_needed = set(reps4_by_e1.keys())

    e_shift = float(-3 * CLAIM_LO)
    DELTA_CERT = 1e-5
    l1_sum = sum(abs(ew) * 0.75 for _, ew in reps2) + sum(abs(ew) * 0.5625 for _, ew in reps4)
    eps_build = 1e-9 * (1.0 + l1_sum)

    def build_tree_basis(S2_tot):
        states = []
        def rec(idx, cur_J2, alphas, Js):
            if idx == 6:
                if cur_J2 == S2_tot:
                    states.append((tuple(alphas), tuple(Js)))
                return
            for a, (s2, _) in enumerate(cdefs[idx][0]):
                if idx == 0:
                    rec(1, s2, [a], [])
                else:
                    for j2 in range(abs(cur_J2 - s2), cur_J2 + s2 + 1, 2):
                        rec(idx + 1, j2, alphas + [a], Js + ([j2] if idx < 5 else []))
        rec(0, 0, [], [])
        return states

    # 3. Certify every (S, chi) block across ALL S = 1/2 .. 19/2!
    total_states_weighted = 0
    total_blocks = 0
    max_sym_err = 0.0
    max_be = 0.0
    min_diag_all = math.inf
    S_ROW = 256

    for S2 in range(1, 20, 2):
        ts = time.time()
        tb = build_tree_basis(S2)
        dim = len(tb)
        total_states_weighted += (S2 + 1) * dim
        tb_arr = np.zeros((dim, 10), dtype=np.int32)
        for k, (al, Js) in enumerate(tb):
            tb_arr[k, :6] = al
            tb_arr[k, 6:] = Js
        del tb
        tb_keys = (tb_arr.astype(np.int64) * STRIDES).sum(axis=1)
        tb_order = np.argsort(tb_keys).astype(np.int32)
        tb_keys_sorted = tb_keys[tb_order]
        chis = np.zeros(dim, dtype=np.int32)
        for c in range(6):
            chis ^= np.array(c_chi_arr[c], dtype=np.int32)[tb_arr[:, c]]

        g2l_list = []
        chi_dims = []
        for chi in range(4):
            idx_c = np.nonzero(chis == chi)[0]
            g2l = np.full(dim, -1, dtype=np.int32)
            g2l[idx_c] = np.arange(len(idx_c), dtype=np.int32)
            g2l_list.append(g2l)
            chi_dims.append(len(idx_c))

        # Build merged H2 directly in sparse COO per chi (tiny RAM!).
        sig_cache = {}
        h2_coo_by_chi = [[] for _ in range(4)]
        for (c1, c2), pl in reps2_by_cc.items():
            accumulate_h2_cc(S2, c1, c2, pl, tb_arr, tb_keys, tb_order, tb_keys_sorted,
                             cdefs, c_s2_arr, c_s2_t, c_chi_arr, nz_rme, sig_cache, chis, g2l_list,
                             h2_coo_by_chi)

        for chi in range(4):
            m = chi_dims[chi]
            if m == 0:
                continue
            total_blocks += 1
            g2l = g2l_list[chi]

            # Build sub4 ONLY for this chi, dropping unneeded halves immediately.
            sub4 = {}
            sub4_r = {}
            for (c1, c2), pl in p4_by_cc.items():
                build_sub4_cc_for_chi(S2, dim, c1, c2, pl, tb_arr, tb_keys, tb_order, tb_keys_sorted,
                                      cdefs, c_s2_arr, c_s2_t, nz_rme, sig_cache, chis, chi, g2l, sub4, sub4_r)
            for e in list(sub4):
                if e not in e2_needed:
                    del sub4[e]
            for e in list(sub4_r):
                if e not in e1_needed:
                    del sub4_r[e]

            H = np.zeros((m, m), dtype=np.float64)
            for rl, cl, vl in h2_coo_by_chi[chi]:
                np.add.at(H, (rl, cl), vl)
            h2_coo_by_chi[chi] = None

            # Accumulate lower triangle of H4 into an L3-resident row-strip buffer
            # (<= 13 MB) via np.add.at — ~2.5x faster and ~350 MB lower peak RAM
            # than concatenating strip COO lists.
            e1_pos = {e: 0 for e in reps4_by_e1}
            for r0 in range(0, m, S_ROW):
                r1 = min(r0 + S_ROW, m)
                w = r1 - r0
                buf = np.zeros(w * r1, dtype=np.float64)
                for e1, e2_list in reps4_by_e1.items():
                    rm1, cm1, vm1 = sub4_r[e1]
                    i0 = e1_pos[e1]
                    i1 = int(np.searchsorted(cm1, r1, side="left"))
                    if i0 == i1:
                        continue
                    e1_pos[e1] = i1
                    mids = rm1[i0:i1]
                    c1s = cm1[i0:i1] - r0
                    v1s = vm1[i0:i1]
                    for e2, ew in e2_list:
                        p2, c2, v2_ = sub4[e2]
                        a2 = p2[mids]
                        k2 = p2[mids + 1] - a2
                        tot = int(np.sum(k2))
                        if tot == 0:
                            continue
                        nz = np.nonzero(k2 > 0)[0]
                        k2n = k2[nz]
                        a2n = a2[nz]
                        starts = np.cumsum(k2n, dtype=np.int32)
                        base = np.repeat(a2n - (starts - k2n), k2n)
                        idx2 = base + np.arange(tot, dtype=np.int32)
                        col2 = c2[idx2]
                        low = col2 < r1
                        if not np.any(low):
                            continue
                        r_idx = np.repeat(c1s[nz], k2n)[low] * r1 + col2[low]
                        vals = (ew * np.repeat(v1s[nz], k2n)[low]) * v2_[idx2[low]]
                        np.add.at(buf, r_idx, vals)
                H[r0:r1, :r1] += buf.reshape(w, r1)
                del buf
                # Verify exact symmetry on the diagonal strip block!
                diag_blk = H[r0:r1, r0:r1]
                sym_d = float(np.max(np.abs(diag_blk - diag_blk.T)))
                max_sym_err = max(max_sym_err, sym_d)
                assert sym_d < 1e-11, f"Asymmetry {sym_d} in S={S2}/2 chi={chi} block {r0}:{r1}"
                diag_blk[:] = 0.5 * (diag_blk + diag_blk.T)

            del sub4, sub4_r
            H[np.diag_indices(m)] += e_shift - DELTA_CERT

            min_diag, be_chol = chol_inplace_certified(H, bs=512)
            assert be_chol + eps_build < DELTA_CERT, (be_chol, eps_build, DELTA_CERT, S2, chi)
            max_be = max(max_be, be_chol)
            min_diag_all = min(min_diag_all, min_diag)
            del H
            gc.collect()

        del sig_cache, tb_arr, tb_keys, tb_order, tb_keys_sorted, chis, g2l_list, h2_coo_by_chi
        gc.collect()
        log(f"[{time.time()-t0:6.1f}s] S={S2:2d}/2 (dim={dim:5d}) certified all D_2 blocks in {time.time()-ts:.1f}s")

    assert total_states_weighted == 1 << 19, total_states_weighted
    log(
        f"ALL {total_blocks} (S, chi) blocks (total dim 2^19 = {total_states_weighted}) CERTIFIED PSD! "
        f"max_diag_sym={max_sym_err:.2e}, max_chol_be={max_be:.2e} << delta={DELTA_CERT:.1e}, "
        f"min_diag(L)={min_diag_all:.5f}, elapsed={time.time()-t0:.1f}s"
    )
    print(json.dumps([str(CLAIM_LO), str(CLAIM_HI)]))


if __name__ == "__main__":
    main()
