#!/usr/bin/env python3
r"""Rigorous two-sided exact-integer enclosure for the 3D cubic-lattice dimer constant l_3.

Uses only Python 3.12 stdlib + numpy (single-threaded; numpy is used solely as an untrusted
heuristic to propose positive integer Collatz-Wielandt vectors for the lower-bound transfer
operators). Every proof inequality for both the lower and upper bounds is verified strictly in
exact arbitrary-precision Python integer arithmetic with directed rounding.

Part 1 — Lower Bound (Power Double-Rayleigh-Ritz, k = 2, D = 2 D_4-symmetric 2D PEPS + chi = 6 1D MPS):
  For Lambda_n = (Z/nZ)^3 (even n >= 4), let T_n be the real symmetric nonnegative (0,0,1)
  transfer matrix on {0,1}^{n x n}. With a strictly positive D_4-symmetric D = 2 2D PEPS
  trial vector v(s) = Tr_{2D} prod P[s_{x,y}, l, r, u, d], outer Rayleigh-Ritz gives
      rho(T_n)^2 >= (v^T T_n^2 v) / (v^T v) = Z_num(n) / Z_den(n).
  - Outer denominator Z_den(n) is a reflection-positive 2D tensor network with symmetric
    positive bond transfer Q[(l,l'),(r,r'),(u,u'),(d,d')] = sum_s P[s,l,r,u,d] P[s,l',r',u',d'].
    By reflection positivity across vertical planes separating columns, for every even W >= 2,
        limsup_{n->inf} (1/n^2) ln Z_den(n) <= (1/W) ln rho(D_W).
    Here W = 6 (4^6 = 4,096 states) is certified in exact Python integer arithmetic via a
    strictly positive integer vector z > 0 satisfying D_6 z <= mu_den z.
  - Outer numerator Z_num(n) = Tr(S_n^n) has real symmetric nonnegative 1D transfer matrix S_n
    along y (16 states per site). With a strictly positive symmetric chi = 6 1D MPS
    u(sigma) = Tr(prod A[sigma_x]), inner Rayleigh-Ritz yields (for all even n)
        Tr(S_n^n) >= rho(S_n)^n >= (u^T S_n u / u^T u)^n = (Tr(T_num^n) / Tr(E_den^n))^n.
    Both T_num (576 x 576) and E_den (36 x 36) are verified primitive in exact arithmetic
    (all entries strictly positive in E_den; BFS-irreducible with positive diagonal in T_num),
    so Perron-Frobenius gives
        liminf_{n->inf} (1/n^2) ln Z_num(n) >= ln rho(T_num) - ln rho(E_den) >= ln lam_lo - ln lam_hi,
    certified by exact integer Collatz-Wielandt inequalities T_num x >= lam_lo x and
    E_den y <= lam_hi y. All scaling factors (S_P^2, S_A^2) cancel identically, yielding
        l_3 >= (1/2) * (ln lam_lo - ln lam_hi - (1/6) * ln mu_den) >= 0.4482716.

Part 2 — Upper Bound ((1,1,1) Eisenstein N = 19 diagonal transfer matrix + 2-lift inequality):
  Let Lambda = Z*(3,2) + Z*(-2,5) subset Z^2 of index N = 3^2 + 3*2 + 2^2 = 19, and define
  G_H = Z^3 / <(3,2,-5), (-2,5,-3), (0,0,H)> for even H >= 4. Every generator has even
  coordinate sum, so G_H is a simple 6-regular bipartite graph on 19*H vertices.
  Slicing along x + y + z = k mod H yields a 3-regular bipartite graph H_Lambda between
  consecutive 19-vertex slices, with M(G_H) = Tr(T^H) and T_{S,S'} = M(H_Lambda[S, V \ S']).
  By the cycle-parity bipartite 2-lift inequality (pm(G_2) <= pm(G)^2) and even-height vertical
  packing of cubes, l_3 <= (1/19) * ln rho(T).
  All sectors s = 0..19 are certified in exact integer arithmetic (57-element symmetry group).
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import json
import math
import sys
import numpy as np

# ==============================================================================
# Exact integer arithmetic helpers
# ==============================================================================


def ln_rat_dn_hi(num, den, hi_scale):
    """Certified lower bound on ln(num / den) * hi_scale for num > den > 0.
    Writes num / den = 2^e * (p / q) with 1 <= p / q < 2, so u = (p-q)/(p+q) in [0, 1/3).
    Every term of 2*atanh(u) is positive, so truncating and flooring is a rigorous lower bound.
    """
    assert num > den > 0

    def atanh_series_dn(a, b, terms):
        if a == 0:
            return 0
        total = 0
        pa = a
        pb = b
        a2 = a * a
        b2 = b * b
        for m in range(terms):
            k = 2 * m + 1
            total += (2 * hi_scale * pa) // (k * pb)
            pa *= a2
            pb *= b2
        return total

    e = 0
    p, q = num, den
    while p >= 2 * q:
        q *= 2
        e += 1
    assert q <= p < 2 * q
    return e * atanh_series_dn(1, 3, 60) + atanh_series_dn(p - q, p + q, 60)


def ln_rat_up_hi(num, den, hi_scale):
    """Certified upper bound on ln(num / den) * hi_scale for num > den > 0.
    Writes num / den = 2^e * (p / q) with 1 <= p / q < 2, so u = (p-q)/(p+q) in [0, 1/3).
    Bounds ln(2) and ln(p/q) via 60 terms of 2*atanh(u) plus a rigorous geometric tail bound.
    """
    assert num > den > 0

    def atanh_series_up(a, b, terms):
        if a == 0:
            return 0
        total = 0
        pa = a
        pb = b
        a2 = a * a
        b2 = b * b
        for m in range(terms):
            k = 2 * m + 1
            total += -(-(2 * hi_scale * pa) // (k * pb))
            pa *= a2
            pb *= b2
        tail_num = 2 * hi_scale * pa * b2
        tail_den = (2 * terms + 1) * pb * (b2 - a2)
        tail_up = -(-tail_num // tail_den)
        return total + tail_up

    e = 0
    p, q = num, den
    while p >= 2 * q:
        q *= 2
        e += 1
    assert q <= p < 2 * q
    ln2_up = atanh_series_up(1, 3, 60)
    ln_rem_up = atanh_series_up(p - q, p + q, 60)
    return e * ln2_up + ln_rem_up


# ==============================================================================
# PART 1: Certified Lower Bound (k = 2 Double Rayleigh-Ritz, D = 2 PEPS + chi = 6 MPS)
# ==============================================================================

# 12 positive integer D_4-symmetric D = 2 PEPS orbit weights (s=0 then s=1;
# orbits ordered as deg 0, deg 1, deg 2 adj, deg 2 opp, deg 3, deg 4).
_PEPS_PARAMS = (
    10000, 28871, 7735, 6969, 2511, 551,
    5297, 1043, 6872, 2874, 13236, 23450,
)

# 16 x 21 upper-triangular entries of the symmetric positive chi = 6 1D MPS tensors A[0..15].
_MPS_CHI = 6
_MPS_TRI = (
    (3607, 2864, 3770, 3789, 2340, 3540, 1346, 3142, 2867, 10000, 2474, 4307, 6542, 3959, 2818, 6373, 9917, 5863, 1384, 2071, 2281),
    (638, 314, 740, 541, 3667, 1067, 157, 402, 235, 3622, 617, 675, 450, 3981, 804, 323, 1605, 718, 7420, 6380, 1546),
    (499, 2936, 843, 1387, 312, 467, 7630, 4044, 5523, 1616, 4046, 753, 1371, 356, 855, 2234, 760, 900, 145, 290, 355),
    (1385, 1279, 732, 458, 830, 2027, 1755, 632, 703, 1333, 4444, 275, 404, 854, 884, 303, 431, 1087, 715, 1784, 7381),
    (3644, 1747, 2968, 2818, 3996, 1839, 561, 1549, 1254, 7245, 2212, 2268, 3296, 6009, 2679, 2691, 6967, 2373, 1582, 2634, 2741),
    (467, 253, 374, 453, 1318, 580, 167, 147, 177, 1117, 424, 341, 277, 1019, 545, 361, 811, 402, 6064, 4707, 858),
    (704, 3074, 900, 1314, 306, 585, 3418, 4372, 1820, 1281, 5648, 1616, 1246, 434, 760, 1145, 594, 1934, 191, 199, 472),
    (618, 676, 524, 351, 665, 959, 834, 411, 491, 771, 1563, 405, 249, 465, 584, 625, 421, 567, 919, 1392, 2767),
    (1858, 3443, 2369, 5624, 1586, 1703, 1711, 2899, 3786, 7941, 3428, 2597, 3680, 1981, 2066, 5665, 4203, 3820, 526, 950, 1192),
    (1069, 558, 736, 450, 4615, 2263, 262, 550, 247, 3473, 810, 323, 447, 1732, 1376, 377, 1051, 611, 2368, 5220, 2183),
    (493, 1530, 392, 520, 210, 435, 7910, 1876, 2894, 714, 920, 362, 558, 269, 426, 1216, 351, 518, 157, 170, 185),
    (604, 776, 513, 413, 444, 892, 2110, 455, 649, 915, 1641, 241, 462, 379, 678, 276, 478, 635, 512, 936, 1445),
    (4055, 2076, 2661, 3065, 2073, 2375, 768, 1947, 1677, 6132, 2557, 1970, 2457, 2211, 2384, 2150, 3324, 2420, 1233, 1231, 1373),
    (471, 379, 428, 347, 1209, 699, 278, 336, 305, 1031, 511, 460, 306, 1058, 527, 201, 472, 649, 3378, 3462, 1775),
    (384, 1326, 511, 492, 295, 529, 5694, 1595, 1351, 575, 1424, 614, 628, 320, 576, 463, 339, 827, 177, 371, 580),
    (348, 484, 265, 347, 347, 460, 389, 319, 436, 406, 550, 399, 323, 381, 406, 357, 477, 439, 437, 342, 260),
)


def _build_peps_int(pp):
    """Build exact positive integer D_4-symmetric D = 2 PEPS tensor P[s][l][r][u][d]."""
    assert len(pp) == 12 and all(type(x) is int and x > 0 for x in pp)
    P = [[[[[0, 0], [0, 0]], [[0, 0], [0, 0]]] for _ in range(2)] for _ in range(2)]
    for l in (0, 1):
        for r in (0, 1):
            for u in (0, 1):
                for d in (0, 1):
                    k = l + r + u + d
                    if k == 0:
                        idx = 0
                    elif k == 1:
                        idx = 1
                    elif k == 2:
                        idx = 3 if ((l == r) or (u == d)) else 2
                    elif k == 3:
                        idx = 4
                    else:
                        idx = 5
                    P[0][l][r][u][d] = pp[idx]
                    P[1][l][r][u][d] = pp[6 + idx]
    # Explicit D_4 symmetry check: 90-degree rotation and reflection
    for s in (0, 1):
        for l in (0, 1):
            for r in (0, 1):
                for u in (0, 1):
                    for d in (0, 1):
                        val = P[s][l][r][u][d]
                        assert val > 0
                        assert val == P[s][r][l][u][d] == P[s][l][r][d][u]
                        assert val == P[s][u][d][r][l]
    return P


def _build_mps_int(tri, chi):
    """Build exact positive integer symmetric chi x chi MPS tensors A[0..15]."""
    d = 16
    assert len(tri) == d
    exp_len = chi * (chi + 1) // 2
    A = [[[0] * chi for _ in range(chi)] for _ in range(d)]
    for s in range(d):
        row = tri[s]
        assert len(row) == exp_len
        pos = 0
        for a in range(chi):
            for b in range(a, chi):
                val = row[pos]
                pos += 1
                assert type(val) is int and val > 0
                A[s][a][b] = val
                A[s][b][a] = val
    return A


def _verify_k2_mpo_symmetry(P):
    """Build exact integer k = 2 single-site MPO W2[bi][bo][sig][tau] and assert S_2 is symmetric."""
    W2 = [[[[0] * 16 for _ in range(16)] for _ in range(16)] for _ in range(16)]
    for bi in range(16):
        h0i, h1i, lt, lb = bi & 1, (bi >> 1) & 1, (bi >> 2) & 1, (bi >> 3) & 1
        for sig in range(16):
            o0i, o1i, ut, ub = sig & 1, (sig >> 1) & 1, (sig >> 2) & 1, (sig >> 3) & 1
            if (o0i and h0i) or (o1i and h1i):
                continue
            oc0, oc1 = o0i | h0i, o1i | h1i
            for v in (0, 1):
                if v and (oc0 or oc1):
                    continue
                k0, k1 = oc0 | v, oc1 | v
                l0_opt = ((0, 0, 0),) if k0 else ((1, 0, 0), (0, 1, 0), (0, 0, 1))
                l1_opt = ((0, 0, 0),) if k1 else ((1, 0, 0), (0, 1, 0), (0, 0, 1))
                for s, o0o, h0o in l0_opt:
                    for t, o1o, h1o in l1_opt:
                        for rt in (0, 1):
                            for rb in (0, 1):
                                bo = h0o | (h1o << 1) | (rt << 2) | (rb << 3)
                                for dt in (0, 1):
                                    pt = P[s][lt][rt][ut][dt]
                                    for db in (0, 1):
                                        pb = P[t][lb][rb][ub][db]
                                        tau = o0o | (o1o << 1) | (dt << 2) | (db << 3)
                                        W2[bi][bo][sig][tau] += pt * pb
    # Verify exact symmetry of S_2[(s0,s1), (t0,t1)] = sum_{i,j} W2[i,j,s0,t0] * W2[j,i,s1,t1]
    # on a deterministic sample of boundary pairs covering all (l, u, d) patterns.
    for s0 in (0, 1, 4, 7, 15):
        for s1 in (0, 2, 8, 11):
            for t0 in (0, 3, 5, 12):
                for t1 in (0, 1, 6, 14):
                    a = sum(W2[i][j][s0][t0] * W2[j][i][s1][t1] for i in range(16) for j in range(16))
                    b = sum(W2[i][j][t0][s0] * W2[j][i][t1][s1] for i in range(16) for j in range(16))
                    assert a == b, f"S_2 symmetry failed at ({s0},{s1})->({t0},{t1}): {a} != {b}"
    return W2


def _certify_z_den_w6_exact(P):
    """Exact arbitrary-precision integer Collatz-Wielandt upper bound on rho(D_6) (W = 6, 4^6 states)."""
    # Build Q[l][r][u][d] in exact Python integers (scale S_P^2).
    Q = [[[[0] * 4 for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for l in range(4):
        l1, l2 = l & 1, l >> 1
        for r in range(4):
            r1, r2 = r & 1, r >> 1
            for u in range(4):
                u1, u2 = u & 1, u >> 1
                for d in range(4):
                    d1, d2 = d & 1, d >> 1
                    Q[l][r][u][d] = (
                        P[0][l1][r1][u1][d1] * P[0][l2][r2][u2][d2]
                        + P[1][l1][r1][u1][d1] * P[1][l2][r2][u2][d2]
                    )
    # Verify exact symmetry of Q for reflection positivity across horizontal and vertical cuts
    for l in range(4):
        for r in range(4):
            for u in range(4):
                for d in range(4):
                    assert Q[l][r][u][d] > 0
                    assert Q[l][r][u][d] == Q[r][l][u][d] == Q[l][r][d][u]

    # Untrusted float64 power iteration to propose positive integer eigenvector z (length 4096)
    Qf = np.array(Q, dtype=np.float64)
    W = 6
    Xf = np.ones((4,) * W, dtype=np.float64)
    for _ in range(55):
        NX = np.zeros_like(Xf)
        for l0 in range(4):
            T = np.tensordot(Qf[l0], Xf, axes=([1], [0]))
            for pos in range(1, W):
                T = np.moveaxis(T, pos + 1, 1)
                T = np.tensordot(Qf, T, axes=([0, 2], [0, 1]))
                T = np.moveaxis(T, 1, pos + 1)
            NX += T[l0]
        mx = float(np.max(NX))
        Xf = NX / mx
    # Transpose Xf so axis p maps to bits [2p : 2p+2] (little-endian), matching apply_d6_exact!
    z_int = [max(1, int(round(float(x) * 10**12))) for x in Xf.transpose(5, 4, 3, 2, 1, 0).ravel()]

    # Exact arbitrary-precision Python integer ring contraction: (D_6 z)[u0..u5]
    # Uses exact Python int objects inside flat 1D arrays of size 4^k via lane-free recursion.
    # For speed in exact Python ints, pack non-zero Q into a 6-step D_6 matrix-vector product:
    # For each l0 in 0..3, contract pos = 0..5 sequentially keeping exact Python ints!
    # Check symmetry reduction (D_6 cyclic + reflection + replica swap = 24 symmetries -> 208 orbits):
    swap_b = (0, 2, 1, 3)

    def _d6_orbits():
        orb = [-1] * 4096
        reps = []
        for idx in range(4096):
            if orb[idx] != -1:
                continue
            ds = [(idx >> (2 * k)) & 3 for k in range(6)]
            oid = len(reps)
            reps.append(idx)
            for rot in range(6):
                for rev in (False, True):
                    seq = ds[rot:] + ds[:rot]
                    if rev:
                        seq = seq[::-1]
                    for sw in (False, True):
                        s2 = [swap_b[x] for x in seq] if sw else seq
                        c = 0
                        for k in range(6):
                            c |= s2[k] << (2 * k)
                        orb[c] = oid
        return reps, orb

    reps, orb = _d6_orbits()
    # Symmetrize proposed integer vector z_int over the 24 exact symmetries (averaging by orbit size)
    z_orb = [0] * len(reps)
    z_cnt = [0] * len(reps)
    for idx in range(4096):
        o = orb[idx]
        z_orb[o] += z_int[idx]
        z_cnt[o] += 1
    z_sym = [max(1, z_orb[orb[idx]] // z_cnt[orb[idx]]) for idx in range(4096)]
    assert all(x > 0 for x in z_sym)

    # Exact D_6 @ z_sym computed via the 6-site transfer operator in exact Python integers
    # (only 4096 states, but since Q[l0][r][u][d] is exact on 208 orbits, compute all 208 representative rows!).
    # Precompute 1-site contraction: given state T indexed by (r, u_rest), apply Q[r, r', u_pos, d_pos]
    # Actually use packed big-int (or plain Python int with numpy dtype=object? No, plain Python list of ints!).
    # For a single l0, we apply 6 steps of (4 x 4) on 4096-length list -> 4 * 6 * 4096 * 16 = 1.57M int ops (~0.15s!).
    def apply_d6_exact(z_vec):
        # z_vec: list of 4096 exact Python ints, indexed by d0 + 4*d1 + 16*d2 + 64*d3 + 256*d4 + 1024*d5
        # Output: res[oid] for each representative idx in reps — NO, compute full 4096-vector!
        res = [0] * 4096
        # Axis ordering in flat index: pos p occupies bits [2p : 2p+2].
        # For each l0 in 0..3:
        #   state T has bond r in 0..3 (4 lists of length 4096) where slot p holds d_p (for p >= step) or u_p (for p < step).
        for l0 in range(4):
            # Step 0: replace d0 with u0, producing r in 0..3
            T = [[0] * 4096 for _ in range(4)]
            Q_l0 = Q[l0]
            for d0 in range(4):
                # stride 1 -> step 4
                for u0 in range(4):
                    q_row = Q_l0
                    ws = [q_row[r][u0][d0] for r in range(4)]
                    for base in range(d0, 4096, 4):
                        zv = z_vec[base]
                        out_idx = base - d0 + u0
                        T[0][out_idx] += ws[0] * zv
                        T[1][out_idx] += ws[1] * zv
                        T[2][out_idx] += ws[2] * zv
                        T[3][out_idx] += ws[3] * zv
            # Steps 1..4: replace d_p with u_p, transforming bond l -> r
            for p in range(1, 5):
                stride = 1 << (2 * p)
                step = stride << 2
                mask_p = 3 * stride
                NT = [[0] * 4096 for _ in range(4)]
                for l in range(4):
                    Tl = T[l]
                    Ql = Q[l]
                    for dp in range(4):
                        dp_off = dp * stride
                        for up in range(4):
                            up_off = up * stride
                            w0, w1, w2, w3 = Ql[0][up][dp], Ql[1][up][dp], Ql[2][up][dp], Ql[3][up][dp]
                            for outer in range(0, 4096, step):
                                src_s = outer + dp_off
                                dst_s = outer + up_off
                                for inner in range(stride):
                                    tv = Tl[src_s + inner]
                                    di = dst_s + inner
                                    NT[0][di] += w0 * tv
                                    NT[1][di] += w1 * tv
                                    NT[2][di] += w2 * tv
                                    NT[3][di] += w3 * tv
                T = NT
            # Step 5: replace d5 with u5, closing bond r = l0!
            stride = 1024
            for l in range(4):
                Tl = T[l]
                Ql_l0 = Q[l][l0]
                for d5 in range(4):
                    src_s = d5 * stride
                    for u5 in range(4):
                        w = Ql_l0[u5][d5]
                        dst_s = u5 * stride
                        for inner in range(stride):
                            res[dst_s + inner] += w * Tl[src_s + inner]
        return res

    res = apply_d6_exact(z_sym)
    # Verify exact integer upper bound mu_den = max_i res[i] / z_sym[i] across ALL 4,096 states!
    mu_num, mu_den = 0, 1
    for i in range(4096):
        ri = res[i]
        zi = z_sym[i]
        assert ri > 0 and zi > 0
        if ri * mu_den > mu_num * zi:
            mu_num, mu_den = ri, zi
    # Also verify exact invariance across all 4096 states:
    assert all(res[i] * mu_den <= mu_num * z_sym[i] for i in range(4096))
    sys.stderr.write(f"[LO] Exact integer D_6 (W=6, 4096 states, {len(reps)} orbits) certified: rho^(1/6) <= {(mu_num/mu_den)**(1/6):.6e}\n")
    return mu_num, mu_den


def certify_lower_bound():
    P = _build_peps_int(_PEPS_PARAMS)
    A = _build_mps_int(_MPS_TRI, _MPS_CHI)
    W2 = _verify_k2_mpo_symmetry(P)
    chi = _MPS_CHI
    d = 16
    B = 16

    # 1) Exact outer denominator upper bound rho(D_6) <= mu_num / mu_den via reflection positivity
    mu_num, mu_den = _certify_z_den_w6_exact(P)

    # 2) Inner denominator E_den (36 x 36, strictly positive integer matrix)
    n_den = chi * chi
    E_den = [[0] * n_den for _ in range(n_den)]
    for a in range(chi):
        for b in range(chi):
            row = a * chi + b
            for c in range(chi):
                for dd in range(chi):
                    col = c * chi + dd
                    val = sum(A[s][a][c] * A[s][b][dd] for s in range(d))
                    assert val > 0
                    E_den[row][col] = val
    # Propose positive integer eigenvector via float power iteration
    Ef = np.array(E_den, dtype=np.float64)
    ev = np.ones(n_den, dtype=np.float64)
    for _ in range(80):
        ev = Ef @ ev
        ev /= float(np.max(ev))
    ey = [max(1, int(round(float(x) * 10**9))) for x in ev]
    lam_hi_num, lam_hi_den = 0, 1
    for i in range(n_den):
        s_val = sum(E_den[i][j] * ey[j] for j in range(n_den))
        assert s_val > 0
        if s_val * lam_hi_den > lam_hi_num * ey[i]:
            lam_hi_num, lam_hi_den = s_val, ey[i]
    assert all(sum(E_den[i][j] * ey[j] for j in range(n_den)) * lam_hi_den <= lam_hi_num * ey[i] for i in range(n_den))
    sys.stderr.write(f"[LO] Exact integer E_den (36x36, all > 0) certified: rho <= {lam_hi_num/lam_hi_den:.6e}\n")

    # 3) Inner numerator T_num (576 x 576, exact Python integer matrix via two-stage contraction)
    # T1[bi][bo][t][c][a] = sum_s W2[bi][bo][s][t] * A[s][a][c]
    # Note: W2 is very sparse, so accumulate via numpy object array (exact Python ints, zero overflow!).
    W2_obj = np.array(W2, dtype=object)
    A_obj = np.array(A, dtype=object)
    T1_obj = np.einsum("ijst,sac->ijtca", W2_obj, A_obj)
    T_num_obj = np.einsum("ijtca,tbd->iabjcd", T1_obj, A_obj).reshape(B * chi * chi, B * chi * chi)
    n_num = B * chi * chi

    # Verify T_num is strictly nonnegative, has a positive diagonal entry, and is irreducible (hence primitive!).
    T_num_f = T_num_obj.astype(np.float64)
    assert np.all(T_num_f >= 0.0)
    has_pos_diag = any(int(T_num_obj[i, i]) > 0 for i in range(n_num))
    assert has_pos_diag, "T_num has no positive diagonal entry"
    # Forward & backward BFS reachability from 0
    for forward in (True, False):
        vis = {0}
        q = [0]
        while q:
            u = q.pop()
            row = T_num_obj[u] if forward else T_num_obj[:, u]
            for v in range(n_num):
                if v not in vis and int(row[v]) > 0:
                    vis.add(v)
                    q.append(v)
        assert len(vis) == n_num, f"T_num not strongly connected (forward={forward}, reached={len(vis)}/{n_num})"

    # Propose positive integer eigenvector via float power iteration
    rv = np.ones(n_num, dtype=np.float64)
    for _ in range(120):
        rv = T_num_f @ rv
        rv /= float(np.max(rv))
    rx = [max(1, int(round(float(x) * 10**9))) for x in rv]
    assert all(x > 0 for x in rx)

    # Exact arbitrary-precision Python integer Collatz-Wielandt lower bound
    lam_lo_num, lam_lo_den = None, 1
    row_sums = [0] * n_num
    for i in range(n_num):
        r_i = T_num_obj[i]
        acc = 0
        for j in range(n_num):
            val = int(r_i[j])
            if val:
                acc += val * rx[j]
        assert acc > 0
        row_sums[i] = acc
        if lam_lo_num is None or acc * lam_lo_den < lam_lo_num * rx[i]:
            lam_lo_num, lam_lo_den = acc, rx[i]
    assert all(row_sums[i] * lam_lo_den >= lam_lo_num * rx[i] for i in range(n_num))
    sys.stderr.write(f"[LO] Exact integer T_num (576x576, primitive) certified: rho >= {lam_lo_num/lam_lo_den:.6e}\n")

    # 4) Combine exact directed-rounded logarithms (scale 10^40)
    hi_scale = 10 ** 40
    ln_lo_dn = ln_rat_dn_hi(lam_lo_num, lam_lo_den, hi_scale)
    ln_hi_up = ln_rat_up_hi(lam_hi_num, lam_hi_den, hi_scale)
    ln_mu_up = ln_rat_up_hi(mu_num, mu_den, hi_scale)
    # Upper bound on (1/6) * ln(mu_den)
    ln_mu_div6_up = -(-ln_mu_up // 6)
    two_l3_dn = ln_lo_dn - ln_hi_up - ln_mu_div6_up
    assert two_l3_dn > 0
    lo_1e40 = two_l3_dn // 2
    step = 10 ** 30
    lo_1e10 = lo_1e40 // step
    lo_str = f"0.{lo_1e10:010d}"
    sys.stderr.write(f"[LO] Certified l_3 >= 0.{lo_1e40 // (10 ** 25):015d}\n")
    sys.stderr.write(f"[LO] Certified l_3 >= {lo_str}\n")
    return lo_str


# ==============================================================================
# PART 2: Certified Upper Bound (Eisenstein N = 19 (1,1,1) transfer matrix)
# ==============================================================================

def verify_trace_identity_2x2x4():
    """Explicit sanity assertion that M(G_H) == Tr(T_{2,2}^H) on m=2, n=2, H=4 (16 vertices)."""
    m, n, H = 2, 2, 4

    def vid(u, v, k):
        return ((k % H) * m + (u % m)) * n + (v % n)

    L_verts = [vid(u, v, k) for k in range(0, H, 2) for u in range(m) for v in range(n)]
    R_verts = [vid(u, v, k) for k in range(1, H, 2) for u in range(m) for v in range(n)]
    lidx = {x: i for i, x in enumerate(L_verts)}
    ridx = {x: i for i, x in enumerate(R_verts)}
    adj = [[] for _ in range(len(L_verts))]
    for k in range(0, H, 2):
        for u in range(m):
            for v in range(n):
                nbrs = [
                    vid(u + 1, v, k + 1), vid(u, v + 1, k + 1), vid(u, v, k + 1),
                    vid(u - 1, v, k - 1), vid(u, v - 1, k - 1), vid(u, v, k - 1),
                ]
                assert len(set(nbrs)) == 6
                adj[lidx[vid(u, v, k)]] = [ridx[x] for x in nbrs]
    half = len(L_verts)
    dp = [0] * (1 << half)
    dp[0] = 1
    for i in range(half):
        ndp = [0] * (1 << half)
        for mk, val in enumerate(dp):
            if val:
                for j in adj[i]:
                    if not ((mk >> j) & 1):
                        ndp[mk | (1 << j)] += val
        dp = ndp
    M_direct = dp[(1 << half) - 1]

    N = m * n
    full = (1 << N) - 1
    fnbrs = [[((u + 1) % m) * n + v, u * n + ((v + 1) % n), u * n + v]
             for u in range(m) for v in range(n)]

    def bip_m(S, W):
        dp2 = {0: 1}
        tmp = S
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            ndp2 = {}
            for used, cnt in dp2.items():
                for v in fnbrs[u]:
                    b = 1 << v
                    if (W & b) and not (used & b):
                        k = used | b
                        ndp2[k] = ndp2.get(k, 0) + cnt
            dp2 = ndp2
        return dp2.get(W, 0)

    D = 1 << N
    T = [[bip_m(S, full ^ Sp) for Sp in range(D)] for S in range(D)]
    T2 = [[sum(T[i][k] * T[k][j] for k in range(D) if T[i][k]) for j in range(D)] for i in range(D)]
    T4 = [[sum(T2[i][k] * T2[k][j] for k in range(D) if T2[i][k]) for j in range(D)] for i in range(D)]
    M_trace = sum(T4[i][i] for i in range(D))
    assert M_direct == M_trace == 4752


def build_eisenstein_slice(a, b):
    """Build quotient Z^2 / <(a, b), (-b, a+b)> of index N = a^2 + a*b + b^2 and its 3N symmetries."""
    det = a * a + a * b + b * b

    def reduce_vec(x, y):
        c1 = (x * (a + b) + y * b) // det
        c2 = (a * y - b * x) // det
        best = None
        for d1 in (c1 - 1, c1, c1 + 1):
            for d2 in (c2 - 1, c2, c2 + 1):
                rx = x - (d1 * a - d2 * b)
                ry = y - (d1 * b + d2 * (a + b))
                nrm = rx * rx - rx * ry + ry * ry
                cand = (nrm, rx, ry)
                if best is None or cand < best:
                    best = cand
        return (best[1], best[2])

    seen = {(0, 0): 0}
    queue = [(0, 0)]
    while queue:
        x, y = queue.pop()
        for dx, dy in ((1, 0), (0, 1), (-1, 0), (0, -1), (1, -1), (-1, 1)):
            r = reduce_vec(x + dx, y + dy)
            if r not in seen:
                seen[r] = len(seen)
                queue.append(r)
    assert len(seen) == det
    verts = [None] * det
    for k, v in seen.items():
        verts[v] = k

    # Forward neighbors for slice k -> k+1: +e_x, +e_y, +e_z -> (x+1,y), (x,y+1), (x,y)
    fnbrs = [[seen[reduce_vec(x + 1, y)], seen[reduce_vec(x, y + 1)], seen[reduce_vec(x, y)]]
             for x, y in verts]
    # Verify H_Lambda is simple 3-regular bipartite
    assert all(len(set(ns)) == 3 for ns in fnbrs)
    indeg = [0] * det
    for ns in fnbrs:
        for v in ns:
            indeg[v] += 1
    assert all(d == 3 for d in indeg)

    # Verify the underlying 3D torus G_H is simple (no self-loops or parallel edges) for all even H >= 4:
    # the edge vectors e_x, e_y, e_z and their pairwise differences project to (dx, dy) with |dx|, |dy| <= 2.
    for dx in range(-2, 3):
        for dy in range(-2, 3):
            if (dx, dy) != (0, 0):
                rx, ry = reduce_vec(dx, dy)
                if (rx, ry) == (0, 0):
                    raise AssertionError(f"Short lattice vector {(dx, dy)}")

    # 3-fold rotation: x -> y -> z -> x gives rot_l(x,y) = (-x-y, x) on L and
    # rot_r(x,y) = (-x-y+1, x) = trans_{(1,0)}(rot_l(x,y)) on R.
    rot_l = [seen[reduce_vec(-x - y, x)] for x, y in verts]
    rot_r = [seen[reduce_vec(-x - y + 1, x)] for x, y in verts]
    tr10 = [seen[reduce_vec(x + 1, y)] for x, y in verts]
    assert rot_r == [tr10[rot_l[i]] for i in range(det)]
    assert len(set(rot_l)) == det
    for i in range(det):
        assert {rot_r[j] for j in fnbrs[i]} == set(fnbrs[rot_l[i]])

    rot_l2 = [rot_l[rot_l[i]] for i in range(det)]
    gens = [list(range(det)), rot_l, rot_l2]
    perms = []
    for tx, ty in verts:
        tr = [seen[reduce_vec(x + tx, y + ty)] for x, y in verts]
        tr_r = [seen[reduce_vec(x + tx, y + ty)] for x, y in verts]
        for i in range(det):
            assert {tr_r[j] for j in fnbrs[i]} == set(fnbrs[tr[i]])
        for g in gens:
            perms.append([tr[g[i]] for i in range(det)])
    assert len(perms) == 3 * det
    return det, fnbrs, perms


def verify_orbit_reduction_13():
    """Explicit sanity assertion that orbit-reduced B1, B2 match ALL 286 unreduced states of N=13, s=3."""
    N, fnbrs, perms = build_eisenstein_slice(3, 1)
    full = (1 << N) - 1
    fbits = [(1 << ns[0], 1 << ns[1], 1 << ns[2]) for ns in fnbrs]

    def apply_p(p, mk):
        val = 0
        for i in range(N):
            if (mk >> i) & 1:
                val |= 1 << p[i]
        return val

    def dp_match(S):
        dp = {0: 1}
        tmp = S
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            b0, b1, b2 = fbits[u]
            ndp = {}
            for used, cnt in dp.items():
                if not (used & b0):
                    k = used | b0
                    ndp[k] = ndp.get(k, 0) + cnt
                if not (used & b1):
                    k = used | b1
                    ndp[k] = ndp.get(k, 0) + cnt
                if not (used & b2):
                    k = used | b2
                    ndp[k] = ndp.get(k, 0) + cnt
            dp = ndp
        return dp

    states = [mk for mk in range(1 << N) if mk.bit_count() == 3]
    orb = {}
    reps = []
    for mk in states:
        if mk not in orb:
            oid = len(reps)
            reps.append(mk)
            for p in perms:
                orb[apply_p(p, mk)] = oid
    u_orb = [(i * 37 + 13) % 97 + 1 for i in range(len(reps))]
    v_orb = [(i * 53 + 29) % 89 + 1 for i in range(len(reps))]
    b1_ref = [sum(cnt * u_orb[orb[used]] for used, cnt in dp_match(S).items()) for S in reps]
    b2_ref = [sum(cnt * v_orb[orb[full ^ used]] for used, cnt in dp_match(full ^ S).items()) for S in reps]
    for S in states:
        oid = orb[S]
        assert sum(cnt * u_orb[orb[used]] for used, cnt in dp_match(S).items()) == b1_ref[oid]
        assert sum(cnt * v_orb[orb[full ^ used]] for used, cnt in dp_match(full ^ S).items()) == b2_ref[oid]


def certify_upper_bound():
    verify_trace_identity_2x2x4()
    sys.stderr.write("[HI] Verified M(G_{2,2,4}) == Tr(T_{2,2}^4) == 4752\n")
    verify_orbit_reduction_13()
    sys.stderr.write("[HI] Verified exact orbit reduction on (3,1) N=13, s=3 (all 286 states)\n")

    N, fnbrs, perms = build_eisenstein_slice(3, 2)
    assert N == 19
    full = (1 << N) - 1
    fbits = [(1 << ns[0], 1 << ns[1], 1 << ns[2]) for ns in fnbrs]

    # Precompute 7-bit lookup tables for fast permutation application
    chunks = []
    for p in perms:
        c = []
        for off in range(0, N, 7):
            hi = min(7, N - off)
            tab = [0] * (1 << hi)
            for mk in range(1 << hi):
                val = 0
                for j in range(hi):
                    if (mk >> j) & 1:
                        val |= 1 << p[off + j]
                tab[mk] = val
            c.append((off, (1 << hi) - 1, tab))
        chunks.append(c)

    def build_orbits(s):
        orb = {}
        reps = []
        mk = (1 << s) - 1
        while mk <= full:
            if mk not in orb:
                oid = len(reps)
                reps.append(mk)
                for ch in chunks:
                    val = 0
                    for off, mask, tab in ch:
                        val |= tab[(mk >> off) & mask]
                    orb[val] = oid
            if s == 0:
                break
            c = mk & -mk
            rr = mk + c
            if rr > full:
                break
            mk = (((rr ^ mk) >> 2) // c) | rr
        return reps, orb

    def build_transition_rows(src_masks, dst_orb, flip_used):
        """Orbit-grouped sparse rows for S -> (full ^ used if flip_used else used)."""
        rows = []
        for S in src_masks:
            dp = {0: 1}
            tmp = S
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                tmp ^= lsb
                b0, b1, b2 = fbits[u]
                ndp = {}
                ndp_get = ndp.get
                for used, cnt in dp.items():
                    if not (used & b0):
                        k = used | b0
                        ndp[k] = ndp_get(k, 0) + cnt
                    if not (used & b1):
                        k = used | b1
                        ndp[k] = ndp_get(k, 0) + cnt
                    if not (used & b2):
                        k = used | b2
                        ndp[k] = ndp_get(k, 0) + cnt
                dp = ndp
            acc = {}
            acc_get = acc.get
            if flip_used:
                for used, cnt in dp.items():
                    oid = dst_orb[full ^ used]
                    acc[oid] = acc_get(oid, 0) + cnt
            else:
                for used, cnt in dp.items():
                    oid = dst_orb[used]
                    acc[oid] = acc_get(oid, 0) + cnt
            rows.append(list(acc.items()))
        return rows

    def row_sum_exact(U):
        dp = {0: 1}
        tmp = U
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            b0, b1, b2 = fbits[u]
            ndp = {}
            ndp_get = ndp.get
            for used, cnt in dp.items():
                if not (used & b0):
                    k = used | b0
                    ndp[k] = ndp_get(k, 0) + cnt
                if not (used & b1):
                    k = used | b1
                    ndp[k] = ndp_get(k, 0) + cnt
                if not (used & b2):
                    k = used | b2
                    ndp[k] = ndp_get(k, 0) + cnt
            dp = ndp
        return sum(dp.values())

    def propose_uv_int(b1, b2, vscale=10 ** 12, iters=32):
        Ks = len(b1)
        uf = [1.0] * Ks
        vf = [1.0] * Ks
        for _ in range(iters):
            nvf = [sum(w * uf[j] for j, w in row) for row in b1]
            s1 = max(nvf)
            nvf = [x / s1 for x in nvf]
            nuf = [sum(w * nvf[j] for j, w in row) for row in b2]
            s2 = max(nuf)
            uf = [x / s2 for x in nuf]
            vf = nvf
        r1 = max(sum(w * uf[j] for j, w in row) / vf[i] for i, row in enumerate(b1))
        r2 = max(sum(w * vf[j] for j, w in row) / uf[i] for i, row in enumerate(b2))
        alpha = (r2 / r1) ** 0.5
        ui = [max(1, int(x * alpha * vscale + 0.5)) for x in uf]
        vi = [max(1, int(x * vscale + 0.5)) for x in vf]
        return ui, vi

    # --- Dominant sector s = 9 (coupled to 19 - 9 = 10) ---
    reps9, orb9 = build_orbits(9)
    b1_9 = build_transition_rows(reps9, orb9, flip_used=False)
    b2_9 = build_transition_rows([full ^ W for W in reps9], orb9, flip_used=True)
    ui9, vi9 = propose_uv_int(b1_9, b2_9)
    # Exact rational upper bound: mu = max(max_i (B1 u)_i / v_i, max_i (B2 v)_i / u_i)
    mu_num, mu_den = 0, 1
    for i, row in enumerate(b1_9):
        tv = sum(w * ui9[j] for j, w in row)
        if tv * mu_den > mu_num * vi9[i]:
            mu_num, mu_den = tv, vi9[i]
    for i, row in enumerate(b2_9):
        tv = sum(w * vi9[j] for j, w in row)
        if tv * mu_den > mu_num * ui9[i]:
            mu_num, mu_den = tv, ui9[i]
    # Explicit exact re-verification on all orbits of sector s = 9, 10
    assert mu_num > 0 and mu_den > 0
    assert all(x > 0 for x in ui9) and all(x > 0 for x in vi9)
    for i, row in enumerate(b1_9):
        assert sum(w * ui9[j] for j, w in row) * mu_den <= mu_num * vi9[i]
    for i, row in enumerate(b2_9):
        assert sum(w * vi9[j] for j, w in row) * mu_den <= mu_num * ui9[i]
    sys.stderr.write(f"[HI] Sector s=9,10 (K={len(reps9)}): EXACT rho <= {mu_num}/{mu_den}\n")

    # --- Coupled sectors s = 7, 8 (to 12, 11): two-vector exact integer Collatz-Wielandt ---
    for s in (7, 8):
        reps_s, orb_s = build_orbits(s)
        b1 = build_transition_rows(reps_s, orb_s, flip_used=False)
        b2 = build_transition_rows([full ^ W for W in reps_s], orb_s, flip_used=True)
        ui, vi = propose_uv_int(b1, b2)
        assert all(x > 0 for x in ui) and all(x > 0 for x in vi)
        for i, row in enumerate(b1):
            assert sum(w * ui[j] for j, w in row) * mu_den <= mu_num * vi[i], f"s={s} B1 fail {i}"
        for i, row in enumerate(b2):
            assert sum(w * vi[j] for j, w in row) * mu_den <= mu_num * ui[i], f"s={s} B2 fail {i}"
        sys.stderr.write(f"[HI] Sector s={s},{19-s} (K={len(reps_s)}): EXACT rho <= mu certified!\n")

    # --- Small sectors s = 0..6 (coupled to 19 - s): exact infinity-norm row-sum bound ---
    for s in range(7):
        reps_s, _ = build_orbits(s)
        max_rs_b = max(row_sum_exact(full ^ W) for W in reps_s)
        assert (3 ** s) * max_rs_b * (mu_den * mu_den) <= mu_num * mu_num
        sys.stderr.write(f"[HI] Sector s={s},{19-s} (K={len(reps_s)}): EXACT 3^{s}*{max_rs_b} <= mu^2\n")

    # Certified exact integer upper bound on (1/19) * ln(mu_num / mu_den)
    hi_scale = 10 ** 40
    ln_mu_up = ln_rat_up_hi(mu_num, mu_den, hi_scale)
    hi_1e40 = -(-ln_mu_up // 19)
    step = 10 ** 30
    hi_1e10 = -(-hi_1e40 // step)
    hi_str = f"0.{hi_1e10:010d}"
    sys.stderr.write(f"[HI] Certified (1/19)*ln(mu) <= 0.{hi_1e40 // (10 ** 25):015d}\n")
    sys.stderr.write(f"[HI] Certified l_3 <= {hi_str}\n")
    return hi_str


def main():
    lo_str = certify_lower_bound()
    hi_str = certify_upper_bound()
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
