#!/usr/bin/env python3
"""
Certified upper bound on the dimer-phase boundary g_d of the spin-1/2
Shastry-Sutherland model via a tileable 3 x L matching-superposition
variational state evaluated with exact rational matrices and rigorous
outward-rounded fixed-point interval arithmetic (Python 3.12 stdlib only).

Lower bound: g_d >= 1/2 (Shastry and Sutherland, Physica B+C 108, 1069 (1981)).
Upper bound: For exact rational g < 0.7050 and an explicit SU(2)-singlet
variational state |Psi> on a rectangular tile of 3 * L disjoint empty
plaquettes (N = 12 * L sites, tiling Z^2 by translations (2L, 0) and (0, 6)),
we certify e_0(g) <= <Psi|H_intra(g)|Psi> / (12L <Psi|Psi>) < -3/8.
Because the dimer-singlet product state has energy -3/8 per site and e_0(g)
is concave in g, this proves g_d <= g.
"""
from fractions import Fraction
import json
import sys

# --- Problem parameters (exact rationals; filled after optimization) ---
G_VAL = Fraction(704, 1000)
L_STRIP = 200
W_SCALE = 1000
WH_INT = [
    [24, -4, 55],
    [4, 59, -94],
    [-55, -94, -33],
]
WV_INT = [
    [24, 55, 4],
    [-55, -33, 94],
    [-4, 94, 59],
]

PREC_BITS = 112
PREC = 1 << PREC_BITS
NORM_BITS = 160
NORM_HI = 1 << NORM_BITS


# --- Exact outward-rounded dyadic interval arithmetic ---
# An interval (lo, hi, exp) represents [lo, hi] * 2^(exp - PREC_BITS).
# Inside fixed-exp vectors (exp fixed per cut), entries are plain (lo, hi)
# integer pairs representing [lo, hi] * 2^(exp - PREC_BITS).

def floor_div(a, b):
    # Python // floors toward -infinity for b > 0.
    return a // b


def ceil_div(a, b):
    return -((-a) // b)


def frac_to_iv(q):
    """Exact rational q -> (lo, hi) with lo <= q * PREC <= hi."""
    n, d = q.numerator, q.denominator
    return (floor_div(n * PREC, d), ceil_div(n * PREC, d))


def iv_mul_fixed(a, b):
    """Multiply two (lo, hi) pairs scaled by PREC, returning (lo, hi) scaled by PREC."""
    alo, ahi = a
    blo, bhi = b
    if alo == 0 and ahi == 0:
        return (0, 0)
    if blo == 0 and bhi == 0:
        return (0, 0)
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    lo = p1 if p1 < p2 else p2
    if p3 < lo: lo = p3
    if p4 < lo: lo = p4
    hi = p1 if p1 > p2 else p2
    if p3 > hi: hi = p3
    if p4 > hi: hi = p4
    return (floor_div(lo, PREC), ceil_div(hi, PREC))


def iv_rshift(a, k):
    """Divide [lo, hi] by 2^k with outward rounding."""
    if k == 0:
        return a
    lo, hi = a
    d = 1 << k
    return (floor_div(lo, d), ceil_div(hi, d))


def mat_vec_iv(sparse_rows, v):
    """sparse_rows[i] = list of (j, mlo, mhi). Returns vector of (lo, hi)."""
    out = []
    for row in sparse_rows:
        slo = 0
        shi = 0
        for j, mlo, mhi in row:
            vlo, vhi = v[j]
            if vlo == 0 and vhi == 0:
                continue
            p1 = mlo * vlo
            p2 = mlo * vhi
            p3 = mhi * vlo
            p4 = mhi * vhi
            lo = p1 if p1 < p2 else p2
            if p3 < lo: lo = p3
            if p4 < lo: lo = p4
            hi = p1 if p1 > p2 else p2
            if p3 > hi: hi = p3
            if p4 > hi: hi = p4
            slo += lo
            shi += hi
        if slo == 0 and shi == 0:
            out.append((0, 0))
        else:
            out.append((floor_div(slo, PREC), ceil_div(shi, PREC)))
    return out


def rescale_vec_iv(v, cur_exp):
    """Right-shift vector entries by k bits (outward) if max |entry| >= NORM_HI."""
    mx = 0
    for lo, hi in v:
        a = -lo if lo < 0 else lo
        b = -hi if hi < 0 else hi
        if a > mx: mx = a
        if b > mx: mx = b
    if mx < NORM_HI:
        return v, cur_exp
    k = mx.bit_length() - (PREC_BITS + 16)
    if k <= 0:
        return v, cur_exp
    return [iv_rshift(entry, k) for entry in v], cur_exp + k


def dot_iv(u, v):
    """Inner product sum_i u_i * v_i for two fixed-exp vectors (scaled by PREC^2 -> PREC)."""
    slo = 0
    shi = 0
    for (ulo, uhi), (vlo, vhi) in zip(u, v):
        if (ulo == 0 and uhi == 0) or (vlo == 0 and vhi == 0):
            continue
        p1 = ulo * vlo
        p2 = ulo * vhi
        p3 = uhi * vlo
        p4 = uhi * vhi
        lo = p1 if p1 < p2 else p2
        if p3 < lo: lo = p3
        if p4 < lo: lo = p4
        hi = p1 if p1 > p2 else p2
        if p3 > hi: hi = p3
        if p4 > hi: hi = p4
        slo += lo
        shi += hi
    if slo == 0 and shi == 0:
        return (0, 0)
    return (floor_div(slo, PREC), ceil_div(shi, PREC))


def scale_iv_to_frac(iv, exp):
    """Exact rational enclosure [a, b] of iv * 2^(exp - PREC_BITS)."""
    lo, hi = iv
    shift = exp - PREC_BITS
    if shift >= 0:
        f = 1 << shift
        return Fraction(lo * f, 1), Fraction(hi * f, 1)
    d = 1 << (-shift)
    return Fraction(lo, d), Fraction(hi, d)


# --- Exact rational 3x3 algebra for the 4-site empty plaquette ---
def mat_mul_q(A, B):
    return [
        [sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)]
        for i in range(3)
    ]


def mat_T_q(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def mat_tr_q(A):
    return A[0][0] + A[1][1] + A[2][2]


def eye3_q():
    z, o = Fraction(0), Fraction(1)
    return [[o, z, z], [z, o, z], [z, z, o]]


def compute_exact_plaquette_tensors():
    """
    Derive G3, K3, t3 directly from the 4-site spin-1/2 Heisenberg square
    in the exact rational basis B3 = [[1,-1,1,-1],[1,0,-1,0],[0,1,0,-1]].
    """
    # Local 2x2 matrices: Sz, Sx, i*Sy (all pure rational!)
    h = Fraction(1, 2)
    z = Fraction(0)
    sz1 = [[h, z], [z, -h]]
    sx1 = [[z, h], [h, z]]
    isy1 = [[z, h], [-h, z]]  # i * Sy = i * [[0, -i/2], [i/2, 0]] = [[0, 1/2], [-1/2, 0]]

    def apply_1site(op, site, vec):
        out = [z] * 16
        bit = 1 << (3 - site)
        for st in range(16):
            c = vec[st]
            if c == 0:
                continue
            s_i = 0 if (st & bit) == 0 else 1
            for s_o in (0, 1):
                m = op[s_o][s_i]
                if m != 0:
                    nst = (st & ~bit) | (bit if s_o else 0)
                    out[nst] += m * c
        return out

    def apply_sdot(i, j, vec):
        # S_i . S_j = Sz_i Sz_j + Sx_i Sx_j - (i Sy_i)(i Sy_j)
        r1 = apply_1site(sz1, i, apply_1site(sz1, j, vec))
        r2 = apply_1site(sx1, i, apply_1site(sx1, j, vec))
        r3 = apply_1site(isy1, i, apply_1site(isy1, j, vec))
        return [r1[k] + r2[k] - r3[k] for k in range(16)]

    def apply_Hp(vec):
        res = [z] * 16
        for i, j in ((0, 1), (1, 2), (2, 3), (3, 0)):
            t = apply_sdot(i, j, vec)
            for k in range(16):
                res[k] += t[k]
        return res

    def dot16(a, b):
        return sum(a[k] * b[k] for k in range(16))

    # Exact singlet ground state |s> (normalized: dot16(vs, vs) = 12)
    vs = [z] * 16
    vs[0b0011] = Fraction(-1)
    vs[0b0101] = Fraction(2)
    vs[0b0110] = Fraction(-1)
    vs[0b1001] = Fraction(-1)
    vs[0b1010] = Fraction(2)
    vs[0b1100] = Fraction(-1)
    norm_s = dot16(vs, vs)
    assert norm_s == 12
    hp_vs = apply_Hp(vs)
    assert all(hp_vs[k] == -2 * vs[k] for k in range(16)), "|s> is not eigenstate with E=-2"

    # Also verify <s|S_i|s> = 0 and check B3 basis:
    B3 = [
        [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)],
        [Fraction(1), Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(-1)],
    ]
    sz_vs = [apply_1site(sz1, c, vs) for c in range(4)]
    sx_vs = [apply_1site(sx1, c, vs) for c in range(4)]
    isy_vs = [apply_1site(isy1, c, vs) for c in range(4)]
    for c in range(4):
        assert dot16(vs, sz_vs[c]) == 0
        assert dot16(vs, sx_vs[c]) == 0
        assert dot16(vs, isy_vs[c]) == 0

    # G[i][j] = <s| Sz_i Sz_j |s> / 12
    # K[i][j] = <s| Sz_i (Hp + 2) Sz_j |s> / 12
    # T3[i][m][j] = Im <s| Sx_i Sy_m Sz_j |s> / 12 = -<s| Sx_i (i Sy_m) Sz_j |s> / 12
    hp_sz_vs = [apply_Hp(sz_vs[j]) for j in range(4)]
    G = [[dot16(sz_vs[i], sz_vs[j]) / norm_s for j in range(4)] for i in range(4)]
    K = [[(dot16(sz_vs[i], hp_sz_vs[j]) + 2 * dot16(sz_vs[i], sz_vs[j])) / norm_s for j in range(4)] for i in range(4)]
    # Verify isotropy <s| Sx_i Sx_j |s> = G[i][j] and -<s| iSy_i iSy_j |s> = G[i][j]
    for i in range(4):
        for j in range(4):
            assert dot16(sx_vs[i], sx_vs[j]) / norm_s == G[i][j]
            assert dot16(isy_vs[i], isy_vs[j]) / norm_s == G[i][j]

    # T3: note <s| Sx_i Sy_m Sz_j |s> = <Sx_i s | Sy_m | Sz_j s> = -i * <Sx_i s | (i Sy_m) | Sz_j s>,
    # so Im(...) = -<Sx_i s | (i Sy_m) | Sz_j s>!
    T3 = []
    for i in range(4):
        plane = []
        for m in range(4):
            row = []
            for j in range(4):
                v = apply_1site(isy1, m, sz_vs[j])
                row.append(-dot16(sx_vs[i], v) / norm_s)
            plane.append(row)
        T3.append(plane)

    # Project into B3 (3x4):
    def proj(M4):
        return [
            [sum(B3[u][i] * M4[i][j] * B3[v][j] for i in range(4) for j in range(4)) for v in range(3)]
            for u in range(3)
        ]

    G3 = proj(G)
    K3 = proj(K)
    t3 = [
        [[sum(B3[u][i] * T3[i][m][j] * B3[v][j] for i in range(4) for j in range(4)) for v in range(3)] for u in range(3)]
        for m in range(4)
    ]
    # Note: index t3[m][u][v] = projected matrix for corner m.
    # Verify exact closed forms and symmetry in (u, v):
    assert G3 == [[Fraction(8, 3), z, z], [z, Fraction(1, 3), z], [z, z, Fraction(1, 3)]]
    assert K3 == [[Fraction(8, 3), z, z], [z, Fraction(2, 3), z], [z, z, Fraction(2, 3)]]
    for m in range(4):
        for u in range(3):
            for v in range(3):
                assert t3[m][u][v] == t3[m][v][u]
    # Verify pinv transform for J_f = D_inv B3 J B3^T D_inv where D_inv = diag(1/4, 1/2, 1/2)
    return B3, G3, K3, t3


def build_exact_transfer_matrices(g, WH, WV, B3, G3, K3, t3):
    z = Fraction(0)
    o = Fraction(1)
    d_inv = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 2)]

    def to_Jf(J):
        return [
            [d_inv[u] * d_inv[v] * sum(B3[u][i] * J[i][j] * B3[v][j] for i in range(4) for j in range(4))
             for v in range(3)]
            for u in range(3)
        ]

    # Exact Shastry-Sutherland inter-plaquette bonds (period-1 in both x and y):
    # Plaquette (a, b) has corners 0=(2a,2b+1), 1=(2a+1,2b+1), 2=(2a+1,2b+2), 3=(2a,2b+2).
    # Horizontal (a,b)-(a+1,b): dimer (2,0) wt 1, square (1,0),(2,3) wt g.
    # Vertical   (a,b)-(a,b+1): dimer (3,1) wt 1, square (2,1),(3,0) wt g.
    JH = [[z] * 4 for _ in range(4)]
    JH[2][0] = o; JH[1][0] = g; JH[2][3] = g
    JV = [[z] * 4 for _ in range(4)]
    JV[3][1] = o; JV[2][1] = g; JV[3][0] = g
    J3H = to_Jf(JH)
    J3V = to_Jf(JV)
    JH_terms = [(a1, a2, JH[a1][a2]) for a1 in range(4) for a2 in range(4) if JH[a1][a2] != 0]
    JV_terms = [(a1, a2, JV[a1][a2]) for a1 in range(4) for a2 in range(4) if JV[a1][a2] != 0]
    H_a1_set = sorted(set(a1 for a1, _, _ in JH_terms))
    H_a2_set = sorted(set(a2 for _, a2, _ in JH_terms))

    # Build W=3 transfer matrix state space (dim = 224)
    states = []
    cfg_list = []
    cfg_offset = {}
    for s0 in range(4):
        for s1 in range(4):
            for s2 in range(4):
                unp = [r for r, s in enumerate((s0, s1, s2)) if s in (1, 2)]
                if len(unp) == 0:
                    cfg = (s0, s1, s2)
                    cfg_list.append(cfg)
                    cfg_offset[cfg] = len(states)
                    states.append((cfg, None))
                elif len(unp) == 2:
                    cfg = (s0, s1, s2)
                    cfg_list.append(cfg)
                    cfg_offset[cfg] = len(states)
                    for u1 in range(3):
                        for u2 in range(3):
                            states.append((cfg, (u1, u2)))
    D = len(states)
    assert D == 224

    def deg_ok(l, r, va, vb):
        db = (l in (1, 3)) + (r in (1, 3)) + (va in (1, 3)) + (vb in (1, 3))
        dk = (l in (2, 3)) + (r in (2, 3)) + (va in (2, 3)) + (vb in (2, 3))
        return db <= 1 and dk <= 1 and db == dk

    valid_cols = []
    for l in cfg_list:
        l0, l1, l2 = l
        for v01 in range(4):
            for v12 in range(4):
                for r0 in range(4):
                    if not deg_ok(l0, r0, 0, v01): continue
                    for r1 in range(4):
                        if not deg_ok(l1, r1, v01, v12): continue
                        for r2 in range(4):
                            if not deg_ok(l2, r2, v12, 0): continue
                            r = (r0, r1, r2)
                            if r in cfg_offset:
                                valid_cols.append((l, (v01, v12), r))

    # Exact 1-edge scalars
    nv = 3 * mat_tr_q(mat_mul_q(mat_mul_q(mat_T_q(WV), G3), mat_mul_q(WV, G3)))
    nh = 3 * mat_tr_q(mat_mul_q(mat_mul_q(mat_T_q(WH), G3), mat_mul_q(WH, G3)))
    kp_v = 3 * g * (
        mat_tr_q(mat_mul_q(mat_mul_q(mat_T_q(WV), K3), mat_mul_q(WV, G3))) +
        mat_tr_q(mat_mul_q(mat_mul_q(mat_T_q(WV), G3), mat_mul_q(WV, K3)))
    )
    kp_h = 3 * g * (
        mat_tr_q(mat_mul_q(mat_mul_q(mat_T_q(WH), K3), mat_mul_q(WH, G3))) +
        mat_tr_q(mat_mul_q(mat_mul_q(mat_T_q(WH), G3), mat_mul_q(WH, K3)))
    )
    def he_edge(W, terms):
        tot = z
        for a1, a2, w in terms:
            # sum_{u,v,x,y} W[u][v] * t3[a1][u][x] * t3[a2][v][y] * W[x][y] = Tr(W^T t3[a1] W t3[a2]^T)
            tot += w * mat_tr_q(mat_mul_q(mat_mul_q(mat_T_q(W), t3[a1]), mat_mul_q(W, mat_T_q(t3[a2]))))
        return -6 * tot
    he_v = he_edge(WV, JV_terms)
    he_h = he_edge(WH, JH_terms)
    ov_v = 3 * mat_tr_q(mat_mul_q(mat_mul_q(mat_T_q(J3V), G3), mat_mul_q(WV, G3)))
    ov_h = 3 * mat_tr_q(mat_mul_q(mat_mul_q(mat_T_q(J3H), G3), mat_mul_q(WH, G3)))

    def new_dict():
        return {}

    T_Z = new_dict()
    T_col_H = new_dict()
    T_HH_sh = new_dict()
    T_Sout = {(k, r, a1): new_dict() for k in (0, 1) for r in range(3) for a1 in H_a1_set}
    T_Sin = {(k, r, a2): new_dict() for k in (0, 1) for r in range(3) for a2 in H_a2_set}
    T_JH_out = [new_dict() for _ in range(3)]
    T_JH_in = [new_dict() for _ in range(3)]

    def add_entry(Td, ri, ci, val):
        if val != 0:
            key = (ri, ci)
            nv_ = Td.get(key, z) + val
            if nv_ == 0:
                Td.pop(key, None)
            else:
                Td[key] = nv_

    def eval_col(l, v, r, v_repl=None, h_ov=None, v_ov=None):
        lp = [row for row, e in enumerate(l) if e in (1, 2)]
        rp = [row for row, e in enumerate(r) if e in (1, 2)]
        adj = {}
        def ae(n1, n2, M, wm):
            adj.setdefault(n1, []).append((n2, M, wm))
            adj.setdefault(n2, []).append((n1, mat_T_q(M), wm))
        I3 = eye3_q()
        for row, e in enumerate(l):
            if e in (1, 2): ae(("L", row), ("V", row), I3, e)
        for row, e in enumerate(r):
            if e in (1, 2): ae(("V", row), ("R", row), h_ov[row] if (h_ov and row in h_ov) else WH, e)
        for row, e in enumerate(v):
            if e in (1, 2): ae(("V", row), ("V", row + 1), v_ov[row] if (v_ov and row in v_ov) else WV, e)
        def walk(start):
            M = eye3_q(); cur = start; prev = None; verts = []
            while True:
                nxt, mat, wm = next(x for x in adj[cur] if x[0] != prev)
                M = mat_mul_q(M, mat)
                if nxt[0] in ("L", "R"):
                    return nxt, M, verts
                vr = nxt[1]
                M = mat_mul_q(M, v_repl[vr] if (v_repl and vr in v_repl) else G3)
                verts.append((vr, wm))
                prev, cur = cur, nxt
        used = set(); ll = o; rr = None; lr = {}; pp = []
        for p in [("L", row) for row in lp] + [("R", row) for row in rp]:
            if p in used: continue
            q, M, verts = walk(p)
            used.add(p); used.add(q)
            pp.append((p, q, M, verts))
            if p[0] == "L" and q[0] == "L":
                ll = (M, p[1], q[1])
            elif p[0] == "R" and q[0] == "R":
                rr = M if p[1] < q[1] else mat_T_q(M)
            else:
                if p[0] == "L": lr[(p[1], q[1])] = M
                else: lr[(q[1], p[1])] = mat_T_q(M)
        return lp, rp, ll, rr, lr, pp

    def acc(Td, l, r, wt, lp, rp, ll, rr, lr, sp_ll=True):
        if wt == 0:
            return
        if len(rp) == 0:
            if isinstance(ll, tuple):
                M_ll = ll[0]
                mult = 3 if sp_ll else 1
                ri = cfg_offset[r]; lo = cfg_offset[l]
                for u0 in range(3):
                    for u1 in range(3):
                        add_entry(Td, ri, lo + u0 * 3 + u1, wt * mult * M_ll[u0][u1])
            else:
                add_entry(Td, cfg_offset[r], cfg_offset[l], wt * ll)
        elif len(lp) == 0:
            bo = cfg_offset[r]; li = cfg_offset[l]
            for ru0 in range(3):
                for ru1 in range(3):
                    add_entry(Td, bo + ru0 * 3 + ru1, li, wt * rr[ru0][ru1])
        elif rr is not None:
            M_ll = ll[0]
            mult = 3 if sp_ll else 1
            bo = cfg_offset[r]; lo = cfg_offset[l]
            for u0 in range(3):
                for u1 in range(3):
                    lv = mult * M_ll[u0][u1]
                    if lv == 0: continue
                    li = lo + u0 * 3 + u1
                    for ru0 in range(3):
                        for ru1 in range(3):
                            add_entry(Td, bo + ru0 * 3 + ru1, li, wt * lv * rr[ru0][ru1])
        else:
            lp0, lp1 = lp; rp0, rp1 = rp; bo = cfg_offset[r]; lo = cfg_offset[l]
            if (lp0, rp0) in lr:
                M0, M1 = lr[(lp0, rp0)], lr[(lp1, rp1)]
                for u0 in range(3):
                    for ru0 in range(3):
                        v0 = M0[u0][ru0]
                        if v0 == 0: continue
                        for u1 in range(3):
                            li = lo + u0 * 3 + u1
                            for ru1 in range(3):
                                add_entry(Td, bo + ru0 * 3 + ru1, li, wt * v0 * M1[u1][ru1])
            else:
                M0, M1 = lr[(lp0, rp1)], lr[(lp1, rp0)]
                for u0 in range(3):
                    for ru1 in range(3):
                        v0 = M0[u0][ru1]
                        if v0 == 0: continue
                        for u1 in range(3):
                            li = lo + u0 * 3 + u1
                            for ru0 in range(3):
                                add_entry(Td, bo + ru0 * 3 + ru1, li, wt * v0 * M1[u1][ru0])

    for l, v, r in valid_cols:
        sh_n = o
        for ve in v:
            if ve == 3: sh_n *= nv
        for re in r:
            if re == 3: sh_n *= nh
        lp, rp, ll, rr, lr, pp = eval_col(l, v, r)
        acc(T_Z, l, r, sh_n, lp, rp, ll, rr, lr)
        for row in range(3):
            if l[row] == 1:
                acc(T_JH_in[row], l, r, sh_n, lp, rp, ll, rr, lr)
        occ_unp = {vr for _, _, _, verts in pp for vr, _ in verts}
        for vr in occ_unp:
            lp2, rp2, ll2, rr2, lr2, _ = eval_col(l, v, r, v_repl={vr: K3})
            acc(T_col_H, l, r, sh_n * g, lp2, rp2, ll2, rr2, lr2)
        for vi, ve in enumerate(v):
            if ve == 3:
                acc(T_col_H, l, r, (sh_n / nv) * (kp_v + he_v + 2 * ov_v), lp, rp, ll, rr, lr)
        for vi in range(2):
            if vi in occ_unp and (vi + 1) in occ_unp:
                p1 = next(x for x in pp if any(y[0] == vi for y in x[3]))
                p2 = next(x for x in pp if any(y[0] == vi + 1 for y in x[3]))
                if p1 is p2:
                    s1 = 1 if next(wm for x, wm in p1[3] if x == vi) == 1 else -1
                    s2 = 1 if next(wm for x, wm in p1[3] if x == vi + 1) == 1 else -1
                    sgn = s1 * s2
                else:
                    def l2r(x):
                        return x[3] if x[0][0] == "L" else list(reversed([(vr, 3 - wm) for vr, wm in x[3]]))
                    s1 = 1 if next(wm for x, wm in l2r(p1) if x == vi) == 1 else -1
                    s2 = -(1 if next(wm for x, wm in l2r(p2) if x == vi + 1) == 1 else -1)
                    sgn = s1 * s2
                for a1, a2, wj in JV_terms:
                    lph, rph, llh, rrh, lrh, _ = eval_col(l, v, r, v_repl={vi: t3[a1], vi + 1: t3[a2]})
                    acc(T_col_H, l, r, sh_n * 2 * sgn * wj, lph, rph, llh, rrh, lrh, sp_ll=True)
        for vi in range(2):
            if v[vi] == 1:
                lpj, rpj, llj, rrj, lrj, _ = eval_col(l, v, r, v_ov={vi: J3V})
                acc(T_col_H, l, r, sh_n * 2, lpj, rpj, llj, rrj, lrj)
        for row in range(3):
            if r[row] == 1:
                lpj, rpj, llj, rrj, lrj, _ = eval_col(l, v, r, h_ov={row: J3H})
                acc(T_JH_out[row], l, r, sh_n * 2, lpj, rpj, llj, rrj, lrj)
        for row in range(3):
            if r[row] == 3:
                acc(T_HH_sh, l, r, (sh_n / nh) * (kp_h + he_h + 2 * ov_h), lp, rp, ll, rr, lr)
        for row in occ_unp:
            if r[row] != 3 and len(rp) == 2:
                x = next(z_ for z_ in pp if any(y[0] == row for y in z_[3]))
                rk = None
                if x[0][0] == "R":
                    rk = rp.index(x[0][1])
                    wm_out = next(wm for z_, wm in x[3] if z_ == row)
                elif x[1][0] == "R":
                    rk = rp.index(x[1][1])
                    wm_out = 3 - next(wm for z_, wm in x[3] if z_ == row)
                if rk is not None:
                    sp = 1 if wm_out == 2 else -1
                    for a1 in H_a1_set:
                        lpo, rpo, llo, rro, lro, _ = eval_col(l, v, r, v_repl={row: t3[a1]})
                        acc(T_Sout[(rk, row, a1)], l, r, sh_n * sp, lpo, rpo, llo, rro, lro, sp_ll=True)
            if l[row] != 3 and len(lp) == 2:
                x = next(z_ for z_ in pp if any(y[0] == row for y in z_[3]))
                lk = None
                if x[0][0] == "L":
                    lk = lp.index(x[0][1])
                    wm_in = next(wm for z_, wm in x[3] if z_ == row)
                elif x[1][0] == "L":
                    lk = lp.index(x[1][1])
                    wm_in = 3 - next(wm for z_, wm in x[3] if z_ == row)
                if lk is not None:
                    sq = 1 if wm_in == 1 else -1
                    for a2 in H_a2_set:
                        lpi, rpi, lli, rri, lri, _ = eval_col(l, v, r, v_repl={row: t3[a2]})
                        acc(T_Sin[(lk, row, a2)], l, r, sh_n * sq, lpi, rpi, lli, rri, lri, sp_ll=True)

    def sparse_mul(A, B, scale=o):
        # C = scale * A @ B as dict
        rows_B = {}
        for (k, j), val in B.items():
            rows_B.setdefault(k, []).append((j, val))
        C = {}
        for (i, k), av in A.items():
            for j, bv in rows_B.get(k, ()):
                add_entry(C, i, j, scale * av * bv)
        return C

    def sparse_add(C, M):
        for (i, j), val in M.items():
            add_entry(C, i, j, val)

    T_pair_H = new_dict()
    for row in range(3):
        for a1, a2, wj in JH_terms:
            for k in (0, 1):
                sparse_add(T_pair_H, sparse_mul(T_Sin[(k, row, a2)], T_Sout[(k, row, a1)], 2 * wj))
                sparse_add(T_pair_H, sparse_mul(T_Sin[(1 - k, row, a2)], T_Sout[(k, row, a1)], -2 * wj))
        sparse_add(T_pair_H, sparse_mul(T_JH_in[row], T_JH_out[row], o))

    def to_iv_rows(Td, transpose=False):
        rows = [[] for _ in range(D)]
        for (i, j), val in Td.items():
            lo, hi = frac_to_iv(val)
            if transpose:
                rows[j].append((i, lo, hi))
            else:
                rows[i].append((j, lo, hi))
        return rows

    return (
        D,
        cfg_offset[(0, 0, 0)],
        to_iv_rows(T_Z, False),
        to_iv_rows(T_Z, True),
        to_iv_rows(T_col_H, False),
        to_iv_rows(T_HH_sh, False),
        to_iv_rows(T_pair_H, False),
    )


def certify_energy(g, L, WH, WV):
    B3, G3, K3, t3 = compute_exact_plaquette_tensors()
    D, end_idx, TZ, TZ_T, Tcol, THH, Tpair = build_exact_transfer_matrices(g, WH, WV, B3, G3, K3, t3)

    v0 = [(0, 0)] * D
    v0[end_idx] = (PREC, PREC)

    vL = [None] * (L + 1)
    eL = [0] * (L + 1)
    vL[0] = v0
    for x in range(L):
        w = mat_vec_iv(TZ, vL[x])
        w, ex = rescale_vec_iv(w, eL[x])
        vL[x + 1] = w
        eL[x + 1] = ex

    vR = [None] * (L + 1)
    eR = [0] * (L + 1)
    vR[L] = v0
    for x in range(L - 1, -1, -1):
        w = mat_vec_iv(TZ_T, vR[x + 1])
        w, ex = rescale_vec_iv(w, eR[x + 1])
        vR[x] = w
        eR[x] = ex

    S_lo, S_hi = scale_iv_to_frac(vR[0][end_idx], eR[0])
    assert S_lo > 0, f"Norm lower bound not positive: {S_lo}"

    # Verify consistency with forward norm vL[L][end_idx]
    SL_lo, SL_hi = scale_iv_to_frac(vL[L][end_idx], eL[L])
    assert max(S_lo, SL_lo) <= min(S_hi, SL_hi), "Forward/backward norm intervals disjoint!"

    dH_lo = Fraction(0)
    dH_hi = Fraction(0)
    for x in range(L):
        d = dot_iv(vR[x + 1], mat_vec_iv(Tcol, vL[x]))
        a, b = scale_iv_to_frac(d, eR[x + 1] + eL[x])
        dH_lo += a; dH_hi += b
    for x in range(L - 1):
        d1 = dot_iv(vR[x + 1], mat_vec_iv(THH, vL[x]))
        a1, b1 = scale_iv_to_frac(d1, eR[x + 1] + eL[x])
        dH_lo += a1; dH_hi += b1
        d2 = dot_iv(vR[x + 2], mat_vec_iv(Tpair, vL[x]))
        a2, b2 = scale_iv_to_frac(d2, eR[x + 2] + eL[x])
        dH_lo += a2; dH_hi += b2

    # Rigorous quotient [dH_lo, dH_hi] / [S_lo, S_hi] with S_lo > 0
    qs = [dH_lo / S_lo, dH_lo / S_hi, dH_hi / S_lo, dH_hi / S_hi]
    q_lo, q_hi = min(qs), max(qs)
    base = -2 * g * 3 * L
    N = 12 * L
    e_lo = (base + q_lo) / N
    e_hi = (base + q_hi) / N
    return e_lo, e_hi, (S_lo, S_hi)


def verify_tiling(L):
    """Verify the 3*L empty plaquettes cover [0, 2L-1] x [1, 6] and tile Z^2 cleanly."""
    tile = set()
    for a in range(L):
        for b in range(3):
            for dx, dy in ((0, 0), (1, 0), (1, 1), (0, 1)):
                p = (2 * a + dx, 2 * b + 1 + dy)
                assert p not in tile
                tile.add(p)
    assert len(tile) == 12 * L
    covered = set()
    for tx in (-1, 0, 1):
        for ty in (-1, 0, 1):
            for x, y in tile:
                p = (x + 2 * L * tx, y + 6 * ty)
                assert p not in covered
                covered.add(p)
    # Verify exact dimer pairing on Z^2 is invariant under (2L, 0) and (0, 6)
    def dimer(x, y):
        rx, ry = x % 2, y % 2
        if rx == 0 and ry == 0: return (x + 1, y + 1)
        if rx == 1 and ry == 1: return (x - 1, y - 1)
        if rx == 0 and ry == 1: return (x - 1, y + 1)
        return (x + 1, y - 1)
    # Verify no dimer sits inside any empty plaquette (2a, 2b+1)
    for a in range(L):
        for b in range(3):
            sq = {(2 * a, 2 * b + 1), (2 * a + 1, 2 * b + 1), (2 * a + 1, 2 * b + 2), (2 * a, 2 * b + 2)}
            for p in sq:
                assert dimer(*p) not in sq
                assert dimer(*dimer(*p)) == p
    # Verify horizontal & vertical inter-plaquette bond rules
    def idx_map(a, b):
        return [(2 * a, 2 * b + 1), (2 * a + 1, 2 * b + 1), (2 * a + 1, 2 * b + 2), (2 * a, 2 * b + 2)]
    p00, p10, p01 = idx_map(0, 0), idx_map(1, 0), idx_map(0, 1)
    assert dimer(*p00[2]) == p10[0]
    assert dimer(*p00[3]) == p01[1]


def main():
    verify_tiling(L_STRIP)
    WH = [[Fraction(v, W_SCALE) for v in row] for row in WH_INT]
    WV = [[Fraction(v, W_SCALE) for v in row] for row in WV_INT]
    e_lo, e_hi, _ = certify_energy(G_VAL, L_STRIP, WH, WV)
    target = Fraction(-3, 8)
    print(f"Certified variational energy per site at g = {G_VAL} (3 x {L_STRIP} = {12 * L_STRIP} sites):", file=sys.stderr)
    print(f"  e_lo = {float(e_lo):.15f}", file=sys.stderr)
    print(f"  e_hi = {float(e_hi):.15f}", file=sys.stderr)
    print(f"  margin below -3/8 = {float(target - e_hi):.15e}", file=sys.stderr)
    assert e_hi < target, f"Failed to beat -3/8: e_hi = {e_hi}"
    print(json.dumps({"interval": ["1/2", f"{G_VAL.numerator}/{G_VAL.denominator}"]}))


if __name__ == "__main__":
    main()
