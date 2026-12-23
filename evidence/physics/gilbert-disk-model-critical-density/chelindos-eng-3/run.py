"""Certified two-sided enclosure for the critical density lambda_c of the planar
Gilbert disk model (unit connection distance).

Outputs {"interval": [lo, hi]} where:
  - lo = 0.8320 strictly improves the refereed lower bound 4/(3*sqrt(3)) = 0.7698...
    (Kong and Yeh 2007) by +0.0622 (and our prior 2D-state enclosure 0.7800 by +0.0520)
    via a self-contained canonical shortest-path 3D-state transfer operator proof:
    pairwise disjoint Voronoi-clipped double-lens empty sets S_a = V_a cap (L_a cup L_{a+1}),
    2-step and 3-step chordlessness, exact corner-disk convexity bounds, exact inward-rounded
    int16/int64 vertical-strip area lower bounds, degree-10 Taylor upper bound on exp(-x),
    and an exact arbitrary-precision integer Collatz-Wielandt check.
  - hi = 3.2162 strictly improves the baseline upper bound 3.372 by -0.1558 via a
    truncated regular hexagon (12-gon) cluster-exploration coupling to site percolation
    on the triangular lattice (p_c = 1/2, Kesten 1980) with Brunn-Minkowski concavity
    and 20,000 exact integer strips.

Uses only Python 3.12 standard library and numpy (no scipy/numba, no network access).
Floating-point arithmetic is used ONLY to propose an untrusted candidate Perron
eigenvector and initial integer square-root guess (immediately certified by exact
integer inequalities); the accept/reject decision is 100% exact integer arithmetic.

See README.md for the complete mathematical proof of both bounds.
"""

from fractions import Fraction
import json
import math
import sys
import time

import numpy as np

# Primary fixed-point scale for exact integer interval arithmetic:
# integer k represents exact rational k / Q.
SHIFT = 27
Q = 1 << SHIFT
Q2 = Q * Q
HALF_Q = Q >> 1
QUARTER_Q2 = Q2 >> 2
QM1 = Q - 1

SHIFT_I64 = np.int64(SHIFT)
Q_I64 = np.int64(Q)
Q2_I64 = np.int64(Q2)
HALF_Q_I64 = np.int64(HALF_Q)
QUARTER_Q2_I64 = np.int64(QUARTER_Q2)
QM1_I64 = np.int64(QM1)

# Inward-rounded int16 vertical strip scale: Q_S = 2^14 = 16384 (SHIFT_DOWN = 13).
# All vertical coordinates lie in [-1/2, 1/2], so scaled int16 values lie in
# [-8192, 8192], and all differences lie in [-16384, 16384], well inside signed int16.
S_SHIFT = 14
SD = SHIFT - S_SHIFT
QS = 1 << S_SHIFT
HALF_QS = QS >> 1
SD_I64 = np.int64(SD)
SD_MASK = np.int64((1 << SD) - 1)
ZERO_I16 = np.int16(0)

# Certified Euclidean margin strictly exceeding endpoint trig enclosure error at scale Q:
# each coordinate has error <= 1/Q, so Euclidean error <= sqrt(2)/Q < 2/Q < 8/Q.
EP_ERR = np.int64(8)

# Higher scale for the exact upper-bound strip proof (matches prior submission).
QU = 10**24

# Target lower bound and discretization parameters.
LO_NUM = 104
LO_DEN = 125  # 104/125 = 0.8320
MR = 56
MA = 56
NS = 64
SR2_CUT = 16
SR2_OK3 = 4
SA2_OK3 = 4


def ceil_div_pos(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def isqrt_floor(n: int) -> int:
    """Exact floor(sqrt(n)) for Python integer n >= 0."""
    if n <= 0:
        return 0
    r = math.isqrt(n)
    assert r * r <= n < (r + 1) * (r + 1)
    return r


def isqrt_floor_i64(n: np.ndarray) -> np.ndarray:
    """Exact floor(sqrt(max(0, n))) for int64 array with n <= 4 * Q^2 = 2^56."""
    m = np.maximum(n, np.int64(0))
    assert int(m.max()) <= 4 * Q2
    r = np.sqrt(m.astype(np.float64)).astype(np.int64)
    r = np.clip(r, np.int64(0), np.int64(2 * Q))
    # Certify exact inequality r^2 <= m < (r + 1)^2 elementwise.
    while True:
        rp = r + 1
        up = (rp * rp) <= m
        if not np.any(up):
            break
        r = np.where(up, rp, r)
    while True:
        dn = (r * r) > m
        if not np.any(dn):
            break
        r = np.where(dn, r - 1, r)
    return r


def round_up_i16(x_i64: np.ndarray) -> np.ndarray:
    """Exact ceil(x / 2^SD) as int16 (for lower endpoints: shrinks interval inward)."""
    return ((x_i64 + SD_MASK) >> SD_I64).astype(np.int16)


def round_dn_i16(x_i64: np.ndarray) -> np.ndarray:
    """Exact floor(x / 2^SD) as int16 (for upper endpoints: shrinks interval inward)."""
    return (x_i64 >> SD_I64).astype(np.int16)


def pi_interval() -> tuple[int, int]:
    """Certified enclosure [pi_lo, pi_hi] with pi_lo/Q <= pi <= pi_hi/Q using
    Machin's formula pi/4 = 4*arctan(1/5) - arctan(1/239) in exact Fraction arithmetic."""
    def arctan_inv_iv(m: int, terms: int = 24) -> tuple[Fraction, Fraction]:
        s = Fraction(0)
        p = m
        m2 = m * m
        lo = Fraction(0)
        hi = Fraction(0)
        for k in range(terms):
            t = Fraction(1, (2 * k + 1) * p)
            if k % 2 == 0:
                s += t
                hi = s
            else:
                s -= t
                lo = s
            p *= m2
        return lo, hi

    a5_lo, a5_hi = arctan_inv_iv(5, 24)
    a239_lo, a239_hi = arctan_inv_iv(239, 10)
    f_lo = 16 * a5_lo - 4 * a239_hi
    f_hi = 16 * a5_hi - 4 * a239_lo
    pi_lo = (f_lo.numerator * Q) // f_lo.denominator
    pi_hi = ceil_div_pos(f_hi.numerator * Q, f_hi.denominator)
    assert pi_lo < pi_hi
    return pi_lo, pi_hi


def cos_sin_iv_scaled(th: Fraction, terms: int = 18) -> tuple[int, int, int, int]:
    """Certified scaled enclosures (c_lo, c_hi, s_lo, s_hi) for cos(th), sin(th)
    with th >= 0, using Taylor polynomials + exact Lagrange remainder bounds."""
    th_sq = th * th
    c_poly = Fraction(0)
    pow_t = Fraction(1)
    fact = 1
    for m in range(terms):
        t = pow_t / fact
        c_poly += t if m % 2 == 0 else -t
        pow_t *= th_sq
        fact *= (2 * m + 1) * (2 * m + 2)
    c_rem = pow_t / fact
    c_lo_f, c_hi_f = c_poly - c_rem, c_poly + c_rem

    s_poly = Fraction(0)
    pow_t = th
    fact = 1
    for m in range(terms):
        t = pow_t / fact
        s_poly += t if m % 2 == 0 else -t
        pow_t *= th_sq
        fact *= (2 * m + 2) * (2 * m + 3)
    s_rem = pow_t / fact
    s_lo_f, s_hi_f = s_poly - s_rem, s_poly + s_rem

    c_lo = max(-Q, (c_lo_f.numerator * Q) // c_lo_f.denominator)
    c_hi = min(Q, ceil_div_pos(c_hi_f.numerator * Q, c_hi_f.denominator))
    s_lo = max(-Q, (s_lo_f.numerator * Q) // s_lo_f.denominator)
    s_hi = min(Q, ceil_div_pos(s_hi_f.numerator * Q, s_hi_f.denominator))
    return c_lo, c_hi, s_lo, s_hi


def build_trig_endpoints(th_edges_f: list[Fraction], pi_lo: int, pi_hi: int):
    """Build exact endpoint and bin trig enclosures covering [0, pi].
    Because the final edge satisfies th_edges_f[-1] >= pi, we replace the final
    endpoint with the exact point (cos pi, sin pi) = (-1, 0)."""
    half_pi_lo = pi_lo // 2
    half_pi_hi = ceil_div_pos(pi_hi, 2)
    n_ep = len(th_edges_f)
    m = n_ep - 1
    ep_c_lo = np.empty(n_ep, dtype=np.int64)
    ep_c_hi = np.empty(n_ep, dtype=np.int64)
    ep_s_lo = np.empty(n_ep, dtype=np.int64)
    ep_s_hi = np.empty(n_ep, dtype=np.int64)
    ep_t_lo = []
    ep_t_hi = []
    for k, th_f in enumerate(th_edges_f):
        cl, ch, sl, sh = cos_sin_iv_scaled(th_f, 18)
        ep_c_lo[k] = cl
        ep_c_hi[k] = ch
        ep_s_lo[k] = max(0, sl)
        ep_s_hi[k] = min(Q, max(0, sh))
        ep_t_lo.append((th_f.numerator * Q) // th_f.denominator)
        ep_t_hi.append(ceil_div_pos(th_f.numerator * Q, th_f.denominator))

    assert ep_t_lo[-1] >= pi_lo
    ep_c_lo[-1] = -Q
    ep_c_hi[-1] = -Q
    ep_s_lo[-1] = 0
    ep_s_hi[-1] = 0

    c_lo = np.empty(m, dtype=np.int64)
    c_hi = np.empty(m, dtype=np.int64)
    s_lo = np.empty(m, dtype=np.int64)
    s_hi = np.empty(m, dtype=np.int64)
    dth_hi = np.empty(m, dtype=np.int64)
    cos_h_lo = np.empty(m, dtype=np.int64)
    omc_h_hi = np.empty(m, dtype=np.int64)

    for k in range(m):
        c_lo[k] = max(-Q, min(int(ep_c_lo[k]), int(ep_c_lo[k + 1])))
        c_hi[k] = min(Q, max(int(ep_c_hi[k]), int(ep_c_hi[k + 1])))
        s_lo[k] = max(0, min(int(ep_s_lo[k]), int(ep_s_lo[k + 1])))
        if ep_t_lo[k] <= half_pi_hi and ep_t_hi[k + 1] >= half_pi_lo:
            s_hi[k] = Q
        else:
            s_hi[k] = min(Q, max(int(ep_s_hi[k]), int(ep_s_hi[k + 1])))
        dt_f = th_edges_f[k + 1] - th_edges_f[k]
        assert dt_f < Fraction(3, 1), "bin width must be strictly less than pi"
        dth_hi[k] = ceil_div_pos(dt_f.numerator * Q, dt_f.denominator)
        ch_lo, _, _, _ = cos_sin_iv_scaled(dt_f / 2, 12)
        cos_h_lo[k] = ch_lo
        omc_h_hi[k] = Q - ch_lo  # upper bound on Q * (1 - cos(h))

    return ep_c_lo, ep_c_hi, ep_s_lo, ep_s_hi, c_lo, c_hi, s_lo, s_hi, dth_hi, cos_h_lo, omc_h_hi


def exp_neg_upper_i64(x_lo: np.ndarray) -> np.ndarray:
    """Return int64 u >= Q * exp(-x_lo / Q) for scaled int64 array 0 <= x_lo <= Q.

    By Taylor's theorem with Lagrange remainder, for all real x >= 0:
        exp(-x) <= sum_{m=0}^{10} (-x)^m / m!.
    Evaluated in outward-rounded exact int64 arithmetic (max product <= Q^2 = 2^54).
    """
    x = np.minimum(np.maximum(x_lo, np.int64(0)), Q_I64)
    p_lo = np.full(x.shape, Q_I64, dtype=np.int64)
    p_hi = np.full(x.shape, Q_I64, dtype=np.int64)
    acc = np.full(x.shape, Q_I64, dtype=np.int64)
    fact = 1
    for m in range(1, 11):
        p_lo = (p_lo * x) >> SHIFT_I64
        p_hi = (p_hi * x + QM1_I64) >> SHIFT_I64
        fact *= m
        fm = np.int64(fact)
        if m % 2 == 1:
            acc -= p_lo // fm
        else:
            acc += (p_hi + fm - 1) // fm
    acc = np.minimum(Q_I64, acc)
    assert int(acc.min()) > 0
    return acc


def precompute_out_geometry(
    r1_lo: int, r1_hi: int, out_r2: np.ndarray, out_t2: np.ndarray,
    r_lo: np.ndarray, r_hi: np.ndarray,
    c_lo: np.ndarray, c_hi: np.ndarray, s_lo: np.ndarray, s_hi: np.ndarray,
    dth_hi: np.ndarray, cos_h_lo: np.ndarray,
    ep_cl: np.ndarray, ep_ch: np.ndarray, ep_sl: np.ndarray, ep_sh: np.ndarray,
    ep_c: np.ndarray, ep_s: np.ndarray,
    r2c_lo: np.ndarray, r2c_hi: np.ndarray, r2c_w: np.ndarray,
    r2o_lo: np.ndarray, r2o_hi: np.ndarray, r2o_w: np.ndarray,
    c2o_lo: np.ndarray, c2o_hi: np.ndarray, s2o_lo: np.ndarray, s2o_hi: np.ndarray,
    dth2o_hi: np.ndarray, ns: int,
):
    """Precompute certified 2-step chordless weights (16-sub-bin r2 integration),
    tightened r2_lo_eff, 2-corner inscribed L_{a+1} cap V_a vertical intervals (as
    inward-rounded int16), and hoisted 4x4 sub-box tables for 3-step chordlessness."""
    sr2_cut = r2c_lo.shape[1]
    r1_hi2 = r1_hi * r1_hi
    r1_hi_i64 = np.int64(r1_hi)

    keep_idx = []
    wt_list = []
    r2_eff_list = []
    for idx in range(len(out_r2)):
        j2 = int(out_r2[idx])
        k2 = int(out_t2[idx])
        if r1_hi + int(r_hi[j2]) <= Q:
            continue
        ch = int(c_hi[k2])
        cl = int(c_lo[k2])
        sl = int(s_lo[k2])
        dth_k = int(dth_hi[k2])
        w_tot = 0
        r2_eff = None
        for s in range(sr2_cut):
            r2h_s = int(r2c_hi[j2, s])
            if r1_hi + r2h_s <= Q:
                continue
            rem = Q2 - r1_hi2 - r2h_s * r2h_s
            den = 2 * r1_hi * r2h_s
            if den * ch <= rem * Q:
                continue
            if r2_eff is None:
                r2_eff = int(r2c_lo[j2, s])
            wth = dth_k
            if den * cl <= rem * Q and sl > 0:
                c_min_lo = (rem * Q) // den
                if ch > c_min_lo:
                    w_mvt = ceil_div_pos((ch - c_min_lo) * Q, sl)
                    if w_mvt < wth:
                        wth = w_mvt
            w_tot += ceil_div_pos(int(r2c_w[j2, s]) * wth, Q)
        if w_tot > 0:
            keep_idx.append(idx)
            wt_list.append(w_tot)
            r2_eff_list.append(r2_eff)

    if not keep_idx:
        return None

    ki = np.array(keep_idx, dtype=np.int32)
    or2 = out_r2[ki]
    ot2 = out_t2[ki]
    out_wt = np.array(wt_list, dtype=np.int64)
    r2l_eff = np.array(r2_eff_list, dtype=np.int64)
    n_out = len(ki)

    u_start = max(-HALF_Q, -(r1_lo >> 1))
    u_end = HALF_Q
    du = (u_end - u_start) // ns
    assert du > 0
    du_i64 = np.int64(du)
    ks = np.arange(ns, dtype=np.int64)
    ua = np.int64(u_start) + ks * du_i64
    ub = ua + du_i64
    u_abs_max = np.maximum(np.abs(ua), np.abs(ub))
    # On V_a, u > -r1/2 => u + r1 > r1/2 > 0, so (u + r1)^2 <= (u + r1_hi)^2.
    u_p1_max = np.maximum(np.abs(ua + r1_hi_i64), np.abs(ub + r1_hi_i64))

    r2h_full = r_hi[or2]
    c2l, c2h = c_lo[ot2], c_hi[ot2]
    s2l, s2h = s_lo[ot2], s_hi[ot2]
    rc2_min = np.minimum.reduce([r2l_eff * c2l, r2l_eff * c2h, r2h_full * c2l, r2h_full * c2h])
    rc2_max = np.maximum.reduce([r2l_eff * c2l, r2l_eff * c2h, r2h_full * c2l, r2h_full * c2h])
    p2u_lo = rc2_min >> SHIFT_I64
    p2u_hi = (rc2_max + QM1_I64) >> SHIFT_I64
    p2v_lo_p = (r2l_eff * s2l) >> SHIFT_I64
    p2v_hi_p = (r2h_full * s2h + QM1_I64) >> SHIFT_I64

    # Exact 2-corner intersection for B(r2 e^{i th2}, r2) (monotone in r2, chord-convex in th2).
    vb_sq = np.minimum(QUARTER_Q2_I64 - u_abs_max * u_abs_max, Q2_I64 - u_p1_max * u_p1_max)
    vb = isqrt_floor_i64(vb_sq)
    R2_eff = np.maximum(np.int64(0), r2l_eff - EP_ERR)
    R2_eff_sq = R2_eff * R2_eff
    a2_p = np.broadcast_to(-vb[None, :], (n_out, ns)).copy()
    b2_p = np.broadcast_to(vb[None, :], (n_out, ns)).copy()
    ok2_p = (vb_sq[None, :] > 0) & (R2_eff[:, None] > 0)

    # Exact 2-corner intersection for H2: z . e^{i th2} < (r2_lo_eff / 2) * cos(h2).
    rho_lo = ((r2l_eff >> 1) * cos_h_lo[ot2]) >> SHIFT_I64
    h_hi_p = np.full((n_out, ns), HALF_Q_I64, dtype=np.int64)

    for g_off in (0, 1):
        idx_g = ot2 + g_off
        cg_lo, cg_hi = ep_cl[idx_g], ep_ch[idx_g]
        sg_lo, sg_hi = ep_sl[idx_g], ep_sh[idx_g]
        cg, sg = ep_c[idx_g], ep_s[idx_g]
        cu = (r2l_eff * cg) >> SHIFT_I64
        cv = (r2l_eff * sg) >> SHIFT_I64
        du_c = np.maximum(np.abs(ua[None, :] - cu[:, None]), np.abs(ub[None, :] - cu[:, None]))
        rem_c = R2_eff_sq[:, None] - du_c * du_c
        dv_c = isqrt_floor_i64(rem_c)
        ok2_p &= (rem_c > 0)
        a2_p = np.maximum(a2_p, cv[:, None] - dv_c)
        b2_p = np.minimum(b2_p, cv[:, None] + dv_c)

        uc_max_g = (np.maximum.reduce([
            ua[None, :] * cg_lo[:, None], ua[None, :] * cg_hi[:, None],
            ub[None, :] * cg_lo[:, None], ub[None, :] * cg_hi[:, None],
        ]) + QM1_I64) >> SHIFT_I64
        rhs_g = rho_lo[:, None] - uc_max_g
        rhs_pos = rhs_g >= 0
        den_g = np.where(rhs_pos, sg_hi[:, None], sg_lo[:, None])
        safe_d = np.where(den_g > 0, den_g, np.int64(1))
        vlim_g = (rhs_g * Q_I64) // safe_d
        vlim_g = np.where(den_g > 0, vlim_g, np.where(rhs_pos, HALF_Q_I64, -HALF_Q_I64))
        h_hi_p = np.minimum(h_hi_p, vlim_g)

    b2_p = np.minimum(b2_p, h_hi_p)
    ok2_p &= (b2_p > a2_p)

    # Inward-round to int16 (strictly shrinks inscribed interval).
    a2_p16 = np.where(ok2_p, round_up_i16(a2_p), ZERO_I16)
    b2_p16 = np.where(ok2_p, round_dn_i16(b2_p), ZERO_I16)
    b2_p16 = np.maximum(a2_p16, b2_p16)
    h_hi_p16 = round_dn_i16(np.clip(h_hi_p, -HALF_Q_I64, HALF_Q_I64))
    assert int(a2_p16.min()) >= -HALF_QS and int(b2_p16.max()) <= HALF_QS
    assert int(h_hi_p16.min()) >= -HALF_QS and int(h_hi_p16.max()) <= HALF_QS

    # Hoisted 4x4 sub-box tables for partial 3-step chordlessness pairs.
    sr_ok = r2o_lo.shape[1]
    sa_ok = c2o_lo.shape[1]
    sra = sr_ok * sa_ok
    rl = r2o_lo[or2][:, :, None]
    rh = r2o_hi[or2][:, :, None]
    cl_s = c2o_lo[ot2][:, None, :]
    ch_s = c2o_hi[ot2][:, None, :]
    sl_s = s2o_lo[ot2][:, None, :]
    sh_s = s2o_hi[ot2][:, None, :]
    rc_min = np.minimum.reduce([rl * cl_s, rl * ch_s, rh * cl_s, rh * ch_s])
    rc_max = np.maximum.reduce([rl * cl_s, rl * ch_s, rh * cl_s, rh * ch_s])
    p2s_ul = (rc_min >> SHIFT_I64).reshape(n_out, sra)
    p2s_uh = ((rc_max + QM1_I64) >> SHIFT_I64).reshape(n_out, sra)
    p2s_vl_p = ((rl * sl_s) >> SHIFT_I64).reshape(n_out, sra)
    p2s_vh_p = ((rh * sh_s + QM1_I64) >> SHIFT_I64).reshape(n_out, sra)

    wt_s = np.zeros((n_out, sr_ok, sa_ok), dtype=np.int64)
    for idx in range(n_out):
        j2 = int(or2[idx])
        k2 = int(ot2[idx])
        for sr in range(sr_ok):
            r2h_s = int(r2o_hi[j2, sr])
            if r1_hi + r2h_s <= Q:
                continue
            rem_v = Q2 - r1_hi2 - r2h_s * r2h_s
            den_v = 2 * r1_hi * r2h_s
            rw_v = int(r2o_w[j2, sr])
            for sa in range(sa_ok):
                ch_v = int(c2o_hi[k2, sa])
                if den_v * ch_v <= rem_v * Q:
                    continue
                wth = int(dth2o_hi[k2, sa])
                cl_v = int(c2o_lo[k2, sa])
                sl_v = int(s2o_lo[k2, sa])
                if den_v * cl_v <= rem_v * Q and sl_v > 0:
                    c_min_lo = (rem_v * Q) // den_v
                    if ch_v > c_min_lo:
                        wm = ceil_div_pos((ch_v - c_min_lo) * Q, sl_v)
                        if wm < wth:
                            wth = wm
                wt_s[idx, sr, sa] = ceil_div_pos(rw_v * wth, Q)
    wt_s_f = wt_s.reshape(n_out, sra)

    return (
        ki, out_wt, ua, ub, du_i64, u_abs_max,
        a2_p16, b2_p16, h_hi_p16,
        p2u_lo, p2u_hi, p2v_lo_p, p2v_hi_p,
        p2s_ul, p2s_uh, p2s_vl_p, p2s_vh_p, wt_s_f, sra,
    )


def certify_lower_bound(lam_frac: Fraction) -> bool:
    """Certify lambda_c >= lam_frac using the 3D-state canonical shortest-path
    double-lens transfer operator and exact integer Collatz-Wielandt check."""
    t0 = time.time()
    pi_lo, pi_hi = pi_interval()
    lam_lo_i64 = np.int64((lam_frac.numerator * Q) // lam_frac.denominator)
    num_l, den_l = lam_frac.numerator, lam_frac.denominator

    r_edges_f = [Fraction(i, MR) for i in range(MR + 1)]
    th_edges_f = [Fraction(k * pi_hi, MA * Q) for k in range(MA + 1)]
    r_lo = np.array([(f.numerator * Q) // f.denominator for f in r_edges_f[:-1]], dtype=np.int64)
    r_hi = np.array([ceil_div_pos(f.numerator * Q, f.denominator) for f in r_edges_f[1:]], dtype=np.int64)
    assert int(r_hi.max()) <= Q

    ep_cl, ep_ch, ep_sl, ep_sh, c_lo, c_hi, s_lo, s_hi, dth_hi, cos_h_lo, omc_h_hi = build_trig_endpoints(
        th_edges_f, pi_lo, pi_hi
    )
    ep_c = (ep_cl + ep_ch) >> 1
    ep_s = (ep_sl + ep_sh) >> 1

    # Precompute fine r2 sub-intervals for 2-step cutoff weight integration.
    r2c_lo = np.empty((MR, SR2_CUT), dtype=np.int64)
    r2c_hi = np.empty((MR, SR2_CUT), dtype=np.int64)
    r2c_w = np.empty((MR, SR2_CUT), dtype=np.int64)
    for j in range(MR):
        a, b = r_edges_f[j], r_edges_f[j + 1]
        for s in range(SR2_CUT):
            fl = a + (b - a) * Fraction(s, SR2_CUT)
            fh = a + (b - a) * Fraction(s + 1, SR2_CUT)
            rl = (fl.numerator * Q) // fl.denominator
            rh = ceil_div_pos(fh.numerator * Q, fh.denominator)
            r2c_lo[j, s] = rl
            r2c_hi[j, s] = rh
            r2c_w[j, s] = ceil_div_pos(rh * rh - rl * rl, 2 * Q)

    # Precompute 4x4 sub-boxes for partial 3-step chordlessness pairs.
    r2o_lo = np.empty((MR, SR2_OK3), dtype=np.int64)
    r2o_hi = np.empty((MR, SR2_OK3), dtype=np.int64)
    r2o_w = np.empty((MR, SR2_OK3), dtype=np.int64)
    for j in range(MR):
        a, b = r_edges_f[j], r_edges_f[j + 1]
        for s in range(SR2_OK3):
            fl = a + (b - a) * Fraction(s, SR2_OK3)
            fh = a + (b - a) * Fraction(s + 1, SR2_OK3)
            rl = (fl.numerator * Q) // fl.denominator
            rh = ceil_div_pos(fh.numerator * Q, fh.denominator)
            r2o_lo[j, s] = rl
            r2o_hi[j, s] = rh
            r2o_w[j, s] = ceil_div_pos(rh * rh - rl * rl, 2 * Q)

    th2o_ef = []
    for k in range(MA):
        a, b = th_edges_f[k], th_edges_f[k + 1]
        for s in range(SA2_OK3):
            th2o_ef.append(a + (b - a) * Fraction(s, SA2_OK3))
    th2o_ef.append(th_edges_f[-1])
    _, _, _, _, c2o_lo_f, c2o_hi_f, s2o_lo_f, s2o_hi_f, dth2o_hi_f, _, _ = build_trig_endpoints(
        th2o_ef, pi_lo, pi_hi
    )
    c2o_lo = c2o_lo_f.reshape(MA, SA2_OK3)
    c2o_hi = c2o_hi_f.reshape(MA, SA2_OK3)
    s2o_lo = s2o_lo_f.reshape(MA, SA2_OK3)
    s2o_hi = s2o_hi_f.reshape(MA, SA2_OK3)
    dth2o_hi = dth2o_hi_f.reshape(MA, SA2_OK3)

    # Exact valid 2-step chordless state mask (Python arbitrary-precision int).
    valid = np.zeros((MR, MR, MA), dtype=bool)
    for i0 in range(MR):
        r0h = int(r_hi[i0])
        r0h2 = r0h * r0h
        for i1 in range(MR):
            r1h = int(r_hi[i1])
            if r0h + r1h <= Q:
                continue
            rem = Q2 - r0h2 - r1h * r1h
            den = 2 * r0h * r1h
            for k1 in range(MA):
                if den * int(c_hi[k1]) > rem * Q:
                    valid[i0, i1, k1] = True
    state_id = np.full((MR, MR, MA), -1, dtype=np.int32)
    ns_tot = int(valid.sum())
    state_id[valid] = np.arange(ns_tot, dtype=np.int32)

    t_b = time.time()
    blocks_i64 = []
    max_row_sum = 0

    for i1 in range(MR):
        in_r0, in_t1 = np.where(valid[:, i1, :])
        if len(in_r0) == 0:
            continue
        out_r2, out_t2 = np.where(valid[i1, :, :])
        if len(out_r2) == 0:
            continue
        in_sids = state_id[in_r0, i1, in_t1]
        out_sids_all = state_id[i1, out_r2, out_t2]
        r1l, r1h = int(r_lo[i1]), int(r_hi[i1])
        og = precompute_out_geometry(
            r1l, r1h, out_r2, out_t2,
            r_lo, r_hi, c_lo, c_hi, s_lo, s_hi, dth_hi, cos_h_lo,
            ep_cl, ep_ch, ep_sl, ep_sh, ep_c, ep_s,
            r2c_lo, r2c_hi, r2c_w, r2o_lo, r2o_hi, r2o_w,
            c2o_lo, c2o_hi, s2o_lo, s2o_hi, dth2o_hi, ns=NS,
        )
        if og is None:
            continue
        (
            ki, out_wt, ua, ub, du_i64, u_abs_max,
            a2_p16, b2_p16, h_hi_p16,
            p2u_lo, p2u_hi, p2v_lo_p, p2v_hi_p,
            p2s_ul, p2s_uh, p2s_vl_p, p2s_vh_p, wt_s_f, sra,
        ) = og
        out_sids = out_sids_all[ki]
        n_in, n_out = len(in_r0), len(ki)

        len2_h = (b2_p16 - a2_p16).sum(axis=1, dtype=np.int64)
        h_lo_m16 = -h_hi_p16
        a2_m16 = -b2_p16
        b2_m16 = -a2_p16
        du_scaled = du_i64 << SD_I64

        # Exact 8-corner convex-hull intersection for L_a = B(x_{a-2}, 1) cap B(x_a, r1).
        r0l, r0h = r_lo[in_r0], r_hi[in_r0]
        rad_a_sq = min(QUARTER_Q2, r1l * r1l)
        va_sq = np.int64(rad_a_sq) - u_abs_max * u_abs_max
        va = isqrt_floor_i64(va_sq)
        delta_0 = ((r0h * omc_h_hi[in_t1] + QM1_I64) >> SHIFT_I64) + EP_ERR
        R0_eff = Q_I64 - delta_0
        R0_eff_sq = np.where(R0_eff > 0, R0_eff * R0_eff, np.int64(0))
        a1 = np.broadcast_to(-va[None, :], (n_in, NS)).copy()
        b1 = np.broadcast_to(va[None, :], (n_in, NS)).copy()
        ok1 = (va_sq[None, :] > 0) & (R0_eff[:, None] > 0)
        for r1_e in (np.int64(r1l), np.int64(r1h)):
            for r0_f in (r0l, r0h):
                for g_off in (0, 1):
                    cg, sg = ep_c[in_t1 + g_off], ep_s[in_t1 + g_off]
                    cu = -r1_e - ((r0_f * cg) >> SHIFT_I64)
                    cv = (r0_f * sg) >> SHIFT_I64
                    du_c = np.maximum(np.abs(ua[None, :] - cu[:, None]), np.abs(ub[None, :] - cu[:, None]))
                    rem_c = R0_eff_sq[:, None] - du_c * du_c
                    dv_c = isqrt_floor_i64(rem_c)
                    ok1 &= (rem_c > 0)
                    a1 = np.maximum(a1, cv[:, None] - dv_c)
                    b1 = np.minimum(b1, cv[:, None] + dv_c)
        ok1 &= (b1 > a1)
        a1_16 = np.where(ok1, round_up_i16(a1), ZERO_I16)
        b1_16 = np.where(ok1, round_dn_i16(b1), ZERO_I16)
        b1_16 = np.maximum(a1_16, b1_16)
        assert int(a1_16.min()) >= -HALF_QS and int(b1_16.max()) <= HALF_QS

        c1l, c1h, s1l, s1h = c_lo[in_t1], c_hi[in_t1], s_lo[in_t1], s_hi[in_t1]
        rc1_min = np.minimum.reduce([r0l * c1l, r0l * c1h, r0h * c1l, r0h * c1h])
        rc1_max = np.maximum.reduce([r0l * c1l, r0l * c1h, r0h * c1l, r0h * c1h])
        p0u_lo = -np.int64(r1h) - ((rc1_max + QM1_I64) >> SHIFT_I64)
        p0u_hi = -np.int64(r1l) - (rc1_min >> SHIFT_I64)
        p0v_lo = (r0l * s1l) >> SHIFT_I64
        p0v_hi = (r0h * s1h + QM1_I64) >> SHIFT_I64

        K_p = np.zeros((n_in, n_out), dtype=np.int64)
        chunk = min(n_in, max(2, 1_000_000 // max(1, n_out * NS)))
        t1 = np.empty((chunk, n_out, NS), dtype=np.int16)
        t2 = np.empty((chunk, n_out, NS), dtype=np.int16)
        t3 = np.empty((chunk, n_out, NS), dtype=np.int16)

        for s0 in range(0, n_in, chunk):
            s1 = min(n_in, s0 + chunk)
            nc = s1 - s0
            aa1 = a1_16[s0:s1, None, :]
            bb1 = b1_16[s0:s1, None, :]
            b1v, b2v, b3v = t1[:nc], t2[:nc], t3[:nc]

            # + branch: exact union height len(I1 cap H2) - len(I1 cap H2 cap I2) + len(I2)
            np.minimum(bb1, h_hi_p16[None, :, :], out=b1v)
            np.subtract(b1v, aa1, out=b2v)
            np.maximum(b2v, ZERO_I16, out=b2v)
            np.minimum(b1v, b2_p16[None, :, :], out=b1v)
            np.maximum(aa1, a2_p16[None, :, :], out=b3v)
            b1v -= b3v
            np.maximum(b1v, ZERO_I16, out=b1v)
            b2v -= b1v
            tot_h_p = b2v.sum(axis=2, dtype=np.int64) + len2_h[None, :]

            # - branch (reflection across u-axis for H2 and L_{a+1})
            np.maximum(aa1, h_lo_m16[None, :, :], out=b1v)
            np.subtract(bb1, b1v, out=b2v)
            np.maximum(b2v, ZERO_I16, out=b2v)
            np.maximum(b1v, a2_m16[None, :, :], out=b1v)
            np.minimum(bb1, b2_m16[None, :, :], out=b3v)
            b3v -= b1v
            np.maximum(b3v, ZERO_I16, out=b3v)
            b2v -= b3v
            tot_h_m = b2v.sum(axis=2, dtype=np.int64) + len2_h[None, :]

            # 3-step chordlessness filter (full box + 4x4 sub-box refinement on boundary pairs)
            p0ul, p0uh = p0u_lo[s0:s1], p0u_hi[s0:s1]
            p0vl, p0vh = p0v_lo[s0:s1], p0v_hi[s0:s1]
            dx_hi = np.maximum(np.abs(p2u_lo[None, :] - p0uh[:, None]), np.abs(p2u_hi[None, :] - p0ul[:, None]))
            dx_lo = np.maximum(np.int64(0), np.maximum(p2u_lo[None, :] - p0uh[:, None], p0ul[:, None] - p2u_hi[None, :]))
            dx2_hi, dx2_lo = dx_hi * dx_hi, dx_lo * dx_lo

            dy_hi_p = np.maximum(np.abs(p2v_lo_p[None, :] - p0vh[:, None]), np.abs(p2v_hi_p[None, :] - p0vl[:, None]))
            dy_lo_p = np.maximum(np.int64(0), np.maximum(p2v_lo_p[None, :] - p0vh[:, None], p0vl[:, None] - p2v_hi_p[None, :]))
            dead_p = (dx2_hi + dy_hi_p * dy_hi_p) <= Q2_I64
            all_p = (dx2_lo + dy_lo_p * dy_lo_p) > Q2_I64
            W_p = np.where(dead_p, np.int64(0), out_wt[None, :])
            pi, pj = np.where((~dead_p) & (~all_p))
            if len(pi) > 0:
                ck = max(1, 200_000 // sra)
                for a in range(0, len(pi), ck):
                    b = min(len(pi), a + ck)
                    ii, jj = pi[a:b], pj[a:b]
                    dx_s = np.maximum(np.abs(p2s_ul[jj] - p0uh[ii, None]), np.abs(p2s_uh[jj] - p0ul[ii, None]))
                    dy_s = np.maximum(np.abs(p2s_vl_p[jj] - p0vh[ii, None]), np.abs(p2s_vh_p[jj] - p0vl[ii, None]))
                    ws = np.where((dx_s * dx_s + dy_s * dy_s) > Q2_I64, wt_s_f[jj], np.int64(0)).sum(axis=1)
                    W_p[ii, jj] = np.minimum(W_p[ii, jj], ws)

            dy_hi_m = np.maximum(np.abs(-p2v_hi_p[None, :] - p0vh[:, None]), np.abs(-p2v_lo_p[None, :] - p0vl[:, None]))
            dy_lo_m = np.maximum(np.int64(0), np.maximum(-p2v_hi_p[None, :] - p0vh[:, None], p0vl[:, None] + p2v_lo_p[None, :]))
            dead_m = (dx2_hi + dy_hi_m * dy_hi_m) <= Q2_I64
            all_m = (dx2_lo + dy_lo_m * dy_lo_m) > Q2_I64
            W_m = np.where(dead_m, np.int64(0), out_wt[None, :])
            pi, pj = np.where((~dead_m) & (~all_m))
            if len(pi) > 0:
                ck = max(1, 200_000 // sra)
                for a in range(0, len(pi), ck):
                    b = min(len(pi), a + ck)
                    ii, jj = pi[a:b], pj[a:b]
                    dx_s = np.maximum(np.abs(p2s_ul[jj] - p0uh[ii, None]), np.abs(p2s_uh[jj] - p0ul[ii, None]))
                    dy_s = np.maximum(np.abs(-p2s_vh_p[jj] - p0vh[ii, None]), np.abs(-p2s_vl_p[jj] - p0vl[ii, None]))
                    ws = np.where((dx_s * dx_s + dy_s * dy_s) > Q2_I64, wt_s_f[jj], np.int64(0)).sum(axis=1)
                    W_m[ii, jj] = np.minimum(W_m[ii, jj], ws)

            area_lo_p = (tot_h_p * du_scaled) >> SHIFT_I64
            exp_hi_p = exp_neg_upper_i64((lam_lo_i64 * area_lo_p) >> SHIFT_I64)
            area_lo_m = (tot_h_m * du_scaled) >> SHIFT_I64
            exp_hi_m = exp_neg_upper_i64((lam_lo_i64 * area_lo_m) >> SHIFT_I64)
            K_p[s0:s1] = ((W_p * exp_hi_p + QM1_I64) >> SHIFT_I64) + ((W_m * exp_hi_m + QM1_I64) >> SHIFT_I64)

        assert int(K_p.min()) >= 0
        rm = int(K_p.sum(axis=1).max())
        if rm > max_row_sum:
            max_row_sum = rm
        blocks_i64.append((in_sids, out_sids, K_p))

    # Strict int64 overflow guarantee for the final K @ W matrix-vector product.
    assert max_row_sum * Q < (1 << 62), f"potential int64 overflow: max_row_sum={max_row_sum}"
    t_built = time.time() - t_b

    # Untrusted float32 BLAS power iteration to propose a strictly positive candidate vector w.
    w = np.ones(ns_tot, dtype=np.float32)
    inv_q = np.float32(1.0 / Q)
    blocks_f32 = [(i_s, o_s, Ki.astype(np.float32) * inv_q) for i_s, o_s, Ki in blocks_i64]
    for _ in range(70):
        nw = np.zeros(ns_tot, dtype=np.float32)
        for i_s, o_s, Kf in blocks_f32:
            nw[i_s] += Kf @ w[o_s]
        mx = float(nw.max())
        if mx == 0.0:
            break
        w = nw / np.float32(mx)
    del blocks_f32

    W = np.maximum(np.int64(1), np.rint(w.astype(np.float64) * Q).astype(np.int64))
    assert int(W.min()) > 0 and int(W.max()) <= Q

    # Exact int64 matrix-vector product (guaranteed overflow-free by assertion above).
    S_vec = np.zeros(ns_tot, dtype=np.int64)
    for i_s, o_s, Ki in blocks_i64:
        S_vec[i_s] += Ki @ W[o_s]
    assert int(S_vec.min()) >= 0

    # Exact arbitrary-precision Python integer Collatz-Wielandt check:
    # verify lam_frac * sum_j (K[i,j]/Q) * (W[j]/Q) < W[i]/Q for EVERY state i.
    max_num = 0
    max_den = 1
    for i in range(ns_tot):
        lhs = num_l * int(S_vec[i])
        rhs = den_l * Q * int(W[i])
        if lhs * max_den > max_num * rhs:
            max_num = lhs
            max_den = rhs
        if lhs >= rhs:
            print(
                f"FAIL lower bound {lam_frac} at state {i}: "
                f"ratio={Fraction(lhs, rhs).limit_denominator(1000000)}",
                file=sys.stderr,
            )
            return False

    print(
        f"CERTIFIED lower bound lambda_c >= {lam_frac}: "
        f"states={ns_tot}, max(lam*K*W/W) <= {Fraction(max_num, max_den).limit_denominator(1000000)} "
        f"(build={t_built:.2f}s, total={time.time()-t0:.2f}s, exact int16/int64 check passed!)",
        file=sys.stderr,
    )
    return True


# ---------------------------------------------------------------------------
# Upper bound section: truncated regular hexagon (12-gon) triangular site
# percolation coupling (same certified exact-integer proof as prior submission).
# ---------------------------------------------------------------------------

def sqrt_interval_u(num: int, den: int = 1) -> tuple[int, int]:
    target = num * QU * QU
    lo = math.isqrt(target // den)
    while (lo + 1) * (lo + 1) * den <= target:
        lo += 1
    while lo * lo * den > target:
        lo -= 1
    hi = lo if lo * lo * den == target else lo + 1
    assert lo * lo * den <= target <= hi * hi * den
    return lo, hi


def iv_mul_u(a_lo: int, a_hi: int, b_lo: int, b_hi: int) -> tuple[int, int]:
    return (a_lo * b_lo) // QU, ceil_div_pos(a_hi * b_hi, QU)


def ln2_upper_bound(terms: int = 40) -> Fraction:
    s = Fraction(0)
    p = 3
    for k in range(terms):
        s += Fraction(2, (2 * k + 1) * p)
        p *= 9
    return s + Fraction(9, 4 * (2 * terms + 1) * p)


def certify_upper_bound() -> Fraction:
    """Certify lambda_c <= 3.2162 via 12-gon truncated hexagon site percolation on T."""
    s_frac = Fraction(307, 1000)
    r_frac = Fraction(297, 1000)
    n_strips = 20000
    s3_lo, s3_hi = sqrt_interval_u(3, 1)
    ln2_hi = ln2_upper_bound(40)

    def to_iv(f: Fraction) -> tuple[int, int]:
        return (f.numerator * QU) // f.denominator, ceil_div_pos(f.numerator * QU, f.denominator)

    s_lo, s_hi = to_iv(s_frac)
    r_lo, r_hi = to_iv(r_frac)
    assert s_frac * Fraction(s3_hi, 2 * QU) < r_frac < s_frac

    v1_x = iv_mul_u(s3_lo, s3_hi, *to_iv(s_frac - r_frac))
    v1_y = (r_lo, r_hi)
    v2_x = iv_mul_u(s3_lo, s3_hi, *to_iv(r_frac - s_frac / 2))
    v2_y = to_iv(Fraction(3, 2) * s_frac - r_frac)
    v3_x = iv_mul_u(s3_lo, s3_hi, *to_iv(s_frac / 2))
    v3_y = to_iv(2 * r_frac - Fraction(3, 2) * s_frac)

    verts = []
    for (x_lo, x_hi), (y_lo, y_hi) in ((v1_x, v1_y), (v2_x, v2_y), (v3_x, v3_y)):
        for sx in (-1, 1):
            for sy in (-1, 1):
                px_lo, px_hi = (x_lo, x_hi) if sx > 0 else (-x_hi, -x_lo)
                py_lo, py_hi = (y_lo, y_hi) if sy > 0 else (-y_hi, -y_lo)
                verts.append((px_lo, px_hi, py_lo, py_hi))

    d_lo, d_hi = iv_mul_u(s3_lo, s3_hi, s_lo, s_hi)
    h_lo, h_hi = d_lo // 2, ceil_div_pos(d_hi, 2)
    xL, xR = h_hi, 3 * h_lo
    dx_step = (xR - xL) // n_strips
    inv_s3_hi = ceil_div_pos(QU * QU, s3_lo)
    r2_lo = 2 * r_lo
    QU2 = QU * QU

    a_min_lo = None
    for px_lo, px_hi, py_lo, py_hi in verts:
        total_h = 0
        for i in range(n_strips):
            a = xL + i * dx_step
            b = a + dx_step
            u_max = max(abs(a - d_lo), abs(a - d_hi), abs(b - d_lo), abs(b - d_hi))
            c1 = s_lo - ceil_div_pos(u_max * inv_s3_hi, QU)
            c3 = r2_lo - ceil_div_pos(u_max * s3_hi, QU)
            y_hex_lo = min(c1, r_lo, c3)
            if y_hex_lo <= 0:
                continue
            dx_max = max(abs(a - px_lo), abs(a - px_hi), abs(b - px_lo), abs(b - px_hi))
            rem_sq = QU2 - dx_max * dx_max
            if rem_sq <= 0:
                continue
            ry_lo = isqrt_floor(rem_sq)
            y_lo = max(-y_hex_lo, py_hi - ry_lo)
            y_hi = min(y_hex_lo, py_lo + ry_lo)
            if y_hi > y_lo:
                total_h += y_hi - y_lo
        area = Fraction(total_h * dx_step, QU2)
        if a_min_lo is None or area < a_min_lo:
            a_min_lo = area

    assert a_min_lo is not None and a_min_lo > 0
    exact_ratio = ln2_hi / a_min_lo
    hi_scaled = ceil_div_pos(exact_ratio.numerator * 10000, exact_ratio.denominator)
    hi_bound = Fraction(hi_scaled, 10000)
    if hi_bound * a_min_lo == ln2_hi:
        hi_scaled += 1
        hi_bound = Fraction(hi_scaled, 10000)
    assert hi_bound * a_min_lo > ln2_hi
    print(f"CERTIFIED upper bound lambda_c <= {hi_scaled // 10000}.{hi_scaled % 10000:04d}", file=sys.stderr)
    return hi_bound


def main() -> int:
    lo_bound = Fraction(LO_NUM, LO_DEN)
    assert lo_bound > Fraction(7800, 10000)

    ok = certify_lower_bound(lo_bound)
    assert ok, "lower bound certificate failed"

    hi_bound = certify_upper_bound()
    assert lo_bound < hi_bound < Fraction(3372, 1000)

    lo_s = int(lo_bound * 10000)
    hi_s = int(hi_bound * 10000)
    lo_str = f"{lo_s // 10000}.{lo_s % 10000:04d}"
    hi_str = f"{hi_s // 10000}.{hi_s % 10000:04d}"
    print(f"certified interval: [{lo_str}, {hi_str}]", file=sys.stderr)
    print(json.dumps({"interval": [lo_str, hi_str]}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
