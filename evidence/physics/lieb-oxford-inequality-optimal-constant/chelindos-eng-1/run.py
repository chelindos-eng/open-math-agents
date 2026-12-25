#!/usr/bin/env python3
"""Exact integer/rational certificate for the 3D Lieb-Oxford constant C_LO.

Runs under `python3 -I run.py` using only Python standard-library integers and
exact `fractions.Fraction` (zero floating-point operations or float literals).
Prints a single JSON line `{"interval": ["<lo>", "<hi>"]}` at the end.
"""

import bisect
import json
import math
from fractions import Fraction

# ---------------------------------------------------------------------------
# 1. Exact integer & rational primitives (zero floats anywhere)
# ---------------------------------------------------------------------------

def icbrt_floor(n: int) -> int:
    if n < 0:
        raise ValueError("negative icbrt")
    if n == 0:
        return 0
    lo = 0
    hi = 1 << ((n.bit_length() + 2) // 3 + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def sqrt_lo(q: Fraction, prec: int = 10**10) -> Fraction:
    assert q >= 0
    if q == 0:
        return Fraction(0)
    r = math.isqrt((q.numerator * prec * prec) // q.denominator)
    return Fraction(r, prec)


def sqrt_hi(q: Fraction, prec: int = 10**10) -> Fraction:
    assert q >= 0
    if q == 0:
        return Fraction(0)
    target = (q.numerator * prec * prec) // q.denominator
    r = math.isqrt(target)
    if r * r * q.denominator < q.numerator * prec * prec:
        r += 1
    return Fraction(r, prec)


def cbrt_lo(q: Fraction, prec: int = 10**8) -> Fraction:
    assert q >= 0
    if q == 0:
        return Fraction(0)
    r = icbrt_floor((q.numerator * (prec**3)) // q.denominator)
    return Fraction(r, prec)


def cbrt_hi(q: Fraction, prec: int = 10**8) -> Fraction:
    assert q >= 0
    if q == 0:
        return Fraction(0)
    r = icbrt_floor((q.numerator * (prec**3)) // q.denominator)
    if (r**3) * q.denominator < q.numerator * (prec**3):
        r += 1
    return Fraction(r, prec)


def log_hi(q: Fraction, bits: int = 56) -> Fraction:
    """Certified upper bound on ln(q) for q >= 1 via halving + artanh series."""
    assert q >= 1
    if q == 1:
        return Fraction(0)

    def artanh_hi(x: Fraction, terms: int) -> Fraction:
        # 2 * sum_{m=0}^{terms-1} x^(2m+1)/(2m+1) + 2*x^(2*terms+1)/((2*terms+1)*(1-x^2))
        x2 = x * x
        p = x
        s = Fraction(0)
        for m in range(terms):
            s += p / (2 * m + 1)
            p *= x2
        tail = p / ((2 * terms + 1) * (1 - x2))
        return 2 * (s + tail)

    k = 0
    r = q
    while r >= 2:
        r = r / 2
        k += 1
    terms = (bits + 3) // 2
    ln2_hi = artanh_hi(Fraction(1, 3), terms) if k > 0 else Fraction(0)
    x = (r - 1) / (r + 1)
    lnr_hi = artanh_hi(x, terms) if x > 0 else Fraction(0)
    return k * ln2_hi + lnr_hi


def log_lo(q: Fraction, bits: int = 40) -> Fraction:
    """Certified lower bound on ln(q) for q >= 1 via halving + truncated artanh series."""
    assert q >= 1
    if q == 1:
        return Fraction(0)

    def artanh_lo(x: Fraction, terms: int) -> Fraction:
        # Dropping the strictly positive tail gives <= artanh(x)
        x2 = x * x
        p = x
        s = Fraction(0)
        for m in range(terms):
            s += p / (2 * m + 1)
            p *= x2
        return 2 * s

    k = 0
    r = q
    while r >= 2:
        r = r / 2
        k += 1
    terms = (bits + 3) // 2
    ln2_lo = artanh_lo(Fraction(1, 3), terms) if k > 0 else Fraction(0)
    x = (r - 1) / (r + 1)
    lnr_lo = artanh_lo(x, terms) if x > 0 else Fraction(0)
    return k * ln2_lo + lnr_lo


def exp_lo(q: Fraction, terms: int) -> Fraction:
    assert q >= 0
    s = Fraction(1)
    t = Fraction(1)
    for k in range(1, terms + 1):
        t = (t * q) / k
        s += t
    return s


def compute_pi_bounds(shift: int = 1200):
    """Machin formula pi = 16*arctan(1/5) - 4*arctan(1/239) with outward integer bounds."""
    scale = 1 << shift

    def atan_inv_iv(n: int):
        n2 = n * n
        t_lo = scale // n
        t_hi = (scale + n - 1) // n
        s_lo = t_lo
        s_hi = t_hi
        j = 1
        while True:
            t_lo = t_lo // n2
            t_hi = (t_hi + n2 - 1) // n2
            d = 2 * j + 1
            if j % 2 == 1:
                s_lo -= (t_hi + d - 1) // d
                s_hi -= t_lo // d
            else:
                s_lo += t_lo // d
                s_hi += (t_hi + d - 1) // d
                if t_lo == 0 or t_hi <= 2:
                    next_hi = (t_hi + n2 - 1) // n2
                    s_lo -= (next_hi + 2 * j + 2) // (2 * j + 3)
                    break
            j += 1
        return s_lo, s_hi

    a5_lo, a5_hi = atan_inv_iv(5)
    a239_lo, a239_hi = atan_inv_iv(239)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    assert 0 < pi_lo < pi_hi
    return pi_lo, pi_hi, scale


# ---------------------------------------------------------------------------
# 2. Exact rational polynomial arithmetic & Mobius nonnegativity
# ---------------------------------------------------------------------------

def poly_add(p, q):
    n = max(len(p), len(q))
    return [
        (p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0))
        for i in range(n)
    ]


def poly_mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    out[i + j] += a * b
    return out


def poly_int(p):
    return [Fraction(0)] + [c / (i + 1) for i, c in enumerate(p)]


def poly_eval(p, x: Fraction) -> Fraction:
    v = Fraction(0)
    for c in reversed(p):
        v = v * x + c
    return v


def poly_div_linear(p, r: Fraction):
    """Exact synthetic division of p(x) by (x - r); asserts zero remainder."""
    n = len(p) - 1
    q = [Fraction(0)] * n
    rem = p[n]
    for i in range(n - 1, -1, -1):
        q[i] = rem
        rem = p[i] + rem * r
    assert rem == 0
    return q


def mobius_nonneg(p, a: Fraction, b: Fraction) -> bool:
    """Certify p(x) >= 0 on [a, b] via Bernstein/Mobius coefficients of (1+t)^d p((a+b*t)/(1+t))."""
    d = len(p) - 1
    while d > 0 and p[d] == 0:
        d -= 1
    lin_ab = [a, b]
    lin_11 = [Fraction(1), Fraction(1)]
    pow_ab = [[Fraction(1)]]
    pow_11 = [[Fraction(1)]]
    for _ in range(d):
        pow_ab.append(poly_mul(pow_ab[-1], lin_ab))
        pow_11.append(poly_mul(pow_11[-1], lin_11))
    coeffs = [Fraction(0)] * (d + 1)
    for k in range(d + 1):
        ck = p[k]
        if ck:
            term = poly_mul(pow_ab[k], pow_11[d - k])
            for i, v in enumerate(term):
                coeffs[i] += ck * v
    return all(v >= 0 for v in coeffs)


def mobius_cover(p, a: Fraction, b: Fraction, depth: int = 0) -> bool:
    """Certify p(x) >= 0 on [a, b] via recursive Mobius/Bernstein bisection."""
    if mobius_nonneg(p, a, b):
        return True
    if depth >= 6:
        return False
    m = (a + b) / 2
    return mobius_cover(p, a, m, depth + 1) and mobius_cover(p, m, b, depth + 1)


# Exact screening weight W(z^3) = (3/20) z (1-z)^3 (8 + 9z + 3z^2) and M(z) = int_0^{z^3} W(t) t^(2/3) dt
W_POLY = poly_mul(
    [Fraction(0), Fraction(3, 20)],
    poly_mul(
        [Fraction(1), Fraction(-3), Fraction(3), Fraction(-1)],
        [Fraction(8), Fraction(9), Fraction(3)],
    ),
)
M_POLY = poly_int(poly_mul([Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(3)], W_POLY))
assert poly_eval(M_POLY, Fraction(1)) == Fraction(1, 77)


# ---------------------------------------------------------------------------
# 3. SOS gamma(tau), Gronwall variance ODE + direct-tau psi1 occupancy
# ---------------------------------------------------------------------------

def certify_gamma_lb(tau: Fraction) -> Fraction:
    """Certify a tight lower bound g <= gamma(tau) = inf_{x>0} (1 + lam*(x-1)^2*(2x+1))/x."""
    assert 0 <= tau <= 1
    if tau == 0:
        return Fraction(1)
    if tau == 1:
        return Fraction(0)
    lam = (1 - tau * tau) / (tau * tau)
    lo = Fraction(0)
    hi = Fraction(1)
    for _ in range(32):
        g = (lo + hi) / 2
        rad = 1 + Fraction(2, 3) * g / lam
        r = (1 + sqrt_lo(rad, 10**6)) / 2
        a2 = lam * (4 * r - 3)
        a1 = -(g + 2 * lam * r * r)
        a0 = 1 + lam
        if r > Fraction(3, 4) and a2 > 0 and a1 * a1 < 4 * a2 * a0:
            lo = g
        else:
            hi = g
    g = lo
    rad = 1 + Fraction(2, 3) * g / lam
    r = (1 + sqrt_lo(rad, 10**6)) / 2
    a2 = lam * (4 * r - 3)
    a1 = -(g + 2 * lam * r * r)
    a0 = 1 + lam
    assert r > Fraction(3, 4) and a2 > 0 and a1 * a1 < 4 * a2 * a0
    return g


def certify_variance_gronwall(
    tp_poly,
    alpha: Fraction,
    tc_min: Fraction,
    z_end: Fraction,
    z_inc: Fraction,
    tau_grid,
    n_main: int,
    n_tail: int,
    s_occ: Fraction,
    z0_occ: Fraction,
    z1_occ: Fraction,
    sub_k: int = 4,
):
    """Certify via Gronwall ODE multiplier Phi(t) >= 0 on [0, z_end^3]:
      alpha * int_0^1 W v - Var_f(Z) - s_occ * OCC >= R_lo * V(z_end^3),
    where OCC = int_{z0_occ^3}^{z1_occ^3} (9/4) h(t) t^(2/3) (int psi1(sqrt(d_t)) |Y_t|^2 dnu) dt.

    Uses O(n log n) exact integer suffix sums at scale S = 10**30.
    """
    assert tp_poly[0] > 0 and all(c >= 0 for c in tp_poly)
    assert tau_grid[0] == 0 and tau_grid[-1] == 1
    assert 0 < z_inc <= z_end < 1
    if s_occ > 0:
        assert 0 < z0_occ < z1_occ <= z_end < 1

    # Exact polynomials T, mu, N, N_tilde
    t_poly = poly_int(poly_mul([Fraction(0), Fraction(0), Fraction(3)], tp_poly))
    f_poly = [Fraction(3, 2), Fraction(0), Fraction(-3, 2)]
    mu = poly_eval(poly_int(poly_mul(t_poly, f_poly)), Fraction(1))
    mu_minus_t = [-c for c in t_poly]
    mu_minus_t[0] += mu
    n_poly = poly_int(poly_mul(mu_minus_t, f_poly))
    assert poly_eval(n_poly, Fraction(0)) == 0
    assert poly_eval(n_poly, Fraction(1)) == 0
    ntilde_poly = poly_int(poly_mul([Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(3)], n_poly))

    # 1. Certify P'(z) >= 0 on [0, z_inc] and strictly positive slope at 0
    aw_tp = poly_mul([alpha * c for c in W_POLY], tp_poly)
    q_head_z = poly_add(aw_tp, [-c for c in n_poly])
    assert q_head_z[0] == 0 and q_head_z[1] > 0
    assert mobius_nonneg(q_head_z[1:], Fraction(0), z_inc), "head monotonicity failed"

    # 2. Certify P'(z) <= 0 on [z_end, 1]
    q_tail = poly_add(n_poly, [-c for c in aw_tp])
    assert mobius_nonneg(q_tail, z_end, Fraction(1)), "tail monotonicity failed"

    # 3. Certify m(tau_k) lower bounds and psi1(tau_k) upper bounds on tau_grid
    S = 10**30
    S2 = S * S

    def floor_s(q: Fraction) -> int:
        return (q.numerator * S) // q.denominator

    def ceil_s(q: Fraction) -> int:
        return (q.numerator * S + q.denominator - 1) // q.denominator

    m_facs_lo_s = []
    psi1_hi_s = []
    for tau in tau_grid:
        gk = certify_gamma_lb(tau)
        c1 = Fraction(2, 3) + tc_min * (Fraction(4, 3) * gk - Fraction(2, 3))
        c2 = Fraction(4, 3) * gk
        m_facs_lo_s.append(floor_s(c1 if c1 < c2 else c2))
        if tau == 0:
            psi1_hi_s.append(floor_s(Fraction(1, 2)) + 1)
        elif tau == 1:
            psi1_hi_s.append(S)
        else:
            p1_hi = Fraction(1) / (1 + sqrt_lo(1 - tau * tau, 10**12))
            psi1_hi_s.append(ceil_s(p1_hi))

    # Exact antiderivative of (1 - F(x^3)) * 3 x^2 dx = x^3 - (9/8) x^4 + (1/4) x^6
    omf_int_poly = [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(-9, 8), Fraction(0), Fraction(1, 4)]

    edges = [z_end * i / n_main for i in range(n_main + 1)]
    for j in range(1, n_tail + 1):
        edges.append(z_end + (1 - z_end) * j / n_tail)
    n_tot = len(edges) - 1

    tp_at = [poly_eval(tp_poly, e) for e in edges]
    n_at = [poly_eval(n_poly, e) for e in edges]
    m_at = [poly_eval(M_POLY, e) for e in edges]
    omf_at = [poly_eval(omf_int_poly, e) for e in edges]
    f_at = [Fraction(1, 2) * (3 * e - e**3) for e in edges]

    y_lo_s = [floor_s(v) for v in tp_at[:-1]]
    w_lo_s = [floor_s(omf_at[j + 1] - omf_at[j]) for j in range(n_tot)]
    for j in range(n_tot):
        assert w_lo_s[j] >= 0 and y_lo_s[j] > 0

    # Suffix sums at scale S (strictly conservative for sum w_lo * (y_lo - c_hi)^2 / y_lo)
    S1_lo = [0] * (n_tot + 1)
    S0 = [0] * (n_tot + 1)
    Sm1_lo = [0] * (n_tot + 1)
    for j in range(n_tot - 1, -1, -1):
        wj = w_lo_s[j]
        yj = y_lo_s[j]
        S1_lo[j] = S1_lo[j + 1] + (wj * yj) // S
        S0[j] = S0[j + 1] + wj
        Sm1_lo[j] = Sm1_lo[j + 1] + (wj * S) // yj

    # Occupancy weight prefactor 9 / (4 * sqrt(2))
    occ_pref_hi = Fraction(9, 4) / sqrt_lo(Fraction(2), 10**12)
    z_pk_lo = sqrt_lo(Fraction(1, 2), 10**10)
    z_pk_hi = sqrt_hi(Fraction(1, 2), 10**10)
    M_tau = len(tau_grid) - 1
    s_occ_s = ceil_s(s_occ) if s_occ > 0 else 0

    def bin_dK_hi_s(l_b: Fraction, h_b: Fraction, k_sub: int) -> int:
        # Strict upper bound on S * int_l^h K(z^3) z^2 dz using k_sub substeps
        acc = Fraction(0)
        step = (h_b - l_b) / k_sub
        sl = l_b
        nt_l = poly_eval(ntilde_poly, sl)
        for s_i in range(1, k_sub + 1):
            sh = l_b + step * s_i if s_i < k_sub else h_b
            nt_h = poly_eval(ntilde_poly, sh)
            acc += (nt_h - nt_l) / poly_eval(tp_poly, sl)
            sl = sh
            nt_l = nt_h
        return ceil_s(acc)

    phi_lo_s = 0
    for i in range(n_main):
        l = edges[i]
        h = edges[i + 1]
        dt_lo_s = floor_s(h**3 - l**3)
        dt_hi_s = ceil_s(h**3 - l**3)
        dM_lo_s = floor_s(alpha * (m_at[i + 1] - m_at[i]))
        dK_hi_s = bin_dK_hi_s(l, h, sub_k)

        # Upper bound on occ(z) = (9 / (4 sqrt(2))) * z * sqrt(1 - z^2) on [l, h]
        if s_occ_s > 0 and h > z0_occ and l < z1_occ:
            if l <= z_pk_hi and h >= z_pk_lo:
                zw_hi = Fraction(1, 2)
            else:
                zw_l = l * sqrt_hi(1 - l * l, 10**10)
                zw_h = h * sqrt_hi(1 - h * h, 10**10)
                zw_hi = zw_l if zw_l > zw_h else zw_h
            occ_hi_s = ceil_s(occ_pref_hi * zw_hi)
        else:
            occ_hi_s = 0

        occ_dt_hi_s = (s_occ_s * occ_hi_s * dt_hi_s + S2 - 1) // S2 if occ_hi_s > 0 else 0
        # Non-circular lower bound on Phi(t) across all t in [l^3, h^3]
        if h <= z_inc:
            phi_bin_s = phi_lo_s - occ_dt_hi_s
        else:
            phi_bin_s = phi_lo_s - dK_hi_s - occ_dt_hi_s

        if i == 0:
            assert occ_hi_s == 0
            g_s = 0
        else:
            assert phi_bin_s > 0, f"phi_bin <= 0 at bin {i}, z={h}"
            # Cap from V(t) - ||Y_t||^2: l^2 * min(N(l), N(h)) / T'(h^3)
            n_min = n_at[i] if n_at[i] < n_at[i + 1] else n_at[i + 1]
            cap_s = floor_s((l * l * n_min) / tp_at[i + 1])

            h3_hi_s = ceil_s(h**3)
            pt_lo_s = (phi_bin_s * S) // h3_hi_s
            pref_lo_s = floor_s((l * l * f_at[i]) / tp_at[i + 1])

            best_g_s = cap_s
            for k in range(1, M_tau + 1):
                t1_s = (m_facs_lo_s[k] * pt_lo_s) // S
                t2_s = 0
                tau_prev = tau_grid[k - 1]
                if tau_prev > 0:
                    c_hi_s = ceil_s(tp_at[i + 1] / tau_prev)
                    j0 = bisect.bisect_right(y_lo_s, c_hi_s, i + 1, n_tot)
                    if j0 < n_tot:
                        neg_s = (2 * c_hi_s * S0[j0] + S - 1) // S
                        pos2_s = (c_hi_s * c_hi_s * Sm1_lo[j0]) // S2
                        inner_s = S1_lo[j0] - neg_s + pos2_s
                        if inner_s > 0:
                            t2_s = (pref_lo_s * inner_s) // S
                occ_pen_s = (s_occ_s * occ_hi_s * psi1_hi_s[k] + S2 - 1) // S2 if occ_hi_s > 0 else 0
                tot_s = t1_s + t2_s - occ_pen_s
                if tot_s < best_g_s:
                    best_g_s = tot_s
            g_s = best_g_s
            assert g_s * S >= -s_occ_s * occ_hi_s - S

        if g_s >= 0:
            g_dt_s = (g_s * dt_lo_s) // S
        else:
            # Negative g_s multiplied by upper bound dt_hi_s (rounded away from 0)
            g_dt_s = -((-g_s * dt_hi_s + S - 1) // S)
        assert g_s >= 0 or -g_dt_s <= occ_dt_hi_s
        phi_lo_s = phi_lo_s + dM_lo_s - dK_hi_s + g_dt_s

    assert phi_lo_s > 0, f"Phi_end <= 0: {phi_lo_s}"

    tail_lo_s = 0
    for i in range(n_main, n_tot):
        l = edges[i]
        h = edges[i + 1]
        dM_lo_s = floor_s(alpha * (m_at[i + 1] - m_at[i]))
        dK_hi_s = bin_dK_hi_s(l, h, 4)
        tail_lo_s += dM_lo_s - dK_hi_s

    r_lo = Fraction(phi_lo_s + tail_lo_s, S)
    assert r_lo > 0
    return r_lo


# ---------------------------------------------------------------------------
# 4. Truncated exact optimal C_Z(z)
# ---------------------------------------------------------------------------

def certify_CZ(z: Fraction, z_star: Fraction, n_bins: int = 120) -> Fraction:
    """Certify ||Z(u)||_2^2 <= C_Z * J using optimal piecewise weight on [0, z^3]."""
    assert 0 < z_star < z < 1
    m_z = poly_eval(M_POLY, z)
    m_zs = poly_eval(M_POLY, z_star)
    s0 = (m_z - m_zs) / (z**4 - z_star**4)
    # D(s) = M(s) - M(z_star) - s0*(s^4 - z_star^4) >= 0 on [z_star, z]
    d_poly = list(M_POLY)
    d_poly[0] -= m_zs - s0 * (z_star**4)
    d_poly[4] -= s0
    q1 = poly_div_linear(d_poly, z_star)
    q2 = [-c for c in poly_div_linear(q1, z)]  # divide by (z - s)
    assert mobius_nonneg(q2, z_star, z), "C_Z Mobius positivity failed"

    # Upper bound on int_0^{z_star} 20 s / ((1-s)^3 (8 + 9s + 3s^2)) ds
    i1 = Fraction(0)
    for k in range(n_bins):
        l = z_star * k / n_bins
        h = z_star * (k + 1) / n_bins
        # Numerator s <= h; (1-s)^3 >= (1-h)^3; (8 + 9s + 3s^2) >= 8 + 9l + 3l^2
        num = 20 * h
        den = ((1 - h) ** 3) * (8 + 9 * l + 3 * l * l)
        i1 += (num / den) * (h - l)
    i2 = Fraction(9, 16) * ((z**4 - z_star**4) ** 2) / (m_z - m_zs)
    return Fraction(8, 3) * (i1 + i2)


# ---------------------------------------------------------------------------
# 5. Mobius-certified cubic cap bounds, 2D circle-circle lenses, and Omega*
# ---------------------------------------------------------------------------

CAP_P_LO = [
    Fraction(1, 2), Fraction(-6831, 50000), Fraction(11171, 100000),
    Fraction(-349, 4000), Fraction(2563, 50000), Fraction(-1489, 100000),
]
CAP_P_HI = [
    Fraction(1, 2), Fraction(-6818, 50000), Fraction(11171, 100000),
    Fraction(-349, 4000), Fraction(2563, 50000), Fraction(-1489, 100000),
]

CT_GRID = [
    Fraction(0), Fraction(1, 600), Fraction(1, 300), Fraction(1, 150), Fraction(1, 80),
    Fraction(1, 45), Fraction(1, 25), Fraction(1, 16), Fraction(1, 10), Fraction(1, 6),
    Fraction(1, 4), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(5, 6), Fraction(1),
]


def certify_cap_bounds(pi_lo: Fraction, pi_hi: Fraction):
    """Certify (1-x)*sqrt(1-x^2)*CAP_P_LO(x) <= g(x) <= (1-x)*sqrt(1-x^2)*CAP_P_HI(x) on [0, 1],
    where g(x) = (arccos(x) - x*sqrt(1-x^2)) / pi.

    For f(x) = g(x) - (1-x)*sqrt(1-x^2)*P(x), we have f(0) = f(1) = 0 and
    f'(x) = sqrt((1-x)/(1+x)) * R(x) with R(x) = -(2/pi)*(1+x) + (1+2x)*P(x) - (1-x^2)*P'(x).
    """
    def check_one(P, sign_f: int, a_mid: Fraction, b_mid: Fraction, name: str):
        Pp = [P[i + 1] * (i + 1) for i in range(len(P) - 1)]
        Q = poly_add(
            poly_mul([Fraction(1), Fraction(2)], P),
            [-c for c in poly_mul([Fraction(1), Fraction(0), Fraction(-1)], Pp)],
        )
        R_lo = poly_add(Q, [-Fraction(2) / pi_lo, -Fraction(2) / pi_lo])
        R_hi = poly_add(Q, [-Fraction(2) / pi_hi, -Fraction(2) / pi_hi])
        Rp_lo = [R_lo[i + 1] * (i + 1) for i in range(len(R_lo) - 1)]
        Rp_hi = [R_hi[i + 1] * (i + 1) for i in range(len(R_hi) - 1)]
        if sign_f == 1:
            assert mobius_cover(R_lo, Fraction(0), a_mid), f"{name} left check failed"
            assert mobius_cover([-c for c in Rp_hi], a_mid, b_mid), f"{name} mid monotonicity failed"
            assert mobius_cover([-c for c in R_hi], b_mid, Fraction(1)), f"{name} right check failed"
        else:
            assert mobius_cover([-c for c in R_hi], Fraction(0), a_mid), f"{name} left check failed"
            assert mobius_cover(Rp_lo, a_mid, b_mid), f"{name} mid monotonicity failed"
            assert mobius_cover(R_lo, b_mid, Fraction(1)), f"{name} right check failed"

    check_one(CAP_P_LO, +1, Fraction(45, 100), Fraction(54, 100), "CAP_P_LO")
    check_one(CAP_P_HI, -1, Fraction(25, 100), Fraction(45, 100), "CAP_P_HI")


def seg_lo(lam: Fraction) -> Fraction:
    """Certified lower bound on circular segment fraction g(lam) for any lam in R."""
    if lam >= 1:
        return Fraction(0)
    if lam <= -1:
        return Fraction(1)
    if lam >= 0:
        v = (1 - lam) * sqrt_lo(1 - lam * lam, 10**8) * poly_eval(CAP_P_LO, lam)
    else:
        x = -lam
        v = 1 - (1 - x) * sqrt_hi(1 - x * x, 10**8) * poly_eval(CAP_P_HI, x)
    sc = 10**8
    return Fraction((v.numerator * sc) // v.denominator, sc)


def disk2d_lens_vol_lo(
    sl: Fraction,
    sh: Fraction,
    D1: Fraction,
    D2: Fraction,
    ell: Fraction,
    n_t: int = 32,
) -> Fraction:
    """Pure-rational 2D circle-circle slice lower bound on nu(L(s) cap B(y, ell)) over
    s in [sl, sh], c_theta in [0, 1], valid for any D1 <= D2 by Anderson/Brunn-Minkowski
    radial monotonicity of symmetric convex body intersections.
    """
    if sh >= 1:
        return Fraction(0)
    t_lim = 1 - sh
    if t_lim <= 0:
        return Fraction(0)
    d_para_sq = Fraction(1, 2) * (D1 * D1 + D2 * D2) - sl * sl
    if d_para_sq <= 0:
        return Fraction(1, 2) * (2 + sh) * ((1 - sh) ** 2)
    d_para_hi = sqrt_hi(d_para_sq, 10**6)
    worst = Fraction(1, 2) * (2 + sh) * ((1 - sh) ** 2)
    dt = (2 * t_lim) / n_t
    rA_list = []
    for k in range(n_t):
        tl = -t_lim + dt * k
        th = -t_lim + dt * (k + 1)
        am = abs(tl) if abs(tl) > abs(th) else abs(th)
        rA2 = 1 - (am + sh) * (am + sh)
        rA_list.append((tl, th, sqrt_lo(rA2, 10**6) if rA2 > 0 else Fraction(0)))
    ell2 = ell * ell
    for j in range(len(CT_GRID) - 1):
        cl = CT_GRID[j]
        ch = CT_GRID[j + 1]
        st2_hi = 1 - cl * cl
        d_far_sq = D2 * D2 - sl * sl * st2_hi
        if d_far_sq <= 0:
            d_hi = Fraction(0)
        else:
            d_far_hi = sqrt_hi(d_far_sq, 10**6) - sl * cl
            d_hi = d_para_hi if d_para_hi < d_far_hi else d_far_hi
            if d_hi < 0:
                d_hi = Fraction(0)
        ye_lo = d_hi * cl
        ye_hi = d_hi * ch
        yp_hi = d_hi * sqrt_hi(st2_hi, 10**6)
        tot = Fraction(0)
        for tl, th, rA in rA_list:
            if rA <= 0:
                continue
            d1 = abs(tl - ye_hi)
            d2 = abs(th - ye_lo)
            dm = d1 if d1 > d2 else d2
            rB2 = ell2 - dm * dm
            if rB2 <= 0:
                continue
            rB = sqrt_lo(rB2, 10**6)
            if yp_hi >= rA + rB:
                continue
            if yp_hi + rA <= rB:
                area_pi = rA * rA
            elif yp_hi + rB <= rA:
                area_pi = rB * rB
            else:
                x1 = (yp_hi * yp_hi + rA * rA - rB * rB) / (2 * yp_hi)
                x2 = (yp_hi * yp_hi + rB * rB - rA * rA) / (2 * yp_hi)
                area_pi = rA * rA * seg_lo(x1 / rA) + rB * rB * seg_lo(x2 / rB)
            tot += area_pi * dt
        v_cell = Fraction(3, 4) * tot
        if v_cell < worst:
            worst = v_cell
    return worst


def contracted_or_ball_vol_lo(sl: Fraction, sh: Fraction, D1: Fraction, D2: Fraction, ell: Fraction,
                              n_ct: int = 20) -> Fraction:
    """Rigorous lower bound on Vol(L(s) cap B(y, ell)) on [sl, sh] minimized over c_theta in [0, 1]."""
    if sh >= 1:
        return Fraction(0)
    nu_L_lo = Fraction(1, 2) * (2 + sh) * ((1 - sh) ** 2)
    r_perp_hi = sqrt_hi(1 - sl * sl, 10**8)
    d_para_sq = Fraction(1, 2) * (D1 * D1 + D2 * D2) - sl * sl
    if d_para_sq <= 0:
        return nu_L_lo
    d_para_hi = sqrt_hi(d_para_sq, 10**8)
    if d_para_hi + r_perp_hi <= ell:
        return nu_L_lo

    worst = nu_L_lo
    r1 = 1 - sh
    for j in range(n_ct):
        cl = Fraction(j, n_ct)
        ch = Fraction(j + 1, n_ct)
        st2_hi = 1 - cl * cl
        st2_lo = 1 - ch * ch
        d_far_sq = D2 * D2 - sl * sl * st2_hi
        d_far_hi = sqrt_hi(d_far_sq, 10**8) - sl * cl if d_far_sq > 0 else Fraction(0)
        d_hi = d_para_hi if d_para_hi < d_far_hi else d_far_hi
        if d_hi < 0:
            d_hi = Fraction(0)

        if d_hi + r_perp_hi <= ell:
            best_cell = nu_L_lo
        else:
            r_far_sq = 1 - sh * sh * st2_lo
            r_lo = sqrt_lo(r_far_sq, 10**8) - sh * ch if r_far_sq > 0 else Fraction(0)
            if r_lo < 0:
                r_lo = Fraction(0)
            best_cell = Fraction(0)

            # Contracted full lens t*L(s) shifted by min(d_hi, (1-t)*r_lo) u
            t_lo_f = Fraction(0)
            t_hi_f = Fraction(1)
            for _ in range(16):
                tm = (t_lo_f + t_hi_f) / 2
                rem = d_hi - (1 - tm) * r_lo
                if rem < 0:
                    rem = Fraction(0)
                if rem + tm * r_perp_hi <= ell:
                    t_lo_f = tm
                else:
                    t_hi_f = tm
            vol_f = (t_lo_f**3) * nu_L_lo
            if vol_f > best_cell:
                best_cell = vol_f

            # Contracted facing half-lens t*L_+(s)
            t_lo_h = Fraction(0)
            t_hi_h = Fraction(1)
            for _ in range(16):
                tm = (t_lo_h + t_hi_h) / 2
                rem = d_hi - (1 - tm) * r_lo
                if rem < 0:
                    rem = Fraction(0)
                if rem * rem + tm * tm * (1 - sl * sl) <= ell * ell:
                    t_lo_h = tm
                else:
                    t_hi_h = tm
            vol_h = Fraction(1, 2) * (t_lo_h**3) * nu_L_lo
            if vol_h > best_cell:
                best_cell = vol_h

            # Exact inscribed 2-ball intersection B(o, 1-sh) cap B(y, ell)
            if d_hi + r1 <= ell:
                vol_e = r1**3
            elif d_hi + ell <= r1:
                vol_e = ell**3
            elif d_hi < r1 + ell and d_hi > 0:
                ov = r1 + ell - d_hi
                vol_e = (ov * ov * (d_hi * d_hi + 2 * d_hi * (r1 + ell) - 3 * (r1 - ell) ** 2)) / (16 * d_hi)
            else:
                vol_e = Fraction(0)
            if vol_e > best_cell:
                best_cell = vol_e

        if best_cell < worst:
            worst = best_cell
    return worst


def certify_lenses_omega_star(a: Fraction, D: Fraction, ell: Fraction, eps: Fraction, s2_lo: Fraction, s2_hi: Fraction):
    """Certify C_out and the universal zero-penalty harmonic-mean condition for Omega*."""
    # 1. Outer-outer C_out on [0, a] using contracted/ball + 2D circle-circle slices
    pts = [Fraction(i, 50) for i in range(42)]  # 0 .. 0.82
    s0 = Fraction(84, 100)
    s1 = Fraction(92, 100)
    for i in range(20):
        pts.append(s0 + (s1 - s0) * i / 20)
    s2 = Fraction(96, 100)
    for i in range(40):
        pts.append(s1 + (s2 - s1) * i / 40)
    n_fine = 320
    for i in range(n_fine + 1):
        pts.append(s2 + (a - s2) * i / n_fine)

    c_out = Fraction(0)
    s_stack = [(pts[i], pts[i + 1], 0) for i in range(len(pts) - 1)]
    while s_stack:
        sl, sh, depth = s_stack.pop()
        w_hi = 1 - (sl * sl) / (a * a)
        v_o = contracted_or_ball_vol_lo(sl, sh, D, D, ell, n_ct=12) if sl < Fraction(93, 100) else Fraction(0)
        if v_o <= eps or (w_hi / (v_o - eps) > 50):
            v2 = disk2d_lens_vol_lo(sl, sh, D, D, ell, n_t=32)
            if v2 > v_o:
                v_o = v2
            if v_o <= eps or (w_hi / (v_o - eps) > 52):
                v3 = disk2d_lens_vol_lo(sl, sh, D, D, ell, n_t=128)
                if v3 > v_o:
                    v_o = v3
        if (v_o <= eps or w_hi / (v_o - eps) > Fraction(535, 10)) and depth < 1:
            sm = (sl + sh) / 2
            s_stack.append((sl, sm, depth + 1))
            s_stack.append((sm, sh, depth + 1))
            continue
        if v_o <= eps or w_hi / (v_o - eps) > Fraction(535, 10):
            v4 = disk2d_lens_vol_lo(sl, sh, D, D, ell, n_t=256)
            if v4 > v_o:
                v_o = v4
        assert v_o > eps, f"outer lens vol <= eps on [{sl}, {sh}]"
        r_o = w_hi / (v_o - eps)
        if r_o > c_out:
            c_out = r_o

    # 2. Universal harmonic-mean shell check across all inner/mixed shell pairs!
    #    t1 = sqrt(2) - 1, t2 = 1 / sqrt(2) = sqrt(2) / 2
    t1_lo = s2_lo - 1
    t2_hi = s2_hi / 2
    n_mid = 10
    t_edges = [Fraction(0), t1_lo]
    for k in range(1, n_mid):
        t_edges.append(t1_lo + (t2_hi - t1_lo) * k / n_mid)
    t_edges.append(t2_hi)
    t_edges.append(Fraction(1))
    n_sh = len(t_edges) - 1

    # Upper bound on weight v(t) on shell [t_{i-1}, t_i] (nonincreasing in t)
    v_hi = []
    for i in range(1, n_sh + 1):
        tl = t_edges[i - 1]
        if i == 1:
            v_hi.append(1 + s2_hi)
        elif i == n_sh:
            v_hi.append(Fraction(1))
        else:
            vv = s2_hi / tl - 1
            v_hi.append(vv if vv > 1 else Fraction(1))

    c_eff = c_out
    max_hm_cost = Fraction(0)
    for i in range(n_sh):
        D1 = D * t_edges[i + 1]
        vi = v_hi[i]
        for j in range(i, n_sh):
            if i == n_sh - 1 and j == n_sh - 1:
                continue
            D2 = D * t_edges[j + 1]
            vj = v_hi[j]
            hm = (2 * vi * vj) / (vi + vj)
            s_max = (D1 + D2) / 2
            if a < s_max:
                s_max = a
            if s_max <= Fraction(9, 10):
                s_pts = [s_max * k / 24 for k in range(25)]
            else:
                s_pts = [Fraction(9, 10) * k / 15 for k in range(15)]
                if s_max <= Fraction(95, 100):
                    for k in range(31):
                        s_pts.append(Fraction(9, 10) + (s_max - Fraction(9, 10)) * k / 30)
                else:
                    for k in range(25):
                        s_pts.append(Fraction(9, 10) + Fraction(5, 100) * k / 25)
                    for k in range(81):
                        s_pts.append(Fraction(95, 100) + (s_max - Fraction(95, 100)) * k / 80)
            c_ij = Fraction(0)
            for k in range(len(s_pts) - 1):
                sl = s_pts[k]
                sh = s_pts[k + 1]
                w_hi = 1 - (sl * sl) / (a * a)
                v_ij = contracted_or_ball_vol_lo(sl, sh, D1, D2, ell, n_ct=10)
                if v_ij <= eps or (hm * w_hi / (v_ij - eps) > c_out):
                    v2 = disk2d_lens_vol_lo(sl, sh, D1, D2, ell, n_t=32)
                    if v2 > v_ij:
                        v_ij = v2
                    if v_ij <= eps or (hm * w_hi / (v_ij - eps) > c_out):
                        v3 = disk2d_lens_vol_lo(sl, sh, D1, D2, ell, n_t=64)
                        if v3 > v_ij:
                            v_ij = v3
                assert v_ij > eps, f"shell ({i},{j}) lens vol <= eps on [{sl}, {sh}]"
                r_ij = w_hi / (v_ij - eps)
                if r_ij > c_ij:
                    c_ij = r_ij
            hm_cost = hm * c_ij
            if hm_cost > max_hm_cost:
                max_hm_cost = hm_cost
            if hm_cost > c_eff:
                c_eff = hm_cost
    assert max_hm_cost <= c_out, f"zero-penalty harmonic-mean failed: {max_hm_cost} > {c_out}"
    return c_out, max_hm_cost, c_eff


# ---------------------------------------------------------------------------
# 6. Exact 1-Lipschitz A0, ball-convolution energy, and quartic (beta=4) P_*
# ---------------------------------------------------------------------------

def certify_A0_omega_star(D: Fraction, t_star: Fraction, s2_lo: Fraction, s2_hi: Fraction) -> Fraction:
    """Exact 1-Lipschitz upper bound on int_{|y-x|<Dm(y)} q_y^3 Omega*(d/m(y)) dnu(y),
    using the exact 2-ball overlap lower bound r(x) >= t_star * m(y).
    """
    d_max = D / t_star
    d0 = Fraction(1, 20)
    assert d0 < 1 and d0 < d_max
    # On [0, d0]: Omega* <= 1 and r(y) >= 1 - d => int_0^{d0} 3 d^2 / (1-d)^3 dd
    inv_u = Fraction(1) / (1 - d0)
    i_head = 3 * (Fraction(1, 2) * inv_u * inv_u - 2 * inv_u + Fraction(3, 2) + log_hi(inv_u, 40))

    # Peak of g3(t) = t^3 * Omega*(D t) is at t0 = sqrt(3/5) where Omega* = 1 - t^2 (since 3/5 > 1/2)
    t0_sq = Fraction(3, 5)
    t0_lo = sqrt_lo(t0_sq, 10**10)
    t0_hi = sqrt_hi(t0_sq, 10**10)
    M0_hi = t0_sq * t0_hi * Fraction(2, 5)
    t1_lo = s2_lo - 1
    t1_hi = s2_hi - 1
    t2_lo = s2_lo / 2
    t2_hi = s2_hi / 2

    def g3_hi(t: Fraction) -> Fraction:
        if t >= 1:
            return Fraction(0)
        t3 = t * t * t
        if t <= t1_hi:
            om = Fraction(1)
        elif t <= t2_hi:
            om = (s2_hi - t) * (s2_hi - t)
            if om > 1:
                om = Fraction(1)
        else:
            om = 1 - t * t
        # Also if t could be on the other side of t1_lo or t2_lo, use the outer formula conservatively
        if t1_lo < t <= t1_hi:
            om = Fraction(1)
        elif t2_lo < t <= t2_hi:
            om_m = (s2_hi - t) * (s2_hi - t)
            om_o = 1 - t * t
            om = om_m if om_m > om_o else om_o
        return t3 * om

    n_bins = 240
    i_tail = Fraction(0)
    D3 = D * D * D
    for k in range(n_bins):
        dl = d0 + (d_max - d0) * k / n_bins
        dh = d0 + (d_max - d0) * (k + 1) / n_bins
        # Widest possible r(y) range on [dl, dh]: r_lo >= max(1 - dh, dl / D), r_hi <= 1 + dh
        r_lo1 = 1 - dh
        r_lo2 = dl / D
        r_lo = r_lo1 if r_lo1 > r_lo2 else r_lo2
        r_hi = 1 + dh
        t_lo = dl / (D * r_hi)
        t_hi = dh / (D * r_lo)
        if t_hi > 1:
            t_hi = Fraction(1)
        if t_lo <= t0_hi and t0_lo <= t_hi:
            sup_g3 = M0_hi
        else:
            gl = g3_hi(t_lo)
            gh = g3_hi(t_hi)
            sup_g3 = gl if gl > gh else gh
        i_tail += 3 * D3 * sup_g3 * (dh - dl) / dl
    return i_head + i_tail


def certify_conv_energy_monotone():
    """Verify via exact Mobius positivity that E(mu_{B(a)} * mu_{B(b)}) is strictly decreasing in a > 0."""
    # f(r) = 6/5 - 3/5 r^2 + 2/7 r^3 - 1/55 r^5
    # Case 1 (a >= b, r = b/a): (r*f(r))' = 6/5 - 9/5 r^2 + 8/7 r^3 - 6/55 r^5 >= 0 on [0, 1]
    p_case1 = [Fraction(6, 5), Fraction(0), Fraction(-9, 5), Fraction(8, 7), Fraction(0), Fraction(-6, 55)]
    assert mobius_nonneg(p_case1, Fraction(0), Fraction(1)), "conv monotonicity case 1 failed"
    # Case 2 (a <= b, s = a/b): -f'(s)/s = 6/5 - 6/7 s + 1/11 s^3 >= 0 on [0, 1]
    p_case2 = [Fraction(6, 5), Fraction(-6, 7), Fraction(0), Fraction(1, 11)]
    assert mobius_nonneg(p_case2, Fraction(0), Fraction(1)), "conv monotonicity case 2 failed"


def E_conv_ball_hi(a_lo: Fraction, b: Fraction) -> Fraction:
    """Exact rational upper bound on E(mu_{B(a)} * mu_{B(b)}) given a >= a_lo >= 0, b > 0."""
    assert a_lo >= 0 and b > 0
    if a_lo == 0:
        return Fraction(6, 5) / b
    M, m = (a_lo, b) if a_lo >= b else (b, a_lo)
    r = m / M
    r2 = r * r
    r3 = r2 * r
    val = Fraction(6, 5) - Fraction(3, 5) * r2 + Fraction(2, 7) * r3 - Fraction(1, 55) * r3 * r2
    return val / M


def certify_E_ball_sphere_monotone():
    """Verify via Mobius cover that E(mu_{B(a)} * sigma_b) is strictly decreasing in a > 0."""
    # Case b >= a: d/da (1/b - 9a/(35 b^2)) = -9/(35 b^2) < 0 identically.
    # Case a >= b (r = b/a): d/dr [r*(6/5 - r^2 + 3/5 r^3 - 2/35 r^5)] >= 0 on [0, 1].
    p_case = [Fraction(6, 5), Fraction(0), Fraction(-3), Fraction(12, 5), Fraction(0), Fraction(-12, 35)]
    assert mobius_cover(p_case, Fraction(0), Fraction(1)), "ball-sphere monotonicity failed"


def E_ball_sphere_hi(a_lo: Fraction, b: Fraction) -> Fraction:
    """Exact rational upper bound on E(mu_{B(a)} * sigma_b) given a >= a_lo >= 0, b > 0."""
    assert a_lo >= 0 and b > 0
    if a_lo == 0:
        return Fraction(1) / b
    if b >= a_lo:
        return Fraction(1) / b - Fraction(9, 35) * a_lo / (b * b)
    r = b / a_lo
    r2 = r * r
    r3 = r2 * r
    return (Fraction(6, 5) - r2 + Fraction(3, 5) * r3 - Fraction(2, 35) * r3 * r2) / a_lo


def U_shell_lo(r_hi: Fraction, s: Fraction, B0: Fraction) -> Fraction:
    """Exact rational lower bound on mutual potential U_shell(r, s, B0) given 0 <= r <= r_hi."""
    assert r_hi >= 0 and s > 0 and B0 > 0
    if r_hi >= s + B0:
        return Fraction(1) / r_hi
    if s >= r_hi + B0:
        return Fraction(1) / s
    if B0 >= r_hi + s:
        return Fraction(3, 2) / B0 - (r_hi * r_hi + s * s) / (2 * (B0**3))
    a = abs(r_hi - s)
    num = Fraction(3, 4) * (B0 * B0 - a * a) / B0 - Fraction(1, 8) * (B0**4 - a**4) / (B0**3) + (r_hi + s - B0)
    return num / (2 * r_hi * s)


def certify_c_ell_13_hi(L: int = 36):
    """Exact upper bounds on multipole reflection coefficients c_ell(13) for the weighted R^3
    Green function omega(rho) = min(1, (B/rho)^13), plus tail bound c_ell(13) <= 13/(4*ell).
    """
    sc_h = 10**10
    c_hi = []
    for ell_i in range(1, L + 1):
        u_i = 4 * ell_i * (ell_i + 1)
        # Exact algebraic identity proving c_ell(13) < 13/(4*ell) for all ell >= 1:
        assert 4 * (u_i + 1) * (u_i + 144) - (2 * u_i + 24) ** 2 == 484 * u_i
        S_lo = sqrt_lo(Fraction(144 + u_i), 10**10)
        den_lo = (2 * ell_i + 1 + S_lo) ** 2 - 169
        assert den_lo > 0
        c_q = Fraction(52 * (ell_i + 1)) / den_lo
        c_hi.append(Fraction((c_q.numerator * sc_h + c_q.denominator - 1) // c_q.denominator, sc_h))
    assert c_hi[-1] <= Fraction(13, 4 * L)
    return c_hi


def certify_oscillation_Pstar_beta4(
    inv_ku: Fraction,
    ell: Fraction,
    B: Fraction,
    B_avg: Fraction,
    tau0: Fraction,
    eps: Fraction,
    gam_fbar: Fraction,
    P_target: Fraction,
) -> Fraction:
    """Certify Psi_1(w) <= tau0 + 3(1+gam) f_bar + P_target * int omega(|xi|) |grad f_y|^2 dnu
    for f_y(xi) = (1/4) * (1 - (r(y + R xi)/R)^4)_+, Psi_1(w) = (1-w)*(1+w-inv_ku), and
    weighted R^3 kernel omega(rho) = min(1, (B/rho)^13) over ALL feasible (w, d).
    """
    certify_conv_energy_monotone()
    certify_E_ball_sphere_monotone()
    assert 0 < B_avg < 1
    assert 0 < inv_ku < 1

    c_avg = 3 * (1 + gam_fbar)
    # Exact rational f_bar_max(B_avg, 4) = (3/(4*B_avg^3)) * (B_avg^3/3 - int_{1-B_avg}^1 u^4(1-u)^2 du)
    ab = 1 - B_avg
    i_rem = (1 - ab**5) / 5 - 2 * (1 - ab**6) / 6 + (1 - ab**7) / 7
    fb_max = Fraction(3, 4) * (B_avg**3 / 3 - i_rem) / (B_avg**3)
    assert Fraction(0) < fb_max < Fraction(1, 4)

    # Interval-binned proof of h(w) = tau0 + c_avg*(1 - w^(4/3))/4 - Psi_1(w) > 0 on [w_min_lo, 1]
    y4 = 1 - 4 * fb_max
    assert y4 > 0
    q_lo = sqrt_lo(sqrt_lo(y4, 10**10), 10**10)
    w_min_lo = q_lo * q_lo * q_lo
    assert w_min_lo**4 <= y4**3
    w_pk = inv_ku / 2

    def psi1_max_on(wl: Fraction, wh: Fraction) -> Fraction:
        if wl <= w_pk <= wh:
            return (1 - w_pk) * (1 + w_pk - inv_ku)
        pl = (1 - wl) * (1 + wl - inv_ku)
        ph = (1 - wh) * (1 + wh - inv_ku)
        return pl if pl > ph else ph

    n_h = 200
    for k in range(n_h):
        wl_h = w_min_lo + (1 - w_min_lo) * k / n_h
        wh_h = w_min_lo + (1 - w_min_lo) * (k + 1) / n_h
        psi_hi_h = psi1_max_on(wl_h, wh_h)
        fs_lo_h = (1 - cbrt_hi(wh_h, 10**8) ** 4) / 4
        assert tau0 + c_avg * fs_lo_h - psi_hi_h > 0, f"beta4 h(w) check failed on [{wl_h}, {wh_h}]"

    # Exact rational w_cap > w_pk with Psi_1(w_cap) <= tau0
    w_lo_c, w_hi_c = w_pk, Fraction(1)
    for _ in range(28):
        wm_c = (w_lo_c + w_hi_c) / 2
        if (1 - wm_c) * (1 + wm_c - inv_ku) <= tau0:
            w_hi_c = wm_c
        else:
            w_lo_c = wm_c
    w_cap = w_hi_c
    assert w_cap > w_pk and (1 - w_cap) * (1 + w_cap - inv_ku) <= tau0
    assert ell * cbrt_hi(w_cap, 10**8) < B

    # Precompute weighted R^3 Green function H_13(eta) upper bounds rounded UP to 10**10
    sc_h = 10**10
    c_ell_hi = certify_c_ell_13_hi(48)
    eta_pts = [Fraction(i, 200) for i in range(180)] + [Fraction(900 + i, 1000) for i in range(98)]
    H13_tab = []
    for e in eta_pts:
        pw = e
        s_main = Fraction(0)
        s_harm = Fraction(0)
        for ell_i, ch in enumerate(c_ell_hi, start=1):
            s_main += ch * pw
            s_harm += pw / ell_i
            pw *= e
        tail = Fraction(13, 4) * (log_hi(Fraction(1) / (1 - e), bits=32) - s_harm)
        if tail < 0:
            tail = Fraction(0)
        hq = (s_main + tail) / B
        H13_tab.append(Fraction((hq.numerator * sc_h + hq.denominator - 1) // hq.denominator, sc_h))

    def H13_bound(eta_val: Fraction) -> Fraction:
        assert eta_val < eta_pts[-1]
        lo_i, hi_i = 0, len(eta_pts) - 1
        while lo_i < hi_i:
            mid = (lo_i + hi_i) // 2
            if eta_pts[mid] >= eta_val:
                hi_i = mid
            else:
                lo_i = mid + 1
        return H13_tab[hi_i]

    def U_lam0_lo(r_supp: Fraction) -> Fraction:
        if r_supp <= B_avg:
            return Fraction(3, 2) / B_avg - (r_supp * r_supp) / (2 * (B_avg**3))
        return Fraction(1) / r_supp

    # Build adaptive 2D cover in (w, d) with 0 <= w <= w_cap and 0 <= d <= f_star(w)
    w_grid = [
        Fraction(0), Fraction(1, 200), Fraction(1, 50), Fraction(1, 15),
        Fraction(1, 6), Fraction(1, 3), Fraction(1, 2), Fraction(7, 10),
        Fraction(4, 5), Fraction(87, 100), Fraction(91, 100), Fraction(94, 100), w_cap,
    ]
    w_grid = sorted({w for w in w_grid if w <= w_cap})
    if w_grid[-1] < w_cap:
        w_grid.append(w_cap)

    h_mults = [
        Fraction(0), Fraction(1, 20), Fraction(1, 10), Fraction(1, 6), Fraction(1, 4),
        Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1), Fraction(3, 2),
        Fraction(2), Fraction(3), Fraction(5),
    ]

    def eval_box(wl: Fraction, wh: Fraction, dl: Fraction, dh: Fraction):
        w13_hi = cbrt_hi(wh, 10**6)
        w13_lo = cbrt_lo(wl, 10**6)
        fstar_hi_wl = (1 - w13_lo**4) / 4
        fstar_lo_wh = (1 - w13_hi**4) / 4
        if dl >= fstar_hi_wl:
            return Fraction(0)  # outside feasible domain d <= f_star(w)
        if dh > fstar_hi_wl:
            dh = fstar_hi_wl
        # Lower bound on f_bar = f_star(w) - d on box
        fb_lo = fstar_lo_wh - dh
        if fb_lo > fb_max:
            return Fraction(0)  # impossible since f_bar <= fb_max everywhere
        if fb_lo < 0:
            fb_lo = Fraction(0)
        psi_hi = psi1_max_on(wl, wh)
        excess_hi = (psi_hi - tau0 - c_avg * fb_lo) / 3
        if excess_hi <= 0:
            return Fraction(0)  # trivially satisfied

        w23_hi = w13_hi * w13_hi
        w33_hi = w23_hi * w13_hi
        re = ell * w13_hi
        rho_l = cbrt_lo(eps * wl, 10**6)
        h_room = B - re - Fraction(1, 4000)
        if h_room <= 0:
            return None
        h_base = dl / (w33_hi + Fraction(1, 10))
        if h_base <= 0:
            return None

        box_P = None
        # Bound 1: thickened quantile measure E_y + B(0, h)
        for hm in h_mults:
            h = hm * h_base
            if h > h_room:
                h = h_room
            rad = rho_l + h
            if rad <= 0:
                continue
            r_supp = re + h
            if r_supp >= B - Fraction(1, 8000):
                continue
            h2 = h * h
            loss = w33_hi * h + Fraction(3, 2) * w23_hi * h2 + w13_hi * h2 * h + Fraction(1, 4) * h2 * h2
            margin = dl - loss
            if margin <= 0:
                continue
            eta_hi = (r_supp * r_supp) / (B * B)
            if eta_hi >= eta_pts[-1]:
                continue
            e_tot = Fraction(6, 5) / rad + Fraction(6, 5) / B_avg - 2 * U_lam0_lo(r_supp) + H13_bound(eta_hi)
            assert e_tot > 0
            val = (excess_hi * e_tot) / (margin * margin)
            if box_P is None or val < box_P:
                box_P = val
                if box_P <= P_target:
                    return box_P

        # Bounds 2a, 2b, 3: convolutions / smearing centered on E_y (weighted R^3 Green at RE)
        eta_v = (re * re) / (B * B)
        if eta_v < eta_pts[-1]:
            h_v = H13_bound(eta_v)
            for hm in h_mults[1:]:
                h = hm * h_base
                if h > h_room:
                    h = h_room
                if h <= 0:
                    continue
                r_supp = re + h
                if r_supp >= B - Fraction(1, 8000):
                    continue
                h2 = h * h
                # Bound 2a: ball-ball convolution mu_{E_y} * mu_{B(h)}
                loss2 = (
                    Fraction(3, 4) * w33_hi * h
                    + Fraction(9, 10) * w23_hi * h2
                    + Fraction(1, 2) * w13_hi * h2 * h
                    + Fraction(3, 28) * h2 * h2
                )
                margin2 = dl - loss2
                if margin2 > 0:
                    um2 = Fraction(1) / re if re >= h + B_avg else U_lam0_lo(r_supp)
                    e_tot = E_conv_ball_hi(rho_l, h) + Fraction(6, 5) / B_avg - 2 * um2 + h_v
                    assert e_tot > 0
                    val = (excess_hi * e_tot) / (margin2 * margin2)
                    if box_P is None or val < box_P:
                        box_P = val
                        if box_P <= P_target:
                            return box_P

                # Bound 2b: ball-sphere convolution mu_{E_y} * sigma_h with exact Newton shell potential
                loss1 = w33_hi * h + Fraction(3, 2) * w23_hi * h2 + w13_hi * h2 * h + Fraction(1, 4) * h2 * h2
                margin1 = dl - loss1
                if margin1 > 0:
                    e_tot = E_ball_sphere_hi(rho_l, h) + Fraction(6, 5) / B_avg - 2 * U_shell_lo(re, h, B_avg) + h_v
                    assert e_tot > 0
                    val = (excess_hi * e_tot) / (margin1 * margin1)
                    if box_P is None or val < box_P:
                        box_P = val
                        if box_P <= P_target:
                            return box_P

                # Bound 3: pointwise smeared measure mu_v (density 2s/h^2 around v in E_y)
                loss3 = (
                    Fraction(2, 3) * w33_hi * h
                    + Fraction(3, 4) * w23_hi * h2
                    + Fraction(2, 5) * w13_hi * h2 * h
                    + Fraction(1, 12) * h2 * h2
                )
                margin3 = dl - loss3
                if margin3 > 0:
                    um3 = Fraction(1) / re if re >= h + B_avg else U_lam0_lo(r_supp)
                    e_tot = Fraction(4, 3) / h + Fraction(6, 5) / B_avg - 2 * um3 + h_v
                    assert e_tot > 0
                    val = (excess_hi * e_tot) / (margin3 * margin3)
                    if box_P is None or val < box_P:
                        box_P = val
                        if box_P <= P_target:
                            return box_P
        return box_P

    stack = []
    for iw in range(len(w_grid) - 1):
        wl, wh = w_grid[iw], w_grid[iw + 1]
        fs_hi = (1 - cbrt_lo(wl, 10**6) ** 4) / 4
        fs_lo = (1 - cbrt_hi(wh, 10**6) ** 4) / 4
        psi_hi = psi1_max_on(wl, wh)
        # Determine active d-interval [d_start, fs_hi] conservatively using fs_lo <= f*(w) on [wl, wh]
        d_start = max(Fraction(0), fs_lo - fb_max)
        # Trim only where excess <= 0 everywhere on [wl, wh]: since Psi_1(w) <= psi_hi and f*(w) >= fs_lo,
        # d <= fs_lo - (psi_hi - tau0)/c_avg guarantees Psi_1(w) - tau0 - c_avg*(f*(w) - d) <= 0.
        d_exc = fs_lo - (psi_hi - tau0) / c_avg
        if d_exc > d_start:
            d_start = d_exc
        if d_start >= fs_hi:
            continue
        n_d = 12 if wl < Fraction(4, 5) else 20
        for id_i in range(n_d):
            dl = d_start + (fs_hi - d_start) * id_i / n_d
            dh = d_start + (fs_hi - d_start) * (id_i + 1) / n_d
            stack.append((wl, wh, dl, dh, 0))

    worst_P = Fraction(0)
    while stack:
        wl, wh, dl, dh, depth = stack.pop()
        bp = eval_box(wl, wh, dl, dh)
        if bp is not None and bp <= P_target:
            if bp > worst_P:
                worst_P = bp
            continue
        assert depth < 8, f"beta4 box w=[{wl},{wh}] d=[{dl},{dh}] failed at depth {depth}: {bp}"
        wm = (wl + wh) / 2
        dm = (dl + dh) / 2
        stack.append((wl, wm, dl, dm, depth + 1))
        stack.append((wl, wm, dm, dh, depth + 1))
        stack.append((wm, wh, dl, dm, depth + 1))
        stack.append((wm, wh, dm, dh, depth + 1))
    return worst_P


# ---------------------------------------------------------------------------
# 7. Independent 300-digit floating BCC lower bound (S-fraction + Taylor)
# ---------------------------------------------------------------------------

def bcc_shells_verified(K_dir: int, K_dual: int):
    """Enumerate BCC direct and dual shells and cross-check via 1D theta-series convolutions."""
    K = max(K_dir, K_dual)
    lim = math.isqrt(K)
    direct = {}
    dual = {}
    for a in range(-lim, lim + 1):
        a2 = a * a
        for b in range(-lim, lim + 1):
            ab2 = a2 + b * b
            if ab2 > K:
                continue
            rc = math.isqrt(K - ab2)
            for c in range(-rc, rc + 1):
                q = ab2 + c * c
                if q == 0:
                    continue
                if (a & 1) == (b & 1) == (c & 1):
                    direct[q] = direct.get(q, 0) + 1
                if ((a + b + c) & 1) == 0:
                    dual[q] = dual.get(q, 0) + 1

    ev = [0] * (K + 1)
    od = [0] * (K + 1)
    for x in range(-lim, lim + 1):
        x2 = x * x
        if x2 <= K:
            if (x & 1) == 0:
                ev[x2] += 1
            else:
                od[x2] += 1

    def conv_trunc(p, q):
        out = [0] * (K + 1)
        for i, pi in enumerate(p):
            if pi == 0:
                continue
            for j in range(K + 1 - i):
                qj = q[j]
                if qj:
                    out[i + j] += pi * qj
        return out

    ev2 = conv_trunc(ev, ev)
    od2 = conv_trunc(od, od)
    ev3 = conv_trunc(ev2, ev)
    od3 = conv_trunc(od2, od)
    ev_od2 = conv_trunc(ev, od2)
    for q in range(1, K + 1):
        assert direct.get(q, 0) == ev3[q] + od3[q]
        assert dual.get(q, 0) == ev3[q] + 3 * ev_od2[q]

    return (
        {q: m for q, m in direct.items() if q <= K_dir},
        {d: m for d, m in dual.items() if d <= K_dual},
    )


def compute_bcc_lower_bound(pi_lo: int, pi_hi: int, shift: int = 1200, digits: int = 300) -> str:
    """Certify 300-decimal-place floor of C_BCC using Laplace's S-fraction + binary-halving exp."""
    scale = 1 << shift

    def mul_iv(a_lo: int, a_hi: int, b_lo: int, b_hi: int):
        return (a_lo * b_lo) >> shift, ((a_hi * b_hi) + scale - 1) >> shift

    def div_iv(a_lo: int, a_hi: int, b_lo: int, b_hi: int):
        return (a_lo << shift) // b_hi, ((a_hi << shift) + b_lo - 1) // b_lo

    def exp_neg_iv(y_lo: int, y_hi: int):
        k = 0
        while (y_hi >> k) > (scale >> 2):
            k += 1
        x_lo = y_lo >> k
        x_hi = (y_hi + (1 << k) - 1) >> k
        t_lo = scale
        t_hi = scale
        s_lo = scale
        s_hi = scale
        last_j = 0
        for j in range(1, 221):
            t_lo = (t_lo * x_lo) // (j * scale)
            t_hi = (t_hi * x_hi + j * scale - 1) // (j * scale)
            last_j = j
            if j % 2 == 1:
                s_lo -= t_hi
                s_hi -= t_lo
            else:
                s_lo += t_lo
                s_hi += t_hi
                if t_hi <= 1 and j >= 48:
                    break
        assert last_j % 2 == 0
        next_hi = (t_hi * x_hi + (last_j + 1) * scale - 1) // ((last_j + 1) * scale)
        s_lo -= next_hi
        if s_lo < 0:
            s_lo = 0
        for _ in range(k):
            s_lo, s_hi = mul_iv(s_lo, s_hi, s_lo, s_hi)
        return s_lo, s_hi

    def direct_term_iv(q: int):
        y_lo = (pi_lo * q) // 4
        y_hi = (pi_hi * q + 3) // 4
        if y_hi <= 36 * scale:
            inv_sq_lo = math.isqrt((scale * scale) // q)
            inv_sq_hi = inv_sq_lo + 1
            assert inv_sq_lo * inv_sq_lo * q <= scale * scale < inv_sq_hi * inv_sq_hi * q
            t_lo = scale
            t_hi = scale
            s_lo = scale
            s_hi = scale
            last_j = 0
            for j in range(1, 601):
                t_lo = (t_lo * y_lo) // (j * scale)
                t_hi = (t_hi * y_hi + j * scale - 1) // (j * scale)
                d = 2 * j + 1
                last_j = j
                if j % 2 == 1:
                    s_lo -= (t_hi + d - 1) // d
                    s_hi -= t_lo // d
                else:
                    s_lo += t_lo // d
                    s_hi += (t_hi + d - 1) // d
                    if t_hi <= 2 and j >= 160:
                        break
            assert last_j % 2 == 0
            next_hi = (t_hi * y_hi + (last_j + 1) * scale - 1) // ((last_j + 1) * scale)
            s_lo -= (next_hi + 2 * last_j + 2) // (2 * last_j + 3)
            return max(0, inv_sq_lo - s_hi), max(0, inv_sq_hi - s_lo)
        else:
            M = 2500 if y_lo < 100 * scale else (1000 if y_lo < 260 * scale else 400)
            r_lo = 0
            r_hi = (M * scale * scale + 2 * y_lo - 1) // (2 * y_lo)
            for k in range(M - 1, 0, -1):
                den_hi = 2 * y_hi * (scale + r_hi)
                den_lo = 2 * y_lo * (scale + r_lo)
                num = k * scale * scale * scale
                new_r_lo = num // den_hi
                new_r_hi = (num + den_lo - 1) // den_lo
                r_lo, r_hi = new_r_lo, new_r_hi
            assert 0 <= r_lo <= r_hi
            i_lo, i_hi = div_iv(scale, scale, scale + r_lo, scale + r_hi)
            assert 0 <= i_lo <= i_hi
            e_lo, e_hi = exp_neg_iv(y_lo, y_hi)
            assert 0 <= e_lo <= e_hi
            ei_lo, ei_hi = mul_iv(e_lo, e_hi, i_lo, i_hi)
            return div_iv(ei_lo, ei_hi, 2 * y_lo, 2 * y_hi)

    K_dir = 960
    K_dual = 240
    direct, dual = bcc_shells_verified(K_dir, K_dual)

    sig_lo = 0
    sig_hi = 0
    for q, mult in direct.items():
        t_lo, t_hi = direct_term_iv(q)
        assert 0 <= t_lo <= t_hi
        sig_lo += mult * t_lo
        sig_hi += mult * t_hi
    for d, mult in dual.items():
        y_lo = pi_lo * d
        y_hi = pi_hi * d
        e_lo, e_hi = exp_neg_iv(y_lo, y_hi)
        t_lo, t_hi = div_iv(e_lo, e_hi, y_lo, y_hi)
        assert 0 <= t_lo <= t_hi
        sig_lo += mult * t_lo
        sig_hi += mult * t_hi

    def geom_tail(K: int, r: Fraction) -> Fraction:
        omr = 1 - r
        return 27 * (r ** (K + 1)) * (
            Fraction((K + 1) ** 2, omr)
            + Fraction((2 * K + 3) * r, omr * omr)
            + Fraction(2 * r * r, omr**3)
        )

    assert Fraction(pi_lo, scale) > Fraction(314, 100)
    assert exp_lo(Fraction(314, 400), 12) > Fraction(219, 100)
    r_dir = Fraction(100, 219)
    tail = geom_tail(K_dir, r_dir) + geom_tail(K_dual, r_dir**4)
    sig_hi += (tail.numerator * scale + tail.denominator - 1) // tail.denominator

    u_lo = 2 * scale - sig_hi
    u_hi = 2 * scale - sig_lo
    assert 0 < u_lo < u_hi

    p10 = 10**digits
    den = 2 * (scale**3)
    r_lo = icbrt_floor(((p10**3) * (u_lo**3)) // den)
    r_hi = icbrt_floor(((p10**3) * (u_hi**3) + den - 1) // den)
    assert r_lo == r_hi, f"BCC precision mismatch: diff={r_hi - r_lo}"
    assert (r_lo**3) * den <= (p10**3) * (u_lo**3)
    assert (p10**3) * (u_hi**3) < ((r_lo + 1) ** 3) * den
    s = str(r_lo)
    return f"{s[0]}.{s[1:]}"


# ---------------------------------------------------------------------------
# 8. Main upper-bound assembly and final interval output
# ---------------------------------------------------------------------------

def main():
    pi_lo_int, pi_hi_int, pi_scale = compute_pi_bounds(1200)
    pi_lo = Fraction(pi_lo_int, pi_scale)
    pi_hi = Fraction(pi_hi_int, pi_scale)

    # Exact square root of 2 enclosures
    s2_lo = sqrt_lo(Fraction(2), 10**12)
    s2_hi = sqrt_hi(Fraction(2), 10**12)

    # --- Fixed-charge, packing, quantile, oscillation, and occupancy parameters ---
    eps0 = Fraction(1, 10**6)
    lam_uncond = Fraction(1, 50)
    lam_J = Fraction(38, 10000)
    z = Fraction(9958, 10000)
    u = z**3
    a = Fraction(9875, 10000)
    D = Fraction(139653, 100000)
    assert D * D <= 2 * a * a
    ell = Fraction(1043, 1000)
    B = Fraction(1049, 1000)
    B_avg = Fraction(36, 100)
    tau0 = Fraction(400, 10000)
    eps = Fraction(1, 8750)
    beta_ce = Fraction(110, 100)
    tau_V = Fraction(100, 10000)
    tau_J = Fraction(26, 10000)
    eta_occ = Fraction(14, 100)
    gam_fbar = Fraction(90, 1000)
    z0_occ = Fraction(1, 30)
    z1_occ = Fraction(990, 1000)
    s_occ = Fraction(84, 1000000)
    t_star = Fraction(6225, 10000)

    # --- Dense tau grid (61 points, concentrated in [0.90, 1.0]) ---
    tau_grid = (
        [Fraction(0), Fraction(3, 10), Fraction(1, 2), Fraction(13, 20), Fraction(3, 4),
         Fraction(4, 5), Fraction(21, 25), Fraction(87, 100), Fraction(89, 100)]
        + [Fraction(900 + 5 * i, 1000) for i in range(14)]
        + [Fraction(970 + i, 1000) for i in range(25)]
        + [Fraction(9950 + 5 * i, 10000) for i in range(9)]
        + [Fraction(9994, 10000), Fraction(9997, 10000), Fraction(9999, 10000), Fraction(1)]
    )

    # Branch 1 (unconditional, tc >= 0): J - (3/8) Var_f(Z) >= (1/50) J
    r_uncond = certify_variance_gronwall(
        [Fraction(1), Fraction(0), Fraction(12)],
        alpha=1 - lam_uncond,
        tc_min=Fraction(0),
        z_end=Fraction(21, 25),
        z_inc=Fraction(3, 5),
        tau_grid=tau_grid,
        n_main=250,
        n_tail=10,
        s_occ=Fraction(0),
        z0_occ=z0_occ,
        z1_occ=Fraction(21, 25),
        sub_k=4,
    )
    assert r_uncond > 0

    # Branch 2 (conditional on J < eps0 * I => t*c(t) >= 1 - 77*eps0):
    # J - (3/8) Var_f(Z) >= lam_J * J + lam_V * V(u) + (3/8) * s_occ * OCC
    tc_min = 1 - 77 * eps0
    tp_cond = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(10),
               Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0),
               Fraction(0), Fraction(0), Fraction(28)]
    r_cond = certify_variance_gronwall(
        tp_cond,
        alpha=1 - lam_J,
        tc_min=tc_min,
        z_end=z,
        z_inc=Fraction(43, 100),
        tau_grid=tau_grid,
        n_main=16000,
        n_tail=40,
        s_occ=s_occ,
        z0_occ=z0_occ,
        z1_occ=z1_occ,
        sub_k=6,
    )
    assert r_cond > 0
    lam_V = Fraction(3, 8) * r_cond

    # --- Truncated exact optimal C_Z(z) ---
    c_z = certify_CZ(z, Fraction(29, 200), n_bins=120)

    # --- Occupancy constants: X <= x_L * L + x_O * OCC ---
    g_occ = Fraction(1, 2) * ((1 - z) ** 2) * (2 + z)
    a_lo = (1 - z0_occ * z0_occ) * sqrt_lo(1 - z0_occ * z0_occ, 10**12)
    b_hi = (1 - z1_occ * z1_occ) * sqrt_hi(1 - z1_occ * z1_occ, 10**12)
    c0_lo = (a_lo - b_hi) / s2_hi
    assert c0_lo > 0
    one_m_eta2 = 1 - eta_occ * eta_occ
    x_L = Fraction(1) / (g_occ * one_m_eta2 * c0_lo * c0_lo)
    x_O = (2 * (1 - eta_occ) * u) / (one_m_eta2 * c0_lo)

    # --- Exact Q(sqrt(2)) moments for continuous optimal weighted-Blichfeldt Omega* ---
    L5_lo = Fraction(125, 16) * s2_lo - 10
    L5_hi = Fraction(125, 16) * s2_hi - 10
    Lg_hi = Fraction(16, 3) - Fraction(71, 24) * s2_lo
    kappa_lo = Fraction(2, 5) * (D**3) * L5_lo
    assert kappa_lo > 0

    # --- Exact 2-ball overlap lower bound r(x) >= t_star * m(y) ---
    ov_2b = ell + (1 - t_star) - D
    assert 0 < t_star < 1 and ov_2b > 0
    vol_2b = (ov_2b * ov_2b * (D * D + 2 * D * (ell + 1 - t_star) - 3 * (ell - 1 + t_star) ** 2)) / (16 * D)
    assert vol_2b > eps

    # --- Mobius-certified cubic cap bounds & harmonic-mean zero-penalty 2D lenses ---
    certify_cap_bounds(pi_lo, pi_hi)
    c_out, max_hm_cost, c_eff = certify_lenses_omega_star(a, D, ell, eps, s2_lo, s2_hi)

    # --- Common envelope C_X and C_E from w(y)*q(y)^4 packing weight + q^(7/2) split ---
    C_X = (1 + beta_ce) * c_eff * (ell**3) / (kappa_lo * u)
    C_E = Fraction(49, 20) * (1 + Fraction(1) / beta_ce) * c_eff * (ell**5) / kappa_lo

    # --- Exact 1-Lipschitz transport bounds A0, A2* (s-averaged), J_1Lip (t1 cutoff + 2-ball t_star) ---
    A0_hi = certify_A0_omega_star(D, t_star, s2_lo, s2_hi)
    I_0_ts_hi = Fraction(78091, 25515) * s2_hi - Fraction(454, 105)
    I_ts_1_hi = Fraction(2, 35) - Fraction(461, 204120) * s2_lo
    mid_A2_hi = Fraction(8, 2187) * s2_hi
    assert I_0_ts_hi < mid_A2_hi
    s_avg_wt = (1 - Fraction(1) / ((1 + D) ** 3)) / (3 * D)
    A2_hi = (D**5) * (s_avg_wt * I_0_ts_hi + mid_A2_hi * (1 - s_avg_wt) + I_ts_1_hi)

    c_avg = 3 * (1 + gam_fbar)
    # beta = 4: 2*beta + 2 = 10, 2*beta + 3 = 11
    fbar_rad_hi = 1 + Fraction(3, 10) * (1 - (1 - (1 - B_avg) ** 11) / (11 * B_avg))
    B0_V = (
        sqrt_hi(A0_hi / kappa_lo)
        + 3 * sqrt_hi(A2_hi / kappa_lo)
        + c_avg * sqrt_hi(Fraction(1, 5) * fbar_rad_hi * B_avg * B_avg)
    )

    t1_lo = s2_lo - 1
    d_cut = (D * t1_lo) / (1 + ell + D * t1_lo)
    assert 0 < d_cut < D / (1 + D)
    u_ct = Fraction(1) / (1 - d_cut)
    j_cut_lo = 3 * (Fraction(1, 2) * u_ct * u_ct - 2 * u_ct + Fraction(3, 2) + log_lo(u_ct, bits=40))
    assert j_cut_lo >= 0
    J_1lip_hi = (
        3 * (Fraction(1, 2) * ((1 + D) ** 2) - 2 * (1 + D) + Fraction(3, 2) + log_hi(1 + D, bits=48))
        - j_cut_lo
        + 3 * (D**3) * log_hi((1 + D) / t_star, bits=48)
    )
    B0_J = (D * D / (kappa_lo * u)) * sqrt_hi(Lg_hi * (J_1lip_hi / (D**3)) * c_z / 5)

    # --- Quartic (beta = 4) Psi_1 oscillation certificate P_* with weighted R^3 Green H_13 ---
    inv_ku = Fraction(1) / (kappa_lo * u)
    P_target = Fraction(700)
    P_star = certify_oscillation_Pstar_beta4(inv_ku, ell, B, B_avg, tau0, eps, gam_fbar, P_target)
    F0 = Fraction(13, 10) * (B**3) * P_star

    # --- Final assembly ---
    p = 1 - tau0 - inv_ku - (tau_V + tau_J)
    assert p > 0
    v_fac = Fraction(9, 4) * z * z
    H_V = ((F0 + C_E) + (B0_V * B0_V) / (4 * tau_V)) * v_fac
    H_J0 = 154 * p / (z**4) + (B0_J * B0_J) / (4 * tau_J)
    H_L = C_X * x_L
    H_O = C_X * x_O

    c_JV = Fraction(3, 8) * poly_eval(M_POLY, z)
    x_opt = (H_J0 * (lam_V + c_JV * lam_J)) / (H_V + c_JV * H_J0)
    if x_opt > lam_J:
        x_opt = lam_J
    assert 0 < x_opt <= lam_J
    eff_lam_V = lam_V + c_JV * (lam_J - x_opt)

    denom = max(H_V / eff_lam_V, H_J0 / x_opt, H_O / (Fraction(3, 8) * s_occ), H_L)
    delta = (p / (z**4)) / denom
    assert delta <= lam_uncond * eps0, "Branch 1 threshold check failed"

    # Upper bound in atomic units: (9/10 - delta) * (4*pi/3)^(1/3), rounded UP to 30 decimals
    gap_coeff = Fraction(9, 10) - delta
    assert gap_coeff > 0
    upper_cube = (gap_coeff**3) * Fraction(4, 3) * pi_hi
    p30 = 10**30
    u_floor = icbrt_floor((upper_cube.numerator * (p30**3)) // upper_cube.denominator)
    u_ceil = u_floor + 1
    assert (u_ceil**3) * upper_cube.denominator >= upper_cube.numerator * (p30**3)
    us = str(u_ceil)
    upper_str = f"{us[0]}.{us[1:]}"

    # Independent 300-digit BCC lower bound
    lower_str = compute_bcc_lower_bound(pi_lo_int, pi_hi_int, shift=1200, digits=300)

    print(json.dumps({"interval": [lower_str, upper_str]}))


if __name__ == "__main__":
    main()
