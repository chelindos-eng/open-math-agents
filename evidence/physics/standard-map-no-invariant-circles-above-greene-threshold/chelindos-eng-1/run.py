#!/usr/bin/env python3
"""Certified converse-KAM upper bound for the Chirikov-Taylor standard map.

Proves that for every K in [983/1000, 63/64], the standard map
    T_K(theta, p) = (theta + p + K*sin(theta), p + K*sin(theta))
on (R / 2*pi*Z) x R has no rotational invariant circle (RIC).

Combined with the published lower bound K* >= 2429/2500 = 0.9716
(Figueras, Haro & Luque 2017, arXiv:1601.00084) and the published upper bound
K* <= 63/64 = 0.984375 (MacKay & Percival 1985, Commun. Math. Phys. 98, 469-512),
this certifies K* in [2429/2500, 983/1000].

Pure Python 3.12 standard library only; deterministic, zero external deps.
"""
import json
import math
import sys
from fractions import Fraction

K_LO_FRAC = Fraction(983, 1000)
K_HI_FRAC = Fraction(63, 64)
LOWER_BOUND_STR = "2429/2500"
UPPER_BOUND_STR = "983/1000"

INF = float("inf")
NINF = -INF
nextafter = math.nextafter


def dn(x):
    return nextafter(x, NINF)


def up(x):
    return nextafter(x, INF)


def rerr(x):
    # Strict upper bound on |exact - x| for a single IEEE-754 rounded op (+, -, *, /)
    # assuming x is finite. Holds under ALL IEEE-754 rounding modes (error < 1 ulp).
    return max(up(x) - x, x - dn(x))


def uadd(*xs):
    # Outward-rounded (upward) sum of non-negative floats.
    s = 0.0
    for x in xs:
        s = up(s + x)
    return s


def iv_add(a, b):
    return (dn(a[0] + b[0]), up(a[1] + b[1]))


def iv_sub(a, b):
    return (dn(a[0] - b[1]), up(a[1] - b[0]))


def iv_mul(a, b):
    p1, p2, p3, p4 = a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]
    return (dn(min(p1, p2, p3, p4)), up(max(p1, p2, p3, p4)))


def iv_div(a, b):
    # Assumes 0 not in b.
    q1, q2, q3, q4 = a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1]
    return (dn(min(q1, q2, q3, q4)), up(max(q1, q2, q3, q4)))


def iv_div_int(x, n):
    return (dn(x[0] / n), up(x[1] / n))


def iv_abs(a):
    return max(abs(a[0]), abs(a[1]))


def _atan_inv_iv(m, terms=30):
    # Rigorous enclosure of arctan(1/m) for integer m >= 2 via alternating Taylor series.
    inv_m2 = iv_div_int((1.0, 1.0), m * m)
    term = iv_div_int((1.0, 1.0), m)
    s = term
    for k in range(1, terms):
        term = iv_mul(term, inv_m2)
        t = iv_div_int(term, 2 * k + 1)
        s = iv_sub(s, t) if (k & 1) else iv_add(s, t)
    # Remainder of alternating decreasing series is bounded in magnitude by next term.
    term = iv_mul(term, inv_m2)
    rem = up(term[1] / (2 * terms + 1))
    return (dn(s[0] - rem), up(s[1] + rem))


def _compute_pi_iv():
    # Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239).
    a = _atan_inv_iv(5, 30)
    b = _atan_inv_iv(239, 15)
    return iv_sub((dn(16.0 * a[0]), up(16.0 * a[1])), (dn(4.0 * b[0]), up(4.0 * b[1])))


PI_IV = _compute_pi_iv()
HALF_PI_IV = (dn(PI_IV[0] * 0.5), up(PI_IV[1] * 0.5))
TWO_PI_IV = (dn(PI_IV[0] * 2.0), up(PI_IV[1] * 2.0))


def _mid_rad(iv):
    c = 0.5 * (iv[0] + iv[1])
    r = up(max(up(iv[1] - c), up(c - iv[0])))
    assert dn(c - r) <= iv[0] and up(c + r) >= iv[1]
    return c, r


_PI_C, _PI_R = _mid_rad(PI_IV)
_HP_C, _HP_R = _mid_rad(HALF_PI_IV)
_TP_C, _TP_R = _mid_rad(TWO_PI_IV)

# Fast rigorous sin/cos at a single float point via range reduction modulo pi/2
# and degree-17 / degree-16 Horner Taylor polynomial with statically proven
# Higham rounding-error + t^2 rounding + Lagrange remainder bound.
_T_MAX = 0.85
_T2_HI = up(_T_MAX * _T_MAX)
_U = 2.0 ** -52  # strict upper bound on |rerr(x)| / |x| for normal IEEE-754 floats (even non-nearest modes)
_SC_REM = up(_T_MAX ** 18 / math.factorial(18))

_S_COEF = [((-1) ** k) / math.factorial(2 * k + 1) for k in range(9)]
_C_COEF = [((-1) ** k) / math.factorial(2 * k) for k in range(9)]
_S_CERR = [
    up(float(abs(Fraction(_S_COEF[k]) - Fraction((-1) ** k, math.factorial(2 * k + 1)))) * 1.01)
    for k in range(9)
]
_C_CERR = [
    up(float(abs(Fraction(_C_COEF[k]) - Fraction((-1) ** k, math.factorial(2 * k)))) * 1.01)
    for k in range(9)
]

# Bound |dP/d(t^2)| on [0, _T2_HI] to cover rounding of t2 = t * t (error <= _T2_HI * _U).
_DS_DT2 = 0.0
_DC_DT2 = 0.0
_pw = 1.0
for k in range(1, 9):
    _DS_DT2 = up(_DS_DT2 + up(up(k * abs(_S_COEF[k])) * _pw))
    _DC_DT2 = up(_DC_DT2 + up(up(k * abs(_C_COEF[k])) * _pw))
    _pw = up(_pw * _T2_HI)
_T2_ERR = up(_T2_HI * _U)

_es, _ms = _S_CERR[8], abs(_S_COEF[8])
_ec, _mc = _C_CERR[8], abs(_C_COEF[8])
for k in range(7, -1, -1):
    _ms = up(up(_ms * _T2_HI) + abs(_S_COEF[k]))
    _es = uadd(up(_es * _T2_HI), _S_CERR[k], up(_ms * (3.0 * _U)))
    _mc = up(up(_mc * _T2_HI) + abs(_C_COEF[k]))
    _ec = uadd(up(_ec * _T2_HI), _C_CERR[k], up(_mc * (3.0 * _U)))

_SIN_ERR = up(uadd(up(_es * _T_MAX), up(up(_ms * _T_MAX) * (2.0 * _U)), up(up(_DS_DT2 * _T2_ERR) * _T_MAX), _SC_REM) * 2.0 + 1e-16)
_COS_ERR = up(uadd(_ec, up(_DC_DT2 * _T2_ERR), _SC_REM) * 2.0 + 1e-16)
_SC_ERR = max(_SIN_ERR, _COS_ERR)

_S0, _S1, _S2, _S3, _S4, _S5, _S6, _S7, _S8 = _S_COEF
_C0, _C1, _C2, _C3, _C4, _C5, _C6, _C7, _C8 = _C_COEF
_TWO_OVER_PI = 1.0 / _HP_C


def sincos_fast(x):
    """Return (s0, c0, err) with |sin(x) - s0| <= err and |cos(x) - c0| <= err."""
    if not math.isfinite(x):
        return 0.0, 0.0, 1.0
    q = round(x * _TWO_OVER_PI)
    if abs(q) > 10**12:
        return 0.0, 0.0, 1.0
    qc = q * _HP_C
    t = x - qc
    dt = uadd(up(abs(q) * _HP_R), rerr(qc), rerr(t))
    if abs(t) > 0.84:
        return 0.0, 0.0, 1.0
    t2 = t * t
    sv = t * ((((((((_S8 * t2 + _S7) * t2 + _S6) * t2 + _S5) * t2 + _S4) * t2 + _S3) * t2 + _S2) * t2 + _S1) * t2 + _S0)
    cv = ((((((((_C8 * t2 + _C7) * t2 + _C6) * t2 + _C5) * t2 + _C4) * t2 + _C3) * t2 + _C2) * t2 + _C1) * t2 + _C0)
    err = up(dt + _SC_ERR)
    r = q & 3
    if r == 0:
        return sv, cv, err
    if r == 1:
        return cv, -sv, err
    if r == 2:
        return -sv, -cv, err
    return -cv, sv, err


def lohner_step(Q00, Q01, Q10, Q11, b0, b1, J10, Jerr, g0, g1):
    """Propagate parallelogram Q * y (|y_i| <= b_i) under J = [[1+J10, 1], [J10, 1]] +/- Jerr
    plus additive error box [-g0, g0] x [-g1, g1], returning new (Qn, bn)."""
    J00 = 1.0 + J10
    W00 = J00 * Q00 + Q10
    W01 = J00 * Q01 + Q11
    W10 = J10 * Q00 + Q10
    W11 = J10 * Q01 + Q11
    n0 = math.hypot(W00, W10)
    n1 = math.hypot(W01, W11)
    if n0 == 0.0 and n1 == 0.0:
        return 1.0, 0.0, 0.0, 1.0, g0, g1
    if n0 >= n1:
        qn00, qn10 = W00 / n0, W10 / n0
    else:
        qn00, qn10 = W01 / n1, W11 / n1
    qn01, qn11 = -qn10, qn00

    # Rigorous interval inverse of the approximate rotation matrix Qn.
    det_iv = iv_sub((dn(qn00 * qn11), up(qn00 * qn11)), (dn(qn01 * qn10), up(qn01 * qn10)))
    if det_iv[0] <= 0.0 <= det_iv[1]:
        qn00, qn01, qn10, qn11 = 1.0, 0.0, 0.0, 1.0
        i00 = i11 = (1.0, 1.0)
        i01 = i10 = (0.0, 0.0)
    else:
        i00 = iv_div((qn11, qn11), det_iv)
        i01 = iv_div((-qn01, -qn01), det_iv)
        i10 = iv_div((-qn10, -qn10), det_iv)
        i11 = iv_div((qn00, qn00), det_iv)

    # Error from Jerr acting on the first component Q00*y0 + Q01*y1.
    e_j = up(Jerr * up(up(abs(Q00) * b0) + up(abs(Q01) * b1)))
    gg0 = up(g0 + e_j)
    gg1 = up(g1 + e_j)

    def mm(a, b, c):
        p1 = a * b
        s = p1 + c
        e = up(rerr(p1) + rerr(s))
        return (dn(s - e), up(s + e))

    Wiv00 = mm(J00, Q00, Q10)
    Wiv01 = mm(J00, Q01, Q11)
    Wiv10 = mm(J10, Q00, Q10)
    Wiv11 = mm(J10, Q01, Q11)

    c00 = iv_abs(iv_add(iv_mul(i00, Wiv00), iv_mul(i01, Wiv10)))
    c01 = iv_abs(iv_add(iv_mul(i00, Wiv01), iv_mul(i01, Wiv11)))
    c10 = iv_abs(iv_add(iv_mul(i10, Wiv00), iv_mul(i11, Wiv10)))
    c11 = iv_abs(iv_add(iv_mul(i10, Wiv01), iv_mul(i11, Wiv11)))

    nb0 = uadd(up(c00 * b0), up(c01 * b1), up(iv_abs(i00) * gg0), up(iv_abs(i01) * gg1))
    nb1 = uadd(up(c10 * b0), up(c11 * b1), up(iv_abs(i10) * gg0), up(iv_abs(i11) * gg1))
    return qn00, qn01, qn10, qn11, nb0, nb1


def tm2_add_p(a, b):
    m = a[0] + b[0]
    p = a[1] + b[1]
    k = a[2] + b[2]
    pp = a[3] + b[3]
    pk = a[4] + b[4]
    kk = a[5] + b[5]
    re = uadd(rerr(m), rerr(p), rerr(k), rerr(pp), rerr(pk), rerr(kk))
    return (m, p, k, pp, pk, kk), re


def tm2_mul_p(a, b):
    # Truncate product of two degree-2 polynomials in (s, t) to degree <= 2,
    # returning (6-tuple, strict upper bound on |truncation + rounding error| on [-1,1]^2).
    ma, pa, ka, ppa, pka, kka = a
    mb, pb, kb, ppb, pkb, kkb = b
    m = ma * mb
    em = rerr(m)
    t1, t2 = ma * pb, pa * mb
    p = t1 + t2
    ep = uadd(rerr(t1), rerr(t2), rerr(p))
    t3, t4 = ma * kb, ka * mb
    k = t3 + t4
    ek = uadd(rerr(t3), rerr(t4), rerr(k))
    u1, u2, u3 = ma * ppb, pa * pb, ppa * mb
    u12 = u1 + u2
    pp = u12 + u3
    epp = uadd(rerr(u1), rerr(u2), rerr(u3), rerr(u12), rerr(pp))
    v1, v2, v3, v4 = ma * pkb, pa * kb, ka * pb, pka * mb
    v12, v34 = v1 + v2, v3 + v4
    pk = v12 + v34
    epk = uadd(rerr(v1), rerr(v2), rerr(v3), rerr(v4), rerr(v12), rerr(v34), rerr(pk))
    w1, w2, w3 = ma * kkb, ka * kb, kka * mb
    w12 = w1 + w2
    kk = w12 + w3
    ekk = uadd(rerr(w1), rerr(w2), rerr(w3), rerr(w12), rerr(kk))
    la = up(abs(pa) + abs(ka))
    lb = up(abs(pb) + abs(kb))
    qa = uadd(abs(ppa), abs(pka), abs(kka))
    qb = uadd(abs(ppb), abs(pkb), abs(kkb))
    hi_err = uadd(up(la * qb), up(qa * lb), up(qa * qb))
    return (m, p, k, pp, pk, kk), uadd(hi_err, em, ep, ek, epp, epk, ekk)


def tm2_abs_poly(a):
    return uadd(abs(a[1]), abs(a[2]), abs(a[3]), abs(a[4]), abs(a[5]))


def tm2_hi_full(a, rem):
    # Strict upper bound on m + p*s + k*t + pp*s^2 + pk*s*t + kk*t^2 + [-rem, rem] on [-1,1]^2.
    m, p, k, pp, pk, kk = a
    pos = up(up(m + abs(p)) + abs(k))
    if pp > 0.0:
        pos = up(pos + pp)
    pos = up(pos + abs(pk))
    if kk > 0.0:
        pos = up(pos + kk)
    return up(pos + rem)


def kill_box(Kl, Kh, pl, ph, max_k=400):
    """Prove no RIC passes through (pi, p0) for any (K, p0) in [Kl, Kh] x [pl, ph].

    Tracks:
        (theta_k, p_k) = (P_th, P_pr)(s, t) + Q * y,   |y_i| <= b_i,
        (u_k,     w_k) = (P_u,  P_w )(s, t) + R * z,   |z_i| <= d_i,
    where (u_k, w_k) = DT_K^k(pi, p0) * (1, K/2), P_* are degree-2 polynomials
    in (s, t) in [-1, 1]^2, and Q, R are approximate rotation matrices (Lohner method).
    Returns (killed, split_hint_p, split_hint_K, step).
    """
    Kc, rK = _mid_rad((Kl, Kh))
    pc, rp = _mid_rad((pl, ph))
    Khi = up(Kc + rK)

    K = (Kc, 0.0, rK, 0.0, 0.0, 0.0)
    P_th = (_PI_C, 0.0, 0.0, 0.0, 0.0, 0.0)
    P_pr = (pc, rp, 0.0, 0.0, 0.0, 0.0)
    Q00, Q01, Q10, Q11 = 1.0, 0.0, 0.0, 1.0
    b0, b1 = _PI_R, 0.0

    P_u = (1.0, 0.0, 0.0, 0.0, 0.0, 0.0)
    whc = 0.5 * Kc
    P_w = (whc, 0.0, up(0.5 * rK), 0.0, 0.0, 0.0)
    R00, R01, R10, R11 = 1.0, 0.0, 0.0, 1.0
    d0, d1 = 0.0, rerr(whc)

    for k in range(1, max_k + 1):
        # Reduce theta midpoint modulo 2*pi (leaves sin(theta), cos(theta) invariant).
        tm = P_th[0]
        if abs(tm) > 3.5:
            m = round(tm / _TP_C)
            if m != 0:
                sh = m * _TP_C
                ntm = tm - sh
                sr = uadd(up(abs(m) * _TP_R), rerr(sh), rerr(ntm))
                P_th = (ntm, P_th[1], P_th[2], P_th[3], P_th[4], P_th[5])
                det_iv = iv_sub((dn(Q00 * Q11), up(Q00 * Q11)), (dn(Q01 * Q10), up(Q01 * Q10)))
                if det_iv[0] <= 0.0 <= det_iv[1]:
                    return False, 1.0, 1.0, k
                inv_d = up(max(abs(1.0 / det_iv[0]), abs(1.0 / det_iv[1])))
                b0 = up(b0 + up(up(abs(Q11) * sr) * inv_d))
                b1 = up(b1 + up(up(abs(Q10) * sr) * inv_d))

        dP_th = tm2_abs_poly(P_th)
        e_th = up(up(abs(Q00) * b0) + up(abs(Q01) * b1))
        delta = up(dP_th + e_th)
        if delta > 0.8:
            return False, abs(P_th[1]) + abs(P_u[1]), abs(P_th[2]) + abs(P_u[2]), k

        ma = P_th[0]
        s0, c0, sc_err = sincos_fast(ma)
        c_val = Kc * c0
        ec_val = up(rerr(c_val) + up(Kc * sc_err))
        Jerr = up(ec_val + rerr(1.0 + c_val))

        # Degree-2 Taylor expansion of sin(ma + d), cos(ma + d) with exact cubic remainder |d|^3 / 6.
        pa, ka = P_th[1], P_th[2]
        ppa, pka, kka = P_th[3], P_th[4], P_th[5]
        la = up(abs(pa) + abs(ka))
        qa = uadd(abs(ppa), abs(pka), abs(kka))
        d2_rem_poly = up(qa * up(up(2.0 * la) + qa))
        d2_pp = pa * pa
        pka2 = 2.0 * pa
        d2_pk = pka2 * ka
        d2_kk = ka * ka
        ed2 = uadd(rerr(d2_pp), rerr(pka2), rerr(d2_pk), rerr(d2_kk))
        hs, hc = -0.5 * s0, -0.5 * c0
        ehs, ehc = rerr(hs), rerr(hc)
        cub = up(up(up(delta * delta) * delta) / 6.0)
        e_sc0 = up(sc_err * uadd(1.0, delta, up(0.5 * up(delta * delta))))

        sp, sk = c0 * pa, c0 * ka
        spp_a, spp_b = c0 * ppa, hs * d2_pp
        spp = spp_a + spp_b
        spk_a, spk_b = c0 * pka, hs * d2_pk
        spk = spk_a + spk_b
        skk_a, skk_b = c0 * kka, hs * d2_kk
        skk = skk_a + skk_b
        S_poly = (s0, sp, sk, spp, spk, skk)
        s_re = uadd(
            rerr(sp), rerr(sk),
            rerr(spp_a), rerr(spp_b), rerr(spp),
            rerr(spk_a), rerr(spk_b), rerr(spk),
            rerr(skk_a), rerr(skk_b), rerr(skk),
        )
        s_cross = up(0.5 * up(abs(s0) * up(e_th * up(up(2.0 * dP_th) + e_th))))
        s_d2_e = uadd(up(0.5 * up(abs(s0) * up(d2_rem_poly + ed2))), up(ehs * up(dP_th * dP_th)))
        s_rem = uadd(e_sc0, cub, s_cross, s_d2_e, s_re)

        Ks_poly, eKs_mul = tm2_mul_p(K, S_poly)
        g_Ks = uadd(eKs_mul, up(Khi * s_rem), up(rK * e_th))

        nP_pr, e_padd = tm2_add_p(P_pr, Ks_poly)
        nP_th, e_tadd = tm2_add_p(P_th, nP_pr)
        gp = up(g_Ks + e_padd)
        gt = up(gp + e_tadd)

        cp, ck = -s0 * pa, -s0 * ka
        cpp_a, cpp_b = -s0 * ppa, hc * d2_pp
        cpp = cpp_a + cpp_b
        cpk_a, cpk_b = -s0 * pka, hc * d2_pk
        cpk = cpk_a + cpk_b
        ckk_a, ckk_b = -s0 * kka, hc * d2_kk
        ckk = ckk_a + ckk_b
        C_poly = (c0, cp, ck, cpp, cpk, ckk)
        c_re = uadd(
            rerr(cp), rerr(ck),
            rerr(cpp_a), rerr(cpp_b), rerr(cpp),
            rerr(cpk_a), rerr(cpk_b), rerr(cpk),
            rerr(ckk_a), rerr(ckk_b), rerr(ckk),
        )
        c_cross = up(0.5 * up(abs(c0) * up(e_th * up(up(2.0 * dP_th) + e_th))))
        c_d2_e = uadd(up(0.5 * up(abs(c0) * up(d2_rem_poly + ed2))), up(ehc * up(dP_th * dP_th)))
        c_rem = uadd(e_sc0, cub, c_cross, c_d2_e, c_re)
        c_err_tot = up(c_rem + up(abs(s0) * e_th))

        Kc_poly, eKc_mul = tm2_mul_p(K, C_poly)
        eKc_tot = up(eKc_mul + up(Khi * c_err_tot))

        Kcu_poly, eKcu_mul = tm2_mul_p(Kc_poly, P_u)
        e_u = up(up(abs(R00) * d0) + up(abs(R01) * d1))
        dP_u = tm2_abs_poly(P_u)
        u_abs = uadd(abs(P_u[0]), dP_u, e_u)
        dKc_poly = up(tm2_abs_poly(Kc_poly) + rerr(c_val))
        g_Kcu = uadd(eKcu_mul, up(eKc_tot * u_abs), up(dKc_poly * e_u))

        nP_w, e_wadd = tm2_add_p(P_w, Kcu_poly)
        nP_u, e_uadd = tm2_add_p(P_u, nP_w)
        gw = up(g_Kcu + e_wadd)
        gu = up(gw + e_uadd)

        Q00, Q01, Q10, Q11, b0, b1 = lohner_step(Q00, Q01, Q10, Q11, b0, b1, c_val, Jerr, gt, gp)
        R00, R01, R10, R11, d0, d1 = lohner_step(R00, R01, R10, R11, d0, d1, c_val, Jerr, gu, gw)

        P_th, P_pr = nP_th, nP_pr
        P_u, P_w = nP_u, nP_w

        # Kill test: u_k(K, p0) <= 0 for all (K, p0) in the box.
        e_u_new = up(up(abs(R00) * d0) + up(abs(R01) * d1))
        if tm2_hi_full(P_u, e_u_new) <= 0.0:
            return True, 0.0, 0.0, k

        if not (math.isfinite(b0) and math.isfinite(d0)) or b0 > 0.3 or d0 > 1e40:
            return False, abs(P_th[1]) + abs(P_u[1]), abs(P_th[2]) + abs(P_u[2]), k
        if abs(P_th[1]) + abs(P_th[2]) > 0.45:
            return False, abs(P_th[1]) + abs(P_u[1]), abs(P_th[2]) + abs(P_u[2]), k

        # Rescale linear tangent vector (u, w) by exact power of 2 to avoid overflow.
        if max(abs(P_u[0]), abs(P_w[0])) > 1024.0:
            sc = 0.0009765625  # 2^-10
            eu_sc = uadd(*(rerr(x * sc) for x in P_u))
            ew_sc = uadd(*(rerr(x * sc) for x in P_w))
            P_u = tuple(x * sc for x in P_u)
            P_w = tuple(x * sc for x in P_w)
            d0 = up(up(d0 * sc) + eu_sc)
            d1 = up(up(d1 * sc) + ew_sc)

    return False, abs(P_th[1]) + abs(P_u[1]), abs(P_th[2]) + abs(P_u[2]), max_k


def main():
    # Rigorous float enclosures of exact rational endpoints.
    K_lo = dn(float(K_LO_FRAC))
    K_hi = up(float(K_HI_FRAC))
    assert Fraction(K_lo) <= K_LO_FRAC
    assert Fraction(K_hi) >= K_HI_FRAC
    assert PI_IV[0] < math.pi < PI_IV[1]

    # Cover every (K, p0) in [K_lo, K_hi] x [0, pi].
    stack = [(K_lo, K_hi, 0.0, PI_IV[1])]
    killed = 0
    max_kill_k = 0
    max_boxes = 200_000

    while stack:
        if killed > max_boxes:
            raise RuntimeError("exceeded box limit without finishing proof")
        Kl, Kh, pl, ph = stack.pop()
        ok, sp, sk, k = kill_box(Kl, Kh, pl, ph, max_k=400)
        if ok:
            killed += 1
            if k > max_kill_k:
                max_kill_k = k
            continue
        dw, dK = ph - pl, Kh - Kl
        if max(dw, dK) < 1e-13:
            raise RuntimeError(f"failed to kill box K=[{Kl},{Kh}] p=[{pl},{ph}] at k={k}")
        if (sk >= sp and dK > 1e-14) or dw <= 1e-14:
            Km = 0.5 * (Kl + Kh)
            stack.append((Km, Kh, pl, ph))
            stack.append((Kl, Km, pl, ph))
        else:
            pm = 0.5 * (pl + ph)
            stack.append((Kl, Kh, pm, ph))
            stack.append((Kl, Kh, pl, pm))

    print(
        f"Verified no RIC for all K in [{K_LO_FRAC}, {K_HI_FRAC}] "
        f"and p0 in [0, {PI_IV[1]:.16f}] across {killed} boxes (max_k={max_kill_k})",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [LOWER_BOUND_STR, UPPER_BOUND_STR]}))


if __name__ == "__main__":
    main()
