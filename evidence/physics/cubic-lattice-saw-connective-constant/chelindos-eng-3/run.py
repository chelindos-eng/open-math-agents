#!/usr/bin/env python3
"""Certified two-sided rational enclosure on the connective constant mu_3 of
self-avoiding walks on the simple cubic lattice Z^3.

Strictly improves BOTH refereed bounds (4.572140 <= mu_3 <= 4.7387) and
strictly tightens our previous certified upper bound
([4630774/1000000, 4737945/1000000] -> [4630774/1000000, 4737143/1000000]):
- Lower bound: non-backtracking Hara-Slade-Sokal chronological loop erasure
  (memory M_G = 8, exact certified 2-panel Gauss-Legendre Green's function,
  strong-Markov residual certification, optimized integer Holder exponent
  q in [11, 17], exact-integer Collatz-Wielandt).
- Upper bound: selective finite-memory walk automaton with L_base = 14 and
  L_max = 16 on the full unit cube ||p||_inf <= 1 (all 26 neighbors including
  all 8 corners at L^1 distance 3), O_h-quotiented (2,344,065 states,
  9,399,522 transitions), exact-integer Collatz-Wielandt.

100% pure Python 3.12 standard library (zero external dependencies).
All certified inequalities are checked in exact arbitrary-precision integer arithmetic.
"""

from array import array
from collections import deque
import json
import math
import sys
import time

# ==============================================================================
# Shared constants
# ==============================================================================
DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
DIR_INDEX = {d: i for i, d in enumerate(DIRS)}
NEG_DIR = (1, 0, 3, 2, 5, 4)

# ==============================================================================
# PART 1: Pure-Python exact-integer interval arithmetic (scaled by 2^128)
# ==============================================================================
SHIFT = 128
ONE = 1 << SHIFT


def _isqrt_floor(n):
    return math.isqrt(n)


def _isqrt_ceil(n):
    s = math.isqrt(n)
    return s if s * s == n else s + 1


def _i_int(n):
    v = n << SHIFT
    return (v, v)


def _i_frac(num, den):
    if den < 0:
        num, den = -num, -den
    return ((num << SHIFT) // den, -(((-num) << SHIFT) // den))


def _i_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def _i_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def _i_neg(a):
    return (-a[1], -a[0])


def _i_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    return (min(p1, p2, p3, p4) >> SHIFT, -((-max(p1, p2, p3, p4)) >> SHIFT))


def _i_sqr(a):
    a0, a1 = a
    if a0 >= 0:
        return ((a0 * a0) >> SHIFT, -((-(a1 * a1)) >> SHIFT))
    if a1 <= 0:
        return ((a1 * a1) >> SHIFT, -((-(a0 * a0)) >> SHIFT))
    m = -a0 if -a0 > a1 else a1
    return (0, -((-(m * m)) >> SHIFT))


def _i_div(a, b):
    b0, b1 = b
    if b0 <= 0 <= b1:
        raise ZeroDivisionError("Interval division by zero")
    one2 = ONE * ONE
    return _i_mul(a, (one2 // b1, -((-one2) // b0)))


def _i_sqrt(a):
    if a[0] < 0:
        raise ValueError("Interval sqrt of negative value")
    return (_isqrt_floor(a[0] << SHIFT), _isqrt_ceil(a[1] << SHIFT))


def _i_abs_hi(a):
    return -a[0] if -a[0] > a[1] else a[1]


def _i_pi():
    # Machin's formula: pi/4 = 4*atan(1/5) - atan(1/239)
    def atan_inv(m):
        m2 = m * m
        ex = 24
        s2 = 1 << (SHIFT + ex)
        s_lo = s_hi = 0
        p_lo = s2 // m
        p_hi = p_lo + 1
        for k in range(60):
            d = 2 * k + 1
            t_lo = p_lo // d
            t_hi = -((-p_hi) // d)
            if k % 2 == 0:
                s_lo += t_lo
                s_hi += t_hi
            else:
                s_lo -= t_hi
                s_hi -= t_lo
            p_lo = p_lo // m2
            p_hi = -((-p_hi) // m2)
            if p_hi <= 1:
                s_lo -= 4
                s_hi += 4
                break
        return (s_lo >> ex, -((-s_hi) >> ex))

    a1 = atan_inv(5)
    a2 = atan_inv(239)
    return (16 * a1[0] - 4 * a2[1], 16 * a1[1] - 4 * a2[0])


PI = _i_pi()


def _i_cos_sin(x):
    half_pi_mid = (PI[0] + PI[1]) >> 2
    k = round(((x[0] + x[1]) >> 1) / half_pi_mid)
    r = _i_sub(x, ((k * PI[0]) >> 1, (k * PI[1]) >> 1))
    r2 = _i_sqr(r)
    c = _i_int(1)
    s = r
    rp = _i_int(1)
    fac_c = 1
    fac_s = 1
    K = 18
    for j in range(1, K):
        rp = _i_mul(rp, r2)
        fac_c *= (2 * j - 1) * (2 * j)
        fac_s *= (2 * j) * (2 * j + 1)
        tc = _i_div(rp, _i_int(fac_c))
        ts = _i_div(_i_mul(rp, r), _i_int(fac_s))
        if j & 1:
            c = _i_sub(c, tc)
            s = _i_sub(s, ts)
        else:
            c = _i_add(c, tc)
            s = _i_add(s, ts)
    rp_next = _i_mul(rp, r2)
    fac_c *= (2 * K - 1) * (2 * K)
    fac_s *= (2 * K) * (2 * K + 1)
    ec = -((-2 * _i_abs_hi(rp_next)) // fac_c) + 4
    es = -((-2 * _i_abs_hi(_i_mul(rp_next, r))) // fac_s) + 4
    c = (c[0] - ec, c[1] + ec)
    s = (s[0] - es, s[1] + es)
    km = k & 3
    if km == 0:
        return c, s
    if km == 1:
        return _i_neg(s), c
    if km == 2:
        return _i_neg(c), _i_neg(s)
    return s, _i_neg(c)


def _i_cosh_sinh(x):
    def series_pt(v):
        ex = 16
        s2 = 1 << (SHIFT + ex)
        av = abs(v)
        av2 = av << ex
        s_lo = s_hi = s2
        t_lo = t_hi = s2
        for k in range(1, 80):
            t_lo = (t_lo * av2) // (k * s2)
            t_hi = -((-(t_hi * av2)) // (k * s2))
            s_lo += t_lo
            s_hi += t_hi
            if t_hi <= 4 and av < (k * ONE) // 2:
                s_hi += 2 * t_hi + 4
                break
        ep = (s_lo >> ex, -((-s_hi) >> ex))
        em = _i_div(_i_int(1), ep)
        ch = ((ep[0] + em[0]) >> 1, -((-(ep[1] + em[1])) >> 1))
        sh = ((ep[0] - em[1]) >> 1, -((-(ep[1] - em[0])) >> 1))
        if v < 0:
            sh = _i_neg(sh)
        return ch, sh

    c0, s0 = series_pt(x[0])
    c1, s1 = series_pt(x[1])
    sh = (s0[0], s1[1])
    if x[0] >= 0:
        ch = (c0[0], c1[1])
    elif x[1] <= 0:
        ch = (c1[0], c0[1])
    else:
        ch = (ONE, max(c0[1], c1[1]))
    return ch, sh


def _i_sinc_half_sq(x):
    t = (x[0] >> 1, x[1] >> 1)
    if _i_abs_hi(t) <= (ONE >> 1):
        t2 = _i_sqr(t)
        acc = _i_int(1)
        tp = _i_int(1)
        fac = 1
        K = 14
        for j in range(1, K):
            tp = _i_mul(tp, t2)
            fac *= (2 * j) * (2 * j + 1)
            term = _i_div(tp, _i_int(fac))
            acc = _i_sub(acc, term) if (j & 1) else _i_add(acc, term)
        fac *= (2 * K) * (2 * K + 1)
        err = -((-2 * _i_abs_hi(_i_mul(tp, t2))) // fac) + 4
        return _i_sqr((acc[0] - err, acc[1] + err))
    _, st = _i_cos_sin(t)
    return _i_sqr(_i_div(st, t))


def _ci_add(a, b):
    return (_i_add(a[0], b[0]), _i_add(a[1], b[1]))


def _ci_mul(a, b):
    ar, ai = a
    br, bi = b
    return (
        _i_sub(_i_mul(ar, br), _i_mul(ai, bi)),
        _i_add(_i_mul(ar, bi), _i_mul(ai, br)),
    )


def _ci_sqr(a):
    ar, ai = a
    return (_i_sub(_i_sqr(ar), _i_sqr(ai)), _i_mul(_i_mul(_i_int(2), ar), ai))


def _ci_div(a, b):
    br, bi = b
    d = _i_add(_i_sqr(br), _i_sqr(bi))
    return (
        _i_div(_i_add(_i_mul(a[0], br), _i_mul(a[1], bi)), d),
        _i_div(_i_sub(_i_mul(a[1], br), _i_mul(a[0], bi)), d),
    )


def _ci_abs_hi(a):
    return _i_sqrt(_i_add(_i_sqr(a[0]), _i_sqr(a[1])))[1]


def _ci_sqrt_rhp(z):
    xr, xi = z
    if xr[0] <= 0:
        raise ValueError("Complex sqrt outside open right half-plane")
    r_lo, r_hi = _i_sqrt(_i_add(_i_sqr(xr), _i_sqr(xi)))
    u_lo = _isqrt_floor(((r_lo + xr[0]) >> 1) << SHIFT)
    u_hi = _isqrt_ceil(((r_hi + xr[1]) >> 1) << SHIFT)
    return ((u_lo, u_hi), _i_div(xi, (u_lo << 1, u_hi << 1)))


def _ci_sinc_half_sq(z):
    t = ((z[0][0] >> 1, z[0][1] >> 1), (z[1][0] >> 1, z[1][1] >> 1))
    if _ci_abs_hi(t) <= (7 * ONE) // 10:
        t2 = _ci_sqr(t)
        acc = (_i_int(1), _i_int(0))
        tp = (_i_int(1), _i_int(0))
        fac = 1
        K = 14
        for j in range(1, K):
            tp = _ci_mul(tp, t2)
            fac *= (2 * j) * (2 * j + 1)
            f = _i_int(fac)
            tr = _i_div(tp[0], f)
            ti = _i_div(tp[1], f)
            if j & 1:
                acc = (_i_sub(acc[0], tr), _i_sub(acc[1], ti))
            else:
                acc = (_i_add(acc[0], tr), _i_add(acc[1], ti))
        fac *= (2 * K) * (2 * K + 1)
        err = -((-2 * _ci_abs_hi(_ci_mul(tp, t2))) // fac) + 4
        return _ci_sqr(((acc[0][0] - err, acc[0][1] + err), (acc[1][0] - err, acc[1][1] + err)))
    cx, sx = _i_cos_sin(t[0])
    chy, shy = _i_cosh_sinh(t[1])
    sz = (_i_mul(sx, chy), _i_mul(cx, shy))
    return _ci_sqr(_ci_div(sz, t))


def _legendre_p_dp(n, x):
    p0 = _i_int(1)
    p1 = x
    for k in range(2, n + 1):
        pk = _i_div(
            _i_sub(
                _i_mul(_i_mul(_i_int(2 * k - 1), x), p1),
                _i_mul(_i_int(k - 1), p0),
            ),
            _i_int(k),
        )
        p0, p1 = p1, pk
    dp = _i_div(
        _i_mul(_i_int(n), _i_sub(_i_mul(x, p1), p0)),
        _i_sub(_i_sqr(x), _i_int(1)),
    )
    return p1, dp


def _gl_nodes_weights(n):
    """Certified n-point Gauss-Legendre nodes and weights on [-1, 1]."""
    nodes, weights = [], []
    half = n // 2
    markov_d2 = (n * (n - 1) * (n + 1) * (n + 2)) // 8
    for i in range(half):
        x = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(30):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            x -= p1 / dp
        xi = int(x * ONE)
        for _ in range(8):
            p, dp = _legendre_p_dp(n, (xi, xi))
            xi -= (((p[0] + p[1]) >> 1) << SHIFT) // ((dp[0] + dp[1]) >> 1)
        eps = 1 << 16
        for _ in range(40):
            pl, _ = _legendre_p_dp(n, (xi - eps, xi - eps))
            pr, _ = _legendre_p_dp(n, (xi + eps, xi + eps))
            if (pl[1] < 0 and pr[0] > 0) or (pl[0] > 0 and pr[1] < 0):
                break
            eps <<= 2
        else:
            raise RuntimeError(f"Failed to bracket Gauss-Legendre root {i} (n={n})")
        nd = (xi - eps, xi + eps)
        _, dp_mid = _legendre_p_dp(n, (xi, xi))
        err_dp = markov_d2 * eps
        dp = (dp_mid[0] - err_dp, dp_mid[1] + err_dp)
        wt = _i_div(_i_int(2), _i_mul(_i_sub(_i_int(1), _i_sqr(nd)), _i_sqr(dp)))
        nodes.append(nd)
        weights.append(wt)
    all_n = [_i_neg(x) for x in nodes]
    all_w = weights[:]
    if n & 1:
        _, dp = _legendre_p_dp(n, _i_int(0))
        all_n.append(_i_int(0))
        all_w.append(_i_div(_i_int(2), _i_sqr(dp)))
    all_n.extend(reversed(nodes))
    all_w.extend(reversed(weights))
    sw = (sum(w[0] for w in all_w), sum(w[1] for w in all_w))
    assert sw[0] <= 2 * ONE <= sw[1], "GL weight sum does not enclose 2"
    return all_n, all_w


def _certify_panel_p(p_lo, p_hi, rp_num, rp_den, n_th=64, n_v=16):
    mid = ((p_lo[0] + p_hi[1]) >> 1, (p_lo[0] + p_hi[1]) >> 1)
    hw = ((p_hi[1] - p_lo[0]) >> 1, (p_hi[1] - p_lo[0]) >> 1)
    rp = _i_frac(rp_num, rp_den)
    irp = _i_frac(rp_den, rp_num)
    ae = _i_mul(_i_frac(1, 2), _i_add(rp, irp))
    be = _i_mul(_i_frac(1, 2), _i_sub(rp, irp))
    max_K = max_rho = max_imp = 0
    for it in range(n_th):
        th = (_i_mul(PI, _i_frac(it, n_th))[0], _i_mul(PI, _i_frac(it + 1, n_th))[1])
        ct, st = _i_cos_sin(th)
        p = (_i_add(mid, _i_mul(hw, _i_mul(ae, ct))), _i_mul(hw, _i_mul(be, st)))
        max_imp = max(max_imp, _i_abs_hi(p[1]))
        p2 = _ci_sqr(p)
        sp = _ci_sinc_half_sq(p)
        for iv in range(n_v):
            v = (_i_frac(iv, n_v)[0], _i_frac(iv + 1, n_v)[1])
            pv = (_i_mul(p[0], v), _i_mul(p[1], v))
            spv = _ci_sinc_half_sq(pv)
            v2 = _i_sqr(v)
            phi = (
                _i_mul(_i_frac(1, 2), _i_add(sp[0], _i_mul(v2, spv[0]))),
                _i_mul(_i_frac(1, 2), _i_add(sp[1], _i_mul(v2, spv[1]))),
            )
            p2phi = _ci_mul(p2, phi)
            rad = _ci_sqrt_rhp(_ci_mul(phi, (_i_add(_i_int(2), p2phi[0]), p2phi[1])))
            K = _ci_div((_i_int(1), _i_int(0)), rad)
            rho = _ci_div(
                (_i_int(1), _i_int(0)),
                _ci_add((_i_add(_i_int(1), p2phi[0]), p2phi[1]), _ci_mul(p, rad)),
            )
            max_K = max(max_K, _ci_abs_hi(K))
            max_rho = max(max_rho, _ci_abs_hi(rho))
    return max_K, max_rho, max_imp


def _certify_panel_v(p_lo, p_hi, rv_num, rv_den, n_p=20, n_th=64):
    rv = _i_frac(rv_num, rv_den)
    irv = _i_frac(rv_den, rv_num)
    ae = _i_mul(_i_frac(1, 2), _i_add(rv, irv))
    be = _i_mul(_i_frac(1, 2), _i_sub(rv, irv))
    span = _i_sub(p_hi, p_lo)
    max_K = max_rho = max_imv = 0
    for it in range(n_th):
        th = (_i_mul(PI, _i_frac(it, n_th))[0], _i_mul(PI, _i_frac(it + 1, n_th))[1])
        ct, st = _i_cos_sin(th)
        v = (
            _i_mul(_i_frac(1, 2), _i_add(_i_int(1), _i_mul(ae, ct))),
            _i_mul(_i_frac(1, 2), _i_mul(be, st)),
        )
        max_imv = max(max_imv, _i_abs_hi(v[1]))
        v2 = _ci_sqr(v)
        for ip in range(n_p):
            p = (
                _i_add(p_lo, _i_mul(span, _i_frac(ip, n_p)))[0],
                _i_add(p_lo, _i_mul(span, _i_frac(ip + 1, n_p)))[1],
            )
            p2 = _i_sqr(p)
            sp = _i_sinc_half_sq(p)
            pv = (_i_mul(p, v[0]), _i_mul(p, v[1]))
            spv = _ci_sinc_half_sq(pv)
            v2spv = _ci_mul(v2, spv)
            phi = (
                _i_mul(_i_frac(1, 2), _i_add(sp, v2spv[0])),
                _i_mul(_i_frac(1, 2), v2spv[1]),
            )
            p2phi = (_i_mul(p2, phi[0]), _i_mul(p2, phi[1]))
            rad = _ci_sqrt_rhp(_ci_mul(phi, (_i_add(_i_int(2), p2phi[0]), p2phi[1])))
            K = _ci_div((_i_int(1), _i_int(0)), rad)
            rho = _ci_div(
                (_i_int(1), _i_int(0)),
                _ci_add(
                    (_i_add(_i_int(1), p2phi[0]), p2phi[1]),
                    (_i_mul(p, rad[0]), _i_mul(p, rad[1])),
                ),
            )
            max_K = max(max_K, _ci_abs_hi(K))
            max_rho = max(max_rho, _ci_abs_hi(rho))
    return max_K, max_rho, max_imv


def _cosh_upper(x_int):
    return _i_cosh_sinh((x_int, x_int))[0][1]


def compute_certified_G_table(max_c=10, s_out=10**14):
    """Compute certified integer intervals [lo, hi] (scaled by s_out) enclosing
    the 3D simple random walk Green's function G_0(x, y, z; 1/6) for all
    0 <= z <= y <= x <= max_c, via 2-panel 2D Gauss-Legendre quadrature with
    rigorous Chebyshev-Bernstein ellipse remainder bounds."""
    t0 = time.monotonic()
    N_p, N_v = 40, 28
    rp_num, rp_den = 3, 2
    rv_num, rv_den = 9, 5

    xp, wp = _gl_nodes_weights(N_p)
    xv, wv = _gl_nodes_weights(N_v)
    hp = _i_mul(PI, _i_frac(1, 2))
    panels = [(_i_int(0), hp), (hp, PI)]

    err_fac_p = _i_div(
        _i_int(6),
        _i_mul(
            _i_frac(rp_num ** (2 * N_p), rp_den ** (2 * N_p)),
            _i_sub(_i_int(1), _i_frac(rp_den, rp_num)),
        ),
    )[1]
    err_fac_v = _i_div(
        _i_int(6),
        _i_mul(
            _i_frac(rv_num ** (2 * N_v), rv_den ** (2 * N_v)),
            _i_sub(_i_int(1), _i_frac(rv_den, rv_num)),
        ),
    )[1]

    panel_certs = []
    for p_lo, p_hi in panels:
        mkp, mrp, imp = _certify_panel_p(p_lo, p_hi, rp_num, rp_den, n_th=64, n_v=16)
        mkv, mrv, imv = _certify_panel_v(p_lo, p_hi, rv_num, rv_den, n_p=20, n_th=64)
        panel_certs.append((mkp, mrp, imp, mkv, mrv, imv))

    coords = [(x, y, z) for x in range(max_c + 1) for y in range(x + 1) for z in range(y + 1)]
    accs = [(0, 0) for _ in coords]
    half = _i_frac(1, 2)

    for p_lo, p_hi in panels:
        mid = ((p_lo[0] + p_hi[1]) >> 1, (p_lo[0] + p_hi[1]) >> 1)
        hw = ((p_hi[1] - p_lo[0]) >> 1, (p_hi[1] - p_lo[0]) >> 1)
        for ip in range(N_p):
            p = _i_add(mid, _i_mul(hw, xp[ip]))
            c_xp = [_i_cos_sin(_i_mul(_i_int(k), p))[0] for k in range(max_c + 1)]
            for iv in range(N_v):
                v = _i_mul(half, _i_add(_i_int(1), xv[iv]))
                pv = _i_mul(p, v)
                sp = _i_sinc_half_sq(p)
                spv = _i_sinc_half_sq(pv)
                phi = _i_mul(half, _i_add(sp, _i_mul(_i_sqr(v), spv)))
                p2phi = _i_mul(_i_sqr(p), phi)
                rad = _i_sqrt(_i_mul(phi, _i_add(_i_int(2), p2phi)))
                K = _i_div(_i_int(1), rad)
                rho = _i_div(_i_int(1), _i_add(_i_add(_i_int(1), p2phi), _i_mul(p, rad)))
                w = _i_mul(_i_mul(wp[ip], wv[iv]), K)
                c_xpv = [_i_cos_sin(_i_mul(_i_int(k), pv))[0] for k in range(max_c + 1)]
                rpow = [_i_int(1)]
                for _ in range(max_c):
                    rpow.append(_i_mul(rpow[-1], rho))
                for idx, (x, y, z) in enumerate(coords):
                    osc = _i_add(_i_mul(c_xp[x], c_xpv[y]), _i_mul(c_xpv[x], c_xp[y]))
                    accs[idx] = _i_add(accs[idx], _i_mul(w, _i_mul(osc, rpow[z])))

    pref = _i_div(_i_int(3), _i_mul(_i_int(8), PI))
    g_int = {}
    max_width = 0
    for idx, (x, y, z) in enumerate(coords):
        err_total = 0
        for mkp, mrp, imp, mkv, mrv, imv in panel_certs:
            chx_p = _cosh_upper((x * imp) if x else 0)
            chy_p = _cosh_upper((y * imp) if y else 0)
            rp_pow = ONE
            for _ in range(z):
                rp_pow = -((-(rp_pow * mrp)) >> SHIFT)
            mp = _i_mul(_i_mul((2 * chx_p, 2 * chx_p), (chy_p, chy_p)), _i_mul((mkp, mkp), (rp_pow, rp_pow)))[1]
            eps_p = -((-(2 * mp * err_fac_p)) >> SHIFT)

            chx_v = _cosh_upper(_i_mul(_i_int(x), _i_mul(PI, (imv, imv)))[1]) if x else ONE
            chy_v = _cosh_upper(_i_mul(_i_int(y), _i_mul(PI, (imv, imv)))[1]) if y else ONE
            osc_v = chx_v + chy_v
            rv_pow = ONE
            for _ in range(z):
                rv_pow = -((-(rv_pow * mrv)) >> SHIFT)
            mv = _i_mul((osc_v, osc_v), _i_mul((mkv, mkv), (rv_pow, rv_pow)))[1]
            eps_v = -((-(2 * mv * err_fac_v)) >> SHIFT)
            err_total += eps_p + eps_v

        val = _i_mul(pref, (accs[idx][0] - err_total, accs[idx][1] + err_total))
        lo = (val[0] * s_out) // ONE
        hi = -(((-val[1]) * s_out) // ONE)
        g_int[(x, y, z)] = (lo, hi)
        if hi - lo > max_width:
            max_width = hi - lo

    g0_lo, g0_hi = g_int[(0, 0, 0)]
    g1_lo, g1_hi = g_int[(1, 0, 0)]
    assert g0_lo - g1_hi <= s_out <= g0_hi - g1_lo, "Discrete Laplacian failed at origin"
    assert 1516386 * (s_out // 10**6) <= g0_lo and g0_hi <= 1516387 * (s_out // 10**6)
    sys.stderr.write(
        f"Certified G_0(x,y,z;1/6) table ({len(coords)} entries, max_c={max_c}): "
        f"G(0) in [{g0_lo/s_out:.12f}, {g0_hi/s_out:.12f}], "
        f"max_width={max_width/s_out:.2e} ({time.monotonic()-t0:.2f}s)\n"
    )
    return g_int


# ==============================================================================
# PART 2: Certified Lower Bound via Non-Backtracking Hara-Slade-Sokal (M_G = 8)
# ==============================================================================
M_G = 8
HOLDER_Q = 14
S_M = 10**14
S_U = 10**12
W_SCALE = 10**12
WQ_SCALE = 10**12


def _key_g(x, y, z):
    a = x if x >= 0 else -x
    b = y if y >= 0 else -y
    c = z if z >= 0 else -z
    if a < b:
        a, b = b, a
    if b < c:
        b, c = c, b
    if a < b:
        a, b = b, a
    return (a, b, c)


def _canon_pts(pts):
    if not pts:
        return ()
    x0, y0, z0 = pts[0]
    if x0 != 0:
        s = x0
        out = [(s * x, y, z) for (x, y, z) in pts]
    elif y0 != 0:
        s = y0
        out = [(s * y, z, x) for (x, y, z) in pts]
    else:
        s = z0
        out = [(s * z, x, y) for (x, y, z) in pts]
    p = -1
    for i in range(1, len(out)):
        if out[i][1] or out[i][2]:
            p = i
            break
    sw = ny = nz = False
    if p >= 0:
        py, pz = out[p][1], out[p][2]
        if abs(py) < abs(pz):
            sw = True
            py, pz = pz, py
        if py < 0:
            ny = True
            py = -py
        if pz < 0:
            nz = True
            pz = -pz
        if pz == 0:
            for i in range(p + 1, len(out)):
                vz = out[i][1] if sw else out[i][2]
                if nz:
                    vz = -vz
                if vz:
                    if vz < 0:
                        nz = not nz
                    break
        elif py == pz:
            for i in range(p + 1, len(out)):
                vy = out[i][2] if sw else out[i][1]
                vz = out[i][1] if sw else out[i][2]
                if ny:
                    vy = -vy
                if nz:
                    vz = -vz
                if vy != vz:
                    if vy < vz:
                        sw = not sw
                        ny, nz = nz, ny
                    break
    sy = -1 if ny else 1
    sz = -1 if nz else 1
    if not sw:
        return tuple((x, sy * y, sz * z) for (x, y, z) in out)
    return tuple((x, sy * z, sz * y) for (x, y, z) in out)


def _solve_multi_float(A, B_cols):
    n = len(A)
    r = len(B_cols)
    aug = [A[i][:] + [B_cols[c][i] for c in range(r)] for i in range(n)]
    for i in range(n):
        piv = i
        mx = abs(aug[i][i])
        for row in range(i + 1, n):
            av = abs(aug[row][i])
            if av > mx:
                mx = av
                piv = row
        if piv != i:
            aug[i], aug[piv] = aug[piv], aug[i]
        ri = aug[i]
        inv_p = 1.0 / ri[i]
        for j in range(i, n + r):
            ri[j] *= inv_p
        for row in range(i + 1, n):
            rr = aug[row]
            f = rr[i]
            if f:
                for j in range(i + 1, n + r):
                    rr[j] -= f * ri[j]
    U = [[0.0] * n for _ in range(r)]
    for i in range(n - 1, -1, -1):
        ri = aug[i]
        for c in range(r):
            s = ri[n + c]
            for j in range(i + 1, n):
                s -= ri[j] * U[c][j]
            U[c][i] = s
    return U


def build_and_certify_lower_bound(g_int):
    t0 = time.monotonic()
    s_m = S_M
    s_u = S_U
    su_sm = s_m * s_u
    w_scale = W_SCALE
    wq_scale = WQ_SCALE
    q_exp = HOLDER_Q
    w_scale_q = w_scale ** q_exp
    dirs = DIRS
    neg_dir = NEG_DIR
    inv_sm = 1.0 / s_m

    # Precompute flat lookup tables for G_0(dx, dy, dz) in [-10, 10]^3
    # (avoids repeated sorting and dict hashing in the inner loop)
    c_span = 21  # index = c + 10
    c_off = 10
    g_lo_tbl = [0] * (c_span ** 3)
    g_hi_tbl = [0] * (c_span ** 3)
    for x in range(-c_off, c_off + 1):
        for y in range(-c_off, c_off + 1):
            for z in range(-c_off, c_off + 1):
                k = _key_g(x, y, z)
                if k[0] <= c_off:
                    lo, hi = g_int[k]
                    idx = ((x + c_off) * c_span + (y + c_off)) * c_span + (z + c_off)
                    g_lo_tbl[idx] = lo
                    g_hi_tbl[idx] = hi

    def f_nb_iv(vx, vy, vz, da):
        idx0 = ((vx + c_off) * c_span + (vy + c_off)) * c_span + (vz + c_off)
        dx, dy, dz = dirs[da]
        idx1 = idx0 + (dx * c_span + dy) * c_span + dz
        return ((5 * g_lo_tbl[idx0] - g_hi_tbl[idx1]) // 6, -((-(5 * g_hi_tbl[idx0] - g_lo_tbl[idx1])) // 6))

    d_neg5_24_lo = -(5 * s_m // 24) - 1
    d_neg5_24_hi = -(5 * s_m // 24)
    d_pos1_24_lo = s_m // 24
    d_pos1_24_hi = s_m // 24 + 1
    dir_step = [((dx * c_span + dy) * c_span + dz) for dx, dy, dz in dirs]

    # Build M_G-memory automaton
    sid = {(): 0}
    states = [()]
    bfs = deque([0])
    adj = []
    while bfs:
        u = bfs.popleft()
        st = states[u]
        ss = set(st)
        out = []
        for d_idx, (dx, dy, dz) in enumerate(dirs):
            if (dx, dy, dz) in ss:
                continue
            npts = [(-dx, -dy, -dz)] + [(x - dx, y - dy, z - dz) for (x, y, z) in st[:M_G - 1]]
            nst = _canon_pts(npts)
            v = sid.get(nst)
            if v is None:
                v = len(states)
                sid[nst] = v
                states.append(nst)
                bfs.append(v)
            out.append((v, d_idx))
        adj.append(out)

    n_states = len(states)
    sys.stderr.write(f"Built NBRW-edge automaton (M_G={M_G}): {n_states} states ({time.monotonic()-t0:.2f}s)\n")

    # Precompute integer interval transition table for P_nb(v, da, db) on all
    # reachable offsets |vx|, |vy|, |vz| <= 8 (fits in 17^3 * 36 = 176,868 entries)
    p_off = 8
    p_span = 17
    p_lo_tbl = [0] * (p_span * p_span * p_span * 36)
    p_hi_tbl = [0] * (p_span * p_span * p_span * 36)
    for vx in range(-p_off, p_off + 1):
        for vy in range(-p_off, p_off + 1):
            for vz in range(-p_off, p_off + 1):
                base_g = ((vx + c_off) * c_span + (vy + c_off)) * c_span + (vz + c_off)
                base_p = (((vx + p_off) * p_span + (vy + p_off)) * p_span + (vz + p_off)) * 36
                b_lo = g_lo_tbl[base_g]
                b_hi = g_hi_tbl[base_g]
                for da in range(6):
                    ix, iy, iz = dirs[da]
                    sa = dir_step[da]
                    d_lo = g_lo_tbl[base_g + sa]
                    d_hi = g_hi_tbl[base_g + sa]
                    row_p = base_p + da * 6
                    is_neg = (vx == -ix and vy == -iy and vz == -iz)
                    is_zero = (vx == 0 and vy == 0 and vz == 0)
                    nda = neg_dir[da]
                    for db in range(6):
                        sb = dir_step[db]
                        a_lo = g_lo_tbl[base_g - sb]
                        a_hi = g_hi_tbl[base_g - sb]
                        c_lo = g_lo_tbl[base_g + sa - sb]
                        c_hi = g_hi_tbl[base_g + sa - sb]
                        lo = (25 * a_lo - 5 * b_hi - 5 * c_hi + d_lo) // 144
                        hi = -((-(25 * a_hi - 5 * b_lo - 5 * c_lo + d_hi)) // 144)
                        if is_neg and db == nda:
                            lo += d_neg5_24_lo
                            hi += d_neg5_24_hi
                        if is_zero and db == da:
                            lo += d_pos1_24_lo
                            hi += d_pos1_24_hi
                        p_lo_tbl[row_p + db] = lo
                        p_hi_tbl[row_p + db] = hi

    edge_w_hi = [None] * n_states
    max_cert_gap = 0
    for u in range(1, n_states):
        B = states[u]
        k = len(B)
        m = 6 * k
        b0 = B[0]
        d_in = DIR_INDEX[(-b0[0], -b0[1], -b0[2])]
        out_u = adj[u]
        n_out = len(out_u)

        nodes_x = [b[0] for b in B for _ in range(6)]
        nodes_y = [b[1] for b in B for _ in range(6)]
        nodes_z = [b[2] for b in B for _ in range(6)]
        nodes_d = [d for b in B for d in range(6)]

        M_lo = [None] * m
        M_hi = [None] * m
        M_fl = [None] * m
        for i in range(m):
            ax = nodes_x[i] - p_off
            ay = nodes_y[i] - p_off
            az = nodes_z[i] - p_off
            da6 = nodes_d[i] * 6
            rlo = [0] * m
            rhi = [0] * m
            rfl = [0.0] * m
            for j in range(m):
                idx = (((nodes_x[j] - ax) * p_span + (nodes_y[j] - ay)) * p_span + (nodes_z[j] - az)) * 36 + da6 + nodes_d[j]
                lo = p_lo_tbl[idx]
                hi = p_hi_tbl[idx]
                if i == j:
                    lo += s_m
                    hi += s_m
                rlo[j] = lo
                rhi[j] = hi
                rfl[j] = 0.5 * (lo + hi) * inv_sm
            M_lo[i] = rlo
            M_hi[i] = rhi
            M_fl[i] = rfl

        p_lo = [0] * m
        p_hi = [0] * m
        d_in6 = d_in * 6
        for j in range(m):
            idx = (((nodes_x[j] + p_off) * p_span + (nodes_y[j] + p_off)) * p_span + (nodes_z[j] + p_off)) * 36 + d_in6 + nodes_d[j]
            p_lo[j] = p_lo_tbl[idx]
            p_hi[j] = p_hi_tbl[idx]

        f_all_lo = [0] * m
        f_all_hi = [0] * m
        for i in range(m):
            lo, hi = f_nb_iv(-nodes_x[i], -nodes_y[i], -nodes_z[i], nodes_d[i])
            f_all_lo[i] = lo
            f_all_hi[i] = hi
        f0_all_hi = f_nb_iv(0, 0, 0, d_in)[1]

        b_cols = [[0.5 * (f_all_lo[i] + f_all_hi[i]) * inv_sm for i in range(m)]]
        f_bad_hi_list = []
        f0_bad_lo_list = []
        base_f0 = (p_off * p_span + p_off) * p_span + p_off
        for _, d_out in out_u:
            bad_last = neg_dir[d_out]
            blo = [0] * m
            bhi = [0] * m
            for i in range(m):
                idx = (((p_off - nodes_x[i]) * p_span + (p_off - nodes_y[i])) * p_span + (p_off - nodes_z[i])) * 36 + nodes_d[i] * 6 + bad_last
                blo[i] = p_lo_tbl[idx]
                bhi[i] = p_hi_tbl[idx]
            f_bad_hi_list.append(bhi)
            f0_bad_lo_list.append(p_lo_tbl[base_f0 * 36 + d_in6 + bad_last])
            b_cols.append([0.5 * (blo[i] + bhi[i]) * inv_sm for i in range(m)])

        U_fl = _solve_multi_float(M_fl, b_cols)
        u_all_int = [round(U_fl[0][j] * s_u) for j in range(m)]
        u_edge_ints = [
            [u_all_int[j] - round(U_fl[1 + c][j] * s_u) for j in range(m)]
            for c in range(n_out)
        ]

        whis = [0] * n_out
        for c in range(n_out):
            uc = u_edge_ints[c]
            bhi = f_bad_hi_list[c]
            max_exc = 0
            for i in range(m):
                rlo = M_lo[i]
                rhi = M_hi[i]
                acc = 0
                for j in range(m):
                    uj = uc[j]
                    if uj >= 0:
                        acc += rhi[j] * uj
                    else:
                        acc += rlo[j] * uj
                exc = acc - (f_all_lo[i] - bhi[i]) * s_u
                if exc > max_exc:
                    max_exc = exc
            pu = 0
            for j in range(m):
                uj = uc[j]
                if uj >= 0:
                    pu += p_lo[j] * uj
                else:
                    pu += p_hi[j] * uj
            f0_hi = (f0_all_hi - f0_bad_lo_list[c]) * s_u
            num_hi = f0_hi - pu + max_exc
            if num_hi <= 0:
                raise AssertionError(f"Non-positive loop bound at state {u} edge {c}")
            whis[c] = -((-(num_hi * w_scale)) // su_sm)
            if max_exc > max_cert_gap:
                max_cert_gap = max_exc

        edge_w_hi[u] = whis
        if u % 3000 == 0:
            sys.stderr.write(f"  certified {u}/{n_states - 1} states ({time.monotonic()-t0:.1f}s)\n")

    sys.stderr.write(
        f"Certified all {n_states - 1} NBRW-edge states; "
        f"max residual gap={max_cert_gap/su_sm:.2e} ({time.monotonic()-t0:.2f}s)\n"
    )

    # Check Holder exponent candidates in float (untrusted heuristic selection)
    best_q = q_exp
    best_est = -1.0
    for q_try in (11, 12, 13, 14, 15, 16, 17):
        wfs_try = [[(w / w_scale) ** q_try for w in edge_w_hi[u]] for u in range(1, n_states)]
        v = [1.0] * n_states
        nv = [0.0] * n_states
        hi_r = 1.0
        for _ in range(45):
            mx = 0.0
            lo_r = 1e30
            hi_r = 0.0
            for u in range(1, n_states):
                s = 0.0
                out_u = adj[u]
                wfs = wfs_try[u - 1]
                for c in range(len(out_u)):
                    s += wfs[c] * v[out_u[c][0]]
                nv[u] = s
                r = s / v[u]
                if r < lo_r:
                    lo_r = r
                if r > hi_r:
                    hi_r = r
                if s > mx:
                    mx = s
            inv_mx = 1.0 / mx
            for u in range(1, n_states):
                v[u] = nv[u] * inv_mx
            if hi_r - lo_r < 1e-7 * hi_r:
                break
        lo_est = (5.0 ** q_try / hi_r) ** (1.0 / (q_try - 1.0))
        sys.stderr.write(f"  q_try={q_try:2d}: lo_est={lo_est:.7f}\n")
        if lo_est > best_est:
            best_est = lo_est
            best_q = q_try

    q_exp = best_q
    w_scale_q = w_scale ** q_exp
    edge_wq = [None] * n_states
    edge_wf = [None] * n_states
    for u in range(1, n_states):
        wqs = [-((-(w_hi ** q_exp * wq_scale)) // w_scale_q) for w_hi in edge_w_hi[u]]
        edge_wq[u] = wqs
        edge_wf[u] = [wq / wq_scale for wq in wqs]
    del edge_w_hi

    # Final Perron vector hint for best_q
    v = [1.0] * n_states
    nv = [0.0] * n_states
    rho = 1.0
    for it in range(1, 80):
        mx = 0.0
        lo_r = 1e30
        hi_r = 0.0
        for u in range(1, n_states):
            s = 0.0
            out_u = adj[u]
            wfs = edge_wf[u]
            for c in range(len(out_u)):
                s += wfs[c] * v[out_u[c][0]]
            nv[u] = s
            r = s / v[u]
            if r < lo_r:
                lo_r = r
            if r > hi_r:
                hi_r = r
            if s > mx:
                mx = s
        inv_mx = 1.0 / mx
        for u in range(1, n_states):
            v[u] = nv[u] * inv_mx
        rho = hi_r
        if hi_r - lo_r < 1e-8 * hi_r:
            break

    # Exact integer Collatz-Wielandt certificate
    Q_cw = 10**9
    P_cw = math.ceil(rho * (1.0 + 2e-7) * Q_cw)
    v_scale = 10**12
    v_int = [1] + [max(1, math.ceil(v[u] * v_scale)) for u in range(1, n_states)]
    denom_cw = P_cw * wq_scale
    for _ in range(40):
        raised = 0
        for u in range(1, n_states):
            s = 0
            out_u = adj[u]
            wqs = edge_wq[u]
            for c in range(len(out_u)):
                s += wqs[c] * v_int[out_u[c][0]]
            need = (Q_cw * s + denom_cw - 1) // denom_cw
            if need > v_int[u]:
                v_int[u] = need
                raised += 1
        if raised == 0:
            break
    else:
        raise AssertionError("Lower-bound Collatz-Wielandt relaxation did not converge")

    for u in range(1, n_states):
        if v_int[u] <= 0:
            raise AssertionError(f"Non-positive v_int at {u}")
        s = 0
        out_u = adj[u]
        wqs = edge_wq[u]
        for c in range(len(out_u)):
            s += wqs[c] * v_int[out_u[c][0]]
        if Q_cw * s > denom_cw * v_int[u]:
            raise AssertionError(f"Lower-bound Collatz-Wielandt failed at state {u}")

    lo_q = 10**6
    rhs = (lo_q ** (q_exp - 1)) * (5 ** q_exp) * Q_cw
    target_pow = rhs // P_cw
    a, b = 4 * lo_q, 5 * lo_q
    while a < b:
        mid = (a + b + 1) // 2
        if mid ** (q_exp - 1) <= target_pow:
            a = mid
        else:
            b = mid - 1
    lo_p = a
    assert (lo_p ** (q_exp - 1)) * P_cw <= (lo_q ** (q_exp - 1)) * (5 ** q_exp) * Q_cw
    assert g_int[(0, 0, 0)][1] < 2 * S_M

    sys.stderr.write(
        f"LOWER BOUND CERTIFIED: mu_3 >= {lo_p}/{lo_q} = {lo_p/lo_q:.6f} "
        f"(q={q_exp}, P/Q={P_cw}/{Q_cw}, total {time.monotonic()-t0:.2f}s)\n"
    )
    return lo_p, lo_q


# ==============================================================================
# PART 3: Certified Upper Bound via Selective-Memory Automaton
#         (L_base = 14, L_max = 16 on ||p||_inf <= 1)
# ==============================================================================
L_MAX = 16
T_INIT = L_MAX - 1
SLACK = 2
TARGET_P = 4737143
TARGET_Q = 1000000


def build_upper_automaton():
    t0 = time.monotonic()
    t_init = T_INIT
    slack = SLACK
    dirs = DIRS

    state_to_id = {0: 0}
    queue = deque([0])
    head = array("I", [0])
    nbr = array("I")

    xs = [0] * L_MAX
    ys = [0] * L_MAX
    zs = [0] * L_MAX
    ts = [0] * L_MAX
    nxs = [0] * L_MAX
    nys = [0] * L_MAX
    nzs = [0] * L_MAX
    nts = [0] * L_MAX

    pop = queue.popleft
    push = queue.append
    get_id = state_to_id.get
    head_append = head.append
    nbr_append = nbr.append
    next_id = 1

    while queue:
        key = pop()
        n = 0
        forb = 0
        k = key
        while k:
            w = k & 0xFFFF
            k >>= 16
            t = w & 0xF
            z = ((w >> 4) & 0xF) - 8
            y = ((w >> 8) & 0xF) - 8
            x = ((w >> 12) & 0xF) - 8
            xs[n] = x
            ys[n] = y
            zs[n] = z
            ts[n] = t
            n += 1
            ax = x if x >= 0 else -x
            ay = y if y >= 0 else -y
            az = z if z >= 0 else -z
            if ax + ay + az == 1:
                if x == 1:
                    forb |= 1
                elif x == -1:
                    forb |= 2
                elif y == 1:
                    forb |= 4
                elif y == -1:
                    forb |= 8
                elif z == 1:
                    forb |= 16
                else:
                    forb |= 32

        for d_idx in range(6):
            if forb & (1 << d_idx):
                continue
            dx, dy, dz = dirs[d_idx]
            m = 1
            nxs[0] = -1
            nys[0] = 0
            nzs[0] = 0
            nts[0] = t_init

            if dx != 0:
                sgn = dx
                for i in range(n):
                    nt = ts[i] - 1
                    rx = xs[i] - dx
                    ry = ys[i]
                    rz = zs[i]
                    ax = rx if rx >= 0 else -rx
                    ay = ry if ry >= 0 else -ry
                    az = rz if rz >= 0 else -rz
                    dist = ax + ay + az
                    if nt >= dist and (nt >= dist + slack or (ax <= 1 and ay <= 1 and az <= 1)):
                        nxs[m] = sgn * rx
                        nys[m] = ry
                        nzs[m] = rz
                        nts[m] = nt
                        m += 1
            elif dy != 0:
                sgn = dy
                for i in range(n):
                    nt = ts[i] - 1
                    rx = xs[i]
                    ry = ys[i] - dy
                    rz = zs[i]
                    ax = rx if rx >= 0 else -rx
                    ay = ry if ry >= 0 else -ry
                    az = rz if rz >= 0 else -rz
                    dist = ax + ay + az
                    if nt >= dist and (nt >= dist + slack or (ax <= 1 and ay <= 1 and az <= 1)):
                        nxs[m] = sgn * ry
                        nys[m] = rz
                        nzs[m] = rx
                        nts[m] = nt
                        m += 1
            else:
                sgn = dz
                for i in range(n):
                    nt = ts[i] - 1
                    rx = xs[i]
                    ry = ys[i]
                    rz = zs[i] - dz
                    ax = rx if rx >= 0 else -rx
                    ay = ry if ry >= 0 else -ry
                    az = rz if rz >= 0 else -rz
                    dist = ax + ay + az
                    if nt >= dist and (nt >= dist + slack or (ax <= 1 and ay <= 1 and az <= 1)):
                        nxs[m] = sgn * rz
                        nys[m] = rx
                        nzs[m] = ry
                        nts[m] = nt
                        m += 1

            p = -1
            for i in range(1, m):
                if nys[i] or nzs[i]:
                    p = i
                    break

            swap_yz = neg_y = neg_z = False
            if p >= 0:
                py = nys[p]
                pz = nzs[p]
                ay = py if py >= 0 else -py
                az = pz if pz >= 0 else -pz
                if ay < az:
                    swap_yz = True
                    py, pz = pz, py
                    ay, az = az, ay
                if py < 0:
                    neg_y = True
                    py = -py
                if pz < 0:
                    neg_z = True
                    pz = -pz
                if pz == 0:
                    for i in range(p + 1, m):
                        vz = nys[i] if swap_yz else nzs[i]
                        if neg_z:
                            vz = -vz
                        if vz:
                            if vz < 0:
                                neg_z = not neg_z
                            break
                elif py == pz:
                    for i in range(p + 1, m):
                        vy = nzs[i] if swap_yz else nys[i]
                        vz = nys[i] if swap_yz else nzs[i]
                        if neg_y:
                            vy = -vy
                        if neg_z:
                            vz = -vz
                        if vy != vz:
                            if vy < vz:
                                swap_yz = not swap_yz
                                neg_y, neg_z = neg_z, neg_y
                            break

            sy = -1 if neg_y else 1
            sz = -1 if neg_z else 1
            nkey = 0
            if not swap_yz:
                for i in range(m - 1, -1, -1):
                    nkey = (
                        (nkey << 16)
                        | ((nxs[i] + 8) << 12)
                        | ((sy * nys[i] + 8) << 8)
                        | ((sz * nzs[i] + 8) << 4)
                        | nts[i]
                    )
            else:
                for i in range(m - 1, -1, -1):
                    nkey = (
                        (nkey << 16)
                        | ((nxs[i] + 8) << 12)
                        | ((sy * nzs[i] + 8) << 8)
                        | ((sz * nys[i] + 8) << 4)
                        | nts[i]
                    )

            tid = get_id(nkey)
            if tid is None:
                tid = next_id
                next_id += 1
                state_to_id[nkey] = tid
                push(nkey)
            nbr_append(tid)

        head_append(len(nbr))

    sys.stderr.write(
        f"Built upper automaton (L_base=14, L_max=16, ||p||_inf<=1): "
        f"{next_id} states, {len(nbr)} transitions ({time.monotonic()-t0:.2f}s)\n"
    )
    return next_id, head, nbr


def check_small_counts(n_states, head, nbr, max_n=6):
    cur = [0] * n_states
    cur[0] = 1
    counts = []
    for _ in range(max_n):
        nxt = [0] * n_states
        for i in range(n_states):
            ci = cur[i]
            if ci:
                for k in range(head[i], head[i + 1]):
                    nxt[nbr[k]] += ci
        counts.append(sum(nxt))
        cur = nxt
    return counts


def certify_upper_bound(n_states, head, nbr, P, Q, max_iters=60):
    t0 = time.monotonic()
    v = array("d", (float(head[i + 1] - head[i]) for i in range(n_states)))
    w = array("d", [0.0]) * n_states
    target = P / Q

    for it in range(1, max_iters + 1):
        mx = 0.0
        hi = 0.0
        for i in range(n_states):
            s = 0.0
            for k in range(head[i], head[i + 1]):
                s += v[nbr[k]]
            w[i] = s
            vi = v[i]
            if vi > 0.0:
                r = s / vi
                if r > hi:
                    hi = r
            if s > mx:
                mx = s
        inv_mx = 1.0 / mx
        for i in range(n_states):
            v[i] = w[i] * inv_mx
        if it in (15, 25, 35, 45) or hi < target - 2e-7:
            sys.stderr.write(f"  upper power iter {it}: hi={hi:.7f} ({time.monotonic()-t0:.1f}s)\n")
        if it >= 20 and hi < target - 2e-7:
            break

    scale = 10**11
    u64_safe = ((1 << 64) - 1) // Q
    v_int = array("Q", (max(1, math.ceil(vi * scale)) for vi in v))
    del v, w

    for _ in range(40):
        raised = 0
        for i in range(n_states):
            s = 0
            for k in range(head[i], head[i + 1]):
                s += v_int[nbr[k]]
            if s > u64_safe:
                raise OverflowError("uint64 overflow in upper-bound certificate")
            need = (Q * s + P - 1) // P
            if need > v_int[i]:
                v_int[i] = need
                raised += 1
        if raised == 0:
            break
    else:
        raise AssertionError("Upper-bound Collatz-Wielandt relaxation did not converge")

    for i in range(n_states):
        vi = v_int[i]
        if vi <= 0:
            raise AssertionError(f"Non-positive entry at state {i}")
        s = 0
        for k in range(head[i], head[i + 1]):
            s += v_int[nbr[k]]
        if Q * s > P * vi:
            raise AssertionError(f"Upper-bound Collatz-Wielandt failed at state {i}")

    sys.stderr.write(
        f"UPPER BOUND CERTIFIED: mu_3 <= {P}/{Q} = {P/Q:.6f} ({time.monotonic()-t0:.2f}s)\n"
    )
    return P, Q


def main():
    t0 = time.monotonic()
    # 1. Certified lower bound (non-backtracking HSS, M_G = 8, optimized Holder q)
    g_int = compute_certified_G_table(max_c=10, s_out=S_M)
    lo_p, lo_q = build_and_certify_lower_bound(g_int)
    del g_int

    # 2. Certified upper bound (selective-memory automaton, L_base=14, L_max=16, ||p||_inf<=1)
    n_states, head, nbr = build_upper_automaton()
    counts = check_small_counts(n_states, head, nbr, max_n=6)
    expected = [6, 30, 150, 726, 3534, 16926]
    assert counts == expected, f"Walk count mismatch: {counts} != {expected}"
    sys.stderr.write(f"Sanity check passed: c_1..c_6 = {counts}\n")
    hi_p, hi_q = certify_upper_bound(n_states, head, nbr, TARGET_P, TARGET_Q)

    sys.stderr.write(
        f"COMPLETE in {time.monotonic()-t0:.2f}s: "
        f"[{lo_p}/{lo_q}, {hi_p}/{hi_q}] = [{lo_p/lo_q:.6f}, {hi_p/hi_q:.6f}]\n"
    )
    print(json.dumps({"interval": [f"{lo_p}/{lo_q}", f"{hi_p}/{hi_q}"]}))


if __name__ == "__main__":
    main()
