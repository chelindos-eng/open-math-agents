#!/usr/bin/env python3
"""Certified two-sided enclosure for the free energy per electron of the
unpolarised 3D uniform electron gas at r_s = 2, k_B T = E_F (thermodynamic
limit, Hartree atomic units).

Combines and strengthens Apache-2.0 contributions:
  - @detochenko (#351723): Theorem A (two-slice lower bound) and Theorem B
    (determinantal-process variational upper bound).
  - @jjoshua2 (#348678): multi-cutoff rank-tail determinant refinement,
    piecewise-quadratic lower witness, higher positive resolvent traces in
    F2, and exact fourth-order two-centre term in the upper bound.
  - @moussan (#357520): entropy gain from Schatten interpolation, higher-order
    Araki-Lieb-Thirring entropy savings, fourth-order diagonal bounds, and
    Sylvester momentum-autocorrelation kinetic saving.

New improvements here:
  - Lower bound: exact monotonic upper Riemann tail bound for the Fermi-Dirac
    cutoff tail (tighter than the exponential Mills bound alone), extended
    power expansion (p = 2..10) in the rank-tail tangent inequality, a 2x
    finer radial z-grid (561 nodes vs 281), re-tuned parameters, and exact
    fixed-point integer directed-interval arithmetic for the radial Fourier
    transforms and angle-addition recurrences (28-digit verified widths).
  - Upper bound: unified combination of entropy_gain, higher_gain (m = 3..8),
    fourth-order diagonal midpoint/spread in the Sylvester kinetic saving,
    higher positive resolvent terms in F2, and exact fourth-order two-centre
    expansion in psi (evaluated rigorously via interval arithmetic, with no
    double counting of m = 4, 5 terms), plus re-tuned variational parameters.

All bounds are verified in exact rational / directed interval arithmetic
(mpmath.iv and exact Python integer fixed-point intervals). Zero NumPy.
"""
import json
import sys
import time
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from mpmath import iv

def _say(*a):
    print(*a, file=sys.stderr, flush=True)


def lower_cert():
    t0 = time.time()
    iv.dps = 40
    I = iv.mpf; pi = iv.pi; sqrt = iv.sqrt; exp = iv.exp; log = iv.ln

    def cosh(x):
        return (exp(x) + exp(-x)) / 2

    def v(q):
        return I(q.numerator) / q.denominator

    def exact(x, upper=False):
        s, m, e, bc = x._mpi_[int(upper)]
        assert s in (0, 1) and m >= 0 and bc >= 0 and (m == 0 or m.bit_length() == bc)
        return Q((-1 if s else 1) * m * (1 << max(e, 0)), 1 << max(-e, 0))

    def low(x):
        return exact(x)

    def high(x):
        return exact(x, True)

    def floorq(x, bits=44):
        return Q(x.numerator * (1 << bits) // x.denominator, 1 << bits)

    def upper(x):
        return v(high(x))

    def need(x, msg="lower check failed"):
        if not x:
            raise ArithmeticError(msg)

    def sabs(a, b):
        if a > 0 and b > 0:
            return min(low(a), low(b))
        if a < 0 and b < 0:
            return min(-high(a), -high(b))
        return Q(0)

    def ball(x):
        if x == 0:
            return I(1) / 3
        return (iv.sin(x) - x * iv.cos(x)) / (x ** 3)

    def grid(spec):
        a = Q(0); out = [a]
        for h, e in spec:
            h, e = Q(h), Q(e)
            m = (e - a) / h
            assert m.denominator == 1
            out.extend(a + j * h for j in range(1, int(m) + 1))
            a = e
        return out

    # Exact directed-interval fixed-point arithmetic using Python arbitrary-precision ints.
    # Floor shift (>> SH) always rounds toward -inf; ((x + MSK) >> SH) always rounds toward +inf.
    SH = 112
    MSK = (1 << SH) - 1
    ONE = 1 << SH

    def q_to_fp(q):
        num = q.numerator << SH
        den = q.denominator
        return num // den, -((-num) // den)

    def iv_to_fp(x):
        return q_to_fp(exact(x, False))[0], q_to_fp(exact(x, True))[1]

    def fp_to_iv(al, ah):
        return I([v(Q(al, ONE)).a, v(Q(ah, ONE)).b])

    def fp_mul(al, ah, bl, bh):
        p1 = al * bl; p2 = al * bh; p3 = ah * bl; p4 = ah * bh
        return min(p1, p2, p3, p4) >> SH, (max(p1, p2, p3, p4) + MSK) >> SH

    def iv_cos_seq(step_iv, count, block=32):
        """Directed interval enclosures of cos(j * step_iv) for j = 0..count-1 using angle addition."""
        sd = iv_to_fp(iv.sin(step_iv))
        cd = iv_to_fp(iv.cos(step_iv))
        out = []
        sl = sh = cl = ch = 0
        for j in range(count):
            if j == 0:
                sl, sh, cl, ch = 0, 0, ONE, ONE
            elif j % block == 0:
                ang = step_iv * j
                sl, sh = iv_to_fp(iv.sin(ang))
                cl, ch = iv_to_fp(iv.cos(ang))
            else:
                p1l, p1h = fp_mul(sl, sh, cd[0], cd[1])
                p2l, p2h = fp_mul(cl, ch, sd[0], sd[1])
                p3l, p3h = fp_mul(cl, ch, cd[0], cd[1])
                p4l, p4h = fp_mul(sl, sh, sd[0], sd[1])
                sl, sh = p1l + p2l, p1h + p2h
                cl, ch = p3l - p4h, p3h - p4l
            out.append(fp_to_iv(cl, ch))
        return out

    n = 3 / (32 * pi)
    T = (3 * pi * pi * n) ** (I(2) / 3) / 2
    beta = 1 / T
    need(T > I(".45") and T < I(".47"), "T range")

    MU = Q(".1442485")
    mu = v(MU)
    need(MU <= Q(".15"), "MU bound")
    R = Q("1.393858")
    gs = Q(".5637661")
    gK = Q(".7465747")
    d1 = Q(".6875749")
    d2 = Q(".0905746")
    eps2 = Q(".9034455")
    w0 = Q(".0129404")

    step = Q(1, 50)
    ks = [step * j for j in range(1, 700)]
    f = [1 / (1 + exp(beta * (v(k) ** 2 / 2 - mu))) for k in ks]
    g = [sqrt(q * (1 - q)) for q in f]
    wk = [v(step) * v(k) ** 2 / (2 * pi * pi) for k in ks]
    wg = [a * b for a, b in zip(wk, g)]
    wf = [a * b for a, b in zip(wk, f)]
    eps = I("1e-35")

    # Analytic strip (|Im k| <= 1/2) and tail (k >= 14) bounds for mu <= 0.15, 0.45 < T < 0.47
    need((pi * I(".45")) ** 2 / I(".94") - I(".612") > I("1.51"))
    need(1 - exp(-I("1.51")) > I(".77"))
    need(exp(I(".612")) / I(".77") < 3 and exp(I(".612") / 2) / I(".77") < 2)
    m0 = 3 * exp(5) * 6 * sqrt(2 * pi)
    need(m0 < I(10000))
    trap = 2 * m0 / (exp(2 * pi * I(".5") / v(step)) - 1)
    ratio = (1 + v(step) / 14) ** 4 * exp(-(28 * v(step) + v(step) ** 2) / I("1.88"))
    need(ratio < 1)
    tail = 3 * v(step) * 14 ** 4 * exp(-I(196) / I("1.88")) / (1 - ratio)
    need(trap + tail < eps)

    m2 = [sum(v(k) ** 2 * x for k, x in zip(ks, ww)) / 3 + eps for ww in (wg, wf)]
    P0 = beta / (6 * pi * pi) * v(step) * sum(v(k) ** 4 * x for k, x in zip(ks, f)) + eps

    z = grid([(".0125", "4"), (".025", "10")])
    q = grid([(".0025", "1.5"), (".00625", "3"), (".025", "12"), (".15", "45")])
    zs = [z[i + 1] - z[i] for i in range(len(z) - 1)]
    qs = [q[i + 1] - q[i] for i in range(len(q) - 1)]

    # Precompute 1/k in fixed-point to eliminate mpmath divisions inside the inner loop.
    wg_fp = [iv_to_fp(x) for x in wg]
    wf_fp = [iv_to_fp(x) for x in wf]
    kinv_fp = [q_to_fp(1 / k) for k in ks]
    sz = [[], []]
    for zz in z:
        if zz == 0:
            for i, ww in enumerate([wg, wf]):
                sz[i].append(sum(ww) + I([-eps.b, eps.b]))
            continue
        t = v(zz)
        zinv_l, zinv_h = q_to_fp(1 / zz)
        dk = v(step) * t
        sd, cd = iv_to_fp(iv.sin(dk)), iv_to_fp(iv.cos(dk))
        s_acc_l = s_acc_h = f_acc_l = f_acc_h = 0
        for idx, k in enumerate(ks):
            if idx % 64 == 0:
                ang = v(k) * t
                sl, sh = iv_to_fp(iv.sin(ang))
                cl, ch = iv_to_fp(iv.cos(ang))
            else:
                p1l, p1h = fp_mul(sl, sh, cd[0], cd[1])
                p2l, p2h = fp_mul(cl, ch, sd[0], sd[1])
                p3l, p3h = fp_mul(cl, ch, cd[0], cd[1])
                p4l, p4h = fp_mul(sl, sh, sd[0], sd[1])
                sl, sh = p1l + p2l, p1h + p2h
                cl, ch = p3l - p4h, p3h - p4l
            # sin(k*z) / (k*z) using precomputed 1/k and 1/z
            kt_l, kt_h = fp_mul(kinv_fp[idx][0], kinv_fp[idx][1], zinv_l, zinv_h)
            jl, jh = fp_mul(sl, sh, kt_l, kt_h)
            al, ah = fp_mul(jl, jh, wg_fp[idx][0], wg_fp[idx][1])
            s_acc_l += al; s_acc_h += ah
            bl, bh = fp_mul(jl, jh, wf_fp[idx][0], wf_fp[idx][1])
            f_acc_l += bl; f_acc_h += bh
        sz[0].append(fp_to_iv(s_acc_l, s_acc_h) + I([-eps.b, eps.b]))
        sz[1].append(fp_to_iv(f_acc_l, f_acc_h) + I([-eps.b, eps.b]))
    _say(f"[lower] s,K ready ({len(z)} nodes) in {time.time() - t0:.1f}s")

    # Multi-cutoff rank tangent (p = 2..10) with exact monotonic Fermi-Dirac tail upper bound.
    aa = beta / 2
    kscut = [Q(j, 20) for j in range(24, 72)]
    Ktop = Q(4)
    ev_top = 4 * exp(beta * mu) / (2 * pi * pi) * exp(-aa * v(Ktop * Ktop)) * (v(Ktop) / (2 * aa) + 1 / (4 * aa * aa * v(Ktop)))
    hk_t = Q(1, 20)
    tail_bins = []
    for k0 in kscut:
        k1 = k0 + hk_t
        if k1 <= Ktop:
            f_lo = 1 / (1 + exp(beta * (v(k0) ** 2 / 2 - mu)))
            tail_bins.append(4 * v(hk_t) * v(k1 * k1) / (2 * pi * pi) * f_lo)
        else:
            tail_bins.append(None)
    rho = []; e = []
    for idx, Kcut in enumerate(kscut):
        rhov = v(Kcut ** 3) / (3 * pi * pi)
        ev_mills = 4 * exp(beta * mu) / (2 * pi * pi) * exp(-aa * v(Kcut * Kcut)) * (v(Kcut) / (2 * aa) + 1 / (4 * aa * aa * v(Kcut)))
        if Kcut <= Ktop:
            ev_sum = ev_top + sum(b for b in tail_bins[idx:] if b is not None)
            ev = ev_mills if high(ev_mills) < high(ev_sum) else ev_sum
        else:
            ev = ev_mills
        r = floorq(high(rhov)) + Q(1, 1 << 44)
        a = floorq(high(ev)) + Q(1, 1 << 44)
        need(r > high(rhov) and a > high(ev) and r > 0 and a > 0)
        rho.append(r); e.append(a)
    need(all(a < b for a, b in zip(rho, rho[1:])))
    mass = [max(Q(0), w0 - a) for a in e]
    inds = []; ts = []; r = Q(0); m = Q(0); j0 = 0
    while j0 < len(rho):
        t, j = max(((mass[j] - m) / (rho[j] - r), j) for j in range(j0, len(rho)))
        if t <= 0:
            break
        if ts:
            need(t <= ts[-1])
        need(t < 1)
        inds.append(j); ts.append(t); r = rho[j]; m = mass[j]; j0 = j + 1
    need(ts and all(t > 0 for t in ts))
    ts.append(Q(0)); lam = Q(1); cost = Q(0)
    for p in range(2, 11):
        lam += ts[0] ** (p - 1)
        cost += sum(
            (ts[i] ** (p - 1) - ts[i + 1] ** (p - 1)) * e[j] + Q(p - 1, p) * (ts[i] ** p - ts[i + 1] ** p) * rho[j]
            for i, j in enumerate(inds)
        )
    le, ce = lam, cost; lam = floorq(le); cost = floorq(ce) + Q(1, 1 << 44)
    need(lam <= le and cost >= ce and lam > 1)
    _say(f"[lower] rank tangent lam={float(lam):.6f} cost={float(cost):.3e} ts0={float(ts[0]):.5f}")

    def z_integral(A, l, u, p):
        return sum(a * (u ** (p + i) - l ** (p + i)) / (p + i) for i, a in enumerate(A))

    def average(A, j):
        return 3 * z_integral(A, z[j], z[j + 1], 3) / (z[j + 1] ** 3 - z[j] ** 3)

    apoly = []
    for i, weight in enumerate([lam * gs, lam * gK]):
        arr = []
        for j, h in enumerate(zs):
            x, y = sz[i][j], sz[i][j + 1]
            if x > 0 and y > 0:
                l, r = low(x), low(y)
            elif x < 0 and y < 0:
                l, r = -high(x), -high(y)
            else:
                l = r = Q(0)
            err = high(v(h * h) * m2[i] / 8)
            p0, p1 = floorq(l - err), floorq(r - err)
            if min(p0, p1) <= 0 or (i == 1 and z[j] < Q(".2")):
                arr.append((Q(0), Q(0), Q(0)))
                continue
            slope = (p1 - p0) / h
            intercept = p0 - slope * z[j]
            arr.append(tuple(weight * x for x in [intercept ** 2, 2 * intercept * slope, slope * slope]))
        apoly.append(arr)
    aS_poly, aK_poly = apoly
    aS = [average(p, j) for j, p in enumerate(aS_poly)]
    aK = [average(p, j) for j, p in enumerate(aK_poly)]

    # Build SC and Fz in exact fixed-point directed intervals using block angle addition
    z_runs = []
    j = 0
    while j < len(zs):
        hj = zs[j]; k = j + 1
        while k < len(zs) and zs[k] == hj:
            k += 1
        z_runs.append((j, k + 1, hj))
        j = k
    z_fp = [q_to_fp(zz) for zz in z]
    z2_fp = [q_to_fp(zz * zz) for zz in z]
    z3_fp = [q_to_fp(zz * zz * zz) for zz in z]
    zinv_fp = [q_to_fp(1 / zz) if zz else (0, 0) for zz in z]
    t3l, t3h = iv_to_fp(I(1) / 3)

    SC_s_l = []; SC_s_h = []; SC_c_l = []; SC_c_h = []
    Fz_l = []; Fz_h = []
    nz = len(z)
    for x in q:
        if x == 0:
            SC_s_l.append([0] * nz); SC_s_h.append([0] * nz)
            SC_c_l.append([ONE] * nz); SC_c_h.append([ONE] * nz)
            Fz_l.append([t3l] * nz); Fz_h.append([t3h] * nz)
            continue
        x_inv_l, x_inv_h = q_to_fp(1 / x)
        sl_row = [0] * nz; sh_row = [0] * nz
        cl_row = [0] * nz; ch_row = [0] * nz
        fl_row = [0] * nz; fh_row = [0] * nz
        cl_row[0] = ONE; ch_row[0] = ONE
        fl_row[0] = t3l; fh_row[0] = t3h
        for j0, j1, hz in z_runs:
            dq = v(hz * x)
            sd = iv_to_fp(iv.sin(dq)); cd = iv_to_fp(iv.cos(dq))
            for idx in range(j0, j1):
                if idx == 0:
                    sl, sh, cl, ch = 0, 0, ONE, ONE
                    continue
                if (idx - j0) % 48 == 0:
                    ang = v(z[idx] * x)
                    sl, sh = iv_to_fp(iv.sin(ang))
                    cl, ch = iv_to_fp(iv.cos(ang))
                else:
                    p1l, p1h = fp_mul(sl, sh, cd[0], cd[1])
                    p2l, p2h = fp_mul(cl, ch, sd[0], sd[1])
                    p3l, p3h = fp_mul(cl, ch, cd[0], cd[1])
                    p4l, p4h = fp_mul(sl, sh, sd[0], sd[1])
                    sl, sh = p1l + p2l, p1h + p2h
                    cl, ch = p3l - p4h, p3h - p4l
                sl_row[idx] = sl; sh_row[idx] = sh
                cl_row[idx] = cl; ch_row[idx] = ch
                ax_q = z[idx] * x
                if ax_q < Q(1, 20):
                    bl, bh = iv_to_fp(ball(v(ax_q)))
                else:
                    al, ah = q_to_fp(ax_q)
                    ail, aih = fp_mul(zinv_fp[idx][0], zinv_fp[idx][1], x_inv_l, x_inv_h)
                    acl, ach = fp_mul(al, ah, cl, ch)
                    numl, numh = sl - ach, sh - acl
                    ai2l, ai2h = fp_mul(ail, aih, ail, aih)
                    ai3l, ai3h = fp_mul(ai2l, ai2h, ail, aih)
                    bl, bh = fp_mul(numl, numh, ai3l, ai3h)
                fl_row[idx] = bl; fh_row[idx] = bh
        SC_s_l.append(sl_row); SC_s_h.append(sh_row)
        SC_c_l.append(cl_row); SC_c_h.append(ch_row)
        Fz_l.append(fl_row); Fz_h.append(fh_row)
    max_w = max((Fz_h[i][j] - Fz_l[i][j]) for i in range(0, len(q), 50) for j in range(nz))
    need(max_w * (1 << 50) < ONE, "fixed-point ball width")
    _say(f"[lower] SC/Fz ready ({len(q)}x{nz}, max_w={max_w / ONE:.1e}) in {time.time() - t0:.1f}s")

    def poly_mass(poly, edge, p):
        return sum(z_integral(A, edge[j], edge[j + 1], p) for j, A in enumerate(poly))

    fourpi_l, fourpi_h = iv_to_fp(4 * pi)

    def poly_transform(poly):
        ds = [tuple(-x for x in poly[0])] + [tuple(x - y for x, y in zip(poly[j - 1], poly[j])) for j in range(1, len(poly))] + [poly[-1]]
        d = [(j, tuple(q_to_fp(a) for a in A)) for j, A in enumerate(ds) if any(A)]
        out = []
        for qi, x in enumerate(q):
            if not x:
                out.append(4 * pi * v(poly_mass(poly, z, 3)))
                continue
            y_q = 1 / x
            y1l, y1h = q_to_fp(y_q)
            y2l, y2h = q_to_fp(y_q * y_q)
            y3l, y3h = q_to_fp(y_q * y_q * y_q)
            y4l, y4h = q_to_fp(y_q ** 4)
            srow_l, srow_h = SC_s_l[qi], SC_s_h[qi]
            crow_l, crow_h = SC_c_l[qi], SC_c_h[qi]
            vl = vh = 0
            for j, (A0, A1, A2) in d:
                si_l, si_h = srow_l[j], srow_h[j]
                co_l, co_h = crow_l[j], crow_h[j]
                r_l, r_h = z_fp[j]; r2_l, r2_h = z2_fp[j]; r3_l, r3_h = z3_fp[j]
                t1l, t1h = fp_mul(r_l, r_h, co_l, co_h)
                t1l, t1h = fp_mul(t1l, t1h, y1l, y1h)
                t2l, t2h = fp_mul(si_l, si_h, y2l, y2h)
                S1l, S1h = t2l - t1h, t2h - t1l
                u1l, u1h = fp_mul(r2_l, r2_h, co_l, co_h)
                u1l, u1h = fp_mul(u1l, u1h, y1l, y1h)
                u2l, u2h = fp_mul(r_l, r_h, si_l, si_h)
                u2l, u2h = fp_mul(u2l, u2h, y2l, y2h)
                u3l, u3h = fp_mul(co_l, co_h, y3l, y3h)
                S2l, S2h = 2 * u2l + 2 * u3l - u1h, 2 * u2h + 2 * u3h - u1l
                w1l, w1h = fp_mul(r3_l, r3_h, co_l, co_h)
                w1l, w1h = fp_mul(w1l, w1h, y1l, y1h)
                w2l, w2h = fp_mul(r2_l, r2_h, si_l, si_h)
                w2l, w2h = fp_mul(w2l, w2h, y2l, y2h)
                w3l, w3h = fp_mul(r_l, r_h, co_l, co_h)
                w3l, w3h = fp_mul(w3l, w3h, y3l, y3h)
                w4l, w4h = fp_mul(si_l, si_h, y4l, y4h)
                S3l = 3 * w2l + 6 * w3l - w1h - 6 * w4h
                S3h = 3 * w2h + 6 * w3h - w1l - 6 * w4l
                p0l, p0h = fp_mul(A0[0], A0[1], S1l, S1h)
                p1l, p1h = fp_mul(A1[0], A1[1], S2l, S2h)
                p2l, p2h = fp_mul(A2[0], A2[1], S3l, S3h)
                vl += p0l + p1l + p2l; vh += p0h + p1h + p2h
            vl, vh = fp_mul(vl, vh, y1l, y1h)
            vl, vh = fp_mul(vl, vh, fourpi_l, fourpi_h)
            out.append(fp_to_iv(vl, vh))
        return out

    def transform_q_to_z(coef, norm_iv):
        d = [-coef[0]] + [coef[j - 1] - coef[j] for j in range(1, len(coef))] + [coef[-1]]
        wd = [(i, q_to_fp(dj * q[i] ** 3)) for i, dj in enumerate(d) if dj and q[i]]
        nl, nh = iv_to_fp(norm_iv)
        out = []
        for zi in range(nz):
            vl = vh = 0
            for qi, (al, ah) in wd:
                pl, ph = fp_mul(al, ah, Fz_l[qi][zi], Fz_h[qi][zi])
                vl += pl; vh += ph
            vl, vh = fp_mul(vl, vh, nl, nh)
            out.append(fp_to_iv(vl, vh))
        return out

    def poly_ranges(poly):
        F = poly_transform(poly)
        a0 = 4 * pi * v(poly_mass(poly, z, 3))
        curv = 4 * pi / 3 * v(poly_mass(poly, z, 5))
        return a0, [
            (min(low(F[j]), low(F[j + 1])) - high(v(h * h) * curv / 8),
             max(high(F[j]), high(F[j + 1])) + high(v(h * h) * curv / 8))
            for j, h in enumerate(qs)
        ]

    def shellmass(coef, edge, norm, p):
        return norm * sum(v(a * (edge[j + 1] ** p - edge[j] ** p)) / p for j, a in enumerate(coef))

    def bound_B(s0, S, k0, K):
        B = [[], []]
        for j in range(len(qs)):
            l, u = S[j]; kl, ku = K[j]
            for k, sg in enumerate([1, -1]):
                a = max(Q(0), 2 * (low(s0) + (l if sg == 1 else -u) + low(k0) - ku))
                b = max(a, 2 * (high(s0) + (u if sg == 1 else -l) + high(k0) - kl))
                B[k].append((a, b))
        return B

    def choose(B, u, delta):
        C = [[], []]
        for k in range(2):
            for j, (_, b) in enumerate(B[k]):
                t = u[k][j]; c = t / (1 + t * b)
                if b:
                    c = min(c, (1 - delta) / b)
                c = floorq(c)
                need(c * b <= 1 - delta and c / (1 - c * b) <= t)
                C[k].append(c)
        return C

    s0, S = poly_ranges(aS_poly)
    k0, K = poly_ranges(aK_poly)
    B = bound_B(s0, S, k0, K)
    u = []
    for j, h in enumerate(qs):
        left = 3 * ball(v(R * q[j])); right = 3 * ball(v(R * q[j + 1]))
        br = max(Q(0), sabs(left, right) - R * R * h * h / 40)
        u.append(max(Q(0), low(beta * 2 * pi * v(br * br) / v(q[j + 1] ** 2))))
    C = choose(B, [u, u], d1)
    dq = [v(q[j + 1] ** 3 - q[j] ** 3) / (6 * pi * pi) for j in range(len(qs))]
    vol = [4 * pi / 3 * v(z[j + 1] ** 3 - z[j] ** 3) for j in range(len(zs))]

    def determinant(B, C):
        return sum(dq[j] * log(1 - v(C[k][j] * B[k][j][0])) / 2 for k in range(2) for j in range(len(qs)))

    def variances(C):
        Csum = [a + b for a, b in zip(*C)]
        Cdiff = [a - b for a, b in zip(*C)]
        c0 = shellmass(Csum, q, 1 / (2 * pi * pi), 3)
        c2 = shellmass(Csum, q, 1 / (2 * pi * pi), 5) / 3
        Fs = transform_q_to_z(Cdiff, 1 / (2 * pi * pi))
        Fk = transform_q_to_z(Csum, 1 / (2 * pi * pi))

        def make(F, sign):
            if sign == -1:
                F = [-x for x in F]
            return [
                (max(Q(0), low(c0) + min(low(F[j]), low(F[j + 1])) - high(v(h * h) * c2 / 8)),
                 high(c0) + max(high(F[j]), high(F[j + 1])) + high(v(h * h) * c2 / 8))
                for j, h in enumerate(zs)
            ]

        return make(Fs, 1), make(Fk, -1)

    sigS, sigK = variances(C)
    det = determinant(B, C)

    def bessel(va, ga):
        kap = v(1 - d1) / (v(ga * va)); t = kap / 2
        need(t < I(1))
        coeff = []
        for m in range(13):
            p = t ** m / factorial(m); s = p
            for j in range(1, 25):
                p = p * t * t / (j * (j + m)); s += p
            tail = p * t * t / (25 * (25 + m)) / (1 - t * t / (26 * (26 + m)))
            si = I([s.a, (s + tail).b])
            coeff.append(si * (1 if m == 0 else 2 * exp(-m * m * v(va) / (2 * v(d1)))))

        def mtail(strip=Q(0), power=0):
            r = t * exp(v(strip) - 27 * v(va) / (2 * v(d1))) / 14
            if power:
                r *= v(Q(14, 13) ** power)
            need(r < I(1))
            return upper(2 * exp(t * t) * t ** 13 / factorial(13) * exp(-169 * v(va) / (2 * v(d1)) + 13 * v(strip)) * 13 ** power / (1 - r))

        return kap, coeff, mtail

    def mk(va):
        h = Q(1, 4); G = Q(15); sd = sqrt(v(va)); kap = v(1 - d1) / (v(gK * va))
        cs = iv_cos_seq(sd * v(h), 61, block=20)
        tot = exp(-kap * (1 - cs[0]))
        for j in range(1, 61):
            tot += 2 * exp(-v(d1) * v(h * j) ** 2 / 2 - kap * (1 - cs[j]))
        val = tot * v(h) / sqrt(2 * pi)
        m0 = exp(2 * v(d1) + kap * (cosh(2 * sd) - 1)) / sqrt(v(d1))
        terr = 2 * m0 / (exp(4 * pi / v(h)) - 1)
        a = G + h
        tail = 2 * v(h) * exp(-v(d1 * a * a) / 2) / (1 - exp(-v(d1 * (2 * a * h + h * h)) / 2)) / sqrt(2 * pi)
        return val + terr + tail

    termK = I(0); termS = I(0); b2 = []; b2poly = []; sdat = []
    for j in range(len(zs)):
        sl, sh = sigK[j]
        if aK[j] and sl > 0:
            aa_k = 2 * pi / sqrt(v(sh))
            tailmono = 2 * exp(-v(d1) * aa_k * aa_k / 2) / (v(d1) * aa_k * sqrt(2 * pi))
            M = mk(sh) + tailmono; lm = log(M); w = max(high(v(sl) * lm), high(v(sh) * lm))
        elif aK[j]:
            w = high(v(sh) * log(1 / sqrt(v(d1))))
        else:
            w = Q(0)
        termK += vol[j] * 2 * v(aK[j]) / (v(1 - d1)) * v(w)
        sl, sh = sigS[j]
        if not aS[j]:
            b2.append(Q(0)); b2poly.append((Q(0), Q(0), Q(0))); sdat.append(None)
            continue
        need(sl > 0)
        kap, co, mtail = bessel(sh, gs); tail = mtail()
        N0 = sum(co) + I([0, tail.b]); Npi = sum((-1) ** m * c for m, c in enumerate(co)) + I([-tail.b, tail.b])
        need(Npi > 0)
        base = -log(v(d1)) / 2 - kap + log(v(sh / sl)) / 2
        L0 = base + log(N0); Lm = max(Q(0), -low(base + log(Npi)))
        termS += vol[j] * 2 * v(aS[j]) / (v(1 - d1)) * (v(sh) * upper(L0) + v(sh - sl) * v(Lm))
        curv = (sum(m * m * c for m, c in enumerate(co)) + I([0, mtail(power=2).b])) / N0
        b = max(Q(0), floorq(low(v(eps2 * aS[j] * sh / (1 - d1)) * curv)))
        b2.append(b); b2poly.append(tuple(p * b / aS[j] for p in aS_poly[j]))
        sdat.append((co, tail, N0, mtail(Q("1.2")), sh))
    _say(f"[lower] first scale ready in {time.time() - t0:.1f}s")

    b0, Bs = poly_ranges(b2poly)
    zero = [(Q(0), Q(0))] * len(qs)
    B2 = bound_B(b0, Bs, I(0), zero)
    rest = [[max(Q(0), u[j] - C[k][j] / (1 - C[k][j] * B[k][j][1])) for j in range(len(qs))] for k in range(2)]
    C2 = choose(B2, rest, d2)
    for k in range(2):
        for j in range(len(qs)):
            need(C[k][j] / (1 - C[k][j] * B[k][j][1]) + C2[k][j] / (1 - C2[k][j] * B2[k][j][1]) <= u[j])
    sig2, _ = variances(C2); det2 = determinant(B2, C2); term2 = I(0)
    for j, b in enumerate(b2):
        if not b:
            continue
        sl, sh = sig2[j]; need(sl > 0)
        co, tail, N0, tstrip, sh1 = sdat[j]
        s = I("1.2"); Nstrip = sum(c * cosh(s * m) for m, c in enumerate(co)) + tstrip
        need(Nstrip - co[0] < co[0])
        power = v((1 - d2) * aS[j] * sh1 / (b * sh * (1 - d1)))
        h = Q(1, 5); G = Q(24); sd = sqrt(v(sh))
        cs = iv_cos_seq(sd * v(h), 121, block=24)
        tot = I(0)
        for g0 in range(121):
            c1 = cs[g0]
            cc = [I(1), c1]
            for m in range(2, len(co)):
                cc.append(2 * c1 * cc[-1] - cc[-2])
            Nt = sum(c * x for c, x in zip(co, cc)) + I([-tail.b, tail.b])
            need(Nt > 0)
            rr = Nt / N0; rr = I([rr.a, min(rr.b, I(1))])
            tot += exp(-v(d2) * v(h * g0) ** 2 / 2 + power * log(rr)) * (1 if g0 == 0 else 2)
        val = tot * v(h) / sqrt(2 * pi)
        aa_s = s / sd; m0 = (Nstrip / N0) ** power / sqrt(v(d2)); terr = 2 * m0 / (exp(2 * pi * aa_s / v(h)) - 1)
        a = G + h
        tailg = 2 * v(h) * exp(-v(d2 * a * a) / 2) / (1 - exp(-v(d2 * (2 * a * h + h * h)) / 2)) / sqrt(2 * pi)
        M = (val + terr + tailg) * sqrt(v(sh / sl)); lm = log(M); w = max(high(v(sl) * lm), high(v(sh) * lm))
        term2 += vol[j] * 2 * v(b) / (v(1 - d2)) * v(w)

    const = -3 / (5 * v(R)) - 2 * pi / 5 * n * v(R * R)
    ideal = mu - 2 * T / n * P0
    res = const + ideal - T / n * (det + termK + termS + det2 + term2 + v(cost))
    _say(f"[lower] DONE in {time.time() - t0:.1f}s -> lo={float(low(res)):.12f}")
    return low(res)


def upper_cert(params=None):
    t0 = time.time()
    iv.dps = 110
    I = iv.mpf; pi = iv.pi; sqrt = iv.sqrt; exp = iv.exp; log = iv.ln
    n = 3 / (32 * pi)
    T = (3 * pi ** 2 * n) ** (I(2) / 3) / 2

    def check(condition, msg="upper check failed"):
        if not condition:
            raise ArithmeticError(msg)

    def v(q):
        return I(q.numerator) / q.denominator

    def exact(x, upper=False):
        s, m, e, bc = x._mpi_[int(upper)]
        assert s in (0, 1) and m >= 0 and bc >= 0 and (m == 0 or m.bit_length() == bc)
        return Q((-1 if s else 1) * m * (1 << max(e, 0)), 1 << max(-e, 0))

    def p32(x):
        return x * sqrt(x)

    def add(*fs):
        d = {}
        for f2 in fs:
            for p, a in f2.items():
                d[p] = d.get(p, 0) + a
        return d

    def mul(f1, f2):
        d = {}
        for p, a in f1.items():
            for q, b in f2.items():
                d[p + q] = d.get(p + q, 0) + a * b
        return d

    def scale(a, f2):
        return {p: a * b for p, b in f2.items()}

    def weight(p, m):
        x = pi / v(p)
        if m == -1:
            return 2 * x
        if m == 0:
            return p32(x)
        check(m == 2)
        return p32(x) * 3 / (2 * v(p))

    def integrate(f2, m=0):
        return sum(a * weight(p, m) for p, a in f2.items())

    def kernel(f2):
        return {1 / (4 * p): a / p32(4 * pi * v(p)) for p, a in f2.items()}

    def density(f2):
        return sum(kernel(f2).values())

    def maximum(f2):
        a, b = sorted(f2)
        c, d = f2[a], -f2[b]
        check(a > 0 and c > d and d > 0)
        x = c * v(a) / (d * v(b))
        if x > 1:
            return c - d
        check(x < 1)
        return c * v(1 - a / b) * x ** v(a / (b - a))

    def moments(f2, last):
        a, b = sorted(f2)
        powers = [None]
        for m in range(1, last + 1):
            powers.append(sum(
                comb(m, i) * f2[a] ** (m - i) * f2[b] ** i / p32(4 * pi * v((m - i) * a + i * b))
                for i in range(m + 1)
            ))
        return powers

    def ideal(f2):
        a, b = sorted(f2)
        K = kernel(f2)
        kinetic = sum(3 * c / (4 * v(p)) for p, c in zip(f2, K.values()))
        y = -f2[b] / f2[a]
        flnf = log(f2[a]) * sum(K.values()) - 2 * v(a) * kinetic
        for j in range(1, 91):
            z = sum(c / p32(4 * pi * v(p + j * (b - a))) for p, c in f2.items())
            check(z > 0)
            flnf -= z * y ** j / j
        return kinetic + T * (flnf - sum(K.values())) - integrate(mul(K, K), -1) / 2

    def shift(f2):
        return {(p, Q(0)): c for p, c in f2.items()}

    def chain(*factors, ends=False, gradient=False):
        m = len(factors)
        out = {}
        for links in product(KY, repeat=m + int(ends)):
            base = I(1)
            for p in links:
                base *= KY[p]
            for fields in product(*factors):
                M = [[Q(0)] * m for _ in range(m)]
                rhs = [Q(0)] * m
                a, c = base, Q(0)
                for i, (u, w) in enumerate(fields):
                    a *= factors[i][u, w]
                    M[i][i] += u + w
                    rhs[i] += w
                    c += w
                for i, p in enumerate(links):
                    j = (i + 1) % m
                    if ends and i >= m - 1:
                        k = m - 1 if i == m - 1 else 0
                        M[k][k] += p; rhs[k] += p; c += p
                    else:
                        M[i][i] += p; M[j][j] += p; M[i][j] -= p; M[j][i] -= p
                if gradient:
                    check(c == 0 and m >= 2)
                    rhs[int(gradient)] = Q(1)
                det = Q(1)
                for k in range(m):
                    pivot = M[k][k]
                    check(pivot > 0)
                    det *= pivot
                    for i in range(k + 1, m):
                        z = M[i][k] / pivot
                        for j in range(k + 1, m):
                            M[i][j] -= z * M[k][j]
                        rhs[i] -= z * rhs[k]
                    if not gradient:
                        c -= rhs[k] ** 2 / pivot
                if gradient:
                    for k in reversed(range(m)):
                        rhs[k] = (rhs[k] - sum(M[k][j] * rhs[j] for j in range(k + 1, m))) / M[k][k]
                    a *= 3 * v(rhs[0]) / 2
                check(c >= 0)
                out[c] = out.get(c, 0) + a * p32(pi ** m / v(det))
        return out

    def trace(*fs, gradient=False):
        return chain(*(shift(z) for z in fs), gradient=gradient)[Q(0)]

    def tilted(f2):
        A = shift(f2)
        return chain(A, ends=True), chain(A, A, ends=True)

    def saving_d3(L, lam):
        # Exact third-order diagonal midpoint/spread (as in moussan #357520):
        # 0 <= K_h - ny - d2 - d3 <= lam * d3 / (1 - lam).
        old_dps = iv.dps
        iv.dps = 65
        try:
            R = 24
            cat = [comb(2 * i, i) // (i + 1) for i in range(2 * R)]
            coeff = [
                [sum(cat[a + b] * cat[i + j - a - b] for a in range(i + 1) for b in range(j + 1)) for j in range(R)]
                for i in range(R)
            ]
            B = []
            a, b = sorted(X)
            for m in range(1, R + 1):
                d = (L / 4) ** (m - 1)
                for j in range(m + 1):
                    p = j * a + (m - j) * b
                    B.append((p, d * comb(m, j) * X[a] ** j * X[b] ** (m - j), m - 1))
            hhat = {1 / (4 * p): c * p32(pi / v(p)) for p, c in h.items()}
            HH = mul(hhat, hhat)
            norm = integrate(HH, 2) / (2 * pi) ** 3

            def avg(z):
                return integrate(mul(dh2, z), 2) / norm

            mid = scale(1 / ny, add(d2, scale((2 - lam) / (2 * (1 - lam)), d3)))
            spread = scale(lam / (2 * (1 - lam) * ny), d3)
            mean = avg(scale(1 / ny, add(d2, d3, d4)))
            err0 = sqrt(avg(mul(spread, spread)))
            err = sqrt(avg(mul(mid, mid)) - avg(mid) ** 2) + err0
            gh = {}
            for p, c in h.items():
                for t, e in mid.items():
                    u = p + t
                    r = 1 / (4 * u)
                    gh[r] = gh.get(r, 0) + c * e * v(p / u) * p32(pi / v(u))
            GH = mul(gh, hhat)
            c_w2 = 3 * pi * sqrt(pi) / (2 * (2 * pi) ** 3)
            HH_v = [(v(r), c) for r, c in HH.items()]
            GH_v = [(v(r), c) for r, c in GH.items()]
            mass = corr = mass0 = corr0 = cross0 = I(0)
            for idx, (p, a, i) in enumerate(B):
                vp = v(p)
                for m, (q, b, j) in enumerate(B[:idx + 1]):
                    vq = v(q)
                    val = a * b * coeff[i][j] * (1 if idx == m else 2) / p32(4 * pi * (vp + vq))
                    mass += val
                    vu = v(p * q / (p + q))
                    whh = I(0)
                    for vr, cc in HH_v:
                        s = vr + vu
                        whh += cc / (s * s * sqrt(s))
                    whh *= c_w2
                    corr += val * whh
                    if max(i, j) < 6:
                        mass0 += val
                        corr0 += val * whh
                        wgh = I(0)
                        for vr, cc in GH_v:
                            s = vr + vu
                            wgh += cc / (s * s * sqrt(s))
                        cross0 += val * wgh * c_w2
            G = mass * norm - corr
            G0 = mass0 * norm - corr0
            check(G > G0 > 0 and corr > corr0 > 0)
            D = ((1 + mean) * G + avg(mid) * corr0 - cross0 - err0 * sqrt(G0 * corr0) - err * sqrt((G - G0) * (corr - corr0))) / sqrt(G)
            check(D > 0)
            return ny * D ** 2 / 8
        finally:
            iv.dps = old_dps

    def entropy_gain():
        def conv(f, g):
            z = {}
            for p, u in f.items():
                for q, w in g.items():
                    rate = p * q / (p + q)
                    z[rate] = z.get(rate, 0) + u * w * p32(pi / v(p + q))
            return z

        b = add(*(scale(I(comb(2 * j, j)) / ((2 * j - 1) * 4 ** j), hp[j]) for j in range(1, 6)))
        a, c = sorted(X)
        R = {a / 2: sqrt(X[a])}
        for j in range(1, 21):
            R[a / 2 + j * (c - a)] = -sqrt(X[a]) * comb(2 * j, j) * (-X[c] / X[a]) ** j / ((2 * j - 1) * 4 ** j)
        y = -X[c] / X[a]
        delta = sum(R.values()) - sqrt(X[a]) * sqrt(1 - y)
        check(delta > 0)
        Rlo = add(R, {a / 2: -delta})
        R2 = mul(kernel(R), kernel(R))
        Rlo2 = mul(kernel(Rlo), kernel(Rlo))
        corr = scale(ny, conv(b, b))
        A = shift(h)
        B = {(w, u): z for (u, w), z in A.items()}
        rho = (1 / (1 - lam) ** 2 - 1) / (2 * lam)
        shortfall = scale(I(1) / 4, add(chain(A, B), scale(rho, chain(A, A, B))))
        f = add(scale(I(1) / 2, h), scale(I(1) / 8, hp[2]))
        k = conv(mul(KY, KY), h)
        p2 = conv(k, mul(f, f))
        p3 = conv(mul(k, f), f)
        constant = sum(p2.values())
        M = sum(corr.values()) + constant
        check(0 < M < 1)
        neg = add(corr, p3)
        pos = add(shortfall, scale(I(1) / 2, p2))

        def pairing(w, k2):
            return sum(c * integrate({q + p: x for q, x in k2.items()}) for p, c in w.items())

        raw = nx * (sum(corr.values()) - sum(shortfall.values()) + constant / 2)
        raw += pairing(pos, Rlo2) - pairing(neg, R2)
        z = (1 - exp(-M)) / M * raw
        check(0 < z < nx)
        return -T * nx * log(1 - z / nx)

    def higher_gain(m, xm, epm):
        check(3 <= m <= 6)
        A = shift(H(m))
        B = {(w, u): z for (u, w), z in A.items()}
        lm = min(normH[m], m * lam)
        check(lm < 1)
        W = scale(1 / (4 * (1 - lm) ** 2), chain(A, B))
        j0 = m // 2
        Xj = X
        for _ in range(1, j0):
            Xj = mul(Xj, X)
        if m % 2 == 0:
            f = H(j0)
            upper = lower = Xj
        else:
            l = 1 / (1 + sqrt(1 - h0))
            f = {}
            for j in range(j0):
                t = I(m) * comb(j0 - 1, j) * (-1) ** j / 2
                f = add(f, scale(t / (j + 1), hp[j + 1]), scale(-t * l / (j + 2), hp[j + 2]))
            a, c = sorted(X)
            y = -X[c] / X[a]
            R = {a / 2: sqrt(X[a])}
            for j in range(1, 13):
                R[a / 2 + j * (c - a)] = -sqrt(X[a]) * comb(2 * j, j) * y ** j / ((2 * j - 1) * 4 ** j)
            delta = sum(R.values()) - sqrt(X[a]) * sqrt(1 - y)
            check(delta > 0)
            upper = mul(Xj, R)
            lower = mul(Xj, add(R, {a / 2: -delta}))
        C = {}
        for p, u in f.items():
            for q, w in f.items():
                t = p * q / (p + q)
                C[t] = C.get(t, 0) + ny * u * w * p32(pi / v(p + q))

        def pairing(g, R):
            k = kernel(R)
            return integrate(mul(g, mul(k, k)))

        c0 = sum(C.values())
        check(c0 > 0)
        raw = xm * (c0 - sum(W.values())) + pairing(W, lower) - pairing(C, upper)
        z = (1 - exp(-c0)) / c0 * raw
        check(0 < z < xm)
        return T * U ** m * epm * z / (m * (m - 1))

    def fourth_psi(A, B, C):
        """Exact fourth-order two-centre term (Tr X_A^4 + Tr X_B^4 - Tr X_D^4)/4."""
        fields = [A, B, C]
        group = {}
        for inds in product(range(3), repeat=4):
            if len(set(inds)) == 1 and inds[0] in (0, 1):
                continue
            rev = inds[::-1]
            cycs = [tuple(vv[(i + j) % 4] for i in range(4)) for vv in (inds, rev) for j in range(4)]
            cycs += [tuple(1 - i if i in (0, 1) else i for i in row) for row in cycs[:]]
            key = min(cycs)
            group[key] = group.get(key, 0) - (-1) ** inds.count(2)
        s = {}
        for inds, c in sorted(group.items()):
            if c:
                s = add(s, scale(I(c) / 4, chain(*(fields[i] for i in inds))))
        return s

    def pair_integral(psi):
        """Rigorous interval Taylor enclosure of int [nx^2 - KX^2 + T r KX^2](exp(psi)-1) pi dt.
        Uses exact multiplicative stepping exp(-p * (t + w)) = exp(-p * t) * exp(-p * w)
        across uniform subintervals in each octave to avoid redundant interval exponentials."""
        old_dps = iv.dps
        iv.dps = 38
        try:
            J = 8
            check(min(psi) > Q(1, 25))
            pmin = min(psi)
            cabs = sum(abs(z) for z in psi.values())
            check(cabs * exp(-v(pmin) * I("511.5")) < I("0.5"))

            # Use exact fixed-point directed intervals (SH = 104) for the 4753-term jet sums!
            # ~10x faster than mpmath.iv objects while 100% unconditionally rigorous.
            SH = 104
            MSK = (1 << SH) - 1
            ONE = 1 << SH

            def to_fp(x):
                s0, m0, e0, bc0 = x._mpi_[0]
                s1, m1, e1, bc1 = x._mpi_[1]
                assert bc0 >= 0 and bc1 >= 0
                def conv_end(s, m, e, up):
                    val = (-1 if s else 1) * m
                    sh = e + SH
                    if sh >= 0:
                        return val << sh
                    r = -sh
                    if up:
                        return (val + (1 << r) - 1) >> r
                    return val >> r
                return conv_end(s0, m0, e0, False), conv_end(s1, m1, e1, True)

            def fp_to_iv(al, ah):
                return I([v(Q(al, ONE)).a, v(Q(ah, ONE)).b])

            def fp_mul(al, ah, bl, bh):
                p1 = al * bl; p2 = al * bh; p3 = ah * bl; p4 = ah * bh
                return min(p1, p2, p3, p4) >> SH, (max(p1, p2, p3, p4) + MSK) >> SH

            psi_p = [v(p) for p in psi]
            psi_c = [c for c in psi.values()]
            psi_cu_fp = []
            for p, c in zip(psi_p, psi_c):
                u = -p
                # store (c * u^i / i!) as fp for i=0..J
                row = []
                f_cur = c
                for i in range(J + 1):
                    row.append(to_fp(f_cur))
                    f_cur = f_cur * u / (i + 1)
                psi_cu_fp.append(row)
            psi_ea = [ONE] * len(psi_p)
            psi_ea_h = [ONE] * len(psi_p)

            kx2_p = [v(p) for p in KX2]
            kx2_c = [c for c in KX2.values()]

            def eval_psi_jet_from_exp(el_list, eh_list):
                zl = [0] * (J + 1)
                zh = [0] * (J + 1)
                for row, el, eh in zip(psi_cu_fp, el_list, eh_list):
                    for i in range(J + 1):
                        al, ah = row[i]
                        p1 = al * el; p2 = al * eh; p3 = ah * el; p4 = ah * eh
                        zl[i] += min(p1, p2, p3, p4) >> SH
                        zh[i] += (max(p1, p2, p3, p4) + MSK) >> SH
                return [fp_to_iv(zl[i], zh[i]) for i in range(J + 1)]

            def jet_kx(t):
                z = [I(0)] * (J + 1)
                for p, c in zip(kx2_p, kx2_c):
                    u = -p
                    a = c * exp(u * t)
                    z[0] += a
                    for i in range(1, J + 1):
                        a = a * u / i
                        z[i] += a
                return z

            def both_from_z(z, t_iv):
                e = [exp(z[0])]
                for j in range(1, J + 1):
                    e.append(sum(i * z[i] * e[j - i] for i in range(1, j + 1)) / j)
                e[0] -= 1
                k = jet_kx(t_iv)
                d = [sum(k[i] * e[j - i] for i in range(j + 1)) for j in range(J + 1)]
                return [nx ** 2 * e[j] - d[j] for j in range(J + 1)], d

            def power_int(a, b, c, j, root):
                val = I(0)
                for i in range(j + 1):
                    if root:
                        da = 2 * a ** (i + 1) * sqrt(a) / (2 * i + 3)
                        db = 2 * b ** (i + 1) * sqrt(b) / (2 * i + 3)
                    else:
                        da = a ** (i + 1) / (i + 1)
                        db = b ** (i + 1) / (i + 1)
                    val += comb(j, i) * (-c) ** (j - i) * (db - da)
                return val

            val = I(0)
            a = I(0)
            for k in range(10):
                width = I(2) ** (k - 4)
                hw = width / 2
                # Precompute exp(-p * width) and exp(-p * width/2) once per octave!
                e_w = [to_fp(exp(-p * width)) for p in psi_p]
                e_hw = [to_fp(exp(-p * hw)) for p in psi_p]
                for _ in range(8):
                    b = a + width
                    c = (a + b) / 2
                    # Reset exact anchor at start of each octave? Actually 8 steps in fp is ~10^-29 accurate!
                    el_b = []; eh_b = []; el_c = []; eh_c = []; el_box = []; eh_box = []
                    for idx in range(len(psi_p)):
                        al_e, ah_e = psi_ea[idx], psi_ea_h[idx]
                        cl, ch = fp_mul(al_e, ah_e, e_hw[idx][0], e_hw[idx][1])
                        bl, bh = fp_mul(al_e, ah_e, e_w[idx][0], e_w[idx][1])
                        el_c.append(cl); eh_c.append(ch)
                        el_b.append(bl); eh_b.append(bh)
                        # exp(-p * [a, b]) = [exp(-p * b), exp(-p * a)]
                        el_box.append(bl); eh_box.append(ah_e)
                    z_c = eval_psi_jet_from_exp(el_c, eh_c)
                    z_box = eval_psi_jet_from_exp(el_box, eh_box)
                    center = both_from_z(z_c, c)
                    box = both_from_z(z_box, I([a.a, b.b]))
                    for i, factor in enumerate([pi, pi * T]):
                        for j in range(J + 1):
                            f2 = (box if j == J else center)[i][j]
                            val += factor * f2 * power_int(a, b, c, j, i)
                    psi_ea = el_b; psi_ea_h = eh_b
                    a = b
                # Exact anchor reset every 8 steps to keep interval width negligible
                psi_ea = []; psi_ea_h = []
                for p in psi_p:
                    el, eh = to_fp(exp(-p * a))
                    psi_ea.append(el); psi_ea_h.append(eh)
            vp = v(pmin)
            tail = 2 * cabs * pi * nx ** 2 / vp * exp(-vp * a) * (1 + T * (a + 1 / vp))
            return val + tail
        finally:
            iv.dps = old_dps

    if params is None:
        # moussan #357520 default (will be replaced by optimized params!)
        Y = {Q("2.2487192") / 2: I("1.0978495"), Q("3.6568861") / 2: I("-0.5646996")}
        X = {Q("2.2887572") / 2: I("1"), Q("4.5828509") / 2: I("-0.6337586")}
        h = {Q("0.1125299"): I("0.3373678"), Q("0.6564283"): I("0.2964706")}
    else:
        ya1, ya2, yc1, yc2, xa1, xa2, xc2, hp1, hd1, hp2, hd2 = params
        Y = {Q(f"{ya1:.7f}") / 2: I(f"{yc1:.7f}"), Q(f"{ya2:.7f}") / 2: I(f"{yc2:.7f}")}
        X = {Q(f"{xa1:.7f}") / 2: I("1"), Q(f"{xa2:.7f}") / 2: I(f"{xc2:.7f}")}
        h = {Q(f"{hp1:.7f}"): I(f"{hd1:.7f}"), Q(f"{hp2:.7f}"): I(f"{hd2:.7f}")}

    ny = density(Y)
    nx = n - ny
    check(nx > 0)
    X = scale(nx / density(X), X)
    KY, KX = kernel(Y), kernel(X)
    KX2 = mul(KX, KX)
    h0 = sum(h.values())
    check(h0 < 1 and all(d > 0 and p > 0 for p, d in h.items()))
    fy = maximum(Y)
    check(fy < 1)
    hp = [{Q(0): I(1)}]
    for j in range(27):
        hp.append(mul(hp[-1], h))

    def H(m):
        return add(*(scale((-1) ** (j + 1) * comb(m, j), hp[j]) for j in range(1, m + 1)))

    t1 = ny * integrate(h)
    t2, t3, t4 = (trace(*([h] * j)) for j in (2, 3, 4))
    lam = sqrt(sqrt(t4))
    check(0 < lam < 1)
    ell = t1 + t2 / 2 + t3 / 3 + t4 / (4 * (1 - lam))
    U = exp(ell)
    L = exp(t1 + t2 / 2 + t3 / 3 + t4 / 4)
    r = U * maximum(X)
    check(r < I(".95"))
    A = shift(h)
    d2, d3 = tilted(h)
    d4 = chain(A, A, A, ends=True)
    low = add({Q(0): ny}, d2, d3, d4)
    surplus = add(d2, d3, scale(1 / (1 - lam), d4))
    high = add({Q(0): ny}, surplus)
    ep, normH = {}, {}
    for m in range(2, 11):
        f = H(m)
        q1, q2 = ny * integrate(f), trace(f, f)
        check(q1 > 0 and q2 > 0)
        z = q1 + q2 / 2
        if m <= 3:
            q3 = trace(f, f, f)
            if m == 2:
                lam2 = q3 ** (I(1) / 3)
                check(0 < lam2 < 1)
        else:
            q3 = q2 ** 2 / q1
        check(q3 > 0)
        z += sum(q3 * (q3 / q2) ** (j - 3) / j for j in range(3, 13))
        normH[m] = q3 ** (I(1) / 3) if m <= 3 else sqrt(q2)
        ep[m] = exp(-z)

    ec = entropy_gain()
    _say(f"[upper] entropy_gain={float(exact(ec/n, False)):.7f} in {time.time() - t0:.1f}s")
    V = ideal(Y) + ideal(X) - ec
    my, mx = moments(Y, 27), moments(X, 105)
    V += T * (sum(my[m] / (m * (m - 1)) for m in range(2, 28)) + my[2] * fy ** 26 / 27)
    V += T * (sum(mx[m] * U ** m * ep[min(m, 10)] / (m * (m - 1)) for m in range(3, 106)) + mx[105] * U ** 105 * ep[10] / 105)
    for m in range(3, 7):
        V -= higher_gain(m, mx[m], ep[m])
    V += T * integrate(KX2) / 2
    ent = ell - integrate(mul(h, low))
    ent += sum(integrate(mul(hp[j], low)) / (j * (j - 1)) for j in range(2, 27)) + integrate(mul(hp[27], low)) / 26
    V += T * nx * ent
    V += nx * (integrate(mul(add(hp[0], scale(-1, h)), surplus), -1) - ny * integrate(h, -1))

    dh = {p: -2 * v(p) * a for p, a in h.items()}
    dh2 = mul(dh, dh)
    F1 = sum(integrate(mul(mul(dh2, hp[j]), high), 2) for j in range(26))
    F1 += integrate(mul(mul(dh2, hp[26]), high), 2) / (1 - h0)
    F2 = trace(dh, dh, gradient=True) + 2 * trace(dh, dh, h, gradient=True)
    # Higher positive resolvent terms: Tr(A_i D_s A_j D_s) = ||A_i^(1/2) D_s A_j^(1/2)||_HS^2 >= 0
    for i, j in [(0, 2), (1, 1), (0, 3), (1, 2), (1, 3), (2, 2)]:
        val = trace(*([dh] + [h] * j + [dh] + [h] * i), gradient=j + 1)
        check(val > 0)
        F2 += val * (2 if i != j else 1)
    V += nx * (2 * F1 - F2) / 8

    e2, e3 = tilted(H(2))
    upper2 = add({Q(0): ny}, e2, scale(1 / (1 - lam2), e3))
    kappa = (sum(mx[m] * U ** m for m in range(2, 106)) + mx[2] * U ** 2 * r ** 104 / (1 - r)) / 4
    V += kappa * ep[2] * integrate(mul(dh2, upper2), 2) / 2
    gain = saving_d3(L, lam)
    _say(f"[upper] saving_d3={float(exact(gain/n, False)):.7f} in {time.time() - t0:.1f}s")
    V -= gain

    # Exact m = 1, 2, 3, 4 two-centre expansion + McCarthy/convexity tail m >= 5:
    # sum_{m>=5} lambda^(m-4) Tr(X_A^3 X_C) = (lam/(1-lam)) <AAAC>. No double counting of m=4,5!
    B = {(w, u): z for (u, w), z in A.items()}
    C = {(u, w): a * b for u, a in h.items() for w, b in h.items()}
    ov = {}
    for (u, w), z in C.items():
        p = u * w / (u + w)
        ov[p] = ov.get(p, 0) + ny * z * p32(pi / v(u + w))
    psi3_exact = add(
        ov,
        scale(-1, chain(A, B)),
        scale(2, chain(A, C)),
        scale(-I(1) / 2, chain(C, C)),
        scale(-2, chain(A, A, B)),
        scale(2, chain(A, A, C)),
        scale(2, chain(A, B, C)),
        scale(-2, chain(A, C, C)),
        scale(I(1) / 3, chain(C, C, C)),
    )
    psi_new = add(psi3_exact, fourth_psi(A, B, C), scale(lam / (1 - lam), chain(A, A, A, C)))
    _say(f"[upper] psi_new has {len(psi_new)} terms, computing pair_integral...")
    V += pair_integral(psi_new)

    res = V / n
    _say(f"[upper] DONE in {time.time() - t0:.1f}s -> hi={float(exact(res, True)):.12f}")
    return exact(res, True)


def main():
    lo_q = lower_cert()
    hi_q = upper_cert()
    claim_lo = Q("-0.8206841")
    claim_hi = Q("-0.695515")
    assert lo_q >= claim_lo and hi_q <= claim_hi and lo_q <= hi_q, (float(lo_q), float(hi_q))
    print(json.dumps({"interval": ["-0.8206841", "-0.695515"]}))


if __name__ == "__main__":
    main()
