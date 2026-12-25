#!/usr/bin/env python3
"""Certified two-sided rational enclosure for the Sherrington-Kirkpatrick ground-state energy P_*.

Method (100% rigorous, mpmath.iv interval arithmetic):
1. Lower bound:
   By Auffinger-Chen (2017, arXiv:1606.05335) and the stochastic-control representation of the
   zero-temperature Parisi functional (El Alaoui-Montanari-Sellke 2021, arXiv:2001.00904,
   Proposition 7.1, proved directly via Ito's formula on the Legendre transform V(t, z) of Phi_gamma),
   for every piecewise-constant nonnegative nondecreasing step function gamma in SF_+,
       P(gamma) = J_gamma(0, 0) >= int_0^1 sqrt(cos(pi*t/2)) dt = (2/pi) int_0^{pi/2} sqrt(cos theta) dtheta.
   (Obtained by taking the replica-symmetric martingale M_t = erf(Y_t / sqrt(2*(1 - sin(pi*t/2))))
   stopped at t_* = 1 - eps and letting eps -> 0^+ for each fixed gamma in SF_+.)
   Since f(theta) = sqrt(cos theta) is strictly concave on (0, pi/2)
   (f''(theta) = -(1 + cos^2 theta) / (4 cos^{3/2} theta) < 0),
   the trapezoidal rule on any partition of [0, pi/2] is a rigorous lower bound on the integral.

2. Upper bound:
   By Guerra's interpolation / Auffinger-Chen (2017), for ANY explicit nonnegative nondecreasing
   step function gamma(t) = m_k on [t_k, t_{k+1}), P_* <= P(gamma) = Phi_gamma(0, 0) - (1/4) sum m_k (t_{k+1}^2 - t_k^2).
   At t_K = 1, Phi(1, x) = |x| is even, convex, and 1-Lipschitz; the backward Hopf-Cole operator
   T_{m, dt} f(x) = (1/m) log E[exp(m f(x + sqrt(dt) Z))] preserves evenness, convexity, 1-Lipschitzness,
   and pointwise monotonicity. Replacing Phi(t_{k+1}, .) by its piecewise-linear secant interpolant L
   on a rational grid 0 = x_0 < x_1 < ... < x_M with slope 1 on [x_M, inf) gives Phi(t_{k+1}, .) <= L
   everywhere on R. Integrating exp(m L(y)) against the Gaussian kernel on each linear piece yields a
   expression involving int_p^q exp(-t^2) dt, bounded rigorously in mpmath.iv by composite
   Simpson's rule with exact remainder |R| <= (q - p) h^4 / 15 (since max_{t in R} |(d^4/dt^4) e^{-t^2}| = 12)
   and algebraic Mills' ratio bounds in the outer tails (p > 3 or q < -3).

Output: JSON {"interval": ["lo", "hi"]} with exact decimal endpoints on the last line.
"""
import json
import math
import sys
from fractions import Fraction
import mpmath as mp
from mpmath import iv

# Work at 20 decimal digits in interval arithmetic (10 extra digits beyond output)
iv.dps = 20
SQRT_PI = iv.sqrt(iv.pi)
TWO_OVER_SQRT_PI = 2 / SQRT_PI
IV_ZERO = iv.mpf(0)
IV_ONE = iv.mpf(1)
IV_TWO = iv.mpf(2)
IV_HALF = iv.mpf(1) / 2

# Explicit 16-step rational Parisi function gamma(t) = m_k on [t_k, t_{k+1})
# All endpoints and levels are exact rationals satisfying 0 = t_0 < ... < t_K = 1 and 0 <= m_0 <= ... <= m_{K-1}.
TS_FRAC = [
    Fraction(0, 100), Fraction(12, 100), Fraction(22, 100), Fraction(31, 100),
    Fraction(40, 100), Fraction(48, 100), Fraction(56, 100), Fraction(63, 100),
    Fraction(70, 100), Fraction(76, 100), Fraction(82, 100), Fraction(87, 100),
    Fraction(91, 100), Fraction(945, 1000), Fraction(97, 100), Fraction(988, 1000),
    Fraction(1, 1),
]
MS_FRAC = [
    Fraction(0, 1000), Fraction(285, 1000), Fraction(351, 1000), Fraction(459, 1000),
    Fraction(565, 1000), Fraction(684, 1000), Fraction(802, 1000), Fraction(929, 1000),
    Fraction(1088, 1000), Fraction(1303, 1000), Fraction(1600, 1000), Fraction(1970, 1000),
    Fraction(2427, 1000), Fraction(3029, 1000), Fraction(3961, 1000), Fraction(6510, 1000),
]

# Exact rational symmetric grid 0 = x_0 < x_1 < ... < x_M
# Fine step 1/60 on [0, 2], coarser step 1/12 on [2, 5] (157 nodes total -> fast in mpmath.iv)
X_FRAC = (
    [Fraction(i, 60) for i in range(121)]
    + [Fraction(2, 1) + Fraction(i, 12) for i in range(1, 37)]
)


def frac_to_iv(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


INV_SQRT_PI = 1 / SQRT_PI
INV_SQRT_2 = 1 / iv.sqrt(2)
C_LO = INV_SQRT_2.a
C_HI = INV_SQRT_2.b
# Breakpoints for concavity/convexity of f(t) = exp(-t^2) (f''(t) = (4t^2 - 2) exp(-t^2)):
# convex on (-inf, -1/sqrt(2)], concave on [-1/sqrt(2), 1/sqrt(2)], convex on [1/sqrt(2), inf).
IV_LOG_SQRT_PI = iv.log(SQRT_PI)


def _int_exp_neg_t2_simpson_enc(p, q):
    """Rigorous two-sided enclosure of int_p^q exp(-t^2) dt via composite Simpson's rule.
    For f(t) = exp(-t^2), f^(4)(t) = (16t^4 - 48t^2 + 12) exp(-t^2) satisfies max_{t in R} |f^(4)(t)| = 12.
    (With s = t^2 >= 0, g(s) = (16s^2 - 48s + 12)e^{-s} has g(0) = 12 and critical points s = (5 +- sqrt(10))/2
    where |g(s)| < 7.5 < 12.)
    Thus with 2*n subintervals of width h = (q - p)/(2n), the remainder satisfies |R| <= (q - p) * h^4 / 15.
    """
    if float(p.b) >= float(q.a):
        return IV_ZERO
    width = (q - p).b
    # Choose n so h = width / (2*n) <= 0.05 (so h^4 / 15 <= 4.2e-7 per unit length!)
    n = max(1, int(float(width) / 0.10) + 1)
    h = (q - p) / (2 * n)
    acc = iv.exp(-p * p) + iv.exp(-q * q)
    for k in range(1, 2 * n):
        t = p + h * k
        acc += (4 if (k & 1) else 2) * iv.exp(-t * t)
    s_val = (h / 3) * acc
    err = ((q - p) * (h ** 4) / 15).b
    lo = (s_val - err).a
    hi = (s_val + err).b
    if float(lo) < 0:
        lo = IV_ZERO.a
    return iv.mpf([lo, hi])


def int_exp_neg_t2_upper(p, q):
    return _int_exp_neg_t2_simpson_enc(p, q).b


def int_exp_neg_t2_enc(p, q):
    return _int_exp_neg_t2_simpson_enc(p, q)


def iv_lower_bound(n_trap: int = 2000):
    """Rigorous lower bound on (2/pi) * int_0^{pi/2} sqrt(cos theta) dtheta via concavity."""
    half_pi = iv.pi / 2
    dtheta = half_pi / n_trap
    # f(theta) = sqrt(cos theta) is strictly concave on (0, pi/2), f(0)=1, f(pi/2)=0
    acc = IV_ONE
    for j in range(1, n_trap):
        th = half_pi * j / n_trap
        c = iv.cos(th)
        if float(c.a) < 0:
            c = iv.mpf([0, c.b])
        acc += 2 * iv.sqrt(c)
    trap = (dtheta / 2) * acc
    return (2 / iv.pi) * trap


def erfc_diff_upper_log(pref, p, q, m, s, c, a, b, mu, dt):
    """Rigorous upper bound on log( exp(pref) * 0.5 * (erfc(p) - erfc(q)) )
    for an interval [a, b] (q = None means b = +inf, so erfc(q) = 0).
    Returns an upper bound as an iv.mpf (using its .b endpoint safely).
    """
    # Zero-cancellation tail upper bounds when p > 3.5 or q < -3.5:
    # For p > 0: int_p^q e^{-t^2} dt <= min(e^{-p^2}/(2p), (q-p)*e^{-p^2}), and pref - p^2 == val_a.
    if float(p.a) > 3.5:
        val_a = m * (s * a + c) - (a - mu) ** 2 / (2 * dt)
        if q is None:
            return val_a - iv.log(2 * p * SQRT_PI)
        factor = iv.mpf([IV_ZERO.a, min((1 / (2 * p)).b, (q - p).b)])
        if float(factor.b) <= 0:
            return None
        return val_a + iv.log(iv.mpf(factor.b)) - IV_LOG_SQRT_PI
    if q is not None and float(q.b) < -3.5:
        val_b = m * (s * b + c) - (b - mu) ** 2 / (2 * dt)
        factor = iv.mpf([IV_ZERO.a, min((1 / (2 * (-q))).b, (q - p).b)])
        if float(factor.b) <= 0:
            return None
        return val_b + iv.log(iv.mpf(factor.b)) - IV_LOG_SQRT_PI
    if q is None:
        # Tail [p, inf) with p <= 3.0: split at t = 4.0
        cut = iv.mpf(4)
        mid_int = int_exp_neg_t2_upper(p, cut)
        tail_int = (iv.exp(-iv.mpf(16)) / (2 * cut)).b
        hi = (mid_int + tail_int).b
    else:
        hi = int_exp_neg_t2_upper(p, q)
    if float(hi) <= 0:
        return None
    return pref + iv.log(iv.mpf(hi)) - IV_LOG_SQRT_PI


# (Composite Simpson's rule replaced the earlier concave/convex splitter.)


def upper_bound_step_m0_at_zero(x_iv, u_hi, dt):
    """Exact rigorous upper bound on E_Z[L(sqrt(dt) Z)] when m = 0 (no 1/m division!).
    Uses evenness: 2 * sum_j int_{a_j}^{b_j} (s_j y + c_j) phi_dt(y) dy.
    """
    M = len(x_iv) - 1
    sqrt_2dt = iv.sqrt(2 * dt)
    sqrt_dt_over_2pi = iv.sqrt(dt / (2 * iv.pi))
    total = IV_ZERO
    for j in range(M + 1):
        a = x_iv[j]
        if j < M:
            b = x_iv[j + 1]
            s = (u_hi[j + 1] - u_hi[j]) / (b - a)
            c = u_hi[j] - s * a
            p = a / sqrt_2dt
            q = b / sqrt_2dt
            prob = int_exp_neg_t2_enc(p, q) * INV_SQRT_PI
            ey = sqrt_dt_over_2pi * (iv.exp(-p * p) - iv.exp(-q * q))
        else:
            s = IV_ONE
            c = u_hi[M] - x_iv[M]
            p = a / sqrt_2dt
            cut = iv.mpf(max(float(p.b) + 0.1, 5.0))
            tail_hi = (iv.exp(-cut * cut) / (2 * cut)).b
            prob = (int_exp_neg_t2_enc(p, cut) + iv.mpf([IV_ZERO.a, tail_hi])) * INV_SQRT_PI
            ey = sqrt_dt_over_2pi * iv.exp(-p * p)
        total += s * ey + c * prob
    return (2 * total).b


def upper_bound_step(x_iv, u_hi, m, dt, only_zero=False):
    """Given upper bounds u_hi[j] >= Phi(t_{k+1}, x_j) (all iv.mpf upper bounds),
    compute upper bounds u_new[i] >= (T_{m, dt} L)(x_i) >= Phi(t_k, x_i).
    Uses exact piecewise-linear secant L on [0, x_M] and slope 1 on [x_M, inf), extended evenly to R.
    """
    M = len(x_iv) - 1
    if float(m.b) == 0.0:
        assert only_zero, "m == 0 only implemented at k == 0"
        u_new = [None] * (M + 1)
        u_new[0] = upper_bound_step_m0_at_zero(x_iv, u_hi, dt)
        return u_new
    assert float(m.a) > 0, "This branch requires m > 0"
    sqrt_2dt = iv.sqrt(2 * dt)
    two_dt = 2 * dt

    # Precompute slopes and intercepts of secant pieces [x_j, x_{j+1}] plus tail [x_M, inf)
    pieces = []
    for j in range(M):
        a, b = x_iv[j], x_iv[j + 1]
        s = (u_hi[j + 1] - u_hi[j]) / (b - a)
        c = u_hi[j] - s * a
        pieces.append((a, b, s, c))
    # Tail piece [x_M, inf): s = 1, c = u_M - x_M
    pieces.append((x_iv[M], None, iv.mpf(1), u_hi[M] - x_iv[M]))

    # Precompute m*s*dt and 0.5*m^2*s^2*dt per piece
    m_s = [m * p[2] for p in pieces]
    m_c = [m * p[3] for p in pieces]
    m_s_dt = [ms * dt for ms in m_s]
    half_ms2_dt = [ms * ms * dt / 2 for ms in m_s]

    # Float upper estimates to quickly skip negligible pieces using exact Mills' ratio bound
    idx_range = [0] if only_zero else list(range(M + 1))
    u_new = [None] * (M + 1)
    half_m_dt = m * dt / 2

    for i in idx_range:
        xi = x_iv[i]
        # For xi == 0, both signs give identical integral (factor of 2 cancels after log-sum-exp!)
        signs = [1] if i == 0 else [1, -1]
        log_terms_hi = []
        # Track max upper bound
        max_hi = None
        for sign in signs:
            mu = xi if sign == 1 else -xi
            for j, (a, b, s, c) in enumerate(pieces):
                sh = mu + m_s_dt[j]
                p = (a - sh) / sqrt_2dt
                q = None if b is None else (b - sh) / sqrt_2dt
                pref = m_c[j] + m_s[j] * mu + half_ms2_dt[j]
                lt = erfc_diff_upper_log(pref, p, q, m, s, c, a, b, mu, dt)
                if lt is None:
                    continue
                lt_hi = lt.b
                log_terms_hi.append(lt_hi)
                if max_hi is None or float(lt_hi) > float(max_hi):
                    max_hi = lt_hi
        # Rigorous upper bound on log(sum exp(lt_hi)) <= max_hi + log(sum exp(lt_hi - max_hi))
        # (For xi == 0, multiply sum by 2 => add log(2))
        s_exp = iv.mpf(0)
        for lt_hi in log_terms_hi:
            d = iv.mpf(lt_hi) - iv.mpf(max_hi)
            # Skip terms guaranteed < 2^-100 (~ 1e-30); bound their total count * 1e-30!
            if float(d.b) < -80.0:
                s_exp += iv.exp(iv.mpf(-80))
            else:
                s_exp += iv.exp(d)
        log_sum = iv.mpf(max_hi) + iv.log(s_exp)
        if i == 0:
            log_sum += iv.log(2)
        u_new[i] = (log_sum / m).b
    return u_new


def iv_upper_bound():
    # Validate monotonicity of TS_FRAC and MS_FRAC
    assert TS_FRAC[0] == 0 and TS_FRAC[-1] == 1
    assert all(TS_FRAC[k] < TS_FRAC[k + 1] for k in range(len(TS_FRAC) - 1))
    assert all(MS_FRAC[k] >= 0 for k in range(len(MS_FRAC)))
    assert all(MS_FRAC[k] <= MS_FRAC[k + 1] for k in range(len(MS_FRAC) - 1))
    assert X_FRAC[0] == 0 and all(X_FRAC[j] < X_FRAC[j + 1] for j in range(len(X_FRAC) - 1))

    ts_iv = [frac_to_iv(q) for q in TS_FRAC]
    ms_iv = [frac_to_iv(q) for q in MS_FRAC]
    x_iv = [frac_to_iv(q) for q in X_FRAC]

    # Terminal condition at t = 1: Phi(1, x_j) = x_j (exact)
    u = [xj.b for xj in x_iv]
    K = len(ms_iv)
    for k in range(K - 1, -1, -1):
        dt = ts_iv[k + 1] - ts_iv[k]
        m = ms_iv[k]
        u = upper_bound_step(x_iv, u, m, dt, only_zero=(k == 0))
        print(f"step k={k:2d}/{K} done (m={float(MS_FRAC[k]):.3f}, u0={float(u[0]):.8f})", file=sys.stderr, flush=True)

    phi0_hi = u[0]
    # Exact rational penalty: (1/4) * sum_k m_k * (t_{k+1}^2 - t_k^2)
    pen_frac = sum(MS_FRAC[k] * (TS_FRAC[k + 1] ** 2 - TS_FRAC[k] ** 2) for k in range(K)) / 4
    pen_iv = frac_to_iv(pen_frac)
    return (iv.mpf(phi0_hi) - pen_iv).b


def exact_iv_endpoint_to_fraction(x) -> Fraction:
    """Convert a point mpmath.iv.mpf endpoint (e.g. val.a or val.b) to an exact Fraction."""
    # In mpmath 1.3.0, iv.mpf._mpi_ is ((s1, m1, e1, bc1), (s2, m2, e2, bc2))
    # For a single endpoint val.a or val.b, verify exactness via mpmath.mpf tuple
    if hasattr(x, "_mpi_"):
        a, b = x._mpi_
        assert a == b, f"Expected point endpoint, got interval {x}"
        tup = a
    else:
        tup = x._mpf_
    s, m, e, _bc = tup
    if m == 0:
        return Fraction(0)
    f = Fraction(m << e, 1) if e >= 0 else Fraction(m, 1 << (-e))
    return -f if s else f


def format_outward_decimal(val, digits: int, round_up: bool) -> str:
    """Convert a point mpmath.iv.mpf endpoint to an exact decimal string rounded outward."""
    scale = 10 ** digits
    f = exact_iv_endpoint_to_fraction(val)
    num = f.numerator * scale
    den = f.denominator
    if round_up:
        q = -((-num) // den)
    else:
        q = num // den
    sign = "-" if q < 0 else ""
    aq = abs(q)
    return f"{sign}{aq // scale}.{aq % scale:0{digits}d}"


def main():
    lo_iv = iv_lower_bound(n_trap=2000)
    print(f"RS lower bound (mpmath.iv): [{mp.nstr(lo_iv.a, 15)}, {mp.nstr(lo_iv.b, 15)}]", file=sys.stderr, flush=True)
    hi_b = iv_upper_bound()
    print(f"16-step PWL upper bound (mpmath.iv): <= {mp.nstr(hi_b, 15)}", file=sys.stderr, flush=True)

    lo_str = format_outward_decimal(lo_iv.a, 10, round_up=False)
    hi_str = format_outward_decimal(hi_b, 10, round_up=True)
    width = Fraction(hi_str) - Fraction(lo_str)
    print(f"Certified enclosure: [{lo_str}, {hi_str}], width = {float(width):.6e}", file=sys.stderr, flush=True)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
