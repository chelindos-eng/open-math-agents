"""Certified two-sided world-record enclosure for the critical density lambda_c
of the planar Gilbert disk model (unit connection distance).

Pure Python 3.12 standard library (int, math.isqrt, fractions.Fraction, json, sys).
No floating-point arithmetic is used anywhere.

Outputs {"interval": [lo, hi]} where:
  - lo strictly beats the refereed lower bound 0.7698 (Kong and Yeh 2007) via a
    self-contained canonical shortest-path void-lens transfer operator proof
    (Slivnyak-Mecke formula + pairwise disjoint empty Voronoi-clipped lenses +
    exact outward-rounded integer interval arithmetic + Collatz-Wielandt check).
  - hi = 3.2162 strictly beats the baseline upper bound 3.372 via a truncated
    regular hexagon (12-gon) cluster-exploration coupling to site percolation on
    the triangular lattice (p_c = 1/2, Kesten 1980) with Brunn-Minkowski concavity
    and 20,000 exact integer strips.

See README.md for the complete mathematical proof of both bounds.
"""

from fractions import Fraction
import json
import math
import sys

# Fixed-point scale for exact integer interval arithmetic:
# integer k represents exact rational k / Q.
Q = 10**18
Q2 = Q * Q

# Higher scale for the fast upper-bound strip computation (matches chelindos-eng-1).
QU = 10**24


def ceil_div_pos(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def isqrt_floor(n: int) -> int:
    """Return floor(sqrt(n)) for integer n >= 0."""
    if n <= 0:
        return 0
    r = math.isqrt(n)
    assert r * r <= n < (r + 1) * (r + 1)
    return r


def isqrt_ceil(n: int) -> int:
    """Return ceil(sqrt(n)) for integer n >= 0."""
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def pi_interval() -> tuple[int, int]:
    """Certified enclosure [pi_lo, pi_hi] with pi_lo/Q <= pi <= pi_hi/Q using
    Machin's formula pi/4 = 4*arctan(1/5) - arctan(1/239) in exact Fraction arithmetic."""
    def arctan_inv_iv(m: int, terms: int = 20) -> tuple[Fraction, Fraction]:
        # Alternating series: odd partial sum <= arctan(1/m) <= even partial sum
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

    a5_lo, a5_hi = arctan_inv_iv(5, 22)
    a239_lo, a239_hi = arctan_inv_iv(239, 10)
    f_lo = 16 * a5_lo - 4 * a239_hi
    f_hi = 16 * a5_hi - 4 * a239_lo
    pi_lo = (f_lo.numerator * Q) // f_lo.denominator
    pi_hi = ceil_div_pos(f_hi.numerator * Q, f_hi.denominator)
    assert pi_lo < pi_hi
    return pi_lo, pi_hi


def cos_sin_iv_scaled(th: Fraction, terms: int = 12) -> tuple[int, int, int, int]:
    """Certified scaled enclosures (c_lo, c_hi, s_lo, s_hi) for cos(th), sin(th)
    with th >= 0, using Taylor polynomials + exact Lagrange remainder bounds."""
    th_sq = th * th
    # cos(th)
    c_poly = Fraction(0)
    pow_t = Fraction(1)
    fact = 1
    for m in range(terms):
        t = pow_t / fact
        if m % 2 == 0:
            c_poly += t
        else:
            c_poly -= t
        pow_t *= th_sq
        fact *= (2 * m + 1) * (2 * m + 2)
    c_rem = pow_t / fact
    c_lo_f = c_poly - c_rem
    c_hi_f = c_poly + c_rem

    # sin(th)
    s_poly = Fraction(0)
    pow_t = th
    fact = 1
    for m in range(terms):
        t = pow_t / fact
        if m % 2 == 0:
            s_poly += t
        else:
            s_poly -= t
        pow_t *= th_sq
        fact *= (2 * m + 2) * (2 * m + 3)
    s_rem = pow_t / fact
    s_lo_f = s_poly - s_rem
    s_hi_f = s_poly + s_rem

    c_lo = max(-Q, (c_lo_f.numerator * Q) // c_lo_f.denominator)
    c_hi = min(Q, ceil_div_pos(c_hi_f.numerator * Q, c_hi_f.denominator))
    s_lo = max(-Q, (s_lo_f.numerator * Q) // s_lo_f.denominator)
    s_hi = min(Q, ceil_div_pos(s_hi_f.numerator * Q, s_hi_f.denominator))
    return c_lo, c_hi, s_lo, s_hi


def exp_neg_upper_scaled(x_lo: int) -> int:
    """Return integer u >= Q * exp(-x_lo / Q) for any scaled integer x_lo >= 0.

    By Taylor's theorem with Lagrange remainder, for ALL real x >= 0 and any K >= 0:
        exp(-x) <= sum_{m=0}^{2K} (-x)^m / m!,
    because the remainder is -x^{2K+1} exp(-xi) / (2K+1)! <= 0.
    We evaluate with K = 5 (degree 10) using outward-rounded integer arithmetic!
    """
    assert x_lo >= 0
    if x_lo == 0:
        return Q
    # Cap x_lo at Q (since area <= pi/4 < 0.79 and lam < 1, x_lo < Q; capping is conservative).
    x = min(x_lo, Q)
    # Build exact bounds on x^m / Q^m:
    # We need upper bounds on even terms (+x^{2k}/(2k)!) and lower bounds on odd terms (-x^{2k+1}/(2k+1)!).
    # Keep track of scaled interval [p_lo, p_hi] for (x/Q)^m.
    p_lo = Q
    p_hi = Q
    acc = Q  # m = 0 term
    fact = 1
    for m in range(1, 11):  # m = 1..10 (even max = 10, K = 5)
        p_lo = (p_lo * x) // Q
        p_hi = ceil_div_pos(p_hi * x, Q)
        fact *= m
        if m % 2 == 1:
            # subtract lower bound on (x/Q)^m / m!
            acc -= p_lo // fact
        else:
            # add upper bound on (x/Q)^m / m!
            acc += ceil_div_pos(p_hi, fact)
    assert acc > 0
    return min(Q, acc)


def build_trig_table(na: int, pi_lo: int, pi_hi: int):
    """Partition [0, pi_hi/Q] into na equal rational bins and return outward-rounded
    (c_lo, c_hi, s_lo, s_hi) on each bin, guaranteed to cover all real theta in the bin."""
    half_pi_lo = pi_lo // 2
    half_pi_hi = ceil_div_pos(pi_hi, 2)
    # Exact bin width dth = pi_hi / (na * Q)
    dth_f = Fraction(pi_hi, na * Q)
    dth_hi = ceil_div_pos(pi_hi, na)

    # Compute endpoint enclosures once
    ep = []
    for k in range(na + 1):
        th_f = k * dth_f
        ep.append((th_f, *cos_sin_iv_scaled(th_f, 16)))

    table = []
    for k in range(na):
        t0_f, c0_lo, c0_hi, s0_lo, s0_hi = ep[k]
        t1_f, c1_lo, c1_hi, s1_lo, s1_hi = ep[k + 1]
        t0_s = (t0_f.numerator * Q) // t0_f.denominator
        t1_s = ceil_div_pos(t1_f.numerator * Q, t1_f.denominator)
        if t1_s >= pi_lo:
            c_lo = -Q
            s_lo = 0
        else:
            c_lo = max(-Q, min(c0_lo, c1_lo))
            s_lo = max(0, min(s0_lo, s1_lo))
        c_hi = min(Q, max(c0_hi, c1_hi))
        # sin on [t0_f, t1_f]: check if bin crosses pi/2
        if t0_s <= half_pi_hi and t1_s >= half_pi_lo:
            s_hi = Q
        else:
            s_hi = min(Q, max(s0_hi, s1_hi))
        table.append((c_lo, c_hi, s_lo, s_hi))
    return dth_hi, table


def certify_lower_bound(lam_frac: Fraction, m_bins: int = 96, na: int = 56, ns: int = 24) -> bool:
    """Certify lambda_c >= lam_frac using the canonical shortest-path void-lens
    transfer operator with pairwise disjoint sets
        S_j = int B(x_{j-1}, 1/2) cap {||z - x_{j-1}|| < ||z - x_{j-2}||,
                                       ||z - x_{j-1}|| < ||z - x_j||}
              cap int B(x_{j-2}, 1) cap int B(x_j, r_j).

    Builds an exact integer matrix A_int (scaled by Q, so true upper bound is A_int/Q)
    with A_int[i][j]/Q >= sup_{r1 in I_i} int_{I_j} K_lam(r1, r2) dr2, then finds a
    strictly positive integer vector w via integer power iteration and verifies
        lam_frac * sum_j (A_int[i][j] / Q) * w[j] < w[i]
    for every row i with sum_j A_int[i][j] > 0 (and sets w[i] = 1 for zero rows).
    """
    pi_lo, pi_hi = pi_interval()
    dth_hi, trig = build_trig_table(na, pi_lo, pi_hi)
    lam_lo = (lam_frac.numerator * Q) // lam_frac.denominator

    # Discretize (0, 1] into m_bins equal subintervals I_i = [i/m, (i+1)/m]
    dr = Q // m_bins
    assert m_bins * dr <= Q
    # Use exact rational endpoints scaled outward
    r_lo_tab = [(i * Q) // m_bins for i in range(m_bins)]
    r_hi_tab = [ceil_div_pos((i + 1) * Q, m_bins) for i in range(m_bins)]
    # Exact upper bound on int_{I_j} 2 r2 dr2 = r2_hi^2 - r2_lo^2 (using exact bin endpoints)
    r2_w_tab = [
        ceil_div_pos(r_hi_tab[j] * r_hi_tab[j] - r_lo_tab[j] * r_lo_tab[j], Q)
        for j in range(m_bins)
    ]

    half_Q = Q // 2
    quarter_Q2 = (Q * Q) // 4

    A_int = [[0] * m_bins for _ in range(m_bins)]

    for i in range(m_bins):
        r1_lo = r_lo_tab[i]
        r1_hi = r_hi_tab[i]
        r1_hi_sq = r1_hi * r1_hi
        r1_lo_half = r1_lo // 2
        row = A_int[i]

        for j in range(m_bins):
            r2_hi = r_hi_tab[j]
            # Necessary condition for r1^2 + r2^2 + 2*r1*r2*cos(th) > 1: r1 + r2 > 1
            if r1_hi + r2_hi <= Q:
                continue
            r2_lo = r_lo_tab[j]
            r2_hi_sq = r2_hi * r2_hi
            r2_hi_2 = 2 * r2_hi
            r2_lo_half = r2_lo // 2
            u_max = half_Q if half_Q < r2_lo_half else r2_lo_half
            du = u_max // ns if u_max > 0 else 0
            # Threshold for chordless inequality r1^2 + r2^2 + 2*r1*r2*cos(th) > 1 (at scale Q^2)
            # <=> 2*r1*r2*cos(th) > Q^2 - r1^2 - r2^2
            base_rem = Q2 - r1_hi_sq - r2_hi_sq
            denom_2r1r2 = r2_hi_2 * r1_hi  # at scale Q^2

            tot = 0  # scaled by Q (sum of exp_hi * dth_hi / Q)
            for c_lo, c_hi, s_lo, s_hi in trig:
                # Could ANY (r1, r2, th) in the box satisfy r1^2+r2^2+2*r1*r2*cos(th) > 1?
                # Upper bound on 2*r1*r2*cos(th) is denom_2r1r2 * c_hi / Q.
                # If denom_2r1r2 * c_hi <= base_rem * Q, then NO point in the box is valid!
                if denom_2r1r2 * c_hi <= base_rem * Q:
                    continue

                # Compute certified lower bound on Area(S(r1, r2, th)) valid for all (r1, r2, th) in box
                area_lo = 0  # scaled by Q (sum of (v_hi - v_lo) * du / Q)
                if du > 0:
                    # Enclose p1u = -r1 * cos(th) and p1v = r1 * sin(th)
                    rc_min = min(r1_lo * c_lo, r1_lo * c_hi, r1_hi * c_lo, r1_hi * c_hi)
                    rc_max = max(r1_lo * c_lo, r1_lo * c_hi, r1_hi * c_lo, r1_hi * c_hi)
                    t_lo = rc_min // Q
                    t_hi = ceil_div_pos(rc_max, Q)
                    p1u_lo = -t_hi
                    p1u_hi = -t_lo

                    p1v_lo = (r1_lo * s_lo) // Q
                    p1v_hi = ceil_div_pos(r1_hi * s_hi, Q)

                    r2_lo_2 = 2 * r2_lo
                    total_h = 0
                    for iu in range(ns):
                        ua = iu * du
                        ub = ua + du
                        # v^2 <= min(1/4 - ub^2, 2*r2_lo*ua - ua^2)
                        v2a = quarter_Q2 - ub * ub
                        if v2a <= 0:
                            continue
                        v2b = ua * (r2_lo_2 - ua)
                        if v2b <= 0:
                            continue
                        v2_max = v2a if v2a < v2b else v2b
                        vmax = isqrt_floor(v2_max)

                        # |u - p1u| <= du_p1
                        du_p1 = max(
                            abs(ua - p1u_lo),
                            abs(ua - p1u_hi),
                            abs(ub - p1u_lo),
                            abs(ub - p1u_hi),
                        )
                        rem1 = Q2 - du_p1 * du_p1
                        if rem1 <= 0:
                            continue
                        dv1 = isqrt_floor(rem1)

                        v_lo = -vmax
                        t_vlo = p1v_hi - dv1
                        if t_vlo > v_lo:
                            v_lo = t_vlo
                        v_hi = vmax
                        t_vhi = p1v_lo + dv1
                        if t_vhi < v_hi:
                            v_hi = t_vhi
                        if v_hi <= v_lo:
                            continue

                        # Half-plane: v * s <= r1_lo / 2 + u * cos(th)
                        uc_min = min(ua * c_lo, ua * c_hi, ub * c_lo, ub * c_hi) // Q
                        rhs = r1_lo_half + uc_min
                        if rhs >= 0:
                            if s_hi > 0:
                                v_lim = (rhs * Q) // s_hi
                                if v_lim < v_hi:
                                    v_hi = v_lim
                        else:
                            if s_lo > 0:
                                v_lim = (rhs * Q) // s_lo
                                if v_lim < v_hi:
                                    v_hi = v_lim
                            else:
                                continue
                        if v_hi > v_lo:
                            total_h += v_hi - v_lo

                    area_lo = (total_h * du) // Q

                # x_lo <= lam * area_lo (scaled by Q)
                x_lo = (lam_lo * area_lo) // Q if area_lo > 0 else 0
                exp_hi = exp_neg_upper_scaled(x_lo)
                # If this is a partial cutoff bin (some th in this bin fails chordless check),
                # i.e. denom_2r1r2 * c_lo <= base_rem * Q, compute a certified upper bound on
                # the fraction of the bin where cos(th) > base_rem / (2*r1_hi*r2_hi) by
                # counting sub-intervals via exact linear-cosine bound (Wait: simple 16-split
                # using sin_lo lower bound on |cos'| = sin, or just check exact cos at sub-points).
                # Here we simply note: on a cutoff bin where c_lo <= c_min < c_hi,
                # by MVT cos(t_a) - cos(t_b) >= s_lo * (t_b - t_a) if s_lo > 0, so the valid
                # width w_th satisfies w_th <= (c_hi - c_min) / s_lo!
                w_th = dth_hi
                if denom_2r1r2 * c_lo <= base_rem * Q and s_lo > 0:
                    # c_min_lo <= (base_rem * Q) / denom_2r1r2
                    c_min_lo = (base_rem * Q) // denom_2r1r2
                    if c_hi > c_min_lo:
                        w_mvt = ceil_div_pos((c_hi - c_min_lo) * Q, s_lo)
                        if w_mvt < w_th:
                            w_th = w_mvt
                tot += ceil_div_pos(exp_hi * w_th, Q)

            row[j] = ceil_div_pos(r2_w_tab[j] * tot, Q)

    # Integer power iteration to compute a strictly positive approximate Perron eigenvector w
    w = [Q] * m_bins
    for _ in range(90):
        nw = [sum(A_int[i][j] * w[j] for j in range(m_bins)) // Q for i in range(m_bins)]
        mx = max(nw)
        if mx == 0:
            break
        w = [(x * Q) // mx for x in nw]
    # Replace any zero entries (isolated zero-out-degree rows) with 1
    w = [x if x > 0 else 1 for x in w]

    # Exact Collatz-Wielandt verification using integer arithmetic ONLY:
    # Check lam_frac * sum_j (A_int[i][j] / Q) * w[j] < w[i] for ALL i in 0..m_bins-1!
    num_l = lam_frac.numerator
    den_l = lam_frac.denominator
    max_ratio_num = 0
    max_ratio_den = 1
    for i in range(m_bins):
        s_i = sum(A_int[i][j] * w[j] for j in range(m_bins))
        # Need: num_l * s_i < den_l * Q * w[i]
        lhs = num_l * s_i
        rhs = den_l * Q * w[i]
        if lhs * max_ratio_den > max_ratio_num * rhs:
            max_ratio_num = lhs
            max_ratio_den = rhs
        if lhs >= rhs:
            print(
                f"FAIL lower bound {lam_frac} at row {i}: ratio = {Fraction(lhs, rhs).limit_denominator(100000)}",
                file=sys.stderr,
            )
            return False

    print(
        f"CERTIFIED lower bound lambda_c >= {lam_frac}: max(lam*A*w/w) <= "
        f"{Fraction(max_ratio_num, max_ratio_den).limit_denominator(1000000)} "
        f"(float-free exact check passed!)",
        file=sys.stderr,
    )
    return True


# ---------------------------------------------------------------------------
# Upper bound section: truncated regular hexagon (12-gon) triangular site
# percolation coupling (same certified exact-integer proof as chelindos-eng-1).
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
    lo_bound = Fraction(7800, 10000)
    assert lo_bound > Fraction(7698, 10000)

    # First verify the exact zero-float lower bound lambda_c >= 0.7800
    ok = certify_lower_bound(lo_bound, m_bins=144, na=72, ns=32)
    assert ok, "lower bound certificate failed"

    # Next verify the exact zero-float upper bound lambda_c <= 3.2162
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
