"""Certified upper bound on the critical density lambda_c of the planar Gilbert disk model.

Pure Python 3.12 standard library (int, math.isqrt, fractions.Fraction, json).
No floating-point arithmetic is used anywhere.

Theorem (see README.md for the complete proof):
Tile R^2 by pairwise disjoint regular hexagons H_v (side s = 307/1000) centered at
the triangular lattice T = { i*(sqrt(3)*s, 0) + j*(sqrt(3)*s/2, 3*s/2) : i, j in Z },
and shrink each hexagon to the concentric truncated regular hexagon (12-gon)
    K_v = { (u, y) + c_v : |u| <= sqrt(3)*s/2, |y| + |u|/sqrt(3) <= s,
                           |y| <= r, sqrt(3)*|u| + |y| <= 2*r }
with r = 297/1000.  The cells K_v are pairwise disjoint, compact, convex, congruent,
and 6-fold rotationally symmetric, with the origin 0 at the center of K_0.

Define
    A_min = min_{p in K_0} Area(K_1 cap B(p, 1)),
where K_1 = K_0 + (sqrt(3)*s, 0) is an adjacent cell and B(p, 1) is the closed unit
disk centered at p.  By Brunn-Minkowski, p -> Area(K_1 cap B(p, 1))^(1/2) is concave
on the convex polygon K_0, so A_min is attained at one of the 12 vertices of K_0.
By 6-fold symmetry, the same lower bound A_min holds for every adjacent pair (u, v)
of T.

A sequential cluster exploration of the Gilbert graph on X_lambda union {0}
discovers each unexplored neighbor v of an active cell u (carrying a point p_u in K_u)
by testing whether X_lambda cap K_v cap B(p_u, 1) is nonempty.  Each unexplored cell
K_v is queried at most once and is disjoint from all previously queried cells, so
by spatial independence of the Poisson point process this event has conditional
probability at least p_0 = 1 - exp(-lambda * A_min).  Coupling with i.i.d.
Bernoulli(p_0) site percolation on T shows that |C_omega(0)| = infinity implies
the origin lies in an infinite Gilbert component.  By Kesten's theorem,
p_c^{site}(T) = 1/2, so any lambda > ln(2) / A_min satisfies theta(lambda) > 0,
hence lambda_c <= lambda.

The lower endpoint 0.7698 is the refereed bound lambda_c >= 4/(3*sqrt(3)) > 0.7698
of Kong and Yeh (arXiv:math/0610751v3, April 2007), verified here in exact integer
arithmetic as well.
"""

from fractions import Fraction
import json
import math
import sys

# Fixed-point scale for certified integer interval arithmetic:
# every scaled integer k represents the exact rational k / Q.
Q = 10**24


def sqrt_interval_int(num: int, den: int = 1) -> tuple[int, int]:
    """Return (lo, hi) with lo/Q <= sqrt(num/den) <= hi/Q exactly."""
    assert num >= 0 and den > 0
    target = num * Q * Q
    lo = math.isqrt(target // den)
    while (lo + 1) * (lo + 1) * den <= target:
        lo += 1
    while lo * lo * den > target:
        lo -= 1
    hi = lo if lo * lo * den == target else lo + 1
    assert lo * lo * den <= target <= hi * hi * den
    return lo, hi


def isqrt_floor_scaled(val_sq_num: int) -> int:
    """Given integer val_sq representing x >= 0 at scale Q^2 (so value is val_sq/Q^2),
    return integer lo with lo/Q <= sqrt(val_sq/Q^2) <= (lo+1)/Q."""
    if val_sq_num <= 0:
        return 0
    lo = math.isqrt(val_sq_num)
    assert lo * lo <= val_sq_num < (lo + 1) * (lo + 1)
    return lo


def floor_div_pos(a: int, b: int) -> int:
    assert b > 0
    return a // b


def ceil_div_pos(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def iv_mul_pos(a_lo: int, a_hi: int, b_lo: int, b_hi: int) -> tuple[int, int]:
    """Exact outward-rounded interval product of two nonnegative scaled intervals."""
    assert a_lo >= 0 and b_lo >= 0 and a_lo <= a_hi and b_lo <= b_hi
    return (a_lo * b_lo) // Q, ceil_div_pos(a_hi * b_hi, Q)


def iv_div_pos(a_lo: int, a_hi: int, b_lo: int, b_hi: int) -> tuple[int, int]:
    """Exact outward-rounded interval quotient [a_lo,a_hi]/[b_lo,b_hi] with b_lo > 0."""
    assert a_lo >= 0 and b_lo > 0 and a_lo <= a_hi and b_lo <= b_hi
    return (a_lo * Q) // b_hi, ceil_div_pos(a_hi * Q, b_lo)


def ln2_upper_bound(terms: int = 40) -> Fraction:
    """Certified rational upper bound on ln(2) using
    ln(2) = 2 * sum_{k>=0} 1 / ((2k+1) * 3^(2k+1))."""
    s = Fraction(0)
    p = 3  # 3^(2k+1)
    for k in range(terms):
        s += Fraction(2, (2 * k + 1) * p)
        p *= 9
    # Geometric tail bound:
    # sum_{k>=terms} 2 / ((2k+1) * 3^(2k+1)) < (2 / ((2*terms+1) * 3^(2*terms+1))) / (1 - 1/9)
    #                                         = 9 / (4 * (2*terms+1) * 3^(2*terms+1))
    tail = Fraction(9, 4 * (2 * terms + 1) * p)
    return s + tail


def build_vertices_intervals(s_frac: Fraction, r_frac: Fraction, s3_lo: int, s3_hi: int):
    """Build exact enclosing intervals (px_lo, px_hi, py_lo, py_hi) for all 12 vertices
    of the truncated regular hexagon K_0 with side s and vertex-clipping distance r.

    Constraints defining K_0:
        |x| <= sqrt(3)/2 * s
        |y| + |x|/sqrt(3) <= s
        |y| <= r
        sqrt(3)*|x| + |y| <= 2*r

    For sqrt(3)/2 * s < r < s, the first-quadrant vertices are:
        V1 = (sqrt(3)*(s - r),          r)
        V2 = (sqrt(3)*(2*r - s)/2,      3*s/2 - r)
        V3 = (sqrt(3)*s/2,              2*r - 3*s/2)
    All 12 vertices are (+-x, +-y) for V1, V2, V3.
    """
    assert s_frac * Fraction(s3_hi, 2 * Q) < r_frac < s_frac
    s_lo = (s_frac.numerator * Q) // s_frac.denominator
    s_hi = ceil_div_pos(s_frac.numerator * Q, s_frac.denominator)
    r_lo = (r_frac.numerator * Q) // r_frac.denominator
    r_hi = ceil_div_pos(r_frac.numerator * Q, r_frac.denominator)

    # Exact scaled intervals for the linear combinations of s and r:
    sr = s_frac - r_frac
    rs2 = r_frac - s_frac / 2
    s32r = Fraction(3, 2) * s_frac - r_frac
    r2s32 = 2 * r_frac - Fraction(3, 2) * s_frac
    assert sr > 0 and rs2 > 0 and s32r > 0 and r2s32 > 0

    def to_iv(f: Fraction) -> tuple[int, int]:
        return (f.numerator * Q) // f.denominator, ceil_div_pos(f.numerator * Q, f.denominator)

    # V1
    v1_x = iv_mul_pos(s3_lo, s3_hi, *to_iv(sr))
    v1_y = (r_lo, r_hi)
    # V2
    v2_x = iv_mul_pos(s3_lo, s3_hi, *to_iv(rs2))
    v2_y = to_iv(s32r)
    # V3
    v3_x = iv_mul_pos(s3_lo, s3_hi, *to_iv(s_frac / 2))
    v3_y = to_iv(r2s32)

    # Verify each first-quadrant vertex lies strictly in K_0 (for all real sqrt(3) in [s3_lo, s3_hi]).
    # This is guaranteed analytically by the intersection identities above, and we sanity-check:
    h_lo, h_hi = v3_x
    assert v1_x[1] <= h_lo and v2_x[1] <= h_lo, "x ordering mismatch"
    assert v3_y[1] <= v2_y[0] and v2_y[1] <= v1_y[0], "y ordering mismatch"

    # Generate all 12 vertices by sign symmetries (+-x, +-y)
    verts = []
    for (x_lo, x_hi), (y_lo, y_hi) in (
        (v1_x, v1_y),
        (v2_x, v2_y),
        (v3_x, v3_y),
    ):
        for sx in (-1, 1):
            for sy in (-1, 1):
                px_lo, px_hi = (x_lo, x_hi) if sx > 0 else (-x_hi, -x_lo)
                py_lo, py_hi = (y_lo, y_hi) if sy > 0 else (-y_hi, -y_lo)
                verts.append((px_lo, px_hi, py_lo, py_hi))
    return verts


def area_lower_bound_for_vertex(
    px_lo: int,
    px_hi: int,
    py_lo: int,
    py_hi: int,
    s_frac: Fraction,
    r_frac: Fraction,
    s3_lo: int,
    s3_hi: int,
    n_strips: int,
) -> Fraction:
    """Certified lower bound on Area(K_1 cap B(p, 1)) valid for ALL
    sqrt(3) in [s3_lo/Q, s3_hi/Q] and ALL p in [px_lo/Q, px_hi/Q] x [py_lo/Q, py_hi/Q].

    Here K_1 = K_0 + (d, 0) with d = sqrt(3)*s, so K_1 has x in [d - h, d + h] = [h, 3h]
    where h = sqrt(3)*s/2.  Using the shrunken interval [xL, xR] with
        xL = ceil(h_hi)  >= sqrt(3)*s/2
        xR = floor(3*h_lo) <= 3*sqrt(3)*s/2,
    we are guaranteed [xL, xR] is a subset of the x-projection of K_1 for every possible sqrt(3).

    On each vertical strip [a, b] subset [xL, xR]:
      - For any x in [a, b], |x - d| <= max(|a - d_lo|, |b - d_hi|, |a - d_hi|, |b - d_lo|) =: u_max.
        Since y_top(u) = min(s - u/sqrt(3), r, 2*r - sqrt(3)*u) is decreasing in u,
        setting u_max gives a valid lower bound y_hex_lo <= y_top(|x - d|) for all x in [a, b]
        and all sqrt(3) in [s3_lo/Q, s3_hi/Q], and by symmetry -y_hex_lo >= y_bot(|x - d|).
      - For any x in [a, b] and any p_x in [px_lo, px_hi],
        |x - p_x| <= max(|a - px_lo|, |a - px_hi|, |b - px_lo|, |b - px_hi|) =: dx_max.
        If dx_max <= Q, then sqrt(1 - (dx_max/Q)^2) >= ry_lo/Q is a valid lower bound on
        sqrt(1 - (x - p_x)^2) across the entire strip.
      - Thus every point (x, y) in [a, b] x [y_lo, y_hi], where
            y_lo = max(-y_hex_lo, py_hi - ry_lo),
            y_hi = min( y_hex_lo, py_lo + ry_lo),
        lies strictly inside K_1 cap B(p, 1).
      - Summing max(0, y_hi - y_lo) * (b - a) over all strips gives a rigorous lower bound!
    """
    s_lo = (s_frac.numerator * Q) // s_frac.denominator
    r_lo = (r_frac.numerator * Q) // r_frac.denominator
    r2_lo = 2 * r_lo

    # d = sqrt(3)*s, h = d/2
    d_lo, d_hi = iv_mul_pos(s3_lo, s3_hi, (s_frac.numerator * Q) // s_frac.denominator,
                            ceil_div_pos(s_frac.numerator * Q, s_frac.denominator))
    h_lo, h_hi = d_lo // 2, ceil_div_pos(d_hi, 2)

    # Shrunken x-interval guaranteed inside [d - h, d + h] for all sqrt(3) in [s3_lo, s3_hi]:
    xL = h_hi
    xR = 3 * h_lo
    assert xL < xR

    # Partition [xL, xR] into n_strips equal integer-width strips (using exact step dx_step,
    # discarding any tiny remainder < n_strips units of 1/Q at the right edge -> conservative!).
    dx_step = (xR - xL) // n_strips
    assert dx_step > 0

    inv_s3_hi = ceil_div_pos(Q * Q, s3_lo)  # >= Q / sqrt(3)
    Q2 = Q * Q
    total_height = 0

    for i in range(n_strips):
        a = xL + i * dx_step
        b = a + dx_step

        # Max |x - d| for x in [a, b], d in [d_lo, d_hi]
        u_max = max(abs(a - d_lo), abs(a - d_hi), abs(b - d_lo), abs(b - d_hi))

        # Lower bound on y_top(|x - d|) = min(s - u/sqrt(3), r, 2*r - sqrt(3)*u)
        c1 = s_lo - ceil_div_pos(u_max * inv_s3_hi, Q)
        c2 = r_lo
        c3 = r2_lo - ceil_div_pos(u_max * s3_hi, Q)
        y_hex_lo = min(c1, c2, c3)
        if y_hex_lo <= 0:
            continue

        # Max |x - p_x| for x in [a, b], p_x in [px_lo, px_hi]
        dx_max = max(abs(a - px_lo), abs(a - px_hi), abs(b - px_lo), abs(b - px_hi))
        rem_sq = Q2 - dx_max * dx_max
        if rem_sq <= 0:
            continue
        ry_lo = isqrt_floor_scaled(rem_sq)

        y_lo = max(-y_hex_lo, py_hi - ry_lo)
        y_hi = min(y_hex_lo, py_lo + ry_lo)
        if y_hi > y_lo:
            total_height += y_hi - y_lo

    # Exact area lower bound = total_height * dx_step / Q^2
    return Fraction(total_height * dx_step, Q2)


def fmt_frac_down(f: Fraction, digits: int = 10) -> str:
    """Format a nonnegative Fraction rounded down to `digits` decimal places (no floats)."""
    scale = 10**digits
    val = (f.numerator * scale) // f.denominator
    return f"{val // scale}.{val % scale:0{digits}d}"


def fmt_frac_up(f: Fraction, digits: int = 10) -> str:
    """Format a nonnegative Fraction rounded up to `digits` decimal places (no floats)."""
    scale = 10**digits
    val = ceil_div_pos(f.numerator * scale, f.denominator)
    return f"{val // scale}.{val % scale:0{digits}d}"


def main() -> int:
    # Cell parameters: truncated regular hexagon with side s = 307/1000, clip r = 297/1000.
    s_frac = Fraction(307, 1000)
    r_frac = Fraction(297, 1000)
    n_strips = 20000

    # Certified enclosure of sqrt(3)
    s3_lo, s3_hi = sqrt_interval_int(3, 1)

    # Certified upper bound on ln(2)
    ln2_hi = ln2_upper_bound(40)

    # Verify the refereed lower bound 0.7698 < 4/(3*sqrt(3)) (Kong & Yeh, arXiv:math/0610751v3)
    lo_bound = Fraction(7698, 10000)
    assert 3 * (3 * lo_bound.numerator) ** 2 < (4 * lo_bound.denominator) ** 2

    # Build exact enclosing intervals for all 12 vertices of K_0
    verts = build_vertices_intervals(s_frac, r_frac, s3_lo, s3_hi)
    assert len(verts) == 12

    # Compute certified lower bound on Area(K_1 cap B(p, 1)) at every vertex of K_0
    a_min_lo = None
    for idx, (px_lo, px_hi, py_lo, py_hi) in enumerate(verts):
        a_lo = area_lower_bound_for_vertex(
            px_lo, px_hi, py_lo, py_hi, s_frac, r_frac, s3_lo, s3_hi, n_strips
        )
        if a_min_lo is None or a_lo < a_min_lo:
            a_min_lo = a_lo
        print(f"vertex {idx:2d}: area_lo >= {fmt_frac_down(a_lo, 8)}", file=sys.stderr)

    assert a_min_lo is not None and a_min_lo > 0

    # Certified upper bound on lambda_c: any rational b > ln(2) / A_min suffices.
    # Compute ln2_hi / a_min_lo exactly and round UP to 4 decimal places (1/10000).
    exact_ratio = ln2_hi / a_min_lo
    hi_scaled = ceil_div_pos(exact_ratio.numerator * 10000, exact_ratio.denominator)
    hi_bound = Fraction(hi_scaled, 10000)
    assert hi_bound * a_min_lo >= ln2_hi
    # Make strict inequality hi_bound * a_min_lo > ln2_hi so p_0 = 1 - exp(-hi_bound * A_min) > 1/2 strictly
    if hi_bound * a_min_lo == ln2_hi:
        hi_scaled += 1
        hi_bound = Fraction(hi_scaled, 10000)
    assert hi_bound * a_min_lo > ln2_hi

    # Also verify we strictly beat the baseline upper bound 3.372
    assert lo_bound < hi_bound < Fraction(3372, 1000)

    hi_str = f"{hi_scaled // 10000}.{hi_scaled % 10000:04d}"
    lo_str = "0.7698"

    print(f"s = {s_frac}, r = {r_frac}, n_strips = {n_strips}", file=sys.stderr)
    print(f"A_min >= {fmt_frac_down(a_min_lo, 10)}", file=sys.stderr)
    print(f"ln(2) <= {fmt_frac_up(ln2_hi, 12)}", file=sys.stderr)
    print(f"ln(2)/A_min <= {fmt_frac_up(exact_ratio, 10)}", file=sys.stderr)
    print(f"certified interval: [{lo_str}, {hi_str}]", file=sys.stderr)
    print(json.dumps({"interval": [lo_str, hi_str]}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
