#!/usr/bin/env python3
"""Certified rational enclosure of the monomer-dimer entropy h_hc of the honeycomb lattice.

Method (100% exact integer / rational arithmetic, Python stdlib only):
1. Compute the exact matching-measure moments c_0, c_1, ..., c_{2K-1} of the infinite
   honeycomb lattice via the truncated power-series Perron eigenvalue of the row transfer
   matrix A_K(z) on the periodic brick-wall honeycomb cylinder of circumference 2K.
   Every non-contractible cycle of the infinite cylinder of circumference 2K has length
   at least 2K, so by Godsil's path-tree theorem its matching-measure moments c_r agree
   identically with those of the infinite honeycomb lattice for all 0 <= r <= 2K - 1.
   We also explicitly verify the eigenvector congruence A_K(z) v == lam(z) v (mod z^{2K}).

2. By Heilmann-Lieb (1972) and Abert-Csikvari-Hubai (2015),
       h_hc = (1/2) * integral_0^8 ln(1 + t) d rho(t),
   where rho is a probability measure supported on [0, 8] with moments c_r.

3. From the exact moments c_0, ..., c_{2s-1} (s = K), compute in exact rational arithmetic:
   - The monic degree-s orthogonal polynomial p_s(t) for rho, giving the s-node Gauss
     quadrature rule (exact for deg <= 2s - 1). Since d^{2s}/dt^{2s} ln(1+t) = -(2s-1)!/(1+t)^{2s} < 0
     on [0, 8], Gauss quadrature yields a rigorous UPPER bound on h_hc.
   - The monic degree-(s-1) orthogonal polynomial r_{s-1}(t) for the nonnegative measure
     t(8 - t) d rho(t) (moments c~_j = 8 c_{j+1} - c_{j+2}), giving the (s+1)-node
     Gauss-Lobatto rule with nodes 0, roots(r_{s-1}), 8 (exact for deg <= 2s - 1).
     Since t(t - 8) <= 0 and d^{2s}/dt^{2s} ln(1+t) < 0 on [0, 8], Gauss-Lobatto yields
     a rigorous LOWER bound on h_hc.

4. Isolate all roots rigorously via disjoint sign-change intervals, refine them with exact
   integer bisection, compute all quadrature weights and ln(1 + t) values with outward-rounded
   exact fixed-point integer interval arithmetic (base 2^220), and output an exact decimal
   interval ["lo", "hi"] proved to contain h_hc.
"""
import json
import sys
from fractions import Fraction

# Cylinder half-circumference K (circumference 2K, exact moments c_0 .. c_{2K-1}).
# K = 15 -> 30 exact moments (c_0..c_29), 15-node Gauss + 16-node Gauss-Lobatto.
K = 15
D = 2 * K
S = K  # s-node Gauss, (s+1)-node Gauss-Lobatto, both exact for deg <= 2S - 1 = D - 1.

# Fixed-point binary precision for outward-rounded interval arithmetic.
PREC = 220
ONE = 1 << PREC
# Packing shift for Kronecker substitution of degree-(D-1) polynomials in A_K(z).
SHIFT = 128


def compute_moments(k, d, shift_bits):
    """Compute exact moments c_0, ..., c_{d-1} of the infinite honeycomb lattice."""
    b = 1 << shift_bits
    mask = (1 << (d * shift_bits)) - 1
    slot_mask = b - 1
    n = 1 << k

    def pack(poly):
        p = 0
        neg = 0
        for deg in range(d - 1, -1, -1):
            p <<= shift_bits
            neg <<= shift_bits
            val = poly[deg]
            if val >= 0:
                p |= val
            else:
                neg |= -val
        return p, neg

    def unpack(p, neg):
        out = [0] * d
        for deg in range(d):
            out[deg] = (p & slot_mask) - (neg & slot_mask)
            p >>= shift_bits
            neg >>= shift_bits
        return out

    def apply_one(vec):
        """Apply A_k(z) mod z^d to a nonnegative Kronecker-packed vector."""
        scaled = [((vec[u] << (u.bit_count() * shift_bits)) & mask) for u in range(n)]
        out = [0] * n
        for e0 in (0, 1):
            f0 = scaled[:] if e0 == 0 else [0] * n
            f1 = scaled[:] if e0 == 1 else [0] * n
            for r in range(k):
                bit = 1 << r
                g0 = [0] * n
                g1 = [0] * n
                for s in range(n):
                    if s & bit:
                        continue
                    s1 = s | bit
                    x00 = f0[s]
                    x10 = f1[s]
                    x01 = f0[s1]
                    t = x00 + x10 + x01
                    g0[s] = t + ((x00 << shift_bits) & mask)
                    g1[s] = (t << shift_bits) & mask
                    g0[s1] = t
                f0, f1 = g0, g1
            dest = f0 if e0 == 0 else f1
            for i in range(n):
                out[i] += dest[i]
        return out

    def ser_div(a, denom):
        """Compute a(z) / denom(z) mod z^d for denom[0] == 1."""
        res = [0] * d
        for idx in range(d):
            acc = a[idx]
            for j in range(1, idx + 1):
                dj = denom[j]
                if dj:
                    acc -= dj * res[idx - j]
            res[idx] = acc
        return res

    # Verify non-overflow bound: each entry in A_k(z) has total row/col matching weight
    # safely bounded; we check every unpacked intermediate coefficient explicitly.
    vp = [0] * n
    vn = [0] * n
    vp[0] = 1
    lam = None
    converged = False
    for it in range(d + 2):
        wp = apply_one(vp)
        wn = apply_one(vn)
        # Check no slot exceeded b // 16 in wp or wn before unpacking
        max_slot = 0
        for i in range(n):
            p, neg = wp[i], wn[i]
            while p:
                s = p & slot_mask
                if s > max_slot:
                    max_slot = s
                p >>= shift_bits
            while neg:
                s = neg & slot_mask
                if s > max_slot:
                    max_slot = s
                neg >>= shift_bits
        if max_slot * 16 >= b:
            raise AssertionError(f"Kronecker packing overflow risk: max_slot={max_slot}, b={b}")

        new_lam = unpack(wp[0], wn[0])
        if new_lam[0] != 1:
            raise AssertionError(f"Expected lam[0] == 1, got {new_lam[0]}")

        if new_lam == lam:
            # Verify the FULL eigenvector congruence A_k(z) v == lam(z) v (mod z^d).
            ok = True
            for i in range(n):
                wi = unpack(wp[i], wn[i])
                vi = unpack(vp[i], vn[i])
                # Compute (lam * vi) mod z^d
                for idx in range(d):
                    prod = 0
                    for j in range(idx + 1):
                        if lam[j] and vi[idx - j]:
                            prod += lam[j] * vi[idx - j]
                    if prod != wi[idx]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                converged = True
                break

        lam = new_lam
        new_vp = [0] * n
        new_vn = [0] * n
        for i in range(n):
            wi = unpack(wp[i], wn[i])
            if any(wi):
                qi = ser_div(wi, lam)
                p, neg = pack(qi)
                new_vp[i] = p
                new_vn[i] = neg
        vp, vn = new_vp, new_vn

    if not converged:
        raise AssertionError("Power series eigenvector did not converge mod z^d")

    # Sanity check: compute c_r from 2*z*F'(z) = (z/k) * lam'(z) / lam(z)
    # where F(z) = (1/(2k)) ln lam(z), so c_r = (-1)^{r-1} [z^{r-1}] (lam'/lam) / k.
    lp = [deg * lam[deg] for deg in range(1, d)] + [0]
    q = ser_div(lp, lam)
    moments = [1]
    for r in range(1, d):
        val = ((-1) ** (r - 1)) * q[r - 1]
        if val % k != 0:
            raise AssertionError(f"Non-integer moment at r={r}: {val}/{k}")
        moments.append(val // k)
    return moments, it + 1


def chebyshev_monic_polys(moments, max_deg):
    """Compute monic orthogonal polynomials p_0, ..., p_{max_deg} from moments[0..2*max_deg-1].

    Returns (polys, alphas, betas) as exact Fractions (polys in ascending degree order).
    Verifies strictly positive norms (beta_l > 0) at every step.
    """
    m = max_deg
    c = [Fraction(x) for x in moments]
    if len(c) < 2 * m:
        raise ValueError("Need at least 2*max_deg moments")

    # sigma[l][k] = <p_l, t^k> for 0 <= k <= 2*m - 1 - l
    sig = [[Fraction(0)] * (2 * m + 1) for _ in range(m + 1)]
    for k in range(2 * m):
        sig[0][k] = c[k]
    if sig[0][0] <= 0:
        raise AssertionError("c_0 must be positive")

    polys = [[Fraction(1)]]
    alphas = []
    betas = []

    a0 = sig[0][1] / sig[0][0]
    alphas.append(a0)
    polys.append([-a0, Fraction(1)])
    if m == 1:
        return polys, alphas, betas

    for k in range(2 * m - 1):
        sig[1][k] = sig[0][k + 1] - a0 * sig[0][k]

    for l in range(1, m):
        if sig[l][l] <= 0:
            raise AssertionError(f"Non-positive Hankel norm at l={l}: {sig[l][l]}")
        bl = sig[l][l] / sig[l - 1][l - 1]
        al = sig[l][l + 1] / sig[l][l] - sig[l - 1][l] / sig[l - 1][l - 1]
        alphas.append(al)
        betas.append(bl)
        # p_{l+1}(t) = (t - al) p_l(t) - bl p_{l-1}(t)
        pl = polys[l]
        plm = polys[l - 1]
        nxt = [Fraction(0)] * (l + 2)
        for i, v in enumerate(pl):
            nxt[i + 1] += v
            nxt[i] -= al * v
        for i, v in enumerate(plm):
            nxt[i] -= bl * v
        polys.append(nxt)
        if l + 1 < m:
            for k in range(l + 1, 2 * m - 1 - l):
                sig[l + 1][k] = sig[l][k + 1] - al * sig[l][k] - bl * sig[l - 1][k]

    return polys, alphas, betas


def clear_denom(poly):
    """Multiply rational polynomial by LCM of denominators to get exact integer coefficients."""
    from math import lcm
    den = 1
    for q in poly:
        den = lcm(den, q.denominator)
    return [int(q * den) for q in poly], den


def eval_int_poly(coeffs, num, den):
    """Evaluate sum coeffs[i] * (num/den)^i * den^deg exactly as an integer."""
    deg = len(coeffs) - 1
    val = coeffs[deg]
    den_pow = 1
    for i in range(deg - 1, -1, -1):
        den_pow *= den
        val = val * num + coeffs[i] * den_pow
    return val


def sign_int_poly(coeffs, x):
    """Return exact sign (-1, 0, +1) of integer polynomial at Fraction x."""
    v = eval_int_poly(coeffs, x.numerator, x.denominator)
    return 1 if v > 0 else (-1 if v < 0 else 0)


def isolate_roots_by_interlacing(polys, left, right, target_deg):
    """Isolate all roots of polys[target_deg] in (left, right) using interlacing.

    Starts at degree 1 (exact linear root) and inductively refines roots of polys[m-1]
    to strictly bracket every root of polys[m]. Final output is a list of target_deg
    strictly disjoint rational intervals [a_i, b_i] inside (left, right) with exact
    opposite signs of polys[target_deg] at endpoints.
    """
    int_polys = [clear_denom(p)[0] for p in polys[: target_deg + 1]]

    def refine_sign_change(coeffs, a, b, target_width):
        sa = sign_int_poly(coeffs, a)
        sb = sign_int_poly(coeffs, b)
        if sa == 0:
            return a, a
        if sb == 0:
            return b, b
        assert sa * sb < 0, f"No sign change on [{a}, {b}]"
        while b - a > target_width:
            mid = (a + b) / 2
            sm = sign_int_poly(coeffs, mid)
            if sm == 0:
                return mid, mid
            if sa * sm < 0:
                b, sb = mid, sm
            else:
                a, sa = mid, sm
        return a, b

    # Degree 1 root is exact: p_1(t) = t - a_0
    r1 = -polys[1][0] / polys[1][1]
    assert left < r1 < right
    # Keep intervals of previous degree roots
    intervals = [(r1, r1)]

    for m in range(2, target_deg + 1):
        pm = int_polys[m]
        # Endpoints of brackets are left, root_0, root_1, ..., root_{m-2}, right.
        # Refine previous roots until pm has strict nonzero opposite signs on each bracket!
        while True:
            pts = [left]
            for a, b in intervals:
                pts.append((a + b) / 2)
            pts.append(right)
            signs = [sign_int_poly(pm, pt) for pt in pts]
            ok = all(signs[i] * signs[i + 1] < 0 for i in range(m))
            if ok:
                break
            # Tighten all previous intervals by 2^-16
            pm_prev = int_polys[m - 1]
            new_iv = []
            for a, b in intervals:
                if a == b:
                    new_iv.append((a, b))
                else:
                    w = (b - a) / (1 << 16)
                    new_iv.append(refine_sign_change(pm_prev, a, b, w))
            intervals = new_iv

        # Now find each root of pm strictly inside (pts[i], pts[i+1])
        width = Fraction(1, 1 << (24 if m < target_deg else 180))
        new_intervals = []
        for i in range(m):
            new_intervals.append(refine_sign_change(pm, pts[i], pts[i + 1], width))
        intervals = new_intervals

    # Final independent certificate check: strictly ordered inside (left, right),
    # disjoint, and exact sign change on every interval.
    pm = int_polys[target_deg]
    assert len(intervals) == target_deg
    prev_b = left
    for a, b in intervals:
        assert prev_b < a <= b < right
        if a == b:
            assert sign_int_poly(pm, a) == 0
        else:
            assert sign_int_poly(pm, a) * sign_int_poly(pm, b) < 0
        prev_b = b
    return intervals


# --- Outward-rounded fixed-point integer interval arithmetic (scale 2^PREC) ---

def iv_from_frac(q):
    """Exact outward enclosure [lo, hi] of Fraction q scaled by ONE = 2^PREC."""
    num = q.numerator * ONE
    den = q.denominator
    lo = num // den
    hi = -((-num) // den)
    return (lo, hi)


def iv_from_int(n):
    v = n * ONE
    return (v, v)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    lo = min(p) // ONE
    hi = -((-max(p)) // ONE)
    return (lo, hi)


def iv_div(a, b):
    if b[0] <= 0 <= b[1]:
        raise ZeroDivisionError("Interval division spans zero")
    # Since b does not span zero, 1/b is strictly decreasing on [b[0], b[1]].
    inv_b = (ONE * ONE // b[1], -((-ONE * ONE) // b[0]))
    return iv_mul(a, inv_b)


def iv_ln_one_plus_frac(q):
    """Rigorous outward-rounded interval [lo, hi] for ln(1 + q) scaled by 2^PREC, for q >= 0.

    Uses range reduction 1 + q = 2^e * r with r in [1, 2), then
    ln(r) = 2 * sum_{j>=0} y^{2j+1}/(2j+1) where y = (r-1)/(r+1) in [0, 1/3).
    """
    if q == 0:
        return (0, 0)
    assert q > 0

    def ln_y_interval(y_iv):
        # y_iv = (y_lo, y_hi) with 0 <= y_lo <= y_hi <= ONE//3
        assert 0 <= y_iv[0] <= y_iv[1] <= ONE // 3 + 1
        y2_lo = (y_iv[0] * y_iv[0]) // ONE
        y2_hi = -((-y_iv[1] * y_iv[1]) // ONE)
        term_lo = y_iv[0]
        term_hi = y_iv[1]
        sum_lo = 0
        sum_hi = 0
        # 80 terms gives (1/9)^80 ~ 10^-76 ~ 2^-253 < 2^-PREC
        n_terms = 80
        for j in range(n_terms):
            d = 2 * j + 1
            sum_lo += term_lo // d
            sum_hi += -((-term_hi) // d)
            term_lo = (term_lo * y2_lo) // ONE
            term_hi = -((-term_hi * y2_hi) // ONE)
        # Rigorous tail bound: 2 * sum_{j>=N} y^{2j+1}/(2j+1) <= 2 * y_hi^{2N+1}/(2N+1) * 1/(1 - y2_hi)
        denom_min = ONE - y2_hi
        assert denom_min > 0
        tail_hi = -((-term_hi * ONE) // ((2 * n_terms + 1) * denom_min))
        return (2 * sum_lo, 2 * (sum_hi + tail_hi))

    # ln(2): r = 2, y = 1/3
    ln2_iv = ln_y_interval((ONE // 3, -((-ONE) // 3)))

    x = 1 + q
    # Find integer e >= 0 with 2^e <= x < 2^{e+1}
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Fraction(1 << e, 1):
        e -= 1
    while x >= Fraction(1 << (e + 1), 1):
        e += 1
    assert Fraction(1 << e, 1) <= x < Fraction(1 << (e + 1), 1)
    r = x / (1 << e)
    y = (r - 1) / (r + 1)
    assert 0 <= y < Fraction(1, 3)
    lnr_iv = ln_y_interval(iv_from_frac(y))
    return (e * ln2_iv[0] + lnr_iv[0], e * ln2_iv[1] + lnr_iv[1])


def iv_ln_one_plus_interval(t_lo_frac, t_hi_frac):
    """Since ln(1 + t) is strictly increasing, enclosure is [ln_lo(1 + t_lo), ln_hi(1 + t_hi)]."""
    lo = iv_ln_one_plus_frac(t_lo_frac)[0]
    hi = iv_ln_one_plus_frac(t_hi_frac)[1]
    return (lo, hi)


def compute_weights_and_bound(monic_q_frac, node_intervals, moments, want_upper):
    """Certify quadrature weights for monic polynomial Q(t) at node_intervals and bound
    (1/2) * sum_i w_i * ln(1 + t_i) with exact outward rounding.

    Weight formula: w_i = (int_0^8 (Q(t)/(t - t_i)) d rho(t)) / Q'(t_i).
    Uses exact fixed-point interval arithmetic on Q (ascending coefficients).
    """
    deg = len(monic_q_frac) - 1
    assert monic_q_frac[deg] == 1
    assert len(node_intervals) == deg
    # Q in interval form (ascending)
    q_iv = [iv_from_frac(c) for c in monic_q_frac]
    # Q' in interval form (ascending)
    qp_iv = [iv_from_frac(i * monic_q_frac[i]) for i in range(1, deg + 1)]
    c_iv = [iv_from_int(moments[j]) for j in range(deg)]

    w_sum_lo = 0
    w_sum_hi = 0
    total_lo = 0
    total_hi = 0

    for a, b in node_intervals:
        t_iv = iv_from_frac(a)[0], iv_from_frac(b)[1]
        # Synthetic division of Q(t) by (t - t_i):
        # q(t) = sum_{j=0}^{deg} q_j t^j; quotient h(t) = sum_{j=0}^{deg-1} h_j t^j
        # h_{deg-1} = q_{deg} = 1; h_{j-1} = q_j + t_i * h_j.
        h = [None] * deg
        h[deg - 1] = iv_from_int(1)
        for j in range(deg - 1, 0, -1):
            h[j - 1] = iv_add(q_iv[j], iv_mul(t_iv, h[j]))

        # Numerator = sum_{j=0}^{deg-1} h_j * c_j
        num = (0, 0)
        for j in range(deg):
            num = iv_add(num, iv_mul(h[j], c_iv[j]))

        # Denominator = Q'(t_i) by Horner
        den = qp_iv[deg - 1]
        for j in range(deg - 2, -1, -1):
            den = iv_add(iv_mul(den, t_iv), qp_iv[j])

        w = iv_div(num, den)
        assert w[0] > 0, f"Non-positive certified weight interval {w} at [{a}, {b}]"
        w_sum_lo += w[0]
        w_sum_hi += w[1]

        ln_lo, ln_hi = iv_ln_one_plus_interval(a, b)
        assert ln_lo >= 0
        # w > 0 and ln >= 0
        total_lo += (w[0] * ln_lo) // ONE
        total_hi += -((-w[1] * ln_hi) // ONE)

    # Check certified weights sum encloses c_0 = 1
    assert w_sum_lo <= ONE <= w_sum_hi, "Certified weights do not enclose sum = 1"

    # Multiply by 1/2
    if want_upper:
        return -((-total_hi) // 2)
    else:
        return total_lo // 2


def fmt_fixed_decimal(val_scaled, digits, round_up):
    """Format val_scaled / 2^PREC as exact decimal string with `digits` fractional digits,
    strictly rounded down (round_up=False) or up (round_up=True)."""
    scale = 10 ** digits
    num = val_scaled * scale
    if round_up:
        q = -((-num) // ONE)
    else:
        q = num // ONE
    assert q >= 0
    s = str(q).zfill(digits + 1)
    return s[:-digits] + "." + s[-digits:]


def main():
    print(f"Computing exact honeycomb matching moments c_0..c_{D-1} (K={K})...", file=sys.stderr)
    moments, iters = compute_moments(K, D, SHIFT)
    print(f"Moments computed in {iters} iterations; c_{D-1} = {moments[-1]}", file=sys.stderr)

    # Quick sanity checks against well-known initial moments
    assert moments[:7] == [1, 3, 15, 87, 543, 3543, 23817], f"Unexpected moments: {moments[:7]}"

    # 1. UPPER BOUND: S-node Gauss quadrature for rho on [0, 8] (uses c_0..c_{2S-1})
    print(f"Computing {S}-node Gauss orthogonal polynomial and roots...", file=sys.stderr)
    p_polys, _, _ = chebyshev_monic_polys(moments, S)
    g_roots = isolate_roots_by_interlacing(p_polys, Fraction(0), Fraction(8), S)
    hi_scaled = compute_weights_and_bound(p_polys[S], g_roots, moments, want_upper=True)

    # 2. LOWER BOUND: (S+1)-node Gauss-Lobatto quadrature on [0, 8] (uses c_0..c_{2S-1})
    # Weight t(8 - t) d rho(t) has moments c~_j = 8 c_{j+1} - c_{j+2} for j = 0..2S-3.
    print(f"Computing {S+1}-node Gauss-Lobatto orthogonal polynomial and roots...", file=sys.stderr)
    gl_moments = [8 * moments[j + 1] - moments[j + 2] for j in range(2 * S - 2)]
    r_polys, _, _ = chebyshev_monic_polys(gl_moments, S - 1)
    r_roots = isolate_roots_by_interlacing(r_polys, Fraction(0), Fraction(8), S - 1)

    # Form monic Q_GL(t) = t * (t - 8) * r_{S-1}(t) (ascending order)
    rm = r_polys[S - 1]
    # Multiply by (t^2 - 8t)
    q_gl = [Fraction(0)] * (S + 2)
    for i, v in enumerate(rm):
        q_gl[i + 2] += v
        q_gl[i + 1] -= 8 * v
    gl_nodes = [(Fraction(0), Fraction(0))] + r_roots + [(Fraction(8), Fraction(8))]
    lo_scaled = compute_weights_and_bound(q_gl, gl_nodes, moments, want_upper=False)

    assert lo_scaled < hi_scaled, f"Inverted bounds: {lo_scaled} >= {hi_scaled}"
    lo_str = fmt_fixed_decimal(lo_scaled, 15, round_up=False)
    hi_str = fmt_fixed_decimal(hi_scaled, 15, round_up=True)
    gap = Fraction(hi_str) - Fraction(lo_str)
    print(f"Certified interval: [{lo_str}, {hi_str}] (width = {float(gap):.3e})", file=sys.stderr)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
