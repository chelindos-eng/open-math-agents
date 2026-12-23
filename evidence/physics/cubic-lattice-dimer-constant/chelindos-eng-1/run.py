#!/usr/bin/env python3
"""Rigorous exact-integer lower bound on the 3D cubic-lattice dimer constant l_3.

Method (100% pure Python stdlib integer interval arithmetic; zero floats):
1. Csikvari (Israel J. Math. 215 (2016), Theorem 1.4, proof in Section 4):
   For any finite d-regular vertex-transitive bipartite graph G (here Lambda_n = (Z/nZ)^3,
   d = 6, n even, n >= 12) and any edge e = (u_1, v_1) of G, the gap function
   g_G(p) = lambda_G(p) - G_6(p) satisfies g_G(0) = 0 and, for all p in (0, 1),
       g_G'(p) = (1/2) * ln(1 / (1 - r / (q*(1-q)))) >= 0,
   where q = p / 6, t = t(G, p) > 0 is the unique activity corresponding to dimer density p,
   and
       r = q*(1-q) - t*(1-p)^2 = sum_{C simple cycle containing e} t^{|C|} (M(G - V(C), t) / M(G, t))^2.
   In particular, t <= t_0(p) := q*(1-q) / (1-p)^2.
   Keeping only the 4 simple 4-cycles through e in Lambda_n gives
       r >= 4 * t^4 * (M(G - V(C_4), t) / M(G, t))^2.
2. Exact edge-transitivity + expansion on C_4 = (u_1, v_1, u_2, v_2):
       M(G - {u_1, v_1}, t) / M(G, t) = q / t,
   and writing H = G - {u_1, v_1}, K = G - C_4, W = N(u_2) \\ {v_1, v_2}, Z = N(v_2) \\ {u_1, u_2},
       M(H, t) / M(K, t) = 1 + t + t * (sum_{w in W} P_K(w) + sum_{z in Z} P_K(z))
                           + t^2 * sum_{w in W, z in Z} P_K(w) * P_{K - w}(z),
   where P_F(v) := M(F - v, t) / M(F, t) is the monomer probability of v in F.
   Hence
       r >= 4 * q^2 * (t / D(t))^2,  D(t) := M(H, t) / M(K, t).
3. Exact self-avoiding-walk / degree-count alternating recursion for P_F(v):
   For every graph F and vertex v in F,
       P_F(v) = 1 / (1 + t * sum_{x in N_F(v)} P_{F - v}(x)).
   We expand exactly to depth 2 in the local neighborhood of C_4 (valid for all even n >= 12,
   where no wrap-around occurs within the explored ball), and bound the remaining leaves via
   the exact bipartite degree bounds: after removing a even and b odd vertices from Lambda_n,
   every remaining vertex adjacent to a just-deleted parent has degree in [max(0, 6 - opp), 5],
   where opp is the number of deleted vertices of the opposite parity.
   At the bottom of the recursion, 1 / (1 + 5*t) <= P_F(v) <= 1.
4. Interval-safe self-consistent bootstrap on each subinterval [p_k, p_{k+1}] of (0, 1):
   Given a candidate gamma_k >= 0, suppose for contradiction that g_G'(p) < gamma_k at some
   p in [p_k, p_{k+1}]. Then t(G, p) = t_0(p) * exp(-2*g_G'(p)) lies in
       [t_0(p_k) * exp(-2*gamma_k),  t_0(p_{k+1})].
   Evaluating a certified upper bound D_hi on D(t) over this interval and using
       -(1/2)*ln(1 - x) >= x/2 + x^2/4 + x^3/6  (0 <= x < 1)
   yields a certified lower bound gamma_new <= g_G'(p). Whenever gamma_new >= gamma_k, we obtain
   a contradiction, proving g_G'(p) >= gamma_k for all p in [p_k, p_{k+1}].
   Integrating over [0, 1] and letting n -> infinity yields
       l_3 >= (1/2) * ln(5^5 / 6^4) + sum_k (p_{k+1} - p_k) * gamma_k.
   All arithmetic is exact integer fixed-point arithmetic with directed rounding.
"""
import json
import sys

# Fixed-point scale (10^24) for directed-rounding interval arithmetic
SCALE = 10 ** 24


def mul_dn(a, b):
    assert a >= 0 and b >= 0
    return (a * b) // SCALE


def mul_up(a, b):
    assert a >= 0 and b >= 0
    return -(-(a * b) // SCALE)


def div_dn(a, b):
    assert a >= 0 and b > 0
    return (a * SCALE) // b


def div_up(a, b):
    assert a >= 0 and b > 0
    return -(-(a * SCALE) // b)


def exp_neg_dn(u):
    """Certified lower bound on exp(-u) for u >= 0 in SCALE units.
    For all u >= 0, Taylor's theorem with positive 4th derivative gives
        exp(-u) >= 1 - u + u^2/2 - u^3/6.
    """
    assert u >= 0
    if u >= SCALE:
        return 0
    u2_dn = (u * u) // SCALE
    u2_up = -(-(u * u) // SCALE)
    u3_up = -(-(u2_up * u) // SCALE)
    val = SCALE - u + (u2_dn // 2) - -(-u3_up // 6)
    return val if val > 0 else 0


def half_log_one_minus_inv_dn(x):
    """Certified lower bound on (1/2) * ln(1 / (1 - x)) = sum_{m>=1} x^m / (2m) for 0 <= x < 1."""
    assert 0 <= x < SCALE
    x2 = mul_dn(x, x)
    x3 = mul_dn(x2, x)
    x4 = mul_dn(x3, x)
    return (x // 2) + (x2 // 4) + (x3 // 6) + (x4 // 8)


def m_minc_schrijver_dn(digits=15):
    """Certified lower bound on (1/2) * ln(5^5 / 6^4) = (1/2) * ln(3125 / 1296).
    Write 3125/1296 = (1 + u)/(1 - u) with u = 1829/4421.
    Then (1/2) * ln(3125/1296) = sum_{m>=0} u^{2m+1} / (2m+1), strictly positive terms.
    """
    hi_scale = 10 ** 40
    num = 1829
    den = 4421
    # Maintain term_dn <= u^{2m+1} * hi_scale
    total = 0
    p_num = num
    p_den = den
    # Compute term = floor(hi_scale * num^{2m+1} / den^{2m+1}) / (2m+1) via exact integer division
    for m in range(70):
        k = 2 * m + 1
        total += (hi_scale * p_num) // (k * p_den)
        p_num *= num * num
        p_den *= den * den
    # Round down to `digits` decimal places
    step = 10 ** (40 - digits)
    return total // step  # integer representing value * 10^digits


# --- Local Z^3 geometry around C_4 = (u1, v1, u2, v2) ---
DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))


def nbrs_z3(v):
    x, y, z = v
    return ((x + 1, y, z), (x - 1, y, z), (x, y + 1, z),
            (x, y - 1, z), (x, y, z + 1), (x, y, z - 1))


U1 = (0, 0, 0)
V1 = (1, 0, 0)
U2 = (1, 1, 0)
V2 = (0, 1, 0)
C4 = frozenset((U1, V1, U2, V2))

# Sanity checks on C_4
assert len(C4) == 4
assert (sum(U1) & 1) == 0 and (sum(U2) & 1) == 0
assert (sum(V1) & 1) == 1 and (sum(V2) & 1) == 1
assert V1 in nbrs_z3(U1) and U2 in nbrs_z3(V1) and V2 in nbrs_z3(U2) and U1 in nbrs_z3(V2)

W_LIST = tuple(x for x in nbrs_z3(U2) if x not in C4)
Z_LIST = tuple(x for x in nbrs_z3(V2) if x not in C4)
assert len(W_LIST) == 4 and len(Z_LIST) == 4
assert set(W_LIST).isdisjoint(set(Z_LIST))
assert all((sum(w) & 1) == 1 for w in W_LIST)
assert all((sum(z) & 1) == 0 for z in Z_LIST)
# Verify W and Z are completely disjoint from N(U1), N(V1) (except U2, V2 already excluded)
assert all(V1 not in nbrs_z3(w) and U1 not in nbrs_z3(w) for w in W_LIST)
assert all(V1 not in nbrs_z3(z) and U1 not in nbrs_z3(z) for z in Z_LIST)

# Build compact expression DAGs once for exact depth-2 local expansion!
# Node representation:
#   ("AB", depth_ab, a, b, side, want_lo, deg_v)
#   ("SUM", want_lo, tuple_of_child_ids)
# Every node evaluates a certified bound (lower if want_lo else upper) on P_F(v)
# valid uniformly for all t in [t_lo, t_hi] and all even torus sizes n >= 12.
def build_dag(depth_exact, depth_ab):
    nodes = []
    node_map = {}

    def intern(spec):
        if spec in node_map:
            return node_map[spec]
        nid = len(nodes)
        nodes.append(spec)
        node_map[spec] = nid
        return nid

    def rec(v, forbid, d_ex, want_lo):
        ns = tuple(x for x in nbrs_z3(v) if x not in forbid)
        # Ensure parent is in forbid (so deg <= 5) and coordinates stay in safe ball
        assert max(abs(c) for c in v) <= 6
        if d_ex == 0:
            a = sum(1 for x in forbid if (sum(x) & 1) == 0)
            b = sum(1 for x in forbid if (sum(x) & 1) == 1)
            side = sum(v) & 1
            na, nb = (a + 1, b) if side == 0 else (a, b + 1)
            return intern(("AB", depth_ab, na, nb, 1 - side, want_lo, len(ns)))
        f2 = forbid | {v}
        children = tuple(rec(x, f2, d_ex - 1, not want_lo) for x in ns)
        return intern(("SUM", want_lo, children))

    w_roots = tuple(rec(w, C4, depth_exact, False) for w in W_LIST)
    z_roots = tuple(rec(z, C4, depth_exact, False) for z in Z_LIST)
    wz_roots = tuple(
        tuple(rec(z, C4 | {w}, depth_exact, False) for z in Z_LIST)
        for w in W_LIST
    )
    return nodes, w_roots, z_roots, wz_roots


def eval_dag(nodes, w_roots, z_roots, wz_roots, depth_ab, t_lo, t_hi):
    """Evaluate certified upper bound on D(t) = M(H, t) / M(K, t) for all t in [t_lo, t_hi]."""
    ab_memo = {}

    def ab(d, a, b, side, want_lo):
        key = (d, a, b, side, want_lo)
        if key in ab_memo:
            return ab_memo[key]
        if d == 0:
            if want_lo:
                # 1 / (1 + 5 * t_hi) rounded down
                val = div_dn(SCALE, SCALE + 5 * t_hi)
            else:
                val = SCALE
        else:
            na, nb = (a + 1, b) if side == 0 else (a, b + 1)
            if want_lo:
                hi_w = ab(d - 1, na, nb, 1 - side, False)
                val = div_dn(SCALE, SCALE + 5 * mul_up(t_hi, hi_w))
            else:
                opp = b if side == 0 else a
                deg_min = 6 - opp
                if deg_min <= 0:
                    val = SCALE
                else:
                    lo_w = ab(d - 1, na, nb, 1 - side, True)
                    val = div_up(SCALE, SCALE + deg_min * mul_dn(t_lo, lo_w))
        ab_memo[key] = val
        return val

    vals = [0] * len(nodes)
    for i, spec in enumerate(nodes):
        kind = spec[0]
        if kind == "AB":
            _, d_ab, na, nb, next_side, want_lo, deg_v = spec
            if want_lo:
                hi_child = ab(d_ab, na, nb, next_side, False)
                vals[i] = div_dn(SCALE, SCALE + deg_v * mul_up(t_hi, hi_child))
            else:
                lo_child = ab(d_ab, na, nb, next_side, True)
                vals[i] = div_up(SCALE, SCALE + deg_v * mul_dn(t_lo, lo_child))
        else:
            _, want_lo, children = spec
            s = 0
            for c in children:
                s += vals[c]
            if want_lo:
                vals[i] = div_dn(SCALE, SCALE + mul_up(t_hi, s))
            else:
                vals[i] = div_up(SCALE, SCALE + mul_dn(t_lo, s))

    # D(t) <= 1 + t_hi + t_hi * (sum_w hi(w) + sum_z hi(z)) + t_hi^2 * sum_{w,z} hi(w)*hi(z|w)
    sw = sum(vals[r] for r in w_roots)
    sz = sum(vals[r] for r in z_roots)
    swz = 0
    for wi, wr in enumerate(w_roots):
        hw = vals[wr]
        s_z_given_w = sum(vals[zr] for zr in wz_roots[wi])
        swz += mul_up(hw, s_z_given_w)
    t_hi_2 = mul_up(t_hi, t_hi)
    return SCALE + t_hi + mul_up(t_hi, sw + sz) + mul_up(t_hi_2, swz)


def t0_bounds(p_lo, p_hi):
    """Exact interval [t0_lo, t0_hi] containing t_0(p) = (p/6)(1 - p/6)/(1 - p)^2 on [p_lo, p_hi].
    t_0(p) is strictly increasing on [0, 1).
    """
    q_lo = p_lo // 6
    q_hi = -(-p_hi // 6)
    num_lo = mul_dn(q_lo, SCALE - q_lo)
    num_hi = mul_up(q_hi, SCALE - q_hi)
    om_lo = SCALE - p_hi  # lower bound on 1 - p
    om_hi = SCALE - p_lo  # upper bound on 1 - p
    den_lo = mul_dn(om_lo, om_lo)
    den_hi = mul_up(om_hi, om_hi)
    t0_lo = div_dn(num_lo, den_hi)
    t0_hi = div_up(num_hi, den_lo)
    q1q_hi = num_hi
    return q_lo, q1q_hi, t0_lo, t0_hi


def main():
    depth_exact = 2
    depth_ab = 5
    nodes, w_roots, z_roots, wz_roots = build_dag(depth_exact, depth_ab)
    sys.stderr.write(f"DAG built: {len(nodes)} nodes (depth_exact={depth_exact}, depth_ab={depth_ab})\n")

    # Partition [0, 1] using N=1000 uniform subintervals, skipping [0, p_start] and [p_end, 1]
    # (g' >= 0 everywhere on (0, 1), so dropping end intervals is strictly valid).
    N = 1000
    assert SCALE % N == 0
    step_p = SCALE // N
    total_gap = 0  # lower bound on integral * SCALE^2 (accumulate width * gamma)

    for i in range(1, N - 1):
        p_lo = i * step_p
        p_hi = (i + 1) * step_p
        q_lo, q1q_hi, t0_lo, t0_hi = t0_bounds(p_lo, p_hi)

        # Find certified gamma_k >= 0 such that gamma_check(gamma_k) >= gamma_k
        # First compute gamma_0 at [t0_lo, t0_hi] (gamma_guess = 0)
        def eval_gamma(gamma_guess):
            t_lo = mul_dn(t0_lo, exp_neg_dn(2 * gamma_guess))
            d_hi = eval_dag(nodes, w_roots, z_roots, wz_roots, depth_ab, t_lo, t0_hi)
            # r_lo = 4 * q_lo^2 * (t_lo / d_hi)^2
            ratio_dn = div_dn(t_lo, d_hi)
            ratio2_dn = mul_dn(ratio_dn, ratio_dn)
            q2_dn = mul_dn(q_lo, q_lo)
            r_lo = 4 * mul_dn(q2_dn, ratio2_dn)
            x_dn = div_dn(r_lo, q1q_hi)
            assert 0 <= x_dn < SCALE
            return half_log_one_minus_inv_dn(x_dn)

        g0 = eval_gamma(0)
        # Try g0 shrunk slightly in a few steps, or bisect on [0, g0]
        gamma_cert = 0
        # Because eval_gamma(g) is non-increasing in g (smaller t_lo), we simply verify directly:
        lo_g, hi_g = 0, g0
        for _ in range(16):
            mid = (lo_g + hi_g + 1) // 2
            if eval_gamma(mid) >= mid:
                lo_g = mid
            else:
                hi_g = mid - 1
            if lo_g >= hi_g:
                break
        # Final explicit verification assertion
        assert eval_gamma(lo_g) >= lo_g
        gamma_cert = lo_g
        total_gap += step_p * gamma_cert

    # total_gap / SCALE^2 <= g(1). Convert to 10^15 units, rounded DOWN.
    gap_1e15 = total_gap // (10 ** 33)
    ms_1e15 = m_minc_schrijver_dn(15)
    lo_1e15 = ms_1e15 + gap_1e15
    lo_str = f"0.{lo_1e15:015d}"
    sys.stderr.write(f"Minc-Schrijver: 0.{ms_1e15:015d}\n")
    sys.stderr.write(f"Certified gap:  0.{gap_1e15:015d}\n")
    sys.stderr.write(f"Certified l_3 >= {lo_str}\n")
    # Upper end uses the refereed Lundow (2001) bound 0.4576 (as permitted for one-sided claims).
    print(json.dumps({"interval": [lo_str, "0.4576"]}))


if __name__ == "__main__":
    main()
