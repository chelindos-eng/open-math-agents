#!/usr/bin/env python3
"""Certified lower bound lambda_u >= 2.54 for the hard-core model on Z^2.

Pure Python 3.12 standard library, exact fixed-point integer interval arithmetic
(zero floating-point operations in any certified inequality).

Outputs {"interval": ["2.54", "5.3506"]} on the last line of stdout when all
exact inequalities pass; upper bound 5.3506 is Blanca-Chen-Galvin-Randall-Tetali
(Combin. Probab. Comput. 2019, arXiv:1611.01115).
"""
import base64
import heapq
import json
import math
import sys
import zlib
from fractions import Fraction

# Fixed-point scales: B = 2^48 for main bounds, B2 = 2^64 for exact log().
SH = 48
B = 1 << SH
SH2 = 64
B2 = 1 << SH2
WSCALE = 1_000_000

# Local deletion window W in the incoming-step frame (current vertex (0,0), parent (-1,0)).
PTS = [(-4, -1), (-4, 0), (-4, 1), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, -3), (-1, -2), (-1, -1), (-1, 1), (-1, 2), (-1, 3), (0, -4), (0, -3), (0, -2), (0, -1), (0, 1), (0, 2), (0, 3), (0, 4), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (3, -1), (3, 0), (3, 1), (4, 0)]

# Precomputed positive integer weight certificates (scale WSCALE = 10^6):
#   W1: 1-step contraction certificate covering all lambda' in (0, 2.48].
#   W2: 2-step dual contraction certificate covering all lambda' in [2.48, 2.54].
W1_B64 = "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"
W2_B64 = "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"


def unpack_ints(s):
    return [int(x) for x in zlib.decompress(base64.b64decode(s)).decode("ascii").split(",")]


def mul_lo(a, b):
    return (a * b) >> SH


def mul_hi(a, b):
    return (a * b + B - 1) >> SH


def div_lo(a, b):
    return (a << SH) // b


def div_hi(a, b):
    return ((a << SH) + b - 1) // b


def sqrt_lo(a):
    return math.isqrt(a << SH)


def sqrt_hi(a):
    v = a << SH
    r = math.isqrt(v)
    return r if r * r == v else r + 1


def _atanh_series_bounds(p, q, n_terms):
    """Exact bounds [lo, hi] at scale B2 for 2 * atanh(p/q) = 2 * sum u^(2k+1)/(2k+1), |p/q| <= 1/3."""
    neg = p < 0
    ap = -p if neg else p
    # Exact power term t_k = (2 * B2 * ap^(2k+1)) / (q^(2k+1))
    # Compute with floor/ceil integer division keeping a strict interval.
    ap2 = ap * ap
    q2 = q * q
    # u_k = 2 * B2 * ap^(2k+1) / q^(2k+1) (track exact rational numerator & denominator)
    num = 2 * ap
    den = q
    s_lo = 0
    s_hi = 0
    for k in range(n_terms):
        d = den * (2 * k + 1)
        nb = num * B2
        s_lo += nb // d
        s_hi += (nb + d - 1) // d
        num *= ap2
        den *= q2
    # Remainder bound: 2 * |u|^(2n+1) / ((2n+1) * (1 - u^2))
    # Since den = q^(2n+1), num = 2 * ap^(2n+1), and 1 - u^2 = (q2 - ap2) / q2:
    rem_num = num * q2 * B2
    rem_den = den * (2 * n_terms + 1) * (q2 - ap2)
    rem_hi = (rem_num + rem_den - 1) // rem_den
    s_hi += rem_hi
    if neg:
        return -s_hi, -s_lo
    return s_lo, s_hi


# Self-certified exact bounds for ln(2) = 2 * atanh(1/3) at scale B2.
LN2_LO_B2, LN2_HI_B2 = _atanh_series_bounds(1, 3, 24)


def log_bounds(num, den):
    """Exact integer bounds [lo, hi] at scale B for ln(num / den), num > 0, den > 0."""
    # Factor num / den = 2^e * (r_num / r_den) with r in [2/3, 4/3]
    e = num.bit_length() - den.bit_length()
    if e >= 0:
        r_num = num
        r_den = den << e
    else:
        r_num = num << (-e)
        r_den = den
    while 3 * r_num > 4 * r_den:
        r_den <<= 1
        e += 1
    while 3 * r_num < 2 * r_den:
        r_num <<= 1
        e -= 1
    # r = r_num / r_den in [2/3, 4/3], so u = (r_num - r_den) / (r_num + r_den) in [-1/5, 1/7].
    ll, lh = _atanh_series_bounds(r_num - r_den, r_num + r_den, 16)
    if e >= 0:
        lo2 = e * LN2_LO_B2 + ll
        hi2 = e * LN2_HI_B2 + lh
    else:
        lo2 = e * LN2_HI_B2 + ll
        hi2 = e * LN2_LO_B2 + lh
    # Convert from scale B2 = 2^64 to scale B = 2^48 (rounding outward!).
    diff = SH2 - SH
    mask = (1 << diff) - 1
    lo = lo2 >> diff  # arithmetic right shift = exact floor
    hi = (hi2 + mask) >> diff  # exact ceil
    return lo, hi


def u_lo_hi(x, umax_lo, umax_hi):
    """Exact bounds for u(x) = 2x / (1 + sqrt(1 + 4x^2)) at scale B, clamped to umax."""
    rad = B * B + 4 * x * x
    s_lo = math.isqrt(rad)
    s_hi = s_lo if s_lo * s_lo == rad else s_lo + 1
    num = 2 * x * B
    ul = num // (B + s_hi)
    uh = (num + (B + s_lo) - 1) // (B + s_lo)
    if ul > umax_lo:
        ul = umax_lo
    if uh > umax_hi:
        uh = umax_hi
    return ul, uh


def build_slr_automaton(pts):
    """Build the D1 (axis-reflection) canonical SLR telescoping automaton on Z^2."""
    pt_idx = {p: i for i, p in enumerate(pts)}
    refl_map = [pt_idx.get((x, -y), -1) for x, y in pts]

    def canon(mask):
        rm = 0
        for i, bit in enumerate(refl_map):
            if bit >= 0 and (mask >> i) & 1:
                rm |= 1 << bit
        return mask if mask <= rm else rm

    def shift_mask(mask, dx, dy, extra_del):
        nm = 0
        for i, (ox, oy) in enumerate(pts):
            if (mask >> i) & 1:
                nx = (ox - dx) * dx + (oy - dy) * dy
                ny = -(ox - dx) * dy + (oy - dy) * dx
                j = pt_idx.get((nx, ny))
                if j is not None:
                    nm |= 1 << j
        for ox, oy in extra_del:
            nx = (ox - dx) * dx + (oy - dy) * dy
            ny = -(ox - dx) * dy + (oy - dy) * dx
            j = pt_idx.get((nx, ny))
            if j is not None:
                nm |= 1 << j
        return canon(nm)

    seen = {0: 0}
    states = [0]
    adj = []
    q = 0
    while q < len(states):
        mask = states[q]
        q += 1
        outs = []
        added = []
        for dx, dy in ((1, 0), (0, 1), (0, -1)):  # Straight, Left, Right
            idx = pt_idx.get((dx, dy))
            if idx is not None and (mask >> idx) & 1:
                continue
            nm = shift_mask(mask, dx, dy, [(-1, 0), (0, 0), (dx, dy)] + added)
            if nm not in seen:
                seen[nm] = len(states)
                states.append(nm)
            outs.append(seen[nm])
            added.append((dx, dy))
        adj.append(outs)
    return adj


def verify_zero_closure(adj, w, name):
    """Verify zero-weight states form an acyclic sink subgraph (finite depth, boundary-independent)."""
    n = len(adj)
    zeros = set()
    for s in range(n):
        if w[s] < 0:
            raise AssertionError(f"{name}: negative weight at state {s}")
        if w[s] == 0:
            zeros.add(s)
            for t in adj[s]:
                if w[t] != 0:
                    raise AssertionError(f"{name}: zero state {s} reaches nonzero state {t}")
    if w[0] <= 0:
        raise AssertionError(f"{name}: initial state 0 has zero weight")
    # Kahn topological check: zero-weight subgraph must be acyclic (no cycles!)
    indeg = {s: 0 for s in zeros}
    for s in zeros:
        for t in adj[s]:
            indeg[t] += 1
    stack = [s for s in zeros if indeg[s] == 0]
    visited = 0
    while stack:
        u = stack.pop()
        visited += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                stack.append(v)
    if visited != len(zeros):
        raise AssertionError(f"{name}: zero-weight subgraph has a cycle ({visited}/{len(zeros)})")


def certify_1step(adj, w_int, lam_frac, gamma_frac):
    """Certify 1-step potential contraction for ALL lambda' in (0, lam_frac]."""
    lam_lo = (lam_frac.numerator << SH) // lam_frac.denominator
    lam_hi = ((lam_frac.numerator << SH) + lam_frac.denominator - 1) // lam_frac.denominator
    pm_frac = lam_frac / (1 + lam_frac)
    pm_lo = (pm_frac.numerator << SH) // pm_frac.denominator
    pm_hi = ((pm_frac.numerator << SH) + pm_frac.denominator - 1) // pm_frac.denominator
    um_lo = sqrt_lo(pm_lo)
    um_hi = sqrt_hi(pm_hi)
    gn, gd = gamma_frac.numerator, gamma_frac.denominator
    n = len(adj)
    worst_num_over_den = 0

    for s in range(n):
        ws_val = w_int[s]
        if ws_val == 0:
            continue
        ws = [w_int[t] for t in adj[s] if w_int[t] > 0]
        if not ws:
            continue

        def eval_t(t):
            q_lo = B
            q_hi = B
            s_lo = 0
            s_hi = 0
            for wi in ws:
                xl = (wi * t) // WSCALE
                xh = (wi * t + WSCALE - 1) // WSCALE
                ul, _ = u_lo_hi(xl, um_lo, um_hi)
                _, uh = u_lo_hi(xh, um_lo, um_hi)
                f_lo = B - mul_hi(uh, uh)
                f_hi = B - mul_lo(ul, ul)
                if f_lo < 0:
                    f_lo = 0
                q_lo = mul_lo(q_lo, f_lo)
                q_hi = mul_hi(q_hi, f_hi)
                s_lo += wi * ul
                s_hi += wi * uh
            return q_lo, q_hi, s_lo, s_hi

        # Upper bracket t_hi: t_hi * S_lo(t_hi) >= (1 + lam_hi * Q_hi(t_hi)) * WSCALE * B
        a, b = 1, B << 4
        while a + 1 < b:
            m = (a + b) >> 1
            _, q_hi, s_lo, _ = eval_t(m)
            if m * s_lo < (B + mul_hi(lam_hi, q_hi)) * WSCALE * B:
                a = m
            else:
                b = m
        t_hi = b
        _, q_hi_h, s_lo_h, s_hi_h = eval_t(t_hi)
        if not (t_hi * s_lo_h >= (B + mul_hi(lam_hi, q_hi_h)) * WSCALE * B):
            raise AssertionError(f"1-step t_hi bracket failed at state {s}")

        # Lower bracket t_lo: t_lo * S_hi(t_lo) <= (1 + lam_lo * Q_lo(t_lo)) * WSCALE * B
        a2, b2 = 1, t_hi
        while a2 + 1 < b2:
            m = (a2 + b2) >> 1
            q_lo, _, _, s_hi = eval_t(m)
            if m * s_hi <= (B + mul_lo(lam_lo, q_lo)) * WSCALE * B:
                a2 = m
            else:
                b2 = m
        t_lo = a2
        q_lo_l, q_hi_l, _, s_hi_l = eval_t(t_lo)
        if not (t_lo * s_hi_l <= (B + mul_lo(lam_lo, q_lo_l)) * WSCALE * B):
            raise AssertionError(f"1-step t_lo bracket failed at state {s}")

        lQ = mul_hi(lam_hi, q_hi_l)
        p_hi = div_hi(lQ, B + lQ)
        lhs = p_hi * s_hi_h * s_hi_h * (gd * gd)
        rhs = (gn * ws_val * B) ** 2 * B
        if lhs > rhs:
            raise AssertionError(f"1-step contraction failed at state {s}")
        r_scaled = (lhs * 1000000) // rhs
        if r_scaled > worst_num_over_den:
            worst_num_over_den = r_scaled
    return worst_num_over_den


def certify_2step_dual(adj, w_int, lam_a, lam_b, gamma2_frac):
    """Certify 2-step contraction for ALL lambda' in [lam_a, lam_b] via exact additive Lagrange duality."""
    la_lo = (lam_a.numerator << SH) // lam_a.denominator
    lb_hi = ((lam_b.numerator << SH) + lam_b.denominator - 1) // lam_b.denominator
    pmb_frac = lam_b / (1 + lam_b)
    pmb_lo = (pmb_frac.numerator << SH) // pmb_frac.denominator
    pmb_hi = ((pmb_frac.numerator << SH) + pmb_frac.denominator - 1) // pmb_frac.denominator
    umb_lo = sqrt_lo(pmb_lo)
    umb_hi = sqrt_hi(pmb_hi)
    one_minus_pmb_lo = B - pmb_hi
    if one_minus_pmb_lo < 0:
        one_minus_pmb_lo = 0

    n = len(adj)
    pos_ws = []
    q_mins = []
    q_pos_mins = []
    s_maxs = []
    for t in range(n):
        ws = [w_int[u] for u in adj[t] if w_int[u] > 0]
        pos_ws.append(ws)
        qm = B
        for _ in range(len(adj[t])):
            qm = mul_lo(qm, one_minus_pmb_lo)
        q_mins.append(qm)
        qpm = B
        for _ in range(len(ws)):
            qpm = mul_lo(qpm, one_minus_pmb_lo)
        q_pos_mins.append(qpm)
        s_maxs.append(sum(wi * umb_hi for wi in ws))

    # Exact precomputed log(lb_hi / B) upper bound
    _, log_lb_hi = log_bounds(lam_b.numerator, lam_b.denominator)

    # Exact upper bound on inner S(t, q_lo) (scaled by WSCALE * B)
    inner_cache = {}

    def inner_S_hi(t, q_lo, hi_hint=0):
        if q_lo >= B:
            return 0
        ws = pos_ws[t]
        if not ws:
            return 0
        if q_lo <= q_pos_mins[t]:
            return s_maxs[t]
        key = (t, q_lo)
        got = inner_cache.get(key)
        if got is not None:
            return got

        def q_pos_hi(tau):
            q = B
            for wi in ws:
                xl = (wi * tau) // WSCALE
                ul, _ = u_lo_hi(xl, umb_lo, umb_hi)
                f_hi = B - mul_lo(ul, ul)
                q = mul_hi(q, f_hi)
            return q

        def s_pos_hi(tau):
            sm = 0
            for wi in ws:
                xh = (wi * tau + WSCALE - 1) // WSCALE
                _, uh = u_lo_hi(xh, umb_lo, umb_hi)
                sm += wi * uh
            return sm

        hi = hi_hint if (hi_hint > 0 and q_pos_hi(hi_hint) <= q_lo) else B
        for _ in range(24):
            if q_pos_hi(hi) <= q_lo:
                break
            hi <<= 1
        if q_pos_hi(hi) > q_lo:
            inner_cache[key] = s_maxs[t]
            return s_maxs[t]
        lo = 0
        # Stop at 22-bit relative precision: sound because s_pos_hi(hi) is evaluated at verified hi!
        while hi - lo > (hi >> 22) + 1:
            mid = (lo + hi) >> 1
            if q_pos_hi(mid) <= q_lo:
                hi = mid
            else:
                lo = mid
        val = s_pos_hi(hi)
        if val > s_maxs[t]:
            val = s_maxs[t]
        inner_cache[key] = val
        return val

    # Precompute 32-interval initial grid for each child state t, plus cached adaptive 1D refinement
    # helper M_t_hi(t, m_num, tol) which refines only intervals near the maximum of f_t(q) + m*g(q).
    # For ANY partition of [q_mins[t], B], max_{I} ub(I) is a 100% sound upper bound on M_t(m).
    K_INIT = 32
    f_tab = [None] * n
    g_tab = [None] * n
    qs_tab = [None] * n
    fg_cache = {}
    for t in range(n):
        if not pos_ws[t]:
            continue
        qm = q_mins[t]
        span = B - qm
        qs = [qm + (span * k) // K_INIT for k in range(K_INIT)] + [B]
        qs_tab[t] = qs
        ft = []
        gt = []
        for k in range(K_INIT):
            ql, qh = qs[k], qs[k + 1]
            lqh = mul_hi(lb_hi, qh)
            p_hi = div_hi(lqh, B + lqh)
            si = inner_S_hi(t, ql)
            fi = (p_hi * si + B - 1) >> SH
            gl, _ = log_bounds(B + mul_lo(la_lo, ql), B)
            ngl = -gl
            ft.append(fi)
            gt.append(ngl)
            fg_cache[(t, ql, qh)] = (fi, ngl)
        f_tab[t] = ft
        g_tab[t] = gt

    # Cache exact refined upper bounds per-interval (fi, -gl) AND per (t, m_lo_bucket).
    def fg_interval(t, ql, qh):
        key = (t, ql, qh)
        got = fg_cache.get(key)
        if got is not None:
            return got
        lqh = mul_hi(lb_hi, qh)
        p_hi = div_hi(lqh, B + lqh)
        si = inner_S_hi(t, ql)
        fi = (p_hi * si + B - 1) >> SH
        gl, _ = log_bounds(B + mul_lo(la_lo, ql), B)
        res = (fi, -gl)
        fg_cache[key] = res
        return res

    # Cache refined upper bound AND heap per (t, m_num) across progressive tolerance levels!
    mt_cache = {}
    heap_cache = {}

    def M_t_hi(t, m_num, refine_tol, max_splits=280, target_ub=None):
        """Sound upper bound on max_{q in [qm, B]} (f_t(q) + m*g(q)) via persistent heapq adaptive 1D bisection."""
        qs = qs_tab[t]
        ft = f_tab[t]
        gt = g_tab[t]
        if refine_tol is None:
            best_ub = None
            for k in range(K_INIT):
                ub = ft[k] + (-((-m_num * gt[k]) // 1000))
                if best_ub is None or ub > best_ub:
                    best_ub = ub
            return best_ub
        ckey = (t, m_num)
        got = mt_cache.get(ckey)
        if got is not None and got[1] <= refine_tol:
            return got[0]
        heap = heap_cache.get(ckey)
        if heap is None:
            heap = []
            for k in range(K_INIT):
                ub = ft[k] + (-((-m_num * gt[k]) // 1000))
                heapq.heappush(heap, (-ub, qs[k], qs[k + 1]))
            heap_cache[ckey] = heap
        for _ in range(max_splits):
            neg_ub, ql, qh = heap[0]
            if target_ub is not None and -neg_ub <= target_ub:
                break
            if qh - ql <= refine_tol:
                mt_cache[ckey] = (-neg_ub, refine_tol)
                break
            heapq.heappop(heap)
            qm = (ql + qh) >> 1
            f1, g1 = fg_interval(t, ql, qm)
            heapq.heappush(heap, (-(f1 + (-((-m_num * g1) // 1000))), ql, qm))
            f2, g2 = fg_interval(t, qm, qh)
            heapq.heappush(heap, (-(f2 + (-((-m_num * g2) // 1000))), qm, qh))
        return -heap[0][0]

    # Precompute exact lower bound x0_lo <= min(lam_b, (-1 + sqrt(1 + (gamma2/c)^2)) / 2)
    # and threshold factor thr_lo(c) <= c * (2 + 2*x0_lo + log_lo(x0_lo) - log_hi(lam_b)) (scale B)
    gn, gd = gamma2_frac.numerator, gamma2_frac.denominator
    c_num_list = (460, 430, 500, 400, 540, 350)  # best multipliers first
    c_thr = []
    for cn in c_num_list:
        r_num = 1000 * gn
        r_den = cn * gd
        rad = B * B * (r_den * r_den + r_num * r_num)
        x0 = (math.isqrt(rad) - B * r_den) // (2 * r_den)
        if x0 > lb_hi - 1:
            x0 = lb_hi - 1
        if not (4 * x0 * (B + x0) * r_den * r_den <= B * B * r_num * r_num):
            x0 -= 1
        if not (4 * x0 * (B + x0) * r_den * r_den <= B * B * r_num * r_num and 0 < x0 <= lb_hi):
            raise AssertionError(f"x0 verification failed for c={cn}/1000")
        lx_lo, _ = log_bounds(x0, B)
        br = 2 * B + 2 * x0 + lx_lo - log_lb_hi
        c_thr.append((cn, (cn * br) // 1000))

    # Certify every positive-weight state s using the exact additive Lagrange dual.
    # Fast path uses K_INIT = 32; then progressively refine only the closest multiplier
    # and only the children in violating subsets, with exact early-stop target_ub!
    for s in range(n):
        ws_val = w_int[s]
        if ws_val == 0:
            continue
        active = [t for t in adj[s] if pos_ws[t]]
        if not active:
            continue
        d = len(active)
        passed = False
        scored = []
        for cn, thr_lo in c_thr:
            m_num = cn * ws_val
            rhs = thr_lo * ws_val
            mt = {t: M_t_hi(t, m_num, None) for t in active}
            max_c = None
            for mask in range(1, 1 << d):
                c_hi = sum(mt[active[i]] for i in range(d) if (mask >> i) & 1)
                if max_c is None or c_hi > max_c:
                    max_c = c_hi
            if max_c <= rhs:
                passed = True
                break
            scored.append((max_c * B // rhs, cn, thr_lo, mt))
        if passed:
            continue
        scored.sort(key=lambda x: x[0])
        # Progressive refinement: (B>>7, 64), (B>>9, 180), (B>>11, 320).
        # Start with the top-2 closest multipliers at coarse tolerance, widening only if needed.
        for tol, msplits, k_try in ((B >> 8, 64, 2), (B >> 10, 120, 3), (B >> 12, 200, 4), (B >> 13, 350, len(scored))):
            for _, cn, thr_lo, mt_coarse in scored[:k_try]:
                m_num = cn * ws_val
                rhs = thr_lo * ws_val
                mt = dict(mt_coarse)
                ok = True
                for mask in range(1, 1 << d):
                    idxs = [active[i] for i in range(d) if (mask >> i) & 1]
                    c_hi = sum(mt[t] for t in idxs)
                    if c_hi <= rhs:
                        continue
                    # Refine each child in this violating subset cleanly to tol (exact mt_cache reuse!)
                    for t in idxs:
                        if c_hi <= rhs:
                            break
                        other = c_hi - mt[t]
                        new_v = M_t_hi(t, m_num, tol, msplits)
                        if new_v < mt[t]:
                            mt[t] = new_v
                            c_hi = other + new_v
                    if c_hi > rhs:
                        ok = False
                        break
                if ok:
                    passed = True
                    break
            if passed:
                break
        if not passed:
            return False, s
    return True, -1


def main():
    adj = build_slr_automaton(PTS)
    n = len(adj)
    w1 = unpack_ints(W1_B64)
    w2 = unpack_ints(W2_B64)
    if len(w1) != n or len(w2) != n:
        raise AssertionError(f"weight length mismatch: n={n}, len(w1)={len(w1)}, len(w2)={len(w2)}")
    verify_zero_closure(adj, w1, "W1")
    verify_zero_closure(adj, w2, "W2")
    print(f"automaton: {n} states, window={len(PTS)} sites", file=sys.stderr)

    # 1. Exact 1-step certificate covering ALL lambda' in (0, 2.48].
    w1_res = certify_1step(adj, w1, Fraction(248, 100), Fraction(9995, 10000))
    print(f"certified 1-step (0, 2.48]: max (lhs/rhs) = {w1_res / 1e6:.6f} <= 1 (gamma=9995/10000)", file=sys.stderr)

    # 2. Exact 2-step dual certificate covering ALL lambda' in [2.48, 2.54].
    intervals = [
        (Fraction(2480, 1000), Fraction(2500, 1000)),
        (Fraction(2500, 1000), Fraction(2520, 1000)),
        (Fraction(2520, 1000), Fraction(2535, 1000)),
        (Fraction(2535, 1000), Fraction(2540, 1000)),
    ]
    gamma2 = Fraction(9999, 10000)
    for la, lb in intervals:
        ok, bad_s = certify_2step_dual(adj, w2, la, lb, gamma2)
        if not ok:
            raise AssertionError(f"2-step dual failed on [{la}, {lb}] at state {bad_s}")
        print(f"certified 2-step dual [{float(la):.3f}, {float(lb):.3f}]: sqrt(rho_2) <= sqrt({gamma2})", file=sys.stderr)

    # Verified for all lambda' in (0, 2.54] -> lambda_u >= 2.54; upper bound 5.3506 (Blanca et al. 2019).
    print(json.dumps({"interval": ["2.54", "5.3506"]}))


if __name__ == "__main__":
    main()
