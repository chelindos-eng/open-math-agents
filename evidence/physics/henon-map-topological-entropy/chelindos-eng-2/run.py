#!/usr/bin/env python3
"""Rigorous upper bound on h_top(H|_K) for the classical Henon map (a=7/5, b=3/10).

Upgrades the exact-arithmetic Ruelle / P^1-potential method of chelindos-eng-1:
  1. Uses the exact weighted l1 norm ||(vx, vy)||_alpha = |vx| + alpha * |vy|
     with exact rational alpha = 13/25. This aligns the dual weight with the
     left unstable eigenvector of the fixed point p_+ = (x_+, 3/10 * x_+),
     eliminating the O(ds) angular discretization penalty around s* = -0.15595
     while keeping every sector maximum exact at the four rectangle corners.
  2. Refines the outer exact integer box enclosure to 2048 x 1024 with iterative
     forward/backward pruning and Tarjan SCC decomposition. Every non-trivial
     SCC outside the main SCC C_0 is certified inside {x <= -4/5} (zero entropy
     by the hyperbolic cone argument).
  3. Uses active-box dual Bellman-Ford (untrusted float64 oracle) to binary-search
     a tight feasible potential W, then rounds W to exact integers and verifies
     EVERY directed edge (u, k) -> (v, l) in C_0 x {0..K-1} in exact integer
     arithmetic:
         lw[i_u][k] + W[v, l] - W[u, k] <= L_max.
     Telescoping gives lambda_1 <= L_max / S everywhere on C_0; Ruelle's
     inequality + the variational principle give h_top(H|_K) <= max(0, L_max / S).
  4. Pairs with the published lower bound 0.46469 (Newhouse, Berz, Grote, Makino 2008).

Prints {"interval": ["lo", "hi"]} with exact decimal endpoints on the last line.
"""

from fractions import Fraction
import json
import sys
import time

# ---------------------------------------------------------------------------
# Exact arithmetic helpers (no floating point in verification)
# ---------------------------------------------------------------------------

ALPHA = Fraction(13, 25)


def ceil_div(p, q):
    """Exact ceil(p / q) for integers p, q with q > 0."""
    return -((-p) // q)


def _artanh_bounds(r, terms):
    """Exact rational enclosure (lo, hi) of log(r) for r in [3/4, 3/2].

    Uses t = (r - 1) / (r + 1), |t| <= 1/5, and
      log(r) = 2 * sum_{n=0}^{terms-1} t^(2n+1)/(2n+1) + R,
      |R| <= 2 * |t|^(2*terms+1) / ((2*terms+1) * (1 - t^2)).
    """
    t = (r - 1) / (r + 1)
    t2 = t * t
    pow_t = t
    s = Fraction(0)
    for n in range(terms):
        s += pow_t / (2 * n + 1)
        pow_t *= t2
    abs_pow = abs(pow_t)
    rem = (2 * abs_pow) / ((2 * terms + 1) * (1 - t2))
    two_s = 2 * s
    return two_s - rem, two_s + rem


def _log2_bounds():
    t = Fraction(1, 3)
    t2 = t * t
    pow_t = t
    s = Fraction(0)
    terms = 18
    for n in range(terms):
        s += pow_t / (2 * n + 1)
        pow_t *= t2
    rem = (2 * pow_t) / ((2 * terms + 1) * (1 - t2))
    two_s = 2 * s
    return two_s - rem, two_s + rem


LOG2_LO, LOG2_HI = _log2_bounds()


def log_hi_scaled(q, S, terms=8):
    """Exact integer ceil(S * upper_bound(log(q))) for exact positive Fraction q."""
    p, d = q.numerator, q.denominator
    assert p > 0 and d > 0
    e = 0
    while 4 * p >= 6 * d:
        d <<= 1
        e += 1
    while 4 * p < 3 * d:
        p <<= 1
        e -= 1
    _, r_hi = _artanh_bounds(Fraction(p, d), terms)
    e_log2_hi = e * LOG2_HI if e >= 0 else e * LOG2_LO
    ub = e_log2_hi + r_hi
    return ceil_div(ub.numerator * S, ub.denominator)


def rat_ceil_decimal(p, q, digits=8):
    """Exact decimal string >= p / q with `digits` fractional digits."""
    scale = 10 ** digits
    n = ceil_div(p * scale, q)
    sign = "-" if n < 0 else ""
    n = abs(n)
    return f"{sign}{n // scale}.{n % scale:0{digits}d}"


# ---------------------------------------------------------------------------
# Step 1 & 2: Exact integer box enclosure of K and Tarjan SCC decomposition
# ---------------------------------------------------------------------------

def box_image_exact(i, j, NX, NY):
    """Exact range [i0..i1] x [j0..j1] of closed boxes intersecting H(R_{i,j})."""
    a0 = i - (NX >> 1)
    a1 = a0 + 1
    b0 = j - (NY >> 1)
    b1 = b0 + 1
    if a0 >= 0:
        s2_min, s2_max = a0 * a0, a1 * a1
    else:
        s2_min, s2_max = a1 * a1, a0 * a0
    den = 20 * NX * NY
    num_lo = 7 * NX * NX * NY + 6 * NX * NX * b0 - 80 * NY * s2_max
    num_hi = 7 * NX * NX * NY + 6 * NX * NX * b1 - 80 * NY * s2_min
    i0 = (NX >> 1) + (num_lo - 1) // den
    i1 = (NX >> 1) + num_hi // den
    j0 = (NY >> 1) + (NY * a0 - 1) // NX
    j1 = (NY >> 1) + (NY * a1) // NX
    return i0, i1, j0, j1


def build_and_prune_exact(boxes, NX, NY):
    """Iteratively prune boxes lacking a surviving successor or predecessor."""
    while True:
        bset = set(boxes)
        adj = {}
        has_in = set()
        for u in boxes:
            i, j = u
            i0, i1, j0, j1 = box_image_exact(i, j, NX, NY)
            if i0 < 0:
                i0 = 0
            if i1 >= NX:
                i1 = NX - 1
            if j0 < 0:
                j0 = 0
            if j1 >= NY:
                j1 = NY - 1
            succ = []
            for ii in range(i0, i1 + 1):
                for jj in range(j0, j1 + 1):
                    v = (ii, jj)
                    if v in bset:
                        succ.append(v)
            if succ:
                adj[u] = succ
                has_in.update(succ)
        new_boxes = [u for u in boxes if u in adj and u in has_in]
        if len(new_boxes) == len(boxes):
            return new_boxes, adj
        boxes = new_boxes


def nontrivial_sccs(nodes, adj):
    """Iterative Tarjan algorithm returning all SCCs with at least one internal edge."""
    idx_map = {}
    low = {}
    on_stack = set()
    stack = []
    sccs = []
    cur = 0
    for start in nodes:
        if start in idx_map:
            continue
        call = [(start, 0)]
        idx_map[start] = low[start] = cur
        cur += 1
        stack.append(start)
        on_stack.add(start)
        while call:
            v, pi = call[-1]
            nbrs = adj.get(v, ())
            if pi < len(nbrs):
                call[-1] = (v, pi + 1)
                w = nbrs[pi]
                if w not in idx_map:
                    idx_map[w] = low[w] = cur
                    cur += 1
                    stack.append(w)
                    on_stack.add(w)
                    call.append((w, 0))
                elif w in on_stack and idx_map[w] < low[v]:
                    low[v] = idx_map[w]
            else:
                call.pop()
                if call and low[v] < low[call[-1][0]]:
                    low[call[-1][0]] = low[v]
                if low[v] == idx_map[v]:
                    comp = []
                    while True:
                        u = stack.pop()
                        on_stack.remove(u)
                        comp.append(u)
                        if u == v:
                            break
                    if len(comp) > 1 or v in adj.get(v, ()):
                        sccs.append(comp)
    return sccs


# ---------------------------------------------------------------------------
# Step 4: Exact rational projective-bundle transition bounds (weighted l1)
# ---------------------------------------------------------------------------

def build_projective_table(unique_i, NX, M, alpha=ALPHA):
    """Exact weighted-l1 norm-ratio upper bounds w[i][k] and image sectors succ_k[i][k].

    Norm: ||(vx, vy)||_alpha = |vx| + alpha * |vy| with exact rational alpha = 13/25 > 0.
    Sectors k = 0 .. 2M-1:     s = vy/vx in [(k-M)/M, (k+1-M)/M] subset [-1, 1].
    Sectors k = 2M .. 4M-1:    m = vx/vy in [(k-3M)/M, (k+1-3M)/M] subset [-1, 1].
    Every sector has constant sign of s (resp. m), so
      ||DH(x)(1, s)||_alpha / ||(1, s)||_alpha = (|t + s| + alpha * b) / (1 + alpha * |s|)
      ||DH(x)(m, 1)||_alpha / ||(m, 1)||_alpha = (|t * m + 1| + alpha * b * |m|) / (|m| + alpha)
    are convex in t and maxima of two monotone linear-fractional functions in s (resp. m)
    with strictly positive denominators, hence attain their exact global maximum at one
    of the four rectangle corners.
    """
    K = 4 * M
    b = Fraction(3, 10)
    ab = alpha * b

    def _range_to_bins(a0, a1, offset):
        k0 = ceil_div((a0.numerator + a0.denominator) * M, a0.denominator) - 1
        k1 = ((a1.numerator + a1.denominator) * M) // a1.denominator
        if k0 < 0:
            k0 = 0
        if k1 > 2 * M - 1:
            k1 = 2 * M - 1
        return range(offset + k0, offset + k1 + 1)

    def sectors_of_m(ml, mr):
        res = set()
        if (mr is None or mr >= -1) and (ml is None or ml <= 1):
            a0 = Fraction(-1) if (ml is None or ml < -1) else ml
            a1 = Fraction(1) if (mr is None or mr > 1) else mr
            res.update(_range_to_bins(a0, a1, 2 * M))
        if mr is None or mr >= 1:
            s0 = Fraction(0) if mr is None else (1 / mr)
            s1 = Fraction(1) if (ml is None or ml <= 1) else (1 / ml)
            res.update(_range_to_bins(s0, s1, 0))
        if ml is None or ml <= -1:
            s0 = Fraction(-1) if (mr is None or mr >= -1) else (1 / mr)
            s1 = Fraction(0) if ml is None else (1 / ml)
            res.update(_range_to_bins(s0, s1, 0))
        return tuple(sorted(res))

    w_table = {}
    succ_table = {}
    for i in unique_i:
        a0 = i - (NX >> 1)
        tl = Fraction(-8 * (a0 + 1), NX)
        tr = Fraction(-8 * a0, NX)
        w_row = []
        s_row = []
        for k in range(K):
            if k < 2 * M:
                sl = Fraction(k - M, M)
                sr = Fraction(k + 1 - M, M)
                w = max((abs(t + s) + ab) / (1 + alpha * abs(s)) for t in (tl, tr) for s in (sl, sr))
                ml = (tl + sl) / b
                mr = (tr + sr) / b
                ks = sectors_of_m(ml, mr)
            else:
                ml = Fraction(k - 3 * M, M)
                mr = Fraction(k + 1 - 3 * M, M)
                w = max((abs(t * m + 1) + ab * abs(m)) / (abs(m) + alpha) for t in (tl, tr) for m in (ml, mr))
                if ml >= 0:
                    if ml == 0:
                        ks = sectors_of_m(tl / b + 1 / (b * mr), None)
                    else:
                        ks = sectors_of_m(tl / b + 1 / (b * mr), tr / b + 1 / (b * ml))
                else:
                    if mr == 0:
                        ks = sectors_of_m(None, tr / b + 1 / (b * ml))
                    else:
                        ks = sectors_of_m(tl / b + 1 / (b * mr), tr / b + 1 / (b * ml))
            w_row.append(w)
            s_row.append(ks)
        w_table[i] = w_row
        succ_table[i] = s_row
    return w_table, succ_table


# ---------------------------------------------------------------------------
# Main certification pipeline
# ---------------------------------------------------------------------------

def try_spfa_oracle(nB, nbr_bases, preds_of, succ_per_box, lw_flt_per_box, K, lam_target, max_passes=90):
    """Untrusted float64 active-box dual Bellman-Ford to propose a potential V."""
    V = [0.0] * (nB * K)
    active = set(range(nB))
    for p in range(1, max_passes + 1):
        next_active = set()
        for iu in active:
            bases = nbr_bases[iu]
            b0 = bases[0]
            B = V[b0:b0 + K]
            for bb in bases[1:]:
                for l in range(K):
                    val = V[bb + l]
                    if val > B[l]:
                        B[l] = val
            sp = succ_per_box[iu]
            lwp = lw_flt_per_box[iu]
            rb = iu * K
            dirty = False
            for k in range(K):
                ks = sp[k]
                best = B[ks[0]]
                for l in ks[1:]:
                    val = B[l]
                    if val > best:
                        best = val
                cand = lwp[k] - lam_target + best
                if cand > V[rb + k] + 1e-12:
                    V[rb + k] = cand
                    dirty = True
            if dirty:
                next_active.update(preds_of[iu])
        active = next_active
        if not active:
            return True, V, p
        if p >= 25 and max(V) > 5.0:
            return False, None, p
    return False, None, max_passes


def main():
    t0 = time.time()

    def log(msg):
        print(f"[{time.time() - t0:6.2f}s] {msg}", file=sys.stderr, flush=True)

    assert LOG2_LO < Fraction(6931471805599454, 10**16) < Fraction(6931471805599455, 10**16)
    assert Fraction(6931471805599453, 10**16) < LOG2_LO < LOG2_HI

    # 1. Exact integer box subdivision from 32x16 to 2048x1024 (6 subdivisions)
    nx, ny = 32, 16
    boxes = [(i, j) for i in range(nx) for j in range(ny)]
    for step in range(7):
        boxes, adj = build_and_prune_exact(boxes, nx, ny)
        if step < 6:
            boxes = [
                c for (i, j) in boxes
                for c in ((2 * i, 2 * j), (2 * i + 1, 2 * j), (2 * i, 2 * j + 1), (2 * i + 1, 2 * j + 1))
            ]
            nx <<= 1
            ny <<= 1
    sccs = sorted(nontrivial_sccs(boxes, adj), key=len, reverse=True)
    log(f"Grid {nx}x{ny}: {len(boxes)} surviving boxes, non-trivial SCC sizes {[len(c) for c in sccs]}")

    # 2. Verify every non-trivial SCC other than C_0 lies strictly in {x <= -4/5}.
    for idx, comp in enumerate(sccs[1:], 1):
        max_i = max(i for i, _ in comp)
        assert 25 * (max_i + 1 - (nx >> 1)) <= -7 * nx, f"SCC {idx} escapes x <= -4/5"
    log(f"All {len(sccs) - 1} secondary SCC(s) certified inside {{x <= -4/5}} (at most 1 full orbit -> entropy 0).")

    # 3. Restrict to main SCC C_0
    att = sorted(sccs[0])
    att_set = set(att)
    nB = len(att)
    id_of = {u: idx for idx, u in enumerate(att)}
    nbrs_of = [[id_of[v] for v in adj[u] if v in att_set] for u in att]
    preds_of = [[] for _ in range(nB)]
    for u, ns in enumerate(nbrs_of):
        for v in ns:
            preds_of[v].append(u)
    i_of = [u[0] for u in att]
    unique_i = sorted(set(i_of))

    # 4. Exact rational projective-bundle transition bounds with alpha = 13/25, M = 16 (K = 64)
    M = 16
    K = 4 * M
    w_table, succ_table = build_projective_table(unique_i, nx, M, alpha=ALPHA)
    log(f"Built exact weighted-l1 (alpha={ALPHA}) projective table: {len(unique_i)} x-slices x {K} sectors.")

    # 5. Exact integer upper bounds lw[i][k] >= S * log(w[i][k]) with S = 10^8
    S = 10 ** 8
    lw_table = {}
    lw_float = {}
    for i in unique_i:
        lwi = [log_hi_scaled(w_table[i][k], S, terms=8) for k in range(K)]
        lw_table[i] = lwi
        lw_float[i] = [v / S for v in lwi]

    succ_per_box = [succ_table[i] for i in i_of]
    lw_int_per_box = [lw_table[i] for i in i_of]
    lw_flt_per_box = [lw_float[i] for i in i_of]
    nbr_bases = [[iv * K for iv in nbrs] for nbrs in nbrs_of]
    log("Computed exact rational log upper bounds (S = 10^8, 8-term artanh + tail bound).")

    # 6. Untrusted float64 binary search via active-box dual Bellman-Ford
    lo, hi = 0.6542, 0.6650
    best_V = None
    for _ in range(12):
        mid = (lo + hi) / 2
        ok, V, passes = try_spfa_oracle(nB, nbr_bases, preds_of, succ_per_box, lw_flt_per_box, K, mid, max_passes=100)
        log(f"Oracle probe lam={mid:.7f}: {'OK' if ok else 'NO'} ({passes} passes)")
        if ok:
            hi = mid
            best_V = V
        else:
            lo = mid
    assert best_V is not None, "Oracle failed to find a feasible potential below 0.675"

    # 7. Round proposed potential to exact integers and VERIFY EVERY EDGE in exact int arithmetic!
    W = [int(round(S * x)) for x in best_V]
    L_max = None
    for iu in range(nB):
        bases = nbr_bases[iu]
        assert bases
        b0 = bases[0]
        B_int = W[b0:b0 + K]
        for bb in bases[1:]:
            for l in range(K):
                val = W[bb + l]
                if val > B_int[l]:
                    B_int[l] = val
        sp = succ_per_box[iu]
        lwi = lw_int_per_box[iu]
        row_base = iu * K
        for k in range(K):
            ks = sp[k]
            assert ks
            best = B_int[ks[0]]
            for l in ks[1:]:
                val = B_int[l]
                if val > best:
                    best = val
            edge_val = lwi[k] + best - W[row_base + k]
            if L_max is None or edge_val > L_max:
                L_max = edge_val

    assert L_max is not None
    lam_ub = Fraction(max(0, L_max), S)
    assert lam_ub < LOG2_LO, f"Failed to beat log(2): {float(lam_ub)} >= {float(LOG2_LO)}"
    hi_str = rat_ceil_decimal(lam_ub.numerator, lam_ub.denominator, digits=8)
    assert Fraction(hi_str) < LOG2_LO

    lo_str = "0.46469"
    log(f"VERIFIED EXACT INTEGER CERTIFICATE: L_max = {L_max}, L_max / S <= {hi_str} < log(2) = {float(LOG2_LO):.10f}")
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
