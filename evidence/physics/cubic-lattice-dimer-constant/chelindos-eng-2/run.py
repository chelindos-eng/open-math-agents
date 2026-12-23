#!/usr/bin/env python3
r"""Rigorous two-sided exact-integer enclosure for the 3D cubic-lattice dimer constant l_3.

Pure Python 3.12 standard library only; zero external packages and zero embedded data vectors.
All proof inequalities (both lower and upper bounds) are verified strictly in exact
arbitrary-precision Python integer arithmetic with explicit directed rounding. (Floating-point
power iteration is used solely as an untrusted heuristic to propose candidate positive integer
vectors for the Collatz-Wielandt upper-bound certificates, which are then checked exactly.)

Part 1 — Lower Bound (Csikvari 2016 + depth-3 local cavity + depth-5 parity bounds):
  For Lambda_n = (Z/nZ)^3 (even n >= 14) and edge e = (u1, v1), Csikvari's differential
  identity (Israel J. Math. 215 (2016), Theorem 1.4) gives g_G(0) = 0 and, for p in (0, 1),
      g_G'(p) = (1/2) * ln(1 / (1 - r / (q*(1-q)))) >= 0,  q = p/6,
  where keeping the 4 simple 4-cycles through e yields r >= 4 * q^2 * (t / D(t))^2 with
  D(t) = M(G - {u1, v1}, t) / M(G - C_4, t). Expanding monomer probabilities P_F(v) exactly
  to depth 3 around C_4 and bounding leaves with depth-5 bipartite parity-count recurrences
  yields a certified gap integral added to (1/2) * ln(5^5 / 6^4).

Part 2 — Upper Bound ((1,1,1) diagonal transfer matrix + bipartite 2-lift inequality):
  Slice the periodic torus G_H = Z^3 / <(4,0,-4), (0,4,-4), (0,0,H)> (even H >= 4) along the
  planes x + y + z = k mod H. Each slice has N = 16 vertices (Z/4Z)^2, and consecutive slices
  form a 3-regular bipartite honeycomb torus H_{4,4}. Writing S_k subset V_k for the vertices
  matched forward from slice k to k+1, M(G_H) = Tr(T^H) where T_{S, S'} = M(H_{4,4}[S, V \ S']).
  By the elementary cycle-parity 2-lift inequality (pm(G_2) <= pm(G)^2 for every bipartite
  2-lift G_2 of a bipartite graph G), doubling all three generators inductively yields
      l_3 <= limsup_{k->inf} ln M(G_{H,k}) / (16*H*8^k) <= ln M(G_H) / (16*H)
          <= (ln(2^16) + H * ln rho(T)) / (16*H)  -->  (1/16) * ln rho(T)   (H -> inf).
  Since T maps cardinality s to 16 - s, T^2 is block-diagonal with blocks T_{s,16-s} T_{16-s,s}
  and rho(AB) = rho(BA), so checking s = 0, ..., 8 certifies rho(T) over all 2^16 states:
    - s = 0..5: exact infinity-norm row-sum bound rho <= sqrt(3^s * max_W row_sum(V \ W));
    - s = 6, 7: exact two-vector positive integer Collatz-Wielandt check on symmetry orbits;
    - s = 8:    exact positive integer Collatz-Wielandt check on the 431 symmetry orbits.
"""
import json
import sys

# ==============================================================================
# Fixed-point directed-rounding integer arithmetic (used for exact verification)
# ==============================================================================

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
    Taylor's theorem with 4th derivative exp(-u) > 0 gives exp(-u) >= 1 - u + u^2/2 - u^3/6.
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
    """Certified lower bound on (1/2) * ln(1 / (1 - x)) = sum_{m>=1} x^m / (2m), 0 <= x < 1."""
    assert 0 <= x < SCALE
    x2 = mul_dn(x, x)
    x3 = mul_dn(x2, x)
    x4 = mul_dn(x3, x)
    return (x // 2) + (x2 // 4) + (x3 // 6) + (x4 // 8)


def ln_rat_dn_hi(num, den, hi_scale):
    """Certified lower bound on ln(num / den) * hi_scale for num > den > 0.
    Uses ln(num/den) = 2 * sum_{m>=0} u^{2m+1} / (2m+1) with u = (num-den)/(num+den) in (0, 1).
    """
    assert num > den > 0
    a = num - den
    b = num + den
    total = 0
    pa = a
    pb = b
    a2 = a * a
    b2 = b * b
    for m in range(80):
        k = 2 * m + 1
        total += (2 * hi_scale * pa) // (k * pb)
        pa *= a2
        pb *= b2
    return total


def ln_rat_up_hi(num, den, hi_scale):
    """Certified upper bound on ln(num / den) * hi_scale for num > den > 0.
    Writes num / den = 2^e * (p / q) with 1 <= p / q < 2, so u = (p-q)/(p+q) in [0, 1/3).
    Bounds ln(2) via u = 1/3 and ln(p/q) via 2*sum_{m=0}^{M-1} u^{2m+1}/(2m+1) + geometric tail.
    """
    assert num > den > 0

    def atanh_series_up(a, b, terms):
        # Upper bound on 2 * hi_scale * atanh(a/b) for 0 <= a < b, with 2*a < b (u <= 1/2)
        if a == 0:
            return 0
        total = 0
        pa = a
        pb = b
        a2 = a * a
        b2 = b * b
        for m in range(terms):
            k = 2 * m + 1
            total += -(-(2 * hi_scale * pa) // (k * pb))
            pa *= a2
            pb *= b2
        # Remainder: 2 * sum_{m>=terms} (a/b)^{2m+1} / (2m+1)
        #         <= 2 / (2*terms + 1) * (pa/pb) / (1 - a^2/b^2)
        #          = 2 * pa * b2 / ((2*terms + 1) * pb * (b2 - a2))
        tail_num = 2 * hi_scale * pa * b2
        tail_den = (2 * terms + 1) * pb * (b2 - a2)
        tail_up = -(-tail_num // tail_den)
        return total + tail_up

    # Factor out powers of 2 so 1 <= p/q < 2
    e = 0
    p, q = num, den
    while p >= 2 * q:
        q *= 2
        e += 1
    assert q <= p < 2 * q
    ln2_up = atanh_series_up(1, 3, 60)
    ln_rem_up = atanh_series_up(p - q, p + q, 60)
    return e * ln2_up + ln_rem_up


def m_minc_schrijver_dn(digits=15):
    """Certified lower bound on (1/2) * ln(5^5 / 6^4) = (1/2) * ln(3125 / 1296)."""
    hi_scale = 10 ** 40
    half_ln = ln_rat_dn_hi(3125, 1296, hi_scale) // 2
    return half_ln // (10 ** (40 - digits))


# ==============================================================================
# PART 1: Certified Lower Bound (Csikvari 2016 + depth-3 local cavity)
# ==============================================================================

def nbrs_z3(v):
    x, y, z = v
    return ((x + 1, y, z), (x - 1, y, z), (x, y + 1, z),
            (x, y - 1, z), (x, y, z + 1), (x, y, z - 1))


U1 = (0, 0, 0)
V1 = (1, 0, 0)
U2 = (1, 1, 0)
V2 = (0, 1, 0)
C4 = frozenset((U1, V1, U2, V2))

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
assert all(V1 not in nbrs_z3(w) and U1 not in nbrs_z3(w) for w in W_LIST)
assert all(V1 not in nbrs_z3(z) and U1 not in nbrs_z3(z) for z in Z_LIST)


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
        # Coordinates stay strictly within [-5, 5]^3 (no wrap-around for even n >= 14).
        assert max(abs(c) for c in v) <= 5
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
    ab_memo = {}

    def ab(d, a, b, side, want_lo):
        key = (d, a, b, side, want_lo)
        if key in ab_memo:
            return ab_memo[key]
        if d == 0:
            val = div_dn(SCALE, SCALE + 5 * t_hi) if want_lo else SCALE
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
        if spec[0] == "AB":
            _, d_ab, na, nb, next_side, want_lo, deg_v = spec
            if want_lo:
                hi_child = ab(d_ab, na, nb, next_side, False)
                vals[i] = div_dn(SCALE, SCALE + deg_v * mul_up(t_hi, hi_child))
            else:
                lo_child = ab(d_ab, na, nb, next_side, True)
                vals[i] = div_up(SCALE, SCALE + deg_v * mul_dn(t_lo, lo_child))
        else:
            _, want_lo, children = spec
            s = sum(vals[c] for c in children)
            if want_lo:
                vals[i] = div_dn(SCALE, SCALE + mul_up(t_hi, s))
            else:
                vals[i] = div_up(SCALE, SCALE + mul_dn(t_lo, s))

    sw = sum(vals[r] for r in w_roots)
    sz = sum(vals[r] for r in z_roots)
    swz = 0
    for wi, wr in enumerate(w_roots):
        s_z_given_w = sum(vals[zr] for zr in wz_roots[wi])
        swz += mul_up(vals[wr], s_z_given_w)
    t_hi_2 = mul_up(t_hi, t_hi)
    return SCALE + t_hi + mul_up(t_hi, sw + sz) + mul_up(t_hi_2, swz)


def t0_bounds(p_lo, p_hi):
    q_lo = p_lo // 6
    q_hi = -(-p_hi // 6)
    num_lo = mul_dn(q_lo, SCALE - q_lo)
    num_hi = mul_up(q_hi, SCALE - q_hi)
    om_lo = SCALE - p_hi
    om_hi = SCALE - p_lo
    den_lo = mul_dn(om_lo, om_lo)
    den_hi = mul_up(om_hi, om_hi)
    return q_lo, num_hi, div_dn(num_lo, den_hi), div_up(num_hi, den_lo)


def certify_lower_bound():
    depth_exact = 3
    depth_ab = 5
    nodes, w_roots, z_roots, wz_roots = build_dag(depth_exact, depth_ab)
    sys.stderr.write(f"[LO] DAG built: {len(nodes)} nodes (depth_exact={depth_exact}, depth_ab={depth_ab})\n")

    # Grid: [0.001, 0.999] with step 0.001, plus [0.999, 0.9999] with step 0.0001.
    # Dropping [0, 0.001] and [0.9999, 1] is strictly valid because g'(p) >= 0.
    step_1e3 = SCALE // 1000
    step_1e4 = SCALE // 10000
    pts = [i * step_1e3 for i in range(1, 1000)]
    for k in range(1, 10):
        pts.append((9990 + k) * step_1e4)
    assert all(pts[i] < pts[i + 1] for i in range(len(pts) - 1))
    assert 0 < pts[0] and pts[-1] < SCALE

    total_gap = 0
    for idx in range(len(pts) - 1):
        p_lo = pts[idx]
        p_hi = pts[idx + 1]
        q_lo, q1q_hi, t0_lo, t0_hi = t0_bounds(p_lo, p_hi)

        def eval_gamma(gamma_guess):
            t_lo = mul_dn(t0_lo, exp_neg_dn(2 * gamma_guess))
            d_hi = eval_dag(nodes, w_roots, z_roots, wz_roots, depth_ab, t_lo, t0_hi)
            ratio_dn = div_dn(t_lo, d_hi)
            ratio2_dn = mul_dn(ratio_dn, ratio_dn)
            q2_dn = mul_dn(q_lo, q_lo)
            r_lo = 4 * mul_dn(q2_dn, ratio2_dn)
            x_dn = div_dn(r_lo, q1q_hi)
            assert 0 <= x_dn < SCALE
            return half_log_one_minus_inv_dn(x_dn)

        g0 = eval_gamma(0)
        lo_g, hi_g = 0, g0
        for _ in range(16):
            mid = (lo_g + hi_g + 1) // 2
            if eval_gamma(mid) >= mid:
                lo_g = mid
            else:
                hi_g = mid - 1
            if lo_g >= hi_g:
                break
        assert eval_gamma(lo_g) >= lo_g
        total_gap += (p_hi - p_lo) * lo_g

    gap_1e15 = total_gap // (10 ** 33)
    ms_1e15 = m_minc_schrijver_dn(15)
    lo_1e15 = ms_1e15 + gap_1e15
    sys.stderr.write(f"[LO] Minc-Schrijver: 0.{ms_1e15:015d}\n")
    sys.stderr.write(f"[LO] Certified gap:  0.{gap_1e15:015d}\n")
    sys.stderr.write(f"[LO] Certified l_3 >= 0.{lo_1e15:015d}\n")
    # Truncate (floor) to 10 decimal digits for clean output string
    lo_1e10 = lo_1e15 // (10 ** 5)
    return f"0.{lo_1e10:010d}"


# ==============================================================================
# PART 2: Certified Upper Bound ((1,1,1) 4x4 diagonal transfer matrix)
# ==============================================================================

def verify_trace_identity_2x2x4():
    """Explicit sanity assertion that M(G_H) == Tr(T_{m,n}^H) on m=2, n=2, H=4 (16 vertices)."""
    m, n, H = 2, 2, 4
    def vid(u, v, k):
        return ((k % H) * m + (u % m)) * n + (v % n)
    L_verts = [vid(u, v, k) for k in range(0, H, 2) for u in range(m) for v in range(n)]
    R_verts = [vid(u, v, k) for k in range(1, H, 2) for u in range(m) for v in range(n)]
    lidx = {x: i for i, x in enumerate(L_verts)}
    ridx = {x: i for i, x in enumerate(R_verts)}
    adj = [[] for _ in range(len(L_verts))]
    for k in range(0, H, 2):
        for u in range(m):
            for v in range(n):
                nbrs = [
                    vid(u + 1, v, k + 1), vid(u, v + 1, k + 1), vid(u, v, k + 1),
                    vid(u - 1, v, k - 1), vid(u, v - 1, k - 1), vid(u, v, k - 1),
                ]
                assert len(set(nbrs)) == 6
                adj[lidx[vid(u, v, k)]] = [ridx[x] for x in nbrs]
    half = len(L_verts)
    dp = [0] * (1 << half)
    dp[0] = 1
    for i in range(half):
        ndp = [0] * (1 << half)
        for mk, val in enumerate(dp):
            if val:
                for j in adj[i]:
                    if not ((mk >> j) & 1):
                        ndp[mk | (1 << j)] += val
        dp = ndp
    M_direct = dp[(1 << half) - 1]

    N = m * n
    full = (1 << N) - 1
    fnbrs = [[((u + 1) % m) * n + v, u * n + ((v + 1) % n), u * n + v]
             for u in range(m) for v in range(n)]

    def bip_m(S, W):
        verts = [i for i in range(N) if (S >> i) & 1]
        cnt = 0
        def dfs(idx, used):
            nonlocal cnt
            if idx == len(verts):
                if used == W:
                    cnt += 1
                return
            for v in fnbrs[verts[idx]]:
                b = 1 << v
                if (W & b) and not (used & b):
                    dfs(idx + 1, used | b)
        dfs(0, 0)
        return cnt

    D = 1 << N
    T = [[bip_m(S, full ^ Sp) for Sp in range(D)] for S in range(D)]
    T2 = [[sum(T[i][k] * T[k][j] for k in range(D) if T[i][k]) for j in range(D)] for i in range(D)]
    T4 = [[sum(T2[i][k] * T2[k][j] for k in range(D) if T2[i][k]) for j in range(D)] for i in range(D)]
    M_trace = sum(T4[i][i] for i in range(D))
    assert M_direct == M_trace == 4752


def certify_upper_bound():
    verify_trace_identity_2x2x4()
    sys.stderr.write("[HI] Verified M(G_{2,2,4}) == Tr(T_{2,2}^4) == 4752\n")

    m, n = 4, 4
    N = m * n
    full = (1 << N) - 1
    fnbrs = [[((u + 1) % m) * n + v, u * n + ((v + 1) % n), u * n + v]
             for u in range(m) for v in range(n)]
    # Verify every vertex has 3 distinct forward neighbors and H_{4,4} is 3-regular bipartite
    assert all(len(set(ns)) == 3 for ns in fnbrs)
    indeg = [0] * N
    for ns in fnbrs:
        for v in ns:
            indeg[v] += 1
    assert all(d == 3 for d in indeg)

    # 32-element automorphism group of H_{4,4}: translations (tu, tv) and coordinate swap (u,v)->(v,u)
    perms = []
    fnbr_sets = [set(ns) for ns in fnbrs]
    for tu in range(m):
        for tv in range(n):
            p1 = [((u + tu) % m) * n + ((v + tv) % n) for u in range(m) for v in range(n)]
            p2 = [((v + tu) % m) * n + ((u + tv) % n) for u in range(m) for v in range(n)]
            perms.append(p1)
            perms.append(p2)
    # Explicitly assert every permutation is an exact graph automorphism of H_{4,4}
    for p in perms:
        assert len(set(p)) == N
        for i in range(N):
            assert {p[j] for j in fnbrs[i]} == fnbr_sets[p[i]]

    perm_lo = [[sum(1 << p[i] for i in range(8) if (b >> i) & 1) for b in range(256)] for p in perms]
    perm_hi = [[sum(1 << p[i + 8] for i in range(8) if (b >> i) & 1) for b in range(256)] for p in perms]

    def build_orbits(s):
        orb = {}
        reps = []
        mk = (1 << s) - 1
        while mk <= full:
            if mk not in orb:
                oid = len(reps)
                reps.append(mk)
                b0 = mk & 255
                b1 = mk >> 8
                for lo, hi in zip(perm_lo, perm_hi):
                    orb[lo[b0] | hi[b1]] = oid
            if s == 0:
                break
            c = mk & -mk
            rr = mk + c
            if rr > full:
                break
            mk = (((rr ^ mk) >> 2) // c) | rr
        return reps, orb

    def row_sum_exact(U):
        """Exact number of matchings in H_{4,4} that saturate all vertices in U subset L."""
        verts = [i for i in range(N) if (U >> i) & 1]
        k = len(verts)
        reach = [0] * (k + 1)
        for i in range(k - 1, -1, -1):
            rm = 0
            for v in fnbrs[verts[i]]:
                rm |= 1 << v
            reach[i] = reach[i + 1] | rm
        memo = {}
        def rec(idx, used):
            if idx == k:
                return 1
            key = (idx, used & reach[idx])
            if key in memo:
                return memo[key]
            tot = 0
            for v in fnbrs[verts[idx]]:
                b = 1 << v
                if not (used & b):
                    tot += rec(idx + 1, used | b)
            memo[key] = tot
            return tot
        return rec(0, 0)

    def build_transition_rows(src_masks, dst_orb, flip_used):
        """Build orbit-grouped sparse matrix rows for S -> (full^used if flip_used else used)."""
        rows = []
        for S in src_masks:
            verts = [i for i in range(N) if (S >> i) & 1]
            acc = {}
            def dfs(idx, used):
                if idx == len(verts):
                    target = (full ^ used) if flip_used else used
                    oid = dst_orb[target]
                    acc[oid] = acc.get(oid, 0) + 1
                    return
                for v in fnbrs[verts[idx]]:
                    b = 1 << v
                    if not (used & b):
                        dfs(idx + 1, used | b)
            dfs(0, 0)
            rows.append(list(acc.items()))
        return rows

    # --- Sector s = 8 (dominant sector; T maps 8 -> 8) ---
    reps8, orb8 = build_orbits(8)
    rows8 = build_transition_rows(reps8, orb8, flip_used=True)
    K8 = len(reps8)
    # Heuristic floating-point power iteration to propose positive integer vector vi
    vf = [1.0] * K8
    for _ in range(32):
        nvf = [sum(w * vf[j] for j, w in row) for row in rows8]
        mx = max(nvf)
        vf = [x / mx for x in nvf]
    VSCALE = 10 ** 12
    vi = [max(1, int(x * VSCALE + 0.5)) for x in vf]
    # Exact integer Collatz-Wielandt bound: mu = max_i ((T vi)[i] / vi[i])
    mu_num, mu_den = 0, 1
    for i, row in enumerate(rows8):
        tv = sum(w * vi[j] for j, w in row)
        if tv * mu_den > mu_num * vi[i]:
            mu_num, mu_den = tv, vi[i]
    # Explicit exact re-verification assertion on all orbits of sector s = 8
    assert all(v > 0 for v in vi) and mu_num > 0 and mu_den > 0
    for i, row in enumerate(rows8):
        assert sum(w * vi[j] for j, w in row) * mu_den <= mu_num * vi[i]
    sys.stderr.write(f"[HI] Sector s=8 (K={K8}): EXACT rho(T_8) <= {mu_num}/{mu_den}\n")

    # --- Sectors s = 6, 7 (coupled to 16 - s = 10, 9): two-vector Collatz-Wielandt ---
    # Check: if u, v > 0 satisfy B1 u <= mu v and B2 v <= mu u (exact integers),
    # then (B1 B2) v <= mu^2 v, hence rho(T_{s,16-s} T_{16-s,s}) <= mu^2.
    for s in (6, 7):
        reps_s, orb_s = build_orbits(s)
        # B1: S (size s) -> Sp = full^W (indexed by complement W of size s)
        b1 = build_transition_rows(reps_s, orb_s, flip_used=False)
        # B2: Sp = full^W (size 16-s) -> S'' = full^used (size s)
        b2 = build_transition_rows([full ^ W for W in reps_s], orb_s, flip_used=True)
        Ks = len(reps_s)
        uf = [1.0] * Ks
        vvf = [1.0] * Ks
        for _ in range(30):
            nvvf = [sum(w * uf[j] for j, w in row) for row in b1]
            s1 = max(nvvf)
            nvvf = [x / s1 for x in nvvf]
            nuf = [sum(w * nvvf[j] for j, w in row) for row in b2]
            s2 = max(nuf)
            uf = [x / s2 for x in nuf]
            vvf = nvvf
        # Rebalance u relative to v so max(B1 u / v) and max(B2 v / u) are equalized
        r1 = max(sum(w * uf[j] for j, w in row) / vvf[i] for i, row in enumerate(b1))
        r2 = max(sum(w * vvf[j] for j, w in row) / uf[i] for i, row in enumerate(b2))
        alpha = (r2 / r1) ** 0.5
        ui = [max(1, int(x * alpha * VSCALE + 0.5)) for x in uf]
        vvi = [max(1, int(x * VSCALE + 0.5)) for x in vvf]
        assert all(x > 0 for x in ui) and all(x > 0 for x in vvi)
        for i, row in enumerate(b1):
            assert sum(w * ui[j] for j, w in row) * mu_den <= mu_num * vvi[i], f"s={s} B1 fail at {i}"
        for i, row in enumerate(b2):
            assert sum(w * vvi[j] for j, w in row) * mu_den <= mu_num * ui[i], f"s={s} B2 fail at {i}"
        sys.stderr.write(f"[HI] Sector s={s},{16-s} (K={Ks}): EXACT rho <= mu certified!\n")

    # --- Sectors s = 0..5 (coupled to 16 - s): exact infinity-norm row-sum bound ---
    # ||T_{s, 16-s}||_inf <= 3^s and ||T_{16-s, s}||_inf = max_W row_sum_exact(full ^ W),
    # so rho(T_{s,16-s} T_{16-s,s}) <= 3^s * max_W row_sum_exact(full ^ W) <= mu^2.
    for s in range(6):
        reps_s, _ = build_orbits(s)
        max_rs_b = max(row_sum_exact(full ^ W) for W in reps_s)
        assert (3 ** s) * max_rs_b * (mu_den * mu_den) <= mu_num * mu_num
        sys.stderr.write(f"[HI] Sector s={s},{16-s} (K={len(reps_s)}): EXACT 3^{s}*{max_rs_b} <= mu^2\n")

    # Certified exact integer upper bound on (1/16) * ln(mu_num / mu_den)
    hi_scale = 10 ** 40
    ln_mu_up = ln_rat_up_hi(mu_num, mu_den, hi_scale)
    hi_1e40 = -(-ln_mu_up // 16)
    # Round UP to 10 decimal digits
    step = 10 ** 30
    hi_1e10 = -(-hi_1e40 // step)
    hi_str = f"0.{hi_1e10:010d}"
    sys.stderr.write(f"[HI] Certified (1/16)*ln(mu) <= 0.{hi_1e40 // (10 ** 25):015d}\n")
    sys.stderr.write(f"[HI] Certified l_3 <= {hi_str}\n")
    return hi_str


def main():
    lo_str = certify_lower_bound()
    hi_str = certify_upper_bound()
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
