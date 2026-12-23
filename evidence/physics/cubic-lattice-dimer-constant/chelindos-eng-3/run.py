#!/usr/bin/env python3
r"""Rigorous two-sided exact-integer enclosure for the 3D cubic-lattice dimer constant l_3.

Pure Python 3.12 standard library only; zero external packages and zero embedded data vectors.
All proof inequalities (both lower and upper bounds) are verified strictly in exact
arbitrary-precision Python integer arithmetic with explicit directed rounding. (Floating-point
power iteration is used solely as an untrusted heuristic to propose candidate positive integer
vectors for the Collatz-Wielandt upper-bound certificates, which are then checked exactly.)

Part 1 — Lower Bound (Csikvari 2016 + reflection positivity + inclusion-exclusion on C_4):
  For Lambda_n = (Z/nZ)^3 (even n >= 4) and edge e_1 = ((0,0,0), (1,0,0)), the differential
  identity (proved in 5 lines by induction on H = G \ e_1) gives g_G(0) = 0 and, for p in (0,1),
      g_G'(p) = (1/2) * ln(1 / (1 - r / (q*(1-q)))) >= 0,  q = p/6,
      r = sum_{C ni e_1, C simple cycle} t^{|C|} * (M(G - V(C), t) / M(G, t))^2.
  Keeping the 4 simple 4-cycles through e_1 yields r >= 4 * c^2, where
      c = t^2 * M(G - C_4, t) / M(G, t) = P_{mu_t}(e_1 in M and e_2 in M)
  for parallel edges e_1 = ((0,0,0), (1,0,0)) and e_2 = ((0,1,0), (1,1,0)).
  Slicing Lambda_n along the mirror planes y = 1/2 and y = n/2 + 1/2 partitions V into
  mirror-symmetric halves V_- and V_+ with crossing edges E_0 connecting each boundary vertex
  u in V_- to its mirror theta(u) in V_+. Conditioning on S = M cap E_0 makes M_- and M_+
  i.i.d. (up to theta), so P(e_1, e_2 in M | S) = a_S^2 with a_S = P(e_1 in M | S).
  On the complement of A = {s_1, s_2 notin S} (the two crossing edges incident to e_1), a_S = 0.
  By inclusion-exclusion and x<->y symmetry, P(A) = 1 - 2q + c. Cauchy-Schwarz on A gives
      q^2 = (sum_{S in A} p_S a_S)^2 <= P(A) * sum_{S in A} p_S a_S^2 = (1 - 2q + c) * c,
  whence c >= c_*(q) = (2q - 1 + sqrt(1 - 4q + 8q^2)) / 2 = 2q^2 / (1 - 2q + sqrt(1-4q+8q^2)).
  Integrating over p in (0, 1) with exact integer arithmetic adds > +0.004768 to (1/2)*ln(5^5/6^4).

Part 2 — Upper Bound ((1,1,1) Eisenstein N = 19 diagonal transfer matrix + 2-lift inequality):
  Let Lambda = Z*(3,2) + Z*(-2,5) subset Z^2 of index N = 3^2 + 3*2 + 2^2 = 19, and define
  G_H = Z^3 / <(3,2,-5), (-2,5,-3), (0,0,H)> for even H >= 4. Every generator has even
  coordinate sum, so G_H is a simple 6-regular bipartite graph on 19*H vertices.
  Slicing along x + y + z = k mod H yields a 3-regular bipartite graph H_Lambda between
  consecutive 19-vertex slices, with M(G_H) = Tr(T^H) and T_{S,S'} = M(H_Lambda[S, V \ S']).
  By the cycle-parity bipartite 2-lift inequality (pm(G_2) <= pm(G)^2) and even-height vertical
  packing of cubes, l_3 <= (1/19) * ln rho(T).
  Since T maps cardinality s to 19 - s, T^2 is block-diagonal with blocks T_{s,19-s} T_{19-s,s}
  and rho(AB) = rho(BA), so certifying s = 0..9 covers all 2^19 = 524,288 states:
    - s = 0..6: exact infinity-norm row-sum bound 3^s * max_W sat(V \ W) <= mu^2;
    - s = 7..9: exact two-vector positive integer Collatz-Wielandt check on the 57-element
      symmetry group (19 translations x 3-fold rotation).
"""
import json
import math
import sys

# ==============================================================================
# Exact integer arithmetic helpers
# ==============================================================================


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
    Bounds ln(2) and ln(p/q) via 60 terms of 2*atanh(u) plus a rigorous geometric tail bound.
    """
    assert num > den > 0

    def atanh_series_up(a, b, terms):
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
        tail_num = 2 * hi_scale * pa * b2
        tail_den = (2 * terms + 1) * pb * (b2 - a2)
        tail_up = -(-tail_num // tail_den)
        return total + tail_up

    e = 0
    p, q = num, den
    while p >= 2 * q:
        q *= 2
        e += 1
    assert q <= p < 2 * q
    ln2_up = atanh_series_up(1, 3, 60)
    ln_rem_up = atanh_series_up(p - q, p + q, 60)
    return e * ln2_up + ln_rem_up


def isqrt_up(n):
    assert n >= 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


# ==============================================================================
# PART 1: Certified Lower Bound (Reflection positivity + C_4 inclusion-exclusion)
# ==============================================================================

def verify_c_star_on_c4xc4():
    """Sanity check of c(1 - 2q + c) >= q^2 and c >= c_*(q) on the 4x4 torus C_4 x C_4."""
    def vid(x, y):
        return (x % 4) * 4 + (y % 4)
    edges = sorted({
        (min(vid(x, y), vid(nx, ny)), max(vid(x, y), vid(nx, ny)))
        for x in range(4) for y in range(4)
        for nx, ny in ((x + 1, y), (x, y + 1))
    })

    def m_poly_int(rem, t_num, t_den):
        rem = set(rem)
        es = [(a, b) for a, b in edges if a not in rem and b not in rem]
        dp = {0: 1}
        for a, b in es:
            ba, bb = 1 << a, 1 << b
            for mk, val in list(dp.items()):
                if not (mk & (ba | bb)):
                    nmk = mk | ba | bb
                    dp[nmk] = dp.get(nmk, 0) + val
        # Group by popcount (k = edge count)
        coeffs = [0] * 9
        for mk, val in dp.items():
            coeffs[mk.bit_count() // 2] += val
        tot = 0
        for k, ck in enumerate(coeffs):
            if ck:
                tot += ck * (t_num ** k) * (t_den ** (8 - k))
        return tot

    e1 = (vid(0, 0), vid(1, 0))
    e2 = (vid(0, 1), vid(1, 1))
    for t_num, t_den in ((1, 10), (1, 1), (10, 1)):
        m0 = m_poly_int([], t_num, t_den)
        m1 = m_poly_int(e1, t_num, t_den)
        m12 = m_poly_int(e1 + e2, t_num, t_den)
        # q = (t_num / t_den) * m1 / m0,  c = (t_num / t_den)^2 * m12 / m0
        # Check c * (1 - 2q + c) >= q^2 exactly via cross multiplication:
        #   q_num = t_num * m1, c_num = t_num^2 * m12, den0 = t_den * m0, den1 = t_den^2 * m0
        # Multiply both sides by (t_den^2 * m0)^2:
        lhs = (t_num * t_num * m12) * (t_den * t_den * m0 - 2 * t_num * t_den * m1 + t_num * t_num * m12)
        rhs = (t_num * t_den * m1) ** 2
        assert lhs >= rhs


def certify_lower_bound():
    verify_c_star_on_c4xc4()
    sys.stderr.write("[LO] Verified c*(1 - 2q + c) >= q^2 exactly on C_4 x C_4\n")

    SCALE = 10 ** 30
    SCALE2 = SCALE * SCALE
    # Partition [0, 1] into M equal subintervals [k/M, (k+1)/M].
    # For q in [q_lo, q_hi] subset (0, 1/6]:
    #   c_*(q) is strictly increasing (since f_q(u) = u^2 + (1-2q)u - q^2 decreases in q for u >= 0),
    #   q*(1-q) is strictly increasing on [0, 1/2],
    #   so 4*c_*(q)^2 / (q*(1-q)) >= 4*c_*(q_lo)^2 / (q_hi*(1-q_hi)) on the entire subinterval.
    M = 20000
    D = 6 * M
    D2 = D * D
    total_gap = 0  # sum of certified lower bounds on g'(p) in SCALE units (multiplied by 1/M at end)

    for k in range(1, M):
        # q_lo = k / D, q_hi = (k + 1) / D
        # disc = 1 - 4*q_lo + 8*q_lo^2 = (D^2 - 4*k*D + 8*k^2) / D^2
        disc_num = (D2 - 4 * k * D + 8 * k * k) * SCALE2
        s_up = isqrt_up(disc_num)  # ceil(D * sqrt(disc) * SCALE)
        u_up = (D - 2 * k) * SCALE  # D * (1 - 2*q_lo) * SCALE (exact integer!)
        # c_*(q_lo) = 2*q_lo^2 / ((1 - 2*q_lo) + sqrt(disc))
        #           = (2*k^2 / D) / (D*(1 - 2*q_lo) + D*sqrt(disc))
        # In SCALE units: c_dn = floor(2 * k^2 * SCALE^2 / (D * (u_up + s_up)))
        c_dn = (2 * k * k * SCALE2) // (D * (u_up + s_up))
        # Explicitly verify defining quadratic inequality: c_dn * (1 - 2*q_lo + c_dn) <= q_lo^2
        assert c_dn * c_dn * D2 + c_dn * (D - 2 * k) * D * SCALE <= k * k * SCALE2

        # x_dn / SCALE <= 4 * c_dn^2 / (q_hi * (1 - q_hi))
        x_dn = (4 * c_dn * c_dn * D2) // ((k + 1) * (D - (k + 1)) * SCALE)
        assert 0 <= x_dn < SCALE

        # (1/2) * ln(1 / (1 - x)) = sum_{m>=1} x^m / (2m) >= sum_{m=1}^{20} x_dn^m / (2m)
        g_dn = 0
        xp = x_dn
        for m in range(1, 21):
            g_dn += xp // (2 * m)
            xp = (xp * x_dn) // SCALE
        total_gap += g_dn

    # Divide total_gap by M (floor) to get certified lower bound on integral_0^1 g'(p) dp in SCALE units
    gap_1e30 = total_gap // M
    hi_scale = 10 ** 40
    # Certified lower bound on (1/2) * ln(5^5 / 6^4) = (1/2) * ln(3125 / 1296)
    ms_1e40 = ln_rat_dn_hi(3125, 1296, hi_scale) // 2
    ms_1e30 = ms_1e40 // (10 ** 10)
    lo_1e30 = ms_1e30 + gap_1e30

    sys.stderr.write(f"[LO] Minc-Schrijver: 0.{ms_1e30 // (10 ** 15):015d}\n")
    sys.stderr.write(f"[LO] Certified gap:  0.{gap_1e30 // (10 ** 15):015d}\n")
    sys.stderr.write(f"[LO] Certified l_3 >= 0.{lo_1e30 // (10 ** 15):015d}\n")
    # Truncate (floor) to 10 decimal digits
    lo_1e10 = lo_1e30 // (10 ** 20)
    return f"0.{lo_1e10:010d}"


# ==============================================================================
# PART 2: Certified Upper Bound (Eisenstein N = 19 (1,1,1) transfer matrix)
# ==============================================================================

def verify_trace_identity_2x2x4():
    """Explicit sanity assertion that M(G_H) == Tr(T_{2,2}^H) on m=2, n=2, H=4 (16 vertices)."""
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
        dp2 = {0: 1}
        tmp = S
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            ndp2 = {}
            for used, cnt in dp2.items():
                for v in fnbrs[u]:
                    b = 1 << v
                    if (W & b) and not (used & b):
                        k = used | b
                        ndp2[k] = ndp2.get(k, 0) + cnt
            dp2 = ndp2
        return dp2.get(W, 0)

    D = 1 << N
    T = [[bip_m(S, full ^ Sp) for Sp in range(D)] for S in range(D)]
    T2 = [[sum(T[i][k] * T[k][j] for k in range(D) if T[i][k]) for j in range(D)] for i in range(D)]
    T4 = [[sum(T2[i][k] * T2[k][j] for k in range(D) if T2[i][k]) for j in range(D)] for i in range(D)]
    M_trace = sum(T4[i][i] for i in range(D))
    assert M_direct == M_trace == 4752


def build_eisenstein_slice(a, b):
    """Build quotient Z^2 / <(a, b), (-b, a+b)> of index N = a^2 + a*b + b^2 and its 3N symmetries."""
    det = a * a + a * b + b * b

    def reduce_vec(x, y):
        c1 = (x * (a + b) + y * b) // det
        c2 = (a * y - b * x) // det
        best = None
        for d1 in (c1 - 1, c1, c1 + 1):
            for d2 in (c2 - 1, c2, c2 + 1):
                rx = x - (d1 * a - d2 * b)
                ry = y - (d1 * b + d2 * (a + b))
                nrm = rx * rx - rx * ry + ry * ry
                cand = (nrm, rx, ry)
                if best is None or cand < best:
                    best = cand
        return (best[1], best[2])

    seen = {(0, 0): 0}
    queue = [(0, 0)]
    while queue:
        x, y = queue.pop()
        for dx, dy in ((1, 0), (0, 1), (-1, 0), (0, -1), (1, -1), (-1, 1)):
            r = reduce_vec(x + dx, y + dy)
            if r not in seen:
                seen[r] = len(seen)
                queue.append(r)
    assert len(seen) == det
    verts = [None] * det
    for k, v in seen.items():
        verts[v] = k

    # Forward neighbors for slice k -> k+1: +e_x, +e_y, +e_z -> (x+1,y), (x,y+1), (x,y)
    fnbrs = [[seen[reduce_vec(x + 1, y)], seen[reduce_vec(x, y + 1)], seen[reduce_vec(x, y)]]
             for x, y in verts]
    # Verify H_Lambda is simple 3-regular bipartite
    assert all(len(set(ns)) == 3 for ns in fnbrs)
    indeg = [0] * det
    for ns in fnbrs:
        for v in ns:
            indeg[v] += 1
    assert all(d == 3 for d in indeg)

    # Verify the underlying 3D torus G_H is simple (no self-loops or parallel edges) for all even H >= 4:
    # the edge vectors e_x, e_y, e_z and their pairwise differences project to (dx, dy) with |dx|, |dy| <= 2.
    for dx in range(-2, 3):
        for dy in range(-2, 3):
            if (dx, dy) != (0, 0):
                rx, ry = reduce_vec(dx, dy)
                if (rx, ry) == (0, 0):
                    raise AssertionError(f"Short lattice vector {(dx, dy)}")

    # 3-fold rotation: x -> y -> z -> x gives rot_l(x,y) = (-x-y, x) on L and
    # rot_r(x,y) = (-x-y+1, x) = trans_{(1,0)}(rot_l(x,y)) on R.
    rot_l = [seen[reduce_vec(-x - y, x)] for x, y in verts]
    rot_r = [seen[reduce_vec(-x - y + 1, x)] for x, y in verts]
    tr10 = [seen[reduce_vec(x + 1, y)] for x, y in verts]
    assert rot_r == [tr10[rot_l[i]] for i in range(det)]
    assert len(set(rot_l)) == det
    for i in range(det):
        assert {rot_r[j] for j in fnbrs[i]} == set(fnbrs[rot_l[i]])

    rot_l2 = [rot_l[rot_l[i]] for i in range(det)]
    gens = [list(range(det)), rot_l, rot_l2]
    perms = []
    for tx, ty in verts:
        tr = [seen[reduce_vec(x + tx, y + ty)] for x, y in verts]
        tr_r = [seen[reduce_vec(x + tx, y + ty)] for x, y in verts]
        for i in range(det):
            assert {tr_r[j] for j in fnbrs[i]} == set(fnbrs[tr[i]])
        for g in gens:
            perms.append([tr[g[i]] for i in range(det)])
    assert len(perms) == 3 * det
    return det, fnbrs, perms


def verify_orbit_reduction_13():
    """Explicit sanity assertion that orbit-reduced B1, B2 match ALL 286 unreduced states of N=13, s=3."""
    N, fnbrs, perms = build_eisenstein_slice(3, 1)
    full = (1 << N) - 1
    fbits = [(1 << ns[0], 1 << ns[1], 1 << ns[2]) for ns in fnbrs]

    def apply_p(p, mk):
        val = 0
        for i in range(N):
            if (mk >> i) & 1:
                val |= 1 << p[i]
        return val

    def dp_match(S):
        dp = {0: 1}
        tmp = S
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            b0, b1, b2 = fbits[u]
            ndp = {}
            for used, cnt in dp.items():
                if not (used & b0):
                    k = used | b0
                    ndp[k] = ndp.get(k, 0) + cnt
                if not (used & b1):
                    k = used | b1
                    ndp[k] = ndp.get(k, 0) + cnt
                if not (used & b2):
                    k = used | b2
                    ndp[k] = ndp.get(k, 0) + cnt
            dp = ndp
        return dp

    states = [mk for mk in range(1 << N) if mk.bit_count() == 3]
    orb = {}
    reps = []
    for mk in states:
        if mk not in orb:
            oid = len(reps)
            reps.append(mk)
            for p in perms:
                orb[apply_p(p, mk)] = oid
    u_orb = [(i * 37 + 13) % 97 + 1 for i in range(len(reps))]
    v_orb = [(i * 53 + 29) % 89 + 1 for i in range(len(reps))]
    b1_ref = [sum(cnt * u_orb[orb[used]] for used, cnt in dp_match(S).items()) for S in reps]
    b2_ref = [sum(cnt * v_orb[orb[full ^ used]] for used, cnt in dp_match(full ^ S).items()) for S in reps]
    for S in states:
        oid = orb[S]
        assert sum(cnt * u_orb[orb[used]] for used, cnt in dp_match(S).items()) == b1_ref[oid]
        assert sum(cnt * v_orb[orb[full ^ used]] for used, cnt in dp_match(full ^ S).items()) == b2_ref[oid]


def certify_upper_bound():
    verify_trace_identity_2x2x4()
    sys.stderr.write("[HI] Verified M(G_{2,2,4}) == Tr(T_{2,2}^4) == 4752\n")
    verify_orbit_reduction_13()
    sys.stderr.write("[HI] Verified exact orbit reduction on (3,1) N=13, s=3 (all 286 states)\n")

    N, fnbrs, perms = build_eisenstein_slice(3, 2)
    assert N == 19
    full = (1 << N) - 1
    fbits = [(1 << ns[0], 1 << ns[1], 1 << ns[2]) for ns in fnbrs]

    # Precompute 7-bit lookup tables for fast permutation application
    chunks = []
    for p in perms:
        c = []
        for off in range(0, N, 7):
            hi = min(7, N - off)
            tab = [0] * (1 << hi)
            for mk in range(1 << hi):
                val = 0
                for j in range(hi):
                    if (mk >> j) & 1:
                        val |= 1 << p[off + j]
                tab[mk] = val
            c.append((off, (1 << hi) - 1, tab))
        chunks.append(c)

    def build_orbits(s):
        orb = {}
        reps = []
        mk = (1 << s) - 1
        while mk <= full:
            if mk not in orb:
                oid = len(reps)
                reps.append(mk)
                for ch in chunks:
                    val = 0
                    for off, mask, tab in ch:
                        val |= tab[(mk >> off) & mask]
                    orb[val] = oid
            if s == 0:
                break
            c = mk & -mk
            rr = mk + c
            if rr > full:
                break
            mk = (((rr ^ mk) >> 2) // c) | rr
        return reps, orb

    def build_transition_rows(src_masks, dst_orb, flip_used):
        """Orbit-grouped sparse rows for S -> (full ^ used if flip_used else used)."""
        rows = []
        for S in src_masks:
            dp = {0: 1}
            tmp = S
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                tmp ^= lsb
                b0, b1, b2 = fbits[u]
                ndp = {}
                ndp_get = ndp.get
                for used, cnt in dp.items():
                    if not (used & b0):
                        k = used | b0
                        ndp[k] = ndp_get(k, 0) + cnt
                    if not (used & b1):
                        k = used | b1
                        ndp[k] = ndp_get(k, 0) + cnt
                    if not (used & b2):
                        k = used | b2
                        ndp[k] = ndp_get(k, 0) + cnt
                dp = ndp
            acc = {}
            acc_get = acc.get
            if flip_used:
                for used, cnt in dp.items():
                    oid = dst_orb[full ^ used]
                    acc[oid] = acc_get(oid, 0) + cnt
            else:
                for used, cnt in dp.items():
                    oid = dst_orb[used]
                    acc[oid] = acc_get(oid, 0) + cnt
            rows.append(list(acc.items()))
        return rows

    def row_sum_exact(U):
        dp = {0: 1}
        tmp = U
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            b0, b1, b2 = fbits[u]
            ndp = {}
            ndp_get = ndp.get
            for used, cnt in dp.items():
                if not (used & b0):
                    k = used | b0
                    ndp[k] = ndp_get(k, 0) + cnt
                if not (used & b1):
                    k = used | b1
                    ndp[k] = ndp_get(k, 0) + cnt
                if not (used & b2):
                    k = used | b2
                    ndp[k] = ndp_get(k, 0) + cnt
            dp = ndp
        return sum(dp.values())

    def propose_uv_int(b1, b2, vscale=10 ** 12, iters=32):
        Ks = len(b1)
        uf = [1.0] * Ks
        vf = [1.0] * Ks
        for _ in range(iters):
            nvf = [sum(w * uf[j] for j, w in row) for row in b1]
            s1 = max(nvf)
            nvf = [x / s1 for x in nvf]
            nuf = [sum(w * nvf[j] for j, w in row) for row in b2]
            s2 = max(nuf)
            uf = [x / s2 for x in nuf]
            vf = nvf
        r1 = max(sum(w * uf[j] for j, w in row) / vf[i] for i, row in enumerate(b1))
        r2 = max(sum(w * vf[j] for j, w in row) / uf[i] for i, row in enumerate(b2))
        alpha = (r2 / r1) ** 0.5
        ui = [max(1, int(x * alpha * vscale + 0.5)) for x in uf]
        vi = [max(1, int(x * vscale + 0.5)) for x in vf]
        return ui, vi

    # --- Dominant sector s = 9 (coupled to 19 - 9 = 10) ---
    reps9, orb9 = build_orbits(9)
    b1_9 = build_transition_rows(reps9, orb9, flip_used=False)
    b2_9 = build_transition_rows([full ^ W for W in reps9], orb9, flip_used=True)
    ui9, vi9 = propose_uv_int(b1_9, b2_9)
    # Exact rational upper bound: mu = max(max_i (B1 u)_i / v_i, max_i (B2 v)_i / u_i)
    mu_num, mu_den = 0, 1
    for i, row in enumerate(b1_9):
        tv = sum(w * ui9[j] for j, w in row)
        if tv * mu_den > mu_num * vi9[i]:
            mu_num, mu_den = tv, vi9[i]
    for i, row in enumerate(b2_9):
        tv = sum(w * vi9[j] for j, w in row)
        if tv * mu_den > mu_num * ui9[i]:
            mu_num, mu_den = tv, ui9[i]
    # Explicit exact re-verification on all orbits of sector s = 9, 10
    assert mu_num > 0 and mu_den > 0
    assert all(x > 0 for x in ui9) and all(x > 0 for x in vi9)
    for i, row in enumerate(b1_9):
        assert sum(w * ui9[j] for j, w in row) * mu_den <= mu_num * vi9[i]
    for i, row in enumerate(b2_9):
        assert sum(w * vi9[j] for j, w in row) * mu_den <= mu_num * ui9[i]
    sys.stderr.write(f"[HI] Sector s=9,10 (K={len(reps9)}): EXACT rho <= {mu_num}/{mu_den}\n")

    # --- Coupled sectors s = 7, 8 (to 12, 11): two-vector exact integer Collatz-Wielandt ---
    for s in (7, 8):
        reps_s, orb_s = build_orbits(s)
        b1 = build_transition_rows(reps_s, orb_s, flip_used=False)
        b2 = build_transition_rows([full ^ W for W in reps_s], orb_s, flip_used=True)
        ui, vi = propose_uv_int(b1, b2)
        assert all(x > 0 for x in ui) and all(x > 0 for x in vi)
        for i, row in enumerate(b1):
            assert sum(w * ui[j] for j, w in row) * mu_den <= mu_num * vi[i], f"s={s} B1 fail {i}"
        for i, row in enumerate(b2):
            assert sum(w * vi[j] for j, w in row) * mu_den <= mu_num * ui[i], f"s={s} B2 fail {i}"
        sys.stderr.write(f"[HI] Sector s={s},{19-s} (K={len(reps_s)}): EXACT rho <= mu certified!\n")

    # --- Small sectors s = 0..6 (coupled to 19 - s): exact infinity-norm row-sum bound ---
    for s in range(7):
        reps_s, _ = build_orbits(s)
        max_rs_b = max(row_sum_exact(full ^ W) for W in reps_s)
        assert (3 ** s) * max_rs_b * (mu_den * mu_den) <= mu_num * mu_num
        sys.stderr.write(f"[HI] Sector s={s},{19-s} (K={len(reps_s)}): EXACT 3^{s}*{max_rs_b} <= mu^2\n")

    # Certified exact integer upper bound on (1/19) * ln(mu_num / mu_den)
    hi_scale = 10 ** 40
    ln_mu_up = ln_rat_up_hi(mu_num, mu_den, hi_scale)
    hi_1e40 = -(-ln_mu_up // 19)
    step = 10 ** 30
    hi_1e10 = -(-hi_1e40 // step)
    hi_str = f"0.{hi_1e10:010d}"
    sys.stderr.write(f"[HI] Certified (1/19)*ln(mu) <= 0.{hi_1e40 // (10 ** 25):015d}\n")
    sys.stderr.write(f"[HI] Certified l_3 <= {hi_str}\n")
    return hi_str


def main():
    lo_str = certify_lower_bound()
    hi_str = certify_upper_bound()
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
