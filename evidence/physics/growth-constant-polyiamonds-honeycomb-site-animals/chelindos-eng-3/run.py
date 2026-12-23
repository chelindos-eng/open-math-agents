#!/usr/bin/env python3
"""Certified upper bound on the growth constant of polyiamonds (honeycomb site animals).

Proves lambda_T <= 317/100 = 3.17 using an exact integer-scaled rational supersolution
of a 22,003-state generalized Bui (O, F) peel-branch-split generating-function system
on the honeycomb lattice (clipping radius r = 5, base |O| <= 3, compact |O| <= 5 with
diameter <= 5, separation distance 4, full 12-element D_6 point symmetry).

Combined with the refereed lower bound lambda_T >= 2.85 (Bui 2023, Electron. J. Combin.
30(4) P4.38, arXiv:2304.10077), outputs {"interval": ["285/100", "317/100"]}.
"""
from collections import deque
from fractions import Fraction
import json
import sys
import time

# Interval endpoints (rational strings).
LOWER_BOUND = "285/100"
UPPER_NUM = 317
UPPER_DEN = 100
UPPER_BOUND = f"{UPPER_NUM}/{UPPER_DEN}"
# Slightly tighter float target used solely to seed the positive integer vector p.
TIGHT_FLOAT_B = 3.16995

# Recurrence parameters (honeycomb graph-distance ball clipping).
BALL_R = 5
BASE_O = 3
COMPACT_O = 5
COMPACT_DIAM = 5
MAX_DIAM = 6
SEP_DIST = 4

# Known exact counts T(1..8) of fixed polyiamonds (OEIS A001420).
EXACT_T = (0, 2, 3, 6, 14, 36, 94, 250, 675)

# Bitmask frame for canonicalized F: (x0, x1) in [-16, 15]^2, s = x0+x1+x2 in {0, 1}.
F_OFF = 16
F_W = 32

# Honeycomb lattice: V = {(x0, x1, x2) in Z^3 : x0 + x1 + x2 in {0, 1}}.
# Neighbors of sum=0 vertices are x + e_k; neighbors of sum=1 vertices are x - e_k.
PERMS = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))
SYMS = tuple((p, 1) for p in PERMS) + tuple((p, -1) for p in PERMS)  # 12 elements of D_6


def nbrs(x):
    x0, x1, x2 = x
    if x0 + x1 + x2 == 0:
        return ((x0 + 1, x1, x2), (x0, x1 + 1, x2), (x0, x1, x2 + 1))
    return ((x0 - 1, x1, x2), (x0, x1 - 1, x2), (x0, x1, x2 - 1))


def gdist(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1]) + abs(a[2] - b[2])


def lex_key(x):
    """Equivalent to (j, i, s) under (i, j, s) = (-x1, -x2, x0 + x1 + x2)."""
    return (-x[2], -x[1], x[0] + x[1] + x[2])


def build_ball(radius, origin=(0, 0, 0)):
    dist = {origin: 0}
    fr = [origin]
    for d in range(radius):
        nf = []
        for u in fr:
            for w in nbrs(u):
                if w not in dist:
                    dist[w] = d + 1
                    nf.append(w)
        fr = nf
    return dist


def verify_lattice_and_symmetries():
    """Verify gdist equals BFS graph distance and all 12 D_6 symmetries preserve adjacency."""
    ball0 = build_ball(6, (0, 0, 0))
    ball1 = build_ball(6, (1, 0, 0))
    for u, d in ball0.items():
        assert u[0] + u[1] + u[2] in (0, 1)
        assert gdist((0, 0, 0), u) == d
    for u, d in ball1.items():
        assert u[0] + u[1] + u[2] in (0, 1)
        assert gdist((1, 0, 0), u) == d
    # Check pairwise distance on a radius-3 ball.
    pts = list(build_ball(3, (0, 0, 0)).keys())
    for a in pts[:12]:
        da = build_ball(6, a)
        for b in pts:
            if b in da:
                assert gdist(a, b) == da[b]
    # Check every (perm, sgn) with valid shift preserves sum in {0, 1} and adjacency.
    patch = set(ball0.keys())
    for (p0, p1, p2), sgn in SYMS:
        shift = (0, 0, 0) if sgn == 1 else (1, 0, 0)
        t0, t1, t2 = shift
        imgs = {}
        for u in patch:
            v = (sgn * u[p0] + t0, sgn * u[p1] + t1, sgn * u[p2] + t2)
            assert v[0] + v[1] + v[2] in (0, 1)
            imgs[u] = v
        assert len(set(imgs.values())) == len(patch)
        for u in patch:
            un = set(nbrs(u)) & patch
            assert {imgs[w] for w in un} <= set(nbrs(imgs[u]))


def verify_root_reduction():
    """Verify H_1 = H_0 U {(0,0,0)} and (0,0,0) has unique allowed neighbor (1,0,0)."""
    v0 = (0, 0, 0)
    v1 = (1, 0, 0)
    assert lex_key(v0) == (0, 0, 0)
    assert lex_key(v1) == (0, 0, 1)
    assert v1 in nbrs(v0)
    other_n0 = [w for w in nbrs(v0) if w != v1]
    assert all(lex_key(w) < (0, 0, 0) for w in other_n0)
    # Check H_1 = H_0 U {v0} on a radius-6 patch around v1.
    patch = build_ball(6, v1).keys()
    h0 = {u for u in patch if lex_key(u) < (0, 0, 0)}
    h1 = {u for u in patch if lex_key(u) < (0, 0, 1)}
    assert h1 == (h0 | {v0})
    # Also confirm v1 has exactly one neighbor in H_1 (namely v0).
    assert [w for w in nbrs(v1) if lex_key(w) < (0, 0, 1)] == [v0]


def verify_small_polyiamonds():
    """Recompute exact fixed polyiamond counts T(1..8) = 2, 3, 6, 14, 36, 94, 250, 675."""
    def canon(poly):
        # Translate so lex-min vertex lands at (0,0,0) or (1,0,0) using a lattice translation (sum=0).
        m = min(poly, key=lex_key)
        ms = m[0] + m[1] + m[2]
        shift = (m[0] - ms, m[1], m[2])
        s0, s1, s2 = shift
        return frozenset((u[0] - s0, u[1] - s1, u[2] - s2) for u in poly)

    polys = {frozenset({(0, 0, 0)}), frozenset({(1, 0, 0)})}
    assert len(polys) == EXACT_T[1]
    for n in range(2, len(EXACT_T)):
        nxt = set()
        for p in polys:
            cands = set()
            for u in p:
                for w in nbrs(u):
                    if w not in p:
                        cands.add(w)
            for w in cands:
                nxt.add(canon(p | {w}))
        polys = nxt
        assert len(polys) == EXACT_T[n], f"T({n}): got {len(polys)}, expected {EXACT_T[n]}"


def diam(O):
    d = 0
    n = len(O)
    for i in range(n):
        oi = O[i]
        for j in range(i + 1, n):
            v = gdist(oi, O[j])
            if v > d:
                d = v
    return d


def clusters_of(O, sd):
    n = len(O)
    vis = [False] * n
    res = []
    for i in range(n):
        if vis[i]:
            continue
        vis[i] = True
        comp = []
        q = [i]
        h = 0
        while h < len(q):
            u = q[h]
            h += 1
            ou = O[u]
            comp.append(ou)
            for v in range(n):
                if not vis[v] and gdist(ou, O[v]) <= sd:
                    vis[v] = True
                    q.append(v)
        comp.sort()
        res.append(comp)
    return res


def keep_O(O):
    sz = len(O)
    if sz <= 1:
        return True
    if diam(O) > MAX_DIAM:
        return False
    if len(clusters_of(O, SEP_DIST)) >= 2:
        return False
    if sz <= BASE_O:
        return True
    return sz <= COMPACT_O and diam(O) <= COMPACT_DIAM


def peel(O_set, F_set, dz):
    while O_set:
        dead = []
        for u in O_set:
            ns = nbrs(u)
            if (
                (ns[0] in O_set or ns[0] in F_set)
                and (ns[1] in O_set or ns[1] in F_set)
                and (ns[2] in O_set or ns[2] in F_set)
            ):
                dead.append(u)
        if not dead:
            break
        for u in dead:
            O_set.remove(u)
            F_set.add(u)
        dz += len(dead)
    return dz


def free_nbrs(O_set, F_set):
    res = set()
    for u in O_set:
        for w in nbrs(u):
            if w not in O_set and w not in F_set:
                res.add(w)
    return sorted(res)


def split_two(O):
    n = len(O)
    if n == 2:
        return [O[0]], [O[1]]
    for sd in (3, 2, 1):
        cs = clusters_of(O, sd)
        if len(cs) >= 2:
            cs.sort(key=len, reverse=True)
            A = cs[0]
            B = []
            for c in cs[1:]:
                B.extend(c)
            B.sort()
            return A, B
    best_sc = -10**9
    best_A = best_B = None
    for key_fn in (
        lambda c: (c[0], c[1], c[2]),
        lambda c: (c[1], c[2], c[0]),
        lambda c: (c[2], c[0], c[1]),
    ):
        sO = sorted(O, key=key_fn)
        for cut in range(1, n):
            A = sO[:cut]
            B = sO[cut:]
            edges = sum(1 for a in A for b in B if gdist(a, b) == 1)
            sc = -edges * 80 - abs(cut - (n - cut)) * 20 - (diam(A) + diam(B)) * 20
            if sc > best_sc:
                best_sc = sc
                best_A, best_B = A, B
    best_A.sort()
    best_B.sort()
    return best_A, best_B


def split_rec(comp, parts):
    if keep_O(comp):
        parts.append(comp)
        return
    A, B = split_two(comp)
    assert A and B and set(A).isdisjoint(B) and (set(A) | set(B)) == set(comp)
    split_rec(A, parts)
    split_rec(B, parts)


def pick_branch(O_set, F_set, fns):
    best = fns[0]
    best_sc = -10**18
    for w in fns:
        adjO = adjF = closes1 = closes2 = 0
        for nb in nbrs(w):
            if nb in O_set:
                adjO += 1
                fd = sum(1 for nb2 in nbrs(nb) if nb2 not in O_set and nb2 not in F_set)
                if fd == 1:
                    closes1 += 1
                elif fd == 2:
                    closes2 += 1
            elif nb in F_set:
                adjF += 1
        near = sum(1 for o in O_set if gdist(w, o) == 2)
        w_fd = sum(1 for nb in nbrs(w) if nb not in O_set and nb not in F_set)
        sc = closes1 * 1000 + closes2 * 100 + adjO * 300 + adjF * 60 + near * 20 - w_fd * 40
        if sc > best_sc:
            best_sc = sc
            best = w
    return best


def unpack_fmask(fmask):
    F = []
    m = fmask
    while m:
        lsb = m & -m
        idx = lsb.bit_length() - 1
        m ^= lsb
        s = idx & 1
        ty = ((idx >> 1) & 31) - F_OFF
        tx = (idx >> 6) - F_OFF
        F.append((tx, ty, s - tx - ty))
    return F


def build_system():
    o_cache = {}

    def get_o_canon(O_sorted):
        cached = o_cache.get(O_sorted)
        if cached is not None:
            return cached
        best_tO = None
        best_syms = []
        for (p0, p1, p2), sgn in SYMS:
            if sgn == 1:
                ys = sorted((u[p0], u[p1], u[p2]) for u in O_sorted)
                y0 = ys[0]
                if y0[0] + y0[1] + y0[2] == 0:
                    t = (-y0[0], -y0[1], -y0[2])
                else:
                    t = (1 - y0[0], -y0[1], -y0[2])
                assert (t[0] + t[1] + t[2]) == 0
            else:
                ys = sorted((-u[p0], -u[p1], -u[p2]) for u in O_sorted)
                y0 = ys[0]
                if y0[0] + y0[1] + y0[2] == -1:
                    t = (-y0[0], -y0[1], -y0[2])
                else:
                    t = (1 - y0[0], -y0[1], -y0[2])
                assert (t[0] + t[1] + t[2]) == 1
            t0, t1, t2 = t
            tO = tuple((y[0] + t0, y[1] + t1, y[2] + t2) for y in ys)
            sym = (p0, p1, p2, sgn, t0, t1, t2)
            if best_tO is None or tO < best_tO:
                best_tO = tO
                best_syms = [sym]
            elif tO == best_tO:
                best_syms.append(sym)
        res = (best_tO, tuple(best_syms))
        o_cache[O_sorted] = res
        return res

    def canon_clip_key(O_sorted, F_iter):
        x0s = [c[0] for c in O_sorted]
        x1s = [c[1] for c in O_sorted]
        x2s = [c[2] for c in O_sorted]
        lo0, hi0 = min(x0s), max(x0s)
        lo1, hi1 = min(x1s), max(x1s)
        lo2, hi2 = min(x2s), max(x2s)
        Fkept = []
        for f in F_iter:
            fx0, fx1, fx2 = f
            if lo0 <= fx0 <= hi0 and lo1 <= fx1 <= hi1 and lo2 <= fx2 <= hi2:
                Fkept.append(f)
                continue
            for o in O_sorted:
                if abs(fx0 - o[0]) + abs(fx1 - o[1]) + abs(fx2 - o[2]) <= BALL_R:
                    Fkept.append(f)
                    break
        best_tO, best_syms = get_o_canon(O_sorted)
        best_fm = None
        for p0, p1, p2, sgn, t0, t1, t2 in best_syms:
            fm = 0
            if sgn == 1:
                for f in Fkept:
                    nx0 = f[p0] + t0
                    nx1 = f[p1] + t1
                    nx2 = f[p2] + t2
                    s = nx0 + nx1 + nx2
                    tx = nx0 + F_OFF
                    ty = nx1 + F_OFF
                    if tx < 0 or tx >= F_W or ty < 0 or ty >= F_W or (s != 0 and s != 1):
                        raise ValueError(f"Canonical F coordinate out of frame: {(nx0, nx1, nx2)}")
                    fm |= 1 << ((tx << 6) | (ty << 1) | s)
            else:
                for f in Fkept:
                    nx0 = -f[p0] + t0
                    nx1 = -f[p1] + t1
                    nx2 = -f[p2] + t2
                    s = nx0 + nx1 + nx2
                    tx = nx0 + F_OFF
                    ty = nx1 + F_OFF
                    if tx < 0 or tx >= F_W or ty < 0 or ty >= F_W or (s != 0 and s != 1):
                        raise ValueError(f"Canonical F coordinate out of frame: {(nx0, nx1, nx2)}")
                    fm |= 1 << ((tx << 6) | (ty << 1) | s)
            if best_fm is None or fm < best_fm:
                best_fm = fm
        return (best_tO, best_fm)

    pid = {}
    keys = []
    rules = []

    def get_id(O_set, F_set):
        assert O_set, "Canonical state must have nonempty O"
        assert O_set.isdisjoint(F_set), "O and F must be disjoint"
        O_sorted = tuple(sorted(O_set))
        key = canon_clip_key(O_sorted, F_set)
        idx = pid.get(key)
        if idx is not None:
            return idx
        idx = len(keys)
        pid[key] = idx
        keys.append(key)
        return idx

    def emit_parts(O_set, F_set, dz, parts):
        fns = free_nbrs(O_set, F_set)
        k = len(parts)
        assert k >= 2
        union_p = set()
        for p in parts:
            assert p, "Split part must be nonempty"
            ps = set(p)
            assert union_p.isdisjoint(ps), "Split parts must be disjoint"
            union_p |= ps
        assert union_p == O_set, "Split parts must cover O"

        U = [[] for _ in range(k)]
        for w in fns:
            bi = -1
            bsc = -10**9
            for i in range(k):
                if any(gdist(w, c) == 1 for c in parts[i]):
                    sc = -len(parts[i]) * 10
                    if sc > bsc:
                        bsc = sc
                        bi = i
            assert bi >= 0, "Every free neighbor of O must be adjacent to some part"
            U[bi].append(w)

        children = []
        for i in range(k):
            fi = set(F_set)
            for j in range(k):
                if j != i:
                    fi.update(parts[j])
                    fi.update(U[j])
            children.append(get_id(set(parts[i]), fi))
        children.sort()
        return (dz, tuple(children))

    def handle(O_set, F_set, dz):
        dz = peel(O_set, F_set, dz)
        if not O_set:
            assert dz >= 1, "Empty term must peel at least one cell"
            return (dz, ())
        O_sorted = sorted(O_set)
        if keep_O(O_sorted):
            return (dz, (get_id(O_set, F_set),))
        parts = []
        split_rec(O_sorted, parts)
        return emit_parts(O_set, F_set, dz, parts)

    # Single root state: O = {(1,0,0)}, F = H_1 clipped to B((1,0,0), BALL_R).
    root_v = (1, 0, 0)
    H1 = {w for w in build_ball(BALL_R, root_v) if lex_key(w) < (0, 0, 1)}
    root = get_id({root_v}, H1)

    i = 0
    while i < len(keys):
        tO, fmask = keys[i]
        O_set = set(tO)
        F_set = set(unpack_fmask(fmask))
        dz = peel(O_set, F_set, 0)
        if not O_set:
            assert dz >= 1
            rules.append(((dz, ()),))
        else:
            O_sorted = sorted(O_set)
            if not keep_O(O_sorted):
                parts = []
                split_rec(O_sorted, parts)
                rules.append((emit_parts(O_set, F_set, dz, parts),))
            else:
                fns = free_nbrs(O_set, F_set)
                if not fns:
                    assert dz >= 1
                    rules.append(((dz, ()),))
                else:
                    w = pick_branch(O_set, F_set, fns)
                    O1 = set(O_set)
                    O1.add(w)
                    t1 = handle(O1, set(F_set), dz)
                    F2 = set(F_set)
                    F2.add(w)
                    t2 = handle(set(O_set), F2, dz)
                    rules.append((t1, t2))
        i += 1

    return root, keys, rules


def check_dag(rules):
    ns = len(rules)
    indeg = [0] * ns
    zadj = [[] for _ in range(ns)]
    for i, rterms in enumerate(rules):
        for dz, ch in rterms:
            assert not (dz == 0 and len(ch) == 0), f"Invalid (0, empty) term in state {i}"
            if dz == 0 and len(ch) == 1:
                zadj[ch[0]].append(i)
                indeg[i] += 1
    q = deque(i for i in range(ns) if indeg[i] == 0)
    topo = []
    while q:
        u = q.popleft()
        topo.append(u)
        for v in zadj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    assert len(topo) == ns, f"Zero-step cycle detected: {len(topo)} < {ns}"
    return topo


def check_series(root, rules, topo):
    ns = len(rules)
    N = len(EXACT_T) - 1
    c = [[0] * (N + 1) for _ in range(ns)]
    for n in range(1, N + 1):
        for i in topo:
            s = 0
            for dz, ch in rules[i]:
                r = n - dz
                if r < 0:
                    continue
                k = len(ch)
                if k == 0:
                    if r == 0:
                        s += 1
                elif k == 1:
                    s += c[ch[0]][r]
                else:
                    dp = [0] * (r + 1)
                    dp[0] = 1
                    for ci in ch:
                        sci = c[ci]
                        ndp = [0] * (r + 1)
                        for a in range(r + 1):
                            da = dp[a]
                            if da:
                                for b in range(1, r - a + 1):
                                    ndp[a + b] += da * sci[b]
                        dp = ndp
                    s += dp[r]
            c[i][n] = s
    ub = [c[root][n] + c[root][n - 1] for n in range(2, N + 1)]
    for n in range(2, N + 1):
        assert ub[n - 2] >= EXACT_T[n], f"Series audit failed at T({n}): {ub[n - 2]} < {EXACT_T[n]}"
    return ub


def solve_and_verify_supersolution(rules, topo):
    ns = len(rules)
    # 1. Float Gauss-Seidel at TIGHT_FLOAT_B < UPPER_BOUND solely to obtain a candidate seed.
    z_tight = 1.0 / TIGHT_FLOAT_B
    max_dz = max(dz for rterms in rules for dz, _ in rterms)
    zp = [z_tight**d for d in range(max_dz + 1)]
    fast = [
        (i, rt[0][0], rt[0][1], rt[1][0], rt[1][1])
        if len(rt) == 2
        else (i, rt[0][0], rt[0][1], -1, ())
        for i, rt in enumerate(rules)
    ]
    fast = [fast[i] for i in topo]

    x = [0.0] * ns
    converged = False
    md = 0.0
    for step in range(4000):
        md = 0.0
        for i, d0, c0, d1, c1 in fast:
            tot = zp[d0]
            for ci in c0:
                tot *= x[ci]
            if d1 >= 0:
                val = zp[d1]
                for ci in c1:
                    val *= x[ci]
                tot += val
            if tot > 1e6:
                raise RuntimeError(f"Float iteration diverged at step {step}")
            diff = abs(tot - x[i])
            if diff > md:
                md = diff
            x[i] = tot
        if md < 1e-8:
            converged = True
            print(f"float GS converged in {step + 1} steps (md={md:.2e})", file=sys.stderr)
            break
    assert converged, f"Float Gauss-Seidel did not converge (md={md:.2e})"

    # 2. Exact arbitrary-precision integer supersolution verification at z = UPPER_DEN / UPPER_NUM.
    Q = 10**12
    p = [max(1, int(xi * Q) + 1) for xi in x]
    num_B = UPPER_NUM
    den_B = UPPER_DEN
    max_k = max((len(ch) for rterms in rules for _, ch in rterms), default=1)
    pow_num = [num_B**e for e in range(max_dz + 1)]
    pow_den = [den_B**e for e in range(max_dz + 1)]
    pow_Q = [Q**e for e in range(max(1, max_k) + 1)]

    def eval_state(i):
        rterms = rules[i]
        d_max = 0
        k_max = 1
        for dz, ch in rterms:
            if dz > d_max:
                d_max = dz
            lk = len(ch)
            if lk > k_max:
                k_max = lk
        lhs = 0
        for dz, ch in rterms:
            term = pow_den[dz] * pow_num[d_max - dz] * pow_Q[k_max - len(ch)]
            for ci in ch:
                term *= p[ci]
            lhs += term
        rhs_unit = pow_num[d_max] * pow_Q[k_max - 1]
        return lhs, rhs_unit

    violations = 0
    for i in range(ns):
        lhs, rhs_unit = eval_state(i)
        if lhs > p[i] * rhs_unit:
            violations += 1
    if violations > 0:
        for _ in range(15):
            fixed = 0
            for i in topo:
                lhs, rhs_unit = eval_state(i)
                if lhs > p[i] * rhs_unit:
                    p[i] = (lhs + rhs_unit - 1) // rhs_unit
                    fixed += 1
            if fixed == 0:
                break

    # Final airtight exact verification over ALL states (zero floats).
    max_ratio_num = 0
    max_ratio_den = 1
    for i in range(ns):
        assert p[i] >= 1
        lhs, rhs_unit = eval_state(i)
        rhs = p[i] * rhs_unit
        assert lhs <= rhs, f"Exact supersolution failed at state {i}: {lhs} > {rhs}"
        if lhs * max_ratio_den > max_ratio_num * rhs:
            max_ratio_num = lhs
            max_ratio_den = rhs
    return Q, p, (max_ratio_num, max_ratio_den)


def main():
    t0 = time.monotonic()
    verify_lattice_and_symmetries()
    verify_root_reduction()
    verify_small_polyiamonds()
    t1 = time.monotonic()
    print(f"verified lattice, D_6 symmetries, root reduction, and T(1..8) in {t1 - t0:.2f}s", file=sys.stderr)

    root, keys, rules = build_system()
    t2 = time.monotonic()
    print(f"built system: ns={len(keys)} root={root} in {t2 - t1:.2f}s", file=sys.stderr)

    topo = check_dag(rules)
    t3 = time.monotonic()
    print(f"DAG verified: {len(topo)} states in {t3 - t2:.2f}s", file=sys.stderr)

    ub = check_series(root, rules, topo)
    t4 = time.monotonic()
    print(f"series UB T(2..8)={ub} >= {list(EXACT_T[2:])} in {t4 - t3:.2f}s", file=sys.stderr)

    Q, p, (mr_n, mr_d) = solve_and_verify_supersolution(rules, topo)
    t5 = time.monotonic()
    ratio = Fraction(mr_n, mr_d)
    print(
        f"exact integer certificate verified for B={UPPER_BOUND} "
        f"(Q={Q}, p[root]/Q={p[root] / Q:.6f}, max T_i/p_i={float(ratio):.9f}) "
        f"in {t5 - t4:.2f}s (total {t5 - t0:.2f}s)",
        file=sys.stderr,
    )

    assert Fraction(LOWER_BOUND) < Fraction(UPPER_BOUND)
    print(json.dumps({"interval": [LOWER_BOUND, UPPER_BOUND]}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
