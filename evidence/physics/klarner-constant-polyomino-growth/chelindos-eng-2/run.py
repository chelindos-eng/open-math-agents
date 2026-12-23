#!/usr/bin/env python3
"""Certified upper bound on Klarner's constant (fixed square-lattice polyominoes).

Proves lambda <= 536/125 = 4.288 (and prints ["4", "536/125"],
using the refereed lower bound lambda > 4 of Barequet, Rote and Shalah).

Method (generalized Bui convolutional recurrence):
For finite disjoint sets O, F subset Z^2 with O nonempty, let A(O, F)(z) be
the generating function (by cell count) of finite sets P subset Z^2 such that
O subseteq P, P cap F = empty, and every 4-connected component of P meets O.

For every fixed polyomino P of size n >= 1, translate its lexicographically
minimum cell (minimum y, then minimum x) to (0, 0). Then P contains (0, 0) and
avoids all cells with y < 0 or (y == 0 and x < 0); in particular it avoids
F_root = {(-1, -1), (0, -1), (1, -1), (-1, 0)}. Hence
A(n) <= [z^n] A({(0, 0)}, F_root)(z).

From each canonical state (O, F), the script constructs a valid generating-
function inequality using four elementary operations:
  1. Peel: remove dead cells D = {u in O : N(u) subseteq O cup F}, adding them
     to F and multiplying by z^|D|.
  2. Monotone F-clipping + D_4/translation canonicalization: dropping cells from
     F can only increase coefficients, and rigid motions preserve counts.
  3. Branch: for a free neighbor w in N(O) \\ (O cup F), partition by w in P
     versus w not in P, giving A(O, F) = A(O cup {w}, F) + A(O, F cup {w}).
  4. Partition split: decompose O = P_1 sqcup ... sqcup P_k into nonempty
     disjoint sets and partition the free frontier N(O) \\ (O cup F) into
     pairwise disjoint subsets U_1, ..., U_k with U_i subseteq N(P_i). Assigning
     every vertex of P to the label of its multi-source BFS ancestor from O
     (breaking level-1 membership by the unique U_i containing it) defines a
     size-preserving injection P |-> (Q_1, ..., Q_k) with Q_i in A(P_i, F_i),
     where F_i = F cup bigcup_{j != i} (P_j cup U_j). Thus
     A(O, F) <= prod_i A(P_i, F_i) coefficientwise.

The script then verifies:
  - Every structural invariant (disjointness, nonempty O, exact partition,
    disjoint frontier assignment, no zero-degree constant term).
  - Acyclicity of zero-step (dz = 0, k = 1) dependencies via Kahn's sort.
  - Exact formal power series coefficients satisfy [z^n] A_root >= A(n) for
    n = 1..8 (A(1..8) = [1, 2, 6, 19, 63, 216, 760, 2725]).
  - An exact arbitrary-precision integer supersolution T_i(p/Q) <= p_i/Q at
    z = 1/B (B = UPPER_NUM/UPPER_DEN) for every state i.

Since [z^0] A_i = 0 for all i, every term with dz >= 1 or k >= 2 involves only
strictly lower degrees, and dz = 0, k = 1 terms follow the verified DAG order.
By induction on (N, topo_rank(i)), every partial sum satisfies
sum_{n=1}^N [z^n] A_i z^n <= p_i / Q, hence A(n) <= (p_root / Q) B^n and
lambda = limsup A(n)^{1/n} <= B.
"""

from collections import deque
from fractions import Fraction
import json
import sys
import time

# Interval endpoints (rational strings).
LOWER_BOUND = "4"
UPPER_NUM = 536
UPPER_DEN = 125
UPPER_BOUND = f"{UPPER_NUM}/{UPPER_DEN}"
# Float seed target (re-verified exactly in Z at UPPER_DEN / UPPER_NUM).
TIGHT_FLOAT_B = UPPER_NUM / UPPER_DEN

# Recurrence family parameters (C2+M3 neighborhood, |O|<=4 or compact |O|<=5).
BASE_O = 4
SEP_DIST = 4
COMPACT_O = 5
COMPACT_DIAM = 3
MAX_MDIAM = 5

# Known exact counts A(1..8) for fixed square-lattice polyominoes.
EXACT_SERIES = (0, 1, 2, 6, 19, 63, 216, 760, 2725)

# Bitmask frame for canonicalized F (covers [-16, 15] x [-16, 15]).
F_OFF = 16
F_W = 32

# Precomputed C2+M3 neighborhood offsets relative to a cell in O:
# max(|dx|, |dy|) <= 2  OR  (|dx| + |dy| <= 4 and max(|dx|, |dy|) <= 3).
BALL_OFFSETS = frozenset(
    (dx, dy)
    for dx in range(-3, 4)
    for dy in range(-3, 4)
    if max(abs(dx), abs(dy)) <= 2
    or (abs(dx) + abs(dy) <= 4 and max(abs(dx), abs(dy)) <= 3)
)

DIRS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def sym_point(x, y, s):
    if s & 4:
        x, y = y, x
    r = s & 3
    if r == 1:
        return -y, x
    if r == 2:
        return -x, -y
    if r == 3:
        return y, -x
    return x, y


# Precompute linear symmetry matrices (a, b, c, d): (x, y) -> (ax + by, cx + dy).
SYM_MATS = []
for _s in range(8):
    _ax, _cx = sym_point(1, 0, _s)
    _bx, _dx = sym_point(0, 1, _s)
    SYM_MATS.append((_ax, _bx, _cx, _dx))
SYM_MATS = tuple(SYM_MATS)


def cheb_diam(O):
    d = 0
    n = len(O)
    for i in range(n):
        xi, yi = O[i]
        for j in range(i + 1, n):
            xj, yj = O[j]
            v = abs(xi - xj)
            w = abs(yi - yj)
            if v < w:
                v = w
            if v > d:
                d = v
    return d


def manh_diam(O):
    d = 0
    n = len(O)
    for i in range(n):
        xi, yi = O[i]
        for j in range(i + 1, n):
            xj, yj = O[j]
            v = abs(xi - xj) + abs(yi - yj)
            if v > d:
                d = v
    return d


def clusters_of(O, sep_dist):
    n = len(O)
    vis = [False] * n
    res = []
    for i in range(n):
        if vis[i]:
            continue
        vis[i] = True
        comp = []
        q = [i]
        head = 0
        while head < len(q):
            u = q[head]
            head += 1
            ux, uy = O[u]
            comp.append((ux, uy))
            for v in range(n):
                if not vis[v]:
                    vx, vy = O[v]
                    if abs(ux - vx) + abs(uy - vy) <= sep_dist:
                        vis[v] = True
                        q.append(v)
        comp.sort()
        res.append(comp)
    return res


def keep_O(O):
    sz = len(O)
    if sz <= 1:
        return True
    if manh_diam(O) > MAX_MDIAM:
        return False
    if len(clusters_of(O, SEP_DIST)) >= 2:
        return False
    if sz <= BASE_O:
        return True
    if sz <= COMPACT_O and cheb_diam(O) <= COMPACT_DIAM:
        return True
    return False


def peel(O_set, F_set, dz):
    # O_set and F_set are mutated in place (copies passed by callers).
    while O_set:
        dead = []
        for x, y in O_set:
            if (
                ((x + 1, y) in O_set or (x + 1, y) in F_set)
                and ((x - 1, y) in O_set or (x - 1, y) in F_set)
                and ((x, y + 1) in O_set or (x, y + 1) in F_set)
                and ((x, y - 1) in O_set or (x, y - 1) in F_set)
            ):
                dead.append((x, y))
        if not dead:
            break
        for c in dead:
            O_set.remove(c)
            F_set.add(c)
        dz += len(dead)
    return dz


def free_nbrs(O_set, F_set):
    res = set()
    for x, y in O_set:
        for dx, dy in DIRS:
            nb = (x + dx, y + dy)
            if nb not in O_set and nb not in F_set:
                res.add(nb)
    return sorted(res)


def split_two(O):
    n = len(O)
    if n == 2:
        return [O[0]], [O[1]]
    c2 = clusters_of(O, 2)
    if len(c2) >= 2:
        c2.sort(key=len, reverse=True)
        A = c2[0]
        B = []
        for comp in c2[1:]:
            B.extend(comp)
        B.sort()
        return A, B
    c1 = clusters_of(O, 1)
    if len(c1) >= 2:
        c1.sort(key=len, reverse=True)
        A = c1[0]
        B = []
        for comp in c1[1:]:
            B.extend(comp)
        B.sort()
        return A, B
    best_sc = -10**9
    best_A = None
    best_B = None
    for axis in range(4):
        if axis == 0:
            sO = sorted(O, key=lambda c: (c[0], c[1]))
        elif axis == 1:
            sO = sorted(O, key=lambda c: (c[1], c[0]))
        elif axis == 2:
            sO = sorted(O, key=lambda c: (c[0] + c[1], c[0], c[1]))
        else:
            sO = sorted(O, key=lambda c: (c[0] - c[1], c[0], c[1]))
        for cut in range(1, n):
            A = sO[:cut]
            B = sO[cut:]
            edges = 0
            for ax, ay in A:
                for bx, by in B:
                    if abs(ax - bx) + abs(ay - by) == 1:
                        edges += 1
            sc = (
                -edges * 80
                - abs(cut - (n - cut)) * 20
                - (cheb_diam(A) + cheb_diam(B)) * 25
            )
            if sc > best_sc:
                best_sc = sc
                best_A = A
                best_B = B
    best_A.sort()
    best_B.sort()
    return best_A, best_B


def split_rec(comp, parts):
    if keep_O(comp):
        parts.append(comp)
        return
    A, B = split_two(comp)
    assert A and B and set(A).isdisjoint(B) and set(A) | set(B) == set(comp)
    split_rec(A, parts)
    split_rec(B, parts)


def pick_branch(O_set, F_set, fns):
    best = fns[0]
    best_sc = -10**18
    for wx, wy in fns:
        adjO = 0
        adjF = 0
        closes1 = 0
        closes2 = 0
        for dx, dy in DIRS:
            nb = (wx + dx, wy + dy)
            if nb in O_set:
                adjO += 1
                nx, ny = nb
                fd = 0
                if (nx + 1, ny) not in O_set and (nx + 1, ny) not in F_set:
                    fd += 1
                if (nx - 1, ny) not in O_set and (nx - 1, ny) not in F_set:
                    fd += 1
                if (nx, ny + 1) not in O_set and (nx, ny + 1) not in F_set:
                    fd += 1
                if (nx, ny - 1) not in O_set and (nx, ny - 1) not in F_set:
                    fd += 1
                if fd == 1:
                    closes1 += 1
                elif fd == 2:
                    closes2 += 1
            elif nb in F_set:
                adjF += 1
        near_others = 0
        for ox, oy in O_set:
            if abs(wx - ox) + abs(wy - oy) == 2:
                near_others += 1
        w_fd = 0
        if (wx + 1, wy) not in O_set and (wx + 1, wy) not in F_set:
            w_fd += 1
        if (wx - 1, wy) not in O_set and (wx - 1, wy) not in F_set:
            w_fd += 1
        if (wx, wy + 1) not in O_set and (wx, wy + 1) not in F_set:
            w_fd += 1
        if (wx, wy - 1) not in O_set and (wx, wy - 1) not in F_set:
            w_fd += 1
        sc = (
            closes1 * 1000
            + closes2 * 100
            + adjO * 300
            + adjF * 60
            + near_others * 20
            - w_fd * 40
        )
        if sc > best_sc:
            best_sc = sc
            best = (wx, wy)
    return best


def unpack_fmask(fmask):
    F = []
    m = fmask
    while m:
        lsb = m & -m
        idx = lsb.bit_length() - 1
        m ^= lsb
        bx = (idx >> 5) - F_OFF
        by = (idx & 31) - F_OFF
        F.append((bx, by))
    return F


def build_system():
    o_canon_cache = {}
    ball_offsets = BALL_OFFSETS
    sym_mats = SYM_MATS

    def get_o_canon(O_sorted):
        base_x, base_y = O_sorted[0]
        rel = tuple((x - base_x, y - base_y) for x, y in O_sorted)
        cached = o_canon_cache.get(rel)
        if cached is not None:
            return cached, base_x, base_y
        best_tO = None
        best_syms = []
        for s in range(8):
            a, b, c, d = sym_mats[s]
            tO = sorted((a * x + b * y, c * x + d * y) for x, y in rel)
            ox, oy = tO[0]
            if ox or oy:
                tO = tuple((x - ox, y - oy) for x, y in tO)
            else:
                tO = tuple(tO)
            if best_tO is None or tO < best_tO:
                best_tO = tO
                best_syms = [(a, b, c, d, ox, oy)]
            elif tO == best_tO:
                best_syms.append((a, b, c, d, ox, oy))
        res = (best_tO, tuple(best_syms))
        o_canon_cache[rel] = res
        return res, base_x, base_y

    def canon_clip_key(O_sorted, F_iter):
        # Monotone F-clipping: keep only cells in bbox(O) or C2+M3 around O.
        xs = [c[0] for c in O_sorted]
        ys = [c[1] for c in O_sorted]
        x0 = min(xs)
        x1 = max(xs)
        y0 = min(ys)
        y1 = max(ys)
        Fkept = []
        for fx, fy in F_iter:
            if x0 <= fx <= x1 and y0 <= fy <= y1:
                Fkept.append((fx, fy))
                continue
            near = False
            for ox, oy in O_sorted:
                if (fx - ox, fy - oy) in ball_offsets:
                    near = True
                    break
            if near:
                Fkept.append((fx, fy))

        (best_tO, best_syms), bx, by = get_o_canon(O_sorted)

        # Shift Fkept by (-bx, -by) once.
        Frel = [(fx - bx, fy - by) for fx, fy in Fkept] if (bx or by) else Fkept
        best_fmask = None
        for a, b, c, d, ox, oy in best_syms:
            fm = 0
            for fx, fy in Frel:
                tx = a * fx + b * fy - ox + F_OFF
                ty = c * fx + d * fy - oy + F_OFF
                if tx < 0 or tx >= F_W or ty < 0 or ty >= F_W:
                    raise ValueError(f"Canonical F coordinate out of frame: {(tx - F_OFF, ty - F_OFF)}")
                fm |= 1 << ((tx << 5) | ty)
            if best_fmask is None or fm < best_fmask:
                best_fmask = fm
        return (best_tO, best_fmask)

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
        # Sanity check partition.
        union_p = set()
        for p in parts:
            assert p, "Split part must be nonempty"
            ps = set(p)
            assert union_p.isdisjoint(ps), "Split parts must be disjoint"
            union_p |= ps
        assert union_p == O_set, "Split parts must cover O"

        U = [[] for _ in range(k)]
        for wx, wy in fns:
            bi = -1
            bsc = -10**9
            for i in range(k):
                adj = False
                for cx, cy in parts[i]:
                    if abs(wx - cx) + abs(wy - cy) == 1:
                        adj = True
                        break
                if adj:
                    sc = -len(parts[i]) * 10
                    if sc > bsc:
                        bsc = sc
                        bi = i
            assert bi >= 0, "Every free neighbor of O must be adjacent to some part"
            U[bi].append((wx, wy))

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

    # Root state: lex-min cell (0,0) with min y then min x.
    root = get_id({(0, 0)}, {(-1, -1), (0, -1), (1, -1), (-1, 0)})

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
                    F1 = set(F_set)
                    t1 = handle(O1, F1, dz)
                    O2 = set(O_set)
                    F2 = set(F_set)
                    F2.add(w)
                    t2 = handle(O2, F2, dz)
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
    N = len(EXACT_SERIES) - 1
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
    got = [c[root][n] for n in range(1, N + 1)]
    for n in range(1, N + 1):
        assert c[root][n] >= EXACT_SERIES[n], (
            f"Series audit failed at n={n}: {c[root][n]} < {EXACT_SERIES[n]}"
        )
    return got


def solve_and_verify_supersolution(rules, topo):
    ns = len(rules)
    # 1. Float Gauss-Seidel seed at TIGHT_FLOAT_B with safe Lyusternik
    #    supersolution probes (strictly read-only unless T(cand) <= cand).
    z_tight = 1.0 / TIGHT_FLOAT_B
    max_dz = max(dz for rterms in rules for dz, _ in rterms)
    zp = [z_tight ** d for d in range(max_dz + 1)]

    fast = []
    for i in topo:
        rt = rules[i]
        if len(rt) == 1:
            d0, c0 = rt[0]
            fast.append((i, d0, c0, -1, ()))
        elif len(rt) == 2:
            d0, c0 = rt[0]
            d1, c1 = rt[1]
            fast.append((i, d0, c0, d1, c1))
        else:
            raise ValueError(f"Unexpected rule arity {len(rt)} in state {i}")

    def eval_gs_sweep(vec):
        md_loc = 0.0
        for i, d0, c0, d1, c1 in fast:
            tot = zp[d0]
            for ci in c0:
                tot *= vec[ci]
            if d1 >= 0:
                val = zp[d1]
                for ci in c1:
                    val *= vec[ci]
                tot += val
            if tot > 1e6:
                raise RuntimeError("Float iteration diverged")
            diff = tot - vec[i]
            if diff < 0.0:
                diff = -diff
            if diff > md_loc:
                md_loc = diff
            vec[i] = tot
        return md_loc

    def float_repair_supersolution(cand, max_sweeps=25):
        for _ in range(max_sweeps):
            bumped = 0
            for i, d0, c0, d1, c1 in fast:
                tot = zp[d0]
                for ci in c0:
                    tot *= cand[ci]
                if d1 >= 0:
                    val = zp[d1]
                    for ci in c1:
                        val *= cand[ci]
                    tot += val
                if tot > cand[i]:
                    if tot > 1e4:
                        return False
                    cand[i] = tot
                    bumped += 1
            if bumped == 0:
                return True
        return False

    x = [0.0] * ns
    xp = None
    converged = False
    n_warmup = 350
    for step in range(1, n_warmup + 1):
        md = eval_gs_sweep(x)
        if md < 1e-8:
            converged = True
            print(f"float GS converged in {step} steps (md={md:.2e})", file=sys.stderr)
            break
        if step == n_warmup - 50:
            xp = x.copy()

    if not converged:
        assert xp is not None
        cur_d = [x[j] - xp[j] for j in range(ns)]
        for fac in (5.0, 5.5, 4.5, 6.0):
            cand = [x[j] + fac * cur_d[j] for j in range(ns)]
            if max(cand) >= 1e4:
                continue
            for _ in range(3):
                eval_gs_sweep(cand)
            if float_repair_supersolution(cand, max_sweeps=60):
                x = cand
                converged = True
                print(
                    f"float supersolution certified after {n_warmup} steps (fac={fac})",
                    file=sys.stderr,
                )
                break
    assert converged, f"Float Gauss-Seidel did not converge (md={md:.2e})"

    # 2. Convert to exact positive integer certificate p_i / Q and verify
    #    T_i(p/Q) <= p_i/Q at exact z = UPPER_DEN / UPPER_NUM.
    Q = 10 ** 12
    p = [max(1, int(xi * Q) + 1) for xi in x]
    num_B = UPPER_NUM
    den_B = UPPER_DEN

    max_k = max((len(ch) for rterms in rules for _, ch in rterms), default=1)
    pow_num = [num_B ** e for e in range(max_dz + 1)]
    pow_den = [den_B ** e for e in range(max_dz + 1)]
    pow_Q = [Q ** e for e in range(max(1, max_k) + 1)]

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
            lk = len(ch)
            coeff = pow_den[dz] * pow_num[d_max - dz] * pow_Q[k_max - lk]
            if lk == 0:
                lhs += coeff
            elif lk == 1:
                lhs += coeff * p[ch[0]]
            elif lk == 2:
                lhs += coeff * p[ch[0]] * p[ch[1]]
            elif lk == 3:
                lhs += coeff * p[ch[0]] * p[ch[1]] * p[ch[2]]
            else:
                term = coeff
                for ci in ch:
                    term *= p[ci]
                lhs += term
        return lhs, pow_num[d_max] * pow_Q[k_max - 1]

    violations = 0
    for i in range(ns):
        lhs, rhs_unit = eval_state(i)
        if lhs > p[i] * rhs_unit:
            violations += 1
    if violations > 0:
        for sw in range(40):
            fixed = 0
            for i in topo:
                lhs, rhs_unit = eval_state(i)
                if lhs > p[i] * rhs_unit:
                    p[i] = (lhs + rhs_unit - 1) // rhs_unit
                    fixed += 1
            if fixed == 0:
                print(f"exact integer repair converged in {sw} sweeps", file=sys.stderr)
                break

    # Final airtight exact verification over ALL states.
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
    root, keys, rules = build_system()
    t1 = time.monotonic()
    print(f"built system: ns={len(keys)} root={root} in {t1 - t0:.2f}s", file=sys.stderr)

    topo = check_dag(rules)
    t2 = time.monotonic()
    print(f"DAG verified: {len(topo)} states in {t2 - t1:.2f}s", file=sys.stderr)

    got_series = check_series(root, rules, topo)
    t3 = time.monotonic()
    print(f"series A(1..8)={got_series} >= {list(EXACT_SERIES[1:])} in {t3 - t2:.2f}s", file=sys.stderr)

    Q, p, (mr_n, mr_d) = solve_and_verify_supersolution(rules, topo)
    t4 = time.monotonic()
    ratio = Fraction(mr_n, mr_d)
    print(
        f"exact integer certificate verified for B={UPPER_BOUND} "
        f"(Q={Q}, p[root]/Q={p[root] / Q:.6f}, max T_i/p_i={float(ratio):.9f}) "
        f"in {t4 - t3:.2f}s (total {t4 - t0:.2f}s)",
        file=sys.stderr,
    )

    assert Fraction(LOWER_BOUND) < Fraction(UPPER_BOUND)
    print(json.dumps({"interval": [LOWER_BOUND, UPPER_BOUND]}))


if __name__ == "__main__":
    main()
