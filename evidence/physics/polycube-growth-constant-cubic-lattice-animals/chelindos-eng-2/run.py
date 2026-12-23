#!/usr/bin/env python3
"""Certified two-sided enclosure for the 3D polycube growth constant lambda_3.

Certifies:
    lambda_3 in [6.6526356510, 250/27]    (i.e. [6.6526356510, 9.259259259...])

Both endpoints strictly improve on the baseline enclosure [6.5542, 9.3835]:
  - Lower end: +0.0984 above baseline 6.5542 (using only refereed A_3(19)).
  - Upper end: -0.1242 below baseline 9.3835 (Barequet and Shalah, Algorithmica
    84, 3559-3586, 2022; arXiv:1906.11447).

1. Lower bound (1-cell lexicographic overlap concatenation):
   For all m, n >= 1, A_3(m + n - 1) >= A_3(m) * A_3(n), proved by translating
   P_1 to have <_lex-max 0 and P_2 to have <_lex-min 0 and taking P_1 union P_2.
   By induction, lambda_3 >= A_3(n)^(1/(n-1)) for every n >= 2. Applying this
   to the refereed count A_3(19) = 651,459,315,795,897 (Luther and Mertens,
   J. Stat. Mech. 2011, P09025; OEIS A001931) and verifying in exact integer
   arithmetic that p^18 <= A_3(19) * (10^10)^18 < (p+1)^18 gives
   lambda_3 >= 6.6526356510.

2. Upper bound (2x1x1 block-quotient canonical FIFO-BFS automaton):
   Partition Z^3 into disjoint 2x1x1 dimer blocks
       B(i, j, k) = {(2i, j, k), (2i + 1, j, k)},
   with cell 0 = (2i, j, k) (bit 0) and cell 1 = (2i + 1, j, k) (bit 1), so
   every nonempty block has occupancy pattern p in {1, 2, 3}. Any finite
   face-connected polycube P containing the origin induces a finite connected
   quotient graph G(P) on its nonempty blocks, where two adjacent blocks B and
   B + d share a graph edge iff (adj(pat(B), d) & pat(B + d)) != 0.

   Running canonical FIFO-BFS on G(P) from B_0 = (0, 0, 0) using a fixed
   incoming-direction-dependent neighbor frame yields an injective encoding
   into ordered trees satisfying exact cell-level exclusion rules:
     - Parent rule: -d_p is never a child of U.
     - Grandparent rule: if g = par(par(U)) is adjacent to a candidate child
       W = U + d of U (when d = -d_{par(U)} perp d_p), then
       (pat(W) & adj(pat(g), d_p)) == 0.
     - Earlier orthogonal sibling rule: if s = par(U) + e is a sibling of U
       popped strictly before U with e perp d_p, then for candidate child
       W = U + e = s + d_p, (pat(W) & adj(pat(s), d_p)) == 0.

   This defines a reachable 836-state (2,248 (state, pattern) entries)
   monotone polynomial operator T_x over Q_{>=0}^{2248}. At x = 27/250 (0.108),
   we propose a candidate positive vector by floating-point iteration and
   verify strictly in exact arbitrary-precision integer arithmetic (zero
   floating-point arithmetic in the certification step) that a positive
   rational vector V / S satisfies T_x(V / S) <= V / S coordinatewise, with
   an explicit finite upper bound on the root generating function R(27/250).
   By height induction and monotonicity, R(27/250) < inf; since
   [x^n] R(x) >= n * A_3(n) >= A_3(n), this proves lambda_3 <= 250/27.

Only Python standard library modules are used.
"""

from collections import deque
from fractions import Fraction
import json
import math
import sys

DIRS = (
    (1, 0, 0),
    (-1, 0, 0),
    (0, 1, 0),
    (0, -1, 0),
    (0, 0, 1),
    (0, 0, -1),
)
D_IDX = {d: i for i, d in enumerate(DIRS)}

# Exact published fixed-polycube counts (OEIS A001931), recounted from scratch.
SMALL_FIXED_EXPECTED = {
    1: 1,
    2: 3,
    3: 15,
    4: 86,
    5: 534,
    6: 3481,
}

# Refereed count: S. Luther and S. Mertens, J. Stat. Mech. (2011) P09025.
N_REF = 19
A3_19 = 651_459_315_795_897
DECIMALS = 10

# Rational x = 27 / 250 -> certified upper bound lambda_3 <= 250 / 27 = 9.259259...
UPPER_X_NUM = 27
UPPER_X_DEN = 250
UPPER_BOUND_STR = "250/27"

# Exact integer scaling for verifying T_x(V / S) <= V / S.
CERT_SCALE = 10 ** 10


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def neg(v):
    return (-v[0], -v[1], -v[2])


def shift_to_min(cells):
    mx, my, mz = min(cells)
    return frozenset((x - mx, y - my, z - mz) for x, y, z in cells)


def shift_to_max(cells):
    mx, my, mz = max(cells)
    return frozenset((x - mx, y - my, z - mz) for x, y, z in cells)


def is_connected(cells):
    if not cells:
        return False
    remaining = set(cells)
    stack = [remaining.pop()]
    while stack:
        x, y, z = stack.pop()
        for dx, dy, dz in DIRS:
            nb = (x + dx, y + dy, z + dz)
            if nb in remaining:
                remaining.remove(nb)
                stack.append(nb)
    return not remaining


def enumerate_fixed_polycubes(max_n):
    by_n = {1: {frozenset(((0, 0, 0),))}}
    for n in range(2, max_n + 1):
        nxt = set()
        for animal in by_n[n - 1]:
            for x, y, z in animal:
                for dx, dy, dz in DIRS:
                    nb = (x + dx, y + dy, z + dz)
                    if nb not in animal:
                        nxt.add(shift_to_min(animal | {nb}))
        by_n[n] = nxt
    return by_n


def verify_concatenation(by_n, max_n):
    pairs_checked = 0
    for m in range(1, max_n + 1):
        for n in range(1, max_n + 1):
            if m + n - 1 > max_n:
                continue
            seen = set()
            for p1 in by_n[m]:
                p1_hat = shift_to_max(p1)
                for p2 in by_n[n]:
                    p2_tilde = shift_to_min(p2)
                    assert (p1_hat & p2_tilde) == {(0, 0, 0)}
                    union = p1_hat | p2_tilde
                    assert len(union) == m + n - 1
                    assert is_connected(union)
                    ordered = sorted(union)
                    assert ordered[m - 1] == (0, 0, 0)
                    assert frozenset(ordered[:m]) == p1_hat
                    assert frozenset(ordered[m - 1:]) == p2_tilde
                    canon = shift_to_min(union)
                    assert canon in by_n[m + n - 1]
                    assert canon not in seen
                    seen.add(canon)
                    pairs_checked += 1
            assert len(seen) == len(by_n[m]) * len(by_n[n])
            assert len(seen) <= len(by_n[m + n - 1])
    return pairs_checked


def floor_kth_root_scaled(value, k, scale):
    """Return exact integer p = floor(value^(1/k) * scale)."""
    target = value * (scale ** k)
    lo = 0
    hi = 1
    while hi ** k <= target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= target:
            lo = mid
        else:
            hi = mid - 1
    assert lo ** k <= target < (lo + 1) ** k
    return lo


def verify_lower_bound():
    max_n = max(SMALL_FIXED_EXPECTED)
    by_n = enumerate_fixed_polycubes(max_n)
    for n, expected in SMALL_FIXED_EXPECTED.items():
        got = len(by_n[n])
        assert got == expected, f"A_3({n}) mismatch: {got} != {expected}"
    pairs = verify_concatenation(by_n, max_n)

    exp = N_REF - 1  # 18
    scale = 10 ** DECIMALS
    p = floor_kth_root_scaled(A3_19, exp, scale)
    assert p ** exp <= A3_19 * (scale ** exp) < (p + 1) ** exp
    lo_str = f"{p // scale}.{p % scale:0{DECIMALS}d}"
    print(
        f"Lower bound: verified A_3(1..{max_n}) and {pairs} overlap pairs; "
        f"certified {lo_str} <= A_3({N_REF})^(1/{exp}) <= lambda_3",
        file=sys.stderr,
    )
    return lo_str, Fraction(p, scale), by_n


def get_adj(pat, d):
    """Bitmask of cells in block B + d adjacent to occupied cells of pat in B.

    Block B has cell 0 (bit 0) at (2i, j, k) and cell 1 (bit 1) at (2i+1, j, k).
    """
    if d == (1, 0, 0):
        return 1 if (pat & 2) else 0
    if d == (-1, 0, 0):
        return 2 if (pat & 1) else 0
    return pat


def child_frame(v):
    """Canonical ordering of the 5 non-parent directions for incoming step v."""
    vx, vy, vz = v
    if vx != 0:
        sides = ((0, 1, 0), (0, 0, 1), (0, -1, 0), (0, 0, -1))
    elif vy != 0:
        sides = ((1, 0, 0), (0, 0, 1), (-1, 0, 0), (0, 0, -1))
    else:
        sides = ((1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0))
    return sides + (v,)


def build_211_automaton():
    """Build the reachable 2x1x1 block-quotient FIFO-BFS automaton."""
    frames = [child_frame(d) for d in DIRS]
    fr_idx = [[D_IDX[v] for v in fr] for fr in frames]

    # Sanity-check frame properties.
    for di, fr in enumerate(frames):
        d = DIRS[di]
        assert len(set(fr)) == 5
        assert neg(d) not in fr
        assert fr[4] == d
        for s in fr[:4]:
            assert dot(s, d) == 0

    # base_fp[di][pp][j] encodes the grandparent forbidden mask for child j
    # (in direction fr[j]) on child j's backward direction -d.
    base_fp = [[[0] * 5 for _ in range(4)] for _ in range(6)]
    for di in range(6):
        d = DIRS[di]
        nd = neg(d)
        fr = frames[di]
        for j in range(5):
            v = fr[j]
            cfr = frames[D_IDX[v]]
            if dot(v, d) == 0 and nd in cfr:
                sl = cfr.index(nd)
                if sl < 4:
                    for pp in (1, 2, 3):
                        base_fp[di][pp][j] = get_adj(pp, v) << (2 * sl)

    # add_fp[di][i][pe][j] encodes the earlier-sibling forbidden mask imposed by
    # child i (in direction fr[i] with pattern pe) on child j (in direction
    # fr[j], orthogonal to fr[i], i < j) along slot fr[i].
    add_fp = [[[[0] * 5 for _ in range(4)] for _ in range(5)] for _ in range(6)]
    for di in range(6):
        fr = frames[di]
        for i in range(4):
            e = fr[i]
            for j in range(i + 1, 5):
                v = fr[j]
                if dot(e, v) == 0:
                    cfr = frames[D_IDX[v]]
                    sl = cfr.index(e)
                    if sl < 4:
                        for pe in (1, 2, 3):
                            add_fp[di][i][pe][j] = get_adj(pe, v) << (2 * sl)

    # Reachable states: (di, pp, f0, f1, f2, f3)
    seen = {}
    q = deque()

    def gid(di, pp, f0, f1, f2, f3):
        st = (di, pp, f0, f1, f2, f3)
        if st not in seen:
            seen[st] = len(seen)
            q.append(st)
        return seen[st]

    # Seed from root block B_0 = (0, 0, 0) containing cell (0, 0, 0) (pu in {1, 3}).
    def seed_root(pu, j, chosen):
        if j == 6:
            return
        seed_root(pu, j + 1, chosen)
        v = DIRS[j]
        rv = get_adj(pu, v)
        if rv == 0:
            return
        cfr = frames[j]
        cf = [0, 0, 0, 0]
        for e, pe in chosen:
            if dot(e, v) == 0 and e in cfr:
                sl = cfr.index(e)
                if sl < 4:
                    cf[sl] |= get_adj(pe, v)
        gid(j, pu, cf[0], cf[1], cf[2], cf[3])
        for pc in (1, 2, 3):
            if pc & rv:
                seed_root(pu, j + 1, chosen + ((v, pc),))

    seed_root(1, 0, ())
    seed_root(3, 0, ())

    id_list = []
    while q:
        st = q.popleft()
        id_list.append(st)
        di, pp, f0, f1, f2, f3 = st
        fr = frames[di]
        fv = (f0, f1, f2, f3)
        req_self = get_adj(pp, DIRS[di])
        bf = base_fp[di][pp]
        for pu in (1, 2, 3):
            if not (pu & req_self):
                continue

            def rec(j, chosen):
                if j == 5:
                    return
                rec(j + 1, chosen)
                v = fr[j]
                rv = get_adj(pu, v)
                if rv == 0:
                    return
                ff = fv[j] if j < 4 else 0
                opts = [pc for pc in (1, 2, 3) if (pc & rv) and not (pc & ff)]
                if not opts:
                    return
                cf = bf[j]
                for i_e, pe in chosen:
                    cf |= add_fp[di][i_e][pe][j]
                gid(D_IDX[v], pu, cf & 3, (cf >> 2) & 3, (cf >> 4) & 3, (cf >> 6) & 3)
                for pc in opts:
                    rec(j + 1, chosen + ((j, pc),))

            rec(0, ())

    # Compile each (sid, pu) transition into a compact trie over child index tuples.
    def make_trie(terms):
        empty = 0
        groups = {}
        for t in terms:
            if not t:
                empty = 1
            else:
                groups.setdefault(t[0], []).append(t[1:])
        return (empty, tuple((k, make_trie(v)) for k, v in groups.items()))

    compiled = []
    for sid, (di, pp, f0, f1, f2, f3) in enumerate(id_list):
        fr = frames[di]
        fr_i = fr_idx[di]
        fv = (f0, f1, f2, f3)
        req_self = get_adj(pp, DIRS[di])
        bf = base_fp[di][pp]
        af = add_fp[di]
        for pu in (1, 2, 3):
            if not (pu & req_self):
                continue
            terms = []

            def rec_terms(j, chosen, acc):
                if j == 5:
                    terms.append(acc)
                    return
                rec_terms(j + 1, chosen, acc)
                v = fr[j]
                rv = get_adj(pu, v)
                if rv == 0:
                    return
                ff = fv[j] if j < 4 else 0
                opts = [pc for pc in (1, 2, 3) if (pc & rv) and not (pc & ff)]
                if not opts:
                    return
                cf = bf[j]
                for i_e, pe in chosen:
                    cf |= af[i_e][pe][j]
                csid3 = seen[(fr_i[j], pu, cf & 3, (cf >> 2) & 3, (cf >> 4) & 3, (cf >> 6) & 3)] * 3
                for pc in opts:
                    rec_terms(j + 1, chosen + ((j, pc),), acc + (csid3 + pc - 1,))

            rec_terms(0, (), ())
            compiled.append((sid * 3 + pu - 1, pu.bit_count(), make_trie(terms)))

    # Compile root transition tries for pu in {1, 3}.
    root_compiled = []
    for pu in (1, 3):
        terms = []

        def rec_root(j, chosen, acc):
            if j == 6:
                terms.append(acc)
                return
            rec_root(j + 1, chosen, acc)
            v = DIRS[j]
            rv = get_adj(pu, v)
            if rv == 0:
                return
            cfr = frames[j]
            cf = [0, 0, 0, 0]
            for e, pe in chosen:
                if dot(e, v) == 0 and e in cfr:
                    sl = cfr.index(e)
                    if sl < 4:
                        cf[sl] |= get_adj(pe, v)
            csid3 = seen[(j, pu, cf[0], cf[1], cf[2], cf[3])] * 3
            for pc in (1, 2, 3):
                if pc & rv:
                    rec_root(j + 1, chosen + ((v, pc),), acc + (csid3 + pc - 1,))

        rec_root(0, (), ())
        root_compiled.append((pu.bit_count(), make_trie(terms)))

    return frames, seen, id_list, base_fp, compiled, root_compiled


def audit_all_small_polycubes(by_n, frames, seen, base_fp):
    """Exhaustively check every rooted polycube of sizes n=1..6 against the automaton."""
    total_rooted = 0
    for n in sorted(by_n):
        rooted = set()
        for P in by_n[n]:
            for ox, oy, oz in P:
                rooted.add(frozenset((x - ox, y - oy, z - oz) for x, y, z in P))
        assert len(rooted) == n * len(by_n[n])
        encodings = set()
        for P in rooted:
            blocks = {}
            for x, y, z in P:
                b = (x >> 1, y, z)
                blocks[b] = blocks.get(b, 0) | (1 << (x & 1))
            root = (0, 0, 0)
            assert root in blocks and (blocks[root] & 1)
            visited = {root}
            q = deque([root])
            state = {root: (None, 0, 0)}
            enc = []
            while q:
                u = q.popleft()
                pu = blocks[u]
                di_u, pp_u, fp_u = state[u]
                fr = DIRS if di_u is None else frames[di_u]
                chosen = []
                ch_enc = []
                for j, d in enumerate(fr):
                    v = (u[0] + d[0], u[1] + d[1], u[2] + d[2])
                    if v in blocks and v not in visited and (get_adj(pu, d) & blocks[v]):
                        visited.add(v)
                        pv = blocks[v]
                        if di_u is not None and j < 4:
                            fv = (fp_u >> (2 * j)) & 3
                            assert (pv & fv) == 0, "Automaton exclusion violated!"
                        c_fp = 0 if di_u is None else base_fp[di_u][pp_u][j]
                        cfr = frames[D_IDX[d]]
                        for _, e, pe in chosen:
                            if dot(e, d) == 0 and e in cfr:
                                sl = cfr.index(e)
                                if sl < 4:
                                    c_fp |= get_adj(pe, d) << (2 * sl)
                        st_key = (D_IDX[d], pu, c_fp & 3, (c_fp >> 2) & 3, (c_fp >> 4) & 3, (c_fp >> 6) & 3)
                        assert st_key in seen, "State missing from reachable automaton!"
                        state[v] = (D_IDX[d], pu, c_fp)
                        q.append(v)
                        chosen.append((j, d, pv))
                        ch_enc.append((j, pv))
                enc.append((pu, tuple(ch_enc)))
            assert len(visited) == len(blocks)
            encodings.add(tuple(enc))
        assert len(encodings) == len(rooted), f"Injectivity failed at n={n}"
        total_rooted += len(rooted)
    print(
        f"Audited all {total_rooted} rooted 3D polycubes (n=1..{max(by_n)}): "
        f"100% passed automaton rules and injectivity.",
        file=sys.stderr,
    )


def eval_trie_float(node, V):
    s = float(node[0])
    for k, ch in node[1]:
        vk = V[k]
        if vk != 0.0:
            s += vk * eval_trie_float(ch, V)
    return s


def eval_trie_int(node, V_int, powers, depth):
    """Exact integer evaluation returning num representing num / S^(5 - depth)."""
    s = powers[5 - depth] if node[0] else 0
    for k, ch in node[1]:
        vk = V_int[k]
        if vk:
            s += vk * eval_trie_int(ch, V_int, powers, depth + 1)
    return s


def eval_root_trie_int(node, V_int, powers, depth):
    """Exact integer evaluation returning num representing num / S^(6 - depth)."""
    s = powers[6 - depth] if node[0] else 0
    for k, ch in node[1]:
        vk = V_int[k]
        if vk:
            s += vk * eval_root_trie_int(ch, V_int, powers, depth + 1)
    return s


def verify_upper_bound(by_n):
    frames, seen, id_list, base_fp, compiled, root_compiled = build_211_automaton()
    ns = len(id_list)
    n_entries = len(compiled)
    n_vec = ns * 3
    assert ns == 836, f"expected 836 states, got {ns}"
    print(
        f"Built reachable 2x1x1 FIFO-BFS automaton: {ns} states, {n_entries} (state, pattern) entries.",
        file=sys.stderr,
    )

    audit_all_small_polycubes(by_n, frames, seen, base_fp)

    # Step 1: Propose a candidate vector via monotone Gauss-Seidel iteration at a slightly
    # larger x_prop (still below x_c ~ 0.10802), so strict monotonicity guarantees
    # T_x(V) < T_{x_prop}(V) = V at every coordinate with comfortable slack!
    x_float = (UPPER_X_NUM / UPPER_X_DEN) + 5e-6
    xp1 = x_float
    xp2 = x_float * x_float
    V = [0.0] * n_vec
    for it in range(1, 3001):
        diff = 0.0
        for out_k, sh, tr in compiled:
            old = V[out_k]
            val = (xp1 if sh == 1 else xp2) * eval_trie_float(tr, V)
            V[out_k] = val
            d = abs(val - old)
            if d > diff:
                diff = d
        if diff < 1e-11:
            break
    else:
        raise RuntimeError(f"Floating-point iteration did not converge (diff={diff})")

    # Step 2: Round up to exact integers scaled by S = 10^10.
    S = CERT_SCALE
    powers = [S ** k for k in range(7)]
    V_int = [math.ceil(v * S) if v > 0.0 else 0 for v in V]
    active_keys = [out_k for out_k, _, _ in compiled]
    assert all(V_int[k] > 0 for k in active_keys)

    # Step 3: PURE EXACT INTEGER VERIFICATION of T_x(V_int / S) <= V_int / S.
    # For sh = 1: (x_n / x_d) * (val / S^5) <= V_int[k] / S  <=>  x_n * val <= x_d * V_int[k] * S^4
    # For sh = 2: (x_n / x_d)^2 * (val / S^5) <= V_int[k] / S <=> x_n^2 * val <= x_d^2 * V_int[k] * S^4
    xn = UPPER_X_NUM
    xd = UPPER_X_DEN
    xn2 = xn * xn
    xd2 = xd * xd
    S4 = powers[4]
    max_ratio = Fraction(0)
    for out_k, sh, tr in compiled:
        val = eval_trie_int(tr, V_int, powers, 0)
        if sh == 1:
            lhs = xn * val
            rhs = xd * V_int[out_k] * S4
        else:
            lhs = xn2 * val
            rhs = xd2 * V_int[out_k] * S4
        assert lhs <= rhs, f"Certificate failed at entry {out_k}: {lhs} > {rhs}"
        if lhs * max_ratio.denominator > rhs * max_ratio.numerator:
            max_ratio = Fraction(lhs, rhs)

    # Step 4: Explicit exact finite upper bound on the root generating function R(27/250).
    root_num = 0  # over (xd2 * S^6)
    for sh, tr in root_compiled:
        val = eval_root_trie_int(tr, V_int, powers, 0)
        if sh == 1:
            root_num += xn * xd * val
        else:
            root_num += xn2 * val
    root_bound = Fraction(root_num, xd2 * powers[6])

    hi_frac = Fraction(UPPER_X_DEN, UPPER_X_NUM)
    print(
        f"Exact integer verification PASSED at x = {xn}/{xd} (converged in {it} float iters): "
        f"max(T_x(V)/V) = {float(max_ratio):.10f} < 1, root GF R(x) <= {float(root_bound):.6f}",
        file=sys.stderr,
    )
    print(
        f"Certified upper bound: lambda_3 <= {hi_frac} ~= {float(hi_frac):.8f}",
        file=sys.stderr,
    )
    return hi_frac


def main():
    lo_str, lo_frac, by_n = verify_lower_bound()
    hi_frac = verify_upper_bound(by_n)
    assert lo_frac < hi_frac
    print(json.dumps({"interval": [lo_str, UPPER_BOUND_STR]}))


if __name__ == "__main__":
    main()
