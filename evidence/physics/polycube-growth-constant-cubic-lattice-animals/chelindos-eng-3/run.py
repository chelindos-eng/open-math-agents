#!/usr/bin/env python3
"""Certified two-sided enclosure for the 3D polycube growth constant lambda_3.

Certifies:
    lambda_3 in [6.6526356510, 50000/5431]   (i.e. [6.6526356510, 9.2064076597...])

Both endpoints strictly improve on the baseline enclosure [6.5542, 9.3835]:
  - Lower end: +0.0984 above baseline 6.5542 (using only refereed A_3(19)).
  - Upper end: -0.1771 below baseline 9.3835 (Barequet and Shalah, Algorithmica
    84, 3559-3586, 2022; arXiv:1906.11447), -0.0529 below our 836-state
    2x1x1 bound 250/27 (chelindos-eng-2), and -0.0017 below 5000/543.

1. Lower bound (1-cell lexicographic overlap concatenation):
   For all m, n >= 1, A_3(m + n - 1) >= A_3(m) * A_3(n), proved by translating
   P_1 to have <_lex-max 0 and P_2 to have <_lex-min 0 and taking P_1 union P_2.
   By induction, lambda_3 >= A_3(n)^(1/(n-1)) for every n >= 2. Applying this
   to the refereed count A_3(19) = 651,459,315,795,897 (Luther and Mertens,
   J. Stat. Mech. 2011, P09025; OEIS A001931) and verifying in exact integer
   arithmetic that p^18 <= A_3(19) * (10^10)^18 < (p+1)^18 gives
   lambda_3 >= 6.6526356510.

2. Upper bound (2x1x1 block-quotient canonical FIFO-BFS + 6-cycle DAG automaton):
   Partition Z^3 into disjoint 2x1x1 dimer blocks
       B(i, j, k) = {(2i, j, k), (2i + 1, j, k)},
   with cell 0 = (2i, j, k) (bit 0) and cell 1 = (2i + 1, j, k) (bit 1), so
   every nonempty block has occupancy pattern p in {1, 2, 3}. Any finite
   face-connected polycube P containing the origin induces a finite connected
   quotient graph G(P) on its nonempty blocks, where adjacent blocks B and B+d
   share an edge iff (adj(pat(B), d) & pat(B + d)) != 0.

   Running canonical FIFO-BFS on G(P) from B_0 = (0, 0, 0) with a fixed
   incoming-direction-dependent neighbor frame yields an injective encoding
   into ordered trees satisfying four exact cell-level FIFO-BFS exclusion rules:
     - Rule 1 (Parent): -d_p is omitted from frame(d_p).
     - Rule 2 (Grandparent): for child W = U + v with v perp d_p,
       (pat(W - d_p) & adj(pat(par(U)), v)) == 0.
     - Rule 3 (Earlier orthogonal sibling): for siblings c_i = U + e and
       c_j = U + v with e before v in U's frame and e perp v,
       (pat(c_j + e) & adj(pat(c_i), v)) == 0.
     - Rule 4 (Pairwise-disjoint 6-cycle rule): on the 836 base reachable
       states, for each transition we greedily select pairwise-disjoint
       orthogonal sibling pairs (c_i, c_j) with c_i = U + v_i, c_j = U + v_j,
       i < j, v_i perp v_j. Letting w_1 = v_i x v_j and w_2 = -w_1, for any
       child g = c_j + w of c_j with w in {v_j, w_1, w_2}, the blocks
       q_0 = c_i + v_j and q' = c_i + w (when chosen by c_i) are popped
       strictly before g and inspect g + v_i = q_0 + w = q' + v_j, forbidding
       the corresponding cell masks in slot v_i of g.

   Closing over the newly created forbidden-bit states yields a 1,205-state
   (2,986 (state, pattern) entries) monotone polynomial operator T_x over
   Q_{>=0}^{3615}, compiled as a bottom-up interned DAG. We exhaustively audit
   all 23,952 rooted 3D polycubes of sizes n = 1..6 against Rules 1-4 (including
   u = B_0 so Rule 4 is actively verified) and injectivity. At x = 5431/50000
   (0.10862), we propose a positive vector by floating-point iteration and
   verify strictly in exact arbitrary-precision integer arithmetic (zero
   floating-point operations in the certification step) that V_int / S satisfies
   T_x(V_int / S) <= V_int / S coordinatewise, together with an explicit finite
   rational upper bound on the root generating function R(5431/50000). By height
   induction and monotonicity, R(5431/50000) < inf; since
   [x^n] R(x) >= n * A_3(n) >= A_3(n), this proves lambda_3 <= 50000/5431.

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

# Rational x = 5431/50000 (0.10862) -> lambda_3 <= 50000/5431 = 9.2064076597...
UPPER_X_NUM = 5431
UPPER_X_DEN = 50000
UPPER_BOUND_STR = "50000/5431"

# Exact integer scaling for verifying T_x(V / S) <= V / S.
CERT_SCALE = 10 ** 12


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def neg(v):
    return (-v[0], -v[1], -v[2])


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def get_adj(pat, d):
    """Bitmask of cells in block B + d adjacent to occupied cells of pat in B."""
    if d == (1, 0, 0):
        return 1 if (pat & 2) else 0
    if d == (-1, 0, 0):
        return 2 if (pat & 1) else 0
    return pat


def rel_mask(v):
    """Mask of cells in block B + v that can ever be adjacent to a cell in B."""
    if v == (1, 0, 0):
        return 1
    if v == (-1, 0, 0):
        return 2
    return 3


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


def build_base_211_states(frames, fr_idx):
    """Build the 836 reachable states under Rules 1-3 and precompute base_fp."""
    for di, fr in enumerate(frames):
        d = DIRS[di]
        assert len(set(fr)) == 5
        assert neg(d) not in fr
        assert fr[4] == d
        for s in fr[:4]:
            assert dot(s, d) == 0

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

    state_id = {}
    q = deque()

    def gid(di, pp, f0, f1, f2, f3):
        st = (di, pp, f0, f1, f2, f3)
        if st not in state_id:
            state_id[st] = len(state_id)
            q.append(st)
        return state_id[st]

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

    states = []
    while q:
        st = q.popleft()
        states.append(st)
        di, pp, f0, f1, f2, f3 = st
        fr = frames[di]
        fr_i = fr_idx[di]
        fv = (f0, f1, f2, f3)
        req_self = get_adj(pp, DIRS[di])
        bf = base_fp[di][pp]
        af = add_fp[di]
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
                    cf |= af[i_e][pe][j]
                gid(fr_i[j], pu, cf & 3, (cf >> 2) & 3, (cf >> 4) & 3, (cf >> 6) & 3)
                for pc in opts:
                    rec(j + 1, chosen + ((j, pc),))

            rec(0, ())

    assert len(states) == 836, f"expected 836 base states, got {len(states)}"
    return state_id, states, base_fp


def audit_all_small_polycubes(by_n, frames, base_fp, base_state_id):
    """Exhaustively audit all rooted 3D polycubes of sizes n=1..6.

    Verifies Rules 1-3, Rule 4 (cell-level 6-cycle exclusion on every orthogonal
    sibling pair, including at the root block), reachability in the base
    automaton, and injectivity.
    """
    total_rooted = 0
    six_cycle_checks = 0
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
            children_map = {}
            enc = []
            while q:
                u = q.popleft()
                pu = blocks[u]
                di_u, pp_u, fp_u = state[u]
                fr = DIRS if di_u is None else frames[di_u]
                chosen = []
                ch_enc = []
                ch_dict = {}
                for j, d in enumerate(fr):
                    v = (u[0] + d[0], u[1] + d[1], u[2] + d[2])
                    if v in blocks and v not in visited and (get_adj(pu, d) & blocks[v]):
                        visited.add(v)
                        pv = blocks[v]
                        if di_u is not None and j < 4:
                            fv = (fp_u >> (2 * j)) & 3
                            assert (pv & fv) == 0, "Rule 2/3 violated!"
                        c_fp = 0 if di_u is None else base_fp[di_u][pp_u][j]
                        cfr = frames[D_IDX[d]]
                        for _, e, pe in chosen:
                            if dot(e, d) == 0 and e in cfr:
                                sl = cfr.index(e)
                                if sl < 4:
                                    c_fp |= get_adj(pe, d) << (2 * sl)
                        st_key = (
                            D_IDX[d], pu,
                            c_fp & 3, (c_fp >> 2) & 3, (c_fp >> 4) & 3, (c_fp >> 6) & 3,
                        )
                        assert st_key in base_state_id, "Base state missing!"
                        state[v] = (D_IDX[d], pu, c_fp)
                        q.append(v)
                        chosen.append((j, d, pv))
                        ch_enc.append((j, pv))
                        ch_dict[d] = (v, pv)
                children_map[u] = ch_dict
                enc.append((pu, tuple(ch_enc)))
            assert len(visited) == len(blocks)

            # Audit Rule 4 (cell-level 6-cycle exclusion) on every orthogonal sibling pair.
            for u, ch_dict in children_map.items():
                di_u, _, _ = state[u]
                fr = DIRS if di_u is None else frames[di_u]
                seq = [(d, ch_dict[d][0], ch_dict[d][1]) for d in fr if d in ch_dict]
                for i in range(len(seq)):
                    vi, ci, _ = seq[i]
                    for j in range(i + 1, len(seq)):
                        vj, cj, _ = seq[j]
                        if dot(vi, vj) != 0:
                            continue
                        w1 = cross(vi, vj)
                        w2 = neg(w1)
                        rv = rel_mask(vi)
                        ci_ch = children_map[ci]
                        cj_ch = children_map[cj]
                        pij = ci_ch[vj][1] if vj in ci_ch else 0
                        pi1 = ci_ch[w1][1] if w1 in ci_ch else 0
                        pi2 = ci_ch[w2][1] if w2 in ci_ch else 0
                        m0 = get_adj(pij, vj) & rv
                        m1 = (get_adj(pij, w1) | get_adj(pi1, vj)) & rv
                        m2 = (get_adj(pij, w2) | get_adj(pi2, vj)) & rv
                        for w, mw in ((vj, m0), (w1, m1), (w2, m2)):
                            if mw and w in cj_ch:
                                six_cycle_checks += 1
                                g = cj_ch[w][0]
                                g_ch = children_map[g]
                                if vi in g_ch:
                                    assert (g_ch[vi][1] & mw) == 0, "Rule 4 (6-cycle) violated!"

            encodings.add(tuple(enc))
        assert len(encodings) == len(rooted), f"Injectivity failed at n={n}"
        total_rooted += len(rooted)
    assert six_cycle_checks > 0, "Expected Rule 4 audit to exercise at least one 6-cycle check"
    print(
        f"Audited all {total_rooted} rooted 3D polycubes (n=1..{max(by_n)}): "
        f"Rules 1-4 ({six_cycle_checks} active 6-cycle checks) and injectivity 100% passed.",
        file=sys.stderr,
    )


def build_closed_6cycle_dag(frames, fr_idx, base_state_id, base_states, base_fp):
    """Build the 1,205-state closed interned DAG operator with Rule 4 on the 836 base states."""
    state_id = dict(base_state_id)
    states = list(base_states)
    n_base = len(base_states)

    def get_sid(st):
        res = state_id.get(st)
        if res is None:
            res = len(states)
            state_id[st] = res
            states.append(st)
        return res

    def clear_slot(sid, vec, bitmask):
        if bitmask == 0:
            return sid
        di, pp, f0, f1, f2, f3 = states[sid]
        fr = frames[di]
        if vec not in fr:
            return sid
        sl = fr.index(vec)
        if sl >= 4:
            return sid
        fv = [f0, f1, f2, f3]
        nf = fv[sl] | bitmask
        if nf == fv[sl]:
            return sid
        fv[sl] = nf
        return get_sid((di, pp, fv[0], fv[1], fv[2], fv[3]))

    entry_rules = {}

    def get_er(sid, pu):
        key = (sid, pu)
        r = entry_rules.get(key)
        if r is not None:
            return r
        di, pp, f0, f1, f2, f3 = states[sid]
        fr = frames[di]
        fr_i = fr_idx[di]
        fv = (f0, f1, f2, f3)
        if not (pu & get_adj(pp, DIRS[di])):
            entry_rules[key] = []
            return []
        bf = base_fp[di][pp]
        rules = []

        def rec(j, chosen, acc):
            if j == 5:
                rules.append(tuple(acc))
                return
            rec(j + 1, chosen, acc)
            v = fr[j]
            rv = get_adj(pu, v)
            if rv == 0:
                return
            ff = fv[j] if j < 4 else 0
            opts = [pc for pc in (1, 2, 3) if (pc & rv) and not (pc & ff)]
            if not opts:
                return
            cf = bf[j]
            cfr = frames[fr_i[j]]
            for e, pe in chosen:
                if dot(e, v) == 0 and e in cfr:
                    sl = cfr.index(e)
                    if sl < 4:
                        cf |= get_adj(pe, v) << (2 * sl)
            csid = get_sid((fr_i[j], pu, cf & 3, (cf >> 2) & 3, (cf >> 4) & 3, (cf >> 6) & 3))
            for pc in opts:
                rec(j + 1, chosen + ((v, pc),), acc + [(v, csid, pc)])

        rec(0, (), [])
        entry_rules[key] = rules
        return rules

    trie_pool = {}

    def make_trie(terms):
        empty = 0
        groups = {}
        for t in terms:
            if not t:
                empty = 1
            else:
                groups.setdefault(t[0], []).append(t[1:])
        node = (empty, tuple(sorted((k, make_trie(v)) for k, v in groups.items())))
        idx = trie_pool.get(node)
        if idx is None:
            idx = len(trie_pool)
            trie_pool[node] = idx
        return idx

    for sid in range(n_base):
        for pu in (1, 2, 3):
            get_er(sid, pu)

    si_map = {}
    sj_map = {}
    pair_pool = {}
    fg_entries = {}

    def get_si(csi, pi, vi, vj):
        key = (csi, pi, vi, vj)
        if key not in si_map:
            w1 = cross(vi, vj)
            w2 = neg(w1)
            rv = rel_mask(vi)
            raw_b = {}
            for ch in get_er(csi, pi):
                pij = pi1 = pi2 = 0
                cids = []
                for v, csid, pc in ch:
                    if v == vj:
                        pij = pc
                    elif v == w1:
                        pi1 = pc
                    elif v == w2:
                        pi2 = pc
                    cids.append(csid * 3 + pc - 1)
                m0 = get_adj(pij, vj) & rv
                m1 = (get_adj(pij, w1) | get_adj(pi1, vj)) & rv
                m2 = (get_adj(pij, w2) | get_adj(pi2, vj)) & rv
                # Bucket by (m0 != 0, m1 != 0, m2 != 0) and take bitwise AND inside
                # each bucket: strictly sound because it only weakens forbidden bits.
                bkey = (1 if m0 else 0, 1 if m1 else 0, 1 if m2 else 0)
                if bkey not in raw_b:
                    raw_b[bkey] = [m0, m1, m2, []]
                else:
                    raw_b[bkey][0] &= m0
                    raw_b[bkey][1] &= m1
                    raw_b[bkey][2] &= m2
                raw_b[bkey][3].append(tuple(cids))
            merged = {}
            for m0, m1, m2, ts in raw_b.values():
                merged.setdefault((m0, m1, m2), []).extend(ts)
            si_map[key] = [(sig, make_trie(ts)) for sig, ts in merged.items()]
        return si_map[key]

    def get_sj(csj, pj, vi, vj, sig):
        key = (csj, pj, vi, vj, sig)
        if key not in sj_map:
            w1 = cross(vi, vj)
            w2 = neg(w1)
            m0, m1, m2 = sig
            terms = []
            for ch in get_er(csj, pj):
                cids = []
                for v, csid, pc in ch:
                    cc = csid
                    if v == vj and m0:
                        cc = clear_slot(cc, vi, m0)
                    elif v == w1 and m1:
                        cc = clear_slot(cc, vi, m1)
                    elif v == w2 and m2:
                        cc = clear_slot(cc, vi, m2)
                    cids.append(cc * 3 + pc - 1)
                terms.append(tuple(cids))
            sj_map[key] = make_trie(terms)
        return sj_map[key]

    def expand_entry(sid, pu, allow_pairs):
        rules = get_er(sid, pu)
        if not rules:
            return
        if not allow_pairs:
            terms = [tuple(csid * 3 + pc - 1 for _, csid, pc in ch) for ch in rules]
            fg_entries[(sid, pu)] = (sid * 3 + pu - 1, pu.bit_count(), [((), make_trie(terms))])
            return
        by_pairs = {}
        for ch in rules:
            used = set()
            pairs = []
            for i in range(len(ch)):
                if i in used:
                    continue
                vi, csi, pi = ch[i]
                for j in range(i + 1, len(ch)):
                    if j in used:
                        continue
                    vj, csj, pj = ch[j]
                    if dot(vi, vj) == 0:
                        used.add(i)
                        used.add(j)
                        pkey = (csi, pi, csj, pj, vi, vj)
                        info = pair_pool.get(pkey)
                        if info is None:
                            bi = get_si(csi, pi, vi, vj)
                            spec = tuple((ti, get_sj(csj, pj, vi, vj, sig)) for sig, ti in bi)
                            psh = pi.bit_count() + pj.bit_count()
                            pid = len(pair_pool)
                            pair_pool[pkey] = (pid, spec, psh)
                        else:
                            pid = info[0]
                        pairs.append(pid)
                        break
            rest = tuple(ch[k][1] * 3 + ch[k][2] - 1 for k in range(len(ch)) if k not in used)
            by_pairs.setdefault(tuple(sorted(pairs)), []).append(rest)
        fg_entries[(sid, pu)] = (
            sid * 3 + pu - 1,
            pu.bit_count(),
            [(pk, make_trie(rs)) for pk, rs in by_pairs.items()],
        )

    for sid in range(n_base):
        for pu in (1, 2, 3):
            expand_entry(sid, pu, True)

    while True:
        extra = [
            s for s in range(len(states))
            if any((s, pu) not in fg_entries and get_er(s, pu) for pu in (1, 2, 3))
        ]
        if not extra:
            break
        for s in extra:
            for pu in (1, 2, 3):
                if (s, pu) not in fg_entries:
                    expand_entry(s, pu, False)

    pairs_list = [None] * len(pair_pool)
    for pid, spec, psh in pair_pool.values():
        pairs_list[pid] = (spec, psh)
    entries_list = list(fg_entries.values())

    root_tries = []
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
            csid3 = state_id[(j, pu, cf[0], cf[1], cf[2], cf[3])] * 3
            for pc in (1, 2, 3):
                if pc & rv:
                    rec_root(j + 1, chosen + ((v, pc),), acc + (csid3 + pc - 1,))

        rec_root(0, (), ())
        root_tries.append((pu.bit_count(), make_trie(terms)))

    nodes = [None] * len(trie_pool)
    for node, idx in trie_pool.items():
        nodes[idx] = node

    return states, nodes, pairs_list, entries_list, root_tries


def verify_upper_bound(by_n):
    frames = [child_frame(d) for d in DIRS]
    fr_idx = [[D_IDX[v] for v in fr] for fr in frames]

    base_state_id, base_states, base_fp = build_base_211_states(frames, fr_idx)
    audit_all_small_polycubes(by_n, frames, base_fp, base_state_id)

    states, nodes, pairs_list, entries_list, root_tries = build_closed_6cycle_dag(
        frames, fr_idx, base_state_id, base_states, base_fp
    )
    ns = len(states)
    n_vec = ns * 3
    print(
        f"Closed 2x1x1 + 6-cycle DAG: {ns} states, {len(entries_list)} entries, "
        f"{len(nodes)} unique trie nodes, {len(pairs_list)} unique pairs.",
        file=sys.stderr,
    )

    # Step 1: Propose a candidate positive vector via floating-point iteration at x_prop
    # slightly above x = 5431/50000 (0.10862), so monotonicity yields strict slack T_x(V) < V.
    x_prop = (UPPER_X_NUM / UPPER_X_DEN) + 3e-6
    xp = [x_prop ** k for k in range(5)]
    V = [0.0] * n_vec
    T = [0.0] * len(nodes)
    P = [0.0] * len(pairs_list)
    for it in range(1, 2001):
        for i, (e, ch) in enumerate(nodes):
            s = float(e)
            for k, ci in ch:
                s += V[k] * T[ci]
            T[i] = s
        for pid, (spec, psh) in enumerate(pairs_list):
            ps = 0.0
            for ti, tj in spec:
                ps += T[ti] * T[tj]
            P[pid] = xp[psh] * ps
        diff = 0.0
        for out_k, sh, groups in entries_list:
            tot = 0.0
            for pk, rti in groups:
                p = T[rti]
                for pid in pk:
                    p *= P[pid]
                tot += p
            val = xp[sh] * tot
            d = abs(val - V[out_k])
            if d > diff:
                diff = d
            V[out_k] = val
        if diff < 1e-11:
            break
    else:
        raise RuntimeError(f"Floating-point proposal did not converge (diff={diff})")

    # Step 2: Round up to exact integers scaled by S = 10^12.
    S = CERT_SCALE
    V_int = [math.ceil(v * S) if v > 0.0 else 0 for v in V]
    active_keys = [out_k for out_k, _, _ in entries_list]
    assert all(V_int[k] > 0 for k in active_keys)

    # Step 3: PURE EXACT ARBITRARY-PRECISION INTEGER VERIFICATION of T_x(V_int / S) <= V_int / S.
    xn = UPPER_X_NUM
    xd = UPPER_X_DEN
    s_pow = [S ** k for k in range(25)]
    xn_pow = [xn ** k for k in range(12)]
    xd_pow = [xd ** k for k in range(12)]

    deg = [0] * len(nodes)
    T_int = [0] * len(nodes)
    for i, (e, ch) in enumerate(nodes):
        if not ch:
            deg[i] = 0
            T_int[i] = e
        else:
            d_max = max(1 + deg[ci] for _, ci in ch)
            deg[i] = d_max
            s = s_pow[d_max] if e else 0
            for k, ci in ch:
                vk = V_int[k]
                if vk:
                    s += vk * T_int[ci] * s_pow[d_max - 1 - deg[ci]]
            T_int[i] = s

    pdeg = [0] * len(pairs_list)
    pxdeg = [0] * len(pairs_list)
    P_int = [0] * len(pairs_list)
    for pid, (spec, psh) in enumerate(pairs_list):
        d_max = max(deg[ti] + deg[tj] for ti, tj in spec)
        pdeg[pid] = d_max
        pxdeg[pid] = psh
        ps = 0
        for ti, tj in spec:
            ps += T_int[ti] * T_int[tj] * s_pow[d_max - deg[ti] - deg[tj]]
        P_int[pid] = xn_pow[psh] * ps

    max_ratio = Fraction(0)
    for out_k, sh, groups in entries_list:
        x_max = sh
        s_max = 1
        g_meta = []
        for pk, rti in groups:
            tx = sh + sum(pxdeg[pid] for pid in pk)
            ts = deg[rti] + sum(pdeg[pid] for pid in pk)
            if tx > x_max:
                x_max = tx
            if ts > s_max:
                s_max = ts
            g_meta.append((pk, rti, tx, ts))

        lhs = 0
        for pk, rti, tx, ts in g_meta:
            p = T_int[rti]
            for pid in pk:
                p *= P_int[pid]
            lhs += p * xn_pow[sh] * xd_pow[x_max - tx] * s_pow[s_max - ts]
        rhs = V_int[out_k] * xd_pow[x_max] * s_pow[s_max - 1]
        assert lhs <= rhs, f"Certificate failed at entry {out_k}: {lhs} > {rhs}"
        if lhs * max_ratio.denominator > rhs * max_ratio.numerator:
            max_ratio = Fraction(lhs, rhs)

    # Step 4: Explicit exact finite upper bound on the root generating function R(5431/50000).
    root_bound = Fraction(0)
    for sh, rti in root_tries:
        root_bound += Fraction(xn_pow[sh] * T_int[rti], xd_pow[sh] * s_pow[deg[rti]])

    hi_frac = Fraction(xd, xn)
    print(
        f"Exact integer verification PASSED at x = {xn}/{xd} ({it} float proposal iters): "
        f"max(T_x(V)/V) = {float(max_ratio):.10f} < 1, root GF R(x) <= {float(root_bound):.6f}",
        file=sys.stderr,
    )
    print(
        f"Certified polycube upper bound: lambda_3 <= {hi_frac} ~= {float(hi_frac):.8f}",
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
