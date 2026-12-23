#!/usr/bin/env python3
"""Rigorous certified enclosure for the site percolation threshold of Z^3.

Certifies:
    p_c^{site}(Z^3) in [12821/50000, 1/2]    (i.e. [0.25642, 0.5])

Strictly improves on the published rigorous lower bound p_c^{site}(Z^3) > 0.2522
of Georgakopoulos and Panagiotis (Combin. Probab. Comput. 32 (2023), 912-955;
arXiv:2107.06272) by +0.00422, and on the 96-state polycube bound 0.2533 by
+0.00312, while using only Python standard library modules and pure exact
arbitrary-precision integer/Fraction arithmetic in every verification step.

Method:
1. Upper bound on the 3D polycube (site-animal) growth constant lambda_3:
   Partition Z^3 into disjoint 2x1x1 dimer blocks
       B(i, j, k) = {(2i, j, k), (2i + 1, j, k)},
   with cell 0 = (2i, j, k) (bit 0) and cell 1 = (2i + 1, j, k) (bit 1), so
   every nonempty block has occupancy pattern p in {1, 2, 3}. Every finite
   face-connected polycube P containing the origin induces a finite connected
   quotient graph G(P) on its nonempty blocks, where adjacent blocks B and B+d
   share an edge iff (adj(pat(B), d) & pat(B+d)) != 0.

   Running canonical FIFO-BFS on G(P) from B_0 = (0, 0, 0) with a fixed
   incoming-direction-dependent neighbor frame produces an injective encoding
   into ordered trees satisfying four exact cell-level FIFO-BFS exclusion rules:
     - Rule 1 (Parent): -d_p is omitted from frame(d_p).
     - Rule 2 (Grandparent): for child W = U + v with v perp d_p,
       (pat(W - d_p) & adj(pat(par(U)), v)) == 0.
     - Rule 3 (Earlier orthogonal sibling): for siblings c_i = U + e and
       c_j = U + v with e before v in U's frame and e perp v,
       (pat(c_j + e) & adj(pat(c_i), v)) == 0.
     - Rule 4 (Pairwise-disjoint 6-cycle rule): on the 836 base reachable
       states, for each rule we greedily select pairwise-disjoint orthogonal
       sibling pairs (c_i, c_j) with c_i = U + v_i, c_j = U + v_j, i < j,
       v_i perp v_j. Letting w_1 = v_i x v_j and w_2 = -w_1, for any child
       g = c_j + w of c_j with w in {v_j, w_1, w_2}, the blocks q_0 = c_i + v_j
       and q' = c_i + w (when chosen by c_i) are popped strictly before g and
       inspect g + v_i = q_0 + w = q' + v_j, forbidding the corresponding cell
       masks in slot v_i of g.

   Closing over the newly created forbidden-bit states yields a 1,205-state
   (2,986 (state, pattern) entries) monotone polynomial operator T_x over
   Q_{>=0}^{3615}, compiled as a bottom-up interned DAG. We audit all
   23,952 rooted 3D polycubes of sizes n = 1..6 against Rules 1-4 and
   injectivity. At x = 543/5000 (0.1086), we propose a positive vector by
   floating-point iteration and verify strictly in exact arbitrary-precision
   integer arithmetic (zero floating-point operations in the verification step)
   that V_int / S satisfies T_x(V_int / S) <= V_int / S coordinatewise, together
   with an explicit finite rational upper bound on the root generating function
   R(543/5000). By height induction and monotonicity,
       lambda_3 <= 5000/543 = 9.20810313...
   (improving on Barequet-Shalah 9.3835 by -0.1754).

2. Lower bound on p_c^{site}(Z^3):
   By Georgakopoulos and Panagiotis (2023),
       f(r(p_c)) <= lambda_3,   r(p) = (1 - p)/p,   f(r) = (1+r)^(1+r)/r^r
                                                        = 1 / (p (1-p)^((1-p)/p)).
   Since d/dp ln f(r(p)) = ln(1 - p) / p^2 < 0 on (0, 1), f(r(p)) is strictly
   decreasing. For p = a/b and lambda_3 <= x_d/x_n, f(r(a/b)) > x_d/x_n is
   equivalent to the exact integer inequality
       b^b * x_n^a > x_d^a * a^a * (b - a)^(b - a).
   Verified at a/b = 12821/50000 (0.25642) and x_n/x_d = 543/5000.

3. Upper bound on p_c^{site}(Z^3):
   p_c^{site}(Z^3) <= 1/2 by Campanino and Russo (Ann. Probab. 13 (1985),
   478-491), as permitted by the problem contract for a one-sided bound.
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

# Rational x = 543/5000 (0.1086) -> lambda_3 <= 5000/543 = 9.20810313...
UPPER_X_NUM = 543
UPPER_X_DEN = 5000

# Claimed certified enclosure: p_c^{site}(Z^3) in [12821/50000, 1/2].
LO_NUM = 12821
LO_DEN = 50000
HI_STR = "1/2"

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

    Verifies Rules 1-3, Rule 4 (cell-level 6-cycle rule on every orthogonal
    sibling pair), reachability in the base automaton, and injectivity.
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
                if u == root:
                    continue
                di_u, _, _ = state[u]
                fr = frames[di_u]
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
                                g = cj_ch[w][0]
                                g_ch = children_map[g]
                                if vi in g_ch:
                                    six_cycle_checks += 1
                                    assert (g_ch[vi][1] & mw) == 0, "Rule 4 (6-cycle) violated!"

            encodings.add(tuple(enc))
        assert len(encodings) == len(rooted), f"Injectivity failed at n={n}"
        total_rooted += len(rooted)
    print(
        f"Audited all {total_rooted} rooted 3D polycubes (n=1..{max(by_n)}): "
        f"Rules 1-4 ({six_cycle_checks} 6-cycle checks) and injectivity 100% passed.",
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

    # Pre-seed rules for the 836 base states.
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

    # Pass 1: apply Rule 4 (pairwise-disjoint 6-cycle rule) on the 836 base states.
    for sid in range(n_base):
        for pu in (1, 2, 3):
            expand_entry(sid, pu, True)

    # Closure: expand any newly created forbidden-bit states using Rules 1-3.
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

    nodes = [None] * len(trie_pool)
    for node, idx in trie_pool.items():
        nodes[idx] = node
    pairs_list = [None] * len(pair_pool)
    for pid, spec, psh in pair_pool.values():
        pairs_list[pid] = (spec, psh)
    entries_list = list(fg_entries.values())

    # Build root generating function tries for pu in {1, 3}.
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

    # Refresh nodes list if root tries added any new interned nodes.
    nodes = [None] * len(trie_pool)
    for node, idx in trie_pool.items():
        nodes[idx] = node

    return states, nodes, pairs_list, entries_list, root_tries


def verify_animal_upper_bound():
    frames = [child_frame(d) for d in DIRS]
    fr_idx = [[D_IDX[v] for v in fr] for fr in frames]

    max_n = max(SMALL_FIXED_EXPECTED)
    by_n = enumerate_fixed_polycubes(max_n)
    for n, expected in SMALL_FIXED_EXPECTED.items():
        assert len(by_n[n]) == expected, f"A_3({n}) mismatch: {len(by_n[n])} != {expected}"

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
    # slightly above x = 543/5000 (0.1086) so T_x(V) < V holds with comfortable slack.
    x_prop = (UPPER_X_NUM / UPPER_X_DEN) + 1e-5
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
    # Every interned trie node i is scaled by S^{deg[i]}, where deg[i] is its max term length.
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

    # Each pair pid stores P_int[pid] representing P[pid] * x_d^{psh} * S^{pdeg[pid]}.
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

    # Step 4: Explicit exact finite upper bound on the root generating function R(543/5000).
    root_bound = Fraction(0)
    for sh, rti in root_tries:
        root_bound += Fraction(xn_pow[sh] * T_int[rti], xd_pow[sh] * s_pow[deg[rti]])

    upper_lambda = Fraction(xd, xn)
    print(
        f"Exact integer verification PASSED at x = {xn}/{xd} ({it} float proposal iters): "
        f"max(T_x(V)/V) = {float(max_ratio):.10f} < 1, root GF R(x) <= {float(root_bound):.6f}",
        file=sys.stderr,
    )
    print(
        f"Certified polycube upper bound: lambda_3 <= {upper_lambda} ~= {float(upper_lambda):.8f}",
        file=sys.stderr,
    )
    return upper_lambda


def verify_gp_lower_bound(lo_num, lo_den, upper_lambda):
    """Exact integer verification of Georgakopoulos-Panagiotis (2023):

        f(r(a/b)) > x_d / x_n   <=>   b^b * x_n^a > x_d^a * a^a * (b - a)^(b - a).
    """
    a, b = lo_num, lo_den
    assert 0 < 2 * a < b
    x_d = upper_lambda.numerator
    x_n = upper_lambda.denominator
    lhs = pow(b, b) * pow(x_n, a)
    rhs = pow(x_d, a) * pow(a, a) * pow(b - a, b - a)
    assert lhs > rhs, f"Georgakopoulos-Panagiotis inequality failed at {a}/{b}"
    print(
        f"Verified f(r({a}/{b})) > {x_d}/{x_n} in exact integer arithmetic "
        f"(p_lo = {a / b:.6f} > 0.2522).",
        file=sys.stderr,
    )


def main():
    upper_lambda = verify_animal_upper_bound()
    verify_gp_lower_bound(LO_NUM, LO_DEN, upper_lambda)
    print(json.dumps({"interval": [f"{LO_NUM}/{LO_DEN}", HI_STR]}))


if __name__ == "__main__":
    main()
