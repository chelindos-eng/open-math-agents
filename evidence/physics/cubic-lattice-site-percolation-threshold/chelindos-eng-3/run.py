#!/usr/bin/env python3
"""Certified enclosure for the site percolation threshold of the simple cubic lattice Z^3.

Certifies:
    p_c^{site}(Z^3) in [1609/6250, 1/2]    (i.e. [0.25744, 0.5])

Strictly improves:
  - the stated baseline lower bound 0.2522 (Georgakopoulos & Panagiotis,
    Combin. Probab. Comput. 32 (2023), 912-955; arXiv:2107.06272) by +0.00524,
  - our earlier 96-state 1x1x1 bound 0.2533 by +0.00414, and
  - our earlier 1,205-state 2x1x1 bound 0.25642 by +0.00102.

Method:
1. Exact upper bound on the 3D polycube (site-animal) growth constant lambda_3
   via a closed 3x1x1 connected-component block-quotient FIFO-BFS automaton with
   cell-level 6-cycle exclusions:
   Partition Z^3 into disjoint 3x1x1 trimer blocks
       B(i, j, k) = {(3i, j, k), (3i+1, j, k), (3i+2, j, k)},
   with cell 0 = (3i, j, k) (bit 0), cell 1 = (3i+1, j, k) (bit 1), and
   cell 2 = (3i+2, j, k) (bit 2). For any finite face-connected polycube P
   containing (0, 0, 0), define the connected-component quotient graph G_cc(P)
   whose vertices are pairs (B, c), where c is a connected component of P cap B
   (so c belongs to the 6 connected nonempty patterns {1, 2, 3, 4, 6, 7};
   disconnected pattern 5 = {0, 2} splits into the two single-cell components
   {0} and {2}), with an edge between distinct vertices (B_1, c_1) and (B_2, c_2)
   iff a cell of c_1 is face-adjacent in Z^3 to a cell of c_2.

   Running canonical FIFO-BFS on G_cc(P) from the component containing (0, 0, 0)
   with a fixed incoming-direction-dependent frame (4 orthogonal directions with
   +-x last, then straight-ahead dp, then the parent-block back direction -dp)
   gives an injective encoding into ordered labeled trees obeying exact
   cell-level exclusion rules:
     - Rule 1 (Parent): -dp can only be used to discover the opposite single-cell
       component (4 when pp=1, 1 when pp=4) when dp in {+-y, +-z} and pu = 7.
     - Rule 2 (Grandparent): for child block W = U + v (v perp dp), every cell
       in adj(pp, v) is unavailable to W's discoverer.
     - Rule 3 (Earlier orthogonal sibling): for siblings c_i = U + e and
       c_j = U + v with e before v in U's frame and e perp v, every cell in
       adj(p_i, v) is unavailable in block c_j + e (including p_i = 5 when c_i
       discovers both components {0} and {2} simultaneously, called pair14).
     - Rule 4 (Pairwise-disjoint cell-level 6-cycle rule): on each base state,
       for each subset of chosen slots in fr[0..4], greedily select
       pairwise-disjoint orthogonal sibling pairs (c_i, c_j) with i < j,
       v_i perp v_j. Letting w_1 = v_i x v_j and w_2 = -w_1, for any child
       g = c_j + w (w in {v_j, w_1, w_2}) with single-component c_i, c_j, the
       children q_0 = c_i + v_j and q' = c_i + w (including any pair14) are
       popped strictly before g and forbid adj(p_{ij}, w) and adj(p_{iw}, v_j)
       in slot v_i of g.

   A candidate positive vector V_int (scaled by S = 10^15) is proposed by
   floating-point iteration at x = P_X / Q_X = 1091 / 10000 and verified in
   EXACT arbitrary-precision Python integer arithmetic (rounding UP at every
   multiplication and scaling op; zero floating-point operations in the
   certification step) to satisfy T_x(V_int / S) <= V_int / S coordinatewise,
   together with an explicit exact rational upper bound on the root generating
   function R(x). By monotonicity and height induction,
       lambda_3 <= Q_X / P_X = 10000 / 1091 ~= 9.16590284.

2. Exact deduction of p_c^{site}(Z^3) > 1609/6250 = 0.25744:
   By Georgakopoulos and Panagiotis (2023), f(r(p_c)) <= lambda_3 where
   r(p) = (1-p)/p and f(r) = (1+r)^(1+r)/r^r = 1/(p(1-p)^((1-p)/p)).
   Verified in exact integer arithmetic via
       b^b * P_X^a > Q_X^a * a^a * (b - a)^(b - a).

3. Upper bound:
   p_c^{site}(Z^3) <= 1/2 by Campanino and Russo (Ann. Probab. 13 (1985),
   478-491), as permitted by the problem contract for a one-sided bound.
"""

from collections import deque
import json
import random
import sys
import time

# Certified rational parameters.
P_X = 1091
Q_X = 10000
P_LO_NUM = 1609
P_LO_DEN = 6250

# Integer scale for exact upper-bound DAG certification.
SCALE = 10 ** 15

DIRS = (
    (1, 0, 0),
    (-1, 0, 0),
    (0, 1, 0),
    (0, -1, 0),
    (0, 0, 1),
    (0, 0, -1),
)
D_IDX = {d: i for i, d in enumerate(DIRS)}

# Connected nonempty subsets of {0, 1, 2} under the path 0 - 1 - 2.
# Pattern 5 = {0, 2} splits into the two single-cell components 1 and 4.
CPATS = (1, 2, 3, 4, 6, 7)
POP = tuple(p.bit_count() for p in range(8))


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def neg(a):
    return (-a[0], -a[1], -a[2])


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def get_adj(p, d):
    if d[0] == 1:
        return 1 if (p & 4) else 0
    if d[0] == -1:
        return 4 if (p & 1) else 0
    return p


def rel_mask(d):
    if d[0] == 1:
        return 1
    if d[0] == -1:
        return 4
    return 7


def make_frames():
    frames = []
    for d in DIRS:
        orth = [v for v in DIRS if dot(v, d) == 0]
        # Place +-x orthogonal directions last to minimize x-axis split branching.
        orth.sort(key=lambda v: (1 if v[0] != 0 else 0))
        frames.append(tuple(orth + [d]))
    fr_idx = [tuple(D_IDX[v] for v in fr) for fr in frames]
    return frames, fr_idx


def block_components(mask):
    """Return sorted tuple of connected component bitmasks of `mask` inside {0, 1, 2}."""
    if mask == 5:
        return (1, 4)
    return (mask,) if mask else ()


def gen_polycubes(max_n):
    """Enumerate all fixed 3D polycubes of sizes 1..max_n up to translation."""
    by_n = {1: {frozenset(((0, 0, 0),))}}
    for n in range(2, max_n + 1):
        nxt = set()
        for P in by_n[n - 1]:
            cands = set()
            for x, y, z in P:
                for dx, dy, dz in DIRS:
                    w = (x + dx, y + dy, z + dz)
                    if w not in P:
                        cands.add(w)
            for w in cands:
                Q = P | {w}
                mx = min(x for x, _, _ in Q)
                my = min(y for _, y, _ in Q)
                mz = min(z for _, _, z in Q)
                nxt.add(frozenset((x - mx, y - my, z - mz) for x, y, z in Q))
        by_n[n] = nxt
    return by_n


def encode_polycube_cc(P, frames, fr_idx, base_fp, back_add_fp, state_set=None):
    """Run canonical 3x1x1 connected-component FIFO-BFS on rooted polycube P.

    Verifies exact cell count, Rules 1-3, pair14, back_slot, and Rule 4 (6-cycle
    exclusion), and returns (encoding_tuple, stats_dict).
    """
    blocks = {}
    for x, y, z in P:
        b = (x // 3, y, z)
        blocks[b] = blocks.get(b, 0) | (1 << (x % 3))
    root_b = (0, 0, 0)
    assert root_b in blocks and (blocks[root_b] & 1)
    # Root component contains cell 0 of block (0, 0, 0).
    root_comps = block_components(blocks[root_b])
    root_p = next(c for c in root_comps if c & 1)
    root = (root_b, root_p)

    visited = {root}
    q = deque([root])
    node_state = {root: (None, 0, 0)}
    children_map = {}  # node -> dict of dir -> list of child nodes (1 or 2 for pair14)
    enc = []
    pair14_hits = 0
    back_hits = 0
    six_checks = 0
    total_cells = 0

    while q:
        u = q.popleft()
        ub, pu = u
        total_cells += POP[pu]
        di_u, pp_u, fp_u = node_state[u]
        fr = DIRS if di_u is None else frames[di_u]
        # Include 6th direction (-dp) when di_u >= 2, pp_u in {1, 4}, pu == 7.
        do_back = (di_u is not None and di_u >= 2 and (pp_u == 1 or pp_u == 4) and pu == 7)
        chosen = []  # (j, d, combined_mask_of_discovered_comps)
        ch_enc = []
        ch_dict = {}
        for j, d in enumerate(fr):
            vb = (ub[0] + d[0], ub[1] + d[1], ub[2] + d[2])
            if vb not in blocks:
                continue
            rv = get_adj(pu, d)
            if rv == 0:
                continue
            new_cs = [
                (vb, c)
                for c in block_components(blocks[vb])
                if (c & rv) and ((vb, c) not in visited)
            ]
            if not new_cs:
                continue
            if di_u is not None and j < 4:
                fv = (fp_u >> (3 * j)) & 7
                for _, c in new_cs:
                    assert (c & fv) == 0, f"Rule 2/3 violated at {u}->{d}: c={c}, fv={fv}"
            comb = 0
            for _, c in new_cs:
                comb |= c
            if len(new_cs) == 2:
                assert comb == 5 and D_IDX[d] >= 2 and rv == 7
                pair14_hits += 1
            else:
                assert comb in CPATS
            c_fp = 0 if di_u is None else base_fp[di_u][pp_u][j]
            cfr = frames[D_IDX[d]]
            for _, e, pe in chosen:
                if dot(e, d) == 0 and e in cfr:
                    sl = cfr.index(e)
                    if sl < 4:
                        c_fp |= (get_adj(pe, d) & rel_mask(e)) << (3 * sl)
            st_key = (
                D_IDX[d],
                pu,
                c_fp & 7,
                (c_fp >> 3) & 7,
                (c_fp >> 6) & 7,
                (c_fp >> 9) & 7,
            )
            if state_set is not None:
                assert st_key in state_set, f"State {st_key} missing from closed automaton!"
            for child in new_cs:
                visited.add(child)
                node_state[child] = (D_IDX[d], pu, c_fp)
                q.append(child)
            chosen.append((j, d, comb))
            ch_enc.append((j, comb))
            ch_dict[d] = new_cs

        # 6th direction: parent block back_slot (-dp)
        if do_back:
            d = neg(DIRS[di_u])
            vb = (ub[0] + d[0], ub[1] + d[1], ub[2] + d[2])
            if vb in blocks:
                c_back = 5 ^ pp_u
                rv = get_adj(pu, d)
                new_cs = [
                    (vb, c)
                    for c in block_components(blocks[vb])
                    if (c & rv) and ((vb, c) not in visited)
                ]
                if new_cs:
                    assert len(new_cs) == 1 and new_cs[0][1] == c_back, (
                        f"Back-slot mismatch: expected {c_back}, got {new_cs}"
                    )
                    back_hits += 1
                    bcf = 0
                    for j_e, e, pe in chosen:
                        if j_e < 4:
                            bcf |= back_add_fp[di_u][j_e][pe]
                    st_key = (
                        di_u ^ 1,
                        pu,
                        bcf & 7,
                        (bcf >> 3) & 7,
                        (bcf >> 6) & 7,
                        (bcf >> 9) & 7,
                    )
                    if state_set is not None:
                        assert st_key in state_set, f"Back state {st_key} missing!"
                    child = new_cs[0]
                    visited.add(child)
                    node_state[child] = (di_u ^ 1, pu, bcf)
                    q.append(child)
                    ch_enc.append((5, c_back))
                    ch_dict[d] = new_cs

        children_map[u] = ch_dict
        enc.append((pu, tuple(ch_enc)))

    assert total_cells == len(P), f"Cell count mismatch: {total_cells} != {len(P)}"

    # Audit Rule 4 (cell-level 6-cycle rule) on every single-component orthogonal sibling pair.
    for u, ch_dict in children_map.items():
        di_u, _, _ = node_state[u]
        if di_u is None:
            continue
        fr = frames[di_u]
        seq = [(d, ch_dict[d]) for d in fr if d in ch_dict]
        for i in range(len(seq)):
            vi, ci_list = seq[i]
            if len(ci_list) != 1:
                continue
            ci = ci_list[0]
            for j in range(i + 1, len(seq)):
                vj, cj_list = seq[j]
                if len(cj_list) != 1 or dot(vi, vj) != 0:
                    continue
                cj = cj_list[0]
                w1 = cross(vi, vj)
                w2 = neg(w1)
                rv = rel_mask(vi)
                ci_ch = children_map[ci]
                cj_ch = children_map[cj]

                def comb_mask(d_map, d_key):
                    if d_key not in d_map:
                        return 0
                    m = 0
                    for _, cp in d_map[d_key]:
                        m |= cp
                    return m

                pij = comb_mask(ci_ch, vj)
                pi1 = comb_mask(ci_ch, w1)
                pi2 = comb_mask(ci_ch, w2)
                m0 = get_adj(pij, vj) & rv
                m1 = (get_adj(pij, w1) | get_adj(pi1, vj)) & rv
                m2 = (get_adj(pij, w2) | get_adj(pi2, vj)) & rv
                for w, mw in ((vj, m0), (w1, m1), (w2, m2)):
                    if mw and w in cj_ch:
                        for g in cj_ch[w]:
                            g_ch = children_map[g]
                            if vi in g_ch:
                                for _, pg in g_ch[vi]:
                                    six_checks += 1
                                    assert (pg & mw) == 0, (
                                        f"Rule 4 violated: pg={pg}, mw={mw}"
                                    )

    return tuple(enc), (pair14_hits, back_hits, six_checks)


def audit_polycubes(frames, fr_idx, base_fp, back_add_fp, state_set):
    """Exhaustively audit all 23,952 rooted polycubes (n=1..6) plus random dense stress cases."""
    t0 = time.monotonic()
    by_n = gen_polycubes(6)
    expected = {1: 1, 2: 3, 3: 15, 4: 86, 5: 534, 6: 3481}
    for n, exp in expected.items():
        assert len(by_n[n]) == exp

    total_rooted = 0
    tot_p14 = tot_back = tot_r4 = 0
    for n in sorted(by_n):
        rooted = set()
        for P in by_n[n]:
            for ox, oy, oz in P:
                rooted.add(frozenset((x - ox, y - oy, z - oz) for x, y, z in P))
        assert len(rooted) == n * len(by_n[n])
        encs = set()
        for P in rooted:
            e, (h14, hbk, hr4) = encode_polycube_cc(
                P, frames, fr_idx, base_fp, back_add_fp, state_set
            )
            encs.add(e)
            tot_p14 += h14
            tot_back += hbk
            tot_r4 += hr4
        assert len(encs) == len(rooted), f"Injectivity failed at n={n}"
        total_rooted += len(rooted)

    # Deterministic stress test on random connected polycubes inside [0..5]x[0..3]x[0..3]
    # to heavily exercise pair14, back_slot, and active Rule 4 6-cycle exclusions.
    rng = random.Random(20261223)
    s_p14 = s_back = s_r4 = 0
    for _ in range(4000):
        target = rng.randint(10, 30)
        P = {(0, 0, 0)}
        frontier = {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
        while len(P) < target and frontier:
            w = rng.choice(tuple(frontier))
            frontier.remove(w)
            P.add(w)
            wx, wy, wz = w
            for dx, dy, dz in DIRS:
                nx, ny, nz = wx + dx, wy + dy, wz + dz
                if 0 <= nx <= 5 and 0 <= ny <= 3 and 0 <= nz <= 3 and (nx, ny, nz) not in P:
                    frontier.add((nx, ny, nz))
        _, (h14, hbk, hr4) = encode_polycube_cc(
            P, frames, fr_idx, base_fp, back_add_fp, state_set
        )
        s_p14 += h14
        s_back += hbk
        s_r4 += hr4

    assert s_p14 > 0 and s_back > 0 and s_r4 > 0, (
        f"Stress test failed to cover all cases: pair14={s_p14}, back={s_back}, r4={s_r4}"
    )
    sys.stderr.write(
        f"Audited {total_rooted} rooted polycubes (n=1..6; pair14={tot_p14}, back={tot_back}, r4={tot_r4}) "
        f"+ 4000 stress polycubes (pair14={s_p14}, back={s_back}, r4={s_r4}) in {time.monotonic()-t0:.1f}s\n"
    )


def build_tables(frames, fr_idx):
    base_fp = [[[0] * 5 for _ in range(8)] for _ in range(6)]
    add_fp = [[[[0] * 5 for _ in range(8)] for _ in range(5)] for _ in range(6)]
    for di, d in enumerate(DIRS):
        fr = frames[di]
        nd = neg(d)
        for pp in CPATS:
            for j, v in enumerate(fr):
                if j < 4:
                    cfr = frames[D_IDX[v]]
                    sl = cfr.index(nd)
                    if sl < 4:
                        base_fp[di][pp][j] = (get_adj(pp, v) & rel_mask(nd)) << (3 * sl)
        for i_e in range(4):
            e = fr[i_e]
            for pe in range(1, 8):
                for j in range(i_e + 1, 5):
                    v = fr[j]
                    if dot(e, v) == 0:
                        cfr = frames[D_IDX[v]]
                        sl = cfr.index(e)
                        if sl < 4:
                            add_fp[di][i_e][pe][j] = (get_adj(pe, v) & rel_mask(e)) << (3 * sl)

    back_add_fp = [[[0] * 8 for _ in range(4)] for _ in range(6)]
    for di in range(2, 6):
        nd = neg(DIRS[di])
        fr = frames[di]
        bfr = frames[di ^ 1]
        for i_e in range(4):
            e = fr[i_e]
            sl = bfr.index(e)
            for pe in range(1, 8):
                back_add_fp[di][i_e][pe] = (get_adj(pe, nd) & rel_mask(e)) << (3 * sl)
    return base_fp, add_fp, back_add_fp


def build_closed_dag(frames, fr_idx, base_fp, add_fp, back_add_fp):
    """Build closed 3x1x1 CC + Rule 4 interned expression DAG and root GF expression."""
    t0 = time.monotonic()
    state_id = {}
    q = deque()

    def gid(st):
        res = state_id.get(st)
        if res is None:
            res = len(state_id)
            state_id[st] = res
            q.append(st)
        return res

    # Seed root (block (0,0,0) contains cell 0 -> root component in {1, 3, 7}).
    for pu in (1, 3, 7):
        def seed_root(j, chosen):
            if j == 6:
                return
            seed_root(j + 1, chosen)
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
                        cf[sl] |= get_adj(pe, v) & rel_mask(e)
            gid((j, pu, cf[0], cf[1], cf[2], cf[3]))
            opts = [pc for pc in CPATS if pc & rv]
            if j >= 2 and rv == 7:
                opts.append(5)
            for pc in opts:
                seed_root(j + 1, chosen + ((v, pc),))
        seed_root(0, ())

    states = []
    while q:
        st = q.popleft()
        states.append(st)
        di, pp, f0, f1, f2, f3 = st
        fr = frames[di]
        fv = (f0, f1, f2, f3)
        req_self = get_adj(pp, DIRS[di])
        bf = base_fp[di][pp]
        af = add_fp[di]
        for pu in CPATS:
            if not (pu & req_self):
                continue
            do_back = (di >= 2 and (pp == 1 or pp == 4) and pu == 7)
            slot_opts = []
            for j in range(5):
                rv = get_adj(pu, fr[j])
                ff = fv[j] if j < 4 else 0
                if rv == 0:
                    slot_opts.append(())
                else:
                    opts = [pc for pc in CPATS if (pc & rv) and not (pc & ff)]
                    if fr_idx[di][j] >= 2 and rv == 7 and not (ff & 5):
                        opts.append(5)
                    slot_opts.append(tuple(opts))
            uniq_m = []
            for j in range(5):
                g = {}
                for pc in slot_opts[j]:
                    sig = tuple(af[j][pc][k] for k in range(j + 1, 5)) if j < 4 else ()
                    bsig = back_add_fp[di][j][pc] if (do_back and j < 4) else 0
                    g[(sig, bsig)] = True
                uniq_m.append(list(g.keys()))
            cur = {(bf[0], bf[1], bf[2], bf[3], bf[4], 0)}
            for j in range(5):
                nxt = set()
                frj = fr_idx[di][j]
                umj = uniq_m[j]
                for tup in cur:
                    nxt.add(tup[1:])
                    if umj:
                        cfj = tup[0]
                        gid((frj, pu, cfj & 7, (cfj >> 3) & 7, (cfj >> 6) & 7, (cfj >> 9) & 7))
                        rest = tup[1:-1]
                        bcf = tup[-1]
                        for sig, bsig in umj:
                            nxt.add(tuple(rest[t] | sig[t] for t in range(len(rest))) + (bcf | bsig,))
                cur = nxt
            if do_back:
                for tup in cur:
                    bcf = tup[-1]
                    gid((di ^ 1, pu, bcf & 7, (bcf >> 3) & 7, (bcf >> 6) & 7, (bcf >> 9) & 7))

    n_base = len(states)
    entries = []
    entry_id = {}

    def get_eid(sid, pu):
        key = (sid, pu)
        res = entry_id.get(key)
        if res is None:
            res = len(entries)
            entry_id[key] = res
            entries.append(key)
        return res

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

    # Bottom-up interned DAG:
    #   -1: const 0
    #    0: const 1
    #   (1, eid): V[eid]
    #   (2, a, b): op[a] * op[b]
    #   (3, (t1, ...)): sum op[t]
    #   (4, pop, a): x^pop * op[a]
    ops = [None]
    op_map = {}

    def mk_var(eid):
        key = (1, eid)
        r = op_map.get(key)
        if r is None:
            r = len(ops)
            op_map[key] = r
            ops.append(key)
        return r

    def mk_mul(a, b):
        if a == -1 or b == -1:
            return -1
        if a == 0:
            return b
        if b == 0:
            return a
        if a > b:
            a, b = b, a
        key = (2, a, b)
        r = op_map.get(key)
        if r is None:
            r = len(ops)
            op_map[key] = r
            ops.append(key)
        return r

    def mk_sum(terms):
        nz = [t for t in terms if t != -1]
        if not nz:
            return -1
        if len(nz) == 1:
            return nz[0]
        nz.sort()
        key = (3, tuple(nz))
        r = op_map.get(key)
        if r is None:
            r = len(ops)
            op_map[key] = r
            ops.append(key)
        return r

    def mk_scale(pop, expr):
        if expr == -1:
            return -1
        key = (4, pop, expr)
        r = op_map.get(key)
        if r is None:
            r = len(ops)
            op_map[key] = r
            ops.append(key)
        return r

    def slot_expr_for_pc(csid, pc):
        if pc == 5:
            return mk_mul(mk_var(get_eid(csid, 1)), mk_var(get_eid(csid, 4)))
        return mk_var(get_eid(csid, pc))

    def get_slot_opts(di, fv, pu):
        fr = frames[di]
        out = []
        for j in range(5):
            rv = get_adj(pu, fr[j])
            ff = fv[j] if j < 4 else 0
            if rv == 0:
                out.append(())
            else:
                opts = [pc for pc in CPATS if (pc & rv) and not (pc & ff)]
                if fr_idx[di][j] >= 2 and rv == 7 and not (ff & 5):
                    opts.append(5)
                out.append(tuple(opts))
        return out

    def build_plain_entry(sid, pu):
        di, pp, f0, f1, f2, f3 = states[sid]
        fv = (f0, f1, f2, f3)
        bf = base_fp[di][pp]
        af = add_fp[di]
        do_back = (di >= 2 and (pp == 1 or pp == 4) and pu == 7)
        c_back = (5 ^ pp) if do_back else 0
        b_dir = di ^ 1
        slot_opts = get_slot_opts(di, fv, pu)
        memo = {}

        def rec(j, cf_tup, bcf):
            if j == 5:
                if do_back:
                    bsid = get_sid((b_dir, pu, bcf & 7, (bcf >> 3) & 7, (bcf >> 6) & 7, (bcf >> 9) & 7))
                    return mk_sum((0, mk_var(get_eid(bsid, c_back))))
                return 0
            key = (j, cf_tup, bcf)
            r = memo.get(key)
            if r is not None:
                return r
            terms = [rec(j + 1, cf_tup[1:], bcf)]
            opts = slot_opts[j]
            if opts:
                cfj = cf_tup[0]
                csid = get_sid((fr_idx[di][j], pu, cfj & 7, (cfj >> 3) & 7, (cfj >> 6) & 7, (cfj >> 9) & 7))
                rest = cf_tup[1:]
                for pc in opts:
                    nxt_cf = tuple(rest[t] | af[j][pc][j + 1 + t] for t in range(len(rest)))
                    nxt_bcf = (bcf | back_add_fp[di][j][pc]) if (do_back and j < 4) else bcf
                    terms.append(mk_mul(slot_expr_for_pc(csid, pc), rec(j + 1, nxt_cf, nxt_bcf)))
            r = mk_sum(terms)
            memo[key] = r
            return r

        return rec(0, (bf[0], bf[1], bf[2], bf[3], bf[4]), 0)

    ci_memo = {}

    def eval_ci_buckets(sid_i, p_i, vj, w1, w2, vi):
        key = (sid_i, p_i, vj, w1, w2, vi)
        r = ci_memo.get(key)
        if r is not None:
            return r
        di, pp, f0, f1, f2, f3 = states[sid_i]
        fr = frames[di]
        fv = (f0, f1, f2, f3)
        bf = base_fp[di][pp]
        af = add_fp[di]
        rv_vi = rel_mask(vi)
        do_back = (di >= 2 and (pp == 1 or pp == 4) and p_i == 7)
        c_back = (5 ^ pp) if do_back else 0
        b_dir = di ^ 1
        j_vj = fr.index(vj) if vj in fr else -1
        j_w1 = fr.index(w1) if w1 in fr else -1
        j_w2 = fr.index(w2) if w2 in fr else -1
        slot_opts = get_slot_opts(di, fv, p_i)
        memo = {}

        def rec(j, cf_tup, bcf, pij, pi1, pi2):
            if j == 5:
                m0 = get_adj(pij, vj) & rv_vi
                m1 = (get_adj(pij, w1) | get_adj(pi1, vj)) & rv_vi
                m2 = (get_adj(pij, w2) | get_adj(pi2, vj)) & rv_vi
                sig = (m0 != 0, m1 != 0, m2 != 0)
                if do_back:
                    bsid = get_sid((b_dir, p_i, bcf & 7, (bcf >> 3) & 7, (bcf >> 6) & 7, (bcf >> 9) & 7))
                    expr = mk_sum((0, mk_var(get_eid(bsid, c_back))))
                else:
                    expr = 0
                return ((sig, m0, m1, m2, expr),)
            k2 = (j, cf_tup, bcf, pij, pi1, pi2)
            res = memo.get(k2)
            if res is not None:
                return res
            loc = {}

            def add_res(tup_list, mult_expr):
                for sig, m0, m1, m2, ex in tup_list:
                    mex = mk_mul(mult_expr, ex)
                    if sig not in loc:
                        loc[sig] = [m0, m1, m2, [mex]]
                    else:
                        loc[sig][0] &= m0
                        loc[sig][1] &= m1
                        loc[sig][2] &= m2
                        loc[sig][3].append(mex)

            add_res(rec(j + 1, cf_tup[1:], bcf, pij, pi1, pi2), 0)
            opts = slot_opts[j]
            if opts:
                cfj = cf_tup[0]
                csid = get_sid((fr_idx[di][j], p_i, cfj & 7, (cfj >> 3) & 7, (cfj >> 6) & 7, (cfj >> 9) & 7))
                rest = cf_tup[1:]
                for pc in opts:
                    nxt_cf = tuple(rest[t] | af[j][pc][j + 1 + t] for t in range(len(rest)))
                    nxt_bcf = (bcf | back_add_fp[di][j][pc]) if (do_back and j < 4) else bcf
                    add_res(
                        rec(
                            j + 1,
                            nxt_cf,
                            nxt_bcf,
                            pc if j == j_vj else pij,
                            pc if j == j_w1 else pi1,
                            pc if j == j_w2 else pi2,
                        ),
                        slot_expr_for_pc(csid, pc),
                    )
            out = tuple((sig, v[0], v[1], v[2], mk_sum(v[3])) for sig, v in sorted(loc.items()))
            memo[k2] = out
            return out

        raw = rec(0, (bf[0], bf[1], bf[2], bf[3], bf[4]), 0, 0, 0, 0)
        out = tuple((m0, m1, m2, mk_scale(POP[p_i], ex)) for _, m0, m1, m2, ex in raw if ex != -1)
        ci_memo[key] = out
        return out

    cj_memo = {}

    def eval_cj_cleared(sid_j, p_j, masks, vi, vj, w1, w2):
        key = (sid_j, p_j, masks, vi, vj, w1, w2)
        r = cj_memo.get(key)
        if r is not None:
            return r
        m0, m1, m2 = masks
        if m0 == 0 and m1 == 0 and m2 == 0:
            res = mk_var(get_eid(sid_j, p_j))
            cj_memo[key] = res
            return res
        di, pp, f0, f1, f2, f3 = states[sid_j]
        fr = frames[di]
        fv = (f0, f1, f2, f3)
        bf = base_fp[di][pp]
        af = add_fp[di]
        do_back = (di >= 2 and (pp == 1 or pp == 4) and p_j == 7)
        c_back = (5 ^ pp) if do_back else 0
        b_dir = di ^ 1
        clear_map = {vj: m0, w1: m1, w2: m2}
        slot_opts = get_slot_opts(di, fv, p_j)
        memo = {}

        def rec(j, cf_tup, bcf):
            if j == 5:
                if do_back:
                    bsid = get_sid((b_dir, p_j, bcf & 7, (bcf >> 3) & 7, (bcf >> 6) & 7, (bcf >> 9) & 7))
                    return mk_sum((0, mk_var(get_eid(bsid, c_back))))
                return 0
            k2 = (j, cf_tup, bcf)
            res = memo.get(k2)
            if res is not None:
                return res
            terms = [rec(j + 1, cf_tup[1:], bcf)]
            opts = slot_opts[j]
            if opts:
                cfj = cf_tup[0]
                csid = get_sid((fr_idx[di][j], p_j, cfj & 7, (cfj >> 3) & 7, (cfj >> 6) & 7, (cfj >> 9) & 7))
                cm = clear_map.get(fr[j], 0)
                if cm:
                    csid = clear_slot(csid, vi, cm)
                rest = cf_tup[1:]
                for pc in opts:
                    nxt_cf = tuple(rest[t] | af[j][pc][j + 1 + t] for t in range(len(rest)))
                    nxt_bcf = (bcf | back_add_fp[di][j][pc]) if (do_back and j < 4) else bcf
                    terms.append(mk_mul(slot_expr_for_pc(csid, pc), rec(j + 1, nxt_cf, nxt_bcf)))
            res = mk_sum(terms)
            memo[k2] = res
            return res

        res = mk_scale(POP[p_j], rec(0, (bf[0], bf[1], bf[2], bf[3], bf[4]), 0))
        cj_memo[key] = res
        return res

    def build_r4_entry(sid, pu):
        di, pp, f0, f1, f2, f3 = states[sid]
        fr = frames[di]
        fv = (f0, f1, f2, f3)
        bf = base_fp[di][pp]
        af = add_fp[di]
        do_back = (di >= 2 and (pp == 1 or pp == 4) and pu == 7)
        c_back = (5 ^ pp) if do_back else 0
        b_dir = di ^ 1
        slot_opts = get_slot_opts(di, fv, pu)
        entry_terms = []

        for smask in range(32):
            chosen_slots = [j for j in range(5) if (smask >> j) & 1]
            if any(not slot_opts[j] for j in chosen_slots):
                continue
            used = set()
            pairs = []
            for ii in range(len(chosen_slots)):
                si = chosen_slots[ii]
                if si in used:
                    continue
                for jj in range(ii + 1, len(chosen_slots)):
                    sj = chosen_slots[jj]
                    if sj in used:
                        continue
                    if dot(fr[si], fr[sj]) == 0:
                        used.add(si)
                        used.add(sj)
                        pairs.append((si, sj))
                        break
            first_to_second = {si: sj for si, sj in pairs}
            second_to_first = {sj: si for si, sj in pairs}
            sub_memo = {}

            def rec_p(idx, cf_tup, bcf, pend_tup):
                if idx == len(chosen_slots):
                    if do_back:
                        bsid = get_sid((b_dir, pu, bcf & 7, (bcf >> 3) & 7, (bcf >> 6) & 7, (bcf >> 9) & 7))
                        return mk_sum((0, mk_var(get_eid(bsid, c_back))))
                    return 0
                mk = (idx, cf_tup, bcf, pend_tup)
                cached = sub_memo.get(mk)
                if cached is not None:
                    return cached
                j = chosen_slots[idx]
                cfj = cf_tup[j]
                csid = get_sid((fr_idx[di][j], pu, cfj & 7, (cfj >> 3) & 7, (cfj >> 6) & 7, (cfj >> 9) & 7))
                tlist = []
                if j in first_to_second:
                    for pc in slot_opts[j]:
                        ncf = list(cf_tup)
                        for k in range(j + 1, 5):
                            ncf[k] |= af[j][pc][k]
                        nbcf = (bcf | back_add_fp[di][j][pc]) if (do_back and j < 4) else bcf
                        if pc == 5:
                            tlist.append(mk_mul(slot_expr_for_pc(csid, 5), rec_p(idx + 1, tuple(ncf), nbcf, pend_tup)))
                        else:
                            tlist.append(rec_p(idx + 1, tuple(ncf), nbcf, pend_tup + ((j, csid, pc),)))
                elif j in second_to_first:
                    si = second_to_first[j]
                    found = None
                    for idx_p, (sk, scsid, spc) in enumerate(pend_tup):
                        if sk == si:
                            found = (idx_p, scsid, spc)
                            break
                    if found is None:
                        for pc in slot_opts[j]:
                            ncf = list(cf_tup)
                            for k in range(j + 1, 5):
                                ncf[k] |= af[j][pc][k]
                            nbcf = (bcf | back_add_fp[di][j][pc]) if (do_back and j < 4) else bcf
                            tlist.append(mk_mul(slot_expr_for_pc(csid, pc), rec_p(idx + 1, tuple(ncf), nbcf, pend_tup)))
                    else:
                        idx_p, csid_i, p_i = found
                        npend = pend_tup[:idx_p] + pend_tup[idx_p + 1 :]
                        vi, vj = fr[si], fr[j]
                        w1 = cross(vi, vj)
                        w2 = neg(w1)
                        bks = eval_ci_buckets(csid_i, p_i, vj, w1, w2, vi)
                        for pc in slot_opts[j]:
                            ncf = list(cf_tup)
                            for k in range(j + 1, 5):
                                ncf[k] |= af[j][pc][k]
                            nbcf = (bcf | back_add_fp[di][j][pc]) if (do_back and j < 4) else bcf
                            sub = rec_p(idx + 1, tuple(ncf), nbcf, npend)
                            if pc == 5:
                                pair_ex = mk_mul(mk_var(get_eid(csid_i, p_i)), slot_expr_for_pc(csid, 5))
                            else:
                                pair_ex = mk_sum([
                                    mk_mul(ex_i, eval_cj_cleared(csid, pc, (m0, m1, m2), vi, vj, w1, w2))
                                    for m0, m1, m2, ex_i in bks
                                ])
                            tlist.append(mk_mul(pair_ex, sub))
                else:
                    for pc in slot_opts[j]:
                        ncf = list(cf_tup)
                        for k in range(j + 1, 5):
                            ncf[k] |= af[j][pc][k]
                        nbcf = (bcf | back_add_fp[di][j][pc]) if (do_back and j < 4) else bcf
                        tlist.append(mk_mul(slot_expr_for_pc(csid, pc), rec_p(idx + 1, tuple(ncf), nbcf, pend_tup)))
                res = mk_sum(tlist)
                sub_memo[mk] = res
                return res

            entry_terms.append(rec_p(0, (bf[0], bf[1], bf[2], bf[3], bf[4]), 0, ()))

        return mk_sum(entry_terms)

    entry_root = []
    entry_pop = []
    for sid in range(n_base):
        di, pp, _, _, _, _ = states[sid]
        req_self = get_adj(pp, DIRS[di])
        for pu in CPATS:
            if pu & req_self:
                eid = get_eid(sid, pu)
                while len(entry_root) <= eid:
                    entry_root.append(-1)
                    entry_pop.append(0)
                entry_root[eid] = build_r4_entry(sid, pu)
                entry_pop[eid] = POP[pu]

    ei = 0
    while ei < len(entries):
        if ei >= len(entry_root) or entry_root[ei] == -1:
            sid, pu = entries[ei]
            while len(entry_root) <= ei:
                entry_root.append(-1)
                entry_pop.append(0)
            entry_root[ei] = build_plain_entry(sid, pu)
            entry_pop[ei] = POP[pu]
        ei += 1

    # Root generating function expression over all rooted components pu in (1, 3, 7).
    root_terms = []
    for pu in (1, 3, 7):
        r_opts = []
        for j in range(6):
            rv = get_adj(pu, DIRS[j])
            if rv == 0:
                r_opts.append(())
            else:
                opts = [pc for pc in CPATS if pc & rv]
                if j >= 2 and rv == 7:
                    opts.append(5)
                r_opts.append(tuple(opts))
        r_memo = {}

        def rec_root(j, cf_tup):
            if j == 6:
                return 0
            key = (j, cf_tup)
            res = r_memo.get(key)
            if res is not None:
                return res
            terms = [rec_root(j + 1, cf_tup[1:])]
            opts = r_opts[j]
            if opts:
                cfj = cf_tup[0]
                csid = get_sid((j, pu, cfj & 7, (cfj >> 3) & 7, (cfj >> 6) & 7, (cfj >> 9) & 7))
                rest = cf_tup[1:]
                v = DIRS[j]
                for pc in opts:
                    nxt_cf = list(rest)
                    for t in range(len(rest)):
                        w = DIRS[j + 1 + t]
                        if dot(v, w) == 0:
                            cfr = frames[j + 1 + t]
                            sl = cfr.index(v)
                            if sl < 4:
                                nxt_cf[t] |= (get_adj(pc, w) & rel_mask(v)) << (3 * sl)
                    terms.append(mk_mul(slot_expr_for_pc(csid, pc), rec_root(j + 1, tuple(nxt_cf))))
            res = mk_sum(terms)
            r_memo[key] = res
            return res

        root_terms.append(mk_scale(POP[pu], rec_root(0, (0, 0, 0, 0, 0, 0))))
    root_gf_op = mk_sum(root_terms)

    # Confirm no new states were added during root_gf construction.
    assert len(entries) == len(entry_root)

    sys.stderr.write(
        f"Closed 3x1x1 CC + 6-cycle DAG: base={n_base}, states={len(states)}, "
        f"entries={len(entries)}, ops={len(ops)} ({time.monotonic()-t0:.1f}s)\n"
    )
    return states, entries, ops, entry_root, entry_pop, root_gf_op


def propose_certificate(n_en, ops, entry_root, entry_pop, p_x, q_x, scale):
    """Propose a strictly positive integer vector V_int via float fixed-point iteration."""
    t0 = time.monotonic()
    x = p_x / q_x
    xp = [x ** k for k in range(4)]
    n_op = len(ops)
    v = [0.0] * n_en
    nv = [0.0] * n_en
    ov = [0.0] * n_op
    ov[0] = 1.0
    # Iterate slightly above x to build a tiny safety cushion for integer rounding up.
    x_prop = x + 1.5e-5
    xpp = [x_prop ** k for k in range(4)]
    for it in range(1, 500):
        for oid in range(1, n_op):
            op = ops[oid]
            k = op[0]
            if k == 1:
                ov[oid] = v[op[1]]
            elif k == 2:
                ov[oid] = ov[op[1]] * ov[op[2]]
            elif k == 3:
                s = 0.0
                for t in op[1]:
                    s += ov[t]
                ov[oid] = s
            else:
                ov[oid] = xpp[op[1]] * ov[op[2]]
        mx = 0.0
        max_r = 0.0
        for eid in range(n_en):
            val = xpp[entry_pop[eid]] * ov[entry_root[eid]]
            nv[eid] = val
            if val > mx:
                mx = val
            if v[eid] > 0.0:
                r = val / v[eid]
                if r > max_r:
                    max_r = r
        v, nv = nv, v
        if it >= 40 and max_r < 1.00001:
            # Check convergence at true x too.
            break

    # Scale UP slightly (+1e-4) and convert to exact positive integers.
    v_int = [max(1, int(val * scale * 1.0001) + 10) for val in v]
    sys.stderr.write(f"Proposed certificate in {it} float iters (mx={mx:.4f}, {time.monotonic()-t0:.1f}s)\n")
    return v_int


def verify_exact_integer_dag(n_en, ops, entry_root, entry_pop, root_gf_op, p_x, q_x, scale, v_int):
    """Verify T_x(V_int / S) <= V_int / S coordinatewise in pure exact Python int arithmetic.

    Rounding UP at every multiplication and scaling op guarantees:
        ov[oid] / S >= exact_op_value(oid, V_int / S)   for every DAG op oid.
    """
    t0 = time.monotonic()
    xp_num = [p_x ** k for k in range(4)]
    xp_den = [q_x ** k for k in range(4)]
    n_op = len(ops)
    ov = [0] * n_op
    ov[0] = scale
    s_m1 = scale - 1

    for oid in range(1, n_op):
        op = ops[oid]
        k = op[0]
        if k == 1:
            ov[oid] = v_int[op[1]]
        elif k == 2:
            ov[oid] = (ov[op[1]] * ov[op[2]] + s_m1) // scale
        elif k == 3:
            acc = 0
            for t in op[1]:
                acc += ov[t]
            ov[oid] = acc
        else:
            pop = op[1]
            den = xp_den[pop]
            ov[oid] = (ov[op[2]] * xp_num[pop] + den - 1) // den

    max_num = 0
    max_den = 1
    for eid in range(n_en):
        pop = entry_pop[eid]
        den = xp_den[pop]
        lhs = (ov[entry_root[eid]] * xp_num[pop] + den - 1) // den
        rhs = v_int[eid]
        assert type(rhs) is int and rhs > 0
        if lhs > rhs:
            raise AssertionError(f"Exact check failed at entry {eid}: lhs={lhs} > rhs={rhs}")
        if lhs * max_den > max_num * rhs:
            max_num = lhs
            max_den = rhs

    root_up = ov[root_gf_op]
    assert root_up > 0
    sys.stderr.write(
        f"EXACT INTEGER VERIFICATION PASSED at x={p_x}/{q_x} ({time.monotonic()-t0:.1f}s): "
        f"max(T_x(V)/V) <= {max_num/max_den:.9f} <= 1, root GF R(x) <= {root_up/scale:.6f}\n"
    )
    return max_num, max_den, root_up


def verify_gp_site_bound(a, b, x_num, x_den):
    """Verify f(r(a/b)) > x_den/x_num via exact integer inequality b^b * x_num^a > x_den^a * a^a * (b-a)^(b-a)."""
    assert 0 < a < b and 0 < x_num < x_den
    lhs = (b ** b) * (x_num ** a)
    rhs = (x_den ** a) * (a ** a) * ((b - a) ** (b - a))
    assert lhs > rhs, f"Georgakopoulos-Panagiotis integer check failed at {a}/{b}"
    sys.stderr.write(
        f"Verified f(r({a}/{b})) > {x_den}/{x_num} in exact integer arithmetic "
        f"(p_lo = {a/b:.6f} > 0.2522, +{(a/b - 0.25642):.5f} over chelindos-eng-2).\n"
    )


def main():
    frames, fr_idx = make_frames()
    base_fp, add_fp, back_add_fp = build_tables(frames, fr_idx)
    states, entries, ops, entry_root, entry_pop, root_gf_op = build_closed_dag(
        frames, fr_idx, base_fp, add_fp, back_add_fp
    )
    audit_polycubes(frames, fr_idx, base_fp, back_add_fp, set(states))
    v_int = propose_certificate(len(entries), ops, entry_root, entry_pop, P_X, Q_X, SCALE)
    verify_exact_integer_dag(
        len(entries), ops, entry_root, entry_pop, root_gf_op, P_X, Q_X, SCALE, v_int
    )
    verify_gp_site_bound(P_LO_NUM, P_LO_DEN, P_X, Q_X)
    print(json.dumps({"interval": [f"{P_LO_NUM}/{P_LO_DEN}", "1/2"]}))


if __name__ == "__main__":
    main()
