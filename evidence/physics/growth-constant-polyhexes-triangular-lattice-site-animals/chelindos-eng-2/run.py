#!/usr/bin/env python3
"""Certified upper bound on the growth constant lambda_H of fixed polyhexes
(site animals on the triangular lattice, OEIS A001207).

Method: Finite-state reflection-canonicalized multi-step breadth-first search
(BFS) branching grammar with coupled twig expansions of up to MAX_E = 3 popped
cells over an asymmetric reflection-closed neighborhood B of 27 offsets
(full radius-2 ball plus all radius-3 offsets with Cartesian x-coordinate
2*x + y <= -1).

Each state s = (K, Vq) tracks, in a cell's local oriented frame (up to mirror
reflection across the parent axis):
  - K  : cells in B guaranteed to lie in V u F when the cell u is popped, and
  - Vq : cells in B guaranteed to lie in V (sitting in the BFS queue ahead of
         any descendant of u) when u is popped.

From each state s, we expand up to MAX_E = 3 cells in exact local BFS order
(stopping early if the local queue empties), keeping exact knowledge of all
visited and examined cells across the entire coupled twig without clipping to
B, and then project each remaining open queue cell back to a canonical state in
B (recording earlier open queue cells' six neighbors in K and later open queue
cells in Vq).

We construct the complete closed reachable state graph (4,788 states) from the
root state (0, 0), independently verify invariants and injectivity on all fixed
polyhexes for n = 1..6 (OEIS A001207: 1, 3, 11, 44, 186, 814), compute a
floating-point approximate fixed point (used solely as a heuristic), round to
exact positive rationals p_s / Q (Q = 10^12), and verify every supersolution
inequality

    sum_{(e, t, mult)} mult * (B_DEN / B_NUM)^e * prod_{j in t} (p_j / Q) <= p_s / Q

in exact arbitrary-precision Python integer arithmetic with B_NUM = 563 and
B_DEN = 100.

This certifies lambda_H <= 563 / 100 = 5.63, strictly improving the baseline
upper bound 5.9047 (Voge and Guttmann, 2003) by 0.2747. The lower endpoint
4.80 is the refereed bound from Voge and Guttmann (2003), lambda_H >= 4.8049
> 4.80, permitted by the problem contract for a one-sided certificate.
"""

from collections import Counter, defaultdict, deque
import json
import math
import sys

# Axial coordinates (x, y) on the triangular lattice, CCW neighbor order.
DIRS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

# Fixed relative scan order in each node's local frame (parent is at (-1, 0)).
SCAN = (0, 5, 1, 2, 3, 4)

# Number of popped cells per coupled BFS twig expansion.
MAX_E = 3

# Target certified rational upper bound b = B_NUM / B_DEN (z = B_DEN / B_NUM).
B_NUM = 563
B_DEN = 100


def rot(x, y):
    """60-degree CCW rotation: rot(DIRS[d]) == DIRS[(d + 1) % 6]."""
    return (-y, x + y)


def rotk(x, y, k):
    """Apply rot k times (mod 6)."""
    k %= 6
    for _ in range(k):
        x, y = rot(x, y)
    return (x, y)


def refl(x, y):
    """Reflection across the parent axis (1, 0) -- (-1, 0).

    Satisfies refl(R(v)) == R^{-1}(refl(v)) and preserves 2*x + y.
    """
    return (x + y, -y)


def hex_dist(x, y):
    """Graph distance from (0, 0) on the triangular lattice."""
    return (abs(x) + abs(y) + abs(x + y)) // 2


ROT_DIRS = [[rotk(dx, dy, g) for dx, dy in DIRS] for g in range(6)]


def build_lattice_tables():
    """Build the 27-offset reflection-closed neighborhood B and lookup tables."""
    for d in range(6):
        assert rot(*DIRS[d]) == DIRS[(d + 1) % 6]
        rx, ry = refl(*rot(*DIRS[d]))
        assert (rx, ry) == rotk(*refl(*DIRS[d]), -1)

    keep_set = {
        (x, y)
        for x in range(-3, 4)
        for y in range(-3, 4)
        if 1 <= hex_dist(x, y) <= 2 or (hex_dist(x, y) == 3 and 2 * x + y <= -1)
    }
    keep_list = sorted(keep_set)
    assert len(keep_list) == 27
    bit = {c: (1 << i) for i, c in enumerate(keep_list)}

    # Verify reflection closure of B.
    for c in keep_list:
        assert refl(*c) in bit

    refl_tbl = [bit[refl(*c)] for c in keep_list]

    parent_bit = bit[(-1, 0)]
    parent_nbrs = 0
    for dx, dy in DIRS:
        c = (-1 + dx, dy)
        if c in bit:
            parent_nbrs |= bit[c]

    inv_rot = [{rotk(c[0], c[1], g): bit[c] for c in keep_list} for g in range(6)]

    return keep_list, bit, refl_tbl, parent_bit, parent_nbrs, inv_rot


def apply_table(mask, tb):
    res = 0
    m = mask
    while m:
        lsb = m & -m
        res |= tb[lsb.bit_length() - 1]
        m ^= lsb
    return res


def build_grammar(keep_list, refl_tbl, parent_bit, parent_nbrs, inv_rot):
    """Construct the complete closed reachable multi-step BFS state graph."""

    def canon(km, vm):
        rk = apply_table(km, refl_tbl)
        rv = apply_table(vm, refl_tbl)
        if (rk, rv) < (km, vm):
            return (rk, rv), True
        return (km, vm), False

    def proj_state(pos, g, k_set, vq_iter):
        px, py = pos
        inv = inv_rot[g]
        km = parent_bit | parent_nbrs
        for cx, cy in k_set:
            b = inv.get((cx - px, cy - py))
            if b is not None:
                km |= b
        vm = 0
        for cx, cy in vq_iter:
            b = inv.get((cx - px, cy - py))
            if b is not None:
                vm |= b
        state, flipped = canon(km, vm)
        return state, flipped

    def decode_mask(mask):
        res = set()
        m = mask
        while m:
            lsb = m & -m
            res.add(keep_list[lsb.bit_length() - 1])
            m ^= lsb
        return res

    def expand_state(state):
        k_mask, vq_mask = state
        k0 = decode_mask(k_mask)
        k0.add((0, 0))
        vq0 = decode_mask(vq_mask)
        vq0_nbrs = {(qx + dx, qy + dy) for qx, qy in vq0 for dx, dy in DIRS}

        cnt = Counter()
        leaf_states = set()
        # Exact mapping from twig pop-record sequence to (e, child_states, child_specs).
        # Used by the empirical polyhex self-test.
        records = {}

        def dfs(k_set, q_twig, e, rec):
            if e == MAX_E or not q_twig:
                if not q_twig:
                    cnt[(e, ())] += 1
                    records[rec] = (e, (), ())
                    return
                children = []
                child_specs = []
                k_cur = set(k_set)
                for j, (qpos, qg) in enumerate(q_twig):
                    later = [p for p, _ in q_twig[j + 1 :]]
                    cs, flipped = proj_state(qpos, qg, k_cur, later)
                    children.append(cs)
                    child_specs.append((qpos, qg, flipped, cs))
                    leaf_states.add(cs)
                    qx, qy = qpos
                    for dx, dy in DIRS:
                        k_cur.add((qx + dx, qy + dy))
                cnt[(e, tuple(sorted(children)))] += 1
                records[rec] = (e, tuple(children), tuple(child_specs))
                return

            (ux, uy), g = q_twig[0]
            rest_q = q_twig[1:]
            rdirs = ROT_DIRS[g]
            free = []
            for d in SCAN:
                dx, dy = rdirs[d]
                w = (ux + dx, uy + dy)
                if w not in k_set:
                    free.append((d, w))
            m = len(free)
            k_next = k_set | {w for _, w in free}
            if e == 0:
                # After popping (0, 0), every cell in Vq0 is popped strictly
                # before any subsequent descendant, so all 6 of its neighbors
                # lie in V u F.
                k_next |= vq0_nbrs
            for mask in range(1 << m):
                chosen = tuple(free[j][0] for j in range(m) if (mask >> j) & 1)
                if mask == 0:
                    dfs(k_next, rest_q, e + 1, rec + (chosen,))
                else:
                    added = tuple(
                        (free[j][1], (g + free[j][0]) % 6)
                        for j in range(m)
                        if (mask >> j) & 1
                    )
                    dfs(k_next, rest_q + added, e + 1, rec + (chosen,))

        dfs(k0, (((0, 0), 0),), 0, ())
        return sorted(cnt.items()), leaf_states, records

    root_state = (0, 0)
    seen = {root_state}
    queue = deque([root_state])
    trans_map = {}
    records_root_cache = {}
    while queue:
        s = queue.popleft()
        items, leaves, recs = expand_state(s)
        trans_map[s] = items
        records_root_cache[s] = recs
        for c in leaves:
            if c not in seen:
                seen.add(c)
                queue.append(c)

    states = sorted(seen)
    idx = {s: i for i, s in enumerate(states)}
    root_idx = idx[root_state]

    grouped = []
    for s in states:
        grouped.append(
            [((e, tuple(idx[c] for c in tup)), mult) for (e, tup), mult in trans_map[s]]
        )

    return states, idx, root_idx, grouped, records_root_cache


def self_test_polyhexes(keep_list, records_map):
    """Verify invariants, transition membership, and injectivity on n = 1..6."""
    expected = {1: 1, 2: 3, 3: 11, 4: 44, 5: 186, 6: 814}

    def canonical(cells):
        min_y = min(y for _, y in cells)
        min_x = min(x for x, y in cells if y == min_y)
        return frozenset((x - min_x, y - min_y) for x, y in cells)

    def local_to_global(origin, g, h, q):
        qx, qy = q
        if h == -1:
            qx, qy = refl(qx, qy)
        rx, ry = rotk(qx, qy, g)
        return (origin[0] + rx, origin[1] + ry)

    def encode(cells):
        # Simulate the exact dynamic-handedness twig-coupled global BFS.
        # At each twig root (u, g, h, state), verify (I1) and (I2), then trace
        # up to MAX_E expansions in exact global BFS order and verify the
        # resulting pop-record tuple and child states match records_map[state].
        visited3 = {(0, 0)}
        forbidden3 = set()
        g_q = deque([((0, 0), 0, 1)])
        # Map cell -> active twig tracker [origin, og, oh, state, lq, rec, e]
        twig_of = {(0, 0): [(0, 0), 0, 1, (0, 0), [((0, 0), 0)], [], 0]}
        tree_code = []

        while g_q:
            u, g, h = g_q.popleft()
            tr = twig_of[u]
            origin, og, oh, state, lq, rec, e = tr
            # If starting a new twig at u, verify (I1) and (I2).
            if e == 0:
                km, vm = state
                for i, q_off in enumerate(keep_list):
                    if (km >> i) & 1:
                        cell = local_to_global(origin, og, oh, q_off)
                        assert cell in visited3 or cell in forbidden3
                    if (vm >> i) & 1:
                        cell = local_to_global(origin, og, oh, q_off)
                        assert cell in visited3

            # Verify u is indeed the front of its twig's local queue.
            lpos, lg = lq.pop(0)
            assert local_to_global(origin, og, oh, lpos) == u
            assert (lg * oh + og) % 6 == g
            assert oh == h

            chosen = []
            for d in SCAN:
                w = local_to_global(u, g, h, DIRS[d])
                if w in visited3 or w in forbidden3:
                    continue
                if w in cells:
                    visited3.add(w)
                    chosen.append(d)
                    nw_g = (g + h * d) % 6
                    g_q.append((w, nw_g, h))
                    n_dx, n_dy = rotk(*DIRS[d], lg)
                    lq.append(((lpos[0] + n_dx, lpos[1] + n_dy), (lg + d) % 6))
                else:
                    forbidden3.add(w)

            rec.append(tuple(chosen))
            e += 1
            tr[6] = e
            tree_code.append(tuple(chosen))

            if e == MAX_E or not lq:
                rec_t = tuple(rec)
                assert rec_t in records_map[state], (state, rec_t)
                _, _, child_specs = records_map[state][rec_t]
                assert len(child_specs) == len(lq)
                for (qpos, qg), (spos, sg, flipped, cs) in zip(lq, child_specs):
                    assert qpos == spos and qg == sg
                    w_cell = local_to_global(origin, og, oh, qpos)
                    wg = (og + oh * qg) % 6
                    wh = -oh if flipped else oh
                    # Update g_q entry's handedness for w_cell when it is later popped.
                    twig_of[w_cell] = [w_cell, wg, wh, cs, [((0, 0), 0)], [], 0]
            else:
                for qpos, qg in lq:
                    w_cell = local_to_global(origin, og, oh, qpos)
                    if w_cell not in twig_of:
                        twig_of[w_cell] = tr

            # Sync handedness of any updated node waiting in g_q.
            if e == MAX_E and lq:
                updated = {}
                for (qpos, qg), (spos, sg, flipped, cs) in zip(lq, child_specs):
                    if flipped:
                        wc = local_to_global(origin, og, oh, qpos)
                        updated[wc] = -oh
                if updated:
                    new_gq = deque()
                    for cu, cg, ch in g_q:
                        if cu in updated:
                            new_gq.append((cu, cg, updated[cu]))
                        else:
                            new_gq.append((cu, cg, ch))
                    g_q = new_gq

        assert visited3 == cells
        return tuple(tree_code)

    level = {frozenset([(0, 0)])}
    for n in range(1, 7):
        assert len(level) == expected[n], (n, len(level))
        codes = set()
        for poly in level:
            code = encode(poly)
            assert code not in codes, f"collision at n={n}"
            codes.add(code)
        if n < 6:
            nxt = set()
            for poly in level:
                for x, y in poly:
                    for dx, dy in DIRS:
                        c = (x + dx, y + dy)
                        if c not in poly:
                            nxt.add(canonical(poly | {c}))
            level = nxt


def find_and_verify_certificate(grouped, root_idx):
    """Compute positive rationals p_s / Q and verify the supersolution exactly."""
    n = len(grouped)
    z_f = B_DEN / B_NUM
    zp = [z_f ** e for e in range(MAX_E + 1)]

    # Heuristic Gauss-Seidel floating-point fixed-point iteration.
    x = [0.0] * n
    converged = False
    for _ in range(1500):
        max_diff = 0.0
        for i in range(n):
            tot = 0.0
            for (e, tup), mult in grouped[i]:
                prod = mult * zp[e]
                for j in tup:
                    prod *= x[j]
                tot += prod
            if not math.isfinite(tot) or tot > 1e5:
                raise RuntimeError("Iteration diverged; target B_NUM/B_DEN is too small")
            diff = abs(tot - x[i])
            if diff > max_diff:
                max_diff = diff
            x[i] = tot
        if max_diff < 1e-11:
            converged = True
            break
    if not converged:
        raise RuntimeError("Float fixed-point iteration did not converge")

    # Bucket each state's terms by (e, deg) to accelerate exact big-integer arithmetic.
    Q = 10 ** 12
    max_deg_of = []
    buckets_of = []
    for i in range(n):
        max_deg = max((len(tup) for (_, tup), _ in grouped[i]), default=0)
        M = max(1, max_deg)
        max_deg_of.append(M)
        bmap = defaultdict(list)
        for (e, tup), mult in grouped[i]:
            bmap[(e, len(tup))].append((mult, tup))
        items = []
        for (e, deg), tlist in sorted(bmap.items()):
            coeff = (B_DEN ** e) * (B_NUM ** (MAX_E - e)) * (Q ** (M - deg))
            items.append((coeff, tlist))
        buckets_of.append(items)

    bnum_pow = B_NUM ** MAX_E
    denoms = [bnum_pow * (Q ** (M - 1)) for M in max_deg_of]

    # Round float proposal upward to common denominator Q, then refine with
    # exact integer Gauss-Seidel upward rounding until every state holds.
    p = [max(1, math.ceil(val * Q)) for val in x]

    def state_lhs(i):
        lhs = 0
        for coeff, tlist in buckets_of[i]:
            sub = 0
            for mult, tup in tlist:
                term = mult
                for j in tup:
                    term *= p[j]
                sub += term
            lhs += coeff * sub
        return lhs

    for _ in range(2000):
        changed = False
        for i in range(n):
            lhs = state_lhs(i)
            denom = denoms[i]
            req = (lhs + denom - 1) // denom
            if req > p[i]:
                p[i] = req
                changed = True
        if not changed:
            break

    # Final independent exact integer verification across all states.
    min_slack = None
    for i in range(n):
        lhs = state_lhs(i)
        rhs = denoms[i] * p[i]
        assert lhs <= rhs, f"Supersolution failed at state {i}: lhs={lhs} > rhs={rhs}"
        slack = (rhs - lhs) / rhs
        if min_slack is None or slack < min_slack:
            min_slack = slack

    return Q, p, min_slack


def main():
    keep_list, _, refl_tbl, parent_bit, parent_nbrs, inv_rot = build_lattice_tables()
    states, _, root_idx, grouped, records_map = build_grammar(
        keep_list, refl_tbl, parent_bit, parent_nbrs, inv_rot
    )
    self_test_polyhexes(keep_list, records_map)
    Q, p, min_slack = find_and_verify_certificate(grouped, root_idx)

    assert B_NUM == 563 and B_DEN == 100
    print(
        f"Verified {len(states)} states (MAX_E={MAX_E}, |B|={len(keep_list)}, "
        f"root x_0 <= {p[root_idx]}/{Q}, min relative slack {min_slack:.3e}); "
        f"polyhexes n=1..6 passed.",
        file=sys.stderr,
    )
    print(json.dumps({"interval": ["4.80", "5.63"]}))


if __name__ == "__main__":
    main()
