#!/usr/bin/env python3
"""Certified upper bound on the growth constant lambda_H of fixed polyhexes
(site animals on the triangular lattice).

Method: Finite-state rotation-invariant breadth-first search (BFS) branching
grammar over the radius-2 neighborhood (18 offsets), tracking both:
  - K  : cells known to lie in V u F when the current cell u is popped, and
  - Vq : cells known to lie in V when u is popped (so all 6 of their neighbors
         lie in V u F when any child of u is later popped).

We construct the complete reachable state graph from the root state (0, 0),
verify the BFS knowledge invariant and injectivity on all fixed polyhexes for
n = 1..6 (OEIS A001207: 1, 3, 11, 44, 186, 814), compute a floating-point
approximate fixed point, round it to exact positive rationals p_s / Q, and
verify the supersolution inequality

    z * sum_{t in T(s)} prod_{j in t} (p_j / Q) <= p_s / Q

for every reachable state s in exact Python integer arithmetic with
z = 1000 / 5783.

This certifies lambda_H <= 5783 / 1000 = 5.783, strictly improving the
baseline upper bound 5.9047 (Voge and Guttmann, 2003). The lower endpoint
4.80 is the refereed bound from Voge and Guttmann (2003), lambda_H >= 4.8049
> 4.80, permitted by the problem contract for a one-sided certificate.
"""

from collections import Counter, deque
import json
import math
import sys

# Axial coordinates (x, y) on the triangular lattice, CCW neighbor order.
DIRS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

# Relative scan order at every popped cell (permutation of 0..5).
# In a cell's local frame its parent lies in direction 3 = (-1, 0),
# so the three potentially free directions are {0, 5, 1}.
SCAN = (0, 5, 1, 2, 3, 4)

# Target certified rational upper bound b = B_NUM / B_DEN (z = B_DEN / B_NUM).
B_NUM = 5783
B_DEN = 1000


def rot(x, y):
    """60-degree counter-clockwise rotation: rot(DIRS[d]) == DIRS[(d+1) % 6]."""
    return (-y, x + y)


def rotk(x, y, k):
    """Apply rot k times (mod 6)."""
    k %= 6
    for _ in range(k):
        x, y = rot(x, y)
    return (x, y)


def build_lattice_tables():
    """Precompute the 18-cell radius-2 ball and bitmask transition tables."""
    for d in range(6):
        assert rot(*DIRS[d]) == DIRS[(d + 1) % 6]

    dist = {(0, 0): 0}
    q = deque([(0, 0)])
    while q:
        x, y = q.popleft()
        if dist[(x, y)] == 2:
            continue
        for dx, dy in DIRS:
            nc = (x + dx, y + dy)
            if nc not in dist:
                dist[nc] = dist[(x, y)] + 1
                q.append(nc)

    keep_list = sorted(c for c, d in dist.items() if 1 <= d <= 2)
    assert len(keep_list) == 18
    bit = {c: (1 << i) for i, c in enumerate(keep_list)}

    all_nbrs = {}
    for x, y in [(0, 0)] + keep_list:
        m = 0
        for dx, dy in DIRS:
            c = (x + dx, y + dy)
            if c in bit:
                m |= bit[c]
        all_nbrs[(x, y)] = m

    # Frame transformation T_d(q) = rotk(q - DIRS[d], -d) into child w's frame.
    shifts_rot = []
    vq_shift_nbrs = []
    for d in range(6):
        wx, wy = DIRS[d]
        tbits = [0] * len(keep_list)
        nbits = [0] * len(keep_list)
        for i, (cx, cy) in enumerate(keep_list):
            nc = rotk(cx - wx, cy - wy, -d)
            if nc in bit:
                tbits[i] = bit[nc]
            m = 0
            for dx, dy in DIRS:
                nb = (nc[0] + dx, nc[1] + dy)
                if nb in bit:
                    m |= bit[nb]
            nbits[i] = m
        shifts_rot.append(tbits)
        vq_shift_nbrs.append(nbits)

    return keep_list, bit, all_nbrs, shifts_rot, vq_shift_nbrs


def apply_table(mask, tb):
    res = 0
    m = mask
    while m:
        lsb = m & -m
        res |= tb[lsb.bit_length() - 1]
        m ^= lsb
    return res


def build_grammar(keep_list, bit, all_nbrs, shifts_rot, vq_shift_nbrs):
    """Build the complete reachable BFS state graph from root state (0, 0)."""
    parent_bit = bit[(-1, 0)]
    parent_nbrs = all_nbrs[(-1, 0)]
    origin_nbrs = all_nbrs[(0, 0)]
    dir_bits = [bit[DIRS[d]] for d in range(6)]

    def nbrs_of_mask(mask):
        res = 0
        m = mask
        while m:
            lsb = m & -m
            res |= all_nbrs[keep_list[lsb.bit_length() - 1]]
            m ^= lsb
        return res

    def transitions_of(state):
        k, vq = state
        free_dirs = [d for d in SCAN if not (k & dir_bits[d])]
        m = len(free_dirs)
        # Guaranteed in V u F when ANY child w of u is popped:
        k_base = k | origin_nbrs | nbrs_of_mask(vq)
        res = {}
        for mask in range(1 << m):
            chosen = tuple(free_dirs[j] for j in range(m) if (mask >> j) & 1)
            c_mask = 0
            for d in chosen:
                c_mask |= dir_bits[d]
            k_cur = k_base | c_mask
            children = []
            for idx_c, d in enumerate(chosen):
                # Later siblings are in V when w is popped (so in Vq for w).
                later_c = 0
                for d2 in chosen[idx_c + 1 :]:
                    later_c |= dir_bits[d2]
                sk = apply_table(k_cur, shifts_rot[d]) | parent_bit | parent_nbrs
                if vq:
                    sk |= apply_table(vq, vq_shift_nbrs[d])
                sv = apply_table(later_c, shifts_rot[d])
                children.append((sk, sv))
                # Earlier siblings are popped before later siblings.
                k_cur |= all_nbrs[DIRS[d]]
            res[chosen] = tuple(children)
        return res

    root_state = (0, 0)
    seen = {root_state}
    queue = deque([root_state])
    trans_map = {}
    while queue:
        s = queue.popleft()
        ts = transitions_of(s)
        trans_map[s] = ts
        for cl in ts.values():
            for c in cl:
                if c not in seen:
                    seen.add(c)
                    queue.append(c)

    states = sorted(seen)
    idx = {s: i for i, s in enumerate(states)}
    root_idx = idx[root_state]

    # Group transitions by sorted tuple of child state indices with multiplicity.
    grouped = []
    for s in states:
        cnt = Counter(tuple(sorted(idx[c] for c in cl)) for cl in trans_map[s].values())
        grouped.append(sorted(cnt.items()))

    return states, idx, root_idx, trans_map, grouped


def self_test_polyhexes(keep_list, trans_map):
    """Verify invariants and injectivity on all fixed polyhexes n = 1..6."""
    expected = {1: 1, 2: 3, 3: 11, 4: 44, 5: 186, 6: 814}

    def canonical(cells):
        min_y = min(y for _, y in cells)
        min_x = min(x for x, y in cells if y == min_y)
        return frozenset((x - min_x, y - min_y) for x, y in cells)

    def encode(cells):
        visited = {(0, 0)}
        forbidden = set()
        queue = deque([((0, 0), 0, (0, 0))])
        record = []
        while queue:
            u, g, state = queue.popleft()
            k, vq = state
            for i, q in enumerate(keep_list):
                if (k >> i) & 1:
                    rq = rotk(q[0], q[1], g)
                    cell = (u[0] + rq[0], u[1] + rq[1])
                    assert cell in visited or cell in forbidden
                if (vq >> i) & 1:
                    rq = rotk(q[0], q[1], g)
                    cell = (u[0] + rq[0], u[1] + rq[1])
                    assert cell in visited
            chosen = []
            for d in SCAN:
                rd = rotk(DIRS[d][0], DIRS[d][1], g)
                w = (u[0] + rd[0], u[1] + rd[1])
                if w in visited or w in forbidden:
                    continue
                if w in cells:
                    visited.add(w)
                    chosen.append((d, w))
                else:
                    forbidden.add(w)
            c_tuple = tuple(d for d, _ in chosen)
            assert c_tuple in trans_map[state]
            child_states = trans_map[state][c_tuple]
            record.append(c_tuple)
            for (d, w), cs in zip(chosen, child_states):
                queue.append((w, (g + d) % 6, cs))
        assert visited == cells
        return tuple(record)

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
    x = [0.0] * n
    for _ in range(5000):
        nx = [0.0] * n
        max_diff = 0.0
        for i in range(n):
            tot = 0.0
            for tup, mult in grouped[i]:
                prod = float(mult)
                for j in tup:
                    prod *= x[j]
                tot += prod
            val = z_f * tot
            if not math.isfinite(val) or val > 1e6:
                raise RuntimeError("Iteration diverged; target B_NUM/B_DEN is too small")
            nx[i] = val
            diff = abs(val - x[i])
            if diff > max_diff:
                max_diff = diff
        x = nx
        if max_diff < 1e-13:
            break

    # Exact integer verification target: start from the float fixed point rounded
    # upward (with zero overshoot) to common denominator Q = 10^12, then iterate
    # exact integer upward rounding p[i] <- max(p[i], ceil(lhs / denom)) until
    # every state satisfies lhs <= denom * p[i].
    Q = 10 ** 12
    p = [max(1, math.ceil(val * Q)) for val in x]

    def state_lhs_rhs(i):
        max_deg = max((len(tup) for tup, _ in grouped[i]), default=0)
        M = max(1, max_deg)
        lhs = 0
        for tup, mult in grouped[i]:
            term = mult
            for j in tup:
                term *= p[j]
            deg = len(tup)
            if M > deg:
                term *= Q ** (M - deg)
            lhs += term
        lhs *= B_DEN
        denom = B_NUM * (Q ** (M - 1))
        return lhs, denom

    for _ in range(5000):
        changed = False
        for i in range(n):
            lhs, denom = state_lhs_rhs(i)
            req = (lhs + denom - 1) // denom
            if req > p[i]:
                p[i] = req
                changed = True
        if not changed:
            break

    # Exact integer verification of every state inequality:
    #   (B_DEN / B_NUM) * sum_{(tup, mult)} mult * prod_{j in tup} (p[j] / Q) <= p[i] / Q
    # Multiply both sides by B_NUM * Q^M, where M = max(1, max(len(tup))).
    min_slack_num = None
    for i in range(n):
        lhs, denom = state_lhs_rhs(i)
        rhs = denom * p[i]
        assert lhs <= rhs, f"Supersolution failed at state {i}: lhs={lhs} > rhs={rhs}"
        slack = (rhs - lhs) / rhs
        if min_slack_num is None or slack < min_slack_num:
            min_slack_num = slack

    return Q, p, min_slack_num


def main():
    keep_list, bit, all_nbrs, shifts_rot, vq_shift_nbrs = build_lattice_tables()
    states, idx, root_idx, trans_map, grouped = build_grammar(
        keep_list, bit, all_nbrs, shifts_rot, vq_shift_nbrs
    )
    self_test_polyhexes(keep_list, trans_map)
    Q, p, min_slack = find_and_verify_certificate(grouped, root_idx)

    # Check the exact endpoint string matches B_NUM / B_DEN = 5.783.
    assert B_NUM == 5783 and B_DEN == 1000
    print(
        f"Verified {len(states)} states (root x_0 <= {p[root_idx]}/{Q}, "
        f"min relative slack {min_slack:.3e}); polyhexes n=1..6 passed.",
        file=sys.stderr,
    )
    print(json.dumps({"interval": ["4.80", "5.783"]}))


if __name__ == "__main__":
    main()
