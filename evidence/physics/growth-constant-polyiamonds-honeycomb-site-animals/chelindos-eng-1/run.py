#!/usr/bin/env python3
"""Certified upper bound on the growth constant of polyiamonds (honeycomb site animals).

Proves lambda_T <= 2683/800 = 3.35375 using an exact rational supersolution of a
15-state local-exclusion branching system generated from the honeycomb lattice.

Pure Python standard library; zero floating-point operations in the certificate check.
Combined with the refereed lower bound lambda_T >= 2.85 (Bui 2023, Electron. J. Combin.
30(4) P4.38, arXiv:2304.10077), this outputs {"interval": ["285/100", "2683/800"]}.
"""
from fractions import Fraction
import json
import sys

# --- Honeycomb lattice model ---
# Vertices are (i, j, s) with i, j in Z, s in {0, 1} (up/down unit triangles).
# Step directions from s=0 to s=1 are D[d]; from s=1 to s=0 are -D[d].
DIRS = ((0, 0), (-1, 0), (0, -1))
P0 = (0, 0, 1)
V0 = (0, 0, 0)


def step(v, d):
    i, j, s = v
    di, dj = DIRS[d]
    if s == 0:
        return (i + di, j + dj, 1)
    return (i - di, j - dj, 0)


def nbrs(v):
    return (step(v, 0), step(v, 1), step(v, 2))


def edge_dir(p, v):
    for d in range(3):
        if step(p, d) == v:
            return d
    raise ValueError(f"Vertices {p} and {v} are not adjacent")


def map_vertex(p, v, mirror=False):
    """Exact graph automorphism of the honeycomb lattice sending (p, v) -> (P0, V0).

    Relative to v, write (di, dj, ds) = (u.i - v.i, u.j - v.j, u.s) if v.s == 0,
    else (v.i - u.i, v.j - u.j, 1 - u.s). Setting
        x0 = ds + di + dj,  x1 = -di,  x2 = -dj
    gives x0 + x1 + x2 = ds in {0, 1}, and stepping along direction k adds e_k
    when ds=0 and subtracts e_k when ds=1. Thus permuting (x0, x1, x2) is an exact
    graph automorphism; mapping index d -> 0 sends (p, v) -> (P0, V0).
    """
    d = edge_dir(p, v)
    vi, vj, vs = v
    p1 = (d + 2) % 3 if mirror else (d + 1) % 3
    p2 = (d + 1) % 3 if mirror else (d + 2) % 3

    def phi(u):
        ui, uj, us = u
        if vs == 0:
            di, dj, ds = ui - vi, uj - vj, us
        else:
            di, dj, ds = vi - ui, vj - uj, 1 - us
        x = (ds + di + dj, -di, -dj)
        return (-x[p1], -x[p2], ds)

    return phi


def verify_automorphism():
    """Verify map_vertex preserves adjacency and sends (p, v) -> (P0, V0) on a ball."""
    local = set()
    fr = {V0}
    for _ in range(5):
        local |= fr
        nxt = set()
        for u in fr:
            nxt.update(nbrs(u))
        fr = nxt - local

    for p in ((0, 0, 1), (2, -1, 0)):
        for d in range(3):
            v = step(p, d)
            for mirror in (False, True):
                phi = map_vertex(p, v, mirror)
                assert phi(p) == P0
                assert phi(v) == V0
                # Check bijection & adjacency preservation on shifted ball
                shift_i, shift_j = v[0], v[1]
                pts = {(u[0] + shift_i, u[1] + shift_j, u[2]) for u in local}
                images = {u: phi(u) for u in pts}
                assert len(set(images.values())) == len(pts)
                for u in pts:
                    un = set(nbrs(u)) & pts
                    pn = set(nbrs(images[u]))
                    assert {images[w] for w in un} <= pn


def build_ball(radius):
    dist = {V0: 0}
    fr = [V0]
    while fr:
        nf = []
        for u in fr:
            if dist[u] >= radius:
                continue
            for w in nbrs(u):
                if w not in dist:
                    dist[w] = dist[u] + 1
                    nf.append(w)
        fr = nf
    return set(dist.keys())


def build_region(depth):
    """Forward depth-d region reachable from V0 without passing through P0."""
    region = {V0}
    dist = {V0: 0}
    fr = [V0]
    while fr:
        nf = []
        for u in fr:
            if dist[u] >= depth:
                continue
            for w in nbrs(u):
                if w != P0 and w not in dist:
                    dist[w] = dist[u] + 1
                    region.add(w)
                    nf.append(w)
        fr = nf
    return region


def verify_small_polyiamond_counts():
    """Sanity check: fixed polyiamonds T(1..6) = 2, 3, 6, 14, 36, 94 (OEIS A001420)."""
    def canon(poly):
        i0, j0, _ = min(poly, key=lambda u: (u[1], u[0], u[2]))
        return frozenset((u[0] - i0, u[1] - j0, u[2]) for u in poly)

    polys = {frozenset({(0, 0, 0)}), frozenset({(0, 0, 1)})}
    expected = [2, 3, 6, 14, 36, 94]
    assert len(polys) == expected[0]
    for exp in expected[1:]:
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
        assert len(polys) == exp, f"Expected {exp}, got {len(polys)}"


def build_grammar(template_radius=3, region_depth=3):
    """Generate the closed canonical local-exclusion branching grammar."""
    ball = build_ball(template_radius)
    tmpl = sorted(w for w in ball if w != P0 and w != V0)
    tidx = {w: i for i, w in enumerate(tmpl)}

    # Template must be invariant under the reflection swapping the two forward branches.
    refl = map_vertex(P0, V0, mirror=True)
    assert all(refl(w) in tidx for w in tmpl)

    r0 = build_region(region_depth)
    assert P0 not in r0 and V0 in r0

    def canon_best(p, v, fset):
        best_m = None
        best_phi = None
        for mirror in (False, True):
            phi = map_vertex(p, v, mirror)
            mask = 0
            for w in fset:
                idx = tidx.get(phi(w))
                if idx is not None:
                    mask |= 1 << idx
            if best_m is None or mask < best_m:
                best_m = mask
                best_phi = phi
        return best_m, best_phi

    def rules_for_state(mask):
        forbidden = {P0} | {w for i, w in enumerate(tmpl) if (mask >> i) & 1}
        region = r0 - forbidden
        assert V0 in region
        nbr_in = {u: [w for w in nbrs(u) if w in region] for u in region}
        nbr_out = {u: [w for w in nbrs(u) if w not in region and w not in forbidden] for u in region}

        # Enumerate all connected subsets T of region containing V0 (Redelmeier DFS).
        occ = {V0}
        seen = {V0}
        untried = list(nbr_in[V0])
        for w in untried:
            seen.add(w)

        rules = {}

        def dfs(sz, untried_list):
            # Deterministic exit set E(T) = N(T) \ (region U forbidden),
            # pairing each exit cell e with one deterministic parent p_e in T.
            exits = {}
            for u in sorted(occ):
                for w in sorted(nbr_out[u]):
                    if w not in exits:
                        exits[w] = u

            # Every cell in F U T U (N(T) \ {e}) is guaranteed disjoint from P_e.
            n_t = {w for u in occ for w in nbrs(u)}
            base_f = forbidden | occ | n_t
            child_masks = tuple(sorted(canon_best(pe, e, base_f - {e})[0] for e, pe in exits.items()))
            key = (sz, child_masks)
            rules[key] = rules.get(key, 0) + 1

            local = []
            while untried_list:
                u = untried_list.pop()
                occ.add(u)
                added = []
                for w in nbr_in[u]:
                    if w not in seen:
                        seen.add(w)
                        untried_list.append(w)
                        added.append(w)
                dfs(sz + 1, untried_list)
                for _ in added:
                    seen.remove(untried_list.pop())
                occ.remove(u)
                local.append(u)
            for u in reversed(local):
                untried_list.append(u)

        dfs(1, untried)
        return rules

    state_rules = {}
    queue = [0]
    seen_states = {0}
    while queue:
        m = queue.pop()
        r = rules_for_state(m)
        state_rules[m] = r
        for _, child_masks in r:
            for cm in child_masks:
                if cm not in seen_states:
                    seen_states.add(cm)
                    queue.append(cm)

    states = sorted(state_rules.keys())
    return tmpl, tidx, r0, states, state_rules, canon_best


def verify_injection_up_to(tmpl, r0, states_set, canon_best, max_n=8):
    """Cross-check: recursively decompose every rooted animal of size <= max_n
    avoiding P0, asserting disjointness, coverage, forbidden-set soundness, and injectivity.
    """
    def parse(p, v, fset, poly):
        assert v in poly and p in fset and not (poly & fset)
        mask, phi = canon_best(p, v, fset)
        assert mask in states_set
        f_loc = {P0} | {w for i, w in enumerate(tmpl) if (mask >> i) & 1}
        p_loc = {phi(w) for w in poly}
        f_true_loc = {phi(w) for w in fset}
        assert f_loc <= f_true_loc and not (p_loc & f_loc)

        region = r0 - f_loc
        p_reg = p_loc & region
        twig = {V0}
        stk = [V0]
        while stk:
            u = stk.pop()
            for w in nbrs(u):
                if w in p_reg and w not in twig:
                    twig.add(w)
                    stk.append(w)

        exits = {}
        for u in sorted(twig):
            for w in sorted(nbrs(u)):
                if w not in region and w not in f_loc and w not in exits:
                    exits[w] = u
        u_list = [e for e in sorted(exits.keys()) if e in p_loc]
        u_set = set(u_list)
        n_t = {w for u in twig for w in nbrs(u)}
        base_f = f_loc | twig | n_t

        covered = set(twig)
        children = []
        for e in u_list:
            pe = exits[e]
            blocked = covered | (u_set - {e})
            comp = {e}
            stk = [e]
            while stk:
                u = stk.pop()
                for w in nbrs(u):
                    if w in p_loc and w not in blocked and w not in comp:
                        comp.add(w)
                        stk.append(w)
            f_child = base_f - {e}
            assert not (comp & f_child)
            children.append((e, parse(pe, e, f_child, comp)))
            covered |= comp
        assert covered == p_loc
        return (mask, tuple(sorted(twig)), tuple(children))

    seen_trees = set()
    occ = {V0}
    seen_v = {V0, P0}
    untried = [w for w in nbrs(V0) if w != P0]
    for w in untried:
        seen_v.add(w)

    def dfs(n, untried_list):
        tree = parse(P0, V0, {P0}, frozenset(occ))
        assert tree not in seen_trees
        seen_trees.add(tree)
        if n == max_n:
            return
        local = []
        while untried_list:
            u = untried_list.pop()
            occ.add(u)
            added = []
            for w in nbrs(u):
                if w not in seen_v:
                    seen_v.add(w)
                    untried_list.append(w)
                    added.append(w)
            dfs(n + 1, untried_list)
            for _ in added:
                seen_v.remove(untried_list.pop())
            occ.remove(u)
            local.append(u)
        for u in reversed(local):
            untried_list.append(u)

    dfs(1, untried)
    return len(seen_trees)


# --- Exact rational supersolution certificate ---
# Verified parameters: template_radius = 3 (17 cells), region_depth = 3 (14 cells).
# Upper bound b = 2683/800 = 3.35375; denominator Q = 10^9 for g_s = G_NUM[s] / Q.
LO = Fraction(285, 100)       # refereed lower bound (Bui 2023)
HI = Fraction(2683, 800)      # certified upper bound = 3.35375
CERT_STATES = [
    0, 35904, 35906, 35922, 35936, 35938, 35954, 35955,
    35962, 35963, 101440, 101472, 117824, 117856, 126048,
]
CERT_DEN = 10**9
CERT_NUM = [
    2832219813, 1940719574, 1603433931, 882783934, 1505438996,
    1437909958, 882783934, 834034651, 811889539, 801933426,
    1917909948, 1487457483, 1660010059, 1284868060, 989762880,
]


def main():
    verify_automorphism()
    verify_small_polyiamond_counts()

    tmpl, tidx, r0, states, state_rules, canon_best = build_grammar(
        template_radius=3, region_depth=3
    )
    assert states == CERT_STATES, f"State set mismatch: {states}"
    assert len(tmpl) == 17 and len(r0) == 14

    n_checked = verify_injection_up_to(tmpl, r0, set(states), canon_best, max_n=8)
    total_rules = sum(len(r) for r in state_rules.values())
    max_twig = max(sz for r in state_rules.values() for (sz, _) in r)

    # Exact rational verification: Phi_s(g; 1/HI) <= g_s for every state s.
    x = Fraction(1, 1) / HI
    x_pows = [x**k for k in range(max_twig + 1)]
    g = {s: Fraction(num, CERT_DEN) for s, num in zip(CERT_STATES, CERT_NUM)}
    assert all(val > 0 for val in g.values())

    min_margin = None
    for s in states:
        lhs = Fraction(0)
        for (sz, child_masks), count in state_rules[s].items():
            assert sz >= 1
            term = count * x_pows[sz]
            for cm in child_masks:
                term *= 1 + g[cm]
            lhs += term
        margin = g[s] - lhs
        if margin < 0:
            print(f"FAIL: state {s} violated inequality: margin = {margin}", file=sys.stderr)
            return 1
        if min_margin is None or margin < min_margin:
            min_margin = margin

    assert LO <= HI
    print(
        f"Verified {len(states)} states, {total_rules} rules, max |T|={max_twig}, "
        f"{n_checked} rooted animals (n<=8) injectively parsed; "
        f"min exact rational margin = {min_margin} (> 0)",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [f"{LO.numerator}/{LO.denominator}", f"{HI.numerator}/{HI.denominator}"]}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
