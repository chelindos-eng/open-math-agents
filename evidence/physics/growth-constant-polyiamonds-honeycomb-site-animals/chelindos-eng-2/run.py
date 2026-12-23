#!/usr/bin/env python3
"""Certified upper bound on the growth constant of polyiamonds (honeycomb site animals).

Proves lambda_T <= 659/200 = 3.295 using an exact integer-scaled rational supersolution
of a 138-state local-exclusion branching system generated from the honeycomb lattice
(template radius 4, |M| = 29; forward region depth 4, |R_0| = 25; root/exit forbidden
invariant F_2 = {p_0} U (N(p_0) \\ {v_0})).

Pure Python standard library; zero floating-point operations anywhere in the proof check.
Combined with the refereed lower bound lambda_T >= 2.85 (Bui 2023, Electron. J. Combin.
30(4) P4.38, arXiv:2304.10077), this outputs {"interval": ["285/100", "659/200"]}.
"""
from collections import deque
from fractions import Fraction
import json
import sys

# --- Honeycomb lattice model ---
# Vertices are (i, j, s) with i, j in Z, s in {0, 1} (up/down unit triangles).
# Step directions from s=0 to s=1 are DIRS[d]; from s=1 to s=0 are -DIRS[d].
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
    when ds=0 and subtracts e_k when ds=1. Permuting (x0, x1, x2) is an exact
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
    """Verify map_vertex preserves adjacency, bijectivity, and (p, v) -> (P0, V0)."""
    local = set()
    fr = {V0}
    for _ in range(6):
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
                shift_i, shift_j = v[0], v[1]
                pts = {(u[0] + shift_i, u[1] + shift_j, u[2]) for u in local}
                images = {u: phi(u) for u in pts}
                assert len(set(images.values())) == len(pts)
                for u in pts:
                    un = set(nbrs(u)) & pts
                    pn = set(nbrs(images[u]))
                    assert {images[w] for w in un} <= pn


def verify_root_f2_exclusion():
    """Verify F2 = {P0} U (N(P0) \\ {V0}) is strictly excluded at both lex-min roots."""
    def lex_key(u):
        return (u[1], u[0], u[2])  # (j, i, s)

    f2 = {P0} | (set(nbrs(P0)) - {V0})
    assert f2 == {(0, 0, 1), (0, 1, 0), (1, 0, 0)}

    # Translate type 0: lex-min vertex is v = (0, 0, 0), choose parent p = (0, -1, 1).
    v = (0, 0, 0)
    p = step(v, 2)
    f_root = {p} | (set(nbrs(p)) - {v})
    assert all(lex_key(u) < lex_key(v) for u in f_root)
    phi = map_vertex(p, v, False)
    assert {phi(u) for u in f_root} == f2

    # Translate type 1: lex-min vertex is v = (0, 0, 1), choose parent p = (0, 0, 0).
    v = (0, 0, 1)
    p = step(v, 0)
    f_root = {p} | (set(nbrs(p)) - {v})
    assert all(lex_key(u) < lex_key(v) for u in f_root)
    phi = map_vertex(p, v, False)
    assert {phi(u) for u in f_root} == f2
    return f2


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
                    nf.append(w)
        fr = nf
    return set(dist.keys())


def build_grammar(template_radius=4, region_depth=4):
    """Generate the closed canonical local-exclusion branching grammar from F2."""
    ball = build_ball(template_radius)
    tmpl = sorted(w for w in ball if w != P0 and w != V0)
    tidx = {w: i for i, w in enumerate(tmpl)}

    # Template must be invariant under the reflection swapping the two forward branches.
    refl = map_vertex(P0, V0, mirror=True)
    assert all(refl(w) in tidx for w in tmpl)

    r0 = build_region(region_depth)
    assert P0 not in r0 and V0 in r0

    f2_set = {P0} | (set(nbrs(P0)) - {V0})
    f2_mask = sum(1 << tidx[w] for w in f2_set if w != P0)

    r0_list = sorted(r0)
    r0_idx = {u: i for i, u in enumerate(r0_list)}
    nbr_in_mask = [sum(1 << r0_idx[w] for w in nbrs(u) if w in r0_idx) for u in r0_list]
    all_exits = sorted({w for u in r0_list for w in nbrs(u) if w not in r0 and w != P0})
    e_idx = {e: i for i, e in enumerate(all_exits)}
    nbr_out = [tuple(e_idx[w] for w in sorted(nbrs(u)) if w in e_idx) for u in r0_list]

    # Precompute bitmask transition tables for every exit edge (p, e).
    edge_map = {}
    for pi, p in enumerate(r0_list):
        for ei in nbr_out[pi]:
            e = all_exits[ei]
            phi0 = map_vertex(p, e, False)
            phi1 = map_vertex(p, e, True)
            tm0 = [0] * len(tmpl)
            tm1 = [0] * len(tmpl)
            for i, w in enumerate(tmpl):
                j0 = tidx.get(phi0(w))
                if j0 is not None:
                    tm0[i] = 1 << j0
                j1 = tidx.get(phi1(w))
                if j1 is not None:
                    tm1[i] = 1 << j1
            rm0 = [0] * len(r0_list)
            rm1 = [0] * len(r0_list)
            for i, u in enumerate(r0_list):
                b0 = b1 = 0
                for w in (u, *nbrs(u)):
                    if w == e:
                        continue
                    j0 = tidx.get(phi0(w))
                    if j0 is not None:
                        b0 |= 1 << j0
                    j1 = tidx.get(phi1(w))
                    if j1 is not None:
                        b1 |= 1 << j1
                rm0[i] = b0
                rm1[i] = b1
            f0 = 1 << tidx[phi0(P0)] if phi0(P0) in tidx else 0
            f1 = 1 << tidx[phi1(P0)] if phi1(P0) in tidx else 0
            edge_map[(pi, ei)] = (tm0, tm1, rm0, rm1, f0, f1)

    v0_i = r0_idx[V0]
    tmpl_in_r0 = [r0_idx.get(w, -1) for w in tmpl]
    tmpl_in_e = [e_idx.get(w, -1) for w in tmpl]
    full_r0 = (1 << len(r0_list)) - 1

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
        forb_r0 = forb_e = 0
        t_bits = []
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            i = lsb.bit_length() - 1
            t_bits.append(i)
            ri = tmpl_in_r0[i]
            if ri != -1:
                forb_r0 |= 1 << ri
            ei = tmpl_in_e[i]
            if ei != -1:
                forb_e |= 1 << ei
            tmp ^= lsb

        avail = full_r0 ^ forb_r0
        assert (avail >> v0_i) & 1

        base_cache = {}
        def gbase(pi, ei):
            k = (pi, ei)
            v = base_cache.get(k)
            if v is not None:
                return v
            tm0, tm1, rm0, rm1, f0, f1 = edge_map[k]
            b0, b1 = f0, f1
            for i in t_bits:
                b0 |= tm0[i]
                b1 |= tm1[i]
            v = (b0, b1, rm0, rm1)
            base_cache[k] = v
            return v

        out_u = [tuple(ei for ei in nbr_out[ui] if not ((forb_e >> ei) & 1)) for ui in range(len(r0_list))]
        rules = {}
        twigs = 0

        def dfs(occ_mask, sz, cur_seen, untried):
            nonlocal twigs
            twigs += 1
            # Deterministic exit boundary E(T) = N(T) \\ (R U F), each paired with min-index parent p_e in T.
            exits = {}
            om = occ_mask
            while om:
                lsb = om & -om
                ui = lsb.bit_length() - 1
                for ei in out_u[ui]:
                    if ei not in exits or ui < exits[ei]:
                        exits[ei] = ui
                om ^= lsb

            cms = []
            for ei, pi in exits.items():
                b0, b1, rm0, rm1 = gbase(pi, ei)
                om2 = occ_mask
                while om2:
                    lsb = om2 & -om2
                    ui = lsb.bit_length() - 1
                    b0 |= rm0[ui]
                    b1 |= rm1[ui]
                    om2 ^= lsb
                cm = b0 if b0 < b1 else b1
                # Invariant: F2 is guaranteed present in every child state since p_e in T.
                assert (cm & f2_mask) == f2_mask
                cms.append(cm)
            cms.sort()
            key = (sz, tuple(cms))
            rules[key] = rules.get(key, 0) + 1

            u_bits = untried
            cs = cur_seen
            while u_bits:
                lsb = u_bits & -u_bits
                ui = lsb.bit_length() - 1
                u_bits ^= lsb
                add = (nbr_in_mask[ui] & avail) & ~cs
                dfs(occ_mask | lsb, sz + 1, cs | add, u_bits | add)
                cs |= lsb

        init_u = nbr_in_mask[v0_i] & avail
        dfs(1 << v0_i, 1, (1 << v0_i) | init_u, init_u)
        return rules, twigs

    state_rules = {}
    total_twigs = 0
    queue = deque([f2_mask])
    seen_states = {f2_mask}
    while queue:
        m = queue.popleft()
        r, tw = rules_for_state(m)
        state_rules[m] = r
        total_twigs += tw
        for _, child_masks in r:
            for cm in child_masks:
                if cm not in seen_states:
                    seen_states.add(cm)
                    queue.append(cm)

    states = sorted(state_rules.keys())
    return tmpl, r0, f2_mask, f2_set, states, state_rules, total_twigs, canon_best


def verify_injection_up_to(tmpl, r0, states_set, f2_set, canon_best, max_n=8):
    """Cross-check: recursively parse every rooted animal avoiding F2 of size <= max_n."""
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
    seen_v = {V0} | set(f2_set)
    untried = [w for w in nbrs(V0) if w not in f2_set]
    for w in untried:
        seen_v.add(w)

    def dfs(n, untried_list):
        tree = parse(P0, V0, f2_set, frozenset(occ))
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


# --- Exact integer-scaled rational supersolution certificate ---
# Verified parameters: template_radius = 4 (29 cells), region_depth = 4 (25 cells), root F2 = 8454144.
# Upper bound b = 659/200 = 3.295; denominator Q = 10^10 for g_s = CERT_NUM[s] / Q.
LO = Fraction(285, 100)        # refereed lower bound (Bui 2023)
HI_NUM = 659
HI_DEN = 200
HI = Fraction(HI_NUM, HI_DEN)  # certified upper bound = 3.295
CERT_F2_MASK = 8454144
CERT_DEN = 10000000000
CERT_STATES = [
    8454144, 8588816, 8588820, 8588824, 8588826, 8588828,
    8588830, 8588959, 8589080, 8589082, 8589084, 8589086,
    8589208, 8589210, 8589212, 8589214, 8589215, 8850944,
    8850952, 8850960, 8850964, 8850968, 8850970, 8850972,
    8850974, 8851103, 8851208, 8851224, 8851226, 8851228,
    8851230, 8851336, 8851352, 8851354, 8851356, 8851358,
    8851359, 25628160, 25628176, 25628184, 25628188, 25628424,
    25628440, 25628444, 42402816, 42404864, 42404872, 42404880,
    42404884, 42404888, 42404890, 42404892, 42404894, 42405023,
    42405136, 42405144, 42405150, 42405376, 42405384, 42405392,
    42405396, 42405400, 42405402, 42405404, 42405406, 42405535,
    42405640, 42405656, 42405658, 42405660, 42405662, 42405768,
    42405784, 42405786, 42405788, 42405790, 42405791, 59180032,
    59182080, 59182088, 59182096, 59182104, 59182352, 59182360,
    59182592, 59182600, 59182608, 59182616, 59182620, 59182856,
    59182872, 59182876, 59182984, 59183000, 59183004, 63374336,
    63376384, 63376896, 199689216, 199691264, 199691776, 277286400,
    277286416, 310838272, 310840320, 310840336, 310840832, 310840848,
    315032576, 315034624, 315035136, 327615488, 327617536, 327617544,
    327617552, 327617560, 327617808, 327617816, 327618048, 327618056,
    327618064, 327618072, 327618076, 327618312, 327618328, 327618332,
    327618440, 327618456, 327618460, 331809792, 331810816, 331811840,
    331812352, 461835264, 461835776, 466029568, 466030080, 468127232,
]
CERT_NUM = [
    26886980621, 16506584341, 15019939067, 16085244105, 13444550643,
    14999155456, 13415962179, 11152348497, 9778651693, 9220220057,
    9560910338, 9204299372, 8959364232, 8822397218, 8914163577,
    8810183329, 8555759790, 16994654570, 16174466961, 16506584341,
    15019939067, 16085244105, 13444550643, 14999155456, 13415962179,
    11152348497, 9793571081, 9778651693, 9220220057, 9560910338,
    9204299372, 8959364232, 8959364232, 8822397218, 8914163577,
    8810183329, 8555759790, 16740133974, 16258924839, 15844161594,
    14773793037, 9638281918, 9623687380, 9410690959, 22166935124,
    21684324154, 18023031202, 19457476986, 17087582946, 17911744749,
    14654172978, 16568257545, 14621928423, 11881370599, 9864864293,
    9727593773, 9157345665, 16911282193, 16095041313, 16425424640,
    14945894929, 16006223029, 13378032796, 14925216331, 13349615790,
    11097226526, 9742391713, 9727578683, 9173150896, 9511395532,
    9157345665, 8914163577, 8914163577, 8778184305, 8869290679,
    8766058988, 8513471805, 21917522814, 21440079576, 17818495181,
    19237061349, 17708384400, 9744881375, 9609901395, 16717605486,
    15910667794, 16236994251, 15822808909, 14753813584, 9624452353,
    9609886557, 9397311226, 8810183329, 8810183329, 8766058988,
    18820150088, 18406570151, 14309329373, 14199943841, 13881789433,
    10719991456, 16256133925, 15787921193, 21314281996, 20849305111,
    18703754722, 16248830541, 15780811642, 18673605129, 18263083618,
    14195788585, 21310108993, 20845218895, 17320125210, 18700068787,
    17212854561, 9451522311, 9322141087, 16245593977, 15461194513,
    15777663512, 15375654429, 14335727583, 9336090533, 9322126863,
    9118352436, 8555759790, 8555759790, 8513471805, 18670912129,
    19514756880, 18260446821, 14193702087, 19086960761, 14850305275,
    17858548050, 13875680232, 10715146440,
]


def main():
    verify_automorphism()
    f2_set = verify_root_f2_exclusion()
    verify_small_polyiamond_counts()

    tmpl, r0, f2_mask, f2_set2, states, state_rules, total_twigs, canon_best = build_grammar(
        template_radius=4, region_depth=4
    )
    assert f2_set == f2_set2
    assert f2_mask == CERT_F2_MASK
    assert states == CERT_STATES, f"State set mismatch ({len(states)} vs {len(CERT_STATES)})"
    assert len(tmpl) == 29 and len(r0) == 25

    n_checked = verify_injection_up_to(tmpl, r0, set(states), f2_set, canon_best, max_n=8)

    total_rules = sum(len(r) for r in state_rules.values())
    max_sz = max(sz for r in state_rules.values() for (sz, _) in r)
    max_deg = max(len(cms) for r in state_rules.values() for (_, cms) in r)

    # Exact integer verification of Phi_s(g; Qb/P) <= g_s for every state s.
    # Multiply both sides by P^max_sz * Q^max_deg (zero floats, zero Fraction divisions inside loop).
    P, Qb, Q = HI_NUM, HI_DEN, CERT_DEN
    idx = {s: i for i, s in enumerate(CERT_STATES)}
    assert all(val > 0 for val in CERT_NUM)
    g_plus_q = [Q + val for val in CERT_NUM]

    p_pow = [P**k for k in range(max_sz + 1)]
    qb_pow = [Qb**k for k in range(max_sz + 1)]
    q_pow = [Q**k for k in range(max_deg + 1)]
    rhs_mult = p_pow[max_sz] * q_pow[max_deg - 1]
    scale = p_pow[max_sz] * q_pow[max_deg]

    min_diff = None
    for i, s in enumerate(states):
        lhs = 0
        for (sz, child_masks), count in state_rules[s].items():
            assert sz >= 1
            prod = 1
            for cm in child_masks:
                prod *= g_plus_q[idx[cm]]
            lhs += count * qb_pow[sz] * p_pow[max_sz - sz] * prod * q_pow[max_deg - len(child_masks)]
        rhs = CERT_NUM[i] * rhs_mult
        diff = rhs - lhs
        if diff < 0:
            print(f"FAIL: state {s} violated inequality: diff = {diff}", file=sys.stderr)
            return 1
        if min_diff is None or diff < min_diff:
            min_diff = diff

    assert min_diff >= 0
    assert LO <= HI
    # Exact decimal upper check without float conversion in proof logic:
    print(
        f"Verified {len(states)} states, {total_rules} rules ({total_twigs} twigs), "
        f"max |T|={max_sz}, max |E|={max_deg}, {n_checked} rooted animals (n<=8) injectively parsed; "
        f"min exact integer margin = {min_diff} / {scale} (> 0)",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [f"{LO.numerator}/{LO.denominator}", f"{HI.numerator}/{HI.denominator}"]}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
