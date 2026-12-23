#!/usr/bin/env python3
"""Certified two-sided enclosure for the 3D polycube growth constant lambda_3.

Certifies:
    lambda_3 in [6.6526356510, 1250/137]   (i.e. [6.6526356510, 9.1240875912...])

Both endpoints strictly improve on the baseline enclosure [6.5542, 9.3835]:
  - Lower end: +0.0984 above baseline 6.5542 (using only refereed A_3(19)).
  - Upper end: -0.2594 below baseline 9.3835 (Barequet and Shalah, Algorithmica
    84, 3559-3586, 2022; arXiv:1906.11447), -0.1352 below our 836-state
    2x1x1 bound 250/27 (chelindos-eng-2), and -0.0823 below our 1,205-state
    2x1x1 + 6-cycle bound 50000/5431 (chelindos-eng-3).

1. Lower bound (1-cell lexicographic overlap concatenation):
   For all m, n >= 1, A_3(m + n - 1) >= A_3(m) * A_3(n), proved by translating
   P_1 to have <_lex-max 0 and P_2 to have <_lex-min 0 and taking P_1 union P_2.
   By induction, lambda_3 >= A_3(n)^(1/(n-1)) for every n >= 2. Applying this
   to the refereed count A_3(19) = 651,459,315,795,897 (Luther and Mertens,
   J. Stat. Mech. 2011, P09025; OEIS A001931) and verifying in exact integer
   arithmetic that p^18 <= A_3(19) * (10^10)^18 < (p+1)^18 gives
   lambda_3 >= 6.6526356510.

2. Upper bound (2x2x1 connected-component block-quotient FIFO-BFS automaton):
   Partition Z^3 into disjoint 2x2x1 square-plaquette blocks
       B(i, j, k) = {(2i + a, 2j + b, k) : a, b in {0, 1}},
   with bit 0 = (0, 0), bit 1 = (1, 0), bit 2 = (0, 1), bit 3 = (1, 1).
   Every finite face-connected polycube P containing (0, 0, 0) induces a
   finite connected component-quotient graph G_cc(P) whose vertices are pairs
   (B, c), where c is a connected component of P cap B (one of the 13 connected
   nonempty subsets of the 4-cycle 0-1-3-2-0; the only disconnected masks are
   the two diagonal pairs 6 = {1, 2} and 9 = {0, 3}, each splitting into two
   single-cell components), with an edge between distinct vertices (B_1, c_1)
   and (B_2, c_2) iff a cell of c_1 is face-adjacent in Z^3 to a cell of c_2.

   Running canonical FIFO-BFS on G_cc(P) from the component containing (0, 0, 0)
   with a fixed incoming-direction-dependent neighbor frame (4 orthogonal
   directions with +-z last, then straight-ahead dp, plus parent-block
   back_slot -dp when applicable) yields an injective encoding into ordered
   labeled trees obeying three exact cell-level exclusion rules:
     - Rule 1 (Parent): -dp is omitted from frame(dp), except when dp in {+-z},
       pp in {1, 2, 4, 8} is a single corner cell, and (pu & opp(pp)) != 0, in
       which case -dp may discover ONLY the opposite single-cell component
       opp(pp) of the parent block (with opp: 1<->8, 2<->4). On +-x and +-y
       the two face cells of any neighbor block are adjacent to each other, so
       no back_slot or disconnected pair discovery can ever occur there.
     - Rule 2 (Grandparent): for child block W = U + v with v perp dp, every
       cell in adj(pp, v) & rel_mask(-dp) is unavailable to W's discoverer.
     - Rule 3 (Earlier orthogonal sibling): for siblings c_i = U + e and
       c_j = U + v with e before v in U's frame and e perp v, every cell in
       adj(p_i, v) & rel_mask(e) is unavailable in slot e of c_j (including
       diagonal pairs p_i in {6, 9} discovered along +-z), and likewise in
       slot e of the parent-block back_slot when present.

   The closed automaton has 3,689 states and 38,036 active (state, component)
   entries compiled into a 267,188-op bottom-up interned polynomial DAG. We
   exhaustively audit all 23,952 rooted 3D polycubes of sizes n = 1..6 plus
   10,000 deterministic dense random polycubes in [0..3]^3 (heavily exercising
   diagonal pair6/pair9 splits and back_slot transitions) against Rules 1-3,
   state closure, exact cell count, and injectivity.

   At x = 137/1250 = 0.1096, we propose a positive vector by floating-point
   iteration and verify strictly in exact arbitrary-precision Python integer
   arithmetic (rounding UP at every multiplication and scaling op; zero
   floating-point operations in the certification step) that
       T_x(V_int / S) <= V_int / S
   coordinatewise, together with an explicit exact rational upper bound on the
   root generating function R(137/1250). By height induction and monotonicity,
   R(137/1250) < inf. Since [x^n] R(x) >= n * A_3(n) >= A_3(n), this proves
   lambda_3 <= 1250/137 = 9.1240875912... .

Only Python standard library modules are used.
"""

from collections import deque
import json
import math
import random
import sys
import time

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

# Rational x = 137/1250 (0.1096) -> lambda_3 <= 1250/137 = 9.1240875912...
UPPER_X_NUM = 137
UPPER_X_DEN = 1250
UPPER_BOUND_STR = "1250/137"

# Exact integer scaling for verifying T_x(V / S) <= V / S.
CERT_SCALE = 10 ** 15

# 2x2x1 block cell numbering:
#   bit 0 = (0, 0), bit 1 = (1, 0), bit 2 = (0, 1), bit 3 = (1, 1).
NBR_22 = {0: (1, 2), 1: (0, 3), 2: (0, 3), 3: (1, 2)}
OPP_CORNER = {1: 8, 8: 1, 2: 4, 4: 2}
POP = tuple(m.bit_count() for m in range(16))


def _block_components(mask):
    rem = mask
    out = []
    while rem:
        lsb = rem & -rem
        b = lsb.bit_length() - 1
        c = 0
        stack = [b]
        rem ^= lsb
        while stack:
            u = stack.pop()
            c |= 1 << u
            for v in NBR_22[u]:
                if (rem >> v) & 1:
                    rem ^= 1 << v
                    stack.append(v)
        out.append(c)
    return tuple(sorted(out))


MASK_COMPS = tuple(_block_components(m) for m in range(16))
CPATS = tuple(m for m in range(1, 16) if len(MASK_COMPS[m]) == 1)
assert len(CPATS) == 13
assert MASK_COMPS[6] == (2, 4) and MASK_COMPS[9] == (1, 8)
assert all(len(MASK_COMPS[m]) == 1 for m in range(1, 16) if m not in (6, 9))


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def neg(v):
    return (-v[0], -v[1], -v[2])


def get_adj(pat, d):
    """Bitmask of cells in block B + d adjacent to occupied cells of pat in B."""
    if d == (1, 0, 0):
        return (1 if (pat & 2) else 0) | (4 if (pat & 8) else 0)
    if d == (-1, 0, 0):
        return (2 if (pat & 1) else 0) | (8 if (pat & 4) else 0)
    if d == (0, 1, 0):
        return (1 if (pat & 4) else 0) | (2 if (pat & 8) else 0)
    if d == (0, -1, 0):
        return (4 if (pat & 1) else 0) | (8 if (pat & 2) else 0)
    return pat


def rel_mask(d):
    """Bitmask of cells in block B + d that can ever be adjacent to a cell in B."""
    if d == (1, 0, 0):
        return 5
    if d == (-1, 0, 0):
        return 10
    if d == (0, 1, 0):
        return 3
    if d == (0, -1, 0):
        return 12
    return 15


def make_frames():
    frames = []
    for d in DIRS:
        orth = sorted((v for v in DIRS if dot(v, d) == 0), key=lambda v: 1 if v[2] != 0 else 0)
        frames.append(tuple(orth + [d]))
    fr_idx = [tuple(D_IDX[v] for v in fr) for fr in frames]
    for di, fr in enumerate(frames):
        d = DIRS[di]
        assert len(set(fr)) == 5
        assert neg(d) not in fr
        assert fr[4] == d
        for s in fr[:4]:
            assert dot(s, d) == 0
    return frames, fr_idx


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

    exp = N_REF - 1
    scale = 10 ** DECIMALS
    p = floor_kth_root_scaled(A3_19, exp, scale)
    assert p ** exp <= A3_19 * (scale ** exp) < (p + 1) ** exp
    lo_str = f"{p // scale}.{p % scale:0{DECIMALS}d}"
    print(
        f"Lower bound: verified A_3(1..{max_n}) and {pairs} overlap pairs; "
        f"certified {lo_str} <= A_3({N_REF})^(1/{exp}) <= lambda_3",
        file=sys.stderr,
    )
    return lo_str, p, scale, by_n


def build_tables(frames):
    base_fp = [[[0] * 5 for _ in range(16)] for _ in range(6)]
    add_fp = [[[[0] * 5 for _ in range(16)] for _ in range(5)] for _ in range(6)]
    for di, d in enumerate(DIRS):
        fr = frames[di]
        nd = neg(d)
        for pp in CPATS:
            for j, v in enumerate(fr):
                if j < 4:
                    sl = frames[D_IDX[v]].index(nd)
                    if sl < 4:
                        base_fp[di][pp][j] = (get_adj(pp, v) & rel_mask(nd)) << (4 * sl)
        for ie in range(4):
            e = fr[ie]
            for pe in range(1, 16):
                for j in range(ie + 1, 5):
                    v = fr[j]
                    if dot(e, v) == 0:
                        sl = frames[D_IDX[v]].index(e)
                        if sl < 4:
                            add_fp[di][ie][pe][j] = (get_adj(pe, v) & rel_mask(e)) << (4 * sl)

    back_add_fp = [[[0] * 16 for _ in range(4)] for _ in range(6)]
    for di in (4, 5):
        nd = neg(DIRS[di])
        fr = frames[di]
        bfr = frames[di ^ 1]
        for ie in range(4):
            e = fr[ie]
            sl = bfr.index(e)
            for pe in range(1, 16):
                back_add_fp[di][ie][pe] = (get_adj(pe, nd) & rel_mask(e)) << (4 * sl)
    return base_fp, add_fp, back_add_fp


def build_closed_dag(frames, fr_idx, base_fp, add_fp, back_add_fp):
    """Build closed 2x2x1 CC (Rules 1-3) interned DAG and root GF expression."""
    t0 = time.monotonic()
    vp_cache = {}

    def get_vp(rv, ff, allow_diag):
        key = (rv, ff, allow_diag)
        res = vp_cache.get(key)
        if res is None:
            out = [pc for pc in CPATS if (pc & rv) and not (pc & ff)]
            if allow_diag:
                if (rv & 9) == 9 and not (ff & 9):
                    out.append(9)
                if (rv & 6) == 6 and not (ff & 6):
                    out.append(6)
            res = tuple(out)
            vp_cache[key] = res
        return res

    state_id = {}
    q = deque()

    def gid(st):
        res = state_id.get(st)
        if res is None:
            res = len(state_id)
            state_id[st] = res
            q.append(st)
        return res

    # Seed root: component of (0,0,0) containing cell 0 (pu & 1 != 0).
    for pu in CPATS:
        if not (pu & 1):
            continue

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
            for pc in get_vp(rv, 0, j >= 4):
                seed_root(j + 1, chosen + ((v, pc),))

        seed_root(0, ())

    states = []
    while q:
        st = q.popleft()
        states.append(st)
        di, pp, f0, f1, f2, f3 = st
        fv = (f0, f1, f2, f3)
        req = get_adj(pp, DIRS[di])
        bf = base_fp[di][pp]
        af = add_fp[di]
        fr = frames[di]
        fri = fr_idx[di]
        for pu in CPATS:
            if not (pu & req):
                continue
            do_back = (di >= 4 and pp in OPP_CORNER and bool(pu & OPP_CORNER[pp]))
            cur = {(bf[0], bf[1], bf[2], bf[3], bf[4], 0)}
            for j in range(5):
                rv = get_adj(pu, fr[j])
                ff = fv[j] if j < 4 else 0
                opts = get_vp(rv, ff, fri[j] >= 4) if rv else ()
                uniq = set()
                for pc in opts:
                    sig = tuple(af[j][pc][k] for k in range(j + 1, 5)) if j < 4 else ()
                    bsig = back_add_fp[di][j][pc] if (do_back and j < 4) else 0
                    uniq.add((sig, bsig))
                nxt = set()
                frj = fri[j]
                for tup in cur:
                    nxt.add(tup[1:])
                    if uniq:
                        cfj = tup[0]
                        gid((frj, pu, cfj & 15, (cfj >> 4) & 15, (cfj >> 8) & 15, (cfj >> 12) & 15))
                        rest = tup[1:-1]
                        bcf = tup[-1]
                        for sig, bsig in uniq:
                            nxt.add(
                                tuple(rest[t] | sig[t] for t in range(len(rest))) + (bcf | bsig,)
                            )
                cur = nxt
            if do_back:
                for tup in cur:
                    bcf = tup[-1]
                    gid((di ^ 1, pu, bcf & 15, (bcf >> 4) & 15, (bcf >> 8) & 15, (bcf >> 12) & 15))

    entries = []
    entry_id = {}

    def geid(sid, pu):
        key = (sid, pu)
        res = entry_id.get(key)
        if res is None:
            res = len(entries)
            entry_id[key] = res
            entries.append(key)
        return res

    # Bottom-up interned DAG:
    #    0: const 1
    #   (1, eid): V[eid]
    #   (2, a, b): op[a] * op[b]
    #   (3, (t1, ...)): sum op[t]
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
        if len(terms) == 1:
            return terms[0]
        key = (3, tuple(sorted(terms)))
        r = op_map.get(key)
        if r is None:
            r = len(ops)
            op_map[key] = r
            ops.append(key)
        return r

    def expr_pc(csid, pc):
        if pc == 9:
            return mk_mul(mk_var(geid(csid, 1)), mk_var(geid(csid, 8)))
        if pc == 6:
            return mk_mul(mk_var(geid(csid, 2)), mk_var(geid(csid, 4)))
        return mk_var(geid(csid, pc))

    entry_root = {}
    for sid, st in enumerate(states):
        di, pp, f0, f1, f2, f3 = st
        fv = (f0, f1, f2, f3)
        req = get_adj(pp, DIRS[di])
        bf = base_fp[di][pp]
        af = add_fp[di]
        fr = frames[di]
        fri = fr_idx[di]
        for pu in CPATS:
            if not (pu & req):
                continue
            eid = geid(sid, pu)
            do_back = (di >= 4 and pp in OPP_CORNER and bool(pu & OPP_CORNER[pp]))
            c_back = OPP_CORNER[pp] if do_back else 0
            slot_opts = [
                get_vp(get_adj(pu, fr[j]), fv[j] if j < 4 else 0, fri[j] >= 4)
                if get_adj(pu, fr[j])
                else ()
                for j in range(5)
            ]
            memo = {}

            def rec(j, cf_tup, bcf):
                if j == 5:
                    if do_back:
                        bsid = state_id[
                            (di ^ 1, pu, bcf & 15, (bcf >> 4) & 15, (bcf >> 8) & 15, (bcf >> 12) & 15)
                        ]
                        return mk_sum((0, mk_var(geid(bsid, c_back))))
                    return 0
                mk = (j, cf_tup, bcf)
                r = memo.get(mk)
                if r is not None:
                    return r
                ts = [rec(j + 1, cf_tup[1:], bcf)]
                opts = slot_opts[j]
                if opts:
                    cfj = cf_tup[0]
                    csid = state_id[
                        (fri[j], pu, cfj & 15, (cfj >> 4) & 15, (cfj >> 8) & 15, (cfj >> 12) & 15)
                    ]
                    rest = cf_tup[1:]
                    grps = {}
                    for pc in opts:
                        sig = tuple(af[j][pc][k] for k in range(j + 1, 5)) if j < 4 else ()
                        bsig = back_add_fp[di][j][pc] if (do_back and j < 4) else 0
                        grps.setdefault((sig, bsig), []).append(expr_pc(csid, pc))
                    for (sig, bsig), exs in grps.items():
                        ncf = tuple(rest[t] | sig[t] for t in range(len(rest)))
                        ts.append(mk_mul(mk_sum(exs), rec(j + 1, ncf, bcf | bsig)))
                r = mk_sum(ts)
                memo[mk] = r
                return r

            entry_root[eid] = rec(0, (bf[0], bf[1], bf[2], bf[3], bf[4]), 0)

    n_en = len(entries)
    entry_roots = [entry_root[i] for i in range(n_en)]
    entry_pops = [POP[pu] for _, pu in entries]

    # Root generating function over all rooted components containing (0, 0, 0).
    root_terms = []
    for pu in CPATS:
        if not (pu & 1):
            continue
        r_opts = [
            get_vp(get_adj(pu, DIRS[j]), 0, j >= 4) if get_adj(pu, DIRS[j]) else ()
            for j in range(6)
        ]
        r_memo = {}

        def rec_root(j, cf_tup):
            if j == 6:
                return 0
            key = (j, cf_tup)
            res = r_memo.get(key)
            if res is not None:
                return res
            ts = [rec_root(j + 1, cf_tup[1:])]
            opts = r_opts[j]
            if opts:
                cfj = cf_tup[0]
                csid = state_id[
                    (j, pu, cfj & 15, (cfj >> 4) & 15, (cfj >> 8) & 15, (cfj >> 12) & 15)
                ]
                rest = cf_tup[1:]
                v = DIRS[j]
                grps = {}
                for pc in opts:
                    nxt_cf = [0] * len(rest)
                    for t in range(len(rest)):
                        w = DIRS[j + 1 + t]
                        if dot(v, w) == 0:
                            cfr = frames[j + 1 + t]
                            sl = cfr.index(v)
                            if sl < 4:
                                nxt_cf[t] = (get_adj(pc, w) & rel_mask(v)) << (4 * sl)
                    grps.setdefault(tuple(nxt_cf), []).append(expr_pc(csid, pc))
                for add_sig, exs in grps.items():
                    ncf = tuple(rest[t] | add_sig[t] for t in range(len(rest)))
                    ts.append(mk_mul(mk_sum(exs), rec_root(j + 1, ncf)))
            res = mk_sum(ts)
            r_memo[key] = res
            return res

        root_terms.append((POP[pu], rec_root(0, (0, 0, 0, 0, 0, 0))))

    assert len(entries) == n_en, "Root GF referenced an unexpected (state, component) entry!"
    print(
        f"Closed 2x2x1 CC DAG (Rules 1-3): states={len(states)}, entries={n_en}, "
        f"ops={len(ops)} ({time.monotonic() - t0:.1f}s)",
        file=sys.stderr,
    )
    return states, entries, ops, entry_roots, entry_pops, root_terms


def encode_polycube_221(P, frames, base_fp, back_add_fp, state_set):
    """Run canonical 2x2x1 CC FIFO-BFS on rooted polycube P and verify Rules 1-3."""
    blocks = {}
    for x, y, z in P:
        b = (x >> 1, y >> 1, z)
        blocks[b] = blocks.get(b, 0) | (1 << ((x & 1) | ((y & 1) << 1)))
    root_b = (0, 0, 0)
    assert root_b in blocks and (blocks[root_b] & 1)
    root_p = next(c for c in MASK_COMPS[blocks[root_b]] if c & 1)
    root = (root_b, root_p)

    visited = {root}
    q = deque([root])
    node_state = {root: (None, 0, 0)}
    enc = []
    pair_hits = 0
    back_hits = 0
    total_cells = 0

    while q:
        u = q.popleft()
        ub, pu = u
        total_cells += POP[pu]
        di_u, pp_u, fp_u = node_state[u]
        fr = DIRS if di_u is None else frames[di_u]
        do_back = (
            di_u is not None
            and di_u >= 4
            and pp_u in OPP_CORNER
            and bool(pu & OPP_CORNER[pp_u])
        )
        chosen = []
        ch_enc = []
        for j, d in enumerate(fr):
            vb = (ub[0] + d[0], ub[1] + d[1], ub[2] + d[2])
            if vb not in blocks:
                continue
            rv = get_adj(pu, d)
            if rv == 0:
                continue
            new_cs = [
                (vb, c)
                for c in MASK_COMPS[blocks[vb]]
                if (c & rv) and ((vb, c) not in visited)
            ]
            if not new_cs:
                continue
            if di_u is not None and j < 4:
                fv = (fp_u >> (4 * j)) & 15
                for _, c in new_cs:
                    assert (c & fv) == 0, f"Rule 2/3 violated at {u}->{d}: c={c}, fv={fv}"
            comb = 0
            for _, c in new_cs:
                comb |= c
            if len(new_cs) == 2:
                assert comb in (6, 9) and D_IDX[d] >= 4 and (rv & comb) == comb
                pair_hits += 1
            else:
                assert comb in CPATS
            c_fp = 0 if di_u is None else base_fp[di_u][pp_u][j]
            cfr = frames[D_IDX[d]]
            for _, e, pe in chosen:
                if dot(e, d) == 0 and e in cfr:
                    sl = cfr.index(e)
                    if sl < 4:
                        c_fp |= (get_adj(pe, d) & rel_mask(e)) << (4 * sl)
            st_key = (
                D_IDX[d],
                pu,
                c_fp & 15,
                (c_fp >> 4) & 15,
                (c_fp >> 8) & 15,
                (c_fp >> 12) & 15,
            )
            assert st_key in state_set, f"State {st_key} missing from closed automaton!"
            for child in new_cs:
                visited.add(child)
                node_state[child] = (D_IDX[d], pu, c_fp)
                q.append(child)
            chosen.append((j, d, comb))
            ch_enc.append((j, comb))

        if do_back:
            d = neg(DIRS[di_u])
            vb = (ub[0] + d[0], ub[1] + d[1], ub[2] + d[2])
            if vb in blocks:
                c_back = OPP_CORNER[pp_u]
                rv = get_adj(pu, d)
                new_cs = [
                    (vb, c)
                    for c in MASK_COMPS[blocks[vb]]
                    if (c & rv) and ((vb, c) not in visited)
                ]
                if new_cs:
                    assert len(new_cs) == 1 and new_cs[0][1] == c_back
                    back_hits += 1
                    bcf = 0
                    for je, _, pe in chosen:
                        if je < 4:
                            bcf |= back_add_fp[di_u][je][pe]
                    st_key = (
                        di_u ^ 1,
                        pu,
                        bcf & 15,
                        (bcf >> 4) & 15,
                        (bcf >> 8) & 15,
                        (bcf >> 12) & 15,
                    )
                    assert st_key in state_set, f"Back state {st_key} missing!"
                    child = new_cs[0]
                    visited.add(child)
                    node_state[child] = (di_u ^ 1, pu, bcf)
                    q.append(child)
                    ch_enc.append((5, c_back))

        enc.append((pu, tuple(ch_enc)))

    assert total_cells == len(P), f"Cell count mismatch: {total_cells} != {len(P)}"
    return tuple(enc), pair_hits, back_hits


def audit_polycubes(by_n, frames, base_fp, back_add_fp, state_set):
    t0 = time.monotonic()
    total_rooted = 0
    tot_pair = tot_back = 0
    for n in sorted(by_n):
        rooted = set()
        for P in by_n[n]:
            for ox, oy, oz in P:
                rooted.add(frozenset((x - ox, y - oy, z - oz) for x, y, z in P))
        assert len(rooted) == n * len(by_n[n])
        encs = set()
        for P in rooted:
            e, ph, bh = encode_polycube_221(P, frames, base_fp, back_add_fp, state_set)
            encs.add(e)
            tot_pair += ph
            tot_back += bh
        assert len(encs) == len(rooted), f"Injectivity failed at n={n}"
        total_rooted += len(rooted)

    rng = random.Random(20261224)
    s_pair = s_back = 0
    for _ in range(10000):
        target = rng.randint(12, 36)
        P = {(0, 0, 0)}
        frontier = {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
        while len(P) < target and frontier:
            w = rng.choice(tuple(frontier))
            frontier.remove(w)
            P.add(w)
            wx, wy, wz = w
            for dx, dy, dz in DIRS:
                nx, ny, nz = wx + dx, wy + dy, wz + dz
                if 0 <= nx <= 3 and 0 <= ny <= 3 and 0 <= nz <= 3 and (nx, ny, nz) not in P:
                    frontier.add((nx, ny, nz))
        _, ph, bh = encode_polycube_221(P, frames, base_fp, back_add_fp, state_set)
        s_pair += ph
        s_back += bh

    assert s_pair > 0 and s_back > 0
    print(
        f"Audited {total_rooted} rooted polycubes (n=1..{max(by_n)}; pair={tot_pair}, back={tot_back}) "
        f"+ 10000 stress polycubes (pair={s_pair}, back={s_back}) in {time.monotonic() - t0:.1f}s",
        file=sys.stderr,
    )


def propose_certificate(n_en, ops, entry_roots, entry_pops, p_x, q_x, scale):
    """Propose a strictly positive integer vector V_int via float fixed-point iteration."""
    t0 = time.monotonic()
    x_prop = (p_x / q_x) + 1e-5
    xp = [x_prop ** k for k in range(5)]
    n_op = len(ops)
    v = [0.0] * n_en
    nv = [0.0] * n_en
    ov = [0.0] * n_op
    ov[0] = 1.0
    for it in range(1, 500):
        for oid in range(1, n_op):
            op = ops[oid]
            k = op[0]
            if k == 1:
                ov[oid] = v[op[1]]
            elif k == 2:
                ov[oid] = ov[op[1]] * ov[op[2]]
            else:
                s = 0.0
                for t in op[1]:
                    s += ov[t]
                ov[oid] = s
        mx = 0.0
        max_r = 0.0
        for eid in range(n_en):
            val = xp[entry_pops[eid]] * ov[entry_roots[eid]]
            nv[eid] = val
            if val > mx:
                mx = val
            if v[eid] > 0.0:
                r = val / v[eid]
                if r > max_r:
                    max_r = r
        v, nv = nv, v
        if it >= 40 and max_r < 1.00001:
            break

    v_int = [max(1, math.ceil(val * scale * 1.00005) + 10) for val in v]
    print(
        f"Proposed certificate in {it} float iters (mx={mx:.4f}, {time.monotonic() - t0:.1f}s)",
        file=sys.stderr,
    )
    return v_int


def verify_exact_integer_dag(n_en, ops, entry_roots, entry_pops, root_terms, p_x, q_x, scale, v_int):
    """Verify T_x(V_int / S) <= V_int / S strictly in exact arbitrary-precision Python ints.

    Rounding UP at every multiplication and x^pop scaling guarantees:
        ov[oid] / S >= exact_op_value(oid, V_int / S)   for every DAG op oid.
    """
    t0 = time.monotonic()
    xp_num = [p_x ** k for k in range(5)]
    xp_den = [q_x ** k for k in range(5)]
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
        else:
            acc = 0
            for t in op[1]:
                acc += ov[t]
            ov[oid] = acc

    max_num = 0
    max_den = 1
    for eid in range(n_en):
        pop = entry_pops[eid]
        den = xp_den[pop]
        lhs = (ov[entry_roots[eid]] * xp_num[pop] + den - 1) // den
        rhs = v_int[eid]
        assert type(rhs) is int and rhs > 0
        if lhs > rhs:
            raise AssertionError(f"Exact check failed at entry {eid}: lhs={lhs} > rhs={rhs}")
        if lhs * max_den > max_num * rhs:
            max_num = lhs
            max_den = rhs

    root_up = 0
    for pop, oid in root_terms:
        den = xp_den[pop]
        root_up += (ov[oid] * xp_num[pop] + den - 1) // den
    assert root_up > 0

    print(
        f"EXACT INTEGER VERIFICATION PASSED at x={p_x}/{q_x} ({time.monotonic() - t0:.1f}s): "
        f"max(T_x(V)/V) <= {max_num / max_den:.9f} <= 1, root GF R(x) <= {root_up / scale:.6f}",
        file=sys.stderr,
    )
    print(
        f"Certified polycube upper bound: lambda_3 <= {q_x}/{p_x} ~= {q_x / p_x:.8f}",
        file=sys.stderr,
    )
    return max_num, max_den, root_up


def main():
    lo_str, lo_num, lo_den, by_n = verify_lower_bound()
    frames, fr_idx = make_frames()
    base_fp, add_fp, back_add_fp = build_tables(frames)
    states, entries, ops, entry_roots, entry_pops, root_terms = build_closed_dag(
        frames, fr_idx, base_fp, add_fp, back_add_fp
    )
    audit_polycubes(by_n, frames, base_fp, back_add_fp, set(states))
    v_int = propose_certificate(
        len(entries), ops, entry_roots, entry_pops, UPPER_X_NUM, UPPER_X_DEN, CERT_SCALE
    )
    verify_exact_integer_dag(
        len(entries),
        ops,
        entry_roots,
        entry_pops,
        root_terms,
        UPPER_X_NUM,
        UPPER_X_DEN,
        CERT_SCALE,
        v_int,
    )
    assert lo_num * UPPER_X_NUM < lo_den * UPPER_X_DEN
    print(json.dumps({"interval": [lo_str, UPPER_BOUND_STR]}))


if __name__ == "__main__":
    main()
