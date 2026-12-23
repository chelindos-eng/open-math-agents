#!/usr/bin/env python3
"""Certified rigorous enclosure of the diamond-lattice (cubic ice Ic) residual entropy constant w.

Proves a rigorous lower bound strictly exceeding the baseline lo = 1.5053744189
using only the Python 3.12 standard library and 100% exact rational/integer arithmetic
(zero floating-point operations anywhere in the certification).

Proof summary (full derivation in README.md):
1. [110] zig-zag chain coordinates identify the periodic diamond lattice D_n with
   V = (A union B) x (Z/nZ)^3 (N_n = 2 n^3 vertices, |E(D_n)| = 2 N_n edges), where
   A(p,q,t) connects to B at offsets (0,0,0), (0,0,1), (1,0,0), (0,1,0).
   The lattice is vertex-transitive and edge-transitive under explicit translations,
   A<->B inversion, coordinate permutations, and the involution sigma.
2. Exact Nagle positive even-subgraph identity on any 4-regular bipartite graph G:
       E(G) = (3/2)^{|V|} * Z_even(G),
       Z_even(G) = sum_{H subset E even} 3^{-|V_2(H)|}.
   Every term is strictly positive because bipartiteness forces |E(H)| and hence
   |V_2(H)| = |E(H)| - 2|V_4(H)| to be even.
3. Cycle + pure figure-8 packing inequality:
   For n > L_max, let C be all simple cycles of D_n of even length in [6, 22] with
   weight w_C = 3^{-|E(C)|}, and let F8 be all pure figure-8 subgraphs F = C_1 U C_2
   (two simple cycles sharing exactly one vertex v_F) with weight w_F = 8 * 3^{-|E(F)|}.
   Calling T subset C U F8 valid if distinct cycles in T cap C are edge-disjoint and
   every F in T cap F8 is vertex-disjoint from every other X in T minus {F}:
       sum_{T valid} prod_{X in T} w_X <= Z_even(D_n).
   (Self-tested in exact Fractions on K_{4,4} inside this script.)
4. Harris-FKG inequality on the independent product Bernoulli measure with
   p_X = w_X / (1 + w_X), combined with edge/vertex-averaging and exact rational
   bounds ln(1+x) >= x - x^2/2 + x^3/3 - x^4/4, -ln(1-t) <= t/(1 - t_max), and
   exp(y) >= sum_{k=0}^{10} y^k / k!.
5. Upper bound w <= (9/2)^{1/3} < 1.650964 (Las Vergnas 1990), checked in exact integers.
"""
import json
import sys
from collections import defaultdict
from fractions import Fraction

# Endpoints to certify (verified in exact integer arithmetic below).
LO_STR = "1.5061554823"
HI_STR = "1.650964"
BASELINE_LO = Fraction(15053744189, 10**10)

# Maximum simple-cycle length (even) and figure-8 parameters (L1 <= L2 <= 16, L1 + L2 <= 22).
MAX_CYCLE_LEN = 22
FIG8_MAX_SUM = 22
FIG8_MAX_PART = 16


# ---------------------------------------------------------------------------
# Self-test 1: Explicit automorphisms (vertex- and edge-transitivity) of D_n
# ---------------------------------------------------------------------------
def verify_diamond_automorphisms() -> None:
    n = 5
    offs = ((0, 0, 0), (0, 0, 1), (1, 0, 0), (0, 1, 0))

    def adj_A(p, q, t):
        return {((p + dp) % n, (q + dq) % n, (t + dt) % n) for dp, dq, dt in offs}

    # Coordinate permutations fix A(0,0,0) and permute e1, e2, e3 (fixing e0).
    for perm in ((1, 2, 0), (0, 2, 1)):
        def f(p, q, t):
            v = (p, q, t)
            return (v[perm[0]], v[perm[1]], v[perm[2]])
        for p in range(n):
            for q in range(n):
                for t in range(n):
                    got = {f(*b) for b in adj_A(p, q, t)}
                    exp = adj_A(*f(p, q, t))
                    assert got == exp

    # Involution sigma swaps e0 <-> e2 and fixes e1, e3 while fixing A(0,0,0).
    def sigA(p, q, t):
        return ((-p - q - t) % n, q, t)

    def sigB(p, q, t):
        return ((-p - q - t + 1) % n, q, t)

    for p in range(n):
        for q in range(n):
            for t in range(n):
                assert {sigB(*b) for b in adj_A(p, q, t)} == adj_A(*sigA(p, q, t))
                assert sigA(*sigA(p, q, t)) == (p, q, t)
                assert sigB(*sigB(p, q, t)) == (p, q, t)
    assert sigA(0, 0, 0) == (0, 0, 0)
    # Check sigma maps e0 -> e2 and e2 -> e0, fixing e1 and e3.
    assert sigB(*offs[0]) == offs[2]
    assert sigB(*offs[2]) == offs[0]
    assert sigB(*offs[1]) == offs[1]
    assert sigB(*offs[3]) == offs[3]

    # Inversion swaps A <-> B and maps each edge A(p)-B(p+e_d) to A(-p-e_d)-B(-p).
    for p in range(n):
        for q in range(n):
            for t in range(n):
                for dp, dq, dt in offs:
                    ap = ((-p - dp) % n, (-q - dq) % n, (-t - dt) % n)
                    bp = ((-p) % n, (-q) % n, (-t) % n)
                    assert bp in adj_A(*ap)


# ---------------------------------------------------------------------------
# Self-test 2: Exact Nagle identity + packing + Harris-FKG on K_{4,4}
# ---------------------------------------------------------------------------
def verify_inequalities_on_k44() -> None:
    n = 8
    edges = [(a, 4 + b) for a in range(4) for b in range(4)]
    m = len(edges)
    adj = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei))
        adj[v].append((u, ei))

    # Exact Eulerian orientations by brute force.
    euler = 0
    for mask in range(1 << m):
        out_deg = [0] * n
        for i, (u, v) in enumerate(edges):
            if (mask >> i) & 1:
                out_deg[u] += 1
            else:
                out_deg[v] += 1
        if all(d == 2 for d in out_deg):
            euler += 1

    # Exact Nagle positive even-subgraph sum.
    exact_Z = Fraction(0)
    for mask in range(1 << m):
        deg = [0] * n
        for i, (u, v) in enumerate(edges):
            if (mask >> i) & 1:
                deg[u] += 1
                deg[v] += 1
        if all(d in (0, 2, 4) for d in deg):
            v2 = sum(1 for d in deg if d == 2)
            assert v2 % 2 == 0
            exact_Z += Fraction(1, 3 ** v2)
    assert Fraction(3 ** n, 2 ** n) * exact_Z == euler

    # All 4-cycles and all pure figure-8s of two 4-cycles sharing exactly 1 vertex.
    c4_seen = set()
    c4 = []

    def dfs_c4(start, cur, uvs, ues):
        for nb, ei in adj[cur]:
            if nb == start and len(ues) == 3:
                fs = frozenset(ues | {ei})
                if fs not in c4_seen:
                    c4_seen.add(fs)
                    c4.append((fs, frozenset(uvs)))
            elif nb > start and nb not in uvs and len(ues) < 3:
                dfs_c4(start, nb, uvs | {nb}, ues | {ei})

    for s in range(n):
        dfs_c4(s, s, {s}, set())

    f8 = []
    f8_seen = set()
    for i in range(len(c4)):
        e1, v1 = c4[i]
        for j in range(i + 1, len(c4)):
            e2, v2 = c4[j]
            if len(v1 & v2) == 1 and not (e1 & e2):
                H = e1 | e2
                assert H not in f8_seen
                f8_seen.add(H)
                f8.append((H, v1 | v2))

    # Per-subgraph weight sum check: every H gets total weight <= 3^{-|V_2(H)|}.
    w_by_H = defaultdict(Fraction)
    for H, _ in f8:
        w_by_H[H] += Fraction(8, 3 ** len(H))

    def bt(idx, used_e, e_sum):
        w_by_H[used_e] += Fraction(1, 3 ** e_sum)
        if len(used_e) + 4 > m:
            return
        for j in range(idx, len(c4)):
            ej, _ = c4[j]
            if not (ej & used_e):
                bt(j + 1, used_e | ej, e_sum + 4)

    bt(0, frozenset(), 0)
    for H, wt in w_by_H.items():
        deg = [0] * n
        for ei in H:
            u, v = edges[ei]
            deg[u] += 1
            deg[v] += 1
        assert all(d in (0, 2, 4) for d in deg)
        v2 = sum(1 for d in deg if d == 2)
        assert wt <= Fraction(1, 3 ** v2)
    for H, _ in f8:
        assert w_by_H[H] == Fraction(1, 3 ** 6)

    sum_valid = sum(w_by_H.values())
    assert sum_valid <= exact_Z

    # Harris-FKG lower bound check.
    pC = Fraction(1, 1 + 3 ** 4)
    pF = Fraction(8, 8 + 3 ** 8)
    prod = (1 + Fraction(1, 3 ** 4)) ** len(c4) * (1 + Fraction(8, 3 ** 8)) ** len(f8)
    fkg = Fraction(1)
    for i in range(len(c4)):
        for j in range(i + 1, len(c4)):
            if c4[i][0] & c4[j][0]:
                fkg *= 1 - pC * pC
    for i in range(len(f8)):
        vF = f8[i][1]
        for j in range(len(c4)):
            if vF & c4[j][1]:
                fkg *= 1 - pF * pC
        for j in range(i + 1, len(f8)):
            if vF & f8[j][1]:
                fkg *= 1 - pF * pF
    assert prod * fkg <= sum_valid <= exact_Z


# ---------------------------------------------------------------------------
# Exact Meet-in-the-Middle cycle enumeration on the infinite diamond lattice
# ---------------------------------------------------------------------------
def count_cycles_mitm(L: int, fix_first: bool = True) -> int:
    """Return exact number of unrooted simple cycles of length L per vertex on the
    infinite diamond lattice (and hence on D_n for all n > L).

    Splits each directed cycle of length L starting at A(0,0,0) into two self-avoiding
    walks of length h = L // 2 meeting at a common endpoint `end`, disjoint on all
    internal vertices.
    """
    assert L >= 6 and L % 2 == 0
    h = L // 2
    R = h + 2
    B = 2 * R + 1
    S1 = B
    S2 = B * B
    ORIGIN = R * S2 + R * S1 + R
    dvecs = (0, 1, S2, S1)

    used_A = bytearray(B * B * B)
    used_B = bytearray(B * B * B)
    used_A[ORIGIN] = 1

    bit_A: dict[int, int] = {}
    bit_B: dict[int, int] = {}
    next_bit = 0

    def get_bA(p: int) -> int:
        nonlocal next_bit
        b = bit_A.get(p)
        if b is None:
            b = 1 << next_bit
            next_bit += 1
            bit_A[p] = b
        return b

    def get_bB(p: int) -> int:
        nonlocal next_bit
        b = bit_B.get(p)
        if b is None:
            b = 1 << next_bit
            next_bit += 1
            bit_B[p] = b
        return b

    by_end_all: dict[int, list[int]] = defaultdict(list)
    by_end_fix: dict[int, list[int]] = defaultdict(list)

    def rec(pos: int, is_A: bool, step: int, last_d: int, mask: int, first_d: int) -> None:
        if step == h:
            mm = mask ^ (get_bA(pos) if is_A else get_bB(pos))
            by_end_all[pos].append(mm)
            if first_d == 0:
                by_end_fix[pos].append(mm)
            return
        if is_A:
            for d in range(4):
                if d == last_d:
                    continue
                np = pos + dvecs[d]
                if used_B[np]:
                    continue
                used_B[np] = 1
                fd = d if step == 0 else first_d
                rec(np, False, step + 1, d, mask | get_bB(np), fd)
                used_B[np] = 0
        else:
            for d in range(4):
                if d == last_d:
                    continue
                np = pos - dvecs[d]
                if used_A[np]:
                    continue
                used_A[np] = 1
                rec(np, True, step + 1, d, mask | get_bA(np), first_d)
                used_A[np] = 0

    rec(ORIGIN, True, 0, -1, 0, -1)

    if fix_first:
        cnt = 0
        for end, l1 in by_end_fix.items():
            l2 = by_end_all[end]
            for m1 in l1:
                for m2 in l2:
                    if not (m1 & m2):
                        cnt += 1
        directed_at_A0 = cnt * 4
    else:
        directed_at_A0 = 0
        for end, lst in by_end_all.items():
            n_l = len(lst)
            for i in range(n_l):
                m1 = lst[i]
                for j in range(i + 1, n_l):
                    if not (m1 & lst[j]):
                        directed_at_A0 += 2

    # Unrooted cycles through A0 = directed_at_A0 / 2; per vertex = / L (by A<->B symmetry).
    assert directed_at_A0 % (2 * L) == 0
    return directed_at_A0 // (2 * L)


# ---------------------------------------------------------------------------
# Exact pure figure-8 enumeration centered at A(0,0,0)
# ---------------------------------------------------------------------------
def count_pure_figure8s(max_part: int, max_sum: int, cycle_counts: dict[int, int]) -> dict[tuple[int, int], int]:
    """Enumerate all unique unrooted simple cycles through A(0,0,0) of length
    6, 8, ..., max_part, then count exact pairs (C1, C2) with V(C1) cap V(C2) = {A(0,0,0)}
    and L1 <= L2, L1 + L2 <= max_sum.

    Each pure figure-8 F has a unique degree-4 vertex v_F; by vertex-transitivity of D_n
    (and A<->B symmetry), the count per vertex equals the exact number centered at A(0,0,0).
    """
    R = (max_part // 2) + 2
    B = 2 * R + 1
    S1 = B
    S2 = B * B
    ORIGIN = R * S2 + R * S1 + R
    dvecs = (0, 1, S2, S1)

    bit_A: dict[int, int] = {}
    bit_B: dict[int, int] = {}
    next_bit = 0

    def get_bA(p: int) -> int:
        nonlocal next_bit
        b = bit_A.get(p)
        if b is None:
            b = 1 << next_bit
            next_bit += 1
            bit_A[p] = b
        return b

    def get_bB(p: int) -> int:
        nonlocal next_bit
        b = bit_B.get(p)
        if b is None:
            b = 1 << next_bit
            next_bit += 1
            bit_B[p] = b
        return b

    ebits: dict[tuple[int, int], int] = {}
    next_eb = 0

    def get_eb(a: int, b: int) -> int:
        nonlocal next_eb
        k = (a, b)
        v = ebits.get(k)
        if v is None:
            v = 1 << next_eb
            next_eb += 1
            ebits[k] = v
        return v

    # Bucket unique cycles by their 2-edge pair incident to A(0,0,0).
    # Two cycles sharing ONLY A(0,0,0) must use COMPLEMENTARY pairs of incident edges at A(0,0,0).
    pairs = (0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100)
    c_by_pair: dict[int, dict[int, list[int]]] = {
        L: {k: [] for k in pairs} for L in range(6, max_part + 1, 2)
    }
    for L in range(6, max_part + 1, 2):
        h = L // 2
        used_A = bytearray(B * B * B)
        used_B = bytearray(B * B * B)
        used_A[ORIGIN] = 1
        by_end_p: dict[int, list[tuple[int, int, int]]] = defaultdict(list)

        def rec2(pos: int, is_A: bool, step: int, last_d: int, vmask: int, emask: int, first_d: int) -> None:
            if step == h:
                mm = vmask ^ (get_bA(pos) if is_A else get_bB(pos))
                by_end_p[pos].append((mm, emask, first_d))
                return
            if is_A:
                for d in range(4):
                    if d == last_d:
                        continue
                    np = pos + dvecs[d]
                    if used_B[np]:
                        continue
                    used_B[np] = 1
                    fd = d if step == 0 else first_d
                    rec2(np, False, step + 1, d, vmask | get_bB(np), emask | get_eb(pos, np), fd)
                    used_B[np] = 0
            else:
                for d in range(4):
                    if d == last_d:
                        continue
                    np = pos - dvecs[d]
                    if used_A[np]:
                        continue
                    used_A[np] = 1
                    rec2(np, True, step + 1, d, vmask | get_bA(np), emask | get_eb(np, pos), first_d)
                    used_A[np] = 0

        rec2(ORIGIN, True, 0, -1, 0, 0, -1)
        dmap2: dict[int, tuple[int, int]] = {}
        for end, lst in by_end_p.items():
            end_bit = get_bA(end) if (h % 2 == 0) else get_bB(end)
            n_l = len(lst)
            for i in range(n_l):
                m1, e1, d1 = lst[i]
                for j in range(i + 1, n_l):
                    m2, e2, d2 = lst[j]
                    if not (m1 & m2):
                        assert d1 != d2
                        dmap2[e1 | e2] = (m1 | m2 | end_bit, (1 << d1) | (1 << d2))
        assert len(dmap2) == L * cycle_counts[L], f"Mismatch at L={L}: {len(dmap2)} vs {L * cycle_counts[L]}"
        for vm, pbit in dmap2.values():
            c_by_pair[L][pbit].append(vm)

    comp_pairs = ((0b0011, 0b1100), (0b0101, 0b1010), (0b1001, 0b0110))
    fig8_counts: dict[tuple[int, int], int] = {}
    for L1 in range(6, max_part + 1, 2):
        for L2 in range(L1, max_part + 1, 2):
            if L1 + L2 > max_sum:
                continue
            cnt = 0
            if L1 == L2:
                # Each unordered complementary pair (p, comp) counts each unordered figure-8 once!
                for p1, p2 in comp_pairs:
                    l1 = c_by_pair[L1][p1]
                    l2 = c_by_pair[L2][p2]
                    for m1 in l1:
                        for m2 in l2:
                            if not (m1 & m2):
                                cnt += 1
            else:
                for p1 in pairs:
                    p2 = 0b1111 ^ p1
                    l1 = c_by_pair[L1][p1]
                    l2 = c_by_pair[L2][p2]
                    for m1 in l1:
                        for m2 in l2:
                            if not (m1 & m2):
                                cnt += 1
            fig8_counts[(L1, L2)] = cnt
    return fig8_counts


# ---------------------------------------------------------------------------
# Exact rational bounds for ln(1+x) and exp(y)
# ---------------------------------------------------------------------------
def ln1p_lower(x: Fraction) -> Fraction:
    """Exact lower bound on ln(1 + x) for x > 0 via alternating Taylor series."""
    assert x > 0
    x2 = x * x
    x3 = x2 * x
    x4 = x3 * x
    return x - x2 / 2 + x3 / 3 - x4 / 4


def exp_lower(y: Fraction, terms: int = 10) -> Fraction:
    """Exact lower bound on exp(y) for y > 0 via truncated positive Taylor series."""
    assert y > 0
    s = Fraction(1)
    term = Fraction(1)
    for k in range(1, terms + 1):
        term = term * y / k
        s += term
    return s


def main() -> int:
    print("Verifying diamond-lattice [110] automorphisms...", file=sys.stderr, flush=True)
    verify_diamond_automorphisms()

    print("Verifying Nagle identity, packing lemma, and Harris-FKG on K_{4,4}...", file=sys.stderr, flush=True)
    verify_inequalities_on_k44()

    # Cross-check fix_first symmetry for L = 6..12.
    for L in (6, 8, 10, 12):
        assert count_cycles_mitm(L, fix_first=True) == count_cycles_mitm(L, fix_first=False)

    print(f"Enumerating simple cycles on diamond lattice up to L={MAX_CYCLE_LEN}...", file=sys.stderr, flush=True)
    cycle_counts: dict[int, int] = {}
    for L in range(6, MAX_CYCLE_LEN + 1, 2):
        cL = count_cycles_mitm(L, fix_first=True)
        cycle_counts[L] = cL
        print(f"  L={L:2d}: c_L = {cL}", file=sys.stderr, flush=True)

    print(f"Enumerating pure figure-8s (L1<=L2<={FIG8_MAX_PART}, L1+L2<={FIG8_MAX_SUM})...", file=sys.stderr, flush=True)
    fig8_counts = count_pure_figure8s(FIG8_MAX_PART, FIG8_MAX_SUM, cycle_counts)
    for (L1, L2), cF in sorted(fig8_counts.items()):
        print(f"  ({L1:2d},{L2:2d}): f = {cF}", file=sys.stderr, flush=True)

    # Exact Fraction evaluation of the Harris-FKG lower bound on ln(Z_even(D_n)) / N_n.
    ln_pos_C = Fraction(0)
    lam_e_C = Fraction(0)
    lam_e2_C = Fraction(0)
    p_max_C = Fraction(0)
    for L, cL in sorted(cycle_counts.items()):
        w = Fraction(1, 3 ** L)
        p = Fraction(1, 1 + 3 ** L)
        if p > p_max_C:
            p_max_C = p
        ln_pos_C += cL * ln1p_lower(w)
        n_e = Fraction(L * cL, 2)
        lam_e_C += n_e * p
        lam_e2_C += n_e * p * p
    lam_v_C = 2 * lam_e_C

    ln_pos_F = Fraction(0)
    lam_v_F = Fraction(0)
    lam_v2_F = Fraction(0)
    p_max_F = Fraction(0)
    for (L1, L2), cF in sorted(fig8_counts.items()):
        w = Fraction(8, 3 ** (L1 + L2))
        p = Fraction(8, 8 + 3 ** (L1 + L2))
        if p > p_max_F:
            p_max_F = p
        vF = L1 + L2 - 1
        ln_pos_F += cF * ln1p_lower(w)
        lam_v_F += vF * cF * p
        lam_v2_F += vF * cF * p * p

    pen_CC = (lam_e_C * lam_e_C - lam_e2_C) / (1 - p_max_C * p_max_C)
    pen_FC = (lam_v_F * lam_v_C) / (1 - p_max_F * p_max_C)
    pen_FF = (lam_v_F * lam_v_F - lam_v2_F) / (2 * (1 - p_max_F * p_max_F))

    total_ln_lb = ln_pos_C + ln_pos_F - pen_CC - pen_FC - pen_FF
    assert total_ln_lb > 0

    w_lb_exact = Fraction(3, 2) * exp_lower(total_ln_lb, terms=10)
    lo_frac = Fraction(LO_STR)
    hi_frac = Fraction(HI_STR)

    # Report exact decimal approximation to stderr for transparency (display only).
    print(f"  ln_pos_C  >= {float(ln_pos_C):.12f}", file=sys.stderr, flush=True)
    print(f"  ln_pos_F  >= {float(ln_pos_F):.12f}", file=sys.stderr, flush=True)
    print(f"  pen_CC    <= {float(pen_CC):.12f}", file=sys.stderr, flush=True)
    print(f"  pen_FC    <= {float(pen_FC):.12f}", file=sys.stderr, flush=True)
    print(f"  pen_FF    <= {float(pen_FF):.12f}", file=sys.stderr, flush=True)
    print(f"  total_ln  >= {float(total_ln_lb):.12f}", file=sys.stderr, flush=True)
    print(f"  w_lb      >= {float(w_lb_exact):.12f}", file=sys.stderr, flush=True)

    # 100% exact rational / integer certifications.
    assert lo_frac <= w_lb_exact, f"Exact lower bound failed: {lo_frac} > {float(w_lb_exact)}"
    assert lo_frac > BASELINE_LO, f"Did not beat baseline: {lo_frac} <= {BASELINE_LO}"
    # Las Vergnas (1990): w <= (9/2)^(1/3).
    assert 9 * (hi_frac.denominator ** 3) <= 2 * (hi_frac.numerator ** 3), "Exact upper bound failed!"
    assert lo_frac < hi_frac

    print(json.dumps({"interval": [LO_STR, HI_STR]}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
