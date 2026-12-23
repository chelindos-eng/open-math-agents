#!/usr/bin/env python3
"""Certified rigorous upper bound on the ground-state energy per site e_0 of
the spin-1/2 Heisenberg antiferromagnet on the pyrochlore lattice (J = 1).

Certifies:
    e_0 in [-3/4, -47121613/100000000] = [-0.75, -0.47121613].

Method (exact rational arithmetic, Python standard library only):
1. Verify the pyrochlore lattice representation in integer Cartesian
   coordinates (conventional cubic constant a = 4; NN squared distance = 2).
2. Verify an exact periodic partition of the 192-site supercell
   [0, 8) x [0, 8) x [0, 12) into 16 disjoint unwrapped 12-site
   "double-hexagon" clusters (each consisting of two 6-site hexagons joined
   by a single regular tetrahedron of 4 inter-hexagon bonds, 16 bonds total).
   Verify that all 16 clusters are graph-isomorphic to the canonical 12-site
   bond list BONDS12. Translating by (8*nx, 8*ny, 12*nz) tiles the entire
   infinite pyrochlore lattice into disjoint copies of this 12-site cluster.
3. Expand an explicit 105-term integer linear combination of valence-bond
   singlet matchings into the exact integer spin-basis dictionary psi (784
   nonzero amplitudes in the S^z = 0 sector).
4. Verify in exact Python integer arithmetic that:
     - <psi | psi> > 0,
     - S^z |psi> = 0 and S^+ |psi> = 0 (total spin singlet, S_tot = 0),
     - <psi | S_i^z | psi> = 0 and <psi | S_i^+ | psi> = 0 for all i=0..11,
     - <psi | H_12 | psi> / (12 * <psi | psi>) <= -47121613/100000000.
   Because |psi> is a total spin singlet, every inter-cluster bond between
   distinct clusters in the product state has expectation value 0.
   Taking the thermodynamic limit yields e_0 <= <psi | H_12 | psi> / (12 <psi|psi>).
"""

from fractions import Fraction
import json
import sys

LOWER = "-3/4"
UPPER = "-47121613/100000000"
UPPER_FRAC = Fraction(-47121613, 100000000)

# Canonical 12-site double-hexagon cluster (sites 0..5 = hex A, 6..11 = hex B).
# 12 intra-hexagon bonds + 4 inter-hexagon bonds forming a single tetrahedron
# on vertices {3, 4, 7, 8} (total 16 bonds).
BONDS12 = (
    (0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5),
    (4, 7), (4, 8), (6, 7), (6, 11), (7, 8), (8, 9), (9, 10), (10, 11),
)

# Four planar hexagon templates in integer pyrochlore coordinates (a = 4).
T0 = ((0, 1, 1), (1, 0, 1), (1, -1, 2), (0, -1, 3), (-1, 0, 3), (-1, 1, 2))
T1 = ((0, 0, 0), (-1, 0, -1), (-1, 1, -2), (0, 2, -2), (1, 2, -1), (1, 1, 0))
T2 = ((0, 0, 0), (0, -1, -1), (1, -1, -2), (2, 0, -2), (2, 1, -1), (1, 1, 0))
T3 = ((0, 0, 0), (0, -1, -1), (1, -2, -1), (2, -2, 0), (2, -1, 1), (1, 0, 1))

# Four 3-layer slabs (z in [0,2], [3,5], [6,8], [9,11]) partitioning the
# 192-site supercell [0,8) x [0,8) x [0,12). Each slab has two base hexagons
# shifted by k * g for k = 0, 1, 2, 3.
SLABS_BASE = (
    ((T1, (2, 0, 2)), (T2, (2, 4, 2)), (2, -2, 0)),
    ((T0, (0, 2, 2)), (T3, (0, 0, 4)), (2, 2, 0)),
    ((T1, (0, 0, 8)), (T2, (0, 4, 8)), (2, -2, 0)),
    ((T0, (0, 0, 8)), (T3, (0, 6, 10)), (2, 2, 0)),
)

# 105-term integer Rumer (non-crossing valence-bond singlet) expansion on 12 sites.
# Each matching ((u0,v0), ..., (u5,v5)) represents the product of 6 spin-1/2 singlets
# prod_{(u,v)} (|up_u dn_v> - |dn_u up_v>).
VB_TERMS = (
    (((0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11)), -100000),
    (((0, 1), (2, 3), (4, 5), (6, 7), (8, 11), (9, 10)), 44610),
    (((0, 1), (2, 3), (4, 5), (6, 9), (7, 8), (10, 11)), 17561),
    (((0, 1), (2, 3), (4, 5), (6, 11), (7, 8), (9, 10)), -53409),
    (((0, 1), (2, 3), (4, 5), (6, 11), (7, 10), (8, 9)), 44610),
    (((0, 1), (2, 3), (4, 7), (5, 6), (8, 9), (10, 11)), 30615),
    (((0, 1), (2, 3), (4, 9), (5, 6), (7, 8), (10, 11)), -6774),
    (((0, 1), (2, 3), (4, 9), (5, 8), (6, 7), (10, 11)), -41752),
    (((0, 1), (2, 3), (4, 11), (5, 6), (7, 8), (9, 10)), 17821),
    (((0, 1), (2, 3), (4, 11), (5, 6), (7, 10), (8, 9)), 21064),
    (((0, 1), (2, 3), (4, 11), (5, 8), (6, 7), (9, 10)), 21064),
    (((0, 1), (2, 3), (4, 11), (5, 10), (6, 7), (8, 9)), 21064),
    (((0, 1), (2, 3), (4, 11), (5, 10), (6, 9), (7, 8)), 8911),
    (((0, 1), (2, 5), (3, 4), (6, 7), (8, 9), (10, 11)), 17561),
    (((0, 1), (2, 5), (3, 4), (6, 7), (8, 11), (9, 10)), -7174),
    (((0, 1), (2, 5), (3, 4), (6, 9), (7, 8), (10, 11)), -17216),
    (((0, 1), (2, 5), (3, 4), (6, 11), (7, 8), (9, 10)), 31702),
    (((0, 1), (2, 5), (3, 4), (6, 11), (7, 10), (8, 9)), -7174),
    (((0, 1), (2, 7), (3, 4), (5, 6), (8, 9), (10, 11)), -6774),
    (((0, 1), (2, 7), (3, 6), (4, 5), (8, 9), (10, 11)), -41752),
    (((0, 1), (2, 9), (3, 4), (5, 6), (7, 8), (10, 11)), -22102),
    (((0, 1), (2, 9), (3, 4), (5, 8), (6, 7), (10, 11)), -20623),
    (((0, 1), (2, 9), (3, 6), (4, 5), (7, 8), (10, 11)), -20623),
    (((0, 1), (2, 9), (3, 8), (4, 5), (6, 7), (10, 11)), -2080),
    (((0, 1), (2, 9), (3, 8), (4, 7), (5, 6), (10, 11)), -17066),
    (((0, 1), (2, 11), (3, 4), (5, 6), (7, 8), (9, 10)), -2325),
    (((0, 1), (2, 11), (3, 4), (5, 6), (7, 10), (8, 9)), -2380),
    (((0, 1), (2, 11), (3, 4), (5, 8), (6, 7), (9, 10)), -2380),
    (((0, 1), (2, 11), (3, 4), (5, 10), (6, 7), (8, 9)), -2380),
    (((0, 1), (2, 11), (3, 4), (5, 10), (6, 9), (7, 8)), -1163),
    (((0, 1), (2, 11), (3, 6), (4, 5), (7, 8), (9, 10)), -15645),
    (((0, 1), (2, 11), (3, 6), (4, 5), (7, 10), (8, 9)), -17982),
    (((0, 1), (2, 11), (3, 8), (4, 5), (6, 7), (9, 10)), -17982),
    (((0, 1), (2, 11), (3, 10), (4, 5), (6, 7), (8, 9)), -24334),
    (((0, 1), (2, 11), (3, 10), (4, 5), (6, 9), (7, 8)), -10707),
    (((0, 1), (2, 11), (3, 10), (4, 7), (5, 6), (8, 9)), -6352),
    (((0, 1), (2, 11), (3, 10), (4, 9), (5, 6), (7, 8)), -5768),
    (((0, 1), (2, 11), (3, 10), (4, 9), (5, 8), (6, 7)), -6352),
    (((0, 3), (1, 2), (4, 5), (6, 7), (8, 9), (10, 11)), 44610),
    (((0, 3), (1, 2), (4, 5), (6, 7), (8, 11), (9, 10)), -9579),
    (((0, 3), (1, 2), (4, 5), (6, 9), (7, 8), (10, 11)), -7174),
    (((0, 3), (1, 2), (4, 5), (6, 11), (7, 8), (9, 10)), 30622),
    (((0, 3), (1, 2), (4, 5), (6, 11), (7, 10), (8, 9)), -9579),
    (((0, 5), (1, 2), (3, 4), (6, 7), (8, 9), (10, 11)), -53409),
    (((0, 5), (1, 2), (3, 4), (6, 7), (8, 11), (9, 10)), 30622),
    (((0, 5), (1, 2), (3, 4), (6, 9), (7, 8), (10, 11)), 31702),
    (((0, 5), (1, 2), (3, 4), (6, 11), (7, 8), (9, 10)), -59704),
    (((0, 5), (1, 2), (3, 4), (6, 11), (7, 10), (8, 9)), 30622),
    (((0, 5), (1, 4), (2, 3), (6, 7), (8, 9), (10, 11)), 44610),
    (((0, 5), (1, 4), (2, 3), (6, 7), (8, 11), (9, 10)), -9579),
    (((0, 5), (1, 4), (2, 3), (6, 9), (7, 8), (10, 11)), -7174),
    (((0, 5), (1, 4), (2, 3), (6, 11), (7, 8), (9, 10)), 30622),
    (((0, 5), (1, 4), (2, 3), (6, 11), (7, 10), (8, 9)), -9579),
    (((0, 7), (1, 2), (3, 4), (5, 6), (8, 9), (10, 11)), 17821),
    (((0, 7), (1, 2), (3, 6), (4, 5), (8, 9), (10, 11)), 21064),
    (((0, 7), (1, 4), (2, 3), (5, 6), (8, 9), (10, 11)), 21064),
    (((0, 7), (1, 6), (2, 3), (4, 5), (8, 9), (10, 11)), 21064),
    (((0, 7), (1, 6), (2, 5), (3, 4), (8, 9), (10, 11)), 8911),
    (((0, 9), (1, 2), (3, 4), (5, 6), (7, 8), (10, 11)), -2325),
    (((0, 9), (1, 2), (3, 4), (5, 8), (6, 7), (10, 11)), -15645),
    (((0, 9), (1, 2), (3, 6), (4, 5), (7, 8), (10, 11)), -2380),
    (((0, 9), (1, 2), (3, 8), (4, 5), (6, 7), (10, 11)), -17982),
    (((0, 9), (1, 4), (2, 3), (5, 6), (7, 8), (10, 11)), -2380),
    (((0, 9), (1, 4), (2, 3), (5, 8), (6, 7), (10, 11)), -17982),
    (((0, 9), (1, 6), (2, 3), (4, 5), (7, 8), (10, 11)), -2380),
    (((0, 9), (1, 6), (2, 5), (3, 4), (7, 8), (10, 11)), -1163),
    (((0, 9), (1, 8), (2, 3), (4, 5), (6, 7), (10, 11)), -24334),
    (((0, 9), (1, 8), (2, 3), (4, 7), (5, 6), (10, 11)), -6352),
    (((0, 9), (1, 8), (2, 5), (3, 4), (6, 7), (10, 11)), -10707),
    (((0, 9), (1, 8), (2, 7), (3, 4), (5, 6), (10, 11)), -5768),
    (((0, 9), (1, 8), (2, 7), (3, 6), (4, 5), (10, 11)), -6352),
    (((0, 11), (1, 2), (3, 4), (5, 6), (7, 8), (9, 10)), 6886),
    (((0, 11), (1, 2), (3, 4), (5, 6), (7, 10), (8, 9)), 7944),
    (((0, 11), (1, 2), (3, 4), (5, 8), (6, 7), (9, 10)), 7944),
    (((0, 11), (1, 2), (3, 4), (5, 10), (6, 7), (8, 9)), 7944),
    (((0, 11), (1, 2), (3, 4), (5, 10), (6, 9), (7, 8)), 3443),
    (((0, 11), (1, 2), (3, 6), (4, 5), (7, 8), (9, 10)), 7944),
    (((0, 11), (1, 2), (3, 6), (4, 5), (7, 10), (8, 9)), 9434),
    (((0, 11), (1, 2), (3, 8), (4, 5), (6, 7), (9, 10)), 9434),
    (((0, 11), (1, 2), (3, 10), (4, 5), (6, 7), (8, 9)), 9434),
    (((0, 11), (1, 2), (3, 10), (4, 5), (6, 9), (7, 8)), 3972),
    (((0, 11), (1, 4), (2, 3), (5, 6), (7, 8), (9, 10)), 7944),
    (((0, 11), (1, 4), (2, 3), (5, 6), (7, 10), (8, 9)), 9434),
    (((0, 11), (1, 4), (2, 3), (5, 8), (6, 7), (9, 10)), 9434),
    (((0, 11), (1, 4), (2, 3), (5, 10), (6, 7), (8, 9)), 9434),
    (((0, 11), (1, 4), (2, 3), (5, 10), (6, 9), (7, 8)), 3972),
    (((0, 11), (1, 6), (2, 3), (4, 5), (7, 8), (9, 10)), 7944),
    (((0, 11), (1, 6), (2, 3), (4, 5), (7, 10), (8, 9)), 9434),
    (((0, 11), (1, 6), (2, 5), (3, 4), (7, 8), (9, 10)), 3443),
    (((0, 11), (1, 6), (2, 5), (3, 4), (7, 10), (8, 9)), 3972),
    (((0, 11), (1, 8), (2, 3), (4, 5), (6, 7), (9, 10)), 9434),
    (((0, 11), (1, 8), (2, 5), (3, 4), (6, 7), (9, 10)), 3972),
    (((0, 11), (1, 10), (2, 3), (4, 5), (6, 7), (8, 9)), 4571),
    (((0, 11), (1, 10), (2, 3), (4, 5), (6, 9), (7, 8)), 1789),
    (((0, 11), (1, 10), (2, 3), (4, 7), (5, 6), (8, 9)), -2431),
    (((0, 11), (1, 10), (2, 3), (4, 9), (5, 6), (7, 8)), -2183),
    (((0, 11), (1, 10), (2, 3), (4, 9), (5, 8), (6, 7)), -2431),
    (((0, 11), (1, 10), (2, 5), (3, 4), (6, 7), (8, 9)), 1789),
    (((0, 11), (1, 10), (2, 5), (3, 4), (6, 9), (7, 8)), 732),
    (((0, 11), (1, 10), (2, 7), (3, 4), (5, 6), (8, 9)), -2183),
    (((0, 11), (1, 10), (2, 7), (3, 6), (4, 5), (8, 9)), -2431),
    (((0, 11), (1, 10), (2, 9), (3, 4), (5, 6), (7, 8)), -1978),
    (((0, 11), (1, 10), (2, 9), (3, 4), (5, 8), (6, 7)), -2183),
    (((0, 11), (1, 10), (2, 9), (3, 6), (4, 5), (7, 8)), -2183),
    (((0, 11), (1, 10), (2, 9), (3, 8), (4, 5), (6, 7)), -2431),
)


def is_isomorphic(bonds_a, bonds_b, n=12):
    """Return True iff there is a vertex bijection preserving edges."""
    adj_a = [set() for _ in range(n)]
    adj_b = [set() for _ in range(n)]
    for u, v in bonds_a:
        adj_a[u].add(v)
        adj_a[v].add(u)
    for u, v in bonds_b:
        adj_b[u].add(v)
        adj_b[v].add(u)
    deg_a = [len(s) for s in adj_a]
    deg_b = [len(s) for s in adj_b]
    if sorted(deg_a) != sorted(deg_b):
        return False
    order = sorted(range(n), key=lambda x: -deg_a[x])
    mapping = {}
    used = set()

    def bt(idx):
        if idx == n:
            return True
        u = order[idx]
        for v in range(n):
            if v in used or deg_b[v] != deg_a[u]:
                continue
            ok = True
            for u2, v2 in mapping.items():
                if (u2 in adj_a[u]) != (v2 in adj_b[v]):
                    ok = False
                    break
            if ok:
                mapping[u] = v
                used.add(v)
                if bt(idx + 1):
                    return True
                del mapping[u]
                used.remove(v)
        return False

    return bt(0)


def dist2(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 + (p[2] - q[2]) ** 2


def verify_tiling():
    """Verify the pyrochlore lattice and its exact tiling by 12-site clusters."""
    # Conventional cubic unit cell (16 sites, a = 4).
    fcc = ((0, 0, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0))
    basis = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))
    cubic = {
        ((f[0] + b[0]) % 4, (f[1] + b[1]) % 4, (f[2] + b[2]) % 4)
        for f in fcc
        for b in basis
    }
    assert len(cubic) == 16

    # All pyrochlore sites in [0, 8) x [0, 8) x [0, 12).
    cell = {
        (x, y, z)
        for x in range(8)
        for y in range(8)
        for z in range(12)
        if (x % 4, y % 4, z % 4) in cubic
    }
    assert len(cell) == 192

    # Verify every site in the cubic cell has 6 NN in the infinite lattice,
    # belongs to exactly 2 tetrahedra (K_4), and each bond lies in 1 tetrahedron.
    def is_pyro(p):
        return (p[0] % 4, p[1] % 4, p[2] % 4) in cubic

    nn_offsets = [
        (dx, dy, dz)
        for dx in (-1, 0, 1)
        for dy in (-1, 0, 1)
        for dz in (-1, 0, 1)
        if dx * dx + dy * dy + dz * dz == 2
    ]
    for p in cubic:
        nbs = [
            (p[0] + o[0], p[1] + o[1], p[2] + o[2])
            for o in nn_offsets
            if is_pyro((p[0] + o[0], p[1] + o[1], p[2] + o[2]))
        ]
        assert len(nbs) == 6
        # Partition the 6 neighbors into two mutually adjacent triples (two tetrahedra).
        adj = {i: {j for j in range(6) if j != i and dist2(nbs[i], nbs[j]) == 2} for i in range(6)}
        assert all(len(adj[i]) == 2 for i in range(6))
        # Each neighbor belongs to a triangle component of size 3.
        seen_n = set()
        comps = []
        for i in range(6):
            if i not in seen_n:
                c = {i} | adj[i]
                assert len(c) == 3
                for u in c:
                    assert adj[u] == c - {u}
                seen_n |= c
                comps.append(c)
        assert len(comps) == 2

    # Build the 16 unwrapped 12-site double-hexagon clusters covering [0,8)x[0,8)x[0,12).
    covered = set()
    cluster_count = 0
    for (t_a, o_a), (t_b, o_b), g in SLABS_BASE:
        for k in range(4):
            h_a = [
                (p[0] + o_a[0] + k * g[0], p[1] + o_a[1] + k * g[1], p[2] + o_a[2] + k * g[2])
                for p in t_a
            ]
            h_b0 = [
                (p[0] + o_b[0] + k * g[0], p[1] + o_b[1] + k * g[1], p[2] + o_b[2] + k * g[2])
                for p in t_b
            ]
            # Shift h_b0 by a supercell lattice vector (8*sx, 8*sy, 12*sz) so that
            # h_a and h_b share exactly 4 unwrapped nearest-neighbor bonds.
            h_b = None
            for sx in (-8, 0, 8):
                for sy in (-8, 0, 8):
                    for sz in (-12, 0, 12):
                        cand = [(x + sx, y + sy, z + sz) for (x, y, z) in h_b0]
                        c = sum(1 for a in h_a for b in cand if dist2(a, b) == 2)
                        if c == 4:
                            h_b = cand
                            break
                    if h_b is not None:
                        break
                if h_b is not None:
                    break
            assert h_b is not None

            pts = h_a + h_b
            assert len(pts) == 12
            for p in pts:
                assert is_pyro(p)
                pm = (p[0] % 8, p[1] % 8, p[2] % 12)
                assert pm not in covered
                covered.add(pm)

            bonds = [
                (i, j)
                for i in range(12)
                for j in range(i + 1, 12)
                if dist2(pts[i], pts[j]) == 2
            ]
            assert len(bonds) == 16
            assert is_isomorphic(bonds, BONDS12, 12)
            cluster_count += 1

    assert cluster_count == 16
    assert covered == cell
    return True


def verify_state_and_energy():
    """Expand the singlet state in exact integer arithmetic and certify E_12/12."""
    # Expand VB_TERMS into an exact dict: bitmask -> integer amplitude.
    psi = {}
    for matching, coeff in VB_TERMS:
        assert len(matching) == 6
        seen = set()
        for u, v in matching:
            assert 0 <= u < 12 and 0 <= v < 12 and u != v
            assert u not in seen and v not in seen
            seen.add(u)
            seen.add(v)
        states = [(0, coeff)]
        for u, v in matching:
            bu, bv = 1 << u, 1 << v
            nxt = []
            for mask, amp in states:
                nxt.append((mask | bu, amp))
                nxt.append((mask | bv, -amp))
            states = nxt
        for mask, amp in states:
            val = psi.get(mask, 0) + amp
            if val:
                psi[mask] = val
            elif mask in psi:
                del psi[mask]

    norm_sq = sum(a * a for a in psi.values())
    assert norm_sq > 0

    # Verify S^z |psi> = 0 (every basis state has exactly 6 up spins).
    assert all(mask.bit_count() == 6 for mask in psi)

    # Verify S^+ |psi> = 0 identically (so S_tot^2 |psi> = 0: exact total singlet).
    sp = {}
    for mask, amp in psi.items():
        for i in range(12):
            bit = 1 << i
            if not (mask & bit):
                m2 = mask | bit
                sp[m2] = sp.get(m2, 0) + amp
    assert all(v == 0 for v in sp.values())

    # Extra direct check: single-site expectations <psi | S_i^alpha | psi> = 0.
    # For real |psi> in the S^z = 0 sector, <S_i^x> = <S_i^y> = 0 automatically
    # because S_i^x and S_i^y change the S^z eigenvalue by +-1; verify <S_i^z> = 0 too.
    for i in range(12):
        bit = 1 << i
        two_sz = sum((a * a) if (m & bit) else -(a * a) for m, a in psi.items())
        assert two_sz == 0

    # Evaluate exact <psi | 4 H_12 | psi> where
    # 4 (S_i . S_j) = (4 S_i^z S_j^z) + 2 (S_i^+ S_j^- + S_i^- S_j^+).
    four_e = 0
    for i, j in BONDS12:
        flip = (1 << i) | (1 << j)
        for mask, a in psi.items():
            if ((mask >> i) & 1) == ((mask >> j) & 1):
                four_e += a * a
            else:
                four_e -= a * a
                b = psi.get(mask ^ flip, 0)
                if b:
                    four_e += 2 * a * b

    # E_12 / 12 = four_e / (4 * 12 * norm_sq) = four_e / (48 * norm_sq).
    e_per_site = Fraction(four_e, 48 * norm_sq)
    return e_per_site, norm_sq, four_e, len(psi)


def main():
    try:
        verify_tiling()
        e_per_site, norm_sq, four_e, nnz = verify_state_and_energy()
        print(
            f"verified 192-site periodic tiling into 16 isomorphic 12-site double-hexagons",
            file=sys.stderr,
        )
        print(
            f"verified exact S_tot=0 singlet ({len(VB_TERMS)} Rumer terms, {nnz} basis states)",
            file=sys.stderr,
        )
        print(
            f"exact four_E = {four_e}",
            file=sys.stderr,
        )
        print(
            f"exact norm_sq = {norm_sq}",
            file=sys.stderr,
        )
        print(
            f"exact E/12 = {e_per_site.numerator}/{e_per_site.denominator}",
            file=sys.stderr,
        )
        print(
            f"float preview E/12 = {float(e_per_site):.15f}",
            file=sys.stderr,
        )
        if e_per_site <= UPPER_FRAC:
            print(json.dumps({"interval": [LOWER, UPPER]}))
            return
    except Exception as exc:
        print(f"verification failed: {exc}", file=sys.stderr)
    print(json.dumps({"interval": ["-3/4", "-3/8"]}))


if __name__ == "__main__":
    main()
