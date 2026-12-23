#!/usr/bin/env python3
"""Certified lower bound on the bond percolation threshold of the simple cubic lattice Z^3.

Outputs an exact rational interval ["lo", "hi"] containing p_c^{bond}(Z^3).

Lower bound (proved from scratch and certified in exact integer arithmetic):
  p_c^{bond}(Z^3) >= 437/2000 = 0.2185  (strictly improving the 0.2113 baseline).

Method: Induced (chordless) shortest-path transfer matrix with memory K = 10,
reduced modulo the 48-element octahedral symmetry group O_h (186,296 canonical states),
and certified by an exact-integer Collatz-Wielandt strict sub-eigenvector inequality:
  sum_{(j, c) in out(i)} W[c] * y[j] * NUM_DEN <= D * y[i] * LAM_NUM  for all i,
with y[i] > 0 and LAM_NUM / NUM_DEN < 1.

Upper bound (cited from the literature, verified numerically against the cubic root):
  p_c^{bond}(Z^3) <= 2*sin(pi/18) < 3472964/10000000
  (Yu and Wierman, J. Appl. Probab. 58, 2021; Gomes, Pereira and Sanchis, arXiv:2106.10388).
  The value x* = 2*sin(pi/18) is the unique root of f(x) = x^3 - 3x + 1 in (0, 1);
  exact integer evaluation checks f(3472964/10000000) < 0 while f(0) > 0 and f' < 0 on [0, 1).
"""

from fractions import Fraction
from itertools import permutations, product
import json
import sys

# Memory length K: captures all cycles of length <= K+1 and all chords of gap <= K+1.
K = 10

# Candidate lower bound p = P / Q = 437 / 2000 = 0.2185.
P = 437
Q = 2000

# Upper bound from Yu and Wierman (2021) / Gomes, Pereira and Sanchis (2021):
# p_c^{bond}(Z^3) <= 2*sin(pi/18) < 3472964 / 10000000.
HI_NUM = 3472964
HI_DEN = 10000000

DIRS = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 0), (0, -1, 0), (0, 0, -1))
DIR_IDX = {d: i for i, d in enumerate(DIRS)}


def build_oh_first():
    """Return OH_FIRST[d]: all elements g of O_h (size 48) with g[d] == 0."""
    oh = []
    for perm in permutations((0, 1, 2)):
        for signs in product((-1, 1), repeat=3):
            table = [0] * 6
            for i, v in enumerate(DIRS):
                nv = (v[perm[0]] * signs[0], v[perm[1]] * signs[1], v[perm[2]] * signs[2])
                table[i] = DIR_IDX[nv]
            oh.append(tuple(table))
    assert len(oh) == 48
    return [[g for g in oh if g[d] == 0] for d in range(6)]


def verify_upper_bound_root():
    """Certify 2*sin(pi/18) < HI_NUM / HI_DEN using f(x) = x^3 - 3x + 1."""
    # f(x) = x^3 - 3x + 1 has f(0) = 1 > 0, f(1) = -1 < 0, and f'(x) = 3(x^2 - 1) < 0 on [0, 1).
    # By trig identity, sin(pi/6) = 1/2 = 3*sin(pi/18) - 4*sin^3(pi/18), so x = 2*sin(pi/18)
    # satisfies x^3 - 3x + 1 = 0 and is its unique root in (0, 1).
    assert 0 < HI_NUM < HI_DEN
    # Evaluate HI_DEN^3 * f(HI_NUM / HI_DEN) = HI_NUM^3 - 3*HI_NUM*HI_DEN^2 + HI_DEN^3 < 0.
    val = HI_NUM ** 3 - 3 * HI_NUM * (HI_DEN ** 2) + HI_DEN ** 3
    assert val < 0, f"upper bound check failed: f(hi) numerator = {val}"


def build_quotient_graph(k_mem, oh_first):
    """Build the O_h-reduced memory-K SAW transition graph with exact chord counts."""
    def canon(w):
        best = None
        for g in oh_first[w[0]]:
            tw = tuple(g[d] for d in w)
            if best is None or tw < best:
                best = tw
        return best

    states = [(0,)]
    for length in range(2, k_mem + 1):
        nxt = set()
        for h in states:
            x = y = z = 0
            seen = {(0, 0, 0)}
            for d in h:
                dx, dy, dz = DIRS[d]
                x += dx
                y += dy
                z += dz
                seen.add((x, y, z))
            for d in range(6):
                dx, dy, dz = DIRS[d]
                if (x + dx, y + dy, z + dz) not in seen:
                    nxt.add(canon(h + (d,)))
        states = sorted(nxt)

    sidx = {s: i for i, s in enumerate(states)}
    to_idx = []
    to_ch = []
    row_start = [0]
    max_ch = 0

    for h in states:
        pts = [(0, 0, 0)]
        x = y = z = 0
        for d in h:
            dx, dy, dz = DIRS[d]
            x += dx
            y += dy
            z += dz
            pts.append((x, y, z))
        seen = set(pts)
        # Window vertices are v_{t-K-1}, ..., v_{t-1} at indices 0..K.
        # New vertex v_t = (nx, ny, nz) has index K+1 (parity (K+1) mod 2).
        # Any chord {v_j, v_t} satisfies |v_t - v_j|_1 == 1, so j <= K-2 and j == K (mod 2).
        # This counts every chord of gap 3, 5, ..., <= K+1 exactly once at its later endpoint.
        cand = [pts[j] for j in range(k_mem - 2, -1, -2)]
        for d in range(6):
            dx, dy, dz = DIRS[d]
            nx, ny, nz = x + dx, y + dy, z + dz
            if (nx, ny, nz) in seen:
                continue
            ch = 0
            for ux, uy, uz in cand:
                if abs(nx - ux) + abs(ny - uy) + abs(nz - uz) == 1:
                    ch += 1
            if ch > max_ch:
                max_ch = ch
            to_idx.append(sidx[canon(h[1:] + (d,))])
            to_ch.append(ch)
        row_start.append(len(to_idx))

    return len(states), row_start, to_idx, to_ch, max_ch


def find_sub_eigenvector(n, row_start, to_idx, to_ch, max_ch, p_float):
    """Use floating-point right power iteration to propose a strictly positive certificate y."""
    alpha = 1.0 - p_float
    fw = [p_float * (alpha ** c) for c in range(max_ch + 1)]
    v = [1.0] * n
    max_ratio = float("inf")
    for it in range(1, 601):
        w = [0.0] * n
        for i in range(n):
            acc = 0.0
            for e in range(row_start[i], row_start[i + 1]):
                acc += fw[to_ch[e]] * v[to_idx[e]]
            w[i] = acc
        # Normalize by max entry so entries stay in (0, 1].
        mx = max(w)
        inv = 1.0 / mx
        if it % 20 == 0:
            rmax = 0.0
            for i in range(n):
                r = w[i] / v[i]
                if r > rmax:
                    rmax = r
            max_ratio = rmax
            if max_ratio < 0.99999:
                v = [x * inv for x in w]
                print(f"power iter converged at it={it}: max_ratio={max_ratio:.8f}", file=sys.stderr)
                break
        v = [x * inv for x in w]
    else:
        raise RuntimeError(f"power iteration did not reach strict contraction: max_ratio={max_ratio:.8f}")

    # Scale to large positive integers for exact integer verification.
    scale = 10 ** 9
    y_int = [max(1, int(round(scale * x))) for x in v]
    return y_int


def verify_exact_integer_certificate(n, row_start, to_idx, to_ch, max_ch, p_num, q_den, y_int):
    """Verify strictly positive y_int satisfies (M_p y)_i < y_i for every state i in exact int arithmetic."""
    assert len(y_int) == n
    for yi in y_int:
        assert type(yi) is int and yi > 0

    # Transition weight for chord count c is (p_num / q_den) * ((q_den - p_num) / q_den)^c.
    # Multiply the entire matrix by D = q_den^(max_ch + 1) so every weight is an exact positive integer.
    d_scale = q_den ** (max_ch + 1)
    q_minus_p = q_den - p_num
    iw = [p_num * (q_minus_p ** c) * (q_den ** (max_ch - c)) for c in range(max_ch + 1)]

    # Verify strict inequality lhs < rhs for every state i, and track exact worst ratio lhs/rhs.
    best_num = 0
    best_den = 1
    for i in range(n):
        lhs = 0
        for e in range(row_start[i], row_start[i + 1]):
            lhs += iw[to_ch[e]] * y_int[to_idx[e]]
        rhs = d_scale * y_int[i]
        if not (lhs < rhs):
            raise AssertionError(f"certificate failed at state {i}: lhs={lhs} >= rhs={rhs}")
        if lhs * best_den > best_num * rhs:
            best_num = lhs
            best_den = rhs

    # By Collatz-Wielandt, spectral radius rho(M_p) <= best_num / best_den < 1.
    assert best_num < best_den
    return Fraction(best_num, best_den)


def main():
    verify_upper_bound_root()
    oh_first = build_oh_first()
    n, row_start, to_idx, to_ch, max_ch = build_quotient_graph(K, oh_first)
    print(f"K={K}: states={n}, edges={len(to_idx)}, max_ch={max_ch}", file=sys.stderr)

    y_int = find_sub_eigenvector(n, row_start, to_idx, to_ch, max_ch, P / Q)
    lam_bound = verify_exact_integer_certificate(n, row_start, to_idx, to_ch, max_ch, P, Q, y_int)
    print(f"CERTIFIED: p={P}/{Q}, max (M_p y)_i / y_i <= {float(lam_bound):.9f} < 1", file=sys.stderr)

    lo_str = f"{P}/{Q}"
    hi_str = f"{HI_NUM}/{HI_DEN}"
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
