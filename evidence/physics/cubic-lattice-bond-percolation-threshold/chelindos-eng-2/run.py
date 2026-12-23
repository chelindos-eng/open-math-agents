#!/usr/bin/env python3
"""Certified lower bound on the bond percolation threshold of the simple cubic lattice Z^3.

Outputs an exact rational interval ["lo", "hi"] containing p_c^{bond}(Z^3).

Lower bound (proved from scratch and certified in exact integer arithmetic):
  p_c^{bond}(Z^3) >= 11098/50000 = 0.22196
  (strictly improving the 0.2113 baseline by +0.01066 and our K=10 chordless
  bound 0.2185 by +0.00346).

Method: Lexicographically smallest shortest open path transfer matrix on Z^3
with memory K = 10, chord cutoff C = 7, axis-lex 2-edge corner detours (gap 2),
and gap-4 two-edge shortcut detours (with exact refund accounting so all charged
events act on pairwise disjoint edge subsets of E(Z^3)). Quotiented modulo the
exact 8-element sign-flip symmetry group Z_2^3 (1,117,773 canonical states), and
certified by an exact arbitrary-precision integer Collatz-Wielandt strict
sub-eigenvector inequality:
  sum_{(j, c, dr) in out(i)} W[c, dr] * y[j] < D * y[i]   for all states i,
with strictly positive integers y[i] > 0.

Upper bound (cited from the literature, verified by exact integer cubic check):
  p_c^{bond}(Z^3) <= 2*sin(pi/18) < 3472964/10000000
  (Yu and Wierman, J. Appl. Probab. 58, 2021; Gomes, Pereira and Sanchis,
  arXiv:2106.10388).
"""

from array import array
from fractions import Fraction
import json
import sys
import time

# Memory K = 10 (window vertices v_0..v_11, b = K + 1 = 11).
# Chord cutoff C = 7 (odd gaps 3, 5, 7), with gap-2 axis-lex corners and gap-4 detours.
# Note: b - 4 - C = 11 - 4 - 7 = 0 >= 0, so the entire exclusion window fits in [0..b].
K = 10
C_CHORD = 7

# Candidate certified lower bound: p = P / Q = 11098 / 50000 = 0.22196.
P = 11098
Q = 50000

# Upper bound: p_c^{bond}(Z^3) <= 2*sin(pi/18) < 3472964 / 10000000.
HI_NUM = 3472964
HI_DEN = 10000000

# Directions ordered by axis: +x, +y, +z, -x, -y, -z.
# Global step order for tie-breaking: +x < -x < +y < -y < +z < -z (so AX[d1] < AX[d2] => d1 < d2).
DIRS = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 0), (0, -1, 0), (0, 0, -1))
AX = (0, 1, 2, 0, 1, 2)


def verify_upper_bound_root():
    """Certify 2*sin(pi/18) < HI_NUM / HI_DEN using f(x) = x^3 - 3x + 1."""
    assert 0 < HI_NUM < HI_DEN
    val = HI_NUM ** 3 - 3 * HI_NUM * (HI_DEN ** 2) + HI_DEN ** 3
    assert val < 0, f"upper bound check failed: f(hi) numerator = {val}"


def l1(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1]) + abs(a[2] - b[2])


def common_nbrs(a, b):
    """Return all vertices u in Z^3 with ||u - a||_1 = ||u - b||_1 = 1 (assumes ||a - b||_1 = 2)."""
    dx = b[0] - a[0]
    dy = b[1] - a[1]
    dz = b[2] - a[2]
    if abs(dx) == 2:
        return ((a[0] + dx // 2, a[1], a[2]),)
    if abs(dy) == 2:
        return ((a[0], a[1] + dy // 2, a[2]),)
    if abs(dz) == 2:
        return ((a[0], a[1], a[2] + dz // 2),)
    if dx != 0 and dy != 0:
        return ((a[0] + dx, a[1], a[2]), (a[0], a[1] + dy, a[2]))
    if dx != 0 and dz != 0:
        return ((a[0] + dx, a[1], a[2]), (a[0], a[1], a[2] + dz))
    return ((a[0], a[1] + dy, a[2]), (a[0], a[1], a[2] + dz))


def canon_z2_int(code, length):
    """Canonicalize a bit-packed length-`length` walk (3 bits/step) under sign flips Z_2^3.

    Each axis a in {0, 1, 2} is flipped iff its first occurrence in the walk is negative.
    Because this group preserves axis indices AX[d], all chord, gap-2 axis-lex, gap-4,
    and refund predicates are strictly Z_2^3-invariant.
    """
    flip = 0
    seen = 0
    c = code
    for _ in range(length):
        d = c & 7
        c >>= 3
        a = d if d < 3 else d - 3
        bit = 1 << a
        if not (seen & bit):
            seen |= bit
            if d >= 3:
                flip |= bit
            if seen == 7:
                break
    if flip == 0:
        return code
    res = 0
    c = code
    shift = 0
    for _ in range(length):
        d = c & 7
        c >>= 3
        a = d if d < 3 else d - 3
        if flip & (1 << a):
            d = d - 3 if d >= 3 else d + 3
        res |= d << shift
        shift += 3
    return res


def build_quotient_graph(k_mem, c_chord):
    """Build the Z_2^3-reduced memory-K transition graph with compact CSR arrays."""
    t0 = time.monotonic()
    b = k_mem + 1
    assert b >= 4 + c_chord and c_chord >= 1

    # Enumerate canonical length-K SAWs packed in 3*K bits (step 0 in lowest 3 bits).
    states = [0, 1, 2]
    dirs = DIRS
    ax = AX
    for length in range(2, k_mem + 1):
        nxt = set()
        sh_new = 3 * (length - 1)
        for code in states:
            x = y = z = 0
            seen = {(0, 0, 0)}
            c = code
            for _ in range(length - 1):
                d = c & 7
                c >>= 3
                dx, dy, dz = dirs[d]
                x += dx
                y += dy
                z += dz
                seen.add((x, y, z))
            for d in range(6):
                dx, dy, dz = dirs[d]
                if (x + dx, y + dy, z + dz) not in seen:
                    nxt.add(canon_z2_int(code | (d << sh_new), length))
        states = sorted(nxt)

    n = len(states)
    sidx = {s: i for i, s in enumerate(states)}
    sys.stderr.write(f"Enumerated {n} canonical Z_2^3 states (K={k_mem}) in {time.monotonic()-t0:.1f}s\n")

    to_idx = array("I")
    to_ch = array("b")
    to_dr = array("b")
    row_start = array("I", [0])

    # Pre-check bounds
    sh_last = 3 * (k_mem - 1)
    c_start = b - 3
    c_stop = max(-1, b - c_chord - 1)
    max_ch = 0
    min_dr = 0
    max_dr = 0
    a4 = b - 4
    lo_c2 = b - 2 - c_chord
    lo_g4 = a4 - c_chord

    # Preallocate reusable buffers to reduce GC overhead
    pts = [(0, 0, 0)] * (k_mem + 2)
    ste = [0] * (k_mem + 1)

    for code in states:
        x = y = z = 0
        c = code
        for t in range(k_mem):
            d = c & 7
            c >>= 3
            ste[t] = d
            dx, dy, dz = dirs[d]
            x += dx
            y += dy
            z += dz
            pts[t + 1] = (x, y, z)
        seen = set(pts[: k_mem + 1])
        sh = code >> 3

        for d in range(6):
            dx, dy, dz = dirs[d]
            nx = x + dx
            ny = y + dy
            nz = z + dz
            nb = (nx, ny, nz)
            if nb in seen:
                continue
            pts[b] = nb
            ste[k_mem] = d

            # 1) Short chords {v_j, v_b} with odd gap 3 <= b - j <= C_CHORD.
            ch = 0
            for j in range(c_start, c_stop, -2):
                ux, uy, uz = pts[j]
                if abs(nx - ux) + abs(ny - uy) + abs(nz - uz) == 1:
                    ch += 1

            # 2) Disjoint 2-edge detours ending at b (gap-2 axis-lex corner and gap-4 shortcut).
            det = 0
            used_u = None
            u_c2 = None
            d_bm1 = ste[b - 2]
            if ax[d] < ax[d_bm1]:
                pbm2 = pts[b - 2]
                u_c2 = (pbm2[0] + dx, pbm2[1] + dy, pbm2[2] + dz)
                used_u = u_c2
                if u_c2 not in pts[lo_c2 : b + 1]:
                    bad = False
                    if b >= 4 and ax[ste[b - 3]] < ax[ste[b - 4]]:
                        px, py, pz = dirs[ste[b - 3]]
                        pbm4 = pts[b - 4]
                        if u_c2 == (pbm4[0] + px, pbm4[1] + py, pbm4[2] + pz):
                            bad = True
                    if not bad and b >= 6 and l1(u_c2, pts[b - 6]) == 1:
                        bad = True
                    if not bad:
                        det += 1

            pa = pts[a4]
            if abs(pa[0] - nx) + abs(pa[1] - ny) + abs(pa[2] - nz) == 2:
                forb = None
                for u in common_nbrs(pa, nb):
                    if u == used_u:
                        continue
                    if forb is None:
                        forb = set(pts[lo_g4 : b + 1])
                    if u in forb:
                        continue
                    bad = False
                    if ax[ste[a4 - 1]] < ax[ste[a4 - 2]]:
                        px, py, pz = dirs[ste[a4 - 1]]
                        pam2 = pts[a4 - 2]
                        if u == (pam2[0] + px, pam2[1] + py, pam2[2] + pz):
                            bad = True
                    if not bad and ax[ste[a4 + 1]] < ax[ste[a4]]:
                        px, py, pz = dirs[ste[a4 + 1]]
                        if u == (pa[0] + px, pa[1] + py, pa[2] + pz):
                            bad = True
                    if not bad and a4 >= 4 and l1(u, pts[a4 - 4]) == 1:
                        bad = True
                    if not bad:
                        det += 1

            # 3) Exact refund for any earlier detour at b0 in [b - C_CHORD, b - 1] (odd)
            #    that used u = v_b (now discovered to lie on gamma, forming a path edge
            #    when b0 = b - 1 or a chord in C_CHORD(gamma) when b0 <= b - 3).
            #    Mirror the exact blocking predicates from step 2 so we do not over-refund
            #    when a lookback vertex is inside the window (conservatively refunding only
            #    if a lookback vertex falls before index 0).
            ref = 0
            for b0 in range(b - 1, c_stop, -2):
                pb0 = pts[b0]
                if abs(nx - pb0[0]) + abs(ny - pb0[1]) + abs(nz - pb0[2]) != 1:
                    continue
                fired = False
                skip_d4 = False
                if b0 >= 2 and ax[ste[b0 - 1]] < ax[ste[b0 - 2]]:
                    px, py, pz = dirs[ste[b0 - 1]]
                    p0m2 = pts[b0 - 2]
                    if nb == (p0m2[0] + px, p0m2[1] + py, p0m2[2] + pz):
                        skip_d4 = True
                        blocked = False
                        if b0 >= 4 and ax[ste[b0 - 3]] < ax[ste[b0 - 4]]:
                            qx, qy, qz = dirs[ste[b0 - 3]]
                            p0m4 = pts[b0 - 4]
                            if nb == (p0m4[0] + qx, p0m4[1] + qy, p0m4[2] + qz):
                                blocked = True
                        if not blocked and b0 >= 6:
                            p0m6 = pts[b0 - 6]
                            if abs(nx - p0m6[0]) + abs(ny - p0m6[1]) + abs(nz - p0m6[2]) == 1:
                                blocked = True
                        if not blocked:
                            fired = True
                if not fired and not skip_d4:
                    a0 = b0 - 4
                    if a0 < 0:
                        fired = True
                    elif abs(nx - pts[a0][0]) + abs(ny - pts[a0][1]) + abs(nz - pts[a0][2]) == 1:
                        blocked = False
                        if a0 >= 2 and ax[ste[a0 - 1]] < ax[ste[a0 - 2]]:
                            qx, qy, qz = dirs[ste[a0 - 1]]
                            pa0m2 = pts[a0 - 2]
                            if nb == (pa0m2[0] + qx, pa0m2[1] + qy, pa0m2[2] + qz):
                                blocked = True
                        if not blocked and ax[ste[a0 + 1]] < ax[ste[a0]]:
                            qx, qy, qz = dirs[ste[a0 + 1]]
                            pa0 = pts[a0]
                            if nb == (pa0[0] + qx, pa0[1] + qy, pa0[2] + qz):
                                blocked = True
                        if not blocked and a0 >= 4:
                            pa0m4 = pts[a0 - 4]
                            if abs(nx - pa0m4[0]) + abs(ny - pa0m4[1]) + abs(nz - pa0m4[2]) == 1:
                                blocked = True
                        if not blocked:
                            fired = True
                if fired:
                    ref += 1

            dr = det - ref
            if ch > max_ch:
                max_ch = ch
            if dr < min_dr:
                min_dr = dr
            if dr > max_dr:
                max_dr = dr

            to_idx.append(sidx[canon_z2_int(sh | (d << sh_last), k_mem)])
            to_ch.append(ch)
            to_dr.append(dr)
        row_start.append(len(to_idx))

    del states, sidx
    dt = time.monotonic() - t0
    sys.stderr.write(
        f"Built CSR graph: states={n}, edges={len(to_idx)}, max_ch={max_ch}, "
        f"dr in [{min_dr}, {max_dr}] in {dt:.1f}s\n"
    )
    return n, row_start, to_idx, to_ch, to_dr, max_ch, min_dr, max_dr


def find_sub_eigenvector(n, row_start, to_idx, to_ch, to_dr, max_ch, min_dr, max_dr, p_float):
    """Propose a strictly positive integer sub-eigenvector via float power iteration."""
    t0 = time.monotonic()
    a1 = 1.0 - p_float
    q2 = 1.0 - p_float * p_float
    dr_span = max_dr - min_dr + 1
    # Pack (ch, dr) into a single flat table index: code = ch * dr_span + (dr - min_dr).
    fw = [0.0] * ((max_ch + 1) * dr_span)
    for ch in range(max_ch + 1):
        for dr in range(min_dr, max_dr + 1):
            fw[ch * dr_span + (dr - min_dr)] = p_float * (a1 ** ch) * (q2 ** dr)

    # Remap to compact edge-weight codes for fast inner loops.
    ecode = array("B", (to_ch[e] * dr_span + (to_dr[e] - min_dr) for e in range(len(to_idx))))

    v = array("d", [1.0]) * n
    w = array("d", [0.0]) * n
    max_ratio = float("inf")
    for it in range(1, 201):
        mx = 0.0
        for i in range(n):
            acc = 0.0
            for e in range(row_start[i], row_start[i + 1]):
                acc += fw[ecode[e]] * v[to_idx[e]]
            w[i] = acc
            if acc > mx:
                mx = acc
        inv = 1.0 / mx
        if it % 20 == 0:
            rmax = 0.0
            for i in range(n):
                r = w[i] / v[i]
                if r > rmax:
                    rmax = r
            max_ratio = rmax
            sys.stderr.write(f"  power iter {it}: max_ratio={max_ratio:.8f} ({time.monotonic()-t0:.1f}s)\n")
            if max_ratio < 0.99998:
                for i in range(n):
                    v[i] = w[i] * inv
                break
        for i in range(n):
            v[i] = w[i] * inv
    else:
        raise RuntimeError(f"power iteration did not converge to < 1: max_ratio={max_ratio:.8f}")

    scale = 10 ** 10
    y_int = [max(1, int(round(scale * x))) for x in v]
    del v, w
    return y_int, ecode, dr_span


def verify_exact_integer_certificate(n, row_start, to_idx, ecode, dr_span, max_ch, min_dr, max_dr, p_num, q_den, y_int):
    """Verify strictly positive integer y satisfies (M_p y)_i < y_i for all i in exact int arithmetic."""
    t0 = time.monotonic()
    assert len(y_int) == n
    q_minus_p = q_den - p_num
    q2 = q_den * q_den
    q2_minus_p2 = q2 - p_num * p_num
    neg_min_dr = -min_dr if min_dr < 0 else 0
    dr_range = max_dr - min_dr

    # Common integer denominator D so every weight is an exact positive integer:
    #   W[c, dr] / D = (P/Q) * ((Q-P)/Q)^c * ((Q^2-P^2)/Q^2)^dr.
    d_scale = (q_den ** (max_ch + 1)) * (q2 ** max_dr) * (q2_minus_p2 ** neg_min_dr)
    iw = [0] * ((max_ch + 1) * dr_span)
    for ch in range(max_ch + 1):
        base = p_num * (q_minus_p ** ch) * (q_den ** (max_ch - ch))
        for dr in range(min_dr, max_dr + 1):
            exp_num = dr + neg_min_dr
            exp_den = max_dr - dr
            iw[ch * dr_span + (dr - min_dr)] = base * (q2_minus_p2 ** exp_num) * (q2 ** exp_den)
            # Sanity check exact identity against Fraction
            if ch == 0 and dr in (min_dr, 0, max_dr):
                expected = Fraction(p_num, q_den) * (Fraction(q2_minus_p2, q2) ** dr)
                assert Fraction(iw[ch * dr_span + (dr - min_dr)], d_scale) == expected

    # Verify strictly positive integer entries and strict sub-eigenvector inequality.
    best_num = 0
    best_den = 1
    for i in range(n):
        yi = y_int[i]
        assert type(yi) is int and yi > 0
        lhs = 0
        for e in range(row_start[i], row_start[i + 1]):
            lhs += iw[ecode[e]] * y_int[to_idx[e]]
        rhs = d_scale * yi
        if not (lhs < rhs):
            raise AssertionError(f"certificate failed at state {i}: lhs={lhs} >= rhs={rhs}")
        if lhs * best_den > best_num * rhs:
            best_num = lhs
            best_den = rhs

    assert best_num < best_den
    sys.stderr.write(
        f"EXACT INTEGER CHECK PASSED ({time.monotonic()-t0:.1f}s): "
        f"max (M_p y)_i / y_i <= {float(Fraction(best_num, best_den)):.9f} < 1\n"
    )
    return Fraction(best_num, best_den)


def main():
    verify_upper_bound_root()
    n, row_start, to_idx, to_ch, to_dr, max_ch, min_dr, max_dr = build_quotient_graph(K, C_CHORD)
    y_int, ecode, dr_span = find_sub_eigenvector(
        n, row_start, to_idx, to_ch, to_dr, max_ch, min_dr, max_dr, P / Q
    )
    lam = verify_exact_integer_certificate(
        n, row_start, to_idx, ecode, dr_span, max_ch, min_dr, max_dr, P, Q, y_int
    )
    print(f"CERTIFIED: p={P}/{Q} ({P/Q:.6f}), lambda <= {float(lam):.9f} < 1", file=sys.stderr)
    print(json.dumps({"interval": [f"{P}/{Q}", f"{HI_NUM}/{HI_DEN}"]}))


if __name__ == "__main__":
    main()
