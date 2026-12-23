#!/usr/bin/env python3
"""Certified lower bound on the bond percolation threshold of the simple cubic lattice Z^3.

Outputs an exact rational interval ["lo", "hi"] containing p_c^{bond}(Z^3).

Lower bound (proved from scratch and certified in exact integer arithmetic):
  p_c^{bond}(Z^3) >= 561/2500 = 0.2244
  (strictly improving the 0.2113 baseline by +0.0131, the unreviewed 0.22251
  benchmark by +0.00189, and our earlier K=10 bound 0.22196 by +0.00244).

Method: Shortest open path transfer matrix on Z^3 using a globally defined
strict total order on step sequences whose local step ranking at index t >= 3
depends cyclically on the axis of step d_{t-2}:
  (ax(d_{t-2}) + 1) mod 3 < (ax(d_{t-2}) + 2) mod 3 < ax(d_{t-2})
(with +e_i < -e_i within each axis, and a fixed order for t <= 2).
Because this rule is strictly invariant under the 24-element symmetry group
Z_2^3 x C_3 (sign flips times cyclic axis rotations), the memory K = 11 state
space quotients to 1,762,293 canonical length-11 SAWs (8,355,805 transitions).

At each transition (window v_0..v_12, b = 12), we combine:
  1) Short chords {v_j, v_b} of odd gap 3 <= b - j <= C = 9, each closed with
     probability (1 - p);
  2) Exact star-partition conditional probabilities on external vertices u not on
     the path: partitioning S(gamma) = bigsqcup_{u not in gamma} S_u(gamma) groups
     all even-gap detours (gaps 2, 4, 6, ... up to W = 6, capped at m <= 3
     earlier neighbors) into pairwise disjoint vertex stars, yielding exact
     telescoping ratios r(m, e, de) = F_p(m+1, e+de) / F_p(m, e) where
       F_p(m, e) = (1-p)^m + m p (1-p)^{m-1} + e p^2 (1-p)^{m-2};
  3) Exact/conservative refunds for any star charge at b_0 in [b - C, b - 1]
     (odd) whose midpoint u is discovered to be v_b;
  4) Exact integer certification that r(m, e, de) >= sqrt(1 - p) for every
     active (m, e, de) with 1 <= m <= 3, ensuring that unrefunded charges on
     internal vertices (long chords in C_{>C}(gamma)) are bounded above by
     (1 - p)^{|C_{>C}(gamma)|}.

Every transition weight is rounded UP to an exact integer numerator over
D_WEIGHT = 10^12 (checked against fractions.Fraction), and a strictly positive
integer vector y > 0 is certified in exact arbitrary-precision Python integer
arithmetic to satisfy:
  sum_{(j, eid) in out(i)} W[eid] * y[j] < D_WEIGHT * y[i]   for all states i.

Upper bound (cited from the literature, verified by exact integer cubic check):
  p_c^{bond}(Z^3) <= 2*sin(pi/18) < 868241/2500000 = 0.3472964
  (Yu and Wierman, J. Appl. Probab. 58, 2021; Gomes, Pereira and Sanchis,
  arXiv:2106.10388).
"""

from array import array
from fractions import Fraction
import json
import sys
import time

# Memory K = 11 (window vertices v_0..v_12, b = K + 1 = 12).
# Odd chord cutoff C = 9 (gaps 3, 5, 7, 9).
# Star-partition lookback window W = 6 (even gaps 2, 4, 6), capped at m <= 3 earlier neighbors.
K = 11
C_CHORD = 9
W_STAR = 6
M_CAP = 3

# Candidate certified lower bound: p = P / Q = 561 / 2500 = 0.2244.
P = 561
Q = 2500

# Upper bound: p_c^{bond}(Z^3) <= 2*sin(pi/18) < 868241 / 2500000 = 0.3472964.
HI_NUM = 868241
HI_DEN = 2500000

# Exact common integer denominator for rounded-up transition weights.
D_WEIGHT = 10 ** 12

# Directions ordered by axis: +x, +y, +z, -x, -y, -z.
DIRS = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 0), (0, -1, 0), (0, 0, -1))
AX = (0, 1, 2, 0, 1, 2)


def verify_upper_bound_root():
    """Certify 2*sin(pi/18) < HI_NUM / HI_DEN using f(x) = x^3 - 3x + 1."""
    assert 0 < HI_NUM < HI_DEN
    val = HI_NUM ** 3 - 3 * HI_NUM * (HI_DEN ** 2) + HI_DEN ** 3
    assert val < 0, f"upper bound check failed: f(hi) numerator = {val}"


def canon_z2_c3(code, length):
    """Canonicalize a bit-packed length-`length` walk (3 bits/step) under Z_2^3 x C_3.

    First rotate axes cyclically so step 0 lies on axis 0 (eliminating C_3), then
    flip each axis sign so its first occurrence in the walk is positive (eliminating Z_2^3).
    """
    d0 = code & 7
    rot = d0 if d0 < 3 else d0 - 3
    flip = 0
    seen = 0
    res = 0
    c = code
    shift = 0
    for _ in range(length):
        d = c & 7
        c >>= 3
        a = (d if d < 3 else d - 3) - rot
        if a < 0:
            a += 3
        sgn = 1 if d >= 3 else 0
        bit = 1 << a
        if not (seen & bit):
            seen |= bit
            if sgn:
                flip |= bit
        if flip & bit:
            sgn ^= 1
        res |= (a + (3 if sgn else 0)) << shift
        shift += 3
    return res


def corner_forbidden(ste, idx):
    """Return True iff the gap-2 corner ending at vertex index `idx` is lex-forbidden.

    Uses the cyclic local axis order determined by step d_{idx-2} = ste[idx-3]:
      (ap + 1) mod 3 < (ap + 2) mod 3 < ap,  where ap = AX[ste[idx-3]].
    Requires idx >= 3.
    """
    ap = AX[ste[idx - 3]]
    a1 = AX[ste[idx - 2]]
    a2 = AX[ste[idx - 1]]
    if a1 == a2:
        return False
    return ((a2 - ap - 1) % 3) < ((a1 - ap - 1) % 3)


def exact_star_ratio(p_num, q_den, m, e_cnt, de):
    """Exact rational star-partition transition ratio r(m, e_cnt, de) as a Fraction."""
    q = q_den - p_num
    num = q * (q * q + (m + 1) * p_num * q + (e_cnt + de) * p_num * p_num)
    den = q_den * (q * q + m * p_num * q + e_cnt * p_num * p_num)
    return Fraction(num, den)


def build_quotient_graph(k_mem, c_chord, w_star, m_cap):
    """Build the Z_2^3 x C_3-reduced memory-K transition graph with compact CSR arrays."""
    t0 = time.monotonic()
    b = k_mem + 1
    assert b - c_chord >= 3, "need b - c_chord >= 3 so cyclic corner checks stay inside window"
    assert w_star == 6 and m_cap == 3 and k_mem == 11 and c_chord == 9

    # Enumerate canonical length-K SAWs packed in 3*K bits (step 0 in lowest 3 bits).
    states = [0]
    dirs = DIRS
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
                    nxt.add(canon_z2_c3(code | (d << sh_new), length))
        states = sorted(nxt)

    n = len(states)
    sidx = {s: i for i, s in enumerate(states)}
    sys.stderr.write(
        f"Enumerated {n} canonical Z_2^3 x C_3 states (K={k_mem}) in {time.monotonic()-t0:.1f}s\n"
    )

    key_to_id = {}
    id_to_key = []
    row_start = array("I", [0])
    to_idx = array("I")
    to_eid = array("H")

    sh_last = 3 * (k_mem - 1)
    c_stop = b - c_chord - 1  # = 2, so odd j in {3, 5, 7, 9}
    lo_j = b - w_star         # = 6, so even j in {6, 8, 10}

    pts = [(0, 0, 0)] * (b + 1)
    ste = [0] * b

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
            for j in range(b - 3, c_stop, -2):
                ux, uy, uz = pts[j]
                if abs(nx - ux) + abs(ny - uy) + abs(nz - uz) == 1:
                    ch += 1

            # 2) Star-partition charges at step b for candidate external vertices u not in pts[0..b].
            u_map = None
            for j in range(b - 2, lo_j - 1, -2):
                px, py, pz = pts[j]
                ddx = nx - px
                ddy = ny - py
                ddz = nz - pz
                if abs(ddx) + abs(ddy) + abs(ddz) == 2:
                    if u_map is None:
                        u_map = {}
                    if abs(ddx) == 2:
                        cn = ((px + ddx // 2, py, pz),)
                    elif abs(ddy) == 2:
                        cn = ((px, py + ddy // 2, pz),)
                    elif abs(ddz) == 2:
                        cn = ((px, py, pz + ddz // 2),)
                    elif ddx != 0 and ddy != 0:
                        cn = ((px + ddx, py, pz), (px, py + ddy, pz))
                    elif ddx != 0 and ddz != 0:
                        cn = ((px + ddx, py, pz), (px, py, pz + ddz))
                    else:
                        cn = ((px, py + ddy, pz), (px, py, pz + ddz))
                    for u in cn:
                        lst = u_map.get(u)
                        if lst is None:
                            u_map[u] = [j]
                        else:
                            lst.append(j)

            p_map = {}
            if u_map is not None:
                for u, jlist in u_map.items():
                    if u in seen:
                        continue
                    jlist.reverse()
                    if len(jlist) > m_cap:
                        jlist = jlist[-m_cap:]
                    de = 0
                    if jlist[-1] == b - 2 and not corner_forbidden(ste, b):
                        de = 1
                    m = len(jlist)
                    if m == 1 and de == 1:
                        continue
                    e_cnt = 0
                    for ii in range(m - 1):
                        jp = jlist[ii + 1]
                        if jp == jlist[ii] + 2 and not corner_forbidden(ste, jp):
                            e_cnt += 1
                    t = (m, e_cnt, de)
                    p_map[t] = p_map.get(t, 0) + 1

            # 3) Exact/conservative refund for any earlier star charge at odd b_0 in [b - C_CHORD, b - 1]
            #    that used u = v_b (now discovered to lie on gamma, forming a path edge when b_0 = b - 1
            #    or a short chord in C_CHORD(gamma) when b_0 <= b - 3).
            for b0 in range(b - 1, c_stop, -2):
                pb0 = pts[b0]
                if abs(nx - pb0[0]) + abs(ny - pb0[1]) + abs(nz - pb0[2]) != 1:
                    continue
                lo0 = max(0, b0 - w_star)
                j0 = []
                for j in range(b0 - 2, lo0 - 1, -2):
                    px, py, pz = pts[j]
                    if abs(nx - px) + abs(ny - py) + abs(nz - pz) == 1:
                        j0.append(j)
                if b0 - w_star >= 0:
                    # Full lookback [b0 - 6, b0 - 2] and cyclic corner indices are inside [0..b].
                    if not j0:
                        continue
                    j0.reverse()
                    if len(j0) > m_cap:
                        j0 = j0[-m_cap:]
                    de = 0
                    if j0[-1] == b0 - 2 and not corner_forbidden(ste, b0):
                        de = 1
                    m = len(j0)
                    if m == 1 and de == 1:
                        continue
                    e_cnt = 0
                    for ii in range(m - 1):
                        jp = j0[ii + 1]
                        if jp == j0[ii] + 2 and not corner_forbidden(ste, jp):
                            e_cnt += 1
                    t = (m, e_cnt, de)
                    p_map[t] = p_map.get(t, 0) - 1
                else:
                    # b0 is 5 (miss=1, unknown slot -1) or 3 (miss=2, unknown slots -3, -1).
                    # In both cases b0 >= 3, so de at b0 is exact whenever b0 - 2 is in j0.
                    de = 0
                    if j0 and j0[0] == b0 - 2 and not corner_forbidden(ste, b0):
                        de = 1
                    if b0 == 5:
                        if not j0:
                            t = (1, 0, 0)
                        elif len(j0) == 1:
                            if j0[0] == 3:
                                t = (2, 0, de)
                            else:
                                # j0 = [1]: pair (-1, 1) could be non-lex, de is 0 since 1 != 3.
                                t = (2, 1, 0)
                        else:
                            # j0 = [3, 1]: (-1, 1) could be non-lex; (1, 3) is exact since 3 >= 3.
                            e_known = 1 if not corner_forbidden(ste, 3) else 0
                            t = (3, e_known + 1, de)
                    else:
                        # b0 == 3: known slots {1}, unknown slots {-3, -1}.
                        # Conservative minimum ratio at m_cons = min(3, len(j0) + 2).
                        m_cons = min(m_cap, len(j0) + 2)
                        t = (m_cons, m_cons - 1, 0)
                    p_map[t] = p_map.get(t, 0) - 1

            clean = tuple(sorted((k, v) for k, v in p_map.items() if v != 0))
            key = (ch, clean)
            eid = key_to_id.get(key)
            if eid is None:
                eid = len(id_to_key)
                key_to_id[key] = eid
                id_to_key.append(key)
            to_idx.append(sidx[canon_z2_c3(sh | (d << sh_last), k_mem)])
            to_eid.append(eid)
        row_start.append(len(to_idx))

    del states, sidx
    dt = time.monotonic() - t0
    sys.stderr.write(
        f"Built CSR graph: states={n}, edges={len(to_idx)}, unique_weights={len(id_to_key)} in {dt:.1f}s\n"
    )
    return n, row_start, to_idx, to_eid, id_to_key


def build_exact_weights(id_to_key, p_num, q_den, d_weight):
    """Build exact integer upper-bound weights iw[eid] / d_weight >= exact_weight(eid)."""
    # 1) Verify the exact internal-vertex long-chord inequality:
    #    r(m, e, de) >= sqrt(1 - p)  for all 1 <= m <= M_CAP, 0 <= e < m, de in {0, 1}.
    q = q_den - p_num
    ratio_map = {}
    for m in range(1, M_CAP + 1):
        for e_cnt in range(m):
            for de in (0, 1):
                r = exact_star_ratio(p_num, q_den, m, e_cnt, de)
                assert r * r * q_den >= q, f"internal-vertex bound failed at {(m, e_cnt, de)}: r={r}"
                assert Fraction(0) < r <= Fraction(1)
                ratio_map[(m, e_cnt, de)] = r

    # 2) Compute exact rational weight for each unique edge key and round UP over d_weight.
    p_frac = Fraction(p_num, q_den)
    q_frac = Fraction(q, q_den)
    iw = [0] * len(id_to_key)
    fw = [0.0] * len(id_to_key)
    for eid, (ch, clean) in enumerate(id_to_key):
        w = p_frac * (q_frac ** ch)
        for t, cnt in clean:
            r = ratio_map[t]
            if cnt > 0:
                w *= r ** cnt
            else:
                w /= r ** (-cnt)
        num_up = (w.numerator * d_weight + w.denominator - 1) // w.denominator
        assert num_up > 0
        assert num_up * w.denominator >= w.numerator * d_weight
        iw[eid] = num_up
        fw[eid] = num_up / d_weight
    return iw, fw


def find_sub_eigenvector(n, row_start, to_idx, to_eid, fw):
    """Propose a strictly positive integer sub-eigenvector via float power iteration."""
    t0 = time.monotonic()
    v = array("d", [1.0]) * n
    w = array("d", [0.0]) * n
    max_ratio = float("inf")
    for it in range(1, 121):
        mx = 0.0
        for i in range(n):
            acc = 0.0
            for e in range(row_start[i], row_start[i + 1]):
                acc += fw[to_eid[e]] * v[to_idx[e]]
            w[i] = acc
            if acc > mx:
                mx = acc
        inv = 1.0 / mx
        if it >= 20 and it % 10 == 0:
            rmax = 0.0
            for i in range(n):
                vi = v[i]
                if vi > 0.0 and row_start[i] < row_start[i + 1]:
                    r = w[i] / vi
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
    return y_int


def verify_exact_integer_certificate(n, row_start, to_idx, to_eid, iw, d_weight, y_int):
    """Verify strictly positive integer y satisfies sum_e iw[e] * y[j] < d_weight * y[i] for all i."""
    t0 = time.monotonic()
    assert len(y_int) == n
    best_num = 0
    best_den = 1
    for i in range(n):
        yi = y_int[i]
        assert type(yi) is int and yi > 0
        lhs = 0
        for e in range(row_start[i], row_start[i + 1]):
            lhs += iw[to_eid[e]] * y_int[to_idx[e]]
        rhs = d_weight * yi
        if not (lhs < rhs):
            raise AssertionError(f"certificate failed at state {i}: lhs={lhs} >= rhs={rhs}")
        if lhs * best_den > best_num * rhs:
            best_num = lhs
            best_den = rhs

    assert best_num < best_den
    lam = Fraction(best_num, best_den)
    sys.stderr.write(
        f"EXACT INTEGER CHECK PASSED ({time.monotonic()-t0:.1f}s): "
        f"max (M_p y)_i / y_i <= {float(lam):.9f} < 1\n"
    )
    return lam


def main():
    verify_upper_bound_root()
    n, row_start, to_idx, to_eid, id_to_key = build_quotient_graph(K, C_CHORD, W_STAR, M_CAP)
    iw, fw = build_exact_weights(id_to_key, P, Q, D_WEIGHT)
    y_int = find_sub_eigenvector(n, row_start, to_idx, to_eid, fw)
    lam = verify_exact_integer_certificate(n, row_start, to_idx, to_eid, iw, D_WEIGHT, y_int)
    print(f"CERTIFIED: p={P}/{Q} ({P/Q:.6f}), lambda <= {float(lam):.9f} < 1", file=sys.stderr)
    print(json.dumps({"interval": [f"{P}/{Q}", f"{HI_NUM}/{HI_DEN}"]}))


if __name__ == "__main__":
    main()
