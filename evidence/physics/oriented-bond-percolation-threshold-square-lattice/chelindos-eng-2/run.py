#!/usr/bin/env python3
"""Certified enclosure p_c in [3191/5000, 1] for 2D oriented bond percolation.

Lower endpoint (certified here from first principles, p_c >= 3191/5000 = 0.6382):
  On the diagonal lattice {(u, t) in Z^2 : u + t even, t >= 0} with directed
  edges (u, t) -> (u +- 1, t + 1) open independently with probability p, assign
  to each reachable vertex (u_T, T) its lexicographically largest (rightmost)
  open path gamma = (u_0, ..., u_T) from (0, 0).

  Fix depth D >= 1 and track the subset R_t subseteq {u_t + 2, ..., u_t + 2D}
  reachable from gamma using edges strictly to the right of gamma (dropping
  sites at distance > 2D). At each step t -> t+1, gamma must be open, and no
  edge from R_t to u_{t+1} may be open (otherwise gamma is not rightmost).
  Encoding S_t = {j in {1..D} : u_t + 2j in R_t} as a D-bit integer gives a
  2^D x 2^D nonnegative transfer matrix M_D(p) with

      E[|C_T|] <= (M_D(p)^T V)[0] / min_s V[s]   for all T >= 0 and V > 0.

  Therefore, if there exists a strictly positive vector V in Z_{>0}^{2^D} such
  that (M_D(p) V)[s] < V[s] for every s in {0, ..., 2^D - 1}, then
  lambda = max_s (M_D(p) V)[s] / V[s] < 1, so E[|C_T|] -> 0, theta(p) = 0,
  and p_c >= p.

  Because the D output bits at each step are conditionally independent given
  the input state, M_D(p) v factors into D local 2x2 butterflies per step
  direction (O(D * 2^D) work, O(2^D) memory).

Upper endpoint (cited literature bound, not computed here):
  p_c <= 2/3 by Liggett, Ann. Appl. Probab. 5 (1995) 613-636.

Certification (exact int64 integer arithmetic, zero floating point in decision):
  1. Warm-started float64 power iteration from D=10 to D=20 (1,048,576 states)
     proposes a strictly positive candidate vector v (untrusted search phase).
  2. v is rounded to strictly positive exact int64 integers
     V[s] = max(1, round(v[s] * B)) with B = 2^29. Every elementary probability
     is replaced by its exact integer ceiling upper bound at scale B, and every
     butterfly division is replaced by exact integer ceiling division
     (x + B - 1) // B. Explicit runtime assertions verify nonnegativity and
     absence of int64 overflow before every butterfly stage.
  3. The program emits {"interval": ["3191/5000", "1"]} if and only if
     V[s] > 0 and W[s] < V[s] for every s in {0, ..., 2^D - 1}, double-checked
     with exact Python fractions.Fraction arithmetic.

Uses only Python 3.12 standard library and numpy (included in requirements).
"""
import json
import sys
import time
from fractions import Fraction

import numpy as np

P_NUM = 3191
P_DEN = 5000
DEPTH = 20
SCALE_BITS = 29
SCALE = 1 << SCALE_BITS


def ceil_div(num, den):
    """Exact ceiling of num / den for Python integers num >= 0, den > 0."""
    return (num + den - 1) // den


def make_mv_float(D, p):
    """Pre-allocated in-place float64 application of M_D(p) (candidate search only)."""
    q = 1.0 - p
    q1, q2 = q, q * q
    p1, p2 = 1.0 - q1, 1.0 - q2
    pq = p * q
    n = 1 << D
    a = np.empty(n, dtype=np.float64)
    b = np.empty(n, dtype=np.float64)
    t1 = np.empty(n >> 1, dtype=np.float64)
    t2 = np.empty(n >> 1, dtype=np.float64)
    s1 = np.empty(n >> 2, dtype=np.float64)
    s2 = np.empty(n >> 2, dtype=np.float64)

    def mv(v):
        # Branch sigma = -1: u_{t+1} = u_t - 1.
        # Output bit y_k depends on (x_{k-1}, x_k) with x_{-1} = 1; k = 0..D-1.
        np.copyto(a, v)
        a0, a1 = a[0::2], a[1::2]
        w1, w2 = t1, t2
        np.multiply(a0, q1, out=w1)
        np.multiply(a1, p1, out=w2)
        w1 += w2
        a0 *= q2
        a1 *= p2
        a1 += a0
        np.copyto(a0, w1)
        for k in range(1, D):
            bit = 1 << k
            ar = a.reshape(-1, 2, 2, bit >> 1)
            f0, f1 = ar[:, 0, 0, :], ar[:, 1, 0, :]
            ws1 = s1.reshape(f0.shape)
            ws2 = s2.reshape(f0.shape)
            np.multiply(f0, q1, out=ws1)
            np.multiply(f1, p1, out=ws2)
            ws1 += ws2
            np.copyto(f1, ws1)

            g0, g1 = ar[:, 0, 1, :], ar[:, 1, 1, :]
            np.multiply(g0, q1, out=ws1)
            np.multiply(g1, p1, out=ws2)
            ws1 += ws2
            g0 *= q2
            g1 *= p2
            g1 += g0
            np.copyto(g0, ws1)

        # Branch sigma = +1: u_{t+1} = u_t + 1.
        # Output bit y_k depends on (x_k, x_{k+1}) with x_D = 0; k = D-1..0.
        np.copyto(b, v)
        br = b.reshape(2, -1)
        np.multiply(br[0, :], q1, out=w1)
        np.multiply(br[1, :], p1, out=w2)
        w1 += w2
        np.copyto(br[1, :], w1)
        for k in range(D - 2, -1, -1):
            bit = 1 << k
            br = b.reshape(-1, 2, 2, bit)
            f0, f1 = br[:, 0, 0, :], br[:, 0, 1, :]
            ws1 = s1.reshape(f0.shape)
            ws2 = s2.reshape(f0.shape)
            np.multiply(f0, q1, out=ws1)
            np.multiply(f1, p1, out=ws2)
            ws1 += ws2
            np.copyto(f1, ws1)

            g0, g1 = br[:, 1, 0, :], br[:, 1, 1, :]
            np.multiply(g0, q1, out=ws1)
            np.multiply(g1, p1, out=ws2)
            ws1 += ws2
            g0 *= q2
            g1 *= p2
            g1 += g0
            np.copyto(g0, ws1)

        # Combine branches: sigma = -1 has factor p; sigma = +1 has factor p * q^(bit 0).
        a[0::2] *= p
        np.multiply(b[0::2], p, out=w1)
        a[0::2] += w1
        a[1::2] *= p
        np.multiply(b[1::2], pq, out=w1)
        a[1::2] += w1
        return a

    return mv


def mv_int64_upper(D, p_num, p_den, V, B):
    """Exact int64 upper bound W >= M_D(p_num / p_den) @ V.

    All elementary probabilities are rounded UP to multiples of 1/B using exact
    Python arbitrary-precision integer arithmetic, and every division by B is
    exact ceiling division (x + B - 1) // B. Runtime assertions confirm
    nonnegativity and strict absence of int64 overflow at every stage.
    """
    assert V.dtype == np.int64 and int(V.min()) > 0
    q_num = p_den - p_num
    d2 = p_den * p_den
    q_num2 = q_num * q_num
    p2_num = d2 - q_num2  # = 1 - q^2

    pu = ceil_div(p_num * B, p_den)
    qu = ceil_div(q_num * B, p_den)
    q2u = ceil_div(q_num2 * B, d2)
    p2u = ceil_div(p2_num * B, d2)
    pqu = ceil_div(p_num * q_num * B, d2)
    max_mult = max(pu, qu, q2u, p2u, pqu)
    # Guarantee: max_mult * f0 + max_mult * f1 + (B - 1) < 2^62 + B < 2^63 - 1.
    lim = (1 << 61) // max_mult
    assert B - 1 < (1 << 61)

    Pu = np.int64(pu)
    Q1u = np.int64(qu)
    P1u = np.int64(pu)
    Q2u = np.int64(q2u)
    P2u = np.int64(p2u)
    PQu = np.int64(pqu)
    Bn = np.int64(B)
    Bm1 = np.int64(B - 1)

    # Branch sigma = -1: k = 0, 1, ..., D - 1.
    a = V.copy()
    assert int(a.min()) >= 0 and int(a.max()) <= lim
    a0, a1 = a[0::2], a[1::2]
    t = (Q1u * a0 + P1u * a1 + Bm1) // Bn
    a1[:] = (Q2u * a0 + P2u * a1 + Bm1) // Bn
    a0[:] = t
    for k in range(1, D):
        assert int(a.min()) >= 0 and int(a.max()) <= lim
        bit = 1 << k
        ar = a.reshape(-1, 2, 2, bit >> 1)
        f0, f1 = ar[:, 0, 0, :], ar[:, 1, 0, :]
        ar[:, 1, 0, :] = (Q1u * f0 + P1u * f1 + Bm1) // Bn
        g0, g1 = ar[:, 0, 1, :], ar[:, 1, 1, :]
        t = (Q1u * g0 + P1u * g1 + Bm1) // Bn
        g1[:] = (Q2u * g0 + P2u * g1 + Bm1) // Bn
        g0[:] = t
    assert int(a.min()) >= 0 and int(a.max()) <= lim

    # Branch sigma = +1: k = D - 1, ..., 0.
    b = V.copy()
    assert int(b.min()) >= 0 and int(b.max()) <= lim
    br = b.reshape(2, -1)
    br[1, :] = (Q1u * br[0, :] + P1u * br[1, :] + Bm1) // Bn
    for k in range(D - 2, -1, -1):
        assert int(b.min()) >= 0 and int(b.max()) <= lim
        bit = 1 << k
        br = b.reshape(-1, 2, 2, bit)
        f0, f1 = br[:, 0, 0, :], br[:, 0, 1, :]
        br[:, 0, 1, :] = (Q1u * f0 + P1u * f1 + Bm1) // Bn
        g0, g1 = br[:, 1, 0, :], br[:, 1, 1, :]
        t = (Q1u * g0 + P1u * g1 + Bm1) // Bn
        g1[:] = (Q2u * g0 + P2u * g1 + Bm1) // Bn
        g0[:] = t
    assert int(b.min()) >= 0 and int(b.max()) <= lim

    # Final combination across both step directions.
    out = np.empty_like(V)
    out[0::2] = (Pu * a[0::2] + Pu * b[0::2] + Bm1) // Bn
    out[1::2] = (Pu * a[1::2] + PQu * b[1::2] + Bm1) // Bn
    return out


def find_candidate_vector(D_target, p_float):
    """Warm-started float64 power iteration to propose a strictly positive vector."""
    v = np.ones(1 << 10, dtype=np.float64)
    max_iters_map = {
        10: 240, 11: 180, 12: 180, 13: 180, 14: 180,
        15: 180, 16: 180, 17: 200, 18: 220, 19: 240, 20: 320,
    }
    for D in range(10, D_target + 1):
        if D > 10:
            v = np.concatenate([v, v])
        mv = make_mv_float(D, p_float)
        t0 = time.time()
        max_it = max_iters_map[D]
        tol = 1e-5 if D < D_target else 5e-6
        for it in range(1, max_it + 1):
            w = mv(v)
            np.multiply(w, 1.0 / w.max(), out=v)
            if it >= 60 and it % 20 == 0:
                r = mv(v) / v
                lo, hi = float(r.min()), float(r.max())
                if D == D_target:
                    print(f"target D={D:2d} it={it:3d}: ratio in [{lo:.7f}, {hi:.7f}] ({time.time() - t0:.1f}s)", file=sys.stderr, flush=True)
                    if hi < 0.999985:
                        break
                elif hi - lo < tol:
                    break
        if D < D_target:
            r = mv(v) / v
            print(f"warm D={D:2d}: ratio in [{r.min():.7f}, {r.max():.7f}] ({it:3d} it, {time.time() - t0:.1f}s)", file=sys.stderr, flush=True)
    return v


def main():
    t_start = time.time()
    p_float = P_NUM / P_DEN
    print(f"Testing p = {P_NUM}/{P_DEN} ({p_float}) at depth D = {DEPTH} ({1 << DEPTH} states)...", file=sys.stderr, flush=True)

    v = find_candidate_vector(DEPTH, p_float)

    # Convert candidate vector to strictly positive exact int64 integers at scale B = 2^29.
    V = np.maximum(1, np.rint(v * SCALE)).astype(np.int64)
    assert int(V.min()) > 0 and int(V.max()) <= SCALE

    t_ver = time.time()
    W = mv_int64_upper(DEPTH, P_NUM, P_DEN, V, SCALE)
    print(f"Exact int64 verification pass completed in {time.time() - t_ver:.2f}s", file=sys.stderr, flush=True)

    certified = bool(np.all(W < V))
    worst_s = int(np.argmax(W / V))
    worst_num = int(W[worst_s])
    worst_den = int(V[worst_s])
    min_v = int(V.min()) / SCALE
    print(
        f"Exact upper bound max_s (M_D(p) V)[s]/V[s] <= {worst_num / worst_den:.12f} "
        f"(at state {worst_s}, min_s V[s]/B = {min_v:.6f}, certified={certified}, "
        f"total={time.time() - t_start:.1f}s)",
        file=sys.stderr,
        flush=True,
    )

    if certified:
        # Cross-check strict inequality in exact rational arithmetic.
        assert Fraction(worst_num, worst_den) < Fraction(1, 1)
        print(json.dumps({"interval": [f"{P_NUM}/{P_DEN}", "1"]}))
        return 0

    print(json.dumps({"interval": ["0", "1"]}))
    return 1


if __name__ == "__main__":
    sys.exit(main())
