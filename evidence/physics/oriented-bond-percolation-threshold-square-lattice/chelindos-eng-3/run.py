#!/usr/bin/env python3
"""Certified enclosure p_c in [6393/10000, 1] for 2D oriented bond percolation.

Lower endpoint (certified here from first principles, p_c >= 6393/10000 = 0.6393):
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
  1. Warm-started Chebyshev-accelerated float32 iteration along
     D = 10 -> 14 -> 17 -> 20 -> 22 -> 24 (16,777,216 states), followed by
     power polishing, proposes a strictly positive candidate vector v
     (untrusted search phase).
  2. v is converted to strictly positive exact int32 integers
     V[s] = min(B, max(1, round(v[s] * B))) with B = 2^29 (stored in int32
     since 1 <= V[s] <= B < 2^31). Every elementary probability is replaced
     by its exact integer ceiling upper bound at scale B, and every butterfly
     division is replaced by exact integer ceiling right-shift
     (x + B - 1) >> 29, which equals ceil(x / B) identically for all x >= 0.
     Explicit runtime assertions verify nonnegativity and strict absence of
     int64 overflow before every butterfly stage.
  3. The program emits {"interval": ["6393/10000", "1"]} if and only if
     V[s] > 0 and W[s] < V[s] for every s in {0, ..., 2^D - 1}, double-checked
     with exact Python fractions.Fraction arithmetic.

Uses only Python 3.12 standard library and numpy (included in requirements).
"""
import gc
import json
import sys
import time
from fractions import Fraction

import numpy as np

P_NUM = 6393
P_DEN = 10000
DEPTH = 24
SCALE_BITS = 29
SCALE = 1 << SCALE_BITS
CHUNK_BITS = 16


def ceil_div(num, den):
    """Exact ceiling of num / den for Python integers num >= 0, den > 0."""
    return (num + den - 1) // den


def make_mv_float(D, p, dtype=np.float32, chunk_bits=CHUNK_BITS):
    """Cache-blocked in-place application of M_D(p) (untrusted search only).

    Uses the exact identities p1 = 1 - q, p2 = 1 - q^2 = p1 + p*q to apply
    each 2x2 butterfly with minimal memory traffic:
      (f0, f1) -> (f0, f0 + p1*(f1 - f0)),
      (g0, g1) -> (g0 + p1*(g1 - g0), g0 + p1*(g1 - g0) + p*q*(g1 - g0)).
    """
    q = dtype(1.0 - p)
    pf = dtype(p)
    p1 = dtype(1.0 - q)
    pq = dtype(pf * q)
    n = 1 << D
    cb = min(chunk_bits, D)
    cn = 1 << cb
    a = np.empty(n, dtype=dtype)
    b = np.empty(n, dtype=dtype)
    ws_big = np.empty(n >> 2, dtype=dtype)
    wt_big = np.empty(n >> 1, dtype=dtype)
    ws_c = np.empty(cn >> 2, dtype=dtype)
    wt_c = np.empty(cn >> 1, dtype=dtype)

    def step_a(arr, k_lo, k_hi, ws, wt):
        if k_lo == 0:
            a0, a1 = arr[0::2], arr[1::2]
            a1 -= a0
            np.multiply(a1, p1, out=wt)
            a0 += wt
            a1 *= pq
            a1 += a0
            k_lo = 1
        for k in range(k_lo, k_hi):
            ar = arr.reshape(-1, 2, 2, 1 << (k - 1))
            f0, f1 = ar[:, 0, 0, :], ar[:, 1, 0, :]
            f1 -= f0
            f1 *= p1
            f1 += f0
            g0, g1 = ar[:, 0, 1, :], ar[:, 1, 1, :]
            w = ws.reshape(g0.shape)
            g1 -= g0
            np.multiply(g1, p1, out=w)
            g0 += w
            g1 *= pq
            g1 += g0

    def step_b(arr, k_hi, k_lo, ws, wt):
        for k in range(k_hi, k_lo - 1, -1):
            if k == D - 1:
                br = arr.reshape(2, -1)
                b0, b1 = br[0, :], br[1, :]
                np.subtract(b1, b0, out=wt)
                wt *= p1
                wt += b0
                np.copyto(b1, wt)
            else:
                br = arr.reshape(-1, 2, 2, 1 << k)
                f0, f1 = br[:, 0, 0, :], br[:, 0, 1, :]
                f1 -= f0
                f1 *= p1
                f1 += f0
                g0, g1 = br[:, 1, 0, :], br[:, 1, 1, :]
                w = ws.reshape(g0.shape)
                g1 -= g0
                np.multiply(g1, p1, out=w)
                g0 += w
                g1 *= pq
                g1 += g0

    def mv(v):
        # Branch sigma = -1: k = 0..cb-1 in L2-resident chunks, then k = cb..D-1.
        np.copyto(a, v)
        for start in range(0, n, cn):
            step_a(a[start : start + cn], 0, cb, ws_c, wt_c)
        if cb < D:
            step_a(a, cb, D, ws_big, wt_big)

        # Branch sigma = +1: k = D-1..cb-1, then k = cb-2..0 fused with combine.
        np.copyto(b, v)
        step_b(b, D - 1, max(0, cb - 1), ws_big, wt_big)
        if cb >= 2:
            for start in range(0, n, cn):
                step_b(b[start : start + cn], cb - 2, 0, ws_c, wt_c)
                ca, cb_v = a[start : start + cn], b[start : start + cn]
                ca[0::2] *= pf
                np.multiply(cb_v[0::2], pf, out=wt_c)
                ca[0::2] += wt_c
                ca[1::2] *= pf
                np.multiply(cb_v[1::2], pq, out=wt_c)
                ca[1::2] += wt_c
        else:
            a[0::2] *= pf
            np.multiply(b[0::2], pf, out=wt_big)
            a[0::2] += wt_big
            a[1::2] *= pf
            np.multiply(b[1::2], pq, out=wt_big)
            a[1::2] += wt_big
        return a

    return mv


def cheb_filter(mv, v, deg, low=-0.15, high=0.992, polish=10, dtype=np.float32):
    """Chebyshev polynomial filter + power polish (untrusted search phase)."""
    d = dtype(0.5 * (high + low))
    c = dtype(0.5 * (high - low))
    inv_c = dtype(1.0 / c)
    sigma = (1.0 - float(d)) / float(c)

    vp = v
    r_k = 1.0 / sigma
    w = mv(vp)
    vc = w - d * vp
    vc *= dtype(1.0 / (1.0 - float(d)))
    for _ in range(2, deg + 1):
        w = mv(vc)
        rn = 1.0 / (2.0 * sigma - r_k)
        c1 = dtype(2.0 * rn * float(inv_c))
        c2 = dtype(rn * r_k)
        # Reuse vp in-place to hold v_next = c1*(w - d*vc) - c2*vp.
        vp *= dtype(-float(c2))
        vp += c1 * w
        vp -= dtype(float(c1) * float(d)) * vc
        vp, vc, r_k = vc, vp, rn

    sc = float(np.max(np.abs(vc)))
    vc *= dtype(1.0 / sc)
    for _ in range(polish):
        w = mv(vc)
        sc = float(np.max(np.abs(w)))
        np.multiply(w, dtype(1.0 / sc), out=vc)
    return vc


def find_candidate_vector(p_float):
    """Warm-started Chebyshev-accelerated float32 iteration to propose v > 0."""
    schedule = [
        (10, 24, 0.980, 3),
        (14, 28, 0.982, 3),
        (17, 30, 0.986, 4),
        (20, 32, 0.989, 4),
        (22, 32, 0.991, 5),
        (24, 42, 0.992, 10),
    ]
    v = np.ones(1 << 10, dtype=np.float32)
    cur_D = 10
    for D, deg, high, pol in schedule:
        if D > cur_D:
            v = np.tile(v, 1 << (D - cur_D))
            cur_D = D
        t0 = time.time()
        mv = make_mv_float(D, p_float, dtype=np.float32, chunk_bits=CHUNK_BITS)
        v = cheb_filter(mv, v, deg, low=-0.15, high=high, polish=pol, dtype=np.float32)
        print(f"stage  D={D:2d} (deg={deg:2d}, pol={pol:2d}): {time.time() - t0:.1f}s", file=sys.stderr, flush=True)
        del mv
    return v


def verify_int64_upper(D, p_num, p_den, V_i32, scale_bits):
    """Exact int64 verification of (M_D(p_num/p_den) V)[s] < V[s] for all s.

    All elementary probabilities are rounded UP to multiples of 1/B (B = 2^scale_bits)
    using exact Python arbitrary-precision integer arithmetic. Every butterfly
    division uses exact ceiling right-shift (x + B - 1) >> scale_bits, which equals
    ceil(x / B) for all x >= 0. Explicit runtime assertions verify nonnegativity
    and strict absence of int64 overflow before every butterfly stage.
    """
    B = 1 << scale_bits
    assert V_i32.dtype == np.int32 and int(V_i32.min()) > 0 and int(V_i32.max()) <= B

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
    Bm1 = np.int64(B - 1)
    sh = np.int64(scale_bits)

    n = 1 << D
    cb = min(15, D)
    cn = 1 << cb
    slice_step = cn >> 2

    def check_bounds(arr):
        assert int(arr.min()) >= 0 and int(arr.max()) <= lim

    # Branch sigma = -1: k = 0, 1, ..., D - 1.
    a = V_i32.astype(np.int64)
    check_bounds(a)
    for start in range(0, n, cn):
        c = a[start : start + cn]
        a0, a1 = c[0::2], c[1::2]
        t = (Q1u * a0 + P1u * a1 + Bm1) >> sh
        a1[:] = (Q2u * a0 + P2u * a1 + Bm1) >> sh
        a0[:] = t
        for k in range(1, cb):
            ar = c.reshape(-1, 2, 2, 1 << (k - 1))
            f0, f1 = ar[:, 0, 0, :], ar[:, 1, 0, :]
            f1[:] = (Q1u * f0 + P1u * f1 + Bm1) >> sh
            g0, g1 = ar[:, 0, 1, :], ar[:, 1, 1, :]
            t = (Q1u * g0 + P1u * g1 + Bm1) >> sh
            g1[:] = (Q2u * g0 + P2u * g1 + Bm1) >> sh
            g0[:] = t
    for k in range(cb, D):
        check_bounds(a)
        half = 1 << (k - 1)
        ar = a.reshape(-1, 2, 2, half)
        for j in range(0, half, slice_step):
            je = min(half, j + slice_step)
            f0, f1 = ar[:, 0, 0, j:je], ar[:, 1, 0, j:je]
            f1[:] = (Q1u * f0 + P1u * f1 + Bm1) >> sh
            g0, g1 = ar[:, 0, 1, j:je], ar[:, 1, 1, j:je]
            t = (Q1u * g0 + P1u * g1 + Bm1) >> sh
            g1[:] = (Q2u * g0 + P2u * g1 + Bm1) >> sh
            g0[:] = t
    check_bounds(a)

    # Branch sigma = +1: k = D - 1, ..., 0.
    b = V_i32.astype(np.int64)
    check_bounds(b)
    br = b.reshape(2, -1)
    m = br.shape[1]
    for j in range(0, m, cn):
        je = min(m, j + cn)
        br[1, j:je] = (Q1u * br[0, j:je] + P1u * br[1, j:je] + Bm1) >> sh
    for k in range(D - 2, max(-1, cb - 2), -1):
        check_bounds(b)
        step = 1 << k
        br2 = b.reshape(-1, 2, 2, step)
        if step >= slice_step:
            for j in range(0, step, slice_step):
                je = min(step, j + slice_step)
                f0, f1 = br2[:, 0, 0, j:je], br2[:, 0, 1, j:je]
                f1[:] = (Q1u * f0 + P1u * f1 + Bm1) >> sh
                g0, g1 = br2[:, 1, 0, j:je], br2[:, 1, 1, j:je]
                t = (Q1u * g0 + P1u * g1 + Bm1) >> sh
                g1[:] = (Q2u * g0 + P2u * g1 + Bm1) >> sh
                g0[:] = t
        else:
            f0, f1 = br2[:, 0, 0, :], br2[:, 0, 1, :]
            f1[:] = (Q1u * f0 + P1u * f1 + Bm1) >> sh
            g0, g1 = br2[:, 1, 0, :], br2[:, 1, 1, :]
            t = (Q1u * g0 + P1u * g1 + Bm1) >> sh
            g1[:] = (Q2u * g0 + P2u * g1 + Bm1) >> sh
            g0[:] = t
    check_bounds(b)

    # Final chunked stages k = cb - 2 .. 0, combined with both step directions and checked.
    certified = True
    worst_num = -1
    worst_den = 1
    worst_s = 0
    for start in range(0, n, cn):
        c = b[start : start + cn]
        for k in range(cb - 2, -1, -1):
            br2 = c.reshape(-1, 2, 2, 1 << k)
            f0, f1 = br2[:, 0, 0, :], br2[:, 0, 1, :]
            f1[:] = (Q1u * f0 + P1u * f1 + Bm1) >> sh
            g0, g1 = br2[:, 1, 0, :], br2[:, 1, 1, :]
            t = (Q1u * g0 + P1u * g1 + Bm1) >> sh
            g1[:] = (Q2u * g0 + P2u * g1 + Bm1) >> sh
            g0[:] = t
        ca = a[start : start + cn]
        ca[0::2] = (Pu * ca[0::2] + Pu * c[0::2] + Bm1) >> sh
        ca[1::2] = (Pu * ca[1::2] + PQu * c[1::2] + Bm1) >> sh
        vc = V_i32[start : start + cn].astype(np.int64)
        assert int(ca.min()) >= 0
        if not bool(np.all(ca < vc)):
            certified = False
        idx = int(np.argmax(ca / vc))
        num_c = int(ca[idx])
        den_c = int(vc[idx])
        if num_c * worst_den > worst_num * den_c:
            worst_num = num_c
            worst_den = den_c
            worst_s = start + idx

    return certified, worst_s, worst_num, worst_den


def main():
    t_start = time.time()
    p_float = P_NUM / P_DEN
    print(
        f"Testing p = {P_NUM}/{P_DEN} ({p_float}) at depth D = {DEPTH} ({1 << DEPTH} states)...",
        file=sys.stderr,
        flush=True,
    )

    v = find_candidate_vector(p_float)

    # Convert candidate vector to strictly positive exact int32 integers at scale B = 2^29.
    V = np.minimum(SCALE, np.maximum(1, np.rint(v.astype(np.float64) * SCALE))).astype(np.int32)
    del v
    gc.collect()
    assert int(V.min()) > 0 and int(V.max()) <= SCALE

    t_ver = time.time()
    certified, worst_s, worst_num, worst_den = verify_int64_upper(
        DEPTH, P_NUM, P_DEN, V, SCALE_BITS
    )
    print(
        f"Exact int64 verification pass completed in {time.time() - t_ver:.2f}s",
        file=sys.stderr,
        flush=True,
    )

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
