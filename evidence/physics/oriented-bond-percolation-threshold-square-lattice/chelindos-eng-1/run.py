#!/usr/bin/env python3
"""Certified lower bound p_c >= 637/1000 for 2D oriented bond percolation.

Method (self-contained proof in README.md):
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

      E[|C_T|] <= (M_D(p)^T 1)(0)   for all T >= 0.

  Therefore, if there exists a strictly positive vector V in Z_{>0}^{2^D} and
  a rational lambda < 1 such that (M_D(p) V)[s] <= lambda * V[s] for every s,
  then E[|C_T|] <= (V[0] / min V) * lambda^T -> 0, so theta(p) = 0 and p_c >= p.

  Because the D output bits at each step are conditionally independent given
  the input state, M_D(p) v factors into D local 2x2 butterflies per step
  direction (O(D * 2^D) work, O(2^D) memory).

Certification (exact integer arithmetic, zero floating point in the decision):
  1. Floating-point power iteration (warm-started from D=10 up to D=17) finds a
     candidate positive vector v.
  2. v is rounded to strictly positive integers V[s] = max(1, round(v[s] * B))
     with B = 2^80. Every elementary probability is replaced by an exact integer
     ceiling upper bound at scale B, and every butterfly division is replaced by
     exact integer ceiling division (x + B - 1) // B. Because all entries and
     weights are nonnegative, the resulting integer vector W satisfies
     W[s] >= (M_D(p) V)[s] rigorously for every s in {0..2^D - 1}.
  3. The program emits {"interval": ["637/1000", "1"]} if and only if V[s] > 0
     and W[s] < V[s] for every s.

Pure Python 3.12 standard library only (no external packages, no network).
"""
import json
import sys
import time
from fractions import Fraction

P_NUM = 637
P_DEN = 1000
DEPTH = 17
SCALE_BITS = 80
SCALE = 1 << SCALE_BITS


def ceil_div(num, den):
    """Exact ceiling of num / den for integers num >= 0, den > 0."""
    return (num + den - 1) // den


def mv_float(D, p, v):
    """Unverified floating-point application of M_D(p) to v (for candidate search)."""
    q = 1.0 - p
    q1 = q
    q2 = q * q
    p1 = 1.0 - q1
    p2 = 1.0 - q2
    n = 1 << D

    # Branch sigma = -1: u_{t+1} = u_t - 1.
    # Output bit y_k depends on input bits (x_{k-1}, x_k) with x_{-1} = 1.
    # Integrate out y_0, y_1, ..., y_{D-1} in increasing order of k.
    a = v[:]
    for m in range(0, n, 2):
        f0 = a[m]
        f1 = a[m + 1]
        a[m] = q1 * f0 + p1 * f1
        a[m + 1] = q2 * f0 + p2 * f1
    for k in range(1, D):
        bit = 1 << k
        prev = bit >> 1
        step = bit << 1
        for base in range(0, n, step):
            for m in range(base, base + prev):
                f0 = a[m]
                f1 = a[m + bit]
                a[m + bit] = q1 * f0 + p1 * f1
            for m in range(base + prev, base + bit):
                f0 = a[m]
                f1 = a[m + bit]
                a[m] = q1 * f0 + p1 * f1
                a[m + bit] = q2 * f0 + p2 * f1

    # Branch sigma = +1: u_{t+1} = u_t + 1.
    # Output bit y_k depends on input bits (x_k, x_{k+1}) with x_D = 0.
    # Integrate out y_{D-1}, ..., y_0 in decreasing order of k.
    b = v[:]
    bit = 1 << (D - 1)
    for m in range(bit):
        f0 = b[m]
        f1 = b[m + bit]
        b[m + bit] = q1 * f0 + p1 * f1
    for k in range(D - 2, -1, -1):
        bit = 1 << k
        nxt = bit << 1
        step = nxt << 1
        for base in range(0, n, step):
            for m in range(base, base + bit):
                f0 = b[m]
                f1 = b[m + bit]
                b[m + bit] = q1 * f0 + p1 * f1
            for m in range(base + nxt, base + nxt + bit):
                f0 = b[m]
                f1 = b[m + bit]
                b[m] = q1 * f0 + p1 * f1
                b[m + bit] = q2 * f0 + p2 * f1

    # Combine branches: sigma = -1 has factor p; sigma = +1 has factor p * q^(bit 0).
    pq = p * q
    out = [0.0] * n
    for s in range(0, n, 2):
        out[s] = p * a[s] + p * b[s]
        out[s + 1] = p * a[s + 1] + pq * b[s + 1]
    return out


def mv_int_upper(D, p_num, p_den, V, B):
    """Exact integer upper bound W >= M_D(p_num / p_den) @ V.

    All elementary probabilities are rounded UP to multiples of 1/B, and every
    division by B is rounded UP via ceiling division. Since V[s] >= 0 and all
    matrix entries are nonnegative, W[s] >= (M_D(p) V)[s] holds rigorously for
    every state s in {0, ..., 2^D - 1}.
    """
    q_num = p_den - p_num
    p_den2 = p_den * p_den
    q_num2 = q_num * q_num
    p2_num = p_den2 - q_num2  # = 2*p*q + p^2 = 1 - q^2

    # Rigorous integer upper bounds at scale B (i.e. x <= Xu / B).
    Pu = ceil_div(p_num * B, p_den)
    Qu = ceil_div(q_num * B, p_den)
    Q1u = Qu
    P1u = Pu
    Q2u = ceil_div(q_num2 * B, p_den2)
    P2u = ceil_div(p2_num * B, p_den2)
    PQu = ceil_div(p_num * q_num * B, p_den2)
    Bm1 = B - 1
    n = 1 << D

    # Branch sigma = -1: k = 0, 1, ..., D - 1.
    a = V[:]
    for m in range(0, n, 2):
        f0 = a[m]
        f1 = a[m + 1]
        a[m] = (Q1u * f0 + P1u * f1 + Bm1) // B
        a[m + 1] = (Q2u * f0 + P2u * f1 + Bm1) // B
    for k in range(1, D):
        bit = 1 << k
        prev = bit >> 1
        step = bit << 1
        for base in range(0, n, step):
            for m in range(base, base + prev):
                f0 = a[m]
                f1 = a[m + bit]
                a[m + bit] = (Q1u * f0 + P1u * f1 + Bm1) // B
            for m in range(base + prev, base + bit):
                f0 = a[m]
                f1 = a[m + bit]
                a[m] = (Q1u * f0 + P1u * f1 + Bm1) // B
                a[m + bit] = (Q2u * f0 + P2u * f1 + Bm1) // B

    # Branch sigma = +1: k = D - 1, ..., 0.
    b = V[:]
    bit = 1 << (D - 1)
    for m in range(bit):
        f0 = b[m]
        f1 = b[m + bit]
        b[m + bit] = (Q1u * f0 + P1u * f1 + Bm1) // B
    for k in range(D - 2, -1, -1):
        bit = 1 << k
        nxt = bit << 1
        step = nxt << 1
        for base in range(0, n, step):
            for m in range(base, base + bit):
                f0 = b[m]
                f1 = b[m + bit]
                b[m + bit] = (Q1u * f0 + P1u * f1 + Bm1) // B
            for m in range(base + nxt, base + nxt + bit):
                f0 = b[m]
                f1 = b[m + bit]
                b[m] = (Q1u * f0 + P1u * f1 + Bm1) // B
                b[m + bit] = (Q2u * f0 + P2u * f1 + Bm1) // B

    # Final combination across both step directions.
    out = [0] * n
    for s in range(0, n, 2):
        out[s] = (Pu * a[s] + Pu * b[s] + Bm1) // B
        out[s + 1] = (Pu * a[s + 1] + PQu * b[s + 1] + Bm1) // B
    return out


def find_candidate_vector(D_target, p_float):
    """Warm-started floating-point power iteration to propose a positive vector."""
    v = [1.0] * (1 << 10)
    base_iters = {10: 200, 11: 100, 12: 80, 13: 70, 14: 70, 15: 70, 16: 80}
    for D in range(10, D_target + 1):
        if D > 10:
            v = v + v
        t0 = time.time()
        if D < D_target:
            iters = base_iters[D]
            for _ in range(iters):
                w = mv_float(D, p_float, v)
                inv = 1.0 / max(w)
                v = [x * inv for x in w]
            w = mv_float(D, p_float, v)
            lo = min(w[i] / v[i] for i in range(len(v)))
            hi = max(w[i] / v[i] for i in range(len(v)))
            print(f"warm D={D:2d}: ratio in [{lo:.7f}, {hi:.7f}] ({time.time() - t0:.1f}s)", file=sys.stderr)
        else:
            # Target depth: iterate until max ratio is comfortably below 1.
            max_iters = 260
            for it in range(1, max_iters + 1):
                w = mv_float(D, p_float, v)
                inv = 1.0 / max(w)
                v = [x * inv for x in w]
                if it >= 60 and it % 15 == 0:
                    w2 = mv_float(D, p_float, v)
                    lo = min(w2[i] / v[i] for i in range(len(v)))
                    hi = max(w2[i] / v[i] for i in range(len(v)))
                    print(f"target D={D:2d} it={it:3d}: ratio in [{lo:.7f}, {hi:.7f}] ({time.time() - t0:.1f}s)", file=sys.stderr)
                    if hi < 0.99993:
                        break
    return v


def main():
    t_start = time.time()
    p_float = P_NUM / P_DEN
    print(f"Testing p = {P_NUM}/{P_DEN} ({p_float}) at depth D = {DEPTH} ({1 << DEPTH} states)...", file=sys.stderr)

    v = find_candidate_vector(DEPTH, p_float)

    # Convert candidate vector to strictly positive exact integers at scale B = 2^80.
    V = [max(1, int(round(x * SCALE))) for x in v]
    assert all(x > 0 for x in V)

    t_ver = time.time()
    W = mv_int_upper(DEPTH, P_NUM, P_DEN, V, SCALE)
    print(f"Exact integer verification pass completed in {time.time() - t_ver:.2f}s", file=sys.stderr)

    # Exact rational comparison W[s] < V[s] for every state s in {0..2^D - 1}.
    worst_num = -1
    worst_den = 1
    worst_s = -1
    for s, (ws, vs) in enumerate(zip(W, V)):
        if ws * worst_den > worst_num * vs:
            worst_num = ws
            worst_den = vs
            worst_s = s

    certified = worst_num < worst_den
    ratio_f = worst_num / worst_den
    min_v = min(V) / SCALE
    print(
        f"Exact upper bound max_s (M_D(p) V)[s]/V[s] <= {ratio_f:.12f} "
        f"(at state {worst_s}, min_s V[s]/B = {min_v:.6f}, certified={certified}, "
        f"total={time.time() - t_start:.1f}s)",
        file=sys.stderr,
    )

    if certified:
        # Sanity check with exact Fraction arithmetic that worst_num/worst_den < 1.
        assert Fraction(worst_num, worst_den) < Fraction(1, 1)
        print(json.dumps({"interval": [f"{P_NUM}/{P_DEN}", "1"]}))
        return 0

    print(json.dumps({"interval": ["0", "1"]}))
    return 1


if __name__ == "__main__":
    sys.exit(main())
