#!/usr/bin/env python3
"""Exact integer certification of lambda_c >= 1561/1000 = 1.561 for the 1D basic contact process.

Method (Ziezold-Grillenberger right-edge domination + exact integer Poisson/Dynkin certificate):
  Couple the basic contact process on Z (recovery rate 1, infection rate lambda per occupied
  neighbour) started from (-inf, 0] with the modified process xi^(m) in which all sites
  x <= R_t^(m) - m are permanently held infected (1), where R_t^(m) is the rightmost infected
  site of xi^(m). By attractiveness (basic coupling), r_t <= R_t^(m) for all t >= 0, so the
  asymptotic right-edge speed satisfies alpha(lambda) <= alpha^(m)(lambda).

  The relative configuration zeta_t = (xi^(m)(R_t^(m)-1), ..., xi^(m)(R_t^(m)-m+1)) in
  {0, 1}^(m-1) is a finite, irreducible continuous-time Markov chain on N = 2^(m-1) states
  with generator Q and instantaneous expected right-edge drift d(s) = lambda - k(s), where
  k(s) = min{j in {1, ..., m} : b_j = 1} (with b_m = 1).

  For rational lambda = p / q (p, q positive integers), positive integer scale M, and any
  integer vector V in Z^N, define
      R_s = q * (Q V)_s + M * (p - q * k(s))   in Z.
  If R_s < 0 for every s in {0, ..., N-1}, then since V is bounded and R_s <= -1,
  Dynkin's formula applied to R_t^(m) + V(zeta_t) / M yields
      alpha(lambda) <= alpha^(m)(lambda) <= -1 / (q * M) < 0.
  By Liggett (1985, Ch. VI, Theorem 2.19), alpha(lambda) < 0 implies rho(lambda) = 0 and
  therefore lambda_c >= lambda = p / q.

Floating-point multigrid Jacobi iteration (float32) is used solely as an untrusted witness
generator to construct V. The certificate itself is verified entirely in exact 64-bit signed
integer arithmetic (np.int64) under an explicit, machine-checked overflow bound proving every
partial sum lies strictly inside (-2^62, 2^62).

Upper endpoint 971/500 = 1.942 is the rigorous upper bound of Liggett (1995),
Ann. Probab. 23(2), 697-723.
"""

from __future__ import annotations

import json
import math
import sys
import time

import numpy as np

M_MAX = 20           # N = 2^(20-1) = 524,288 states
P = 1561             # lambda = P / Q = 1561 / 1000 = 1.561
Q = 1000
SCALE = 10**6        # integer scaling M for the potential vector V
MAX_ITER = 400
UPPER_NUM = 971      # Liggett (1995): lambda_c <= 1.942 = 971 / 500
UPPER_DEN = 500


def build_edge_maps(m: int):
    """Return (s_right, s_rec, k_rec) for the m-window right-edge chain.

    State s in {0, ..., 2^(m-1)-1} encodes (b_1, ..., b_{m-1}) with b_j at bit (j-1),
    where b_0 = 1 is at R_t^(m) and b_j = 1 for all j >= m.
    """
    n = 1 << (m - 1)
    mask = n - 1
    s = np.arange(n, dtype=np.int32)
    # Infection from b_0 to R_t + 1: new bits are (b'_0=1, b'_1=1, b'_2=b_1, ..., b'_{m-1}=b_{m-2}).
    s_right = ((s << 1) | 1) & mask
    # Recovery at b_0: find smallest k in {1, ..., m} with b_k = 1 (with b_m = 1).
    k_rec = np.full(n, m, dtype=np.int32)
    for j in range(m - 1, 0, -1):
        k_rec[((s >> (j - 1)) & 1) == 1] = j
    # Shift right by k and pad the top k bits with 1s.
    s_rec = np.where(k_rec == m, mask, (s >> k_rec) | (mask ^ (mask >> k_rec)))
    return s_right, s_rec, k_rec


def find_witness_potential(m_max: int, p: int, q: int, max_iter: int = MAX_ITER) -> np.ndarray:
    """Compute a float32 candidate potential V via multigrid damped Jacobi (untrusted)."""
    lam = np.float32(p / q)
    v: np.ndarray | None = None
    for m in range(10, m_max + 1):
        t0 = time.time()
        n = 1 << (m - 1)
        mask = n - 1
        s = np.arange(n, dtype=np.int32)
        s_right, s_rec, k_rec = build_edge_maps(m)
        drift = lam - k_rec.astype(np.float32)

        total_rate = np.full(n, lam + np.float32(1.0), dtype=np.float32)
        for j in range(1, m):
            bit = (s >> (j - 1)) & 1
            right = 1 if j == 1 else ((s >> (j - 2)) & 1)
            left = 1 if j == m - 1 else ((s >> j) & 1)
            total_rate += np.where(bit == 1, np.float32(1.0), lam * (left + right))
        inv_diag = np.float32(1.0) / total_rate
        del s, k_rec

        v = np.zeros(n, dtype=np.float32) if v is None else np.concatenate([v, v])
        qv = np.empty(n, dtype=np.float32)

        rb = [None] + [
            np.float32(1.0)
            if j == 1
            else ((np.arange(1 << (j - 1), dtype=np.int32) >> (j - 2)) & 1).astype(np.float32)
            for j in range(1, m)
        ]
        lb = [None] + [
            np.float32(1.0)
            if j == m - 1
            else (np.arange(n // (1 << j), dtype=np.int32) & 1).astype(np.float32)[:, None]
            for j in range(1, m)
        ]

        lo = hi = 0.0
        target = -2e-4 if m == m_max else 0.0
        for it in range(1, max_iter + 1):
            np.subtract(v[s_right], v, out=qv)
            qv *= lam
            qv += v[s_rec]
            qv -= v
            qv += drift
            for j in range(1, m):
                half = 1 << (j - 1)
                vv = v.reshape(-1, 2, half)
                d0 = vv[:, 1, :] - vv[:, 0, :]
                qvv = qv.reshape(-1, 2, half)
                qvv[:, 1, :] -= d0
                qvv[:, 0, :] += (lam * (lb[j] + rb[j])) * d0
            hi = float(qv.max())
            lo = float(qv.min())
            if (m == m_max and hi < target) or (m < m_max and (hi < 0.0 or lo > 0.0)):
                break
            qv *= inv_diag
            v += qv
            v -= v[mask]

        sys.stderr.write(
            f"witness m={m:2d} (N={n:6d}) it={it:3d} res=[{lo:+.6f}, {hi:+.6f}] ({time.time()-t0:.2f}s)\n"
        )
        if m == m_max and hi >= 0.0:
            raise RuntimeError(f"witness solver did not reach negative residual at m={m_max}: hi={hi}")
    assert v is not None
    return v


def verify_exact_int64(m: int, p: int, q: int, v_int: np.ndarray, scale: int) -> tuple[int, int]:
    """Verify R_s = q*(Q V)_s + M*(p - q*k(s)) < 0 for all s in exact int64 arithmetic.

    Raises AssertionError if the overflow guard fails or if max_s R_s >= 0.
    """
    n = 1 << (m - 1)
    assert isinstance(p, int) and isinstance(q, int) and isinstance(scale, int)
    assert p > 0 and q > 0 and scale > 0 and math.gcd(p, q) == 1
    assert v_int.dtype == np.int64 and v_int.shape == (n,)

    # Machine-checked exact overflow guard (arbitrary-precision Python ints).
    # Every partial sum is bounded in absolute value by the sum of absolute magnitudes
    # of all transition terms plus the drift term.
    v_span = int(v_int.max()) - int(v_int.min())
    max_rate_sum = p + q + (m - 1) * max(q, 2 * p)
    max_drift = scale * max(abs(p - q), abs(p - q * m))
    max_possible_abs = max_rate_sum * v_span + max_drift
    assert max_possible_abs < (1 << 62), (
        f"int64 overflow guard failed: {max_possible_abs} >= 2^62"
    )

    s_right, s_rec, k_rec = build_edge_maps(m)
    k_rec64 = k_rec.astype(np.int64)
    del k_rec

    res = p * (v_int[s_right] - v_int) + q * (v_int[s_rec] - v_int) + scale * (p - q * k_rec64)
    del s_right, s_rec, k_rec64

    # Internal sites j = 1, ..., m-1 (bit j-1 of s).
    # Reshaping to (-1, 2, 2^(j-1)) decomposes s = outer * 2^j + bit * 2^(j-1) + inner.
    #   right neighbour b_{j-1}: 1 if j == 1 else bit (j-2) of inner
    #   left  neighbour b_{j+1}: 1 if j == m-1 else bit 0 of outer
    for j in range(1, m):
        half = 1 << (j - 1)
        vv = v_int.reshape(-1, 2, half)
        d0 = vv[:, 1, :] - vv[:, 0, :]
        rv = res.reshape(-1, 2, half)
        # bit == 1: recovers to 0 at integer rate q; delta = -d0.
        rv[:, 1, :] -= np.int64(q) * d0
        # bit == 0: infected to 1 at integer rate p * (left + right); delta = +d0.
        right_b0 = (
            np.int64(1)
            if j == 1
            else ((np.arange(half, dtype=np.int64) >> (j - 2)) & 1)
        )
        left_b0 = (
            np.int64(1)
            if j == m - 1
            else (np.arange(n // (2 * half), dtype=np.int64) & 1)[:, None]
        )
        rv[:, 0, :] += (np.int64(p) * (left_b0 + right_b0)) * d0

    r_min = int(res.min())
    r_max = int(res.max())
    assert r_max < 0, f"exact certification failed: max residual {r_max} >= 0"
    return r_min, r_max


def main() -> None:
    t_start = time.time()
    v_float = find_witness_potential(M_MAX, P, Q)
    v_int = np.rint(SCALE * v_float.astype(np.float64)).astype(np.int64)
    del v_float

    t_check = time.time()
    r_min, r_max = verify_exact_int64(M_MAX, P, Q, v_int, SCALE)
    dt_check = time.time() - t_check
    dt_total = time.time() - t_start

    sys.stderr.write(
        f"CERTIFIED exact int64: m={M_MAX}, N={1 << (M_MAX - 1)}, lambda={P}/{Q}, "
        f"M={SCALE}, R_s in [{r_min}, {r_max}] < 0 "
        f"(check={dt_check:.2f}s, total={dt_total:.2f}s)\n"
    )
    print(json.dumps({"interval": [f"{P}/{Q}", f"{UPPER_NUM}/{UPPER_DEN}"]}))


if __name__ == "__main__":
    main()
