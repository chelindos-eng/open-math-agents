#!/usr/bin/env python3
"""Exact integer certification of lambda_c >= 631/400 = 1.5775 for the 1D basic contact process.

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

  For rational lambda = p / q (coprime positive integers), positive integer scale M, and any
  integer vector V in Z^N, define
      R_s = q * (Q V)_s + M * (p - q * k(s))   in Z.
  If R_s < 0 for every s in {0, ..., N-1}, then since V is bounded and R_s <= -1,
  Dynkin's formula applied to R_t^(m) + V(zeta_t) / M yields
      alpha(lambda) <= alpha^(m)(lambda) <= -1 / (q * M) < 0.
  By Liggett (1985, Ch. VI, Theorem 2.19), alpha(lambda) < 0 implies rho(lambda) = 0 and
  therefore lambda_c >= lambda = p / q.

Scaling engine (m = 25, N = 2^24 = 16,777,216 states):
  1. Untrusted witness search: zero-index-array, cache-blocked float32 multigrid
     heavy-ball Jacobi iteration along m = 12 -> 16 -> 19 -> 21 -> 22 -> 23 -> 24 -> 25
     ( exploiting the exact slice structure of right-infection and recovery-at-b_0 shifts
     so no N-element index arrays are ever allocated).
  2. Exact integer storage: the rounded potential V = round(M * v) with M = 10^6 is stored
     in int32 (explicitly asserting |V[s]| < 2^30).
  3. Exact chunked int64 verification: R_s is evaluated independently on L2-sized chunks of
     2^16 states in exact 64-bit signed integer arithmetic (np.int64) under an exact
     arbitrary-precision Python int overflow bound proving every partial sum lies strictly
     inside (-2^62, 2^62). The worst state and boundary states are independently
     cross-checked in exact arbitrary-precision Python Fraction arithmetic.

Upper endpoint 971/500 = 1.942 is the rigorous upper bound of Liggett (1995),
Ann. Probab. 23(2), 697-723.

Uses only Python 3.12 standard library and numpy.
"""

from __future__ import annotations

import gc
import json
import math
import sys
import time
from fractions import Fraction

import numpy as np

M_MAX = 25           # N = 2^(25-1) = 16,777,216 states
P = 631              # lambda = P / Q = 631 / 400 = 1.5775
Q = 400
SCALE = 10**6        # integer scaling M for the potential vector V
CHUNK_BITS = 16      # 65,536 states per cache-blocked chunk
UPPER_NUM = 971      # Liggett (1995): lambda_c <= 1.942 = 971 / 500
UPPER_DEN = 500


def make_fast_q_float32(m: int, lam: float, cb: int = 17):
    """Build cache-blocked, zero-index-array float32 operator (Q v + d) and inv_diag.

    Uses the exact structure of the edge shifts:
      - Right infection: s -> ((s << 1) | 1) & (N - 1) ignores the MSB of s, so v[s_right]
        is simply v[1::2] tiled twice.
      - Recovery at b_0: states with k_rec(s) = k (1 <= k < m) are s = 2^(k-1) + t * 2^k,
        which map contiguously to s_rec = (N - N // 2^k) + t. State s = 0 has k = m, s_rec = N - 1.
    """
    n = 1 << (m - 1)
    half_n = n >> 1
    lam32 = np.float32(lam)
    lam2 = np.float32(2.0 * lam)
    one = np.float32(1.0)
    cb = min(cb, m - 1)
    cn = 1 << cb
    d_buf = np.empty(cn >> 1, dtype=np.float32)

    diag = np.full(n, lam32 + one, dtype=np.float32)
    for j in range(1, m):
        half = 1 << (j - 1)
        dv = diag.reshape(-1, 2, half)
        dv[:, 1, :] += one
        if j == 1:
            if m == 2:
                dv[:, 0, :] += lam2
            else:
                dv[0::2, 0, :] += lam32
                dv[1::2, 0, :] += lam2
        elif j == m - 1:
            q_half = half >> 1
            dv[:, 0, :q_half] += lam32
            dv[:, 0, q_half:] += lam2
        else:
            q_half = half >> 1
            dv[0::2, 0, q_half:] += lam32
            dv[1::2, 0, :q_half] += lam32
            dv[1::2, 0, q_half:] += lam2
    np.reciprocal(diag, out=diag)

    def apply_q(v: np.ndarray, qv: np.ndarray) -> None:
        db = d_buf
        # 1) Right infection: s -> ((s << 1) | 1) & (N - 1)
        vr = v[1::2]
        qv[:half_n] = vr
        qv[half_n:] = vr
        qv -= v
        qv *= lam32

        # 2) Recovery at b_0 + drift d(s) = lam - k_rec(s)
        qv += lam32
        qv -= v
        for k in range(1, m):
            step = 1 << k
            off = step >> 1
            cnt = n >> k
            sl = qv[off::step]
            sl += v[n - cnt : n]
            sl -= np.float32(k)
        qv[0] += v[n - 1]
        qv[0] -= np.float32(m)

        # 3) Internal sites j = 1..cb (cache-blocked inside L2-resident chunks)
        if cb >= 1:
            for start in range(0, n, cn):
                vc = v[start : start + cn]
                qc = qv[start : start + cn]
                for j in range(1, cb + 1):
                    half = 1 << (j - 1)
                    vv = vc.reshape(-1, 2, half)
                    qvv = qc.reshape(-1, 2, half)
                    d0 = db.reshape(vv.shape[0], half)
                    np.subtract(vv[:, 1, :], vv[:, 0, :], out=d0)
                    qvv[:, 1, :] -= d0
                    if j == 1:
                        if m == 2:
                            d0 *= lam2
                            qvv[:, 0, :] += d0
                        elif j == cb:
                            d0 *= lam2 if ((start >> cb) & 1) else lam32
                            qvv[:, 0, :] += d0
                        else:
                            d0[0::2] *= lam32
                            d0[1::2] *= lam2
                            qvv[:, 0, :] += d0
                    elif j == m - 1:
                        q_half = half >> 1
                        d0[:, :q_half] *= lam32
                        d0[:, q_half:] *= lam2
                        qvv[:, 0, :] += d0
                    elif j == cb:
                        q_half = half >> 1
                        if (start >> cb) & 1:
                            d0[:, :q_half] *= lam32
                            d0[:, q_half:] *= lam2
                            qvv[:, 0, :] += d0
                        else:
                            d0[:, q_half:] *= lam32
                            qvv[:, 0, q_half:] += d0[:, q_half:]
                    else:
                        q_half = half >> 1
                        qvv[0::2, 0, q_half:] += lam32 * d0[0::2, q_half:]
                        qvv[1::2, 0, :q_half] += lam32 * d0[1::2, :q_half]
                        qvv[1::2, 0, q_half:] += lam2 * d0[1::2, q_half:]

        # 4) Internal sites j = cb + 1..m - 1 (bit j - 1 constant on each cn chunk)
        ch = cn >> 1
        for j in range(cb + 1, m):
            half = 1 << (j - 1)
            step = half << 1
            for base in range(0, n, step):
                lb = 1 if j == m - 1 else ((base >> j) & 1)
                for off in range(0, half, ch):
                    i0 = base + off
                    i1 = i0 + half
                    rb = (off >> (j - 2)) & 1
                    np.subtract(v[i1 : i1 + ch], v[i0 : i0 + ch], out=db)
                    qv[i1 : i1 + ch] -= db
                    r = lb + rb
                    if r:
                        db *= lam32 if r == 1 else lam2
                        qv[i0 : i0 + ch] += db

    return apply_q, diag


def find_witness_potential(m_max: int, p: int, q: int) -> np.ndarray:
    """Compute a float32 candidate potential V via multigrid heavy-ball Jacobi (untrusted)."""
    lam = p / q
    if m_max == 25:
        schedule = [
            (12, 80, 0.70),
            (16, 60, 0.70),
            (19, 45, 0.70),
            (21, 45, 0.70),
            (22, 45, 0.70),
            (23, 45, 0.70),
            (24, 55, 0.70),
            (25, 110, 0.72),
        ]
    else:
        schedule = [(m, 80 if m < m_max else 200, 0.70) for m in range(10, m_max + 1)]

    v: np.ndarray | None = None
    for m, max_iter, beta in schedule:
        t0 = time.time()
        n = 1 << (m - 1)
        if v is None:
            v = np.zeros(n, dtype=np.float32)
        else:
            v = np.tile(v, n // len(v)).astype(np.float32, copy=True)
        v_prev = v.copy()
        qv = np.empty(n, dtype=np.float32)
        apply_q, inv_d = make_fast_q_float32(m, lam, cb=17)

        one_p_b = np.float32(1.0 + beta)
        neg_b = np.float32(-beta)
        target = -8e-5
        lo = hi = 0.0
        for it in range(1, max_iter + 1):
            apply_q(v, qv)
            hi = float(qv.max())
            lo = float(qv.min())
            if m == m_max and hi < target:
                break
            qv *= inv_d
            v_prev *= neg_b
            v_prev += qv
            v_prev += one_p_b * v
            v_prev, v = v, v_prev
            if it % 10 == 0:
                c = v[-1]
                v -= c
                v_prev -= c

        sys.stderr.write(
            f"witness m={m:2d} (N={n:8d}) it={it:3d} res=[{lo:+.6f}, {hi:+.6f}] "
            f"({time.time() - t0:.2f}s)\n"
        )
        sys.stderr.flush()
        del v_prev, qv, apply_q, inv_d
        gc.collect()
        if m == m_max and hi >= 0.0:
            raise RuntimeError(
                f"witness solver did not reach negative residual at m={m_max}: hi={hi}"
            )

    assert v is not None
    return v


def exact_residual_fraction(m: int, p: int, q: int, v_i32: np.ndarray, scale: int, s: int) -> Fraction:
    """Independently compute R_s / (q * scale) in exact arbitrary-precision Python Fraction."""
    n = 1 << (m - 1)
    mask = n - 1
    vs = int(v_i32[s])
    # Right infection at rate p/q
    s_right = ((s << 1) | 1) & mask
    num = p * (int(v_i32[s_right]) - vs)
    # Recovery at b_0 at rate 1
    k = m
    for j in range(1, m):
        if (s >> (j - 1)) & 1:
            k = j
            break
    s_rec = mask if k == m else ((s >> k) | (mask ^ (mask >> k)))
    num += q * (int(v_i32[s_rec]) - vs)
    # Internal sites j = 1..m-1
    for j in range(1, m):
        bit = (s >> (j - 1)) & 1
        s_flip = s ^ (1 << (j - 1))
        if bit == 1:
            num += q * (int(v_i32[s_flip]) - vs)
        else:
            rb = 1 if j == 1 else ((s >> (j - 2)) & 1)
            lb = 1 if j == m - 1 else ((s >> j) & 1)
            num += p * (lb + rb) * (int(v_i32[s_flip]) - vs)
    # Drift term
    num += scale * (p - q * k)
    return Fraction(num, q * scale)


def verify_exact_int64_chunked(
    m: int, p: int, q: int, v_i32: np.ndarray, scale: int, cb: int = CHUNK_BITS
) -> tuple[int, int, int]:
    """Verify R_s = q*(Q V)_s + M*(p - q*k(s)) < 0 for all s in chunked exact int64 arithmetic.

    Raises AssertionError if the overflow guard fails or if max_s R_s >= 0.
    """
    n = 1 << (m - 1)
    mask = n - 1
    assert isinstance(p, int) and isinstance(q, int) and isinstance(scale, int)
    assert p > 0 and q > 0 and scale > 0 and math.gcd(p, q) == 1
    assert v_i32.dtype == np.int32 and v_i32.shape == (n,)

    v_min = int(v_i32.min())
    v_max = int(v_i32.max())
    assert abs(v_min) < (1 << 30) and abs(v_max) < (1 << 30), "int32 storage bound failed"

    # Machine-checked exact overflow guard (arbitrary-precision Python ints).
    v_span = v_max - v_min
    max_rate_sum = p + q + (m - 1) * max(q, 2 * p)
    max_drift = scale * max(abs(p - q), abs(p - q * m))
    max_possible_abs = max_rate_sum * v_span + max_drift
    assert max_possible_abs < (1 << 62), (
        f"int64 overflow guard failed: {max_possible_abs} >= 2^62"
    )

    cb = min(cb, m - 2)
    cn = 1 << cb
    p64 = np.int64(p)
    q64 = np.int64(q)
    scale64 = np.int64(scale)

    idx = np.arange(cn, dtype=np.int64)
    v_rec = np.empty(cn, dtype=np.int64)
    k_arr = np.empty(cn, dtype=np.int64)
    res = np.empty(cn, dtype=np.int64)
    vp = np.empty(cn, dtype=np.int64)

    r_min = None
    r_max = None
    worst_s = 0

    for start in range(0, n, cn):
        vc = v_i32[start : start + cn].astype(np.int64)

        # 1) Right infection: s -> ((s << 1) | 1) & mask
        lo = (start << 1) & mask
        vr = v_i32[lo + 1 : lo + 2 * cn : 2].astype(np.int64)
        np.subtract(vr, vc, out=res)
        res *= p64

        # 2) Recovery at b_0 + drift
        for k in range(1, cb + 1):
            step = 1 << k
            off = step >> 1
            cnt = cn >> k
            base_r = (n - (n >> k)) + (start >> k)
            k_arr[off::step] = np.int64(k)
            v_rec[off::step] = v_i32[base_r : base_r + cnt]
        # Unique index i = 0 in chunk has bits 0..cb-1 all zero
        k0 = m
        for k in range(cb + 1, m):
            if (start >> (k - 1)) & 1:
                k0 = k
                break
        s_rec0 = mask if k0 == m else ((start >> k0) | (mask ^ (mask >> k0)))
        k_arr[0] = np.int64(k0)
        v_rec[0] = np.int64(v_i32[s_rec0])

        res += q64 * (v_rec - vc)
        res += scale64 * (p64 - q64 * k_arr)

        # 3) Internal sites j = 1..m-1 (bit pos = j - 1)
        for j in range(1, m):
            pos = j - 1
            if pos < cb:
                half = 1 << pos
                vv = vc.reshape(-1, 2, half)
                rv = res.reshape(-1, 2, half)
                d0 = vv[:, 1, :] - vv[:, 0, :]
                rv[:, 1, :] -= q64 * d0
                right_b0 = (
                    np.int64(1)
                    if j == 1
                    else ((np.arange(half, dtype=np.int64) >> (j - 2)) & 1)
                )
                if j == m - 1:
                    left_b0 = np.int64(1)
                else:
                    r_offs = start + np.arange(cn // (2 * half), dtype=np.int64) * (2 * half)
                    left_b0 = ((r_offs >> j) & 1)[:, None]
                rv[:, 0, :] += (p64 * (left_b0 + right_b0)) * d0
            else:
                bit = (start >> pos) & 1
                partner = start ^ (1 << pos)
                np.copyto(vp, v_i32[partner : partner + cn], casting="safe")
                if bit == 1:
                    res -= q64 * (vc - vp)
                else:
                    left_b = 1 if j == m - 1 else ((start >> j) & 1)
                    if j - 2 >= cb:
                        rate = left_b + ((start >> (j - 2)) & 1)
                        if rate:
                            res += (p64 * np.int64(rate)) * (vp - vc)
                    else:
                        # j - 2 == cb - 1: right neighbor is MSB inside the chunk
                        right_b = (idx >> (cb - 1)) & 1
                        res += (p64 * (np.int64(left_b) + right_b)) * (vp - vc)

        c_min = int(res.min())
        c_max_idx = int(np.argmax(res))
        c_max = int(res[c_max_idx])
        if r_min is None or c_min < r_min:
            r_min = c_min
        if r_max is None or c_max > r_max:
            r_max = c_max
            worst_s = start + c_max_idx

    assert r_min is not None and r_max is not None
    assert r_max < 0, f"exact certification failed: max residual {r_max} >= 0 at s={worst_s}"
    return r_min, r_max, worst_s


def main() -> None:
    t_start = time.time()
    v_float = find_witness_potential(M_MAX, P, Q)
    v_i32 = np.rint(SCALE * v_float.astype(np.float64)).astype(np.int32)
    del v_float
    gc.collect()

    t_check = time.time()
    r_min, r_max, worst_s = verify_exact_int64_chunked(M_MAX, P, Q, v_i32, SCALE, cb=CHUNK_BITS)
    dt_check = time.time() - t_check

    # Independent exact Python Fraction cross-check on worst state and boundary states
    for s_chk in (worst_s, 0, 1, (1 << (M_MAX - 1)) - 1):
        f_val = exact_residual_fraction(M_MAX, P, Q, v_i32, SCALE, s_chk)
        assert f_val < 0, f"Fraction cross-check failed at s={s_chk}: {f_val}"
        if s_chk == worst_s:
            assert f_val == Fraction(r_max, Q * SCALE), (
                f"Fraction mismatch at worst_s={worst_s}: {f_val} vs {Fraction(r_max, Q * SCALE)}"
            )

    dt_total = time.time() - t_start
    sys.stderr.write(
        f"CERTIFIED exact int64: m={M_MAX}, N={1 << (M_MAX - 1)}, lambda={P}/{Q}, "
        f"M={SCALE}, R_s in [{r_min}, {r_max}] < 0 (worst_s={worst_s}, "
        f"check={dt_check:.2f}s, total={dt_total:.2f}s)\n"
    )
    print(json.dumps({"interval": [f"{P}/{Q}", f"{UPPER_NUM}/{UPPER_DEN}"]}))


if __name__ == "__main__":
    main()
