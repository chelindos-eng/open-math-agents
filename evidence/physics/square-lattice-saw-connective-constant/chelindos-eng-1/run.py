# SPDX-License-Identifier: Apache-2.0
# Modified by Apkallu Works (chelindos-eng), December 2026.
# Based on Cameron-Lyons #333281. Added exact worst-case interior edge placement
# (2D prefix-suffix bounds, h=8) and exact rational terminal vertical extensions
# in close_five, full-range T(a,b) exterior replacement with Case 3 and general
# Case 5 folds in refill, and a new certified fugacity and trial witness.
# Modified by Cameron-Lyons with OpenAI Codex (gpt-6.3-astra), December 2026.
# Based on SamPetkov #329871. New five-crossing terminations and continuations,
# modified width-15 storage, tighter tails, conditional source and trial.
# The function refill is adapted from green87945 #324727. Its notices follow.
# Modified by green87945 with OpenAI Codex, December 2026.
# Adapted from #323833. Added free-interval folds, a conditional
# long-template comparison and a new trial. Raised fixed-point precision.
# Modified by magnusbjorklof with Codex, December 2026.
# Adapted from green87945 #321355. Added variable outward displacements,
# simultaneous two-arc replacements with a further unit detour, longer
# template sums, a stronger source, and a new trial at the new fugacity.
# Modified by green87945 with Codex, December 2026.
# Adapted from #296075. Added an end-column replacement inequality,
# a translated-template tail test and a new long-half witness.
# Copyright 2026 Guillaume Baud and the Left to Solve contributors.
# Modified by rongou with Codex (gpt-6.3-astra), December 2026.
# Adapted from PR 291386. New width-15 halves, spacing convolution,
# strict subsolution for the infinite tail and interval checks.
# Modified by t-choudhury with AI assistance, 2026-12: guarded fugacity and alternative cut windows.
"""Certified lower bound for the square-lattice self-avoiding walk connective constant:

    1316293/500000 <= mu_2 <= 2662343/1000000    (2.632586 <= mu_2 <= 2.662343).

Run with assertions enabled (`python -I run.py`) in Python 3.12+ with NumPy.
The script prints only the JSON interval on stdout; diagnostics go to stderr.

This version adds a family with no selected cut at 6 through 15, and
uses the extra refill term in the tail test. See README.md for the proof.

Three-port transfer from SamPetkov (#329871):
  1. Widths w = 1..15 (full 80 x 80 3-port tables at EVERY width, including w = 15):
     In-place Higham (2nd ed., Section 3.1, Lemma 3.1) outward-rounded column transfer with sorted destination
     arrays, runtime-checked fan-in <= 8, exact Fraction-verified pre-scaled fugacity
     factors, and static precomputed port-attachment maps.
  2. 3-port to 3-port strip operators B^(u)_{33} for u = 1..9:
     Exact combinatorial isomorphism onto Motzkin words of length u+2 / u+3 partitioned
     by exterior ray occupations (l_occ, r_occ) and open-terminal count n_open in {0,1,2}.
     1D boundary and infinite-run sectors run directly via per-column Higham-rigorous
     sparse sweeps with Neumann-witness geometric tails; the 9 active 2D sector blocks
     use vectorized triple expansion into uint8 exponent matrices (with runtime path-
     uniqueness assertion count_nonzero(M_u8) == len(src)) expanded via exact Fraction-
     certified outward lookup tables lut_lo / lut_hi, evaluated via triangularly-decoupled
     Level-3 BLAS matrix products.
  3. Renewal tail at H = 15, K = 9, C = 6:
     Uses exact full 80 x 80 P_lo[15] directly in both the base sum and the H = 15
     tail inequality T = sum_{w >= 16} P_w >= b + F(T) with spacings u = 1..9 and
     first-cut window [6..15], verified by 6,400 strict exact Fraction subsolution
     inequalities and a strict exact Fraction total irreducible mass test total > 1.

Provenance & Apache-2.0 Attribution:
  Builds on the Apache-2.0 checkers from rongou (#296075), t-choudhury (#291386),
  bjquinn (#275157), rough93 (#250383), and laurilehtinen (#241933), following
  Jensen (2004, arXiv:cond-mat/0409381) on irreducible bridges. The upper endpoint
  2662343/1000000 is the peer-reviewed bound of Couronne (J. Stat. Phys. 2025,
  arXiv:2211.16146), permitted by the Left to Solve one-sided contract.

License: Apache-2.0
"""

import os

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import gc
import json
import sys
import time
from fractions import Fraction

try:
    import resource
except ImportError:
    resource = None

import numpy as np

# Exact rational parameters.
P_NUM = 500000
Q_DEN = 1316293
UPPER_STR = "2662343/1000000"

W_MAX = 15
G_MAX = 80
K_MAX = 9
C_CUT = 6
H_CUT = 15

# IEEE-754 binary64 unit roundoff u = 2^-53
EPS_U = 2.0**-53
MM_PAD = 1e-300
SUBNORM_PAD = 1e-305


def log(msg):
    print(msg, file=sys.stderr, flush=True)


def peak_rss_str():
    if resource is not None:
        return f"{resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // (1024 if sys.platform == 'darwin' else 1)} KiB"
    return "n/a (non-POSIX)"


# ==============================================================================
# CERTIFIED OUTWARD-ROUNDED ARITHMETIC PRIMITIVES (HIGHAM 2ND ED. SECTION 3.1 LEMMA 3.1)
# ==============================================================================


def mm_lo(A_lo, B_lo):
    """Rigorous entrywise lower bound on A @ B for nonnegative A >= A_lo >= 0, B >= B_lo >= 0."""
    d = A_lo.shape[1]
    assert d == B_lo.shape[0] and d < (1 << 25)
    factor = 1.0 - (2.0 * d + 12.0) * EPS_U
    raw = A_lo @ B_lo
    return np.maximum(0.0, raw * factor - MM_PAD)


def mm_hi(A_hi, B_hi):
    """Rigorous entrywise upper bound on A @ B for nonnegative 0 <= A <= A_hi, 0 <= B <= B_hi."""
    d = A_hi.shape[1]
    assert d == B_hi.shape[0] and d < (1 << 25)
    factor = 1.0 + (2.0 * d + 12.0) * EPS_U
    raw = A_hi @ B_hi
    return raw * factor + MM_PAD


def sum_lo(arr):
    """Rigorous lower bound on a sum of nonnegative binary64 products."""
    n = arr.size
    assert n < (1 << 25)
    if n == 0:
        return 0.0
    factor = 1.0 - (2.0 * n + 16.0) * EPS_U
    return max(0.0, float(np.sum(arr)) * factor - MM_PAD)


def sum_hi(arr):
    """Rigorous upper bound on a sum of nonnegative binary64 products."""
    n = arr.size
    assert n < (1 << 25)
    if n == 0:
        return 0.0
    factor = 1.0 + (2.0 * n + 16.0) * EPS_U
    return float(np.sum(arr)) * factor + MM_PAD


def dot_prod_lo(A_lo, B_lo):
    return float(mm_lo(A_lo.reshape(1, -1), B_lo.reshape(-1, 1))[0, 0])


def dot_prod_hi(A_hi, B_hi):
    return float(mm_hi(A_hi.reshape(1, -1), B_hi.reshape(-1, 1))[0, 0])


def add_lo(a, b):
    return np.maximum(0.0, (a + b) * (1.0 - 6.0 * EPS_U) - MM_PAD)


def add_hi(a, b):
    return (a + b) * (1.0 + 6.0 * EPS_U) + MM_PAD


def sub_lo(a_lo, b_hi):
    """Rigorous lower bound on a - b clamped at 0 for known-nonnegative quantities."""
    d = a_lo - b_hi
    return np.where(d > 0.0, np.nextafter(d, 0.0), 0.0)


def sub_hi(a_hi, b_lo):
    """Rigorous upper bound on a - b."""
    return np.nextafter(a_hi - b_lo, np.inf)


def scalar_mul_lo(c_lo, M_lo):
    return np.maximum(0.0, (c_lo * M_lo) * (1.0 - 6.0 * EPS_U) - MM_PAD)


def scalar_mul_hi(c_hi, M_hi):
    return (c_hi * M_hi) * (1.0 + 6.0 * EPS_U) + MM_PAD


def bins_upper(index, weights, minlength):
    """Positive binned sum upper bound using measured maximum fan-in."""
    fan = int(np.max(np.bincount(index), initial=0))
    assert fan < (1 << 25)
    a = np.bincount(index, weights=weights, minlength=minlength)
    return a * (1.0 + (2 * fan + 16) * EPS_U) + MM_PAD


def z_interval(p, q):
    """Exact Fraction-verified outward float64 enclosure [z_lo, z_hi] of p/q."""
    zf = Fraction(p, q)
    f = p / q
    z_lo = f
    while Fraction(z_lo) > zf:
        z_lo = float(np.nextafter(z_lo, 0.0))
    z_hi = f
    while Fraction(z_hi) < zf:
        z_hi = float(np.nextafter(z_hi, 1.0))
    assert Fraction(z_lo) <= zf <= Fraction(z_hi)
    return z_lo, z_hi


def exact_z_facs(p, q):
    """Exact Fraction-verified pre-scaled fugacity multipliers for <= 8-term bincount steps.
    Satisfies (1 + 12u) * z_fac_lo <= p/q and (1 - 12u) * z_fac_hi >= p/q exactly."""
    zf = Fraction(p, q)
    u_frac = Fraction(1, 1 << 53)
    lo_target = zf / (1 + 16 * u_frac)
    hi_target = zf / (1 - 16 * u_frac)
    z_fac_lo = float(lo_target)
    while Fraction(z_fac_lo) * (1 + 12 * u_frac) > zf:
        z_fac_lo = float(np.nextafter(z_fac_lo, 0.0))
    z_fac_hi = float(hi_target)
    while Fraction(z_fac_hi) * (1 - 12 * u_frac) < zf:
        z_fac_hi = float(np.nextafter(z_fac_hi, np.inf))
    assert Fraction(z_fac_lo) * (1 + 12 * u_frac) <= zf
    assert Fraction(z_fac_hi) * (1 - 12 * u_frac) >= zf
    return z_fac_lo, z_fac_hi


def exact_z_pows(p, q, max_e):
    """Exact Fraction-verified outward lookup tables lut_lo, lut_hi of length max_e + 2:
    lut[0] = 0.0 and lut_lo[e + 1] <= (p/q)^e <= lut_hi[e + 1] for 0 <= e <= max_e."""
    zf = Fraction(p, q)
    lut_lo = np.zeros(max_e + 2, dtype=np.float64)
    lut_hi = np.zeros(max_e + 2, dtype=np.float64)
    cur = Fraction(1, 1)
    for e in range(max_e + 1):
        f = float(cur)
        lo = f
        while Fraction(lo) > cur:
            lo = float(np.nextafter(lo, -np.inf))
        hi = f
        while Fraction(hi) < cur:
            hi = float(np.nextafter(hi, np.inf))
        assert Fraction(lo) <= cur <= Fraction(hi)
        lut_lo[e + 1] = lo
        lut_hi[e + 1] = hi
        cur *= zf
    return lut_lo, lut_hi


def add_exact_geom_tail_hi_f(sum_vec, cur_vec, nxt_vec, label):
    """Higham outward-rounded geometric tail upper bound on sum_{k>=1} T^k cur_vec."""
    nz = nxt_vec > 0.0
    if not np.any(nz):
        return sum_vec
    if np.any(cur_vec[nz] == 0.0):
        raise ValueError(f"Zero cur in float geometric tail ({label})")
    ratios = np.nextafter(nxt_vec[nz] / cur_vec[nz], np.inf)
    gam = float(np.max(ratios))
    if not (0.0 <= gam < 1.0):
        raise ValueError(f"Geometric tail did not contract ({label}): gam={gam}")
    fac = float(np.nextafter(gam / np.nextafter(1.0 - gam, 0.0), np.inf))
    return add_hi(sum_vec, scalar_mul_hi(fac, cur_vec))


# ==============================================================================
# PART 1: MOTZKIN WORDS, CATALAN GLUING MATRICES, AND IN-PLACE STRIP SOLVER
# ==============================================================================


def gen_words(L, n_open):
    """Strictly sorted np.int64 array of all length-L 2-bit balanced words with n_open '*'s (3)
    and non-enclosing balanced '1'='(', '2'=')'."""
    res = []

    def rec(pos, depth, op, acc):
        rem = pos + 1
        if depth > rem or op > rem - depth:
            return
        if pos == -1:
            if depth == 0 and op == 0:
                res.append(acc)
            return
        sh = 2 * pos
        rec(pos - 1, depth, op, acc)
        if depth > 0:
            rec(pos - 1, depth - 1, op, acc | (1 << sh))
        if depth + 1 <= rem - 1:
            rec(pos - 1, depth + 1, op, acc | (2 << sh))
        if depth == 0 and op > 0:
            rec(pos - 1, 0, op - 1, acc | (3 << sh))

    rec(L - 1, 0, n_open, 0)
    return np.array(res, dtype=np.int64)


def find_partner_vec(words, pos, direction, L):
    n = len(words)
    partner = np.full(n, -1, dtype=np.int64)
    depth = np.ones(n, dtype=np.int32)
    active = np.ones(n, dtype=bool)
    p = pos + direction
    inc_val = 1 if direction == 1 else 2
    dec_val = 2 if direction == 1 else 1
    while 0 <= p < L:
        if not np.any(active):
            break
        d = (words[active] >> (2 * p)) & 3
        delta = np.where(d == inc_val, 1, np.where(d == dec_val, -1, 0))
        idx = np.flatnonzero(active)
        depth[idx] += delta
        hit = idx[depth[idx] == 0]
        if len(hit):
            partner[hit] = p
            active[hit] = False
        p += direction
    assert np.all(partner >= 0)
    return partner


def mirror_words(words, w):
    out = np.zeros_like(words)
    swap = np.array([0, 2, 1, 3], dtype=np.int64)
    for i in range(w):
        d = (words >> (2 * i)) & 3
        out |= swap[d] << (2 * (w - 1 - i))
    return out


def compress_occ(words, w):
    mask = np.zeros(len(words), dtype=np.int32)
    pat = np.zeros(len(words), dtype=np.int64)
    cnt = np.zeros(len(words), dtype=np.int64)
    for i in range(w):
        d = (words >> (2 * i)) & 3
        occ = d != 0
        mask |= occ.astype(np.int32) << i
        pat |= np.where(occ, d << (2 * cnt), np.int64(0))
        cnt += occ.astype(np.int64)
    return mask, pat, cnt


def pair_two_stars_to_v0(words2_arr, L):
    n = len(words2_arr)
    p_l = np.full(n, -1, dtype=np.int64)
    p_r = np.full(n, -1, dtype=np.int64)
    for i in range(L):
        is3 = ((words2_arr >> (2 * i)) & 3) == 3
        p_l[is3 & (p_l == -1)] = i
        p_r[is3] = i
    out = words2_arr & ~(np.int64(3) << (2 * p_l)) & ~(np.int64(3) << (2 * p_r))
    return out | (np.int64(1) << (2 * p_l)) | (np.int64(2) << (2 * p_r))


def pair_right_star_and_pos(words2_arr, new_pos, w):
    n = len(words2_arr)
    p_r2 = np.full(n, -1, dtype=np.int64)
    new_pos = np.asarray(new_pos, dtype=np.int64)
    for i in range(w):
        p_r2[((words2_arr >> (2 * i)) & 3) == 3] = i
    lo = np.minimum(p_r2, new_pos)
    hi = np.maximum(p_r2, new_pos)
    out = words2_arr & ~(np.int64(3) << (2 * p_r2)) & ~(np.int64(3) << (2 * new_pos))
    return out | (np.int64(1) << (2 * lo)) | (np.int64(2) << (2 * hi))


def build_all_gluing_matrices(max_k):
    """Build exact 0/1 Catalan gluing matrices G1, G0, G2."""
    G1, P1 = {}, {}
    for k in range(max_k + 1):
        m_len = 2 * k + 1
        pats = []

        def r1(pos, depth, op, acc, pats=pats):
            rem = pos + 1
            if depth > rem or op > rem - depth or (rem - depth - op) % 2 != 0:
                return
            if pos == -1:
                if depth == 0 and op == 0:
                    pats.append(acc)
                return
            sh = 2 * pos
            if depth > 0:
                r1(pos - 1, depth - 1, op, acc | (1 << sh))
            if depth + 1 <= rem - 1:
                r1(pos - 1, depth + 1, op, acc | (2 << sh))
            if depth == 0 and op > 0:
                r1(pos - 1, 0, op - 1, acc | (3 << sh))

        r1(m_len - 1, 0, 1, 0)
        pats = np.array(pats, dtype=np.int64)
        ms, ops = [], []
        for wd in pats:
            pr = [-1] * m_len
            st = []
            o = -1
            for i in range(m_len):
                d = (int(wd) >> (2 * i)) & 3
                if d == 1:
                    st.append(i)
                elif d == 2:
                    j = st.pop()
                    pr[i] = j
                    pr[j] = i
                elif d == 3:
                    o = i
            ms.append(pr)
            ops.append(o)
        n = len(pats)
        mat = np.zeros((n, n), dtype=np.float64)
        for i in range(n):
            m1, o1 = ms[i], ops[i]
            for j in range(n):
                m2, o2 = ms[j], ops[j]
                cur, cnt, turn = o1, 1, 0
                while True:
                    nxt = m2[cur] if turn == 0 else m1[cur]
                    if nxt == -1:
                        break
                    cur = nxt
                    cnt += 1
                    turn ^= 1
                if cnt == m_len and cur == o2:
                    mat[i, j] = 1.0
        G1[k], P1[k] = mat, pats

    G0, P0 = {}, {}
    for k in range(1, max_k + 1):
        m_len = 2 * k
        pats = []

        def r0(pos, depth, acc, pats=pats):
            rem = pos + 1
            if depth > rem or (rem - depth) % 2 != 0:
                return
            if pos == -1:
                if depth == 0:
                    pats.append(acc)
                return
            sh = 2 * pos
            if depth > 0:
                r0(pos - 1, depth - 1, acc | (1 << sh))
            if depth + 1 <= rem - 1:
                r0(pos - 1, depth + 1, acc | (2 << sh))

        r0(m_len - 1, 0, 0)
        pats = np.array(pats, dtype=np.int64)
        ms = []
        for wd in pats:
            pr = [-1] * m_len
            st = []
            for i in range(m_len):
                d = (int(wd) >> (2 * i)) & 3
                if d == 1:
                    st.append(i)
                elif d == 2:
                    j = st.pop()
                    pr[i] = j
                    pr[j] = i
            ms.append(pr)
        n = len(pats)
        mat = np.zeros((n, n), dtype=np.float64)
        for i in range(n):
            m1 = ms[i]
            for j in range(n):
                m2 = ms[j]
                cur, cnt, turn = 0, 0, 0
                while True:
                    cur = m1[cur] if turn == 0 else m2[cur]
                    cnt += 1
                    turn ^= 1
                    if cur == 0:
                        break
                if cnt == m_len:
                    mat[i, j] = 1.0
        G0[k], P0[k] = mat, pats

    G2, P2_v2, P2_v0 = {}, {}, {}
    for k in range(max_k):
        m_len = 2 * k + 2
        p0 = P0[k + 1]
        p2 = []

        def r2(pos, depth, op, acc, p2=p2):
            rem = pos + 1
            if depth > rem or op > rem - depth or (rem - depth - op) % 2 != 0:
                return
            if pos == -1:
                if depth == 0 and op == 0:
                    p2.append(acc)
                return
            sh = 2 * pos
            if depth > 0:
                r2(pos - 1, depth - 1, op, acc | (1 << sh))
            if depth + 1 <= rem - 1:
                r2(pos - 1, depth + 1, op, acc | (2 << sh))
            if depth == 0 and op > 0:
                r2(pos - 1, 0, op - 1, acc | (3 << sh))

        r2(m_len - 1, 0, 2, 0)
        p2 = np.array(p2, dtype=np.int64)

        def to_m(pats_arr, m_len=m_len):
            ms, ops = [], []
            for wd in pats_arr:
                pr = [-1] * m_len
                st = []
                o = []
                for i in range(m_len):
                    d = (int(wd) >> (2 * i)) & 3
                    if d == 1:
                        st.append(i)
                    elif d == 2:
                        j = st.pop()
                        pr[i] = j
                        pr[j] = i
                    elif d == 3:
                        o.append(i)
                ms.append(pr)
                ops.append(o)
            return ms, ops

        m0, _ = to_m(p0)
        m2, o2 = to_m(p2)
        mat = np.zeros((len(p2), len(p0)), dtype=np.float64)
        for i in range(len(p2)):
            a, b = o2[i]
            for j in range(len(p0)):
                cur, cnt, turn = a, 1, 0
                while True:
                    nxt = m0[j][cur] if turn == 0 else m2[i][cur]
                    if nxt == -1:
                        break
                    cur = nxt
                    cnt += 1
                    turn ^= 1
                if cnt == m_len and cur == b:
                    mat[i, j] = 1.0
        G2[k], P2_v2[k], P2_v0[k] = mat, p2, p0
    return G1, P1, G0, P0, G2, P2_v2, P2_v0


def build_col_ops_sorted(words, w, words0=None):
    """Precompute column transition arrays sorted by destination for cache-friendly bincount,
    asserting max in-degree <= 8 on every column."""
    L = w + 1
    N = len(words)
    all_idx = np.arange(N, dtype=np.int32)
    ops = []
    for c in range(w):
        h = (words >> (2 * c)) & 3
        a = (words >> (2 * (c + 1))) & 3
        clr = ~((np.int64(3) << (2 * c)) | (np.int64(3) << (2 * (c + 1))))
        base = words & clr
        m0 = (h == 0) & (a == 0)
        stay = all_idx[m0]
        srcs, dsts = [], []

        def add_t(mask_or_idx, t_words, srcs=srcs, dsts=dsts):
            if len(t_words) == 0:
                return
            s = all_idx[mask_or_idx] if mask_or_idx.dtype == bool else mask_or_idx
            d = np.searchsorted(words, t_words).astype(np.int32)
            assert np.array_equal(words[d], t_words)
            srcs.append(s)
            dsts.append(d)

        if c < w - 1 and np.any(m0):
            add_t(m0, base[m0] | (np.int64(1) << (2 * c)) | (np.int64(2) << (2 * (c + 1))))
        m1 = (h != 0) ^ (a != 0)
        if np.any(m1):
            tok = np.where(h[m1] != 0, h[m1], a[m1])
            b1 = base[m1]
            add_t(m1, b1 | (tok << (2 * c)))
            if c < w - 1:
                add_t(m1, b1 | (tok << (2 * (c + 1))))

        mrg_s = np.empty(0, np.int32)
        mrg_d0 = np.empty(0, np.int32)
        m2 = (h != 0) & (a != 0)
        if np.any(m2):
            idx2 = all_idx[m2]
            h2, a2, w2, b2 = h[m2], a[m2], words[m2], base[m2]
            s21 = (h2 == 2) & (a2 == 1)
            if np.any(s21):
                add_t(idx2[s21], b2[s21])
            s11 = (h2 == 1) & (a2 == 1)
            if np.any(s11):
                p = find_partner_vec(w2[s11], c + 1, +1, L)
                add_t(idx2[s11], (b2[s11] & ~(np.int64(3) << (2 * p))) | (np.int64(1) << (2 * p)))
            s22 = (h2 == 2) & (a2 == 2)
            if np.any(s22):
                p = find_partner_vec(w2[s22], c, -1, L)
                add_t(idx2[s22], (b2[s22] & ~(np.int64(3) << (2 * p))) | (np.int64(2) << (2 * p)))
            s31 = (h2 == 3) & (a2 == 1)
            if np.any(s31):
                p = find_partner_vec(w2[s31], c + 1, +1, L)
                add_t(idx2[s31], (b2[s31] & ~(np.int64(3) << (2 * p))) | (np.int64(3) << (2 * p)))
            s23 = (h2 == 2) & (a2 == 3)
            if np.any(s23):
                p = find_partner_vec(w2[s23], c, -1, L)
                add_t(idx2[s23], (b2[s23] & ~(np.int64(3) << (2 * p))) | (np.int64(3) << (2 * p)))
            if words0 is not None:
                s33 = (h2 == 3) & (a2 == 3)
                if np.any(s33):
                    mrg_s = idx2[s33]
                    mrg_d0 = np.searchsorted(words0, b2[s33]).astype(np.int32)
                    assert np.array_equal(words0[mrg_d0], b2[s33])

        z_src = np.concatenate(srcs) if srcs else np.empty(0, np.int32)
        z_dst = np.concatenate(dsts) if dsts else np.empty(0, np.int32)
        if len(z_dst):
            assert int(np.max(np.bincount(z_dst, minlength=N))) <= 8
            ord_ = np.argsort(z_dst, kind="mergesort")
            z_src, z_dst = z_src[ord_], z_dst[ord_]
        if words0 is not None:
            if len(mrg_d0):
                assert int(np.max(np.bincount(mrg_d0, minlength=len(words0)))) <= 8
                ord_ = np.argsort(mrg_d0, kind="mergesort")
                mrg_s, mrg_d0 = mrg_s[ord_], mrg_d0[ord_]
            ops.append((stay, z_src, z_dst, mrg_s, mrg_d0))
        else:
            ops.append((stay, z_src, z_dst))
    return ops


def precompute_attach_L(rb_words, W_target, w, forbid_star_merge=False, pair_stars_to_v0=False, W0_target=None):
    """Precompute static sorted (src, dst, fan, N_out) arrays for left-port attachment at column 0."""
    L = w + 1
    N_in = len(rb_words)
    all_i = np.arange(N_in, dtype=np.int32)
    ws = rb_words << 2
    a0 = (ws >> 2) & 3
    base0 = ws & ~(np.int64(3) << 2)
    t_srcs, t_dsts, m0_srcs, m0_dsts = [], [], [], []

    def emit(idx_sub, tw_raw):
        if len(tw_raw) == 0:
            return
        if pair_stars_to_v0:
            tw0 = pair_two_stars_to_v0(tw_raw, L)
            d = np.searchsorted(W0_target, tw0).astype(np.int32)
            assert np.array_equal(W0_target[d], tw0)
            m0_srcs.append(idx_sub)
            m0_dsts.append(d)
        else:
            d = np.searchsorted(W_target, tw_raw).astype(np.int32)
            assert np.array_equal(W_target[d], tw_raw)
            t_srcs.append(idx_sub)
            t_dsts.append(d)

    m0 = a0 == 0
    if np.any(m0):
        idx = all_i[m0]
        emit(idx, base0[m0] | np.int64(3))
        if w > 1:
            emit(idx, base0[m0] | (np.int64(3) << 2))
    m1 = a0 == 1
    if np.any(m1):
        idx = all_i[m1]
        pp = find_partner_vec(ws[m1], 1, +1, L)
        tw = (base0[m1] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))
        emit(idx, tw)
    m3 = a0 == 3
    if np.any(m3) and not forbid_star_merge:
        idx = all_i[m3]
        d = np.searchsorted(W0_target, base0[m3]).astype(np.int32)
        assert np.array_equal(W0_target[d], base0[m3])
        m0_srcs.append(idx)
        m0_dsts.append(d)

    def pack(srcs, dsts, N_out):
        if not srcs:
            return np.empty(0, np.int32), np.empty(0, np.int32), 0, N_out
        s = np.concatenate(srcs)
        d = np.concatenate(dsts)
        ord_ = np.argsort(d, kind="mergesort")
        s, d = s[ord_], d[ord_]
        fan = int(np.max(np.bincount(d, minlength=N_out), initial=0))
        assert fan <= 16
        return s, d, fan, N_out

    res_t = pack(t_srcs, t_dsts, len(W_target)) if W_target is not None else None
    res_m0 = pack(m0_srcs, m0_dsts, len(W0_target)) if W0_target is not None else None
    return res_t, res_m0


def precompute_attach_R(W_in, w, mode, W_out):
    """Precompute static sorted (src, dst, fan, N_out) arrays for right-port attachment at column w-1."""
    L = w + 1
    N_in = len(W_in)
    all_i = np.arange(N_in, dtype=np.int32)
    hr = (W_in >> (2 * (w - 1))) & 3
    ar = (W_in >> (2 * w)) & 3
    clr = ~((np.int64(3) << (2 * (w - 1))) | (np.int64(3) << (2 * w)))
    base = W_in & clr

    def pack(srcs, dsts, N_out):
        if not srcs:
            return np.empty(0, np.int32), np.empty(0, np.int32), 0, N_out
        s = np.concatenate(srcs)
        d = np.concatenate(dsts)
        ord_ = np.argsort(d, kind="mergesort")
        s, d = s[ord_], d[ord_]
        fan = int(np.max(np.bincount(d, minlength=N_out), initial=0))
        assert fan <= 16
        return s, d, fan, N_out

    if mode == "v1_to_v2_and_mrg0":
        rb2_w, rb0_w = W_out
        s2, d2, s0, d0 = [], [], [], []
        m = (hr == 0) & (ar == 0)
        if np.any(m):
            tw = base[m] | (np.int64(3) << (2 * (w - 1)))
            d = np.searchsorted(rb2_w, tw).astype(np.int32)
            assert np.array_equal(rb2_w[d], tw)
            s2.append(all_i[m])
            d2.append(d)
        m = (hr == 2) & (ar == 0)
        if np.any(m):
            pp = find_partner_vec(W_in[m], w - 1, -1, L)
            tw = (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))
            d = np.searchsorted(rb2_w, tw).astype(np.int32)
            assert np.array_equal(rb2_w[d], tw)
            s2.append(all_i[m])
            d2.append(d)
        m = (hr == 0) & (ar == 2)
        if np.any(m):
            pp = find_partner_vec(W_in[m], w, -1, L)
            tw = (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))
            d = np.searchsorted(rb2_w, tw).astype(np.int32)
            assert np.array_equal(rb2_w[d], tw)
            s2.append(all_i[m])
            d2.append(d)
        m = ((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))
        if np.any(m):
            d = np.searchsorted(rb0_w, base[m]).astype(np.int32)
            assert np.array_equal(rb0_w[d], base[m])
            s0.append(all_i[m])
            d0.append(d)
        return pack(s2, d2, len(rb2_w)), pack(s0, d0, len(rb0_w))

    srcs, dsts = [], []

    def emit_pos(idx_sub, sub_b, new_p):
        if len(idx_sub) == 0:
            return
        if mode == "v0_to_v1":
            tw = (sub_b & ~(np.int64(3) << (2 * new_p))) | (np.int64(3) << (2 * new_p))
        elif mode == "v1_pair_to_v0":
            tw2 = (sub_b & ~(np.int64(3) << (2 * new_p))) | (np.int64(3) << (2 * new_p))
            tw = pair_two_stars_to_v0(tw2, w)
        elif mode == "v2_pair_r_to_v1":
            tw = pair_right_star_and_pos(sub_b, new_p, w)
        d = np.searchsorted(W_out, tw).astype(np.int32)
        assert np.array_equal(W_out[d], tw)
        srcs.append(idx_sub)
        dsts.append(d)

    m = (hr == 0) & (ar == 0)
    if np.any(m):
        emit_pos(all_i[m], base[m], np.full(int(np.sum(m)), w - 1, dtype=np.int32))
    m = (hr == 2) & (ar == 0)
    if np.any(m):
        emit_pos(all_i[m], base[m], find_partner_vec(W_in[m], w - 1, -1, L))
    m = (hr == 0) & (ar == 2)
    if np.any(m):
        emit_pos(all_i[m], base[m], find_partner_vec(W_in[m], w, -1, L))
    return pack(srcs, dsts, len(W_out))


def apply_packed(vec_f, packed, z_b, up):
    """Higham-rigorous zero-preserving port attachment via precomputed static map."""
    s, d, fan, N_out = packed
    if len(s) == 0:
        return np.zeros(N_out, dtype=np.float64)
    res = np.bincount(d, weights=vec_f[s], minlength=N_out)
    fac = (1.0 + (2.0 * fan + 12.0) * EPS_U) if up else (1.0 - (2.0 * fan + 12.0) * EPS_U)
    if up:
        nz = res > 0.0
        res *= z_b
        res *= fac
        res[nz] += SUBNORM_PAD
        return res
    res *= z_b
    res *= fac
    res -= SUBNORM_PAD
    np.maximum(0.0, res, out=res)
    return res


def bincount_step_inplace(vec, stay, zs, zd, N, z_fac, fac_add, up):
    """Single-allocation in-place column step with exact Higham (2nd ed., Section 3.1, Lemma 3.1) bounds
    (max fan-in <= 8 verified at operator build time; z_fac verified via Fraction)."""
    if len(zs):
        nxt = np.bincount(zd, weights=vec[zs], minlength=N)
        if up:
            nz = nxt > 0.0
            nxt *= z_fac
            if len(stay):
                nxt[stay] += vec[stay]
            nxt *= fac_add
            nxt[nz] += SUBNORM_PAD
        else:
            nxt *= z_fac
            if len(stay):
                nxt[stay] += vec[stay]
            nxt *= fac_add
            nxt -= SUBNORM_PAD
            np.maximum(0.0, nxt, out=nxt)
        return nxt
    nxt = np.zeros(N, dtype=np.float64)
    if len(stay):
        nxt[stay] = vec[stay]
    return nxt


def solve_bw_and_3port_certified(
    w, G, p, q, need_upper, G1, P1, G0, P0, G2, P2_v2, P2_v0, need_A_lo=True, need_A_hi=True
):
    """Compute certified [lo, hi] enclosures for B_w(z) and A_w(a, b) at exact z = p/q."""
    t0 = time.time()
    if w == 1:
        zf = Fraction(p, q)
        bw_ex = zf * (1 + zf) / (1 - zf)
        bl = float(bw_ex)
        while Fraction(bl) > bw_ex:
            bl = float(np.nextafter(bl, 0.0))
        bh = float(bw_ex)
        while Fraction(bh) < bw_ex:
            bh = float(np.nextafter(bh, np.inf))
        A_lo = np.zeros((G, G), dtype=np.float64)
        A_hi = np.zeros((G, G), dtype=np.float64)
        for a in range(1, G + 1):
            za2 = zf ** (a + 2)
            for b in range(1, G + 1):
                val = za2 * (1 + zf - (zf**b)) / (1 - zf)
                fl = float(val)
                while Fraction(fl) > val:
                    fl = float(np.nextafter(fl, 0.0))
                fh = float(val)
                while Fraction(fh) < val:
                    fh = float(np.nextafter(fh, np.inf))
                A_lo[a - 1, b - 1] = fl
                A_hi[a - 1, b - 1] = fh
        return (
            bl,
            (bh if need_upper else None),
            (A_lo if need_A_lo else None),
            (A_hi if (need_upper and need_A_hi) else None),
            time.time() - t0,
        )

    assert G >= 2
    L = w + 1
    z_lo, z_hi = z_interval(p, q)
    z_fac_lo, z_fac_hi = exact_z_facs(p, q)
    fac_add_lo = 1.0 - 6.0 * EPS_U
    fac_add_hi = 1.0 + 6.0 * EPS_U
    M0 = min(60, 20 + 2 * w) + 10
    M1 = min(135, 35 + 6 * w) + 38

    W0 = gen_words(L, 0)
    N0 = len(W0)
    rb0_mask = ((W0 >> (2 * w)) & 3) == 0
    rb0_w = W0[rb0_mask]
    rb0_idx = np.flatnonzero(rb0_mask).astype(np.int32)
    sh0_idx = np.searchsorted(W0, rb0_w << 2).astype(np.int32)
    ops0 = build_col_ops_sorted(W0, w)

    W1 = gen_words(L, 1)
    N1 = len(W1)
    rb1_mask = ((W1 >> (2 * w)) & 3) == 0
    rb1_w = W1[rb1_mask]
    rb1_idx = np.flatnonzero(rb1_mask).astype(np.int32)
    sh1_idx = np.searchsorted(W1, rb1_w << 2).astype(np.int32)
    ops1 = build_col_ops_sorted(W1, w)
    mir1_idx = np.searchsorted(rb1_w, mirror_words(rb1_w, w)).astype(np.int32)

    W2 = gen_words(L, 2) if (need_A_lo or need_A_hi) else None
    N2 = len(W2) if W2 is not None else 0
    if W2 is not None:
        rb2_mask = ((W2 >> (2 * w)) & 3) == 0
        rb2_w = W2[rb2_mask]
        rb2_idx = np.flatnonzero(rb2_mask).astype(np.int32)
        sh2_idx = np.searchsorted(W2, rb2_w << 2).astype(np.int32)
        ops2 = build_col_ops_sorted(W2, w, words0=W0) if (w < 15 or need_upper) else None
    else:
        rb2_w = rb2_idx = sh2_idx = ops2 = None

    m0_arr, p0_arr, cnt0 = compress_occ(rb0_w, w)
    m1_arr, p1_arr, cnt1 = compress_occ(rb1_w, w)

    attL_0_to_1, _ = precompute_attach_L(rb0_w, W1, w)
    if need_A_lo or need_A_hi:
        _, attL_1_pair_0 = precompute_attach_L(
            rb1_w, None, w, forbid_star_merge=True, pair_stars_to_v0=True, W0_target=W0
        )
        attL_1_to_2, attL_1_mrg_0 = precompute_attach_L(
            rb1_w, W2, w, forbid_star_merge=False, pair_stars_to_v0=False, W0_target=W0
        )
        attR_1_pair_0 = precompute_attach_R(W1, w, "v1_pair_to_v0", rb0_w)
        attR_1_to_2, attR_1_mrg_0 = precompute_attach_R(W1, w, "v1_to_v2_and_mrg0", (rb2_w, rb0_w))
        attR_0_to_1 = precompute_attach_R(W0, w, "v0_to_v1", rb1_w)
        attR_2_to_1 = precompute_attach_R(W2, w, "v2_pair_r_to_v1", rb1_w)

    # Free rb2_w right away (no longer needed once static maps exist)
    rb2_w = None

    def apply_col_range(vec, ops, N, c0, c1, z_fac, fac_add, up):
        for c in range(c0, c1):
            stay, zs, zd = ops[c]
            vec = bincount_step_inplace(vec, stay, zs, zd, N, z_fac, fac_add, up)
        return vec

    def apply_row(cur_rb, sh_idx, rb_idx, ops, N, z_fac, fac_add, up):
        vec = np.zeros(N, dtype=np.float64)
        vec[sh_idx] = cur_rb
        vec = apply_col_range(vec, ops, N, 0, len(ops), z_fac, fac_add, up)
        return vec[rb_idx]

    def glue_chunked(A_mat, U_arr, D_arr, m_arr, p_arr, cnt_arr, G_dict, P_dict, k_range, m_len_fn, mm, a_fn):
        CHUNK = 256
        for k in k_range:
            m_len = m_len_fn(k)
            idx_k = np.flatnonzero(cnt_arr == m_len)
            if len(idx_k) == 0:
                continue
            u_masks = np.unique(m_arr[idx_k])
            col_all = np.searchsorted(u_masks, m_arr[idx_k])
            row_all = np.searchsorted(P_dict[k], p_arr[idx_k])
            n_p = len(P_dict[k])
            n_m_tot = len(u_masks)
            Gk = G_dict[k]
            for c0 in range(0, n_m_tot, CHUNK):
                c1 = min(c0 + CHUNK, n_m_tot)
                n_m = c1 - c0
                sel = (col_all >= c0) & (col_all < c1)
                if not np.any(sel):
                    continue
                ix = idx_k[sel]
                rr = row_all[sel]
                cc = col_all[sel] - c0
                U_blk = np.zeros((G, n_p * n_m), dtype=np.float64)
                D_blk = np.zeros((n_p, G * n_m), dtype=np.float64)
                U_blk[:, rr * n_m + cc] = U_arr[:, ix]
                for g in range(G):
                    D_blk[rr, g * n_m + cc] = D_arr[g, ix]
                GD = mm(Gk, D_blk)
                GD_mat = GD.reshape(n_p, G, n_m).transpose(1, 0, 2).reshape(G, n_p * n_m)
                A_mat = a_fn(A_mat, mm(U_blk, GD_mat.T))
        return A_mat

    def run_pass(up, need_A):
        nonlocal ops1, ops2, W2
        z_b = z_hi if up else z_lo
        z_fac = z_fac_hi if up else z_fac_lo
        fac_add = fac_add_hi if up else fac_add_lo
        mm = mm_hi if up else mm_lo
        s_fn = sum_hi if up else sum_lo
        a_fn = add_hi if up else add_lo
        smul = scalar_mul_hi if up else scalar_mul_lo

        # 1. u0 = (I - T_0)^{-1} e_empty
        u0_f = np.zeros(len(rb0_w), dtype=np.float64)
        cur0 = np.zeros(len(rb0_w), dtype=np.float64)
        cur0[0] = 1.0
        for _ in range(M0):
            u0_f = a_fn(u0_f, cur0)
            nxt0 = apply_row(cur0, sh0_idx, rb0_idx, ops0, N0, z_fac, fac_add, up)
            nxt0[0] = 0.0
            cur0 = nxt0
        u0_f = a_fn(u0_f, cur0)
        if up:
            nxt0 = apply_row(cur0, sh0_idx, rb0_idx, ops0, N0, z_fac, fac_add, True)
            nxt0[0] = 0.0
            u0_f = add_exact_geom_tail_hi_f(u0_f, cur0, nxt0, f"V0 w={w}")

        # 2. f1, b1, F1
        v1_L = apply_packed(u0_f, attL_0_to_1, z_b, up)
        v1_L_mid = apply_col_range(v1_L, ops1, N1, 1, w - 1, z_fac, fac_add, up)
        f1_f = apply_col_range(v1_L_mid, ops1, N1, w - 1, w, z_fac, fac_add, up)[rb1_idx]
        b1_f = f1_f[mir1_idx]

        F1_f = np.zeros(len(rb1_w), dtype=np.float64)
        cur1 = f1_f.copy()
        for _ in range(M1):
            F1_f = a_fn(F1_f, cur1)
            cur1 = apply_row(cur1, sh1_idx, rb1_idx, ops1, N1, z_fac, fac_add, up)
        F1_f = a_fn(F1_f, cur1)
        if up:
            nxt1 = apply_row(cur1, sh1_idx, rb1_idx, ops1, N1, z_fac, fac_add, True)
            F1_f = add_exact_geom_tail_hi_f(F1_f, cur1, nxt1, f"V1 w={w}")

        # 3. B_w = B_same + 2 * B_lt
        nz_r = np.flatnonzero(v1_L_mid != 0.0)
        ws_r = W1[nz_r]
        vs_r_f = smul(z_b, v1_L_mid[nz_r])
        hr = (ws_r >> (2 * (w - 1))) & 3
        ar = (ws_r >> (2 * w)) & 3
        clr_r = ~((np.int64(3) << (2 * (w - 1))) | (np.int64(3) << (2 * w)))
        base_r = ws_r & clr_r
        m_mrg = (((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))) & (base_r == 0)
        B_same = s_fn(vs_r_f[m_mrg])

        v2_w_l, v2_v_l = [], []
        m_00 = (hr == 0) & (ar == 0)
        if np.any(m_00):
            v2_w_l.append(base_r[m_00] | (np.int64(3) << (2 * (w - 1))))
            v2_v_l.append(vs_r_f[m_00])
        m_20 = (hr == 2) & (ar == 0)
        if np.any(m_20):
            pp = find_partner_vec(ws_r[m_20], w - 1, -1, L)
            v2_w_l.append((base_r[m_20] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp)))
            v2_v_l.append(vs_r_f[m_20])
        m_02 = (hr == 0) & (ar == 2)
        if np.any(m_02):
            pp = find_partner_vec(ws_r[m_02], w, -1, L)
            v2_w_l.append((base_r[m_02] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp)))
            v2_v_l.append(vs_r_f[m_02])

        if v2_w_l:
            g2_w = np.concatenate(v2_w_l)
            g2_vf = np.concatenate(v2_v_l)
            m2_a, p2_a, cnt2 = compress_occ(g2_w, w)
            for k in range(w // 2):
                m_len = 2 * k + 2
                i2 = np.flatnonzero(cnt2 == m_len)
                i0 = np.flatnonzero(cnt0 == m_len)
                if len(i2) == 0 or len(i0) == 0:
                    continue
                u_masks = np.unique(m0_arr[i0])
                Y = np.zeros((len(P2_v0[k]), len(u_masks)), dtype=np.float64)
                Y[np.searchsorted(P2_v0[k], p0_arr[i0]), np.searchsorted(u_masks, m0_arr[i0])] = u0_f[i0]
                n_p2 = len(P2_v2[k])
                n_m = len(u_masks)
                flat = np.searchsorted(P2_v2[k], p2_a[i2]) * n_m + np.searchsorted(u_masks, m2_a[i2])
                if up:
                    X_g = bins_upper(flat, weights=g2_vf[i2], minlength=n_p2 * n_m).reshape(n_p2, n_m)
                else:
                    fan = int(np.max(np.bincount(flat), initial=0))
                    a_b = np.bincount(flat, weights=g2_vf[i2], minlength=n_p2 * n_m)
                    X_g = np.maximum(0.0, a_b * (1.0 - (2 * fan + 16) * EPS_U) - MM_PAD).reshape(n_p2, n_m)
                B_same = float(a_fn(B_same, s_fn(mm(G2[k], Y) * X_g)))

        B_lt = 0.0
        for k in range((w + 1) // 2):
            m_len = 2 * k + 1
            i1 = np.flatnonzero(cnt1 == m_len)
            if len(i1) == 0:
                continue
            u_masks = np.unique(m1_arr[i1])
            col = np.searchsorted(u_masks, m1_arr[i1])
            row = np.searchsorted(P1[k], p1_arr[i1])
            X_g = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            Y_g = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            X_g[row, col] = F1_f[i1]
            Y_g[row, col] = b1_f[i1]
            B_lt = float(a_fn(B_lt, s_fn(mm(G1[k], Y_g) * X_g)))
        Bw = float(a_fn(B_same, 2.0 * B_lt))
        del u0_f, nz_r, ws_r, vs_r_f, base_r, v2_w_l, v2_v_l
        if not need_A:
            return Bw, None

        # 4. A_w Case 1 (y_L <= a - 1)
        v1_tmp = np.zeros(N1, dtype=np.float64)
        v1_tmp[sh1_idx] = F1_f
        v1_tmp = apply_col_range(v1_tmp, ops1, N1, 0, w - 1, z_fac, fac_add, up)
        cur_u0 = a_fn(
            apply_packed(v1_tmp, attR_1_pair_0, z_b, up),
            apply_packed(v1_L_mid, attR_1_pair_0, z_b, up),
        )
        cur_u1 = b1_f.copy()
        U0_bot = np.zeros((G, len(rb0_w)), dtype=np.float64)
        # Use binary32 only for storage of two lower arrays at width 15.
        # All later uses convert back to binary64 before any arithmetic.
        narrow = w == 15 and not up
        dtype1 = np.float32 if narrow else np.float64

        def store_down(vec):
            if not narrow:
                return vec
            a32 = vec.astype(np.float32)
            high = a32 > vec
            a32[high] = np.nextafter(a32[high], np.float32(0))
            assert np.all((0 <= a32) & (a32 <= vec))
            return a32

        U1_bot = np.zeros((G, len(rb1_w)), dtype=dtype1)
        for a in range(1, G + 1):
            U0_bot[a - 1] = cur_u0
            U1_bot[a - 1] = store_down(cur_u1)
            if a < G:
                nxt_u0 = apply_row(cur_u0, sh0_idx, rb0_idx, ops0, N0, z_fac, fac_add, up)
                inj_v0 = apply_packed(cur_u1, attL_1_pair_0, z_b, up)
                inj_v0 = apply_col_range(inj_v0, ops0, N0, 1, w, z_fac, fac_add, up)[rb0_idx]
                cur_u0 = a_fn(nxt_u0, inj_v0)
                cur_u1 = apply_row(cur_u1, sh1_idx, rb1_idx, ops1, N1, z_fac, fac_add, up)

        D0_top = np.zeros((G, len(rb0_w)), dtype=np.float64)
        for b in range(1, G + 1):
            v1_t = np.zeros(N1, dtype=np.float64)
            v1_t[sh1_idx] = U1_bot[b - 1]
            v1_t = apply_col_range(v1_t, ops1, N1, 0, w - 1, z_fac, fac_add, up)
            D0_top[b - 1] = apply_packed(v1_t, attR_1_pair_0, z_b, up)

        A_mat = np.zeros((G, G), dtype=np.float64)
        A_mat = glue_chunked(
            A_mat, U0_bot, D0_top, m0_arr, p0_arr, cnt0, G0, P0, range(1, w // 2 + 1), lambda k: 2 * k, mm, a_fn
        )
        del U0_bot, D0_top, v1_t, cur_u0, cur_u1

        if ops2 is None:
            assert not need_upper
            ops1 = None
            gc.collect()
            ops2 = build_col_ops_sorted(W2, w, words0=W0)
            W2 = None
            gc.collect()

        # 5. A_w Case 2 (y_L >= a)
        cur2 = a_fn(
            apply_packed(v1_tmp, attR_1_to_2, z_b, up),
            apply_packed(v1_L_mid, attR_1_to_2, z_b, up),
        )
        cur0_c2 = a_fn(
            apply_packed(v1_tmp, attR_1_mrg_0, z_b, up),
            apply_packed(v1_L_mid, attR_1_mrg_0, z_b, up),
        )
        del v1_tmp, v1_L_mid, v1_L, F1_f, b1_f, f1_f

        D1_top = np.zeros((G, len(rb1_w)), dtype=dtype1)
        for b in range(1, G + 1):
            v2_r = np.zeros(N2, dtype=np.float64)
            v2_r[sh2_idx] = cur2
            v0_r = np.zeros(N0, dtype=np.float64)
            v0_r[sh0_idx] = cur0_c2

            s0, zs0, zd0 = ops0[0]
            n0 = bincount_step_inplace(v0_r, s0, zs0, zd0, N0, z_fac, fac_add, up)
            s2, zs2, zd2, ms, md0 = ops2[0]
            n2 = bincount_step_inplace(v2_r, s2, zs2, zd2, N2, z_fac, fac_add, up)
            if len(ms):
                m_add = np.bincount(md0, weights=v2_r[ms], minlength=N0)
                if up:
                    nz_m = m_add > 0.0
                    m_add *= z_fac
                    n0 += m_add
                    n0 *= fac_add
                    n0[nz_m] += SUBNORM_PAD
                else:
                    m_add *= z_fac
                    n0 += m_add
                    n0 *= fac_add
                    n0 -= SUBNORM_PAD
                    np.maximum(0.0, n0, out=n0)

            v2_inj = apply_packed(U1_bot[b - 1].astype(np.float64, copy=False), attL_1_to_2, z_b, up)
            v0_inj = apply_packed(U1_bot[b - 1].astype(np.float64, copy=False), attL_1_mrg_0, z_b, up)
            v0_tot = a_fn(n0, v0_inj)
            v2_tot = a_fn(n2, v2_inj)
            for c in range(1, w - 1):
                s0, zs0, zd0 = ops0[c]
                n0 = bincount_step_inplace(v0_tot, s0, zs0, zd0, N0, z_fac, fac_add, up)
                s2, zs2, zd2, ms, md0 = ops2[c]
                n2 = bincount_step_inplace(v2_tot, s2, zs2, zd2, N2, z_fac, fac_add, up)
                if len(ms):
                    m_add = np.bincount(md0, weights=v2_tot[ms], minlength=N0)
                    if up:
                        nz_m = m_add > 0.0
                        m_add *= z_fac
                        n0 += m_add
                        n0 *= fac_add
                        n0[nz_m] += SUBNORM_PAD
                    else:
                        m_add *= z_fac
                        n0 += m_add
                        n0 *= fac_add
                        n0 -= SUBNORM_PAD
                        np.maximum(0.0, n0, out=n0)
                v0_tot, v2_tot = n0, n2
            D1_top[b - 1] = store_down(a_fn(
                apply_packed(v0_tot, attR_0_to_1, z_b, up),
                apply_packed(v2_tot, attR_2_to_1, z_b, up),
            ))
            if b < G:
                s0, zs0, zd0 = ops0[w - 1]
                n0 = bincount_step_inplace(v0_tot, s0, zs0, zd0, N0, z_fac, fac_add, up)
                s2, zs2, zd2, ms, md0 = ops2[w - 1]
                n2 = bincount_step_inplace(v2_tot, s2, zs2, zd2, N2, z_fac, fac_add, up)
                if len(ms):
                    m_add = np.bincount(md0, weights=v2_tot[ms], minlength=N0)
                    if up:
                        nz_m = m_add > 0.0
                        m_add *= z_fac
                        n0 += m_add
                        n0 *= fac_add
                        n0[nz_m] += SUBNORM_PAD
                    else:
                        m_add *= z_fac
                        n0 += m_add
                        n0 *= fac_add
                        n0 -= SUBNORM_PAD
                        np.maximum(0.0, n0, out=n0)
                cur2 = n2[rb2_idx]
                cur0_c2 = n0[rb0_idx]

        if w >= 15 and not need_upper:
            ops2 = None
        del v2_r, v0_r, v2_tot, v0_tot, v2_inj, v0_inj, n0, n2, cur2, cur0_c2
        A_mat = glue_chunked(
            A_mat, U1_bot, D1_top, m1_arr, p1_arr, cnt1, G1, P1, range((w + 1) // 2), lambda k: 2 * k + 1, mm, a_fn
        )
        return Bw, A_mat

    B_lo, A_lo = run_pass(False, need_A_lo)
    B_hi, A_hi = run_pass(True, need_A_hi) if need_upper else (None, None)
    return B_lo, B_hi, A_lo, A_hi, time.time() - t0


# ==============================================================================
# PART 2: MOTZKIN-WORD COLUMN-BY-COLUMN B^(u)_{33} ENGINE (u = 1..9)
# ==============================================================================


def color_layers(src, dst):
    """Partition edges (src, dst) into minimal disjoint-destination layers."""
    if len(dst) == 0:
        return [], 0
    order = np.argsort(dst, kind="mergesort")
    d_s = dst[order]
    s_s = src[order]
    n = len(d_s)
    is_new = np.empty(n, dtype=bool)
    is_new[0] = True
    is_new[1:] = d_s[1:] != d_s[:-1]
    starts = np.flatnonzero(is_new)
    counts = np.diff(np.append(starts, n))
    max_fan = int(counts.max())
    group_start = np.repeat(starts, counts)
    rank = np.arange(n, dtype=np.int32) - group_start
    layers = []
    for r in range(max_fan):
        m = rank == r
        layers.append((s_s[m].astype(np.int32), d_s[m].astype(np.int32)))
    return layers, max_fan


class SparseOp:
    """Disjoint-destination layered sparse transition operator (weight-1 stay + weight-z step)."""

    def __init__(self, N_in, N_out, stay_src=None, stay_dst=None, z_src=None, z_dst=None):
        self.N_in = N_in
        self.N_out = N_out
        if stay_src is None:
            stay_src = np.empty(0, dtype=np.int32)
            stay_dst = np.empty(0, dtype=np.int32)
        if z_src is None:
            z_src = np.empty(0, dtype=np.int32)
            z_dst = np.empty(0, dtype=np.int32)
        self.stay_fwd, self.stay_fwd_fan = color_layers(stay_src, stay_dst)
        self.stay_bwd, self.stay_bwd_fan = color_layers(stay_dst, stay_src)
        self.z_fwd, self.z_fwd_fan = color_layers(z_src, z_dst)
        self.z_bwd, self.z_bwd_fan = color_layers(z_dst, z_src)


def apply_op_rig(op, x, z_b, up, trans=False):
    """Exact per-column Higham outward-rounded application of SparseOp on axis 0 of x >= 0."""
    z_layers = op.z_bwd if trans else op.z_fwd
    s_layers = op.stay_bwd if trans else op.stay_fwd
    n_out = op.N_in if trans else op.N_out
    shape = (n_out,) + x.shape[1:]
    out = np.zeros(shape, dtype=np.float64)
    k_z = len(z_layers)
    k_s = len(s_layers)
    has_tmp = False
    if k_z:
        tmp = np.zeros(shape, dtype=np.float64)
        for s, d in z_layers:
            tmp[d] += x[s]
        out += z_b * tmp
        has_tmp = True
    for s, d in s_layers:
        out[d] += x[s]
    k_tot = k_z + k_s
    if up:
        fac = 1.0 + (2 * k_tot + 8) * EPS_U
        out *= fac
        if has_tmp:
            out += np.where(tmp > 0.0, SUBNORM_PAD, 0.0)
    else:
        fac = 1.0 - (2 * k_tot + 8) * EPS_U
        out *= fac
        if has_tmp:
            out = np.maximum(0.0, out - SUBNORM_PAD)
    return out


class FastB33Engine:
    """Vectorized Motzkin-word column-by-column B^(u)_{33} engine.
    Row-boundary states have length u + 2 (slot 0 = left_wire, 1..u = interior, u+1 = right_wire);
    interior sweep states have length u + 3 (slot 0 = left_wire, 1..u+1 = interior+h, u+2 = right_wire).
    Exterior ray occupations (lo, ro) are invariant across columns 0..u-1."""

    def __init__(self, u):
        self.u = u
        L_rb = u + 2
        L_in = u + 3

        self.rb_words = {}
        self.in_words = {}
        for n_open in (0, 1, 2):
            w_rb = gen_words(L_rb, n_open)
            l_rb = ((w_rb & 3) != 0).astype(np.int32)
            r_rb = (((w_rb >> (2 * (L_rb - 1))) & 3) != 0).astype(np.int32)
            for lo in (0, 1):
                for ro in (0, 1):
                    self.rb_words[n_open, lo, ro] = w_rb[(l_rb == lo) & (r_rb == ro)]

            w_in = gen_words(L_in, n_open)
            l_in = ((w_in & 3) != 0).astype(np.int32)
            r_in = (((w_in >> (2 * (L_in - 1))) & 3) != 0).astype(np.int32)
            for lo in (0, 1):
                for ro in (0, 1):
                    self.in_words[n_open, lo, ro] = w_in[(l_in == lo) & (r_in == ro)]

        self.col_ops = {}
        self.col_mrg_ops = {}
        for lo in (0, 1):
            for ro in (0, 1):
                w0 = self.in_words[0, lo, ro]
                for n_open in (0, 1, 2):
                    words = self.in_words[n_open, lo, ro]
                    N = len(words)
                    all_idx = np.arange(N, dtype=np.int32)
                    for c in range(u):
                        hp, ap = c + 1, c + 2
                        h = (words >> (2 * hp)) & 3
                        a = (words >> (2 * ap)) & 3
                        clr = ~((np.int64(3) << (2 * hp)) | (np.int64(3) << (2 * ap)))
                        base = words & clr

                        rt_modes = (None,) if c < u - 1 else (0, 1)
                        for rt_mode in rt_modes:
                            allow_rt0 = (rt_mode is None) or (rt_mode == 0)
                            allow_rt1 = (rt_mode is None) or (rt_mode == 1)
                            stay_s = np.empty(0, dtype=np.int32)
                            stay_d = np.empty(0, dtype=np.int32)
                            srcs, dsts = [], []
                            mrg_s = np.empty(0, dtype=np.int32)
                            mrg_d = np.empty(0, dtype=np.int32)

                            def add_t(mask_or_idx, tw, srcs=srcs, dsts=dsts, words=words, all_idx=all_idx):
                                if len(tw) == 0:
                                    return
                                s = all_idx[mask_or_idx] if mask_or_idx.dtype == bool else mask_or_idx
                                d = np.searchsorted(words, tw).astype(np.int32)
                                assert np.array_equal(words[d], tw)
                                srcs.append(s)
                                dsts.append(d)

                            m0 = (h == 0) & (a == 0)
                            if allow_rt0 and np.any(m0):
                                stay_s = all_idx[m0]
                                stay_d = stay_s
                            if allow_rt1 and np.any(m0):
                                add_t(m0, base[m0] | (np.int64(1) << (2 * hp)) | (np.int64(2) << (2 * ap)))

                            m1 = (h != 0) ^ (a != 0)
                            if np.any(m1):
                                tok = np.where(h[m1] != 0, h[m1], a[m1])
                                b1 = base[m1]
                                if allow_rt0:
                                    add_t(m1, b1 | (tok << (2 * hp)))
                                if allow_rt1:
                                    add_t(m1, b1 | (tok << (2 * ap)))

                            m2 = (h != 0) & (a != 0)
                            if allow_rt0 and np.any(m2):
                                idx2 = all_idx[m2]
                                h2, a2, w2, b2 = h[m2], a[m2], words[m2], base[m2]
                                s21 = (h2 == 2) & (a2 == 1)
                                if np.any(s21):
                                    add_t(idx2[s21], b2[s21])
                                s11 = (h2 == 1) & (a2 == 1)
                                if np.any(s11):
                                    p = find_partner_vec(w2[s11], ap, +1, L_in)
                                    add_t(idx2[s11], (b2[s11] & ~(np.int64(3) << (2 * p))) | (np.int64(1) << (2 * p)))
                                s22 = (h2 == 2) & (a2 == 2)
                                if np.any(s22):
                                    p = find_partner_vec(w2[s22], hp, -1, L_in)
                                    add_t(idx2[s22], (b2[s22] & ~(np.int64(3) << (2 * p))) | (np.int64(2) << (2 * p)))
                                s31 = (h2 == 3) & (a2 == 1)
                                if np.any(s31):
                                    p = find_partner_vec(w2[s31], ap, +1, L_in)
                                    add_t(idx2[s31], (b2[s31] & ~(np.int64(3) << (2 * p))) | (np.int64(3) << (2 * p)))
                                s23 = (h2 == 2) & (a2 == 3)
                                if np.any(s23):
                                    p = find_partner_vec(w2[s23], hp, -1, L_in)
                                    add_t(idx2[s23], (b2[s23] & ~(np.int64(3) << (2 * p))) | (np.int64(3) << (2 * p)))
                                if n_open == 2:
                                    s33 = (h2 == 3) & (a2 == 3)
                                    if np.any(s33):
                                        mrg_s = idx2[s33]
                                        mrg_d = np.searchsorted(w0, b2[s33]).astype(np.int32)
                                        assert np.array_equal(w0[mrg_d], b2[s33])

                            z_src = np.concatenate(srcs) if srcs else np.empty(0, dtype=np.int32)
                            z_dst = np.concatenate(dsts) if dsts else np.empty(0, dtype=np.int32)
                            self.col_ops[n_open, lo, ro, c, rt_mode] = SparseOp(N, N, stay_s, stay_d, z_src, z_dst)
                            if n_open == 2:
                                self.col_mrg_ops[lo, ro, c, rt_mode] = SparseOp(N, len(w0), None, None, mrg_s, mrg_d)

        self.left_ops = {}
        for lo in (0, 1):
            for ro in (0, 1):
                for n_open in (0, 1, 2):
                    w_rb = self.rb_words[n_open, lo, ro]
                    N_rb = len(w_rb)
                    idx_rb = np.arange(N_rb, dtype=np.int32)
                    s0 = w_rb & 3
                    upper = (w_rb & ~np.int64(3)) << 2
                    base_in = upper | s0

                    w_dst = self.in_words[n_open, lo, ro]
                    d = np.searchsorted(w_dst, base_in).astype(np.int32)
                    assert np.array_equal(w_dst[d], base_in)
                    self.left_ops[n_open, lo, ro, "none"] = SparseOp(N_rb, len(w_dst), idx_rb, d)

                    if lo == 0:
                        tw = upper | np.int64(1) | (np.int64(2) << 2)
                        w_dst = self.in_words[n_open, 1, ro]
                        d = np.searchsorted(w_dst, tw).astype(np.int32)
                        assert np.array_equal(w_dst[d], tw)
                        self.left_ops[n_open, 0, ro, "on"] = SparseOp(N_rb, len(w_dst), idx_rb, d)

                    if lo == 1:
                        tw = upper | (s0 << 2)
                        w_dst = self.in_words[n_open, 0, ro]
                        d = np.searchsorted(w_dst, tw).astype(np.int32)
                        assert np.array_equal(w_dst[d], tw)
                        self.left_ops[n_open, 1, ro, "off"] = SparseOp(N_rb, len(w_dst), idx_rb, d)

                    if lo == 0 and n_open in (0, 1):
                        tw = upper | (np.int64(3) << 2)
                        w_dst = self.in_words[n_open + 1, 0, ro]
                        d = np.searchsorted(w_dst, tw).astype(np.int32)
                        assert np.array_equal(w_dst[d], tw)
                        self.left_ops[n_open, 0, ro, "openL"] = SparseOp(N_rb, len(w_dst), idx_rb, d)

        self.right_ops = {}
        self.right_mrg_ops = {}
        hp_r = u + 1
        rp_r = u + 2
        low_mask = (np.int64(1) << (2 * hp_r)) - 1
        for lo in (0, 1):
            for ro in (0, 1):
                for n_open in (0, 1, 2):
                    w_in = self.in_words[n_open, lo, ro]
                    N_in = len(w_in)
                    idx_in = np.arange(N_in, dtype=np.int32)
                    h_out = (w_in >> (2 * hp_r)) & 3
                    r_ray = (w_in >> (2 * rp_r)) & 3
                    low_bits = w_in & low_mask

                    m = h_out == 0
                    tw = low_bits[m] | (r_ray[m] << (2 * hp_r))
                    w_dst = self.rb_words[n_open, lo, ro]
                    d = np.searchsorted(w_dst, tw).astype(np.int32)
                    assert np.array_equal(w_dst[d], tw)
                    self.right_ops[n_open, lo, ro, "none"] = SparseOp(N_in, len(w_dst), idx_in[m], d)

                    if ro == 0:
                        m = h_out != 0
                        tw = low_bits[m] | (h_out[m] << (2 * hp_r))
                        w_dst = self.rb_words[n_open, lo, 1]
                        d = np.searchsorted(w_dst, tw).astype(np.int32)
                        assert np.array_equal(w_dst[d], tw)
                        self.right_ops[n_open, lo, 0, "on"] = SparseOp(N_in, len(w_dst), idx_in[m], d)

                    if ro == 1:
                        w_dst = self.rb_words[n_open, lo, 0]
                        srcs, dsts = [], []
                        m22 = (h_out == 2) & (r_ray == 2)
                        if np.any(m22):
                            p = find_partner_vec(w_in[m22], hp_r, -1, L_in)
                            tw = (low_bits[m22] & ~(np.int64(3) << (2 * p))) | (np.int64(2) << (2 * p))
                            d = np.searchsorted(w_dst, tw).astype(np.int32)
                            assert np.array_equal(w_dst[d], tw)
                            srcs.append(idx_in[m22])
                            dsts.append(d)
                        m23 = (h_out == 2) & (r_ray == 3)
                        if np.any(m23):
                            p = find_partner_vec(w_in[m23], hp_r, -1, L_in)
                            tw = (low_bits[m23] & ~(np.int64(3) << (2 * p))) | (np.int64(3) << (2 * p))
                            d = np.searchsorted(w_dst, tw).astype(np.int32)
                            assert np.array_equal(w_dst[d], tw)
                            srcs.append(idx_in[m23])
                            dsts.append(d)
                        assert not np.any((h_out == 3) & (r_ray == 2))
                        s_all = np.concatenate(srcs) if srcs else np.empty(0, dtype=np.int32)
                        d_all = np.concatenate(dsts) if dsts else np.empty(0, dtype=np.int32)
                        self.right_ops[n_open, lo, 1, "off"] = SparseOp(N_in, len(w_dst), s_all, d_all)
                        if n_open == 2:
                            m33 = (h_out == 3) & (r_ray == 3)
                            w_dst0 = self.rb_words[0, lo, 0]
                            if np.any(m33):
                                tw = low_bits[m33]
                                d0 = np.searchsorted(w_dst0, tw).astype(np.int32)
                                assert np.array_equal(w_dst0[d0], tw)
                                self.right_mrg_ops[2, lo, 1, "off"] = SparseOp(N_in, len(w_dst0), idx_in[m33], d0)
                            else:
                                self.right_mrg_ops[2, lo, 1, "off"] = SparseOp(N_in, len(w_dst0))

                    if ro == 0 and n_open in (0, 1):
                        w_dst = self.rb_words[n_open + 1, lo, 0]
                        m2 = h_out == 2
                        if np.any(m2):
                            p = find_partner_vec(w_in[m2], hp_r, -1, L_in)
                            tw = (low_bits[m2] & ~(np.int64(3) << (2 * p))) | (np.int64(3) << (2 * p))
                            d = np.searchsorted(w_dst, tw).astype(np.int32)
                            assert np.array_equal(w_dst[d], tw)
                            self.right_ops[n_open, lo, 0, "openR"] = SparseOp(N_in, len(w_dst), idx_in[m2], d)
                        else:
                            self.right_ops[n_open, lo, 0, "openR"] = SparseOp(N_in, len(w_dst))
                        if n_open == 1:
                            w_dst0 = self.rb_words[0, lo, 0]
                            m3 = h_out == 3
                            if np.any(m3):
                                tw = low_bits[m3]
                                d0 = np.searchsorted(w_dst0, tw).astype(np.int32)
                                assert np.array_equal(w_dst0[d0], tw)
                                self.right_mrg_ops[1, lo, 0, "openR"] = SparseOp(N_in, len(w_dst0), idx_in[m3], d0)
                            else:
                                self.right_mrg_ops[1, lo, 0, "openR"] = SparseOp(N_in, len(w_dst0))

    def sector_size(self, label):
        lo, ro, hL, hR = label
        if hL and hR:
            return len(self.rb_words[0, lo, ro]) + len(self.rb_words[2, lo, ro])
        if hL or hR:
            return len(self.rb_words[1, lo, ro])
        return len(self.rb_words[0, lo, ro])


def apply_row_rig(eng, x, lab_in, lab_out, l_op, r_op, z_b, up, transpose=False, suppress_empty=False):
    """Per-column rigorous outward-rounded row transfer on axis 0 of x >= 0."""
    lo_in, ro_in, hL_in, hR_in = lab_in
    lo_out, ro_out, hL_out, hR_out = lab_out
    u = eng.u
    rt_mode = 0 if r_op == "none" else 1
    add = add_hi if up else add_lo
    sub = sub_hi if up else sub_lo

    if not transpose:
        lo_mid = lo_out
        if not hL_in and not hR_in:
            if l_op == "openL":
                v1 = apply_op_rig(eng.left_ops[0, lo_in, ro_in, "openL"], x, z_b, up, False)
                v0, v2 = None, None
            else:
                v0 = apply_op_rig(eng.left_ops[0, lo_in, ro_in, l_op], x, z_b, up, False)
                v1, v2 = None, None
        elif hL_in and not hR_in:
            v1 = apply_op_rig(eng.left_ops[1, lo_in, ro_in, l_op], x, z_b, up, False)
            v0, v2 = None, None
        elif not hL_in and hR_in:
            if l_op == "openL":
                v2 = apply_op_rig(eng.left_ops[1, lo_in, ro_in, "openL"], x, z_b, up, False)
                v0 = np.zeros((len(eng.in_words[0, lo_mid, ro_in]),) + x.shape[1:], dtype=np.float64)
                v1 = None
            else:
                v1 = apply_op_rig(eng.left_ops[1, lo_in, ro_in, l_op], x, z_b, up, False)
                v0, v2 = None, None
        else:
            n0_in = len(eng.rb_words[0, lo_in, ro_in])
            x0, x2 = x[:n0_in], x[n0_in:]
            v0 = apply_op_rig(eng.left_ops[0, lo_in, ro_in, l_op], x0, z_b, up, False)
            v2 = apply_op_rig(eng.left_ops[2, lo_in, ro_in, l_op], x2, z_b, up, False)
            v1 = None

        for c in range(u):
            rm = None if c < u - 1 else rt_mode
            if v0 is not None:
                v0 = apply_op_rig(eng.col_ops[0, lo_mid, ro_in, c, rm], v0, z_b, up, False)
            if v1 is not None:
                v1 = apply_op_rig(eng.col_ops[1, lo_mid, ro_in, c, rm], v1, z_b, up, False)
            if v2 is not None:
                vm = apply_op_rig(eng.col_mrg_ops[lo_mid, ro_in, c, rm], v2, z_b, up, False)
                v0 = add(v0, vm)
                v2 = apply_op_rig(eng.col_ops[2, lo_mid, ro_in, c, rm], v2, z_b, up, False)

        if not hL_out and not hR_out:
            out = apply_op_rig(eng.right_ops[0, lo_mid, ro_in, r_op], v0, z_b, up, False)
            if suppress_empty and lo_in == 0 and ro_in == 0 and lo_out == 0 and ro_out == 0 and l_op == "none" and r_op == "none":
                out[0] = sub(out[0], x[0])
            return out
        if hL_out and not hR_out:
            return apply_op_rig(eng.right_ops[1, lo_mid, ro_in, r_op], v1, z_b, up, False)
        if not hL_out and hR_out:
            if r_op == "openR":
                return apply_op_rig(eng.right_ops[0, lo_mid, ro_in, "openR"], v0, z_b, up, False)
            return apply_op_rig(eng.right_ops[1, lo_mid, ro_in, r_op], v1, z_b, up, False)
        if r_op == "openR":
            o0 = apply_op_rig(eng.right_mrg_ops[1, lo_mid, ro_in, "openR"], v1, z_b, up, False)
            o2 = apply_op_rig(eng.right_ops[1, lo_mid, ro_in, "openR"], v1, z_b, up, False)
        else:
            o0 = apply_op_rig(eng.right_ops[0, lo_mid, ro_in, r_op], v0, z_b, up, False)
            if r_op == "off":
                o0 = add(o0, apply_op_rig(eng.right_mrg_ops[2, lo_mid, ro_in, "off"], v2, z_b, up, False))
            o2 = apply_op_rig(eng.right_ops[2, lo_mid, ro_in, r_op], v2, z_b, up, False)
            if suppress_empty and lo_in == 0 and ro_in == 0 and lo_out == 0 and ro_out == 0 and l_op == "none" and r_op == "none":
                o0[0] = sub(o0[0], x[0])
        return np.concatenate([o0, o2], axis=0)

    y = x
    lo_mid = lo_out
    v0, v1, v2 = None, None, None
    if not hL_out and not hR_out:
        v0 = apply_op_rig(eng.right_ops[0, lo_mid, ro_in, r_op], y, z_b, up, True)
    elif hL_out and not hR_out:
        v1 = apply_op_rig(eng.right_ops[1, lo_mid, ro_in, r_op], y, z_b, up, True)
    elif not hL_out and hR_out:
        if r_op == "openR":
            v0 = apply_op_rig(eng.right_ops[0, lo_mid, ro_in, "openR"], y, z_b, up, True)
        else:
            v1 = apply_op_rig(eng.right_ops[1, lo_mid, ro_in, r_op], y, z_b, up, True)
    else:
        n0_out = len(eng.rb_words[0, lo_out, ro_out])
        y0, y2 = y[:n0_out], y[n0_out:]
        if r_op == "openR":
            v1 = add(
                apply_op_rig(eng.right_mrg_ops[1, lo_mid, ro_in, "openR"], y0, z_b, up, True),
                apply_op_rig(eng.right_ops[1, lo_mid, ro_in, "openR"], y2, z_b, up, True),
            )
        else:
            v0 = apply_op_rig(eng.right_ops[0, lo_mid, ro_in, r_op], y0, z_b, up, True)
            v2 = apply_op_rig(eng.right_ops[2, lo_mid, ro_in, r_op], y2, z_b, up, True)
            if r_op == "off":
                v2 = add(v2, apply_op_rig(eng.right_mrg_ops[2, lo_mid, ro_in, "off"], y0, z_b, up, True))

    for c in range(u - 1, -1, -1):
        rm = None if c < u - 1 else rt_mode
        if v2 is not None:
            v2_new = apply_op_rig(eng.col_ops[2, lo_mid, ro_in, c, rm], v2, z_b, up, True)
            v2 = add(v2_new, apply_op_rig(eng.col_mrg_ops[lo_mid, ro_in, c, rm], v0, z_b, up, True))
        if v0 is not None:
            v0 = apply_op_rig(eng.col_ops[0, lo_mid, ro_in, c, rm], v0, z_b, up, True)
        if v1 is not None:
            v1 = apply_op_rig(eng.col_ops[1, lo_mid, ro_in, c, rm], v1, z_b, up, True)

    if not hL_in and not hR_in:
        if l_op == "openL":
            out = apply_op_rig(eng.left_ops[0, lo_in, ro_in, "openL"], v1, z_b, up, True)
        else:
            out = apply_op_rig(eng.left_ops[0, lo_in, ro_in, l_op], v0, z_b, up, True)
        if suppress_empty and lo_in == 0 and ro_in == 0 and lo_out == 0 and ro_out == 0 and l_op == "none" and r_op == "none":
            out[0] = sub(out[0], y[0])
        return out
    if hL_in and not hR_in:
        return apply_op_rig(eng.left_ops[1, lo_in, ro_in, l_op], v1, z_b, up, True)
    if not hL_in and hR_in:
        if l_op == "openL":
            return apply_op_rig(eng.left_ops[1, lo_in, ro_in, "openL"], v2, z_b, up, True)
        return apply_op_rig(eng.left_ops[1, lo_in, ro_in, l_op], v1, z_b, up, True)
    o0 = apply_op_rig(eng.left_ops[0, lo_in, ro_in, l_op], v0, z_b, up, True)
    o2 = apply_op_rig(eng.left_ops[2, lo_in, ro_in, l_op], v2, z_b, up, True)
    if suppress_empty and lo_in == 0 and ro_in == 0 and lo_out == 0 and ro_out == 0 and l_op == "none" and r_op == "none":
        o0[0] = sub(o0[0], y[0])
    return np.concatenate([o0, o2], axis=0)


def geom_1d_rig(eng, lab, v0, n_iters, z_b, up, trans=False, suppress_empty=False):
    """Rigorous lower/upper bound on (I - T)^{-1} v0 for 1D sparse T.
    For up=True, constructs strictly positive Neumann witness y >= 1 and certifies
    m = sub_lo(y, T_hi(y)) > 0, giving (I - T)^{-1} cur <= max(cur / m) * y."""
    add = add_hi if up else add_lo
    s = np.zeros_like(v0)
    cur = v0.copy()
    for _ in range(n_iters):
        s = add(s, cur)
        cur = apply_row_rig(eng, cur, lab, lab, "none", "none", z_b, up, transpose=trans, suppress_empty=suppress_empty)
    s = add(s, cur)
    if up:
        y = np.ones_like(v0)
        yk = np.ones_like(v0)
        for _ in range(60):
            yk = apply_row_rig(eng, yk, lab, lab, "none", "none", z_b, False, transpose=trans, suppress_empty=suppress_empty)
            y = y + yk
        Ty_hi = apply_row_rig(eng, y, lab, lab, "none", "none", z_b, True, transpose=trans, suppress_empty=suppress_empty)
        margin = sub_lo(y, Ty_hi)
        assert np.all(margin > 0.0), f"Neumann witness failed: min_margin={float(margin.min())}"
        alpha = float(np.max(np.nextafter(cur / margin, np.inf)))
        s = add_hi(s, scalar_mul_hi(alpha, y))
    return s


def sparse_op_to_out2(op):
    """Convert SparseOp (out-degree <= 2 per state) to (d0, dw0, d1, dw1)."""
    N = op.N_in
    d0 = np.full(N, -1, dtype=np.int32)
    dw0 = np.zeros(N, dtype=np.uint8)
    d1 = np.full(N, -1, dtype=np.int32)
    dw1 = np.zeros(N, dtype=np.uint8)

    def add_bwd(bwd_layers, dw_val):
        for d, s in bwd_layers:
            free0 = d0[s] == -1
            if np.any(free0):
                s0 = s[free0]
                d0[s0] = d[free0]
                dw0[s0] = dw_val
            used0 = ~free0
            if np.any(used0):
                s1 = s[used0]
                assert np.all(d1[s1] == -1)
                d1[s1] = d[used0]
                dw1[s1] = dw_val

    add_bwd(op.stay_bwd, 0)
    add_bwd(op.z_bwd, 1)
    return d0, dw0, d1, dw1


def build_block_u8(eng, n_open, lo_in, ro_in, lo_out, ro_out, l_op, r_op):
    """Build exact uint8 exponent matrix M_u8 (0 = empty, e+1 = z^e) for a pure n_open block.
    Asserts count_nonzero(M_u8) == len(src) to prove every entry is a single monomial z^e."""
    u = eng.u
    N_in = len(eng.rb_words[n_open, lo_in, ro_in])
    N_out = len(eng.rb_words[n_open, lo_out, ro_out])
    lo_mid = lo_out
    rt_mode = 0 if r_op == "none" else 1

    ld0, _, ld1, _ = sparse_op_to_out2(eng.left_ops[n_open, lo_in, ro_in, l_op])
    assert np.all(ld1 == -1)
    m = ld0 >= 0
    src = np.flatnonzero(m).astype(np.int32)
    cur = ld0[m]
    wt = np.zeros(len(src), dtype=np.uint8)

    for c in range(u):
        rm = None if c < u - 1 else rt_mode
        d0, dw0, d1, dw1 = sparse_op_to_out2(eng.col_ops[n_open, lo_mid, ro_in, c, rm])
        cd0 = d0[cur]
        m0 = cd0 >= 0
        cd1 = d1[cur]
        m1 = cd1 >= 0
        if np.any(m1):
            src = np.concatenate([src[m0], src[m1]])
            wt = np.concatenate([wt[m0] + dw0[cur[m0]], wt[m1] + dw1[cur[m1]]])
            cur = np.concatenate([cd0[m0], cd1[m1]])
        else:
            src = src[m0]
            wt = wt[m0] + dw0[cur[m0]]
            cur = cd0[m0]

    rd0, _, rd1, _ = sparse_op_to_out2(eng.right_ops[n_open, lo_mid, ro_in, r_op])
    assert np.all(rd1 == -1)
    rd = rd0[cur]
    mr = rd >= 0
    src = src[mr]
    dst = rd[mr]
    wt = wt[mr]

    M_u8 = np.zeros((N_out, N_in), dtype=np.uint8)
    M_u8[dst, src] = wt + 1
    assert int(np.count_nonzero(M_u8)) == len(src), "Duplicate row-transition path detected!"
    return M_u8


class TriangularB33Strip:
    """Triangularly-decoupled pure-BLAS B^(u)_{33} strip operator.
    - All 1D ops use per-column Higham-rigorous apply_row_rig + Neumann-witness geom_1d_rig.
    - All 9 active 2D blocks use verified single-monomial uint8 tables expanded via exact
      outward-rounded lut_lo / lut_hi and Higham-certified mm_lo / mm_hi."""

    def __init__(self, eng, kind, G, lut_lo, lut_hi, z_lo, z_hi, cache_f64=True):
        self.eng = eng
        self.kind = kind
        self.G = G
        self.lut_lo = lut_lo
        self.lut_hi = lut_hi
        self.z_lo = z_lo
        self.z_hi = z_hi
        self.cache_f64 = cache_f64
        self.left = ["on", "off", "openL"]
        self.right = ["openR", "on", "off"] if kind == "TT" else ["on", "off", "openR"]

        def label(i, j):
            return (int(i == 1), int(j == (2 if kind == "TT" else 1)), i == 3, j >= (1 if kind == "TT" else 3))

        self.label = label
        self.sizes = {(i, j): eng.sector_size(label(i, j)) for i in range(4) for j in range(4)}
        self.u8_blocks = {}
        self.f64_cache = {False: {}, True: {}}
        n_open = 1 if kind == "TT" else 0
        keys_2d = [
            (1, 1, 0, 0), (2, 1, 0, 0), (1, 1, 1, 0),
            (1, 2, 0, 0), (2, 2, 0, 0), (1, 2, 1, 0),
            (1, 1, 0, 1), (2, 1, 0, 1), (1, 1, 1, 1),
        ]
        built = {}
        for i, j, a, b in keys_2d:
            li = label(i, j)
            lo = label(i + a, j + b)
            key = (n_open, li[0], li[1], lo[0], lo[1], self.left[i] if a else "none", self.right[j] if b else "none")
            if key not in built:
                built[key] = build_block_u8(eng, *key)
            self.u8_blocks[i, j, a, b] = built[key]
        self._boundary = {}

    def _get_f64(self, key, up):
        cache = self.f64_cache[up]
        if key in cache:
            return cache[key]
        M = (self.lut_hi if up else self.lut_lo)[self.u8_blocks[key]]
        if self.cache_f64 and M.size <= 16_000_000:
            cache[key] = M
        return M

    def _op_1d(self, i, j, a, b, x, z_b, up, trans=False):
        return apply_row_rig(
            self.eng,
            x,
            self.label(i, j),
            self.label(i + a, j + b),
            self.left[i] if a else "none",
            self.right[j] if b else "none",
            z_b,
            up,
            transpose=trans,
        )

    def _op_2d_sparse(self, i, j, a, b, X_rows, z_b, up, trans=False):
        res = apply_row_rig(
            self.eng,
            np.ascontiguousarray(X_rows.T),
            self.label(i, j),
            self.label(i + a, j + b),
            self.left[i] if a else "none",
            self.right[j] if b else "none",
            z_b,
            up,
            transpose=trans,
        )
        return np.ascontiguousarray(res.T)

    def _get_boundary(self, up):
        if up in self._boundary:
            return self._boundary[up]
        G = self.G
        z_b = self.z_hi if up else self.z_lo
        e0 = np.zeros(self.sizes[0, 0], dtype=np.float64)
        e0[0] = 1.0
        e3 = np.zeros(self.sizes[3, 3], dtype=np.float64)
        e3[0] = 1.0
        start = geom_1d_rig(self.eng, self.label(0, 0), e0, 80, z_b, up, trans=False, suppress_empty=True)
        finish = geom_1d_rig(self.eng, self.label(3, 3), e3, 80, z_b, up, trans=True, suppress_empty=True)
        from_left = np.zeros((G, self.sizes[1, 0]), dtype=np.float64)
        from_right = np.zeros((G, self.sizes[2, 3]), dtype=np.float64)
        from_left[0] = self._op_1d(0, 0, 1, 0, start, z_b, up, trans=False)
        from_right[0] = self._op_1d(2, 3, 1, 0, finish, z_b, up, trans=True)
        for k in range(1, G):
            from_left[k] = self._op_1d(1, 0, 0, 0, from_left[k - 1], z_b, up, trans=False)
            from_right[k] = self._op_1d(2, 3, 0, 0, from_right[k - 1], z_b, up, trans=True)
        low = self._op_2d_sparse(1, 0, 1, 0, from_left, z_b, up, trans=False)
        high = self._op_2d_sparse(1, 3, 1, 0, from_right, z_b, up, trans=True)
        self._boundary[up] = (start, finish, from_left, from_right, low, high)
        return self._boundary[up]

    def apply(self, X, up=False):
        G = self.G
        mm = mm_hi if up else mm_lo
        add = add_hi if up else add_lo
        z_b = self.z_hi if up else self.z_lo
        start, finish, from_left, from_right, low, high = self._get_boundary(up)

        L = mm(X.T, low)
        H = mm(X, high)
        for k in range(G - 2, -1, -1):
            L[k] = add(L[k], self._op_1d(2, 0, 0, 0, L[k + 1], z_b, up, trans=False))
            H[k] = add(H[k], self._op_1d(1, 3, 0, 0, H[k + 1], z_b, up, trans=True))

        post = geom_1d_rig(
            self.eng, self.label(3, 0), self._op_1d(2, 0, 1, 0, L[0], z_b, up, trans=False), 100, z_b, up, trans=False
        )
        pre = geom_1d_rig(
            self.eng, self.label(0, 3), self._op_1d(0, 3, 1, 0, H[0], z_b, up, trans=True), 100, z_b, up, trans=True
        )

        # Initial boundary steps (j=0 -> j=1 forward, j=3 -> j=2 backward)
        a_v0 = self._op_1d(0, 0, 0, 1, start, z_b, up, trans=False)
        d_v0 = np.empty((G, self.sizes[1, 1]), dtype=np.float64)
        d_v0[0] = self._op_1d(0, 0, 1, 1, start, z_b, up, trans=False)
        d_v0[1:] = self._op_2d_sparse(1, 0, 0, 1, from_left[:-1], z_b, up, trans=False)
        e_v0 = mm(X.T, self._op_2d_sparse(1, 0, 1, 1, from_left, z_b, up, trans=False))
        e_v0[:-1] = add(e_v0[:-1], self._op_2d_sparse(2, 0, 0, 1, L[1:], z_b, up, trans=False))
        f_v0 = add(
            self._op_1d(3, 0, 0, 1, post, z_b, up, trans=False),
            self._op_1d(2, 0, 1, 1, L[0], z_b, up, trans=False),
        )

        a_w0 = add(
            self._op_1d(0, 2, 0, 1, pre, z_b, up, trans=True),
            self._op_1d(0, 2, 1, 1, H[0], z_b, up, trans=True),
        )
        d_w0 = self._op_2d_sparse(1, 2, 1, 1, mm(X, from_right), z_b, up, trans=True)
        d_w0[:-1] = add(d_w0[:-1], self._op_2d_sparse(1, 2, 0, 1, H[1:], z_b, up, trans=True))
        e_w0 = np.empty((G, self.sizes[2, 2]), dtype=np.float64)
        e_w0[0] = self._op_1d(2, 2, 1, 1, finish, z_b, up, trans=True)
        e_w0[1:] = self._op_2d_sparse(2, 2, 0, 1, from_right[:-1], z_b, up, trans=True)
        f_w0 = self._op_1d(3, 2, 0, 1, finish, z_b, up, trans=True)

        # Stage 1: Forward sweep (j=1) -> save a_fwd, d_fwd and emit U_a, U_t, U_u
        M1100 = self._get_f64((1, 1, 0, 0), up)
        M1110 = self._get_f64((1, 1, 1, 0), up)
        M2100 = self._get_f64((2, 1, 0, 0), up)
        M1111 = self._get_f64((1, 1, 1, 1), up)
        M2101 = self._get_f64((2, 1, 0, 1), up)
        a_fwd = np.empty((G, self.sizes[0, 1]), dtype=np.float64)
        d_fwd = np.empty((G, G, self.sizes[1, 1]), dtype=np.float64)
        U_a = np.empty((G, self.sizes[0, 2]), dtype=np.float64)
        U_t = np.empty((G, G, self.sizes[2, 2]), dtype=np.float64)
        U_u = np.empty((G, self.sizes[3, 2]), dtype=np.float64)
        a_cur, d_cur, e_cur, f_cur = a_v0, d_v0, e_v0, f_v0
        for k1 in range(G):
            a_fwd[k1] = a_cur
            d_fwd[k1] = d_cur
            U_a[k1] = self._op_1d(0, 1, 0, 1, a_cur, z_b, up, trans=False)
            t = mm(X.T, mm(d_cur, M1111.T))
            t[:-1] = add(t[:-1], mm(e_cur[1:], M2101.T))
            U_t[k1] = t
            U_u[k1] = add(
                self._op_1d(3, 1, 0, 1, f_cur, z_b, up, trans=False),
                self._op_1d(2, 1, 1, 1, e_cur[0], z_b, up, trans=False),
            )
            if k1 + 1 < G:
                a_nxt = self._op_1d(0, 1, 0, 0, a_cur, z_b, up, trans=False)
                d_nxt = np.empty((G, self.sizes[1, 1]), dtype=np.float64)
                d_nxt[0] = self._op_1d(0, 1, 1, 0, a_cur, z_b, up, trans=False)
                d_nxt[1:] = mm(d_cur[:-1], M1100.T)
                e_nxt = mm(X.T, mm(d_cur, M1110.T))
                e_nxt[:-1] = add(e_nxt[:-1], mm(e_cur[1:], M2100.T))
                f_nxt = add(
                    self._op_1d(3, 1, 0, 0, f_cur, z_b, up, trans=False),
                    self._op_1d(2, 1, 1, 0, e_cur[0], z_b, up, trans=False),
                )
                a_cur, d_cur, e_cur, f_cur = a_nxt, d_nxt, e_nxt, f_nxt
        del M1100, M1110, M2100, M1111, M2101, a_cur, d_cur, e_cur, f_cur

        # Stage 2: Backward (e_V, f_V) -> accumulate U_t @ e_V.T + U_u @ f_V.T
        M2200 = self._get_f64((2, 2, 0, 0), up)
        e_V = np.empty((G, G, self.sizes[2, 2]), dtype=np.float64)
        f_V = np.empty((G, self.sizes[3, 2]), dtype=np.float64)
        e_cur, f_cur = e_w0, f_w0
        for k2 in range(G):
            e_V[k2] = e_cur
            f_V[k2] = f_cur
            if k2 + 1 < G:
                e_nxt = np.empty((G, self.sizes[2, 2]), dtype=np.float64)
                e_nxt[0] = self._op_1d(2, 2, 1, 0, f_cur, z_b, up, trans=True)
                e_nxt[1:] = mm(e_cur[:-1], M2200)
                f_nxt = self._op_1d(3, 2, 0, 0, f_cur, z_b, up, trans=True)
                e_cur, f_cur = e_nxt, f_nxt
        del M2200, e_cur, f_cur

        out = add(mm(U_t.reshape(G, -1), e_V.reshape(G, -1).T), mm(U_u, f_V.T))
        del U_t, U_u, f_V

        # Stage 3: Backward d_V, a_V (overwrite S_rhs in-place with d_V)
        M1210 = self._get_f64((1, 2, 1, 0), up)
        d_V = np.empty((G, G, self.sizes[1, 2]), dtype=np.float64)
        for k2 in range(G - 1):
            d_V[k2 + 1] = mm(mm(X, e_V[k2]), M1210)
        del M1210, e_V

        M1200 = self._get_f64((1, 2, 0, 0), up)
        a_V = np.empty((G, self.sizes[0, 2]), dtype=np.float64)
        d_V[0] = d_w0
        a_cur = a_w0
        for k2 in range(G):
            a_V[k2] = a_cur
            if k2 + 1 < G:
                a_cur = add(
                    self._op_1d(0, 2, 0, 0, a_cur, z_b, up, trans=True),
                    self._op_1d(0, 2, 1, 0, d_V[k2, 0], z_b, up, trans=True),
                )
                d_V[k2 + 1, :-1] = add(d_V[k2 + 1, :-1], mm(d_V[k2, 1:], M1200))
        del M1200, a_cur

        out = add(out, mm(U_a, a_V.T))
        del U_a, a_V

        # Stage 4: Blocked U_s @ d_V.T from saved (a_fwd, d_fwd)
        M1101 = self._get_f64((1, 1, 0, 1), up)
        d_V_2d = d_V.reshape(G, -1)
        blk_rows = 16
        U_s_blk = np.empty((blk_rows, G * self.sizes[1, 2]), dtype=np.float64)
        k1 = 0
        while k1 < G:
            b_cnt = min(blk_rows, G - k1)
            for bi in range(b_cnt):
                s = U_s_blk[bi].reshape(G, self.sizes[1, 2])
                s[0] = self._op_1d(0, 1, 1, 1, a_fwd[k1 + bi], z_b, up, trans=False)
                s[1:] = mm(d_fwd[k1 + bi, :-1], M1101.T)
            out[k1 : k1 + b_cnt] = add(out[k1 : k1 + b_cnt], mm(U_s_blk[:b_cnt], d_V_2d.T))
            k1 += b_cnt
        del M1101, d_V, d_V_2d, U_s_blk, a_fwd, d_fwd
        return out


def refill(P_lo, A_hi, glue, X):
    """Check the finite templates and a conditional bound using T(a,b) >= t*(99/100)*X(a,b)
    for all (a, b) in {1..80}^2, full fold range a,b in 1..80, Case 3 opposite-ray folds,
    and Case 5 outer-ray folds starting at b+2 for every b >= 1."""
    z = Fraction(P_NUM, Q_DEN)
    test_z = Fraction(5, 12)
    lam0 = Fraction(99, 100)
    assert z < test_z and G_MAX == 80
    m = {}
    for w in range(1, 16):
        high = None
        if 2 <= w <= 7:
            _, _, _, high, _ = solve_bw_and_3port_certified(
                w, G_MAX, test_z.numerator, test_z.denominator, True, *glue,
                need_A_lo=False, need_A_hi=True)
        for a in (1, 2):
            if w == 1:
                far = z ** (a + 2) * (1 + z - z**80) / (1 - z)
            elif w <= 7:
                far = Fraction(P_lo[w][a - 1, -1]) - (z / test_z)**80 * Fraction(high[a - 1, -1])
            else:
                far = 0
            m[a, w] = [Fraction(p) for p in P_lo[w][a - 1]] + [max(0, far)]

    def bundle(a, start=1):
        out = [sum(m[a, w][b] for w in range(start, 16)) for b in range(81)]
        for b in range(80):
            out[b] += lam0 * Fraction(float(X[a - 1, b]))
        return out

    old = [Fraction(p) for p in A_hi[1][0]] + [z**3 * (1 + z) / (1 - z)]
    replace = min(v / h for v, h in zip(bundle(1, 2), old))
    unit, double = bundle(1, 1), bundle(2, 1)
    u = min(unit)

    # Higham-rigorous lower bound on folded(first) = sum_{a=first}^{80} sum_{b=1}^{80} z^{b+1} U_a(b).
    lut_z = exact_z_pows(P_NUM, Q_DEN, 82)[0]
    lam0_f = float(lam0)
    while Fraction(lam0_f) > lam0:
        lam0_f = float(np.nextafter(lam0_f, 0.0))
    U_lo = scalar_mul_lo(lam0_f, X)
    for w in range(1, 16):
        U_lo = add_lo(U_lo, P_lo[w])
    z_pows_b = np.array([lut_z[b + 2] for b in range(80)], dtype=np.float64)
    fold_row = np.array([dot_prod_lo(U_lo[a], z_pows_b) for a in range(80)], dtype=np.float64)

    def folded(first):
        if first > 80:
            return Fraction(0)
        return Fraction(float(sum_lo(fold_row[first - 1:])))

    f1 = folded(1)
    exposed = [v + z * f for v, f in zip(unit, double)]
    gains = (
        replace,
        3 * u,
        2 * u + min(double) / z + f1 / (1 + z),
        u + min(exposed[2:]) + f1 / (1 + z),
        2 * min(exposed[b - 1] + folded(b + 2) for b in range(1, 81)),
    )
    log("  conditional gains by type " + " ".join(f"{float(t):.9g}" for t in gains))
    assert min(gains) > Fraction(695, 2048)
    return 695 / 2048  # exact dyadic fraction, only the extra mass above width 15


def close_five(rlast, P_lo, trial, scale):
    """A disjoint set of completed walks with NO selected cut in [6,15].
    Insert k>=1 straight columns of five strands after a width-15 half, bringing
    an eligible vertical edge (e, e+1) around the far side:
      - Terminations (b in {1, 2}): exact rational vertical extension of y_1 by
        s in {0, ..., a-1}, giving factor (1 - z^a) / (1 - z) on every gap a.
      - Continuations (h = 8): exact worst-case placement of e inside (y_1, y_2)
        and (y_2, y_3) via Higham-rigorous 2D prefix-suffix tables P1, P2.
    """
    assert G_MAX == 80 and rlast.shape == (80, 80)
    z = Fraction(P_NUM, Q_DEN)
    R = rlast[:78, :78]
    assert np.all(np.isfinite(R)) and np.min(R) >= 0.0
    # Pay 1/2 for the two unit arcs at b=1 (factor 1 across both orientations);
    # at b=2 the length-two arc is uniquely identified (factor 2 across both).
    ext = [Fraction(1 - z**ai, 1 - z) for ai in range(1, 79)]
    direct = (sum(Fraction(float(R[i, 0])) * ext[i] for i in range(78))
              + 2 * z * sum(Fraction(float(R[i, 1])) * ext[i] for i in range(78)))
    # Right top table, transposed for the required bottom orientation.
    l = float(scale)
    while Fraction(l) > scale:
        l = float(np.nextafter(l, 0.0))
    right = scalar_mul_lo(l, trial)
    for i in range(1, 16):
        right = add_lo(right, P_lo[i])
    right = right.T
    a_arr = np.arange(1, 79)[:, None]
    b_arr = np.arange(1, 79)[None, :]
    h = 8
    lut = exact_z_pows(P_NUM, Q_DEN, 3 * h)[0]
    sz = 2 * h + 1
    f0 = np.zeros((78, 78), dtype=np.float64)
    f3 = np.zeros((78, 78), dtype=np.float64)
    T1 = np.zeros((sz, sz, 78, 78), dtype=np.float64)
    T2 = np.zeros((sz, sz, 78, 78), dtype=np.float64)
    for u in range(-h, h + 1):
        ui = u + h
        for v in range(-h, h + 1):
            vi = v + h
            A = a_arr + v - u
            ok_a = (A <= 80) & (max(0, u) < a_arr + min(0, v))
            for w in range(-h, h + 1):
                wi = w + h
                B = b_arr + w - v
                ok_b = (B <= 80) & (max(0, v) < b_arr + min(0, w))
                vals = right[np.clip(A - 1, 0, 79), np.clip(B - 1, 0, 79)]
                x = scalar_mul_lo(lut[1 + abs(u) + abs(v) + abs(w)],
                                  np.where(ok_a & ok_b, vals, 0.0))
                if u >= 0:
                    f0 = add_lo(f0, x)
                if w <= 0:
                    f3 = add_lo(f3, x)
                T1[ui, vi] = add_lo(T1[ui, vi], x)
                T2[vi, wi] = add_lo(T2[vi, wi], x)
    # Higham-rigorous 2D prefix-suffix tables:
    #   P1[u_cap, v_floor] <= sum_{u <= u_cap-h, v >= v_floor-h} T1[u+h, v+h]
    #   P2[v_cap, w_floor] <= sum_{v <= v_cap-h, w >= w_floor-h} T2[v+h, w+h]
    P1 = np.zeros_like(T1)
    P1[0] = T1[0]
    for ui in range(1, sz):
        P1[ui] = add_lo(P1[ui - 1], T1[ui])
    for vi in range(sz - 2, -1, -1):
        P1[:, vi] = add_lo(P1[:, vi + 1], P1[:, vi])
    P2 = np.zeros_like(T2)
    P2[0] = T2[0]
    for vi in range(1, sz):
        P2[vi] = add_lo(P2[vi - 1], T2[vi])
    for wi in range(sz - 2, -1, -1):
        P2[:, wi] = add_lo(P2[:, wi + 1], P2[:, wi])
    # Exact worst-case position of (e, e+1) inside (y_1, y_2) (j=1) and (y_2, y_3) (j=2).
    f1 = np.full((78, 78), np.inf, dtype=np.float64)
    for ai in range(2, 78):
        aa = ai + 1
        val = np.full(78, np.inf, dtype=np.float64)
        for s_lo in range(aa - 2):
            s_hi = (aa - 3) - s_lo
            val = np.minimum(val, P1[min(s_lo + h, 2 * h), max(h - s_hi, 0), ai])
        f1[ai] = val
    f2 = np.full((78, 78), np.inf, dtype=np.float64)
    for bi in range(2, 78):
        bb = bi + 1
        val = np.full(78, np.inf, dtype=np.float64)
        for s_lo in range(bb - 2):
            s_hi = (bb - 3) - s_lo
            val = np.minimum(val, P2[min(s_lo + h, 2 * h), max(h - s_hi, 0), :, bi])
        f2[:, bi] = val
    bound = np.minimum(np.minimum(f0, f1), np.minimum(f2, f3))
    assert np.all(np.isfinite(bound)) and np.min(bound) > 0.0
    continued = 2 * Fraction(dot_prod_lo(R, bound))
    gain = z**5 / (1 - z**5)
    log(f"  five-strand terminations {float(gain*direct):.12g}, continuations {float(gain*continued):.12g}")
    return gain * (direct + continued)


def certify_tail(A_lo, A_hi, P_lo, P_hi, S_small_lo, X, gain):
    """Return certified exact Fraction lower bound on total irreducible bridge mass."""
    assert G_MAX == 80 and W_MAX == 15 and K_MAX == 9 and C_CUT == 6 and H_CUT == 15
    assert X.shape == (G_MAX, G_MAX) and np.isfinite(X).all() and np.min(X) > 0 and X.max() < 1
    t0 = time.monotonic()
    z_lo, z_hi = z_interval(P_NUM, Q_DEN)
    zero = np.zeros_like(X)

    def apply_J_pair(tt, tb, u, x, up):
        assert np.min(x) >= 0 and np.isfinite(x).all()
        if not x.any():
            return zero
        value = (add_hi if up else add_lo)(tt.apply(x, up=up), tb.apply(x, up=up).T)
        if up:
            ps, aa, dot, times, plus, minus = P_lo, A_lo, dot_prod_lo, scalar_mul_lo, add_lo, sub_hi
        else:
            ps, aa, dot, times, plus, minus = P_hi, A_hi, dot_prod_hi, scalar_mul_hi, add_hi, sub_lo
        bad = zero
        for k in range(1, u):
            bad = plus(bad, times(2.0 * dot(ps[k].T, x), aa[u - k]))
        result = minus(value, bad)
        assert np.isfinite(result).all() and np.min(result) >= 0
        return result

    # Precompute nonnegative U[1..K] for H = 15 tail T = sum_{w >= 16} P_w
    U = {}
    v = X
    for u in range(1, K_MAX + 1):
        v = add_lo(v, P_lo[H_CUT + 1 - u])
        U[u] = v

    # Compute the ONLY two u = K_MAX = 9 calls first, then immediately free u = 9 to minimize RAM!
    lut9_lo, lut9_hi = exact_z_pows(P_NUM, Q_DEN, K_MAX + 2)
    eng9 = FastB33Engine(K_MAX)
    tt9 = TriangularB33Strip(eng9, "TT", G_MAX, lut9_lo, lut9_hi, z_lo, z_hi, cache_f64=False)
    tb9 = TriangularB33Strip(eng9, "TB", G_MAX, lut9_lo, lut9_hi, z_lo, z_hi, cache_f64=False)
    j9_rh0_hi = apply_J_pair(tt9, tb9, K_MAX, P_hi[C_CUT], True)
    j9_U9_lo = apply_J_pair(tt9, tb9, K_MAX, U[K_MAX], False)
    del tt9, tb9, eng9
    gc.collect()
    log(f"  completed u={K_MAX} (2 calls) in {time.monotonic() - t0:.2f}s, peak RSS {peak_rss_str()}")

    # Build u = 1..K_MAX-1 engines (total < 180 MB)
    t_b = time.monotonic()
    strips = {}
    for u in range(1, K_MAX):
        lut_lo, lut_hi = exact_z_pows(P_NUM, Q_DEN, u + 2)
        eng = FastB33Engine(u)
        strips[u] = (
            TriangularB33Strip(eng, "TT", G_MAX, lut_lo, lut_hi, z_lo, z_hi, cache_f64=True),
            TriangularB33Strip(eng, "TB", G_MAX, lut_lo, lut_hi, z_lo, z_hi, cache_f64=True),
        )
    log(f"  built B33 engines u=1..{K_MAX - 1} in {time.monotonic() - t_b:.2f}s")

    def J(u, x, up):
        tt, tb = strips[u]
        return apply_J_pair(tt, tb, u, x, up)

    def signed_J(u, x, up):
        pos = J(u, np.maximum(0.0, x), up)
        if np.min(x) >= 0.0:
            return pos
        neg = J(u, np.maximum(0.0, -x), not up)
        return np.nextafter(pos - neg, np.inf if up else -np.inf)

    # First selected 3-port cut in [C_CUT .. W_MAX] = [6 .. 15]
    rl = []
    rh = []
    for j in range(K_MAX + 1):
        lo = P_lo[C_CUT + j]
        hi = P_hi[C_CUT + j] if j < K_MAX else None
        for i in range(j):
            u_step = j - i
            if u_step == K_MAX:
                assert j == K_MAX and i == 0
                lo = sub_lo(lo, j9_rh0_hi)
            else:
                lo = sub_lo(lo, J(u_step, rh[i], True))
                if j < K_MAX:
                    hi = sub_hi(hi, J(u_step, rl[i], False))
        rl.append(lo)
        if j < K_MAX:
            assert np.all(lo <= hi)
            rh.append(hi)
    log(f"  first-cut lower mass at width {W_MAX} = {rl[K_MAX].sum():.10f}, elapsed {time.monotonic() - t0:.2f}s")

    # Descending triangular sweep for y <= b + F(X) = sum_{u=1}^9 F_u(U[u])
    dl = {}
    dh = {}
    # E >= t * extra whenever T >= t * scale * X for 0 < t <= 1.
    # All spacings are counted separately. No copy of R9 itself is added.
    extra = scalar_mul_lo(gain, rl[K_MAX])
    y = add_lo(j9_U9_lo, extra)
    dl[K_MAX] = dh[K_MAX] = U[K_MAX]
    for j in range(K_MAX - 1, 0, -1):
        lo = hi = U[j]
        for k in range(j + 1, K_MAX + 1):
            lo = np.nextafter(lo - signed_J(k - j, dh[k], True), -np.inf)
            hi = np.nextafter(hi - signed_J(k - j, dl[k], False), np.inf)
        assert np.isfinite(lo).all() and np.isfinite(hi).all() and np.all(lo <= hi)
        dl[j] = lo
        dh[j] = hi
        y = np.nextafter(y + signed_J(j, lo, False), -np.inf)
    assert np.isfinite(y).all()

    # Lower bound on b + gain * R9 in the comparison, not a bound on E alone.
    source = add_lo(extra, J(1, P_lo[H_CUT], False))
    assert np.isfinite(source).all() and np.min(source) > 0.0
    scale = Fraction(1)
    for idx in np.flatnonzero(y <= X):
        a, c, b = map(Fraction, (X.flat[idx], y.flat[idx], source.flat[idx]))
        if b <= 0:
            raise ArithmeticError("missing strict comparison source")
        scale = min(scale, b / (b + a - c))
    scale *= Fraction((1 << 32) - 1, 1 << 32)
    assert Fraction(99, 100) <= scale < 1
    for a, c, b in zip(X.flat, y.flat, source.flat):
        assert (1 - scale) * Fraction(b) + scale * Fraction(c) > scale * Fraction(a)
    log(f"  checked all {G_MAX**2} strict rational subsolution inequalities")
    log(f"  minimum relative excess {float(np.min(y / X) - 1):.12g}, certified scale {float(scale):.12g}")

    # Disjoint join at first selected cut in [6..15] for complete bridges of width >= 16
    def pair(a, b):
        return 2 * Fraction(dot_prod_lo(a, b.T))

    base = S_small_lo
    tail = Fraction(0)
    for j, r in enumerate(rl):
        for i in range(W_MAX + 1 - C_CUT - j, H_CUT + 1):
            base += pair(r, P_lo[i])
        tail += pair(r, X)
    addon = close_five(rl[K_MAX], P_lo, X, scale)
    result = base + scale * tail + addon
    log(f"  short part {float(base):.12g}, long part {float(scale * tail):.12g}, total Part 2 {time.monotonic() - t0:.2f}s")
    log(f"  mass floor in units of 1e-12 = {result * 10**12 // 1}")
    return result


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to retain all verification assertions")
    assert np.finfo(np.float64).eps == 2 * EPS_U and np.nextafter(0.0, 1.0) > 0
    t_start = time.time()
    log(
        f"=== Square-Lattice SAW Certified Lower Bound: z = {P_NUM}/{Q_DEN} "
        f"(mu_lo = {Q_DEN / P_NUM:.6f}), W={W_MAX}, K={K_MAX}, C={C_CUT}, H={H_CUT}, G={G_MAX} ==="
    )

    G1, P1, G0, P0, G2, P2_v2, P2_v0 = build_all_gluing_matrices(W_MAX // 2)
    log(f"[Init] Built exact Catalan gluing matrices ({time.time() - t_start:.2f}s)")

    B_lo, B_hi = {}, {}
    A_lo, A_hi = {}, {}
    I_lo_f, I_hi_f = {}, {}
    P_lo, P_hi = {}, {}

    for w in range(1, W_MAX + 1):
        need_hi = w < W_MAX
        bl, bh, al, ah, dt = solve_bw_and_3port_certified(
            w, G_MAX, P_NUM, Q_DEN, need_hi, G1, P1, G0, P0, G2, P2_v2, P2_v0, need_A_lo=True, need_A_hi=need_hi
        )
        B_lo[w] = Fraction(bl)
        if need_hi:
            B_hi[w] = Fraction(bh)
            assert B_lo[w] <= B_hi[w], f"Inverted B enclosure at w={w}"
        A_lo[w] = al
        if need_hi:
            A_hi[w] = ah
            assert np.all(al <= ah), f"Inverted A enclosure at w={w}"

        if need_hi:
            il = B_lo[w] - sum(I_hi_f[k] * B_hi[w - k] for k in range(1, w))
            if il < 0:
                il = Fraction(0, 1)
            ih = B_hi[w] - sum(I_lo_f[k] * B_lo[w - k] for k in range(1, w))
            assert il <= ih
            I_lo_f[w] = il
            I_hi_f[w] = ih

        sub_hi_mat = np.zeros((G_MAX, G_MAX), dtype=np.float64)
        for k in range(1, w):
            ih_f = float(I_hi_f[k])
            while Fraction(ih_f) < I_hi_f[k]:
                ih_f = float(np.nextafter(ih_f, np.inf))
            sub_hi_mat = add_hi(sub_hi_mat, scalar_mul_hi(ih_f, A_hi[w - k]))
        P_lo[w] = sub_lo(A_lo[w], sub_hi_mat)

        if need_hi:
            sub_lo_mat = np.zeros((G_MAX, G_MAX), dtype=np.float64)
            for k in range(1, w):
                il_f = float(I_lo_f[k])
                while Fraction(il_f) > I_lo_f[k]:
                    il_f = float(np.nextafter(il_f, 0.0))
                sub_lo_mat = add_lo(sub_lo_mat, scalar_mul_lo(il_f, A_lo[w - k]))
            P_hi[w] = sub_hi(A_hi[w], sub_lo_mat)
            assert np.all(P_lo[w] <= P_hi[w])

        gap_b = float(B_hi[w] - B_lo[w]) if need_hi else 0.0
        log(f"  [w={w:2d}] ({dt:6.2f}s) B_lo={float(B_lo[w]):.9f} (gap={gap_b:.2e}), sum(P_lo)={np.sum(P_lo[w]):.6f}")
        gc.collect()

    del G1, P1, G0, P0, G2, P2_v2, P2_v0
    gc.collect()

    # Exact closed-form cross-check on I_1 and I_2, plus exact Fraction q-multiplier sum S_small
    z = Fraction(P_NUM, Q_DEN)
    width_one = z * (1 + z) / (1 - z)
    assert I_lo_f[1] <= width_one <= I_hi_f[1]
    edge = z * (1 + z) / (1 - z) ** 2 - z**2 / ((1 - z**2) * (1 - z))
    width_two = 2 * z**4 * edge**2 / (1 - (z**2 / (1 - z)) ** 2)
    assert I_lo_f[2] <= width_two <= I_hi_f[2]

    q_mult = [Fraction(1, 1)]
    for k in range(1, W_MAX):
        qk = Fraction(1, 1) - sum(B_hi[j] * q_mult[k - j] for j in range(1, k + 1))
        if qk <= 0:
            raise ValueError(f"Non-positive multiplier q_{k} = {float(qk)}")
        q_mult.append(qk)
    S_small_lo = sum(q_mult[W_MAX - s] * B_lo[s] for s in range(1, W_MAX + 1))
    log(f"  small mass through width {W_MAX} = {float(S_small_lo):.10f} (peak RSS {peak_rss_str()})")

    assert len(WITNESS) == G_MAX**2 and min(WITNESS) > 0 and max(WITNESS) < (1 << 52)
    trial = np.array(WITNESS, dtype=np.float64).reshape(G_MAX, G_MAX) / float(1 << 48)
    gain = refill(P_lo, A_hi, build_all_gluing_matrices(4), trial)
    total = certify_tail(A_lo, A_hi, P_lo, P_hi, S_small_lo, trial, gain)
    if total <= 1:
        raise ArithmeticError(f"irreducible mass test failed: total = {float(total):.12f}")
    log(f"Finished in {time.time() - t_start:.2f}s, peak RSS {peak_rss_str()}")
    print(json.dumps({"interval": [str(Fraction(Q_DEN, P_NUM)), UPPER_STR]}))

# Trial weights, row-major, in units of 2**-48. No precomputed counts.
WITNESS = (
    541949397083,718620702657,818524393185,883927326278,930763999084,966303697608,994399884163,1017322552288,1036509519116,1052921751260,
    1067226512072,1079903915636,1091308004488,1101704205341,1111293445934,1120231565044,1128636093027,1136599908332,1144191696730,1151465270328,
    1158459407565,1165203578235,1171719026061,1178018697269,1184113812091,1190009006074,1195709205450,1201214284430,1206526012843,1211643585709,
    1216567110576,1221295468012,1225829401098,1230169230569,1234316368107,1238270782085,1242035267234,1245612551589,1249006098528,1252218913311,
    1255255516935,1258119740539,1260816145730,1263350285890,1265727295388,1267951564508,1270029150162,1271964743569,1273762712653,1275428443423,
    1276966883359,1278381169271,1279675760137,1280854389240,1281919284768,1282873278240,1283719065187,1284456417122,1285087029325,1285609939336,
    1286024908499,1286329193450,1286520040264,1286592908979,1286541747821,1286358760120,1286034525163,1285557400618,1284911764488,1284077606224,
    1283031453744,1281740232458,1280162841285,1278242775981,1275900239696,1273019883164,1269420732942,1264795746041,1258576706499,1249620277592,
    358773267709,511768946229,611373550427,682684054459,736955525567,780084526430,815498051850,845336818565,871012133375,893495329574,
    913477927368,931467092692,947843493548,962897137991,976851893501,989882955569,1002126612992,1013691153836,1024660401480,1035101039706,
    1045064384868,1054590804256,1063711642622,1072450408515,1080826451701,1088853829523,1096544630880,1103907403962,1110950591442,1117680676459,
    1124104239914,1130226941418,1136055245615,1141595406095,1146853984460,1151836949763,1156551781708,1161005863216,1165206978243,1169162605758,
    1172880860442,1176369550029,1179636673111,1182690638923,1185539265413,1188189940862,1190650464579,1192927691498,1195028067996,1196957939360,
    1198723157024,1200328152649,1201777604957,1203075120119,1204223085893,1205223526681,1206077711461,1206784625561,1207343477956,1207751166027,
    1208003974135,1208095778127,1208019081459,1207763896814,1207317853594,1206665535351,1205788025112,1204662154945,1203258547369,1201540274243,
    1199461496671,1196961667072,1193962295793,1190356220426,1185992138100,1180646379243,1173963426215,1165329783205,1153589321428,1136393487686,
    275538773086,410951181674,506367911197,578583510013,635897399528,682990742975,722732466419,756987000616,787022516681,813734511226,
    837774843816,859630583598,879673504478,898191479287,915410353332,931509354374,946630823931,960889456254,974376608241,987166418772,
    999318183697,1010880020846,1021891081067,1032382948261,1042382290517,1051910891855,1060987801952,1069628965074,1077849329404,1085662023239,
    1093079781625,1100114374463,1106777747382,1113081457923,1119037025024,1124655470705,1129948531800,1134927667184,1139604407947,1143989854653,
    1148095256040,1151931485934,1155509222032,1158839070779,1161930938564,1164794170947,1167437881087,1169870293544,1172098977375,1174130805984,
    1175971992847,1177627337437,1179101217475,1180396708197,1181515582098,1182458592905,1183225351496,1183813224230,1184218831339,1184436342666,
    1184458449690,1184275127625,1183873983099,1183239391945,1182352341653,1181189485655,1179722260429,1177915788129,1175726565049,1173100073308,
    1169967836356,1166240561596,1161801030941,1156489247450,1150078483769,1142230783524,1132405816896,1119667492857,1102256731269,1078030368123,
    228626205169,350501194225,441007155600,512313419804,570738662625,620000863308,662459954444,699695488143,732809436742,762597293580,
    789649665610,814415661996,837243715044,858407948282,878126879395,896576557621,913899437786,930212170831,945609907216,960171438047,
    973961652158,987034708782,999436113378,1011204190438,1022372110262,1032968428335,1043018610125,1052545163342,1061569089434,1070109560364,
    1078184941934,1085812483794,1093009125261,1099791200795,1106174677831,1112174884200,1117807287680,1123086856685,1128028282591,1132645639516,
    1136952770844,1140962922701,1144688825486,1148142775379,1151336181915,1154279689857,1156983307925,1159456027049,1161705917375,1163740011244,
    1165564424278,1167183739396,1168601670627,1169820392273,1170840549812,1171661348480,1172280448768,1172693146184,1172893266753,1172871924345,
    1172618041529,1172117376278,1171352480972,1170301898424,1168939725047,1167234427596,1165147611701,1162632488038,1159631040875,1156070721198,
    1151859979374,1146879919298,1140973734968,1133927352901,1125437124395,1115050089275,1102044841851,1085185635245,1062722312522,1032388198609,
    198437275401,309922749513,395918483032,465772691239,524444929843,574925043254,619156514348,658469431299,693810948482,725877812537,
    755196507166,782174030454,807131152878,830324250437,851960936440,872211129869,891214774120,909088409389,925929112507,941818834659,
    956826737558,971011903804,984425234374,997110825807,1009107644769,1020450202971,1031169759256,1041294630529,1050851297000,1059864300338,
    1068357029501,1076351550173,1083869236674,1090930592304,1097555439613,1103762735337,1109571129780,1114998518038,1120062200276,1124778639952,
    1129163732742,1133232530010,1136999295407,1140477539109,1143679692115,1146617206008,1149300579322,1151739110579,1153940945612,1155912923766,
    1157660703757,1159188264571,1160498355893,1161591948943,1162468252483,1163124673308,1163556714514,1163757295820,1163717298220,1163424556167,
    1162864091744,1162017256196,1160861431391,1159369183553,1157507567077,1155236728172,1152508337918,1149263566471,1145429730097,1140916054322,
    1135607802096,1129356321041,1121965370110,1113167568564,1102585094466,1089659002697,1073514733204,1052894341185,1025952754487,990347130306,
    177586725786,281122780324,363300533685,431645499272,490170465952,541324715070,586725344403,627497452677,664455513744,698208409394,
    729223570441,757867970656,784435280494,809163869501,832249796488,853856060702,874119189703,893154763344,911060886514,927921862795,
    943810296185,958789421126,972914777308,986235468868,998795566755,1010634803407,1021789561420,1032293244758,1042177160483,1051470529041,
    1060201111185,1068395129855,1076077776691,1083273100901,1090004171986,1096292950657,1102160713915,1107627730868,1112713384168,1117435990784,
    1121813002669,1125860793754,1129594699237,1133029030496,1136176831897,1139049954248,1141659034013,1144013324697,1146120709256,1147987538198,
    1149618739032,1151017395501,1152185054258,1153121266490,1153823574807,1154287408146,1154505953954,1154469566331,1154166070197,1153579884881,
    1152692053047,1151479418033,1149914130701,1147962716059,1145585144501,1142733224780,1139348698515,1135360748610,1130682105113,1125203944079,
    1118788760740,1111258922147,1102380500946,1091836720798,1079185065554,1063784671314,1044741397327,1020748103924,989899490769,949815723076,
    162599281183,260030904118,339066503466,406006170635,464194005593,515679841268,561829674745,603605188494,641711742643,676683988096,
    708938271462,738806232061,766557170030,792412962413,816558867245,839151255488,860323185880,880189047874,898847570733,916384931322,
    932876608343,948389377721,962982780725,976710245483,989620281544,1001757139045,1013161646009,1023871582539,1033922411247,1043347343039,
    1052177858519,1060443681697,1068173200646,1075393400110,1082130008671,1088407405932,1094248965127,1099676811400,1104711918761,1109373976991,
    1113681551248,1117651911475,1121301065854,1124643766625,1127693319151,1130461636360,1132959198537,1135194925338,1137176167297,1138908547741,
    1140396044496,1141640624980,1142642456354,1143399502266,1143907480977,1144159713799,1144146968860,1143856916937,1143274263876,1142379945760,
    1141150998509,1139559728057,1137573059502,1135151499465,1132247994842,1128806115766,1124757837315,1120020611435,1114492973161,1108048696637,
    1100528654937,1091728289432,1081380051371,1069126280722,1054478614841,1036783320649,1015125232047,988170202630,953982510845,910178935361,
    151528877906,244224246162,320679873472,386346924592,444090944339,495666294269,542247449175,584668002937,623545743478,659354529318,
    692468144641,723188358711,751763616070,778401518437,803277874605,826543192396,848327395438,868743740156,887891401153,905858110846,
    922721775281,938552188371,953412310030,967359257728,980445332595,992718625725,1004223737569,1015002135157,1025092771889,1034532183593,
    1043354931411,1051593608926,1059279201111,1066441048571,1073106983408,1079303265167,1085054867859,1090385296341,1095316669603,1099869623125,
    1104063440109,1107915914987,1111443384145,1114660726394,1117581208786,1120216528264,1122576761035,1124670258275,1126503624379,1128081563575,
    1129406933173,1130480421327,1131300682882,1131863974789,1132164083618,1132192140791,1131936435165,1131381894637,1130510087925,1129298455856,
    1127720050673,1125742677430,1123328110869,1120430948643,1116997277307,1112962663752,1108249656995,1102764488658,1096392275208,1088990635179,
    1080380943429,1070335492607,1058560317993,1044671195194,1028172398005,1008403504250,984442731997,954947842290,917978477713,871176321498,
    143160882143,232119461761,306426667092,370931447948,428152787224,479625906875,526379912686,569149127856,608482227695,644804346271,
    678454704370,709710550164,738803051826,765927893288,791252942005,814923750885,837067572892,857796687015,877210621707,895398408403,
    912439987541,928407686052,943367331452,957379126196,970498536832,982776843624,994261766861,1004997800376,1015026748402,1024387836811,
    1033118097613,1041252398862,1048823758603,1055863332671,1062400543359,1068463038458,1074076939082,1079266700043,1084055185908,1088463600071,
    1092511597229,1096217174050,1099596697760,1102664904232,1105434771068,1107917548533,1110122703850,1112057831292,1113728619794,1115138704022,
    1116289692285,1117180874188,1117809299394,1118169438682,1118253083006,1118049131433,1117543373398,1116717982253,1115551413200,1114017649658,
    1112085833755,1109719369996,1106875029655,1103501699863,1099538885403,1094914537716,1089542334640,1083318111297,1076114821825,1067775939523,
    1058106724340,1046862253326,1033732943973,1018331061877,1000161109544,978565889023,952628871284,921015843023,881803637605,832682010781,
    136686416513,222626980637,295097689702,358511957913,415135269677,466339927278,513045120668,555908924856,595426187292,631983632996,
    665892952679,697411690633,726757028542,754114938812,779646780864,803494026889,825781714916,846621302781,866112592421,884345670508,
    901402136192,917356383483,932276576821,946225424486,959260955749,971437017968,982803828316,993408283843,1003294433590,1012503598213,
    1021074710253,1029044360924,1036447080231,1043315343792,1049679696687,1055568731693,1061009308883,1066026450625,1070643413579,1074881639065,
    1078760852366,1082298974960,1085512151571,1088414747528,1091019241766,1093336248911,1095374461122,1097140566319,1098639206845,1099872834513,
    1100841715201,1101543658299,1101974049402,1102125528883,1101987864425,1101547715846,1100788388770,1099689331729,1098225949394,1096368852614,
    1094083398059,1091328753325,1088056908259,1084211336301,1079725368260,1074519907473,1068500573707,1061554012174,1053542861275,1044299389499,
    1033617598561,1021243508880,1006866631442,990102721109,970463706610,947303401674,919720329422,886401724231,845459628440,794650236489,
    131543804970,214972414634,285817919518,348173503386,404117667793,454901396291,501361083759,544096709295,583561667398,620112816059,
    654040249194,685585930074,714955898031,742328332833,767859332531,791687040332,813934658712,834712931778,854121830100,872252240372,
    889187047112,905002256137,919767855910,933548506250,946404224635,958390837608,969560472884,979961848199,989640692590,998639871259,
    1006999692095,1014757965645,1021950259657,1028609921652,1034768199629,1040454236781,1045695270140,1050516553266,1054941426284,1058991283230,
    1062685661526,1066042171645,1069076522907,1071802520393,1074231972878,1076374707291,1078238508957,1079829044141,1081149810975,1082201997095,
    1082984463543,1083493489772,1083722768601,1083663096478,1083302221991,1082624590716,1081611072772,1080238459027,1078479204972,1076300679721,
    1073664631622,1070526220764,1066832960524,1062523317493,1057525006267,1051752661390,1045104964980,1037461034174,1028675722736,1018574048469,
    1006944982819,993535374274,978039717245,960082684893,939189020749,914729707316,885826231366,851198155231,809007191115,757089996015,
    127331451874,208593084822,277943661214,339237229300,394413315547,444632457332,490668916908,533078732513,572283687358,608617674296,
    642354042554,673722572437,702920512490,730119832544,755472385362,779113579425,801165056568,821736886594,840929065007,858833004128,
    875532498222,891104719321,905620985996,919147382758,931745373208,943472213401,954381396185,964522922276,973943681406,982687581202,
    990795827676,998306996174,1005257266248,1011680457582,1017608148817,1023069686498,1028092367566,1032701384685,1036919895312,1040769002577,
    1044267837101,1047433500817,1050281091297,1052823698209,1055072322490,1057035883829,1058721159577,1060132709229,1061272818131,1062141356717,
    1062735745941,1063050713545,1063078257500,1062807344237,1062223735817,1061309717720,1060043803520,1058400228935,1056348639975,1053853341404,
    1050872705881,1047358186841,1043253218852,1038491794226,1032996742861,1026677455689,1019427150029,1011119580506,1001605044344,990706105943,
    978213641234,963880102178,947409154669,928438287621,906509117654,881014556903,851105252041,815541639709,772546339072,720046679957,
    123756354986,203074219289,270996916868,331196896257,385509513015,435027751171,480479383384,522387415791,561149714626,597082661892,
    630446723299,661462207327,690319442775,717185435715,742208574541,765521964482,787245852654,807489603323,826353053101,843927846912,
    860298312344,875542354174,889732149369,902934710905,915212442500,926623521150,937222303413,947059582315,956182936727,964636863862,
    972463039598,979700398856,986385355133,992551847948,998231460582,1003453441249,1008244872756,1012630636462,1016633480734,1020274012598,
    1023570773323,1026540193528,1029196615808,1031552290462,1033617303038,1035399575290,1036904802782,1038136379602,1039095335356,1039780195148,
    1040186928679,1040308714770,1040135878385,1039655594581,1038851697341,1037704393443,1036189948473,1034280180145,1031942104031,1029137186608,
    1025820717915,1021940824515,1017437364549,1012240531362,1006269198119,999428809583,991608962849,982680694510,972493485382,960872474044,
    947614263388,932480179393,915185965057,895384719598,872637909739,846363923535,815747231229,779595603552,736200955933,683588246354,
    120602170185,198107970541,264621947226,323675779953,377025834408,425714419071,470434541328,511684461870,549844034191,585216342208,
    618051958101,648563813151,676936749040,703333743522,727900282771,750767448810,772054159005,791868976948,810311361776,827472884388,
    843438032784,858285027168,872086457052,884909801281,896817936431,907869494973,918119241422,927618318366,936414570613,944552681276,
    952074416333,959018713249,965421888386,971317694395,976737437285,981710008023,986262041641,990417896507,994199722197,997627459662,
    1000718911358,1003489705299,1005953315663,1008121057407,1010002019976,1011603062100,1012928747926,1013981270903,1014760384511,1015263262458,
    1015484433458,1015415552087,1015045313805,1014359163645,1013339090093,1011963328834,1010206035377,1008036781581,1005420172996,1002315116139,
    998674177950,994442625539,989557359686,983945607197,977523422561,970193875633,961845116674,952348412853,941556176153,929299162365,
    915382281457,899577941131,881615948490,861166943553,837814317327,811004429719,779958897757,743537464404,700107274950,647795158134,
    117708534903,193466060012,258555477299,316396398645,368684241897,416422933347,460279368999,500733241995,538150823623,572825069617,
    604998904528,634879443626,662647091425,688461460163,712465504078,734788430151,755547804485,774851242168,792797580089,809478001828,
    824976791812,839372088831,852736478339,865137478483,876638012001,887296745510,897168441909,906304198301,914751750043,922555610431,
    929757302796,936395456394,942506004012,948122247887,953274976238,957992503661,962300821200,966223588185,969782199327,972995791472,
    975881308737,978453473537,980724804831,982705611245,984403929249,985825512073,986973764250,987849664014,988451688312,988775672990,
    988814735245,988559049819,987995746092,987108621650,985877925191,984280054762,982287223550,979866966019,976981742380,973588234129,
    969636717422,965070162887,959823258153,953821258037,946978737622,939198187274,930368657554,920364502293,909043491075,896244042510,
    881781077166,865439527097,846964547279,826045551791,802289174704,775171349136,743953014537,707548969397,664405448067,612753177798,
    114957107979,188980788447,252605478054,309158463509,360286891532,406965079703,449840057747,489377441692,525933151470,559792323473,
    591191859333,620334170807,647395952042,672533882425,695888593516,717587456288,737746594502,756472487046,773863087186,790008878551,
    804993592333,818894913496,831785038816,843731136874,854795791352,865037325952,874510138102,883264931000,891349001526,898806383482,
    905678069670,912002114132,917813821599,923145820625,928028179510,932488453953,936551829131,940241121762,943576846093,946577225617,
    949258253454,951633668689,953714971970,955511416802,957029950873,958275199407,959249398058,959952313545,960381163601,960530477253,
    960392007025,959954510265,959203632328,958121626237,956687129287,954874861426,952655292203,949994165405,946852108092,943183972521,
    938938254191,934056289867,928471422819,922108077879,914880841002,906693509849,897438250397,886994444521,875226851543,861982878329,
    847088521645,830342102322,811504854339,790285633256,766315009488,739099343001,707940109784,671808946727,629233315846,578548097412,
    112261789868,184531399906,246635585270,301822367399,351699237407,397216967338,439007079741,477524263016,513116351344,546062271102,
    576594017689,604910043589,631183794277,655569261046,678204832080,699215995314,718717288605,736813839868,753602450133,769172598017,
    783607130962,796982935370,809371468686,820839199673,831448029325,841255604981,850315639252,858678137889,866389674565,873493537501,
    880029943297,886036144617,891546612630,896593116103,901204836489,905408421435,909228119556,912685790712,915800970498,918590885544,
    921070509262,923252542113,925147424323,926763325103,928106086122,929179199676,929983740009,930518282199,930778817885,930758616085,
    930448127376,929834770893,928902807792,927633069231,926002732195,923985024832,921548904097,918658610165,915273299413,911346454167,
    906825378349,901650532980,895754892962,889063295032,881491865855,872947454685,863326902154,852515926975,840387318623,826798266089,
    811586428657,794563934816,775508392009,754148309046,730138376533,703015622736,672122485224,636488154595,594722055767,545262083730,
    109561536371,180033839184,240553153869,294296299012,342836647471,387105405503,427721479016,465130722523,499674383494,531626228706,
    561214056739,588632809867,614052934944,637625831383,659487622472,679761801601,698561140632,715989186393,732141320284,747105724383,
    760964054979,773792085264,785660217856,796633910214,806774077988,816137401011,824776630464,832740813723,840075558296,846823181512,
    853022917348,858711028647,863920983304,868683538145,873026852842,876976547987,880555833018,883785522962,886684101035,889267736352,
    891550335115,893543523670,895256658190,896696811665,897868718829,898774749599,899414839043,899786404849,899884259850,899700474187,
    899224273932,898441835016,897336151459,895886774951,894069596302,891856565786,889215392525,886109141986,882495913709,878328341947,
    873553200824,868110910974,861935118783,854952322192,847081579348,838234050008,828312302937,817209215633,804806204525,790970635698,
    775552053183,758376467866,739237812674,717884100136,693993918449,667134715331,636689680615,601745413447,560992911246,512970871529,
    106814953176,175432910159,234299969907,286526093567,333653751709,376596974355,415963808843,452192548846,485618754855,516511646126,
    545095214410,571561110127,596076867557,618791277170,639838101170,659338681769,677403822376,694135253575,709626678172,723964708624,
    737229528804,749495515726,760831737282,771302366427,780967070579,789881311460,798096642688,805660932380,812618617878,819010858056,
    824875733976,830248364712,835161077764,839643496593,843722652985,847423048507,850766775878,853773540678,856460721686,858843390029,
    860934355854,862744153281,864281046988,865551016935,866557704303,867302380768,867783877534,867998501963,867939948172,867599161736,
    866964235492,866020212373,864748953317,863128892712,861134832807,858737688241,855904219424,852596687706,848772598711,844384315601,
    839378799238,833697303855,827275174848,820041691322,811919864454,802826016430,792669096226,781349591282,768757808279,754771385342,
    739251697557,722038449634,702941587710,681728198110,658100227434,631654910590,601815481367,567725121640,528155122176,481741962661,
    103996055732,170696037765,227844767075,278486966116,324135690065,365688983963,403744934088,438734918992,470989252312,500772881575,
    528306137356,553777421440,577351318839,599173911365,619376451944,638077946527,655387017350,671403347158,686218715493,699917914321,
    712579402072,724275909083,735074924001,745039099294,754226629377,762691545604,770484005871,777650515358,784234173213,790274826909,
    795809267242,800871346849,805492145113,809700058300,813520909967,816978014723,820092293257,822882297708,825364269423,827552158743,
    829457667244,831090233873,832457038492,833562984409,834410645144,835000230226,835329513884,835393751737,835185590956,834694939123,
    833908860290,832811389386,831383405182,829602406797,827442329186,824873321863,821861529066,818368817114,814352601856,809765590435,
    804555667916,798665772207,792033857828,784592817542,776270307269,766988331493,756662561091,745201264816,732503653742,718457509174,
    702935777165,685791469856,666850035136,645896991478,622656865177,596755754501,567655845893,534555550405,496304484904,451633297478,
    101090891905,165808249057,221177152687,270176755544,314290922722,354402020586,391098431425,424804795549,455846276012,484483573422,
    510933321708,535380589110,557986886910,578895431840,598234786503,616121421025,632661563471,647952627653,662084244010,675139158066,
    687193879236,698319273252,708581039561,718040109897,726753016974,734772185445,742146214560,748920097152,755135459051,760830714845,
    766041257498,770799578665,775135428192,779075905902,782645569618,785866500288,788758410801,791338673934,793622377256,795622342923,
    797349165606,798811199302,800014557986,800963096176,801658356548,802099533093,802283400293,802204230998,801853707990,801220798973,
    800291656352,799049446509,797474233667,795542783374,793228407682,790500788255,787325815476,783665400310,779477398482,774715484933,
    769329176090,763263838540,756460717698,748856883299,740385052051,730973170164,720543736793,709012765249,696288201659,682267677625,
    666835299079,649856854675,631172637330,610585801899,587842501138,562596558779,534347737212,502347924134,465522573559,422692471663,
    98094822099,160768105984,214302660953,261610401397,304145337694,342773829928,378074351100,410464640626,440264558534,467730402857,
    493074946792,516479751101,538103070229,558085064248,576551407331,593615831143,609381964301,623944746484,637391455343,649802590660,
    661252519197,671810056222,681538935347,690498201198,698742569897,706322716373,713285550714,719674435273,725529417286,730887385336,
    735782253691,740245083560,744304237201,747985470457,751312038010,754304759036,756982119928,759360303892,761453242817,763272636594,
    764827986906,766126584388,767173506657,767971597265,768521414407,768821192432,768866772549,768651523314,768166255697,767399106603,
    766335446178,764957725796,763245378987,761174658228,758718518324,755846493272,752524604083,748715262361,744377293628,739465931225,
    733932936799,727726666242,720792116371,713070867575,704500894366,695016145632,684545880575,673013668637,660335889618,646419615603,
    631159594545,614433759359,596096490267,575967676318,553814022929,529315791640,502008739784,471196186579,435876550952,394956451521,
    95010274231,155584335560,207238639484,252815338932,293737329579,330854204290,364734002265,395787164434,424327923963,450607897730,
    474835748388,497189298243,517823326895,536874728489,554466086314,570708196874,585701897952,599539469736,612305657779,624078544353,
    634930189680,644927203768,654131209449,662599229639,670384040327,677534454296,684095591495,690109093966,695613351918,700643660168,
    705232397181,709409146446,713200845149,716631876660,719724172658,722497278599,724968450465,727152685252,729062769699,730709298789,
    732100705652,733243248914,734141008482,734795863398,735207442087,735373083385,735287770030,734944053481,734331974859,733438959766,
    732249737197,730746210474,728907381441,726709226762,724124627040,721123304515,717671804708,713733490564,709268653252,704234592727,
    698585778767,692273934158,685248075620,677454443295,668836298695,659333507247,648881893785,637412288044,624849110290,611108383394,
    596094907868,579698062054,561785490756,542192847558,520706240326,497030983687,470737110943,441177123005,407419261670,368451509792,
    91844925660,150273098078,200010915435,243827770557,283113822129,318700860887,351145762873,380851121882,408125111203,433214311415,
    456322973683,477624919582,497271219987,515395290092,532116425456,547542303606,561770798550,574891368214,586986072396,598130431784,
    608394065214,617841252319,626531390000,634519374358,641855946506,648587972529,654758707957,660408010093,665572557634,670286006359,
    674579162780,678480104875,682014325244,685204822848,688072201693,690634735502,692908458633,694907196856,696642612904,698124223965,
    699359428020,700353491372,701109542707,701628550478,701909275361,701948232122,701739627382,701275290732,700544604178,699534411292,
    698228951969,696609760614,694655619440,692342479535,689643441093,686528754922,682965875935,678919535684,674351914215,669222761401,
    663489565735,657107633384,650030113549,642207913057,633589485282,624120420435,613742826467,602394424603,590007221811,576505651130,
    561803932358,545802151600,528380359429,509388968232,488632297336,465839275138,440612407883,412350995103,380189781939,343193575907,
    88610193720,144855721043,192651030921,234689576505,272326977008,306376037526,337381626981,365737858696,391746353186,415648259779,
    437643093447,457900401748,476567312000,493773554409,509634953158,524255900943,537731156671,550147217472,561583329862,572112336137,
    581801306786,590712093945,598901781138,606423059645,613324567180,619651163734,625444190053,630741676883,635578558107,639986824974,
    643995694228,647631727494,650918968845,653879035164,656531211154,658892512703,660977772150,662799668878,664368771756,665693555544,
    666780424065,667633698079,668255608234,668646272776,668803653056,668723517734,668399386508,667822469698,666981608999,665863204131,
    664451167592,662726854083,660669047694,658253931107,655455118700,652243718956,648588449007,644455762457,639810047101,634613758628,
    628827579214,622410482914,615319743278,607510835376,598937220481,589549949000,579297070932,568122783760,555966190954,542759566711,
    528425894817,512875214563,495999110330,477661736473,457684420294,435818243956,411696342723,384762356176,354214111490,319188700726,
    85320019440,139356877778,185194029368,225445851831,261431582947,293943807304,323514498404,350528622845,375280734067,398006144026,
    418899304324,438125219882,455826850071,472130049170,487147005059,500978681270,513716593889,525444165734,536237728461,546167355523,
    555297488511,563687481034,571392041287,578461602397,584942653806,590878012522,596307075386,601266024718,605788034866,609903424310,
    613639818099,617022265296,620073370856,622813384115,625260289917,627429870299,629335784303,630989598059,632400824257,633576937515,
    634523394877,635243624322,635739017355,636008907968,636050532226,635858996443,635427228734,634745929370,633803525698,632586119372,
    631077464798,629258932906,627109535179,624605941307,621722562001,618431662399,614703518591,610506571916,605807629671,600571994805,
    594763606184,588345087587,581277739239,573521431032,565034387555,555772807373,545690305532,534737114368,522858925690,509995274807,
    496077249087,481024086630,464738038464,447095992458,427935090057,407027113061,384033975094,358441168236,329506139046,296433780279,
    81989869487,133803100026,177676654634,216142911022,250482950227,281467924048,309616031533,335302432943,358814108300,380380136731,
    400189592903,418402686917,435158004660,450577354455,464769145494,477830791568,489850462820,500908419300,511078001472,520426448565,
    529015517403,536902016091,544138238750,550772329275,556848605093,562407823290,567487426390,572121743859,576342191934,580177422977,
    583653482082,586793922017,589619929388,592150410806,594402080024,596389517652,598125245759,599619757247,600881552572,601917154252,
    602731125243,603326058532,603702570219,603859280781,603792779924,603497600464,602966179659,602188822664,601153674321,599846689647,
    598251638790,596350106688,594121554195,591543380465,588591046736,585238224571,581456971453,577217891776,572490327183,567242474203,
    561441503928,555053595449,548043914458,540376501525,532014061192,522917600048,513045902362,502354783047,490796010141,478315802229,
    464852697732,450334392529,434672955706,417757023529,399438384354,379508091847,357655007380,333403995754,306068667919,274917332820,
    78635950621,128221612750,170135949930,206826747722,239535299782,269010190271,295755013948,320134501236,342427582221,362856734543,
    381605367826,398828670093,414660673015,429218993791,442608145465,454921896424,466244992564,476654467231,486220617487,495007806468,
    503075073164,510476655107,517262414545,523478194912,529166136588,534364937325,539110091224,543434085576,547366593817,550934621583,
    554162657349,557072784413,559684801322,562016305389,564082775786,565897631091,567472298981,568816244811,569937005884,570840205370,
    571529569223,572006917400,572272158409,572323274021,572156290682,571765260899,571142236279,570277246261,569158289071,567771327368,
    566100321076,564127262236,561832270063,559193689943,556188244676,552791198848,548976537224,544717120371,539984858137,534750812341,
    528985296772,522657897430,515737441603,508191884474,499988105002,491091564096,481465813382,471071798643,459866858610,447803329503,
    434826565932,420872003763,405860710461,389692120062,372231539860,353287909444,332575247867,309655349664,283894581215,254620415947,
    75274575574,122639401971,162608145633,197541821955,228640505985,256629195916,281996130176,305095043113,326196383805,345515698005,
    363230475900,379490686917,394425656460,408148692687,420760321161,432350594415,443000780154,452784644613,461769411925,470016549019,
    477582364778,484518520861,490872448501,496687697004,502004241059,506858734906,511284744180,515312937617,518971272979,522285139331,
    525277501600,527969009235,530378110911,532521135149,534412369376,536064115211,537486753590,538688772561,539676799497,540455614793,
    541028168047,541395571580,541557097477,541510166993,541250329851,540771254886,540064716564,539120590785,537926866570,536469667524,
    534733311958,532700379464,530351833170,527667143628,524624452315,521200738426,517371989990,513113347847,508399260151,503203570132,
    497499598748,491260154461,484457495822,477063218916,469048061785,460381583143,451031703496,440964056824,430141061358,418520624885,
    406054308204,392684599865,378340782423,362932179585,346336538018,328379350421,308798059490,287189005592,262967978030,235517520202,
    71921682299,117082515336,155127835498,188330175228,217847195220,244379432167,268399113382,290248482561,310189132715,328429393227,
    345140619550,360467400340,374534233605,387450028920,399311259448,410204216211,420206658224,429389066378,437815583374,445544779696,
    452630240598,459121064180,465062268003,470495128912,475457481464,479983965300,484106249549,487853218959,491251152666,494323862289,
    497092830341,499577315262,501794460471,503759371936,505485193259,506983158700,508262654121,509331244121,510194702633,510857026872,
    511320453565,511585455524,511650742280,511513255409,511168157044,510608831329,509826885856,508812165670,507552786169,506035179402,
    504244178563,502163110003,499773933152,497057376500,493993101957,490559865373,486735675085,482497921798,477823514485,472688954646,
    467070404307,460943687876,454284250650,447067048853,439266363591,430855499899,421806358942,412088835384,401669955741,390512678156,
    378574189617,365803379600,352137004017,337493416166,321761777177,304782861129,286315867601,265989374974,243265362528,217577524527,
    68592466361,111575534959,147727365369,179230785737,207200102886,232310675291,255018173658,275652937043,294467389846,311662411071,
    327403048284,341828383391,355057997680,367196341119,378335795486,388558868497,397939802091,406545794169,414437916723,421671861466,
    428298513211,434364434332,439912260425,444981030795,449606477584,453821265856,457655210283,461135455323,464286646751,467131065218,
    469688758501,471977642697,474013605724,475810581757,477380622484,478733947928,479879003650,480822487427,481569378755,482122953580,
    482484801419,482654825792,482631249533,482410617241,481987794153,481355979648,480506724436,479429962982,478114066669,476545912061,
    474710984554,472593487426,470176489169,467442061741,464371438437,460945163445,457143235770,452945224823,448330389297,443277739825,
    437766094885,431774076822,425280068080,418262104946,410697701461,402563568156,393835213787,384486385685,374488271337,363808386537,
    352408997879,340244782862,327259273855,313379045099,298503705874,282488106174,265111610868,246032817015,224756778132,200764607158,
    65301115168,106141204561,140436412417,170279138801,196739662281,220467612992,241901675012,261359953957,279085458826,295271436826,
    310076497833,323634127659,336058933204,347450871669,357898219362,367479701408,376266054821,384321215682,391703213322,398464894317,
    404654480920,410316041110,415489872589,420212823338,424518571057,428437855542,431998687412,435226522030,438144423729,440773194586,
    443131500532,445235968555,447101284821,448740265954,450163926657,451381528482,452400633768,453227132139,453865269491,454317664093,
    454585325463,454667659472,454562479370,454266016389,453772929855,453076333452,452167828199,451037552290,449674252024,448065367314,
    446197147628,444054769277,441622482166,438883743842,435821366850,432417655398,428654534553,424513652474,419976484295,415024385040,
    409638635629,403800434674,397490853691,390690735187,383380526561,375540017624,367147970183,358181598654,348615830677,338422277793,
    327567775117,316012216002,303705258958,290580943717,276548422048,261475483685,245160147431,227288907014,207406904076,185039132242,
    62060619245,100800173167,133281706857,161506957040,186501764043,208889647481,229091991754,247414426585,264090365210,279305294409,
    293211299638,305936217275,317589652833,328267064207,338052631577,347021319062,355240389656,362770555751,369666847473,375979313889,
    381753565318,387031228251,391850317054,396245544070,400248589044,403888323434,407191010993,410180475188,412878256119,415303734309,
    417474250744,419405200027,421110123295,422600776424,423887194249,424977737495,425879143954,426596555173,427133545503,427492140221,
    427672836983,427674616389,427494959593,427129867846,426573884256,425820132827,424860366240,423685030832,422283351279,420643427406,
    418752355266,416596345705,414160865246,411430762244,408390402051,405023790558,401314689562,397246707056,392803388100,387968259647,
    382724868399,377056769565,370947481889,364380390387,357338589995,349804640866,341760224056,333185659774,324059223007,314356191192,
    304047493364,293097708039,281462016684,269081222706,255873175950,241717540246,226429560147,209721607057,191176062929,170358461766,
    58882660377,95570854067,126286895126,152942089562,176517686175,197610876261,216625546454,233854693035,249522018273,263805171389,
    276849668423,288777677503,299693804862,309689027480,318843460422,327228347411,334907525212,341938535705,348373466762,354259629684,
    359640084362,364554078472,369037406344,373122708161,376839729126,380215535400,383274706428,386039495675,388529980263,390764179673,
    392758169828,394526172178,396080641674,397432331999,398590356692,399562234505,400353938355,400969922596,401413152766,401685126332,
    401785897516,401714093958,401466941575,401040293391,400428662801,399625274511,398622125087,397410059583,395978865006,394317372324,
    392413576998,390254754092,387827590316,385118300601,382112750861,378796569094,375155248228,371174225928,366838964251,362134987701,
    357047914336,351563442300,345667305227,339345179694,332582538248,325364421396,317675117701,309497717147,300813477973,291600946116,
    281834706536,271483533543,260507575104,248853749546,236447821060,223180332372,208882409830,193290389847,176021190446,156677743767,
    55777545598,90469352815,119472486505,144608493306,166814120719,186660171006,204532945188,220712730033,235413464034,248804930845,
    261026071631,272193399903,282406551801,291752064733,300306039350,308136056677,315302589978,321860076948,327857731790,333340198071,
    338348055899,342918244877,347084409725,350877188221,354324459905,357451553455,360281430669,362834840415,365130461073,367185014085,
    369013372244,370628644774,372042260620,373264030899,374302207249,375163525923,375853255084,376375223075,376731849466,376924169009,
    376951860489,376813269931,376505443008,376024163019,375363994763,374518345643,373479535965,372238882980,370786798082,369112889110,
    367206076462,365054701958,362646650756,359969457936,357010419457,353756691864,350195384013,346313627718,342098647707,337537793954,
    332618567098,327328603343,321655630573,315587380458,309111450409,302215091192,294884909819,287106455614,278863634719,270137896374,
    260907079525,251143705386,240812377557,229865532226,218236123458,205824646929,192476850764,177951231346,161896684713,143950594373,
    52754192228,85509470224,112855890279,136526314746,157413306607,176061365520,192839222654,208014455794,221791245433,234331527581,
    245767699840,256210664692,265755142134,274483292114,282467269176,289771064418,296451863351,302561077103,308145124632,313246060387,
    317902062818,322147840732,326014965317,329532146578,332725471467,335618602539,338232953596,340587836803,342700598047,344586725365,
    346259951619,347732335693,349014341400,350114897381,351041453038,351800021720,352395226901,352830331882,353107272689,353226685721,
    353187941080,352989172493,352627317111,352098161892,351396396471,350515681896,349448727075,348187375983,346722704512,345045119660,
    343144468964,341010141786,338631180873,335996379285,333094380465,329913767722,326443146102,322671205036,318586779826,314178879073,
    309436705248,304349638356,298907192983,293098934905,286914351500,280342653962,273372501435,265991617551,258186249263,249940415349,
    241234841796,232045386932,222340643040,212078016864,201196985029,189607137497,177167666706,163657531287,148755193617,132129733259,
    49820142164,80702748857,106451504676,128712027605,148333219931,165833500478,181564141930,195780084364,208675810056,220405467507,
    231094975666,240849696745,249759510822,257902280961,265346299381,272152053106,278373526759,284059192019,289252759163,293993779119,
    298318112787,302258320542,305843980448,309101953009,312056608686,314730017766,317142117708,319310853440,321252305814,322980794958,
    324508977589,325847924470,327007195289,327994896244,328817733961,329481058125,329988907073,330344039322,330547968781,330600996400,
    330502248196,330249711664,329840282323,329269817128,328533194116,327624385760,326536538003,325262057155,323792703553,322119685588,
    320233761402,318125332214,315784543907,313201374964,310365726672,307267503474,303896686109,300243387206,296297905320,292050748105,
    287492648672,282614548345,277407554738,271862862713,265971632756,259724806835,253112852323,246125406918,238750778686,230975252456,
    222782107855,214150167879,205051588388,195448246769,185285529498,174481326889,162907178540,150360913311,136548293279,121167524405,
    46981606599,76058564083,100270858936,121178628682,139587824686,155991129118,170722554303,184024538135,196081973437,207041319476,
    217022111667,226124266956,234432921404,242021737918,248955243534,255290518160,261078441709,266364641324,271190211736,275592291434,
    279604512472,283257372969,286578541398,289593109572,292323809564,294791194793,297013799173,299008270663,300789493015,302370684177,
    303763488496,304978050650,306023086835,306905940345,307632633851,308207911831,308635286076,308917069350,309054413234,309047343883,
    308894804625,308594698224,308143939002,307538511429,306773533929,305843333911,304741526443,303461098416,301994497285,300333718919,
    298470401316,296395910116,294101430900,291578048901,288816830322,285808894521,282545479381,279017990627,275218049265,271137510993,
    266768478910,262103285560,257134452145,251854613621,246256404597,240332287919,234074317044,227473807383,220520874649,213203795079,
    205508100366,197415241041,188900550940,179929922943,170454092391,160398517763,149646066108,138011947676,125227099742,111016463933,
    44243530234,71584242448,94322786588,113935866021,131187355156,146544652579,160324785843,172757883592,184019401665,194248242283,
    203557679139,212042300180,219782610442,226848183248,233299888871,239191506306,244570914508,249480997219,253960331842,258043739656,
    261762715911,265145785303,268218792309,271005142412,273526008518,275800503308,277845830355,279677411035,281308999812,282752777851,
    284019440407,285118267456,286057191563,286842851755,287480644533,287974766445,288328259894,288543049141,288619980903,288558864056,
    288358516313,288016811299,287530734671,286896445722,286109342822,285164137683,284054931603,282775295399,281318352373,279676859674,
    277843294223,275809930862,273568926127,271112390483,268432461649,265521369448,262371494209,258975410467,255325928512,251416110469,
    247239279796,242789002810,238059049076,233043320471,227735744158,222130113060,216219865442,209997780836,203455553999,196583205156,
    189368246409,181794451809,173839984573,165474339873,156653089589,147308586662,137334080038,126560772364,114742789844,101629590099,
    41609667773,67285197373,88613618057,106990486499,123138616424,137500671101,150377036893,161985776573,172493099810,182030513599,
    190705174907,198606477244,205810422153,212382615560,218380388696,223854333300,228849437086,233405946278,237560022918,241344269218,
    244788137880,247918270636,250758774688,253331452252,255655996614,257750155886,259629876259,261309422460,262801486837,264117278378,
    265266605591,266257944098,267098501550,267794270084,268350076427,268769624868,269055543668,269209423455,269231860467,269122499731,
    268880084993,268502509224,267986872931,267329546681,266526236082,265572053551,264461590844,263188993989,261748040222,260132212941,
    258334780286,256348866460,254167527730,251783817879,249190854311,246381876279,243350297009,240089742351,236594087033,232857467781,
    228874290001,224639208934,220147091264,215392947967,210371833963,205078699698,199508186762,193654346715,187510248110,181067433207,
    174315150768,167239225181,159820334863,152031203150,143831771612,135160669037,125920651259,115957620336,105047038529,92960822674,
    39082673195,63165082486,83147392967,100346503313,115445303742,128862352155,140881795955,151709918987,161503908613,170388063848,
    178463589669,185814835136,192513437917,198621168209,204191943356,209273287286,213907410671,218132031499,221981000962,225484802152,
    228670940705,231564266564,234187236681,236560133027,238701248488,240627042190,242352275132,243890124389,245252286283,246449061038,
    247489431482,248381127860,249130690154,249743519403,250223927191,250575179200,250799542371,250898325546,250871924996,250719870327,
    250440876558,250032896493,249493179491,248818333172,248004386428,247046857628,245940822758,244680985103,243261746235,241677274861,
    239921578589,237988568965,235872130400,233566179452,231064724379,228361917372,225452101006,222329842305,218989964266,215427556320,
    211637978553,207616842626,203359974635,198863351573,194123007293,189134894464,183894695156,178397560969,172637750780,166608130584,
    160299467905,153699392788,146790816490,139549352558,131938887699,123903759529,115355422529,106153276923,96092396172,84965253944,
    36664193400,59225949650,77926075968,94005464809,108108320351,120629793712,131838245134,141928503347,151048985189,159316990302,
    166827952841,173661340077,179884575178,185555731768,190725444145,195438292132,199733826672,203647348996,207210505399,210451760645,
    213396769117,216068680082,218488386863,220674733530,222644690881,224413503563,225994818344,227400792288,228642190347,229728465876,
    230667835497,231467341390,232132911349,232669409208,233080683907,233369613712,233538154097,233587380279,233517534442,233328073397,
    233017721551,232584523668,232025902637,231338719125,230519331662,229563660725,228467252260,227225342148,225832921522,224284799897,
    222575670662,220700170337,218652941070,216428684262,214022214183,211428504747,208642730811,205660298104,202476870485,199088378046,
    195491019184,191681241409,187655705481,183411225333,178944679993,174252885248,169332418186,164179377151,158789048016,153155444034,
    147270657386,141123905297,134700078759,127977376900,120923246159,113487214080,105588688446,97099453636,87832591695,77599376280,
    34354964148,55468409123,72949773181,87966721603,101126090750,112800379755,123242654402,132636642620,141122265526,148810049486,
    155789852310,162136432221,167913154852,173174542034,177968079945,182335530871,186313905229,189936200080,193231963258,196227741965,
    198947434732,201412580507,203642594595,205654964292,207465415246,209088050618,210535472292,211818883294,212948180106,213932029320,
    214777938970,215492318557,216080537132,216546972984,216895062416,217127344545,217245509708,217250443353,217142274166,216920422421,
    216583652637,216130125483,215557453520,214862757997,214042725512,213093667784,212011580567,210792203128,209431078224,207923609942,
    206265123407,204450918741,202476327671,200336761994,198027761767,195545037114,192884504860,190042314701,187014872643,183798847014,
    180391168662,176789011781,172989759335,168990946308,164790177252,160385007040,155772778425,150950400447,145914041170,140658704636,
    135177635352,129461443211,123496772588,117264134135,110734184693,103861167541,96571757425,88749091484,80222773849,70821258233,
    32154908191,51891791459,68216949015,82227692029,94494869843,105369128956,115088766180,123826787450,131714911407,138857131108,
    145337932876,151227546322,156585442079,161462738900,165903912401,169948035501,173629698092,176979705789,180025614055,182792152530,
    185301558210,187573848757,189627045550,191477358572,193139343475,194626033074,195949051803,197118712657,198144104560,199033165415,
    199792750203,200428688966,200945843142,201348154602,201638694126,201819706576,201892659446,201858287423,201716640561,201467132282,
    201108590734,200639308952,200057097902,199359340015,198543042223,197604891447,196541309073,195348505721,194022536262,192559352747,
    190954858799,189204958709,187305608632,185252860344,183042904460,180672107735,178137045448,175434524188,172561601870,169515591888,
    166294061727,162894813891,159315852646,155555330458,151611470860,147482457717,143166284926,138660551988,133962181288,129067029436,
    123969340753,118660945081,113130038214,107359196180,101321970026,94976885968,88257254542,81056612161,73219708467,64590685580,
    30063229814,48494302385,63724632162,76784112883,88209033412,98329020743,107368153430,115489113161,122815723513,129445694729,
    135458354196,140919588825,145885140538,150402876118,154514399499,158256222889,161660635477,164756363478,167569074974,170121780647,
    172435148637,174527762543,176416331962,178115866987,179639826329,181000241453,182207824611,183272060594,184201289476,185002776315,
    185682776283,186246590788,186698622203,187042422252,187280740044,187415567277,187448186429,187379215254,187208654156,186935933013,
    186559960516,186079172011,185491579500,184794821764,183986213761,183062797989,182021394761,180858652563,179571098469,178155186528,
    176607347269,174924032293,173101760543,171137157708,169026994934,166768221999,164357995867,161793700404,159072963348,156193658840,
    153153904671,149952043423,146586610541,143056283836,139359811381,135495908747,131463120027,127259629364,122883000995,118329822421,
    113595203226,108672040234,103549900792,98213205573,92638113964,86787040522,80599351833,73978103322,66781917253,58869252275,
    28078507820,45273173992,59468615504,71630281399,82261357072,91671307044,100070560649,107611886902,114411532009,120561181353,
    126135221177,131195385096,135793854715,139975396970,143778883155,147238392928,150384033580,153242562555,155837863838,158191325816,
    160322138355,162247535995,163982996406,165542404875,166938193867,168181460128,169282066626,170248729412,171089096047,171809812176,
    172416583924,172914232272,173306746236,173597330494,173788452729,173881888423,173878768139,173779621227,173584421742,173292633466,
    172903256787,172414873907,171825695684,171133608347,170336219361,169430904885,168414856090,167285125417,166038672720,164672409444,
    163183243631,161568120367,159824063519,157948211167,155937850193,153790445713,151503666158,149075400250,146503771237,143787138032,
    140924091311,137913434952,134754155454,131445374371,127986280978,124376036968,120613648029,116697790212,112626571060,108397202228,
    104005540209,99445413650,94707601574,89778171615,84635633323,79245930172,73553952854,67471464187,60869783596,53620426059,
    26198782552,42224805633,55443641573,66759278847,76643273042,85385798225,93184215596,100181802272,106487551521,112187386520,
    117350973197,122036082970,126291506159,130159061777,133675026674,136871174754,139775548482,142413045132,144805865634,146973870362,
    148934859009,150704799518,152298014916,153727338202,155004243721,156138957584,157140553854,158017036794,158775415260,159421766357,
    159961295260,160398387891,160736662525,160979016451,161127672299,161184221933,161149672298,161024487774,160808634132,160501621378,
    160102547946,159610143151,159022810882,158338673015,157555611908,156671314180,155683313333,154589032187,153385825065,152071018077,
    150641949975,149096008779,147430669364,145643525256,143732319458,141694970503,139529594393,137234519113,134808296466,132249701989,
    129557730118,126731576000,123770606260,120674314258,117442257266,114073968141,110568836753,106925950124,103143873093,99220348163,
    95151874921,90933094693,86555856296,82007697489,77269245020,72309644164,67078822108,61496501576,55445615071,48809577481,
    24421639117,39344897828,51643577893,62163180934,71345110777,79461130051,86696119340,93184289698,99027709460,104306804478,
    109086742262,113421523258,117356714875,120931338867,124179214104,127129933447,129809589252,132241324677,134445755981,136441307050,
    138244472721,139870034004,141331233788,142639922536,143806681888,144840928727,145751005937,146544260311,147227113164,147805121212,
    148283033943,148664844554,148953839887,149152645842,149263272331,149287155821,149225203320,149077832956,148845015690,148526315772,
    148120932177,147627738297,147045322600,146372028864,145605995507,144745195900,143787477553,142730600981,141572278227,140310209534,
    138942120380,137465794585,135879108105,134180057490,132366787311,130437613135,128391040654,126225777995,123940745437,121535074288,
    119008101298,116359350909,113588507381,110695372748,107679808262,104541652603,101280612474,97896115540,94387109160,90751785390,
    86987196111,83088690518,79049061497,74857158916,70495516651,65936184279,61133678894,56014995450,50473680870,44403989875,
    22744284238,36628575437,48061577690,57833250009,66356316066,73885006015,80592308793,86603796596,92014941613,96900937294,
    101322673976,105330571084,108967139723,112268752882,115266905431,117989131191,120459684263,122700056782,124729375695,126564716895,
    128221352651,129712953714,131051754389,132248689474,133313510482,134254883694,135080475799,135797027701,136410421569,136925739041,
    137347316179,137678792590,137923159510,138082803683,138159550605,138154705342,138069094382,137903104175,137656720455,137329566247,
    136920940574,136429855462,135855073684,135195146010,134448447528,133613214741,132687581522,131669614686,130557349095,129348821010,
    128042101594,126635326795,125126727662,123514655777,121797607578,119974244573,118043409940,116004138885,113855666493,111597425742,
    109229041314,106750312351,104161185930,101461717612,98652016921,95732171659,92702147052,89561650552,86309947284,82945608275,
    79466158495,75867562995,72143447476,68283832825,64272970751,60085544726,55680253054,50990730893,45920220644,40372845934,
    21163616947,34070500488,44690226520,53760109768,61665649523,68644416181,74858093091,80424038953,85431456912,89950571081,
    94038213713,97741410706,101099780732,104147193557,106912950927,109422646407,111698804419,113761365863,115628060440,117314701288,
    118835417191,120202842183,121428270479,122521785096,123492367088,124347987905,125095690201,125741657757,126291279121,126749203191,
    127119391745,127405166604,127609255672,127733835017,127780570127,127750654779,127644850568,127463523300,127206679889,126874003929,
    126464891759,125978486892,125413714991,124769318309,124043889185,123235904127,122343756772,121365790375,120300329770,119145711637,
    117900314776,116562587013,115131072365,113604433695,111981474251,110261155374,108442610854,106525155549,104508291618,102391705809,
    100175262822,97858988619,95443045241,92927693836,90313243947,87599983546,84788086128,81877486517,78867711757,75757650769,
    72545232707,69226957851,65797186389,62246984343,58562150752,54719757341,50682309870,46389503350,41753430911,36687196582,
    19676293318,31664975009,41521675378,49933903299,57261365530,63725833867,69478265441,74628226167,79258973452,83436021640,
    87212360543,90631806548,93731246225,96542188068,99091867942,101404054313,103499646885,105397131550,107112929333,108661672430,
    110056421897,111308845359,112429362300,113427264800,114310820154,115087357842,115763345768,116344456453,116835627394,117241114030,
    117564539781,117808941105,117976811325,118070140697,118090455524,118038854916,117916047964,117722387936,117457906800,117122348424,
    116715202113,116235734592,115683022369,115055983524,114353408564,113573991691,112716360970,111779107956,110760816753,109660091432,
    108475583342,107206015295,105850205853,104407089476,102875735534,101255363782,99545356699,97745266593,95854820416,93873916472,
    91802617450,89641134344,87389802577,85049047420,82619336859,80101116986,77494726471,74800282576,72017526303,69145611796,
    66182812608,63126093722,59970462994,56707919337,53325655608,49802908731,46105650340,42179102853,37943434326,33319916764,
    18278784976,29406033690,38547760267,46344434599,53131372005,59115390745,64437291176,69199260122,73478926947,77337350892,
    80823890455,83979332196,86837986703,89429139028,91778082357,93906871257,95834881817,97579237384,99155135230,100576104894,
    101854212059,103000224955,104023750520,104933347660,105736623615,106440315817,107050363764,107571971634,108009665423,108367343263,
    108648322901,108855384517,108990812213,109056431955,109053648449,108983479763,108846592149,108643332085,108373758493,108037673671,
    107634654429,107164081749,106625170693,106016999704,105338538983,104588679138,103766258744,102870091338,101898991779,100851801055,
    99727410876,98524785376,97242982787,95881173313,94438655869,92914871556,91309414218,89622036207,87852651986,86001334370,
    84068307351,82053930644,79958677122,77783100493,75527791565,73193318616,70780148745,68288543316,65718416275,63069141735,
    60339285904,57526216882,54625513616,51630007860,48528148117,45301134044,41918091155,38329281161,34462235190,30245650911,
    16967431125,27287525906,35760107603,42981292859,49263370227,54799029573,59719471303,64119907800,68072650955,71634553520,
    74851548371,77761566901,80396495090,82783527826,84946134465,86904762666,88677361964,90279781731,91726076670,93028748359,
    94198936007,95246572154,96180510184,97008630507,97737930995,98374603979,98924103943,99391206638,99780063048,100094247014,
    100336800104,100510272094,100616760082,100657944237,100635122452,100549242830,100400936224,100190546196,99918159027,99583632490,
    99186624714,98726621657,98202964694,97614877596,96961492588,96241876552,95455056184,94600042527,93675854871,92681543146,
    91616210039,90479030429,89269270690,87986304514,86629627615,85198869408,83693801999,82114344779,80460566988,78732683596,
    76931048020,75056137321,73108530922,71088880442,68997869154,66836157009,64604308367,62302696171,59931372398,57489892382,
    54977070321,52390623736,49726635167,46978680073,44136338255,41182588382,38089425029,34811702058,31283661049,27440747531,
    15738485103,25303188855,33150227896,39833962577,45644978295,50762638643,55309086021,59372952328,63021534168,66307719410,
    69274214847,71956265782,74383479772,76581089973,78570856145,80371721665,82000302403,83471258357,84797579057,85990809193,
    87061226948,88017989570,88869252694,89622269823,90283477136,90858565829,91352545772,91769801197,92114141505,92388846186,
    92596707047,92740066352,92820853550,92840618861,92800565737,92701581280,92544266590,92328964730,92055788630,91724647822,
    91335275156,90887252208,90380034702,89812977305,89185357521,88496399632,87745297611,86931237402,86053418540,85111074343,
    84103491766,83030028773,81890131503,80683348239,79409342285,78067902062,76658948702,75182539636,73638870269,72028269602,
    70351192917,68608207656,66799973374,64927213643,62990678503,60991093826,58929094965,56805139001,54619386371,52371540580,
    50060625357,47684660895,45240173876,42721404057,40118950653,37417404672,34591369866,31599882926,28383298024,24883190083,
    14588155120,23446711252,30709596972,36891918615,42263837325,46992166996,51190517280,54941321509,58307153811,61337170999,
    64071046592,66541502860,68776009635,70797961669,72627518599,74282217659,75777429715,77126705981,78342044412,79434100282,
    80412352763,81285240914,82060275268,82744130944,83342727089,83861294745,84304436581,84676179214,84980020895,85218973736,
    85395603343,85512064630,85570136229,85571251960,85516531186,85406807235,85242655673,85024420359,84752239362,84426069762,
    84045712355,83610835106,83120996545,82575668530,81974258115,81316129395,80600624347,79827083033,78994863125,78103358090,
    77152014978,76140349925,75067963393,73934552464,72739922097,71483993813,70166812060,68788546945,67349495146,65850075370,
    64290821073,62672367026,60995430482,59260785034,57469225880,55621523240,53718361475,51760258795,49747459180,47679786225,
    45556440160,43375703205,41134493845,38827645411,36446675860,33977637367,31397505835,28669126316,25738418303,22552522095,
    13512639557,21711788289,28429725765,34144707563,39107701965,43473722230,47348352419,50808196124,53911387625,56703578152,
    59221593593,61495789909,63551634177,65410800824,67091953977,68611318327,69983104144,71219830453,72332573460,73331162924,
    74224337623,75019872296,75724681888,76344908608,76885996237,77352753663,77749410805,78079667616,78346738747,78553393137,
    78701991122,78794518006,78832616226,78817614798,78750557656,78632230176,78463185476,78243768662,77974140874,77654302254,
    77284114761,76863323791,76391579684,75868458577,75293482405,74666138794,73985899997,73252241180,72464658039,71622683142,
    70725901849,69773966122,68766608018,67703650502,66585017244,65410740060,64180964212,62895950391,61556075010,60161825550,
    58713793388,57212661053,55659184568,54054169152,52398437146,50692785175,48937928352,47134426861,45282587346,43382329734,
    41433002457,39433114470,37379930006,35268812974,33092109490,30837195807,28483203885,25996444777,23327902659,20429769149,
    12508157539,20092169000,26302220189,31582017203,36164517314,40193653254,43767471460,46957100729,49816507363,52388053685,
    54705896116,56798174482,58688482209,60396886147,61940654621,63334788842,64592418661,65725103553,66743064084,67655364890,
    68470059640,69194309423,69834480023,70396223194,70884546033,71303870325,71658084759,71950590753,72184344196,72361892509,
    72485409345,72556725990,72577361410,72548549757,72471266797,72346254633,72174046143,71954987509,71689260501,71376903720,
    71017833639,70611864504,70158728077,69658092715,69109581633,68512791003,67867307123,67172722957,66428653999,65634752939,
    64790723891,63896334668,62951428717,61955934593,60909874467,59813370467,58666649054,57470042367,56223988002,54929024311,
    53585783394,52194979030,50757390160,49273838349,47745158173,46172157890,44555568332,42895975836,41193732326,39448834042,
    37660753446,35828195614,33948730005,32018195000,30029683362,27971771114,25825549343,23560482264,21132161073,18497360425,
    11570974735,18581695979,24318831031,29193734063,33422482299,37138618066,40433118212,43371977221,46005254109,48372229886,
    50504561994,52428317618,54165339700,55734194908,57150850584,58429169018,59581275659,60617839181,61548286984,62380975537,
    63123325419,63781931602,64362654081,64870693612,65310656332,65686609048,66002127943,66260341355,66463968760,66615355417,
    66716504784,66769107866,66774571246,66734042760,66648436113,66518453895,66344610265,66127251866,65866578436,65562662441,
    65215468444,64824871411,64390674795,63912627984,63390442943,62823810659,62212416697,61555956126,60854147795,60106747471,
    59313560536,58474452879,57589361432,56658302448,55681378872,54658785715,53590813618,52477849676,51320376781,50118968943,
    48874284470,47587054586,46258068002,44888150029,43478135295,42028831644,40540973383,39015160045,37451774463,35850872411,
    34212029771,32534121216,30814985798,29050886374,27235589003,25358756777,23403260498,21341431838,19133050887,16739048966,
    10697424969,17174338443,22471495214,26969990687,30870101354,34295638654,37330957435,40037243543,42460897969,44638318736,
    46598827018,48366554125,49961709754,51401462455,52700568580,53871831643,54926444619,55874250352,56723942003,57483221486,
    58158925114,58757126177,59283219230,59741990503,60137677949,60474022731,60754314590,60981431783,61157877450,61285811991,
    61367083322,61403254285,61395628777,61345275689,61253051818,61119623267,60945486480,60730987626,60476341651,60181650385,
    59846920364,59472079632,59056994294,58601484444,58105339314,57568332196,56990234513,56370829281,55709923925,55007362043,
    54263034710,53476890135,52648942932,51779281350,50868073624,49915572508,48922118145,47888138437,46814148065,45700743847,
    44548598161,43358448223,42131081709,40867317428,39567980203,38233867779,36865708078,35464103336,34029455507,32561865897,
    31060996295,29525868014,27954558350,26343710095,24687696575,22977165776,21196604827,19320952062,17313794683,15139832642,
    9883928074,15864219306,20752369312,24901203703,28496225685,31652144415,34447119656,36937839284,39167283967,41169157754,
    42970600459,44593937589,46057856949,47378225801,48568674769,49641024425,50605603250,51471489556,52246697759,52938325562,
    53552670699,54095326150,54571258344,54984872468,55340068251,55640287877,55888558270,56087528348,56239502962,56346473134,
    56410144283,56431961802,56413135408,56354661436,56257344139,56121815571,55948555070,55737907197,55490099326,55205258324,
    54883426924,54524579134,54128635362,53695476938,53224959892,52716928470,52171227852,51587716266,50966276493,50306826372,
    49609328860,48873800565,48100319909,47289033401,46440161109,45554000450,44630928463,43671401814,42675955544,41645198526,
    40579807133,39480515181,38348100542,37183367289,35987122597,34760146438,33503152528,32216737414,30901312590,29557013284,
    28183572341,26780137862,25344997814,23875135220,22365471230,20807546101,19187314532,17482083579,15658899151,13685876845,
    9127004217,14645636659,19153855805,22978103270,26290084754,29196004841,31768234397,34059258964,36108865037,37948242409,
    39602496712,41092271107,42434837092,43644852360,44734902482,45715896763,46597363351,47387673788,48094215901,48723530344,
    49281418829,49773032304,50202943333,50575206663,50893411070,51160723975,51379930855,51553470015,51683464245,51771749058,
    51819899007,51829251549,51800929703,51735862804,51634806280,51498360111,51326986839,51121028168,50880721171,50606213644,
    50297579122,49954830992,49577936306,49166828994,48721422380,48241621415,47727334151,47178482636,46595013216,45976905914,
    45324183362,44636918335,43915240909,43159343910,42369487593,41546002795,40689292700,39799832536,38878168128,37924911470,
    36940734668,35926360521,34882550083,33810086192,32709752250,31582304491,30428436345,29248732055,28043604957,26813214626,
    25557352415,24275276052,22965459922,21625191876,20249887365,18831894955,17358501521,15809165850,14154074779,12364438558,
    8423285098,13513080307,17668622974,21191755002,24241309286,26915552894,29281453400,31387574726,33270723894,34959746980,
    36477855011,37844125799,39074514514,40182556054,41179867205,42076513688,42881283829,43601896741,44245162574,44817108903,
    45323080810,45767822320,46155543420,46489976295,46774423557,47011799821,47204668462,47355274069,47465571987,47537254668,
    47571776205,47570374573,47534092706,47463797790,47360199620,47223867696,47055247877,46854677705,46622401326,46358583603,
    46063323876,45736668869,45378625280,44989171803,44568270477,44115877740,43631954772,43116477278,42569444706,41990888604,
    41380880537,40739538732,40067034341,39363596157,38629514599,37865144320,37070905528,36247283449,35394826723,34514143128,
    33605893806,32670784459,31709553817,30722958459,29711753346,28676666466,27618366341,26537419806,25434235930,24308990798,
    23161523695,21991187155,20796620646,19575385266,18323342563,17033573305,15694573346,14287755409,12786157545,11163792874,
    7769522376,12461243910,16289619116,19533575147,22339946633,24799599992,26974464824,28909449447,30638584854,32188534971,
    33580748392,34832848317,35959568169,36973402105,37885070190,38703858453,39437872403,40094229759,40679208646,41198364262,
    41656621119,42058348340,42407421829,42707276556,42960951473,43171128301,43340165823,43470130192,43562822480,43619803274,
    43642415531,43631805288,43588941256,43514632734,43409546627,43274223269,43109091802,42914484296,42690649486,42437765714,
    42155953529,41845287472,41505807546,41137530128,40740458257,40314591605,39859935792,39376511159,38864361002,38323559010,
    37754216271,37156487121,36530574616,35876734595,35195279069,34486578344,33751061979,32989218058,32201591485,31388779863,
    30551428022,29690219807,28805867399,27899097353,26970632750,26021170044,25051349458,24061716578,23052671435,22024400267,
    20976781402,19909249393,18820590011,17708609423,16569571851,15397221288,14181150503,12904545921,11543032814,10073162014,
    7162593557,11485033118,15010081593,17995339667,20576469237,22837443416,24835499282,26612141196,28198816608,29620160145,
    30895982996,32042558491,33073487765,34000301819,34832892102,35579825246,36248577570,36845713108,37377020222,37847618872,
    38262045818,38624324410,38938022358,39206300437,39431954378,39617451065,39764960562,39876384402,39953381286,39997390023,
    40009650805,39991224484,39943010761,39865764806,39760113020,39626567661,39465541020,39277358434,39062270898,38820466932,
    38552084096,38257219745,37935941455,37588296929,37214323297,36814056112,36387537719,35934825115,35455997296,34951161865,
    34420461224,33864077711,33282238372,32675218449,32043344246,31386994843,30706602744,30002653000,29275681445,28526270746,
    27755045232,26962663253,26149807309,25317171217,24465443773,23595287630,22707312341,21802039463,20879856341,19940954253,
    18985243128,18012228510,17020825941,16009061508,14973562989,13908675088,12804985576,11647290435,10413561688,9082646998,
    6599505703,10579570267,13823541440,16569188022,18941777116,21018867132,22853328776,24483500160,25938427077,27240859336,
    28409088952,29458138459,30400561357,31246998915,32006578370,32687203816,33295772618,33838339293,34320240824,34746195626,
    35120382491,35446505424,35727847457,35967316083,36167482366,36330614753,36458708979,36553514477,36616558340,36649166702,
    36652484528,36627493541,36575029086,36495795542,36390380891,36259270228,36102858817,35921464059,35715337064,35484673514,
    35229624178,34950304706,34646805108,34319198720,33967550612,33591925687,33192396196,32769048765,32321990945,31851357071,
    31357313731,30840064265,30299852915,29736967814,29151743395,28544561751,27915853030,27266094448,26595808489,25905559150,
    25195947057,24467602380,23721175718,22957326323,22176707160,21379945654,20567619169,19740223320,18898130063,18041531650,
    17170363402,16284192352,15382049260,14462157681,13521473701,12554886095,11553884997,10504726493,9387510422,8183162500,
    6077397110,9740195811,12723823705,15247621868,17427194511,19334136156,21017258631,22511958090,23845050423,25037537165,
    26106302990,27065213469,27925854701,28698047837,29390216823,30009656625,30562732197,31055028370,31491465411,31876390666,
    32213651930,32506657842,32758428109,32971635944,33148644606,33291539003,33402153606,33482097103,33532774727,33555408165,
    33551053957,33520620142,33464881886,33384495745,33280013128,33151892753,33000512655,32826181186,32629147610,32409612045,
    32167735039,31903646493,31617454252,31309252223,30979127958,30627169941,30253474320,29858151191,29441330423,29003166844,
    28543845066,28063583414,27562637532,27041302930,26499916997,25938860062,25358555579,24759469060,24142106273,23507009678,
    22854753838,22185938856,21501181975,20801106788,20086329588,19357441839,18614987890,17859436221,17091141469,16310293677,
    15516848405,14710425991,13890159605,13054450218,12200550480,11323841930,10416632876,9466503511,8455482235,7366374145,
    5593537118,8962466777,11705043912,14023499074,16024461173,17773984927,19317112898,20686510785,21906926754,22997743209,
    23974543462,24850125218,25635183473,26338785370,26968709030,27531689847,28033601894,28479596073,28874207146,29221438905,
    29524832571,29787523173,30012286488,30201578723,30357570670,30482177238,30577083512,30643767742,30683522138,30697471394,
    30686589770,30651716535,30593570427,30512762851,30409810280,30285145746,30139129859,29972060905,29784184538,29575702856,
    29346783126,29097565888,28828172739,28538713670,28229293896,27900020403,27551007976,27182384800,26794297641,26386916425,
    25960438489,25515092003,25051139099,24568878025,24068644825,23550814140,23015799221,22464050817,21896055385,21312331721,
    20713426670,20099909047,19472361917,18831372717,18177520804,17511361508,16833405899,16144094719,15443763994,14732599111,
    14010571614,13277348111,12532152905,11773546493,10999049500,10204489773,9382917342,8523112809,7608851854,6624638587,
    5145324237,8242152466,10761600816,12890023182,14725718312,16329599654,17743213125,18996693439,20112874351,21109641571,
    22001377874,22799898109,23515079012,24155296444,24727736172,25238617565,25693360803,26096714860,26452857052,26765472467,
    27037817866,27272774413,27472891584,27640424297,27777364832,27885470419,27966287554,28021173417,28051315220,28057747419,
    28041367561,28002950586,27943162201,27862571052,27761660163,27640837495,27500446061,27340773169,27162059285,26964506308,
    26748285496,26513544830,26260416048,25989021267,25699479133,25391910688,25066444758,24723222944,24362404216,23984168960,
    23588722700,23176299090,22747162603,22301610361,21839973513,21362617826,20869943558,20362384318,19840405313,19304500174,
    18755186952,18193002505,17618495415,17032216951,16434709732,15826493230,15208045423,14579779179,13942011148,13294920234,
    12638490465,11972428689,11296040428,10608029748,9906159525,9186661891,8443259210,7665820052,6839702546,5950946064,
    4730282608,7575227333,9888165303,11840728036,13523488790,14992594063,16286349799,17432548117,18452253734,19361972351,
    20174982788,20902198742,21552748358,22134374930,22653717793,23116518666,23527776680,23891867495,24212636226,24493471694,
    24737366240,24946965092,25124607459,25272361269,25392052992,25485293400,25553500220,25597918082,25619636489,25619605794,
    25598651879,25557489386,25496734058,25416913966,25318480025,25201815696,25067246249,24915047220,24745452493,24558661834,
    24354848095,24134163871,23896747868,23642730860,23372241217,23085410159,22782376562,22463291402,22128321815,21777654667,
    21411499820,21030092718,20633696714,20222604603,19797139745,19357656479,18904539886,18438204645,17959093320,17467673393,
    16964433527,16449878402,15924522221,15388880465,14843459571,14288743786,13725178535,13153149057,12572952281,11984759310,
    11388563822,10784107738,10170769103,9547381343,8911926471,8261002939,7588942545,6886599710,6140765207,5338865042,
    4346056587,6957860629,9079664718,10869456542,12410650217,13754976911,14937744634,15984581467,16914921832,17744003690,
    18484095486,19145288784,19736029097,20263475807,20733761759,21152184767,21523352073,21851291626,22139539049,22391207172,
    22609042084,22795469361,22952632529,23082425543,23186520630,23266392313,23323338493,23358498998,23372872249,23367330076,
    23342631281,23299433867,23238306409,23159738382,23064149828,22951900242,22823297049,22678603323,22518045150,22341818476,
    22150095630,21943031356,21720768545,21483443599,21231191387,20964149938,20682464732,20386292634,20075805486,19751193252,
    19412666863,19060460464,18694833409,18316071541,17924488097,17520423974,17104247412,16676352847,16237159270,15787107445,
    15326656449,14856278916,14376455104,13887665378,13390380841,12885051409,12372090768,11851857066,11324627511,10790564518,
    10249669133,9701713960,9146141963,8581903303,8007178423,7418897865,6811945944,6178070314,5505358367,4782487860,
    3990403316,6386402353,8331261796,9970332287,11380399197,12609109150,13689001348,14643710398,15491174517,16245473761,
    16917958078,17517973233,18053333793,18530656909,18955603607,19333057479,19667259783,19961913668,20220265706,20445171067,
    20639146054,20804411384,20942928161,21056428213,21146440056,21214311253,21261228020,21288232430,21296237858,21286042676,
    21258342783,21213742874,21152766899,21075867557,20983435152,20875805728,20753268802,20616074408,20464439781,20298555574,
    20118591760,19924703073,19717034172,19495724455,19260912490,19012740210,18751356723,18476921798,18189609035,17889608621,
    17577129813,17252402880,16915680802,16567240339,16207382745,15836433920,15454744016,15062686327,14660655704,14249065971,
    13828346720,13398938955,12961289669,12515845015,12063041803,11603296721,11136992733,10664461657,10185961260,9701644730,
    9211518692,8715382729,8212738106,7702640570,7183450508,6652399810,6104873949,5533429999,4927328633,4276377042,
    3661182468,5857363879,7638325588,9137720406,10426202206,11547645465,12532039399,13401190650,14171673875,14856521196,
    15466255991,16009532896,16493579073,16924505034,17307530118,17647149801,17947262370,18211266686,18442138662,18642492369,
    18814629241,18960578564,19082131075,19180867243,19258181447,19315302750,19353313082,19373163178,19375686845,19361613615,
    19331580281,19286141265,19225778222,19150908741,19061894444,18959048419,18842642263,18712912484,18570066568,18414288607,
    18245744625,18064587480,17870961501,17665006800,17446863233,17216674131,16974589680,16720770003,16455387951,16178631509,
    15890705964,15591835567,15282264985,14962260178,14632108959,14292121041,13942627609,13583980225,13216549336,12840721866,
    12456898264,12065488517,11666907220,11261567372,10849872686,10432207851,10008926275,9580334378,9146670978,8708079799,
    8264571680,7815970099,7361828927,6901299721,6432906433,5954154849,5460885502,4946389324,4400988754,3815509699,
    3356342004,5367390692,6996390204,8366171826,9541725645,10563451755,11459002323,12248521697,12947357085,13567609373,
    14119031998,14609633909,15046091255,15434038320,15778278901,16082943315,16351607301,16587383756,16792994469,16970827349,
    17122982460,17251309820,17357440730,17442814084,17508698821,17556213181,17586341532,17599949096,17597795101,17580544430,
    17548778227,17503003411,17443661466,17371136405,17285762154,17187829325,17077591619,16955271627,16821066326,16675152157,
    16517689823,16348828691,16168710951,15977475463,15775261291,15562211012,15338473707,15104207682,14859582913,14604783145,
    14340007772,14065473262,13781414388,13488084940,13185758152,12874726676,12555302115,12227813975,11892608253,11550045212,
    11200496668,10844342354,10481965446,10113746949,9740058757,9361254884,8977660430,8589557473,8197166537,7800621901,
    7399937630,6994958588,6585286422,6170160048,5748252640,5317319633,4873615598,4411097706,3921049922,3395217221,
    3073897253,4913221560,6401092279,7650338281,8720729584,9649481724,10462125390,11177317625,11809336948,12369407995,
    12866561454,13308197447,13700471471,14048567460,14356896287,14629243206,14868879461,15078648318,15261032244,15418206419,
    15552081700,15664339832,15756462566,15829756070,15885371714,15924323875,15947505453,15955701432,15949600981,15929808142,
    15896851548,15851193131,15793236148,15723332441,15641789156,15548874896,15444825519,15329849387,15204132327,15067842196,
    14921133197,14764149814,14597030535,14419911274,14232928511,14036222222,13829938518,13614232035,13389268069,13155224409,
    12912292951,12660680921,12400611906,12132326433,11856082284,11572154401,11280834410,10982429619,10677261693,10365664603,
    10047982147,9724564651,9395764911,9061933143,8723410738,8380522381,8033566167,7682800952,7328429754,6970577630,
    6609261224,6244344819,5875473856,5501967464,5122635743,4735462751,4337081199,3922054856,3482540295,3011113448,
    2811898004,4491622613,5848068460,6984832367,7956894279,8798581038,9533536805,10179166952,10748724458,11252606227,
    11699156783,12095197058,12446386927,12757481757,13032518857,13274955861,13487775357,13673565416,13834582353,13972800615,
    14089952754,14187562106,14266969761,14329357124,14375765090,14407110435,14424200080,14427743536,14418363983,14396608057,
    14362954717,14317823185,14261580250,14194546866,14117004243,14029199411,13931350463,13823651279,13706275989,13579383068,
    13443119196,13297622775,13143027232,12979464071,12807065640,12625967720,12436311846,12238247391,12031933439,11817540357,
    11595251195,11365262713,11127786255,10883048198,10631290180,10372768962,10107755938,9836536196,9559407277,9276677300,
    8988662707,8695685275,8398068473,8096132916,7790190778,7480538753,7167449221,6851158963,6531854356,6209651626,
    5884569658,5556490706,5225100861,4889793667,4549505987,4202432903,3845554867,3473991278,3080695063,2658999475,
    2568371853,4099270450,5332771096,6363976131,7243514723,8003157222,8665048540,9245346826,9756328646,10207597925,
    10606840582,10960321415,11273224709,11549895142,11794012681,12008722199,12196731300,12360385437,12501726329,12622538274,
    12724385167,12808640688,12876513168,12929066339,12967236934,12991849713,13003630513,13003217612,12991171842,12967985492,
    12934090376,12889865039,12835641376,12771710597,12698328729,12615721631,12524089697,12423612113,12314450832,12196754247,
    12070660619,11936301206,11793803192,11643292379,11484895628,11318743130,11144970438,10963720282,10775144187,10579403838,
    10376672265,10167134717,9950989384,9728447745,9499734725,9265088518,9024760108,8779012380,8528118985,8272362624,
    8012033016,7747424209,7478831316,7206546466,6930853824,6652023335,6370302885,6085908294,5799010179,5509716444,
    5218048138,4923904525,4627010053,4326828298,4022415070,3712162751,3393375603,3061688391,2710791210,2334725057,
    2341216790,3732524545,4850106705,5781313790,6572927278,7254870268,7847685093,8366331933,8822140714,9223945132,
    9578791382,9892404656,10169508650,10414051248,10629368076,10818303445,10983301391,11126475397,11249662464,11354465844,
    11442289118,11514363909,11571772658,11615467597,11646286804,11664967895,11672159889,11668433538,11654290488,11630171352,
    11596462996,11553505050,11501595871,11440997906,11371942636,11294635067,11209257938,11115975511,11014937122,10906280428,
    10790134454,10666622355,10535863992,10397978302,10253085432,10101308724,9942776476,9777623523,9605992621,9428035617,
    9243914459,9053801923,8857882206,8656351195,8449416557,8237297541,8020224518,7798438153,7572188363,7341732777,
    7107334904,6869261740,6627780867,6383156866,6135646921,5885495299,5632926451,5378136211,5121280246,4862458663,
    4601694770,4338904302,4073848599,3806058381,3534703243,3258363877,2974652975,2679696136,2367890458,2033986363,
    2127979286,3386948753,4393679648,5228615339,5936128736,6543908347,7070945597,7531021477,7934531859,8289550707,
    8602494252,8878557660,9122013624,9336422824,9524786039,9689656291,9833223001,9957376204,10063756200,10153792671,
    10228735778,10289681401,10337591820,10373312922,10397588738,10411073814,10414343923,10407905378,10392203281,10367628777,
    10334525596,10293195891,10243905567,10186889077,10122353822,10050484151,9971445091,9885385708,9792442237,9692740952,
    9586400839,9473536015,9354257986,9228677709,9096907445,8959062480,8815262640,8665633651,8510308321,8349427529,
    8183141079,8011608294,7834998507,7653491254,7467276316,7276553513,7081532260,6882430817,6679475340,6472898508,
    6262937895,6049833860,5833826988,5615154954,5394048671,5170727480,4945393147,4718222202,4489355926,4258886987,
    4026841029,3793149954,3557611198,3319821224,3079061286,2834097594,2582848831,2321934613,2046488714,1752095954,
    1925367445,3056258497,3954153632,4695773072,5321959905,5858236748,6322041746,6725969625,7079477144,7389876172,
    7662953116,7903375355,8114968427,8300910798,8463874132,8606126295,8729608349,8835993075,8926730052,9003081055,
    9066148119,9116896258,9156172041,9184719034,9203190808,9212162019,9212137971,9203562935,9186827494,9162275009,
    9130207432,9090890483,9044558375,8991418054,8931653082,8865427154,8792887384,8714167240,8629389289,8538667694,
    8442110540,8339821935,8231903956,8118458430,7999588527,7875400227,7746003620,7611514049,7472053117,7327749510,
    7178739707,7025168465,6867189210,6704964178,6538664414,6368469570,6194567486,6017153518,5836429691,5652603488,
    5465886424,5276492204,5084634504,4890524252,4694366306,4496355320,4296670583,4095469482,3892878944,3688984080,
    3483812552,3277311929,3069315176,2859484279,2647213434,2431460407,2210469781,1981414160,1740328865,1484057657,
    1728154079,2729964308,3520956994,4171109901,4717878046,5184582578,5587069520,5936718843,6242028756,6509536594,
    6744391816,6950730823,7131931657,7290792220,7429658014,7550515519,7655061637,7744756255,7820862564,7884478616,
    7936562270,7977951338,8009380043,8031492662,8044855029,8049964304,8047257412,8037118364,8019884726,7995853293,
    7965285193,7928410418,7885431956,7836529485,7781862755,7721574645,7655793999,7584638171,7508215387,7426626884,
    7339968912,7248334520,7151815217,7050502482,6944489105,6833870433,6718745447,6599217725,6475396272,6347396198,
    6215339301,6079354448,5939577889,5796153343,5649231983,5498972227,5345539371,5189104986,5029846179,4867944546,
    4703584942,4536953898,4368237723,4197620191,4025279715,3851385848,3676094939,3499544646,3321846803,3143078015,
    2963266790,2782375062,2600270280,2416680363,2231117852,2042752386,1850216733,1651411706,1443734583,1226367811,
)

if __name__ == "__main__":
    main()
