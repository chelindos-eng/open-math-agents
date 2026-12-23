#!/usr/bin/env python3
"""Certified upper bound on the connective constant mu_3 of self-avoiding walks on Z^3.

Result: 3 <= mu_3 <= 4737945/1000000 = 4.737945, strictly improving the refereed
upper bound mu_3 <= 4.7387 (Ponitz and Tittmann, Electron. J. Combin. 7 (2000) R21).

Method: Selective finite-memory walk automaton on Z^3 (full L = 14 loop avoidance
plus L = 16 retention for previously visited vertices within L^1 distance 2 of the
head), quotiented by the 48-element octahedral group O_h, and certified by an
exact-integer Collatz-Wielandt inequality:

    Q * sum_{j in out(i)} v[j] <= P * v[i]   for every state i in {0, ..., N - 1},

with strictly positive integers v[i] >= 1 and P / Q = 4737945 / 1000000.

Self-contained proof of soundness:
1. State invariant. Let U = {+e_1, -e_1, +e_2, -e_2, +e_3, -e_3}. Each automaton
   state S is a finite set of pairs (p, t) with p in Z^3 \\ {0} and t in {1, ..., 15}
   having pairwise distinct t values (ordered by strictly decreasing t).
   The initial state is S_0 = empty set, representing the 0-step walk at the origin.
   From state S, an outgoing edge is defined for every unit vector d' in U such that
   no pair (d', t) appears in S: form S_raw by shifting every (p, t) in S to
   (p - d', t - 1), inserting (-d', 15), and retaining (p', t') iff
       t' >= ||p'||_1   and   (t' >= ||p'||_1 + 2  or  ||p'||_1 <= 2).
   (Notice p' = 0 cannot occur because it would require (d', t) in S with t >= 2.)
   Then set S' = h(S_raw), where h in O_h is the deterministic canonicalizing
   orthogonal transformation defined below.
2. Injective map from SAWs to automaton paths. By induction on n, every n-step
   self-avoiding walk w = (w_0, ..., w_n) maps to an n-step labeled path
   S_0 --d'_0--> S_1 --d'_1--> ... --d'_{n-1}--> S_n with orthogonal maps g_k in O_h
   (g_0 = I, g_{k+1} = h_k o g_k) such that
       g_n^{-1}(S_n) subseteq { (w_k - w_n, 16 - (n - k)) : 0 <= k < n, n - k <= 15 }.
   Base case n = 0 is trivial. For step n -> n + 1, let d = w_{n+1} - w_n in U and
   d' = g_n(d) in U. Since w is self-avoiding, w_n + d != w_k for all k < n, so
   (d', t) cannot lie in S_n; hence edge d' is present from S_n. Every pair retained
   in S_raw corresponds either to w_n (at g_n(w_n - w_{n+1}) with t' = 15) or to
   some w_k with k < n (at g_n(w_k - w_{n+1}) with t' = 16 - (n + 1 - k) >= ||p'||_1 >= 1).
   Applying h_n in O_h preserves the inclusion with g_{n+1} = h_n o g_n.
   Conversely, from the sequence of edge labels (d'_0, ..., d'_{n-1}) alone, one
   inductively recovers S_k, h_k, g_k, and hence d_k = g_k^{-1}(d'_k) and w.
   Thus the map on n-step walks is injective, so c_n <= sum_j (A^n)_{0, j}, where
   A_{i, j} counts the outgoing edge labels from state i leading to state j.
3. Coordinate bounds (bit-packing safety). Every pair retained satisfies
   t' = 16 - age <= 15 and age >= ||p'||_1, hence t' + ||p'||_1 <= 16.
   If t' >= ||p'||_1 + 2, then 2 ||p'||_1 <= 14, so ||p'||_1 <= 7.
   If ||p'||_1 <= 2, then clearly ||p'||_1 <= 7.
   Thus every coordinate lies in [-7, 7] (shifted by +8 into [1, 15], 4 bits) and
   every TTL lies in [1, 15] (4 bits), so each pair fits losslessly in 16 bits.
4. Canonicalization h in O_h. Since (-d', 15) has the unique maximum TTL = 15 and
   L^1 norm 1, step 1 applies an axis permutation and sign flip sending (-d', 15) to
   (-1, 0, 0). Step 2 applies an element of the stabilizer D_4 on (y, z) so the first
   subsequent pair with (y, z) != (0, 0) satisfies y >= z >= 0, breaking any residual
   Z_2 symmetry (z -> -z if z = 0, or y <-> z if y = z) using the first later pair
   that distinguishes the two orientations.
5. Exact Collatz-Wielandt bound. Given an integer vector v with v[i] >= 1 for all i
   and exact integer verification of Q * sum_{j in out(i)} v[j] <= P * v[i] for all
   i in {0, ..., N - 1}, induction on n yields (A^n v)[0] <= (P / Q)^n v[0]. Hence
       c_n <= sum_j (A^n)_{0, j} <= (v[0] / min_j v[j]) * (P / Q)^n,
   so mu_3 = lim_{n->inf} c_n^{1/n} <= P / Q.
6. Trivial lower bound. Walks using only steps in {+e_1, +e_2, +e_3} are self-avoiding,
   so c_n >= 3^n and mu_3 >= 3.
"""

from array import array
from collections import deque
import json
import math
import sys
import time

# Memory parameters:
# Full loop avoidance up to L_BASE = 14, plus retention up to L_MAX = 16 for any
# previously visited vertex within L^1 distance <= D_EXTRA = 2 of the current head.
L_MAX = 16
T_INIT = L_MAX - 1  # 15 (fits in 4 bits: 1..15)
SLACK = 2           # L_MAX - L_BASE = 2
D_EXTRA = 2         # retain vertices with dist <= 2 up to L_MAX = 16

# Certified rational upper bound P / Q (strictly below 4.7387).
# rho(A) ~= 4.73794395, so 4737945 / 1000000 gives a clean margin.
TARGET_P = 4737945
TARGET_Q = 1000000

DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
DIR_FROM_VEC = {
    (1, 0, 0): 1,
    (-1, 0, 0): 2,
    (0, 1, 0): 4,
    (0, -1, 0): 8,
    (0, 0, 1): 16,
    (0, 0, -1): 32,
}


def build_automaton():
    """Build the O_h-quotiented selective-memory automaton as flat CSR arrays (head, nbr)."""
    t0 = time.monotonic()
    t_init = T_INIT
    slack = SLACK
    d_extra = D_EXTRA
    dirs = DIRS
    dir_from_vec = DIR_FROM_VEC

    # State 0 is the empty state (0-step walk at the origin).
    state_to_id = {0: 0}
    queue = deque([0])
    head = array("I", [0])
    nbr = array("I")

    # Reusable per-state buffers (at most L_MAX - 1 = 15 pairs per state)
    xs = [0] * L_MAX
    ys = [0] * L_MAX
    zs = [0] * L_MAX
    ts = [0] * L_MAX
    nxs = [0] * L_MAX
    nys = [0] * L_MAX
    nzs = [0] * L_MAX
    nts = [0] * L_MAX

    pop = queue.popleft
    push = queue.append
    get_id = state_to_id.get
    head_append = head.append
    nbr_append = nbr.append
    next_id = 1

    while queue:
        key = pop()
        # Unpack current state (strictly decreasing t) and record blocked neighbors
        n = 0
        forb = 0
        k = key
        while k:
            w = k & 0xFFFF
            k >>= 16
            t = w & 0xF
            z = ((w >> 4) & 0xF) - 8
            y = ((w >> 8) & 0xF) - 8
            x = ((w >> 12) & 0xF) - 8
            xs[n] = x
            ys[n] = y
            zs[n] = z
            ts[n] = t
            n += 1
            if (x if x >= 0 else -x) + (y if y >= 0 else -y) + (z if z >= 0 else -z) == 1:
                forb |= dir_from_vec[(x, y, z)]

        # Expand all unblocked directions d' in U
        for d_idx in range(6):
            if forb & (1 << d_idx):
                continue
            dx, dy, dz = dirs[d_idx]

            # Step 1: shift by -d', insert (-d', T_INIT), apply retention predicate,
            # and apply the axis permutation/sign flip mapping (-d') -> (-1, 0, 0).
            m = 1
            nxs[0] = -1
            nys[0] = 0
            nzs[0] = 0
            nts[0] = t_init

            if dx != 0:
                sgn = dx
                for i in range(n):
                    nt = ts[i] - 1
                    rx = xs[i] - dx
                    ry = ys[i]
                    rz = zs[i]
                    dist = (rx if rx >= 0 else -rx) + (ry if ry >= 0 else -ry) + (rz if rz >= 0 else -rz)
                    if nt >= dist and (nt >= dist + slack or dist <= d_extra):
                        nxs[m] = sgn * rx
                        nys[m] = ry
                        nzs[m] = rz
                        nts[m] = nt
                        m += 1
            elif dy != 0:
                sgn = dy
                for i in range(n):
                    nt = ts[i] - 1
                    rx = xs[i]
                    ry = ys[i] - dy
                    rz = zs[i]
                    dist = (rx if rx >= 0 else -rx) + (ry if ry >= 0 else -ry) + (rz if rz >= 0 else -rz)
                    if nt >= dist and (nt >= dist + slack or dist <= d_extra):
                        nxs[m] = sgn * ry
                        nys[m] = rz
                        nzs[m] = rx
                        nts[m] = nt
                        m += 1
            else:
                sgn = dz
                for i in range(n):
                    nt = ts[i] - 1
                    rx = xs[i]
                    ry = ys[i]
                    rz = zs[i] - dz
                    dist = (rx if rx >= 0 else -rx) + (ry if ry >= 0 else -ry) + (rz if rz >= 0 else -rz)
                    if nt >= dist and (nt >= dist + slack or dist <= d_extra):
                        nxs[m] = sgn * rz
                        nys[m] = rx
                        nzs[m] = ry
                        nts[m] = nt
                        m += 1

            # Step 2: fix residual D_4 symmetry on (ny, nz)
            p = -1
            for i in range(1, m):
                if nys[i] or nzs[i]:
                    p = i
                    break

            swap_yz = False
            neg_y = False
            neg_z = False
            if p >= 0:
                py = nys[p]
                pz = nzs[p]
                ay = py if py >= 0 else -py
                az = pz if pz >= 0 else -pz
                if ay < az:
                    swap_yz = True
                    py, pz = pz, py
                    ay, az = az, ay
                if py < 0:
                    neg_y = True
                    py = -py
                if pz < 0:
                    neg_z = True
                    pz = -pz
                if pz == 0:
                    for i in range(p + 1, m):
                        vz = nys[i] if swap_yz else nzs[i]
                        if neg_z:
                            vz = -vz
                        if vz:
                            if vz < 0:
                                neg_z = not neg_z
                            break
                elif py == pz:
                    for i in range(p + 1, m):
                        vy = nzs[i] if swap_yz else nys[i]
                        vz = nys[i] if swap_yz else nzs[i]
                        if neg_y:
                            vy = -vy
                        if neg_z:
                            vz = -vz
                        if vy != vz:
                            if vy < vz:
                                swap_yz = not swap_yz
                                neg_y, neg_z = neg_z, neg_y
                            break

            # Step 3: pack into a single Python int (highest TTL in lowest 16 bits)
            sy = -1 if neg_y else 1
            sz = -1 if neg_z else 1
            nkey = 0
            if not swap_yz:
                for i in range(m - 1, -1, -1):
                    nkey = (
                        (nkey << 16)
                        | ((nxs[i] + 8) << 12)
                        | ((sy * nys[i] + 8) << 8)
                        | ((sz * nzs[i] + 8) << 4)
                        | nts[i]
                    )
            else:
                for i in range(m - 1, -1, -1):
                    nkey = (
                        (nkey << 16)
                        | ((nxs[i] + 8) << 12)
                        | ((sy * nzs[i] + 8) << 8)
                        | ((sz * nys[i] + 8) << 4)
                        | nts[i]
                    )

            tid = get_id(nkey)
            if tid is None:
                tid = next_id
                next_id += 1
                state_to_id[nkey] = tid
                push(nkey)
            nbr_append(tid)

        head_append(len(nbr))
        if next_id % 200000 == 0:
            sys.stderr.write(f"  states={next_id} edges={len(nbr)} elapsed={time.monotonic()-t0:.1f}s\n")

    dt = time.monotonic() - t0
    sys.stderr.write(f"Built automaton (L_base=14, L_max=16, d<=2): {next_id} states, {len(nbr)} transitions in {dt:.2f}s\n")
    return next_id, head, nbr


def check_small_counts(n_states, head, nbr, max_n=6):
    """Sanity-check walk counts c_1..c_max_n against exact SAW counts on Z^3 (OEIS A001412)."""
    cur = [0] * n_states
    cur[0] = 1
    counts = []
    for _ in range(max_n):
        nxt = [0] * n_states
        for i in range(n_states):
            ci = cur[i]
            if ci:
                for k in range(head[i], head[i + 1]):
                    nxt[nbr[k]] += ci
        counts.append(sum(nxt))
        cur = nxt
    return counts


def compute_and_certify_upper_bound(n_states, head, nbr, P, Q, max_iters=60):
    """Compute approximate Perron vector via float power iteration, quantize to positive
    integers, relax dead-end predecessors if needed, and verify the exact integer
    Collatz-Wielandt inequality Q * sum_{j in out(i)} v[j] <= P * v[i] for all i."""
    t0 = time.monotonic()
    v = array("d", (float(head[i + 1] - head[i]) for i in range(n_states)))
    w = array("d", [0.0]) * n_states

    # Float power iteration (used solely as an untrusted hint to construct v_int)
    for it in range(1, max_iters + 1):
        mx = 0.0
        lo = 1e9
        hi = 0.0
        for i in range(n_states):
            s = 0.0
            for k in range(head[i], head[i + 1]):
                s += v[nbr[k]]
            w[i] = s
            vi = v[i]
            if vi > 0.0:
                r = s / vi
                if r < lo:
                    lo = r
                if r > hi:
                    hi = r
            if s > mx:
                mx = s
        inv_mx = 1.0 / mx
        for i in range(n_states):
            v[i] = w[i] * inv_mx
        if it in (10, 20, 30, 40, 50, 60) or (it >= 25 and hi < P / Q - 5e-7):
            sys.stderr.write(f"  power iter {it}: float ratio in [{lo:.8f}, {hi:.8f}] ({time.monotonic()-t0:.1f}s)\n")
        if it >= 25 and hi < P / Q - 5e-7:
            break

    # Quantize to strictly positive integers
    SCALE = 10**12
    v_int = [max(1, math.ceil(vi * SCALE)) for vi in v]
    del v, w

    # Relax any state violating Q * sum v_int[j] <= P * v_int[i] (handles dead-end
    # predecessors whose limiting Perron component is 0).
    for sweep in range(40):
        raised = 0
        for i in range(n_states):
            s = 0
            for k in range(head[i], head[i + 1]):
                s += v_int[nbr[k]]
            need = (Q * s + P - 1) // P
            if need > v_int[i]:
                v_int[i] = need
                raised += 1
        sys.stderr.write(f"  integer relaxation sweep {sweep + 1}: raised={raised}\n")
        if raised == 0:
            break

    # Independent exact-integer Collatz-Wielandt verification pass
    min_v = v_int[0]
    for i in range(n_states):
        vi = v_int[i]
        if vi <= 0:
            raise AssertionError(f"Non-positive eigenvector entry at state {i}: {vi}")
        if vi < min_v:
            min_v = vi
        s = 0
        for k in range(head[i], head[i + 1]):
            s += v_int[nbr[k]]
        if Q * s > P * vi:
            raise AssertionError(f"Collatz-Wielandt failed at state {i}: {Q*s} > {P*vi}")

    sys.stderr.write(
        f"EXACT VERIFICATION PASSED: Q * (A v)[i] <= P * v[i] for all {n_states} states; "
        f"min(v)={min_v}, v[0]={v_int[0]}, P/Q={P}/{Q} ({time.monotonic()-t0:.2f}s)\n"
    )
    return P, Q


def main():
    n_states, head, nbr = build_automaton()
    counts = check_small_counts(n_states, head, nbr, max_n=6)
    expected = [6, 30, 150, 726, 3534, 16926]
    assert counts == expected, f"Walk count mismatch: {counts} != {expected}"
    sys.stderr.write(f"Sanity check passed: c_1..c_6 = {counts}\n")
    P, Q = compute_and_certify_upper_bound(n_states, head, nbr, TARGET_P, TARGET_Q)
    print(json.dumps({"interval": ["3", f"{P}/{Q}"]}))


if __name__ == "__main__":
    main()
