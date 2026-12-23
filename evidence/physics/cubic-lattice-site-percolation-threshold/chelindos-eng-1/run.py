"""Rigorous certified enclosure for the site percolation threshold of Z^3.

Proves:
    p_c^{site}(Z^3) in [2533/10000, 1/2]

Method (all verification performed in exact Python integer/Fraction arithmetic):
1. Upper bound on the polycube (site-animal) growth constant lambda_3 = a_dot(Z^3):
   Every finite connected polycube P containing the origin is mapped injectively
   to its canonical BFS spanning tree using a fixed incoming-direction-dependent
   neighbor frame. Three exact FIFO-BFS exclusion rules (grandparent, earlier
   orthogonal sibling, and a pairwise-disjoint 6-cycle rule on orthogonal sibling
   pairs) yield a 96-state monotone polynomial operator T_x over Q_{>=0}^{96}.
   We verify in exact Fraction arithmetic that a positive rational vector V / S
   satisfies T_x(V / S) <= V / S coordinatewise at x = 2677/25000 (0.10708).
   By height induction and monotonicity, the root generating function converges
   at x, proving lambda_3 <= 25000/2677 < 9.338813 (improving on the published
   Barequet-Shalah upper bound 9.3835).

2. Lower bound on p_c^{site}(Z^3):
   By Georgakopoulos and Panagiotis (Combin. Probab. Comput. 32 (2023), 912-955,
   arXiv:2107.06272), the site percolation threshold and site-animal growth rate
   satisfy
       f(r(p_c)) <= lambda_3,   r(p) = (1 - p) / p,   f(r) = (1 + r)^(1+r) / r^r
                                                            = 1 / (p (1 - p)^((1-p)/p)).
   Since d/dp ln f(r(p)) = ln(1 - p) / p^2 < 0 for p in (0, 1), f(r(p)) is
   strictly decreasing on (0, 1). For p = a/b and x = x_n/x_d (lambda_3 <= x_d/x_n),
   the strict inequality f(r(a/b)) > x_d/x_n is equivalent to the exact integer
   inequality
       b^b * x_n^a > x_d^a * a^a * (b - a)^(b - a).
   We verify this at a/b = 2533/10000 (0.2533 > 0.2522).

3. Upper bound on p_c^{site}(Z^3):
   p_c^{site}(Z^3) <= 1/2 by Campanino and Russo (Ann. Probab. 13 (1985), 478-491),
   as specified by the problem contract for a one-sided improving bound.
"""

from collections import deque
from fractions import Fraction
import json
import sys

DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def neg(v):
    return (-v[0], -v[1], -v[2])


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def child_frame(v):
    """Canonical ordering of the 5 non-parent directions for incoming step v.

    The 4 directions orthogonal to v come first (in cyclic order), followed by
    the straight-ahead direction v itself. The backward direction -v is omitted.
    """
    vx, vy, vz = v
    if vx != 0:
        sides = ((0, 1, 0), (0, 0, 1), (0, -1, 0), (0, 0, -1))
    elif vy != 0:
        sides = ((1, 0, 0), (0, 0, 1), (-1, 0, 0), (0, 0, -1))
    else:
        sides = ((1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0))
    return sides + (v,)


def build_automaton():
    """Build the reachable (incoming_dir, available_mask) BFS automaton."""
    frames = {dp: child_frame(dp) for dp in DIRS}
    for dp, fr in frames.items():
        assert len(set(fr)) == 5
        assert neg(dp) not in fr
        assert fr[4] == dp
        for s in fr[:4]:
            assert dot(s, dp) == 0

    seen = {}
    q = deque()

    def get_id(dp, mask):
        st = (dp, mask)
        if st not in seen:
            seen[st] = len(seen)
            q.append(st)
        return seen[st]

    for dp in DIRS:
        get_id(dp, 31)

    trans = {}
    while q:
        dp, mask = q.popleft()
        sid = seen[(dp, mask)]
        fr = frames[dp]
        avail = [i for i in range(5) if (mask >> i) & 1]
        rules = []
        for bits in range(1 << len(avail)):
            children = []
            chosen = []
            for j, idx in enumerate(avail):
                if (bits >> j) & 1:
                    v = fr[idx]
                    cfr = frames[v]
                    cm = 31
                    # Grandparent rule: c - dp = parent(u) + v was already
                    # inspected when parent(u) was popped from the FIFO queue.
                    ndp = neg(dp)
                    if ndp in cfr:
                        cm &= ~(1 << cfr.index(ndp))
                    # Earlier orthogonal sibling rule: u + e was popped strictly
                    # before u + v and inspected (u + e) + v = (u + v) + e.
                    for e in chosen:
                        if e in cfr:
                            cm &= ~(1 << cfr.index(e))
                    children.append((v, get_id(v, cm)))
                    chosen.append(v)
            rules.append(tuple(children))
        trans[sid] = rules

    id_list = [None] * len(seen)
    for st, sid in seen.items():
        id_list[sid] = st
    return frames, seen, id_list, trans


# Exact rational subsolution certificate V / S for x = 2677 / 25000 (lambda_3 <= 25000/2677)
CERT_X = Fraction(2677, 25000)
CERT_SCALE = 1000000
CERT_V = (
    451090, 451091, 451091, 451090, 451091, 451090, 349794, 349794,
    267774, 349794, 267773, 349794, 267773, 267773, 205385, 349794,
    349788, 267774, 349794, 271866, 267773, 205385, 349794, 267774,
    271866, 205385, 267774, 205385, 205385, 155396, 349795, 349795,
    267775, 349794, 267774, 349794, 267774, 267774, 205385, 349795,
    349789, 267774, 349794, 271866, 267774, 205385, 349795, 267774,
    271867, 205385, 267774, 205385, 205385, 155396, 349795, 267774,
    349794, 205384, 349789, 267774, 271866, 267774, 205385, 349795,
    267774, 271867, 205385, 267774, 205385, 205385, 155396, 349789,
    349788, 205385, 349789, 271865, 205384, 349795, 267774, 271867,
    205385, 267774, 205385, 205385, 155396, 271866, 205385, 271867,
    205386, 267774, 205385, 205385, 155396, 271865, 271865, 155396,
)


def verify_animal_upper_bound():
    """Verify T_x(V/S) <= V/S coordinatewise in exact Fraction arithmetic."""
    frames, seen, id_list, trans = build_automaton()
    n = len(seen)
    assert n == 96, f"expected 96 states, got {n}"
    assert len(CERT_V) == n
    assert all(v > 0 for v in CERT_V)

    def clear_dirs(sid, vecs):
        dp, mask = id_list[sid]
        fr = frames[dp]
        for v in vecs:
            if v in fr:
                mask &= ~(1 << fr.index(v))
        return seen[(dp, mask)]

    # Build pairwise-disjoint 6-cycle rule tables.
    # For an orthogonal sibling pair (v_i, v_j) with i < j (so c_i = u + v_i is
    # popped strictly before c_j = u + v_j), let w1 = v_i x v_j and w2 = -w1.
    # For any child w in {v_j, w1, w2} of c_j (giving g = u + v_j + w):
    #   - If c_i chose v_j, then q = u + v_i + v_j was popped strictly before g
    #     and inspected q + w = g + v_i, so v_i is unavailable at g.
    #   - If w in {w1, w2} and c_i chose w, then q' = u + v_i + w was popped
    #     strictly before g and inspected q' + v_j = g + v_i, so v_i is
    #     unavailable at g.
    split_cache = {}

    def get_split(sid, vj, w1, w2, vf, fvj, f1, f2):
        key = (sid, vj, w1, w2, vf, fvj, f1, f2)
        if key not in split_cache:
            buckets = [[] for _ in range(8)]
            for ch in trans[sid]:
                bv = 0
                b1 = 0
                b2 = 0
                cids = []
                for v, cid in ch:
                    cc = cid
                    if v == vj:
                        bv = 1
                        if fvj:
                            cc = clear_dirs(cid, (vf,))
                    elif v == w1:
                        b1 = 1
                        if fvj or f1:
                            cc = clear_dirs(cid, (vf,))
                    elif v == w2:
                        b2 = 1
                        if fvj or f2:
                            cc = clear_dirs(cid, (vf,))
                    cids.append(cc)
                buckets[bv + 2 * b1 + 4 * b2].append(tuple(cids))
            split_cache[key] = buckets
        return key

    rule_pairs = []
    for sid in range(n):
        pr = []
        for ch in trans[sid]:
            used = set()
            pairs = []
            for i in range(len(ch)):
                if i in used:
                    continue
                vi = ch[i][0]
                for j in range(i + 1, len(ch)):
                    if j in used:
                        continue
                    vj = ch[j][0]
                    if dot(vi, vj) == 0:
                        used.add(i)
                        used.add(j)
                        w1 = cross(vi, vj)
                        w2 = neg(w1)
                        ki = get_split(ch[i][1], vj, w1, w2, None, 0, 0, 0)
                        kjs = [
                            get_split(
                                ch[j][1], vj, w1, w2, vi, m & 1, (m >> 1) & 1, (m >> 2) & 1
                            )
                            for m in range(8)
                        ]
                        pairs.append((ki, kjs))
                        break
            rest = tuple(ch[k][1] for k in range(len(ch)) if k not in used)
            pr.append((pairs, rest))
        rule_pairs.append(pr)

    # Exact evaluation of T_x(Vs) for Vs = V / S.
    Vs = [Fraction(v, CERT_SCALE) for v in CERT_V]
    sval = {}
    for key, buckets in split_cache.items():
        res = []
        for b in range(8):
            s = Fraction(0)
            for tup in buckets[b]:
                p = Fraction(1)
                for c in tup:
                    p *= Vs[c]
                s += p
            res.append(CERT_X * s)
        sval[key] = res

    max_slack = Fraction(0)
    for sid in range(n):
        tot = Fraction(0)
        for pairs, rest in rule_pairs[sid]:
            p = Fraction(1)
            for ki, kjs in pairs:
                si = sval[ki]
                psum = Fraction(0)
                for m in range(8):
                    if si[m] != 0:
                        sj_sum = sum(sval[kjs[m]], Fraction(0))
                        psum += si[m] * sj_sum
                p *= psum
            for c in rest:
                p *= Vs[c]
            tot += p
        lhs = CERT_X * tot
        assert lhs <= Vs[sid], f"Certificate failed at state {sid}: {lhs} > {Vs[sid]}"
        ratio = lhs / Vs[sid]
        if ratio > max_slack:
            max_slack = ratio

    # Explicit finite upper bound on the root generating function (all 6 dirs).
    root_sum = Fraction(0)
    for bits in range(1 << 6):
        p = Fraction(1)
        chosen = []
        for d in range(6):
            if (bits >> d) & 1:
                v = DIRS[d]
                cfr = frames[v]
                cm = 31
                for e in chosen:
                    if e in cfr:
                        cm &= ~(1 << cfr.index(e))
                p *= Vs[seen[(v, cm)]]
                chosen.append(v)
        root_sum += p
    root_bound = CERT_X * root_sum

    print(
        f"Verified {n}-state BFS certificate at x={CERT_X} "
        f"(lambda_3 <= {Fraction(1, 1) / CERT_X} ~= {float(1 / CERT_X):.8f})",
        file=sys.stderr,
    )
    print(
        f"max(T_x(V)/V) = {float(max_slack):.8f} < 1, root GF bound = {float(root_bound):.6f}",
        file=sys.stderr,
    )
    return Fraction(1, 1) / CERT_X


def verify_gp_lower_bound(lo_num, lo_den, upper_lambda):
    """Exact integer verification of Georgakopoulos-Panagiotis (2023):

        f(r(p)) > U   for p = lo_num / lo_den, U = upper_lambda = x_d / x_n,

    where r(p) = (1-p)/p and f(r) = (1+r)^(1+r) / r^r = 1 / (p (1-p)^((1-p)/p)).
    Raising both sides to the positive integer power a = lo_num gives the
    equivalent exact integer inequality:

        b^b * x_n^a > x_d^a * a^a * (b - a)^(b - a).
    """
    a, b = lo_num, lo_den
    assert 0 < a < b
    x_d = upper_lambda.numerator
    x_n = upper_lambda.denominator
    lhs = pow(b, b) * pow(x_n, a)
    rhs = pow(x_d, a) * pow(a, a) * pow(b - a, b - a)
    assert lhs > rhs, f"Georgakopoulos-Panagiotis check failed at {a}/{b}"
    print(
        f"Verified f(r({a}/{b})) > {x_d}/{x_n} in exact integer arithmetic.",
        file=sys.stderr,
    )


def main():
    upper_lambda = verify_animal_upper_bound()
    lo_num, lo_den = 2533, 10000
    verify_gp_lower_bound(lo_num, lo_den, upper_lambda)
    print(json.dumps({"interval": [f"{lo_num}/{lo_den}", "1/2"]}))


if __name__ == "__main__":
    main()
