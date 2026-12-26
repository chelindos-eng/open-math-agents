# SPDX-License-Identifier: Apache-2.0
"""Certified enclosure of the simple-cubic Ising critical point K_c.

Combines and strengthens:
- Lower bound: direct punctured-lattice reflection/path witness and joint susceptibility
  certificate adapted from K. Huebner (PR #332587, #327468, #302393, #302430, #297442,
  #293392; companion preprint hexagonmath.org/2612.04854v1), building on magnusbjorklof
  (#324839), rongou (#296213), Ajaypal260 (#286310), mrcoven94 (#284590), Nyovelt
  (#280186), TheBeems (#271625), and nikcron (#267373).
  Improvement: replaces the independent 18-site exterior shell box average by an exact
  chiral 2-corner + 6-dimer exterior partition (covering all 18 shell sites disjointly
  with 2^8 = 256 extreme configurations) and refines the joint slope to B = 1750000,
  lifting the certified lower bound from 0.2189014134695880 to 0.2189014165258233.
- Upper bound: refined infrared bound with local transfer-operator estimates, degree-128
  signed Fourier certificate, and exact integer Gram reflection-positivity matrices,
  adapted from n8butcher-debug (PR #373701), building on K. Huebner (#302393), 7fff-zip
  (#294671), nikcron (#267373), and Z. Qiu (arXiv:2611.31872).
  Improvements: exact Fraction exponentiation helper (_fpow) in local commutator tables,
  Machin-verified lower bound 31830988618/10^11 on 1/pi replacing 7/22, higher-order
  exact nonnegative Taylor terms for 1/(1-d/2)^2 in G0 and G1, and tighter certified
  integral bounds J0 = 134143/10^7, J1 = 43501/10^6, Jhigh = 13088/10^8,
  Dlo = 4500032965/10^15, Dhi = 4500032966/10^15, lowering the certified upper bound
  from 0.22400826 to 0.22400813.

All acceptance checks use exact integer/rational arithmetic (plus the documented
binary64 error budget for the lower-bound positive tensor contractions).
"""

import math, hashlib
from collections import Counter
import base64
import json
import lzma
import os
import sys
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import product, permutations


for var in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[var] = "1"

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def report(*args, **kwargs):
    print(*args, file=sys.stderr, **kwargs)


def payload(text):
    # Only numerical tables are compressed.
    return lzma.decompress(base64.b85decode("".join(text.split())))


def check(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


def length(x):
    return sum(map(abs, x))


def diff(x, y):
    return tuple(i - j for i, j in zip(x, y))


def adjacent(x, y):
    return length(diff(x, y)) == 1


def bits(x):
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


def transform(a):
    """Unnormalised Walsh transform on the last dimension, in place."""
    n = 1
    while n < a.shape[-1]:
        blocks = a.reshape(-1, 2, n)
        x, y = blocks[:, 0], blocks[:, 1]
        delta = x - y
        x += y
        y[:] = delta
        n *= 2


def images(p):
    a = [0]
    for j in p:
        a += [x | (1 << j) for x in a]
    return np.array(a)


B = sorted((p for p in product(range(-2, 3), repeat=3) if length(p) <= 2), key=length)
C, S = B[:7], B[7:]
N = 1 << 18
T = np.arange(N)
UNIT = 1 << 40


def cubic_geometry():
    orbit = T.copy()
    group = []
    for perm in permutations(range(3)):
        for sign in product((-1, 1), repeat=3):
            g = [B.index(tuple(p[i] * s for i, s in zip(perm, sign))) for p in B]
            group.append(g)
            np.minimum(orbit, images([i - 7 for i in g[7:]]), out=orbit)
    return group, orbit


GROUP, ORBIT = cubic_geometry()


def congruent(a, b):
    def shape(points):
        base = min(points)
        return sorted(diff(p, base) for p in points)

    target = shape([B[i] for i in bits(b)])
    return any(shape([B[g[i]] for i in bits(a)]) == target for g in GROUP)


def core_table(num):
    """Walsh transform over core spins, for each representative shell assignment."""
    reps, ix = np.unique(ORBIT, return_inverse=True)
    core = 1 - 2 * (np.arange(128)[:, None] >> np.arange(7) & 1)
    shell = 1 - 2 * (reps[:, None] >> np.arange(18) & 1)
    links = np.array([[int(adjacent(y, x)) for x in C[1:]] for y in S])
    energy = (shell @ links) @ core[:, 1:].T + core[:, 0] * core[:, 1:].sum(1)
    powers = np.array([num**j * UNIT ** (36 - j) for j in range(37)], dtype=object)
    table = powers[(energy + 36) // 2]
    transform(table)
    # g takes a representative shell configuration to an actual one.
    # Apply its inverse to the core observable.
    which = np.full(N, -1, np.int64)
    inv = []
    for j, g in enumerate(GROUP):
        which[images([i - 7 for i in g[7:]])[reps]] = j
        inv.append(images([g.index(i) for i in range(7)]))
    check(which.min() >= 0)
    inv = np.array(inv)
    return reps, ix, which, inv, table


def local(num, terms, parity):
    """Orbit sums of the Walsh coefficients times 128 * N * (num * UNIT)**18.
    Each term is an integer times a spin product on B.
    """
    check(UNIT < num < 2 * UNIT)
    total = sum(abs(k) for _, k in terms)
    check(total < 2**62)
    reps, ix, which, inv, table = core_table(num)
    by_core = {}
    for m, w in terms:
        check(0 <= m < 1 << 25 and m.bit_count() % 2 == parity)
        by_core.setdefault(m & 127, []).append((m >> 7, w))
    values = np.zeros(N, dtype=object)
    for c, row in by_core.items():
        polynomial = np.zeros(N, dtype=np.int64)
        for mask, weight in row:
            sign = 1 - 2 * (np.bitwise_count(T & mask).astype(np.int64) & 1)
            polynomial += weight * sign
        values += polynomial * table[ix, inv[which, c]]
    transform(values)
    out = {}
    for a, v in zip(ORBIT.tolist(), values.tolist()):
        out[a] = out.get(a, 0) + v
    return out, total


from itertools import combinations


def fuse(op, Ps, child, elim):
    # combine two independent factors, averaging over common eliminated coords only
    def add(a, b, S=()):
        AA = op[a][0]
        BB = op[b][0]
        A = set(AA)
        B = set(BB)
        keep = (A | B) - set(S)
        assert set(S) <= (A & B)
        i = len(op)
        if S and len(A | B) >= 11 and A - B and B - A:
            head = sorted(A & B & keep)
            xx = [u for u in AA if u not in B]
            yy = [u for u in BB if u not in A]
            final = head + xx + yy
            ax = [AA.index(u) for u in head + xx + list(S)]
            bx = [BB.index(u) for u in head + yy + list(S)]
            v, w, m, n = map(lambda t: 1 << len(t), [head, S, xx, yy])
            sh = tuple([2] * len(final))

            def f(x, y):
                return np.matmul(
                    x.transpose(ax).reshape(v, m, w),
                    y.transpose(bx).reshape(v, n, w).swapaxes(1, 2),
                ).reshape(sh)
        else:
            if len(A) < len(B):
                a, b = b, a
                AA, BB = BB, AA
                A, B = B, A
            both = AA + [v for v in BB if v not in A]
            ax = tuple(2 if v in A else 1 for v in both)
            bx = tuple(2 if v in B else 1 for v in both)
            tx = tuple(BB.index(v) for v in both if v in B)
            final = [v for v in both if v not in S]
            k = tuple(both.index(v) for v in S)
            if S:

                def f(x, y):
                    return np.sum(x.reshape(ax) * y.transpose(tx).reshape(bx), axis=k)
            else:

                def f(x, y):
                    return x.reshape(ax) * y.transpose(tx).reshape(bx)

        op.append((final, Ps[a] | Ps[b], (a, b), f))
        Ps.append(Ps[a] | Ps[b])
        return i

    def reduce(a, S):
        A = op[a][0]
        axes = tuple(A.index(v) for v in S)
        i = len(op)
        op.append(
            ([v for v in A if v not in S], Ps[a], (a,), lambda x: x.sum(axis=axes))
        )
        Ps.append(Ps[a])
        return i

    ch = set(child)
    E = set(elim)
    while True:
        sets = {a: set(op[a][0]) for a in ch}
        unique = {
            i: [s for s in E & S if not any(s in sets[u] for u in ch - {i})]
            for i, S in sets.items()
        }
        for i, S in unique.items():
            if S:
                E.difference_update(S)
                k = reduce(i, S)
                ch.remove(i)
                ch.add(k)
                sets[k] = sets[i] - set(S)
                del sets[i]
        if len(ch) == 1:
            assert not E
            return next(iter(ch))
        if len(ch) == 2:
            a, b = ch
            return add(a, b, sorted(E))
        candidates = []
        for a, b in combinations(ch, 2):
            A = sets[a]
            B = sets[b]
            shared = (A & B & E) - set().union(*(sets[i] for i in ch - {a, b}))
            candidates.append((len((A | B) - shared), len(A | B), a, b, sorted(shared)))
        _, _, a, b, S = min(candidates)
        E.difference_update(S)
        k = add(a, b, S)
        ch -= {a, b}
        ch.add(k)


def fast(n, m, N, b, R, tape):
    nodes = {
        i + len(b): (ix, [i] if i < n else [])
        for i, (U, V, Q, S, ix) in enumerate(tape)
    }
    # Merge unary elim into pair nodes.
    for i in list(nodes):
        C, T = nodes[i]
        if T and len(C) == 1 and C[0] in nodes and len(nodes[C[0]][1]) < 4:
            D, J = nodes.pop(C[0])
            nodes[i] = D, J + T
    assert len(b) + 18 + sum((1 << len(T)) - 1 for C, T in nodes.values()) <= 3600
    op = []
    ps = []
    for i, (a, c, s) in enumerate(b):
        A = sorted(t for t in (a, c) if t < m)
        mask = sum(1 << (t - m) for t in (a, c) if t >= m)
        init = 1 if i < 1499 else 0.5
        arr = tuple(
            np.array(
                [
                    R * init if ((j.bit_count() ^ s ^ h) & 1) == 0 else init
                    for j in range(1 << len(A))
                ]
            ).reshape((2,) * len(A))
            for h in range(2)
        )
        op.append((A, mask, (), arr))
        ps.append(mask)
    lookup = list(range(len(b))) + [None] * (n + 1)
    for i, (C, T) in nodes.items():
        lookup[i] = fuse(op, ps, [lookup[j] for j in C], T)
    root = len(op) - 1
    assert sorted(op[root][0]) == list(range(n, m))

    def score(p):
        return sum(1 << len(A) for A, P, _, _ in op if P & (1 << p))

    pins = sorted(range(N - m), key=score)
    old = [None] * len(op)
    val = [None] * len(op)
    weights = np.empty((1 << (len(pins)), 1 << (m - n)))
    ids = [op[root][0].index(i) for i in range(n, m)]
    # Cache only where a parent depends on additional free pins.
    # Otherwise its cached ancestor avoids the same work.
    more = set()
    varying = ((1 << (N - m)) - 1) ^ (1 << pins[-1])
    for i, (_, P, z, f) in enumerate(op):
        for j in z:
            if z and ((ps[j] ^ P) & varying):
                more.add(j)
    seq = [(i, z, f, i not in more) for i, (_, P, z, f) in enumerate(op)]
    # Scale intermediate averages exactly after last combination per node.
    norm = [0] * len(op)
    for i, (C, T) in nodes.items():
        norm[lookup[i]] = len(T)

    def compute(i):
        if (cur & ps[i]) == old[i]:
            return val[i]
        _, z, f, free = seq[i]
        if z:
            v = f(*(compute(j) for j in z))
            if norm[i]:
                v *= 2.0 ** (-norm[i])
        else:
            v = f[(cur & ps[i]).bit_count() % 2]
        if not free:
            old[i] = cur & ps[i]
            val[i] = v
        return v

    cur = 0
    for it in range(1 << (len(pins) - 1)):
        if it:
            cur ^= 1 << pins[(it & -it).bit_length() - 1]
        weights[cur] = compute(root).transpose(ids).reshape(-1)
        weights[-cur - 1] = weights[cur, ::-1]
    val.clear()
    return weights


def marginal(order, negative, keep, pin, perm, omitted, R):
    order = [tuple(x) for x in order]
    n = len(order)
    assert 0 < keep < N and 0 < pin <= keep and keep & pin == pin
    assert n <= 1000 and sorted(perm) == list(range(n))
    assert all(
        len(x) == 3 and length(x) >= 2 and all(type(z) is int for z in x) for x in order
    )
    assert negative >= 0 and omitted >= 0 and negative & omitted == 0
    marks = [order.index(S[t]) for t in bits(keep)]
    pins = [order.index(S[t]) for t in bits(pin)]
    live = [i for i in marks if i not in pins][::-1]
    elim = [i for i in perm if i not in marks]
    rank = {v: i for i, v in enumerate(elim + live + pins)}
    end = len(elim)
    count = end + len(live)
    bonds, used = [], set()
    ratio = R / UNIT
    assert int(ratio * UNIT) == R and UNIT < R < 2 * UNIT and R**3 < 4 * UNIT**3
    for i, x in enumerate(order):
        for j, y in enumerate(order[:i]):
            if adjacent(x, y):
                if not omitted & 1:
                    key = tuple(sorted((x, y)))
                    assert key not in used
                    used.add(key)
                    a, b = sorted((rank[i], rank[j]))
                    bonds.append((a, b, negative & 1))
                negative >>= 1
                omitted >>= 1
    assert omitted == negative == 0 and len(bonds) <= 2250
    q = [[] for _ in range(end + 1)]
    scopes = []
    for i, (a, b, _) in enumerate(bonds):
        q[min(a, end)].append(i)
        scopes.append({v for v in (a, b) if v < count})
    tape = []
    for i, ch in enumerate(q):
        U = set().union(*(scopes[v] for v in ch))
        assert len(U) <= 24
        tape.append((None, None, None, None, ch))
        if i < end:
            assert min(U) == i
            V = U - {i}
            q[min(V | {end})].append(len(scopes))
            scopes.append(V)
        else:
            assert sorted(U) == list(range(end, count))
    raw = fast(end, count, n, bonds, ratio, tape)
    weights = np.full(1 << len(marks), np.nan)
    dest = images([marks.index(x) for x in reversed(live)])
    offset = images([marks.index(x) for x in pins])
    weights[offset[:, None] + dest[None, :]] = raw
    assert np.isfinite(weights).all() and (weights > 0).all()
    transform(weights)
    return {
        int(i): math.floor(SCALE * (float(w) / float(weights[0])))
        for i, w in zip(images(list(bits(keep))), weights, strict=True)
        if int(i).bit_count() % 2 == 0
    }


def row_hash(items):
    data = "".join(f"{a} {b}\n" for a, b in sorted(items.items()))
    return hashlib.sha256(data.encode()).hexdigest()


def reflection(e, v):
    x, y, z = v
    if e == 0:
        return x, (-x, y, z)
    if e == 1:
        return x - y, (y, x, z)
    if e == 2:
        return 1 - 2 * x, (1 - x, y, z)
    if e == 3:
        return 1 - x, (2 - x, y, z)
    assert e == 4
    return 1 - x + y, (1 + y, x - 1, z)


def expand(entries):
    """Return additions to the full-lattice polynomial and raw shell penalty."""
    full, shell = Counter(), Counter()
    types = Counter()
    for e, a, s, w in entries:
        assert all(type(j) is int for j in (e, a, s, w))
        assert e in range(5) and w > 0
        sites = S if e < 2 else B
        assert 0 < a < (1 << len(sites)) and a.bit_count() % 2 == 1
        pairs = []
        for i, v in enumerate(sites):
            side, r = reflection(e, v)
            assert not (a >> i & 1) or side >= 0
            assert reflection(e, r) == (-side, v)
            if side > 0 and r in sites:
                pairs.append((1 << i) | (1 << sites.index(r)))
        assert len(pairs) == [5, 7, 6, 1, 3][e]
        assert 0 <= s < 1 << len(pairs)
        types[e] += 1
        for f in range(1 << len(pairs)):
            b = a
            for i, pair in enumerate(pairs):
                if (f >> i) & 1:
                    b ^= pair
            weight = -w if (f & s).bit_count() % 2 else w
            if e < 2:
                shell[int(ORBIT[b])] += weight
            else:
                full[b] -= weight
    report("reflection rows", sorted(types.items()))
    return [(b, w) for b, w in full.items() if w], shell


def accelerate():
    signs = np.where(np.bitwise_count(np.arange(N)) & 1, -1, 1)
    reps, ids = np.unique(ORBIT, return_inverse=True)
    assert np.max(np.bincount(ids)) <= 48
    pos = np.flatnonzero([int(a).bit_count() & 1 for a in reps])
    assert len(pos) == 3220

    @cache
    def subsets(q):
        x = np.zeros(1 << q.bit_count(), dtype=np.int32)
        for k, b in enumerate(bits(q)):
            x[1 << k : 2 << k] = x[: 1 << k] | (1 << b)
        return x[signs[x] > 0]

    def compare_rows(moment, keep, tests, penalty):
        assert moment[0] == SCALE and ERROR < 1 << 29
        assert len(moment) == 1 << (keep.bit_count() - 1)
        assert all(
            0 <= f < N
            and (keep & f) == f
            and f.bit_count() % 2 == 0
            and abs(w) <= 2**61
            for f, w in moment.items()
        )
        vals = np.zeros(N, dtype=np.int64)
        vals[list(moment)] = list(moment.values())
        total = np.zeros(len(reps), dtype=object)
        for a, q, v, w in tests:
            assert (
                0 < a < N
                and a.bit_count() % 2 == 1
                and 0 <= q < N
                and q & keep == q
                and v & q == v
                and w > 0
            )
            f = subsets(q)
            vals1 = signs[f & v] * vals[f] + (f != 0) * ERROR
            # At most 48 inputs contribute to each orbit. High and low limbs
            # have magnitude below 2^33, so either sum has size below 2^39.
            orbit = ids[a ^ f]
            hi = np.zeros(len(reps), dtype=np.int64)
            lo = np.zeros(len(reps), dtype=np.int64)
            np.add.at(hi, orbit, vals1 >> 30)
            np.add.at(lo, orbit, vals1 & ((1 << 30) - 1))
            total += w * ((hi.astype(object) << 30) + lo)
        for i in pos:
            penalty[int(reps[i])] += int(total[i])

    return compare_rows


SCALE = 2**60
ERROR = 2**21
Q = Fraction


def verify_lower(data, path_coefficients):
    P, M, equations, folds, systems = data
    assert sys.float_info.radix == 2 and sys.float_info.mant_dig == 53
    assert sys.float_info.rounds == 1 and np.finfo(np.float64).nmant == 52
    delta = Q(3600, 2**52 - 3600)
    assert 2 * delta / (1 - delta) + Q(1, 2**51) + Q(1, SCALE) < Q(ERROR, SCALE)
    U = UNIT
    assert M > 0 and U < P < 2 * U
    terms = [(1, -M)]
    for a, b, w in equations:
        assert (
            0 < a < 1 << 25
            and 0 < b < 1 << 25
            and congruent(a, b)
            and a.bit_count() % 2 == 1
        )
        terms.extend([(b, w), (a, -w)])
    global _EXPAND_CACHE
    extra, shell = expand(folds)
    _EXPAND_CACHE = extra
    poly, total = local(P, terms + extra, 1)
    den = 128 * N * (P * U) ** 18
    penalty = {a: 0 for a in poly if a.bit_count() % 2}
    assert len(penalty) == 3220
    for a, w in shell.items():
        penalty[a] += SCALE * w
    for i, k in path_coefficients.items():
        # Round upwards before subtracting the path penalty.
        penalty[i] += -((-k * SCALE) // Q0)
    compare = accelerate()
    for j, (order, neg, keep, pin, perm, skip, R, tests) in enumerate(systems):
        assert R < P
        moment = marginal(order, neg, keep, pin, perm, skip, R)
        compare(moment, keep, tests, penalty)
        report("graph", j, "sites", len(order), "rows", len(tests), flush=True)
    res = {a: SCALE * poly[a] - den * v for a, v in penalty.items()}
    D = (
        sum(-v * a.bit_count() for a, v in res.items() if v < 0) + den * SCALE - 1
    ) // (den * SCALE)
    report("P", P, "M", M, "D", D, "residual", row_hash(res), flush=True)
    assert D == 0  # essential in the field argument
    t = Q(P - U, P + U)
    val = sum(t**j / j for j in range(1, 24, 2))
    ans = math.floor(val * 10**16)
    assert 10**15 < ans < 10**16 and Q(ans, 10**16) < val
    return "0." + str(ans)


def mirror(x, m):
    i, j, k = x
    return (j, i, k) if m else (-i, j, k)


def sign(x, m):
    return x[0] - m * x[1]


def distance(x, y):
    return sum(abs(a - b) for a, b in zip(x, y))


def geometry(m):
    from itertools import product

    reps = [j for j, x in enumerate(S) if sign(x, m) > 0]
    mates = [S.index(mirror(S[j], m)) for j in reps]
    assert len(reps) == (5, 7)[m]
    bridges = []
    for z in product(range(-3, 4), repeat=3):
        if sum(map(abs, z)) != 3 or sign(z, m) != 0:
            continue
        adj = [j for j, x in enumerate(S) if distance(x, z) == 1 and sign(x, m) >= 0]
        if len(adj) != 2:
            continue
        assert sum(j in reps for j in adj) == m
        flag = sum(1 << reps.index(j) for j in adj if j in reps)
        bridges.append((sum(1 << j for j in adj), flag))
    assert len(bridges) == (8, 4)[m]
    return reps, mates, bridges


# Only integer numerical data. No executable expressions.
WITNESS = """
{Wp48S^xk9=GL@E0stWa8~^|S5YJf5<S>x${#^hqj6&lffN^_#$UQHmqFpL$uQsOpmPvOZMw{v)3C1af$S0D*v|>=&8nB62OQK(m
by)@H&~GcB94tZJ;bz1W#4y2u(XW}MDiuO5AjS@n<8_y+cDg^S>I$Y`o-HhUeQoXgE4>-%!zKH?yeWV<UV+6qac~eG?MvzYCjG9F
o4{u(q9K5>#_D9<Q!`s<cf-G#I)#vZ*>vBwdiI4&nAA$b6a>j87skx7fvqj_6z0H*!c6My0MlwnXp6eLP;GI|tpEGDpa$dV!g_RQ
oNM!e>j$Xi=5~r0iM35$WXScwHDY1e1e45iDT_L+<%#>CxoO@<8jsV4+}Y=^bkgkN@o5H-a4lt7kvc`(gyGtzWTNHQ^xS%+^NT+<
%rtOsf0%SC4ahKg@ZMBZO5n!q8B=f+>Nj%qy=<%XeH80KZjrEL)@<3f2Q6EHsGdG;Pf!kEKLMOu=eFy=5zY9d&N3_fYzr#S?<~Pr
b*OJsQJ-&)YjLWkIhALW(^5>}?+?8BMkT=hyW|FDX!xxH93hXF4y%|<HNgc|&0RSpw3?6sm>gU}kv^oD{KZt5pTCgdEHc1%=gR3s
V;2`f#o=>?4&ZQr5Kn=l5(14o^c5S8P+jKPj>WE&!Q+=6<)z>E5o<4_SIcln$5{`NuDg@X>$igG@J`6)`qv365|9vU2yKyg$n33`
hwViKeaYi2#CbD=yr{baZlwU7W;lCCEb86(-!_VP$v>9(P}GJ~n+6*Hxr|a6=&Q5KNGfG&gu=g;m=&_LH?y+XWXzRYOBYa5`K|?O
63ouNGqc_oFnJlD>jOTxjNTX#QO^WqzKL!ET5k&?FGu=FOPm13^xdEclB84{l~jT0aJwOK!(+BOh-uqXsX+i=rSs``qSn=Ww5?fn
X#|Ak_pp~J#j|mvF&vP8!Bq_64@01(L4sO2Y;I4&CUCMR-Qf<SS^H^|sXFlYTmSNFqIJ%gWYq3F3I&nT@vJeq=kIpiJcMg%ZOi7J
j9j@5gHYKgL~bl)wzS=e;-A8JMJp^|WRPJ>*!c9q4g*TRN}%D>*?KvC6zi~4lxcdibq#=savq*Y5zX1_6~6Z?b1E<GTM${aP(4al
*iGOqArGyxb>fAneh=TEhh9wWk{LY>g6fmu-EutWyty)>i<K%;NP%zmQ3ERlG{?%>&j;o}o778Y86Z)d`)9}K9Jq-+tabf#yzUyg
?>3AXcp*x37u=q8oqSk~(rm%Jsz3NMF$TR`neYhI^B3F<LDdVmZlEU9+W3i<X{xh->PLFQu>W(F!&QGe3xWN@r&Q_BL}%Bfow_!(
btM=au{sN|!}!DdVOoszR~!#wNTKj-N02CMpvQIsFHQzxxV)8D@xv1Q_s@A0$XV3QdTja$+3-00G><#ehp@t~-*=I9&y-Kl-rvGu
kn(q`^sC%e0tB|4bMPV-t*lXHp`>5+FFX`Z&=Q!D#QdcB!KectUWH%~k>-Bk-KeHU6MD3wYHxSa6#GJlJrik7yH{DocytOwV{k%O
)b(vfF(!SNlb{xDk&pVO_5*eD=jgSPIl@Z1kul6_v%dUyS;n~`<>kvaemUDuu_Yl*h=4bq2L&m25x;^_)d<aab9D4qzzGo!MfP(>
x@5&;GvaPaYIXM`Uyc|-_OlP5v|Rjq*wz|2uL#hyl)IEqD?xckG{*0<OZc^yv|J0JwBAMGsY`2Mbc4h_@i4!s<kMS1i8g~~&3K%k
KN^J?5Cyu`V%P7@3Vhg6;^FNhOKVF`9ryFq+4WaN!*caC%1&o(x>7@eu}-YTsKD}1GC+%q`#~njf9{RVi~gH3D%4l7{8%qXYI|}K
d+<`6#I2v7<Jg(qc-iSdYj-qQ!b{#naU)9Vj3bv%iH5e^Nfjl$1NPNK^v2LSooCOe(VLT&k;%#4w%wfAIkzW5Jkfxn-HQb?`<ua;
BqF}tq08#R&smd>rpE+(@^DOc$kR+@38hVxStwn&RH#f0p242a398V95A~qJUc@4xFHr_<TTWEz_)mT0bqtuPdUD*w7}lfB>#nki
5GqcM(?D%z*}hEb>2#mj-YVl9)D<(>V6lz-C5sW*knSlgVNtmPHZy3|Xku!X8%IwCTo^$JVzk@VOJL@fZBXsXeV)h@9w@y9%Ixj}
u6pv~$GTKB&dd<j^j~EJWtAN|{KyuRb)c78tRQ=gL+<Mw#W011wU1pdD*{syC>UMopy&`}^6^)5sne*_OuSzJ<QpJb_C(QchVVLH
9hUsD66waHJ(o(#!TTpnL^N)Fc9j+%m<bV=cYh0$l8=KFGV;;qKy;<68a7$z>+Nz|626BEg9Ie5j~(~Y%>PiTNZ(c^-K6?%HZX1=
rX9@<oiM4#mH7XDY#5GbWjCgec#K;^OQI{`6Hy^1RgoV;rA3#@&U9t#c~JV(Zgb-+$j+{-{?jqLeS_hWFZcCvuE}^!@L_XUYB(bp
ShqloEhDdAHC919Vh!t=0u%hJ+9&GaHu848T5jJ)b>04PNjwul*m5;vW2c-x;*|mX*TT!I9^`lhEwzKjXHHDpv9=^}mndXbFg`H-
Z-}ur_s@g8y)M2<l4jOI;g}N^>?J|9Lz$s3K<&c1v4R*PM}6oWdr>X8)p*;-iBxl{J_<^89X$wE$IEPQS{is)8D7e=nfZOOh10AL
G=4GQ!CPMAO?aY_8;7(J+Mqu<Qznpp!Dw)krU}ft>+0o|?gw1i{ZQ5k495sZx<_D)L|w@MCb;AhcQ6IWXeQf6;?Gpi0eFIe718I3
^YIswl>9;4(50~cV+|kL6u?(^AM>V^NeI>poEmjDJnwCP9Z|}Ja)oloI!Cnwe~PWAZ2xO!IF!YeP!Gaj2h`AHo>c2H=mK#}WqXU;
e8cI6N|-QKF!W%P<2x_RC%y5E*5J0?2PoJWkZI1|(38vPQ{bLErlBL6gz4cKp`D)eNn`I=^x-H0>A(9}rrtYPC6GUuP%J#nhY^$F
Cmc9vx!qx+U3>05?_ly95h8Zk_~H-_=o(bwNP9QBF#&0jw?umQTzN%M<@=edk(9|M^AQlB7aLdA6MNDqJO7U98rG4H^EpSY$5UAW
z0gg`K6W{b$vs^VkpIvi_g-YL!*q3pmruID>_eHUig2D>)Usw?Om7A!vlSilUsLF$NshB??PS8CqMES4P*t^|DAF5JI++k3-d2gt
Ik@BqGy{@apY0Pb5;Zb?8_q}d%Aa$9Wn_|~GfFCHUMMV|LFtDJ$JekyQ?l>j)phLGN<eT?A4+glWa{q)0p|%{SA%@yZ;RKHaJO%{
XjRwKZ<Fqb!!D4f+=7Fn2u-Le4qC3j@M?u-<;(g@qUrjWNg(z>K~wp59k0^}qm4e(^MH-AIAX^^PsU7p?&A=J4(J><=#hyov0MR+
4@hq3VpX&>nre_tMzzuxs&m7A)3``*d+Ip7jzFhEQOGk$Awb?)>7Ud+<+H7hA!Hd)7%1!3&0?%v&tx;|9GV=d$C7I6@>=mXlLYW{
Sr8K!Awy-vnC>IPpwj}TS7<)`x~ItN4qrUoOH0qYU`S3IASNj_%y_N4q}=g@9D!R)NHL9A#x>qSGl9k|l!FnEb<8`s_KskLLi|Q-
KDKslCK#tQ7^}bf*$R#1-AomFnvDi&ckSToeBqbn1Yz%&uea7Uro(0<$R7|S-s~FNp4MwZQ3F6tLU<nHLt9lR+ty1ALo6R&^fET@
$F46!6Pv7rWJa%QTNxz*kf?G~n=#PH9>&q)tkoniidxFzjU83AW2z}A=W$hApSRY27$Z!qI79ty=3jFH;(~jkw8F?xY0A~_1$LLn
Ax`*%-Hd!|ag2k(8Yj@7-qo$zoOP1O!=#L0o<jfCvoJm}D6s>BU=pUyJGFNUFNVf51^i`dStUD<xq|0!(Z~aNN$=;L-;{+G4Fb7b
zLrQeU-u{h#&_F_A0s9sMNUZXwR(JM!eBN9xBNT8ic&T?QE&Iy%4sm^DpVCRR3CdnTGZlu-a@{y{|zCo;Hr03iuf=!nP>#}QIpeb
U#K@fY>7Y<c5hTLB?DB<orCT4X`DO~o3-+O|AJ7BrWvGinw9GCZ$6n~B3zo)O-9xX(MSG-=WF&<;<O)o4E4{3L}L~Xjnn|^OQd;`
rguw^dqj&T*9(&H*+TLe)1P<-N=!z|#+4A3t?9Y`ML8}Jb*jsmu^H1AYT$3TU+cZ#xPRmz&8d~cYCwndKL+ZvsO>*)0CLz^t_jYx
EdOtrzfzf{&HhvP&aWo|-w%dM|G3J_7{Hxp<UU+!Sp@$S&FFvnv&|ex)IrLAQ_MVeTmglj5lu9Ap3PS?l`=^sL)TsYk@A5ro2Pyj
xtT!VG>hq+Qp{%Nxkm|^d#;rm_If#>{y8^7E>@9$G9m@1wrZwkHY3uzG^Kn$LBFpr?mG5xfJC3`OF4*a1j%ByZAVPplb=1n*4*R%
ND^UBxrC<64*Q<_h!HCO;v}v4HUvFtEC9D{Xm3mKjKuY+LhW*X`!9VzGJO^6d&*fTt)&;VJ(jid#62!|-b5hOef*^MdqZdf(Xef{
jCrnZ8XrSf*=0A{=j6{~c|VV4beazGf!bdeguo+TC!^Hx<6V9%#$ou2E}b2h`mP<Q{N4?C6Pq4*Z0l`3+xEA8<5Wb3p0{(1$DEd4
Z93xPQ^!PAq0b1Z+Q}AbYT0j<|GzpImpEZ(v|2(e{zNs5bwj&0+in6h>Z}pNwMy?Px0;0g?4OvF*G~}~R#YIj&K#DE8Cob!nI)G=
^N@52k??(5`Ks0sO8iL*R+qUssr&i*zqqQ6ls!kQf`Zi$ef|}nD67uSQm_MwUsRAd-mZulpPRDSj|MU7I`^N(QP2AMEc%V!&b=Ld
XTQKO(sUt@9F5R1>sE*w5%ZPXRNpFwHpw0UbyLeCB>S|`5Ehxp#s62yq<A9sTaA$yWr!4v$sZR)Km#m>Vi-g^>lP37Lv?m`VHp^_
$%azn#9mq*{TijX)-XC(ZIUDZ11?vuViKU<dgI*s<n+<8A$<=@iPnS{SDk-9@)^m@F*Se;&!l#f?y0lBEsp%tmmv<DK5&XhGEBnj
&E^Azd3k@^v?D><t_6^8I>yw*(l~#oQF~*ZNJX%yvRV);SW3_r@ls8DTn%=V(H`ny@$77mu>F&I0L%gk)d;52>%eHR&5)hl8>n*V
FUDPCKj*2}ASuWFMAr$HWPgYI)`mL1)tpOF$1i6{@lCElAMweiWqV^ibi*9}+sjRs`Q*tmB0?F#FbSW0d5J-@1)bJL_hyEw@&5~!
%w^ySGB#aY(xQPZh2l*<&2R{9d1+!UNA3de2OBi{?HYd~*l8~pR7LzWr2B4??p)iG3z;E1TbthQ5YD>H5=f%c7UV{KS?DPU&X!D6
!Kcc;>L+ZQq3RZ?AHN7<Pn-`U$xl2FIa3OzR)zD-PhQVj7&F<}gq~>jt&3Iczu~JW^SmdvQjv7w;jIpagZPqB_{w%)iYo|?%9U=X
U<PCx;v%QjAQ~D;zq{`k>Dzb=XkvPYB+VDI3gdC%uAd5*tkaV!JTEx95ZxqCM8knP;hqFQpcMY><VlHA5f5=%0iV-E@+w8&$$BFf
vlU)7f516NW<^nC4|LfzX%~8I`x|`1^KpA5)zA9I%<isBJeE89mO^Gmn8_Dx30dB%XE}V5>0bar!n5pU2;bI~?r#8*?&+irkZ5J7
hRns-8hWn|WRTY@TJ)0m0TWy^L|WXN-y3K`)+s}y*ddH2b7K6=U_hFnFEJ?xxS-BM3^ZGa35x@Cj0_1HAby0h?w2gkkS1)V0^Vj4
YSI~YWNas|P3XU~tEB#@`oE$3oOHetwSmPK^U_8019VM{tC`uWCliya)Z@!>kiWP8m35^DCCDdORS)^xNi;*t?wWBje=jhpsYxe|
MRe^m^MCR8G8%-egQ3`VNwksBcdp<Yg1Ua=mMkiMm3#pU8VP;pQIh{PimJN$Q$_RKNfqO0D*Bi18(J=Mnb5qfxGF6-OFZHK2gfD+
T`pLp%(YJ=(Y-Fmy31jmm`j^_q_9U6;cabtu+wBh_mUF_68|#FGLH*7AGlglW_4usJ-S-_g%d6YTDAaoA{H7|`e0dV*`Qq7)BlxX
Euh2}Y(i3~P&5?c5~F<If3u{hhI3d)&f2R59$WA$qr=tb^jFuFk4tb|dAYg!ZkhsKxi)poE#20aVgInSIH_PT@ND+BOG&2;Wene7
=ngf2-G(r;b6*8EoP?&Kze5e%I&$GYU4}?5bDT+R%|jOUoS*@Wf6r=s1Cb%J8KmIqsEb#|RkR4yDkd5}rY&^w-|0m8GGY+`9=0$=
J2P;*)cLZ10p33bSMtK<caGM=z_1bl+XddLf*<k|cWu4M$rYR*+%j<MF5NuE>luW+)`;KRSnEj7)o^Fi!j1A8HL54bH#nnIWQ(pX
Zn;<gt&zf~`ce#azIA6!V{{6`jg|At?J#s@P}^*~rr$Ai5U(SRtsErpuI25Lb1SJvqI;2uPKC<*1al}U{ipTUqo`AJ0(0vP7mkiS
GdmpTkat|HoI{4k(aK<<ZnZB2#xrYw&~O9VBc7R#L{8QbCYG#Ve*8-P&Ln(Y7L)b`0lJ4%kN)cvwZEnfsgwGPH^+IJ|I;ppy`$wr
K0unPJtoKv2N5UhDV@DAd`)v)xPh9oPU?5TV3PZy#$QpkuTCg~ltiGuC6!fc@S}jc1IaIy3_WR(A${ed?ZYsBnOrUIWFlo-@%UVi
grFlx)p);$oRWe}GWy_QG>!i?Vz`|5VXrRwl|qS7?MwnNxck+EF|>GBK#k%Swy3xy+&BxZok?1@*a)uCiLhAB=e(-iS}4kxL2iwE
MP4F!8QFdZHUK>|>>eYeNbYk!FWt>}{PS7;;nkX!O>@(u7N0zNpi61%4?f{YIpxpN#C{n8qzOp{lWBJwrfsqvclPUQ__4(ok+2;q
CLdkLkL1a_neq&iRqOKWO?11`gECGIB=yZCZ-lv*?FPcvPQk)KMG5~o>75t>)L$kGQuV_qeJIJfkXx;EcJKWx+TdZ=F+7p2LeN%B
sI{1}z5NuwrmJ=*#vZjy4HB|~9(6*?#S-TeFt5598+0o$8}o(YXAL|7))?LfcZ0Yzm}X`28<ct(IVjn#I+Q`Xy8!>I8@R{NB#|(%
gER?#LU;&(9ZLsH>lWcr5nQT=pl%VZQ(n65l9-g4@M?69-UK%>-ZYj}Bel01mCsfL7D7aSw|;-gqb%+IzJcM0D0L1gC!~>=6tg4o
jQruo!boJ)s|3@oD)tf2ss++794w9RXwBxr143`CR+8tzYRb$+&`MZ7<N<(<32`RkT3&9y+nFpIRYEpfVCm>a<W9?PV=+W&qIzMd
0V{Z}I|@}xp`ozQ1eljHKpm1F!c?O#zJ&C=@)_p)SHm_mvrbVb-}jRwumE07aZJW+x0zNtgVL6TamOS1ILS9JQ;V$C9g*lJm~`Tt
fH)c};yp9m+ENzVmN)=2ZSp~oMu%i7Bh5UMbDSO|Pxzu*6m~bY`ApPd;+oCJsp68SS*iom9t?qAVT$<Mo1+f}7U)Wll-M>hrFe`U
+NNqnw3o+&pQJp|<%XzJSKUl{LOk>Nq=)+mj6&fCx|{bIyPb7+t;kEM<ZLR%9yFeo-uevfiQs`GHy&@xy1ZALRWpUP^N$x<S%9ja
N9nxFx(k(T1Ah*3h5@L*@sfEh61!1UTa|R%z7j8OVvG^_V`-&L7o3_E0ktor7jrg!pcodVELsQf7PSyjif9-HzDr0E01zHvvS94s
vpY)Jk4~IC0}Gc56LUr|dFP{E_t8?QfPJLrYI+UE3hJ01%P8g;aMiEu%DaG{!lWffV^>(Prf0qGq*K7PBC!S6DYZ1phQUr}T|%z<
^1A(t4R1NmyO3ay=z-I3QjSO)%Y_GhuPIO)VobSx-zbP)S#wT%HC7ISkAd!eA{!S+>m%>?YJCJhV0N59k$h|7te`0kh0bvBb(6nf
oC6samy9im$?y<uthna7_R13k?#kW?0`wF+FY8l_1SgC1uJq6vlzR}W0FuwA^1!wY$nDTZjqo+A_iEg5b7;Ukc;F1$a@<dySQEAb
@wz}iCN&LGyrZcqj_2vzqU(&A0)~h|<yiNDmXeZkhg?R4nNN=%@G3J&-5r<hi57lyLni_O%_29yz+YZFJuB?*^U)UM&wA5Gp+1cf
_0VvI(!1^1`CzR=+W3rXxU)q%lUl<!usIac1N!4i$Z&_1oKq)_F^;D5K2m+GA&-?uGF+G-rAEq{!4`z^I`^@ZSY7%ZKLm5H<i3N3
Izfc7$ge=_%#enb{${D{Q~zPrGNbfA?&Z+Ge)3Yi35wTkszvj?gq7UH3;a~8$Ql&~h;Cht4-3Gm6}&o!2O{d(@64}VuIxj%qLagf
U)6I;5m>^#oNhQo;2p6gz-iK_7|ABl%d~<RzJ8BE5p2tkGR-ljOjbbBs;%B-H%97*;7|e-$`QV(bes6uJ4-Uah7OV`Tt0l6WwhW+
o-j{kl%rXr7pO#dK7gQ@@U*I7#~U%Tr@}h7Lp>>=(GQ&XxXVB#^JSXk4;(jEjVzdPSHqvlwtryZ8-=Q1U>Exb%0+IM#{@u!1>i;0
>=_9Bj5Aix&zl;v9)Ql)M?~5Z6S9B-*%4M1xyL}=+y-4nM@BU8zrBCAlLkyA<?ZexI7T9@EmkYhPqz2CRdwvxv1LV*`J7btbi@BO
j74DGO39?^EA1`<>q|t$^wsT5b5X1M=>vC3fGT@W-)^@RRNG(Y`ZGYiye+WI=CPvPJ1aKKtCmUex}c4Y??$>-m=d~UOjvA!iC`&L
hU<~7l<cLX?V7KAPjjg99A8N#XiO@5(Fq`%eY4)!TpH|}IK5sKlfnFh{+!t{sg04BK8dzqw|&tIypQBdrFx>gXoDA(@9hQ<JK70;
cOs#{$9N;Di}}1^L16?RxNpET?WCU!_Kl={QhPqeDw!h5`ubyX#@!L?M8em$lt8Fx;4(`rO2sn>p4>AQMQAIc0;Laq6}<&F%-IB?
UmH29lXCG$uVKt5iCRcF&gKR-Rk!^Rj1_HfBU&p=Z0_Q&SnU32IRBEy9kjcA<4JW^)u*2|(KmXfj)KrRaO}&Dlwkvi7<g$X@=GWU
Ci)ohYno`@T5>-)>*OjR10PWG{?Ghn1m9J~h^ok2KX=kWexT~);;|CG4`yDT-QrPer031tI@DS!RDAg_Lk;0|d>n`_@~iC2Uw*wW
>G&dEE_j7(XzwIT#^}qkYTP!Ex<QWiF4M}BGo|Mg9VZC%q(S1_LIk|pTe1C$I|NtP;V%Obz&rWUy6<Pa48JtU0X%)|n0be&{@w|%
@Eu8y*YOE_rEYt=i!C;NloOE^3$1CY{Kb_1NNN?X=LKs0;)}TuJmL@BnFh7ytKg-`usR1Vr2k8L<n04;op$(&VbnSpD!=?dMp|)e
tv7QkK;0E$)b5T;<EEK<(q$oPd0H6Iy;~|`HatH<Ns?YOpSW60*NP#!RHD`2CWpN@AIgzkGyCP#_`Nmy+suLKAmOkFTSbT33zGiN
qW%90IPLxp4()D;iWzj4J69~R<S3Hi5zrYWFBE>ykXaXDiG}wLR+xsO49S-41P*q`@o`}9lXKffv(&4D@Je+(BE|RLO56`xWAsmL
LBWtO$}xr&<hY$PYykXeh%YH)OJA}@B27f9SQm-B?Yl6F=7|t$-Co{Ma8RcNdDqn>DbDf2(yF{@kJ8oqGHnXANEN{Z%x2g+C9H<G
;!{$JYTv|hX<B5n_9vdr;<#kxjlOE3BND+7mr|%2l)p%txc|VtgUI>2#u@Hn8VnulDN3l@*GgJrl88C}CS}_TB?hNzjMzT>@PYs{
HknM><%O&ReCJRAm_7$$(j52f$xM|$S>KL>49U;3mdgekBU0ngtHM-9U#PXyRk6agYF%1Z$*_8^b0VQdZ_qM&@5yoO#+4^%yTJdy
dMX2QgWtbWa#GoI|C=^YD<2x5fNN8%EgZ%!Vazu#G7J6oT#$w?Ukt0D*lYgH+ah5Q8GL9g@{qTrpq4*hMXfHz5c}g{ZCB>cvRs=A
kE`hVz8Jr28JZQJEa;mR%O#wf8O*Kb+iN7{kVy6_To?2-oXen4HFG@yP2nD;1$$>!Oh&fQf0G)1a`6l1v1GpH#jV9{-)5wotkbIG
SU8MMBtK1Xp29q_A6pOUfOqY1T1-vuI>bL@+d33o+Ee@2RUVw_2|Rw6Q;w&}Y@z88hku@I90<Y6;ldz7W7_L4-64}W@Pw3G&g7h|
X@l9FSF=Nd0YkE3YHn(~^0xGJtlt_m3VdU1uQ{9cv)gpV@LN$Q(!h|<C&Al23Ons;aRXiaKG{}+f+UsQd)ywSse`3s3#bFDZ$!I;
TE}H|jN1G7GFTHbma)MDli!J|Xws_zbX!^3FW6R7k@~UGOn5)n&e?zy|0U1X7KMJma3JpEhsr}pUJksgh;1q<rkVR$%$}Gf7;U_H
6&V3M5tK6a1M%&iqk`^n2M1^Y^RXgLc%`vVVDKX^86-X#95z$>Qz`1U>6SX;OzXh<a9*ga@Mx#8d@wb&=Dl7x!`rHUqJ)!=niy1o
B#b}AOkipCprEL<wZmR6G@kNt`wc+^zvjUi!c_WjBg=s}_x?ba=r)vh=2M9GP}+?JU+gF_tVfpeONZofNb|51Q_*Re9(W)vJ!0{z
K-#H+6YRY3Qv?-Va>MrE$BgUEvUM*_&jXp3)^*>b{}&~YJ_3zn0!bXPmpjX*9|V{&(<j817y3SGLA<#{eUAqQYdu}THLS2c8CEKv
#NdPJGRnt_I%&=TTd5?9e+zU^1_en5vGBRm4J5q0NC{YU8)nWI6$cgb+8+N7j2l_dJDE{f9CJb$I?fh|RnY=li?~U9T=Qa9Ez%oe
tRbj=H=>t*gn3OeS__0LcyZ`Ne#BHgh*;W9dBV3nEYl*PO8%^sN04R6eeRXxWrfZvLAHUypDs7~lq9YrBr5Q4Qi}o0H6G&;%weqH
y$nM-4((V*pM5O|`@yFQs2(X38OQV?C=W{gX(qzsY$!ncV+{lXHmfk<tk#g<pnW)%nvN3=`Ct1fUq`|47%aOtSBD>Y4ZyY3ab)vW
V!d7uEhh<~1$O7ki)RaI_;RLUrE@T(8^<7uvAX{<1RyRl4?^peg#Q^>q3p7pnRE%vvAksnJt-v#`01XBwI^K_Y>D5$>?_hlk$nsp
R3+HhOy$@ZW!ag<r*tA_9gjQE?V>)F`|LUGs;UZ!XUWEq90=POzL|!nnf&KbQGb<x1k{fyWp%@dFZdNzR4#yJ5Bt~Qj{_5vb`Du(
Lfox^QXxtT4pqk=LOWEr>Rt(#;xT(7w>#ir<j$0R^3P*baQUXjCv!(cmPkc5+dL|5Qgq0uNMDXVsc!0DD~dNoFn9)rgE}&VDk4D>
9Wk!L$2zjgz9_k&9Im{7y`kF+4MO8EwjP;zxjO9t{6NJ_P(_tQu9sknk~qi2|0FAOXpo4XteNRbkDcqd)Y3S=EozB>lCRcnlMD!Z
ro>qAP>zHWV!2!j6pc)#Qknx>Q@S40_C|UEcwUxz-t^SDQ9sy%0F}Q!9>yd}Ovac58{W~0OO&?wR|7T-wrrXjZmqgQJ19)~d6KVz
rlE$kJYXzb#piu>*zT7fQMZ$;tZN*?A|Z3_7W_Tpdu)macGHIwsRD96L^O==!bdHx=5Lp48VJ9q8rl^W84gozM}o6@00MNGx2W_G
eA;^Q1>(g+ZC$j6>Kqhw32U7pPyH7@0+uzfIhr|GND{z?I6_jzKxZ5na-aFBh5Vcu5|XB<4|)+S4i8^IjmPe=p7&21$V9#+H$sP9
{8%#{+BqU3q;`eNp>PF6r)K*G;VVnES#Z08j+mD|ew$iMB+&<=OQOs;L0)?cGnr%$ZeQDLl;D`V81bU7Pz|5fukLN><4cOLIAX1f
elWMA*H>3hKT+>7<xS`^j-v@oFtqv|MOGiglnu~9lvY{>r5?0pb<9>D*L7QYu^|g`qNkzr4j14c3amxE1i^pF0J8RjVk2(?kx$1r
vMT<Lspa&@d50iDk?wRby2(Iro||nTOJm79VQp`}T?xGupdO|Odz@5BEl0+X?uOH?zQ~8$Tg~*=h5f_c@ER@HENGzd>eWUwq@qdX
jyr#)gvb4a-g1mYCBd*?E#NO1L+syRxG{ih7P;H#Jh7%7PUt>xV7H3F47cv>k`}W67~nz-^GW56H7?(87$vVFsloaQJd&=|5#trq
kHnd0ST=Li53!qZUNb~jUWktQa8=m=lRq$~X@eY9AkJe3+Zlk6w)CtGurGO;yONp8!<v09vlIyp+K^i5b_P;&n!J=|F_NDKAI4Uw
^t7!u5i@A!awA>%#EK6pG0p@0L#%V$Njp73CnwOGRKLIn=M<y7%|-9r7*VGmv3R#ATBJ1~gob<Su&HCcrcJ;3wqm7CZebrf7J5xd
^HUIeUvF3yib9MbtUVD|qXc2JtZ&#Z89VeX8e4sUkM`Xp$?&7Q>sr#|O5>GiidklY1v%;)R~_E-O$!hhfbT=;cL{8wTSqfWp?99m
t}Lx{SNNQY*#QhDGEKN^dWwvAtk^$R#-#U;xka-8ScCK6fyN<6Rf3MM!B;rN@YCgD2}7RtwF?U)u=B<c{6&crQqTDE9E6#5$r0I)
G}O3L7R~yNcRnY*)>9j)nkx@Hkn$p4vLx5w9lV?mGr|aJ|A6{nu@C3;EV3wxo~<Z+p3TG0b@<xM6gY-1{Pu^awha5#)lT^7#o@So
0W3ln88j0$z0uiz)3wi2GJggxd4xHB2We;SS|-V#Gxdrbn4Z?Fy~7I<3r-V2ZH*=5mD}cCZh&^g+|kzNuYB~%&1*jzVzma0nveGa
kGZQ3?@L@YdotedKMS^PN>)l#Y%P1<h)T>T#jGEM^@ax_1XEW@{KN@rMgVrwc^Ngb`1vo(B*>!?6TV(yF^cpkTvuqXjie1RbQ+VS
j6Fo?9xrqG$)cG6WTte>CcfjkMn6dw_Lf_vq0kATxzDLb6V^)7DneV3oCPe+8AC@dMteXq9AzPx%C3&ECKy`+ZpWs1747x_3TUuQ
-F?JNGk{D#uO)*}Q82oDIU>`ZR-85-K0mK6`z(G<rIER^iKJ>-CdQk8U6B9_U#$rRro|g4sw`nHsKW~*jh5CrIKx&J=72bnO(Hzy
U}9WfOY4>;30cmP*W~^E>CN2H6n6UPsrXLO3zswDsuSqM<<x0kzrzlJIaH#jGHNdnbd5PI%seiucBe$+h4t>UckM^}N{oOfUPo@0
?br>!`37Kd#l(&Od`tMS`iPub%lBWqFVdmXCu<Bs6b|P;pNqJ;7+fpEAOu_(gW>&bzK?XDg;&yn!Gz;IID>``^kZ%0$59N^2N2y>
LbP|Q^=@YlqjKYT+R^7p=zH~T{V3g+W;Tb-+1#p!Y_7JV702X}cf;^}pO9P>_6JB6TPs<dz~3$9f`#h$a8l6&t>6cP!zz(9G|mA|
yu-_mh~a)$mC>)C`ht{8AW^~s5SDSh9f^Sy(c7Lz50p&wT^UBawolMnpkzvf6U2eR3OHh~UjXG-&En0GA=?ZAsEMz|Jv{HDLJ_G<
QC_opQ$VH?V;AT(exN(i6_YEk-%*sU7K!No$=t5*j`r>RYzzTUi^N-5@(J1BzxA5q%Vb6*`ygYr6VY~0O4EGVjpDN|Sq{m3z&9%e
=m4B5Q&F3G>c?yYTOYVZI;RE(k@Z1wPXe@rfyy!T@rdX$#_)TqVy$BfD7B4UJ0M0cvH*=6wEsS(K3C7(wvUM%2JI|4OY;RL9PMF}
<*wp0nQVHBw$CF%T_?{acwIkNdN3c>c2K<Vti!-J-ND3SP?U>4#}}%rLdOqDfmEt)s=Fnhzr;jtEn75q3fAVD0SA92kxCrV^@anZ
utBQj*QuOJeRx)q3up#U!R=w+Y<pYAhW$qn@8-N|O5#{RBJ1Q(eYooqE=;{bK!3Ot4r|u|$JY?it`PZE!p|5_7|Gf$#NWCA$47`M
vDwjIXF{~vW~1+1DmlHqoU;&CIdldss`LWZoJc11;jtp&q1b(<d09gTaRlrKz`F`QCDcriB1og`)hO~^nGWcFWplI)=Un`VYVcVS
4>{FBZnTN#@Qvn<k;{yaJ9nS^Hg-f&yD&e<GGpcw&w%ptEJWwGN6_NjNxb=tTR2|Ep$ldgf#4RDwW>FR1l@TRaxl!f3W+Qj0!(`7
dY{c<;pY-*25}w>{-#Ov`RKYC^euTtBIjaD1uWd$$^Geqy*{S6y&tdz9JQg?ayzZR?aHp8qRXe){K2d0JHUrF?sFI>IULr@!6pc7
74x=5KR=^WT6``3eWaLHmq+MP3J}F(AJ5y9bxG*Tsx1a7hV~i_>hR;QzN?4!+7o$^Jor$DYB0%#*NTBa{rxMj>LNp{R&iEk0sM2&
D!ubIF|+xFnW(n)88I*OGv!#->5mGZR+JeX<gpTuYFnHm;R355n{?8=IzE2*`Z3a~9m5PBTF>g=i))-NS?bKm<M!X)864x8{SSYp
{Q0$m!P@g>{i>gDXA0-JcC956Oqb)-s|&A`B^04xyP%wX=OR~jaHpaJP3IdT9?RLP)puK_x7rG4U<ErfjRvH!GFol6Nl!?xXR4g>
H0ytFcPy!b0=sHYTmd0r58b+Knw&=8?(J5E^Mf(fR|BNQkDi7lHE2h9eVPvnIMyH{8q?T%(PcA@223J^bff0c=bH7i_ukZFDFY8x
H77C6Z5;pE`=<CtPXZB5i`awL1#-i*--~f`h*cO+VFx>5K-J=a!%MQ`W|#<HJr8EEUrK<2%0svYqND3DcFFF&)(!t5=-WKmKga`w
E8Img^mj1*Bv^kI9OhCF|33I;hWW~jvTe|P@V6?3g^t(CdnDjjJWP4Ky%o+UuRO20Wj+x%d3PGdo(|x6KyWNIh^4Y#xLZB=mr{)b
uO)ygN*S1kOLiSMsln?{0Z1*FY66;b%4yKsXzA)IWqhExEqL&)Ny+B!tXq)eWe#SZdP+4N)6I3gT5dp|3rYBD^PY!a%3xA{at{}}
ZJyDZ`h%z3&2r6_BGxZ3hV#S5Q&PE0RST{`>4*coxA<o3g>{w=5w0|4&gd=iwI`G|*-NG2`p6YSA5@8?Jg+K=sBvtD=qXg-nFHxH
2;%)oW5WoUXR0D>wdfnB>oIF}inJN?G0M<bPbE3y@f5XKKI4I-{pv@<`8$^sWw%heL^WqYJ}HPBd=|yd%7p-JB;IGczR}<L$wrK+
-CWQXn$xZEx>Zo<jOQ}Haupy3+9H-s-i*_=@B%~lX9cl<8w0Nlmhtkgy1leYpcwDR8+W|A@Y3BPB!exMz?DDh8dW*ax$I?2_`qK1
p+BMEVUC{XaNtbv?~wR|del1jQ?mLs^h!Pfk;kuGVkg#UHYGed#uYVV%DTQXcj!PWF)%X!N=PS5u89Y^5^;0#tzxH?`Qvu-okV>{
edKjwi1IzCq4@Ux1tbF24+t+48_)tauF>8s*rF6iwt&C)*<D6uOAYZGW9B5UfKedo?wn`zOi3@8Nf*H$M_7_W1O`LfqCO(+J)}+;
-ezL<pYL?%R6)6z^h&600err9m(eeeLe8Xd+UtktiYC)h6Jo}oTUw8Q!N?rEMkr@6S<hxd@Hl4o(6TtIo!?t}CI-7YmzZ?Fh4MIW
NO1Grxy^<aveckoH5stUvH1^p8>$b&!1w(#o&Y$>*M6y%blW&iiOIfgR-bJdXyaqvOqE=0UO(Dj@)RnSJ8HKn=3JzhJYrJilk;D3
xF9O_#_)@TCJ~3oUtzV8Z3ph4CpRy^szsYqL1(8qS>Nf7o16|}CgiTr)Y^mpi*E9aGf`+{Dm3!y{xn}G$A=HofZH7;RbR4Gydaa~
nAV57CFNZ$s(ofrbr6ZEB6)!#^v=dp)1fus<}3@|y~ed25$;`-E-Xj-&vkYU4jQf!bJ8`)w!VLAXfTD2Oz{jHLh`b_bOtj$maTGs
5y>9nUv1M3<nK2Zmc+@><f9n=d4f_5g6{6Z@Wjw83-IEnyEnn0J)5QmlKO`g{WK`7UzLvua$ONODEE^=DE41v72ck?%(S=?bcIU6
x;3J5xd7|spzFR9AU(2WLMXXwncc1Gm_I1~q`&3n9?TpavOIdUO&xCdesd9X)n_H7bs4|8+{@NZ$HP^cwI#;bBWYuKtgvoOBL3a4
n}5+_#3;%2$Qzk9g>EkVk@GL}pRj};N?7Z<mz@D)Wsnr9*sj4WF2rutDSo$oJHCynN&UP!6wD6rdTv`#bB+<?_r?W%|MNryPxcy{
9t)8U1XMb7|A-RToiF+Qj~u?#49s`szv_kpC8eqFkm%Yv2?3CcVG#AZ^UT6Y8QBZ73cw)6RXgTO(6ISuWWRWSW~=b);Q=|7v|sm?
HEL<jHnEihYrQfNixVId_ZL86z2%m*(WYKtwm;HtD=@WmD*>tkL(BdW&g~SC&^f$WOg!lc=T{vS(zsUjYn>ly$-?6n9smBj_%{JW
l7~9IX^!?iirg7nBW6CY!5%N<N_{lmUNePFo<k<gS2*ad9pI}qVfVn}J8j{)cy@`4OyuERIl7ia!iNoM;<{immm~M#Jat(?WHKOX
xud884Xd}x1DJS@VRg%_*R$8t!=jDx1&Q5EDK+bYoMs%(mWan@3XspYMe#@GJwwC^x&aAJIzccg0plhUNp9mF0|)C>>G-?wc%j~G
;B%q$IR^ItZuK*i6=DFu@P<Kil#+U$>b<kOXvDQa?|42G#??-o3~d{WHqCM0v;MGgka{)%jmwWn5vZY<By|S+GuZ(jP(yo)MX<)i
7uU|3o;8^x$}|#P$2nz7m7RJpYpY~4SQULVyZ=5RUsU|`N71qEyz$FPhd`holhO%?dfFM(&SCupj{{Sy+WK>i&^5K+d~Eb(2T{0q
poFkGeo;~B%nrfO^95YOWe%(1cJriSJ{c=LDf`z*tfgMu*va14w2>s&HpY!Sr#5XwGw$tE^zeMz(MpNslO4hC?P+na9IH3P)Y))2
Jjoh=yMGT{s4W`a_ktOCG~OuRwesDtgF=8w_fH^{cB^mScvlK$9p}!6*6_wU>Wr=gBrc9$AGdmWCbb=cPWhv>FBCIusWG8{MINR1
$dH(34><(x6mD76ba9kB$}O{s3Pg1Ta5PDyxzIssrIyLr+xGu%*)e-<$NIsmaq55Ku^f1c|4<+l)l#HX!X^^a*|&M9L#-^+cYIDQ
-97;`RsB3W4*)Y3Tu{=GwcM4cM87~hL>Y~|w!pLndM&<3J?~9nA4$AJ*Uwa7{f>YXj^}gl<p(M=UD?n&2nk*6&sC49L>@ED{&7;l
^TeH=-+u-*Jh~Hfb7&9Jv}LoVqu5=4%D6^3nGKHKc76}t5#Yxs-uP=TPnS!oAz`T)uoy3m+La(Vbu>0bdM}7U3FDU4yu{+@T?Sop
*_cg6v$&PF;6mJk+n4#2s<_`#B!filaqiPpUk=ucYoPi%j7v^b1sSB-tp=$(V&-59RUYuUU^LmZo5VJ}Y@Mwo1kgpWFQ2X!da*Qx
*+#$OBSDyBj^xr}8&_kyb6O(LTe8o&@P8Nh^iajwO@ifN16)7BmCitGq*;`Q_AF-O+Tik;Guu-XdO4e=pl=VVRR8_sc$$JcJ+S!I
5lzw?Waiw-=ZNTd7|+`T#ypyO`rfQi+Anqff?0x*$m3r(VQXvwNZKse(aj%Y1S3EB;GvD_|Isf)&Qk<6axMLVmdqIkyKvinRq0Bg
eB~n4M~wq%!F&ZHT$ByU#q&RC4vqwbad&xZysVi31A7t;p{aqMWK?a{{Xw8KydTB<gPF9?F(TJ<Mj5=<igiv}m#L9H<xLmn&w}sR
u9KW_11+injqW&#H~DJ45L*YB%Nx`5G-dV9RIJflsa9Z6uPLS|9d0)}ooc+iRO6O;Z#@uplqshQR-#VY?8`Jy+ah|#nx7wO@*!(<
5g#A9=dhx%Ihk3b4{c%d+TaTlQL)KLAU1yWReCMpXCQ$m21V9jd8F%`x;Hey(A$z1dtUVFO|eNRxvbzM3MvR03qxk1gmt%NCZ_oD
k|bj5R4Oe}^%4nnppWxC02&p90DpeB+6n<*F<ppqYs;h<7BNGYsM<LW;Hh-nBBmpC^ArEp-QIfg&?6xE*s*Aub0Q7gBQL{F&q31N
KthH*HjMQq%xg^W-GJZdple6>;SF;z#F|cx<HDdL$quN?sgoBaM$SvUZ0wdA86BV*7mR?uXfcKZRCs%RoUUl}e>N3H4n~$I#dzaG
i8xPJ#8KHeRKi>$Dhf97U;ksG@0P#L@3Ft>)f(4RKFnI969)q28XA5XJdeNIg1`5VQi{saTHopp@s3-vz@0HKfYGlXbKt%qzA<KU
vjbM&WY7IfJHxhVQNM)DkLpjn5?sMT`D>HSMgE<K+ROxb7^pe;y8!^(6K<{W<_TT$HF4m8%OOU6w=QC!m2Bse8lrVp*QUm8@@rh9
YN%8-T}sR+I+_Jb3)G%lh`ku0^boUXFP?*f4eXOZ@N=5Io*t<!0NmI(%x@QYy`RqJv)8_5i8Y8Cio4AVANqPlhc>Cg1RS}+#$^vD
*!eVT{Nkst$ZxX+nLDeQJU?20n-Uf`>k*<T2otU`^<4r?l>+Cu8wWPQ7SRlQEQEREwE(WtDzn6*3jtTAme801%wr@ztz3e1qE~nu
7nrqF=Bd`_XR_>jlAz3;KHCaAWxv1_ry|e+dmLW2pS*IYyd%<Lf-0}(kxO{?rrZUfdiVddEp7{Fq3!EWzAwhDhlW@LIn;{J#<{HK
@kk9rhRxVpP!7Zg80RfD0oq0v2jWnaN--8NZ?^hSTw+$*-s?K7Khc&H*UMeS?sZN8TY`-`vm%DV9a9HEBZ=!46FMg>CFGf9zmY#E
rV^3Y*bkLtZt@G(x^jG0%Fa!h6rrM$JSu1^-tr-)<(~)zV<hA8&HS$VQ?7|{-YSr_{|Vtq3Ph6-wNr~ygR2>-SS+wXtcuV+G6SWz
RFBm{>*|Kav^r423xx=OT&E)p0T>q{_<!hB9Lbzz#3uaM1kJSz$nb2rgEs22%MRsBxKPtTT?FeY^5f)z_I#JbQx_Ni`h97Rd`Qw@
JU(3_htn7?!@dYfq(a1utOqn)-50meb~$Z@V<cf#sUQaj=k0|!|Eb0>+lKQj%nK;Eflv-8FUa9@wt5xFtvV|&H82eIhGMk$gqydg
4(yCv|KMB|>e4T<?Nn;1m@E?Ko1o_Lehm`k8LdSDbpNA9Sw^7|{;KS?2U>!y1KfDF<^F0^t2MMi!eIP6&n~b!%5RN(QT6YSQc_yG
K`Pmxh(Uq@NNdk8LUWOgDMqU2gF_ldk8pV`Z3PVqCr+-;gM5b5DFu^x%s;a)_j;_@M#J(=nBH_d3E@7tIYUYmc9`jxYWxLU{|oB5
fc#^c7Z?)={d(|%AQ?P+u2ty~e7M}wR;PGRFRR&vIM&6P-d1<?uMlU(ehT$fJ2}+5>ych4c}AUopHPS6GNCbguXVf3c-?b3=*F+B
G7H8v^NXAAHXC#xg2LJMU#yTfC}xmJSb!*axJ|;^D6-Yo--jGC(TO>lCD5om!T<j;?Z<kG_AjQ@!^efOz4piL2_sp-ZVE8JmeC+S
%ZN<^@x1{sZcOaa98&b3?E3#g`GZ5En1Q`OU=&80!m50SWbJ;8kG<d#*k@;)pdH8iLLme8#!?z%{r*ESL!rg4X`{$V^2nX!#YJ=T
IPY>3!sx)sRZx7szsb>!T8SsSg@yX7j8U??ZUNtkNXbA3xqhBabnfoWbbXH2^0(^wzWBZ_TA1Y}{t$`2hL#&e2N(XfaB-79rbC<Z
8phUC<U-0H9Ovopb<#x!sCtVdjO{~XQ*%e$TCZoE9S;YW%VmYW20_-3S#Oa<5u)Yqx>b#t{rMOb+M`I3*^h@jLiTT{xekAk98qE&
2PcCtZL08}EX9DCy^qJ$8H0Jc<T#!OyJUzVJNi2`_}!8Lg*ewjwXecr<4xHn@9|yooD027EfMmyIF&>4^$MIah*OU*SYYxK!e&1c
sQ1e4Y0hXW7X1<~@>#dK!ilBl$`<NPrfs2iWI3CjtNkwP?@K<g3IPFt=dFWDt>Zh1T8}YmVVmw=JYp#g+F3aY6Mw(V22dFcqosC~
JniB?uLzm0%B1iSY}|lhFOeVNj^!BrqDVaQ6%vq-98bl!r`#OvfUU=9k$uaHi$+0E52#j|@^$N1Xt8rr<oCd01qwHfSflP8;{yhE
QuD1}BicwLJ9Mn6%NdtH_W=0fbQV&2qE_32AIZQO(J=WL@nuu%V=^zymwCaU7zGG9pBCz_Ssf0+g3rkedNeeWPp+%xUeq~!+&ERU
#E>CQ0Zh{`419RvX`KneG=&~j5D!WMtxH1zr{)W;F~EDLokYEWp(?$+8=v}g*UY!<9G$97{@7kuaI9@t!8YqdX7o-t7sEAL&mg|L
y_ei2F;|Y(Ay0;F#r~1jjsIF42mmYIGZ#oFsWV_dOVSwx)4y@AB&g&PDVJ4&!P2Uw>fFqHKR(NQ>&j12-6J>#Q65QFX7a7-(rZFF
l%T2X9Ms<WMMME)G6LCkqRKffk^yaW`87S?-~l@p76!|QDW!d=chhKW_)#V3zRMaObmH54*keWX`tTd?a!3I~6m}aK$5`9tuf)-Y
tFESZz>h?S*+0-5IZh+01)gICHBA7j%T#LfB*C97h>(O5!%+iGRglfh*%z*(19D#EqVr0z{SMA=`-3(p(c&XZ3J4S0Y(;FPD;bY+
if;gVJN9h#Vuqu`t#;NH{`jlSkq@Zmgf3Ox25%{&;v|*iCs7TP<2f-=%_F$^#$EQ9&;`rQxX^?$5IT`>f-x*}`0}oHtmY~{I~ziF
S_w!yuT9_)F*ne1?53bK9U9G)Wme}QTYFOHtTy+Z7<vPDpW_2{s^7H&6pTSi&4C=Nf9+v)$&BV9tq7WgVu1#PzZ>ey_%lrUbi%ft
IZuM@Bj^m}4`xEV#PNkcoH1V6JVZ!dcUc6uQHaPDqbd+e#l)YsifnXkadI-4H(M?jX5M-i0TfO84hsM?AK5^fRACgJk>&h(0-nsI
i`=Ad2mb{m1CywT>Gc}XcEJtGfWn$0k{249x!?Mdy`3A8Eg*EC;q=koF?&_-rJJk~P2AU`<2f)z-?RK2{uvxTb%-WH%m)OMZz*Ly
QSXbw;UVZps6N)HQE6zXKiB}!&ZZK|dTPH-t~8MeU%D878x!yu6#7!-laLbom=lt%7U)T%z~643fl8DQ210{As?64%dIYID7~bsz
LvYT}s$h<4!XZ1ox{2_ky9byr7sd{S!){v!*#93sT;;*OU4)zIqCfb81}OH3Ag3|6uk~~KrB{%RF>abgsckaONH(;u{-KJzo@qtp
BQ5WvEa;?xnK+x*HFh5ux~LZ5lt|kKxWn=>H^>(opAcD=uFnDouJXWe0>p3}18$`in_Ihsz9^=&IAg?HTlEzdXctRvNJXh^*;=8k
dUynpR87a%V?S<5B{B52gPn~Ge0(I|)e5eJliEi33t1=OtZjPimbKw|7++CG?c0ITO(dOS_<~OJqz=oAn=3c;)Y|0Qit*To=EUZD
-^8E0d=Y+Rf^5WF!R|7xAe)CL)DEG#hA96V$SiqD7eJK@Lcw2^0S)E~EU&Qv?Fiat7c)K|rFK9DrfW`4<f`8P`urQ28im>;^rdG7
Ua%J~ZngLGJJkVgf)Ko3I8wjb%?ZpsVlKx}AP$AIe&(GfYbQ$u17B$Y`0dRaCZP;K?_|fW&EB`qP19pyWHdQ|8@*<e_%B+pVD`uU
fkCi$9*YIGwf?Z!I~HEnXPlixPPSNalEI)gof`+{SJbOE6`WVINhE%ONS|=7uf;jN4kNNHK@lS-kV|lRb0+wRziK>E=H5_tj*a>o
@z`Ze#nq)9SsycjAH0frF*p|fKB}qV7qcSdziT<X_W-k)J@<@Xf=^{Px&XuNI4!cLItYBmsLfn!Xd)T;h8Ajme(^dEN>W5s2uLs5
oh7nbuLM~7P6tPA1iH7^!9lAPR^~i41QJJpQqnnWFZBRpP^iEDp;Vgy?5msTd#lk(77dAvfSgh|fs(#?gB9Vi)GJ>2i<;()<|O)G
DvZU&5G`&80_mGFhmh)F5aucrZQSIkRsmJWQ~CL&+L0#1eT<6QzwF6*oOisJBKH%=_o~|LM|o&f>I%b|^M{3+o!p8-0<#1D&ADIF
_h;<}H&SoxV=+<vth>ibYZ+qCf$@@Tq!A4rV98?<KvehCqm|vr+~%e7k-s9nLAA0XI4ip$O*#qgt*!NYBAc&+L<>%E)M{KDy{PR>
o}JRG_TxL^9mjA4)EhY=N3Ia5u0eMixe6M#N9p93rBzMVZ!KEu?(~xu%#CnSxK3|O!VQ(&|9T1$(t`r!uU<|jDGlilr6v2S&bMaj
T+Lc0GCH-Fuvjt16d0{nF_7O@<G_12_{YFI3Bz&~dX;B|)<4HA^!kP0tMG4H<Th9YrO`6gYoP<m!ZB`T#F@CWMXKL$3aZ=?8>Iq3
R4GZH*x#1FWcw;O-K+uscOeuhJ%ItPUF^A7B8PVeq<Os|3v^%|;k6(pr8rS=S$Eg$vAWNtQLWP<140P7_%myOvCVriW;bM4pByPP
4>$q{J#SqeR)zrvZfaCe@0ZH|JO{*qJYdQVs4JjU4&aKZ>itZ*LrC5F!gJjzq>y_Q2Ib_;&9$40QI0k|dFv;%+WD-R#I*mXxc;`5
G0|44zCcxH^jGuU1m2)l?{Nt}i#SQlAytdkTtYsna*V<gk5vL0NlF@yru#g3Io7kg!B1xxlUJ_~Q@o5rF@FUmjfd2%A0bgn?#Db>
Mlr^Q7jBRI6cW)&6J%Z-^l-|k3)K-p==Yt{Z!HpUDhv_uzbhDWshG%c3AHL?Kwzpk1&a&0&e<h(;*G0fXeIDSG^Yg(K+1+{NH!_Z
3$^O@ra$pdJ7ZH9%qz=7RZY0&;Q0N)wmiUV)2#X$9#;*z5C{pD)RmLvFQo>Of^?v`cw<@jDw42VetFaL-0v?}?=OV_*-ezzVRQ^f
#%#@Y`zG@N>nR)rkY&>9kFs8=x<s+}>X{gtHhBHu-Qr|B$foV&8$o0VYRo{XMb&D2wCLlc8>t~dcORWS6-VoMNb*JN03Hc!iDN$z
^<l!O|3tw2!`33mjJ=fz-yO>c3yNUZ6Fn=B*4SZJH=G0;u$=a`jlOy8yxa=~Gq~c8@Jbk1erCr}KPJm5Jz?iL|AmkK%i9vx@>zqh
nx^xF>3k0rC97B^NG5Y&&Dmj(AbzmegSL;X`Cib}XKgIui&${iKoM&mqkp_@Hp4G!hKpK$ncX7b`8GSBp)Z6m`uvH*FM@*s@U*+_
e4;2^{c+?hLk4n$_67)|vjKv7KY-f2Y2=k5s5K5Fn^u~;7YKX4w%nmY+yg#8%>ihl15+?lVvToM$#&Bba_&{GU+5J8MD%L{`dtXD
SZ3ppk*TnklDEMqb1A>l{#6&Y%e*at`U#28B&T4+<Pd-kfFysbKhG8fGc7rF&0p_Eya}QeOJp*WsU}$-cNN=p)0-iE;RTlybH=Rv
=#FGh7I3D$bhHz7P7Hk)t{~|u`Ae-$4;_fcAfQxdaobvAnbpSKC|#Up?Zmemht>`9$P_|QPR1-wv<Bx;H@b63P^=%~sm_Q#7P##&
?fEN8OANj#PUfaAooVjTPIQk)t*hMNhbF-<Aj`oKroqI0x`wn@@@%X#RWoU_9jzcxCJ>e|_D#R?gJhi4L$BY-v9~Tugg&{N=PEv}
cue|ZN*31+tNr@j>{(3^7gWEqb!p{m!P!hX3l<d%HKG{NtIkxO!J}8amp!kHWw4gQSu_>Hfn=Np#y*DmxurS*x|D5iVr|?Cbr!yU
TGTI4Z_XV%S^b@GHE{Y6s14(1++iWHtCnTLE-TCi>X*tcJcT*TH7(LUGECtYPgUd_BXplO>?TqzGBiOpr@0)tN+&lFB@@})!TBqu
>E-{E+v)!vC_EOi1CJ!A7*;oEelTiqEIDJb_%wA#tP(aNr??LrH?Egh%MIcq)dTe!UYy$+Hd?3&&^TAiq|AbGOgQ+)6qnOhtjd!Q
^(P~;*ngh{<PB{sG2x1nWLSa@Hb!);x0id+s_i5!C#OlO^;{tqeb_pbF;}^6CFH9NTkvNZ{YBT@LTi3%F=*}<xL)P~JU;uDwEsvf
2Cjo5R=dDR$n+A&p3ZaB0l$iF-sD~|bU$fNXzEV@8=j9o6TA+KTOp}CAnlE0r%@zSmjX;jBoVc4vL85}g%4kEHzv)`I8|78vgalf
R%+L;fMyHyOFOlUe}q;RxgR=i=kZy-gGwR@GUHGZB)I<OqQ3QC4vLv@c{dMY?IHqGmS2=9><SeJbd+Ow7wg+1>zZG#vnxlh2G2QT
tRz(Y8ZYZrrsTvYxXoP-m>SSz-Y9DjgtY$ZpjF1IN7eFCMM2fEY=T0Xg}Ip|55u}%Qcn6d&a-XV3s`KH=T6#_qmQIy@Ffv3b{lyi
L`Sg+-nXVkA8@M6Lok=sk4-g_zm^|l0R3pWVc%``<Si2X2EAI;M5RV9IXTZ0T(03&*zc~pwd?9An33o+r=~Dq7PBo=98+}?xkSYk
ZG-wmJZ$5aP3!qZ;$*`0&=$3;oH*wGCd+ZLMRv5plJLw8&FwAyLJoH5*4YpCHqZY_1P3v6iN&gC=4br(X&!=$eMt8as(n<lC|tRr
o(u!ZIrDLnMq;~af6e)tzh3$hM;a&^-zv|t5{NY6+IH^t$fhL)9QGRQwT;|{EaWT`zXp+of0%l1jHIQ4K1h%o@cD&3veP&GH9aAD
ltNX&tCp^~WRZYw=V=Z9?9INar<`A4(%;D!+7Oap4#X?F!vPE!uQ`=w)6^OI7nXJHfPl7FC@-c?ZL1Wqums97geG}VgB$?pE%rpp
H5DPaWV#9T@2E`CbDEH@zBl8L3qsbM`QvW50zIgZW8OHcoPa?!4o1fT<L#V94S}OcH$=n>AHJ<iw`yCs>}k)sdUWFJTxfFCvT<8d
fTZJIqe_uBpIINRfr+_?3lbM7I(6i1AijyQEPubvZVE241CU#50Vb<3F#L!Byh*1LqM?B_D*gaz2gmiyvaq!=^I8kem1gcp12V7V
9sds4Z{3|dX@OP`5f_|F0(wx}Sb>xIcWNb1kx&tZ|5{HJoREesASjX%$2!;Wd>b6E?L~d&%Uah!H<13ptfVU0Kfd`I6CUXjU6_5(
=6Bc+fViMqU}*N4<=n#mDwX7E3aNG*hF&?if+2-So|5{?tBzhr*9urssP;T`(xmuX6td`Qw}dt>B^Nx@7p#%*!)jt!v9p2>YJq+t
<s>p7vMBXPNZsB`lPhv%@-U^mx4@{~G<S4J#!IABdypiDK-6jKVvhqf1g0ntIdK*{TeZkz(_K5S9(#_9<LmcEqHh5IttIF2oAfiX
C-Tls8!a6EZn`}|1%MaGqKxGW$2piG;evef`<-j1<XFYUS88+*G&%Mh`k<J2l3wP3onEU{CCiY>)!m|wX-p$Y9Pl?NH*|>5+u_6N
-jB?tu~264^$Y6z*I^uQekTBD9`BKXV~{-tQeOGS{!53ULs&A!PqZ!VK^5t0YI&F0<{F&is=nD=VDZprWu1SX#9!Oeaz3ZumBFdF
&UY$S6%OE<G}*j*>4klsS1Mg8Wwt{5@MQc*pP=G8&$~Gl?>E~{OE85J``#cTtW`ut@>gFLuX6Gk{XzR|BU^Mm4YZ4x$mz61Gv!Jo
G&&e%_Z9kR0NRby!vEdx9Jm>ipo2Mw)zz}9`5koqengBs<<sm=??$<Y%NoS$Mr^eW{Svt`oPBO*+#;qq`f@-$lbk@3w+h>|avL(<
+#0rw8zCZd`r!<`3=6O6q`c@P0i9ynR}Qu7K$ID>v&NSb4YFogV#=}1m;*-WoOPtQZo?IEt@H&r!Zh&TEK6%)PYUuBXz-x=HvxUC
7v^c1?&Mv!#X{2aiYND$5x%uF8b$>=1NgK%%n&%j(p4)|h7;>F0#T|qi;M%gP?G12CPx8XR6QP}la;0cj(GvCkM{Q2ST|wLb_v|8
hL+0ByD0)ec-t*?U6pC#DU_Yb)+iXUs{XGdkZph&jaZuv=tJ8(bI0Mk@=M2x7YaLK0oAZE-!x?m1m(m}0i>IaA{x<~c{z;$d9gws
mY<?Aj(1f}uoJTAa($?Zk_5GofzT+)&`>tI^q`2jpu{OwMEM#QSPaiU^eJevsJ%Ijt}}R&J@%TI6{GHTEnk4JQutx3Hm2T^7W%y+
jZp7!yO~B>dVl2_<D-?}7$z>ug(U_W+9og;wPl8}6*+|zOS5G*2o>z>7JlwG+7~+J|BDqPl}0HJ*!L2R03Z)_JG|AS|2@TfFdmEu
7wA2CAMdUIs}fEo88plMmuFk$J`fEcY%q{D2I!NB=aBB#qYmAOq?>wnTbQ{vo8W*PnqDSVD#c22>GQyee3rSZZ*d9V#CtT|3%s1P
LXv;m!-x9VmCj(2&s#67?77*T49r0OB;`ee+e0ATuOnGyMHgI7D=tvnp<I`nM>D@7x`kg(zDtcP)cp{?YMk^`7!^TiEejYScjmo1
bZX=Sww8)A_7u(!2{f|u$gx-~65}u)I{j+6ZUUoO>2^^|hQ>Tv!h^md$Xa+%&!_syImo1C^FQ^M0vx^U%g{1p{|ke>5y4rG$z|H#
uV)@)F4EeH)%zN5LR!KFq3<^V8h{J)H{`dLZ?`N~O+F~Mc3`y9rwg+mZPGb_Cxs3uJ<VnuBYa}z&d?=y)_r7~5I0X5m%NMZbiU=H
-)Duc5X`il1BiNgSh;ISXTuAUu^}cYo`VvI)w`_2`??6l=<=eH>-77g?K#s>gH3dqZP=KL2<&s(*yJV&Y2Th8r)(I2hE^pR2GByY
(L>l-{>EDK|BdmVUANVPa%_P)!iL@1KB0S`5EP^komD@9DKQyW@`r|wmv4hydVJ){d&j7C*HqA7ckxr7$IWy@2|pzgn#lZ^1vE=F
J}NKcM;}Ge<HlyaMrD^~uXh<LK;7m<`6cp+;R?6MUtmFitDTT_(DOxRFjy(tKe#Um#uH0BY&a~~R9X9p|G69ZtUrpxgu)=g&&%{E
-K#D$ASWd>$#!EJuEQkXKd=<R13UB~GTsCdp4#@=>aA&nWJC0)@bn@+aq2w{AS*s%zl)=w?#@{qr9g*muW1s{F8bPvDW|p2jiFgP
v9ep7AGU)aph;w>h?&wLr^x%WAMVcw{MYvWP`9*yF6eXidM;f%m>!d(+p1Q1Dq7q1EvIeN3e|uYHQRzj)I-ul4#|V91iTQaVGp?<
iFu2XU(z7lHj+cHE;FsEv}JKNZM8i-JScVx&fJQ@*)lhU9Il~{(zLU0?xRzUiSuJA4i_on&20$QMh46d+&p6X!>YQt4^bChq;^$o
_PpXl;sf4WcM-$6NWr~2d~f1`wq2Q(i3>TZ4JJu4>4dOBxNXDoz#rePNJjDgou!Q!Boo9wF70|dROelfKdW<pCp1;mQbXV#ehn-k
nH+{#_he<sSYhy#yqyF|W2EYUKULs1p&721#JbGE2xKRf`!{Bl=pBBRfBIydd0bkjHPQ}63#$<(XBXh*J9ZLkfNsZX*ZAygH^67`
T>+ixBPC)?*q?yZVV_bh#r=Wue2Puj9gV4-S`ej7sY=EadK4gKdX}+%*z?Z>q1W7mVbLjH5Q`{yN#t>6kyjDdcdfV3&Lxx7cpbcl
*hv`O7<PO5xUhSdv*5q2aF9#HiJ5%k(ygmKnlRd_^PI3<N%EX`>QB)@k)?ia4g{y^wsaG&NQVh^s>2|>y&*OJb!*>rKKQ;!>FdIy
tht^@Kdx{xkt`w=6Mh@`*x6wiNo}<i#E(>XVx@YeKnPl;sYjaZV*1tyxdXK5z&+7cAB@>K@$f`84_lL^EY*Cys5cnKMsS<Y)Aq66
)l#lxyvFl^kmPQ}o2PVGY?_M$@sLDCii+I2qd3b;K!vs^b8*l|iB`GL+vw6G^lge5h0v#>@Y)0X*qbQ#2?oLkq{4d;+r`4>8;Mdw
O}i$d^VRA2Qc8p3mKJ9{@%AFCWpYgodVo+@IsoPF_k&r&BL@LQD-;KxdP`iU!BdZ?5iiXC5^)|$E_`{&r$@)U{BupVo6@+#oTOf`
sD3m~Xr|Mj2US3AEH=667U`|S%hR&pZ;Yv1aANT(me6J_X~{8q%e!C@P*c`3Z2gMJb&#fVzpJc_+hI0=Pz{M&5`}$$`q@378});u
$<Ccfq1ceEmu&5zFzcQ~;u+ZL`^)07R?S(lg8!%xg{Vq8#P_#_BRa$=51l`Bx3FpAw$3dQj3_VvTiDW6YAZ`LiM0>V`KB!W_Kiq0
T`ojrno8*4Mzv&n7LGE%Q`S$=&@7vPg_e*IWmLwX_h;dlP0WDZ{443IXh`Ynw(f>syCB8Y<;gt0(*n|8HrlS-ez~b|smR9D@6XGi
-4%)SV67GnQA_Au)+1ZR&jR<ZUt_@g>5$ej1*-6h*^8@(j{C0W`KoF=%MQnJ&d!x5C$ItDTcpCEu90$0s9=bd*HzU_p`F~BLojRR
4L2>x>?|)d{C7Ibc<kuKNf!_pqB37cyf%#g7mToem6#1>Uoo(f)m3us{sMp>aO0(mKu{qhkIUeb0cIiL)M`Z(pGcIuBE&=;paAKk
3Ghl2g^0|jHcT`d^A3puJ=8z^$m#6PIe%0fEkE5Ng&^dNXE*0;$Cqp*#aVeC>?Rs~Hu(`QGV#CjnWY1}@tkg=oPnF0i6Is{Ua;be
vI#EmZy+t+yh~8raaWcKs}y&Mg}C0z)3$JPAvCVj+SK}`_^LA*J90ms)B_JVh6b_1vD=aM<H*F;m2Rf)@c>FR=AURsO8nlX*}h|0
H$^j#cPPnBw_jP^w8bg6nwwOguKPCDD)uM5uCMVRwk7=spCS|YG-q=^2Hb_NK!q-Zp`-5gU&!J#)nL2`D?Q=}*&k23;(wz;y%T#F
zJbQydF}}{wNY7m-d`UdT+>l{8vq@<Q|g#4vO-Rjj-JcJ2ru3N*{NUD)R%d(Y3k~-2*1lm7ux|kepdtfxGbCn1qn92fzVkx6-1mv
GP!sNWdR#%6VxjTd?u%q-$5lEj_2TZ^z6wP<{*EpqbiqEJ~%{AB*9QlCy5%80DRLz67tuj0W-o9jgN(&KWu{@fqKlz2M;*;;SPvv
E5(pT69DJZ{Iy?gS}Y-<CH=Xzn%02c(k?7!DvK6HIr2RowwmS5R-i}ziw(1F3^nBVt91ldp>yoCdu37SCbjF3xxpuM&5yCQ5UgO#
EeK&(T8kb4!dG6y^MC}1PQ_v;xvKBiuW_fZHso{z3gl*AG~S&e_G#YxK_`1{7p8#S#<r@3b8tH`499-|O}h`~Qq|WJdqz9|=q5}#
LUb%YnR36s9K0`={Hq-fnx1&4Zu>16BZdtYz%yux4^~*T4L-*Eequouwl2V<JE@Vc!%ufU1dpXzFjyH@h$pHOy^5nPBsnzRn-~AE
4Ld-3nXc8cSzJLK%txj#H6je0Vc}-(wbj|(z~j<4V$tvxql^F2ZgG)$qyX`H$c4i$U0f~90qmat?O5I8@-w!lJi8k60#J@}<=h^z
IQlcn)f@&b;sCWb#?ef3mV^cDzHYvzR~)w4NN>15dH_+oJo;$ippVJt%!mM+z*+T?xyDTVa1Wi{tS+I3-9h|E$ibMeBl6}GE4X1+
=1%Jm#l(CdyQ7=$czU>t6DZ}Z^owTgf<Z7K`3WzaR7y-!*?X`7$O7aTu`lNoe#PIj^5$f~;_OXYzV`gA6cAatoxro(eg2Ai;g%4X
aTw%MWM=@oXB@7`T)HNu42eSB7sd)5C>zvp&l-aT5fXB2rRMf_n%&P~Q$6Epi`vf69e%8%@p0U-@FtI&(2K7R^O7iG|HazW3_82+
P*^w>c{l=dNDg{Sqp5hqnUCR1?UXF<*Oxav1+Lzg<7fP(XCr?wKiG+B+EvNt9fY^K#h9zga8^O$zjyFS9J>ox#%VDyE1=nskaTQF
2s=nt7&NI|HDlCy+nu1*1udOeQE!8td1k!*Nt+~~5p-onFNlHBn`0#<V_m+UAw)h^rO?JST1^XmtaI4~pyeboHVJc)z}6;eqS(QG
lrI%!1t%P`t|(9)s!t)`_(s(Wi{o8bL8)Woc`jLN5Qy_NQ!;GVnD~qujrrHgO+jwt0cg}*`1ws>c72bUD4PIKK*+X79_yU)sWHx5
8%$FHP-88DCW`CPoV9~FUyG=Jr4qWG&Q!82H&RgSgH@i{eb#Ag%{uVU@VtLCo#L6FN*NQiZUhjGBX%7VgVf{yd&Cepw|#AH?wQ{c
q05@zfUGj9Ftwv3brmp8acEx|6AOhZ6F%v^nS~r6E>1&2H6&J^zIsd)agRjr#%X{G_T#0Hp(RpN^j{-URP1hB_560KmN+_KENiy;
o(jIS7p8!dY?qvbe6w#N;veNHL|$Q-tH=R-z9FX-h}S%SoJGlM*xw*meNac+q%5#i)U(Geq=`kv=*Vr9fT<VVm)jQ@DBLK8{Umz2
OZRJROIJHZ)hf?)M;(DR@1?f@b2J=)h$o}lh#+|z+K$s5{4HMExr}TFl0P?6REKh0V@O-R$d1CoD2Bz!!Ra(QI!O>+%VyZ)JtE$_
X(*waptD6U3+G-Ay-Jl{Q;6fF=dWqWW$3^gXUV$|h^$sbS4!es2ZpG0x8y`st0>CP64h;vzMz%xxj*Lk5f(OwIq6|McnfO3gP<ZF
Aq2}7RKF+dRsar7fCc2FZ^?lS)JD+9od-2_H+~+1h+sDZUbL=3Y<jg4_0jfCi;<PfJ5z-Se>rIRchHY2q4&Rox#r7jY}2q~mj)5}
E~Y&vjgaUg)cDu>>>LnCxow$O>b0_Kc<YTdx+Mi{CNlD?D0f=vrh7k7VeR-jEJ>6@5`n`&c@Ff>tgRmUA#zNGtF-IUfOBu25Oy6Y
u|!f$39uV*Fxzubq8dOmOmTWl{iSZb8bm)fm)^|Tb4i7L+sk7Ar`jYX9MqX(_@lD?Iryr~z&ih2hqT}uzjfKMe~3d3^pY~&HeWAn
&9|V#%3=B6bK4D6>#)&A)~f15^8u#wkr#APoH`*HA7$$bW1{pJLL*q$8rLN}cz5X=mdks!D1%g)boBa{kT?xm#v0mUi_-0CV3!v>
S#J&$kGa)1a+&k1j0=TZTZ=@s_Pk(!pk-p#RLdwj=4$>T7$3C<K1De|_}P79HPwL5xhfBc)jdX~)VkvYWiJgSKYpE+-XjkA{*X;W
B*{%qxxSKY25AoZ<=j|)V;1f20T-8N(0&p)zGB;t>s@{%N4_gCJddA_0)bbw3Q_MAv6s|@#AB30g!Jl`jT8ZY42fy3wUv8JRbS4D
FR#{!q5GcAyZ#0!3uS2*GI}+?e|`jw8IOy^z}N!1QMl8Kl!IVZ@I!SlR+WXfFu<AtWX(pd16lIC7{O?9MIv}v9WLR&cMi>*^n$Vj
S~%8gyHSCJEQn~6$@%h0^jN>c9uKOur=y62Hz{=aIc_Gm``FRZuB*`rBu<D3?T$<*ykcR<xi-v}BiAyRzKM7H)b;*%WW2>vkugaU
3pb;LDQ_ZbUaV`Ic%w^M*vX^p6WK`lOh@azHX`BI*Pv8;_(6{2sJq7>Kxq96bV-Xo<oRcTIih17WvmoW08}N6&(mwMBl`TxHsv-0
soT|h>aWuSvi7>QT1*x35Ui>7#8R=G3VY+p(0JN?$Sn_1JvW<mPd;)yu*uppv5@mMo@6wU)Vk@?^;94W+R+91wCu-bY=2*5Z(rn`
<Vmu?Cg-qt7bBK)vWuK#yp%(ZR3(or3@|P(WUaF5pMOlAc(q<AZsZPJC^j>Y;-@;@D%3I*3#oH7diV$Fs%tR$0q4k#<j~hdAkSi#
o6qnpiWG<FrZL5<!53_Qr-SM}CA=j!J|xi7X)(aZh-)wLba+A3Lo5Lt{;_HA;7hIHrvxhdxtxphd1v;chn;Zkx&4gGvc#7t38yRO
qUhj176OgKh=i2_3f9~3eAZFMrGS0&{Sc0Ie-c-(Z6BP0<-JwFARS9rp$Bm(jtMf*kdH6ovW|PV&yA*-ubG?*hMxIg<H*~?$&Zjb
;sQP`)a}A7@p7F|=GL+tG67&<6gFqj_?lDo0s4)UawJV;GW`7rg=9keXwu{HYxJH2`SQCydzX~6NA=exk$i^I*)*0$=fthu^?Jcv
;)_L2;{LbeJT0(*btjQ^7pH6zHgva#U=POII5<`AW<0ds+3<0s^<^HsynVN~2knG`z1`@iQ*r4C?I_JUf%+j@%*$+v*SaFev9L(N
$#$Ciia}iC*I)Af^4{W7y@4P1qOLCf+oT%xD6+)Tp%z1xlOvK-XB3&>oJZbiMES@K`*tAAPaxcYNe&V(mN*oD_%X-zDz<Wd+~}tH
7=w(mWl15pn1+#Xl=os`h&FN2qQV2kZketP>iYW6h_R)Z=|0YJ)vlUmMMejS_B}K#03Ap?7IyZ4(or^S5J3RS=zY0JpzWEunWeP}
2j<FUBq01@(3W@11HL#+59cuxM$$*D+YmZ|EJTf2{Yxo_=Kw^0Jj+Caq;7?x1T;930tj|M{4;SvP?J~@NaSWKp_in^<R7cyYi+s3
?3H$OnjzJIsP<yj2Q7%SKc<f>;Y3}yX=|mU9lcLE&Em2$43V>s19+8X4BJx1yeE&XC2%NqLh?jo>~LLaso}aZOsac-Azkldz$2=G
sM%<su7_ol{Q$}&sWn}f+oI2D19&tSP^Qf9C&!q|e=$(TKG^KL9DLlJ5o#tF!Hx<$68aS{JyUs0NUOs&>pFDUvt4)|zt~>IOWhl*
-!A-hOSW_FXu|wU@R48cqd}N8n^9)OwMY)vRLL)}zNebneRLZl_Yxr!DlY<bH_(_i$_Q|Pt7yDP#)P<}B$%-h(j56E%RSzG&d)Zt
vV62uijx@w)jFie-hNTZTIVoz<;iZsf&K&aI8p=DH0xq@AGxX<uU9pmp{XxPW#RQvuwa9NuW*Y#aO_AZ(H+>gPzFaAb9>bWcO4tp
8eh^X#zACYMGm(+@30+vTI6W;U_d=j50popH0gh@*kYWd&SNrzWeDzCPZ)5VJIw&vRj)^4wy5~~Eu7y+x>yQ_T~7L}T4^&rBCsOy
H9%&)W)i<am_MQA5KhNnjO}+bPYbldcN!?F<$iMH2+PqW>a|s{w*lvK7gS+<Ea3=b8W!E(JT3P5@HzR^L3XH^eCOsmX^;O9B#dyU
-4>#W%tX)!7m7%o#40Jz+J4<U7-+zgDvd=D)%{hNu}6z^E8`KKj%T(2JkrWwJXT(ZffbS@D?NKB>35&3T<c#RcRIV*kEFJO!C)=~
H=!Er3ci7Sc){rQuCm!?0%Bq8N?!x8=aBdW*?_5rkbywz112j}>pOYH)S=$h@?#fy67L@+6SJ#mXR-{~5qm;-YPwl6=n|&5;JL4T
%eQ7)px-eAiIK*%{8TM0HDg?Yl;&e;Pn_e9;^zvE{L#z1(C22<^5GMcZd;z{*;ajpnn&c{x6139E@^O=DRouj0SC0EX?;0uG0-dT
XN^#|ft)~dJ*&rZUI;msy}p$wedhe@38+S97Vj2NpoA9V1P~SA9AWyvg%|612w7%KS7AnS;FLs~Oen<fNPn*JBIVCfLo#<S(`zm`
i@ok~s?@%8F2)Qe-&_4DVF;81&<{!tzq*=B*a1_XBc@W!)qVW(LHJ{ND4#jg91CNeu|`~RlPZjj!AQ7IqLs0E4ihD0vT2i<eQN1F
xai5x+U!=c?L3^Odik}GKP?Sta6D;G6oSkyBT~j}C>iRq3K=$7r^7M*Fo%w<W?r-tq(5wBBJX^X`Q_e^+>dhtGpi#pX~6gekQEFM
3wHSLk;O>i+D1^z1%4ch(S)KRTpSpA|2axP9mp6{Mo07<DM3&GCm4v-$RB&0ddYEcaKyn=p#_pThnz5%s6-H70Rcims&WzH+kjL&
Ey`F@D_ownH;q;B4WCmkk~<&%WpYUzqLfr|;3gb}&@d2A5!#+Io%{d}k(vy(^d@_1NxnIrcp<E8(2?2hGVrJU>2)qVs(`V!EF3yg
tg?MeDz=~*<OVv?umUy7mc$CUr(7e8HtPG%b-6iG$Q3WojfEAf?2S&#-PNG=HVc7MGL0|3v9YiQd=-`sG(ne{aZ$*Bog?zTC9w+E
h2%~z1~F<`s|BjTYBE(zpfPs!n;{9$LBDL~f`T?Gn4qF@1k+o0{nG(6O*(JgVY?WDxY+=u^A6ep3)2#{lc-2OC@o*TtItNXt3X=9
9p_$nR}Kgkb;S3hI#29)jRFld{~1HcJp|<pk#N}+I#xxO+2qpv38g1I!L%d7-frgl9fXIS6(q<=hW}u0r{I=e94TKQAg@Z<n3c>m
eqWujEr-jY+f!vP64|V52LU)Ah}e`jiLHwgLR33o9W-Bx{1FD_&giNMhx^jPU&qV$bhX<WkH)s*^14H1?pR4$4Fw3Fh-S2J^yybc
+f8A$*q2XKw=c<K-t{!Nv8g&>c(Q>KW(ISNJ4kCUF!e9CWnK@w9+V7IWq4RvA&T^ylfmp1;@Q}nE@F0pGC7A*ex7<=`E5wZCn4?6
v=uB;l^k@0*Vz0M!6-M#oJ82UqC1|>ekezi>{ru^<~m=EJ=IxUv!d-6b==+N4*NZ(W;Z3Ne<5asWE5_DW8v&fF9wGox-5OM^bkJB
dUaki6bJv}!66rnLfl`|RB%0om>j7_c-;VbYr4k|ClbDE*f>`gDkE9t2#TALZf{V?t|V1*8zV&4=@z9TV|KbnL@0$dY)28hs3d<F
0$P0e{SYN4oh<p=X%uCjA`O`A%Ape9-Mr~B(>iL)*gSBdZKWN^W-?~89r)A~dp^(@z{pob)--4|st$F@kdfIzv;H#XD5#&qNkYzQ
n_@qj9AcP=?m-cyEloAd&2L^Rd*@EzPndUVmh(qs2@aT#lkzGL@6zz7s+$1$2A!c$v)&pU_V*j#9C`bBhGP*(lDO8wyZ;dgGuxr{
4wf;=EYS^h)7Z&5)p>8l337GBEy~kd)9w;m)@6gFEJO&lpFLML?E%wpsz3p5;}4W%Y7gYDT#+{6>~0f#VW>&Se8l!~x=#N*<sjp~
%%ziB7j5E(n@qU~`LJ~!i0M<3fhm72@LQ1}8fu>nIDwtz@NhW_Fn}An@>-qz>t=rrBIDMRn+D-z?C1V3BdCMtpwR|<Yn^XN5WA|M
J%fALaX>&B#1k3XG$=NsR!0y04>p@d7GjF<S`h@Cl}62!WlbgzO@uDb`>@j2212hOcH?BT0Fgz-ifl};Z4VZ3dk1M=M>XI1f6f|g
-5h5ERb@V&56QbSa>}meRYQX{@~qZkE=g}`-d@*Fq`jmLHh4gfCYW(us)~x(kXIk@jtt9UIT!-6ZHr=S#x4|O3!(;eV+66oG&`Ua
D|z5ZdP$ur_a02MoQ#m*l0!4x^~i=33oaAg9Cx`@u>3vIsK!T@e7D<0MbB}m!(;Y*9COIl^D#x3yjufPz1B^+Lb%156DwPA9h``T
g*{<_5dk2QQvmwiFl|MR;xGvH)qLR@@j2GlM)Tc4Z~j73?*yl-Shlr=fG|HZpJjv9#jij9&46|JM9It|3d^3taBeWZjcv~??DcMB
OPtBdUB2oK5OgcqN1LjxTR^+07L*agCeI0yLTe#6)h74{?sTM9pYX(F?g+LCSP^Q0DUMwTL=$S74n(#OT{)&aFaS=0L>;0ubw%3|
sHMBl<;zJw#Y~3Bk`$MKWca^PzQ@r^A+M5ScaM1e8F+u-tW3EkmU}P07VEzti$mL)xg9c@5tOW0;pKhc7uKONyF`1l*T26-`@5BH
T5htFqs1N}ol{+4_LIr@d69o;neWSo@D@j5%qlQ8*E}z_ZYJ$M`=3xV3TrH@%8y9Io31wXp(hSYA#@^fAG>@n3vu=k6HU42QjT3#
YSPofiUau?Hraxz`tgR$MBmaN2F8GlXe^z#*`Bv!DZ-I2oVX5g@Xut@34xAoYD;;P_{31b?00|o$|3+lD^7KhMEroal!yHQ2~0<V
{+Flfy)A*wPrDt=Nw>7=H-I!ZQ^9o!$T4o)Ut#KW&0DYBX2$de9_lqSh;Un45K+|<eI8&)!Mn!QiM|--Pl{17+(b3M**@fDB}Ipw
vqE;VN&y6HqdWv2nY8<tQLj$+ynq@U*@ke$7fnW5pddFm;5YVjfD(iph((S%YLQ1;cUS@&rk$u8uNLE_$6nRn231qz;M$&ilG*;0
9RBZB5g6!vHLkA2A?k)vMX;4_x6-JK1UIDtq3R%C0-oh`1Ay4nyHr9L(?0@{uUMA6KzjGs1iKY|!Xk6vv>^zUP~ZCtW!&56$$Iib
mcv*4+h7~IhBU*c<)mXcXlsI=&n$7L&D5>G;3@2bSYOAD+QSP#94cih+@lV{Cv+@N%@Fu2L(5jzrOmrU8blB{|9uR-1F6Wc>yk)|
T79)$>=_H1mw?y~g~*8>w`mJ00J4KFu16Ol9eQxhWkH6_DG>QaImM%jso5bNBb^*Q67gK5TzgLm+K1jTV$Pe&J{{}{Q^=q63Q&_+
PKlmUf1vVc4?~wJ#-$gH!fX)ZV;H<qD$32!E2U_r+xt2KQ?=iUf^O^^a|eLxAQIIeA7XZQ*EVpB<*@xSn!c8gz3IpP2ERZGpey=y
#5XV80s_N1B<o)KIRfc6-2`zyA0O~y|5!TD7uDfx%5k*cd4N`vgXVLe@AujKC2c#!Xm62@LKuiCsNpoStqxa2eqNgGY?#P2yz%P?
WYQ6DR&?XGMXbQi<Z6%SwW_muff4tTl+1L{%KEL;K22=1y_>{0*3Klg2Zl$LZUbEpE1a#WD*zM2IEKoIks<|mrWVK1G)@ZCb}GYX
R1hUd|1HK55_SDd8(fFxs~YP4+a=AI)M4g{)jYn--nfb!YDa0k{A&V^RDE&xap#J3;nDzPV&DT2o2YkvQDexsN_x1MF{NC4C{OZ~
C;1VXTzHls(}l*D=rxpxcpM#8;3)e5bZno5X6Y?zO_3~SB2Q~vY3)cVKGm;zAs!RwB8-ZJk4}-ab&_pa|NOnl&rspoj{)8FAgU(u
A!R^+1lwWYaQgCRFBScqI7qcnX-z{L{O)AMRIS{?=qJ0u#&yM_!Og#Jo}gk8T6)WT9USjwwv2ytZhtwu*I>Xw2UM0%>It-UHN3M|
-a8`ZaaZa)2ZlzJ`L<P~mHu|jnzTT)KCV~oWL@`gXNSIA?D$vWO04c`KOChsMz>2{dG8EZhf!-NV;tZ^05xVhXpp;qB2tgmq~7n?
mg8{<9fAl9-6m*YS;qGRH$iZ)jDo}JvTeEy9P^VaH{^4~%?X&<&$6X<f(u~#v5YzM(SNVwkwbDN=}wWjJ`_9#H8~RUv)}WwcIQge
B<Po{W4RW<u5iuQiDME%gkg8v{*rk!Amrb2vs^fid5=CeU!3?GE{CI-KDP<`r|7T4eD}C!H@K$Dq3?j5-)~J%J=gIs4lN|PmVaFK
sx9)c6x2fMPR`Pl;-b>l8__Vt@3NN~?;_YF8(=vaA?Q@>>IUfAB9et9l=S2kA)`9Oh1H1eIiD!I>XYNPGfxIO7~|YO2q^VpV4>)a
_@NCAov84aRzp+ew;e!8xZna>3jFy+a24;Gq<LS+k%q{(liTk=BE3WTq$()RFPi;=SVcCVnk!c1efk+zd$;sbZyjz9SH@oSjv=>1
b#^M=+E6nRUQB-kHj^o&3jZ%kC(-P;a}9vGy-0pzNVvpkMC&li$o@&@(zP>}Z&F0$%z6BsyVI@XGq_i(t3f!l$d<@7JF*)Xxt~4p
Bx)OekOE>BM(OuFq1$a|%Zs?MY~|={TsiiN%z}Fv{doKMzbq%=ZZaatJw;c7T&De2e%h%$8#+d#atXkNzj|WNyC%FieRCWuZLqYr
tTpg9ye5uHE1oD$7wthxDN<I{-;Bz&t@qZy8$Mk^Wf4%?_C$LJyAW0(XoViqaG$kh;+dD=k|ky&vLoA^GBgi5K%Uc;cbbxKubqyC
m6*>2rNhV!*g8uVt@ZX|<&@1p0Yz3rN-H#!vkPPX!(j#V1IAaU_W4;-94JHr4)y`9GYWEm0!ra;cs-q)Ic{bOC{<U|r&W&zVh&oq
)%>Xq`L%^H{d@A9>v~zBJ`k0J-FkXgs2v!<I&WhRy62NXQS_C-Yo!{j*?Kt$@f1g$fa?gZ8jfHV)*&_QPAUO2WmDKWBQ5Hy!)DYc
v<m3gzer1LT$^i}PhGuH<#oZ<`xkJriXe)SPS5&ldwGO>hEsaA1%8#+P#7o&N5I$atG>VEWZ^;j=py6OceK1Y9ve9Y1HGz=V>A_E
i<hx)&2>LO&3-}M7_ps4o0o9jZHL}-)_2A}_}<H8c3u~68z7_bWg|eP$tx+Yqj>dYhzZ|`f|{8E960e)^teUivQ2C*oU}h4_Wsee
`&COgY}AZf?XhB^mDXD561NeTfoZgK?U84Gj+^&V28h3LAStf_e`7*s94jF8qgG9&o-t|)gIn^$2zcj!^#~XaxB}enu5XcNb(Jhi
b1}KV0(d<jmCMD^)vCp8R(F_3A6nGUiylRL@^e~}u&yIv(K_gaOq6R6v=1%Y29)1067QYG!h9tnRSr3T%~B@VH;l>u3_46$$I1ET
N}QCYObw%v4d32P8rt-in%{P@v9U2%%#MvBzq5AVHe2kDY=Ew79iC*@Vt3?RZz5FFVW)0IeJ%o@wt*R8q1#yRb?gAYIT|`V@Pg03
jOgc+qH>Iyn3o7C)UOoJg3N9zsv%;UlIy}?IEDojd-B8*&CU@J&SI9ATVtD|r%F6W8AO@9EV?pygp)<%$8}0h;%dVPy4Ztv)<IS4
M$1{Nq9VL`zjxFZ_FJo{ODPjSxT5cEMLs}bLAvW+^~4moG9PlC_P}HVly`UO<G7P}g_%HS?pu#;ux5q4kJQ%1mP3Surbx!sIvUU+
C-)HP(ft3H(3b1YW(4F$9OgXm;<l6~xDVoA+5{#ob1ZMPe>Dd!pa@4NjQqR~9&O`yx{v%%sI7g{bdAywNB-00)r8KiU@LHEIiQX@
rKw!@yAszA+=ON8;izRettX88tH$`U_WXjQ2eNq=s%IQcmUn{pz7M$n_+X7wC*7MxnG7QU|2Cbbz@G85nC=%jgRJ~DCFMDkH%6c&
^sIYJgW8>UAlBurT6Hk*=t58$^xD~3^)bqrO=%uM)nn(XkgM`B2>J<FD93*nE^GCa8Oh9;ywW??9cefcV{bqgYTKpu|8#2Z^^rmp
i`RIs?4KMDJnXdfM=~Npl8uhPyVI#>261P_lFX}8ZhfoFf3y=Pd_V!ivwjL%g5$h{shEJf#Le35L*mfQ;(+qy$Ttq96+5$zb$?aT
Dk+VZgJqLJ=3z@-g!9$KmB5hJ@N2LrdI7xCjK(d2&6yGceBu1Qhk?lIEQ)#VB%n<wV9Ku>3nm*!=ampOZ^we`@BTHm*<7CC$>VE4
=o_L{h^ld(!*JJH^tkvqMUbq`Tji_leN0nMazn?Ql20*@!s09MY@B#{Y0uIMKd*fHPp#}uhwlV=n!=FAy-QB47~}L#v-$gOyhGO!
Y>507vGm*YEU(e3N@bA!^Knile*z3Z-CXeV>87F{*n}-w6cIKKy;W2YpHqBk%j0C*S2Ap1c)$m%<N{yELm6@V)IFhNeR3DJ$Zd$8
dGV~JG?5g9%;lZcx#x+E4w`i-xR%^Ol=~G)QfetFGRDW)r4oIWo?jMWf0z1DTu}D&%pik1*gaXSi$3B9E7SrI7q$W&MJUFF5XXbE
LosJS5(ZIyZ=1wVS{g>k5w?(2nA0jkY7ND51K?~k6!eTdyi#CVc@LUSrDftE;jmw^{;5Q%L<OFDVel)(m&g{6+Viw;ImMM?nL>oZ
%Lw2#;$Cj}+<Lp;1DqD~a=wvh!+JB7V97Nu!L<Zlf;x1u5MtoWERA>0l$pWhX3T1<*uL4#C#2E_UwM40d+wxcLv}>K7c!0{RUt~O
-Y-Z;0MCJ1!OO96A?n^q`$|vba4OFG(7(iKK$uyM3a#`^(WA0PO4bt8drlYG%<s?HxYqykebDekjs9HzzY>Zi)!7r{T{0E$!ww3L
=|uO8u;lG@T*aH3&nHdQ(=R<FDB5wEbyC!Ym59ww6w)sJ8Sdboh5r`wLR!fPbpjDW4;6c#WC0O_a_l++dD;HkQTs_EC`hwkM0RYs
`H=|YYRW&&*q!y0UDP)3Ten<^RyMXqrR#r^lT^pa@P_#6%k{kifmauola@sqqiU-88al@x8m$?9F@V9I$%>VLD0`LO6vEWEdO<vp
VGaGes9H|Nb0}E{Uhu`Gf1Ieeae9%d^EJv|XoxI<R+uh&J+kc=Y!&0Ox$6k?V!Ub`ST~Ot*P+sW_-&;0_7*L~R#hV}fR1^h>Ux9Y
Jv$L`A7p^Dm(`iuvvmvKO%LY90h*!pDq9N{enA9(K+ri;)ceJsM{Wp2MJNhOH~rck+CB))Ef4ZGRku48WJTbnT1rYacgL>Wdq4!b
)^4HQQ9<ljHVt}~uL>q`soK+;=bE^|q0p4hBiAB2V-T-y*<jD`Zwf*WJ~&uUdR9CfL}?FHyoF!0kR!@Ye8W?jg#GvUELJb@nT+VK
)Aum`d`I)zWsupi1TjgV6cE3afRq88p-7b<J1l@{(c{!x>HlydEVZS#ipgh@0?z6|*%}wFAQoDjxf90=54f;hdpOJbFFYJ*>BwUs
0eSGQ<}1A&b9Uc5HfEz0*9ysZc>QW_>7~6H4eFhczomK`_PR|StY`ek5qDJe2n);?iW8Xj$FN|R)%L0O8A<(X_>oMQSnt{Nmw=yU
Gklp)RgD2ZQ_)i%O|FhlqZ-Cad6>W#t>QB<L7NQ!geq@tZ_yo#x{Rk@ZB6ci4pA_Kauas`4%17(TMQ0dAJMx<N}oReUBZT&VA#uU
a6qHVqZ!;^TvQ-?yP7?l-IOeyl0h$)fqrnFgq{)U$J1ja#yjce0fbgxUhhatx>slQcOvNU4r2dh!qckCFyrwRWx{wKyd3BQ3L2KP
a@s~GZqVwVMx0yy7!yT9{I-%a_R;pDPl25v9C{UEr3D=dYUDl+73;K;6IxS#S0&_)1CYIwV&GeJlI|;=2Kf{fy%>;x7dvr`MZ?t&
EA4TTV{-@C87#NTs=hKm(AqF2A8QJVRuu!XK}jW?lw<^nXt&28cod_O!(orl!~5`*Lq8lwYg{bZunbQ2m4D3Lmcex-Y(R?ekb2d#
3lBI6UOl=Sscfp{*58|>%;WbkJTh-!r$0QjJ_pp&cVlyO$70->GPb@f&qO+%kC{SGtQ?6zL|m@6m)ugSHXN*JN(;CsxO>af2-86>
q^BuGWQY9_{EP|6Uv!u{ifRTGSzUgmq9kBQl~{Ar0X7ODVa6In(k&i8rl*<P55DhfH`21oLSArBa?`x<^)%1U>Lj0X7uf+z(djjm
oy^-o1qmD^thyZqJe5d8Aq8_tak>iXT-^{XIEt^p?=y{O7VlJOH*|4*K-p=EFu*3|+lt+xX?KvMHr0*4ASrZwsjJzbO<PUQ2dk}4
ztW{om$%A3m_a7gkHjmvfHDY~5M`NKx#Mj8Y5dGn1CDRZDm)ZrI`hVFx;a3MK6&+$VA&s~|HQ~XOR&ZBACu_n)%I<_dyP&uwtkvZ
^Qy!w{M-3ui^?>i&Z&~4+!Hk3Zf&>^fNPG02WyWQS!AX#Z1$y*qiNP(4&7FsIw{5HaP<+AP^7sYIg^XzJ`rJh7qe-h*tVetr*YJR
y~Z-Q2n}3HH4bN}%w8zXwYjDR_BA}gL0ReAZCBaLceNk*LcR&&V{6B^c?185%ad66Xe)r0=%Btv;Su+57f!Y;%j4LOlDYbz*27hR
!#3=1RpPIiY|B?>aXbKM)P6IkX>=7E;d3h5SvZ8_dG?(LeH(4dxMuWKp1Lscj*+%H83eC>S)wkW(~(^aW;@Rb`_lVNCbYl!P>)DI
vVWg(0eL~A$+awrbc<!p0r~K9S+>HXT;IVEon*PR9|Dnz-?K_n$?rA_U**KD$MCjw*$`R>+!I>_0g5=7G+0{O&b8!R5Dg_LyR&RF
UA|o6PDpwt#=ePgq+yJ2@lE~)I<>&stHe=A&>eLV?WyF>?}FNnGp`5KT9=;Bgq-V3T8mg0(>OVnkl@E!Ea)>yR~*>bW{C@j-uf&f
AW5emPDHWVy+-lBDs}lYm$`!KK-!K5VZ4)wq#kKD{dZ>8(YfhXzjE~|tbURGL5XZ!&*$P;91p2!u3g7bZbz-5(ukyArs4QUhV$~3
L4@|&%O|d{U83H(t2uOn0rT8TmW6~?1ceM9g(NZn{6?rQ2zDIh%v9W^y;(AGqd&c?3$C(h2E^S%><hK1d%v)!tZ)4Q6i-9EshZ+~
&aLzFWU-a3sXjiD6Mc#|?EzJfWl8bko*8D7yE09~omu%GogDUWC_O_ZQ3m50Pqzjre(5Q9IgmBueft5)e}@mE+8%!{<yMv=8)RG%
lv0H~bGxyz@W)Ok;4Y}Ja6<tW6K5PbgkEw9_yERJ4qBpUo!VCNQ1pq8xv6@atY+;|!$1gbQUhZQ6t2T}WuEcF0>AO%LFp|^XrbZW
aQ2%UTy$3#z}=^)ucm{XB048@U#MDd!i$yWI3I6#$54?yEGODB$~$9PTa13;jAep@gj~#aG>k(?&71OQv+EE{Gfbh$9#N{7g7r$j
kLPddy@ghD3HK9~@=bq<@Y&ZCdziY}M8CR&rCe6`--<pPb)LbJ5)e*yEv4N)?Hpmf*;3k(R^9#ppcYwp7C)P|4$FiobPGifj+#Xj
PJ6Qe>ajk=Ih+Zja?Yo}XqB6;v<-A3HGid}1%e@FSDZ0twVEfx2gGtL_NC=s0<o9BxywZWn|;|HnJZ(*^8g6s;AHs@p`{M`tIRGK
8~h+`rC@JvL<qad#LYmqrR>S(v;lH}=-j8KJLISoAO%89wjMTqbgQSxgHdRza$g70CX7kz#fmoCcUb$}J)XTg)zd{<=<wmLoRM`y
L=NwtdR2FdAg-Vm#y+x9p5pXe_IvrUG%3YXW{hg!Yy9JhtS$GZvz4XxgUW)z3aG=VpjSu}!nT$uL8VP(kz9+e6k?r^wJipYm6G;_
I6zRlqAgxyNuf>g((a~)ExjnJle$7Kvteb_8lY6lpxGRL->gs86_@{ltzGwrmXy8p|5WX?o?uC7TVt)f+s0DYT8GKrcLu>7;Q<WW
mz7pq_hnAtho3POz!1LXo_RZtF5G?H;HEiH5}ffuroZJE)6T19hB|pmZ&d4(mrbylGMF(H`%v#aPo*iK`DF%I|Ge@{%<nne4JTL&
!^%<w6)!_!uXI^T31$i$Ag{~Y)52(9K++{uFrM0N3P2$ceSGJPIj0hox_Rc8w=)ny5KvckYgtUenR26JdMns_jDhI#r%Y@tCQZQS
Tx>DcUs%<SegG}O(WldwYibYke<VuTI1Ekxt-m)qHBftkpd?tR1glbRV|uC#Eq>}RH^cqjQ0k<Cbzmd{1SzJ(CLiZi%dVeHKLJKg
6UwQxje?$e2N!7dPB7aotE+~D%iZewqQhAlmGZ!PdTwem3jd!RafR(qf%#4eFyzWQ&dgL;h6|d_f~7AT@>P0Ek@!oVgabX>EZGD>
f=6fY(4k(0Zvydeb?YFv3uzMT*#4~56oQt}yY2<lRr0QMmniM?cH?TD%hn(nmU}$lc2<leHk<;2$fMi<8jyEXk~u>cG8_k@b8J`}
W;yMtA%`1Zyc_$}6B(BQzHeI?+`Le*=s&^w202J|P2*E29OIDP8Z?c)QME%<Ldpm!_#RD@=RqWmdO-6UDG0g8!egmKc^hu~%as$L
Q_7iKaIAadNNz66nNQccIhljjKcJG7cVF~1LRxmye^Qo%7>FZstM+IsR>V;bcGCV?G6+SZ0<E?EJSbiN-D3yPzU2Wec9bsur(+Ci
p!1EZHk{2C{?F_YbfIug)=mkZw5OYtg~@Cr{WiY#?CS)A7v5BX%+kmIkoD_uA61|27k>@QAmsZ%!=4zXU{Wm*2V8Z#6#dTcgoPI3
SLGDnlZD0E@Dmyn@cV{4cJq#91BzUM`AW78XO`EMcim&z0w9Wgf3$diwjf}`t@APZlLb4{QExo@OJf6k;u(WN8}q%#9`AhUD)91Y
6uLul$G$iwoNfM_QgRzSn){mb=O!G`-qZDL0L~!vjw8h5Gw*9Hgt<+DFvQwTMU1z7eOkWV6b#IVkHJ`rD6vSv=|O4>+E#W3cHnCc
z}*#$?(i8;T;-*Ae3x-J095?LXgbeL=IH?Sy-pA%g;c6aHt-L1eWZp0x+&Jsg@JZ^r+Xclj|t7eySTFsDKC(6h?ZN@)MqE)eMyBE
)WO$#8iskO51u?58ZF!Utq{2_)nTm(yHVp&HG!hs0oj%Xt^L2%4TaN`c0hXGsm(X;uk<eQb6ag4eiI+&awe6916PsYUph+fUCThY
NoD#1^<Yxo{Z(<sxD>YsK5OV0qg67+>E7onl9mD;(Y`@D!D&PJ11HY=YqEa7+`%b*(*(Xr!XTjVpIV3&qiPinSw*s9E!<3&*0wrW
E)#5Y8@P44wmQNM@UQ}3s8B%;Tn4VXk>IDyR0_xnp&!wCg?kZ_@KStGz2wj_F0K2wL_`5HsZvhl!MNMCs}>VmI6$f#66URU!t-9D
RdXWxC+=Eb^+AhQonf*~Zqj3vCzU~mNzJpR#@B{k5Lj}Th9@DybEJlC`lQUn`tk(x<)Oso1zcGs0PS=fKi4(QxBp(^*Gh>Yuw;?7
3@k#X@zoh#t<iTW=B75?jVNd17upo&<*4J7xhW{}hU3CHuE?JN7!3Tj{yX!h0?AxvC6%k>NWQoUH49(WHdrg6grzZ;%SuUTDg`nn
HI(m+ZL&h134wU$JE|lrwP|OQvID}$&nYir4dwm35v(!Pr==@la)ltdU?M}@SoioBKy|>cO#~)%j*!Bo!`4-B#6TU;(`gpT?#MRR
_*FN$_eIB~)ptL3CvxXWyfd=AKLo}3l^TEg<vjsGr$=(FLHG7rFGIpj7s+=E<^tH~pxIUjGC5ADOyup-s?NQLd=oB`%3;L$X5s@m
kg5&Y%y+9=`UR?UNrIK@9DFa)Kk4V4BKOg<{rQyeA*$QkNf$SVD5p<fyP}(ISINIU>C(tjbhC@3^K3Wcw<M`~?#v2r{=(v$^R{Gc
D~H*O0wh4;-}0Kz6<&cZgSrG!<XwQSZM17|xm!6n4CFJBe+FzAoAv1~wec^eO-kfGioz5@`^UzIXp#q}k9^j4ebiXBGn~|axM-~t
>9tD;!{=~Gz4zF7)HUojkP~jas=$_~l(8#Kpi@2gET<@rd|#>FF_w%SKOR(mRk2Z?hoZfzEUUPuN9V{f1A-H<?m9KB4R%h^d;u+4
Go>}u+P9v7?4-szSw(BecDozv4%iC10_Zc(yo&8E4UqfaH?&?zzpgy|i0Isd^Oo`0h>PtP+2q#;PV`Vnk@pWNwBX{$kKUDAJ7%hO
F}sBb10>ZeIz0bcQk`2(6(z~>L3&xf(3q$aE=_|M>XJXfG50UTp;Wv?`amVtA6{OT2!JgmSO1Y9<pNz2s4Kg0VI*CPES8*sg58dK
E2?){8Tv`KiYe3pM#v57z~ihAS8P>q><`KZTrJ37wSy_L1DaRmK-4aaTelXr*<kMtbpD|7fJLT*#V@y^oU9=`XWCc!%oBEjAPn~d
mRO@|2nSgjgKPJz@lcn6iQjVV3u^FgSruiiwnG-emt??vNeRdOL-(2eo+d1Nei2@M*X7xKFdVbL--CFdUn&{b(`W_?L=8VCO=;FH
D{^P<$I&LFM6@&L`;>8Gz{WV$BloV6>(xhheEL0aoA)JEMaZev1AGdODJ-DIYq80W;cHf-R^bG4XGl_xgHBD*eWIX1WR`~R-Zbg|
9Y&0djzO)qC=FYrJB1=A3(_Q)zeQEdJ$T@78iOC|2GbC$S(KOOqhn`aJ-m<$2`Ul3CNvE3Z>QU>+;oo=QM16;Y2JnWF|lb^cQH4H
hH9j*7XE?GaxVd2p#TXp$(J8c{v4tD-{301r4W|QQX7U-gLW6o<+MyA$iT8Fzjrszcqh8xtFAe41UP%gC2K=tC;qEE)G3qtv2ZE_
6G*2&rTFL$yFV6TyOk|AGHBRb{Ey9oDP@~e5HdzjzLOoXKKJrpCHM>Zx9%C@v^bdJhalfVa%W?11&z<I{FdRiCoIT<Q6SS2leEy{
+&+qNPQX(<<CmYh?j-qWr|G9G^#oM1Po@Pg+z#?iVqzeWmqQw5@1wT`9QskshlS`je>-pY?-HVhe841+aQQU$mjko!L1dP5df5xH
g>pZqz@6KLW_D3?91y*w>B%`;w0%N3g1*1W9BeC&JvvrMINpuKG=&z6W_nSkfKi}FGe+E-+9yvYnU8n^o;t*GttK~1s5XysLSl#K
j7sZNpEG4C0{)FL(g#z0FC7yUQbrP%4B;g&+62i;8?j2$q}(NfAz4a){fr;5u|8vTc_2LYtw1h#zJ8-EVdNsn&-!A8GN8|q6pt}B
UzYUYaTfKe?@VFlMqFdB<5B^?jmKyfcrc=DUY@$rS66UZuBbZKtLWHu$1V*SYj(HL!(p#UV?7Uv!v;5c^bs&ZVo;m^oT(I&T)f*(
m1`x!4ZQ1|&wt1PmGukC4Ak^-*nJp<RZ;-Tb@t9=Vk9l^M>vKRW;`#E6eMN4J^Rx_k-{?jko8JKq#Ba*F-;yP@kk%t&#M!LcrzsQ
d`)p1r~>1{`A5OzUu$=Pl#TN;um3ifX{N&6!5_Nizk=}qpK<vn$w^dLT<&}m67Y<cHvaN6_v%H>#vjX*`Rep`$t}`759;>}7>j=7
fQ2>YOKgnW5SLOYjNy+gaDLST67k^YbTVR7V8uE$Vm6wU?J{Gv>b22}1C_T3bX&QEi5sr>iTxfF?!{;;k2A#EqBZdp{WeRkH$69E
QP@WyZ+|UK-caJ&?HCQf+;s0TfPvdgU}-gy!AUQm<|gDL+6bLJzT%@B?&h+k`pugTKXSensw|QS6@ZQ)lZ%I{Lcj@+k5)0mxYoF=
#-T0EvFwgo6jQzB`p-tJ!>Y?i<r7pY0u{nx$h&2$q8)1PYI?GTZ$LN3tO0JdfiH_Tb#()f>_3JHLd(mI(^m(Y`QTq0mY57q2lCoc
@vg*6kyX#<w)kj3(I$lTmjfC!kkrIAb>A-ac5etrG*2Dv3#g!%shPVuwSdA0>A4e+fMAU0s5wiEJz0F=LO)G%h<<G-@?Q)QlF1OG
qY!TvXS@}o+v~y~qg(v_@MBo&Tcu$X#e=HllqDn$uQl2wItnisO(ST1(-9u9JG2~LGVzSq)|2(w%&yBV*(i%vXsBUb*wnv5EKv!@
Kt4ZbVFrg3nLQcr<OD(x+yosHQ|dLW%X9$gdw3IE{NpTWDn+X@k&I4D{}+;oS~sFULUXD)@!R1|>&JUbiw@ddQh4~D6+cKG*D8&~
tNT|;^>|k_z)X@VkHimwJZiC!RB}>EY>&#N+s>^CjNF{6X0Z}NzWcEKo$>n^#vOrVE}9TG96V$H6j~=8xUy_y20!=GVC0V3c*EO1
R)>n}I{}X5xnqIOldY|8RG;(7dB#2Zf-`_%jcfUBW0hB%nr-){-1T4(*N$?dZ+R|3v;xBrh+JU*08$IOQy4?JyMFcI3=Mi+n+8)L
Q+Bow8>O)RfJ?VRb|7JSZ^jAXM%<n2=egXYCZA(-_9AS=HnM!RdyQ!dimJ!i@?JCY*cCw604CZ(ogGFw#5qi~8IZmXCm~25E5x+K
zHMo@CIr3mbdRW|5&q^%)(XFowF0-9qcIaFlR`5~0j}g~JTo&T#*?qpo`(uht2%X0KU-P6M@4llFsxI#Ok!F+xWQuOGqKF&{i7WL
{4H5!Tr`TkVmcN;cD(Q+Qd)m3-VFa8Rh?mC!%M*S-9tw|?k^b|3Pc39{m8Rv2N;IR$vW@g1L^&a$E1ZP9)Gbl+kdz;B-h6f#$rW!
L=B-|tGcu!)sP_ak7m7VP5Az_+Gj%dwi@=$xP>)~90)xCpH($%#~OdB%E9A4tK)zr&{V3gHj5vzKK)PlH15b>TPYf^@ngw#@Eng(
P%N(4f}29!!cEdWsE9n}EmS-Ku@i%HmyT;@wsprSvnxY^4H*f<%hJ4pK^JZErOHC2a1e-_s_PEv55CvaAP60j%p_e){q{9+;G`dC
d6wII4LI4*f+tK04LNXZd5$0L`m;_2*sy&?@xLqTjX2&!S~XP>&(Lam){Vk|FJrUkp2$B{Cu$2_BNsZMd;nm?aGI>45O#SAwRh1?
YR0IgEP57!Z4s=hY3vZ2J(C;{JQHMs)2bL)gxHRqIh3@w0MxG>PXb@=)5D|^*kjV9$T{W>vnig#jSC^x<@GeHCcwJOENhdAhz;1L
b!07Ssybojn&{3jWQ(F#^7-I%;zZU#{}Le1b$tW!8^(H?twQX~zRJ{ss;L~gC#&#s=xosInj@?;-_P^VmqK(^DEYO<)^Gk={VOD*
BN#>vYn#J-pu8jsK~o3o+8*XDueb1~@tTEWgBx-ri~Yq%44NA{V@pA7?q?wJFnb0A&59w4dOj5hS(?GV8GGIXzxAkkq_yIK&3z8V
J+N}9GF0<W^uSd)LU$Y14YYN*LRHKJpmF~Llf0DI9X>`7|7y6b_<j`G->ASkexn2%N=92OQo=iqh0k0);m7HO{o@&Ov%TtK98x-*
m?K>w{AH7URB4Sc1#=M^zL|2C8)bp`9JN}?r(*P4;5CrCdmdAA&4gfTWs>1nx{HN=L+#uL2rqDDKCa(W_X8N4=iKCC+s`Ju^<p18
Kjr*!+PQ%{*fHFk`5Iw;Jqv|afGRTViv&c3;hJprPW_TpjnY9;ae|hpSuRGy-goPW+t~}RnN41PT!%LMCoVW*OE8#K{!RX9A&ako
;0fLq&ydnq<=|HExY0Fnb9P_a-sW_}cGyYGHSjp^EbV{%B$tqK(#OX!6FILBQMugqo3!*gZD_C8!?5>gj$@m^5N%)8!m-6n<`CsS
C1iM_z5d}~h-`tSphn61b;Z)H)q7XtElSVaZ-gIC|B0TpKAD;8;2rBE0}OBtfK|eOhHcZZ&i&pXw3^z&nx@%NlS3=>OjD`~f^ni$
;`E<T3~k`+fr$tns*oe0CLa=cw`3L$Vb+lbX0=WKXwZ59>~9)f?#}B@JY!!i-#X?lo)x*>h%jJ#cpXos>Hr6W83^(>#?u|KbcWe|
n=yVjU#Y;ui&NyNwg-aNZt0o=Urn)wmlZF-wLNUr@%v_it7%sDG-O8Fz9(JyZPZ(mI<!3v(z}rW%-S0`5!?;>)4iZ~2B{b<z9l4H
^X#`9A2DE}4#1s`vIIgMp=>rX$}j<Ohb}fBIE1K(=herV&zK%&^}q3BTKY|;veN6}K5t>90@DMeiwqa(avZueALVNgW$;r&z@*8B
<D>7w3x+59pG2q|o#l*uunz7kzV4os%C^YxSyjm6!9mgiiD<eTq(~5Z0$T};2*&Y+5Hp>>e4`M6Iw}7$IN*9R0mzn2I^@=DnW)cy
@r`K{<HpWy*KG+Nv1M2Jez??Urk)4y(~Ls@AO1DG^(ae-#^9f7^lHKXS8ksDJU*qB3CQ?hDHwk?i`SO^rUK|!9x6t&@d+oQUo<~p
g{_DA%!@>%F2Sc0PrWo~jA*3&`8gl_qjN+1VNWxe`)P)6Q{>i_(yynQGil^bAQeu|KgX0&U=dD;k(rQj{H96rn5+c|+krgun^pcX
4bgx7Mp;y5jLlh_@U`+iUUeakA2R`rys~l%!e8i)&G>!tk--yb92h~UpU1N0$MW+w(C5V#VHLCZoooIesCRi#9e&S79njHXhYv4}
T+Iwe|JNoo-nH3yuYi>MnRNb#dWT~Mvf2nYOZ{hVYYbCicP4E-I6pY0nh1N?YtVO-g0$f~m9c^p9!CL~uFjxcz-c>WrCu5%Fr*0V
P)>Ubhq;EzLm1=*m>O}f;mOBl0dU=rw<HmM0oNVIVtjNdE-PRrQm`8D1M6YA4QoQTzhP0{Q|Z^aVMmnGSvrapX58T$H0?~sbZ2d;
U+B%2q_wF!qzSCF*t)aQPD4E(@4dz~;WAISde9tmRjK$1&-LKd>5`Ft3HmY5BxPUJ;PrDicq+}dbdzoBminuc62l;)AO<)Y_v8<#
9j~YI{VTsO>{iNIE}(4`C{ouUQIrkUjh0oJkRAfNG#OKY1YPAo2;k!oJ>t4QtlKB=$wp$uB(z^UZ#_3ft&^5x60+zEjk6@QQV^1z
`E~QMvw^QwbLiTAyqCtmowLP8i{inhn{PFa$3rRjUd3ig1W>$DCX*--4yCX|iON(zHL7i>MaP01R~vi)y}%#_ws(o>S~_3#Rg?O1
4E7J9=7(~ffq#DCkH0=;NeRZi;h7-^%j@o_eQ2}h8u~4W38rtno1>M^T@I3Mh|R4;v)ISYRs*=JD(fZ*HQ7c&rDN!7__VahJ-*p<
G;jo&NB7A3f*clIs`FsA?qo?NKWK_`WZnZlTFgM>^HWu(Fzh<fhg_(YR=-=Mmk{|SfdFLkZ6!<859$slP`olGq|)a^I5y6+Gx0<E
KvtFcHRu^3*UINoBHdu*4K{rlY`%znI0f}EpLA;BHb*NhY|@p(rbJh35B}T&zV)Me^Oq38y`|S64)7FfF6%kZL;=q>S{)PTlw5C3
*Ug*CV>*%+0|%{HtQGrYdMs!e2{H#)NL1HQQb9^Q)IEkhMkz*BCFo>oG{=*-T8j&YLx+9QCNjeLhXD5fvJgu#hgu(2`U}%PGA=VR
r0s^D!=r&O%?_tN;7-VXrun7h;h_u6s3-u`bxm#TYuYBTOYJa2vdtfmTqVcZB??NB0!<6AwkCQa4Z>Cv8uf>aS<d8y>p-LhRAHT4
=^>6l5EmHbEy!@wC_!a743wx-HwysObA}S6FJkTzy_d7irxY!I-0U@1g?>BRhrb?6qAlO`E{RGx6~77+JgTdX%@R%f)KadS2BC~k
W`Yb-7yVVlT`;jub^*aOH$TKqWEegs(Pr{5Tvb6)s0S1gdfAG@tZ>@7)r&QgX$UJHMxZxq`QVwzl{o1UZW<I#(r_K{WV9Ylv-thR
OWdA8Dm7Y?4oqOEo<k{~!TNWikU}^?kl#)2@7iVHZe^-O1&!}E9D^6NY1|596C!kR`ePhN9HL39Lk?zhanQT}Fj~pbe`We`)5zQK
oy!NlF1Z}-wnGAOy`KHVT<zUH`YSIhDyYXz3BbWv5uJFs088x{^i8l2FC%+E=B>CyJVR6cu*DhuG%JPz<`~TE(Gb|G(6tJ)MM-5X
qS3&KaebVF(z23S*)m%IkoXAm52>2>f2N4!YTnV5stMnwAS{ZYY&qrV0EJ!7yU_}mS`V?i&CxGCJVl|c92#KTHq2s2jgcZjCVLM<
Mf+}gMtAgLG0NQZsASqs@SkcDkiw7Xp`QZQ3f>;Xl1~+hETDEdOR-ARNpMahq?=U(KrPcJJIC@;QzH*KEHRX$uahNN!(FDtyuW8#
3Hzw<d@=V<ICC|QXaYI}pg0nECH?bzLrDeZejHk(I+x-K{r-qB?Z&6fGY4%o{FI=o*c<4if~L&6*SD-*IkF9$<TdPhSz%t|a&i@@
-bl}`p64FbZO02$4`Z=EfvBF8Z@IaF78%@=+k;E?LN`4_`{A;E8zn&zHV1F>ra)kb5y1=(_gr^O5$A@AeetXHl{xyyM>09K+Ag8)
c+A}6pCW(AeEXH;shF94>FZW9Z;-NT`Sk)!%6&Q%d(tPBS2dK8_Y2tsM9nRJrw!3BQn9=~uCs+UcM-1p5|0Yc(VPvF>JZghT1M%d
RirnG3hI~t;8<Q^fsclEe1eOP<7byGBJ$Md2IU=v3oK?Tlz8x6x*;olAY@GO%`9-9#ZjJ2!>&pFk{0q~T7Gh-V)YIpa$sIr?i$U2
1`mjBo&hnx1pfx(@qj++9DQj|eL3R+XIrAM_4OY<;Yhm&J~@rbLM<uO;TQMPm1bA<u-Pc8u>zvnlHUYfo+vp;`PZ-&8SPA=dy^Zb
+1gXwg&{uK98rcQhuN%pe9t_4{7b}1I*D@4Rz!7F!R%%|#5hD?Zcey_e2sbB>t?^VOW(<S?XQ@(3RI48DIH=n`9I-K)o?yt;D}Q^
;s_pZ)S6tEF@9s5hD+|rdp*}(=iRqV_?Xh=qEgZHf0~e+X|o#)<n-vU+C<WTaCZVdO!#?L<P8I$(Q1K@$d=)}A%eIzaR0Lbx}ajT
<T3HUE6t@jZK+`X!GBXwh{0#Dc?dW9!N56|k>yakoc>If7e0c-hf1VssECi%wKDn0v(VsB-+&?DDR;Po)LO~kKaFpuO8fFNxs8s1
U2bvX<`{*mT?r-S{v+t8<cnRRnXA;&21Cd2!=8(MGV@3s3y`qCb|4N3?tg2+&Q?8$&qDXwVu8R<Kh7v_4ns%B(R>Ddeg(tqy@xeI
Xqp|7O~nfqxL%$Myqp)?mm`8J>5UC!p%`4^oqs#GFtp>t$;ufjsn!hJdUr)UtaN!+u?Xa>Y-?yXlIBs9U3U{AFf1rN0Vg<b;VA@I
qbX;7%Az-cf+W$j8YNi8rA@{{_n_oi-0m!cW>aE`7$ztYEh1SnHK@OL2v+W`I|r(?$f6$liA&62zOjr(f1INM)B<2DGh;89uaFg3
Em7#i)z#LYL~vL@3Qb{LZi-)|=l$|&^fg$k@^Qw55tb^R<~q(gCfKG*e2N%c2H2!M7BVF4q|5WuQ^%l=p+BNhUS<pSh`|E1!mPSx
+@EI_(T{mY=G^2be9zi*CGUwP#{js)EUiJjjq9}zHlwbPdB!E2-t8>!aa!N7|5!X6{bTfIn3jYgQ%D3qL?l=5o*2PId5el9o@K>Y
z?(<-MW1M&P;}GB^-L7Ym5e6`KDX%6s&+YGqE%^ziOR^VY6>b_DTOs%UvoPSs%Byq<?8L^M1Ix%oPIO{YX6%|k~c~Qr|di(UrEyc
412>kJd4BwC-~FjNfl{1q*;c#2`s#H{49|^rL-jkxYysVmC*_)USXspQ-@~GR<Bu!gNP8?jf!Ew#K&hlTX)6GaXbOtSb!x9L}s;<
=?mxJagdEtb7HexbsWoUO@)E&)NZcRyQe3r<4Kz^q>h$Y5*rf*i#Os%$@8g#_;I;~zK|jWub=dxbwg<b)JD(JRxShE;bU9#U^~h<
cIT$~WG3WAE^Uyr*kbMeaXnY<*Kh_AklInQ$R(6WSi)umy)8VfYONDT8e-1KcmFIq4&_-?9;=%xGpp2<xeFATEc5Nk&g#&C{~XPP
g$W4u1;Q`Q(_kRc5OH^FJ+D--XOZW)z23v7t6L7~U4`-GRg0}^qQHx!JT{H&L$HfB^u0AsA;E`J5Wr7IZWfY6l-oy3V`R)xp@1sG
@Zd1PI~ho(B(S@xlN$#p*NaDEqSnqdx~%eEeqmU`%cEq9q-M4#*cjcAoJyVqY{S9v7-Zun`yu%%K)4ClDf!1^8G1;=%ZXQn@Gk#!
cl!u-a<bVCg*78DDmONf*>0|+{A$PrbxZG9`@mCU{muO})O1+2vc!%u=c)>Z9)`)$*XZ9Aoa*Se3y4jcXb>DSB91N8Qbft5Qk<x^
y<1>ZOR1PNs=yN9M3G>47GoMeVgk1r1FmUGIywSCqzyxXso%Ter<!nZ8D#nn1xWMON!Q5*7E~v^w&Sfqg=TZb{!0XnP9E*M%neM)
OwNyJP1_#|maBZPRRYN?6~WGKAQK712gT@jXRves(bZmj3Bsu`4;Gc(OnjX3zNCY)HJEEZy4(Lq3wX?9(D}-kr0CekiexmkiG!jY
ExQ)3o4riwG<y`H5p<UF?tpa}MXEkaC#alGCrYfY?mR8wAr}jIO{DLHpN8@ihu<cz?R$=t`iGm(yjg;^I*v%>xo`eO6G1npOcIM9
{vg@DlM9;E@m=gO|A(>CW3B7C!>idQk&0!UWP|N@Zzm#|Sf%r$Yp5GY72~G=sU1<{ghDDaWj^;Vho2##+$WdR5;dq3iibP|2aiY4
bHsf$a`GQS{~WRZ=Q}&B>p%&RBJ&$$<lrPQ)vy;WyJp#ORJYq&G@V?*o;-JupG0L+H%nplc70*?1G$wiS@0B#9x*?QZ<E`?a!Rr>
><>LUJL+MBAvDP`bt(-)5~bh=q=(X72`2kIAV-drnTafy$A|p&CFry2+4O*f8%vvFZc5JmBO-&mj!eTV;PRW>vMr>LQ2Z8g)hUzM
37BqWSednUptT=UmXNX2bK7GS!t(LqsVT_*wrlCAubk2s6jttQI=6*wJ4QJ-UoCj~aQPaZPiQfQip6U7n{LGCm=R`UUa;z-zjlH^
0OR0=s#8YmgtZlyAKIkAuQ*$x<8Y|5C1r*<@d?jImU}Xge)ufLq-l>BfiC)wT~aqJMvHvRQQb$2ykONJ$cvEu?Bp;3Oi;~nP^{B?
8j=i{#PinYAvk~LB?}(!`k1dce#k;CdaHcym5|A%%?rFi_v6VkkeJ7%RJ;)Yc}`lOu(IgdU#9>v8k5(RSHw^AIc){;z?XH*fHzfU
SPbc`!~nPXE(w<KG3<l&=EXTd#*@-u0>j8vru1r3s(Hb;o7im2KCvEQ&8&r*{Q@<IPwjqi_aUyR@F<bTivXtI({ts$=dO?`7r4(N
$*T$}6N;1P(ogO)7S%SG({b)52GUt~cPlX9<%cTsAJH%Qt%c&FOIgB83A_oggAzQ7#?06ppfL#^5ap)JIS1%XE?2+^wABa%Xe>-x
HH>@^DPmFDhJvjF@-FAHa1df|qJ}}M^I+>_VfB=39d?0Kp<!d5vvu|_%N+He_Wuqw;~+x?Qhkhx#Mv3cs|e1UFRbk>D$Q5&K-0hO
1PIsk)FOICPR6unFhUnjbd6uW^9Y^QucuGSx%J7hpZ>zeZKY1}|3eo=IkmXQjY8z5_Sv`yWe~$(NFy85eNN;!7CG(2Wr_N!Y<01t
q3MT?8UXt;PxhSO{*_i%!)hGpA%Z0Eu!hc^R~jj}#+lCh{>*?QfkxymAWw&r_O+V*T3n+YaQdadg3*B;bUQer*=S}P@_~au_C|MP
pZowHU6$U~O3?c%WL>;9Hp^|90l}G3kX*R?$(ZSUv_+5M%un_%@~+VGUuN%aaq4cI??l<vq4l}*V)Q_~>`KGGAK(-|rG1Nx5}!^A
t#4;k<95?2Y4mdR+1R83cnUzlCCv=u(}j-*z=eOAO3lvpImj5CkK=Odnm9~g5JFC=L0ok7En~>h?CV84U%OIe_#Z%CP-%utyD0F9
dMO$I(yJkq?1XVQpWF=9aid&Ky1Or7<4gH$t$8`*JK^;;3BxZ)H9GX_vRQ)#(q<H{cODF@6%Vp4Kto^0w8Kbq*XGC8F^8U?Js^Yg
!rxXWlr;jakkE3P0kl^~mN0wzQ^@_bGAc99<N`ERx4fH=l}qXXGGz>BPxn3o;+!zPfC(6cawv_tVELOeX!!c*6Hlg~#nTDDfXr#w
y41EJb;w8CXzTzfgF()$ZH7nHux@TKV&Ld%z+XXc6%Um;Q^VtLTHzl6tFLeQq?hsNho$hW8pI)5w5V$V+;5k0d>7FE`DVPqUKCv5
*+IMf?Ws9`dI+X}qiEGG`PveNOIN(!{X#15CHrg3pmyAxOeR1BP*p>=TfXwOcDLX)s+Sp@0PQL-q#OY;sWbe#3rqvH9*+Epv^lYM
%q10BUje%opg)BMG48WydMVFnG)m~3xXB*C>q)bRt8Ium(1m?Kl$aigg?V`%v(1~d;<3LO^x`s&KIsNt=o*6@04-4~#Lbq7ghh3M
Rba2shUr8(%xzdHg<rZ*zu5K!+*^y5g;NC*yKBtzs1k#9vZQuWXb@?hh)?Dnz90avpH-nVEqke=EO0c=5x4Bd^`JA~$x}k`L5$8^
M+S}WVd{$TE#cKn^~2CWRs|OW_Le&XLft0tk$E{jSSeDSSkN7=gI*qpbB<BRFW{~r{*qrN<B5I-^C-^($ur)%!QC+r#d5ZtaJK;M
fgvHH?N{S69HWTxeVx@r4ji|)ihT3aThKqc9WtWWZkP7wGxpy5fqz{^VheGAZE!t;SS)PYt+n@#`dO{aYpkLaP!Ie{!Y$jdqO^t>
cUtM26WzeSjh!@6VR9Ha=Q?bY-7WBK3;eGt>yym7^I9x^tZK=3$776epBmGNZ=Nn)D)KZDFr(Tc-M~RS*6658U|kbA4L}jYe})v!
TJP4mM;!=uz&8vWVUm7*pcK?rnG}f(&X0zEu3Ay2aZ%Z77l&GQu2L6{u(&q)M0k#E77|FM<Z1gnC-}MhX*UY?J1=Y#^cR-gT?imv
ljlat)#xt~MD9vru0v`R<-R+K%t?{b%0$DqA~|r~Yym^|L;i&1*zmQStR8QrL2jq%i{D4d>^j<)<-Gx7iANaa%sfk<{aFRQ*1hjN
)MxmI46EvWhvIh8Y4dM})JI5`<=rlRoOHNF&1_f@h9<3K8B#+O>UuCoxvOC__Yd5RP-tfh+e-s%;}1-!o$nv{8-&)7tWx(Y4FQ)@
D?gHl!Nr%_+YTP+K5z(%l(;I`b~M|g^oj!LW7lE(h{8S{qd%GXItwBBFB6Bu+wga`khsf#)3VgBt15uNmj)#sriR?}Ge^P;EK|#a
`o2{UH|%L)!|AC1quj;%UhZdf4v>H6Ut3e2y9=H<v;vjXJ~ji4CDs@eM?EDmG;!<vW^gn^F$eG&*I5LqP8jLJ4{86;m;o&D3OwOC
|LBT$;nh3uc#nD>>z}gWRIY9<WG~)F^-e73KDZ6hIiVnL{`&r}B1pC4%VjzK-5c9&8ely^Jr=;M(3Io}^zMNmj1Zu-9m!9IuU(72
6k~*+tA#JX*X#CF8Rl9-+d@UB^-=hlbDdV4P@Q&!Y>z<sGXuf7u3ZuMMF}^`P5PO_mdCD&(ZU6yB)@`hxYVt#8QvEOz@RduXI4hf
2&Rku)K$Bi^grWKk>p%6*t<bm7h#06V&Au+1howaCM4%p44t{h69wWjw==F?eXav;OP*1o?15hE@oj+C9A9yvE8Ju9BJDMCohsk`
@LB>&AXcEP`c~w*&4RoopstD})r(9FWZ&jj%d!$wN>&13ZU0K|G%B?V<i(xuZt4xUROIAj%J7!a1xtd2Wzsxed;53mCJ_2-YuP7c
79)WsojXWhNpZ%1F&spye+5?TD_&(&zyw|-vVX7^7;CyXB83Q1Jjy~5PrR?>$QP-~-;;zf0vgCvji4(KHL8n3FRCT%%X0mV7JOP?
69S!+rhu32*z^OeG6(G&ugU2yYX)SU*@G>dY3|iRxtXh62ceX-i0JcTE;R{P>tP)(6ePLqLKP}vWXQ%!-3$TdQebHHay!L*jn5b(
&wQ{I6#|v&@!hY+(plZYi*cHj6XEKIGeCHEwmqc=z6{!m38+K++m=-9AyU1fVCALj5n(Whuk`DbRz~EFc}M#iT4kx^r`Fy8@TCTp
;Q5KpdYz?|IlYSR{-d0Ec+00XIDl0i!Ku*`L-7T=MBSvXYqGdP7ocR4PA8MnpIh+Fq4pGgJ&;;!f&=EQO>-CzZn-3V!jm#@bLO-E
ZuMb**&a2kcy&JISO(>XjTWPU&pcI5KsfqD&}Q=bV=^7;>BY(Hb&Q|L5`lXlSS2R;pI8NxpQ2^3GT8fpbCg5Jd);k(vdc|EQ#r+s
MHD!|Eo$9x(<4MinUZ|;jELcD-?p1yL-S!q203r=SuF(G@F2??x*kWm`R+`q&0|)zpvN|KOJ2<=^J5ku$%K8uErlo&Q>JKCc+j``
ULly63ebzumI;f$GwPxp%-iHk%CpTnpeTLQ>5SLP-vSt)xP|)!x;9s9c%VpiFJ4HBnEu$Y@g-I|QjXf$@}W{r2q`$to5kB}QZLV@
&wn@~O|yC@<Kx#M>>NEI0LXZkALjA{S{|Z~!}b*##lW0VX=DI<r;Pv^wCanZ5t=H~TZ1{FKt2XYZo3}pNSefh#Ez!XL-C{7B4@l5
UPVfP(xfBXIb@Pubk@Wdt_eT=^KNa8-n6d3`kAJoqp8Wm(XzB3Ax<pj!D0WCX^U;`TOkpdB$~@wMyVs@Od5wwjeOIoCB{kA+#O=-
ELv~3I#y50x9J*h&wW&e$q5?)Gm8{;VEi9^zrg&l>NeMh`&7i``^Tqvvald%{c^S55P&3HcJim0Q@#N?jC@z=(VrxYk}E)ZIR&1G
G-3MdlQ)hRdJe%`D_XlODS3ir8J_bZ2l<j|AdHBbw4WM~vuUBb1vt}{LznfUL3WeQNY_|c9DH@@b1rgY<(N3lXWnJ6k{Y(z4x=jd
oEQa$d10bV-ee`&=2|bs26GIR7yo=`O}ueFRb$lmHG|=7byg_3ID9U1k{WV$>6BRA^YwXD7AE#^uionO@706St<Mol7{0fhor2f2
Kj-yEw7wbIjtkpG>2Al?FqwO1N3!tW=3v`BAqyM20_DNK;%@VEI{&Rq8`zYYrv13>PJ@gel6C4YazX`uzVn!x@6qt-g%!c5?2bzS
Gr~M5Xub#s89l=6NdIAi_dU`)#s&B$S9k=G1RKw@UJ+B49>bU$8D&pF5Bnw$0Mqcu)V>&Hsj_*jBFo}lp|#a89>Q#=2UAF3mRKXC
!K7ikmKcGB+b?M`#_h=QrU)(Bq9ISuyh3)hRHobZIKn8(a&pjipcG^#JA+Fz<qnxa_pIwm1THF{$#Yy}PvbyUQ%bXFiHbFrIO(sq
hFi%ZXJDR0-14UJq`DMBP}xK~i$&tQk&=OH{8^7m3mYRm@>L?0pD>FQN@-Au)U*Y2kkLiYL9jKhVHCE!)q}){>+j{WCyY#XC<SQ^
QBO;#R(wpygm2=Sg51LWM$|#fuh4B!fTGj(!Znel+G4{I;VTlMHu}3(7_301)U&ZCaH_FdrW6Urq-aPIZz$Zuw(^;8)@SzV%qkG1
-&|Z1(flLm0|#j5VHG|zwVVl$L0@PxG9V6nrBo7}t6eOvHY9qwqhEEg)=4F49Q8P(+4h8EMAuTiAoF%;W^}iKw-9pE(u9SrZutGS
a|hBk3b{9<W<*Ti@2t7$Y}V$t+^eppHVyQvfB8I7^$L6S+0qoG^UA=(!jzW~8VrzsaHc~J(<*(Y`(F(}xu{d$gQ%cDN9Ejp*Lnjb
Viqpa{+V|@?;34~@%jutU)$s&I_5?Ys-)3xV?8hDvlHmE{UJo|t!+;{+`_;C{h=NWEs}#0b6Wo-!+$SO;lP{{Rt0MT>rF4Mlr886
S_y{!nY!HgZOY|7?W>VFkw@((s!Fm&l|B=RcQ=MpwOBD{Ma%Wl(-=kE{l|a9r-B7S7wt8eO}}(6Asj#5quj>yCmt8PK2!|>Z76IU
x!<Ph6JD@W^0#@HzHBNdabaGsiK3yizgmJ91ruu$nYT7%b+tG1k9zn211=4U_l2yCq@ryh3D(8*_{}>#rkb@h*=;a;erOM!+>WRa
WBA~&e?bVfY_{>N8K#4zpvcj)hT3r~Uhv*k;&^-GwfWi_x`U#Q%8AYRn#!r-M#VZgH?Q=hNMgZE5WeR<`<(F0E%Xbx7x>(&XThp9
5oJ^7al#?qsyzXg?Jw!f(k<TVK#VqNI++<Ox(X3T6@i-de<7_-Xtzn)6Ex9+d*}o-KQ-dQ7Vnnk)p=s_RkZ-vUGB<IajuJ>#x>{z
dVoFtBQx^;_^L*T&5v|Nt`#D@+W$Uo%NJ+`NYn{W&LvMOLHWOu0Q`>0e?SthV_Jb%7>-3+iBN8--H(nTi(E{ccuBrzXC(Ki17|jK
WB<PW#S)>**3H0KR@c647WQ61TGS}Z7=tg%&yDdU9~+7m$eoSH>7<6b2?y##`tRxH7ptlx!gzBTLT*=q`$S_|Yr5cYF%=^L#<75b
fu9H!(I5HxFS;_dnJ+JgIjxCDy-U+R+_Q0wDOlxH4$tyNhLhRxY^?ATLZU1!54q(hT{Wu=Fdq|dKzX2;Xg$mS1g;(cE&E`1<IH<O
7rxBi;;p@tYsQu7<O<?xi(gA?#H>J_0*h`}`7$v$M=R4L*HcukOfBzS{$|tdV>H@ovIu@Gv<b@VY_%+`*%$o7vfdzuWWGuBYn}yM
N)LlVW3g7h0%k<&x+FL%YDGNngt3eG&GlIgg->XiZ&owJ2I09LRZ77aOwy-EI7u_lB2x%FIeWC;L%tK*{c9NsvgGS0xi~oI2szA@
m_0+e8DD8Yx*IFeoXWabC0K?YX3Q#H9&j3jyk87}Zm>^4+ZQoFBW-Rs6~e;gR(f_&GFJ3|I9<^G5ff7%`zdc~U#58S%w#NScVh@i
P|cLCgpHh-NUgF|Y9u;aCjHq6meWB|e<5uI<R-!?NlAML8f}c4mp)Aiz<jJxq~bip_k$!kNUwB8xk4O$HccPrABhgcL8$3P13oGp
n2sWZcjLYLW8Rm?SyQEcn|MM^Lv4vjTGl^s>GXdJQY^=)7qIBLg)Y&Q=QK6)`r#|vhW<i`(6&e%lLPPXO0hd6{w_&JCof$bHA*Qi
yQn@GBV}|Ga(){iF7dSINkAc3fVn8*O&?Lz#mz@~9eqMxWCK!PH7p|fMr(v-_}HeP=*kceLLoy#8ctvBgt#8aH6=tZsr<SK&~ohu
6_#%)8Ghy*ck$MYoA%8lq?XJDq^y-(4=E?8moF@<_T9NUO0jI}1qetE>)Q1aL?*O1zndWRl3DRih`yJC0?8V!yAQh9{_ob+L^wZ}
N1nH-6kjs?hzm3`O;i6<D(~s_5g)@cg_sLGhF-70T-fw}r)aHTR$4SOO~8$+QVGzFBJdjTyzV)wU<B1pT!&|_1V53zb~fCodGxjk
h7m^&tPou1RDfLOSUp%CarKk(=3tvj+$Uk<`Vk*QyG^4W&g9+|dB!4N?*2wTxz$V=FO!CpEmTN?63--&4}+|*Jz`Fk%$HXv-%HZw
BMnWBY16Xsmel@yfg#l2qO`4wT__<O>X+y!?gG{$K1B*FI*N+VY}dm=UZChPPutnz2qvv**>Wm!Z^BrQ;s)S7E@>(U`knnY)n}qG
Gi2cVE_BH|p3-U8AYw^bcL6GXx`p>GWEi}i6|M5vd+Qu4USVxdfiaspBva_9!=hf`!CUTEw=`3m)m!_JASF?J8P*wJ8jzD<@Eh#9
V|+nrW~vZI%fdNz;LXY?|5oo1V{HE?<;D@CktH2i8286*UpYoA;gKmlZif+_iPQ=EH9gg|sT#7nbWd;UAd#EfH&f#JLZxRm87&Xw
?QhY&UR~*=Sl*U=$je*$s`eGT&Fcj9prwyXK%S<<N3}vW&@KsOSxXllk?$=dz}H&?K&py*Mq7f}<%NGw_Ammx6Vqkd>Ni^#VYz7A
Zs`(_OKWvI*SPATI6#H{n6dVfo8Bjlsee8fyOO%%FKEYV0%D&P^Pwy18O6;O0FdX1fqp!4D21vT6M2?insp%O6>@WTjDh*y^M8Z1
y+E9EF&ffdvO#tpAck>f;U6r@Ep<_0B)h2HaI$1e_pYzcwzvKU5{!;0jgbQmXR$X6wi7`keJo!$h_^|En}Ml({hB>$)k&?bi<7a@
q>v~m?9HP$^A~W&4IqR9bVq{i$7-`n&GKKdE=-$`=Af-Sfu=f~hQ*%iSO{Hf9yV>D)bTD{S*M5eTyM3dvpJ5gAnMiS`Fdd3>cDQf
zEmGZ*VeU$5wqC7#&2bx(LIxK(A#uw4--0-c?82DYb|BTi6ZEq{!s<FNo1&b#YhB`(k>*2+hW}xZWDc)B<vO|)uPxLbLBCKa9p!z
=}q)*dO$S^LS0JTU2o`f$a}KVd6hph%+I>{g7CxFd_H&hu`B85b807liEA-CkEuYO)FEpJXT`_<I1%--*1vLQil?=7cfJO+eI^qm
5Lj-~RX<nIcLW^zO)3gt-Uq0v#mAKS$x5`0VGJ6bLE9w&{mLs6GNX$qUe^h%WdB)ke)@E0hECxN(5S2&Y;+Zxn!G96&e0R#1&$B~
qm9*c<bc&cLEU{YuDXdCcvGCD^kXbJSPTb^%#rH~8JoABV=+pNQJQ!S72#8@K1ngK|3TA!=JpGrxpG3)N$n;qXnr2Wu*y6JpcNgG
f;f9-z?wu(uO+=t&j;2&lFe{hRkO*bj#iN*+{GQ`Di6`aI_TTyzfBedw|%HMD^3^2an6jobJ}!d5`zFdD&1FoGyIV(eQu0D>y}j?
Sqbw2!+nN>I#Ho?{fWaivv3)gxm2fB0&%aWb}ZiyvUMWU*l9I2ci#T|CA(z4vCf=(Wy-2DN}yxG>*H(up(!N3IoC1IF*<zAKDJY<
e__HYX<cQ0_^T2mzpLBpG)MFQmN>9myO*cB3byXG^sVJqG_g*OMPD}mDcr=CrT@_VXE-`T?4bum9w+bUG8W>T*cWxpKpi*82q0I8
unA)CKyrX{|15xoG$b#fPz0nz#b+3F3&h1|u}winZA%QsR+c()<l1bG=$(t?W#u<%P!oQv(p)81D)UVlx~k3;>1&VuDoG^Tr6TA5
<yJzE5^|k@-O}jav&tLEK0uG)kxg=A@k}a&@NKG09*9z0@0(C*?zYXx3FzrycU8o%4Uz1oMGpRiiPm@Ir9UTeC{tW5CdqbPPsh?m
Ui?u{<>|@zc`>y}J_`BHBd0bE3?8}?rj%w*10L)dFjd{m@e2%=3uD_UNz9Bcyua=kcDAEjHF;CBqg;`+aqoQq3lO=js}yKAebKLO
T*?$3+j}r_E|ZS}PmO47wr52W*}|9+aM@_y_id{v_dM0ofGa`J|G#a4qNY{S<Iib^41q#N2H<^`>1|E9Hx@6Ir9D9cd<xTjU;gdo
eNOGk|MiDht>J~Nm#m>mM$VgMy>xGqg1(lLsFC?Zie#SqHH*!8oae;uQ}F@m((60%aYSzW(KWsDU&u)!at>(Up1_A#8HMauxI}BD
Bzxrm2-q{T_<Gju<+#)1EmMR$ZglN&_}9>?x%aqf@)o5V?<k#{MvS3RS8+nEXDvAq=n)@6Z!bc7BlV4NZJ|E7tdoT8%sAw6<B*x*
Z`*CRIj|;hI&{XtPejhUhk(fiU>e>74;j15SMaBhEy~}A{&f_B2UogZV}=g(Y$g2WC*ys<Tu`pOPxMsm_Q1~kK+%#e>%obxW8C+s
XGONKl(!#C6_)E^;{5EvSG*mZcyw4UtQgb%fxw&?+eMCV%LXR7We2kp`@244XTE-J=wliu)h_J^E7uVB(*JVb9TJMLUs+v7voHoe
JB01ye+8-m;^)UQVKu|n>Hs3xtc3eJ=!Py$(q}9H(!6C8dt!0fpWp`YOl3^y>Z8!E_@j5o+~w&$<UXr|uA!jwrkP9LA`mv)5&4<9
u8M31++X+idUMq2aY?BQ{7xnZnBLVmALW{&l-0s8!%9Erl;sx};TbPYnSuh!GU?@Y|FbkLHXh3k;6r!y&~)BDq?w?F1ew}lNe4l9
-M#R>?g|^ti`i=5w^h}RSGHc*1EDsKUYZ}Qv*{+y-k3qw$KLNCY2`UPaGBSB-qdIP3hT`N+p<RRn!gW3gAMS3WZN#vYqI+_r_PjK
c!&fwS|=bNFvsuZz>u~{ang_(*z3$QZw%0XRX4z`Z_8A9x-vzIjhSFs)^2eta#9ucX?-o?QuAgwl60~Mz`aJ;zTw@_PugO!z)SGP
+G`9-Hnv0$4&~ZE_(A93A8fl-$9+43FQ?lvVOlus9Pdj1tih4S>J$=z{K|u=!$(zLr5lt}U&}b;IIf<@;qYf#>}7;L@#t?c8rL7&
a#6m_3gLFeE}-=W!sb8hHX%(FT62Zuqf5@Spk2<Eejc)>rjY=KNhTmyf*8BglMs1o%s9vAY_Tz_uqPT|VVXwm>tTc>+Tf<v193(N
$g-V^APZ~gzGyo4Hu9^^-$O;j-Li&Bx$3@cc+X)ux@U41-H5B%(OYTWcv@~&Z|_*;*(OfTu_yIT6RP0*Qq@6Q!yOF0N_jY=rA_Jd
{d8Id%jYgiP25;IT<^Ic8ifneWY%G6td^Dn1q#S+a)$sSZanE)h4GZnK3dMwCT!QzcM5m9k?Yu$2wQreXFOr{Q9imcNPS52RmvDr
71>WOcX4b$N~QS}pSS9|ULQ~tqXGi&II~7Q*k9y26a;5k7@*Ch1eklp=ga+NpHv%q&o6(1;ly2y%ZJOX<!G@U1K>J#ro?ovcr(VL
(Ua59R&&tysLJviWdQ^;c|!wIG8Z&U^t?-&;T+9lbN25OC(XeV$?cF!lZ}TAAzFPD-KX!=cgPJM@t{2kc<lr$<Knb}Qt=Q=*l^N#
LK^n^7jY~QTHnGWlaQ5tAxj$XUUBY-P{hTy%ln$s;cQCZuBLSw?!OH42?coYy7Qi&JsDt+c@i8$1c8Hh8?fX<*%nFr0VM41E8(XG
t@WS2aR*I5ueWGTU)EsIze9-!NEjy0P+oi;whIU7bvljQ^ilvPhmZjDkOCE!jPnL#+1U;mR%j*4^wxo&D-=~g;<$*TvmH)clVD`D
^ATJ*uGod;bkLAJ?OXeF&XDJie(_%&f?6#kvYhT5u^f~i*m(I87hOpL1=5E>2QUmHoj8j5w7j{cor&a9KI@cfT~{4VyVx{5a_?lP
h2*YXbY_+Qb%=JKuC;P<#wWHz>d>i%x#P<q=06<{pe$x*lUnWs0Ex4k8HHRp6MB30Mj3g|n;4Y*P-}UE0x7{T(UeJS+;!WzJ+XmF
x(xCVXwB@@;j-(4AY=H|`78V>0ceLvvDj(m_C$_GIa|<gm!;ob1`+$whV6v0-AiP&MdINvfp#k~r)_>-L~>R)${K<9cUJ*0I-r0*
&9YdBl|@68R!ugRR76_;p+jc)Cu&V>r`YW87v+2@>`!u%pH#?&AkGr@>AUG$(G18nk<;5op1ibv(@{(=e*>}l->`f*$S@4bPHDR>
&AQ9N<jSpr`dV6PKM352o&t&LA-&j#>*opXaJj$qR-_*50U)wqsHQOov~lbL$<=j_r$wk*R7~PgZ_T7_>4o$AVZLmG76vpg099Ak
#5Ggw(&FTT7|#_95ll=8w*yT=4-K%=L(kYPL9^8|5Q|14)j<P$_b+2xXKJ~M^{PaQ-qh8qmjP07-C4`ZGd9xx8$$rFm7qA~sN>RX
VZ>8T&*#JraGiFFWo%RaZWw$+C;AGP&3<C4`20s)UX%tK3Yc2D@$UFL^0MnFw>}myiu(KS=#fFT-3Hb+&J(rvdRjbTZ1mDrlJlo8
iZru3)atO61f^wa`)EbW9xe;X0zJ5+H24!r=*T46lHSz7u~6eb{vkhv1)Nl3MUoT>?31Pi9HJ&^r|&^6mLM?QRmJ+^!3NJDx#Dvc
Y?{KhHlv+NVD$DrnSy)@+xE()I^L-{^tnwy760GPh-aM$4})#oyRf_WBb_+9(-p06{t_+XVKHa4h)h_#tD-Rs&}mcs=6m;++Bj4t
7W**7wg$bn+`h3pF^NnzK_hBWAC$2M>um0Yo&Ow2pPXQD5l|*T){nY-FEYz|*zh@IJl~MbdpSY}e0gXUZ3?m&!?&4$welCpvtC)e
H^z<O2GogvA)KcHv#oWIX<0LcIXfsm>`aXQ@f_~$_hvt1af_R=UZh%s&bw}h>z(%un#aH3Tpp;7$rO2~rF7xJ?2g-ZCmq6L1KT7C
{j%$x0POSP{Iv>848CHnCnHLFI(~6~MC=Af;L9=fz);pQ4NuvsFV4$XK!b)qC%C`1G+>c89M2yy`?B=FRdD6*cUB;N@kh#iH)Y*2
YKWcf0)t%oVxjfk@d!YYNh$+!o4e)eZAeVZ6|pPD5mVl^OQrSa7@se<SeAHXqI@eZP;_6m2ybtfjhTp?%{=Om6W)^GI3yB!_-yd{
sl2(2NEaR~Mw}dkhzhtqsT98$af)s&>BvvrP$Rh%Q5Q4C7*G=u2$tx)Fue7r12CpGUuI~!ZRI9+^TU}?+D(H;Mdh&Z1fbjI&q0Gs
bL#=a!@IzfzvdyYXdzV@HVnJ2mw?{0V=`V1@U&Qp=*79{uHPS1ogW-yQ8#?DX14MNiEuyQN+Vl=y!jUp4n^W<yP<T&v>53%TdJW|
K8V)ZfKdOMzi9;m&O-4CiEyg%^PSl(<!OtEl{6PmTzrY7y_BxU9m1a?KD+FMy5Uwr%xM2J1A;lB50AZc17h9XUfXLq|8mkwG!x9q
=+V6TaE4K7x9&k(iRjoXBi0ksEM`Qq3<YbcD4v9r%Nk)d&?ZU75zTAT?!YCcJ6QIKkcuX=x`aG{o-@L>8w0~tdh72ZN~(@UGGPOF
-HPcApw9f5t<4~JueiNYOq6ZA^)V9M8!gBd2?5I^C{+HgOo4C{y2p!Qw{{xJ99@)NwbP9gy^}ROjY$TS3Z*;Anbv0?8NG!hM)z1s
9=sjDT1u(?>*O?0?LQI~?5Z!D_FQiJ!!rz$-Ozy~!@|UvN*hgY(XHPjHq{GY%>tpf_2;^7Dwlv_%ZICfX{kP56)3NeV%bVmnTlxc
I8}FJ4HF3kgcAW6BzgUWv|%W3!2@&~RJcvdgD0Bs##j{$7p7BQ>I>^R%NXe+E>vv&at%dulc})HKxRm5#HE)N>%Hf1P{gqWwBh&$
fjj_{ioDZfd`vinRR8+y_@1@%SoZm{=+l*6s#h`Ai}dPPEy-FPY)f&fawh>)H9Jmgj@3A7=~ianCYp0vKWow0(7L{-)i3G7+lc$#
>rZRD_F(Q_vpzkO^@uGr^=m%J{yP1@Bq6Lz8AhF+GT9T)HIuyZ60m}}&#0D_X_m)xf|b@!t}?6Qk6ZeStUeT|X{>cglKdZ6v7Hqp
9CyO(KDc0glHGH88MKg)Bfuqq^4CCH2$nTXYRwhiDtw{H7dxTQv~7#*FBY^r71>NK-@}ayY0hFWuBhons?Kn;Vl2Q*c}`~q_97Je
&<680;j*+T0b_UNANkIC3d=o^3dgd8VsCdII}}e$bZ&6qxx8rz#>B+cf8H7G83Vzur0TGU_wQ_d%=5VDT?iPbPBn2`LXgYN@30%+
uT!j*C1sefRTY_Ji-^AQC*B~UGp(Lh458}dkR@ev`#CH%*cM&{O*la?>_!(n)@XF}I{VAqr!Pe-=1Y8#;=6*gUOIrBqo1hTgoZs=
tq){TyTpScMr&N!32t{ybh05=_o7&Ls~D>?_)(N*s;1liuQE`N5mc)`%ZmWV?UHzVN%>6i+v+NX@fX<zpr&X8tU<vR8a&6DhNe(q
4>^7@>DlTI=Ftlr*lB7tZsy&p`)ziPA%gM**n6^`DwCiFin>%(D%bQLb_u1Va*4Ro4i4<AO9ibg_-JZDa1|93|A{h<7eYxwA<vTT
O$7X4-pBqV=Twe<<(PWHBe;LbCn>b^E?y*zmloE%l7eXP2>!Uvl`d4tX*7D=`u%Sr9DBqjRVLiD)sxV-wrI8}Ay<Sf$~|&C8c{WJ
=Y0;u=7`nd#ahsUGc;0g#&yT4*FI7W?(@XuqiNFG?<iSYafIw#<I^GosG-w`!P|PaOrqV8Ns}Mqn#hAmtJ0&?A6l0URl#|gblI2s
VM{30uhPIq1<(!aG7_A%sU^ODqfJ<4#hHBY_t-h)&QNU1<|UIQ6*nG5liaZ^8#AE<T3>Z2AW@bihm#2(_RF2%{|1`ar=`RTcgJHb
n@)y`p4cu2h5uP?nTDzlD)w%GceS7s)lj2Oc{1O^scqswRj$qn=u4rhV$Snx6~+JstpynG7Gb0+FSS_%#I3#{iVZ-bs$PZr*Ttjg
-Z<N?*iai*mq;}$^Xl8!^!uNuK3tHms?f9?h(Uy;3>Zu&cR9~xKY)v-5d%Uo0?<N71s39NREIZHud(8fL*Owr`2(K~%@=e`ta=hb
j<~C+Ih|-mM;yEeK?t)q@0lNEzEIxa9zMBuM>jFw66Ecf>|s+bC8F2gxs{NeP${m-Tk-QDNL2N)r)C=N!@!g9vu}d!QFzsLa>8XV
8NU{4pUNBks^flqnlsqwj}b=j{X2IY`C=2F%!Pv@0?sjR*TFxn!?3HjF3ZO8)=tFgLJEeOFyr8h!<xtvv}0P{IFJlTTzfi#sWF*3
qyJN0=(n>l&m0d3V;^*R4Y_Zi>Xc=mQ$D^OOLB2Hs64Unpb?e2SWw69g|awD*<-eOJtp5iB~Ek?H}|9l`8uhDG=CVbV-34?Y7&`X
`uF)QnXQ-U3lkoEeK|JQMGM8bb<XW$0i{u0&!V3=)l$Zn(((!0h<)<O2*F(Wp9*G)Bv=+!CQOm5#&HwpL!ZulZ!}QW#Lh2+wHW(4
_;AcnSNJv#;(s{|SPzGrhAU|YZ=b1ru=-YcvAc)S6?vYZt3b$H9=%OuPdvkHa70l+U{Qrr57HfZVc1gg40{nR^J-)k>f<Ug{^{{#
p1wf!6)O!vSHP?h(0&TKv&os+iQO^ktcJFq(XUT)Mxa!nN|~`nf-?OYCd5nyxHyiaVS4E`)2P4rs{S+c<{ryc{YsDPmNP0gvaRx@
V%kX`SDtQqv#>pv>1pq>$$HRN=H7W&PWk-Vs~m{J!`aZ3P1xz%+aSm~7HZiJvFe*->D7F32vgjJlZFczd&;ca$|la86b!8^<Ni7w
>I+2X1J+4Dj>!GTIb-PmE{!6U*}Mjqn7bHmfjK~OBc%Qx9HqKOL>S|b_vfqBHZ*WV`WXe@zgzWI-8J?wUqTx(_<SEv<2^4o;L{FT
`!qVs?dFkf#*?+OFZk8J(@vtUDD$hE%4PGc9fd}AwQua)$_g5?a&bFf-n?p_Slmh|M7z|!3*T8$7GkwZ2y6GlVktgP6j^2?h%D0}
8KK6G6lrfFCxBaNST(%ER^7}%BJ|KB-!oTDn8wQQ2<?R6g4&L4Uc87j!&b6L<%(>yQmZF@Q{XvQyAaA@ct<cYRdFH+&3_4p9!R6Z
u~FXY@nuJ4efP=F?QENlZfQ~4XEARsS@oD#q`+8anzPasw0Z!SK&J6Ed9EQl$<2IABoRi4`i?c4Ob-bDUM>($3Gy8P!mG4h`&(&L
Mq{+vqYLALurYM8A7E9vld8pbhWxo*-S1#kZsKgJ#4?k5^^V(ku)ujpysuRiocld}Xq8!|W>{txS{-Aq^THS<jN#T5f_aFk8yVJp
+i)?2OfS(^6N_JCz)q+%@9-Y)(PG$H(-1u{J@mkjR>{LO>y7L3oAjsgPCV<xq{~w-l29xfO0iIQUsobUfnlu{C9^c6rEhOOJ{L{^
4#qeTjMf({5LwIS1zOp21I}xKU!|AWGJ$FQTPtY)EU|>sFMrc_Z_Vc~jp|{9to>A-AQj_n%|eTkGc@~^8yiqw^g@jy6Qr270=d;a
^{mDaYg{yfwFI&K5aHwU@^51C5q1XEn!`&#GaDw*w_?U_z?t|g=GuR8m&?YKx2LR3F^3`^VIbo(xq3BTAm#GbJ!x4Wve+|mw7wUE
O2k!vpt^VjauRoR!qP|6<O4U_JbS;QZLwr7lb#o3b@UH{6}YFA0Xt*Oxddy29V}hI7!lAxUF~G-m^}T@<;%sHce*%wwFD)D+K#!r
nqf&nF9(KaT$OPdm*ok1{%ZRmci&f?yLmbe?DKWV<Q&&NrKuu^*#r2QFz$jYLALOqQf>;t=5xkufQWa&*Z(I#7ImqCW_0x-Snq8l
DbnuX{Xk0}r)2nqm%6UvQd@#?n*Msen{bNle})>lKrBqS{98%$o6Dp%7jzqTH1&d|1cn@M5d7>Q6mdBS&S_o%R~L?voSwGvtDE#N
11umpjPOaH-q^$&A_G<*_2edcch<G}1z($Zs<N=Vq{1z{nBc3j)ML>I-D&*NX&3U&&5r$+WXMIEc8s{#v)IZ5eJ^JpP_A|}fimV_
h9Pkmac=lSD%r*u21fAu1qkcV1O4&Q$2XCx<o9g4uRDi6)R@<EW@J9Gu6aps{398e5r|cSVU0=B8S*|UjfDU9M3C1_{mfcWdgCt6
A7TnaIDyMXVLwr)yu55Ds?*atdITka_CPNWXbS>K^LXxa0E6wK?2+6BL+DLRvq4)p7{|f#JDWE1qkhR=(fHx%tNYBx?4kCI{c)<6
9Htd{LEL5e*AUe;XuEaCA@Yc71{6UO8bA^;j|Y!J+yh?-DrK?LCxcFA7WEt+_KF>CINEtq&8tEV$I;ylnbg26`M)?SMMQl(0Tw6`
c%HRx2e=HSs>PUjT9_@xUb+*)h~h<)4I$IkGR)A0?MYm4y$=nHXUH(M_Cu%~B{hxbCrmZ7{eJ!7sGe73vlucgBmd+H?2l@tOQi_p
QIQRvfze+NtqMaO8-k$T0puipN?8*h)rjqPbNZKKiu{+Ma2ZLGH#vvf;Zy~|?WAx5u?{=$$@T_{$|35$`FD(n=54_kz_(+4zCh&V
)<ls+Ac+jVo!_<wz-+@f5i3MA=<r<Yi`x3Qtjyy$f_)0pD%Q>-8F}3_3wjPEv1-pRoXFJbNL$qA$6y}hQd06wEaq2q2A1mKc7!st
NfysJ&rZZJJNuQIbr0+v`SLqn^VRzNR^x5k%rJ8vXJxsxY+-9Wb9?+T_qmT+cr;X8x-0lJJVM}^3(+j>Cn3hw@jk)n4Un`Njn$p8
smOoUEvmQKM&*dZV+WH{QwbWr*JgX%O#Oo{cE>gNlV3mVt{3Nt{!QF4mu+y%b>IbNhsp+S*&nhDfHKuW$_oKJPz6aPc@Y8}_1V~3
fXG?zIU@r8Soa>*(ds$pbY9MD^~OB&y98=AUGXY4!DTJ#NdE%J-WRah>kJRL{7KJj6mkz<<R!68nJDn9IG_B-Q`AX)W}}l6`RiG&
J@s;ldyG6jDKwG;m|~YXqK?5bsX5`H$b43i|B7SGGjmHs5gK#wt-8M%-QNrz#Xstw-CC8t4(l7l0stcIkgpur=3YhrdrY|;%un^c
ie%6OMl{0|yMBk^t!i(3VJRF8U(<Re$su<N%TAp)bYI{1r=)eECH&96##!x3Vs-(-<mY7Ot=3i$S&woZrjl+<dC0E0S!tPxpgEbV
D4^<@8LinA*2^sN84Sea3XiUg)TNgJcsrnI7cQSCT18o^Edu(m`aD{(=hSbf{T=1<QZ}<XSGQIu1baE^ysTr<+LTHwp3Am~A1Emd
547`@|NI$l+`oUi=ipgY*#ByUAIIi^f7(&w`u$}~XkcQyrJLVNg+q|h{&YHbz)6;&6+Y?-_|gn+nL0}J^>wFTO50k78cA}3?`^k9
?&2+4wEff;GETf9{fo^gA*o^-4VA|2)#%CJv{`8Fm3O(^ziUR@WW>om>cRqf>cK|1B~AY6EryFZA_v*@`U*Mfif}6hJ1R+2@Qb%<
FBFs#*ezRMT$PTiNIdQq;=B}1)?fvi->o%2&^oJ(P@P^m7|cAC26&lm>gZKlCoU=Y4k%>l43I9Km=z`8KV*<Vs!2l3c3}CmA==k}
I>H)PFi*6bC8^!YHEG`XW~(8Cb*9b(vf&?;T|$Us1R6O!kSkAo=gEpd!?}=C=?amK^3oEt?9tkaw`N|5QvD?jlQX%CD_Ig?IUn=}
gu{7r!Y`y#+ym|L-cdB{s=@RoX$p<^_@g=6DA;_kN@gO!SCZ0CVChggudNW?4k!bE`0?_&UFvp`35)AMeHLE^YuoFiwrsj#?OM4k
oQ{u+1R!*u6qmSe6Bad0nRIz0#&iiPxP>}>l5e~XspZ5rn%kkLTQYYf95L;OW6%{6xZ<_sk0&Lv@$mM}Qr1Y`W|Ectg!BpBO!6uy
$N1ilHnU{<VrTi{Ql6lZ><g<RV90^Aj{fon++Sr(Dwy7tMundl`sXX4Iy?2m9&T?+o?3(_cr>`!9@(NFSS8Q8E>-b97exyKuZ?5b
os0mwNF=;9IgPsiArI_oL_l~2-OFre3kk0XI!@y{EcS;%NbfYxzwwE9Xm*z1=lyWf{V54$je+zL_0kgQz+&Yi^q+-VBItw$);Wld
JLWR80Bk3|2U;gJiLC&<IO?tn&(@|A)`eL(cK1eOGUoT2R;BWdw5itkU;B5lky*HM83&}T410}2JzAM{Ujr98WK11LEAr&c{U@-B
E@u3}Y8jSkzHG9AHUzoPyfk2?R1)u*{_ayPhn`v>yT_kHvrmz`?G>V>E2nn}=KACKF80b4S(XLM@&+Li^g){+^zaY5a`CI*NkqvJ
;|ECAxz@Y0`F&*?rUzZ(h{@om6l{WT;VJ=t2{Q0crD{E!_Da7!<>cN3b~9o^8whZxAC>v<gT)hrS?gt!*j@WpzDlGO_!A=CNru52
Cp=C8o|n|&2W564d`|oUb{-d|+c%qRh!;W;m@7sv6D<nfMb<T)=8CWX0vk9@dlG$nC669ka4BX8XagU)U};v#Gw~?UhuJLF?B0^S
tKozpCf<pz?MGeJYnqyj$N?c<EjI@(5t$iZst3J(h%Fq=HpQ{Rps#!kc3}gmK8w_>d^t0pf08^=t1&=qvDX5vLjU05HhCPLun(6!
H*=2!Zv(DruTo*>&kl!=f*!$ri)TjM%4(+%#NQB<t5$02S#%ELjU}E;L2sF*ky+@#Nzf_!?o~tUydfKrHG<}+`iPJ+@V2{lU|~8R
*E_*W@4wsshe~525Dili^vSHob78HHxF|tebfsldeX=v!fcn}pEf3VQpwwGJ7Ujb064=dTC##obi-q3nlRwFTDdU8{O_%Fw-}JW+
1x^0i!Mo+<Q@-xr)H&BSwxiHHTXb~f+i6ZuQK}#Hm_S?_VBb)2x088Y?<lf#-R^}e)gG#e#$`<op3T7VOHln$qBa|)N#F8p+|+bE
YLH*FbCg#_5a>b7#_27y-#S)tK~}wy(DEKaEthK{d7prp;5nWZ*u_VK<*GZvk*I6dQ2FVC;!+eG;O+iAl&wz&{OHe~T;8NG2`M71
om>3R!aIE`*T7X9A|vK3zLP%Pur?wOb6Ml`N6O|r6V<4^`7;ZBWUCp&vcN|MbF;zny*;oC(q^aY`T6qE3c{DQK92yg#O%~eTczL;
uu$1NmX;{R56wQr(@GH2>ck1gBa0ZMbiWeAo(nWsQzMT0bz*fiq&_J?^9sa8>jNm^|6Hbw*=@s_6DvN~m8|&(P4k*z)7m55Sha1I
M#r&QQyLfBWUSnc5ke{?RsNYD-U6_XGAC{NK&i^0VWH&C%SP?yY|{8oWj$#zHk`XJI6Hdc6Grv*27vrIs))FID@RAQPQ$I8LXVfQ
cp7+gF+L#jzXN_78~HJMrv5p92UOX2=<T6AosLWhmBuTVhtV4n$H$6jce81|WRaeAbz)o3)PUby;K8_N<!+-Tk|^b_24kr4KFvbJ
2XyOy-W5Oe<Z=N6_}tkPTwZq)9&ibp$aLYzm3>Vc3bht`ICXWSd?S+)0#6L&p$g_pl2iqwsU78xlX>_R+u$FHmoTEikqz875bmn7
AF-ky%0%G<vK6<U9c`CiTLUPrWa6pKK<~GoOLDTNnBW2|@f52^y1G@^C^p|g49&r-8b9q9S*WUyLz*>M4iu?gqh4}9|6)YK6Lxad
TX&sMGT~{1d+mAve(L+A6B09*ebS97k|n6fjTX?h0Q|gI1&tzj0z6JzoUJJxNS;N}QM>OHc8p#TVqZp|gKoH97DQS_H465Pyu&ij
Q2=9q@%?d#kKJX~g$d@zYg=TFtCWjCRB$Xw6D8>!1=`LK(~%fINt<?U8GLkLf38^ocd;3xuE84b*2^2zJ88#}?iKzm%?LM=!i<NZ
a!8esaIQ((UFw_r?#kQW8WbqwuGXpcXQP<-AR(8MYJcBU0k~(-P_Y{c;o<Oz<Dt^%48q7D@H!2xF?PUpBmYc6c~>E&V*mJ#CVJg&
2Nm1LJe0($KN){5I)^VV<!U%!$PFkw2kX8SE7ybaLfsd**;UbqRBsjyw|SsIbD*FWR0PgnYa4^^V@$C;%5r@)MLQ%B^0mu|({*;l
-Qnfxr4|VbKD3{odhV@AK7#yyA4V(dLl>%2e`xxRg2je&7l8I!D7jHg0@XgGE`5{|#R+HD#`u#|!h==uMh9DQ$5??lZV}Y#s0FNR
eHIfx8a+1f2N(?cC8MOovK~K**UzPz#wR?)lR<anWJD60a0%8mK(4#2RBq#Q$E$~$s>bI|UsHoE$@9++@7vauaIn3%96`-Tsy9Fc
nM5q1MtPe3<wIvwHvEPDyF(1c$ctb(!&%)*%(<30(ru=d0kk>}6bF!B=h#Mdr1-gZ{($gP!`<*wXeocvv8JZ-+V<GKl{#YyO`^1X
@d=O5%S0Clyt&e@Y^=%AOj9qr0Xki<P;P1m&Ml2`sUy6&gQT#Ruo2rV@wk2{ItOI0f3|&Q(ih;uc;5G@GT9isf$Yr;ZH9w<E=H1>
)+u>3;Pjsup;XGW%*dyvEb}!E!feN6RI*DrNQ2fjN^31XZi02>Bue;?d`T^<IB)csfhFj0j93-z4%e&sX?B^96gX^q9wrhSHVR%D
MYHM>{|Jpqu7BlADqlvtu<Nb5$Qb;Q54-ziT?B*9$^8+0*@uTf-#jU-1JB{z74tF>vrzNv9<1>D78AY8Ae@W$19KB0j=Fn5l86ER
Np*}Y&btw!wYREawcuu-+*$DnNrQVgZ*D(zo(~xaPGF1*H}FbVohKmjbs$Aa=K!95<VB7u(w}Pz^^=USnjD3A!r1gh0?e}o8_R|n
7+rmJllov~n9aG`3rre^NeCUz8i#QfxL(vT_n?LZdOkh-Y2!Y84%T<Gnpezwj)G~N=y|Qe8z-%e(zQ;5fW|1$G+1KALz_cb41{)s
wfSiP2)$zh1(IR(8<gQIFG|GHCOyPHZaJEJK>0N-y~?IN)E*(KNr(C?s&N-oK|Mj9LDZ%UAD5yocd)oPeEFo#LG@Il%yHPPrk+>!
H&0-uymaaNoE=_8!NSj5El_zBY0vHqEEocGWkR`pfkp;#`KpsKHE(If;r|-RBx*<U(5Fs)LFV@%W~zxnCY27?xA}?X7^RO`*F$V6
tz<=%yq=r(EeJdaBNVIipsmC??^}dT<}?PIpT8?HeP{?3#_THxZ0)Dc8qsn!F)yc3Jma-{RX>SCLT-0MB6Ea6DFsryr$Jew%TKG1
u*_oh*8wuss~Y@T^owF|kVvypaN$Rzd9VUpl$rc;2}Og04cf?WU2{PPMF6P^<5Ljaxr|-YptH8LkLTimDdqkp$wy2XjeGs7TE#OB
7vkAlR)3%&h3yPC!<|4Dyk|V$&@9++wq60^nqobtVE5X!l~%by<n=H3I^U#5SlgTa9PqS=c*Z64bd>OB&X9BIV<YI-ZQ_f}Kg=uV
54T*(O)t5#N};E>@2Lc0Y`WHFr6YE!jgCL&&wkFph$MR0KO5x2WI)!t9w$`BSA+g}>1R9ko$Pxc#XF8`7$<U?Oxx*dz0j$4krroT
N`jX<SBg>&Ac>f&<WHJ%zvh2pn^e~9GR;-7gnAkP$U6+&_AoHI>lrzubpc`-=m;r8C6KE@WygAZIcyw2`x{N@CxmdC5zBPYFY7hk
G@7*dDB^lQ66$5nsiR0MEPrt$*Myo$=`%KQ9pF#k0!5VC9TQMHsO0qYyNb6H31ph5{<|<~To!o`{_1S<;wkfcmp2lfYw;CB{C{En
<N7+q(gO4j<#jhh>&l2Y`?OeMG?vKUNiynpk2S<N;qFBS-`^+t*Cz2QIy0QI^PHN9fPW<s>7ZH1ps`-?mqOoRT^o?{h#}4HF+o(3
Y3u9cURjsU+)}_UWl)YH-v2fovVpKLvN0{z3li~?4vc2SohT-u=h(IYglzEum%(ane=aL)eaEeLU*;Oxlu&!6%MD&1+PJNLyZM6l
gH`B+WvhztwYt>#1qVR<nePq=AA5v@OPg?if0~va!h~?ZKBVE36|cxR@eS2(Yk+Gxfi-cTfq)&}cY7^LE$d5cp#!F_?A&bh0vhP`
QvB$aCV{C0lmbvb=Z8Y?-Yfzcdmft~I1z0Uc33cVWa0C6K^K##il~+)&6S{3DCSJ&d7)g4bNS^ZP~y#u-xp~A-%!k3Sy7N!mSq3)
AVqC9>+pEocQA!7+_hbshb-WNiN>Q8bNGK{)b`dL3+o~6DKBBDs3V{^#ugLigH30lNicOIftOn$P&3x*NNN0%GA3k8l!bXGw${>o
Ry+!a&POysm~eER+aiqRQuF4x?0Uii%YmL&%<SLvF7(?7P@q)+h3JX_W_kY=(lH+0X>q3xei_o56yU{fy?Ugm3s#%NxRvVBxr|&h
PUhh?_q=JNIM;gE$t5&7UV+f0A_J;M1DvDQB{xSF(S*C*%6idNw3kpd7tM0!OzY8a7^;77#`=&?vU1tXeGuRNi(%_cQhTF-yX0bk
`z0fFiuH~F@BN|p`7w9W0?egOVr?l|aMo{ipXqJeAfokzjhlS&6QJ@KdgE*IES=2Sso0xZHUsyDzho~BSoVuk9HuF^R+q=`5}Smm
_;{=U4=11r(h8`0j)(i`g6L;3aIZARh5Zp>D>uz|6BDxp%9N6RWI+SMH+%6FV>xa7YibC;CWBf5m{93Y>veR|qhddqGh>!mub?y*
U#jaG*6`qEAul9JSQQ=W{r~Lk^;79sy@xYIX{(a7s~WQa`82~!vI+8@{oTW&>PMN%z6T_Nv3^J7Pqc1&kXz>(9odqRBpqJ-dbwZW
x3z+4em8RjYrG?UpT?V6=$&Aco|Z1Xl1{}nDb3Y?DH<rL17(nMM~nJ_gCf814iQKQ<fqMe$XhFXcx*hYcY!<7(8rmz+R^<a0M54X
`t+R2F6T&7EwgqWCp@6j1>)kU>yw%JPK{G`poiEr6C>DY_miJXo~mpWYh`5qY;1kuQqIb4g)`vd`p=|y_NOm}dNT7LFGieGW9)tf
JuNuzBley)xEHBCb&1B1Ss~ES8UnEjeze_wl<sjWrn#@zJ${ovdQBlWDo-*mnlA$)#d_6Lk~{HY?#6ad`;d}ORZKd=JLNQD_edY~
aS2#x1Ka6~rGk87soEaOVV50wnQl9oJCN$W!~}CM=kj$}#f%?u7Phhv1Dqh*vDfP&>HSy&*m^YUu^iuMO&HlKDNwg@sJFr05Trtw
pWyucXSsCuA9zV4IAml=<k%3e3h<Qr>(2RcDXXdGyQDA;-kNs`cEl|Srp{|h62)-w>7WgTNztky$$jGtrQl!X0k3v+mJM3&5e&XG
h^-{E3iaNq2(^2;Bjrb)MT6Ug%lnbWSTdm8eJemrFd}=)VKdGsi2{&MiYj?G@=b3v#MM0q>?pf_jLY`UQ3+X_EqrIT-i_~^5q`})
GT2n{pI4BthS8D<#JeEp8AuTezkPaY**-><w>nmWfF}s#>yq5J;=1{-#Ix!Jx@LQn*(MO0T2qVU_Da`@1RV?rSJXrm_JcA8A{rk&
{6Pi}BXK%VTcdr>V*R$;TssldKP6rI)EI!HzchPmQA`cb`$U^EZ+JzngdZ7q-hSoWr4@SDHULs4q)&0y_F*|1?Ik&cI?RY=)ye{6
E;j7uYHg739brlt+T3WM&#=61&>@^d6_aI`K|**YUQA3=uWLwHa>KkJ9Pb98ncpM)X&|!GGCfRXnN*?w+ZIUzz$fG6OLMSK58@@{
s&3iam&>PbpKaTp-L*^*#a`kS*xCV&*<m*KNWfE;hXt%7kzzoLd$nUSemru3bCOitm6E_z0@wI{#84Z6Z`n=Es0sp1oCD1-8NpfB
-OlPlF7*{#R12MR8ITQ00UMs2KGj`<GU9XEEI5!lFB3-1b}sSsctJpw%!Msdb35mRyqvzwb~#y5Afkxo9NX=9?4^p8XloMH{^SC$
JBku}BO)Y^Uk(Vef>WxR04))TZ}q5lBE`C@3<#RIlwsK7zpaYyhFCFK$r}VXLp1zruzQ_FM$ftwX$zsk^&RIeYh;Ra<C0uKsQ5TO
?n$MvtO&G|IBOKa%!*8hJF}EB1V{<8iqac&))Ex^FK;u`VpjP<grN}T+ZoM4REajrVBRDqm~q~%o^0u;!sG`Rrqd0_l&eM9-2G(!
&ORCwkW`&2#8?uD_5ykD#FZT(I-*n4gM96ztX}w=flQ^Db9&Py&<imjSY;?<nagG7#XW&F1$~++Kk>W9zUBNoW20x07ZRI;;Z7(m
gtZZhe!EnJ&uR6()BOkT4W%#AmXw>B?_W&}!Mb1{7JT)%$gU7no)$yNhi0-K9JMt1q(oH47Ms{}?x^rhnu%YVow<l77J;ph`oJTM
con*q+q<${>aEF6J!$ogBUWIgu~NhnsWlJ1ghl?X@4%ucyYsRxPg-HVlH@u&q=u%f)n+OSM3@-W#S&dD8ey;#AYc{=Qtb8+jKl})
g7tQqMu+*@DE`NcpydpDe3ax?n3p9LksHew22yh!2bn%H0{Vq~P;v@5Q_L+ht}4<dW$Cg{uwVC4E`|cHfg1Oe$8u0Rv&E~LgeYIS
Z7&jj7%8})4k1AAJue)DqrU&LM!|q#NRqKhTFIDq8esF494;5|>WYJUJ~^1U&0{En3QxkrRAlA}E0>1dmrs$tvLgi0h_0#48gz(9
Ty+huBan8rCGz)8EcjfQDttH-k`$~E{go^SBD#Ofnb)8I*q+dJE%_M9A8KK=+e$<2%q2=G3VFokWcDI_*>|apq(ge#D}-SG@Il$Q
yIpk3E5I6+?3`O(L{a8DU}O<G#aKX-I}}T(p^##;TC9vHK|E$EOcGA5{}k&5Aif-FLc3~PaDWo)I0nrlx+B3QfkiE-Dm|K7b9XOn
8l<+8_ptqZ7*Gk&5PADzPj-Qp3uzz>&fdQ3EZ`>a3NoD^s=1U<@t%rtKve8QoNwoZ=A4%)bO6=%@cT+Fs6Bd&sh|r;4^qlrMNP|>
xc$j1MgYW<IB#RrL|Q@f6(xuK({l543VySuyIndN{3feswEc7ufzo6rd43=3xBKGEPk(CtCA>5KfSsTrfu>??G*Oj(rp+-KYYa}0
j?@pO3{t=6hx+IY+BF}V%?<objf%upo{Orhk{2U=-mrEBqjrQ8-=eF+w1GO9(lStTRD`4!!MDKXpGXV?PB93$4Z=LW44hA1-T{`d
Y#I{T^?2lwRvOu9>D>c;_2W$l?O(<^8PnY|3Z|E?wik8c2|L0YuUMqF)3xKj|7^4IwUavR2E61OLkfulcFi^UVG$%=l+aO{bl4vV
tcY{b0o_JrjB$*h1bA=E%WZ|6SRu4piG&SOqpH++^H}NS%kFM(T>2_g<o4>p>v_*cQt445%Ua%ZWt6ao^rHPF{*4s#k?Tj}p;ZB$
l-xVo{w^%+I66F)=L!;{knxyPK!OsTP{j1l(1zvZ)KSkf__)U?NY|lZokULhD`WeEE2IMl=mDwTvo6*Ys&#+v-5(lYmD{yW3zDd<
tPqpV7+lU7uEhDiDlTtdb)y6190V*Sd_Mm`2Zjw;)FjgpmZ%)!3=3K&fR3uRi93+N$-Sg<nyvUu*)LBC=(QbDDj{nYlA#=J)c_$b
W>(nY%`gw|<#<iWOu{)Qyn#*HI=@GzXOcG*nS<P;7E;iuxc4m$2s^>g^!)qruX@&|+XU}aRXV*46;|ghCwW)9b@&8<bxqB5<+d%X
GUN|Gl4(n|v*Q;^pLzH+dlZK(MFI{sh(hs{s9F-CAGIcsT@F}iuZxI6aB@S*osi0S>(mkdDa0q~Q6?nkfDLIhFQ+=)Zx+O`v(t#s
ev+=i6%f2pBGr8soHB-!yVY?h#8!_ip>j%Wi0g)~c-1&m?5JaYgXqR|IiPwh@ti@U>&5DsH%erJB-p2os++gUoqAc{F7M_`<)47a
hVoS$Sc0h#y9M{j0l9$UaIIf&7m{UR^7Yat{lKRjIa`gB6@@tz?P>iJG;IW?0zqq_iuld3`Vv+u|8EK6<Kgbc^Q5o%HWxQi3hurp
BM8*D-;1haTCh8M^!Gyq5j0ZglxMmbNYB_^4~O0`nTb8nzvJ`e`xn7<jy@fR-!budNPVrI$Kw#1PSPKpw4{fp7zvA?S$7Q4ZVuhe
yG|sLR;cH2RXDmv{L+!SA@33}yuDr>*0a38Pk?9jCpZ9D(io)Pifag>3!9MGrUzU13ayw2uzTK8)q}N42VFZrE!Gs4JExR?a$cH0
!mC}^4X%#h{h<U=jtr1U**jbj-{oTwJmIp#!(dOYWM?6Fs-Z$S>P1Pp#gpx#Hfr)hG~Ss!TO3m{073E_igw$YY(@(ho|3Koziti(
0XPfx-Pdv{xIr%{)H0CJ;;bQcrEA}pkZ{;s=Av|xz6LX^oNA=}D}g1r9_Qv5Shrn5wQkvEJsa=7xZa@53lIxfw*x!CPl{=KA4jzv
YoAd%Vx_8v@hHPps6ref5Y(KjRwLA8@|hRxN~;Lv;2p`uEu2Pw6tnDrWszyzZk=9fQaVci?G2_y2r`#Eon%(YT&%v06Sjo0*>lQ1
!q0n;b7_=Ql?nPOE{h+(SWama@Z0v+r2zjW$dxDT;w)!$N=znKqwX-W9rQCVAj&TuDunDLE}}4X$-sgMyX&8FG|we99<W>KC6rQ;
5Gzu>jKFZCkaAEip(s@}q73Lv!@@PO0u_m{>{nLTCx`W9u?W4e#tqZ=3cRgxHBuEPU0FbOAj=dCDPNgx;Ps69QHDP1Tr2j^(2#iR
j3<O-<mlk)a4V8T_j&=z2padcs@iRmvIo<L3OyJumoA$J<oq$L^8dD_apuh(egWYb;-yC@XuQ?&?93#qYX)48Lp#{x)@;Z`@Da-J
L$XD+5%U5nwv)860Os;jo$FOE8g`3TnJ#(!T*Y`$yD;q}uHqBO2eMs3Z{1Z#Lyrf0N1dxW!s4`*B9Du(V0B=Ol>}p>Ap6~p{Sh5f
Y*T(qx+JXMpDVDe-9h7khx8g*oRAr&mQxO3qTK0BuhRF?S95hxWOn1xZjuEL56hSEv88^-o38y?1?y>8Jo$pTyo!~h;<Han)e2#i
CN4;=u^@wgL;zt)?X*~90U4CB@)AoU^vU(}y>J^UqzCC7okuT`#~vA{b*xCD$Dg9FSZPk+Kif0JKbT7yx{*HW<@0CQE5qJmNY|2m
(-TY|%XuZL5_i0+)H=83be+T-9(I5F?isjKZ?#d05rq<K2sdfII>85-=|-BGP-6qIT*nu<J0!E%lwnxib=2ejrPM5$%WWTryt=b+
m+nWzyBBOh>=TR`syYSkN2OP$@jqWg%YuwhdMjtpUR0Fq#COvYcUc`2^|EioT-NFxP=K)!!Zf~o6o?h5_iMn2D?Uc6LF(<HRGy%M
oXhOq3b8Y=j2L0uVt9@oAOAc@PVqxEAR}>7sg{~tHQc68*^&f5;q8iOP1jkq+PT~BDd177juFU|G@GpXR(Ohk2Lh}5L&wMjb&-98
y`%uk^RsfkQNp@fpK%94y_G~DUVTJt>N#v+m~c(-D6vcj{Fl)v77oVY>k+=Yuprdr6I--iG2SE?gfA=>)TK;4_Yr#~1CK2wiTF(c
x;qF(WASJu0d*qDY(;oI44GR&#zA@0@BUi*SAz^g9cTNsD9#XcG?lS^>V>X3eUL`t78`_flw+k%<T#sj>r&_evkqN|=>}L+(TgG*
p-dIB(IEz=3Y!0&zvw&fg6hNLo2KWN8-l#Y%CUE3sX9AFc-c_zUiK4O{oGmlXX1`Ez5JbEQ97t~B#<I>Z3bjCc(d;@wU*&W>a0qi
BjTkxtSDMbM(QHmxOb^mH1nfL3fO-qXUmvMw{PSO*pV95j%JZs%di4Po8|>9^vu(eNlKwtHk6Q&lH;nX*!vK&spvMFI%EMyl$#X)
gLX63S|;kH8pRsl`N_mxuOJQoJcxB@XrFKa$CdhA6E)OMelwA{ERN7KzAsIxpfrSUD?HM3v9J?|Uox<+eX}K@Xx<WWt4Rjfx_qSU
Q<<YSHE@=jI3TtZ77ckrFjC7?*%R2A<^o*YQoA|$UiUCROPd3bmWI6#n*XPP;YHt95Kd2JNeO-4Vg5tn+K~7D1Dsxzd~tgcf<i4W
m=y(nn13TJ`W-8{i=a%Gh7J}`Q#&$a9D=wJGH6LN`>rdpT&b~Q67E&HLtFbb;hxDFo|~@hzdhCS6Y|<b(ay;+{oOu1LLC6Vtmbcc
wtCy(qw>85MOz<AQADy5hnz`^3~Y41;dm-F+O}(t=`l`z)R-}kK_cBYwrC?1Zk<zNpAM}=T6Ta7@7(53l{g9&S6TceYW;a)GnxCY
+A}*Z2q~j%$SkPAuA|1~UilW^YJJ|^&%dgAiLXMiLJ$L7J~;s9>w-q|rWm5#8o@@%OM}@ooYM}Isvj{z5A)i`C0oJ=jo20Si-tyV
Yyi_2R-*(-a%wz?3Z{aLY3$V=5u;?F4OL!`t)Czt!7ey=x03W#QPczV?iQdIZYk-sRS%t<z-MomsQVAdB42Ef8V)frn3KjY%=#vX
+S1@=fsfK)6Ew#N*Tqg;<y~7^7de@s_H>hE#fwuDo1O!*N$Ew^p1G~l`uJ77ljBS@<50lQ7(D_b6)ft~4DH{mBI+vU=eFf#-Xj^O
&WPvjKDmijYF_&4D%WsO(LI|5#t(;65*Y-8@f#R<tlhQ8l|YtylTn76w5bNwUiLn6NhNGX<C%QqiAF+MVDN;n6+o%z9673MorAFU
6@>?!{{^qVtC2Rh9j$<-{u<LW<nD^(lHPPxLlg(tZWm~GVl_s$S#_hK{*~%6%r5{#D;W(`Iekgqg-4jG5?)gF{(iZ%H>*Q}v$q?n
eI$bvx#RS1wG|19&Pq@jSM)5U;y#?`;(rezXBHG@LTOK`AsH+c=7f}He%vT5G&2;cM$hwInZM`nXjApQF|6&s`?GknB5g*YoCUs}
orxs*jT2WiPCxa~0t+GFL%xkkLK64sT!SIq^SFYa0y$NDPs16viFD$xe9gOVVTd%!ixw+g`$q*5Mt>R1sPGoP56N!OnShOmBkCQ1
pB!*|IufC8yy?<o+xO~iB^GKiH9m7Z{NstrA%&~+Ht<^Y(3DO*%bd>HQKCFODnfj%Jh$@=dlfH(FB2Q9msbgRw2!z-CGL30wg9OC
mbnvezM>#v=Fp&AOM^pXiWmp|kSbSj`OU)vn%Qp33~RfIQs12E?6;Ql0lG{2yeE)s$X-)a?L#gmAEvW50~>wW$l9L$?Rps>d#F!!
5r3v+Aga97HT71eYK|hcQDYZ!ce%Df>Ew|$&`@rMag4fSkG^C?AaM=u&xHgd(B|F)Yo&Oc#dTZVgmuu!CCdT}Xox~SGR%&qi}wMJ
8!=dn^5ISK+t8;MT@;DAuWC{7&#&rtY8qOK3g<3?STREhHQ{|GBJTfw+&)FE_4Tbw{4I~`@gn<|V$dS^oI+f^7mrGDlaP;okE~NJ
5vS0nG|7~E#F@M}U?QUcwtF8SzAK!sB?suBOv_!X2{h;=!_!p!3_)YjJheZt%U2eMjs4K<u`3n5Ds^g6O=)X5Uz_(9@OxtRt`vRQ
0+504jX`St-;dEaV&Kh{_keL<9yx5#x}x-ERbTUn9HJsPK^eg-H%A>+g!L)rI=4sbM=w6aJM+L$BcD#J*|OOZQn*XRHZ)a#A6Vdh
I0RwgJ$l0Ka#FoD+<%22&L=6f?q8#s8sOd{^EqQ|JbW)NoC5^C;w)?X)=>nK{<%njKTH3n){_k)<~E17%a`WU+S-)bu0}}M0d3rm
1^yz=!=4EuYfJ}k#74Cm3plvJrCoVB`cZ|Mi8}YOc4C|InkGZahUHp^!`oOW-{P-q^x7KCvMF+$C%y-)N<-a!&j;GkK&{(i!U&cm
stOLtm|z&Ks5%DY@6hLXBp(Fi*XdZPjnn-w_B*-`1k6dKmXC&x1%9F+jh}KSq(8<ae}sG{^gFtUkf*Va+M@#dC-UqvCX(c#lziIE
oeH<pdYuFJo{;hW6Pu>v$F`@3uyt(LqF?cvmRjq?+CEd0z3`6XNp@LH<Ziis0P)M{08AlRJ~O?f)Xf4aOApM4a(UcEtQ3x`K&_n6
Qi<a^dT3-%7Weeak(Mc`3l|2|J6Px>kwQj>nj1a1!c-*7-RxjQGgS9Ntz4(2LOyL7j3IGNdV6U+do6O*{ZS-}`wKlY7%~dT;{&!p
y7WtL5WSO5*J3Ov9}E${HG}DenEeau133hZ??z^~aZ~I+c91F4CetnfK|N=Jl5gT)rL9knsRW*Q3pbEdxBjggB-J#HvIVy5v%jsm
|5R}p$OnB!Ipti$<?vqG7=Li*qH_o+64SE!UWN|yc>2e0kjeXI$M)xcdrX2xxGGSLZKROAa45uLdGj3Fak@*lbIv;smvjzZx*~Zb
R-9@QR!kvAkl}qFZO1kzoQoI+!AYT1G&fCKT%<In%nm;lnROBTZ@M+G!dC6BcM7nUrBpb*so?6-kSKEJPk+~ya9|Sr-Y1_EZf1f3
QmW>?ICt4#907We^kgDa!M@(a?7y2u8I42{#KQ@u8_7Q<rXvgy>+OUN<e&!|2VrZp@S%l#^+77~HR`wqAJ+IgMq!N}<(}GXDyu6`
YJE<OA4^!|`q+6E)CSBfC?PHMwGDGox4S)dlu^MAmHRT2ppkUK7Bo3o2(rzrH1-;Ru0q9vN`KP!ZaL+YM)x9r!Fn!vSBCA24s7nh
wJ?bfS8~wWf8?;1fHX^7rFKjN_}t#UO>`)s{>~_QMm5wG*lO;?EcESfppZt9Kle-v2At?$hbA(pLZ1c?nj0E+k;~e3k#1p7P1<Xd
+M!A}#$1KG$*7u?Ck$ClPY(c{Z%Y$05c+qN&(h@<o1OwXGxf`CVY4M+Z$5TVGrRnAltGaTHK%p914ZwgE)j!-!Bi~=My75ESA3X~
It=cAnlBNaIvL*|MfU*#1z^`>{-h`7aK0HOk?Ha@n!{IcD`&H&tMR}^VQSrP*08?vVhu`qZw|yE$5te~fSH;#%Ae{Aid%~lYA<X_
vd3?BFJG1;(^!7a`lK(}bAXN^5-toHo!!d64mgWd@`1u%2-D-9#;+^Sz4nySMed+b$@DFP!Pv9LRf@luHV=z<=;B`_a!{Vr>jnvb
lt6Zyt9->g2uNi*x%N)n*se~<b^2#3s2Fi;Tn|HKuo<lq`-}QJ1Hf?ub=*7Gig3bmoWeB15qC(0hpV`Vw+13QGb4nms_^QHJLa_e
Hjx4yYsMcn3hOKU4Bam<<jy&0D}F2h<!`UJOCzIY%Y8bD%9S%%99mk)?~U7?u>1;0G5^%VV`iK2Z~W4T5EP!RXk^tEay=Xz*+iue
;`@!TOf@Q*frvyyAQ-o9ouFl1y<kN(F%DE{7xTK5MMHKU+DZK2V1JK#&`dfumC}0;Sh5TED8lD!1umgf-sgpVDMEfCCP&t^kHPIU
dmSOL;e1rZB87bXKzHzz`%=Zt(2L#FK)X=GVrsLAkew6`InR<s?|t6nKL<>R+Uw{hHnUTXjY^^8t_u5L+MW2%uGkstnl~y=$wETc
bP#u{k^qiy9kGk&gWQt(!vk-OGa34sZe*{rlJt+A?6v#e-DzWoCM-11*EdU1al4i!+?<6Hme8S=xW`2>3NQT_*R{D506%wI<Iwr1
nSZ_CrxG?&bG;{JR!$&>;C|7JA6GCUm|)f@mt-pF81#OMEG7T+V%9stLGGy<NIKO4kG)@T=psaca}4jEu5z|$U{6(L-%FgAxY$I7
xFil%&O^(vw94wCDyhXQDvU!Cc}npu*gpLc;OO7%2h<3mPBj*%$|s1{4DNwBrH_+v8qcQDOa!P#nNcWV`yNN5xgv_mgb7_p+bSMM
RqPwh+qai8b2?MF!=s@~yA_8W07bU61={vFSDgo$QM)2_Nvj;Kv<=);-%npRYG`fpyz!KTJ!lfre*3WxT4~eZ2loo?DNO9b*mV9g
&J*FBR5&t4;LOKZXZ{5%6f~ad5ZzcT=Ve^oXR-+7xdGH8SXEZ$^VWWgu8YS+VPt_w8ldbW+V54oQr5Yq=$=2;aYn~eKL%!i!T4JW
hFiC{s!biDE&PEcge>~)QQVZ(Qq(0_4e%>;6tpG*hwAE}24W2?O!)g{3WdA4i9&xuKyurr4vCwrY)&p^u)1!XJRK4fK+w^J5;yFX
(Z<j^89Pzkc|*xIyFu@2OWNJUbtbd!ZJp|COAGud;LWvxlUF90rG;xum*8?8<&rAV;JNA)2XxEVwp_E!r37KGRk2WdtA1J6&;^UO
R87y!yz`sckI<a3K8<x4V}JCv@m@oftOH0CqGXl9N`Xb;+83ILj~lWBQvY%kz^&<QRy|7973#8JkgoKg^ym>^ejS6kLAz}^x6tg)
L{dSJXTws>><IPn0R?RMJF+~}Y+0%s%NLS1_OVt2Jq{bk1{K-?Hg^6=Zq*&YF4RJ_!)*xVqYH5Cj~o;s^vYF0W?hsI;eViXD{NO4
b?(nC>7xZ~RW=&E2|`M8(@GkA!y5E!@`Cp+Q}+>681mu4rlaS~3mMuC{MnU~8B}dljK{e2Ud^fSw0NS+MJiSmJN1cY?ZK?0QmW|t
dch^RNF32R`xE-Ylqz2zfzOVi0ZW^OoBq<z0K-te#FBxH-sATQGH(FpG$VqbL}ns?vd$W!7AKH%GQM)Gd>m<ZG;tqGg6Oyd7}|hi
-rZo*eYV4GLNCsq-IbT#c@){%qBHd=1CoChcxEibe#P;reKGv<F0^`oZak3~6R9ZVoXO6XchP1fvS>jjy&lS8PYwy-$NG`+LtuaP
B~M1M(UlXuvh|5f0W)_5ovAARYY5V6+?rqx;(bIj9=2DYuXUR;cKqeU6(Lo_8;#g9EH<zxMpDz7vY`qOjWnGGsO(9dEPfyHgyTI(
6uoFnMC{%&!vP?GN_q*CJEy1?6Ea{$KTAdE#*62TNXcs$aPuV%d5m!qtC6yo^_!<j=O{$)DoeRm4J%UwCeb>R9XS2y_hMxct{T(Q
)iC$hfl|43h-WS67F1Pvt4+A(-Q<q>w8Zr*!exyR*uI<~md3bNO->o41YS-v&okQQh%A~BesfN_KN1Ykb-)V84C;Dyb^wL(X-8iR
qDT`S40)si0ec1zSaY&yin|DBs#t<X;MFw|JlO#4_5NX6$T}=ykV8h%z(zv~k`deHeP_F^D=|#v+GdX!2xmVpz<ij8)-C`g=AYY}
(sRxxaa5e{QqiUNsNH_}#BIc&=^--?726jbF4e+#vudPrPiv&UA)xTit-%)P_T(DawE)j~M3?5w+oC;3AyPcD#);qg|5*6MR-s(W
>N52omT`|Zc1dOLCU64w+PNvgCuG)1bi}!8t_~;DL+AD>O*b`A5u*;qi2=VzFPuSKq{)2IBqjJ=?T<4Dm-Na%z0;7D&pLy8;Bgt&
Buoaoz2#BTkf|Hrm1Zam+qVdVI8P)Xs7d{Z(UJp8#e8o)DQA-7%i$1{5(}p!{D`#!ax5wf+X;Aj>GgI=&y<fe1p+GBXByUN29@tn
2;6-8t`~8wG%Fz>l@dY)MbM0t%!eD*yoQ17)ycFr=7Is>st5{2C>MQanphF+pxg#Dq@zBKx1P+yo`9C;Hy}qQ*NbVr-=^qlqp>K~
S}pR>S;(3K0#}fyP!-9_?oxzZpr*sTbYzx+r4*0G#A`a2!|_naWt3*L<8@Njsc(eS8P~<z67;#ErncQJR1#$-*k02MS+#vs4xXd_
sDI6_3+qsHj={A&U0r$aTsWJC=&s~PCwN%O!GCmjbxIOM`>v3gCrEaNM3c#vMXN3M+v`7-Z@anzVGD2@x{;$|hcI2YRKZAM#Tz<Z
Yo!i0m2U>5J+IrpDWJf7SsmrPO$*&hkQds_q~i@mkpyqO2eMH+;Q(1+?}sGP`sy~J1t?*ppKit3VQ)YUf)6V&p@7Kg9BdlC7iZtO
DjvP&H!X1J@KIB;K}%<~AbAE~dvs<iW(<D-6U;%jD*m<kFs$EYixuI8vvB@yp$zA7SPzE-t563OD-Ss#6OSs>E4vD)Ly+F{J^OQ*
6!~sp{Z3A{I#m{p{5ZZ!Pech#MHu*hW}5Qt8DoR|T|JNm`)n?qTc8|V7`a*00iGbT7TpQ9yrLquo+2wze4s?T;g1x-f<$YHB@5K2
!Nd(%5p=Q1E}r89@K29d45|t2Qd9}s+=Go7UANJMXRNrviCU=85X+@T)-13$?38@4EeS5jha1jAIkHOkVVEK2NoSql95MZ0Yg+eU
5#0Ga4%e_w*T$ERgBefye4QP|=*jP)*GpB&*aq^+zoF)7*LvLi2!6zAN+z}IV9|8GBaQV?XlVoKWEBD&BfOp4Re2M0%n7|=e8b!x
<h;`-!EbwHy8d(cZD1wtU+{n;Wj+d4hC5FfK{XZ7J#=6@e2{27GO^$i!|ahqGxF4$NrA(y8>8XG+)+2F%@BRfU5BobLd64_<hof*
urUCDF3?o1o!A(fC-lMvH6>e0Sp63}nNYp77W9qK9{&zm*7dc-&r%dNr?2^DU1!$Uy7=pta5Wmkp|5A=ax9-nmA#6%89K8Sc?)Iv
cfIr8R@>uJdyc5=7%>wib3vEvEbd1()k2`}J3m|FJdwh70h7lZHts@x2m)sofCnBN(yDQ;nqwypUYhI}Bdv=nf>{`D9(0~)RVuj?
_bHorO`1ae9X%Jk=$kR}{}J_n!|h(4gNE_AGBa@{D<3@3S3my69Je*|2l6;uBln_WqyU)f%7Os5oa+NEzr5_=^D@V;rqqw%W%rM-
ehPTm@9%nj9EGIxtTn>NZKrC;2;RLJdM;khw^E!JHAjgEdk<sI@0NsE5vUG3B5P1|dzaTYNp7mVdgs~%i~MHHy_2Q`I=k1W!a+%H
I!;P?;!W>#=D1}p_wuMeb)`@B`%<jbo^>m&E;y_2(?cD45M7+eQrJ0i-4#~g#5m*>kmz(ciHu@QMTi|wM=-@a>9e7g0Bg;<0l~ZM
vc*CtdRVZMpYk(TnOVPkqK6PzUS?Zi-0@1v`iG?FsNis3TiY8Y{j?n`HmSd0Alz07f_6j>;<Q9%f9*X4r03yWzAvO)_QJb1wO`CU
1oGDqLq4srWtex+(hdMNb(&mHYZwsRlC}IB?~2?(cgRF4;?bJajP2Pil}S`eixM(8fdB4!)4w{LhK6>}aiLn}&@`ALX8sqK73t=v
%cAK%;R2NSKUVZO1TQc}n16sFOfJ(*&1!If9vFxXv*I%|j5}`YbE>OTc}JI^Q_NyG6Q;J02buf6dWj+=lN>~CXetrhW>$<{Vl%f)
$t9mA+qa{N|CNp6e*1Vv5?HI-ZTF7E^Apm*Ly+kx<|1KtbdoMPXFxP1dj`gU=TW8pt7#!A2`cp?lU#9{{tU0T79g=BRPqahfcRC{
Cp7dFj$gR1B|2UOh({ZNJ5k3)yB}HE+g%WLq?-px8GNpMCj!jli-FX`j5!Wgxo9BEbT|fbf8O%Ac+(WXaiaVd)WQgc1fU*^Do5%u
Vu590@mp;y?!#)m+FvHmF1qPqHajV*_rEX1Ty@Sl%5uaFD%X=UvQV{v0MLM##1StOM9`6v?1G6K2!MvJmBPVGyg(wZe#42lnxvwQ
CI8vsp$R%Xk>i7Lz;IqNl*cKZjp|gI&OtBC1@9ul_*Z^P;7OR2q+tJ1khXCuZLQfllg4gI{+kCmwQIdqS!f~DN28#Kykrg9POM)g
S~9;rrNda?qc?3s8r<kyo0tVhty}y2CG)lxwK`v8n4&xf;JQi047izi@HjUPwv1x1C0d0CAJOxsm#-9{eKH@Al{$?@3w@Zg#~liw
VcQ?hyo1iO$(^httG@^4jQLH)m+x!r(;wNJXSG!JgoWZb>a6P2M?Uc!J~d7z#jCav<Jl%7rx~Qx18=q#-g#eGp1%0iOE@PmA+NZx
&`dm?iKj_p?+bj2UOdHX0sh!}#JhAh?4*G24)!Ixy41Mq8Siz`4@qOIrZr!P&r~UIvkgE>Zd>kinb8o~y~9Uv+M5PplF7&(%AuQT
_eJQ^myf-zlSI6dU+>m`d9Di0R)nB9er33Dv}_ZGDtfdDfa?;dyR7jd_f>qWt4{)%ZYi{TVhQ&w@sov|$2*{kwLp!K&dZ_tb#g7-
L42{gzld{c-`G?XOUMLWqvm9KS;XN4S3xGDmCxp5vkk1>`US>|OOv||0JPOr2Y7WiMjoOt<2CysB+iTomB=gCXly~@Y3KIhu+uGN
Ke!r_<Otn%+JER<(a3gJmNLfHaHi~Zd_em2jds^>O{#ceRdCERGLUBYWwjR<$6<D4p#lNAkV~El$0okIJ;<E-FjcLQ(*b;0(j_%#
KHLi=d$hTTi@)kS0kAtP+}<R8{z47}*9Y^XaxQQU<F)hr;hmo!_kx({GH}-r75k^x=^7SvXH<>!-l-_&YC}_MyAi4j>X(zdgSek!
yM<RH1SyC|)cIY25;w`F!q2RqQ{9_z;3|%N!VJJtMe>{)M9e#P7#GHw_@~DZNStUG1mH8ws7^bN-hg*Gx5HopFWCiXJVz#_zP*v?
h}TDRZ(<?<=Z+jxkrYFuIoLyzfbr6Gd~9{E6pM<m@@8s=DNv^OAtkWTT|1F38HcV4jUZ)8?gquebgagk;FCEyP3f<|B#Z@Bgm++8
{v_>*El)#*AM}F&=!X0r3QoLyb<O^PRD!Bc_x&aZ+P_%h$~{z=VI@nz0}r=UtIMTsE;)8Xug}CAZN_P)rkR*&H`EK<au}I&g}jVS
li`O&O#BPzK3(DSq#!!9rAllYxhpA6>+O+Cc(GA?P>A*v&AHRJOhi@MQ~Lv<{5B$CD41=E`gjxj<e~~XlUX~!tNElD<%W+uu*)=>
)dWQktibt_qKI5x{km0E`8`;9^+nClB<+qr7bO6zT@{^ukuiz2=HLrhd<L)V#qOc{R7+YV4$J;wE1JUlIQH>Z`tQuTozt@}zL*m4
-hIq4bRjHAI!CdeYQtyv7jEz5hVC8%F_vLVp}ItclBCpl-_kc;Q??y2V(wW?%PD=+kNb%uFvOmN!B%DK8SiC>E9$!sd|l3q3N1E!
_$Xes7|Lz<^|CB6dUmxO$8A(9Q|Lgm@K8}-`oYM-f`=#V_rr-jz;GS?6&;_az1g<B&8hQprQaf6Qz@)^L+8xPa#wD5uM${KB2mhG
#Z)lQ=nA!H{Gy1eB5eW%t#%fNj_iv=S+)5oqYX#q*X^idbAS(NMAEN9xg)+blsNlBjCq$wDn>j!O&L3}-{#M2j9Vo63g`K#^409l
MLZ#J_P$57Z9mCZU@I0a&-yT(kdJ|duN}ps)Ujz5i~_R2*iy-Nmxqoj&0j5zt6zLKZlBiP7WMZ>PhlmdK!PCesFoQbcZCo7{dFM#
+{~TVB)X;psiH>W9ZKh4VX}Vl7iZ*YyHVBky=kcA?|7|-r-}>9MuhxG<c~0}W;QHV3&In&3ObuD|H9QeK$zx;?g9L8a$rxuyJe_@
hXPHfV-7=#65(P^V{*Z}pj;FVvOWoR%+5^|l)&#QH9!?(ekYB+-a2|`-g%W*N$hsjFEob+Nx0c>s5C!eVYyD)KX%^eU2u#1m$HbX
YO#M-Pt>Ql+0feQI8w*yzHsrnzw$tVc87LTg_Rz$6c0gMa-fI`*(MT8+y2l_*^;tPl>HSzf;u1`J^GPO`(s?GfVHAfSFTPieh}~R
Ha@pwq*wlS$|d;u!$CyR3Ex~R?mCQ(tYJh1e-IoM-g~`ueUy|dC7Xchx+O*kLl3iSJzG;O4DRS0%hUnTC_d(YRnT^}mNilSqvh*w
=Rr3Skzd4JPe;wf7tOE^&Pr+h&E6g7`eKiMd1mcpzzy?it#IP_lNKtp;RooiVk+J&T_O?5FRwCjdIDeBckJ@Al$G-;T=I?m^BcQ7
H@Pvz=~FE?{|~-6>wC`n@S=shSAAoq!;}`;S;FoBetz?N;K^{560+$6C7eAaE&LSDPZ8U|K9F#rpvPtLLj<?BkZV#LAGNWU^`-TX
`9yKjUGXXxUKTy<xSj;%6C#rzo`JA&WZ5`@M^MhwioYCN=_m~LST)g+VBHoM%WKWoq6oX7W>6Fel!xI>Z@4iJb@+___CHVJcUIwJ
H+Q@TInFP}e0A(ZkB;Lr-Uan3rr5qaJ6!HZil}R=_9W2zI;NPR;~4_T7zXeb-o8BLi-M59zOY)u7Voh-Oe4(y-$I~IPs3Ge+O~Lj
$K_n*&rtC4BaNdj*z;|03{}?@>`&0V-lvJ=DQWY^@nUSH0|BwihKwW*`JT`k$eaFm>PwoclNgQ1XDEEEZ=c@&+@HU7@mP@zqrprj
wf+Z`x0Loxh5jB*4J8@sYF9TbJ5>p-TDMMyJ<Uu-FXmsvt7{RJf>O@n$dz{PbqkY0FNpYsJlE6mPbwzJ4L;QXgFWmu7-Ts>r|YU$
m*cuw3AX4fNgpj$z}3j=0mzD&^V08qKfLPHLH56evh}mCKKLBN?~O*D;!@QSG_0M{RjzqIujI7I)p=l66%>N*Gtradolz9(y%)C3
#}akm8*_5mpTneBE+*>k>Q2^3w0J)lmGNTm$2>a3^|Cl7u+%1>Q6U`*ViO_zyqC1--&gT3Wh)13SOSL{(dfUhK-Vm7qYz^{T~av}
XUaHbVp%3OvNQX0?=O9N#{@cxuk<9fdx96bu}{%aDMOG!+>GLy-RUb1c~od&nl5!8Pe~H7>h)9lBQh|Pf5onS1+ixR^S-8svRtLn
<U+G+(dfWJ6nw2QXY@ud3moN$hMzg1Iht{``H1KBZUcF{E{_dZLf@QjQimLrFS3vw=h&IQ;GMgPV-O`Ni-K(%^<v4wJQ_6xH2ibH
kP9JaBh;x9hQnGVsZtERR(b-#X;@NfJf|Ndpr;^E+tnewzc+^`%S$3el303XXa{t%Eg?dXz}#fVlWYl*;qAsO1>|pVm`HVjRzU<X
9+18LX6He4C9gB;cjMN#GR2WsFpEc`pCXsm`0HxGyxAGt-^h(Mq^qn+2BoP5T!xs3V7EdZB@5Hw4qozsJOAX8I?A?clJnd|^2vX-
Uj~0DwDdaBnCad3`q05}8Y;q$a~2eBS4R-ysYf{K(pkfZlpS+-G#!qxB>FKIb3gE^lMQ8Vx8VNS&~_oh#Bzk8k-ph3WXE?rwQ(;N
E)o60zpV>@D=?K<x%+U8g&2T)e)r61A!asr-bO*VqA9)Pftx}?hw{QP2E+V?5_t1@<3c~3IFnxDlXtpDy5`J0E?cY+rQ!epN%Td7
H)(t#00G#p1c$K_iyu&zvBYQl0ssI200dcD"""

P, M, equations, folds, graphs, paths, numerators, source = json.loads(payload(WITNESS))


def integers(x):
    return type(x) is int or (type(x) is list and all(integers(i) for i in x))


assert integers([P, M, equations, folds, graphs, paths, numerators, source])
assert (len(equations), len(folds), len(graphs), len(paths), len(source)) == (
    115,
    531,
    19,
    2350,
    556,
)
assert all(g[-1] for g in graphs) and sum(len(g[-1]) for g in graphs) == 479
assert 0 < M and UNIT < P < 2 * UNIT and len(numerators) == 2
U = UNIT
n = len(S)
t = Q(P - U, P + U)
geom = [geometry(i) for i in [0, 1]]
W = 2**36
Q0 = W**8
lo, hi = Q(3042, 65536), Q(3176, 65536)
assert lo <= t * t and hi <= t * (t + t**3) / (1 + t**4)
assert Q(numerators[0], W) == (lo + hi) / 2
assert 0 < Q(numerators[1], W) <= 2 * t * t / (1 + t * t)
# Four cardinal points, two alternatives each. Across each selection all comparison edges are distinct.
for choices in product([-1, 1], repeat=4):
    used = set()
    pairs = set()
    for d, eps in enumerate(choices):

        def rot(i, j):
            for _ in range(d):
                i, j = -j, i
            return (0, i, j)

        def walk(path):
            for i, j in zip(path, path[1:]):
                assert (
                    distance(i, j) == 1 and min(sum(map(abs, p)) for p in (i, j)) >= 2
                )
                edge = tuple(sorted([i, j]))
                assert edge not in used
                used.add(edge)

        for y in [-1, 1]:
            x, z, b1 = rot(2, 0), rot(2, y), rot(1, y)
            walk([x, z, b1])
            pairs.add((1 << S.index(x)) | (1 << S.index(b1)))
            if eps == y:
                walk([x, rot(3, 0), rot(3, y), z])
    assert pairs == {m for m, f in geom[0][2]} and len(used) == 28

out = Counter()
orbit = ORBIT
for m, mask, h, w in paths:
    assert (
        all(type(i) is int for i in (m, mask, h, w))
        and m in (0, 1)
        and w > 0
        and 0 < mask < 1 << n
        and mask.bit_count() % 2 == 1
    )
    reps, mates, bridges = geom[m]
    assert all(not (mask >> i & 1) for i in mates) and 0 <= h < 1 << len(reps)
    # Product in the XOR group ring, contracting the paths before the sign tests.
    arr = {mask: w * Q0}
    for bridge_mask, flag in bridges:
        if h & flag:
            continue
        add = Counter()
        for i, k in arr.items():
            assert k % W == 0
            add[i ^ bridge_mask] -= numerators[m] * (k // W)
        for i, k in add.items():
            arr[i] = arr.get(i, 0) + k
    for j, (u, p) in enumerate(zip(reps, mates)):
        a0 = (1 << u) | (1 << p)
        delta = {i ^ a0: k * (-1 if h >> j & 1 else 1) for i, k in arr.items()}
        for i, k in delta.items():
            arr[i] = arr.get(i, 0) + k
    for i, k in arr.items():
        out[int(orbit[i])] += k
report("Path rows", Counter(x[0] for x in paths), "orbits", len(out), flush=True)

direct = verify_lower([P, M, equations, folds, graphs], out)
report("Direct endpoint", direct, flush=True)


def image(a, p):
    return sum(1 << p[j] for j in bits(a))


def coeffs(extra_cached):
    full = Counter({1: -M})
    for a, b, w in equations:
        assert congruent(a, b) and a.bit_count() % 2 == 1
        full[b] += w
        full[a] -= w
    extra = extra_cached
    for m, w in extra:
        full[m] += w
    c = Counter()
    for m, w in full.items():
        for i in range(7):
            c[m ^ (1 << i)] -= w
    return c


REPS, _, _, _, A = core_table(P)
use = REPS <= ORBIT[(N - 1) ^ REPS]
REPS, A = REPS[use], A[use]
assert len(REPS) == 3236 and min(A[:, 0]) > 0
raw = 128 * (P * U) ** 18


# Chiral 2-corner + 6-dimer exterior partition (covers all 18 shell sites disjointly).
SHELL_EXT = (
    (1, 1, 1), (-1, -1, -1),
    (2, -1, 0), (-2, 1, 0),
    (0, 2, -1), (0, -2, 1),
    (1, 0, -2), (-1, 0, 2),
)


def average_shell(v):
    # Reconstruct the invariant table, including global spin reversal.
    key = np.minimum(ORBIT, ORBIT[::-1])
    ix = np.searchsorted(REPS, key)
    assert np.array_equal(REPS[ix], key)
    core_c = B[:7]
    assert len(core_c) == 7 and all(length(x) <= 1 for x in core_c)
    assert len(set(SHELL_EXT)) == len(SHELL_EXT)
    assert all(x not in B and all(not adjacent(x, y) for y in core_c) for x in SHELL_EXT)
    assert all(
        not adjacent(x, y)
        for idx, x in enumerate(SHELL_EXT)
        for y in SHELL_EXT[idx + 1 :]
    )
    rel_nbrs = []
    covered = set()
    for z in SHELL_EXT:
        nb = [i for i, x in enumerate(S) if adjacent(z, x)]
        assert nb and not (covered & set(nb))
        covered.update(nb)
        rel_nbrs.append(nb)
    assert len(covered) == 18
    q_s = 10**6
    pk = {k: (q_s * P**k + U**k - 1) // U**k for k in (3, 4)}
    for k, p_k in pk.items():
        assert p_k >= q_s and p_k * U**k >= q_s * P**k
    a = v[ix].copy()
    # Every shell site has exactly one neighbour in SHELL_EXT; contract each cluster exactly.
    a_cur = a.reshape((2,) * 18)
    names = [17 - k for k in range(18)]
    for gi, (z, nbrs) in enumerate(zip(SHELL_EXT, rel_nbrs)):
        m = len(nbrs)
        kz = 6 - m
        assert kz in (3, 4)
        p_kz = pk[kz]
        mat = [[0] * (1 << m) for _ in range(2)]
        for eps in range(2):
            for s in range(1 << m):
                val = 0
                for sz in range(2):
                    ag = sum(((s >> b) & 1) == sz for b in range(m))
                    fw = p_kz if sz == eps else q_s
                    val += fw * (P**ag) * (U ** (m - ag))
                mat[eps][s] = val
        ax = [names.index(i) for i in reversed(nbrs)]
        others = [k for k in range(len(names)) if k not in ax]
        b_arr = a_cur.transpose(others + ax).reshape(-1, 1 << m)
        out_arr = np.empty((b_arr.shape[0], 2), dtype=object)
        for eps in range(2):
            acc = b_arr[:, 0] * mat[eps][0]
            for s in range(1, 1 << m):
                acc = acc + b_arr[:, s] * mat[eps][s]
            out_arr[:, eps] = acc
        a_cur = out_arr.reshape(tuple(a_cur.shape[k] for k in others) + (2,))
        names = [names[k] for k in others] + [-1 - gi]
    return a_cur.ravel()


def verify(coeff, weights):
    rows = defaultdict(Counter)
    c = coeff.copy()
    for i, j, w in weights:
        assert all(type(v) == int for v in (i, j, w))
        assert i > 0 and i.bit_count() % 2 == 0
        if j:
            assert max(i, j) < 1 << 25 and j > 0 and congruent(i, j)
            c[i] += w
            c[j] -= w
        else:
            assert i < 1 << 18 and w >= 0
            for p in GROUP:
                rows[128][image(i << 7, p) >> 7] += w
    for m, w in c.items():
        assert 0 <= m < 1 << 25 and m.bit_count() % 2 == 0
        for p in GROUP:
            k = image(m, p)
            rows[k % 128][k >> 7] += w
    total = np.zeros(len(A), dtype=object)
    lim = 0
    for k, row in rows.items():
        hi = np.zeros(N, dtype=np.int64)
        lo = hi.copy()
        pairs = [(mask, *divmod(w, 2**30)) for mask, w in row.items()]
        lim = max(
            lim, sum(abs(h) for mask, h, l in pairs), sum(l for mask, h, l in pairs)
        )
        assert lim < 2**63
        for mask, h, l in pairs:
            hi[mask], lo[mask] = h, l
        transform(hi)
        transform(lo)
        hsum = (hi[REPS].astype(object) << 30) + lo[REPS].astype(object)
        total += hsum * (A[:, k] if k < 128 else raw)
    den = 48 * M * A[:, 0]
    total, den = average_shell(total), average_shell(den)
    assert all(v > 0 for v in den)
    high = max(Q(int(x), int(y)) for x, y in zip(total, den, strict=True))
    upper = Q(math.ceil(high * 10**10), 10**10)
    assert all(
        int(x) * upper.denominator <= int(y) * upper.numerator
        for x, y in zip(total, den, strict=True)
    )
    report(
        "Source rows, orbit count, largest absolute limb row sum, ceiling:",
        len(weights),
        len(total),
        lim,
        upper,
        flush=True,
    )
    return upper


def endpoint(H, B):
    # For -1 < g < 1 arrange (H+B*g)*(1-g) <= c*(1+g).
    # Round the smaller root in c of (B+H+c)^2 - 8Bc to the safe side.
    scale = 10**10
    d = Q(8 * B) * (B - H)
    c = 3 * B - H - Q(math.isqrt(int(d * scale**2)), scale)
    assert c > 0 and (B + H + c) ** 2 <= 8 * B * c
    report("Joint comparison constant, exact:", c)
    report(
        "Intercept H, multiplier B, comparison constant (display):",
        float(H),
        B,
        float(c),
    )
    a = sum(t**j / j for j in range(1, 32, 2))
    L = a + Q(1, 6) / c + Q(1, 36) / c**2
    lo = 10**16 * L // 1

    assert 0 < lo < 10**16 and L > Q(lo, 10**16) > Q(direct)
    return f"0.{lo:016d}"


assert B[0] == (0, 0, 0) and length(B[1]) == 1
coeff = coeffs(_EXPAND_CACHE)
slope = 1750000
coeff[3] -= slope * M
intercept = verify(coeff, source)
LOWER_BOUND = endpoint(intercept, slope)
report("Verified lower endpoint:", LOWER_BOUND, flush=True)
# Release large lower-bound arrays before running the upper-bound certificate.
for _k in ("A", "REPS", "ORBIT", "out", "coeff", "graphs", "paths", "folds", "equations", "source", "_EXPAND_CACHE", "WITNESS"):
    globals().pop(_k, None)
import gc as _gc
_gc.collect()


# ======================================================================
# UPPER BOUND CERTIFICATE
# ======================================================================

def _u_print(*a, **kw):
    kw.setdefault('file', sys.stderr)
    print(*a, **kw)

import math, hashlib, time
started = time.monotonic()
from collections import Counter
import base64
import lzma
import os
import sys
from functools import cache
from fractions import Fraction
from itertools import product, permutations, combinations

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[var] = "1"

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def report(*args, **kwargs):
    print(round(time.monotonic() - started, 2), *args, file=sys.stderr, **kwargs)


def payload(text):
    # Only numerical tables are compressed.
    return lzma.decompress(base64.b85decode("".join(text.split())))


import json
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import comb, factorial, lcm, isqrt, prod

def _fpow(r, e):
    if isinstance(e, np.ndarray):
        out = np.empty(e.shape, dtype=object)
        out.flat = [r ** int(x) for x in e.flat]
        return out
    return r ** int(e)

def _inv_pi_lo():
    def arctan_bounds(k, terms=24):
        lo = hi = F(0)
        for j in range(terms):
            t = F((-1)**j, (2*j+1)*k**(2*j+1))
            if j % 2 == 0:
                hi = lo + t
            else:
                lo = hi + t
        return (min(lo, hi), max(lo, hi))
    _, a5h = arctan_bounds(5, 24)
    a239l, _ = arctan_bounds(239, 10)
    pi_hi = 16 * a5h - 4 * a239l
    inv_pi = F(31830988618, 10**11)
    assert inv_pi * pi_hi < 1
    return inv_pi

INV_PI = _inv_pi_lo()


def require(test, message):
    if not test:
        raise ArithmeticError(message)


class Poly:
    """Sparse integer polynomials in r,s,z in that order."""

    def __init__(self, value):
        if isinstance(value, int):
            value = {(0, 0, 0): value}
        self.t = {i: a for i, a in value.items() if a}

    def __add__(self, other):
        if isinstance(other, int):
            other = Poly(other)
        out = self.t.copy()
        for i, a in other.t.items():
            out[i] = out.get(i, 0) + a
        return Poly(out)

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({i: other*a for i, a in self.t.items()})
        out = defaultdict(int)
        for (i, j, k), a in self.t.items():
            for (p, q, h), b in other.t.items():
                out[i+p, j+q, k+h] += a*b
        return Poly(out)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + other*(-1)

    def __rsub__(self, other):
        return other + self*(-1)

    def __pow__(self, n):
        out = Poly(1)
        for _ in range(n):
            out = out*self
        return out

    def quotient(self):
        """Exact division by s-r, canceling in descending powers of s."""
        out = defaultdict(int)
        for (i, j, k), a in self.t.items():
            for h in range(j):
                out[i+h, j-h-1, k] += a
        q = Poly(out)
        require(not (q*(s-r)-self).t, "nonzero remainder")
        return q

    def table(self):
        require(all(k % 2 == 0 for i, j, k in self.t), "transverse symmetry")
        a, b, c = [max(u) for u in zip(*self.t)]
        out = np.zeros((a+1, b+1, c//2+1), dtype=object)
        for (i, j, k), v in self.t.items():
            out[i, j, k//2] = v
        return out


r = Poly({(1, 0, 0): 1})
s = Poly({(0, 1, 0): 1})
z = Poly({(0, 0, 1): 1})


@cache
def transform_numerator(i):
    # Q(r)=r^i. Clear the denominators of the tangent-line test and
    # cancel the double root at s=r exactly.
    deriv = i*r**(i-1) if i else Poly(0)
    a = s*(1+s)*(1-r)*r**i - (1+r)*s*(1-s)*s**i
    b = (1-r*r)*deriv - 2*r**i
    p = (1-r*r)*(1+r)*a + r*(s-r)*(1-r*s)*(1+s)*b
    return p.quotient().quotient()


def chebyshev(x, d):
    # Entries are (4r)^j times T_j(x/(4r)).
    u = [Poly(1), x]
    for _ in range(2, d+1):
        u.append(2*x*u[-1] - (4*r)**2*u[-2])
    return u


def polynomial(coefficients, small):
    # Write t=6-r-1/r and w=z(4-t) or z(4+t).  The two arguments
    # of the Chebyshev polynomials are (t+w)/4 and (t-w)/4.
    d = max(j+k for i, j, k in coefficients)
    by_i = defaultdict(list)
    for (i,j,k), c in coefficients.items():
        require(c == coefficients.get((i,k,j), 0), "transverse symmetry")
        if c:
            by_i[i].append((j,k,c*4**(d-j-k)))

    # G[j] is the coefficient row of 4^j T_j(X/4).
    G = np.zeros((d+1,d+1), dtype=object)
    G[0,0] = 1
    if d:
        G[1,1] = 1
    for j in range(2,d+1):
        G[j,1:] = 2*G[j-1,:-1]
        G[j] -= 16*G[j-2]

    # K[j,h] = [v^h](1+v)^j(1-v)^(m-j), by (1-v)K_j=(1+v)K_(j-1).
    # Odd h cancel by transverse symmetry.
    change = []
    for m in range(d+1):
        K = np.zeros((m+1,m+1), dtype=object)
        K[0] = [(-1)**h*comb(m,h) for h in range(m+1)]
        for j in range(1,m+1):
            K[j,0] = 1
            for h in range(1,m+1):
                K[j,h] = K[j,h-1] + K[j-1,h] + K[j-1,h-1]
        change.append(K[:,::2].copy())

    # Multiply a symmetric Laurent polynomial by a+b*(r+1/r).
    # Only nonnegative powers are stored.
    def step(v, a, b):
        out = a*v
        if d:
            out[1:] += b*v[:-1]
            out[:-1] += b*v[1:]
            out[0] += b*v[1]
        return out

    # power[h//2][m-h,u] = [r^u] t^(m-h) (w/z)^h.
    powers = []
    start = np.zeros(d+1, dtype=object)
    start[0] = 1
    for h in range(0,d+1,2):
        if h:
            for _ in range(2):
                start = step(start,-2,1) if small else step(start,10,-1)
        table = np.empty((d-h+1,d+1), dtype=object)
        table[0] = start
        for j in range(1,d-h+1):
            table[j] = step(table[j-1],6,-1)
        powers.append(table)

    degree = max(i+j+k for i,j,k in coefficients)
    out = np.zeros((d+degree+5,max(by_i)+4,d//2+1), dtype=object)
    for i, terms in by_i.items():
        n = max(j+k for j,k,c in terms)
        P = np.zeros((n+1,n+1),dtype=object)
        for j,k,c in terms:
            P[j,k] = c
        g = G[:n+1,:n+1]
        P = g.T @ P @ g
        H = np.zeros((n+1,n//2+1),dtype=object)
        for m in range(n+1):
            H[m,:m//2+1] = P[:m+1,m::-1].diagonal() @ change[m]
        q = np.empty((2*n+1,n//2+1),dtype=object)
        for h in range(0,n+1,2):
            q[n:,h//2] = H[h:,h//2] @ powers[h//2][:n-h+1,:n+1]
        q[:n] = q[:n:-1]
        # Multiply by the sparse numerator, then cancel (s-r)^2 once
        # on the full array. Multiplication by r^d centers q at row d.
        for (u,v,_), a in (transform_numerator(i)*(s-r)**2).t.items():
            first = d-n+u
            out[first:first+len(q),v,:n//2+1] += a*q
    for _ in range(2):
        for j in range(out.shape[1]-1,0,-1):
            require(not np.any(out[-1,j] != 0), "quotient degree")
            out[1:,j-1] += out[:-1,j]
        require(not np.any(out[:,0] != 0), "quotient remainder")
        out = out[:,1:]
    h,k,l = np.max(np.nonzero(out), axis=1)
    return out[:h+1,:k+1,:l+1]


def packed_transform(x, action):
    """Pascal, transposed Pascal, or both midpoint children on columns."""
    n, cols = len(x) - 1, x.shape[1]
    assert n >= 0 and x.dtype == object and action in ('forward','transpose','halves')
    left = np.empty_like(x)
    if action == 'halves':
        right = np.empty_like(x)
    for start in range(0, cols, 96):
        sl = slice(start, start + 96)
        z = x[:, sl]
        bits = max(abs(z.min()), abs(z.max())).bit_length()
        bias = 1 << bits
        # Each field starts in [0, 2*bias). No line contains more
        # than n layers of pairwise additions, so carries stay inside.
        width = (bits + 1 + n + 7) // 8
        total = width * z.shape[1]
        fields = [int.from_bytes(b''.join((t + bias).to_bytes(width, 'little')
                      for t in row), 'little') for row in z]
        def unpack_row(value, multiplier, shift=0):
            raw = value.to_bytes(total, 'little')
            off = bias * multiplier
            return [(int.from_bytes(raw[i:i+width], 'little') - off) >> shift
                    for i in range(0, total, width)]
        if action == 'halves':
            # Keep exact midpoint numerators. Division and flooring
            # take place only after each endpoint has been extracted.
            for j in range(n+1):
                left[j,sl] = unpack_row(fields[0], 1 << j, j)
                right[n-j,sl] = unpack_row(fields[n-j], 1 << j, j)
                for k in range(n-j):
                    fields[k] += fields[k+1]
        elif action == 'forward':
            for j in range(1,n+1):
                for k in range(n,j-1,-1):
                    fields[k] += fields[k-1]
            for j in range(n+1):
                left[j,sl] = unpack_row(fields[j], 1 << j)
        else:
            for j in range(n,0,-1):
                for k in range(j-1,n):
                    fields[k] += fields[k+1]
            for j in range(n+1):
                left[j,sl] = unpack_row(fields[j], comb(n+1,j+1))
    return (left, right) if action == 'halves' else left


def bernstein_axis(p, axis, a=0, b=1, den=1):
    """Integer power to Bernstein conversion with Pascal additions."""
    q = np.moveaxis(p, axis, 0)
    n = len(q)-1
    common = lcm(*(comb(n, i) for i in range(n+1)))
    scale = np.array([common // comb(n, i) for i in range(n+1)], dtype=object)[:, None]
    x = q.reshape(n+1, -1)

    def convert(v):
        # Apply the lower Pascal matrix to the scaled power coefficients.
        v *= scale
        return packed_transform(v, 'forward')

    if (a, b, den) == (0, 1, 1):
        out = convert(x.copy())
    else:
        require(0 < a < b <= den, "Bernstein interval")
        used = np.any(x != 0, axis=0)
        v = x[:, used].copy()
        reverse = b == den
        if reverse:
            a, b = b, a
        if not reverse:
            v *= np.array([a**j * den**(n-j) for j in range(n+1)], dtype=object)[:, None]
        # Transposed Pascal matrix expands powers at 1.
        for j in range(n, 0, -1):
            v[j-1:-1] = v[j-1:-1] + v[j:]
        if not reverse:
            # Every contributing term in row i contains a**j with j >= i.
            v //= np.array([a**i for i in range(n+1)], dtype=object)[:, None]
        v *= np.array([(b-a)**i * (den**(n-i) if reverse else 1)
                       for i in range(n+1)], dtype=object)[:, None]
        out = np.zeros_like(x)
        out[:, used] = convert(v)[::-1] if reverse else convert(v)
    return np.moveaxis(out.reshape(q.shape), 0, axis)


def lower_r_table(q, a, b, den):
    # For exact integers w and a rational c, returning floor(c)*w + min(w,0)
    # gives a lower bound for c*w regardless of the signs.
    def lower(w, floor):
        return w*floor + np.minimum(w, 0)

    require(0 < a < b <= den, "Bernstein interval")
    n = len(q)-1
    common = lcm(*(comb(n, i) for i in range(n+1)))
    scale = np.array([common // comb(n,i) for i in range(n+1)],dtype=object)[:,None]
    bits = 900
    reverse = b == den
    if reverse:
        a, b = den, a
    else:
        first = np.array([(a**j << bits)//den**j for j in range(n+1)],
                         dtype=object)[:,None]
    second = np.array([((b-a)**j << bits)//a**j for j in range(n+1)],
                      dtype=object)[:,None]

    # The affine transform x=(a+(b-a)*t)/den is implemented as two
    # diagonal scalings interleaved with Pascal matrices. If the second
    # scaling is signed, its input is exact.
    x = q.reshape(n+1,-1)
    out = np.zeros_like(x)
    used = np.flatnonzero(np.any(x != 0,axis=0))
    for k in range(0,len(used),192):
        ix = used[k:k+192]
        v = x[:,ix]
        if not reverse:
            v = lower(v,first)
        v = packed_transform(v, 'transpose')
        v = lower(v,second)
        if not reverse:
            v >>= bits
        v *= scale
        v = packed_transform(v, 'forward')
        out[:,ix] = v[::-1] if reverse else v

    return out.reshape(q.shape)


def lower_table(q, a, b, den):
    out = lower_r_table(q,a,b,den)
    # The first projective transform on the r axis commutes with the two
    # positive unit transforms. Floor once before accumulating on s,z^2.
    out = project_lower(out,11 if b == den else 18,24,500)
    for j in range(0,len(out),4):
        chunk = out[j:j+4]
        chunk[:] = bernstein_axis(bernstein_axis(chunk,1),2)
    return out


def halves(p, axis):
    # Apply downward-rounded de Casteljau to batches of parallel lines.
    a = np.moveaxis(p, axis, 0)
    n = len(a)
    if p.dtype == object:
        left, right = packed_transform(a.reshape(n, -1), 'halves')
        return (np.moveaxis(left.reshape(a.shape), 0, axis),
                np.moveaxis(right.reshape(a.shape), 0, axis))
    a = a.reshape(n, -1)
    left = np.empty(a.shape, dtype=a.dtype)
    right = np.empty_like(left)
    batch = max(1, 84000 // n)
    for start in range(0, a.shape[1], batch):
        cols = slice(start, start+batch)
        x = a[:, cols].copy(order='C')
        y = np.empty_like(x)
        for j in range(n):
            left[j, cols] = x[0]
            right[-1-j, cols] = x[-1]
            y = y[:len(x)-1]
            np.add(x[1:], x[:-1], out=y)
            y >>= 1
            x, y = y, x
    shape = np.moveaxis(p, axis, 0).shape
    return (np.moveaxis(left.reshape(shape), 0, axis),
            np.moveaxis(right.reshape(shape), 0, axis))


def project_lower(p, c, d, bits):
    # Replace t by c*x/(d*(1-x)+c*x) on the first axis.
    # Multiply by the positive denominator to the first-axis degree.
    n = len(p) - 1
    scale = [c**i * d**(n-i) for i in range(n+1)]
    peak = max(max(abs(row.min()), abs(row.max())) * w
               for row, w in zip(p, scale))
    shift = max(0, peak.bit_length() - bits)
    out = np.empty(p.shape, dtype=object)
    for i, w in enumerate(scale):
        out[i] = (p[i]*w) >> shift
    return out


def splits(p, small):
    require(p.dtype == object and all(type(x) is int for x in p.flat),
            "expected integer Bernstein bounds")
    table = project_lower(p, 1, 1, 230)
    left, right = halves(table, 0)
    del table
    if small:
        part = project_lower(left, 27, 32, 180)
        del left
        low, high = halves(part, 2)
        del part
        mid, top = halves(high, 2)
        del high
        rows = [subdivide(child) for child in halves(top, 0)]
        del top
        rows.extend(subdivide(child) for child in halves(mid, 0))
        del mid
        r, s = subdivide(low)
        del low
        t, u = subdivide(right)
        return (r+t+sum(x for x, _ in rows),
                max(1+u, 2+s, 4+max(y for _, y in rows)))
    # On the lower r interval retain precision through a z^2 split on the right.
    a,b=subdivide(left)
    del left
    rows = [subdivide(child) for child in halves(right, 2)]
    return a+sum(x for x, _ in rows), max(1+b, 2+max(y for _,y in rows))


def line_depth(q, axis, bias, max_depth=3):
    bias = np.uint64(bias)
    a = np.moveaxis(q, axis, 0)
    if a[0].min() <= bias or a[-1].min() <= bias:
        return 0
    mask = a.min(axis=0) <= bias
    if not mask.any() or mask.sum()*5 > mask.size:
        return 0
    x = a[:, mask]
    for depth in range(1, max_depth+1):
        left, right = halves(x, 0)
        if left[-1].min() <= bias:
            return 0
        both = np.concatenate((left, right), axis=1)
        bad = both.min(axis=0) <= bias
        if not bad.any():
            return depth
        x = both[:, bad]
    return 0


def reduce_boxes(q, bias, preferred):
    # Replace one coordinate by a lower surface, using positive
    # Bernstein basis functions of sum one on the omitted axis.
    for omit in range(3):
        if omit == preferred:
            continue
        a = np.moveaxis(q, omit, 0)
        if a[:, ::a.shape[1]-1, ::a.shape[2]-1].min() <= bias:
            continue
        # Keep only slices that have a nonpositive coefficient.
        # Each block of at most 24 consecutive active slices is
        # bounded by its own two-dimensional coefficientwise minimum.
        lo = np.minimum.reduce(a, axis=(1,2))
        active = np.flatnonzero(lo <= bias)
        groups = [a[ix].min(axis=0) for ix in
                  (active[k:k+24] for k in range(0, len(active), 24))]
        assert groups
        stack = [(np.stack(groups, axis=-1), 0)]
        leaves = 0
        high = 0
        budget = 8
        while stack:
            p, level = stack.pop()
            active = p.min(axis=(0,1)) <= bias
            if not np.any(active):
                leaves += 1
                high = max(high, level)
                continue
            if not budget:
                break
            p = p[:, :, active]
            i = np.unravel_index(p.argmin(), p.shape)
            scores = []
            for j in (0,1):
                n = p.shape[j]-1
                k = int(i[j])
                if 0 < k < n:
                    low, up = list(i), list(i)
                    low[j] -= 1
                    up[j] += 1
                    d = int(p[tuple(low)]) + int(p[tuple(up)]) - 2*int(p[i])
                    scores.append((k*(n-k)*d,j))
            if not scores:
                break
            for child in halves(p, max(scores)[1]):
                stack.append((child,level+1))
            budget -= 1
        else:
            return leaves, high
    return 0, 0


def subdivide(p):
    # Balance the first-axis endpoint corners separately on both halves.
    n = len(p)-1
    a = min(p[0, ::max(1,p.shape[1]-1), ::max(1,p.shape[2]-1)].flat)
    b = min(p[-1, ::max(1,p.shape[1]-1), ::max(1,p.shape[2]-1)].flat)
    require(a > 0 and b > 0, "failed corner bound")
    c = min(range(22, 43), key=lambda k: abs(a*32**n - b*k**n))
    p = project_lower(p, c, 32, 62)
    # Each stored entry is in [0,2^63-1]. Midpoint sums fit in uint64.
    bias = 1 << 62
    q = np.empty(p.shape, dtype=np.uint64)
    for i, row in enumerate(p):
        q[i] = row + bias
    del p
    stack = [(q, 0)]
    count, depth = 0, 0
    while stack:
        q, level = stack.pop()
        index = tuple(map(int, np.unravel_index(q.argmin(), q.shape)))
        if int(q[index]) > bias:
            count += 1
            depth = max(depth, level)
            continue
        scores = []
        for j, k in enumerate(index):
            n = q.shape[j]-1
            if k in (0, n):
                continue
            left, right = list(index), list(index)
            left[j] -= 1
            right[j] += 1
            diff = int(q[tuple(left)]) + int(q[tuple(right)]) - 2*int(q[index])
            scores.append((k*(n-k)*diff, j))
        require(scores and level < 80, "failed polynomial bound")
        axis = max(scores)[1]
        k = line_depth(q, axis, bias)
        if k:
            count += 1 << k
            depth = max(depth, level+k)
            continue
        leaves, h = reduce_boxes(q, bias, axis)
        if leaves:
            count += leaves
            depth = max(depth, level+h)
            continue
        for child in halves(q, axis):
            stack.append((child, level+1))
    report("subtree", count, depth)
    return count, depth


def nonnegative(coefficients):
    den = 10**12
    lo = 5*den - isqrt(24*den**2) - 1
    mid = 3*den - isqrt(8*den**2)
    for small, a, b in [(False, lo, mid), (True, mid-1, den)]:
        q = polynomial(coefficients, small)
        assert q.shape == (259,128,65)
        report("built polynomial for", "low" if small else "high", "eta")
        if small:
            check_integral(q, coefficients)
            report("radial integral checked")
            check_longitudinal(q, coefficients)
        else:
            check_high(q, coefficients)
        report("starting Bernstein conversion")
        q = lower_table(q, a, b, den)
        report("checking positivity")
        boxes = splits(q, small)
        report("certified", boxes[0], "boxes to depth", boxes[1])
        _u_print("Positive Bernstein boxes and maximum depth", *boxes, flush=True)
        del q


# Lattice Green integrals. The two parts meet at GREEN_T=98.
GREEN_T = 98
M = 384
GREEN_B = 18
GRID = 10**17


def times(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i+j] += x*y
    return out


@cache
def negative_exp(n):
    # Bounds for exp(-n) with integer n >= 1.
    m = 4*n + 160
    d = factorial(m)
    power = d
    total = d
    for j in range(1, m+1):
        power = (power*n)//j
        total += power
    require(2*n < m+1, "exponential tail")
    return Fraction(d, total + power), Fraction(d, total)


def pi32():
    def atan_bounds(q):
        a = sum(Fraction((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(24))
        return a, a + Fraction(1, 49*q**49)
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    lo, hi = 16*a-4*d, 16*b-4*c
    size = 10**28
    r = isqrt(int(lo**3 * size**2))
    t = isqrt(int(hi**3 * size**2))
    return Fraction(r, size), Fraction(t+1, size)


@cache
def series_terms(n):
    # Coefficient in units (t/2)^k/k!.
    return [comb(k, (k-n)//2) if k >= n and (k-n) % 2 == 0 else 0
            for k in range(M+1)]


@cache
def short_product(d):
    if len(d) == 1:
        return series_terms(d[0])
    x, y = short_product(d[:-1]), series_terms(d[-1])
    out = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    out[i+j] += a*b*comb(i+j, i)
    return out


@cache
def integration_data():
    m = 3*M
    den = factorial(m)
    value = term = den
    E = [den]
    for k in range(1, m+1):
        term = (term*(3*GREEN_T))//k
        value += term
        E.append(value)
    return den, E


def short_time(d):
    den, E = integration_data()
    a = b = 0
    table = short_product(d)
    for c, e in zip(table, E):
        a = 6*a+c
        b = 6*b+c*e
    u, v = negative_exp(3*GREEN_T)
    scale = 3 * 6**(len(table)-1)
    # I_n(t) <= exp(t) and its omitted series is bounded by the
    # tail of the ordinary exponential on [0,GREEN_T].
    require(2*GREEN_T < M+1, "series length")
    error = 6*GREEN_T*Fraction(GREEN_T**M, factorial(M))
    return (a-v*b/den)/scale, (a-u*b/den)/scale + error


@cache
def large_coeff(n):
    # T_n(1-u) from the Chebyshev recurrence.
    a, b = [1], [1, -1]
    for _ in range(n):
        c = times([2, -2], b)
        for i, w in enumerate(a):
            c[i] -= w
        a, b = b, c
    half = [Fraction(comb(2*j, j), 8**j) for j in range(GREEN_B)]
    poly = times(a, half)

    def moment(j):
        return Fraction(factorial(2*j), 4**j*factorial(j))
    v = [w * moment(j) for j, w in enumerate(poly)]
    # Uniform bound on the error in sqrt(2*pi*t) exp(-t) I_n(t).
    x = 2*moment(GREEN_B)/(2*GREEN_T)**GREEN_B
    y = 3*GREEN_T*negative_exp(GREEN_T)[1]
    z = 2*negative_exp(GREEN_T//2)[1] * sum(abs(w)*Fraction(2, GREEN_T)**j for j, w in enumerate(v))
    return v, x+y+z


def long_time(d):
    coeff = [1]
    norm, err = 1, 0
    for n in d:
        v, e = large_coeff(n)
        coeff = times(coeff, v)
        upper = sum(abs(w)/GREEN_T**j for j, w in enumerate(v))
        err = err*(upper+e) + norm*e
        norm *= upper
    u = sum(w/((2*j+1)*GREEN_T**j) for j, w in enumerate(coeff))
    lo, hi = pi32()
    require(u > err and 2*GREEN_T == 14**2, "large time integral")
    return (u-err)/(14*hi), (u+err)/(14*lo)


def green(d):
    a, b = short_time(tuple(sorted(d)))
    c, e = long_time(d)
    i = ((a+c)*GRID)//1
    j = -((-(b+e)*GRID)//1)
    require(0 < i < j <= i+3, "Green function enclosure")
    return i, j


# Finite spin calculations. Bits 0 to 6 refer to the central star.
SCALE = 10**12
CORE = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
        (-1, 0, 0), (0, -1, 0), (0, 0, -1)]
SHELL = [v for v in product(range(-2, 3), repeat=3) if sum(map(abs, v)) == 2]
SITES = CORE + SHELL


def select(x, indices):
    return sum(((x >> i) & 1) << j for j, i in enumerate(indices))


def place(x, indices):
    return sum(((x >> j) & 1) << i for j, i in enumerate(indices))


def parity(x, mask):
    return 1-2*((x & mask).bit_count() & 1)


def group():
    for order in permutations(range(3)):
        for signs in product([-1, 1], repeat=3):
            yield [SITES.index(tuple(x[j]*s for j, s in zip(order, signs)))
                   for x in SITES]


def front(diag):
    def height(v):
        x, y, z = v
        return x-y if diag else x

    def reflect(v):
        x, y, z = v
        return (y, x, z) if diag else (-x, y, z)

    require(set(map(reflect, CORE)) == set(CORE), "core symmetry")
    left = [i for i, v in enumerate(SHELL) if height(v) > 0]
    right = [SHELL.index(reflect(SHELL[i])) for i in left]
    fixed = [i for i, v in enumerate(SHELL) if not height(v)]
    require(sorted(left+right+fixed) == list(range(18)), "reflected shell")
    return left, right, fixed


def difference(i, j):
    return tuple(sorted((abs(a-b) for a, b in zip(SITES[i], SITES[j])), reverse=True))


@cache
def congruence(mask):
    pins = [v for i, v in enumerate(SITES) if mask >> i & 1]
    require(pins and mask < 1 << len(SITES), "congruence indices")
    patterns = []
    for axes in permutations(range(3)):
        for signs in product([-1, 1], repeat=3):
            t = [tuple(s*p[j] for s, j in zip(signs, axes)) for p in pins]
            lo = tuple(map(min, zip(*t)))
            patterns.append(sorted(tuple(p-q for p, q in zip(v, lo)) for v in t))
    return min(patterns)


def fourier():
    coeff = {(i, j, k): c for i, j, k, c in FREQUENCIES}
    require(len(coeff) == len(FREQUENCIES) and
            all(min(v) >= 0 for v in coeff), "frequency indices")
    nonnegative(coeff)
    net = defaultdict(int)
    for indices, w in coeff.items():
        net[tuple(sorted(indices, reverse=True))] += w
    den = sum(net.values())
    require(den > 0, "positive normalization")
    local = [0]*len(PAIRS)
    total = 0
    for d, w in sorted(net.items()):
        if not w:
            continue
        if d != (0, 0, 0):
            j = [difference(*v) for v in PAIRS].index(d)
            local[j] = w
        a, b = green(d)
        total += max(w*a, w*b)
    return Fraction(net[0, 0, 0], den), [Fraction(t, den) for t in local], Fraction(total, den*GRID)


def form():
    bound = Fraction(UPPER)
    ratio = Fraction(RATIO)
    require(bound > 0 and 1 < ratio <
            sum((2*bound)**j / factorial(j) for j in range(34)), "coupling")
    constant, coeff, integr = fourier()
    constant -= integr*(ratio**2+1)/(ratio**2-1)
    pairs = [(0, 1, integr)] + [(i, j, w) for (i, j), w in zip(PAIRS, coeff)]

    den = lcm(SCALE, constant.denominator, *(w.denominator for _, _, w in pairs))
    obj = defaultdict(int)
    obj[0] = int(den*constant)
    for i, j, w in pairs:
        require(0 <= i < j < len(SITES), "pair")
        obj[(1 << i) | (1 << j)] += int(den*w)
    for i, j, w in EQUALITIES:
        require(0 < i < 1 << 25 and 0 < j < 1 << 25 and congruence(i) == congruence(j)
                and i.bit_count() % 2 == 0, "equal correlations")
        obj[i] += w*(den//SCALE)
        obj[j] -= w*(den//SCALE)

    # Symmetrize before conditioning on a representative of each orbit.
    signed = defaultdict(int)
    for order in group():
        for mask, w in obj.items():
            signed[select(mask, order)] += w
    den *= 48
    rows = defaultdict(list)
    for mask, w in signed.items():
        rows[mask % 128].append((mask >> 7, w))
    return bound, ratio, den, rows


def core_transform(h, powers, neighborhoods):
    # For each of the six leaves of the star, count its positive shell neighbors.
    pos = [(h & mask).bit_count() for mask in neighborhoods]
    values = []
    for state in range(128):
        center = state & 1
        k = 0
        for i, z in enumerate(pos, 1):
            v = (state >> i) & 1
            k += (z if v else 5-z) + (v == center)
        values.append(powers[k])
    for i in range(7):
        bit = 1 << i
        for h in range(0, 128, 2*bit):
            for a in range(h, h+bit):
                b = a+bit
                values[a], values[b] = values[a]+values[b], values[a]-values[b]
    return values


UPPER = "0.22400813"
RATIO = "1565204145666020/1000000000000000"

# Integral estimates on the two transverse regions.
J1=F(43501,1000000)
Dlo=F(4500032965,10**15)
Dhi=F(4500032966,10**15)
L=F(99,50)
J0=F(134143,10000000)

def check_integral(q,co):
    d=max(j+k for i,j,k in co)
    assert d==128 and q.shape==(259,128,65)
    den=sum(co.values())
    assert den==1833356545410
    m=64
    l=q.shape[2]-1
    norm=den*4**(d+l+m+3)
    w=np.array([[comb(2*(j+k),j+k)*4**(l+m+3-j-k) for j in range(l+1)] for k in range(m+4)],dtype=object)
    Aw=q.sum(axis=1)@w.T
    A=Aw[:,:-2]
    B=2*A+3*Aw[:,1:-1]-Aw[:,2:]
    assert sum(A[:,0])==4*norm
    scale=10**14
    def coeff(b):
        eta=(1-b)**2/(2*b)
        t=eta/(4-eta)
        assert 0<=t<=1
        h=4/(1+b)**2
        # Contributions from powers in z^2.
        v=[F(0)]*(m+2)
        for j in range(m+1):
            v[j]+=h*(1+t/2)
            v[j+1]+=h*t/2
            h*=t*t*(2*j+1)/(2*j+2)
        return np.array([int(x*scale) for x in v],dtype=object)
    C=A-Aw[:,1:-1]
    d+=1
    r=len(A)+1-d
    M=lcm(*range(1,max(d,r)+1))
    def primitive(v):
        # Excluding the entry z^(−1) in the radial Laurent integral.
        a,b=v.numerator,v.denominator
        m=M*b**r*a**d
        return np.array([a**(k+d)*b**(r-k)*(M//k) if k else 0 for k in range(-d,r+1)],dtype=object),m
    def logbound(a,b):
        x=(b-a)/(b+a)
        assert 0<x<F(1,10)
        D=1<<1800
        num,den=x.numerator,x.denominator
        p,s=num,den
        K=501
        u=0
        for k in range(1,K,2):
            u+=(2*D*p)//(s*k)
            p*=num*num
            s*=den*den
        # floor error per term <1, tail at most 3x^K.
        return u,u+K+1+3*D*p//s,D
    grid=sorted(set([171573]+list(range(171580,172001,10))+list(range(172050,174001,50))+list(range(174100,180001,100))+list(range(180500,200001,500))+list(range(201000,1000001,1000))))
    a=F(grid[0],10**6)
    assert (1-a)**2 <4*a
    av,ad=primitive(a)
    out=0
    gain=0
    over=0
    low=0
    high=0
    sm=0
    for v in grid[1:]:
        b=F(v,10**6)
        bv,bd=primitive(b)
        coef=coeff(b)
        poly=np.array([0,*(A@coef),0],dtype=object)
        polyB=np.array([0,*(B@coef),0],dtype=object)
        l,h,t=logbound(a,b)
        num=int(poly@bv)*ad-int(poly@av)*bd
        lo=F(num,bd*ad)+F(int(poly[d])*(l if poly[d]>=0 else h),t)
        j=lo*10**16//(norm*scale)
        out+=j
        hi=F(num,bd*ad)+F(int(poly[d])*(h if poly[d]>=0 else l),t)
        over+=-((-hi*10**16)//(norm*scale))
        eta=(1-a)**2/(2*a)
        assert 0<eta<2
        numB=int(polyB@bv)*ad-int(polyB@av)*bd
        loB=F(numB,bd*ad)+F(int(polyB[d])*(l if polyB[d]>=0 else h),t)
        if a>=F(82,100):
            assert L<=2-eta
            gain+=max(0,j)*2*L
            sm+=-((-hi*10**16)//(norm*scale))
            p=C@coef
            polyD=np.array([*p,0,0],dtype=object)-2*np.array([0,*p,0],dtype=object)+np.array([0,0,*p],dtype=object)
            numD=int(polyD@bv)*ad-int(polyD@av)*bd
            loD=F(numD,bd*ad)+F(int(polyD[d])*(l if polyD[d]>=0 else h),t)
            hiD=F(numD,bd*ad)+F(int(polyD[d])*(h if polyD[d]>=0 else l),t)
            low+=loD*10**16//(4*norm*scale)
            high+=-((-hiD*10**16)//(4*norm*scale))
        else:
            gain+=(max(0,loB)*10**16*(2-eta))//(2*norm*scale)
        a,av,ad=b,bv,bd
    assert a==1
    ans=out*INV_PI / (32*10**16)
    _u_print('Radial lower bound',int(ans*10**10),'units 1e-10, credit per axis loss >',J0,flush=True)
    assert ans>J0
    gain*=INV_PI / (32*10**16)
    _u_print("Axis gain",int(gain*10**10),"units 1e-10",flush=True)
    assert gain>J1
    upper_mass=over*INV_PI / (32*10**16)
    assert gain*J0>upper_mass*J1
    _u_print("Normalized radial moment exceeds",int(10**12*gain*J0/upper_mass),flush=True)
    _u_print("D range",10**15*low*J0//over,-((-10**15*high*J0)//out), flush=True)

    assert 0<out<=over and 0<low<=high
    _u_print("Small disk coefficient below",int(sm*2*L*J0*10**10//out)+1, "units 1e-10",flush=True)
    assert sm*2*L*J0 < J1*out
    assert Dlo*over<=low*J0 and Dhi*out>=high*J0


Jhigh=F(13088,100000000)

def check_high(q,co):
    d=max(j+k for i,j,k in co)
    assert d==128 and q.shape==(259,128,65)
    den=sum(co.values())
    assert den==1833356545410
    m=64
    l=q.shape[2]-1
    norm=den*4**(d+l+m+1)
    w=np.array([[comb(2*(j+k),j+k)*4**(l+m+1-j-k) for j in range(l+1)] for k in range(m+2)],dtype=object)
    A=q.sum(axis=1)@w.T

    scale=10**14
    def coeff(a,b):
        eta=(1-a)**2/(2*a)
        t=(4-eta)/eta
        assert 0<=t<=1
        h=4/(1+b)**2
        # Contributions from powers in z^2.
        v=[F(0)]*(m+2)
        for j in range(m+1):
            v[j]+=h*(F(1,2)+t)
            v[j+1]+=h*t*t/2
            h*=t*t*(2*j+1)/(2*j+2)
        return np.array([int(x*scale) for x in v],dtype=object)
    r=len(A)-1-d
    M=lcm(*range(1,max(d,r)+1))
    def primitive(v):
        # Excluding the entry z^(−1) in the radial Laurent integral.
        a,b=v.numerator,v.denominator
        m=M*b**r*a**d
        return np.array([a**(k+d)*b**(r-k)*(M//k) if k else 0 for k in range(-d,r+1)],dtype=object),m
    def logbound(a,b):
        x=(b-a)/(b+a)
        assert 0<x<F(1,10)
        D=1<<1800
        num,den=x.numerator,x.denominator
        p,s=num,den
        K=501
        u=0
        for k in range(1,K,2):
            u+=(2*D*p)//(s*k)
            p*=num*num
            s*=den*den
        # floor error per term <1, tail at most 3x^K.
        return u,u+K+1+3*D*p//s,D
    grid=[*range(101100,160000,200),*range(160000,170000,50),*range(170000,171560,10),171560,171565,171570,171572]
    a=F(grid[0],10**6)
    assert (1-a)**2 <8*a
    av,ad=primitive(a)
    out=0
    for v in grid[1:]:
        b=F(v,10**6)
        bv,bd=primitive(b)
        poly=A@coeff(a,b)
        l,h,t=logbound(a,b)
        num=int(poly@bv)*ad-int(poly@av)*bd
        lo=F(num,bd*ad)+F(int(poly[d])*(l if poly[d]>=0 else h),t)
        out+=lo*10**16//(norm*scale)
        a,av,ad=b,bv,bd
    assert (1-a)**2>4*a
    ans=out*INV_PI / (32*10**16)
    _u_print('High eta lower bound',int(ans*10**10),'units 1e-10',flush=True)
    assert ans>Jhigh

numerators=[260,726,1806,3950,7687,13348,20164,24563,19999]
width=F(11,200)
n=len(numerators)-1

def moments():
    g=[]
    for i in range(7):
        g.append((INV_PI/8)*width**(i+1)*sum(F(t*comb(n,j),10000*(n+1+i)*comb(n+i,j)) for j,t in enumerate(numerators)))
    # Exact positive Taylor truncation: 1/(1-d/2)^2 >= 1 + d + 3/4 d^2 + 1/2 d^3 + 5/16 d^4
    # and 1/((1-d)(1-d/2)^2) >= 1 + 2d + 11/4 d^2 + 13/4 d^3 + 57/16 d^4 for 0 <= d < 1.
    return g[0]+g[1]+F(3,4)*g[2]+F(1,2)*g[3]+F(5,16)*g[4], (g[2]+2*g[3]+F(11,4)*g[4]+F(13,4)*g[5]+F(57,16)*g[6])/2

G0,G1=moments()

def check_longitudinal(q,co):
    assert q.shape==(259,128,65) and sum(co.values())==1833356545410
    C=4**128*sum(co.values())
    # A(v)=sum_i a_i B_{i,8}((v-0.945)/0.055), expanded in powers of v.
    a=np.zeros(n+1,dtype=object)
    for i,t in enumerate(numerators):
        for j in range(i+1):
            for k in range(n-i+1):
                a[j+k]+=int(t*comb(n,i)*comb(i,j)*(-189)**(i-j)*200**j*comb(n-i,k)*(-1)**k*200**(n-i))
    assert sum(a)==numerators[-1]*11**n
    w=q*(10000*11**n*20)
    w[128:129+n,0,0]-=20*C*a
    w[128:129+n,1,0]-=17*C*a
    v=lower_r_table(w,189,200,200)
    del w
    v=project_lower(v,1,1,220)
    for i in range(0,len(v),4):
        block=bernstein_axis(bernstein_axis(v[i:i+4],1),2)
        assert min(block.flat)>0
    _u_print('Longitudinal minorant verified on',v.size,'Bernstein coefficients. G0, G1',G0,G1,flush=True)


# Geometry of the two neighbourhoods before integrating auxiliary sites.
CHAIN = 3


def verify_geometry():
    def adjacent(x,y):
        return sum(abs(a-b) for a,b in zip(x,y))==1
    def neighbours(x):
        return {tuple(a+(k==j)*s for k,a in enumerate(x)) for j,s in product(range(3),(-1,1))}
    def pair(a,b):
        return {(a,b,t) for t in (0,-1)}
    for disp in [(2,0),(1,1)]:
        A,B=pair(0,0),pair(*disp)
        NA=set.union(*map(neighbours,A))-A
        NB=set.union(*map(neighbours,B))-B
        C=NA&NB
        assert C==pair(1,0)|(set() if disp==(2,0) else pair(0,1))
        U,V=NA-C,NB-C
        assert (A|U).isdisjoint(B|V)
        assert not any(adjacent(x,y) for x,y in product(A|U,B|V))
        for D,Q in ((A,U),(B,V)):
            for p in Q:
                w=neighbours(p)
                assert len(w&D)==1
                if p[2] in (-1,0):
                    assert w&Q=={(*p[:2],-1-p[2])}
                else:assert not w&Q
                assert len(w-(D|Q))==4+int(p[2] not in (-1,0))
        assert all(sum(map(abs,p))<=2 for p in NA)
        _u_print("displacement",disp,"common",len(C),"free per side",len(U),"verified")


        # Integrate every exterior spin adjacent to one free q or tip only.
        T=A|U|B|V|C
        leaves=set.union(*[neighbours(p) for p in (U|V)])-T
        leaves={x for x in leaves if len(neighbours(x)&(U|V))==1}
        for side,other in ((U,V),(V,U)):
            for p in side:
                tips=neighbours(p)&leaves
                onplane=p[2] in (-1,0)
                assert len(tips)==(len(C)//2 if onplane else 1)
                for x in tips:
                    n=neighbours(x)
                    assert n&(U|V|A|B)=={p}
                    if onplane:
                        y=(*x[:2],-1-x[2])
                        assert n&leaves=={y}
                        assert neighbours(y)&(U|V)=={(*p[:2],-1-p[2])}
                    else: assert not n&leaves
        # Extend each extra spin away from the two layers. Verify
        # the exact induced adjacency of the new paths.
        chains = []
        for p in leaves:
            step = 1 if p[2] >= 0 else -1
            chains.append([(*p[:2], p[2]+step*i) for i in range(CHAIN+1)])
        extra = {v for chain in chains for v in chain[1:]}
        assert len(extra) == len(leaves)*CHAIN
        assert extra.isdisjoint(T|leaves)
        for chain in chains:
            for j in range(1, CHAIN+1):
                wanted = set(chain[j-1:j] + chain[j+1:j+2])
                assert neighbours(chain[j]) & (T|leaves|extra) == wanted
        _u_print('Additional spins and path sites', len(leaves), len(extra))

@lru_cache(None)
def envelope(r,b):
    # For b leaves per side use the extreme rows and all remaining fields.
    u = (F(0), F(56682, 10000), F(49809, 10000))[b]
    tip = F(85324, 10000)
    # A tip's extra spin has four exterior bonds and an attached chain.
    # A pair's extra spin has three exterior bonds and an attached chain.
    R = r**5
    for _ in range(CHAIN):
        R = r**4 * (r*R + 1) / (R + r)
    S = F(54516, 10000)
    assert S*r >= R and S > 1
    assert tip*(R+r) >= r**4*(r*R+1)
    pair=list(product((1,-1),repeat=2))
    def matches(x,y):return sum(i==j for i,j in zip(x,y))
    def inverse(x,y):return prod(u if i==j else -1 for i,j in zip(x,y))
    for a in pair:
        for leaves in product(pair,repeat=b):
            w=[]
            for q in pair:
                field=r**((4-b)*matches(a,q))
                for z in leaves:
                    field*=sum(S**matches(z,f)*r**(matches(f,q)+int(f[0]==f[1])) for f in pair)
                w.append(field)
            for x in pair:assert sum(v*inverse(x,q) for q,v in zip(pair,w))>=0
    return u,tip

def image(n,r,phi,b):
    # b shared positions, including n differentiated ones.
    assert 1<=n<=b<=2
    a=(r*r+1)/(r*r-1)
    order=[(1,0),(0,1),(-1,0),(0,-1)]
    pts=[(x,y,-1) for x,y in order]+[(0,0,-2)]
    pts+=[(x,y,0) for x,y in order]+[(0,0,1)]
    @lru_cache(None)
    def cond(ha,hb,L):
        first=0
        total=0
        for A,B in product((1,-1),repeat=2):
            Z=0
            for t in product((1,-1),repeat=n):
                h=L+sum(t)
                Z+=prod(t)*(-B)*phi[abs(h)//2]*r**((-B*h)//2)
            wt=r**((11+A*B+A*ha+B*hb)//2)
            first+=wt*Z*r**(-A*B)
            total+=wt
        return first/(2**n),total
    table=[]
    for mask in range(1024):
        x=[1-2*((mask>>i)&1) for i in range(10)]
        H=prod(2*(a-x[i]*x[i+5]) for i in range(n))
        num,den=cond(sum(x[:5]),sum(x[5:]),sum(x[5+n:9]))
        l=r**sum(x[i]==x[i+5] for i in range(b,4))
        table.append((num*l,den*l,H/2))
    t,d,h=np.asarray(table).T
    U,tip=envelope(r,b)
    def act(a,inv=False):
        a=a.copy()
        for i in range(10):
            if i%5<b:continue
            u=tip if i%5==4 else U
            v=a.reshape(-1,2,1<<i);y,z=v[:,0].copy(),v[:,1].copy()
            if inv:v[:,0],v[:,1]=(u*y-z)/(u*u-1),(u*z-y)/(u*u-1)
            else:v[:,0],v[:,1]=u*y+z,u*z+y
        return a
    G=act(t)
    Z=act(d)
    R=G**2/Z
    if isinstance(r,F):
        assert min(d)>0 and min(h)>0 and min(Z)>0
        # Find rational upper tables with bounded denominators. No trust
        # in the discovery algorithm is needed; verify the forward map.
        def up(x):
            return np.array([F(-(-u*2**80//1),2**80) for u in x],dtype=object)
        c=up(act(up(R),True)/d)
        assert np.all(act(d*c)*Z >= G**2)
    else:c=act(R,True)/d
    return tuple(pts),h*c
def projection(n,r,phi):
    p,t=image(n,r,phi,2)
    if n==1:t=(t*2+image(n,r,phi,1)[1])/3
    return p,t


# Local commutators and support corrections.

def correction(r):
    verify_geometry()
    alpha=F(457,1000)
    gamma=F(119,1000)
    phi=(F(1),F(9155,10000),F(7289,10000))
    a=(r*r+1)/(r*r-1)
    b=2*r/(r*r-1)
    dirs=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)]
    O=(0,0,0);H=(0,0,1);N=(1,0,0);P=(1,0,1)
    def plus(i,d):return tuple(x+y for x,y in zip(i,d))
    def star(i):return [i]+[plus(i,d) for d in dirs]
    def X(n):
        return np.array([[1-2*((i>>j)&1) for j in range(n)] for i in range(1<<n)],dtype=object)
    def U(x,h,F):
        return x*np.array(F,dtype=object)[np.asarray(abs(h)//2,dtype=int)]*_fpow(r, (x*h)//2)
    def inverse(v):
        w=np.array([[v[i,j]*(-1)**((i^j).bit_count())/(r*r-1)**5 for j in range(32)] for i in range(32)],dtype=object)
        assert np.array_equal(v@w,np.eye(32,dtype=int))
        return w
    def funcN(adj,F):
       pts=tuple(dict.fromkeys(star(O)+(star(N) if adj else [])+[H]+([P] if adj else [])))
       sp=dict(zip(pts,X(len(pts)).T)); i=O;j=N if adj else i
       h=lambda j:sum(sp[q] for q in star(j)[1:])
       x=sp[i];y=sp[j];k=h(i);l=h(j)
       if not adj:
         v=U(-x,k,F);w=U(x,k,F)
         f=(-2*(a-1)*x*v*_fpow(r, -x*sp[H]) - b/2*(x*(_fpow(r, x*k)-1)*v+x*(_fpow(r, -x*k)-1)*w))
       else:
         f=-b/2*(-x*(_fpow(r, -x*(k-2*y))-1)*U(-y,l,F) + U(-y,l-2*x,F)*x*(_fpow(r, -x*k)-1))*_fpow(r, -x*sp[H]-y*sp[P])
       return pts,f/2
    def funcV(adj,F):
       if not adj:
         pts=tuple(star(O)+star(H))
         z=X(5)
         v=_fpow(r, (5+z@z.T)//2);u=U(z[:,0],z[:,1:].sum(axis=1),F)
         M=np.diag(u)[:,np.arange(32)^1]
         return pts,(((v@M@inverse(v)@M.T@v-M.T@v@M)/v).T/2).ravel()
       pts=tuple(dict.fromkeys(star(H)+star(N)))
       z=dict(zip(pts,X(len(pts)).T));A=z[O];B=z[H];C=z[N];D=z[P]
       L=sum(z[v] for v in star(H)[1:] if v!=P);R=sum(z[v] for v in star(N)[1:] if v!=O)
       def g(x,y):return _fpow(r, (1+x*y)//2)
       def ig(x,y):return x*y*g(x,y)/(r*r-1)
       f=0
       for i,j,k,l in product([-1,1],repeat=4):
          f+=g(A,i)*g(C,j)*U(i,j+L,F)*ig(-i,k)*ig(j,-l)*U(l,k+R,F)*g(k,B)*g(l,D)
       f=f/(g(A,B)*g(C,D))-U(-C,R+A,F)*U(-B,L+D,F)*_fpow(r, -A*B-C*D)
       return pts,f/2
    def weights(alpha,gamma,D=Dlo):
        p=2*(J0+Jhigh)+G0
        l=F(37,20)
        pw=G1+D
        py=G1*l+L*D
        t=J1+l*G0
        n=2*alpha*p+2*alpha**2*gamma*t
        v=-alpha**2*p
        b=-alpha**2*gamma**2*t
        return [n,4*n-4*(pw*alpha+py*alpha**2*gamma),v,4*v+2*pw*alpha**2,12*v,4*v,b,4*b+2*py*alpha**2*gamma**2,-2*alpha*pw]

    def ZO(phi):
        pts=tuple(star(O)+[H])
        z=dict(zip(pts,X(len(pts)).T)); x=z[O]; k=sum(z[v] for v in star(O)[1:])
        return pts, -x*U(-x,k,phi)*_fpow(r, -x*z[H])

    def tables(phi,projection):
        B=[b*(r**j+r**-j)/2 for j in range(3)]
        return [funcN(0,phi),funcN(1,phi),funcV(0,phi),funcV(1,phi),projection(1,r,phi),projection(2,r,phi),funcN(0,B),funcN(1,B),ZO(phi)]

    def terms():
        for c,e,f in zip(weights(alpha,gamma,Dlo),weights(alpha,gamma,Dhi),tables(phi,projection),strict=True):
            assert type(c) is F and all(type(v) in (int,F) for v in f[1])
            assert type(e) is F
            yield (c,e),f
    grid=10**14
    scale=grid*1024
    obj=defaultdict(int)
    for c,(pts,v) in terms():
        indices=[SITES.index(i) for i in pts]
        assert len(indices)<=10
        x=[(min(c[0]*y,c[1]*y)*grid)//1 for y in v]
        assert x==x[::-1] and len(x)==(1<<len(pts))
        for j in range(len(pts)):
            m=1<<j
            for i in range(len(x)):
                if not i&m:
                    x[i],x[i+m]=x[i]+x[i+m],x[i]-x[i+m]
        for j,w in enumerate(x):
            if w:
                assert j.bit_count()%2==0
                obj[place(j,indices)]+=w*(1024//len(x))
    sym=defaultdict(int)
    for order in group():
        for mask,w in obj.items():
            sym[select(mask,order)]+=w
    _u_print('Local masks',len(obj),'after symmetry',len(sym),flush=True)
    return sym,48*scale


def unpack(n, text):
    raw = lzma.decompress(base64.b85decode("".join(text.split())))
    require(len(raw) % n == 0, "integer payload size")
    width = len(raw)//n
    planes = [raw[i*width:(i+1)*width] for i in range(n)]
    values = (int.from_bytes(bytes(b), "little") for b in zip(*planes))
    return [(v >> 1) ^ -(v & 1) for v in values]


INDEX = [
    (0, 0, [13245, 42315], [6, 2, 2, 0]),
    (0, 1, [13245], [7, 1]),
    (0, 2, [21435], [4, 4]),
    (0, 3, [], [8]),
    (0, 6, [13245], [7, 1]),
    (0, 7, [13245], [6, 1]),
    (0, 9, [21435], [4, 3]),
    (0, 11, [21435], [4, 5]),
    (0, 12, [], [8]),
    (0, 13, [], [7]),
    (0, 14, [], [9]),
    (0, 15, [-43215], [4, 5]),
    (0, 24, [13245, 42315], [4, 2, 0, 0]),
    (0, 25, [13245], [7, 1]),
    (0, 26, [], [8]),
    (0, 27, [], [9]),
    (0, 30, [13245], [7, 2]),
    (0, 36, [21435, 34125], [3, 1, 2, 2]),
    (0, 37, [], [9]),
    (0, 38, [21435], [5, 3]),
    (0, 45, [21435], [3, 3]),
    (0, 49, [34125], [2, 4]),
    (0, 50, [42315], [6, 1]),
    (0, 51, [-43215], [4, 4]),
    (0, 54, [], [8]),
    (0, 60, [43215], [6, 2]),
    (0, 102, [13245, 42315], [3, 1, 1, 0]),
    (1, 0, [1324657, 7564231], [6, 3, 6, 3]),
    (1, 1, [1324657], [14, 7]),
    (1, 2, [7564231], [10, 10]),
    (1, 3, [-7654321], [9, 11]),
    (1, 6, [1324657, 7564231], [6, 2, 6, 5]),
]
START = unpack(2, """
{Wp48S^xk9=GL@E0stWa761SMbT8$j;7vm|Azc74q-|m^YrY6WIO?TI&quUP1mGs(ERLEwxF$Dx$vKXs=f<L+yM;s1B7w9sMD|MC
^g!023A^Sfd?OWpyFsZ#Hzc3Pu`8+)ee$i@9jRSevt4_PUt^R-1CyEZq}CoBkAm;}J&$h&G3-QiPkfPN(@s)S7>uI@L>kRD^ZM_2
D6h^8QzG;j9}LT%20o72>8;9bXd9h?LK=B{4jL=xNmXxI*1b5qi-a}GWT2Y6r_{)P|4YDx#wxY5cbDenP0n;v>QvKWFuaM^+3nk4
bi1I1Jr>R-&|WUiG9S@gFR7`gyk#qTgMsJ-YG<KW<?SgF%F<}P3vd8o7e>L||62&kg}hZGPEL2mZ0Z|u#IeMSz+1fHj3A1KC*3&D
*H(<56j!aemwruG#l}d;ze`RihZ+}r9}H_G4!V*mi$71p4Kt5^z7+6QdZvD3?ww@rgFss-dX4R&FbcDK7DtozG5*++#Zu1_B`x<q
Y0a)+eiT<<mn!t@Kd#AXCXR3JUEf6W(QOErb;rcRv$sGE3)N5&cEmTU^;=QlQH~;Rp(M`{lmjsl7_Z@9X!04)d@aeOXKZTXSl-}6
!vdfbK3%L|`5sVBee^LxV+ls)Ta?F}QjTRwsYHHw+xTkbRl9(zW1B@3Jkdug`^u)#8uR5sOoPJf`p`<q#JxJ(03KG!@gnb}A<YFI
D#o}kJ#2FC`WpdIfs@u|ua6BEpcUdNLmaSg=J;W-jrAJTAduaMq2mdW*0CCf-14d9xW*iQYGY)G_ySUiqqCvd<pOW0qX3g)oj4}&
wg*x^Z_-y}XD$Z-vjYb?rKBcrOu-%Lg3M%*-(-_^VD7_oYrm0z2Qo3Ro+C!?8LU%tOHgRDhz**AT8|LYo)|VkKht^6E?vuq(hq`E
RS-HFnjYlb!;T8TykX)S>)$K@RAE<THrg2NFb_!kKzwcwJ)_j`uUxqK8AV2ALPMZQ|Dj?{j6Sa<4T`Z#&G(f!9X#hzTmAdon<j;p
a}t)HiYDZri6ZBP+$AAB(8xH>U;Acm<xxLmmOgAXV!m1fRz)(zgojukP%VwW(=M7M;k5C&mNi7$!B0A^D54-2#`MQ#ih4%bIfg%h
a5;S_cYbSRBZ6p4!|2HA%j?_kvg7=AvUQqvK{woj*R_%-7m-f+36U|_`*~s~B)Gbl!!QymER#o_)}?nt)oH9<<rwu7n~H%WASaRT
@fF4UfS-oNQ-Tqzg*uzsxZ$vH*ndjMCYl_*l4uHmli$Cov{(P4s@5X(JjBB4GnAc9vXmf!Q}Q7iJA6GbIQ5#3qr>~wj{Swtlhi(<
K}uay^F#}tOcheG4}IUj5V3*-Yv2cE2WnY!;wgLOWo0pEadlZ*wb1nWAK+t!I)fEJ!niYqp%Rx!pF^4|Gf)q`WH+E5fO(p0T^GpX
Jm!Zt%j6UNtv_jLG}5XNGT)vwIgYqyE=EyQ2G~<$d=~|L>`~@FnSV+8W^i;V$Q8(?23v>ITPH{LPo+4&a;Qmf^)=)vwx<ueGLR<x
GDT&&;Af<g@P*nVS#<l~9>eRp^txC>6;X;PD{O<;;xVCh%iq`{?Xtt~{O4|%J=Z6MWoyg5)I#YAv96@Zy;6-kdCQ_jCd>q`V+i_e
VBkkZ_5)}M3%C>atq!>AM*sF^uCjd{&1VRck_o?|&AFeLB<%KlpAs)$n(se%z$i8PvU>Uq{(7WnI{p{pa{pncKd`9Em)YdPU07iH
c+LV;f)`CTC_Vt%z=Sw=^~~Le+c6c*hMxizxFg<)V5qfR1GoclUf1p{rgNPXaeHrQpAvv$ae0O=`vhAkDPUp${d|Ij0f_On<Zm^+
QJj7(|M|sLV{#O=^wh02=T~7XPcj_r&8WX98Tab(j-dL&;lQ*K8+eXXfIDfN-N2^}lW6fFpJrMS24mrQh{t6e1?t~h3v;(LaB2r0
A5V?_Vm4xk8Wh5Bh_t6pHXwf-o(NY^Z^X3<7H`JelE71&D=XZXjSr;~@r}>2rF(aJ$rdqfE!<V^%mvMyGT5uy>X6uqPcH_&*sA@n
w}nO8w69r8MTX{DQ8lb_hIPwWwru2et6d%96&oKw@>eDDvIrMV3HC{2KBt{TMZtByTGHW=sByr~zz+XloVlq_&FJKWgt7?07F(cp
ied?A%cz}xHpN@-a9`eKPy(UPjdqJcZIzjT=flgrQ;p?K9#Zsx2`_4L3YARCgc`IV3zPS2XpAGhdyq+ZevLbhX0b#tsj*)D_Vv%S
WHz-$ws+8b^RrJ5?&lvTKwBz$-h7ucn~@8OkoLJ^di*lqak!n=t5N=n%ZL|d6^V-t13|3&lkB;9c!3RXucW>Jy4p8qd`Hs<_~SMB
mk|zPQuXzQ-?N<#VJWczhUA@(W=kv3h*}BEbpw_1<>tY<;rT1By$7RTwY9Ahr)p*%(;C^9N?B{6eP-ELsnbOC#)UwX@wu*M*tHTE
!=3i3pAEn3^~4YujpNr~Fy{NTN8}VCH8lnB1cxrBPV=pSU7VKkkLMKW>@va&eIi513J2-~K*JL|Djom!8YZz%YIXa?uWFT_M30G>
DglC<4+V+4o<V|2-LhJLV3(2bAT?t1mq_QTw$WXYycw_jTI5gvE9R#~uD4qz!~iDAkEb_o0V%-FAm5eqEkNKUq-siM3YYRD>N>~=
7p2)2z<(##Y#{>lKso-|0KpL{{}4WdTKq+;ax`l#Off{YgobP7Y`|Y^?F_XPStpHEnrIf<tg-Bbg=cl`%?whIp9~e;<Om)U=ZRG;
){7l~cs%i7zk<^EM;uS)UpHR*oql%cFWDdW`Zu&lZKFJ^d8r>l+?%fh8*nGPcQRRLVFNxLJDW5}Mt~@8ZP<RHPA7EGkv+(Vc*0Y?
0!`o^%s4V<05zNYR64rw>d1&OYxNwjylN*}+%_jk)&9B1K^SLNbq9udJzC)6nz`3QfTramP58jK2_~Y;jc6+A%dXUL5)pD@(fnHD
fW_W72Ro~pea*_Ymay_bl$`Q;n|tjXXZ}LG3^q$DI01)<cTf4dm5+E&l>Q<by<54<VeH{K4?PQEb#JLSaNFN2V-UM?;do`AP~(KL
m~)YmXI()Z362dw!-c>7Ql{Fp@t{KXPL{7uFECE;*+f-(Gu|iJ81a-vUPjIEHi3=#S}fD;6p9u)ncz9pLd;JU)SgsuVAhjCxyewt
z3q5k9*|v8wcu!64h{@|03S4Jo|SjyYTS@loo#oQ*eQ-A)})SZ505>kENK4hca^BtCLZ5wZUQhF^-l2Hs%MK;+ebt<!f7EQpl8m2
Tx#eMw%Sryuz|SAsY|W=GNm%|LjdjI6k}$5&y?pj{-2;xkBotLePS7;@YR(iv+Uj;w}|MI(R`7RFMi7MhI~>eB%bC)9h#TUTSK<D
IeZIBP`^c++!R?P=!7+X$t5Z$^QyQ6+0KS|Se6TU-hJU0<9)pP9Hz7;JkC&PK#gPzS7LqG`NA3c)TAjFm#oX?V2Il68}<GuFRU|H
Bxhf_L1TN$X{BTUKX}>Th6e{M_QIT9<jq111CTxr7wO$7EV4(ycHa~GHc3Y<OJZC`PjMY>3L0M=b1w3l`%$ZByLTFL(E`;LJ)vio
Xg?d75K9WEoOmWXEXAc)p7SpxYSmtOC~WxZj`FO<@=m4~AhQZsfI0exR>fn2@?`yTMn;d4Q8Jiqu?gPrsnuUyoJSrb%3whk4*oV`
p88;Qf8zP*349mYt<SBS9>5<*lFx#*gl|=tM!@`Jhe!m;Z0Nt{GDZe17yP&U3$;0BjoUebek_}3f8!7c?R~SeVmn?+0`!kC^*nX!
o4bE!LlKqcXRN2u|8RT*ikGOF9XXh;>_+pv*5E-35}Jf_9^CInHB46GB05_x;1KuM9|kNv|2Z40Ka+`RR@1rvCWSrrQm2>cSRGY=
#rCabHn>#XE@JwXF;{?m7Fes~cw2d9X;MrZyrkiGlId_fAm_jIJbL8F>|J%n7smrW^Mv%!&(eom!{;^ND3=Abv#R<8{iF@*0y6F6
f?g*L#gQ)pp>q1^^;lMeN3tlNyN?s3*D+5S$kevGTPH+Gm0@HCiKF*DR-Tt}Zu9BWPnsV~Q*#3Ki5I9W8_>aNR*J`ZSu(gT)%NZ=
MOR;s`+?Y?EHLI{K_tvC7jMnQ!$G9Or0qLFoUB<=3hn{*qGk-hilf!GT)6Hhx#$MII<X(wjm>WtN@Nq5S|4A9y0~&Xp#0;9$yx+t
H9vEMce!ikA#?OMx;$O9Qzn_EIhDk<@Fti1?}YV*#6QgNouwBfD;b}}g8amVn*bZHdUT7D;PxS&(wV>~+T{HT8%i?6C4W%ozqmbw
P4{J9ZEXTeiXZ>HsNP@L2bc$2GU<RT9m-T`x(|k}xDKD;Qf;la!sxFDb+_J_VdQ8MYHIQlGycQUFWT?r#S`3eM#y(=+TM{y5Jc^z
bJWFc5kCIo!st(5_Y2Iun>O2B1~U&wnNU}GCaSIg;~_$qC>Ep0{J3V$L;ciq<DT8BH^I^T97MTRLllkD?uuIIYSd4~wo-)8AlUm!
&>)haEUgVg$V*GV<=t|$pQOCq!0A+lGNz}p6|@?@hiFCzB3|iUDH7P^az15wUoa=wmtAa+OjgNq;Wh#HKEQCu|D~u6D5{Esy~Cg;
>++HhbxpLy7!I5iQobj~@bTrteH<n+K~1-belwWVM@Tt_2%)EE(4=RXGuf(40ba*~Xy!J9t_Y61Du$|7jo_5s-0L`HS^l?BuWKd|
<O;hI8}}fcq#kCMkwbg1%|KGzkL3hVs;gq>cXSvBM0)kjRAIFtcNYf#Cb6qy=|CnY5Nay)=n2LhROdkn3t17+cswOqxJt9y_Dc<7
3W>rV&#qJV(nh*(Rb}zjg5xZNADl3w1tXVL`TP5VVw?!O$m<@(@umBz_^iLkCUEhGFoSuL^+__IxfPdm8En-B^hzAe2C`LOJ;8Ou
l-SwA?6gUbsfHCQ#J}Ohg+-#GuKhsp&{%cor{5P9pv5>sWBT=KWf#c4`0r*U_Xwq*%5R43CJa2cYru+nVB~X;-;FS+)5y}xK8;)F
FhQYnY?NX`89VlStqepvMCceEVgOTxDx@TtAY=%7+44p<2+>)}<X>srFN}v7Ybv^$mJYuoZdbzQD7tXjk#SWbRcC*`=G0s|Jh308
%26TxBBKbuo;fjsg2F@#_q7AUBA@Qwb*Ou|$^+EvMWntM+76}$%X}jpFX_YtWjH2zST@{j{^EAtQ@VpK;v@&o=hiil!a6~4`fMsc
LPP<Qr~b_#KH0pyO)3rapald=AF9~DArxU}qO`pAVU<aO*r1QWAQK0K1TbWz1c4R?$jyC8w-@jzw!~0?y_y(FDyR;qG_u8GjNHAg
(EQ2vOP)hC>_L?V`dS&#1o9c3S2ko{mqVLhrc~zK_#3QI>|Nc)fsp5|N4Z2&UH(7*G?=q6lFfpcRT_!aIAjbO<M<2Y6c)LU==wTr
PImLBR!Y$oveiV9AS6HRCkF5%-Xnf+rwaHz`c34_cA!C$5NvYI8ZdAw9#=$?V!fzxDO?=1*~G(o0x5b-sF~Sc*^QJ?0Wd|rM!Z`2
-}5TT&T)QX1kOI`f$raFaJ<Pp8nN^Nt=F#Q!i2XhCt(V`g$)0Ir6blhy_Iugl~hI1aRnY{Z{;7T1fBVOfQ2|i?VI~o(*g4sMB`_K
>LzL>z1dZF0nMc9p^N?mz5H=X0ju!;pVpkU+icWhpO~_((t0o?B;;F)p74`cCIrhO@Km7$u4bcU^4D`PncBHL-z^5P{g+4dD0!5z
@9&pPBItk$GfP9<P=y0-rEv987C<k`xw~*%&}~%{Po29PL?rRgO5hPA>Bh0-6pS!dADx5_s(O&?xP81LUOaSkzi~6N#{7?}ng|kK
Y&eS^7u@6X=q5k2I16q!s)my3uucFE0HGv{g<47FG{*J=yUd%M8WZ~u&F4GHWZ|mZDQO_}!#hcH_Y5w(Z(3jAXytWHmwfK<3|(Ve
R1eAu`TayaPv&FMyUv-CZ<x2!D^I*&*5K_S^Tu(A51;9X$5r_F1n&eYV?e{%$CC&<sm#0{*KpFSjE+pa%AGz{vDg0hf-TzrvZ{B2
;KI08!xk_Z;gLu76t2;>tcGPa5>&#U_S0c9w2Rm&4Mjhc`yQu-+x2(nga+(HXvfLnn0&@`d6s^*Kv+k;EodK1h*{Me_d=A3$2j5h
cRO~*^0KDY`~T&grbd@+bVt(PnD6KbxwBnXB8DTeBD7Be{r0DNk|I#*%j>-l(`d(M4NoXi^~|%0(&H(FCDf|zs<?>T9=0P{{=Ov9
_j24EwH26zHCfyH;6{ORl=Cu<9Zf&k(Mljkw+EF%Z1LoweWW=cegMD_LQmbX=A>m_!}OeJtjv0Px!gFzVJUSoAOWDcdf%h2)IQw3
H{xr_FN^XOGjJ}fA-=@=pn2AcZGKL7*`shKXpsZcwkSv*LAg!b5*}nth9XafuV2Jnlf|2k!-ta1u%awJ8<Q=6)TXkKlB~}ItB0iO
>SPZ^si;KYJlS8;tp5{Fk6M~IT<lPe3D-@dL@%6MSP)`do=p`?)!gnmm^H$K$K@47#Fvage3RG}v61nBW6r4`)+@Kk?`3J?GEqt%
o?iwVo5&fptT;PoKnA-VQ-07BVU(+DQ5g1S;YUD!c9qc-ZlYi3;6~3!9Co{X91V(B6SHjc-r7)~&X+i%N8zowB|uQaWL@CZkaVIL
Z3cp8G>`pUCE;Voa<$Z~k8HI&5<bGhQ4&@WJTS+?RP`BQNBruLsq}&XG^u)Hb;;XJF$Wvfl>;oqH4%mhRRb0$AYEZB52gOdEW7%Z
4ajRFon?sL7prr2yuw!EcB$2Id15X4%a_ytqlVFnoGE7;8@5pwqu45bL-stc>@<oD1Eq?KdvUSbHqv{u<;zt=efd*%U!}c{2nD8C
NtkW-nau71BKS=6Mr2KD)*=8h9~m@xysAD=0x$eriV<B~I<VhD=subl?gKtboJyAk68m!HGkQlXLJAp6BN)M3I%QA6pQbnAO(NYO
QzGMBzkCShqdfJ%i<^Un@4L9CCX6Fj*V@k}(v<O~2vt+H^v*&#^}_{s*FjP6&X7z^d{<%}{;0E@7g!sd6kc`1`%VjmIRt(<wC8fB
$wZq~Q4&#vP?~n?6x{#-Ra5rR%Q2lzt4`s-Gz{*yjuW5>C@p>#aD>4;$^uLbz{DfzI9ixsDaG3;iyGmJeE~lF|J?z^nZcN+Tc=f$
FF6$mJ@nxC6z2C|1BH-Hv3>!m6&<CTh*ARW(zx4Xy9mp^rk9>_Gjx*<Hq8qpo>YTT7U;+-ZU{zUx#7%5;G54#wN=?i@Jg?C3SC0I
zU9*F6nz`7)A}x|%J_e}1=OxM3Mc>8;Q98x#WVC<q)pWi+#|$};xaRckhuevZpvJ+hNNLN@9zj7#zk1}Qjpe+2;Zl`4@4qwdCq98
2Os%DlW$+XAJrPPB4kur3VDmm!|sXkPv<ukiqU*)<cShjue%CPy+6Xy&uSEHVZ06R=-7yk%Cp)7Ao$1Z>|Mb%TMmad6~J|uh2?9o
+loiplgHGv54zK9T%-t}7e6@N#63ctXyO`M&3XE`d{KS!5>X-PFR|ZApkn{)D>ou|7M$L>c?oQ0(}S%NI%_vubr#`wFib&Dm%MQ*
_Pw_S4JP;PE3|#m5#^Jv7bW%5=AOsK3`0L|><=)X#jJ^VrN-WFx#k?}|87MqT(M2pX42)+$h8?!w8vE%zuzVoXWJ3qBM!k0FGWMZ
yhUXx1HGHz=tt4Z3nHJ|dUBtFyTKUt7N^ENW+RNpf3xOBr(zeMH=b;Q-SaGTAuqxb-PzzOTD+Csz@R3nx3{Kr#ORHuW)U3X4I*LN
PQ_>(cFK%;8ra-FBmpdm-mrSKH3ck=jd!I*T8`@Th1`~UNE0b31)rEv5*}XceEynHicJ85fjAFLNlzZyfWsI)O*8NK^4PM9p+h5b
N*fR3esjbK&%UX1igvLj+WR>W)6ag!ttVjzq7^AI#+>gq(GGHR@1A;psI`YBlschMYGk^c-iBc>fa%4rC({8Qn{MktvW3CBR@tWR
a2Haybgsh71yO@1)isMTBI6*r_@I>Ec3$=;tZ_e-A}ikl8xRv_V588PU^rr?B52O*WDL#Mv#v?NdbjnPPP`?U*5Th~Fky6Wdnc@j
wV18|6fUk(_1E7K_sqDc0Am-y9cdY)^fTeR^_4Xl4y`_nOQ9oHRAJ2llt7|(w>5cpX**b`GTfwTdH6oDLs^+Ey16H_!NlpAZ7ptc
feiR!0awO_@XLG2$C~B>6fu{Mv|zz5sWhU{aLRulYUPh-$I4?it1wFTQ&);_>}ng4WN%5d9{g8295S`sPN#yb!__H2l+y>>b?~(<
jWj1Jb!U9<L|tjLQn6<)z~gWe-I~&$-P@=}TF#EUz{&`IM)2QUsT(@fBrk;muUmRKE+Br(*WEW<vF8g;3bl;hlj;0sDuOHKO#s(e
PI8T#T9;2diCP<r?S<qnb4+!oX#w%cmkI2ZW65{8%BY=YJ~NL?um+8#*7OlwbHqmuP&}oq{J`8AZ2M^IQ1bnt|A~f@V;mj0VQy^@
*rUV^NeF1ZoVUXk+HuZW5)VJUyJ0rPm7^y1xYnpM(<glEom%@SC;f)o8Y4Z@QkOkCE-FA(3Rx24x>Vv4EMa_B^Xp#r*tIP=<92V=
wAL|9XV4DX1l#Ul_mVw$(OYIIw->UHG(l9EiQGee%`N09tK=Z*S1+;kY7durGw+_=P3IEN)xQ=Im<YU;D?+P_amzE(+ay><w%FV3
PCW|=Jx$BMmpOIP4`&7ze_Aw}W0Q40dV0BPGFQEz1*KLl*sPMap{u#2s;h+wnT`4y5KNVS;Fz9X$Cq1DbTBx2A}al3q1h8}o2*zr
FIETZ{}@GrkPM0`f~>l>Vko)?;~H;Rl})nFdo@AQ1w+vc9V{HZp@?q+uUj6CHbe_ZI-2iSed2RM67NPwVA=2)_Ws2>_RIz2b7Z^M
n*a$nnM(SKSG(DUfLko1mr1sc$1GP#p}0qrbXRC68G7<S4Mb1WN(*}zDuVz$nR^!YA9X-Dgc}{=FN0+dj&O2h21ASOK=wwE7|O85
(EpHiE)@t~ItWZc0xIC4pOz!O!x*mIce#=RjeqqHQXM+ceOroz36|;J)|VMQV-AmP3(38K9I3Huqm7X?r%>C#vyfbH#G-Wi8p#pz
<414p-{+2!->ao7&RyuBbw@naSs0|Q&6WcKOA&wbg<Z8K?R2fFtlhl{*2X$!+!zoUB*by%LNcoz_O{~zhY1NeArJy2nRMhJ^oMbb
uy#<KLt|Sgx%8P@r=qMQP^<45!I>gr&dc#L{d6_t+x!pY#Mp<a1dc4o$7X7o@ARa^?)V8)u7^hyR2>q5>R%u|OpCst|G!TFDe*+T
%S5~=>>d35wE9=qO}(BgaCx;1Mpqm4aa6!GJCE`m`Qa`sY_IM2D#g;kBDkrW*<F2L9#;(J0to}uruIO7LR)lIY^x74FCT-3_`5Ad
WKNP>J#)v!%+X!eeV#QPax9nSYDVM;K=Bm`zYBqDR65}Np`B61IUPK*I%zYbWz#XRLz&V1f`GAY??4};@{flcxdF5xTon>OpGV<&
E-vc=QPTB&cVJHp<Q=``m-vS+E}xORo~gJ^Q4dlbdT1CZ+P(XT@ji#fSQ!rfeZP$~j=LsH{Nmu~+L|V{@aEAdaGj8nj^uW9#92@_
U*1ueN{Oe%LFYj&*G~T`>p6FinUUE45+upK^1~CKBc%Zgx|+)C2%ku~ZJQe(;p->?Rb!OPx||SDHRz>@W$*~zslg9CJdQZYU#i{`
)99a44dfjfRA3#&p{Tu7w}^`o<Z@_mgLQjansWsgVafcG<lI%sN0HOKz9-5dw_#&<RUT{JDSv=U`tW|kCujw1w{@I~0)Y%1A4See
Sz60LOtFw4P6#n1zeDBvdS&c2RovbA?WkJ&Ry(_|M17keRYTWpMsc2QD0y3hEx?EB_UjNr<W`5Qjk_m_{U87j7iB2_-nx~WXqtcP
Z3_wprP98k8NTQylUFzE&gU=jNeE6JK#^Dae7rTEg$d6SO81K<W9Du|ebPT275yCvXAFUuV1c>xR1S;kGnRW!$H@xF@0=A{0)_$c
Pp`YD`gPj67WDWsC)BM~shc{fS$Tg7BY|fR@J8`y)=Vj`)nl(fVQC;a=JpjZD@PLO8yT^sB3Ld45?U?!p^GT`+)u#QS(Tl|`utf#
I5EQK<J~dp#c^$>yyhhk#<>N{<5s4)T&;W@0ua@Dq}Dl?wUxdE&7>VqX|I0xU$>Y4XlKgJVyqHERS{I56#@tlWc7BZGShR%Q$M_w
!Z#uJ0R%h{K;IS>=Z}`;uH1l&6|uuiEyS1;4`+W8unf9=J+#V<r1H1ozV*1(XhL{?!cO=5pV%wep)mnZXAKx9-*p=XU1s5g7oazB
2maX{C?AxoNa*WHTR`09hRQb^!c9-+FvoL@Iln&bn+f-mra|Ped=XqdixcF2$rChptdaC$$}<s4(~*9CF#6q2SvhT9Dyy~7UPjt&
_uT<lT`w*ddkzMMJIg8zM0hp4CWQ(R7HgpkTyQO(`rSd76rB#{{p?ldAp(=xTRsjE4l8=H(Hq`Kqe<K;YgH=-tLZ}9*Csypv{x6c
UJj%k@gf<I1*hA1gL2=B>NS>f5CNI8z8Ja&wTZix!|w4^j|VhAv#n;ekF5dro_dCS+vKpq^eAl23wfAH6dYDN&@<r{C8n<pm**KN
CmG?p*^g_3>Ut!uz$s!ND@Zxv_@OqB8r}nl+=8PPVr98TRIsRyZ!)GJAsC4}dWf2ZPQHMHK5XBG(R-?re1|GJ`H$anN8Kz(A(=sV
Y`VX&U+W*ZeA&G^rl`5ATf6tZLNn(M##U)KGs#nk99ksmED>&fAV&kNu)L3th3QEzJr$r?XgMLNM7BhK?_-Q9`3kQY_EPU%;~Ib$
L5ZFKA9oK1I#X%*7KK+8rB7Rz0ua=|o=OG<KW;hN=(;JV5f0?Vk+whB4ES<>R3R`%Dbm`o<&QadB<qSw5s;_zV?Q2E_awoH+w-~b
Da|4@NY9q@<XYf4&$s$Aj8B5FWQtc`82Z$bSd<Ulu}V)7qT8S>g(~}F;5Uy~qjx@FQsGXprZWv`$p`Q%X$(ln%u$;CR_?5wd-nsU
KdMc1We~n8wWHeLazJ!!Bk4-%_Eydx<F8ktd}Y!xVG}_+u#?mNOjSD-8@P|noiV@#OBQ=Ixwj=19Du5drc56`Gg$Yf2oXi_0-bTv
Rq*u$&=mVt`@R4&8(fZW`vu~H|7SHo^5A<qK&0O}VW6fC((BXQZvfL0yIXQ=HY{(z?$t9b=6;BuUnd~s!^x2zUTld02W(MKZci7F
O5)(2b5o0mpE8QWpCjYdT~ODh5b<^VCLtS^L9_T;RRx@Q6vKXaE?`R#?!kX)Ld%dEM7rNHGbt^@m`JeSwA7me#w{J>7Ea4oavzSS
$yK!d;2EG&;r7Hu@dh7mAS*43gN+&QKx+3jvQ&7#7ARvjY&?Tparx=%DFYEix-la6(N$gaQUeL6o#KmAPx8Xl4{w5Y2P#cHU^Lxj
#|(vX9%C?VQOH@|Jmpfvz;4dS2HvMLq{-5|0Pqr0#0<9*>)JzA=BLXe8q+jt-vIZ3joe56-`qP}G2^Mqq2P&CXnZ-UyBg;&kgkX@
g!aZIQ8Wbt(+vQRJaEukaro>W4gANS3sZl%$p=iSc;{n_f@k!2TV!UwW)1v{S8C~=yL|YT4ZVz`&Egt~9*)E=Jd13!0n_eBj=&B|
hyT-R%Oz;ue|@1iJ9FX5M1~#r-a)9v+Z8B>6PvX`uPVZl1q8MO5+!fHQ<WCBk&L!|QJcM|fHER^(YF}$GQpSEk}NH-(}I|aG!k9z
!A#ura!d+rES7@5z3gW)@Mx~!sSs$XejopH+A6kb3o*}r3SWeDnuTbt_w{~@MUuw<K<;3UT5%ae`EJlMjeW*4AU}Ts@bjZ7H5?Ty
4@@P!B@aYExQU_?P=KD#U->l^3#@RT1*PxLJOPM6h7#{2py543b(ppm_GeptDGvhJIkoOZo_N7rq7Z8KQh;W>QJ%gc`{|B;l;36{
Z;C)TuH#gS1}V=({ib07qj;a%izc8&DwpP2GLn0VI?52$(_Hn#BG-W1;DjL~ou#vCsYopy_f6#{o|B|Z&tKt}#YQI8sJK>gZ|QSS
aSQ^zfaUUtExTYCZsRQ8c?UgH_l3$sp7cD%+W?sX(0e8TAw6VL4UOT_ERh_IT!2b|<pz^)kNFZMe^mm&WqK{pKIp@UnME|}Ns3FE
0oB~-J2wKpNTj0kXVLJ@w#pzOHKgy}W1@D(7@5czH|CR=$6W)Ooh_s`Rl8b|Mzv1SF1K8&uB-#VwQ5^e2P?u`gQDt9Ds7OUx=Wju
neWl<T8c3S5d3R$50fT#-q&&y!JgQ&Vnv@PjxI6BfHL6n?=Dd{Sr=9yT|vmU=rd_NvcA}2_f2wbt06t))f<%Bl^qSg5+QY*z@;y$
12aFA!`Eb<j#OAmn0xM@MT3ifua=zI4IolBf@a)jCMC|753vru69sggpn=3@JG9!wQ!nqkT70>a)>FP9nMT;F&{lHUfhf+RmfYvY
X{^0Sq+28f^&b%KZq(+oEGfyNT5UW3VQcZ&7&gia*d(0>P(PNn&d3iULFIMQhLJ+9&pvM#1TtF--6mWiSm~#Vg@db+QFG#z;#ES+
IRT!aQW+e<F^M$zNhW<bv=gxW4!Ajx0e_te>pebApL~7O12Y0btlb^qqS-Mhh}afZa1MLOZ!0>jTbs7c-!iA&u7>Sy+O7#ca%A>E
{!q?=M5`nNExB#rIo_IBPURnesd;SGkMduxn%z}qEUe$E)&iD3aS3jyU?cX#P1Bi~AGW+VGZBSnJj?VKFx0;aI(L!SG4#H^WfG-)
v62}xLyxUpWE3IqrB~cL@$RmgU(=W2|CXnBq07A!$^vtzCe;+K#PVE`Zx{MmTA3K0_f`4?g>`5R1mdNynLkFm%KrI09g(yy7Yw|o
8)*n_o;#kNX9w3Z{Bo&ArvUk`1JM$kWyM5Ti?Ywla-ILVFh(^z((tIdJ^zkiSD0CV&r=d0k_Cik&BKnmxg?pp4;tRf_r)wkZSFdr
2v~-<w8dH>TBa+zHf0Yu_F^g~vcFgKc49;8v{qR}3|iMi<#CF31X%72V;)YGEP~n6%!TO#x#q-9OT>8Z7j^0tiWFLfdmz#k9|mz{
I>$g1x$N7jnN*Ed>n<$CiWjxD2Bs9Gz~!~}Xv&y;;33EgR?0@^GNVuqyAHZ}AomsrbiUytE;t6O8jP-^6gSMidaH7ivUXFDW8MlG
?I=pKU`tlmXzzmoLu=vUZL`VYIno(%4skiXXSF2-FpR9?C54OD63m;Ef{B}eZwMrFNa0q2kr^i?i-zuEc)Ml#)@G!4;O9OpKmCta
)HH=K@5yzNS^p|Yi0-Z1M|`zg+1*#Xd=zyY&1Dy+Y%~Sk6nP{5eHo6B=G?T186W56=9)`c`;~&y%v22cbFYu1F}HK!!${Bl`zTra
S}++j21soGsc43(Ec!9Xk3tE0uB_;I%?7WPHUF&G3tm!TjA_o7NQ<>(BnAr1-EY=s$AcNb#zfxTeAe)q+U}#xPSqMRKCNw(^nzDm
q3Yl^3237_Lv3;%%jl6fG2xTKI6RvqNf+FB3jed9IwoLs$KK$y3ke6S^q!`iUUGuc{|n$1kTj?fC2;Q%6mD^7KKW!O1@X2&M*(wL
>(%2kaoU@{V=83WuK1Yik6g^nQv9+7T%kXV_-L>n?PU4ytP52ssz&Ju*>w5%U4@=b^Y~%~R=|@QPH)L^mKZI?u4s7|L6AP~1tDC6
{a01Rv(~XLWT7jcq2?^<+m)x@VaMFWsC_6O9Lg?I)1sXC#xTe{fbkW1^mQgY)aABRf=H1{T_seK7GS%7wJ9z=!TbOc%dV|X<Y+vi
#j3_o<BIbC=?Sy;{{{wZ4VpUrS~;Zwec6?3^Sbz>6lcMZK|y9BuxR4yTDG1zvQZ=JXvBN^Qk>&++d~g;1cTW~AA??tL}bujzR!t@
l-uYuH3i6bvnL46j|^fSo|f<CDUHgeZTL0Viq|Yx8MGYD%zXcrPIkTz$ab6;5lH-y<vymQ@FW&Sx80%MxpZylrzC$#V3WQo(`f&l
(;Iz8z=t-V)yOL&*=|EPLb;r#g)>z~b41^gDXqU7vx*ma>EO=lZp|1Bn9DRi<OipYs?&|l)4*V?CjY?F-?Cb;Z(_*dPxjQPrxK~0
<~6$VmXl5tXcKgLbvbo=G-$`;U{UNom;aRWoRoJk)t3D`4xf?5rRLAe{ql=K_JXVNe^q9mZnkXV<Zv_*D|pjA2H3PJo>=cM-;qIQ
0IDX)rVnrD4+QpeBWza>rM|lGDLB#Jd6Joi!J%vOuxy?v5(=mePzlhSsbQEpP4v4O`w<BG58rOU6Xi|7S13!Y(ypBQkv80;#DW9z
cuirSQp6T91mvgkmTpFFtwPM2XGlF_-gud|p(>Ffzr9F-NKBdhH3ffdJd&xqU!fcBMpKD9*$tlv_cYEXtQF6&9SM}eLAU{P(^rrX
$NE`6HyN~NZi``Wa3t9hW6{n!xc~VTBOy^)TW`hP;J27j<t?WlhGruuy+z@&NfXqIs0AqhxdrjIPlIF`Ob<c=+iu|yqO^$VTFigf
uvS`|7n&{i4*Hy$t2xAW3Mt1{@84g9l=>h9*}8p?{pf~}BV=h^2LgxgC&Dtg8DG@5KF&_^&puOs$z_@1`pn2|i_RYjcx4J<x}b(l
gheoEt7H(FfRy8JBPZ$R5mAwZ`7K&$Ov>%q2P7&3vB*BFL4(L^B*bAr-rSO2P?4xmx&;uje<mwLV}5X2FCZ^-;#U6g_I?jzrPMR+
sJRBJ7IKxMXg?Ekx)N5NCi@f%O;~D--)|FcP_@hy7tRokmr(`;fi}hL`y)oikf?RXNe1iEdSes6LCLvk7y-#SWF{q?SIz_6ybAm{
^W<U^Li2GBysmh~1QCUv4w>+}$LDjh7uaL+njd)M99sxyod1oXA?{$4OSj%anl(yE(Q|C;kGwusG=TsFItRPcoTR!fcgk=8w@#-G
EtgbI>rOiiPfeQ_SAWS@1)9H@Cd5Jo1@f_#0?=#oI#8fE!cS$1=NM&)t$aGAf3$$VvR>71$;Hu^W_x{LD5D4pT4=H?%k(xp#hl3K
h#;N$4#x9A;}75Ape2ZmNWU<-+{W~*vFxHe_BcOtKfXN8iHZNv|MXLd^iMFRByQKPYcnX&PRyCW{ov+3x+gO}Lct=KtJc}eX?-=$
1kQR-T^$Q$XZ+d{+sp<%O;9gh_cKT#&rCOXcb9SXRZ3xAQ1;`e!Q1Cw>|P&De|fycG$TY}2d>Xju6nPTZ^4?tqH$rhjRCoh{7b6?
g`FP-5i_t=rj;q-;39@N9+*u5GE(4JA|C3^8FZj7xP<J1X#6Y1PZxjhjPL$&SxA5X><VR9h~46phft1+>}UJz!h%}jV}RITi!M%&
asiX!E)1dgf=q`Bl+JyEH=T(ICG|SgNE+`WBc`Ve1{<(}fGUX2E<e!oqSh-Any%`&j_MlzPEe`xB0i+xU3U)En0+6GQQ8`nVx<xn
_Y>sS0KS$Isj@=p3X`6Kl-F!DcNy?rJmsIly!`=4;e(R5$*`3ca0PU;SMpG{4NE@`M?-@K5k@HeACg?t62|E>jzR_$Bb^j<_cPX@
dxek2jt+Tkhh$~hZ*DLz48tc2dhTT(v=`of^#zHXwzT$-gLnFtC(m(C$@xwa9)7#TtJf|zD<^kM6NUPjhyw0629njNmX3G|4cHii
aREk0!W$dUUwu^(!yd7<N<AX$We6vwr{DPD?l1rnRIT1hOOHOV^wh(&r|FwF<Lq52%1x<_hBY)bH}<|@>XdxcVD~Icpv#9*zd%Tb
jK1KiA)djA&g4S0XOYb0cZw21G{A^g!PQu#{;m{s?=2hr2_879zTsmGTH968g6yNU>Ws24-Ho)PO8DOZ)N4}@)%6(e+eawCw#5Uj
0kDmK?rccO_KKUW2>GO-PFO}Ry#`p_(?>bebkuL|cf;)(pCxfHGVVg=HQ5tMY^|qeCEPwwFlyVDUOB@mxd*<9HGS%)|Joa0;q8mM
%HOWDWdErv53U!97|+G+J<a*S+QdJoqxd)D9q`eq;Rj;3oE4QGX*5|f+I_Wy?1^fGD{iyzBmpO)E`l0;#Hu%H=KbqQ1d@BeAniL}
f!^M-A=KqhOzvDS5#TnAZ>(c3%ruyetB9g1kXK=)k$6^%&quMDtm0El3L01eG$<kbyB6UF*q(7?K6V@s{Q*_kpZ0UAfO^^<2SSEM
(3ng0?>S(cVn`P*!4_-=fo$v#{(jOboi3aTQ|{k!2dlg0Ev<{dO-ax{G7C+(rh|ajn;?*by;8VQm&QA(liw;N6vslUlYjj1X`N8y
PyN35!ubJEisV;hn!D>SKRy8}N)w=_E~1Z%_s^;)jI7K$O+9VJzh6rkE?O#@sJ9iev#x<yV31mE7J=UKP1O2n#9qs!+!*-+*X4Y0
e2JoWV-aoaDpo5ch_oseuLA4cOWdie6C{hsQQvav{e)m-_G08;5aLqeoW{-}N^93Ew`PD!T0PaK-w!<m21pR~UkTZvB82w|DaxOK
n%WM_18-KyYn<OOMg>P}^$&Fk)^kz<=C1Jk1_B5o<sCLc<L>i16mO=3CuC&WxYzTC!ZG=}`%%$Zr5lt_i(D8Jj*BKzF-RI7)zyH!
iWfCP!d<hb_4Rydne1SDJmL(Ko}eX>kiuwUU&q6F($oF3*vj$6xsP+;npvq23nbI940Gf|`iJ!41?V~fBT?3={JoNO#%Nnj*r1vJ
<iNv^;tttDH`Sn4_6Y{LuUxC(MDP?ZJZRL$)^Xg{K5k*OQncL!#VdnpVwD%F^t~Oif*2^Y(QnDKsN@+1m9{Tsu=67;#$KjkPGIN<
dOk2YE-npk79p0RLR-x8Q)2{lzjQnu!Z~s}K7Q54NW%8%SwM%<cg}0$)P(+w79M(Nte@UZ-AY<W>dG75W%PP8pX3f8m;C-}W?U|N
nHA7Y<VU0+&^PA);DDn#p6>U6;LRFFYolul0^M&dFIbg>dfadw06C_xNG~;vk~^~}!3RB)fM@c^KWrlB(+%(-C=aAOgfo-=yYh(j
-x!8L{q->Wy)sp%l>eaw-1O>C38I7Rjj!8>u93_XiLU8;QoZo5^U0Kh4hvexy-KE!^McMY0kza|OmavZbRUfFTT7+2O+Q%HeyE#-
;>=2^9WxJm!e=v($CzkfM;kUeydLB#31`OvH|2>9I8Vjnm3AL4c`$nKt$na9h=?n*M)-=Eo%oL}b`HrDqF%miwpTp7hDT;Jv;o%`
>n>&sxFH;cBJ(PVv}T;9&zxh<oRR1n=gA0MX_`{%E+Xhu%IPI9RVw^_>j%ibjtq!>G|@FJ-z@x^#9dUvPwWvL`O{sHAb|gB=a|P#
oABT0uaYP1&ML<KYLhu(2xyS6AlT&n*R$2uU;rl9q9clKdvyN?!sA>Ki}Kf8PD<)@aX~aylCT2PZBS$oICN`Tx4B$3`nv|W!Z{fn
*-^L5qx0jFXdb=gd28pECk0dEX^s(;wdbiaQ)5!2r63IWU0O4?zaf5oD-#Pj&HHJb)oA?sF!npZ!*F<c5lRmA5Y0kO01xu>KG{y4
)~?Tvt**V_K5uDRXn&vslNGP8Bwn>Bi3G>7*JpMxzXTPei|FeV&ncB>$DLe|v^#Aj$mVhp(6bgsB>;hEGisIT=yGvsWQ@EV{zT@z
oz28efS|@{Sn%NPeh~UE>|r)G8J0L*jMkX5GWWbMl$j_S{d435m$Yk5a*VA?7osI-MGM=Ewd$D%&2F|{JAvY?o(V!}5k7+cOL0Qq
7<6^@;E&P{bTKMWil8~yT<)bW`pScH-Z%JIY&jp-wdKH_&{;%VwN@rNYq_`p00000koztU_%3(+00F&h#F_yB3_EivvBYQl0ssI2
00dcD
""")

def initial_factor(n, generators, widths, raw):
    """Expand simultaneous sign eigenspaces for the proposed factor."""
    parts = []
    for t, width in enumerate(widths):
        if not width:
            continue
        B = np.eye(n)
        for k, code in enumerate(generators):
            perm = [int(c)-1 for c in str(abs(code))]
            p = [select(i, perm) ^ (n-1 if code < 0 else 0) for i in range(n)]
            B += (1-2*((t >> k) & 1))*B[p]
        # Keep the first nonzero column for each orbit of row indices.
        keep = (B.diagonal() > 0) & (np.argmax(abs(B), axis=0) == np.arange(n))
        B = B[:, keep]
        B /= np.linalg.norm(B, axis=0)
        data = [next(raw) for _ in range(B.shape[1]*width)]
        parts.append(B @ np.array(data).reshape(width, -1).T)
    return np.column_stack(parts) / 4096


def gram_sums(num, weights, orbit_id):
    """Propose integer factors, then compute exact Gram contributions.
    Only the final integer contributions enter the acceptance inequality.
    """
    raw = iter(START)
    blocks = []
    factors = []
    n = len(num)
    tangent = np.zeros((n, n))
    for diag, h, generators, widths in INDEX:
        require(diag in (0, 1), "reflection label")
        left, right, fixed = front(diag)
        require(0 <= h < 1 << len(fixed), "fixed plane assignment")
        base = place(h, fixed)
        rows = np.array([place(i, left) for i in range(1 << len(left))])
        cols = np.array([place(j, right) for j in range(1 << len(right))])
        ids = orbit_id[base | rows[:, None] | cols[None, :]]
        blocks.append(ids)
        U = initial_factor(len(rows), generators, widths, raw)
        factors.append(U)
        gram = 2*U@U.T
        for line in ids:
            np.add.at(tangent, (line[:, None], line[None, :]), gram)
    require(next(raw, None) is None, "unused initial factors")
    # Fixed numerical linearization. Preserve the normalized margin direction.
    inv = np.linalg.inv(tangent + 1e-10*np.eye(n))
    w = np.array(weights)
    g = inv@w
    for _ in range(5):
        y = np.array(num)
        for U, ids in zip(factors, blocks):
            y -= np.bincount(ids.ravel(), weights=(U@U.T).ravel(), minlength=n)
        v = inv@y
        v -= g*((v@w)/(g@w))
        factors = [U + v[ids]@U for U, ids in zip(factors, blocks)]
    # All products and orbit sums from here on use unbounded integers.
    total = np.zeros(n, dtype=object)
    for U, ids in zip(factors, blocks):
        A = np.array([[round(float(u)*2**38) for u in row] for row in U], dtype=object)
        np.add.at(total, ids.ravel(), (A@A.T).ravel())
    _u_print("Integer Gram factors", len(blocks), flush=True)
    return total.tolist()


def upper():
    bound, ratio, den, rows = form()
    sym, scale = correction(ratio)
    common = lcm(scale, den)
    sums = defaultdict(int)
    for i, row in rows.items():
        for j, w in row:
            sums[i+(j << 7)] += w*(common//den)
    for mask, w in sym.items():
        sums[mask] += w*(common//scale)
    rows = defaultdict(list)
    for mask, w in sums.items():
        if w:
            rows[mask % 128].append((mask >> 7, w))
    den = common
    neighborhoods = [sum(1 << j for j in range(18) if sum(difference(i, j+7)) == 1)
                     for i in range(1, 7)]
    require(all(v.bit_count() == 5 for v in neighborhoods), "star edges")
    R, S = ratio.numerator, ratio.denominator
    powers = [R**i*S**(36-i) for i in range(37)]
    orders = [[i-7 for i in order[7:]] for order in group()]
    require(len(orders) == 48 and all(sorted(p) == list(range(18)) for p in orders),
            "octahedral group")
    orbit_id = np.full(1 << 18, -1, dtype=np.int64)
    num, weights = [], []
    for h in range(len(orbit_id)):
        if orbit_id[h] >= 0:
            continue
        images = {select(h, order) for order in orders}
        orbit = images | {i ^ ((1 << 18)-1) for i in images}
        require(h in orbit and all(orbit_id[i] < 0 for i in orbit), "disjoint shell orbits")
        orbit_id[list(orbit)] = len(num)
        tr = core_transform(h, powers, neighborhoods)
        q = sum(tr[a]*sum(w*parity(h, v) for v, w in row) for a, row in rows.items())
        num.append(q*len(orbit))
        weights.append(tr[0]*len(orbit))
    require(len(num) == 3236 and min(weights)>0 and den>0, "shell orbit count and weights")
    norm = S**36 * 10**9
    gram = gram_sums([y/(norm*den) for y in num], [z/norm for z in weights], orbit_id)
    bounds = [(2**76*y - v*norm*den)*SCALE // (2**76*z*den)
              for y, z, v in zip(num, weights, gram, strict=True)]
    _u_print("Shell orbit count and minimum residual in units of 10^-12",
          len(bounds), min(bounds), flush=True)
    require(min(bounds) > 0, "spectral contradiction")
    return bound


DEGREE = 128
CLASS_SUMS = {
    (0, 0, 0): -1029379622414,
    (0, 0, 1): 14993420379849,
    (0, 0, 2): -32757583672756,
    (0, 0, 3): -134202799131770,
    (0, 0, 4): 33128764517827,
    (0, 1, 1): -62682155291607,
    (0, 1, 2): 233365787567410,
    (0, 1, 3): 26252371993562,
    (0, 2, 2): -11070326977809,
    (1, 1, 1): 18804877444363,
    (1, 1, 2): -82969620661245,
}


# Independent Fourier coefficients in cubic class order, on a 2**22 grid.
DIRECTIONAL = unpack(8,"""
{Wp48S^xk9=GL@E0stWa761SMbT8$j?&XiOsa*g=1zBf_-g$svZ$`qq2y`ISp8=omy}1wZ?>`d{tib7I#XQ`Kcp%oKldn<ptZz=5j3|r+UGPk<g_X#43LvOrxkLddzx)mYu;cbZ!S@md
b5k}VSgXyVJlm?m$bR6#HO)mz_B8%JHyY}CExp9`zl+}<^D9~Ek&+KL8VWeNj!=3m4HcW{suf-d!pXFg{8ZtcQ+YMVD!f%INq^XOs9|RkX*P3U`#D|mFtXk^=lb~kg}8CZ85519(>D87
JOw&zRAGQ<{s6<*&hxkNRkoo=yYMG~QsdEY1RDS&14mA8$|u-epI&`1Aqd*n#cG@@7o~(07GT#AdC5>0I?ukQn!WnpqrcRPF`PE2a!R|FNS_3|8Z$n3T(cvUr2x;Uny=5YvH(mpM!wUz
+6;>K)y7@e(^nS{$wjt7FR+KC*F0D^mH2O7V2)mHkq3S=BX{bfHQ!x310nY$H9s0+SY*+C#UVsX2RYHo;so)(FkkP2W7o!8dmy+fPs6tqvgRf}y#E><d*-UDqUdo`BAO5U6h-(HAXPbi
nOa7-q(YsAK?EedoFoM#gBoTMs!Ss(wl*|3F7^68V#p}?58vF;hT-4VYk{v=k4CxcL*40+$Pm@q_w59o=dI60rIs4m9VFSlc8ilUN@C*5<Xf0!Fvl0qcM0UZ@^FPRp!O1Llv&Xbj6_?)
J{?T~Lw{%rJA)GhpmEMbuokJzoyNAvR@ha&b-rOBn=JFm?S-ugz3&U??f6jyFLHzmm{+mt1@elp7(Xl;0y5I>i%8d8x%Ejm97%X>VBshqT6@-ynXCd0+;N|twAP<td<NaWx9kcplnytU
@56Dr`M>p(9Y8zk(M^Vm8Ho%Jbv@dyr?}R#;EpJPM`dikFJxY=3VHuZ_E-SajUWaJiFHH{vK|JuVZdO8?LjoQLgvtJvHB>XBI$v{71aEq{fUMwpSW`n+R0`8gaQ|f5B1?srbgP~pRPqn
qQYoPLqFcaIVW+RMA782QNEk7nAs9C>%g|$s5k?Zzdnr#FhH5Y*`?2A9dHsl*)wsInf7QF42z9yGn54Tz7Um}c`%)`HZaFG5@5SMR<%dV{hb==@D)EmaH}?j;HYe+2+EBh3h%K(ck?;h
ezn(}H{f^=6yh!ef>Fv9qT=Ufrpo3%RpFiHho*MN{>H0_f~4suha)M4sYsg|Vy*)R*V)RB*!AThzH=CboWlXXb#Qtwv|Le+n8>k4`X9^^O`QYcI6PX9Ox4#L$Q)vp$h3&7HoSw5Vn!7E
aT_RmB`Ea!%fokIX{#&+e17_oweJvRHY7W7VF2LXUU{i@dF?Uf!J*P!H(avlLuqApNsCn4EPAixFwU0qEq%uA2XW0t|0>?UP{Uy_w1d8`U>fivfOo3~wUed8H*>ZW6oKYx9Myqg8c`2R
^`_YQ)#;VQgS7|Gjo3iG3BYkHgM%x}(SIQ~e@m<j9Au?`iB2Y+5mAwgTtzC=_8dk|;Cl(|5+DVPp<Z+?o2?=O2sFi6_Kz~w`N%A4TYS0HDmZE)E^CgZ583QPD<Ae~nAJ`}+D`+A8kKlH
ltlcJqdIjEs6F>wo7_GafBWozatY@r(L;eF!QhAKk{ffmp$+>5@ysz5o>?A7wMEs;PfxoVvpvR%mSh#GBX*viQmD$M!=_SO&|WFcTt3$uiALO1%|C$$W^?g5HvEO{{K;Y@lW`UugADT|
?%@5E5TxnKD#J3+!KXmS%DM@R+S}H}XFvOXLMiGhlup8@%$t;76qyZ3iTRnwlC*Z715Kbs!zhq2RLYR1cD=WUN;k%##@CA5+t5$h-_~RwLu`xOh8MaA)f6@Ij4tGN!x8<jX^PrFye_KT
w8oII^Br@f`EP%_7=HT>xppSHE%Hm_-1R6GEO5W)@t1O7^KT8)a9$+hG#=R5QUuDq0N>Ak=9+)Zd&T=@(3EmSR^YF$Ynt+0_fBpNeMJdE^X+ZdDUe(GnmkIMri!DlpMd=*lb~2clyHlt
0XG~s9q&;d3MQ~Aj7x9VkzGoKI@as~t2*?dpgHJd02K|pWyH2e94Uu6IS&*3TW~O+`SGYs!8z!j8s_8~BaMEdqX00C{7|5JYRV;;5N)a|Rt`hjt`MmoQa0J0IJAFK|LM=O2TikcH?Mpm
M~FsrmsHKJHm3zbcP6+POY83@J#w459Sl%c>+6jZIwTa`fGV-`8KSWaY2s1p?hmJV@P#M9(r~9EH6#;8N2dVHC^~A<d`lhD95OzlZKrez)2K|}Q$0maNY)SaurTUD;24{%zPZ#FVLL(f
mIRYEbnf9eLAN`B)(|~#NoJri=9<8ckbbVQ#stUu4yVwYz3~0UVO*+$3y0pcWG2)Bi@gIK3`HSNmaswwm69SlXmU|J6po^B4XBJ>u7*g>R61uUWMC3yc2&$V^^XxsZtQ;>am%Ot-J~(J
8{${GG37hTkLVu)M4^>q%NFEKkj$-RZjLm`0;KUla7;+LIi%C75y;PR^X#r<Sd7xYjdcQSwD4-EV$EM!JMCH-6e&Z0Q2tH=G=r?y4Zm3+r8}E;Szgn&kzHmWKR}aTeNr~N9@^<bGeFeN
`z@uRpb@T`(=uF$h03OT;W4?E3f!N=vEvv`=Pdq!l#2KOrEA+tYAkyTiF((ziL5xnYk<f(?w=_D?yk6!S1eK*s?Y0Cj|RRnS8hn_3)nS~ch)x32Z0~6F2(M)fsN;xrnD6}4CrPN=GhcK
rH_?9croGWhaukmJ2GIVa-e~FyvTdBwloqzj`f=Bso}Geabi00FYZ4!^mJ`GU|hQ%7^>B&!On63sNi1G6Il_snzB`6udG{6n=q8F;mV+MtVV3Sd_2P)7Q4!C{DZ?dEHMyuJ-!hS2nM&9
&wNRV=IBf6b<Q^txvbCs0+ocufXTQimQFT?{26|d!JTZ$@C({=z^uuWS422Pst>`L=02irDRD9XqEd5O`4`ye_*RvV*kJ2AdnKzs5#?0o(6tIB8J&`on{h;LhZs=+#e!uUSW@5$<QPb@
Sv>Me4((~lTg7atXiB`^o@EEqAMAg*#dl3|3Wh>bCQ19Hem%Vqb5ME$pH!2gd{)E>DBXyy=TK=>miCicAJ|yBD~xE&+qjY~f?vqN^vk#A=ub(wB{I^U|CaiHtuZT=^RHGG#iKPi*0ik&
<F87>h_cr|$T{ndd@uq{;mrXp^VM9Fn!tuaGR_yoBy+K<YFlNYVw+?MT(;%;LRwEy@QlyZvXEEC#1P6WHOqs(;Z~Ti$X|AWL1B%*0v{h1O7QttFBi<+2AB#EVEV!3I*;n+NL@t%XqXfd
p+WQ+O$1MTthl62qtm!|R{k)pQp<!#h?==0iBv)Su|Fxljw$M^w{O5bp-oc^%n^_%r_jT+6`9lfD9}|69h+cneY^S@91<xxChdvQHh#Mw_fux__t=e*%k9%i)t7u0&hjg&c0}7;tmnk|
fLo1GroHOB@a4mh+^#wWe9uG<6nxYWPcoR7oZh6<D7^C!*TljR8i)9=i&!nJia1|w#b@7d@Fhq;og-Sz<0^vR01sTUA7j>EXB(R|d5Q;q0~!rAef*A<4k1{sF(b16FTZH9M&@D>?8YDB
@{Yy)O442|*j_BwcPkib6sy>Mz$$MUV^ttZ3^7?80Gxk}!w2<4Z9W8`Mx;<iUM;Z+;I1F@U~aNHwB=N!^110v8-4DDLe8{%A!V(FajxUxO`UA5ZJpcYC@Cqh1xGl&o_Ku?DIE@^$A{+%
)H(obB|pRWM5J(^;(D=FMwpiKR(1jyrFV0rg$t*KWleDM(d?G?O~B&!gWfxpnH{zKfq$j#V?LsMV4Vgb7@Y-qAa7BlD0iT}n*92;F`mR^=E#6W&}CVEi+0+T>K>ySQ(mvWY1xAxMaOVn
g?4=BV2J#wX7NoIyy+3eis~PH7|ik^A{t_xEh*DxvlD!-z<GG91Ex_(mkVSV@xZzZ>ue@*h}0%GR%aFTWQN&dB`Q%vLvcTqFQ_{iJD0Ug_qc5Jv8n=wdczB^DTm4%z9iN6>D>GwiMe1-
IUz?0U@_by&j0<DUm_n{=;dQ4K?iP=q{j(6rMppME>Qb%Ct3LBN;60jU1$P3_@9d1s*>{;=|L~|+cj}&`L?2rRXDQ_b@NhS;CIj$%m9|MOqH6Ir3G7z9C~taY~tw3x*v&o8Av|ZW)euJ
f6o1i?>wV<NF#K0;VZMzH8VRXSLBR@>-vD2akz*Bt$c#BGb&Y#-hTOxwm2~n6VjrW$aRIlFHgW7*4Pcun7FFYQplPK!`%08)2{03Dv(Srfnab$KIY>QGgZv~9%}v`MP-P5?HID(Y3AzJ
Lkk?GU@`-$^b<WsGfz75#DyD&a-$*?qv|(70O$yMaPgj=(WEPEP|b}eXA6mhzs#*(+Q*pS8e(C$ICsldf|?VJ3#~mZGVjTOIWd$f8~d{{TJLM-iFeKr(f;#7rgdz-Y-2s(;)T)`8f$p$
*9#?)WVNy%`OKW7H`-_B2MerYDm)+P8iaI3xu=(~qvA<RuPTfa0~K61<Awr<g3G_0H6shv)sf!T(z+?jI~BxN{$`6UJJi_7RPIuF+Ip^8o`+Djsqwu1q4-E6tlN23C6=sh81+&k*tZ2~
cviQVES0vh{-+B9IB?#7GLVoO?wKUh*WP%Gawo*W=olI<U6e2C+fvaSg6TigH0)eGJl!WIe{xDBsV`U~;I4yNac*?-mcCij`qRV}69cJT@5>LYOlOXl!#nK*NCI6}KWQ@3#%xh41Yck=
5k^#h!nKN(&UYawtW&YNn19MnvUjGuE>7RiuS}Ec>UrXNSI8s(zJ${(jyG{SgjYW)>Pl_>7}Gy7OG&_lv_5%MIes(;3x-diksguz-Zo1`Z?ikzq3w9s7$Gvs9F24C%b_G?{1*B&sY5@h
>AF&UCRgNMFfX_&f2KA54f*%xg*-W%6b3P?oopEz{RcO9Lb~=>1PSr<iCUT>nlmZ=f!&22-i?q}pdQM^m7K7A&c)PpjzCK+W6_{-G%9Xxis!IJG%iJ#r~VRjX_PAL)XcVzPX>Pgsp=wv
13hdxD@o$C6YEGU6ndhDTvYSx+)zR!i44#1DmBFRNN{hf3YA~m{s#jmR+7*Oz5P;qA~~9J(SnKXR}k*_ueCC6dMV%Yc25;<?N7!2KrAZYsCv4{`c28?4(XOQjW$u<C70;}{KtRZ=h1f&
h1U~j?hg835R6F(<)(z=NT6f>6_V4jtP$@t4gXdp!d4Y@FRchspVRo|2c=fiz|mqvLBY*BRtZ_+D#E>P^e~MVP?-L^6-uvL`dNatO1ZUay5tXk3a?W=n*%=pBs6V?k9AuBHYqdK$Z-5C
V1!e3N6dN1SYW#8u#`1T!JI@$<bwDB9jWYY+N|%TcnwnZr=j^?$BUG218zUzib5$JE1_R$u{)=R_98?5&o0DZw^L1uq){zA7dVIw>X{Gi+k#EnacKy~kR@+o{9kGnGTHs9n{J?uhZ;fD
ZzJ#To(!dN=*Dqo^D*S3kjPLP7NYzjB_qj!rS{M5%n?j_puHhV^qG<XzHJ<%8H#P@rc0RMHxzV#C1RqbJJ+JC0<?U&n{`OJXdtdIQop==iB|D&V+JN}NrR37OI7%heE*<lVBdqJuQAQs
JQIdbXefr~2Q|iyFzjr6@q*av6~i>PfsQ^O%!C>9ap6=Vcl|D7Eobtdbkv3Soq^X5IM}h0OC@VG9mS1pGY{%(R6^agw&?r~EuYYnY`B)?QCNhU<{>C+NPYmvuRa0iot$@SRa?WC#8Y|h
LVj-g_u|V2$xgOkXdm!P3pq1#u5=Hr<oQdAWg*x(5mdH0K%)Ylu}*m~?1A=+CCaknv*dDOjKrKkqUEwnB6!7)jI~Ml?1ietcU;ak2fbR#EO>qlEa$y9IoWUk9B?ny)92m*`h%BH6YqP#
<Lu2l7eCgD$Wp4UkT12?&V18@SMSjK&Hb-0Gg}9ufInkz=5eS!jb4qz=j^iLCbQ&`-ZXRvuZlMG?gt0X<Y|!fG5@siVpwE3$ao25KF~!7CR49rF`8$(K&b0+q!R-7kYid(?zf~W*+{dA
>XDMQ!YIVs8+ghVY-_m0AzS8?&bFr*dcw)&dScoZ*Wz-v5QP(pML)xI7Ev8*VU0*&#^3)L_^I^{D8_V6L7tg5cb66fHv6szg+KBCuofg^rTt|<oVC+-y_>aj*Kp?2(ScLs#7>O>A%OQ8
8w-KKladT&NeLhm;k`MhP+9yP<x=hfvTRR)QMAJcl^ZaE;fTD`c`x%cDaw8V-G=NcW8!e9KlnWDQJH#>+`F0kfB{ey;?m<2>@3M)^()L)jD!SHLLCf17KeslH~otEu|O!WDbMR*?jp|$
h`+q+Q0X69lkN}Gh%4@|QM_j)kx-9;9F8aPq(qvsWk{HpWhk>R(J+f%frsz{H5-Z@wNZET+%;??W3W?Q;^c=2)ouHI!lKrqRa|i871whNE9W*Y_)PhoSc9kkB$F%%!B*W#QGK)lWA18Y
w;N)P%<Hj*5phWnRDU0Uz{VGzzo385`{rkx#1Z56nNl?UY$Tu&MaJ4Zbx{0OFiF3Sw5XBzrDrZFdZu~@TxRYiNQq~iYKfz@TUN0~Eyol~EB5xxSWBcn-6Qx(D4w!Y@q(HNzvuFwLzDA8
t$4`+lwvaA50!%{HX3QE!wXH5$}_#61F}c?`5)`vtq#<c<tnXrkqj)$u1S^!Cb?g<vKO&%;eH6AkR<~1Ag^?3exonkD9JKdaujetjOD07<vnGrpf5r^<QRhB5z_R)2o#-YpUoKOI|xJ4
_w56$zAG{w^l%*J!Db#yW<{PO;M9zP7d3MwLJd9oMH#KxsOgyMPlG!}RdUggK6b-JZP|HyNsze#ANUQxK!IZ11qG8&N;tm*BqLUoPC-~;;g`y{mg1SY^({gJ+e#FJQ?i`eauu4x@l{qU
R1;0UFRIXhxrA05r@;>(U68C_w~5n&D<t4Kg-+z26jT-RXn`4IePTH7Nz?rFDRIDX-|f|B1ZXz3yRqxIA7fE-@P$AxYLDf1{N3+Q_J$XS_<cXY@W+saqPM4;l@6>KJFx>}C<y7zuV)Gw
2;Wofz1ATvSUu@AYT;qN6!@BI?#<2JS+s_qChToHP~XwpMw>ek`P_C1yt|`2^*HOicBtxn^7Syj+`_wb+?ghMo7HRl-<S_?a^)|XVZELMf0}&RKJC~Rk&><1Pd3|7v{d%qa~*b1WT8i+
$`|4IQGHQ?g3uOo00#(x!YUvFHe4W0tvmkFXb(%L*!N-8jIB7+V8!{r5rwIYX4`uE2CkBRNO#f>;Lt$RuymBzbG91Q=0-vhyxsJC0WCP(WJ4MGN(u)`54$n0C(>kC2Z+F-f`p?au|p|*
Ql@mui^Clvu!QQzU#Z(4nhzKh2KnNS5h%o$WT_XI1o^z?)$9TYA-Fk&bpG>zSqJ@mG&|sI$*|408|-qy{IbHT;6%=HR(r)2PY8$A=GalzZ!PHcc^+*L<7EkZ$0iGQ<=d}A&$8YBJ3GMX
bNgSaf0Z|uJwN1r!dS~rOE~sA?ZlmFM8hZ&>>p3POpiY+-g?pz9X1YYQfZwv9domTeOl{*i*dw8<4;ji-oPZ1pH9;%Kwh{B`M)a09RAfGt3<D}Td^`&qFW&ZmHqB~Bs<8Q>f`Djb;4FE
y1%9@a5V18OXC>~DC^J)z^Y*wA%QM9du%UGxoyE$z?Ik#G(C$dK<%hi9CAvM@UxH)lKhauEN>5UO!&j3@~iAnmWwq@;R!pv%dA`2nK_o5D8fMw1T%<-eOhVzEW;T;F1~O>`0MmamKq&F
{zukOaQ#u}$7!LOFrZB>DW3P?56J;8eyZvgSqe})MS#h=B_N?tE_O&<=5<xVC@EV{I<<PWi7Q<qLa+A~&uoy!{$XvSGDD;)iTM#_#87RZ%3kiYD}l3kr;!K_)CGxsKL`#bmVip+oJ|C@
`q|QD5>R-d=v7jD8N(J9Q9@XQ9HYbVIthyJ!QG5rQ{Bm+TrbOAS+&ndw=)g}Z-zJmUJbEBmV9WS)L5+z9-+pgTX>9Q<_crdeQam9FyDJTK|Ex4lFR;fiWN)Iq?82tKC6lml6Zf6kSw;(
c`|D(VAy@rnnqw{Dq`_W0{`qxJM_$0W%|a?s!n&b`>ZvZU|EmX)GY{*9g<VSo}`K~r~hgE%!J8ured{<pj%VQ?q{oQSk!xBoAWw`hSlK!u@a=m?gm~Z-{dpJ&F~7hqsmo*)%k9p7ottg
+m{u$HV3_Sf&R@OnATwL+pp`$CJR=CDadot*G2Lu{Z1x8?7mJtNwp|3d$y)Xc3Q-@=<tbfvYdL2bkUi+cyg^QfYHdZ4Xcb9?W=rIMZV)D@pF>&O8Gs%<BDyc61xDK=jIT6Fz2st^=O<N
9-)ag)uCeyOH&9!DjN+JpB{zkDBV|!X2#2|WY>2P4jHVwU*q|*FwoCaoPF=(iOh>zAe<l&dbc(azw<0e&Ag{W2+3WIN2yCC-O~!7{hC~8dI^F|Pmc1&$neVJ)9H^DeHbPkE+i)lwZ0*%
o-^dYMhBK)&hQ8%Fo%_Ju(Cn?lJ!^3&xCX2DYxl%W`#t7kQ$^jA>#pSWA-@^)5+{wb=C7)Hr_g@&)}+f5i(b5`r(;QLWH1|3M+Iy{*(e8RpaNyctV_K?jK#xId432^4i&=^#fN8gqy<k
fE1#hjvY(CfkZF674-=!ve1?ts(EBwKkJllX4~%~#DlGrDD46SXo0D8Cll0E{z}gIe`0t5ktwyZUuk_IA)!KxRbW_aXt%q7k*DV~FgFir^Z$t5YgpChc{CJK!zi@4&N$F9=`!^hCew#f
BPetBe5l6$^7;qBoUG$(rD0o@3_<n>N-#;tCM>^x$xGQ>qJ5dH!!b)82i=UCr*V><?yB@->E;4;rRHk+pYKCmeG3w=Gn*`vY+^{^-{$mQ*dF`WD(LXzhy#V*JMH%ARyF?+V&tdM-<^`w
L)hj-wtxJBuWR=!^mTIjk{8i6YMCPqoILboIPH2-wBM`OGP#?MhZ$#0er`PViJqtfIR>9&TCGp1{;=F}=BRr`ZyKujP4N{fcD=3w*o7$Uf^Z=9mt-?PNG`Ilr6FgBoE!@OZ=w>rfx$z;
!Ha@gek?KIOE>LEFzaz+J_aKG%9WjPPISO)NjIAYh$}Rrj*ESAn(~LRhpb>skq*opX#-G!%1dYr;rLb&vD<P)X-MgXgIuwS`I!ret_XUviLB2cef><&1{+)W+F!Wno9QFU1D^u)Y%}M~
Nj(bao}mN`S;HmEoj{kEkFaC!b_`$;)8_KlK+#ePbr5`V^wUyCT{-kuI=V9#?dCeZ-#u~}bcczHbDp-Knn*{Y_q-INSgN~2<{JZ)nimLNG!a!c)CNfAJ=~&Ysx$A%d{+(A39RAz1!wk|
<P%1g=wFWWF|i&83L00aqfSGW$Hq04(6(7um1p0*lQ?Bm69^Zw@OW2mnEYXm_l$hui)}LB1CrIEyMY<LYk;(L3S(UrwwJKZYiZ3d857HGt+@Kj<g?=6w4lwBz>LQJq@^pr#n(H07T4KD
H?6jG;InM2TzUJxrDUy!o$%5w9fZWebR9n})}vX5h1zn;g-9=H8!~Jwt>8z|A?yX_Un`X0IDr;i>YP-gBtG^m8cGBM=1V4pgn;cQ=9e~$$m2j$uwctJ@F7*Oi}$;N?j9yK7!s{}yN&0{
T5oul=TDl675=80@<e8f=?Ai7PyzAs+31f(T473KR6IZ{?2&Es*pwvCgr~CWUc0jMLCIL~0V;&~)^*J%iQj_@H&sTqAkx`~V#mkT#0L>(u0uS>t;+<32-%?OBcX$Gmh8oY5PEh5;2&3u
S({)Z-!&L^2}yqP{(Tt5B6q(BDKJ(hvFwqKxldMr+ld!ZUn#WrmlxpcMmOmf(DIkwK06S|H`U3NE`}j)>qp>r<HOYA-y@I+?fgUye$WS{8Mg9IOC=Yg=uohYR-~s=%2e%YAb^w1MLwPh
o|#iqGO~1#=y0|R<qd0oMM)UUPDtm6q4W-wOFJz8t3ZISH5h_s6dE4CgqT)<AO1sM15(jGP0ro%p9!T@Vb@bItli93_G_&5or44wd7CzJw&$9j{sdi7v`+mhCa$$gZZAJKeuFrqg?Yr&
)g2=>KaX^7>C3YChdpoLRiq2*Jk_!lP5#Czw`vbNIsY30k!$KtxQ?7w{DKd`u7zBd$B!QsV``G1$#A8yE!(%O8Q_=tq_0Ygw>NF6#C?)Hu{7$As^re&oHo%SX&x?}%#$I&BggbI1wWj-
aH#{^la`t~oVA_nSebEzXzzy?9A8YrOY7=iZZ!5<rFr)OoHgCO*wwzX-ngKn_^I4Ym=_fOvWrxoC6cqkq$l);;SV3~7VE4czxHu&XF}mNZ0Er|chiioRTwk|HasjMjCdB=Gg2hVa9=v*
`K-K)C}5)Z?P1*y;JM|8dSTvE<NzWxL<q|&2D(^WObw+h(JQBdWo@_|7jOaOL6Rad_iotILf0ZY+gm>b)AOBg9{mXZKiOnldTL$d5jM_w?JMoL7(dmGI~%Db!A{t?Z$<F{g>{5cNc}3(
zrF=63Z6*Y)0Amo&S@-#NnJ?_HVm8@-cY^~#1<3Yyz@DfZj{7G_)6zORzA|~44_dAyaReuOlNu(HOA`Fd!Yzjy0c~mS;s=VfP{Q-xs348W@b8dy07CrS_7GLOQ+{D1&K*g;YjX4w#j1i
$0Bq;s@h9905N>Ku7xbV$NJFETo-mDk>$b;mEedQ<tg>y$Dz)I`bdNPr20Cp8L~+&E3$R|-k9%}g2-F}D-!3E`$4*Pwd5BYf`7BZgl2b+a^}?X1Jm^9-VMq(7STGG_*`tYYR~J7L@N!k
8eAQmtk=`KVz|&4GfL036d9m2p-^f`v!fp_5TkCvubK9Vf}a$P2Kz_LK&O5Yd2-|-JiZeCLcB&0njd#xmY5dcaTXA%o-@hY*UcePWfW+QLqE;MR!x>TpkP9+DAm}CVF|(~!Ggs`lh<TN
_=(`Qpb~0Q``UYQaW0TgQLsP!M&wzEjtS`H2K>42U~s6P%uo$r)ltR`I~1l_vzW^#rNz<dt~Wc-`(5blkKU1W`peJw61E>&D@Rlq_2jZ1VUWz08bNB^&8MesQgmD8Osd$v@u2|TL8;#=
+o}@PT+g5~QSxO2j2A4#bD`S2PFe3;Ox)<vZN*wzDf+xt?g)*Mv<}W(3FPim7N^H1Xx?uuP(t1LQ7r082-zm!a?>Uv9{`pbePk8%*hF-(%1^NAysK^p#=$?gaQs6D@Tj~UkzfgK{98N;
FfVoX><Ii^pImrEE4wL!2uvtdcKAy|75y5^;rb^6>PjE_(Ys8Dzb9HH5K>X{20w`vevrr`>{M-G<}KmEPKwFH*i{HEzKy$?wSW4|7KtslU&LdOZZ|1CxcLJ)6Y;rOXV|Pd@OKvq7$J@i
j8^!ao6iYRd@@uwq~mS7JX`>v?RAlvfowJ~OS|wy>35Oss@xyy79tL(@zd=GeUHbGW(ggHA(q9!70XQaqyr2j4!+VQ2psvgw4DgIj6%ffu3z~qrpG$x*XOw?ER47Rz9yQYs`Kgx+Nz>H
Kt8OGeL#~56RM-4_`9axR1fhpV<TeGWGebt@>?39fp1n^<{!P-B8L$%vJv90(`APz?i;eY*AG4@Yc7+}esLJN0$8rw9@6N%;x|t<ZWRmbaO5W#!|&ca78w%#W-$!RcYUh2tVf4beQvJP
3jUBP7~rJdEXPIc)fI3htet&g89FLF99LrA?%XRDC$mpjj?%KLDhkr3JajWcDE_!<7X%hsk}0bZB}aO(M$68JP;y%}CX~QMk)hAXm?2hj=k=Oswmx6C#*2Ej6R`MH|32rJ;>hgb=<~Tt
DRpV+rH&|NSA#bHTXE&lRMX&hPOmC8V#-v0ys9t`SuJe2`V<|9UHA-qC7iu1=tySj<&(qnJdqU!`&n0S^`5+TYse@mQBDnE#^n}nO1SLmMWpM?&#Yhen%0bdM-d?Yq6E&h!?NI0+GP76
yhhT&-OnK_!gh|R%P>L~f6%{iuoCGiv|9(qd9485j{+$qOi&!a$5;;Tr)>84FM*JMX*|iY@zmE<em%&a&v-)9+?;6EkDW?6go9wQv%%O0q(2PxRy<)gs!vG|q5c|CBPxBxgm5geW7H!+
18|fu&R$ilqJxWtQb%N=VOH`R5+)I={3TX*rO+EG=NTNmqHot8GrQc^4oN`qW45#F2TcU9!V{J|=&$__7Bh50joLE=b_3$^fEdQkR*;Z1sje#Nb9gpkCpnxuIlVANwffMZnTS{$1EY0z
(8~>o+eWVB+jvnFNJ6^Udkx#y@!USGo3NY8YX%hvM{1rnAsqp*|LM4(c|ZClIleQeHDy;$*f!I?83n^vw4hk~iY^$Ovjd(;hcUvgF6R0(qyY6V;po(z{!&VAYnaME5yBRfb{OcO8E89>
A&R(vUZvb=;vw$fui%mg*xlFP+$1h`eX?iibbN4<qKIb8{EW5{sUJVH$$)B(Q!--=7Ht7KpambTf*i0lB+%lH;s1|^)7jZjZ=Vw?ROEFGrAJE;T}OzbpwQDR47Emjmd=Q<NbnmY(r!*T
*Zv(XDft-2sk?XEOB;wz4)d6!mTjC=Q_PYhQ)%I_>XjReLTC7T2fVxq1_Q3o<7w<B`RF<K79+u7Hi;m{5!?}!BuxwCbg2=pED|*t$}_cl;zBJ$#ob;NB<KZ(?q)!BVn8T24J*ih7n$F_
D*m8L27uF;W_pu`muy1Rq4YPKgvR(1)oMW%BUBD7dn?M9GERGD$VPtS9@|R)w8q{m1_Z7YH^IPOd@TJdmk}BnMI**1+76=ApX}0bLlU&%fjrPx$A`*zj%a5L*<W#!g{1k}8r=b?fGPXa
%TiT58JtCQ74a2ByEe2X7b0~@w45;ybZx>J!5BqU^6s|X`Fp7%By6Trcs$`pG4%_AN3sDdrYH6(eGdB~@2+Z>a>Hk6iIU|-DT@D@mKoGq%S&&hJ+5Cwt`;EC9x>m`a|P>c+fZZz!>siJ
+{)^a%pFHp<U962IYVjYOMeh{j=y<IPc;A^y+Q6R6K^n0-J#u#x-1RN2qAxsw=l7}+--pMYerw$P^iK^>yR(xJzo_~Eg|aJUAY?K6uJTdhwZ-Y9|5{oGdV?)t7r3>;PKo8kpGa*BKYN6
4cF**y$YOT6|>h>vPkRBDf37{C_Q=5F2FzT>o?*=2dc@EO0cU%cVc`&<vaw{Ub*S6fvt%MK_oJ5V~-8x!aOf*Kv52|U4L2|=KSQW_SESH;L)@rh`q$+Got+l3N*k!J#w6+GE{Q_>Tu62
x*(F6ETk|=23*Sg*9UeB5+GbA-nQw&eI#(A#ue}tL-=ixSkAjbIpwO2JKErm6w$m2jenJvL!G|*pq;D{)kVwpyA5<MWviR@+u@+*Jn3mNbV}6Bu+m>x)V_=JbsKF+juSdUp3+XIo3|}=
Bk>jD_QZh|Z;Fv`Uw~wBmf^)YE=HYJ2#H`-_*$K<A9*L?gn_g9KNB4{%NYF+@}dTcBMnmsq1HvMy-LRqik+3%1#{?EBU0dqdCfU&yMk{Bj&v}P{JqGQD&ppDtM4(aDT!QNP98hAtvHIX
BwQDhcF-{#{v$>qZZFK?r>K18C}RU?XaXhWZuSj$5qOe-8)oeqtdVcsq@nK#$ouvje`P<P&Z%V<>TFNM8=ieAV6YIU6<Cp;cOv`lnv!Lmi|J@MOdqpO2=(<H<q>4ylZ1e2WRZ-zt-f3n
w}-NW`pb1gH0Q`bdTnOPk-ObM=97a0$4E2w2$|ED?3jdmkh{>W+a0o8suQ8+u&G8OtS_RQMFda1^QT9383&7+rd3cBcbmG|5iiZ?j#dMDCz3x-Qm|AL(kjLR>JM6y0lRdjHd~b%`O)XC
cH*eo*OV|ba4v6Z3WGR|57@DN>fr3F3I!z}Ny;9-*MICfgfUi@{v2nO%86+@a1x_z^!HrTStkDdT+}yH53<_xzAipJdcOuhse)_L=V_dqy@(@))RzjB_blE$*m(Tz!WUJu$3&qIDY;TA
V&G4f^>1-q?roknH!ldVbZ1oLTweuB&&sBWHPIs%&Gv+3V|7sG2R<U0TY9l8-8pMxs_Cwkk7R+Dyl#m33GBa2PpXRF{QKK|s&r%idCY~U4wpHQL_aU2V4j`ncBKhgO_i-0Ea&)guTw-v
hF8m&4QbP~{7x#kcjBm0p0I$Q(MEH{N39etp1uK;Y?mw<yi%J9;*HYpdkUm58154Lj!)6^sU)rI+)U2<7%c*IP<1K8D9Q#q1TvNBj8JKb%4-*57R*(8G@DyUq*(dj9fg$bETca3zY4A=
IUH?t(pj9J)yiMR3=`SifFLHxh%PtoX+N>!-|dd>iFQ6Xms3G|FM%utV%H~@YH)29&t1KdsaMQR*Rd1x5M6Fk&vI<%G0qS#38+jh<pL;Yd4tGBpKnu(M&U)u78{f<?yM=`vscEtvqFP5
%%?=G&6(8XFU(9y+9uOh-pfLaE-cl!te>^aosByg_4+ckoii3s+gqBzl>N?<TqRxBAo_xIxe4o$N_~r;BfTr^$IfI;pS^Rm`<zhGS2@fH?zM|Ecadq;>8YcAT<gMq*we)}CFb6d$Mu;f
XO|tWlPsv!tjP|$68{~NNGm$bo%YrMVnXRC=UsL&qA7ZdX}y)`ua6iSbnQ7(ah+OgVJet!M9fFDVIBJZ@K{y<jB9z+%Ws#(27Y&>FBh`~#8c1s1JAKQMQ?xq+XULtZiwRwnz?&)A}D7L
flhWUuk2~ymN&w~T69yxq2(K_ML!UBeufYagKto?Yb@kx=zG)t+6H1w*c#aZ<4uMd_>`iX{zx*dXk#JtTKdw*s|Kpk--Z8@*SNfLI-+a}!1GXT!pw-rW<9?AB}u=BLgQyMd3xIiDBYJM
w=_N1CGdVPilL;NDfY^Z`qd!sID#I5tefd|FCWByu^!U5a^}+<yCON{A7R43ER(T!q~UZ|ah5oPwfV7ISl!FaT?X{ZjjxV*QHCJTG}y4Hx3AMkPF0L1lm^32EDFw}DA(c!%c3pioG_M>
-ggYEh+<%4$_khGimT~G<Nx)p&R@u6k&Axk@m9l^#tK%9{e2>XL}v5Cb~kjB<OZ@pt`1YVLQd|dH!%_C>`2)tl^ZqUX$D`q(wuDropW^ZJ$wtgy@_GAwKJw0YSQ6ujPeH_#kM29T#6Kk
)cp<asEL7F0d~v6M;R{}t+04@i4&ocGDO;gq&j&4n4+*MtdVTVQmoFCs+AKF<WCvU2?hM!mI1l0MhsI)woE+!T=depc#-@L=%0Z<<ZM>{J{i)g5x^CRd0HFU_2cNxaQ+<#em~eWVx3V~
ZMsz%h)r{cJucn%&(x~JkMmE%BoV}oUSQwaUG8sNA|)MnL+_*ytPRDwu|*mp-EBD>@D^@Rgpx}I9U>BdlDONOqU~%FxHNm|{#Y1$0b`Q%$db~Te@N0;bkqbsah?;St{>+3=99rO26z$E
GYMyx;PL4=d$;=^PbDpegl+@+pXaN-(b0I{QNHjBg6>oMoD-zH6^2~cI~Dcv&sd=KLtO@JRXeg+v5^UbN^h;8RMF~ZkFXY3BLPUQ=ieIfI%oyGv&bx`l;XytXsj?==VWr@SF(HscRJxh
e_Me-l`nX$6z74$T#xW!e-{J!N{%?A>Qnb4NuN`zVnI=y2KTOmYp}XD{U^$V${6q6u7Ks5J7)*>upZ~mg(!8#9(H&y`UWam3`cF2GtRDF@~cuvV&6Nt0u)qYiq&D@x`j5q&dq+=l*M#e
_Q;map^Z_tPq`AONU0?Be~_2%u%S<g$h8Mu*Z_q|eRVVZGj;d*0BpRkEZT<48){uxOlA3fOwLDo(6-<9JQ{V6rf9)CjsGakz5VTzggqdr#b9fXOI$9&(YB;KllIOQA~{brxTKp#plVCm
HJ`c?DTV1fDZiP3Zw{9bn!r%>`q<3ZI}57-h)rLhknFsd1rH{UlfqvoV`azg?>z7plh2648%HXSRe3wDl<fAa%!Fp`h<)rPbHVM<rS)NG3>QEsl96_J?QTx-;HHBef2gW0)R3U2-tPJ$
U`=Qpm0`@oIXm?{&tQm+!uVe7wtTjvhnNY*&dYaSTbb-}e9UJ&1DI2y8TWPMsd5gjb2Tg;ObWpR1!fd{?3)Z4;<bb<l+;7$iof+kQke9ohndy25l4UM{t?EezXsyI0Y|DFiZ7~7!Yp4~
v5r+8(?u%3YBGGH-hF0fL^1yPusk*$i!tJ?<Xjn06>CrJ3CI*9$4nfOp10Ggq)jnn)hj|Fbks$A@;@l0>age(6MK^<7jEzk^Ungf&GHMrX>rM^Opc#lO}So0g-uk@*}~`6Vm-czUKhBF
03@Tyz$+=Rred7&Ch}ZCzHdT$->XZPDve?@Xq-kN6?lgw5MmruZ60p2II;f|s{E<dwV`iLa1!XsMy#M}kQ)V^@c@ob(}_KDgdyx?<iD&mSDGfp*TYoIJa<#k{cHx)n!wjWO2uk~Rzpl4
6Ridx!wbsD7o?Oq9odll)kf>sqw5V}AR~fX@M^&?iOTcFb^9F>Pmd}b&bw%i?K%c^02eCGjG~!#rm?x%SJQ!KXU3F<XD~3!epd8JbmsyFo#I&0%ny!T7W!9{Wd_y>kfL0NETzkVCUx3N
pL-r)p{j%3w4Vy3-Z20CF}$Kvtv%7QTYJ(-_qU3`LVT1fx(2MG+OO1UeXGW<<kPNH-Memj@LHe9ja88Vw1YcIj$UkvdnC-m@nngnY!+1}5T4wt{JzOuoUzM0I%LsNf;B!AbeQEpngSv2
A>t%Y9Ywy>Xx*u_5l^o>88LI+Ne_xTO;L!$6t<Fj$}P2}BPyfPHsC^%gt@w+DN98lS>1FGbEVx@PZ#k@t%qJ}wUUJWYGc(h5dXz9o0)I6DUKay8E|DRLNm|i4xbnaXp{yI`P4gWRm&&8
@CDkNLJ*CXNR$qOnktf@+@VA;Nayjq%WyyDVyM{nxqyh!C23B%L2|F|bQs`aB<-i*D5@fVf;}ut-id=BR6ppJx(RDMBQfMvsLn5hUUWc3pOhO`gx2D?j=TIq3nnvh+H`I1YbKf)W(SjA
fLhz$&z(;q`nx;L6yz>n?kn837v{$1QCL^p$Uwh|INo_r!mO##UoL=ywPQw@vhMd7rFRX)S8@xS5M%33>f%sM&>h!U^v4@P!C#mtp^7hGBcdy2lX<et6Lhl~qRm#A)+p?X6oQdFT)l=8
)clDoRyM9d3S7WKU9GU6+ilS!nThckd8W@*4IQFaMmpXm@^!Kb-aV5)V7YnZE;w}GQ`A)NnT-9N>S!5&Ek@$I8<%vLfY&?JGMM_K*_@Q%`hVeJ8JA^fh-$7tR4x@NrnhAtqS1ir{&LJS
(+x}D=D@a6p6}Lzi65{7@whmg7PY5hVW%}x`T#8+J*Njj!rt^gtSNl1^<_3~5ia<R)Sxd<gQ)F~aiG4Fv87%WbdVQW-g6QG#Sy6v-9?>6ip!kA<j?u2CG8fXLk9nl4?%H)qo|Ly^J8J7
rfO1pQ}ZVy-`p`OX>)F2HAAGyWj#2#wl=Dkr53u2J8<t7Q*9Wfbi|70r$ED}(r8}y$Sr#bS8QAn+7|Bc^Of8D^D6Y;K%{s(H{9ZO2!-;DFaP4SxO)UodTzfA{hjS6hW0zI+P#UuU@LwI
sTyT(PHsmpbZ3%fj#IToVqXtNcNU<yJ^tuvLJqm<Kt}7U^-%}$STO(;YuXbuTIc(JJ?<m_(q@1DM6p7D?9{XH0z{EeJh@)bH4ki!mW<{_g<|iCj&|A;7k07BU193fr9{nHm8NT)n!Fe(
GPPPrPNizacC3D5xU|$Ti#T{ETqV32Ss2HJlb&w|=WOEZ#%Tt*DgRa>xGPvQy2_se?Kv$a2GS@cdUGFo{Ab~*gy_`87H92r%ak^!tMSlH#Y}jDH2DzZ00JTkAgnK<el6}e&H)%Z(sKq+
BQp3aiX1sYF7P1d->-aWc|Dvc;#RvckHr75`@r@BscODhr2U#X@y;4mrWV%VG~z4|YU|FF$(G>}$8_T{E=yvF{DHKy%&3zQt3(2b+n>XHyfjTrOZmP{se`PzX;JO~h7TOXXq`t42tMx9
Pmd@q_*5;kT%6x8lW^l`7T++4Doq>XZdGiBj}U&Jyr=O3yHgQGqeB+%ey3i%Lv8&ouZjW=x9M;tse2`<HqHd}9t84j-_<&&zY~fMnLryI*e`(X6f(97B+^98ywY$eT77EFrh=a_aB?As
0`-B2+xI{OO=aRZ^S?8;Wse4F;dBi&9O*`id<Ab^5?Q>G`UpFDVFjgLIUNUF&5Z#oI;J0klwt*8VDDcW+7Kad=Pq>qgjdB)cZ!SJuwoBkj*^ZUn8vu>yJxJY98pT=L!L9^g+3Y@;ZW|`
<dY;*@c6gVxc=wRI$3Sl-yRW|ZvRGrP%TWjP-%)dzlR8rcCTj5p(*8I@lgI9goyxG^y>(sj7G{@x#-c1P|^e>Q^`WH=+d1NH3MMAXms*N=k1W{^Yu+PA9FU$i4n^AH9g6#9)@EV;LHId
FAnqbki<~^s>_w%L{l=twt-XLj{z|bTiot}`2iDp5_jxCG9rFy9Iz=v+gJnviD(khl2_M)0{gj2`4m#XoYd4|)_Ay0EMC`CLm5~0wL2?YIG+G#wd)4es<LliM33&c4!S@CH3{La3JHBH
UymVus4sel$$Y_sBtg*}#_}Pw&$<kzS6odg@@e8idc_uI5`+%o#oSPyY`G8+O5E&1alQ4mm!>i-&(jEk10Th<U>dDzr}HspqQMC-EW>xi+J_Pk=CiMUyne4E&+zqsWNq7WPn^DVwmEsA
Y}8Xmu{@Hr>@!A15C#6ZdBjPQJt0+Qm!uQXu*(WHtNZM-yjQ>iCF^4{>*>VC-;`F+o>2llc|74(<eJ=U?9;N%-EzZ}(31n$rnvdO)XO0Dc1a5*a2g>(NVNN3G4_cKtqKbGCR^IF_bK3{
oind&zk0&f8D)K!mVaMtj&OJOAV>~4+*{=xbn)~C=Oh0`=3Bgo-)2WqoZ%(=71W|@dmxZIf?J`<_OBkqBvVomM&&67@sX;5GAL*%_(8oPIN?SX5hZEMt%f{cNnqQtyxonazhgucpZxCf
m!U6YnCls1uy6*BY)uU>XBevHAHxl07ARQ-Q}f<}CSQF#*L#au>5W`2_J?a;O%AEqv|$w8K#XODu6+#UJ5Ll&ZB9K?o2TQVj_f6pu`uqq@AiUsQ^B*Y&JvYnQ4(~Y#(=kCnMJJ%bSyi-
8PoAr*()7!a8hy6Ea7>MySzx}{?RkcFm$V<)t9+A3L7>K_}G}CnpPAO4<lGbG4^%UlJBKGHnA(eeCP@gazP#}50MM0^PIfTp4fJP>#crFjxdbf6WC4DykmDWnB)CFx)2v!-BrYlgUhLK
i<yrz;}Iqdv|MV=;K`N<!*Pj_7x%5yN<?OX|MC_gUzo&=Dq30f%aJw+aqGp*10NU;5;nJom)-4yWMOP^_qfw>#iL0(qH`h5Csu7v7$qUv5DbBDRA>QpbqOynK1xxKL%~LMcW<qV?7PDO
6oS34lV4;2D6vIM&FIOnSBi`*lNZq&Xx|yE%}o>vg?-;FJpS=>(A&y^L{)5&#+qb~XFCoP;rglLQlP(ci=Xo!4szM}Nz+e7(qncn+CX6#Wz@RzX^i!?PH!$Ac5dsmPgZOzbQ|#o=X(nI
UW{G*NG*dx%;$@akagJa*QJhq58~%kM6Y$_!JNRyHzzd|napusek}Z-lZF$ZHJHTuT-|i}KoXt_t3NJzJ*GuW=o^NnhOoFjk1+T#{qn<|8pEdMQpS4V<3Za|Sr#ixP2Emb^da3)ZFeUV
F~`W)zCTUU!+OM@f;ExeS|EM!S^EqXI7n_Lx)Z~YFLPR7ZH6yIz}TjnA`ez*fE=D(E~)7LNrmUNb{{C2T2kue1tV{t;7OhhTE{-mR`D|UI{Wg}?}4$bz-2}<A1T(36UX;C%4Sx3w#mK&
`0<K$cx64XxL%Enl<0^K;XKGTHN=&yV$FJ6pg}-wgm>JRWbeojhaK*>En6qrd3a%Xl5?AcF;U^@|Ht)x0F*wQQr!4cXya))_`v~F?yc`1>%yZKsFJN0(*~9C3eBkE^=GfsR)7kzptoG0
T+Bi!Ot$U;>Y7z=bRNw3-herSQn(k2=B}Do6gmIe-jQu=H3KgGs=3R6#B1>1^)46xLKEVW2(4O#@Zrmg-BNw58QOP@$5=>i$yMf}@9HR`G%r){`wnngRyi{4%LQp<OPg?KLg|%@ZhX+M
*=uNSWjtoPCM*KIkkZ->Z4O1Mx6`w57_+oF48E8L?kWMtz#hFge70RBvwd+Y7MD|7u$2oQ8`uo8w0gmUb6y8nD2GU3tjVEra;|v$C}lf;kL3mgh)_!$V&cA^E`P6vn<~ZXt7DV{drTt&
O9xOfk0{S7g;}H(F}JA(WNQuHflws@-h<0AECDNO+gNezoGnP~5txg<Mxj7)U4%0`f3(?N=Belvio{2FXs}G#X9{1M!U?nA_KRV#n-I-+s=8AgMb9xf{hvNtWn=^FQ2lhN7xBqk=gI$E
lBJVqtOQ9Q;5mM+LidN}2(S4ZRvOUW4@s|9v%T(CjHk1iHA5&au2~;|5FDhS+OV{y7h0GetV{WMX=mU2_8AmVZ@7f3RP%?Ow#zmc)M@2m2F%U;7Z%2TN2sr6q53wMoa9+{!klw)(!A!S
RDo$8p6N_sAJ5OlEm;?K-^$gBhzhVy3Nqe}&dm1wcq}^@X`kH4<cV)fCw8b3Epf|({v=P~&|-69&V9udxOUMg{trs}eL^&?6rKVX?Y6<>(x7=biA#lM67@nb>S~yrt?ianYFa>ipn&sm
hJ!J|@-zPOzaJF+be1XlWW@+Qa*AO0KV}az^PK>kt4b=$o=F~C$Ht(cQXrWWKqNWwq%dd#g5ZM<7lbPXM#nyVob<`e=N$m8i{n_dS(%NwCWJAXwZCUgg(;Q9i{zG;JIGxC!$P!om(*Hv
sl}fLb`i#!I|O)qWK@w!J(ongBFi%1mA4hz!U5{sFUt5MP3+akd#4G26~>O$9bl~=G*`4}jj-{)A!y$-E2-r-+qJ1Z98Ks$UiB)oqp9sX*2C+y6NZNpLUhVWmhPceFT2$Sh8R|{tm46w
$5jv}a83JGZMxGkpf;|sO-!#s74q={hwomrXGI4-n&);}%jNdx1vaUTozb3WHcI=pYCx9a;el9UK*s;?m4fS3Uyl3#^M<*G;7tg)LUgJ;`FFwS2D?am9xI^(B;e_qBp!=pz2(^k9`eI?
oAe;z+c+^gtg)J>AqlZQ@_v6t;vF(K1qLQC*09dbYv`%&X{<78>$DF>&0qWwX7?qqf9?LV5~Z~-p)1DE+f@b?_hIaN4i^c2ds}gou7@@X&<SZUyeY^&LoTn>ei@!i@>-epc;jxe{KpW^
pMkVhHOdq4$TbQQ;mYV)8-BT{&k2E}Yla#NXBNrThayh6z5I?HJ(g~Z#S7nCV!0-e(=2GH-CMZ-5$y(XpoihLlivdHeCEly*O~u|^t+u)_NLPqzsVdVN1lPM;izcre`ZWMKezs+71Cdj
DoCgMU)S74`9{stQoELjyH(D3dmHQ0U*tmCA08f%Q$K27u2pfpdM?^8k*-bs5TPqs!MUM@lqZs@PxAKJBta8Bfn`nEb_x&ic=4rg4z+CZ-7QLTe8fcQ+P~p$p6<Q4Z9W_4KTPTFOtjdr
u`LI+YOFN}J=u3z5XvQ<4t8uPW^$jLtI-Kj;#x&Hq*{>1QuB&azlb|`gC^iqoxT6zQnC5{7)f(_SB7wvqN&21rl&&l4+V6M$aVA=CqV1veTWyGX3X_|7|PotIDr^ia*@b^os;?7iSFzK
ZCxkz=)i6(-UtPB9p0Kn`a_HK9)lnuD&D@1*aX#w@b&)mU8*Amz3tNbvM>VFP?Onjf&n~seDw4MG#UA%hw-Ik0B{W?j8_wTC(~-RkS;C13^)NkAG*@emACi4w%f>D)$iVWw%cK_*0MN|
PATdu5{F@+vy@^Ao8uE^-^-!PaxQ3T#~*--kzbNyEEs+QK!$!7QtxiyIY7)lF%nUXG?cnk9*OU(X21GJS^pTKbQoY8?^+WORpKN*6j~~*fD{Fu#0TOF{b{F91{6$b_p=^VKTNI&wA_cg
M08Y)K%E3xZW-P%oMLFr9QHv*<KVmh!zT1ewXj||Q3tna^=gm)J!^ij<p^9l9bM1A&jRHGCQD56d+(qFU9ufg4BwRBo!xxng0)mThts0d3{p$56NHQw0(aN7zmUame1y*P$BhgbW0svt
I8^emYdXU~EhAs6X&-d3U4*WRS+`=4qy1I?h;4Ns;FwZ5#Vs!LGULuL1n&!66$Rn63V4n`+A|C1qZ#jM05uh~FtxQX*na*?r!lXH9<Q}5w<HfTw`zcguzGf+b@lDZ!)sk54-v?}q-sDw
^1X>W?gn(2Nh-;AvL_3HrOE0*dqc@`4ga{}Wtq3sv(GgKzkN((L7Sxs6PvBz2~eu=G=Q@k?g?^S_H?g1%jh=;<#16q@j2RZ)V^;!!@QiNr0KV#VNXp}STr2Y&|T9g?lfVWwchkCg}~fc
=@$15UI9FcYcgjYjQkdBi>*3j%S&eTw0-&S)GCe^d7r<;IlUW`fHZ=S8Cth+RMkhQM6IKCNX;;d{4B+5k%n3PH&Be9<{WglD-{Fn+Ms*;r@~6<!@btyMG893rSOOoD$-%cEYKT<g)4uL
92|7dmKn73S~9xh`iMYHQ&EF5$@VIg%6i4VkBgc8-v>X%+~Ni~+7IMW3!i9X0Z<TaH*EDyoIR+U?ehtOGDi}(pv)T)U>Z+$ZLYcXEao|I&~ThWP$}Zx>wyqOvhL8a;nE@>IYyK3cVVF<
t^-y6oE)ClEw*6|HM)>>yztniuf53m6V`*Y>WX9KovJ^}$h9oTL2pqogufKWg*gw<-utbDf%P-4!wBmFGZG*!0=?|`qcbo~5ap>~a9{Sp`Z0vj_#Cn_<AO0Slhg5fE%~#e0wtwLM|~38
)aCvTU7a@#>~!n(97ggiB{$(?>C?um+0lU+*9}W3hW}vc*<~PX4)E`^F_#!LRAGa*Gz<h+?-=aWSw{>|-?ML5(b><^-B~kNmqASy12X}tw!um=W(22!UOf><uGO&t=mWv`BoXO}8!Yvd
%$i;!wVWn`a1zz?%ph*fQR7P%9&9OY4NG7w@LoJ{;z>7qkl@z{oBiJ@I!wIGbPCiWWWQT#%xd(pCc06WYF-T{=t1BdQ))P`j{m}FP9^`}k;6;rYK8hzJxG6_N-{ou6Keutn+Csr1zjnu
^F{kso^joY+ZmS0yXPMgx&Hig(MQLzW*6L==l`Dz?gttXe&5j_*Y5M~G1@coVzU8n*j%42kpmb+gWk&i5Xduvv+D&~BP3pKwz<VG4wCW42swEi=d(TxXaOd0+me#dJu++>w0%ZHz3<ry
Txp%KcTb@=nel#0oM{%mV4`Vl8iKMx8y>LKMiiNh_EtIx#Yi2Z+o8OchYw!trOTsH+0RD7E!L(mxB+lMEviaI*XhFhQ2_dh>XqQf;K`I0w0R$V7`G$AcA`wa_zF*cJSc*XGX9|kBzDX*
4GS8MnW00MHT*3>hYwV?BIqP<Q_W01UWn3Te>&5ebx(>Vs)5T4mAK1k0-@Bf+YmSQ{6WtrxH)9h6|$@fd(wbS2h1`s4GI(vZXm7!70F(SGhn{ulAUcyWa<On5HphsTXt(^##)h9C))qe
ln)=bB=fk+JnMo6UI4EW0OoV#kK5rxQS0GqObYw{!^%_y_25B?dfOmxHoSI!SesFD@4irVk!c?Kjyhij(@e4!y&&^UYW)42v21dl3e3tUEp+sD1tZqUJMsDa>sZ|t>xG2-AuFiG@G`x=
Qsll~(fPAF0oNU3*tYOE2*DeW{NB($>BEYdj<taW;Z5|gZXEVR{nO~OIc1^KT3<=c(Rdo=fxwR3&uU?>tmN=pEG93w+6aoOzo?~iiXE3Q`av?Dm*Q3H<6s!*oh52ECNb&GrS|PS*`q@(
&JH9T)99Bv_$=K6b{bd`qLfj~rHL?-#`e|%ots0!uwcS+USfrPA~Bg@#+>6?XGaW7bM_{Y&ANB{aQLpF>gzoi7ZJu>?<c}M9KsW-1Hw@LH4oCwI`8*V4`z_Wx8Lq1QCaQx651+T>`b+p
wS<+-IW2A{d`FLdlbFL|`VSz`Gj%+Gd2qv(pbd=P0`&q+YgKeiGdoeCVC37)YGWR1R=#83WY~>EEG2-O6SQ4ABga<sWiQ2=;&gVJOIhjqzdcKfM`z+M^MIEnB6x+sJ`xea+oVvG+TE_;
+>{Hd)c5<<Y1Wp7i$cA+E_%HjL*TM+>y2;Qme9@4O}xiKvtv}QL8}@~&+t2}$d^mN%GD8-&nmE*;ft$BEm8|dK_<|it5G!DDuQxPFfar#EuOz?X4~sKFz2~OI3ks6CH^GV(JpPc3^FqV
@YM?_Hb$GvR>GHkHussgwwg}AiSMey*7|$QuOlC+x2~5%bT8I{;Dpv6J%`ztD<J)NL|oOBm;5Ep$xc-LYvRDEF!h{<vwP9iW1IVo;S<D3%s#L>fI59%h|1JGtCqeMs{sD2j#N~Q^e+BR
QLzwhe6Lpzh}><@+LU$jVwvlpJ~9BISl6>I%)E*G71|=QDy1a^ySk^#`w=oNI0U)FALHL5X<Un7TvAe*r)!rdktsAghj3bqM8t9{c}f){>!=5&|Ez2v!Y}i9D+RYwXo_%Ii+gvN&E2T7
`$(c#;@u@|dPA3VBtDUUI=-ZWw!N~xdf@?_4Omt^7;#@YK_A8w)wPuSf%1G1*xBxSUZ^L!gdY4QwLC1xuE~_-$P|OhsOMu^58&*Jz_Hp6GP{LbgW@<*lW6j}hSdS~GYm!!guge5h%JZr
4>Wx8)%aHfVROM!d%EFu)&~3}if!Cmps@()%AZ7H>(}xvuQE>-irET_P$7Zv#rsMI`H#|vgu_#3pKPpO^&(HPO=YK=OWfc~3E@1$Hkg#@(tVYqHEP8lZ(3$EI?Sf?F*h<hZgQGDop<uR
+Fy|T3S2SxxN{NYG6Cs-CSbR=_oT`DUzB~7WuAr#g!bVtpsmu&AHj(?KT4tc9UKcn%+didIPfeq#4!M6n8aX!^N{@VQ#5}@CcE^F))$*Ljqf#<k=Mgx%;YHYUmzBR_!V2T;7GPw%y<*2
{IO1o5tk8gMX#<>EC;>fi>6iU8Cmt_$pipZTQEdI>WMVcmRJq?hNlHSM8O%lH0KqYK_6CqGAsO{9uz_<HYl4#SdaO+{^K3ohSyXk_;AVVEnMB<+nUUvTwEDTCF?I4s#59b=f|Wm#Jd`E
<G*{oTVLTQh8cTJJ)g8I4b*ZR>Z4>e*5C^idZB=!vVsKdw7~YKi>0Lxvafn9$r6*$+@^OFAl2YrbFMh(SE`OCrspz2H31((l7J~widE4;Pl9ynSDOysusJ>}5#IJ$U0#E|l}rV_;)|Ld
svJx$r}z{MmB&WP&Ydyg7!linj-SX-11?4`YA7Q%cqbtXsc;S<SM(F64I{{_phF4}=zu;f)*Liq<4HN}^R7|yT!N(%8EodM&3tlPT(G)aX(gV6anwD&){75k3@Pwkod^m|7yl7;9ZPhW
*X1(EkfRVDR^6E$-vdqQD+dz#3`=x%u*%G;a;jbrt-Ij5T`BIpXnq_OQ)G7diedq6Z)@Qz3zl#pE~%BLaGC;n4w)41DXcgIX}~tXh{ApTWRE&UcQBBXCURztfhGp(Upw##pmkbaECpiI
GlcXG!d300cws&->*E&6FtnV<xoDbPa+0ASzcQgFE`ZFqxp`xvwPZx+WwMJ-mu^Ogoj78-+w>L04ck4wxh|>W(k*aTM-d%RYRw+=R8xwpjeprx>Ki+rBtqU;9}NGR^;#1Af*tFC2+sGY
@w&f@7aUcWAVQh^o{)~#amW-wHS%c7ZIJed_4D9NuB1AGxgJKzNjE~>9F03j_Trr*XzpF*Mh17m1LdT=EWlBHWE7Lx`A366@Gotuk*!BXIeAW1_y!xUU2tC)eX=NP)_@+rC^x}Ql<YX2
!yU2EI)WAw66^z??@@v7I;<!MD*UYE<s%m#Le%VenIKd;23VyR8Qfq!gtRL=4a8lzP~WcT&pr~t(!|}D@j5hRGi>|D2ybLUH!&|jN@WPrZKFp7jopoi<62(o5j;*avGyppgLx<Is$=SS
1hG~cKW+&qx5(p5BqtoNz<GtkMuH`$wi7Jpy|v3_5mtc5G4N*IsOHSM^`<?7uxYJaD=7)<>L|EZ1aiXu<s+aCr(A=tn-{(9e_2~014|%}c+eqM;<nGTfKWT3;I>|!jY$30iW~^zgLyci
E^>Wv18oNZ(Yeb)M^R2vIgi&-=rCkK$0VS_IoIKBF%9*XlXH{G|7grh2z+xtRD}MuGV4eoY{!_9zz(!xh2>gj04`J>dz4zyh<YyZ3%T2WigIm(L&-%#CKpHx%OUw3RSVd$8_;=k!WW%&
sq!BBd5p=^6V4#VS_=m3Uq2^MlMbDMsJ{L0uGfplZ8%D_k}SRFQBLwBj7{E%(h5&)`iErtdnDagK&euKP1%8#I^*@8mwtOA_};(e@|oCBg26E~Nfsj<(>(g0oU4yR-R@qU&Y5p{(@zhy
R9SHY!%t!=V)ky7uzOYQxQ?kLvU*sqCkBYRw^JsC$NCc_C%b8_p3=e&h3-9&`FBBAKhFla&gx(~N~T5#<NcCC3Eur*BVWTMd%*sEV_<pW9L2dC6<g8dTOG=%Iq>1w=xx3iCR|dPuu*1B
(e8!8NuTW;QKb!vZ^`Ss$LzcIbLFeV^}CnN;h)k|IqA^~Hww+)e&Rg@vSelZ>o7{~-<8b}R>1bOOO#aG_d+71a1Myi&4WavnWnh*M`(VINhXL6`JFuvLZo7Qe7nqKVem=e0oZZG#a{>w
g@e&#c<>-kD~~pvhd&=WIyD<a9jK78z?H8eXIQ-6T!c5QqxkAo;OxxXR<!2u<f{tgon-KPV3ORP(xT0?>=3NdEJ()~??ydr`ml30VTSq&Er7CJls-DxzoSi7Uo?Ug3~dIf2bM($=u?WC
4*JmQW+{Pf{c06qo<5MR;3*gjQ#(zvGSa9Eeea*Mdx+ZdF~0cEt$(Iy^cF%1Sp%h>>E6+<*|zLZ?(9hCX%`9c2`y;hb6A*GKG#Nsr-W7oYu^P(UxWG(KuP9>5QKlQ(%KV97cmt#9w|V3
Ea^pfO-Ts&_Hzo`JCjO2`qtx_l20x&N9#w#;SBBtXEov&bPz>J6bNuBsNBh>bJLSCk1o;u4mWz1NUIktq5L+kM%^vPw<Q5jv0Dr?>!qg>YL!6}ny)Qny#s5+JbF5p!{W>to>IG&(s={;
B@!lq<Km`TS!;8*9Hr_zkGE8h4~3R-!tm{80p+N_WCO6NPAmyr>uEG65$IZ+wc)UFCkDB4^fSq$y>zTJw;bk`Ri~yfQsaw9q)tpgX7k2)I^p9gpH@BBB>o8y61h{DUJis^R^4$&rfJi0
)Z}xG9n!wOyNl>4S?_F%=M-t<gLOH?UH2Pf)am$jc%+-e$ZDqG!Cqel*<No}ZmO4`qlNNg6!C;7z-Xx}R(unYG@1~2i8@63CX90Ion!qSl7god;y;0&7}58v?9Yc23(AX|g+?$$JV<&1
w&s`qRw7{w;oh@Sp+-<Mnbd5M{Q?6h!X&U6t!-QPEG}v!<U#}2^|t8^mQ++<A<0~lpD!)(7;B!ScMxgzw@4@)*vNJ;mmXCk`?!jFRR)PRX;QnP5;hTccLdY5lY#X!=$&bQ!safeG4JoH
*Ggy+AagNm(X9`E_f;Oa$Gj714#GPt>^dK}T)H5ug!l>@5UK5&AMaLWE3Fks{U*65<p`z8<%7%oy|z|Dda>>Il*b79)3b&c`W6QDEwxK^n|zHuVzeb7B-UvF2;PEnpWiw><nbu{1IWIO
2yxLjukbaSa};_ZEt)CAT1rvv0U&ZV1`mFbOvJn$R8B5f#g0n@v_TbqRousG>9T!S6x!J(<bEKoWW;#=j|axqYhUk50!Jm*fy0dNe5~}v^fA^A5TkOYd=u(_8u)}6^$Ir0BkyXYFdADv
S|)TH71h|mTs!mo0auT$DsBPkb&Mo+0zB|?;&IkPp3M&fM^?71hZEnJRszj(*Iy2g{V7i_nm}K&bP;On2Q21E_Hkp^&LBq(A1|1Y(ERO{K7q0ucnHH}A9_gOLz=2XYDu3f(#WH~_P~Pf
apA~7?&-a+)Z5muq$Sd-=MLj*;-1rz7P-K<$Wh)E3NWH9dAp<+rbZEfx!IpQ5&hsHx3qzZDovWk)x<X(161M5TS#%F1uy+_otunF*LBee&fZ;?2aHNeiQni>EzH^2byC}KDf1n&ZSJcH
g8EJ}3KwnAeDTVZ$o{Y4U=1jL%w>NEH**=Fe`FB^ebm+<@V%2K>(1;4hNVzpA>PcNzXPzuE`GA9lkN!4K@8{>?hY#JklOddEv-ffG-LHOff;tAnkj@>S@MlR4E?rou$bBX0BaR3bQIDy
GKfqx?QJ@MIC?~d%aNDKOj5puZ$Nz-a?yg5>h0VfUp314$Rbc$Uv+z55voA!YQ0&`h_5(79yR&0?5k2|<2SEt7J7=h!V*Am{wdI{JfMG9cDRcV-~)S~em12XzZGy}Z3>hW=KxIb8eVm~
CZy<h6~jTrLWs-~vS`62`v9yTU)wi<8D;izxC_(nLRTOTjJr{TkYej+_1|Zp`<p`ppG3su@gy!@U)FGx(iW#NHZ0kLH0lXnWO9}D#)YScyLd!hwI#FC`V|&+N_CAf+F{m%DGnhLAGzfp
Cy^GUf&jqWJEI+#?^#Z9G70nZ&_%5Y%}%FLVYn4n?=kr{>xCZ}IJoS3HY<f3uGIRt%b%?Vzp4kx*pv*GtBIFf<MnQ*Z(#yct+3iy$#xA_&6HttK-3k?kF3|T6peT3SAwIhS}PwU!;`aN
9Zga{f`f*x3&5oqU+xl)TiZ8(ZiR7rG>Q|8z1(q{i%&)QP1{!jr1OZ2FpnK_gMkV_wa2e=LIr+BTj(<%=dQ2hBV)38oRy+PS892QN0Zipz&(hWoV&r~(~dJu-P>?>W_*qL7`da(4C(22
_;l)*&12HQ{&xw3u%S<i%bNJ-zD^4+ER3n6yg40Wu0+#MAKYf*B*RNDfbUY@)5t@xgJy|DLG8IW%_&_Y9ud;^w}6sMRsvd1KrPFLq7T5mOOHG7Z(V*28IN5D3!|2`_QXg0N>F~jTY;9<
7yo;9uzF7&4Wq2((x_M3_N0!9I2xQ!MvII)0985GQ<0Nrwq(76G;nALt?loQ_H;!k6783Sf$*+Z1rDfXVQ0X!5gl641M5qe*s(12Yb)`SfSnH&tXhs4UhfXm)(dsB3q}}ru&?DKjoBIm
4$Sa5fga+2;@xV7nyW#9{MsV`Xe>u8pV6=7Gfm}^Q6C0^f#Y_DU^C~+i?+e5QOe@hOl7ciGOLr&;TJipW*cqaqi-#1h=C~t4{T+xS(j|;_W^2L9I7cmQNQYMrl>74O^|#bEPQaZ>`(+-
V*HeMQ~2uNuu$Sk=FpRxeRTEfhxKE}1tdnQ!Pg6vaUtl?y;afHC}q)Zei&#*Auf{e;PBkWP0*ac4{!imMiInoB!tH$Jx*};FPV?Ph2D$pcB0y(et`^0tm#ai3+xTIT!$WdLt|TZ@r+E3
SlfFWZjD>YD_FeC%uqG>a-6Ym&;k&UfPcu;9KvZ;^iWuc?)doz;B{X4EsW^9`-(>OWWa`E5NFp#asgvpyfg;$^`GnhzSS5k5VLxxA}P!4ZD;uY+${(d=4LcN0qrH8)G18@1M<{5^k{P`
f6L=0l2S|!7DrG>7)<^KNnZ8gGIsC<XGE9?lAb-yvo$bDWbk9neHyjgqBky<-lmF?OJ%Vx7Kq<v9VDHWaSy*Ji~iK94ZKk+`djdb;27J%v3&q0%hNyP=^Rz@u^G^iZ4yQzn~sq0k517G
eBl8hfPa%>%2Ca>hc;BFyV12Z&^f2&>5%46XOg5m_H6k|r8E_#y<br#&KW3E9+Q{~Y-&z$4heU<G{7t!Llh<%_71AQB4y!k;5(5!SXcAO-R0mj^m{H4tA%vxv9lEA1Tmto@At%ux%-Yk
uFlTWL}f^e!~@bYQWo5y5LAb-Tp1372B${`11eqV<=L7X3U5nhBNHozifT-~%17(Zr|f!pnr-F)3{oe)HElRra^E>a^zu`T;Lok+Jq75kBMwa4Nw4tuWawdDh7Lm8VGPax5+yLBOl_GN
dcr!~h!ew;6f!83eBl2e70F1&LgvuC@n#>?)VqD)5dRHMGEluUfj%U6OoKh&_W=f%`Hf{a_LAj6y?yA1vfoAG%7x33Ct7$)H`dyg(bL)we>RL6wfl#Xnq+unxzN_n=6cBnu~=(9+#v+Z
q3aRJMGDe8Nt*~2h&=jaJNA!KWe4!st!!BDlj`L!9Dbt`42Rp?8X+wcUH`%(@~)?xjDSW8b9ScKY4>e}*{piS@~8+T8>Qgv$PQ%&gBd$h`_7NiK$!}S%6Auum~iC(W==#2cE2a*TzR@d
HtfXp*0YJ`7=8820cBnfHc7VbR9E7Gs0cbwIWGiym2bxSyqaYl;j=+0P8S4u#FvOCRbQ~G7qbW~biaOkax@_AC=w%F4=6dHdm{4i0psX|d5RV`>XyU)GGf{9`23yn%2Q(DjMO{N2i^rW
-m#978HuZ?S-YwT=2#s947OWVTrW>roWi}>hA6HTfaPRp^uh|$S}ZlHfJ1A18qq5B$Is87DxzxHNgaaUf`%=Uglb2lE1EsgnP?VOCkhz;9_RdKEB>6;>Kv`01(!0AQ2uwv*xBZN#P(fK
{@YGV*hc+7>g|#hFYyJr-OUJ&!zd@Kf$O^ksVMznjlk-g7Z~2UOufQM5uEw3CQ$N{`z%}q7`UuML+D=Hp&wI2CZ<AKD&QSG=GRLs-uPgy%EGC8#~Ng3P%Kh=7v^sX**l{w%t=WF?9ch?
!U2Sf3jO$Fo$O(?jS(L$shYgL6YsHW19%0EZuSMaDy<$p-LER_9%p+_UyF&`xih~hmiI1B<H9N7Z)T{R>CGs8&8&j$RMIkWrxu3{&6{mX5Q5$k(p%9;fWPFxuNcxvwc1~rqb(a45B+*~
%sj~_A$hni3{$hzF3ykK8>;}4p|B5zvpdLc;C#cU(~{S+lOpd2MBFwwy@}<JJ@wRCC+9vLcIX9|&!W^+4$7*q1X1K#BUaARbW1L#mN`w<c6=tcp#RMUR?XE*8_I`Sn6}I+D<<-23~7!o
ev(SuyAtRU>U&B&CXv+9*OeRV9{wef-ortj_pxyhzurKZl1}QucjZvvGcVM06fjrSZ*#~&NL%ceL9>yP=hj&TTdEOoqM^H4g3vM8s9v$PhS86`1-2<DtK4{eWA8_FG^UTNyz(d!86xR<
Eo?FpZ;@BL*dpR?&0<s8W`=}U4fV)CZf{CU0z@;av#2Tu<F9p5!bQc}+~p;td-tpr?R)*7aNLW!rQE8uskSO&F`;vku=JhRo5e6*PBo0b+c&E}INNwuT;y<0xD+5cQ-(PBf3etq!kzol
{>~`9Gxpb9YNTdr-Zbg*FvADWb1Gk@95azT%sgUf7%xyLGQc1!0=lHIQ4jpT<;|G}zpO99*E)$jWv?$~7)RVlL(?&ffM<Z$Y#VRJr?m=-hJh!|PEOi$VTr(QxA;zp_x_syAVV<&4t#jx
Bwg42-G((Vu5Q{0_n2MQhaYBd0ofTRV+YOcU|(7+qXU@FK%Us2TD(j^lIpVf&=tqNS<z7T7~ASNJ2|yeh<msxte3^%FCx&H9HME~ZirHzTEHF~X02_V*8@y4`@?H_OUQ)_9(m%e9w4O<
%9$k~q}~`>c9kxtonV2+XDe!(U*+NA#`qzyMfv15H9(5NMGm3?@FZ17mVRz(=c`FLna{Ji$GwK{a{t~}GlP7|?Q&cub?O@85y=_A7BrRP{K9IT<l@bw9H1Ynek?sz2_PLIemTXz>(?Np
SS{dybUfj$yDMF+9<o>1@zx9Hpn0{qB--3$EZ_4QZ`M7LhU6r+Qn;`MgoY_$hZ#G;%O&Rl1kE5tAW%mYQRQCciEqW#!ATJnQg!7NZjw2AhU@nE(fml2@mP+XTF~S+ZVbeU%vor#*?YZR
OC9O(U@`g?0sN7f#6)G7SX<aB*56;`YZ2Y{IG{wNJ+N0?JC3)@TSnkM4W>mIt^*)qj8vg<F+(tTToL<jXGTv*a!)w>HcSWIXsMtmW=?6mmOhBkyMs^4p#Yei@KOL(yn`Ff{&n0OVBSCQ
$n`>WJzitu@T*9sWT1uk>Xs1$6DP?KLEEK{&oI4k?NK?V`^n=+urjvP%f^ZS>1Se%u;7YwtD%=O&x^eF;&#f$gc9`fhgmb7*j`?z#bQ0+9ND%*#$3%Z&N57wF-JVb^)%+G1c6NyBvu?y
%wjytfS7FIXU1pr?WuW>eIC|xHy$horQfnVQp-}&+{K`9@)3L7hbh2SUaE!(;DFY%J$Zn1%qJRM^jB}sxD#!sDk&hs;q=Eu`}%y>iXN5;rxKm_rM>e+ze$^}tSmUUvL5lga<n3P9cRP>
L#~*Ko$@6y{^v4LNDj72T^%2QeZ|()Rbsnqa9<R*{1^KWl9!$aE8WH=T4K&%Hp3jrn-oefG(Y0q-HDp)d}x<8vf1z?wZ>wO;YbCId^a_%c}wwMAd(#;_?Q%(F?G2UUxk1*)s6brUpZiB
Lm<a}HVdvz$89?pT=tuqlLN^oa&!y&b4bt?6ELnEi|AYis8e<HxJv=`PB%%oHkKPmeSC;KG_Rs`k-XE-M;amsul*K5aK0>*==N2uTu9A?|AcG1*pKb<tX{Kvj(u9LqBz@UbrO|AIf>9Q
KS65QyKJOsP}b6Z<$Xk4FaCT;B%2-2M|Tm%G;@2`f)<EX)qccq&t9c_^jPTTSU-cNyw<s%Hb|A>`JAql;Mg}RF>Rai>?dgu<X(x+SusRu`s63dYDo?^Ev-9eH!QL?w(f4_D1s=#>&%|g
vRVn_3M~2AZTYYPLP*@(*am+cf)vYL*qj4(W3V5u<bKv(hz_D*^$_ig;JY%%3no2#q<Nb*JPppSTP?dZ?3p^<T2#fb5H)zi3`I>MjVFX?N$j;<&7QIxOw@cDZ?-*K%4X9fkEY<;a-y^t
&@ErLM-ILb@@Cai;;A!;(FstNW2U8Md97T`IfDrN)r9aWd+ZPswr=4dxHqzI|4l%gfg0egvNAPfFf>NS9T6^hvr>^Cu07%0U49WxUhAdjB381#^`{r4UXw7c-I85|QOoI<k&#R7%(o8J
_FJ^Q3=>$FI9RIE8afMh9SH5IR7^JZLPb+=ytjbPvbHktYo*C)pzM8b@EY3=wh~tk#~kYO#S;bk`+EFG1{1DrxHD|Xvd|^bf-3SIzFXyWNpMOQNt)<&7*&R(Me0hU!qG2jg*G!YRjIGZ
+iWf*++_^9Hu~fP<>bi2t^@|j1(ET&l<4Eu+gd2$Fa=6K^V`oB=EQ$W1z+<Xn8?>5m%kc%vCF74PFhR9;?2gdHB;7!a+C_{d?c}EVk>Q)$6|?c-oLr_>)QYB<<iOS){zys0J8ogcODAi
y57Gqq(*%SwQP_ohRwPxeIIJWi{@-iuXZjyRdDR%NDUgPg0r}TjR-)O_%T*XoeX-S%}9XSIgn}{qS5ZI5(?`T;gEiQjvjc}bmkxv0oH*=?IL*gK{O_mYz@UhY#hp+2=V_z(<s(n9bh0q
k5Q3!An#o|p!11lf0>(A$xmlq(FmcbNwc%sGvnHs-B$_zN?VTW{}yfI3K@M9$@?U&q-S_N74Xu2ZY*Q{+@oxq*Eah$Q%G^FpHJ?ww^bAz|4OsTDlGwfPI<$qnA{=6H*I{m`n%~Yl~fnV
=}Oa#_;chuDg914U(58*TXpet3-`fdNzR0{agT5|%oyZLpcqVvzA<G>eLqec3#Y?X|Mf`(R1H+{>az?=WL?l&<U^F|IX7fjQlTHMUO7bqoR+M#<hn4y+&0VTpUV+9;_abcwkxd{`(^lh
l29f3*2_;<xf+mjf1G_z?${;4HEZSb3=JtJLEi$ZvYTEvG{d7c9@WKN24%YCzd84%qwgM65jS>eHQp};L)Rvh-R5P8VGn12WIQQvzV%dDSm@I*PZJSQ5DF;Cx!68|a<@>qGpIoAjkLGj
by2H-X4}ZqP;7f{x$ij{HIU;F^Rxv_ir&k13iww#PQcl5`ytpE8d?O%Bi%B4`wUUcX#$2kuuto#$`8_7!579lK%I(XnL!G<2^iz<TGv9&%FsFgKM2mG$R#65J1w1hbnBceCX4<GsKrD!
?soH@>8&0F@1DdP3rugxQkiCRwkD#?v`<;F6kkeDIk1VgR&$lUBXv`@|LzCeD7cWVS=853Jv)lvIr{<=qMU#{wJ6|<C({2i581EJOj2&zre{jCDmWh%7uS$RS5Eudi76&R<af|t2w)U}
fB?slO=?DKBz60!<smd@gEiDg1~Qo$`JKxD+3)sp3_{pXR;g^sCjA1$HQ>}5J0Nkz)Kvg<b3B<Z&tb$loU`5Y&m!9@HS?`=Cy-MRbx8e)S+AE-FKf96i#rMnDO`s)p%317jh!bRyl77*
u5a(Jy_gGmO~mUCBljq<6sEaJ)EJ!FU+<mMP9Ioi`yD(5B;7<v-Kd>yJ36?g7O~{M5QC#<lq5DkxqI5w9{AZ|Ks9O@XJZ;M)b{Ej$XnDpdn9gyC+e0o_%c*TS?=vd%PU!0Pu`km`w9Ok
(KkkkrhMt?Q8YmTN3Es#(Q@jSQ&^B>hr$&c@?N*u<pCE@R9qz?LxM2-zK2e0Kl<uJQGj+)Z=%%66F!UA7c8fX{}HV6Sj<s{>C^1p4BW~S6?#&pdCT2(T^Rn;&KOAg&y4<JNa8VU?_mDt
Ao$`;j~NqQ3C!~fAJtf+{e+>^0UO^g`(|RoUwtm#&&q{)19PvLUEr#t*#w9s<7xXhKT8`{%D0wBknxh2Bc1zya!3bx+_$T?1A0wW>KI*C&DV~G=#JT7PF(&hvBk@KEcf?|XCtw)5>VH=
XTL}%u~Am~H`5<+XfS<zp4o=yB-s;>Ca3R2z4TLfnU!C#Ifn49Y+4qli0pw#2h80r@8_g$jm(g36jJP|L3Mr|bh`FaE?TTyjh_?<S~?|IYdlMac$IV$`heOcpy!ghb53!Gy=Uq@aGWT9
r6w2JRe3byBHfNV(qj3GXSCySCz~v~DVHLdGW~c&FM%-;bW|tBYo>%i`c=!E3=D#9)OrgZ$9n?6Hd$d*mNje`stkkbH>w(-{PhJdK_zSh5jffsSjju4RYp{gE^)G!AX4a0xJS92x^t*Q
Nz_q&`pVEx`upS1sekp%JfukfD#HHK@kIk2?q{N0TLjxrovUq^0A*s5Qh=2jw%j3G6qT_q7eu=pg^+#w7RgPQJxagLe~GrvHH6-LZ0xr-R0bQpn!R%pdE(hj<AT~Y%%?yIGbn~AJ{|AC
FB~TrLt31u;nBN;VH=}v*(r!u0D8tKE2OLrL4-JHW|2HxT{t<TW*%vS0^X@Y8*zMAu6@~A3A#{uc71w(a<)2{GyB6UDrpkmR~N$ji6oYFP~LX-U_<(}VgPG}U}U~s0Uy>q1u(}yBK3a7
Z?;*^p!DL7vPh!5T8_!u+PS2XyQYUG){&fUofS;3un**lit!RaR=9!k1YI{{WMlI2Gm}F}6Q@d-fI!T%RhvHD^#LMiA(nH5X@J)MGCmzCq+k`dtn*2?fd1*-hGqdhlj(HWWZzj77w!5h
cLtgHsw-h2s9FkSBN@(W)xiUG6q<k{UQ*c*bF5{JnpyW0WlRg-`P$D$7zc1jAukY6&^@;@)5Ja6$fQ^y$p|@wA=9Sz?@8WO?{ExbK>llFl&~iIhZ2ZLcG>iuPZle{mxvcb2%c$$J6UHH
S|PPaYk)d%C&sS?rs(;D0x(&kU8;AkNuhC(W5V@8CuNohm|p=Im81d_=kGw%+@SWoN@EvUcOkWh)CvVVz7g}KjWsiA5C{wcK;C-(dknI*XN_fHiNN84)7+(*ew#yO9Gp6a_fdq7*IznU
0ifz@{B-Vmn-(;D_I3h~?a^QHLyH9wgGc??>qsEszEHy*6sLCj!b@z_HPmToURlh#$~}r9Ze!UJvEd#DB0iPD$AISz*d&!b?Q`kDTDh=}{xoZ^0E<D&15&WNChjVL`5V*frI*W5ZtBt!
(r&PAqhFX{A0wl%CEhokM-yEL<*I+yRmapaY~rN6yQk2*a0$ED0iTOklo;nk>aYm9ctM<UX$)taXjxIJRe`Wl0ii#6^&G{fM<ymbhg+~?{DE3#D~qr{onAqVp_dwz8OE^QVzQBD>fRc?
W`!)%Q_xjDk&%I!pfv6aQiOrz{j_=7^2?Xy#@EHAGPDjWSaF32Jah!O2R!GQ{^L`o(X>&ECNL-AN34%sau%p+^#y$;<3-~-0Ow%Uz;wAo@6_z9nge|{*pgt{u-QQYGmf<5QoM7#MvLHx
OE)h=v?|}%ipgQs-krMzWMqMb38g7^j2eQyemt2ImjfA(yv;y24INt-&g)B^owkGTu$Mar-cDJBQq?PRp*Nr#El90=6{Q1MFdVr3wa-^aq&Q@cC6|wSPFHRC&~b!7w^l8Ax<T2g-oJvN
8iosV0};zAX~R2@knUdjUB5S@6Iieiyimz8vL}VT=k24P^*;A$>f@5B*6sC=xei@4bbqK=u1$tT<~+1QzL%9gAHqi5pa<F9>Wz)edslLw*z0s(rqx~ZdC9!2a{YgtZdwLpvbzpiU@haf
J6MdwzD1ZC>ez{ok)fF1f2)x^0@=N3QXsrfc?A08VOX7_p=8Qje&QAFV`?T*_5%Q4L_9qDQ(F{k(ExMLXpv_?Za70y{*p=hqbxoFKgsLlvddF_MA_G(<-Uz@k5jQ`J2^`X8${mZkCR8>
ISYd%>FTkY1#*M?BI4O5CpK0q7RQqQ$Vi(Y=l^*D0gezQiSGOR83Cls5fwGAUbzbAjgx1`-tApWbAz9jW&D^N(X7$UT_xVO--BipqhQpwUdmJ^TZV_-TcQ>{g#0uQwy|9)-qyvlG(!EF
;wI7s5aqmGe?7|?N?JewowtP%P9{a#p7}Tf+l-_$&AOxA{l4&@_dGXI3vte_nXPJOl{nEGYd={3LKLDk7nLlV@h}Dvi=xz@sKE>VVtj|AY=omfX+Fi_df>uvDKRej#2h7UyJKe9N`R&P
1~@5kSxU2ePMJIjFlEmIuZ=4lD3La12d;rw>y7l8Vaq~KWn*byHZ?dvt*Meh;M1_TbK%G&iD)6vO$yOzFifUE_yQKBR;$4}&+z-Qdlh=v3*Md&nKXrBDJ;W3U#6q1gEpYgQX-d3lxMI+
KpMSJTee85D-m^lj(wQMBVO`qoVHF=454M7^)Q6^C2c7%^wgCE@&@%1Gt>&hME&sHd=1!$r7gjnmrvnlq(Q4p--}C?N`5L-s}Sy``yde~X@6_QR}nA%64slJQf#ncTnMkH*b})FkP<CQ
k|8{Ljp9?G{O^}<8SMx`d<-X8x)1rSs2Ia|icMWUV>8czCBC!lZ<XgDCL*upx7(t}GKrEh^lKgNFZxg?ZGr&y5Wgn~tcTf&P1fk2ZVQ_TKd#2*HW1WWF1JfuAHQ((Kn_qu?VrYaIRx!y
WVq*qsux-q$Qt$svBTik(5J)g1K)ppjZIj5!8`u=P5sHKCoYnv7HD6{iMiPp@P_*jZkng#vfx7->fBb;PG*Rh+FqJ+nIf`{nH1FD6pAv>Lj#$T!zJKb^WY(Kz=413L90;CVXqw#WLj8Q
P23Kar{VN>($VM--INNw6E}gFNJFM!lEZ>?DSn#Q7X9K<zAmwPaIwJ(q>@Dp{5wk;RONG-GVb$BX)m}EGXA~12ftQ$Il$i9?_6g2#CM9YhTud9fuP)&a!yu!@%B~7-Nt{kKnzIOwmFNe
8SJi|G4^PsAkNvW$SrtJTVW?3dCnv&9QjfS?6Bh~tNTJu&WF9jld%PWkOmGH#2N0$B|muA0+9WA6#(xpw~}JU9F{rz8|%eLP2}Wq5N97YL(y4NoVE%^Z;;+z1*59TnOy_=Y~nR9dQ$fu
Ss|YQVh%F0MHpY>{6f%6r7Pd#-d$8{kB5babLY<ELar_@9Yxw~C7+GP7zLoomgm&DUJHo8{#Tq2E6M~cGhG}At`t>P{#-ib_LwT$ZoZQjsfX@n)1GXlZZ?z>bKOUo{bOV04TKW!8MhB!
o9pL-gA~m%)#;$%VzGDJzKhrO5hZ{YV_>P_BlgWYZs^kORlFW*xIZKK>L})pkYU49Gg)uka<f%I0sHX>wK-bjfecvW%DBrKz~>-i?R>GPV+&YB*n@4AM+iZ#EJAG;+YwAeeq9hdzr369
6o~Z-WpK;0`1ig?c`7nlZL6UTZ4k%F>+E1gk+&?i4@)CflyXjp&3a8Hf4VMKx5#cFP$vYeQ(t_K{@ET>q-4hI+sX>p{c$e%X&}}oVSypHw<Q<>c4lP4bbr6eRsbB=;7RM~>lsO-pcl5<
O%e6&@cQ=%(>kI6fMLBuetcnD?<~A;0F%gr`uEc?{-cAi2`D+c!el(?b68gnf6{STa;!cNupnHd29S!<QO=Uz*qtE!8m@nLYStUr;+V-=2klBNkqvZH|3{K%nzBiWs)qcyq%p4u&S&Hi
*;5|Z&!+O~`+W74joVdCs|(h*<Va)jX-Q0Jjfjo2KN=r6tQ;1Z4@PR;pD`RSb=Sy*>_fQNgp3IVIjd~^n|7eI$r@ASw}awn6|S5C?*956Ic_s3iE?=1Ns)z&@bqW=I77U`!8AuVDiWSy
M7e;y4)1>LwAR$xVb`Ir1KI%KoQHNST>m>yo0|A5)9ntp^HuET1yYw(qNr|j7EYHsDPEvPQ9Xr%zyGG@683$<51)C2x=dx>Up&i9G3j=D>;>WSPWh;GQ%YcqsiMKNagD|{$>L-!XK^KU
mJ6}aJDP;vz&^sS*xOo8VpH%|5N2h_wdq`VF2`Z4CJ-T}qK{~KHb+w9X{?_{$|fpa@jmGfk9P3`*!;yU2jGNWk@jR8M!Yr$`0{JI5*6APz|0_z^^(3j^MZ9uZ!%Ly+^f3d?#-z={5RX>
n`k)0FC?+vQ$PYl5y7YK#Nolj>}&&yBrN#?dQrAS4b!10A3VTY&=>~*c7_~$xnq+VWd^voQ#*`022S&k>`i@yTd!DqPbzQ%5}XpMiYMftV~-K~zNHbYV&S+yzII-Nwk!URaU}VU0uBK5
ne@F36~>IM>XqbHN=;+Sv8-v#K7%XxmA@{?<3wJg@!Hn2WsE>Hm~@EVcl-R{T6MxK+C*}rS(qD2jJovs&rl&ZT7V=k4MxnxQ#0&m{+18qr4dYi<WxW&z&U<2wuTsz{LDTq?aH<}{eKa1
QqR@@+ilW-0e?0u6*%namq*d&{g1aLx+Cdi&D&)f4Ur0`?_bx&l}lP1wiXn9a)!2qScG7yfx*c^{_121yR1Kd_bYImswViA-RGdI#}Ok^g9bJzSe5-38xU6LjbRx2-G$l!pHkxR^1X5x
gq_+4vP?Iu<kS*+cMan=d_v701Y8?#7bbc0dJHU;>J#I&`1TNKVp?f^!x2(EI??yEKMD!~QvChtWne(3{vY2vlXe1&7ES%-Mfc0%vC8zdqvuI7vG2jFrR>xkZOpttxy1E^NQQ(ifN9jG
|DwbW7$7ZCf|DE0!wKR%Mjg6{Yz^~r#cp5JPM9k4Y_@T<uhp<$8_#qRUXNqRIfQ=wiOaFwL_;P&GLypc7#q(1ma~+>>yXmmITcdOPrE`XWV1YUgGC(XV=k3h!FuE2A7*DWnV8n~IyWul
{fl-b7toEJOG=ZZFuha6hN_Pf&hco;>!@3IE;U2aQ%(1bUOohfzqMbWkL*b_FllpRQAI5GaOZ6}F31@$Ij=7pOnWMy%v3Oir|ybhaqEk9U!-5dJL8v{b!l@dz_O$xx{v!ND47=mfi^#t
Jt9Ip)E%?xnGVmxU;E(g#jT)q6WM<j1@H!}@`UR(GUC9st#Mt=Kw>4p;T1RSg>>>T;+=xtl#Ud@_V!z}>W=qH2E#~eVon1_uN@B>x7V6LpFc{^JQYSk8_G2u+T0u|0(MLcA3hZnRVk8<
Ta*PY;T&_4w}~f|Z9a!9hEtIM3`5|P`EC`R<geTRc41p(+B0^PW=)PBD<^WO^HezfAPif1vZ@xU+-&?cj1QkL`eQ5tPKK`rq1TQ^IM}Q2=92V>N)M<5I0ZVRB@1VL5XjWn^4arPtJ71t
|7lnBgZG-}ib_*yQd8p0%;Sp8zC3%*VP}5*6{pltD?O|+w9u7hOKAra8>^IA*{dJ%&05PO2o`$-T6f7DKIp4{sH3j8gAD2jyVZ#fEvax|Fz&MP6+&NeSaxgfjPzPdApi|q;XT1f0_LU*
0oBDN+k^StM8<_7enXo|&i-lyl>=NK<lTc73M5&5VnRpuf7{p<&n{A$6i>Z(7w<loBSfND?Ns1fP;4pMEpQMDU?@6}$(`*t?~Y!g^RKw~G&Zk<zV<%$W5eRO_S}MNF<*hKie57mye@Z2
)I&TLsu!RhB8_)+Bg#UM@myw7|0AuDNhk(7>QT3F^I)(J#IUvM8!?7T_ey@QEN4dotUk<4+@}GN#Cxlg17|r9vu<w;SgxO6DRz(Y_wx0{!eewOK=gp8nf&w5UxVj$Zz6`3tw8rb2@8`q
))x`+;`n{s^jDQ#&;-!+?Us@~q!0=@)kVm(Gvn(RiqL3T@G-U>ik~aQ2C@imv5{}HqZ!-wlyFO%gh=S23o7;Bk#f|x+=&Edz_<qdgNx%%m4*CG!%DE)$OPel!66QxP8_OR&)n0xW`P$L
dlP$kRijpT(}hD<MtUZ<VKFK570}+rGTWv`dVD}Hr_=@)3F{a%pNLpH8Vn!)HI2;vboOX+T8(HNQn&C^sU`8C3auW1)Pf6iMaJk;q^Vc)Bw_B-sH7L5=b<u0=pjBgOEdi<A8E&I&u5H6
3Bt7Ehy8^V0A1=fj>~<}<g)+m|2{v;12mXJ@Q&$QvNs(TJMLPEAg-28XI6TR73sP>>B;&FaqCurq#m2RtRF6J&6?CuwK_t^zNOgbR2Kpk&!<YsDzCbOAJl8ItS|7-{6M1m-eou1eqO(h
n;qT~F)@F(+s3O^xF2n?8AR$VK7&i}D?*;KoVL&C<QHs}tE<Y2uqyi~o7HiQd1=@PsZy)cpu8SB9j9AMv;+d{OpJNAoFz=^XSKI!E|b)~s#=T_;7+%}OvpAuQZQ9Tv=gTb$t($5-CJ!!
Pc7o0-<Z3B0jquAaV5y{q(I!`&=?X&qQLs9Q3da4z1@70{1<SAolRnT4__`|C6JuIp!#Vz?m7~0uYldP%N7a1#4FIX-vx@N(F-cx({>q-ZI|6Y@zJ%=CLdABGbJ9JMF=RfMXc``$s`>t
K`)eo5G5K8ZgH_p^w~|F;0biJF8)Oq^SyUo&pcoTjhUrIV*HKyaCE?g7rXTfYu*685bb0g4Es*5EYrM^T~#NV`;CH~40g9^{SyvmSS;Q0tZEw-7>vV|4#d^=V>#!l>ZxP4pU5}T-#Yp8
!af@x)7Z5#$6sIzeseMLYn_-H0KrU5_OQkx`U=bF<#Lqo;+3Oy)TlwMG!t!XUBAGXn!!{rVuj>q;^)1z$mY%QMf2aX!_&J|%M{nVDj0IGDtD0A-0y|W*G`e*2Y$QmspkBU3J?l`-c@Ro
a@qk@6R@4oxj2VVAl;wMO!a2s7U6IaQf4F5BD@FE2}^3rBOf0XV)Kx5-Ubl}04Ckv_g`f^=R4EEQ*<iqt`xfM`$=KoF^|A~<ke-PpW!ejv1~5o`lF=J85bC7-;h-_u07YTAJU_yduVUy
>}JwPV4ENCZ2Ii{j*o?7$6sh7*W6;n^`XI-?S6}hE&Jp%Cys^4!<)vaDV>41oiuNYqRempBVreZ>2|F_A)SilrWZ~4m%xqZ6O}Av9IMzDFWY%Jt)MG!S%Ma5py~c2l+V{~xC}?se6^Ly
h>m2OS}Zl%vp{C!9qr5;oUa+eAVLJ1%hAg%T4tE658sw*qk*ZM!50wne@;^J<Hatwo70t;^H>0}F%$u5=W-h!Vr*XyIGJD)PujgQaX&01YQC{{>2F4sM*ALz(^q!S&5zH`fgtF_QwC<z
8%TaXoS<<JE3$D!PyON}{-(6fw-@Wh_D4gn$7IEFZiW-B0t6Bs6>sUOIi^+&GTc}a?j+t5wZ%C;K35s8cFIW{BW-B{h2$G3ye5MulzM}ZzUrduK_o{#Q+|(79`K`|wOVe&$?@$VDjjuu
ojKLH@$oqjmfK|UCFN2p0S69h+{eS|JEq6<aV=e)K`^xXAPD0F86R=;vB|}`h0B97T<^)JD%lC&eF{5MnpnD}ga?$8uJ9{H9)*)E-V<?9e#SVcP$0iw9$wt5UHt12KAi-rd>ej+e!G62
=-H?4QL<NfTd)@<@r<Y(f#GI@JP$bW?@cRhwX4SrHoB-_+j18zz3i!3HFTX|Tlt1HWmBu)Df}I??$gT07EadA=-N<F1S^Eger@6)P-f4UflCS2J;Yn!-JA2v<vyCSkY36#zp|11K32J5
#grqn3qL=>Fw-8|<$GWmaCeVsAEJwD{q`u|G;;Z7!{7yr_IDTk+=z~qLtF?|;ZaARiNzHsOQCTJyfJyDK_M>_bLC?;n@7QRlA<rhWL8EjWEv{Hk0Ou(b@90-nu1Se1j@#Gy)?4D4SI;9
3M*Ft$pSKK<9CS%WQ6V1iV4A~%5G%}h4;SV%J-;fUBHWbrcNegOJ%|D4oXn^YlVw(fRl&F-TIe=n04USQC?7ZDbeJ6o>I4VN%hH}Xe%&T$U~hHN{~L15>0%p4_zKD$-qnqh2gL%EU2!F
)hQm<)TO)!N%zPTNnv(5%H@n{)4d8vrf%r~lNUe=I2;^gFON)hA~mF=&M9<}o4TRt)K7uwVp#YG`6^sXJWamZ<t^-749L)mqTm=)Yrg7`snv^Lj6`mugRp?5(y3Itwj~Ohg65K~>Yp+~
ax25!y%J$1W3XBDZiC(5q(c0L?#@~v^b6;4mUh+i#)Z7h;Np@qdHYeq>yN9a<X)LKQRknEHH|u}1?OIH7?qI=`RF=OY-a2weohXKUElsoe+p(Z)kZFHpjM=?^If^C@7zqQ)c;AUL3y1M
^1BO>^u^3M2|3saGrYUVYyq<$_Uxvu5m+}+kdiFb-18-~%k0ol)A!|e1IR@nyEKzPe|SI-0?`H5yQw(VD{&XFZ}L}-LPk~I>y^d^Cp=uQ1Z(UZ7cw*q<aHQVw*mAH0qKls>h8S%oe2Uh
T~x<b8}n8w&Ormw4nBalwG|nUw4o$SCEMm6Z^il)LVDuTX<L6>_Op7=E?L~B6@)q2!6RhG_b_v_htFoxo##|LI$K$R33GLegu(8dc5jS=33jtn{#XX^t5*sEsor(67a?}({P>@Ev1I&H
BtfVYVSY(4;DcQ*U}eo33>|oNml2m5rmV$p+{D`vV$W`Poj&P45JS9thaZgVlhIPVpV}p^-zo+z42W9&l_S{=AOPRmwbws<)U3?jLN({6-lNyEM<NSy3>M@aq-^+~yv=vBFLh$oDcB*1
#k&{nKcs>QYu?vcWtIzWaEQIY@MBq9%yX_yqFJ0l9DmsjGCp#{P%Eruy+Ow?B6;X0C`0U>cBJJX-FQzq6q&qnlAcDjA<a_ED=$KdbZ?jRHx_G@>@W!Oed|s7-f65(UlEL<L2F{2J={F=
J^SY`?g|;U0?HgvS6v0-i`1XgXk*pUat9V=!W8awXv>fH2MLul1tBbb36yEl#`n7CLF+duANJ^&8;54Lr4g`=I9xc7Squ@a-q45E>0EPJI0K370uV(2>T;?r@D4!dL>4vIL9b)dl+tcn
=yn?w=|NCyo<pEQZwQONH_nKst?$R=HJGUm!W{{gsR4uY=1i^v(kX+}PxY(M?f&V&+6?T=LB58&uH{u`hQEKb7~p3>D3LIK{OUs%{UHqV*&kAoU!7ve!dn<m+r1?+RFS&O3o8u?S1~;0
OB{@op~X#rN0G1Iyp|<$8O_TW4D0mlc2_s<Pa=dr0q`{Rt@fg1m=)_$_3&M`svE+HD5KC+ma#TE>*V1A8T&mz3&zZ4VoYeAX<Z~b&q4OQmxtE<dI!WQm>0|E?)2mwB$>#QNNNvN_JB~k
i!@1KYX9XMAtukwO*vi?wgyn5BgGWkdq~V}2HOnB)`=-?22a}?sfNX$BF*60FPGQd%ZBNOFK{W4!symoYwm1<C>-uWl>5K>1KPWK0nn8Y=BC=|KjtBCbN$|96DDH)DKgGIrT%7|A(L4J
O@-n{*A*p{PaXqc8x;LEYkUd}WS2o#2Po}#(mr}`Jy`tg^ozCyOLnc@S$oVqVYSiz%c=(1>YN(K_aUr|Eq%_=aO~&IscB6W#KKWwUY&n$KRYG}^}D=t?5V{BTG=1OxSg?>^6r|Qn6VIt
Bt7D+2Jo-W*=&)86PnlIJW<9AIr6hpo-Dlfv}3xfg89mG8->-=cW&D`OwxOiw1uzY^UON|-FpPukT|hm{!U0X%b9bmF|!>82iLKP;S==<PnFlX)%sQlUz(@Mhf0xX8BhEKNcqL;3kS^`
>Alg!$C$t!f2oc+PtAj_5Ob$55L&k6;p=`dzP6a3_o5d$kk#$v>0rI3&H@=*BOLzMy<*HU-J9$=3I_?0N?%URh9@E2-*g`r1hu-~As^hYviWiijV&PFXPrz6LQwkzKFxcbFhXuvL7caj
%aRCGM$`{YWF-Osy;Q4oS9<~;*$!dHThPwGqtJLA9+LnO(^ps4gR>$ekR0_ZY``9ttMZeO<IQSvxhAsvXf)K7xJUHGmmWxE&Dt0UBL&Dg42?<sQI9hF9F(UBm;TsYF{(_wgq1*3IMw6u
QiPXvj@tsy0@s~rurWUSFlHMPf~f<ZqqeVFx?<&TTIk|~>Bu<N2fI)X@Iwmn`Xs@Vz%^{EO99V|Fq7QlOfU?@lW544NVihXTQDK&U^oWvOgDqqN-YC(E$7gw50&3AqD<=FG{w%XA(kpz
5nJFh+q~g-GZwx$&=@A-R=o*`4?-JI0%T(@!JS*AFlE9{#nPfOG`xh0N={~r9kBkE7j#}m&W*ZEsnJ$g&y$HQ0=`}eE5_{?RZC0iRGs)fy(={j9&6{A%a8`7Q6FyGpGQWNM3~t;^ZXC-
|IBj80}K`fqTLb$pzJ;N)8y=1_mxRo2L3%;|2{U3xek3BOBT;ueJX-6MUAYDpUJq4iXn6_aPo}mPC0C?kc(Wfucmpmw2;LXcN`xLv>?-&Q5>lW@E4>}PC|N--{2P!gB5W51sSB7_e=<>
_6HhpVvd-_B?R-D<rY#NyyXX!Cwyp62g7z7y&{PBY@K^)@PQ-igYsfpGa{7P^nx^HR@lO%r@fQOhCqb%K9^JOgs@Bo^Lz=u>+Qje>`UHdqm+oGc&!f$!~B?um;*$OCI`nNX%}t-5z@O@
iwX+-S<`TGNZe5|4(*rX(z{=ZiFk3UcKxs!NmXJxqy#QYqw%VVS_5IJ+S!gxg3B`{*}_HXu1kW7KLzG4Q2JQ~PNk>vW5gA%Rs*|zCk_2X{E-Nbt`{K|@b~-%dsrR5mxDGT#)J-NEJY+M
cw1Nc5XJ&Dj(>8H^EZLo>#nT=4DvMpH(E;pVr#~feNq<?lk}o^&{|S%5XT@;Miz#`a2Zg*N#eJmUtB{wwXGplRoQgm4G6bK5B$e15eIW!TVOS-*Op!<_qg1Y8xVQ8@P=k89>IZ?%2}dR
FFETK%4g3LFBh6wX*bxnM07$O?0&V}F-#UoG`6Q=bX6rGFd&1%bv6&t&fr&p76*6mJk4W72I>4Rw~wUUu0b$PO{whe#G+OqKJ`YiC|rMb#Lqq{OoNxTz#PZKk3R`t<~Hh=(itagte=Wo
^d-rrx9PSkV1J=Q6QDt#Fz4YK_Bw?VftAG;1O0oZqvcb%;b&d)s4N=9-AxE?PIM^v>RJO%S8A%yfiCLFG7Tkhy|)$0qceblB9q`GSV7uzQ~Q;5{phNu$zH9CaLUe%ROPIluhwcpgXb!7
Q2TJwy^@6n47lr_2`>8E;2B!1#$b-XCX`DKi%D4z{~CQD*}tgBeDiV2>Y7ZzN&|LMO#;$Fw57AH2We6|RZ*K=nt9VWn5qR-<PYLO2^!Zw_uPeMUte8c7IIID4OB4hNg_c)F9tmS{X9C6
jHv?)bd*@F&kx0+fAtCxIx)}S)R}Aqkpx|b?|M-A%g1P0eEptmR6PaBon?m<7%%~pj`~n1lO}eugYyNg`TD#pRB>`qf#W!r_v32?2p%#FJ_=H?vgYK47Qa2yJ*$0jp%Ah1YB8Hf2}0>A
;Le3a`TL>J3EEjG0h3C|R%FP7+Rnek)rQbRZ#eG>QI2ks#+m{B`LPmPA2U+8lFm0fO(bQ!yu(uRZXvUY$z7;sY|XkatC3%;pw>+F=dvpUcmbFc<6O*fe~H1z+cw#09d5_lbPe}2Cc9`y
6z*VsGHXB6h){%NZI!Pc^VXXSkr2)|BGgZ{zT<y`lc8_!hn!nW-%3u<2*cve(6PDEy4BBjMQz57IgR|#6(8QJ<V9|ygVs&Vm2mswqp9kSX2xW6Q~RV70ij>&k!O^7z59hu^~8SnQ!-ly
7|g3-F81&RK&Wkv#AC_%Ij1o;2K+g6-aLakAk2rA-iOFpRHj{yS6TP~{hR9B5eF-dai{d^XAa)<(p02mK32J@%%hbd5#%B;{Mmtu$j9`7LlZFsCos>FphfW8HP1!Ple;UqKARKEHv-0|
m~H>xBbC4liMrSnc@2K|zHuCfU8$gfuAc0Pd4%+A8s!u5(<*Yu&~v)Ce|uzCtc9~3f^qo&WIy~>lH71_-2Jtf`W{Gg4pJI}B13NlN%4?QdzvWO@YJ{{wKXWK!sjC(*cWGw>)rgqH2gfH
zhnJ$!s?PU6E$dS2cnhoFL<6Mi2rS?fg5D5j0{jW#RTvJg2(_(YDWB+L^o*KwXSp_T99XsIkhXxZ+S0Ym9c~>vNt3W$Pguz6t%Lan$U-?=!?2<MZ^xXiH^oHy-V263rKbSD_Xt12?Xme
>TJaW+cffq&n~i#-4wDAk4wKI92p(O!S`rtL<*@s^yM3f+d?M<@EaZn&DYANnC4gh_8ag*=PU$wiwUo%TZeOEQDEO-&uzA4p5&Nc#FY)f*8Wugds7Ku>3QAQp$w0Lr5a}{XqSGNN`>ol
sjZ<r&{f-Ars6muw|_0ezm#bYq@4!-7VM%lJim3P3kc;=VEX*h6j99(9ZKr^XOFKN&+9A6gLhI03^)>dXUyFBwAJ+4bi?Kns`3~q->E;^0dmbL*bdoH485qmMAUr$b~FRlkAU)Ce=Nh$
ARY+&_6ZFJvYSf}yMdF7oX}2UxwI>^0bfUJU}CE~%3aL^|No&>t-1W^GaoyMa=<NHAEstV0Y`CAbFh42#m`;K_9P8;n6(#RGCsRGO;4Oeo&I#XPm7U!ho4^d{Ta~ER2$X-ayUI0l&@aj
M#MvPkR%`Jk}uOOYz{Ch3qd5v0bGEM_AD}H)97oa@XR%%ZWwK8F;3^ntgAW9L|KW^L_;Ey%e6~+CdLZohh!galoXi0e_%sb#5x*AfEV64hq{Kr+*QYdJY+`C3<7Wpr=m)C=n>z>Tx^%&
`ON4e7*zr4=2W<gtnBqtc}9vhPpZ~0$Md0WHl(&7P`<~D5I_rP-xF2}LJ<<F=HMZEIFVnYwyRSYW(Nd5lygx-7$dISjPSRx6rU!5!6x;M@K^x0pmm^I8>JDOfmQ5_$H#rsXyrgc>!sSc
o2I&Sv*t1F2U>dxq0_6H|9X4Ey3)Xwmp~e~W{IS_A1XOfwUUt`F?hh(t>7qWOoeTgydvy=AXFMDzpzj{T>!9o@^P?Ftf(xzz^1p#!@VZv$IN(?!7VCx(}_Q~zI3CQPEA;XbBc%hXn1p9
RhONuYHPipw>=4%vp>dbQYVhf<ZOyu9@L1PSJ__nA>6kK%m`@da3AA*Sy|a0cNSGhwXUhTwu-P1CWNNCXR(tE7eDK&MxP5szea~RCfyOp*zPQ_g|6(z@7vMEt%0;;4BN$TT8A4HJPZK0
P=J*fRu(N>JTn%G=Tzw8n(c0A%g6T1;Kv7;l05_xD>Di{ei6k-8eo}<#xf2<VHlbq$e<zFwynty`>E|CjzQ-3iqPb@`b;j^m{X<L>GIO>yttc9Sr0=v`nK|r)2KCI?Gu*}Ugkp6@a%<I
%0=k4IIVc1BVrOO&VPoj59v#6%fGY}rdMr|=9~d{Ksr<%glR~XRLLlJl5>KNIMj$g7mV__g<LoO2CK_d#@Rwqo$w_FtP?F_2ksuCsyUN3#0k1#rb@RNp)ULR6Y4eIgir*M_OLA^4}SC&
WEeSWrR|9@@fh?cyq0%r!p~gvSQf&|pxBo}O<+6%2@E1`nu7*aY7rTZta8hGSSj+`2I5c4`Cs*FS&ZOxkl1{9-<HQK`nZZ7s(ok}ftYKJ<XDYd-pi(|sCfHqHwRbE^r3jcamvPbk!}22
qTaAPWMra-YrijTcX3!Z8ajX_1i$(sX0*5lw3^S2{)S|GoiWdtV=7v+WXvcG7{WIbribMAp=d&jn%*<_7YNaj@ge8J$7X1@csv^t9}edQFN5K)-iv}oMxP%Gj%m~0bbLVG5>jd`*9-A{
?LaCB`hH|RV&Tg3l(+Qf4n9-1r7uL!{6ysZHTclW%oJ?fD+f0TiJE~7m!n&-vwd`@8PX3A@X@L`VuwE$*{Cp8xTSi_3`dWWV~+Ak=LN+pp?VgsW~iPj1r{&HP-3bbwoIrp)LUnR=%i;>
85d><WQv1T2_^&Kd{26yHtgGzgM%>E$wsuz+y5z?CBbZeCr-QP)M&Olow1|9jRvz!)c4R*zC8sg67Xuo-uJijKAK$FwUk<?s9<?lZ^<WGZE$&+tVxP|_SV%gen&)=Xo`j=e0XWM8W>^>
Y{eAI)ZLQGM`CmOU75BJRMZv1DpGnfU;Ov^ZY?eAXW4JeZKZ|=7wC=Av1y_~?8ThaDztNrnrf5rXxK;|skCE4T?OHxN&pGuG_*P~D&6{00Q&^UVvO2D{l1WlxbHGM<t7a`T-RIh#Ndsi
x`ABLgX=I~Vgke|MzJ?F|8nQg^nQ7Kl+RWeSF7ZkkKq5W>DWO6&~vVlFws1)+$XkZP<@p4?b^OuVi4>xVGF+Vw|H3rn-6H{s^eYTVjtD}HZ2J3j@|^8LH`k%Q1UV3+)oC5{+el3^0Z;W
o#3%5Ctym7?>dLpBg&}r8|*G#DvVgUz=(;AbVZ$Z+?w)roE69Ou4b}2OSEcKH^?oZ<TeoZ(|2|!;Hpv%vU*HN+13Q+nPx);CeWsShz3C%;6YvmxaNzvY{7OLfB5&w?SNwdjOM#vUd-d{
VHB2){Z1U2KLEcn=eLx0B&e#iNw?em$RUN8rRqQr;kR2;thU1P*M`fTt!rcJil+}n_BV#9<R$|9NcN2df#oR3!xg@^vDU?cVf(wNwV@=pXhg`x!Ey&h%QwD0TiPCEAX8;iw64+jj?5a7
!ihH)of<pm)rN@7rtc5~*=(bdGr|P#oW2-qm6itl!kWo3oTp0#zsax`cG@^KuaXExLYlm7eUA0+k&BSv0xbx&`g>(d#ws2gHOa(vMsje58%DHzP8+(KWd;(34R1@G`sfip!4Q9#62;<~
p-@m_=fB2tX?_cMCJW3MKZiQZe6Cb-<_1%d%e-+R@h(-ao!~vUj^)~vNskK#jkX5?6n~n}KI5Ggal3p3nbj8AU=iM<vxZErrXL1c9#RJ=-Gs-DD|II@othSR1zn%S^fJOPt{N=zJpwte
C?T)B0UCsNsR6;GgWGy#40)W^*E7W-v`bwbLk`)K_BDuLFI{IGjE>lfA>-bvBtvx*|1ql`YUtAl(x`i^;q5sfxL?h#2_iyqu@So6JTGjf!hwu}V~G-a@%zPEeRLep75sUHu5nO0R&YZa
MyCwDcrOyzaj0*)(~G#*?<!N3U2Cv9+M*I3=QHw~e_@5s0Xg_cxtLT9nCYq!U)edB26+{A^j5{QpVIXMU6IhiO7<wb>|M%Vm|4s9F>;ji`9eMxD8@YSGL8Nv5iI7MEcQDb(mFu&)${oe
G=t-0&)%CKW6-hMwr;~gGF|0>0alj$PUKp5>&?<P6uSgEgHJ)8QH%Gkb4x{-J9ex;AaqNad?rv~c1ug1AyEk?2p+EbG6u=Hkj)sbo?bS0V-}L3++T=gaUMZ#YqzZ<U=9S5NSZ9WX3~P7
xfDo$z<AvvK;?EEmS+@wBTX!4j=4d5u^)3K(dpl-75XUlanaMewj}9A>n9aKTJYn6Z%5uS%GxE!+=3yopYYUoZ2(L5?~&UU{lX_AL?{UDH_%HbV5FdD{om-EL|0{#KLsXM4CP;#{QgMM
CW(P1I7C0~noloZ?h3T@5>0Y@9O9_X=`!^rQ+!KFyPckf*1~c3f=-TXo9DYvME(9d6!(t!>1+f6CTnwLPot;LjK-xU*&B!i>5P6=S}|v>FtGN8TpmpFO2Z<)f7E6risRn4r!xog4s`s>
)9-QRoJdDtLg;ltv}dh(28yNzT=PBP>6_ISuX+wLg5o5(bX{~-G**b7B3yT6Rd!;2sf3{ghRs)qwjMZ1F|_o|8LMVSLRmecJW630g?*@+eQ%b)olL95n~lly<w(-c&O;R8+oCYd)M<QM
0J!@i<&S{pn9w}7s7j(Tu&yD|=YrwO?%f73)s#W{?*4!v=q<%W;bok1E*^wkfr44;NMVD=Z(z}I*=;nEr9PcO^60&z;X{Lk5e|ZW_l|OlzYF;~xzY@Iph|m)#+)XNZcvuRAhMm0JdcmR
%ls^Dp_~wUQF3fB!C<4}yAKED8F5j0?(=O`*yD5DEc3++!dZXqh?l419i0#NIAdl%c90Kc&7x?h^|u*-<7-*jZQy+Myp<K{@7c2SrP5HM2fhnHm-1W*C4vhT=|y=0cljp`Ln_Me!aN5P
qoPN0z>xb{RI*8j?KQ+`34hX1HCs^@i`}g^%hsj-EqrM${9=;8x~jo;@gM5g)XpmE;8%&IP6QfrfDat%aNXr*>pH#7v39bVqJF+-HaZ=qw3W2d*=?)qOv&+(M`<9GSb4A3>@{-cvXu`}
e44S(K3Ph~DVs~U&BwTFe^%r@DU^hM9~U%L)Y&`)vH35C1s8FAk-GqcXkZ#@h6WkH+)ojFxnK*m=(^T{f};Y5!Gh_(Z^x01$(3V|7uUiAoRYe>Za^o~ykZH=ow9MY@b~!|!A~P$BM)A7
IOO2K=_dpuS}*8SdxKUZS|y-5-9+C<1qKSlXA*YwWC3La(j(eJrvuwV-r+gSRwRDcI;Ma4#pawjJTT};t<o(%piyBRbC^EPtm9o{O=zl5{GSK{oeXwsv$BI`sL){=Y?Np>V;0%L2D9tZ
9&-wlskrR7JgCRKXAl5^q1s+BluQPrg3^^vu#(d({VugMwy@PbbcdLO+qpOZUc_X<Mqq7!v#i3_K!cdiM39sr5*toL2x4g~m>Om9ow$(Uop8TiTUiKwAQkt%*JtIKf%(Pk{yHU6G*`X<
R^d!z*AQjv126CYh+#CQB{V@Itg6XxI9E4Y>r-a&Zx#mGxtk>)ILl1DKiv%4jpb*GFXvy80gU8&>>nGx_<*Brq<@~D=QZW_@o9cu4*<cqAsDT?;=Y21sk3OIp!uoJ@Oh2D_?|9DM1f{?
1>e8G*t2%=cP0P@k6#D_t7kYxj(}=&G}h}&5&@t^7Gh`I_fgsTnJ^iaU_)Ty!A6zOQpriJ;q#0ChyZshB#zxpmDH+RKKbkIX2gE3$-$5i?putv60dw%<SIFY;{;Ba_@~%}ubg9eb^}3Z
u9Q0Kd>_V>z3M5l{&P++$fUPUb6!?!*7fwtveVkeH_K6O)TkIZt37oX7cH1c;S({AdH;MnY6l8${!U&aSyq{;#-m7#fAy7hu=}-FUk$L@AX5J>$*Ad=e$S)6JbXrZ#BR1r#q44z;m(Be
(5QQv^LDkWE4c}Rk9Qu~=`ryRM1*zND|CzJz0o`mu1A&DmM0)pdB;cP<xhX3=?XiF!|Oz1R|H@tAx@B}rsGQa2?foyi3L$cbW8mzb3CR|oru|X2YSCS)G`q@q6dKcRi&Fm(uSTqjjFWX
UD~t#tWZnr-+sD{U$due-iIn8Sj0wLt%V%@Y9(If$Czifk4xJ8v2RP`Ss_t3Nsx0Z_bMJu%FDgZ6upl;tWV-J0%G9c8=pm@ATxmzo1PIg9YR^jsX!(BYlhIbvzRchGi7}UYY@^9ecG7#
bEBuXLRXLmPEA_SUS{Vma3;Q91;&pCR&#uDBgrQrP>b5$;fU5BI$tV5`d8XNa7T(3T@bpu0E8!`0aBEEUPIw6PB-SmgXMrp(NXeH6t_H?1ufl*oH2UGvtVGzDYP7Up$TN5V=@a~lOp4w
(m%oP-f9`m)aRg2VY>7)-!AWx#}uf5CPm>=RvusVqz{4y%0{DzF*;al4Yg}2qPO$umKqD8>?J9&sqRu;7GtChrc9tK5#u%5J7Sf2(jO19LZgV40mb(>KWuu78)k;2`f9GWC{prP93jF(
G^rF_<*3{m%G8o<sDY0pOC<Fwg5|!;Xj=HG7VQYfr>dF3F?z}x3qVrz{Fu^y%{_*IB{6JQ&^gEKZodV<4Y@=+Gybu(lLy)yOTLA8)v|A<#RF9+NVq!$TuBAzr1;|lAT$@4_sUqtQ>%{V
O}mVbIHNZ4=<!rj8M1EhJrch98Sh4{7j(Ru*s(MBetu+@|2&xTVq|IC$^_-O*b%(6EOWX_UfzbDE=+c{IK2qqHO`GXoQUAc7s?=9N#<{XHWv+QEwrTgv{jJoht?x{{+=oupX>FB=??tS
ZIl2kr8{wXF&cDt_49cqE3;1lvV32%@xc*^2Q;!?Y1dDm(3q4MEe%Fgt5v*RLa;T$g(*Qt@88ASN&P&j))c2w4a!H_e=u@RPBt~bRe?+-`fFv;-+-K9?!j!RQge>Pr&(jVHdbgiYjRqF
0*pJwlS>yuYSMkz)sGP`>D0#eopl1q<r`D{J}z~>gZnKpm0iq{*v)asip{j#B`9;of4yN19?XMe&jg=D2{%5)>47(hiXzAMXk&=Z^k23A`q0H^0-h36-`%AFHE=1bK|!6020!eR11AY`
YER?*2RMug4&G(CJOWtdthTd#)k6}#<1X56=Y!uw3EV*_d^(o{`vB_J<3li=qLbQSA<!R;pCjd%0gQUL_~C1tfjQr8aqZFYx-Il3+%g9Ioq@F!a^Gm#WI6fnw<zq2`~+T+|ADyR-BXEN
D!GY`aXf!_<vb`JF!Ra=NOG%<p<ow$CPQlQlXHiJu?X!d%LeGmT8mQ+Jf(+QC1~j*fDD6AJo)q%#AoGWN+kG)A#|q|9;;OR5n#RZMpZ<~YOkahganH(KX{i4;_J`t`>}UIvaST;nMhCH
fU@?-h9zi_bjD18(So5zZFfBpR}HF&ONm23Nt?~a;lsfz)BTE8zQZErkS-1k?UjIQZa!C-e}*P5i~pON{wysx<YFw>LuoKY-9#B1Q<!QmeKFqY+|eYmZPkZ@S;VVqRcvxgsC4@{aKj}D
j5l2}ye1I0!jpO(c(G_D2u-#BA-j{B3v0oP*t`_WiF#A{ul*t;>e=lbahw*lNEIbXF6YJboZ8Ds1`&fMw3z(J8T5!WZcbs%$=8M>MU1&HS|bo6%MUuZ%o4OamQ0gm71{-wd^Hf~Zk?^|
Ce>upp-t{i0D9Fyklw3F%Rw6h$<QO4$u9PYf4XclKJf%$RfV>tKsGUpL*Zc4)xDKZoklAnCV|5>gM_p#{Mlb~UM%+55v_m_W*}!=ERTM{v5=l67)^V;62#9T);&T>K=uzHPoSZ_2w@iG
WFq9@>&BRFC=8TIpfVQz>*zJByE9XmdIBEXIPN7*W+DDG{Sa7e)1rYU{(})KgFxerAq2iSzOVt~gj_d~<pOZ8?X7#zEpmy8N5(PxEhBPF?`dY^*?(PU!9i?Hq49VMB^nij!{-bhoDlCn
7WC@hW!7MF*jl!7^LY!G?rJB*Xq_oAM5vV`CcWWsa~fx;!MUq7r+1f@jqIw9$|dEEF64$J^V4JzHjdEJYE7UuS2Qi4a4hoefPD*k{s<JAg3&Wy9>p82Gfs8e0DHvv4?yawo{0)HH$k)e
0b}{9moamMyt;FHvgLiVQ|4vSp9SX3ln}M7X7zZg#0JcErXc$Nt_f5Pub04F>2a<Gw{E~fic7gP8o*QqSXbp|>?3Zg6@Mzp<pgJka=+oU+po*99xG2^d_*$&CdlApL3*=zrMrz2@E~DA
v|l~DbAF#O-t`z0wGVy}=l1!Hkjw?)|K&wXflYqzXjPi@dKe80TI%a9+Lyxz5{<%Z_5@@-f(ut1t*oqt=gxb@PZO<y>Z&E0qlr!N7KU>{1_X5B)ZmXn`uIY1-Y=-HT85#lBmBrWAbrdN
xf8Nl8DRvyr$X$~t})yYoWH^!TWj|0C?5fyr_iNrjWB?Yi&cU+C5^B_xNVz-R)0~e{<lxp-xc`;%e_5Hml})^iH=54IwRF!-QP;-R7psw03Z+mjcs?RpX2Vwn)gl;rrv7W@xf$D32zf9
*w1r~_?kbaO1OY2=H|ciz1E$3{pOHq?ox&(xE^L!yAy@^C>*^@0S+#IkAUKfWvB~bEjb)4KS<R@F=F__saP--%y#+3XXirLB0~X3mVuk3nLv(&qrG4DSrr&gqgzfRs?h{R6|FV_q!ip*
=1F@fw`U@C)-%=jl@n8o<qpTpcA868ZZ2Stp&A#P08MLDl5S$b4y+yXaB?L$prPfHeL@uKh?@D*K3r^*l2x67R&DuCgn2(R>9*8YJDvTrAbuO*%*bgkSb|97*R;}D532uHB(HGj=}dfA
u<6MG=aNu2HjIT>d7=|@@w+~5PP9IwSvzV>VTjq!IHd5Iho;pFvR=P8=%F-Lz0_Tz#yto8DpZf!hJJC23*<{==^Ha|WeTs8aCZvkh|9UV#r*DKbl<U;(!U~MDk@U*hz`s??VjrJm8c<J
u-#&@HhEL~j3R(VNis$nI;@esy<W)&9n~{~KJA;kIT^EK5bXFL*4`nP=<pyilUMYdURa!n4*Hxq0Z0JB@H(KXG?4i+X%qv7Zg5vO7ctn@G&=ZU2#o$%SuqMY!v_{?2N{DF(!&ikd*JN-
G!G}}nD_`wq%tKQ0IZC)lYMEk2bVpQuZ5y2I3vM~1=EUL3)TV?9&G$Ro4i%kH#&obq_Ob^APES1I@85XOD6tQtC{&_=QMgiRprC8sQ@CUD-TiQXq*d3$&Q75h72IyX=I>%ny+fIKs_^h
`vlvyuK!i3GRaqFkfY#=q9ep`tfX*XOU2G{&^mU*PRMzo?i<+Ojj>V9UTeEb=s0H55PepXK)2eWT1hnLMI~{DFZ~q}P5>z(zYXUVawaZr%px~-ejc_Vz~btxy@wai__aso=Cht1qe~Vg
myLyB_x5=WgBp5~Tjh4`HezxIBfa>`A_q74S$NZ%`vJQ0ZVE}Z`!FCJUN#N_%B?rUsmK*M?a{WcmO*1vZeUCZVyvW13R%$#azP$+CK$*keibxW?*6pC_dtXmdTblIi7v)HgU&5UOeT`*
gECBWfC;VKgqBZ$K)E9O3TghRg7Hb*VHvuMqwm`vSqFK%o=N+$h5+?~gVcS%p0hHa;IB$oV@35w2z_ZhvtZ2$ALAy3W5?q>EtqYZ6mr-mU(q?LlE$r@Xstv<)^G=za$6hKX!H`$f*!RU
B56b7oL7;)VuBkoYYSQ{_&SDe`xk7zYz$AFI`0lIcoUYyU3{V`IGMB9z<<S5`QW~<#)wq^b4SDi<sEG19}o>I4OPzSSo%#5yt^Bp;ntSzsTd^;5XBPk1Q8)#<yWNWGgBaEa^LM>X=D}8
`*-EUE6id=wpyhd0qD~1?l|U3F{JKVoZzF{Q4^VMjIqK~8f>5IvE~8t$Fesdq2Xr^!^w#6DN!z0ObWmgnK5<2rwd=S1Fz|)skHu(8!)>>N&lxWY^;hGZ&~80ZKF25*&<R?(h_n(Iv6YH
4fh%yOx4b+;HB8!luwGyuiJu4G`O%0C+J;s>1v*z7Z%|LW?B<{miDYr<X5lbJ!D251L~xKby_c|c*4N}g9Kq7bTvig#C&om#G1>}rr%1gPxbJ;=R%rf+GyInNfLghhfJBaj$iFbXTp*E
4NWm|N%M9VedoT_cNCP#2{~c0on0L)BVbyJwh_K59R#BD*9EJmz&K?Mlg&x(9UK}2Bj^nA1fQiMu!C|CrT@wKVJTnqk$a@yGC;fE){@qcN?&txr;co8-|?UEOXI~_X^}jf7@CB(yeKk%
9jF41vS6%H_`ulAoQ^3so;LUOP=(8*ud~$2BfN(-R2%|}S@P-_jX8veBrf5$8NyHe*=R^jYog_xhn4+9EwXFqg+g;$Bi2s!+75rK*dQxYS!rCsRFHk4nU!L`y!?jxRSuyjj|rkp#?)c1
-d2Kpq(3B%P(y^mdc+N7!LVHzsg-DrdShnEaM%*q=~W5mo-}H7yy5!Fr%9v$I|9bmW_7<&z-a4KwVNqE_QjA-mk=L@EhsljU_lKB9CK2!5iI?Y!zLQMkcy4ZGI=dEf8n!IIk%<;a7_v1
OK4%~UE4CZ4*w@oMQO5cDfXa|0H~37O^Cd4`L%;>>xy3B0j=G@sD(tVGD8=j6+HcDnt!?14EMsp@YYIZE1OcTL<Py8S=eG%)!cf6$IvgDMKrBn9r_^-bZuHHSy`OWhR>t(ATZSi+oCyu
SU_iE;_Bn^JNjNvgrUMKD&;R-Qt4*7fJ)x3WNdhqkZ#Vr_`7wGW@iL<ZmW8LAu~JV*WbQQ$a{#rfvkB(7R0lJ>YBd{O4m%b?$Y^HYDj-@VKf7V8<9jWWwMl-SL;-VT>HUz?u37*)+5=o
aXwqKfGhoY!z+<rt=C?mvF5L9fil>rW5wX;o&+~+9Y3g94Qd`Nbi1t*G}AKBLijGJiMZm>bZ7jL#Elb;bz8ZQDE7x;#wXf54};bsiEMLwd%d3F5f9cOJdGRTQZ&$v&Jt0*04;8N>ok#;
4R88+zyMLn>P6{#4%leO@)7yOj8Ylst2R8ty0Ur~WGvTxS^xO?tMQh@6F1CG9<~2k{w@71d<m$T^VTykebFxNNE4}5Sj}>I)8)(7;%M9Ta*gbL`&x^#d{t~S2>0GmycUIA?T@Fh=VnPE
6zSy<Y#NebA%MuDQOp(ST97$S+)GExvT$wfRMxUQ)<{!Qf*gYE6>5N@(5`BPZ@FaRL`!U$KWc<O%fqy6t4)#)!0mJ|&d<VKXviBrA3k&kz6ggx9=W7p(^Gt7`nBKftxOwjoTfq6Qcm(z
Fbf2^-3_8OZh+Iu<<hRR7JXWZ`FYDcXv?!9G0gEtGQ~Kn<EY!`pJb&@5RwN_KVcEZ$SfGiq8=)0Q8uAAz6G;0p<JnJ=y|e86jxIvZGc>2mb4G6GW^_Q)P9jWWG~2FB~8#7v@4&P6}I#?
%TpV4)jY8#r2$lfwLuY(P8=8KEKzuM%}`PToid4TPF7yhV9uG6=xgmD9x~5XS+6heP^x)EHEp%aiyG5>sN(Dc95?>aHPf=mb?4A4e6MeTmg0;vJdxvgAh+ejP_C#;sD8IyF9B@0w>PaY
@V7ggPuFFV$h`lP+*0{?l=E`Anam9!k2Ro3fB&iu|CiksF;E&T%!c@qeeOuq*u*SsHAN}<vYk<Bm{T9|>suyy#s?a}hv*<eU@jLnPJoWFb4#PTaWTmjdPr!vVO#trSj`%mVcx<sYHgrC
dzkKO&U!xjp&79f1<BTPPWo_oV;zi%V0e%*VwmDG*arsj^JI(a!<>RQ;9?*;D2hAY-&ETAlcgl%M1W`A?p=>n8>662mNe6;wnTN$CZ*i|x^yjRuW4(^%)hJ=;s0M_r{(|QI<;j5h2w<F
XE!*Rp&tpS`H@<FS8!kyBGMs0&s0HV|7zQy-jpYAu(wlSt+`3l4KnJs=EdrLfk$lN#3zpWBW6BRH$R>2k1&U4f?ae8Jl)C{UK{DNu$CPwLi5hLlUa`}{)T2inPZl%(v)yYhui=O%T0R^
wI`c$A`BN7Gz=UVj(INH`#h%n-*|{rYpbj`>7E^sn%<O^cNEXFeYi~s8>cXXjrHFB3caj+^P3}ffLawfahTlwSpIx+8EEX_V;>(CHj&oc%(0Y$i7wvJ>A)!5v9@0Zlk{dNirMz*N0WH%
7}H)674da<=Zz}pg-`z)*?LHlYR<748dJ__YZK^5s*{>bi;X$mdR6L3IIR^}tpGMq1|>SS8D1+N_F)8QZhEPmvR~!>=Mtv6I^kOro3gGwRh7feiqjGxLES7at7S@T<==cRvF)7uPliy+
*k?cO#28)ArUJUy%M(uUTY`eo7QZ#1C33!IKXBJ4nZuupt~G#p+PhB=?6A=GX*ot6{@HYVR_}gtguDwiezU)~vqsjl4U^EMqZCrh3@_hx6b+8BE~`9VR`|h#-}8*W76kxGKK?;_5YbFd
aRbneyWFLI4G9OcXwgIgtnqB*?C=vEwI}osu$pM;P4ERSkP(r%Ya5_n{VAjmdIZ}!s!H|I*{>J(mC<IZ+2N7QLJ~8VnD1Ve@6H^+irW`$!}5!by?~9l$T%5@+8h*^%QI`U14YK0h^fx)
yrE{OU=^x**g|XNeoZGfX~Yu=oeSHsGjE%QM>kib{Ua=0%wkp`CZgH{21c!jSp7S+f=nb2K&{^$wRL?$=NKr}-JhYlJ)+y|y8bTcm@Zl;I&Wgk!;G24W9Yj-=A~Kr8mvCuP8tksofWyg
I5|n8n`c7z!jp0+o=lTKkyk4YCail*jjW{jN8IRqVIQtwZ2Iw0+pi*wKF?uhFm-TdV(37jEhmVNCVQOt>5)xf_ho#?6jy$+TANyhIhB2IDOGr+Z7YK);<v-rh0>NDoWJ+b(Q^-+#3<SY
G!Uf=C>d%f^-VbPNR$#TV6CcGDQjtY<Teji`3+_AFMfD!&#JOKY{_>ttNOi5WjjpGO28&NSu5&V(ek_Q@6KmgT5gOulP34ot6asBlcWZEj5PSNIPr4d!h{eZ)8PaCVW<Gr@LVf=7dya_
K!GRux6s<}0Qv_cjjs;|W7=Llne#GJ{`un^CsUD)WZT-;Hyi>vGcSz;wWeJ(QZ?o+ylX(r>5G`1`^8qK0#<rLu#w;FB?jGwdG||gh5`!J$Tx5Tq9m<;ZaEN+hrvKM=4}TtVXWn793M9}
H6DGl_S2B`|8)J={`_psx?t8s>O#4xR@dFr;>YIt-RhHIQ^%Xa>nvks%F2Pzur8<+edizyD=G+i^Q!!y(+|*2X~VH<o~aiu4z6E_SE}RFU4p6@q&}g@6J<Sc7lr{rMpb*$OcvUHr7tyj
I*Yub=OS91`@kUaLxFX9I(g+xiSWVbFo5>rZ+^KY=o3A+<AAy&sQ3np+4X<c4I4jwcdLUGA#Tytdh<RMQ(|_kS>)wg1qk`a+O7QiQY&=L9$O$n`Q1}J_$g!wJAkT;h!qL|00000@;a(U
tt@Qq00G740+7o)&)1vQvBYQl0ssI200dcD
""")

def decode_modes():
    # Recover the final transverse representative of each orbit from its sum.
    values = iter(DIRECTIONAL)
    out = []
    for a in range(DEGREE//3+1):
        for b in range(a, (DEGREE-a)//2+1):
            for c in range(b, DEGREE-a-b+1):
                if a == b == c and 2 <= a <= 5:
                    continue
                key = (a,b,c)
                rest = CLASS_SUMS.get(key,0)
                reps = sorted({(i,j,k) for i,j,k in permutations(key) if j>=k},key=lambda t:(t[1]==t[2],t))
                for i,j,k in reps:
                    size = 1 if j == k else 2
                    if (i,j,k) == reps[-1]:
                        require(rest % size == 0, "integer recovery")
                        w = rest//size
                    else:
                        w = next(values) * 2**22
                    rest -= size*w
                    out.append((i,j,k,w))
                    if size == 2:
                        out.append((i,k,j,w))
                require(rest == 0, "class sum")
    require(next(values,None) is None, "unused directions")
    return out

FREQUENCIES = decode_modes()
PAIRS = [[0, 1], [0, 7], [0, 8], [1, 7], [1, 8], [1, 13], [7, 24], [7, 20], [7, 12], [7, 13]]
EQUALITIES = [
    (4224, 147456, 12445104828370),
    (30336, 1076736, 478544166014),
    (54, 3840, 70441138154),
    (5760, 1052160, -3385405273788),
    (4608, 9216, 56852202561208),
    (13440, 1059840, -596940457387),
    (12928, 148224, 580871876231),
    (7680, 30720, -2487197338550),
    (18, 1536, 22629393743320),
    (26241, 28416, 864957063135),
    (6, 384, -14979002845153),
    (5633, 26880, 777178052390),
    (9088, 9473, 868140325904),
    (8064, 1052289, 757463653121),
    (32640, 1076865, 254124403560),
    (31104, 1056257, 1730677155737),
    (6528, 151553, 442689964304),
    (26496, 28161, -1717583311767),
    (5888, 26625, 3880226405696),
    (32385, 1077120, 489804974488),
    (6273, 159744, -6047644068219),
    (30849, 1056512, 640060876384),
    (16000, 1060480, -2678271483296),
    (6784, 151808, 577024817169),
    (13824, 27136, 109575023032),
    (31360, 1064448, -1043365933629),
    (7809, 1052544, 3181374779559),
    (14464, 152064, -1854139962323),
    (30, 1920, 7929594553733),
    (11649, 12160, 1643125278833),
    (6, 768, 6368329050983),
    (15489, 1060224, 4302152552980),
    (9600, 11265, -342964794330),
    (4737, 155904, 10908006154762),
    (14977, 160512, 1275369598812),
    (6912, 14337, 623570880149),
    (16128, 31233, -1454552628678),
    (4992, 147713, -75750207565),
    (13953, 1060608, 2074175446719),
    (15744, 1059969, 2130870198792),
    (15873, 31488, 1405815611759),
    (6657, 14592, -7986192232153),
    (15232, 152321, 1363228516999),
    (14208, 1060353, 361372759381),
    (4865, 9984, 1224601484419),
    (9345, 11520, 5044525592039),
    (27265, 27520, 396833805640),
    (184577, 192768, 1912299683741),
    (1064577, 1064832, 1165878755114),
    (9345, 9856, 5535426285428),
    (238, 3970, -4384310719968),
    (4481, 155649, 3272882874071),
    (30593, 1076993, -165333863658),
    (166, 1666, 4681663184476),
    (6017, 1052417, 2266304329136),
    (270, 900, -15801590731311),
    (13185, 156417, -3767553691089),
    (13697, 1060097, -4421564733570),
    (7937, 30977, -6359481588394),
    (172, 1794, -3095678327409),
    (142, 898, 13327003540507),
    (14081, 27393, -310189313850),
    (7041, 160001, -6323964728899),
    (16257, 1060737, -748917681573),
    (31617, 1064705, -2570240964805),
    (4865, 9729, -2347617210064),
    (14721, 160257, -2985520183053),
    (10113, 12033, 13028940245446),
    (456, 1542, -16698094434696),
    (330, 1668, -17804308571144),
    (1614, 1992, 4172474116492),
    (492, 3846, 15857047359149),
    (424, 802, -26214533117461),
    (1582, 1956, -1768695727422),
    (462, 1926, 9594559858914),
    (1644, 3876, 7360659728798),
    (396, 774, -17171099397653),
    (1774, 4006, -3091796321706),
    (1708, 1830, 1501514008473),
    (804, 1548, -5964030326037),
    (490, 1954, 13916572074249),
    (430, 1930, -19574901463958),
    (1740, 1866, 6427255808624),
    (814, 1932, -12475069441665),
    (1902, 4012, -10363118603476),
    (934, 1678, 16440820800626),
    (876, 3852, -47652392223900),
    (940, 1806, -53979964193249),
    (996, 1834, 9099972826106),
    (1006, 3982, 8276901727839),
    (2028, 3886, -6316296816629)]

if __name__ == "__main__":
    right = upper()
    assert 0 < F(LOWER_BOUND) < right == F(UPPER)
    print(json.dumps({"interval": [LOWER_BOUND, UPPER]}))
