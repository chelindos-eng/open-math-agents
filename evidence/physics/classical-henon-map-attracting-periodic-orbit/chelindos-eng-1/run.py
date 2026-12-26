# Adapted from #374425 (Xiongty0722), #332113 (Cameron-Lyons), #321429 (Xiongty0722), and #308401 (vladimir23904-afk), Apache-2.0.
"""Hénon map, exact parameter a=7/5, b=3/10. Xiongty0722 with Codex.
Adapted from Cameron-Lyons with Codex, #332113 (d36762aa389774b052fae1896a2a92c335b08fb7).
Modified from Xiongty0722, PR #321429, commit 25381d7f2927f253798e0a946ba9b5db9812345f,
based on vladimir23904-afk, PR #308401, commit c199da78f61f60dc7e87a92292e152b56d0ba094.
Apache-2.0. See README for attribution and mathematical details.

Changes here include separate slope and residual error budgets, earlier exact
projection, a finer pair mesh, a revised schedule and a longer exclusion.
This revision treats one overlap directly, restricts some tangent and split
tests, encloses linear terms at a cutoff and shortens the integer weights.
The growth passes reuse a bounded residual, test remaining periods in
batches and carry two affine terms on newly appended sites. We retain
the pre-closure junction test of #332113. The parameter is exact.
Pair support and split limits draw on RickyDash notes 2903084 and 2905368.
The plane argument and scalar projection build on rongou #297454, the
marked phase on laurilehtinen #242178.

We seek a real periodic orbit with spectral radius <= 1, period <= N.
Use x[i+1] = 1 + b*x[i-1] - a*x[i]^2 and its tangent equation
u[i+1] = b*u[i-1] - 2*a*x[i]*u[i]. The phase at the mark has u[0]=1,
|u[i]| <= 1 for i>=0 and |u[-i]| <= (913/500)^i for i>=0.
The program keeps the shift s=0 and growth bound gamma=1 explicit.

A group of columns is a tuple X = (C, V, R, U) of arrays (rows = sites, columns = cases):
  |x - C - V| <= R,  C on a grid (2^-52 throughout) and |V| at most half its step,  |u| <= U.
Below, v[i] = x[i] - C[i].  During the growth X holds the sites up to the mark (the last row) and a fifth array Q with data
of the columns; the sites after the mark are in a common store.  Every removal of a column is a proved contradiction;
splitting rules only affect speed.  The last stage uses integer interval arithmetic for the periodic
equations and the trace of the return derivative.  README.md has the proofs and the rounding analysis.
"""

import collections
import json
import os
import sys
import time
from fractions import Fraction

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import numpy as np

N = 167
SHIFT = Fraction(0)
GROW = Fraction(1,1)


def floor_with_shift(base):
    # The additive perturbation is zero here.
    # There is also an absolute floor in addition to the relative budgets.
    x = max(base, float(SHIFT)*1.00001 + base*0.25)
    assert Fraction(x) > SHIFT + Fraction(base)/5
    return x


A, B = 1.4, 0.3
XB = 1.33 + 1e-15  # |x| <= 1.33 in the quadrilateral
CM = 1.835  # > 1.33 + 1/2: a box with radius <= 1/2 and a centre beyond CM has no point with |x| <= 1.33
X0 = 0.478  # bound on |x| at the mark checked in plane_certificate()
ETA, TINY, PAD = 2e-15, 1e-150, 2e-15  # rounding: 18 units (2^-53) relative to the absolute terms, and absolute floors
# Centre grid, bound on the remainder, and absolute allowance.
G, VM, ABS = 2.0**52, 1.2e-16, floor_with_shift(1e-34)
UP = 1 + 1e-14  # 90 units: rounds sums and products of nonnegative numbers up
# settings that affect only the speed
THETA = 0.3  # the future is extended while the last radius is below this
EXT, EDGE, DEPTH, CLOSING, CHUNK = 12, 6, 2, 4, 3072
# sites before the mark at the start; windows of length p + LATE (at the end p + EXTRA) close period p
M0, EXTRA, LATE = 8, 1, 8
PM, PN = 8, 16  # candidates for a period are padded to multiples of these sizes

FAR, WIDE = 14, 1e-4  # a past box wider than WIDE, FAR sites after the old end, is split (narrow)
BLOCKS = 66  # blocks of the store
FILL = (0.0, 0.0, XB, 2.0**60)  # the trivial box |x| <= 1.33, |u| <= 2^60 (padding for future sites through index 384)
ST = collections.Counter()
mx, mn, ab = np.maximum, np.minimum, np.abs


def rational_envelope(num, den):
    """Pointwise upper bounds for powers through the largest possible window."""
    result = [1.]
    a = b = 1
    for _ in range(400):
        a *= num
        b *= den
        z = a/b
        x,y = z.as_integer_ratio()
        if x*b < y*a:
            z = float(np.nextafter(z, np.inf))
        x,y = z.as_integer_ratio()
        assert x*b >= y*a
        result.append(z)
    return np.array(result)


# At the mark |u_0|=1, for j>0 allow kappa^j in the past, gamma^j in the future.
PAST = rational_envelope(913,500)
AHEAD = rational_envelope(GROW.numerator, GROW.denominator)


def plane_certificate():
    """Every real orbit with both multiplier moduli <= gamma^p visits Q.
    The edge argument of rongou #297454 is applied here with zero shift.
    """
    F = Fraction
    a,b = F(7,5),F(3,10)
    k,g = F(913,500),GROW
    d = (g+b/g)/(2*a)
    M = F(143,100)
    assert b*k*k >= 1 and g*g >= b and d<=F(X0)
    assert all(F(float(PAST[i])) >= k**i and F(float(AHEAD[i])) >= g**i
               for i in range(len(PAST)))
    assert F(XB) > F(133,100) and AHEAD[384] < FILL[3] and 2*N <= 384
    assert SHIFT == 0 and GROW == 1
    assert N == 167
    assert a*M*M>1+SHIFT+(1+b)*M and 2*a*M>1+b
    cut,t,q = F(93,100),F(59,50),F(19,20)
    assert a*F(3,5)**2 > 1+SHIFT+b*M-cut and 1+b*F(3,5)==t
    t += SHIFT
    Q = [(F(i,1000),F(j,1000)) for i,j in
         [(-1330,420),(1320,133),(1245,-140),(-1060,-500)]]
    sides = list(zip(Q,Q[1:]+Q[:1]))

    def maps_inside(l,r,slope,intercept):
        # Each clockwise cross product is c2*x^2 + c1*x + c0.
        for (i,j),(v,w) in sides:
            dx,dy = v-i,w-j
            c2,c1,c0 = a*dy, b*dx-slope*dy, -j*dx-(1+intercept-i)*dy
            checks = [l,r]
            if c2<0 and l < -c1/(2*c2) < r:
                checks.append(-c1/(2*c2))
            assert all((c2*x+c1)*x+c0+abs(dy)*SHIFT < 0 for x in checks)

    for (i,j),(v,w) in sides:
        slope = (w-j)/(v-i)
        maps_inside(min(i,v),max(i,v),slope,j-slope*i)
    maps_inside(-d,d,0,-b*M)
    maps_inside(-d,d,0,b*cut)
    maps_inside(-d,d,-b/(2*a*q), b*(q*q+t/a)/(2*q))


def arr(shape, v=0.0):
    """array of the current number type"""
    return np.full(shape, v, dtype=float)


def grid(y):
    """nearest point of the grid of the centres, as float64"""
    y = y * G
    y = np.rint(y, y)
    y *= 1 / G
    return y


def parts(c):
    """Scale a grid centre to its exact integral representation."""
    return ((c*2.0**52).astype(np.int64),)


def residual(c0, c1, c2, p0, p1):
    """Evaluate 10 f in units 2^-40. The int64 arrays give the lower
    64 bits of 2^104 (10 f), interpreted as signed residues.
    The elementary estimate is only used to recover the missing multiple.
    """
    p2 = parts(c2)
    a = 3*c0
    a += 10
    a -= 10*c2
    tmp = c1*c1
    tmp *= 14
    a -= tmp
    a *= 2.0**40
    # Integer operations in NumPy arrays are modulo 2^64.
    bits = p0[0]*(3<<52)
    bits -= p2[0]*(10<<52)
    q = p1[0]*p1[0]
    q *= 14
    bits -= q
    low = bits*2.0**(-64)
    a -= low
    np.rint(a,out=a)
    a += low
    a /= 10<<40
    return a, p2


def box(lo, hi):
    c = grid((lo + hi) * 0.5)
    return c, mx(hi - c, c - lo) * UP + 1e-15


def take(X, j):
    return tuple(z[:, j] for z in X)


def cat(Xs):
    return Xs[0] if len(Xs) == 1 else tuple(np.hstack(z) for z in zip(*Xs))


def split(X, row, at):
    """two closed halves of the box of one site per column, cut near the point at (in the middle if the box is very thin)"""
    n = len(row)
    ix = np.arange(n)
    C, V, R = (z[row, ix] for z in X[:3])
    ST["split"] += n
    thin = R < 1e-6
    c = C + V
    r = R + 1e-15
    lo = mx(c - r, -XB)
    hi = mn(c + r, XB)
    at = mx(lo, mn(at, hi))
    X = tuple(np.hstack([z, z]) for z in X)
    for k, l, h, side in ((0, lo, at, -0.5), (n, at, hi, 0.5)):
        c, r = box(l, h)
        v = V + side * R
        d = grid(v)  # thin boxes: relative to V, without the pad of box()
        X[0][row, ix + k] = np.where(thin, C + d, c)
        X[1][row, ix + k] = np.where(thin, v - d, 0)
        X[2][row, ix + k] = np.where(thin, 0.5 * R * UP + ETA * (ab(V) + R) + TINY, r)
    return X


def sweep(lo,hi,dead,rows,i0=0,polygon=True):
    for i in rows:
        i = i - i0
        l0, h0, l1, h1, l2, h2 = lo[i - 1], hi[i - 1], lo[i], hi[i], lo[i + 1], hi[i + 1]
        z1 = 1 + B * h0 - l2 + 1e-14
        z0 = 1 + B * l0 - h2 - 1e-14
        dead |= z1 < 0
        h = np.sqrt(mx(z1, 0) / A) + 1e-15
        l = mx(np.sqrt(mx(z0, 0) / A) - 1e-15, 0)
        l1 = mx(l1, np.where(l1 > -l, l, -h))
        h1 = mn(h1, np.where(h1 < l, -l, h))
        dead |= l1 > h1
        h1 = mx(h1, l1)
        ms = mx(mx(l1, -h1), 0)
        ms = A * ms * ms
        Ms = A * mx(h1 * h1, l1 * l1)
        l0 = mx(l0, (l2 - 1 + ms) / B - 2e-14)
        h0 = mn(h0, (h2 - 1 + Ms) / B + 2e-14)
        l2 = mx(l2, 1 + B * l0 - Ms - 1e-14)
        h2 = mn(h2, 1 + B * h0 - ms + 1e-14)
        if polygon:
            l1 = mx(l1, -1.33 + (0.42 - 0.3 * h0) * (0.27 / 0.92) - 1e-14)
            l0 = mx(
                mx(l0, (0.42 - (h1 + 1.33) * (0.92 / 0.27)) / 0.3 - 1e-13),
                (-0.5 + (0.36 / 2.305) * (l1 + 1.06)) / 0.3 - 1e-13,
            )
            h0 = mn(h0, (0.42 - (0.287 / 2.65) * (l1 + 1.33)) / 0.3 + 1e-13)
            h1 = mn(h1, 1.245 + (0.3 * h0 + 0.14) * (0.075 / 0.273) + 1e-14)
        dead |= (l0 > h0) | (l1 > h1) | (l2 > h2)
        l0 = mn(l0, 2.0)
        l1 = mn(l1, 2.0)
        l2 = mn(l2, 2.0)  # only dead columns are changed
        lo[i - 1], hi[i - 1], lo[i], hi[i], lo[i + 1], hi[i + 1] = l0, mx(h0, l0), l1, mx(h1, l1), l2, mx(h2, l2)


# Additional backward information for the oldest sites of a column.
# Coordinates of the pair graph use closed cells [j,j+1]/G0.
G0, OFFSET, NS = 512, 682, 6
NC = 2*OFFSET
LOG2 = np.array([max(0,k.bit_length()-1) for k in range(NC+1)],dtype=np.intp)
# Refine possible consecutive cells on progressively finer dyadic meshes.
# Integers i and j always denote LOWER indices of x and its successor.
FINEGRID=8192
def image_cells(i,j,g,o):
    # Each interval reaches at most six consecutive cells, including
    # the endpoints. Count instead of relying on that estimate.
    assert i.dtype == np.int64 and j.dtype == np.int64
    a=mx((10*g*g+3*g*i-14*mx(j*j,(j+1)**2)-1)//(10*g),-o)
    b=mn((10*g*g+3*g*(i+1)-14*mn(j*j,(j+1)**2)+1)//(10*g),o-1)
    size=mx(0,b-a+1)
    src=np.repeat(np.arange(len(i)),size)
    k=a[src]+np.arange(len(src))-(np.cumsum(size)-size)[src]
    return src,j[src],k

def fine_support():
    assert FINEGRID<=8192 and FINEGRID%G0==0 and FINEGRID>0
    assert Fraction(133,100)*G0 < OFFSET and SHIFT*(10*FINEGRID**2)<=1
    o=OFFSET
    g=G0
    i=np.tile(np.arange(-o,o,dtype=np.int64),NC)
    j=np.repeat(np.arange(-o,o,dtype=np.int64),NC)
    while True:
        n=2*o
        # A periodic pair survives every forward image.
        for _ in range(30):
            active=np.zeros(n*n,dtype=np.bool_)
            src,x,y=image_cells(i,j,g,o)
            active[(x+o)*n+(y+o)]=True
            keep=active[(i+o)*n+(j+o)]
            del active,src,x,y
            if keep.all():break
            i,j=i[keep],j[keep]
        assert len(i)
        if g==FINEGRID:return i,j,g,o
        assert g<FINEGRID
        i=i.repeat(4)*2+np.tile([0,1,0,1],len(i))
        j=j.repeat(4)*2+np.tile([0,0,1,1],len(j))
        o*=2;g*=2

def live_support():
    global PAIRS
    i,j,g,o=fine_support()
    PAIRS=i,j,g,o
    m=g//G0
    key=(j//m+OFFSET,i//m+OFFSET)
    l=np.full((NC,NC),o,dtype=np.int16)
    h=np.full((NC,NC),-o-1,dtype=np.int16)
    np.minimum.at(l,key,i)
    np.maximum.at(h,key,i)
    ST['support']=len(i)
    ST['coarse']=int((l<=h).sum())
    return sparse(np.minimum.accumulate(l[:,::-1],1)[:,::-1],
                  np.maximum.accumulate(h,1),axis=0)

def sign_support():
    # Path state = final surviving pair (i,j), sign prefix and hull of history.
    # Everything is rounded outwards on the fine mesh.
    i,j,g,o=PAIRS
    n=2*o
    m=g//G0
    live=np.zeros(n*n,dtype=np.bool_)
    live[(i+o)*n+(j+o)]=True
    lo,hi=[i],[i]
    code=(i>=0).astype(np.int64)
    for t in range(1,NS):
        src,x,y=image_cells(i,j,g,o)
        ids=(x+o)*n+(y+o)
        a=live[ids]
        src=src[a]
        word=code[src]+((x[a]>=0).astype(np.int64)<<t)
        keys,group=np.unique(word*(n*n)+ids[a],return_inverse=True)
        group=group.ravel()
        code,keys=divmod(keys,n*n)
        i,j=divmod(keys,n)
        i-=o;j-=o
        def extrema(r,op,empty):
            z=np.full(len(i),empty,dtype=np.int64)
            op.at(z,group,r[src])
            return z
        lo=[extrema(r,np.minimum,o) for r in lo]+[i]
        hi=[extrema(r,np.maximum,-o-1) for r in hi]+[i]
    del live
    count=len(i)
    ST['histories']=count
    assert np.all((code>=0)&(code<(1<<NS)))
    l=np.full((NS+1,1<<NS,NC),o,dtype=np.int16)
    h=np.full_like(l,-o-1)
    ids=code,j//m+OFFSET
    for k,(low,high) in enumerate(zip(lo+[j],hi+[j])):
        np.minimum.at(l[k],ids,low)
        np.maximum.at(h[k],ids,high)
    return sparse(l,h,axis=2)

def sparse(l,h,axis):
    # For each possible left endpoint prepare intervals of power-of-two lengths.
    low,high=[l],[h]
    for k in range(int(LOG2[NC])):
        step=1<<k
        l=mn(l,np.roll(l,-step,axis))
        h=mx(h,np.roll(h,-step,axis))
        low.append(l);high.append(h)
    return np.stack(low),np.stack(high)

def query(l,h):
    # Only intervals wholly inside 0..NC-1 are read.
    a=mn(mx(np.floor(l*G0).astype(np.intp)+OFFSET,0),NC-1)
    b=mn(mx(np.floor(h*G0).astype(np.intp)+OFFSET,a),NC-1)
    k=LOG2[b-a+1]
    return a,b,k,b+1-(1<<k)

def clamp_pair(lo,hi,i,dead):
    # x[i] is the later coordinate. Tighten x[i-1] by intersecting
    # the first and last possible cells in the current rectangle.
    l,h=SUPPORT
    a,b,k,e=query(lo[i],hi[i])
    j=i-1
    x,y,_,_=query(lo[j],hi[j])
    L=mn(l[k,a,x],l[k,e,x]); H=mx(h[k,a,y],h[k,e,y])
    dead |= L>H
    lo[j]=mx(lo[j],L/FINEGRID)
    hi[j]=mn(hi[j],(H+1)/FINEGRID)
    dead |= lo[j]>hi[j]
    hi[j]=mx(lo[j],hi[j])

def sign_cut(lo,hi,code,dead):
    l,h=SIGNS
    a,b,k,e=query(lo[NS],hi[NS])
    L=mn(l[k,:,code,a],l[k,:,code,e]).T
    H=mx(h[k,:,code,a],h[k,:,code,e]).T
    lo[:NS+1]=mx(lo[:NS+1],L/FINEGRID)
    hi[:NS+1]=mn(hi[:NS+1],(H+1)/FINEGRID)
    dead|=(lo[:NS+1]>hi[:NS+1]).any(0)
    hi[:NS+1]=mx(lo[:NS+1],hi[:NS+1])

def relax(X, rows, code=None, polygon=True):
    """interval sweeps of a x_i^2 = 1 + b x_{i-1} - x_{i+1} inside the quadrilateral; returns kept columns"""
    i0 = min(rows) - 1
    i1 = max(rows) + 2
    if code is not None:i1=max(i1,NS+1)
    C, V, R = (z[i0:i1] for z in X[:3])
    Y = C + V
    lo = mx(Y - R - 1e-15, -XB)
    hi = mn(Y + R + 1e-15, XB)
    dead = (lo > hi).any(0)
    hi = mx(lo, hi)
    if code is not None:
        assert i0==0 and len(lo)>NS
        clamp_pair(lo,hi,1,dead)
        sign_cut(lo,hi,code,dead)
    sweep(lo,hi,dead,rows,i0,polygon)
    if code is not None:clamp_pair(lo,hi,1,dead)
    c, r = box(lo, hi)
    o = r < R
    j = np.flatnonzero(~dead)
    new = (np.where(o, c, C), np.where(o, 0, V), np.where(o, r, R))
    return tuple(np.vstack([z[:i0, j], w[:, j], z[i1:, j]]) for z, w in zip(X[:3], new)) + (X[3][:, j],), j


def past(X, m, gl):
    """eliminate from the past end to the mark (row m).  Rows > m are not used."""
    C, V, R, U = X
    n = C.shape[1]
    S = ab(V[: m + 1])
    S += R[: m + 1]
    Y = C[: m + 1] + V[: m + 1]
    A2 = 2 * A
    ST["past"] += n
    M, q, e, t = V[0], arr(n), R[0], U[0]
    aq = q
    eo = e
    rel = [(M, q, aq, e, t, eo)]
    PB = [None]
    f2 = np.full(n, -1)
    v2 = np.zeros(n)
    p0, p1 = parts(C[0]), parts(C[1])
    for i in range(1, m):
        Ri, Vi, Ui, S1 = R[i], V[i], U[i], S[i + 1]
        f, p2 = residual(C[i - 1], C[i], C[i + 1], p0, p1)
        p0, p1 = p1, p2
        b = B * q
        b -= A2 * Y[i]
        ib = ab(b)
        fac = 2.e-16 * aq
        fac += 5.e-16 * ib
        if ib.min() < 1e-9:
            tiny = ib < 1e-9
            b = np.where(tiny, 1e-9, b)
            fac += 2e-9 * tiny
        q1 = 1 / b
        a1 = ab(q1)
        sq = Ri * Ri
        sq *= 0.5 * A
        # |v[i] - M - q v[i+1]| <= e and |u[i] - q u[i+1]| <= t; eo is the part of e from the past end
        e = B * e
        e += sq
        w = ab(f)
        w += ab(M)
        w *= 1.e-15
        e += w
        w = fac * S[i]
        w += ABS
        e += w
        w = A2 * Ri
        w += fac
        w *= Ui
        t = B * t
        t += w
        t += 1.4e-16 * U[i + 1]
        t *= a1
        t *= UP
        t += TINY
        w = B * M
        w += f
        y = Vi * Vi
        y *= A
        w += y
        M = sq - w
        M *= q1
        w = a1 * S1
        e *= a1
        e *= UP
        y = ab(M)
        y += w
        y *= 6.e-16
        e += y
        eo = eo * a1
        eo *= B
        q, aq = q1, a1
        w += Ri
        rs = e > w
        if rs.any():
            M = np.where(rs, Vi, M)
            q = np.where(rs, 0, q)
            aq = np.where(rs, 0, aq)
            e = np.where(rs, Ri, e)
            eo = np.where(rs, Ri, eo)
            t = np.where(rs, Ui, t)
            if i >= 4:
                z = rs & (A2 * R[i - 1] > 0.3 * ab(PB[i - 1]))
                if z.any():
                    w = (PB[i - 1] - B / (A2 * Y[i] + 1e-300)) / A2
                    w = np.where(ab(w) < 0.9 * R[i - 1], w, 0.0)
                    f2 = np.where(z, i - 1, f2)
                    v2 = np.where(z, w + Y[i - 1], v2)
        rel.append((M, q, aq, e, t, eo))
        PB.append(b)
    p, r, u = V[m], R[m], U[m]
    uc = u
    wm = wl = r
    tm = arr(n)
    gm = arr(n, 1.0)
    g4 = np.zeros(n)
    ur = arr(n)
    dead = np.zeros(n, bool)
    f1, f3, f4 = (np.full(n, -1) for _ in range(3))
    v1, v3, v4 = (np.zeros(n) for _ in range(3))
    D = np.empty((m, n))
    P = np.empty((m, n), float)
    W = np.empty((m, n), float)
    Z = np.empty((m, n), float)
    for i in range(m - 1, -1, -1):
        M, q, aq, er, ti, ei = rel[i]
        Vi, Ri, Ui = V[i], R[i], U[i]
        p = q * p
        p += M
        r = aq * r
        r += er
        r *= UP
        w = ab(p)
        w += ab(M)
        w += S[i]
        w *= ETA
        r += w
        r += TINY
        lo = p - r
        mx(lo, Vi - Ri, lo)
        hi = p + r
        mn(hi, Vi + Ri, hi)
        dead |= lo > hi
        p = lo + hi
        p *= 0.5
        w = ab(lo)
        w += ab(hi)
        w *= ETA
        r = np.subtract(hi, lo, hi)
        mx(r, 0, r)
        r *= 0.5 * UP
        r += w
        r += TINY
        if m<22 or m>=41 or (i>=m-10 and not (29<=m<=37)):
            wm = wm * aq
            mn(wm, Ri, wm)
            gm *= aq
            w = gm * Ui
            w *= wm
            tm += w
            gm *= B  # tm: part of t that comes from the width of the mark
        if m<22 or m>=41 or i>=m-3:
            uc = uc * aq
            ur *= aq
            ur += ti
            ur *= UP
            ur += ETA * uc
            ur += TINY
            w = Ui * UP
            w += ur
            dead |= uc > w * UP
        if 29<=m<=37 and i<m-5:
            Z[i]=Ui
        else:
            u = aq * u
            u += ti
            u *= UP
            u += TINY
            u = np.minimum(u, Ui, Z[i])
        use = r < Ri
        use &= r < 0.5
        v = np.where(use, p, Vi)
        y = grid(v)
        D[i] = y
        v = v - y
        P[i] = v
        w = np.where(use, r, Ri)
        W[i] = w
        y += C[i]
        dead |= ab(y) > CM
        if i>=3 and (m<22 or m>=41 or i<=16):
            w = PB[i] / A2
            w += Vi
            dz = ab(w - p)
            z = dz < r
            if z.any():
                z &= f1 < 0
                f1 = np.where(z, i, f1)
                v1 = np.where(z, w + C[i], v1)
            wl = wl * aq
            wl += ei
            z = r > 8 * wl  # a width that only the square terms keep alive
            if z.any():
                w = r * aq
                z &= r > 0.5 * Ri
                z &= w > g4
                f4 = np.where(z, i, f4)
                v4 = np.where(z, p + C[i], v4)
                g4 = np.where(z, w, g4)
            if i >= 6:
                z = r > 0.05 * dz
                if z.any():
                    z &= f3 < 0
                    f3 = np.where(z, i, f3)
                    v3 = np.where(z, p + C[i], v3)
    for g, v in ((f3, v3), (f2, v2), (np.where(g4 > gl, f4, -1), v4)):
        z = (f1 < 0) & (g >= 0)
        f1 = np.where(z, g, f1)
        v1 = np.where(z, v, v1)
    M, q, aq, e, t, eo = rel[m - 1]
    M = M - D[m - 1]
    D += C[:m]  # the centre of row m-1 has moved by D
    j = np.flatnonzero(~dead)
    cols=slice(None) if len(j)==n else j
    return (
        tuple(np.vstack([y[:, cols], z[m : m + 1, cols]]) for y, z in zip((D, P, W, Z), X)),
        np.array([M, q, e * UP + ETA * ab(M), t, mn(eo, e), A2 * tm]),
        f1,
        v1,
        j,
    )


WS = []


def future(X, src, st, cols, t, out, tangent_limit=None):
    """Tangency at the mark and the forward pass along the stable slopes.

    X = (C, V, R, U, Q): the sites up to the mark (last row) and the data of the columns.  Site j >= 1 of column c is the
    element cols[c] + (j-1) st of the arrays src; the column has the sites 1..t[c] (t decreasing).  The new boxes go to out[..][j-1, c].
    """
    C, V, R, U, Q = X
    n = len(cols)
    M1, q1, ep, t1, eo, tm = Q[:6]
    top = int(t[0])
    ST["future"] += n
    ST["sites"] += int(t.sum())
    if not WS or WS[0].shape[0] <= top or WS[0].shape[1] < n:
        a = [max(x, y) for x, y in zip((top + 1, n), WS[0].shape if WS else (170, 2100))]
        WS[:] = [np.empty(a, float) for _ in range(8)]
    CF, VF, RF, UF, QF, BF, RH, TF = (w[:, :n] for w in WS)
    fs = (CF, VF, RF, UF)
    stop = top+1 if tangent_limit is None else tangent_limit
    if top >= stop:
        assert GROW == 1 and stop >= 3
        # All such sites satisfy the global upper bound one.
    A2 = 2 * A
    cnt = np.searchsorted(-t, -np.arange(top + 2), side="right").tolist()  # cnt[j]: number of columns with a site j
    for z, w in zip(fs, X):
        z[0] = w[-1]
    at = cols + (top - 1) * st
    if len(Q)>=23:
        assert np.all((t>JUMP)|(Q[8]==Q[22]))
    if top>=stop:
        out[3][stop-1:top].fill(1.0)
        UF[stop].fill(1.0)
    for z,w in zip(fs if top<stop else fs[:3],src):
        w.take(at[: cnt[top]], out=z[top, : cnt[top]], mode="clip")
    lows = [False] * (top + 1)
    a2 = arr(n)
    for j in range(top, 0, -1):  # slopes q and bounds tau, |u[j] - q u[j-1]| <= tau
        k1 = cnt[j]
        k = cnt[j + 1]
        q2 = QF[j - 1]
        tau = TF[j - 1]
        if j > 1:
            if j==JUMP+1 and len(Q)>=23:
                at=Q[22].astype(np.int64)+(JUMP-1)*st
            else:
                at -= st
            for z, w in zip(fs if j<=stop else fs[:3], src):
                w.take(at[: cnt[j - 1]], out=z[j - 1, : cnt[j - 1]], mode="clip")
        if j >= stop:
            # Maintain the same orbital slopes but discard distant tangent history.
            # Positive tangent bound 1 is sufficient beyond the cutoff.
            q2[k:k1] = 0.
            if k:
                b = np.add(CF[j,:k],VF[j,:k],BF[j,:k])
                b *= A2
                b += QF[j,:k]
                bb = ab(b)
                bc = 3 * RF[j,:k] + 1e-12
                low = (bb < bc) & (bb < 0.05)
                if low.any():
                    lows[j] = True
                    bc = mn(bc,0.05)
                    np.divide(B,np.where(low,np.where(b<0,-bc,bc),b),q2[:k])
                    RH[j,:k] = B - b*q2[:k]
                else:
                    np.divide(B,b,q2[:k])
            if j == stop:
                np.abs(q2[:k1],a2[:k1])
                tau[:k1] = (UF[j,:k1] + a2[:k1]*UF[j-1,:k1])*UP + TINY
            continue
        if k1 > k:
            q2[k:k1] = 0
            tau[k:k1] = UF[j, k:k1]  # the last site of a column
        if not k:
            continue
        b = np.add(CF[j, :k], VF[j, :k], BF[j, :k])
        b *= A2
        b += QF[j, :k]
        bb = ab(b)
        Rj = RF[j, :k]
        u0 = UF[j - 1, :k]
        u1 = UF[j, :k]
        y = tau[:k]
        bc = 3 * Rj
        bc += 1e-12
        low = bb < bc
        w = (3.8e-16 / A2) * a2[:k]
        w += (5.e-16 / A2) * bb
        w += Rj
        w *= A2
        w *= u1
        w += TF[j, :k]
        if low.any():
            low &= bb < 0.05
        if low.any():
            lows[j] = True
            bc = mn(bc, 0.05)
            np.divide(B, np.where(low, np.where(b < 0, -bc, bc), b), q2[:k])
            rho = B - b * q2[:k]
            RH[j, :k] = rho
            w += (ab(rho) + 1.4e-16) * u0
            bb = mx(bb,1e-300)
        else:
            np.divide(B, b, q2[:k])
            w += np.multiply(8.e-17, u0, y)  # |rho| < 0.61 units
        aq = ab(q2[:k], a2[:k])
        w /= bb
        np.multiply(aq, u0, y)
        y += u1
        if lows[j]:
            np.minimum(w, y, out=y, where=bb > 1e-300)
        else:
            mn(w,y,y)
        y *= UP
        y += TINY
        if k1 > k:
            a2[k:k1] = 0
    q2 = QF[0]
    a2 = ab(q2)
    tau = TF[0]
    Cm, Vm, Rm = C[-1], V[-1], R[-1]
    c0 = parts(Cm)
    f, c1 = residual(C[-2], Cm, CF[1], parts(C[-2]), c0)
    B0 = B * q1 - 2 * A * Cm - q2
    eB = ETA / 4 * (B * ab(q1) + 2 * A * ab(Cm) + a2)
    bt = B * t1
    y = (tau + bt) * UP + eB
    lo = mx((B0 - y) / (2 * A), Vm - Rm)
    hi = mn((B0 + y) / (2 * A), Vm + Rm)
    dead = lo > hi + ETA * (ab(lo) + ab(hi))
    w = (lo + hi) * 0.5
    s = mx(hi - lo, 0) * 0.5 * UP + ETA * (ab(lo) + ab(hi)) + TINY
    mark = w + Cm
    ha = 0.5 * A * s * s
    d = f + B * M1 + w * (B0 - A * w) - ha
    g = 2 * A * w - B0  # the slope of delta is -g
    h = (
        (B * ep + ha) * UP
        + 2 * eB * (ab(w) + s)
        + ETA * (ab(f) + ab(M1) + ab(w) * (ab(B0) + 3 * ab(w)) + s * ab(g))
        + ABS
    )
    use = (s < Rm) & (s < 0.5)
    v = np.where(use, w, Vm)
    y = grid(v)
    v = v - y
    y = y + Cm
    new = (y, v, np.where(use, s, Rm), arr(n, 1.0))
    dead |= ab(y) > CM
    p = w
    k = arr(n, 1.0)
    r = arr(n)
    qp = ab(w) + s
    u = k
    aq = a2
    rm = r
    hm = ha + B * (ep - eo)
    rp = r
    hp = B * eo
    last = np.empty(n)
    share = np.zeros(n, bool)
    n1 = n
    p0, k0, r0_ = p, k, r
    horizon = 48 if len(C)>=29 and len(Q)>=10 else top+1
    only_propagate=len(Q)>=10 and 30<=len(C)<=38
    transfer=len(Q)>=22 and top>JUMP and len(C)>=26
    if len(Q)>=22:Q[21]=0
    # The direct response of delta to the past error starts at b.
    # A zero here or later invalidates the record.
    if transfer:jac=arr(n,B)
    for j in range(1, top + 1):
        linear = j <= horizon
        n2 = cnt[j + 1]
        Cj, Vj, Rj, Uj = CF[j, :n1], VF[j, :n1], RF[j, :n1], UF[j, :n1]
        dd = dead[:n1]
        # v[j] = p + k z +- r, |z| <= s
        q = QF[j - 1, :n1]
        p = q * p
        p += d
        if linear:
            k = q * k
            k -= g
            ak = ab(k)
            ks = ak * s[:n1]
        r = aq * r
        r += h
        r *= UP
        rad = ks + r if linear else r
        ph = p - Vj
        aph = ab(ph)
        sm = Rj + rad
        w = sm * UP
        dd |= aph > w
        if only_propagate and j>=17 and j<stop:
            out[3][j-1,:n1]=Uj
        elif j < stop:
            u = aq * u[:n1]
            u += TF[j - 1, :n1]
            u *= UP
            np.minimum(u, Uj, out[3][j - 1, :n1])
            u = out[3][j - 1, :n1]
        if j <= 24 and not only_propagate:  # only for the splitting rule: the parts of r from the past end and from the mark
            rp = aq * rp
            rp += hp
            rm = aq * rm
            rm += hm
            if j == 24 or n2 < n1:
                share[n2 if j < 24 else 0 : n1] = (rp < 0.3 * (rm + ks))[n2 if j < 24 else 0 :]
        # the new box
        w = np.multiply(rad, UP, out[2][j - 1, :n1])
        use = w < Rj
        big = rad.max() >= 0.5
        if big:
            use &= w < 0.5
        if use.all():
            y = grid(p)
            np.subtract(p, y, out[1][j - 1, :n1])
            y = np.add(y, Cj, out[0][j - 1, :n1])
        else:
            v = np.where(use, p, Vj)
            y = grid(v)
            np.subtract(v, y, out[1][j - 1, :n1])
            y = np.add(y, Cj, out[0][j - 1, :n1])
            np.copyto(w, Rj, where=~use)
        if y.max() > CM or y.min() < -CM:
            dd |= ab(y) > CM
        if n2 < n1:  # columns that end at this site
            last[n2:n1] = rad[n2:]
            n1 = n2
            if not n2:
                break
            q, aq, p, k, ak, ks, r, rad, ph, aph, sm, Cj, Vj, Rj, Uj, d, g, h, qp, rm, rp, hm, hp = (
                x[:n2]
                for x in (
                    q,
                    aq,
                    p,
                    k,
                    ak,
                    ks,
                    r,
                    rad,
                    ph,
                    aph,
                    sm,
                    Cj,
                    Vj,
                    Rj,
                    Uj,
                    d,
                    g,
                    h,
                    qp,
                    rm,
                    rp,
                    hm,
                    hp,
                )
            )
            c0, c1 = ([x[:n2] for x in y] for y in (c0, c1))
        far = big and rad.max() > 1 or aph.max() > 3
        if far:  # fall back to the box of the site
            far = (rad > 1) | (aph > 3)
            if transfer:jac[:n2][far]=0
            p = np.where(far, Vj, p)
            if linear: k = np.where(far, 0, k)
            r = np.where(far, Rj, r)
            S1 = ab(Vj) + Rj + aq * (ab(VF[j - 1, :n1]) + RF[j - 1, :n1])
            d = np.where(far, 0, d)
            if linear: g = np.where(far, 0, g)
            h = np.where(far, S1 * UP, h)
            if linear:
                ak = ab(k)
                ks = ak * s[:n1]
            rad = ks + r if linear else r
            ph = p - Vj
            aph = ab(ph)
            sm = Rj + rad
        f, c2 = residual(CF[j - 1, :n1], Cj, CF[j + 1, :n1], c0, c1)
        w = Vj * Vj
        w *= A
        f += w
        c0, c1 = c1, c2
        b = BF[j, :n1]
        bb = ab(b)
        a3 = ab(QF[j, :n1])
        ha = rad * rad
        ha *= 0.5 * A
        sm += ab(Vj)
        fac = a3 + 9
        fac *= ETA
        y = aq * qp
        y += sm
        y *= fac
        w = aph * r
        w *= A2
        y += w
        y += ha
        h *= bb
        h += y
        w = ab(f)
        w *= 1.35e-15
        h += w
        d = b * d
        np.subtract(f, d, d)
        y = A * ph
        w = y * ph
        w += ha
        d -= w
        if linear:
            y *= 2
            y *= k
            g = b * g
            y -= g
            g = y  # -g is the slope of the new delta
        if lows[j]:
            rh = RH[j, :n1]
            ar = ab(rh)
            d += rh * p0[:n1]
            if linear: g -= rh * k0[:n1]
            h += ar * r0_[:n1]
        h *= UP
        h += ABS
        if j < 24 and not only_propagate:
            hp = bb * hp
            hm = bb * hm
            w = 0.5 * A * ks
            w += A2 * rm
            w *= ks
            hm += w
        if j == horizon:
            r = rad * UP + TINY
            h = (h + ab(g)*s[:n1])*UP + TINY
        if transfer:
            jac[:n2]*=-b
            ja=ab(jac[:n2])
            if ja.min()<1e-100 or ja.max()>1e100:jac[:n2][(ja<1e-100)|(ja>1e100)]=0
            if j==JUMP:
                J=jac[:n2]
                sl=slice(0,n2)
                # Pay for rounding the 92-factor product and for
                # replacing its exact value by the stored response.
                rem=mx(h-ab(J)*ep[sl]*(1-1.e-12),0)
                if linear and j!=horizon:rem+=ab(g)*s[sl]
                ok=(ab(J)>1.e-45)&(ab(J)<1.e60)&(ep[sl]>1.e-64)&(ep[sl]<1.e-5)
                Q[10:22,sl]=[C[-2,sl],C[-1,sl],M1[sl],q1[sl],ep[sl],Cj,CF[j+1,sl],QF[j,sl],
                    d,J,rem*UP+1e-94,np.where(ok,REUSE,0)]
                transfer=False
        p0, k0, r0_, qp, aq = p, k, r, sm, a3
    cut = (last > THETA) & share & (s > 1e-20) & (tau + B * tm > 0.5 * (tau + bt))
    return tuple(np.vstack([z[:-1], w]) for z, w in zip(X, new)) + (Q,), ~dead, cut, mark


def image(c0, r0, c1, r1):
    e = A * r1 * (2 * ab(c1) + 0.5 * r1) + B * r0
    y = 1 + B * c0 - A * (c1 * c1 + 0.5 * r1 * r1)
    l = y - e - 2e-14
    h = y + e + 2e-14
    return box(mx(l, -XB), mn(h, XB)), (l > XB) | (h < -XB)


def extend_forms(X,F,st,cols,t,TM):
    """Carry two affine terms for the new sites. Intersections affect
    the stored boxes. The forms themselves may retain a larger cover."""
    t=t.copy()
    C,V,R,U=F
    dead=np.zeros(len(t),bool)
    o=np.flatnonzero((t<TM)&(R[cols+(t-1)*st]<=THETA)&(t>=2))
    if not len(o):return t,~dead
    ix=cols[o]+(t[o]-1)*st
    x0=C[ix-st]+V[ix-st]
    x=C[ix]+V[ix]
    a0=np.zeros(len(o))
    b0=R[ix-st]
    a=R[ix]
    b=np.zeros(len(o))
    e0=e=np.full(len(o),1.e-15)
    for _ in range(EXT):
        slope=-2*A*x
        u=B*a0+slope*a
        v=B*b0+slope*b
        rad=ab(a)+ab(b)+e
        sq=0.5*A*rad*rad
        y=1+B*x0-A*x*x-sq
        w=(B*e0+ab(slope)*e+sq+1.e-13)*UP
        d=(ab(u)+ab(v)+w)*UP + 1.e-14
        lo=mx(-XB,y-d)
        hi=mn(XB,y+d)
        bad=lo>hi
        dead[o[bad]]=True
        c,r=box(lo,mx(lo,hi))
        ix+=st
        C[ix]=c
        V[ix]=0
        R[ix]=r
        t[o]+=1
        U[ix]=AHEAD[t[o]]
        ok=(d<=THETA)&(~bad)&(t[o]<TM)
        if not ok.any():break
        o,ix,x0,x,a0,a,b0,b,e0,e=(z[ok] for z in (o,ix,x,y,a,u,b,v,e,w))
    return t,~dead


def extend(X, F, st, cols, t, TM):
    """append images of the last two sites (while the last box is narrow) to the arrays F; t = number of sites after the mark"""
    t = t.copy()
    dead = np.zeros(len(t), bool)
    rows = np.arange(len(t))
    C, V, R, U = F

    def site(o, j):  # centre and radius of site j >= 0 (arrays)
        i = cols[o] + mx(j - 1, 0) * st
        z = j > 0
        a = rows[o]
        return np.where(z, C[i] + V[i], X[0][-1, a] + X[1][-1, a]), np.where(z, R[i], X[2][-1, a])

    o = np.flatnonzero((t < TM) & (R[cols + (t - 1) * st] <= THETA))
    for _ in range(EXT):
        if not len(o):
            break
        i = t[o]
        (c, r), x = image(*site(o, i - 1), *site(o, i))
        dead[o[x]] = True
        i = cols[o] + i * st
        C[i] = c
        V[i] = 0
        R[i] = mx(r, 0)
        U[i] = AHEAD[t[o]+1]
        t[o] += 1
        o = o[(r <= THETA) & ~x & (t[o] < TM)]
    return t, ~dead


def children(X):
    """one more site in the past (both signs); the new columns still need the past phase.  Returns them and their parents"""
    C, V, R, U, Q = X
    m = len(C) - 1
    c1 = C[0] + V[0]
    r1 = R[0] + 1e-15
    c2 = C[1] + V[1]
    r2 = R[1]
    y = (c2 - 1 + A * c1 * c1 + 0.5 * A * r1 * r1) / B
    d = (r2 + 2 * A * ab(c1) * r1 + 0.5 * A * r1 * r1) / B + 5e-14
    lo = mx(y - d, -XB)
    hi = mn(y + d, XB)
    new = []
    js = []
    for l, h, o in ((lo, mn(hi, 0), lo <= 0), (mx(lo, 0), hi, hi >= 0)):
        o = np.flatnonzero(o & (l <= h))
        js.append(o)
        c, r = box(l[o], h[o])
        new.append((c, 0 * c, r, np.full(len(o), PAST[m+1])))
    side = np.repeat([0,1],[len(o) for o in js])
    js = np.concatenate(js)
    code = ((Q[9,js].astype(np.intp)<<1)+side) % (1<<NS)
    K = min(EDGE, m)
    span=K+1
    if m+1>=M0+NS:span=max(span,NS)
    Y, o = relax(
        tuple(np.vstack([np.concatenate(w), z[:span,js]]) for w, z in zip(zip(*new), X)),
        [*range(1, K + 1), *range(K, 0, -1)],
        code if m+1>=M0+NS else None,
        m+2<25,
    )
    js = js[o]
    if span<len(C):
        Y=tuple(np.vstack([z,y[span:,js]]) for z,y in zip(Y,X))
    Q = Q[:, js]
    Q[9] = code[o]
    Q[7] = 0
    return Y + (Q,), js


def hull(X, m):
    C, V, R, U = X
    Y = C + V
    lo = Y - R - 1e-15
    hi = Y + R + 1e-15
    key = np.packbits(Y[: m + 1] > 0, axis=0)
    u, inv = np.unique(key, axis=1, return_inverse=True)
    inv = inv.ravel()
    l2 = np.full((len(C), u.shape[1]), 9.0)
    h2 = -l2
    u2 = 0 * l2
    for i in range(len(C)):
        np.minimum.at(l2[i], inv, lo[i])
        np.maximum.at(h2[i], inv, hi[i])
        np.maximum.at(u2[i], inv, U[i])
    c, r = box(mx(l2, -XB), mn(h2, XB))
    return c, 0 * c, r, u2


def fold(X, depth, gl=None):
    """past phase: the columns that are ready for the future pass, the two halves of the others, and the parents of both"""
    Y, S, row, at, j = past(X[:4], len(X[0]) - 1, 1e-3 if gl is None else gl)
    if len(j)==X[4].shape[1]:
        Q=X[4]
        Q[:6]=S
    else:
        Q = X[4][:, j]
        Q[:6] = S[:, j]
    X = Y + (Q,)
    row = row[j]
    at = at[j]
    bad = (row >= 0) & (Q[7] < depth)
    o = np.flatnonzero(bad)
    if not len(o):
        return X, j, None, o
    Z = take(X, o)
    Q = np.hstack([Z[4]] * 2)
    Q[7] += 1
    return take(X, ~bad), j[~bad], split(Z[:4], row[o], at[o]) + (Q,), np.hstack([j[o]] * 2)


def narrow(X):
    """two halves of every column with a past box that is still wide FAR sites after the old end"""
    m = len(X[0]) - 1
    far = FAR
    if m < far + 3:
        return X
    w = X[2][far : m - 1]
    k = w.argmax(0)
    o = np.flatnonzero((w[k, np.arange(len(k))] > WIDE) & (X[4][7] == 0))
    if not len(o):
        return X
    z = np.ones(len(k), bool)
    z[o] = False
    Y = take(X, o)
    k = k[o] + far
    Q = np.hstack([Y[4]] * 2)
    Q[7] += 1
    ST["narrow"] += len(o)
    return cat([take(X, z), split(Y[:4], k, (Y[0] + Y[1])[k, np.arange(len(o))]) + (Q,)])


def halve(X, o, w):
    """two halves of the mark box"""
    Z = take(X, o)
    Q=np.hstack([Z[4]]*2)
    Q[7]+=1
    return split(Z[:4], np.full(len(o), len(X[0]) - 1), w[o]) + (Q,)


def solve(X, F, t, tol=None, depth=None, gl=None):
    """past and future phases with splits, at most depth times in a row; t = number of sites in F.  A mark box wider than tol is split too"""
    done = []
    j = np.arange(len(t))
    depth = CLOSING if depth is None else depth
    halves = []
    for left in range(depth, -1, -1):  # no splits in the last turn
        X, i, Z, k = fold(X, 99 if left else 0, gl)
        halves = [(Z, j[k])] if Z else []
        j = j[i]
        if len(j):
            o = np.argsort(-t[j], kind="stable")
            j = j[o]
            X = take(X, o)
            T = t[j]
            Y = tuple(arr((len(F[0]), len(j)), w) if i else np.zeros((len(F[0]), len(j))) for i, w in enumerate(FILL))
            X, ok, cut, w = future(X, [z.ravel() for z in F], F[0].shape[1], j, T, Y)
            cut = cut & ok
            if tol is not None:
                cut |= ok & (X[2][-1] > tol[j]).astype(bool)
            if not left:
                cut[:] = False
            o = np.flatnonzero(cut)
            ok &= ~cut
            if len(o):
                halves.append((halve(X, o, w), np.hstack([j[o]] * 2)))
            done.append((take(X, ok), take(Y, ok), T[ok]))
        if not halves:
            break
        X = cat([h[0] for h in halves])
        j = np.concatenate([h[1] for h in halves])
    assert not halves
    if not done:
        return take(X, slice(0, 0)), take(F, slice(0, 0)), t[:0]
    X, Y, T = zip(*done)
    return cat(X), cat(Y), np.concatenate(T)


def start():
    """windows for the mark row M0, from the trivial box"""
    X = (np.zeros((2, 1)), np.zeros((2, 1)), np.array([[XB], [X0]]), np.array([[PAST[1]], [1.0]]), np.zeros((10, 1)))
    F = tuple(np.full((99, 1), w) for w in FILL)
    F[3][:] = AHEAD[1:100,None]
    t = np.array([1])
    for m in range(1, M0):
        X, j = children(X)
        t = t[j]
        L = int(t.max())
        Y, o = relax(
            tuple(np.vstack([z, w[:L, j]]) for z, w in zip(X, F)), [*range(1, m + L + 1), *range(m + L, 0, -1)]
        )
        X = tuple(z[: m + 2] for z in Y) + (X[4][:, o],)
        F = tuple(np.vstack([z[m + 2 :], np.full((99 - L, len(o)), w)]) for z, w in zip(Y, FILL))
        X, F, t = solve(X, F, t[o], np.full(len(o), 0.6 * np.exp(-0.8 * (m + 1))), 12)
        n = len(t)
        F = [z.ravel() for z in F]
        t, o = extend(X, F, n, np.arange(n), t, 99 - m)
        X = take(X, o)
        F = take([z.reshape(99, n) for z in F], o)
        t = t[o]
    m = M0
    L = min(10, int(t.min()))
    Y = hull(tuple(np.vstack([z, w[:L]]) for z, w in zip(X, F)), m)
    n = Y[0].shape[1]
    return tuple(z[: m + 1] for z in Y) + (np.zeros((10, n)),), tuple(z[m + 1 :] for z in Y), np.full(n, L)


def short_tile(X, m, p, m2, n2):
    """In the first round no residue occurs more than twice in this case.
    A full period is within the initial unpadded window. In the padded
    coordinates the six added past sites copy rows p-6 through p-1.
    """
    C,V,R,U=X
    L,n=C.shape
    g=m2-m
    top=L-int(p.min())
    assert g == 6 and n2+m+1==L and g+L<=2*int(p.min()) and top>=0
    assert L>=int(p.max())
    j=np.arange(n)
    k=p[None,:]+np.arange(-g,0)[:,None]
    c,v,r=(np.vstack([z[k,j],z]) for z in (C,V,R))
    u=np.empty_like(c)
    u[:g]=PAST[m2:m:-1,None]
    u[g:]=U
    u[m2+1:]=mn(u[m2+1:],1.)
    k=p[None,:]+np.arange(top)[:,None]
    mask=k<L
    k=mn(k,L-1)
    left=slice(g,g+top)
    y=C[:top]+V[:top]
    yn=C[k,j]+V[k,j]
    lo=mx(mx(-XB,y-R[:top]-PAD),yn-R[k,j]-PAD)
    hi=mn(mn(XB,y+R[:top]+PAD),yn+R[k,j]+PAD)
    dead=((lo>hi)&mask).any(0)
    ym,w=box(lo,mx(hi,lo))
    prefer=(R[k,j]<R[:top])
    rad=mn(R[:top],R[k,j])
    better=(w<rad)&(rad>1e-6)
    pair=(np.where(better,ym,np.where(prefer,C[k,j],C[:top])),
          np.where(better,0,np.where(prefer,V[k,j],V[:top])),
          np.where(better,w,rad))
    row,col=np.nonzero(mask)
    d=g+k[row,col]
    for z,b in zip((c,v,r),pair):
        np.copyto(z[left],b,where=mask)
        z[d,col]=b[row,col]
    ok=np.flatnonzero(~dead)
    if len(ok)==n:return (c,v,r,u),ok
    return take((c,v,r,u),ok),ok


def tile(X, m, p, m2, n2):
    """window -m2..n2 of a p-periodic sequence (p per column) from the window in X (mark row m)"""
    C, V, R, U = X
    L, n = C.shape
    P = int(p.max())
    lo = arr((P, n), -XB)
    hi = arr((P, n), XB)
    c = np.zeros((P, n))
    v = arr((P, n))
    r = arr((P, n), XB)
    Y = C + V
    j = np.arange(n)
    # Use the oldest row as residue zero. Rows before min(p) visit
    # distinct slots in every column. Compute these intersections in bulk.
    first = min(int(p.min()), L)
    s = slice(0, first)
    lo[s] = mx(-XB, Y[s] - R[s] - PAD)
    hi[s] = mn(XB, Y[s] + R[s] + PAD)
    w = R[s] < XB
    c[s] = np.where(w, C[s], 0)
    v[s] = np.where(w, V[s], 0)
    r[s] = mn(R[s], XB)
    for i in range(first, L):
        k = i % p
        lo[k, j] = mx(lo[k, j], Y[i] - R[i] - PAD)
        hi[k, j] = mn(hi[k, j], Y[i] + R[i] + PAD)
        w = R[i] < r[k, j]
        c[k, j] = np.where(w, C[i], c[k, j])
        v[k, j] = np.where(w, V[i], v[k, j])
        r[k, j] = np.where(w, R[i], r[k, j])
    ok = np.flatnonzero(~(lo > hi).any(0))
    c2, r2 = box(lo, mx(hi, lo))
    w = (r2 < r) & (r > 1e-6)
    c, v, r = np.where(w, c2, c), np.where(w, 0, v), np.where(w, r2, r)
    idx = np.arange(m-m2, m+n2+1)[:, None] % p[ok]
    u = arr((m2 + n2 + 1, n), 1.0)
    u[:m2] = PAST[m2:0:-1, None]
    u[m2+1:] = AHEAD[1:n2+1,None]
    k = min(L - m, n2 + 1)
    u[m2 - m : m2 + k] = mn(u[m2 - m : m2 + k], U[: m + k])
    return tuple(z[idx, ok] for z in (c, v, r)) + (u[:, ok],), ok


LEFT = []


def widest(X, m, p):
    """the widest box among the sites of one period before the mark: row and radius"""
    i = np.arange(len(X[0]))[:, None]
    R = np.where((i < m) & (i >= m - p), X[2].astype(float), 0.0)
    k = R.argmax(0)
    return k, R[k, np.arange(len(p))]


def regrid(X):
    """the same boxes with centres on the present grid"""
    y = grid(X[1])
    return (X[0] + y, X[1] - y) + tuple(X[2:])


def junction(X, p):
    """Filter a batch before constructing its full table modulo p.
    Relative to the padded start, rows p-1 and 0 are consecutive. Intersect
    two representatives where present, and sweep a short window.
    """
    C,V,R,_ = X
    L,n = C.shape
    # Actual start of a growth column is padded on the left by 0..PM-1.
    # Keep PM+7 rows to its right so at least 8 unpadded sites are in view.
    offset=6
    ii=np.arange(-offset,PM+7)[:,None]
    lo=np.full((len(ii),n),-XB)
    hi=np.full_like(lo,XB)
    cols=np.arange(n)
    for j in (ii,ii+p):
        ok=(j>=0)&(j<L)
        k=np.clip(j,0,L-1)
        c=C[k,cols]+V[k,cols]
        r=R[k,cols]
        np.maximum(lo,c-r-PAD,out=lo,where=ok)
        np.minimum(hi,c+r+PAD,out=hi,where=ok)
    dead=(lo>hi).any(0)
    hi=mx(lo,hi)
    # Test contractions across the join in each direction.
    rows=range(1,len(ii)-1)
    sweep(lo,hi,dead,[*rows,*reversed(rows)])
    ST["junction"]+=int(dead.sum())
    return np.flatnonzero(~dead)


def close(X, m, p, rnd, N):
    """one round for candidates of period p (one value per column): a longer periodic window; returns the survivors"""
    ST["close%d" % min(rnd, 9)] += len(p)
    if rnd==0:
        keep=junction(X,p)
        if not len(keep):
            return take(X,keep), m, p[keep]
        X, p = take(X,keep), p[keep]
    m2 = m + (6, 12, 24)[rnd] if rnd < 3 else N + 32 if rnd < 6 else 2 * N
    n2 = len(X[0]) - m - 1 if rnd < 3 else N
    i = max(m - m2, 0)
    if rnd==0 and len(X[0])+6<=2*int(p.min()):
        X,j=short_tile(X,m,p,m2,n2)
    else:
        X, j = tile(tuple(z[i:] for z in X), m - i, p, m2, n2)
    k = m2 - m if rnd < 3 else 24
    m = m2
    p = p[j]
    if len(j):
        X, j = relax(X, [*range(1, k + 6), *range(k + 5, 0, -1)])
        p = p[j]
    if not len(p):
        return X, m, p
    Q = arr((9, len(p)))
    Q[6] = p
    Q[8] = widest(X, m, p)[1] if rnd > 2 else 0
    X, F, _ = solve(tuple(z[: m + 1] for z in X) + (Q,), tuple(z[m + 1 :] for z in X), np.full(len(p), n2), depth=0 if rnd<=2 else CLOSING)
    Q = X[4]
    p = Q[6].astype(int)
    X = tuple(np.vstack([z, w]) for z, w in zip(X, F))
    if rnd > 2 and len(p):  # columns that hardly shrink are split at their widest site
        k, w = widest(X, m, p)
        z = (w > 0.5 * Q[8]) & (w > 1e-9)
        o = np.flatnonzero(z)
        if len(o):
            Y = take(X, o)
            X = cat([take(X, ~z), split(Y, k[o], (Y[0] + Y[1])[k[o], np.arange(len(o))])])
            p = np.concatenate([p[~z], p[o], p[o]])
    return X, m, p


def contacts(X,out,cols,t,q,top):
    """One row per pair of growth entry and period yet to test."""
    m=len(X[0])
    assert np.all(q==np.rint(q))
    q=q.astype(np.int64)
    counts=top-q
    h=int(counts.max())
    if h<=0:
        return np.empty(0,np.int64),np.empty(0,np.int64)
    step,o=np.nonzero(np.arange(h)[:,None]<counts)
    p=q[o]+1+step
    ST['pairs']+=len(p)
    overlap=m+t[o]-p
    assert overlap.min()>=0 and len(o)==mx(counts,0).sum()
    future=bool(p.min()>=m)
    for i in range(8):
        if not len(o):break
        pos=p+i-m
        if future:
            hit=overlap>i
            if not hit.any():break
            # Never read after t in any column. Use the final site in
            # the row of the temporary vector whose result will be ignored.
            index=mn(pos,t[o]-1)
            c=cols[o]
            stay=ab(X[0][i,o]-out[0][index,c]) <= X[2][i,o]+out[2][index,c]+1.e-14
            stay|=~hit
        else:
            stay=np.ones(len(o),bool)
            for mask,s,v,index in ((pos<0,X,o,p+i),((pos>=0)&(overlap>i),out,cols[o],pos)):
                a=o[mask]
                b=index[mask];c=v[mask]
                stay[mask]=ab(X[0][i,a]-s[0][b,c])<=X[2][i,a]+s[2][b,c]+1.e-14
        o=o[stay]
        p=p[stay]
        overlap=overlap[stay]
    return o,p


def emit_windows(X,out,cols,t,m2,jet_mode,store,W,o,p,push):
    if not len(o):return
    m=len(X[0])
    offset=m2+1-m
    sizes=((t[o]+PN-1)//PN)*PN
    first=JUMP if jet_mode else 0
    if jet_mode:assert np.all(p>=m+JUMP+2) and np.all(t[o]>JUMP)
    for n2 in np.unique(sizes):
        same=sizes==n2
        a=o[same]
        lengths=t[a]
        T=int(lengths.max())
        assert T<=n2<=384
        loc=cols[a]
        if jet_mode:
            prefix=X[4][22,a].astype(np.int64)[None,:]+np.arange(JUMP)[:,None]*W
        amount=len(a)
        blank=np.arange(first,T)[:,None]>=lengths
        window=[]
        for k,(x,w,f,z) in enumerate(zip(X,out,FILL,store)):
            box=np.empty((m2+1+n2,amount),order='C')
            box[:offset]=PAST[m2:m-1:-1,None] if k==3 else f
            box[offset:m2+1]=x[:,a]
            fwd=box[m2+1:]
            if jet_mode:z.take(prefix,out=fwd[:first],mode="clip")
            fwd[first:T]=w[first:T,loc]
            fwd[first:T][blank]=f
            fwd[T:]=f
            window.append(box)
        push((1,m2,m2+1+int(n2)),tuple(window)+(p[same][None],))

JUMP=91
LIMIT=0.36
REUSE=4


def filter_jet(X):
    """Choose between two enclosing sweeps. No test here prunes a column."""
    Q=X[4]
    old=Q[10:22]
    cm,c0,mi,qi,ei,ck,cn,qt,d,J,H,k=old
    dc=X[0][-2]-cm
    dc0=X[0][-1]-c0
    vv=ab(X[1][-1])+X[2][-1]
    scale=(ab(dc)+ab(mi)+ab(Q[0])+ab(qi*dc0)+(ab(Q[1])+ab(qi))*vv)
    err=H+ab(J)*(ab(Q[1]-qi)*vv+ETA*scale)
    limit=np.where(Q[6]>=N-10,1.5,np.where(Q[6]>=N-13,0.55,LIMIT))
    yes=(k>0)&(Q[7]==0)&(err<limit*ab(J)*Q[2])
    return yes


def jet(X,src,st,cols,t,out):
    """Change the two coordinate origins in (3) and propagate the suffix."""
    C,V,R,U,Q=X
    n=len(t)
    top=int(t[0])
    assert GROW==1 and t[-1]>JUMP and top==t.max()
    ST['jet']+=n
    ST['jsites']+=int(t.sum())-JUMP*n
    A2=2*A
    M,q0,ep=Q[:3]
    cm,c0,mi,qi,ei,ck,cn,qt,d,J,H,k=Q[10:22]
    dc=C[-2]-cm
    dc0=C[-1]-c0
    vv=ab(V[-1])+R[-1]
    mid=dc+(M-mi)-qi*dc0
    scale=ab(dc)+ab(M)+ab(mi)+ab(qi*dc0)+(ab(q0)+ab(qi))*vv
    er=(ep+ab(q0-qi)*vv+ETA*2*scale+1e-110)*UP
    dead=ab(mid)>(ei+er)*UP
    count=np.searchsorted(-t,-np.arange(top+2),side='right').tolist()
    assert (Q[6]+1>=len(C)+JUMP+2).all()
    indices=Q[22].astype(np.int64)+(JUMP-1)*st
    out[3][JUMP-1:top].fill(1.0)
    for z,znew in zip(src[:3],out):
        # Prefix belongs to the source block.
        z.take(indices,out=znew[JUMP-1],mode='clip')
    sz=top-JUMP+1
    if n>WS[0].shape[1] or sz>WS[0].shape[0]:
        WS[:]=[np.empty((max(200,sz),max(n,CHUNK))) for _ in range(8)]
    CF,VF,RF,UF,QF,BF,RH,TF=(w[:sz,:n] for w in WS)
    fs=CF,VF,RF
    for z,w in zip(fs,out):z[0]=w[JUMP-1]
    at=cols+(top-1)*st
    end=top-JUMP
    for z,w in zip(fs,src):w.take(at[:count[top]],out=z[end,:count[top]],mode='clip')
    lows=[False]*(end+1)
    for j in range(end,0,-1):
        n1=count[j+JUMP]
        n2=count[j+JUMP+1]
        if j>1:
            at-=st
            for z,w in zip(fs,src):
                w.take(at[:count[j+JUMP-1]],out=z[j-1,:count[j+JUMP-1]],mode='clip')
        q=QF[j-1]
        q[n2:n1]=0
        if not n2: continue
        b=np.add(CF[j,:n2],VF[j,:n2],BF[j,:n2])
        b*=A2
        b+=QF[j,:n2]
        bb=ab(b)
        bc=3*RF[j,:n2]+1e-12
        low=(bb<bc)&(bb<.05)
        if low.any():
            bc=mn(bc,.05)
            np.divide(B,np.where(low,np.where(b<0,-bc,bc),b),q[:n2])
            RH[j,:n2]=B-b*q[:n2]
            lows[j]=True
        else:
            np.divide(B,b,q[:n2])
    dq=qt-QF[0]
    dck=CF[0]-ck
    dcn=cn-CF[1]
    p=VF[0]
    r=RF[0]
    e=d+J*mid+dcn+qt*dck+dq*p
    scale=ab(d)+ab(J)*(ab(mid)+er)+ab(dcn)+ab(qt*dck)+(ab(qt)+ab(QF[0]))*(ab(p)+r)
    h=(H+ab(J)*er+ab(dq)*r+ETA*3*scale+1e-89)*UP
    k-=1
    qp=ab(p)+r
    c0,c1=parts(CF[0]),parts(CF[1])
    bad=None
    for j in range(1,end+1):
        n1=count[j+JUMP]
        n2=count[j+JUMP+1]
        Cj,Vj,Rj=CF[j,:n1],VF[j,:n1],RF[j,:n1]
        q=QF[j-1,:n1]
        aq=ab(q)
        prev,rprev=p,r
        p=q*p[:n1]
        p+=e
        r=aq*r[:n1]
        r+=h
        r*=UP
        ph=p-Vj
        aph=ab(ph)
        sm=Rj+r
        fail=aph>UP*sm
        dst=JUMP+j-1
        use=(r<Rj)&(r<.5)
        if bad is not None:
            use&=~bad[:n1]
            fail&=~bad[:n1]
        dead[:n1]|=fail
        if use.all():
            off=p
        else:
            off=np.where(use,p,Vj)
        g=grid(off)
        np.subtract(off,g,out=out[1][dst,:n1])
        y=np.add(g,Cj,out=out[0][dst,:n1])
        if y.max()>CM or y.min()<-CM:dead[:n1]|=ab(y)>CM
        out[2][dst,:n1]=np.where(use,r,Rj)
        # use |u| <= 1 at each omitted future site
        if not n2: break
        if n1>n2:
            p,r,ph,aph,aq,sm,Cj,Vj,e,h,qp=(v[:n2] for v in (p,r,ph,aph,aq,sm,Cj,Vj,e,h,qp))
            c0,c1=([v[:n2] for v in row] for row in (c0,c1))
        if r.max()>1 or aph.max()>3:
            z=(r>1)|(aph>3)
            if bad is None:bad=np.zeros(n,bool)
            bad[:n2]|=z
            p[z]=0
            r[z]=0
            ph[z]=0
            aph[z]=0
            sm[z]=0
            e[z]=0
            h[z]=0
        f,c2=residual(CF[j-1,:n2],Cj,CF[j+1,:n2],c0,c1)
        c0,c1=c1,c2
        f+=A*(Vj*Vj)
        b=BF[j,:n2]
        a3=ab(QF[j,:n2])
        ha=.5*A*r*r
        sm+=ab(Vj)
        w=aq*qp
        w+=sm
        w*=ETA*(a3+9)
        w+=A2*aph*r
        w+=ha
        h*=ab(b)
        h+=w
        h+=1.35e-15*ab(f)
        e=f-b*e
        e-=A*ph*ph+ha
        if lows[j]:
            rh=RH[j,:n2]
            e+=rh*prev[:n2]
            h+=ab(rh)*rprev[:n2]
        h*=UP
        h+=ABS
        qp=sm
    if bad is not None:k[bad]=0
    return X,~dead,np.zeros(n,bool),C[-1]


def potential(X,store,W,c0,t,N,steps):
    m=len(X[0])
    # The final positions in a parent may already make every larger
    # period impossible, before the child's full directional solve.
    q=X[4][6]
    l=m+t
    live=(l>=N-steps)&(q>=l-10)&(t>=111)
    out=np.ones(len(t),bool)
    a=np.flatnonzero(live)
    if not len(a):return out
    j=t[a]
    tail=c0[a]+(j-1)*W
    lo=-10
    hi=steps+1
    z=np.arange(lo,1)[:,None]
    ix=tail+z*W
    c=store[0][ix]+store[1][ix]
    r=store[2][ix]+1e-15
    fl=mx(-XB,c-r-1e-15)
    fh=mn(XB,c+r+1e-15)
    ls=[*fl]
    hs=[*fh]
    for _ in range(hi):
        d=mx(mx(ls[-1],-hs[-1]),0.)
        L=1+B*ls[-2]-A*mx(ls[-1]**2,hs[-1]**2)-2e-14
        H=1+B*hs[-2]-A*d*d+2e-14
        ls.append(np.clip(L,-XB,XB));hs.append(np.clip(H,-XB,XB))
    L,H=np.stack(ls),np.stack(hs)
    cy=X[0][:4,a]+X[1][:4,a]
    r=X[2][:4,a]
    pl=cy-r-2e-15
    ph=cy+r+2e-15
    d=mx(mx(pl[0],-ph[0]),0.)
    Lm=mx(-XB,(pl[1]-1+A*d*d)/B-5e-14)
    Hm=mn(XB,(ph[1]-1+A*mx(pl[0]**2,ph[0]**2))/B+5e-14)
    d0=np.arange(lo,hi)[:,None]
    p=l[a]+d0
    ok=(p<=N)&(p>q[a])
    ok&=(L[:-1]<=Hm)&(H[:-1]>=Lm)
    ok&=(L[1:]<=ph[0])&(H[1:]>=pl[0])
    for i in range(1,4):
        ok[:-i]&=(L[i+1:]<=ph[i])&(H[i+1:]>=pl[i])
    out[a]=ok.any(0)
    ST['tryclose']+=len(a)
    ST['nearclose']+=int((~out).sum())
    return out


def search(N, verbose=False):
    LM = N + EXTRA
    W = CHUNK
    pool = {}
    size = {}
    total = 0
    t0 = time.time()
    NF = LM - M0 + EXT
    BL = NF * W
    NB = BLOCKS
    store = tuple(np.empty(NB * BL) for _ in range(4))
    refs = {}
    free = list(range(NB))[::-1]
    length = np.zeros((NB, W), int)

    def block(b):
        return tuple(z[b * BL : (b + 1) * BL].reshape(NF, W) for z in store)

    # Growth data Q. Rows 0..5 describe the past relation at the mark,
    # 6 the last tested period, 7 the split count, 8 the suffix pointer,
    # 9 the sign word, 10..21 the residual record, 22 the prefix pointer.
    def push(key, X):
        nonlocal total
        n = X[0].shape[1]
        if n:
            pool.setdefault(key, []).append(X)
            size[key] = size.get(key, 0) + n
            total += n
            ST["waiting"] = max(ST["waiting"], total)

    def qrefs(x):return np.concatenate([x[4][8],x[4][22]]).astype(np.int64)

    def count(c, w):  # references to the blocks of the store
        if not len(c):return
        levels=np.bincount(c//BL,minlength=NB)
        assert len(levels)==NB
        for b in np.flatnonzero(levels):
            k=levels[b]
            refs[b] = refs.get(b, 0) + w * k
            if refs[b] < 0:
                raise RuntimeError("store: a block was released too early")
            if not refs[b]:
                del refs[b]
                free.append(int(b))

    def compact():
        """Move live future columns out of sparse blocks. Call between batches only."""
        # Only growth entries hold pointers. All other queue keys store full
        # windows. Reconstruct the counts independently before moving anything.
        pending = [y[4][i] for key,group in pool.items() if not key[0] for y in group for i in (8,22)]
        ptr = np.concatenate(pending).astype(np.int64)
        # Slots are numbered densely in the first row of each block.
        blk,off=divmod(ptr,BL)
        assert np.all(off<W) and np.all(ptr>=0)
        slot=blk*W+off
        mult=np.bincount(slot,minlength=NB*W).reshape(NB,W)
        assert np.array_equal(mult.sum(axis=1),np.array([refs.get(i,0) for i in range(NB)]))
        assert len(free)>=15 and not set(free).intersection(refs)
        live=np.count_nonzero(mult,axis=1)
        victims=sorted(refs,key=lambda i:live[i])[:15]
        wanted=np.zeros(NB,bool)
        wanted[victims]=True
        rows,ix=np.nonzero((mult!=0)&wanted[:,None])
        old=rows*BL+ix
        slots = len(old)
        needed = (slots+W-1)//W
        if needed >= len(victims):
            raise RuntimeError("future store full")
        moved = np.empty_like(old)
        for i in range(0,slots,W):
            b = free.pop()
            o = old[i:i+W]
            dest = b*BL + np.arange(len(o))
            moved[i:i+len(o)] = dest
            lengths = length[o//BL,o%BL]
            length[b,:len(o)] = lengths
            targets=block(b)
            # Copy to consecutive destinations. Cells beyond the length
            # are unused and can contain the last valid row.
            last=lengths-1
            assert last.min()>=0
            for row in range(int(lengths.max())):
                src_index=o+mn(last,row)*W
                for z,dst in zip(store,targets):
                    z.take(src_index,out=dst[row,:len(o)],mode="clip")
        # A single location can belong to both children, possibly many times.
        table=np.full((NB,W),-1,np.int64)
        table[rows,ix]=moved
        change=table[blk,off]
        mapped=np.where(change>=0,change,ptr)
        j=0
        for addresses in pending:
            k=j+len(addresses)
            addresses[:]=mapped[j:k]
            j=k
        updated=np.concatenate(pending).astype(np.int64)
        assert j==len(updated) and np.array_equal(updated,mapped)
        count(updated,1)
        count(ptr,-1)
        assert all(i in free for i in victims)
        free.sort(reverse=True)
        ST["packs"] += 1
        ST["moved"] += slots


    X, F, t = start()
    X=X[:4]+(np.vstack([X[4],np.zeros((13,len(X[4][0])))]),)
    X, j = children(X)
    b = free.pop()
    X[4][8] = b * BL + j
    X[4][22]=X[4][8]
    length[b, : len(t)] = t
    for z, w in zip(block(b), F):
        z[: len(w), : len(t)] = w
    count(qrefs(X), 1)
    push((0, len(X[0]), 0), X)
    while (
        size
    ):  # growth keys (0, m, stage). Stages 0/1/2 are past, full and shared-prefix. Other keys encode completion rounds.
        if ST["batches"]%400==0 and time.time()-t0>=ST['lastlog']+55:
            ST['lastlog']=int(time.time()-t0)
            print("progress",ST['lastlog'],"s",ST['batches'],"batches",ST['future'],"forward",
                  ST['done'],"completed",ST['left'],"integer",ST['retest'],"trace",file=sys.stderr,flush=True)
        if len(refs) >= 50:
            compact()
        big = [k for k in size if size[k] >= (CHUNK // 2 if k[0] > 3 else W)]
        key = max(big) if big else min(size)
        n = size.pop(key)
        total -= n
        rnd, m, k = key
        ST["batches"] += 1
        w = CHUNK // 2 if rnd > 3 else W
        pieces = pool.pop(key)
        # Consume the same FIFO prefix as concatenation followed by slicing.
        # Pending tails are disjoint from the prefix, including pointer rows.
        if n <= w:
            X = cat(pieces)
        else:
            off=0
            chosen=[]
            for i,piece in enumerate(pieces):
                k0=piece[0].shape[1]
                if off+k0>=w:
                    chosen.append(take(piece,slice(0,w-off)))
                    if off+k0>w:push(key,take(piece,slice(w-off,None)))
                    for tail in pieces[i+1:]:push(key,tail)
                    break
                chosen.append(piece)
                off+=k0
            X=cat(chosen)
            assert X[0].shape[1]==w
        if rnd==0 and k==0:
            X=tuple(np.ascontiguousarray(z) for z in X)
        if rnd:
            t1 = time.time()
            X, m, p = close(regrid(X[:4]) if rnd>1 else X[:4], m, X[4][0], rnd - 1, N)
            ST["tclose"] += time.time() - t1
            if rnd < 4:
                push((rnd + 1, m, len(X[0])), X + (p[None],))
            elif len(p):
                o = (widest(X, m, p)[1] > 1e-9) & (rnd < 60)
                push((rnd + 1, m, len(X[0])), take(X, o) + (p[o][None],))
                o = ~o
                if o.any():
                    # Never retain a large backlog of periodic windows.
                    # Exhaust the current terminal batch before growing again.
                    assert not LEFT
                    LEFT.append((p[o], m, take(X, o)))
                    ST["left"] += int(o.sum())
                    stamp=time.time()
                    project()
                    ST["integer_seconds"] += time.time()-stamp
                    if LEFT:
                        raise ArithmeticError("undecided terminal column")
            continue
        c0 = X[4][8].astype(int)
        allold=qrefs(X)
        if k == 0:
            if m>=24:
                alive=potential(X,store,W,c0,length[c0//BL,c0%BL],N,2)
                if not alive.all():
                    X=tuple(np.ascontiguousarray(z[:,alive]) for z in X)
                    if not X[0].shape[1]:
                        count(allold,-1)
                        continue
            X, _, Z, _ = fold(narrow(X), DEPTH)
            if m>21 and X[0].shape[1]:
                jt=filter_jet(X)&(X[4][6]+1>=m+JUMP+2)
                if jt.any():
                    push((0,m,2),take(X,jt))
                    push((0,m,1),take(X,~jt))
                else:push((0,m,1),X)
            else:push((0,m,1),X)
            count(qrefs(X), 1)
            if Z:
                push(key, Z)
                count(qrefs(Z), 1)
            count(allold,-1)
            continue
        t = length[c0 // BL, c0 % BL]
        o = np.argsort(-t, kind="stable")
        X = take(X, o)
        t = t[o]
        b = free.pop()
        out = tuple(z[:, : len(t)] for z in block(b))
        ST["blocks"] = max(ST["blocks"], b + 1)
        assert (t>=1).all() and t.max()<=NF
        if k==2:
            X,ok,cut,w=jet(X,store,W,c0[o],t,out)
        else:
            X, ok, cut, w = future(X, store, W, c0[o], t, out, (65 if m>=28 else None))
        cols = np.arange(len(t))
        X[4][8] = b * BL + cols
        if k!=2:X[4][22]=X[4][8]
        else:assert not cut.any()
        # A difficult column close to completion can enter the periodic
        # solver directly. Any padding uses global boxes.
        cut &= X[4][7]<2
        if m >= 41:
            cut &= m + t < N
        o = np.flatnonzero(cut & ok)
        ok &= ~cut
        length[b, : len(t)] = t
        used = []
        if len(o):
            Z = halve(X, o, w)
            push((0, m, 0), Z)
            used.append(qrefs(Z))
        if not ok.all():
            X = take(X, ok)
            cols = cols[ok]
        push_future=extend_forms if m>=24 and (t[ok]>=2).all() else extend
        t, ok = push_future(X, store, W, b * BL + cols, t[ok], LM - m + EXT)
        length[b, cols] = t
        if not ok.all():
            X = take(X, ok)
            cols = cols[ok]
            t = t[ok]
        if len(t):
            q = X[4][6]
            l = m + t
            early = (m >= 41) & (l >= N) & (l < LM)
            done = (l >= LM) | early
            ST["early"] += int(early.sum())
            top = np.where(done, N, l - LATE)
            assert int(top.max()) <= N
            m2 = -(-(m - 1) // PM) * PM
            ST["maxm"] = max(ST["maxm"], m)
            o,periods=contacts(X,out,cols,t,q,top)
            emit_windows(X,out,cols,t,m2,k==2,store,W,o,periods,push)
            q[:] = mx(q, top)
            ST["done"] += int(done.sum())
            if done.any():
                X = take(X, ~done)
            if X[0].shape[1]:
                X, _ = children(X)
                push((0, m + 1, 0), X)
                used.append(qrefs(X))
        used = np.concatenate(used).astype(int) if used else cols[:0]
        if len(used):
            count(used, 1)
        else:
            free.append(b)
        count(allold,-1)
        assert len(refs)+len(free)==NB and set(free).isdisjoint(refs)
        if verbose and ST["batches"] % verbose == 0:
            print("%.0f s" % (time.time() - t0), key, n, "waiting", total, len(size), dict(ST), flush=True)
    if refs or sorted(free) != list(range(NB)):
        raise RuntimeError("store: the counts do not close")
    return time.time() - t0


# Final test on a uniform dyadic grid. Every interval (l,h) means [l/K,h/K].
# All endpoint operations in this stage are done with Python integers.
K = 1 << 288
ZERO = (0, 0)
ONE = (K, K)
BETA = (3*K//10, -((-3*K)//10))


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[1], x[1]-y[0]


def times(x, y):
    a, b = x
    c, d = y
    z = (a*c, a*d, b*c, b*d)
    return min(z)//K, -((-max(z))//K)


def scale(x, n, d):
    assert d > 0
    a, b = n*x[0], n*x[1]
    return min(a, b)//d, -((-max(a, b))//d)


def quotient(x, y):
    if y[0] <= 0 <= y[1]:
        raise ZeroDivisionError
    return (min((K*a)//b for a in x for b in y),
            max(-((-K*a)//b) for a in x for b in y))


def mat(x, y):
    """2 by 2 interval matrices in row-major order."""
    a, b, c, d = x
    r, s, t, u = y
    return (add(times(a, r), times(b, t)), add(times(a, s), times(b, u)),
            add(times(c, r), times(d, t)), add(times(c, s), times(d, u)))


def trace_data(c, lo, hi):
    """Return an interval for trace at c, and intervals for every partial on the box.

    A node carries the center product, the box product, left (later) and
    right (earlier) children. The descent passes the complement W of a
    product P in trace(W P), using cyclic invariance.
    """
    p = len(c)

    def node(l, r):
        if l+1 == r:
            ac = scale((c[l], c[l]), -14, 5)
            ax = scale((lo[l], hi[l]), -14, 5)
            return (ac, BETA, ONE, ZERO), (ax, BETA, ONE, ZERO), None, l
        j = (l+r)//2
        X, Y = node(j, r), node(l, j)
        return mat(X[0], Y[0]), mat(X[1], Y[1]), X, Y

    partial = [None]*p

    def visit(tree, W):
        L, R = tree[2:]
        if L is None:
            partial[R] = scale(W[0], -14, 5)
        else:
            visit(L, mat(R[1], W))
            visit(R, mat(W, L[1]))

    top = node(0, p)
    visit(top, (ONE, ZERO, ZERO, ONE))
    return add(top[0][0], top[0][3]), partial


def integer_box(X, m, p, j):
    def lower(x):
        num, den = float(x).as_integer_ratio()
        return num*K//den

    def upper(x):
        num, den = float(x).as_integer_ratio()
        return -((-num*K)//den)

    lo, hi = [-2*K]*p, [2*K]*p
    for i, (c, v, r) in enumerate(zip(*(w[:, j] for w in X[:3]))):
        k = (i-m)%p
        C, R = lower(c), upper(r)
        assert C == upper(c) and R >= 0
        lo[k] = max(lo[k], C+lower(v)-R)
        hi[k] = min(hi[k], C+upper(v)+R)
    return lo, hi


def scalar_test(c, r, F, S, K=K):
    """Weighted sum of the periodic equations, including common shift."""
    p = len(c)
    # Approximate transpose solutions with terminal pairs (K,0) and (0,K).
    # The final inequality holds with any weights, even after rounding.
    a, b = [0]*(p+1), [0]*(p+1)
    a[p], b[p-1] = K, K
    shift=K.bit_length()-1
    assert (1<<shift)==K
    for i in range(p-1, 0, -1):
        z=28*c[i]
        a[i-1] = (3*a[i+1]+((-z*a[i])>>shift))//10
        b[i-1] = (3*b[i+1]+((-z*b[i])>>shift))//10
    w = [(b[0]*a[i]+(K-a[0])*b[i])>>shift for i in range(p)]
    value = sum(w[i]*F[i] for i in range(p))
    sign = 1 if value > 0 else -1
    error = 0
    for i in range(p):
        linear = ((3*w[(i+1)%p]-10*w[i-1])<<shift)-28*c[i]*w[i]
        error += abs(linear)*r[i]+14*max(0, sign*w[i])*r[i]**2
    # 10 K^2 s sum(w) appears once in the weighted sum.
    if not S:return abs(value)>error
    return (abs(value)-error)*S.denominator > 10*K*K*abs(sum(w))*S.numerator


def refine_trace(lo, hi, c, r, F, S):
    """Solve an open chain by interval elimination. Bound the remaining
    displacement by the trace condition on the whole period.
    """
    p = len(c)
    J = -((-K*S.numerator)//S.denominator)
    # e_p=e_0. Recursively build e_i in alpha_i e_{i-1}+beta_i e_0+z_i.
    rel = [None]*p
    alpha, beta, z = ZERO, ONE, ZERO
    for i in range(p-1, 0, -1):
        den = add(scale((c[i], c[i]), 14, 5), alpha)
        res = (F[i]//(10*K), -((-F[i])//(10*K)))
        sq = -((-7*r[i]*r[i])//(5*K))
        rhs = add(res, (-J-sq, J))
        alpha, beta, z = (quotient(BETA, den), quotient(sub(ZERO, beta), den),
                          quotient(sub(rhs, z), den))
        rel[i] = alpha, beta, z
    trace, gradient = trace_data(c, lo, hi)
    forms = [(ONE, ZERO)]
    D, E = gradient[0], trace
    for i in range(1, p):
        a, b, z = rel[i]
        t = add(times(a, forms[-1][0]), b)
        q = add(times(a, forms[-1][1]), z)
        forms.append((t, q))
        D = add(D, times(gradient[i], t))
        E = add(E, times(gradient[i], q))
    # Both multipliers bounded by gamma^p imply |trace| <= gamma^p+(-b/gamma)^p.
    tr = GROW**p + (-Fraction(3,10)/GROW)**p
    cap = -((-K*tr.numerator)//tr.denominator)
    e0 = quotient(sub((-cap, cap), E), D)
    for i, (t, q) in enumerate(forms):
        u, v = add(times(t, e0), q)
        lo[i] = max(lo[i], c[i]+u)
        hi[i] = min(hi[i], c[i]+v)


def separate(X, m, p, j, S):
    """Prove infeasibility for every |s| <= S, or return False."""
    lo, hi = integer_box(X, m, p, j)
    for it in range(9):
        if any(l > h for l, h in zip(lo, hi)):
            return True
        c = [(l+h)//2 for l, h in zip(lo, hi)]
        r = [h-a for a, h in zip(c, hi)]
        F = [10*K*K+3*K*c[i-1]-14*c[i]**2-10*K*c[(i+1)%p] for i in range(p)]
        if scalar_test(c, r, F, S):
            return True
        if it == 8:
            break
        if it == 0:
            ST["trace_boxes"] += 1
        ST["trace_steps"] += 1
        try:
            refine_trace(lo, hi, c, r, F, S)
        except ZeroDivisionError:
            return False
    return False


# Stage 1: an outward intersection, relative to an exactly aligned centre.
# Input rows are the sites -m through the end, with x_i=C_i+V_i+[-R_i,R_i].
# There is always an entry for each nonnegative phase 0..p-1 here.
def compressed(X,m,ps):
    C,V,R=X
    n=len(ps)
    W=int(ps.max())
    assert m+W<=len(C) and np.all(ps<=W) and np.all(ps>0)
    anchor=C[m:m+W,:]
    # This check makes the float-to-integer conversion below exact.
    test=anchor*2.0**52
    assert (np.rint(test)==test).all() and np.isfinite(test).all()
    phase=(np.arange(len(C),dtype=np.int64)[:,None]-m)%ps
    idx=(phase,np.arange(n)[None,:])
    d=C-anchor[idx]
    def nextdown(x):return np.nextafter(x,-np.inf)
    def nextup(x):return np.nextafter(x,np.inf)
    low=nextdown(nextdown(nextdown(d)+V)-R)
    high=nextup(nextup(nextup(d)+V)+R)
    assert np.isfinite(low).all() and np.isfinite(high).all()
    L=np.full((W,n),-np.inf)
    U=np.full((W,n),np.inf)
    np.maximum.at(L,idx,low)
    np.minimum.at(U,idx,high)
    # Every active residue has a finite enclosure. Unused slots stay free.
    keep=np.flatnonzero(~np.any(L>U,axis=0))
    assert np.all(np.isfinite(L)[np.arange(W)[:,None]<ps]) and np.all(np.isfinite(U)[np.arange(W)[:,None]<ps])
    return anchor,L,U,keep


def recovered(comp,p,j,K):
    A,L,H,_=comp
    # K a power of two, scaling these normal numbers cannot lose bits.
    a=(A[:p,j]*float(K)).tolist()
    lo=np.floor(L[:p,j]*float(K)).tolist()
    hi=np.ceil(H[:p,j]*float(K)).tolist()
    c=list(map(int,a))
    return [i+int(t) for i,t in zip(c,lo,strict=True)],[i+int(t) for i,t in zip(c,hi,strict=True)]



def cheap_test(comp,p,j,S):
    # Low-cost scalar projection prior to 288-bit trace refinement.
    K=1<<144
    lo,hi=recovered(comp,p,j,K)
    c=[(l+h)//2 for l,h in zip(lo,hi)]
    r=[h-l for l,h in zip(c,hi)]
    step=K.bit_length()-1
    F=[((10*K+3*c[i-1]-10*c[(i+1)%p])<<step)-14*c[i]**2 for i in range(p)]
    return scalar_test(c,r,F,S,K)


def project():
    kept = []
    for ps, m, X in LEFT:
        keep=[]
        assert np.all(ps==ps.astype(np.int64)) and np.all(ps>0) and np.all(ps<=N)
        comp=compressed(X[:3],m,ps.astype(np.int64))
        for j in comp[-1]:
            p=int(ps[j])
            S=SHIFT
            if cheap_test(comp,p,j,S):continue
            ST["retest"]+=1
            if not separate(X, int(m), p, j, S):
                keep.append(j)
        if keep:
            kept.append((ps[keep], m, take(X, keep)))
    LEFT[:] = kept

def main():
    if not __debug__ or np.finfo(np.float64).nmant != 52 or sys.float_info.rounds != 1:
        raise RuntimeError("Need assertions, binary64 and rounding to nearest")
    np.seterr(all="raise", under="ignore")
    global SUPPORT,SIGNS
    plane_certificate()
    SUPPORT=live_support()
    SIGNS=sign_support()
    global PAIRS
    del PAIRS
    print("support",ST["support"],"signs",int((SIGNS[0][0]>SIGNS[1][0]).sum()),flush=True)
    t = search(N)
    n = ST["left"]
    print("seconds %.0f, counts %s" % (t, dict(ST)), file=sys.stderr, flush=True)
    assert not LEFT
    remain = sum(len(ps) for ps, _, _ in LEFT)
    print("288-bit retests",ST["retest"],flush=True)
    print("integer tests excluded %d of %d" % (n - remain, n), file=sys.stderr, flush=True)
    print('trace refinements', ST['trace_steps'], 'on', ST['trace_boxes'], 'columns',
          file=sys.stderr, flush=True)
    assert remain == 0 and not LEFT
    print("last stage %.1f s, %d unresolved columns" % (ST["integer_seconds"], remain),
          file=sys.stderr)
    print("All real periodic points have spectral radius > 1 for periods through", N)
    print(json.dumps({"interval": ["0", "1/%d" % (N + 1)]}))


if __name__ == "__main__":
    main()
