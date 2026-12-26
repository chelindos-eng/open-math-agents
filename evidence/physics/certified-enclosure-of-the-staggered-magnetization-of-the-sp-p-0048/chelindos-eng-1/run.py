"""Rational bounds for the square-lattice staggered magnetization.
Verifier (h=6, cap=4, 2^100 fixed_dot; builds on #378515 and #375259 with re-optimized w=2 d=64 trial state). All proposed witnesses undergo exact checks. See README.md
for the finite-volume inequalities, data format and rounding rules.
"""
import json
import lzma
import os
from collections import defaultdict, Counter
from itertools import combinations, permutations, product
from fractions import Fraction as F
from functools import cache, lru_cache
from math import comb, isqrt
from operator import add as integer_add
for env in [
	"OPENBLAS_NUM_THREADS",
	"OMP_NUM_THREADS",
	"MKL_NUM_THREADS",
	"VECLIB_MAXIMUM_THREADS",
]:
	os.environ[env] = "1"
def decode92(s):
	"""Radix 92. Initial symbol gives padding, then 92 digits per 75 bytes."""
	digits = {x: j for j, x in enumerate(i for i in range(33, 127) if i not in (34, 92))}
	need((len(s) - 1) % 92 == 0 and digits[s[0]] < 75)
	out = bytearray()
	for i in range(1, len(s), 92):
		v = 0
		for c in s[i : i + 92]:
			v = v * 92 + digits[c]
		out.extend(v.to_bytes(75, "big"))
	return bytes(out[: len(out) - digits[s[0]]])
def bounds(M):
	return [int(a) + int(t) - abs(int(a)) for a, t in zip(np.diag(M), abs(M).sum(axis=1))]
MPREC = 1 << 100
M20 = (1 << 20) - 1
M40 = (1 << 40) - 1
def limbs(A):
	need(A.dtype == object)
	d0 = np.asarray(A & M40, dtype=np.int64)
	r1 = A >> 40
	d1 = np.asarray(r1 & M40, dtype=np.int64)
	top = np.asarray(r1 >> 40, dtype=np.int64)
	need(np.max(abs(top)) < 1 << 21)
	return [(d0 & M20).astype(float), (d0 >> 20).astype(float), (d1 & M20).astype(float), (d1 >> 20).astype(float), top.astype(float)]
def fixed_dot(A, B, split=False, na=range(5), nb=range(5), out_i32=False):
	X = A if isinstance(A, list) else limbs(A)
	Y = B if isinstance(B, list) else limbs(B)
	ia0 = next(iter(na))
	ib0 = next(iter(nb))
	k = X[ia0].shape[-1]
	need(0 < k <= 4096 and k == Y[ib0].shape[-2])
	m, n = X[ia0].shape[0], Y[ib0].shape[1]
	bs = set(nb)
	carry = np.zeros((m, n), dtype=np.int64)
	ds = [None] * 4
	for i in range(9):
		ps = [(j, i - j) for j in na if (i - j) in bs]
		if not ps:
			v = carry
		elif k <= 512:
			z = X[ps[0][0]] @ Y[ps[0][1]]
			for ja, jb in ps[1:]:
				z += X[ja] @ Y[jb]
			v = z.astype(np.int64) + carry
		else:
			acc = np.zeros((m, n), dtype=np.int64)
			for s in range(0, k, 512):
				e = min(s + 512, k)
				z = X[ps[0][0]][:, s:e] @ Y[ps[0][1]][s:e, :]
				for ja, jb in ps[1:]:
					z += X[ja][:, s:e] @ Y[jb][s:e, :]
				acc += z.astype(np.int64)
			v = acc + carry
		if 5 <= i < 9:
			ds[i - 5] = (v & M20).astype(np.int32 if out_i32 else np.int64)
		carry = v >> 20
	if split or out_i32:
		need(np.max(abs(carry)) < 1 << 21)
		dt = np.int32 if out_i32 else float
		return [ds[0].astype(dt), ds[1].astype(dt), ds[2].astype(dt), ds[3].astype(dt), carry.astype(dt)]
	lo = (ds[1] << 20) | ds[0]
	hi = (ds[3] << 20) | ds[2]
	return (carry.astype(object) << 80) + (hi.astype(object) << 40) + lo.astype(object)
def bond_table(w):
	I = np.eye(2, dtype=object)
	z = np.diag(np.array([1, -1], dtype=object))
	x = I[::-1]
	b = x @ z
	letters = (z, x, b)
	def eye(d):
		return np.eye(d, dtype=object)
	p = 2 ** (w + 2)
	inner = eye(p) * 0
	hor = []
	ts = []
	for i in range(w):
		for t in letters:
			o = np.kron(np.kron(eye(2 << i), t), eye(1 << (w - i)))
			if i + 1 < w:
				inner += np.kron(np.kron(eye(2 << i), np.kron(t, t)), eye(1 << (w - i - 1)))
			hor.append(o)
	for t in (0, 1):
		for y in letters + (I,):
			for a in range(4):
				e = I * 0
				e[a // 2, a % 2] = 1
				ts.append(np.kron(np.kron(e, y), eye(p // 4)) if not t else np.kron(eye(p // 4), np.kron(y, e)))
	return np.array([eye(p), inner] + hor + ts, dtype=object)
def symmetries(q):
	m = np.arange(len(q))
	for k in set(q):
		m[q == k] = np.flatnonzero(q == -k)
	a = np.array([int(format(j, "04b")[::-1], 2) for j in range(16)])
	return m, a
def image(B, m, a, s):
	return B[a][:, m][:, :, m] * s[:, None] * s
def prep(M, q, s):
	M = M / (1 << round(np.log2(np.max(abs(M)))))
	p, d, _ = M.shape
	D = np.eye(d)
	m, a = symmetries(q)
	for _ in range(500):
		E = (M @ D @ M.transpose(0, 2, 1)).sum(axis=0)
		b = np.linalg.norm(E)
		E /= b
		if np.max(abs(E - D)) < 1.0e-16:
			break
		D = E
	U = np.eye(d)
	r = np.zeros(d)
	for k in set(q):
		if k < 0:
			continue
		for sign in (-1, 1):
			t = np.flatnonzero((q == k) & (s == sign))
			x, v = np.linalg.eigh(D[np.ix_(t, t)])
			U[np.ix_(t, t)] = U[np.ix_(m[t], m[t])] = v[:, ::-1]
			r[t] = r[m[t]] = x[::-1]
	T = (U.T @ M @ U) * np.sqrt(r[None, :] / r[:, None] / b)
	return (T + image(T, m, a, s)) * 0.5, r * r
def charge(k):
	return sum((-1) ** j * ((k >> j) & 1) for j in range(24))
def dual_window(A, L, q, h, t, B):
	import gc
	d = len(q)
	n = 2 * h + 1
	cap = 4
	error = 8 * (n + 1 + 4 * cap) * d**3 * 3**cap
	need(error <= MPREC and 2 <= h <= 6)
	sig = 2 * t - 1
	groups = {int(k): np.where(q[:, None] - q[None, :] == k) for k in np.unique(q[:, None] - q[None, :])}
	need(np.max(abs(A)) <= 1 << 49)
	low = np.asarray(A & ((1 << 28) - 1), dtype=np.int64)
	high = np.asarray(A >> 28, dtype=np.int64)
	m28 = (1 << 28) - 1
	@lru_cache(maxsize=None)
	def block(k, a, b, r, s):
		u, v = groups[r]
		x, y = groups[s]
		lo = np.zeros((len(u), len(x)), dtype=np.int64)
		mid = np.zeros_like(lo)
		hi = np.zeros_like(lo)
		if r + s == sig * (a - b - (k == 2)):
			O = B[(k if k != 2 else 1), 2 * a + b]
			need(sum(abs(int(z)) for z in O.flat) <= 8)
			labels = q[u, None] + q[x]
			for f, g in zip(*O.nonzero()):
				if k == 2 and not (f & (1 << (2 - t))):
					continue
				i, j = np.nonzero(labels == charge(int(f)))
				w = int(O[f, g])
				l, hh = low[f, u[i], x[j]], high[f, u[i], x[j]]
				mm, z = low[g, v[i], y[j]], high[g, v[i], y[j]]
				lo[i, j] += w * (l * mm)
				mid[i, j] += w * (hh * mm + l * z)
				hi[i, j] += w * (hh * z)
		mid += lo >> 28
		hi += mid >> 28
		lo &= m28
		mid &= m28
		b0 = (lo & 65535) << 4
		b1 = (lo >> 16) + ((mid & 255) << 12)
		b2 = mid >> 8
		b3 = hi & M20
		b4 = hi >> 20
		need(np.max(abs(b4)) < 1 << 21)
		return [z.astype(float) for z in (b0, b1, b2, b3, b4)]
	def advance(H, side):
		V = {}
		for r, (i, j, X) in H.items():
			X = limbs(X)
			for a in range(2):
				for b in range(2):
					s = sig * (a - b) - r
					if s not in groups:
						continue
					T = [mm.T for mm in block(3, a, b, s, r)] if side else block(3, a, b, r, s)
					V.setdefault(s, []).append((i * 2 + a, j * 2 + b, fixed_dot(X, T)))
		return {s: tuple(np.concatenate(x) for x in zip(*v)) for s, v in V.items()}
	iz = np.zeros(1, dtype=int)
	def end(x, side):
		H = {0: (iz, iz, x[groups[0]][None, :])}
		U = np.eye(8, dtype=object) * 101
		for a, b in [(1, 4), (3, 6)]:
			U[a, a] = U[b, b] = 99
			U[a, b] = 20
			U[b, a] = -20
		H = advance(advance(H, side), side)
		for _ in range(cap):
			Y = advance(H, side)
			for s, (i, j, X) in H.items():
				a, b, Z = Y[s]
				V = sum(U[i[:, None] + o, a] * U[j[:, None] + o, b] for o in (0, 4))
				H[s] = i, j, (V @ Z) // 10201
		for _ in range(h - 2):
			H = advance(H, side)
		return H
	left = end(L * MPREC // sum(np.diag(L)), False)
	right = end(np.eye(d, dtype=object) * MPREC, True)
	left = {r: (i, j, limbs(X)) for r, (i, j, X) in left.items()}
	right = {r: (u, v, limbs(Y.T)) for r, (u, v, Y) in right.items()}
	p = 1 << h
	labels = charge(np.arange(p))
	cls = (labels[:, None, None] - np.arange(2)[None, :, None] + labels[None, None, :]).ravel()
	pos = np.empty(len(cls), int)
	counts = {}
	for c in np.unique(cls):
		counts[int(c)] = int(np.sum(cls == c))
		pos[cls == c] = np.arange(counts[c])
	def center(k):
		sh = int(k == 2)
		out = {c: [np.zeros((counts[c], counts[c + sh]), dtype=np.int32) for _ in range(5)] for c in counts if c + sh in counts}
		for a in range(2):
			for b in range(2):
				for r, (i, j, X) in left.items():
					s = sig * (a - b - sh) - r
					if s not in right:
						continue
					u, v, Y = right[s]
					Z = fixed_dot(X, fixed_dot(block(k, a, b, r, s), Y, True), out_i32=True)
					ir = (2 * i[:, None] + a) * p + u
					jr = (2 * j[:, None] + b) * p + v
					C = cls[ir]
					need((C + sh == cls[jr]).all())
					for c in np.unique(C):
						H = C == c
						pi, pj = pos[ir[H]], pos[jr[H]]
						for lidx in range(5):
							out[c][lidx][pi, pj] = Z[lidx][H]
		block.cache_clear()
		return out
	def as_f64(H):
		return [x.astype(float) for x in H]
	def limbs_to_float(H):
		return (H[4].astype(float) * (2.0**80) + H[3].astype(float) * (2.0**60) + H[2].astype(float) * (2.0**40) + H[1].astype(float) * (2.0**20) + H[0].astype(float)) / float(MPREC)
	def v_pair(c, tr=False):
		t3, t4 = VC[c]
		if tr:
			return [None, None, None, t3.T.astype(float), t4.T.astype(float)]
		return [None, None, None, t3.astype(float), t4.astype(float)]
	def project_bounds(H, c):
		# Symmetric diagonal dominance on V_c^T (H V_c) in 256-row strips of V_c^T!
		Wk = [x.astype(float) for x in H]
		nr = H[0].shape[0]
		Vk = v_pair(c, False)
		# Compute M = floor(H @ V_c / MPREC) into 5 int32 limbs row-by-row (256 rows)!
		M = [np.empty((nr, nr), dtype=np.int32) for _ in range(5)]
		for s in range(0, nr, 256):
			e = min(s + 256, nr)
			sub = fixed_dot([x[s:e] for x in Wk], Vk, out_i32=True, nb=(3, 4))
			for lidx in range(5):
				M[lidx][s:e] = sub[lidx]
		del Wk, Vk
		Mf = as_f64(M)
		del M
		Vct = v_pair(c, True)
		row_b = []
		for s in range(0, nr, 256):
			e = min(s + 256, nr)
			Z = fixed_dot([None if x is None else x[s:e] for x in Vct], Mf, na=(3, 4))
			# Also need Z.T rows s:e! Since H is symmetric, store symmetric part via column pass?
			row_b.append(Z)
		del Mf, Vct
		Zfull = np.concatenate(row_b, axis=0)
		del row_b
		res = [x + slack for x in bounds((Zfull + Zfull.T) // 2)]
		del Zfull
		return res
	def project_sum(H, c, f, uc, uf):
		# Compute sum max(0, |K_ij| - slack)^2 // (uc[i] * uf[j]) in 256-row strips!
		nr, nc = H[0].shape
		Wk = as_f64(H)
		Vk = v_pair(f, False)
		M = [np.empty((nr, nc), dtype=np.int32) for _ in range(5)]
		for s in range(0, nr, 256):
			e = min(s + 256, nr)
			sub = fixed_dot([x[s:e] for x in Wk], Vk, out_i32=True, nb=(3, 4))
			for lidx in range(5):
				M[lidx][s:e] = sub[lidx]
		del Wk, Vk
		Mf = as_f64(M)
		del M
		Vct = v_pair(c, True)
		sm = 0
		for s in range(0, nr, 256):
			e = min(s + 256, nr)
			K = fixed_dot([None if x is None else x[s:e] for x in Vct], Mf, na=(3, 4))
			sm += sum(max(0, abs(int(z)) - slack) ** 2 // (x * y) for row, x in zip(K, uc[s:e]) for z, y in zip(row, uf))
		del Mf, Vct
		return sm
	R = center(3)
	J = 0
	VC = {}
	P = {}
	dim = max(counts.values())
	slack = 8 * dim * (error + 1)
	for c in list(R.keys()):
		H = R.pop(c)
		_, U = np.linalg.eigh(limbs_to_float(H))
		# T = rint(U * 2^40) << 60 => only limbs 3 and 4 are nonzero!
		t40 = np.rint(U[:, ::-1] * (1 << 40)).astype(np.int64)
		del U
		t3 = (t40 & M20).astype(np.int32)
		t4 = (t40 >> 20).astype(np.int32)
		need(np.max(abs(t4)) < 1 << 21)
		del t40
		VC[c] = (t3, t4)
		nr = t3.shape[0]
		# Compute J = max row bound of V_c^T V_c in 256-row strips (exact!).
		Vt = v_pair(c, True)
		Vc = v_pair(c, False)
		for s in range(0, nr, 256):
			e = min(s + 256, nr)
			G = fixed_dot([None if x is None else x[s:e] for x in Vt], Vc, na=(3, 4), nb=(3, 4))
			for idx, row in enumerate(G):
				a_ = int(row[s + idx])
				J = max(J, a_ + sum(abs(int(z)) for z in row) - abs(a_))
		del Vt, Vc
		P[c] = project_bounds(H, c)
		need(min(P[c]) > 0)
		del H
	del R
	gc.collect()
	need(0 < J <= 4 * MPREC)
	scale = 1 << 52
	u = {c: [1 + isqrt(scale**2 * x // J) for x in row] for c, row in P.items()}
	total = 0
	for k in (0, 2):
		Kdict = center(k)
		for c in list(Kdict.keys()):
			H = Kdict.pop(c)
			f = c + int(k == 2)
			sm = project_sum(H, c, f, u[c], u[f])
			total += sm * (4 if k == 2 else 1)
			del H
		del Kdict
	del VC, P, u, left, right
	gc.collect()
	return F(total * scale**2, J**2)
def mirror_check(data):
	h, charges, sgn, vec = data
	w = 2
	d = len(charges)
	need(w == 2 and 0 <= h <= 6 and d > 0 and max(map(abs, charges)) < 20)
	q = np.array(charges, int)
	i, j = np.triu_indices(d)
	s = np.array(sgn, int)
	m, a = symmetries(q)
	M = np.zeros((16, d, d))
	M[:, i, j] = M[:, j, i] = np.array(vec).reshape(16, -1)
	M += image(M, m, a, s)
	A, p = prep(M, q, s)
	unit = 1 << 48
	A = np.rint(unit * (1.0 - 5.0e-10) * A).astype(np.int64).astype(object)
	L = np.diag(np.array([int(round(x * 2**73)) for x in p], dtype=object))
	need(min(L.diagonal()) > 0)
	ok = q[:, None] + q[None, :] == charge(np.arange(16))[:, None, None]
	need((A[~ok] == 0).all())
	need((s * s == 1).all() and (A == image(A, m, a, s)).all())
	need((m[m] == np.arange(d)).all() and (L.diagonal()[m] == L.diagonal()).all())
	col = unit**2
	P = sum(L.diagonal())
	B = bond_table(w)
	def ends(O):
		G = np.zeros((d, d), dtype=object)
		H = G.copy()
		for f, g in zip(*O.nonzero()):
			G += O[f, g] * (A[f].T @ (L.diagonal()[:, None] * A[g]))
			H += O[f, g] * (A[f] @ A[g].T)
		return G, H
	D, E = ends(B[0])
	W = np.array([isqrt((1 << 160) // v) for v in L.diagonal()], dtype=object)
	need(min(W) > 0 and max(bounds((D - L * col) * W)) <= 0)
	need(max(bounds(E - np.eye(d, dtype=object) * col)) <= 0)
	v = F(
		int(np.trace(ends(B[1])[0])) - 3 * (w - 1) * (P * col - int(np.trace(D))),
		P * col,
	)
	hq = sum(int(np.sum(G * H)) for G, H in map(ends, B[2 : 2 + 3 * w]))
	u = F(hq - 3 * w * (P * col**2 - int(np.sum(D * E))), P * col**2)
	res = dual_window(A, L, q, h, 0, B[2 + 3 * w : 18 + 3 * w].reshape(4, 4, 16, 16))
	return (v + u + res) / (4 * w)
TRIAL = b"""
9t#8JW?!I8IO)_k_wmE5.>cu9N`2jyc7m5T4ub)#Ve$v(FOgzJ<oaG=)J$|(fRa)[s2goVxRJ9'b+nV0CPA%a1PC?;>Sq[AW]=lQcT{*R7}n2$wc@d|tpFT{oCb!vH53R.$~w8XT8W{YJS.q<8*!gJ4&Oh>mvfq3-`zn}hWw^3#VxILslvFiWphFj,*ZQzJ%myXON&=ZtYv!X-4:m8YXo!INtWTIK-OY4,v+AR3wNC*+Ki[UB/5*e:cBS3#*E5&{mvaRE{3_`@&6I-U=K40vXC,T[du9G7k1`p.85[A_Q%4eki{l)-.E^G]6]!BUxm#Y_3'^EEvsNzRsxjvnD]@X@)Q_u]#+vwv?o`RKWCcnp:5g?d;iq3h=~|`ABY84QtTbZney+:KaQ|~MLkiTDF6)'SHr-}#':cF`R+HqFz7XE7mpxI+8q_$Q[=`Psn^](ze|+`m,X$eV4nTC>G<q]UHIe.']>ZU`4RWy%#1+cYas/wFIt<'EDQEB%>0a/~?fqi;!3E`glPp0!=iUKobpiin2Lk,z550TNmDY<%[%=)Z)+E*!NM#3sB:0F[[T8lYLyr]{-1z!Xzo=;8.)fR+$lvQ+UknVwx#LcH)o~nTU5`{eheS%.{2nJFhvUcN?RI-0/!nVE~f2B7T@>m1Z&w_{q7`0P-W6WVbml2nU%vLKl8W3!oq.EC)<&),e'1j0<@NX8N!w1gf:u0[_fq.d=9sQWNi6M`J[4H2cI2FxtNwX;kT@HdC)ut$0NoW41$!Q,Cu5PD?oq4aZ*MUO]6*h!a/mEc/)_3qR_Trp;f^E2MED}okf-9g)Lc*L6Ym%k#?GRphkK,kE=S3cikx^gg2fH0x]rT;fqBEoRxASWwMva}2(nIO`PP:u+]|lVO7l7[HV3>:[&r94)W9-FlGOW8#4UOcu~,kFyL7<
'BZR~*QGE<mW0oqxK6PdCryshXQJvR-!k+95i&z}GR1)(fwoaOLzybuAJ22]r+}zHh|7+%J|c7,^SFmGfB[&5=WZ;YF/g(3/2+_WL&!v5WI6ry!?5>5:~e%:hpW%!N<Vx]9%$r3WD*G`g.W-QZU-K0'/1lVK.SeIeL`uk82UV6E=jgxLyV{ESbde=KN*N/BN#)pVSsf=)MACJmV3Ul5=w7Q0#=FQpBhC=Z=do/d!][C)Lc1g{w|>WH*bTM+ZY$sz+WBzvGb<'*BaOLO=Qf%cah0HwhuYuh_z`0AI);,e-+0D~LZtemv+r$/{Fzs6:;KYR'quRUB(1mo(4]6Id0<lq~$ZK+*IOd?%:m6(:s(DOYB:#)Md~3Kr-Ep'uYxodZ)]:_FLQOJ&m@2ZCo3&Y:,Eidb~%h$,w:Z@TPk9EQ?*Fd$KV}eR7cZ,Yh`W|wzOOF7>DeR{K'6pwY3CT@'qS=rpEKX4*=+7!F8ovGG58hQQOOTWDhg>I:K9IPW[7kiS52NYY1h8F)~Lrd?p!mnULZv?SPMJ]d9Y!lFDG6E[*++?3G5OU6Mdl&f>mTJrH3+g#kWW$O8L_O;]NVPScSv^<E)H#e|2$)x0)$+</R,M60&trg>*Z-D|;}Nib4vRuh(S,o{9={]3R,'3EC;Bx`n@IpQ&tjRb'VZ`LfGom.ps$e7J;f*w&21P13'T{iv0LwGBTX{SNEN$=y}pBqz,`%$%9Vb/{fTcNpuN=_?W-K#@m8A:4_nZ1[AkgYAVv{VFVI`gHoX^a:BS8eFr[dVwGK:]B(EsnN0(iVxb/sXMW.cbAF2+hPE7|HBh2~q=[x-H!aY+5eaI<3iqKEoP6'%JUX4'x[am?,'~`8f5E3FSPDoZW?6Xwdbk+&wVOzu=1hq;s*uu5VOOr5x6CzrG.pV:V2,^bvezq06h
T'GHUe5*;,Cq2_+yhG!FAV&dt%U</O]?n?{DOUO+=RC|8iL(GD{bHe5iS1%mKnFA32f/VRkVM*[`SMZE>aT@4<wJoJ6oz7l+#wh37H@P'^9nw'<y.la#6nEX,,_w^t`}fzFc{~V?Q):ZiZA@9)UmoL!JB2>rElK;t8{f9}'psgE7@<}XByMSme0/LoRn.`f)FQ=qju;sOJxI$|q?EmIL[d~CQzh&o@&sH^}To`2&IJvjc69m2x0/p^_S+$V/]Fl1*a[_(KwTa]RJOY9S`T?Vr^=I1Eyv)Y%YKUBwH,?!gOCha$>%]Bzl,9B*JA&LH`fMIRcj{KN:$qGjU)Jeq>U7#.Fa6y-aK^Yg_)Qd/9qoPDU43g?N?c@N,?e=6R:1RSO0w|`|%xT'b3V].q8'bbMZu0DsYUTd7@%fOPk4jB|Y[NMb@3UE7NmZOqunWF^<_?7!N1^*u'q?''/.ot+0r.u{DYiwuB]:br$a^(M_J%s>'Z)<|V^'cfv%U7ViBQp|D`_[(d2:$`CJ!2roxS&%=$5|Zb~D?F&?n`O(Vd.[zRm)q^n.]miaaYB6geuBuJT1;=Ym~Jr2n)l#rX1_m.q#,3eqTxCyQxkhLkdI]SgdbP?&epCe%N8g3Kz}rV9+OlmdAWi52]P^HhAxtQ1n&o3yGhLUbeTf~+.OZ8:{{$T@U)5)6<@xb7P,/^<e9f{?iAfO8*=-#{pkuCyto?VR5O(Ny%rfkB3mXc&;A{@aYT7:ZSOh85Dib3h!YB';)tSyR=$_2)1o^25j(b|f9V<.?z!|j5R*xx1VCylZe+DRb$WlW7RfDGrf9t9n:A`gnKHH)/i&Fo3&F'Fz#vnX:?%iouy*DO5K9]*umy8|7cF`.B*<genj9_Gb{5i#>`t(Q)`N^=]SOEN=-gS5fI=q+9o6E:X~.sNX>#oD
S8(1nO]`Yq?eJ>)4!?4}X!i|.32BAPC4@J&>v{q#_y/1yq@a64~c%xNOfyi_YN/}V-xRW_qcsfwKLO#5bq=VQiGJ1y5UC0-l&->BbJfI*1|{Hu.*qq3*V(p'B>!;=C5x^aAQGHTheV1Q-kgKRBhYlGPb%RN?UE^M5F;5{u},;vn`(&i([E*+b}L)}-cHBYXEWg=$I5%YtDYEZ~MypDs|O8oj>:-(3+xW)qO$~@kUzi~7m,.4W7[)?D*WTEo%!|mRfq]@Syd||+:.+J9-z&~456?%1Bxktx|%=#A=QSSWYahi/eg^4)MI}V{HSLA58Tb@1]l/!`@MD9iUmLo[QV@jE{75i)Gx]?e3[VNY#}=>p6W<lm5C)-p`:a8391DB]k~F(M6zv4eHXl&`x_clUO'wCq3l5O=uT,3eYoC[UZ5o`zj(3c&LCSt>!M~}J0VTSd#.`,7K[S=J~/yKG?5I(YhIa'vg6mOH@GFN+oO_ke7?'5y_(hK6ecTy3T#xxo06zCKW+14Z0m,nYMu,aFyqW~6]+.)Z3l!;'qF>6d5Aecntu5n.-0mW9F?'YHa{b4-.QGn47</$Us+A)xso+qS-A{*-jaqK}-cHr/1<$6xLPe8Wr.VW+}5$Rs:TBAc4qY.>vSVE9X]1hcbL|S5uG'o-3K;5hIlu(4YF#o|$YTGc0hwSAbM]RY@1!g{|1{#Ui?-|?^g)<kUJ#.O+1Hh;C*d$j4dZgv5q-T8n/P9dXov30,@N@O(RH{+,2Wi_,B7xwdcO8$7){Om!mDo~]J(Q4WiQC9pIf'YiZ?fQt$z-nW^oU_Y1X<3?(lw7!ri:`Io=xse/(b+T')OLT;F/*D^%y:_QJAP`8_m1&*Q}clW&o?f,>n?!pes^wBcIEQ=e_YVop;X<%jFD7?(T-A=2|pei!-cnJ5+mDcoa
FUKD!d^Dt`Hv!WFyY>dm&~Nv.'fWoD&n_3$>yh2O6{{~WlRL~:zJrT.G>tv&A+po~8kd_hyAi]Jh.-%7^z)JKW=[D:[C5ancvRVC?|'66H2WsA&U8mxrzhs&psbuSJ1Nta!%CcoAP}hDLJfDI,w@3,HW/B&)YhQw$](_O^:$.W}3@jaz|ifxY2,{Vr1bUxp<mv9-nYgNr'}?Z@_s*t1F,`Uj+F%O?[E~~GI2U?$p%@g562yV6x$]{K4nogQ|{Iukk$((uE~q#ZT/om>iH~~{1V@P3gqb'.AzWUCI.?<+h7-aNNz?szbzh)AG&xa8i10G?S>zm|j;So0T~=9'q:_MvLi[DpCDrX$Ti=Md?@_fO7Be0~4u^U#e+j5BAT32|:ZA)Uw:Yb+'0xeF6'`O&cKrAXP(Je*0#>1b;DoHeAuMDg*|wd#grrG=Z*T)Z<B>xHf4Y?#0h2+iv?P}DXF`T<CESg*Z2Lq0LX(-R<W'CR7*QcO)v~{C^q8WX)J5v'O9#R(lq6RcnN;RG^%~gHhHLYB!cxN)IR+r3X3_16iWknFsOZ,!CZpi!;f~^0hu2%e[.hi,cVVR^/A{aV@Jpf%F*)H{cB2^YlkGq,`zr9V(Czm{t:L*DW$g2It'Cfe&A/V`q-e!v/A|~=llO,et=[,nnT7|#TO&yfIy^>;'J`WX:LiZy4,RvDV#Mw#('kJ-vJyV%EzE(M9X+.t)iB8EcC17(Hhr^Qo6hx)|e@'~)]HoekzSJrulk9}L`d'p2=JDJ)#3*%R[AHm,!'_?5WwwUO[EV5GA|+me3D48.R<>E3u:eA.t$c3%{M/#sZqs!(/vD{C_)%q#727U>j4Db;&%y,i60Fhdy8/}=C^N0Yqpq%i({[zQ9l]M=Vw!heJpmbcpN4=xer4E8+?'+ulRTO[Cr3e((^DMRie$
y@g2LSGF^f~%fA2>O>ip=z|1VAJD?1WNDMJ)94/G;~@E5+YYy{zCxye~4Gw@8.Zs|aDmiG?JY^h~F^MS1M6(Qs>>edx1wQK/`[V$#-+=HcO/32y.B]m'{7l,o^T:mH.Lu][,o[.%[yshC-,y0S_T$;5_Rnrt/!iR.9;GnnN82R!DSS@[H]'2D)(3ZMNnb6ztdu2=3QFx?mN$vyce7>Do$39>?w(ObCb&R5GZgo6~A|P2p4$i*,woAgA-UUO8A^nS/:LNtO22}%8YVD(2LTb{.Z4dE*mZNy'pip2fKlUnb;niGYeZE9&HT[X!|sOfAux`/8%K&g%$$##ZK2j;=/NGNB*g%vT0AXX'[%ANP^*;w<w*|tKfv,F)d?#GP.mfoe,}ViX4%]'Vpv}YYVh|[?Rc[-6rr>ni:5)))~3lMmtti^pCnN2`-Og.1q?8gH&`kbCfptWLeo*M&t!6giBv`e@M?;y=(BiJ%?F@Af`J4`x!/'7=ooeG'%7T^U6Rof!=WT8bY6aIeW!bHUEd1G/1nr;LIG;2KC*LPjT3DX`j/T!n!fA6cV%Vn$K3V0iiz#KR$}:2Npt}U`Oa<FC3uAMt!+]tvYQydPL$]Yz}yw8];R<(38v&Qcz~Dul?PO`R3Dkr];({ee@Y;)4'FUc[ED:8a>gw_GGMf+)og7!S+OUR%u$+d@yPy#.owY2I?BCV$L}!^&ph;Cd&:0=^D79/wvpoeHi;Mwl$x):=LA'X)n|=X$fNm4Hoqmj7I,_[`F9|~SXh^%8Ae&qu~sg/GanX#se)CNueC,N[ZNA6JN,y9e*DA6wj)m3VS~0mfDf$xnHzIde+gB32dF;,SZ4l?p8<f;Po67TKo~#)3{ZjJD?K3lHp|g!_o;^j~IEJB2~-)H3L-Ufe`HY}MEqKjU#y!X1Gg[F&vP<G#D9)
7g|'lhjsXVpO'[_y|TYFeg;fVC#0Us>[jyAo1!QLk$V`JT%`>pmJ3/8fH5=|DZwe&gpio??3mx=ZFmWC8fTt|CHHjKVqdD%FyEh9c=;xMgtSy)mU/EM/ozkzAv<#<u,-B->%?R6EL)A5R|)Le!o'$cy{@c^!/~_5qO(w4fp|7=58~vmd,3*{}.:pEBuUr*@^-VD28Y!+XzMzBnu}9ixu8S.[ELYNeNC|`JK:DzEIi{`*oC!tjW?!U!ndk?9~7Y8x,A/=b>S2gHM4o<B>6Ps/;$zwdRp<8#$ME>z}Tq^mLEA8nGRACCqO9.O0{Of8@;A>gQ$g+E.GFoxUSDV-gnL)4_hPfO5p6|qx-CD]AW6x{Q6~/{OI*Ug8!~<n8?LF*/c<(mAuYAmdv/oW(BvRpGxTnd4PnFfG<n~~?^?`t_T%Xf33!Twb&RO-Hr]:(`LkA;X-GRW]X<u3caJ]nrp-?L-866zkq6VBc,N]o#e-iQ-[?MjkI!V5EM*L5<~}HKW5n[c.1a(d$+p!Y9+H%ikw~U3m&MQx>:|LIzpK7/;'Ex{@]Fh^N5:v$a26^<%c(TQD:k&0Dcznbh^?zXDI)G2s<O-@@8zAh.N3o%=0a4Z#h9ITIma;U6S4=PliUh5[!3'*xH{GJ-Cf{?$IMQ]/?U([oMBt9;7wZ#5dcgA{s)e5tE.2<n%tn}-AZOSuL'4&&V>%|ru3?,drl)6eHq3ved=jx8xr[C@H)8Y6&/Q;2Xvql.yB3a5fDTFebTB~O(rD[5G/jZw!-iXohrQkVmH.`[-bB/F%2wIDn6}ob(eEhPbn+Q-W_6dO5G.H:Ks_2RL#9|7a*pwG<@b>{C[6?%F-ccCp>WIst8:zgd~mlK{b3#c^{OgYg{]emM)(%DoLqc5K/PM-MIB<!v7~wbcu&o9yi*ye7Z5?wTgl
24(W;?LrXJ?|8bF(8FcbJ*^vQ@n:K#0b?ok<X+-R!5B7ldITfB5e:8),JtX-G.R(hL2<dEm$ufp!s0v4rJ6q2:}<d)gi[MMJNhtBbW-)v-r%Jg^ac;5Up]`=-(kAYtC1%{j)f@-d$3bS5!Fq)#iXZPmLv0?WTocUn[%NT9`;UdWt4&H+Q`BOG8^O[%>tqEFo1w-u}}o8>Sn+AhM2uP3hz.P)k?Laptg3Exa1yc):)jcXRMstNz;t169T7P0@6[t<Ohwvp?~A*-)~TVpOE6]3[/}?]NH9sztnKF+|o}cjiEf^0!j~RPfN]Na;J'.ZrI&5V2O}nEfSzUioJD+6]!!Ce30,TFC|f/3m-Ddb7Cp0,BQv;cNlp8,|Oo-6(D7|-l`A!-``e%-Re.^H[oOoN'd&5{$;@fMo.qH}X#fv!)AFG(R%jq&LbYL8<?F'*(}g>;[7Bkj8X)`M|u*n=F'[S5.PE!?F=B&}tWzW`wViJ=wwN`35BKVr<nt244K7J.^X$`G,Q+|[w]17%ND*?_9;G_z@u?.g4k7f)p6Bp(*I}Auv)?NR|}00cQF,2J6WXr?i6]yBT*G{3d=PW>eXAyP?C#&}usI6mGmxMlPP#kC9Z{?WITIZEbp,DB~ENB$G-qM?0q>R4=yv4HQ8vVNE-.YD8(20&*9r]XGGh5T}kbJ[?=Cf)WuyN;IF>6`S2erF(?RG)U(<1^hgBkRYM+B^7>&4ZH+?eGbpg['*zVTETAChmjO<Xl+LwgNPW,hW6bZ3UdQbw)KWqN[Nju;nh,5&<7e|.Cj|/*6P8m}=.NS///#O=(;M,_iZY/:sG,n|T&7yvH=X|;^lQ.x9B)0<q/Ee99|j`^8m1=[2JJ.3aiX/`r>;HM@*+wpWq|C#wa:=[2ms*.pW]NE4?rDFD[5=`kT3IM/;srZ:eW,h
+9y&!Of,~heAWvsr:,hG3&qcq'oy;?y2EfGmqI6j;}A/fa!5&6!<c#0~&RIiP:_uG~@ky$&PT]5(:!%O%dXO@GH{J0|oSqubxJ[^Y[-3^2*PhplpM!qqFwG0m8158tZRKjPI9iP)LpT|;)><W#Up6RVUfM6rv@**VF&jL8x5Z7wORZ4XIbRc[cPD*lYUE]yj2N/WXK.e=K7q=UXl5^2cu9HADncxNfR./Me48l7_fv5e+5S{%4WzP{2%hf47vxaz&Av}pM^v({b{sXYhZ[z+D/jnZziXL^EeJf~0N`F3CBAEMUh`z^5*v[`h>ix[2E+Oid;YbfbD}~0>g^Z11?NiYS,$.Tmj^&I<*xA|`a.*5!*ao^q-o*gi&3gH2M)c8p}T;M@:l?wDB?nMUqE7@%@dPnl@=sxnt`YR3w%pH5Zd4DCoHsev+(%X5Z>8(jJ9@=}d>;h>&7-bm|%'ump6$)K8PS><^;5+~eO=Ts*1&#n5GiF|&q^%B<oUaqHD;NN7iySvx7KW7Bq7fFp.~Ne^-h,xQG~0x2^xHP-zXT#}ab+%}s(Kyi_{Bc$CVR|,#4w-2FJmJJ_)E/it2K:;Bo#y@[Pg1d[FfFl3gSLhexA!D/)fb,:1LH4}*F9x_xD5h5vL~9evha}IFBUT~zX|c'OQPej`VEISjmOG`+-.h`qF*COYZCVX0jp}}?r%,lM4;)>(a5xL^&0[c5W$+s@9Yqs;@mWZAAfRJuElye|E<:b,YO~)qzNM$pA01VbriZ+e6{@s++b^W8{mk8?0:L`K=TZ89r;9Q`T7[z5<]*-P^9&3{Xd*+[t)rdt'g0>[n>~9L4-&yf%DnV<P8|}Virn7r+|2_<nGM8&[}kBLS$Ye~s%M>ZjB}%0<Tw%'Ma.}f7UL2FB1nqKzWN85#qOg@OvB00h]ITbRQv.F
7Q}ob.1:GL*q+*rwJ)VxC;,X3<:#x>9tNZ(+0,[ao=Tf$o~Os4$9(zyc_Yzd%;;u8_d),zmuf}[#{5TpmI9kZ^2u]ud5KT;X_Xl4_)ky1D]H0k2K9Ewk>(P$k[nU%YbY$uM2(O(f1DrjhR$`1pG#1-XuobZyw0.~m~_4<:iiUpPrTnp'PQ&DYDAM])M`qs:}f_:'p;,u]O)H=MngMtKqZKc6rA``|^et/vaIZ>+|T:,c@-%=YP5:$o-r!)ln&|in(8p3ew<y}HV7QNahFHoH+]98i6<Qx/KpHteoYE`E~^e*g0|lr3wv5j)sbLcXT@{UC>//.ebuApDDdlh5JX7iC5'&Jt@].!?#&h~LowM}(M<+5i4)AD'=I~e~#qtJLljQ*oM4XrJ5~ot1AjqC*pgtETmthbt;tqbf?Dfd2QSl_h*:#VA)v?R@*:ji?^sGbs'#zpt`Q&&N%`RL=@QHR[/0n.kK[#=mxIp'OndeI?K@t5iK5)ZaUx!JX/@$64GD<Qn3JaX7_mar+S!_E~!kRL/6+lJ6'@ytd_Wt_Nhv(+HEgpNl:QO3%Rzx&3Bqb+'ou`Nw>yI-I6AiF+DW/XMpQ9>$X<Z12=VAE2P@!Xx.RJ(-g)+Zgh_XyO#&%~qeHXGs!FJ5k??$5kHL9T%gFp5fZ/+}EcJ[yRdK>dn{vS[1W7#/p+*<>i,8S0'5OlE;*~BSg65B+*8%[FEF>%`v{E0I$o.cr:r|)lTinTizD@^!E~8O`o2[3#k^]L3fTcCKotQ``gkY<u/L<Rk4O!o}jpOUrN~?xmw7dkdWegrx0o[:kKX3OXh~~VM5/F~i`o9oK^VyY8E?Fv?]K4>6>II'&n0t4vMyYFlVKi))QG7DQ|iSPRP5{w5#779,(@yU2>@27`xJt6U#etq61=ibX^[OVYD[U1`JD~-1
TEAX`I(x/qwo7j=X?Asz?w{NwUz>>MqNmYUd,,9=itA3QXJc5KUDlvx]VRQomC;%SGBWf.gol/&c8@*5F*W?4BW0dr.NR
"""
def strip_ceiling():
	trial = json.loads(lzma.decompress(decode92(b"".join(TRIAL.split()))))
	trial[0] = 6
	return -mirror_check(trial)
KNOT = 10**12
HARM = 10**9
RATE = 10**10
def need(ok):
	if not ok:
		raise ArithmeticError("certificate check failed")
def ceiling(a, b):
	return -((-a) // b)
@cache
def bern_weights(n):
	v = 1
	for i in range(2, n + 1):
		v *= i
	return [v // comb(n, i) for i in range(n + 1)]
def pos(p):
	"""Sufficient positivity test on the open positive ray using integer Bernstein coefficients."""
	a = list(p)
	while a and not a[-1]:
		a.pop()
	while a and not a[0]:
		del a[0]
	if not a or a[0] < 0 or a[-1] < 0:
		return False
	if min(a) >= 0:
		return True
	d = len(a) - 1
	a = [x * y for x, y in zip(a, bern_weights(d))]
	tasks = [(a, 0)]
	while tasks:
		v, depth = tasks.pop()
		if v[0] <= 0 or v[-1] <= 0:
			return False
		if min(v) >= 0:
			continue
		if depth >= 60:
			return False
		left = [v[0] << d]
		right = [v[-1] << d]
		for j in range(d - 1, -1, -1):
			v = list(map(integer_add, v, v[1:]))
			left.append(v[0] << j)
			right.append(v[-1] << j)
		tasks.append((left, depth + 1))
		tasks.append((right[::-1], depth + 1))
	return True
@cache
def cheb(i):
	if i == 0:
		return [1]
	if i == 1:
		return [0, 1]
	c = [0] + [2 * a for a in cheb(i - 1)]
	for j, x in enumerate(cheb(i - 2)):
		c[j] -= x
	return c
QCTRL = 10**23
REFINE = 3
def breakpoints(c):
	n = len(c) - 1
	need(n >= 6 and n % 2 == 0 and c[0] == KNOT and all(a > b for a, b in zip(c, c[1:])))
	need(all(a == -b for a, b in zip(c, c[::-1])))
	return list(c[: n // 2]) + list(c[n // 2 + 1 :])
@cache
def controls(c, k):
	z = breakpoints(c)
	n = len(z)
	p = cheb(k)
	d = max(2, k)
	def local(a, b):
		return [
			sum(
				t * comb(u, j) * (a + b) ** (u - j) * (a - b) ** j * (2 * KNOT) ** (d - u)
				for u, t in enumerate(p)
				if t and u >= j
			)
			for j in range(d + 1)
		]
	powers = [local(a, b) for a, b in zip([z[0]] + z, z + [z[-1]], strict=True)]
	scale = (2 * KNOT) ** d
	def nearest(x):
		r = (2 * abs(x) * QCTRL + scale) // (2 * scale)
		return r if x >= 0 else -r
	v = [nearest(a[0] - a[2]) for a in powers]
	r = [0] * (n + 1)
	steps = [0] + [a - b for a, b in zip(z, z[1:])] + [0]
	for i in range(n - 1):
		left, h, right = steps[i : i + 3]
		a = h + left
		b = h + right
		ca = (v[i] - v[i + 1]) * h * b
		cb = (v[i + 2] - v[i + 1]) * h * a
		den = 4 * a * b
		u = [p * den * QCTRL for p in powers[i + 1]]
		u[0] -= (v[i + 1] * den + ca + cb) * scale
		u[1] -= 2 * (ca - cb) * scale
		u[2] -= (ca + cb) * scale
		rad = 0
		for t in (-3, -1, 1, 3):
			rad = max(
				rad,
				sum(
					abs(sum(s * comb(j, m) * t ** (j - m) * 4 ** (d - j) for j, s in enumerate(u) if j >= m))
					for m in range(d + 1)
				),
			)
		up = ceiling(rad, 4**d * den * scale)
		for j in range(i, i + 3):
			r[j] = max(r[j], up)
	need(r == r[::-1] and v == [(-1) ** k * y for y in v[::-1]])
	return v, r
def reserves(c, w, mixed, unit=HARM):
	d = max((max(t) for t in w), default=0)
	if mixed:
		need(all((u + v) % 2 == 0 or not p for (u, v), p in w.items()))
	U = np.zeros((d + 1, d + 1), dtype=object)
	for (a, b), p in w.items():
		need(isinstance(p, int))
		U[a, b] += p
		U[b, a] += p
	vr = [controls(tuple(c), k) for k in range(d + 1)]
	D = np.array([v for v, r in vr], dtype=object).T
	R = np.array([r for v, r in vr], dtype=object).T
	C = D @ U
	A = C @ D.T
	B = abs(C) @ R.T
	E = B + B.T + (R @ abs(U)) @ R.T
	den = 2 * unit * QCTRL**2
	low = (((A - E) * RATE) // den).tolist()
	zero = [[0] * len(c) for _ in c]
	if mixed:
		neg = (((-A - E) * RATE) // den).tolist()
		return low, zero, neg, zero
	return low, zero
def qknots(c):
	z = breakpoints(c)
	a = REFINE
	return [(a - j) * x + j * y for x, y in zip(z, z[1:]) for j in range(a)] + [z[-1] * a]
def check_poly(e, t):
	a, b, k, f, g, j, d, h, l, *hi = t
	u, v, z, r, s, c, x, y = e
	p = [2 * a, u, 2 * f, r, 2 * d, x]
	q = [2 * b, v, 2 * g, s, 2 * h, y]
	w = [0, k, z, j, c, l]
	if hi:
		p.append(2 * hi[0])
		q.append(2 * hi[1])
		w.append(0)
	return p, q, w
TIME = 10**10
def polynomial_product(a, b):
	c = [0] * (len(a) + len(b) - 1)
	for i, x in enumerate(a):
		if x:
			for j, y in enumerate(b):
				c[i + j] += x * y
	return c
def profiles(data):
	cost = 0
	harmonics = []
	for a, b, (nx, ny, B) in data:
		need(a > 0 and b > 0 and nx > 0 and ny > 0)
		need(len(B) == 2 * nx * ny and len({len(v) for v in B}) == 1)
		U = defaultdict(int)
		S = defaultdict(int)
		def dot(i, j):
			return sum(x * y for x, y in zip(B[i], B[j]))
		cost += 4 * sum(dot(j, j) for j in range(2 * ny))
		for i in range(nx * ny):
			h, c = divmod(i, ny)
			for j in range(nx * ny):
				k, d = divmod(j, ny)
				p = abs(h + k - 1)
				q = abs(c - d)
				x = dot(2 * i, 2 * j)
				y = dot(2 * i + 1, 2 * j + 1)
				z = dot(2 * i, 2 * j + 1)
				r = max(p, q), min(p, q)
				t = (-1) ** (p + q)
				U[r] += HARM * (t * y - x)
				S[r] -= HARM * (1 + t) * z
		harmonics.append((a, b, U, S))
	return F(cost, TIME**2), harmonics
def test_time5(e, t):
	p, q, w = check_poly(e[:-1], t)
	a, b = t[:2]
	terms = e[-1]
	scale = [1]
	for m, n, A, B, C in terms:
		t = [m * m, 0, n * n]
		p, q, w = [polynomial_product(t, a) for a in (p, q, w)]
		for i, k in enumerate(scale):
			p[i + 2] += 2 * k * n * n * A
			q[i + 2] += 2 * k * n * n * B
			w[i + 1] += 2 * k * m * n * C
		scale = polynomial_product(t, scale)
	det = [x - y for x, y in zip(polynomial_product(p, q), polynomial_product(w, w))]
	return a >= 0 and b >= 0 and pos(p) and pos(det)
def both_edges(c, E, levels):
	n = len(c) - 1
	need(n % 2 == 0 and c[0] == KNOT and all(a > b for a, b in zip(c, c[1:])))
	need(all(a == -b for a, b in zip(c, c[::-1])))
	need(all((i + j) % 2 == 0 for k in (1, 3) for i, j in E[k]))
	def side(w, q):
		v, d, t, u = reserves(c, w, True, q)
		def pair(i, j):
			need(d[i][j] == d[n - i][n - j] and v[i][j] == v[n - i][n - j])
			need(u[i][j] == u[n - i][n - j] and t[i][j] == t[n - i][n - j])
			return v[i][j] - d[i][j], u[i][j] - t[i][j]
		return pair
	def diag(w, q):
		v, d = reserves(c, w, False, q)
		return lambda i, j: v[i][j] - d[i][j]
	w, y, z = [diag(E[k], HARM) for k in (0, 2, 4)]
	v, r = [side(E[k], HARM) for k in (1, 3)]
	data = [(a, b, diag(U, HARM * TIME**2), side(S, HARM * TIME**2)) for a, b, U, S in levels]
	for i in range(n // 2 + 1):
		for j in range(i, n - i + 1):
			p1, q1 = w(i, j), w(n - i, n - j)
			p2, q2 = y(i, j), y(n - i, n - j)
			p3, q3 = z(i, j), z(n - i, n - j)
			sols = []
			for k in [0, 1]:
				tr = [(a, b, U(i, j), U(n - i, n - j), S(i, j)[k]) for a, b, U, S in data]
				sols.append((p1, q1, v(i, j)[k], p2, q2, r(i, j)[k], p3, q3, tr))
			yield (i, j), sols
def test_pair(e, t):
	return test_time5(e[0], t) and test_time5(e[1], t)
BIG = 10**62
class Box:
	__slots__ = ("l", "u")
	def __init__(self, l, u):
		need(l <= u)
		self.l = l
		self.u = u
	def __neg__(self):
		return Box(-self.u, -self.l)
	def __add__(self, b):
		if isinstance(b, int):
			return Box(self.l + b * BIG, self.u + b * BIG)
		return Box(self.l + b.l, self.u + b.u)
	__radd__ = __add__
	def __sub__(self, b):
		return self + (-b)
	def __rsub__(self, b):
		return -self + b
	def __mul__(self, b):
		if isinstance(b, int):
			a, c = self.l * b, self.u * b
			return Box(min(a, c), max(a, c))
		p = (self.l * b.l, self.l * b.u, self.u * b.l, self.u * b.u)
		return Box(min(p) // BIG, -((-max(p)) // BIG))
	__rmul__ = __mul__
	def __truediv__(self, b):
		if isinstance(b, int):
			need(b > 0)
			return Box(self.l // b, -((-self.u) // b))
		need(b.l > 0)
		return self * Box(BIG**2 // b.u, -((-(BIG**2)) // b.l))
	def sqrt(self):
		need(self.l >= 0)
		return Box(isqrt(self.l * BIG), isqrt(self.u * BIG) + 1)
	def upper(self):
		return F(self.u, BIG)
ONE = Box(BIG, BIG)
def atan(s):
	need(0 <= s.l <= s.u <= BIG // 2)
	a = 0
	z = s
	q = -(s * s)
	for k in range(98):
		a += z / (2 * k + 1)
		z = z * q
	b = a + z / 197
	return Box(min(a.l, b.l), max(a.u, b.u))
def hats(c):
	points = qknots(c)
	n = len(points) - 1
	pi = atan((ONE * 2).sqrt() - 1) * 8
	centers = [(ONE * x) / (REFINE * KNOT) for x in points]
	integrals = []
	for i, x in enumerate(centers):
		if i == 0:
			row = [ONE * 0] * 8
		elif i * 2 > n:
			t = integrals[n - i]
			row = [pi - t[0]] + [t[j] * ((-1) ** (j + 1)) for j in range(1, 8)]
		else:
			t = ((1 - x) / (1 + x)).sqrt()
			theta = atan(t / (1 + (1 + t * t).sqrt())) * 4
			s = [ONE * 0, (1 - x * x).sqrt()]
			for _ in range(6):
				s.append(x * s[-1] * 2 - s[-2])
			row = [theta] + [s[j] / j for j in range(1, 8)]
		integrals.append(row)
	J = [[ONE * 0] * 6 for _ in c]
	B = [{} for _ in c]
	z = centers[::REFINE]
	g = [ONE * 0] + [a - b for a, b in zip(z, z[1:])] + [ONE * 0]
	for i, (l, r) in enumerate(zip(centers, centers[1:])):
		S = [(v - u) / pi for u, v in zip(integrals[i], integrals[i + 1])]
		d = i // REFINE
		x, y = z[d : d + 2]
		prev, h, nxt = g[d : d + 3]
		W = [[], [], []]
		for k in range(6):
			t = (S[abs(k - 1)] + S[k + 1]) / 2
			u = (S[abs(k - 2)] + S[k] * 2 + S[k + 2]) / 4
			a = (u - y * t * 2 + y * y * S[k]) / (h * (h + prev))
			b = (u - x * t * 2 + x * x * S[k]) / (h * (h + nxt))
			W[0].append(a)
			W[1].append(S[k] - a - b)
			W[2].append(b)
		for j, U in enumerate(W, d):
			for k, v in enumerate(U):
				J[j][k] += v
			A = (U[1] - r * U[0]) / (l - r)
			B[j][i] = B[j].get(i, 0) + A
			B[j][i + 1] = B[j].get(i + 1, 0) + U[0] - A
	return J, B
def grid_sum(c, E, table, extra=None):
	n = len(c) - 1
	J, B = hats(c)
	Q = qknots(c)
	need(len(table) == (n // 2 + 1) ** 2)
	odd = {
		("t", 1): [(1, 0)],
		("x", 2): [(1, 1), (2, 0)],
		("t", 3): [(1, 0), (1, 1), (2, 0), (2, 1), (3, 0)],
	}
	wide = len(E) == 5
	order5 = wide and len(table[0]) == 11
	if wide:
		odd["x", 4] = [(1, 1), (2, 0), (2, 2), (3, 1), (4, 0)]
		if order5:
			odd["t", 5] = [(i, j) for i in range(1, 6) for j in range(i + 1) if i + j <= 5]
	omt = {k: {r: ONE * 0 for r in rr} for k, rr in odd.items()}
	cost = alpha = ONE * 0
	need(wide and extra)
	if extra:
		correction, levels = profiles(extra)
		cost += ONE * (correction.numerator * RATE) / correction.denominator
		data = both_edges(c, E, levels)
		check = test_pair
	for ((i, j), e), p in zip(data, table):
		need(check(e, p))
		a, b, k, f, g, r, d, h, *hi = p
		if j <= 2:
			need(a == 0)
		if i + j == n:
			need(all(p[l] == p[l + 1] for l in range(0, len(p) - 1, 3)))
		need(len(p) == (11 if order5 else 9 if wide else 8))
		mult = (1 if i == j else 2) * (1 if i + j == n else 2)
		m = J[i][0] * J[j][0]
		alpha += m * (mult * k)
		def charge(u, v):
			val = 0
			for l, x in B[u].items():
				for t, y in B[v].items():
					val += (x * y * REFINE * KNOT) / (2 * REFINE * KNOT - Q[l] - Q[t])
			return val
		if a:
			cost += charge(i, j) * (mult * a)
		if b:
			cost += charge(n - i, n - j) * (mult * b)
		coeff = [(f, g), (r, 0), (d, h)]
		if wide:
			coeff.append((hi[0], 0))
		if order5:
			coeff.append((hi[1], hi[2]))
		for tag, (x, y) in zip(odd, coeff):
			for l, t in odd[tag]:
				z = (J[i][l] * J[j][t] + J[i][t] * J[j][l]) / 2
				s = (-1) ** (l + t)
				omt[tag][l, t] += ((z - m * s) * x + (z - m) * (s * y)) * mult
	return (
		cost / RATE,
		alpha / RATE,
		{k: {r: v / RATE for r, v in row.items()} for k, row in omt.items()},
	)
"""
Finite-volume spin algebra. A word is a sorted tuple (x,y,letter)
at distinct sites. Z,U=X+iY,D=X-iY are encoded as 1,2,3."""
EMPTY = ()
MAG = ((0, 0, 1),)
ENERGY_COST = 669061295
def plus(y, d, q=1):
	for w, c in d.items():
		y[w] = y.get(w, 0) + q * c
def transpose(w):
	return tuple((x, y, a if a == 1 else 5 - a) for x, y, a in w)
def sym(g, x, y):
	if g & 1:
		x = -x
	if g & 2:
		y = -y
	return (y, x) if g & 4 else (x, y)
def move(w, g=0, r=(0, 0)):
	return tuple(sorted((u + r[0], v + r[1], a) for x, y, a in w for u, v in [sym(g, x, y)]))
def mul(a, b):
	words = {(x, y): t for x, y, t in a}
	f = 1
	split = []
	for x, y, t in b:
		s = words.pop((x, y), 0)
		if not s:
			words[x, y] = t
		elif s == t:
			if s != 1:
				return
		elif s == 1:
			words[x, y] = t
			f *= 5 - 2 * t
		elif t == 1:
			words[x, y] = s
			f *= 2 * s - 5
		else:
			f *= 2
			split.append((x, y, 5 - 2 * s))
	w = [(x, y, t) for (x, y), t in words.items()]
	for m in range(1 << len(split)):
		r = w.copy()
		q = f
		for i, (x, y, k) in enumerate(split):
			if (m >> i) & 1:
				r.append((x, y, 1))
				q *= k
		yield tuple(sorted(r)), q
@lru_cache(maxsize=30000)
def geometry(points):
	images = []
	for g in range(8):
		v = sorted((sym(g, x, y), i) for i, (x, y) in enumerate(points))
		(a, b), _ = v[0]
		images.append((tuple((x - a, y - b) for (x, y), i in v), tuple(i for p, i in v)))
	support = min(s for s, t in images)
	return support, [t for s, t in images if s == support]
@lru_cache(maxsize=80000)
def key(w):
	if not w:
		return ()
	if sum((5 - 2 * a) * (-1) ** ((x + y) & 1) for x, y, a in w if a != 1):
		return None
	support, ways = geometry(tuple((x, y) for x, y, t in w))
	orientations = []
	for p in ways:
		t = tuple(w[i][2] for i in p)
		orientations.append(t)
		orientations.append(tuple(a if a == 1 else 5 - a for a in t))
	return tuple((x, y, a) for (x, y), a in zip(support, min(orientations)))
def product_row(u, v):
	ans = {}
	for w, t in mul(u, v):
		c = key(w)
		if c is not None:
			ans[c] = ans.get(c, 0) + t
	return ans
@lru_cache(maxsize=4000)
def comm(w):
	bonds = {
		tuple(sorted(((x, y), r))) for x, y, _ in w for r in [(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)]
	}
	h = {}
	for p, r in bonds:
		for i in [1, 2, 3]:
			a = (p + (i,), r + (i,))
			f = -2 if i == 1 else -1
			for v, b in mul(a, w):
				h[v] = h.get(v, 0) + b * f
			for v, b in mul(w, a):
				h[v] = h.get(v, 0) - b * f
	return {v: q for v, q in h.items() if q}
def derive(t):
	d = {}
	for w, c in t.items():
		plus(d, comm(w), c)
	return {w: x for w, x in d.items() if x}
def station(t):
	out = {}
	for w, q in t:
		for v, c in comm(tuple(w)).items():
			k = key(v)
			if k is not None:
				out[k] = out.get(k, 0) + c * q
	return out
@cache
def evol(j, b):
	if j:
		return derive(evol(j - 1, b))
	return {((0, 0, 2),): -1 if b else 1, ((0, 0, 3),): 1}
@cache
def moment(p, b, r):
	a = p // 2
	out = {}
	odd = (p + int(b)) % 2 == 1
	def supp(w):
		return {(x, y) for x, y, _ in w}
	def charge(w):
		return sum((-1 if (x + y) % 2 else 1) * (0 if t == 1 else 1 if t == 2 else -1) for x, y, t in w)
	right = [(v, q, charge(v), supp(v)) for v, q in evol(p - a, b).items()]
	for w, c in evol(a, False).items():
		t = transpose(move(w, r=r))
		sites = supp(t)
		z = charge(t)
		for v, q, d, other in right:
			if z + d or (odd and sites.isdisjoint(other)):
				continue
			plus(out, product_row(t, v), c * q)
	return {w: x for w, x in out.items() if x}
def norm(w):
	return 1 << max(0, sum(t != 1 for x, y, t in w) - 1)
def spectral_row(grid):
	knots, weights, prices, *extra = grid
	C, m, raw = grid_sum(knots, weights, prices, *extra)
	out = {(): C.upper(), MAG: F(m.l + m.u, 2 * BIG)}
	out[()] += F(m.u - m.l, 2 * BIG)
	for p, terms in enumerate(weights):
		for r, q in terms.items():
			plus(out, moment(p, p % 2 == 1, r), F(q, 4 * 8**p * HARM))
	for (name, p), terms in raw.items():
		for r, z in terms.items():
			mult = len({sym(g, *r) for g in range(8)})
			t = moment(p, name == "x", r)
			den = 2 * BIG * 4 * 8**p
			out[()] += F(mult * (z.u - z.l) * sum(norm(s) * abs(v) for s, v in t.items()), den)
			plus(out, t, F(mult * (z.u + z.l), den))
	return out
from array import array
def gram_groups(words, i, j, v):
	@cache
	def pattern(sites):
		def image(g):
			q = sorted(act(g, p) for p in sites)
			return tuple(x - q[0] for x in q)
		return min(map(image, range(8)))
	groups = {}
	for a, w in enumerate(words):
		key = pattern(tuple(sorted(t for e in w for t in e))) if 1 < len(w) < 4 else a
		groups.setdefault(key, []).append(a)
	A = np.zeros((len(groups), 15), dtype=np.int32)
	t = np.zeros(len(words), dtype=np.int32)
	p = np.zeros_like(t)
	for k, L in enumerate(groups.values()):
		A[k, : len(L)] = L
		t[L] = k
		p[L] = range(len(L))
	s = t[i].astype(np.int64) * (int(j.max()) + 1) + j
	order = s.argsort(kind="stable")
	key, row, col, vals = s[order], i[order], j[order], v[order]
	return A, t, p, key, row, col, vals
def group_inverse(stencil, diag, w, active):
	A, t, p, key, row, col, vals = stencil
	H = np.zeros(len(A) * 225)
	for h in range(1, 15):
		u = np.flatnonzero(key[h:] == key[:-h])
		a = row[u]
		k = (15 * t[a] + p[a]) * 15 + p[row[u + h]]
		H += np.bincount(k, vals[u] * vals[u + h] * w[col[u]], minlength=len(H))
	H = H.reshape(-1, 15, 15)
	H += H.transpose(0, 2, 1).copy()
	D = np.zeros_like(A, dtype=float)
	D[t, p] = active / np.sqrt(diag)
	H *= D[:, :, None] * D[:, None, :] * 0.996
	H[:, np.arange(15), np.arange(15)] = 1.0
	U = np.linalg.inv(H)
	U *= D[:, :, None] * D[:, None, :]
	return lambda v: np.einsum("ijk,ik->ij", U, v[A])[t, p]
class SumsOfSquares:
	"""Collect integer coefficients of the independent entries of the Gram matrices."""
	def __init__(self):
		self.words = {}
		self.i = array("i")
		self.j = array("i")
		self.val = array("q")
		self.n = 0
		self.factors = []
	def append(self, terms):
		for w, t in terms.items():
			if t:
				self.i.append(self.words.setdefault(w, len(self.words)))
				self.j.append(self.n)
				self.val.append(t)
		self.n += 1
	def guesses(self, rhs, ignore, scale, prec, passes, ridge, protect, unit=None):
		i = np.asarray(self.i, dtype=np.intp)
		j = np.asarray(self.j, dtype=np.intp)
		v = np.asarray(self.val, dtype=float)
		def apply(z):
			return np.bincount(i, v * z[j], minlength=len(self.words))
		def transpose(z):
			return np.bincount(j, v * z[i], minlength=self.n)
		b = np.array([-float(rhs.get(w, 0)) / scale for w in self.words])
		test = np.array([w not in ignore for w in self.words])
		factors = [np.array(a, dtype=float) * 2.0 ** (-p) for a, p in zip(self.factors, prec, strict=True)]
		pairs = [np.tril_indices(len(a)) for a in factors]
		cut = np.cumsum([0] + [len(a) for a, c in pairs])
		need(cut[-1] == self.n)
		sym = [np.where(a == c, 1.0, 2.0) for a, c in pairs]
		old = 0.0
		stencil = gram_groups(self.words, i, j, v) if unit else None
		for steps in passes:
			data = []
			diags = []
			rows = []
			for k, (A, (p, q)) in enumerate(zip(factors, pairs)):
				r = A @ A.T
				rows.append(r[p, q] * sym[k])
				e, x = np.linalg.eigh(A.T @ A)
				t = (x * (1 / np.sqrt(1 + np.maximum(0, e) / ridge))) @ x.T
				u = A @ t
				s = 4.0 * protect[k] ** 2
				g = np.sum(u * u, axis=1) * s
				diags.append(g[p] + g[q])
				data.append((t, u, s))
			diag = np.bincount(i, v * v * np.concatenate(diags)[j], minlength=len(b))
			active = (diag > 1.0e-38) & test
			diag[~active] = 1.0
			def tangent(y, output=False):
				z = transpose(y)
				out = []
				for k, ((p, q), (t, u, s)) in enumerate(zip(pairs, data)):
					M = np.empty((len(u), len(u)))
					M[p, q] = M[q, p] = z[cut[k] : cut[k + 1]]
					a = (M @ u) * (0.5 * s)
					if output:
						out.append(a @ t)
					else:
						h = a @ u.T
						out.append((h[p, q] + h[q, p]) * sym[k])
				if output:
					return out
				return apply(np.concatenate(out))
			diff = b - apply(np.concatenate(rows))
			diff[~active] = 0.0
			if unit:
				pre = group_inverse(stencil, diag, np.concatenate(diags), active)
			else:
				def pre(x):
					return x / diag
			direction = pre(diff)
			old = diff @ direction
			y = np.zeros_like(b)
			if unit:
				total = 0.0
				acc = np.zeros_like(b)
			for _ in range(steps):
				if old < 1.0e-39:
					break
				h = tangent(direction) + (2e-06 if unit else 1.0e-6) * diag * direction
				h[~active] = 0.0
				step = old / (direction @ h)
				y += step * direction
				diff -= step * h
				z = pre(diff)
				cur = diff @ z
				if unit:
					mass = 1.0 / max(1.0e-50, cur)
					total += mass
					acc += mass * y
				direction = z + cur / old * direction
				old = cur
			if unit and total:
				y = acc / total
			factors = [f + x for f, x in zip(factors, tangent(y, True))]
		return [[[round(float(v) * (unit or scale**0.5)) for v in row] for row in f] for f in factors]
	def exact(self, out, witness):
		need(len(witness) == len(self.factors))
		dots = []
		for block, A in zip(witness, self.factors):
			need(len(block) == len(A) and len({len(v) for v in block}) == 1)
			need(all(type(v) is int for c in block for v in c))
			for i, r in enumerate(block):
				for j, q in enumerate(block[: i + 1]):
					dots.append(sum(a * b for a, b in zip(r, q)) * (1 if i == j else 2))
		need(len(dots) == self.n)
		totals = [0] * len(self.words)
		for i, j, z in zip(self.i, self.j, self.val, strict=True):
			totals[i] += z * dots[j]
		for w, i in self.words.items():
			if totals[i]:
				out[w] = out.get(w, 0) + totals[i]
UPPER_BITS = 16
UPPER_PASSES = (90, 120, 165)
UPPER_RIDGE = 3e-06
def local_upper(forms, out, alpha):
	bank = SumsOfSquares()
	for kind, grp, chi, words, vecs in forms:
		if grp == "Y":
			need(kind in ("R", "H+", "H-", "J+", "J-") and chi in [0, 2])
			group = [0, 2]
		else:
			need(kind == "M" and grp == "D4" and chi in [0, 2, 3, 4, 7])
			group = range(4) if chi == 2 else range(8)
		need(len(vecs) == len(words))
		if kind != "M":
			need(all(x <= 0 for w in words for x, y, a in w))
		signs = [(-1) ** ((chi & t).bit_count()) for t in group]
		bank.factors.append(vecs)
		allv = []
		for w in words:
			orbit = [move(w, t) for t in group]
			if kind != "M":
				orbit = [move(v, 1, (1, 0)) for v in orbit]
			allv.append(orbit)
		for i, u in enumerate(words):
			if kind == "M":
				u = transpose(u)
			for j in range(i + 1):
				c = {}
				for v, k in zip(allv[j], signs):
					plus(c, product_row(u, v), k * len(group))
					if kind[0] in "HJ":
						z = move(transpose(v) if kind[0] == "J" else v, 0, (1, 0))
						sign = 1 if kind[1] == "+" else -1
						plus(c, product_row(u, z), sign * k * len(group))
				bank.append(c)
	guess = bank.guesses(
		out,
		{(), MAG},
		alpha,
		[UPPER_BITS] * len(forms),
		UPPER_PASSES,
		UPPER_RIDGE,
		[1.0] * len(forms),
	)
	bank.exact(out, guess)
import numpy as np
def transition(a, b):
	need(len(a) == len(b))
	off = []
	diagonal = []
	for (x, y, i), (s, t, j) in zip(a, b):
		need((s, t) == (x, y) and i in (2, 3) and j in (2, 3))
		if i != j:
			off.append((x, y, i))
		else:
			diagonal.append((x, y, 5 - 2 * i))
	out = {}
	for mask in range(1 << len(diagonal)):
		w = off.copy()
		q = 1
		for t, (x, y, sgn) in enumerate(diagonal):
			if (mask >> t) & 1:
				w.append((x, y, 1))
				q *= sgn
		k = key(tuple(sorted(w)))
		if k is not None:
			out[k] = out.get(k, 0) + q
	return out
def putbits(s, positions):
	return sum(((s >> j) & 1) << i for j, i in enumerate(positions))
def four_blocks(C, q):
	sites = range(16)
	states = np.array([i for i in range(1 << 16) if (i ^ 0x5A5A).bit_count() == 8 - q], dtype=np.int64)
	k = np.full(1 << 16, -1, dtype=np.int64)
	k[states] = np.arange(len(states))
	swap = putbits(states, [4 * (i % 4) + i // 4 for i in sites])
	a = putbits(states, reversed(range(16)))
	b = putbits(swap, reversed(range(16)))
	sy = np.stack([states, swap, a, b])
	rep = sy.min(axis=0)
	which = sy.argmin(axis=0)
	fixed = sy == states
	size = 4 // fixed.sum(axis=0)
	r = np.flatnonzero(rep == states)
	edges = []
	for start in [0, 1, 4, 5]:
		ind = [start + i * 4 + j for i in range(3) for j in range(3)]
		old = states[r] & ~sum(1 << i for i in ind)
		src = sum(((states[r] >> i) & 1) << j for j, i in enumerate(ind))
		tgt = old[:, None] + putbits(np.arange(512), ind)[None, :]
		row, col = np.nonzero(k[tgt] >= 0)
		edges.append((k[tgt[row, col]], row, C[src[row], col]))
	for h in range(4):
		chi = np.array([(-1) ** ((h & x).bit_count()) for x in range(4)])
		valid = np.all(~fixed | (chi[:, None] > 0), axis=0)
		chosen = r[valid[r]]
		if not len(chosen):
			continue
		ix = np.full(len(states), -1)
		ix[chosen] = np.arange(len(chosen))
		loc = ix[k[rep]]
		G = np.zeros((len(chosen), len(chosen)), dtype=np.int64)
		for b, c, v in edges:
			i = loc[b]
			j = ix[r[c]]
			sel = (i >= 0) & (j >= 0)
			a = v * chi[which[b]] * size[r[c]]
			np.add.at(G, (i[sel], j[sel]), a[sel])
		need(np.array_equal(G, G.T))
		yield h, G, size[chosen]
def dominance(H):
	n = len(H)
	need(n < 4096)
	H = H.copy()
	d = np.diag_indices(n)
	H[d] -= 1 << 23
	L = np.linalg.cholesky(H * 2.0**-44)
	need(np.isfinite(L).all() and np.max(np.abs(L)) < 3.99)
	z = np.tril(np.rint(L * 2.0**35).astype(np.int64))
	del L
	P = (z + (1 << 16)) >> 17
	Q = (z - (P << 17)).astype(np.float64)
	P = P.astype(np.float64)
	need(np.max(np.abs(P)) <= 2**20 and np.max(np.abs(Q)) <= 2**16)
	H[d] += 1 << 23
	need(np.array_equal(H, H.T))
	for i in range(0, n, 320):
		j = min(n, i + 320)
		a, b = P[i:, :j], Q[i:, :j]
		c, d0 = a[: j - i].T, b[: j - i].T
		h = H[i:, i:j]
		h -= (a @ c).astype(np.int64) << 8
		h -= ((a @ d0).astype(np.int64) + (b @ c).astype(np.int64)) >> 9
		h -= (b @ d0).astype(np.int64) >> 26
		H[i:j, j:] = H[j:, i:j].T
	need(np.max(np.abs(H)) < 2**49)
	excess = 2 * H.diagonal() - np.abs(H).sum(axis=1) - 2 * n
	need(np.min(excess) > 0)
	return int(np.min(excess))
def patch_orbits():
	ids = np.arange(512)
	pop = np.array([(int(i) ^ 170).bit_count() for i in ids])
	i, j = np.where(pop[:, None] == pop)
	rep = i * 512 + j
	for g in range(8):
		def index(r):
			x, y = sym(g, r // 3 - 1, r % 3 - 1)
			return 3 * (x + 1) + y + 1
		p = putbits(ids, [index(t) for t in range(9)])
		rep = np.minimum(rep, np.minimum(512 * p[i] + p[j], 512 * p[j] + p[i]))
	vals, inv, cnt = np.unique(rep, return_inverse=True, return_counts=True)
	return i, j, vals, inv, cnt
def read_window(encoded):
	i, j, vals, inv, cnt = patch_orbits()
	b = lzma.decompress(decode92(b"".join(encoded.split())))
	need(len(b) == 6 * len(vals))
	y = np.zeros(len(vals), dtype=np.int64)
	for plane in reversed(np.frombuffer(b, dtype=np.uint8).reshape((6, -1))):
		y = (y << 8) + plane
	u = (y >> 1) ^ (-(y & 1))
	need(np.max(np.abs(u)) < 2**46)
	C = np.zeros((512, 512), dtype=np.int64)
	C[i, j] = u[inv]
	need(np.array_equal(C, C.T))
	return C, list(zip(vals.tolist(), u.tolist(), cnt.tolist()))
def overlap(out, alpha, encoded, bias):
	C, terms = read_window(encoded)
	need(abs(bias) < 2**44)
	for q in range(9):
		for h, G, size in four_blocks(C, q):
			G[np.diag_indices(len(G))] -= size * bias
			dominance(G)
	def state(i):
		return tuple((r // 3 - 1, r % 3 - 1, 2 + ((i >> r) & 1)) for r in range(9))
	for index, u, n in terms:
		a, b = divmod(index, 512)
		if u:
			plus(out, transition(state(a), state(b)), F(alpha * u * n, 1 << 51))
	plus(out, {(): -bias}, F(alpha, 1 << 44))
WINDOW = b"""
Pt#8JW?!I8IO)_k_wmE5.7Z#h1FPLDZB([>S0Vad`Cvv'6kvhgG#)kt@+.Ol=y)/Gu)I%9|:ZoRFvJihZn/`[opgT25yK*&N`PLYRK;.ooPSo/_[/fh-l?G{]_m-&bpqEZLh[i{J|lkuw^R{NVQ:WI)f!8.N!5;?XORwr=aGd12Sap}^szaHP42#i:v4l~&#rQ[*u{6pH[/E=/sFef<oJP:7vd!~ry,`4o85nP0~X~Z<BFyY7?a|HebTRj^AR(^r+go7xc1V`uJ3E5TKkMBc&f9+.u`60*^WRsn30sm?YCl@I:N+#x!BA[Oa.ce8Bx5^!4*C=)GN0dQY5uRdKLIg,}Z;P!.q7a8;()+,7y]7&IQprj!]LR#{-#,/Y->oo+~'g4fdv-)Mmx6!C%D^`HdF[~a#g<GSYX'^Ww;0gJ$piNPzXBnFlAZ9|e;W(Bo}I>=L`j'7!5U8PxKHq$&WwdvsIY+v$<>{M,&,KxOKGQW-c'iaccC)v(=!tjK3,pC9D#9ZONsQA'7S'.c/!(JwgDl?T.]*/R!?[b:W(1XiO+]Ej%|,>f=6795C`zArok[.wL/!e=}%m%xPi%bk0e<d/.q.NdonNmr[!nb&-s>sqH~0l^v+ZnPM|{U0hYmBqm_;)d;K@30rP!42~R5RDK8b%.:IxNcDSGOLh@yhSPO]rpbPGpWX%ixk6H:E@j2*4hYpwkU%=S:Jw(-Uo&`8rzI]o@g:77rMx!V0(1d;a4v5F*+_vA!H(O#oEuX$:8kYWZ`H*LoPTi1c1pQC#$^%=?k1!a_G7J+}6`<n+`-v[sXMXHOj4LxnElD%hary?RU@Lo_a)SX<YS,|G/QNr=A.KPk-9-CC?C/c^Tc@`svywP<XH=H?G23!TP9@Di~3uO&Bj$|q/D&Jo'H7N+XV|He;<o]MYR2oBj+4
{*7D.|I)B&_[Jn{e>jE.86co`/_?w'8BoXbV>[&$Ckll5M&A_/Tl+Wle+D?~nJpKQ$.&pYc.F@sr<M$`qEwGbNx^m|Qcj.u#MG]2J(j4^'}!ZZzLh24'p(x~h#M5WR5N!T=&$EH6Q[+9xUYc<V(gT/2E5-/}g8CIR'._D'm0J<3!:I!R88@{stO4X#gK%`|1_._Er=,RmLGB3+D<(1yf&L2Ej;%vsYH9y9zf99JLlEl<MZe)5Y`e+'10Xb340kt%+F=Jn9!@wG2`bXaIhT&S9al'_5^h<@vmbU&#u7gE!!l+E+F5xbr&<0i.[.9J`FV[lYRoAT@ah5%SP4rP~x=|R9W7XVzok{'y|%|Jd[B^89st7J+[rNR0cuF#e#+<oQ)~m9N`}k^%JytEQ/&8N$q.w#r!TR{4_dc&g]@1O+-YE6n)fxt2YOTkJ<Ro:Ys/ld3}Aw{Kk%HsudpY{*>ik#kvA%@y}yH'u5j_VD54jG=-=7cJT#Xy-GzSR:zJZYI(^8$E(xY:T_6*TxtU2xM#lUFo0%8:tkQ=(F'@cP5+'*O{@Ybb-us]m.Q{&SZSahUs%{Hmfe9c&q~&&I|k?tzQ&8-Wlk)X0Q%)(35i8$zcC9v0@<KKDB2dA-xFmI^.Pf#[Lkg>D;k0[cmf@/JCu,z'HSHRe$,g/}X6<t&I,Dh^to!|6b7C)MRvJr~AwXmqoX~;%R]wiesCf4x?kDRl|]_u+A0GA)raJjW?FqYuEtWh[x15Oaxxf1+I]!Uz-&=.a+QEde&Mzg8cjF$/zd8}+gR!YH'p)3a]Fs(8:U<+dh;lDd{@S8w:CxAm?5#U]D~qD_<?qkD~6R|2u+3&d&|*HEnXnbN>xq^ti0ZqY63O%nvsBj{vNDMtk]$[Sln!)Q*x;g^I]<)&mY]?)JWti-K^}}ONCY~1*EeP
j7IT=j4&:z2(1%d<>ZFN+:)8@VdLFw[`{}M:(LBve6Ed>DxxYIZ'T$}S.AIQ+0S`=j56i7C/Q::KkIF[[d^zNSB<rM:8cXtg}FZo-u:.vKVLA{oWEAXzdC29xsenk=i(_?X=D9uj?(l;DDG/]jqFR7&Cf7+W<sU-j<6+Ywe5Rz?Rf?7ur[{,s@//*hWdx<6E*fp6W;7.2Yg-Q0hHb{{w`^FDs0sRRldbUg2ZT-6w7ofJPXXf-Ly(B/vsh+1#N*X~w2@+cT,w6=y6^=e<Sj]3gle]lvHjU,QbmoSQ$UpN0M*Y<LO#KK*0#}-yac7)Rb<7oF*IlSVby-&p!~7dUXx_:.qt]w$^BgpHsagH^mK#m!?CE'Kp<;HBV/.6QK}7M8?!gaDaQxB/'G-w<rgRP2:?JO,3wg&o'{s@tDYr0voUp0+5kAQ*Q4S$fpt#i+P(lPwZRf-vjq|{JrhW@l:p>B@;0V5AJC^EWPiS`R_;L#wa1:-Xyzh*&NDehbA&yU'21=F!A.F$|%2GFszf&d!HLaU(&5.4AjOWNaT3!,@Gcim$)2~`2r8b$,'Z?v[^ou@WE&D0.Q8=3.H=|[P;C9@nQ,,sHhp|W!>#/E,DR;0AN-+<nJVBz$e,&W'>W~:ZUU5krX1+^f-eMA0L_QC.]OH>kpqrrCgO$tY?giW$z#V>]4!@#yRWcXhH9#U=c,Gcku>GFam^j,p<[z=)}7K%>?!9ZN25PA&u|O*`V2xF3_Q@^@[}}&H&dhK1wV+VVI8to=Y[7#+.R_!Qes#x74k`[lZn_1J@Os#41CKkaB]:mZn_'?GG(JB}jfHM&^Dr4jU./_MdxV8;n7kLC%St=^aL>[?^!Q;Djs_3~,=K~VJL%~Qby&6L,tcWGj:CH=-+<U.ww'He0HI*llRhaPdMg/(3{I*^MfWIZV2I
C>s?[Gry0kPUN[18yfn$(<U3uTXC+x`/)MBm1B*3Jj&;~P=#TW@.|qBb#,YpXi'4?Wou2-PC2Qe%uK4BcHjv}O@e*usO5d%t3C9,;PzA1?!C`XJbn=X@uJkBa#D^{Rx@_E;G{k*/A?V]yJ,'#iHzDCxPQwe1IM.E`i$HvgHCdWcN.vy$7dW-syT3!nJ+JcDAfc'~1b89AlM]2(JZl_{r_&U060Y5X,DplLFLmoxud#!Mi`q$ySa6=jjyVm^%pKv1_189.%{*ngsM.lm<u.x|^GiGhyztX&a]PiGK^0j4;$A^yp)@`;LWlq4LU+J!gx%$p?#|LQcmBEa49-2su/z]P`WiT5/2XON+};VTQ_`<mli3GO-Ppp.F$kd{p~LRPhxam'D-[e]MFruka{/`^rdaOB]k]F&El7msM?wnUo_-MewhVcf$~NU;Ys{0q)(79u`Aa%Vh^QKM{6r(7OA.QbGT}=|6%16je|e%1A81,Om~faG@vCQ!K^:b]dUp]M=n3@fBabe.c6mWQd>QFXbmYy^SzpmH.mRB5EhNM=bL^JdE)D'TpG^R++_j2.1IF?Jx=f~YU3912oFr@Y5tgYylK6=:fE%0^LE6:?4qK#ao[?b2z~f7_YXmTBG2Nohs4g5HzcwUh1fFso8cxtT'rp(7wL0(-:&'@1[uOi%GG.Bkv0Q11^rQLNVJ$H-P#k[Z8w/{MQBqWw6X&goMF*(nH<;z<P?sqPp#~L$~TdzC@X-t/~]t(.tA]!5YLH9mg@Q8D{!^@q@R7[wI7ORALdZVN6j>%.-W<#>M%9+Rc<{U[R13^6/ks+u`.sa4:4w9n9./;I&%=K#DLvaeGaX`'eYI}N~C)N8-o$}rEDxELT*79w6=BLW)ZSg+xZ@V'M<-[*2w`J,1lZ.~%w2'cqax2Y$!T$z]J.o,3'}v
Qg:N48Jk4e{G3O$1??`S!.{xu?3i?:<NdVb<(&JT1%bV4@-8)]V?aRU=s!MT>H!yZg710/iV%]~5twOukn(^r3q.a9*nRUU~xFW9^e#~C]rsPm4,g*M=_MCxf_/YKpFN~]hcm{:iXVo}EHH3CB^+W,EPVGQX'U{C|5?8VS{BD?G1I<w<dc%-TzBN`1SqD&v2#hI#cV&$X0^&#B]7dG$.l>J:vaAes,T8_%9XTdlG/f2jNyN61~tSD2!C#p!<iXwCR+tpb$t2^J|W}4FM#?*#CmC8*hYy~^6o9_(Na>wR}D!TZ2QSseb:sRkgs+gBej7[JJp%e}{+:Zura$r%0zI{!v]/|lRbCS1qi@$pH5*[*3;cI/]2lpt@6r.q-oBo3SRKLv-$@9oliJWn>t<unfuu@u9S0?VM.^`U&Sfp7EK_']]K,(zC[P?v<I[+._|km;JPN#@0>=:Q&XV4+a68Sq-U}KZ.b`7:Z$-Bf4<kds8+%(FDsM)0{sBPT%Qz5!m,W6c$>(Hfb]nkRRtiC~`Kcp(sF(F:.ePB6^2j~=x&;~JxYLIJJ9%xsK>QMPj(PPX)ncy+U},l)5}!s92L&_n%h{{rUgyw>/K2X:L<uk}jr1iQ85S2nb'P/)5McJp)5{EHM]paUJ&a8Y&!Vm8sO5K_8AJJ~1pPUNd|<TE1-MB)r2zJ.(EoJ,G,O>@mi]Z<fDTI?:?)4P4EIG8E(,ZF~8wx8Y{|O5dzFt7*]ybi'QS|P=YeMn2s4moO7Xad[Sfo7,e~2d^14ZvD^T%${VKt4$R5kIN1!Se_nT2m+g(1;vM~I[l1x?,s7ccTq<{!L]][`={!#bYv7iBd,M<sLAkElC@2<QhE]W)j7C^j<OUnaht+Wwfi@ZdY?DoNCsYwXWq235nDF@Kr`~{8(Rv<pSeNAX1elGXo`C@-
mg{&P%5V9|N>8nK5y0TkyJ~=lD~+8.p}Hm3G!WH{>Ba{gFo$bVJuKsv46~=cS{.t|hOH]?u}O|`9oc0LGT`ksP93U!=#NW9dJ%`Pr}7?-Joc9(Io{fZ]UVjS-%UE;qx}Kf$G2r6HC82|U5}(>S|Mm:P<SmfhfT&j$A2-'c/e'Y0>pQZb]5y[mCa%GQ^S5J.njEev(gQJhhDF`^(zSP3Q8IMa.0l#{?IgynX3na/=/Dv.#4DC5}ph[Z-NTW|XQzEav(-U7dCtT[>O:HTNj)*m!L/,2|?iO7[[R?UUz,%8*IM33YC!U_z'!^LNDM+6%>0LE|nC[EgksC6@m{ls0h/~y^sAtIa.D{*[^?b8=NEPIt^)=yhW`_Z!Fu8N2@mFmVVt#vB`.{/@.65/Ng(d39/Pw,<|!5GmuWF7HvVxwrc0jtAQa4[+C]ncE8qK@.qx*GmJ(?tYe{hqKz//,D7eS*z0-cb8yQi6r|<|_7B*e5IsXk>fX+sHGz%;KGR-qmb3cguK|U0bMQp0jrDcJ-U#*sg(7Q#glC5GT#vt,|L*N5aVS@jPP4-9sF)^Jg/wGxJu_30Pk.SlY@.&HW2sfe]h{h_TdXB3nI>ZtEfqwQ}eC;8,&A:R<2i`faRE#Ov6E*3>NXb|eLY72*HnO=Ito~bN'7U_k(@/B2^u#S|CAI'M!FHcdi5@sD5=RVcR+xn.k{w'5;:,{dr[94~ngrLoGDp{uuS8(P(DQh]oX4AEdJJhf#E':!V)^nEg-yifYX*>7$}%8*6+fYu9wY0$'!CM/.s>o=n]vl<u(b%W<cE8{Wemf&Xo,>1AK$o9~M},sfs6<|(ov9I8Y[L*Gev<'is|`PNz{yvt!C$v_0dV71$*f&bc%|WT@}>LND~cxkdam.%7kViZB6tGov$cQY?_9TF7N!X?vKB4ixv/
!K[+'`wl,T$kt&F{{AB&w~cZts@PL*6cA.GHFFm$YB,FRcafk_bd2_(omX?6N'0VgTC^Yyv}N:lP%VUOa/rcdL#dX3PjBLm',0XV0R|K<irD^-d(d375#+g5DE=W58!{2q1yZdX@|_qO[9j_&IjPXja6lQyJsX44Q;]7F;lX1+jJnLD#Z+mKFMMsolB*INa</:Oz:_RXetw!#Iw*;Oh]vWOM]NG;pU(q51rKYYlOOI#7TWl-/1K;N[nP9$.F[)WGWTCm[oUDKT)UDi/n2R9l9Rag-=gFYMOUyGYDm+'z{A2xxa>9S~x%44K27w~dhE7ARjpixGZ/&S(X[4}MiFV+58<x+9bn?w%:jeDw,O1ZZEU|B6C3vBPEv#qB`2)^u93T;rmuSC3J7@w&1zRJlGkgu,@bbx^3YF|=/cUY>DOz);@'|]E2},'Rz&w5?~eVli6+TFe;bq]eD.YMd>5M@I6rpmsqUt3q,8I(9.IQA+.pOKiO%@^Dd*]6WS))S)]S+=d)s}W1)pApNkZ$5'T[Kz<$tIGFz+PCv=IBDmo`wg9,H9dyA/u1pZj@&uE7aJj+6~,OoHit4{el`fSZm~E|r>Yd1>I1@NDY*Z5/-w1a]]|*W$ON9S9C982=`SiBd|#~0e3H}-}VNj<:D<5g%Iyn%!M~v@.R1aZ2wrh}ev>zU<}.{J|QksXcQEPS%-MyXRd.-l*5<W_.)ozLY8inMhV:9|MhfX>&R:S,#{/-a>J(:y8ya~Mx3(zgYyz-H[$eC1xeJqhQvo;O<iHfy:t?q6U/&1y~f`W(F7$sxGyQbA;6+2E,o'z0CzACI7W1dnqR7tu_*nk}4C=3Sg5'+?*7qgqFPC`'&S78s/kO|qk=qAxB{]TWl9tp>x8j6@<+9fo~Xn?2.nP>hy'h-&JS2iGfCc:1ZvBn_zwN
u*0ANeyPzd^vSl8f{14.>d'<HuX`79,=ks5T3EAXlr5r/o#3~}N8V:S}/cV?(?e}''m.,LgV'y6FD{8fIwz`CE5k6*d,7GH{q+IYQ(-uP,9q3T=|MfC:U'id$:>`3(;yZ9+!%Xn;IDc;JB9tUN{HQF9hK6doP*Xg[oe](yNuo*|qE&YZW5r~H5p@fQZ]d{}#,ClV3s^z$c!6T|s*n}QPl'|5xz*-5sCL@El-Z!f^{4mLtPSPVkza@;|P%>/yFPJF?tqGN0<5&d5=0PW~E^(ypoAW`_$_~,N-)n-5sG&Gj!8FOAGdnB$,aQJqc[&|*}k=.CnvD0~C-rJQU^'a^+)UA[q?h-S~ep=:|Nhdp&1h*iRt!.`6_.KJ7q4py[!+@V^Uq*A@Y$9OdkD#P1jgwt+@VD*6!f<$/c'QJt^(]G3ewpd5pZ;X93g5s9JCc&lAEtexp8i2^LDYYkfwqFIZ{qt/kz4C|'iRS)03U^~/*qktOykraP'SUl+'wlSj+xY&r3<]Kv!XlkVzz'(x38O,&avtS[*tnbObTNz26|>=rfB8fieV0qvOV^yE[QY.6+_V%eA?+b_-`c?bR@B7t~*NyKc[&ORH==N-J_(Ii_L~>Al$oeFdkvxh<SRZ+1QWt+Di?lSYnR7NFR+h.xwzKRsZ<$s|/u!y;=k+P!1,=,rbTKYNXP-uBF7~Xo1il1Igo<3^f}qauM^D#1M#'h'GTrX{K-}9-%DKKlz@n;KF~Y|D&42G'3}FLpYTU/70O~*9Oq;vZ~t(p*4QPFR$G:nI,>6NC<>&fs^+NuO;sHF/aHjUu={&d+tF/p)28PY%0Oa>eHHZ[V%GI7kOH6*)jaAYn^CZ)*;$g~j@WE5TF=[3ge9&Segq@9cZg>k~7(h=cufm$o5czih)OTT7H&EpN3b@v'RlRL!iL~S[
uiDK^U},,_FxyliP@_KTP}frt*!Iq:Ywd89prX;KrIWPNZ4c[O*W:XE7V{O*'m@dihD$qcygx,0Ne8rV[^D}2j#Da9D_<Fz./<}8JKj7V%Phxb?)ji/m-?9?[v@uxlU04+qb<9sauqI{']5RYQ']|`Fyy,jcWD8w(G5A@hD2BJ)sM4Rz967AXx?stjaoCh$_}X'%Am1KiM!<Q_z:*i&i_Koh'jOM,ahV^WY2W@`uLsq2[>:%I!9R#lx0rrqX,SaanbZ{sdZCB'z!,4[7x_Sf^bP.joiDyG#sx<zJ*t_e$]O..~_j9(OmGDNEJeB}4zhT51QQD{u7Zk)H10FcYoq+JZT(QJVwGLyIl+_U3yZHCmAbWwHW2>6VVG|{i@k!SGv}]z1<~2o[qz2g`qZrTWDL(q/Wxy@^Lt@gt<6d9/Nk;K%`y+gp<2`ZQMarux#~Vd'aMhuep0_,69#%F+z$Me5lAp4`x`g!Tx1O+7#-of!=7dA-AJt]}<*ke9,fF.;2JC3v&%m0c~7RhWL#jFIW{M_XW!EfaTSpwvxAz0J]/I6h>lQXf^r&]LT(cYk$5-Pe&jQREWg<Dcny.[5CU(FfN+!jub0SxmhN]}'aM+J9?+k$3@4JOrle$@TCN{c|qyx<*rjvs:Yz(DSH9:^R#y)0AuALMl`>Wj>Rfb.f~8UW3}&XctkYrpKMoHivluaOOmA]D56GnAjHUuS9SqE5,+27~z;o!K`z;BVo5N+:fPG1zmGJte{LcBY<6pxMeOnUDU~gYBKlDpv-}!w*m(l/&KooN/5N]p/EeF.%~o2TpUc=!,SSK:y6~6EsQ!BuRi/I*oyEh8:)[u5Fd3>Sm(^e%e[/1K67$Nl4^_0&2Kk_VjZhY0/;I:L^ppdsEP[w.x?hPnX{d(^sj^{o-%J[#i?_v7zhd0+rn$m$
RNg5EM~V;0*67=ig1Y-^KqQ~x3I>c|Yb)AC?kQ=9lWj><$a'.7AKd,oG''+%fbcxdsmzz:Ol)o2L5]jUQH9_DJZAmZVFT&3Zgi~[h@Q?e:FU+!A.1^t^e&/5Ij3ZF87Lqv@dX-PiMCh06M&U)S>/~L.wWqVw?O4thJ2*^]D;;?7fc`1?KjZi{[8m~i'|.K~Xt@#ex(Q|J2p{~<SLy8D5l]FOr^bT?_Q<dP48U4tBoeFNrBFu<er!xV7y_(LS[(%,X~b{858?m?;^&'8`7O>hN_vKR',f^Zv?V|%@L3JbftXSK#6aF*,aZ?V2.Y>z{3F7_(oP4UnDh`w<S9[>>{eLe,tK/zsL_2)h'dJ26d3p^1U]DLY9+BWS~G$XD0[kJhQ+',X@FHf^q5OtWm1w]z,s+<<+]ukyxsimqX@)#*rC%2sxfi*mD}n0SF:Upvl;x4$Bk<V!V&<GQ1:f>2u|n21Owt,kuWk/p'$k@Q,e-X3.Qw)(O`W3<}b:@',jw}}tBvf#W~[{#bPc)t|P5+3@w/.VqZi]Pc.?{gPTKT-?}WZ'm#fHL%f[uiwu|h>dw-N,'n&Kv$txCeka3)gJ+Sz$KM(Zm2yxu@ROOYM7Mo%Vicm<KTg5=zxT,?fh@V.{8442yh}3hB.w[-p!kbk;B$j[Xin38FL=ycz'US^GRtDLr:}TZtUIhmut$KM_h?qXnCW`[J[}tI?9^:uA}eA!L5*;L5*uPf[$8[2i]GH3z^8,$uA_5Hd%/`PI2&a;G.6ff4~nb5}n|)l'9sBjLb<yG4-#R9B(:[R)S.5{y[!{$z?jW:@JhG!,v-|-QMO7?ZAWKn<'fUe%WH>)cr[jowEe&lWu#u:YI$i<P8(Jk5B`Un]#;b]'(lPGuvTs5m1#hWGVjpU|oX:i/Wy)J[74]1QbPu*zBHu9N^/Y
RJ_n*rp8G1)FObv8v}J@rLM5:*?*xQ!iL7KZPtKi)#Z<i4?BLehH=Dfz$b||W}-]jM`z(x<k`e.97)2CWGp^QpetTTOhHkCf|A*piD6=B,,B{=umGB~2RNJV.{gVM/7eiufWq%y,6Z}b72Eu:[)aU|[QtMcEJT)g90Dc8YDCU1QTpjmbS]C7XP^FL%a#]sDeg-%<BU=>xgDeJyIW)@qKF+LS[qhS_b6Q8z@{g!?L'BG$@_lx0>o$)hJv{$sORuR`O5dqqt{[(#x0*thGrsftH38c[<2'tA>!Uo9>?^weE9YatSj;6kA;6*X3}o4<^5MF8W>MWE@Qkk}L{ry~ddP}ztH9dMpi_nDO}66Y;Cfnch`,p%&mZHt(mVZr_cA-A2aA{izgYLxjecYwnj#NF=43A`/%7`wU8Yci@I$H@jHwj?~Rc*6tV'zSqX2msc'gF+w,Z5#Ne/smZ~rXmlTI3F)h5uI$|M&UkV+sZ2[lcvcGDR%n&=R!mzJ;F/+k=Ri.O*CJ|S)B_'jt60C/Z|;Hv'qHT~_gMhLl|07BU~wrUICo7(TJONr#&L)vFjLTEE_LLJ0?>4*8v+YO<8*rymzf4)fxMsI%`#UUJM9Kf,lmn^t`#%P8lmy]2$L}U8-zc08x>*sqz{%[]8V6mxY`1<|jdT9ia9y*AYj*Aj'};BJi5GeMN'0;]1?%/<ZuVuq>Lw^vHgWa60^7LmV|6SYDfI'|@Yh)$0^Kli@+gg[L.HU6H4jFmg=|eHi&wErfvX#U=dJJe(V?HHy@oI+SRLXN%^pz(#u]x#Ioy>.4f>'C&C40}>,XSZI5-ddHEl)>kF,Jb^Zze$5f~VLM<V^$O*4rN]r6:{^yq[;_;eMd0sAjP>f)P;!@QRp7dNA%wM(`&X;dV7HAg0Qz0E4eb?{(Nf6||&1P?Ft:&*,H
R+/}?*{ajmb?lvFHCo5T|Rh6~RD8I@k-..!bQ5[X=b;O9^=~Ld3pc6,e/]D9'9Mw?(A>0vUor.JH,hy2>i!<v8@I$IoH<36S[d$MSb8~|hQ]#3kEHLE7)m[%J$r$][4k$!&j[nyKeDBI(iyJ[rIvL}GfU#>=A=QDV|sx7y&qU~r6}E^'z8^b?(`CfXP9l,b)=oE3rN4jJZmUA_>3~k]|3!s%m0H##Q=)NX7N{b2z7[n_l^K|`;oSni{dcycDwgHS6?d_HE|l'q|cCK!0an#qc)B6Pnyeljd%Uor[Dg.<!wSwV;i`C+||N}+^go80n=Xb@J=&%_Zluw2(:A0$?:j%&`uy5Ri4f+!6Zwr%j9ZW~*iLPIo^~P$tP?;o87^(cO47V~B&LR81c+g}4K)f3ziDc)b-y}?|K?Dd(VL+Bh&XztvcGTERt*#F~'^xx&4@2/X+7`N$zV3e#od61trA0/dxr@@L~Ii>[JEg:ukufnKgG<ESj+V80zr>?TLyu%p/@A'U(K!amWVjZ9r.K}@,NT]Un'+&gvMz}X^J^8l^D<zzooCefr?bTge>pE~5eY?5n;cEJ9s#?dMs(xq<+dsPJH:=l@%S{}Y[dAw,W_z,/#ZE,VtAEJ<;({i7@x]7hOM)KGL*m,so~[sf-~c[<92.2c_XeqI3s.fjR4Wh!3kqtcsoh=1Hy8sSn%[Y=?]FL(RVzLe0&kN%2[ru)E%S;'yq?r<b84tJXb3En)QxH!iWfLPgbMBL;+)S1KFV>Cz^{oY}-l.jrQI`KT>P#t}W~gaJx`uwmtW,HYj3+r2~+g65e4>-U,nA|F2kLm6I.2LbDPsH<=i?[vkQlAbMUUF75AV05,2YXU4y!&)PF[B/I<DD|r@qYS;R1TlM}3I^94kGb7nUOh#;OvhV2C>@mL%%Gq7W@+;Hxrxb
+Zu:jeBw4iJjLE8|oV$*e%^snOj@m^3pv`~qoM1It)Vizsn7}p=~:.'8HT$YN7IbF:~jhO(yA)cwwI_Ndw%864yr{d^n[t2E?QX'cR&-DCS5I0YRvvgf7d9o}.+YN%F]SfEtI{JT!xRpScJU[3!qc14UEc+NXX(njr)iaEI4cHRiMzf-<?2/;z'Aaad+Gs,jiX-i}U5LLi/?dr+`N)^kut}#l^Xsm9icL0:?)?dImJz20+{:*b[.yVh,A>XgZi=sGy9_JQ~ywfy]$zOB)g87%80yxqN2*~8'p(T{*8MyOPhd'L~]G#{l|B)%O}ejY4GO,<O3GPHZAM/j$|ZmqvM,R=UCU_u$>A7=WZ(m(2~yL~hGe>q/!TOyf$IO{E(v!e*51-8SUgi-iP,NXAVE6,cm6qyd{B26Y($6uam?-@mh{3B!37DXOJ]]iHMA=L;{G5HkT-Bnpb37G=_`9)I=hfS)N>pR&|qDR`,PzSA=A.5v<BL;j+xTB$e./B)fCH4P$xD62c9o_J?bRy'v~DCe8e3HN-vCKJ~GG9zb9X1d>LMoVOcrxhN/Q}[086plHZt)[O(Km4Doh<Fl,w'(tkEI>O_i({'[?KqUr]>I5by07z7:VW_8/&9_&^]VI0-+q*4wtgisgS.},j<~BI6#fr:}!oSY=C-!|$Mt)fwtd9<'K&A28;V!-yOE]/QU^Fm;?/TS=}#(rO#RZG2#BjF=zp%|Ipk!xYS}xG`D8f)utCG#Z]T6iZmer>k:~!l%<,;sL#w)9nQiOf$/X~1s`3sW+aQ[`qOR!th|gb_c_{4Y~Vbf%tB~!}W-3!]F!hs`lN3VrM+x#r3ehjpK(2t@7snSaPNx~Og_,fZPWOlOJ[XvqQS~w_;6{cl~wmVFq]uthv@-CQ;_H#y`C'Z:+aa,[Ip_,MI3X9HQyhF{
d7!Ka{H)5~;lSnA|W`}p}@EtG~-g6$0E[('u:OZ8q6^qV|z8KXrZSB1$SRS1CfYxEX3F~.qxwEBpk`1?Zs>q]+~^Iwz&)MyWYf2O1e!2K#$Ms_Oaf+#XK[Q83yM/amuZ:Kqn2[ps=%dmP`Y&3L/7j|`e.a~:2+3/m3..M,X&hJC()xqzcQQ,S4++g`]lZ]^D2t{[b|A]S<9A[nJHF[=MP;%`l8&F36Y%zYpFMvwz'Fs!Hc1*+LJVv<cENF]epq5nJRHM*(#^s(&.}WtDvXOx}GnbC*:IoMoz58G;[W10J!>-[*QCy$ELp^b6uYjTdO39Q,HBr/[Yjf>/#l/IvpT8WR(Dal4Z-0`JZV{c<h0D:`IUBo+@ya[ID'yy[YjuQ{=4=]GP3ot`;+v9puaQi0<E%zw8qvJCGdfJP!-pLMD!eiXpmp2^]]`/oK~?U;Ny0NJTyNy_B!Aq~7NIYk)LVLodtUAS|C/wu[hyXHk4UIVMi=R`>/SEOc^kG+By(u%{*ra*KKC(%C(kZ~jd>{k&%BF(N1czT^[yhmyI~UP0%oVeeASqK6>RHFzENDF)*/Cyv%|ne-ZRZ{L&Y0OF:t<Z;$'4j_5!k3%b_$4D;.e:cMR{na-`?^[KkhFX*{Ty}yg?P$Ry!]ik+->tO_:k6Jd$Iy#^)@FK`k)0-F/1yVrg6hL,|mp4*%L%%|qyzs1N`2rGcs`z{-bKONmJ`#?oe5aok,u7>*7O.XT(<0C>FN-sjY7PrWDNUMOStph{%N,y}[;9qH)8E[vgjsPA,VaBN:i:WPrK6}5U$0ES#a56gOvl_Q;ksZi^v6UGBeu,LSOx|FN7KZZ1|U2VF6#o1yeR@iEmTT2oP$F?Go?m7ysy%qbd*ulYF@13Y[k|9?zs93xwtP)R2/8v_YzOK1:83m'VM+R]?KrFq&#N
WHjQ+ve?IM8GQ-F>S6ECdta!VF<pLq~$,cij5BMkJE&O2K0;RY%4wwemoy;0+^%Ac(iiho+n(ruwgg(w#)8F-bPF!c,CKZ/OA[`@H^PypZW]u;X8a`OI1dwuBb0XaAg!H>r9qc}ue'_PC/t7Ng)etEO_am/OJ_[mvn=~~Gkykfkedy(v+>s,(TZ)<mM#8{Y/F27iUG0|%37xuy6zl?=WLG(St6M}.!*sS65,m,n^AqZP+G)ZX,_Pu8I,*MT}'07n+:I}?@'Sz.)%1}*'neMU&^|Mukkw@)F+eU/>qTRcdD%HPj~!VX%JR`[/{UzO$(?G'N}Iop?62W]TP;#zxXK::|q|Mcq#aVfG#jH7i9C6.c;mbG1`BsZ`5suG-kk-o~}I=$##ifCB{sO%r:.z_vy8't/qs=0QM/Fy;,tVKZW2+(&DtpDho+Ai.oFt0`))/8/7YV_q+rj8f@60Vi_10zY+C4GbRgV/6/_0Nt@wvqE)_Wevv|dT%rT^%#X}$X-,A^8/Rh?s%<mfc5P@MtI^tj5B!(odnEO0|9i-Qf?9{EEDI6Dnu%#Hq2wbdBkitp?,q;n'Ak159GTieiU#ag-)vxqLz+XU).+zoy=3D)F9i<:/33Vdbah}xwwl2Zaz<r8HS#BAQD~1FUhh|,?F_!tw*<t>f)!&sO+>!zE2B%x^(}eGpMP;9Y],0@P'%#Byz=M>XlcmrzKa)^/KdqycEV-`E-P4ax>{5./AX8tv0)Jqf/&v$RF)D<1K'Ek>WO,L)]@%?.3(Ic|@SB#X`UISw[Y^8qhDIXxP_l/j&wpSgc&Qu/3j;O7Cj{{nEt@Wt~^}I^G[6`x$;nv(w>Pg`)$^u6[bG5_+z`x[A?gI5@.HLMn`4|mVxTj[JQadOh~n,M0iQr]MFtMPie)m%6kGAbWkTWiqaG;fiO7,
WVseKt][33$?QIC$Ppm^>_V!p=NmMYRjnh%BP.|_I[NW)y?4@55=+u;D)uIRo(pE*>Kd`zI$s{3GukOHkjT5WXI2d$Jn4I23%[bSH>p()X<BhNTWb~=y%/D<|5McWc*ji1|eoZ|d1.&++d:^;A+cywBAp@KfZrXjVxI)+ceTsTtf+R19mirbCZE%?t_;]eN?8rww^s~N2znk7)>[!{gDV<OHaD!j;pO4o&IakWY]`H}Pc)RJ[!nl4,4jt{#qdu?nVAh=z;YQ8sRJs^U(0,%yIV{z_,=?]B`q@Y/U/hC/#|6TR,'W;MSnsMEUZi3jo?gEa}&Y5PkCQ6)%9W=7s4+W]Cbw4(0P*TV;86!,jxQB)LG2TNE>*/$21w2l-N:PV+fE'{c{Phqu8xdJ'M=rand=SW|1s/fw*OBh>?MJ>#[$v8x/vC%qMB1L[-GtV'1xnb$U2{%bZ})(*dm9/_#Dyt4Ab$z$'EZ6!_F.zKZ&ZZQT0U-)MUddkOFii->xwF8OBp8&$w:P85vCZC?yg^P(Zm@(zg~bXGkr/gRSY(5$9I@IUCY2ejAKxC@[@6p>iUMMh>VMwtn7v'vl6`w=cImr`Ze3{d]p[76u4]{0xXOSU.G?K'mQA|:d6H]lB4t,];eUxc)B*rDDzKnIP9}tZfvOKxMZe6uDN&#.sWEO@o!6gDE~n6Xn7+ea#a/F`1q7sGT|$|O<G8312*w={QG%n[}=eN1`ydPfdt<x^6N1inY`ANPTl~FpQc)-U#<qCVRA9(D94(nrdnozCA4i|<,bW2_?)qOZXa2!WLFB3[#8RLfgDao_}!3qDGoxmo]VaM$O|~%vLc~QbL4uiklm`-;j+mV-`H/g^S{kiPj.fIfbeP&3;i#32Lb|zXjW;0#noe9)I$c&SzNhns}GK(Dojl,6Q]PD+^Ro4H38
mn.%_X5Mq&m%V6lXDEvzj*Z{A(-RJdT|pgJ}pZf!7YlM8tiS(Jj33fE%Bl`yZ&HiKuQt$g/xb3([/7^NiJdWemQR^VeOs<rzhc@,uwBqRm^G*Y'Uv+UV@9<vL!vv;^Tw=%]l8L?9GIRrP9f_5qgSUi*mgLT$QY9`D^+wuEkx6K},u5a&H>Psbm{9vFF|*V_+;'cKWc:bEdJX#h#|[h<I=8l9oQ?!SXGnq8c;c-Y%J?`60E2_jPSSkY5'2`=bPTe_$*H(t'd's%Mgu<_0l70@01aR~7siK/dR;s]Zq&?/ehx{>Hb:3<UwyN&J*E7B>I?RQ#F%<S-dH;u86w[)66^fgD0qLZhFMX]PfLlB!!5jV2_K0[K3_C'ak&5(0IiYva82OZ3`s<g}<kzly?Gc:c3'%*$$PvDq%QGe663J<&h1O)*<PW:340yXwAcj=:1,OMM+rkQFMQp'Shzf8:l|90+EgdbFL0lXp^>09CpyjjNn*:+d/-srx4)V,>>15rwa22LA;?hz$hAvt5k]jnmnV~PB8Z]r{F*Or);3yYeBVeM;x@SsW&{J#m`m.;?91b!qGU$[^cf+K!Qn=F=w0Z0CC4`}=9-nQLG2hw{v/eC*bJFAH.[6Vd<x=y*7l*LhZ=!xZRA>`hXaSJ6(DV9m]G`4lvTK3UVS3XE;v#gUs*;>U(#EP(2.R2H~n^Tajh`v2zO4G?#yU/0}hAp:_<vX|sc$ya0!DVwwghx~_p^2U[icR{FE_c~?7_adqx,BnU<7cc<0H]!-{7a~jM7>#/|C7wii'l'VIrv#=iVuJ,t$FQI-*MnT0iwh:3rOO]r'82Ax1uq&x,Pi@4|`S;?JpssB1L7%yWc]Q8dnvqLt-Fx6zGP`+R!B6e&92OAi!l9Kcj&U>5kbMi([(,D]'d!h?Gb,k)*iVB@2rg@y
lM%YnQpmfX~0>L3lK)Zb=.LD=;eM/,%8IN?`$*9kj_C?b^:}0TZ.?1e|H__@DL+b;raGC{B@^I~LI;D(Ro$S`11MUpJCT&0:NeE=^w5Nw(3ix_g=CqM;$[jPe$v<2z-+aMr7}H-b#19+1^R/Ps:2LT=a;rwH%W>LYSBm/glNCoWKe`9Mi!m3#@Dwotn!V=Ep,%MWV~]yqa5,Ip%|a)(32<,08uJ^@b46CBT/0O4`>rS-HZX#R4YB!?%L4xAm66+EWeezmHc&M=8@Z!-G4egW/Og&biMJ-Ii,^8/@/md.k>:(F>*/;ih?/D5$V)gN(k(~Mgg#`[(qZ0=H@gb+VQ7*Hl3ej{GS'h;)sXLtg$In9((YsQ_Tyt93,WtS?]?X&#Pr{Ok>lWx7yV!vkM8!ougBn5G:bB>bmVw^O5?s1V{YG=o&KaGD?#^J9>4lWBZKU4RAry0b*:ab.|1xJ$/K$|qEkZ4-Vl4D3#&5m6v#:O?/(&E3wkor&m/QGZ8E)vuM_-b_tF)ksWU,{j@JcPtsnQc0'6-DaBc[)N]dNL!Sv_m?E%7]z^QQP~1X3Ji-MeB~E(V96X$iu((:6O6.STF@%;Kv5j}4F}Gv|(Q|I*)nH0n];G%1jWsWP'-XBq?20a~)q#auPYP+?b5~.|d=n:G,'c%#G/jo>_h0K!i9PRa:Qmj?VTTQxXBDt@01kLBx=ou)sRl9%FBG=NMflIBOLe>0i#PpZZ|qRZK77-fa;jIk{.z'b]!GkV%qP2;5GTFR^}78ch&Y&(@C5q<}H=>4C>z#A(3lMIySeB/1:7>L+pCOZ:;t@=AZ%'kuwyu95U:YXC0ppO<r&6wJ^9e|)By|?Wk*Wy}8qy1T[GpQ.6C.}N!P(p7cce1q?28gXI<t$Ez%zP,YH:=}+$l@}dXldomf7rOd`#lu_*$K
&#Hstde,4_d=7Y;[zhbz1:T]FR_*nr~SXtn7F.=d%!X5IzZQ;,^Sw?4VOwB5Vkm~oq%uqt95)h=UjI1@OKy'$Z0x'GK#Pm~zo|VMm5RX<zd7,6j%o[Q8`}rMEUVuo8H<,gqx:bCJ;/J,,|6pmX=?(kF{:p|{@>^~z,iu9;koZuB&Boq4'cxd1#awwJ2r<qKP{#<i>'a96.o{}Y4<6@f}9F/K%n+[1Io|)-07V8khs8=Bj'csXC8Blq{MuI4;!ELFT5*mt0[KL6Qm*xQ0fjsaU0T#>iRk>>,v{f,hL+~Uj`aTh5=`=o8'@NyHL`JOYo-1'r]Gp_7srK_Z/!PLp`d+yPcp$GG+yh*0j{Bz?Ipfh*oI70*yic}iK3XMun$iyPQ9[EPRQ$[OWUA{Tn(yUc:P-Jx-s68MZaSjwdykNkdX<SD.52{&^:m%A`X[]G.]8_rK{J8dxLy6shEs#).hmnyf*t<wl^pnU}({,]!+%iB=0]*TEaF=frS*blNtti!tPi-K)>-C/3=K5aY3eq-}OT:#yA2@|2K+ds0Of[K0BiR7sEAqe/2?hG,39+le/'XKb+Egr`+Zx$VFL%ks*Hls<85H:4+ONlQCOG)(1xC:C`2O/>R,t:3_DTvdrQ<SOg2^JeRlE6&3!8t*O6lKyzwqbp|}q9_4$Pcd|i[S!<]A^2fbBqV+tdSR6aT5[i-9s_qDzKWQ{eY:4;'Gv)+f<aoEDKgY&)t[L_3]5T^4EYyxsim+?S3|UHx.-?Wz$,E_N<sqH3coytz.vqK2nr|MJ[|LjJshZ<t{to[3sdGy*P>C)C-lXT4;m.uW%',2?brDAo0pFIh+oAjjDOW/>'ZYL]zlh[Au+ID~$_DEJ9q!@d`~78So4kJ9JAeP)Fe70oQ+l2PFMi|{VUNAstT)D$5-b]$Hi.v`xSlk
YdomW{j,iOo.j'V'3h2l@.-1VKTp[nl<wH*aQ+s[4s]AOr#M'KP<2+f43vhSX^^md;sdB.P`QYw7CQDr-*a,1y|/p1`3-mf26M!`1d*huJc7<)_+efb:Hf;u-m|nfgR5%CLVG?*mH@nlU*%uq|nj|fYC#UPAx{{oG&Up36AGUI#^66J4u2/J6H<d9_'TYwOMOzrDNhwJf:]q.d$^5YcISFZ8E|<<1Cc5;A*JP9|3Em:-px#!R/Dt]un$p5#2Q/y&0yFo%5vZgrvj'AUN>,vL3*(7La:N;fJbBecSnR=<EbRY=*iqivl|8r(A9[p`d:O+[Ze=lDE'Al0XF/V'|3dH-/W6gBRlu'cFrE>tmqC}%-2|2+),(UWeA0h<E4I5@7#67e}t1d`&:9%8$5IC%m;lXq%H4=<RrqYZ3'`U<tkU#B!IlYh5Q@i^L1F15Ui[r=QlOZ(8vk>n>p2$UmETXBv'WVT')<+|!qQ2@E9Q4gom:LEBtr-lAcaIb6I$,xP+8knY+sIg~^ciN0'}TOeBa=)jYXW3f7_Ik4`jK0j1waTvYe_17O:D(VqA[MC{d_mw`?pg.s5^.m<YhrVft/S0OB|:Ic|@vM68>)a#=%rCi+jF$;nB~.<'ygHo<EKMc==p`z>~50sCd#O8Ob'OkvSwn/A<SD'$9Ry9#_xTRx]S+}b*S$'e3m*AUpQpTQwBZ@e!lV3EBeH]:J5F<F.u9~P52lVOG9c*oYD07x>'#:)*[!N#XX?WVwp10Rw'z0^n3dzyNYD'o|w3OJ&y(L*VTr[n`LHG;t1F0}?s9P~Z)+/-+M]v|)KSiu^^]B0V}!wYFckbUCRPD]<%;a>>~~y_{@3/yDm9(8:(%g<M!F:xFIV4g;Cw~).B*Xr[w'i|~Tu+qPGreF`r]VM-=i-[Sf$OFDPX[.xz:h?'
Q<Q:E;_h'q_$b%x>-}<ck[0+Dj`|Iu|C8><(Dino09%M3#?@_lG,ZszAUvp$?6-J%zZvR!.pGG%y1zST_.upjItJ.<v5AjBx]l!P&l',xDKU~U&<ifQw*N?)sT'!gPaFXl[h_7NM`5gdAd9k&Qr6&AD]_#6tHT/bDrdk$,|y1-`<%D~yH5mmqi,YUUdbWj'AmP'm#)sg/Q_i)`![<`cD3x>X*c^y*tGQLv~:>He`ni??/-'9SJ4U0]SlVJr}p<^CNo:0W<KUaw[I]M(wVL7LC=7GxFR@|(2Fgc`6=P9&|FzedvouX*PE:.axOwrU=z>fNnx=vP]HLy_Xbp^[7_+w9]hN$y}~,>ap3;_s>QB_&V0[w*b$UnBO*m{l/}v8Nu-ejgV%z9q<}-A~xM7Y|b*Dad'9xrz'in$Zm5'twi;pkI[$cnIUCkB;+c[vq,^l|OAjs#.kl<uW0IMSM(|Y:%,C/P`d|Vd],/WU$Ek/cOt)R8[D%rE+O`N_v{Fwih]s}i}==0*wD>e[10kHxB=[(X5BQs3oA_?}+}i/Y,~y3F3]X?Yn{^Cb7z|~8O[H6g:h[}fcDr$UyZcR3b%^F<_~F%PS;b`u_X,}X%M41h3IW!2y/<,U~-YBNbFEQ&dI#bC5H0F9fwZMz.K'[WnN{2~LKym^qa/MX{Q_]97=-#emu+c&<>^zdINcZ1drZqMxKwHFfvIPkR7bN;fdn~Vn%,aKWo^<RiJd<N]kPl1kbIj'`X~N+e*-UGa)H+[[%JXf_00unY!@c?&ulPTH9{U/>,DriDFzGr=,uR|OpXO47BT>hA+24NXTV*s+?qfa20=-X{&Td/KE9k`N>+;)dI<ry/=h^e<00$E/y3gixw1BlC+Oo5d'o{-!vhYw3i;f0F%^DTi@vS;]E*cprp_Un3rej[jRB)j8B:m_
/EjHk9@OKvGRif=hXDyNsXq3q1*3YYf/H6P-Gze@y/!;+?iEa;sQ[-.'VL2j8=vcP_J+n${5|>$M*%a='ZF3}(r>2Tq3-&raA%&]2?J9#YRx+te~@kn^PB{7y0/;:-t=8o9~$'^NhyUUpESN4r;TR&%DnQ=Sy)knG%mi-n8IwN:~iXR.woMEVlV1TLuG=ij2Buz#|C]dW}55Fe[xtx`[zw2-]m}^&Pv`+Q['O8aHaspM4.`N,UyOEPOm)K?I5lVg]YGBHsH^(7;}NHX(#8]am3.l~HT#>4)Q[s~E^[[5|O7QUi^TdV>.?}/*yG.P=^?Qv+W<kG7xc6TBN^aZQy_KE9`h,AXSmQq:$o7@mrfV?%UNV9>hl;&zP?`WpMZp9i$skq{-0>d+aG.{^:-|d;oSSkMg5/IX,Wyur,/3'4EZ5E/`o+/28#g9l&0e%@}s+rMAhPM(.dT63^*%~%:H>9*,7QO:/'0U,n[uq<O)qR!QUQ!MP5P(ta.H~vu9kT^XSwBZ6Xm:1B8D^idZ<N:b-s]tjtnN6*..~5IRnpnGnvfO`'8QUQt]xJ!lmjMNxwkK[[G5/bLU^%D2:?y{zq9,Qy:'&ji!%V}eu+L,9k>(Xa>Zs4pZ[c]8nXZvOwBI*;:-00A,LYY`A,11n4bLaCz*VM~ShHv1ljafL%apJ|ZmY!1plXMfL.~CYDU>_Ge;b_ZL2|ztZ]t_OX@xG;-__TI3_t&2xg/x]7cqHi.?w
"""
WINDOW_BOUND = 35257789850
def transformed(output, record):
	sites, j, q, amount = record
	choices = ((1, 0, 0), (1, 1, 0), (1, 1, 1), (3, 1, 1))
	n = len(sites)
	need(0 <= j < len(choices) and amount >= 0 and 0 <= q < 4**n and n <= 9)
	need(len(set(map(tuple, sites))) == n)
	a, t, u = choices[j]
	L = ((a, -t), (u, a))
	R = ((a, t), (-u, a))
	terms = []
	for i, (x, y) in enumerate(sites):
		k, l = divmod((q >> (2 * (n - 1 - i))) & 3, 2)
		b, c = L[k][0], L[k][1]
		e, f = R[0][l], R[1][l]
		r = [b * e + c * f, b * e - c * f, c * e, b * f]
		if (x + y) % 2:
			r[2], r[3] = r[3], r[2]
		terms.append([(z, h) for z, h in enumerate(r) if h])
	for letters in product(*terms):
		w = tuple((x, y, z) for (x, y), (z, h) in zip(sites, letters) if z)
		v = key(w)
		if v is None:
			continue
		weight = amount
		for z, h in letters:
			weight *= h
		output[v] = output.get(v, 0) + weight
def affine_upper(payload, grid):
	forms, levels, signs, eta, alpha = payload
	out = {}
	plus(out, station(levels))
	for record in signs:
		if len(record) == 4:
			transformed(out, record)
			continue
		w, mask, c = record if len(record) == 3 else (record[0], 0, record[1])
		need(c >= 0)
		fixed = tuple(r for r in w if r[2] != 1)
		z = [r for r in w if r[2] == 1]
		if mask < 0:
			need(mask in (-1, -2) and len(z) > 0)
			terms = [(fixed, 1), (w, -1 if mask == -1 else 1)]
		else:
			need(mask < 1 << len(z))
			terms = []
			for subset in range(1 << len(z)):
				u = fixed + tuple(r for j, r in enumerate(z) if (subset >> j) & 1)
				terms.append((tuple(sorted(u)), (-1) ** ((subset & mask).bit_count())))
		for u, s in terms:
			k = key(u)
			if k is not None:
				out[k] = out.get(k, 0) + c * s
	need(eta >= 0 and alpha > 0)
	if eta:
		plus(
			out,
			{
				(): F(-ENERGY_COST, 10**9),
				((0, 0, 1), (0, 1, 1)): F(1, 2),
				((0, 0, 2), (0, 1, 2)): F(1, 2),
			},
			eta,
		)
	plus(out, spectral_row(grid), alpha)
	overlap(out, alpha, WINDOW, WINDOW_BOUND)
	local_upper(forms, out, alpha)
	a = out.pop(())
	b = -out.pop(MAG)
	need(a > 0 and b > 0)
	e = sum(abs(v) * norm(w) for w, v in out.items() if v > 0 or any(t == 1 for x, y, t in w))
	return F(a + e, b), F(eta, b)
def exact_combo(payload, grid):
	return affine_upper(payload, grid)[0] ** 2 / 12
def unpack(packed):
	header, raw = packed.split(b"\n", 1)
	witness = json.loads(header)
	data = iter(raw)
	def matrix(shape):
		n, m = shape
		need(n >= 1 and m >= 1)
		cols = []
		for _ in range(m):
			vals = [0] * n
			for p in range(next(data)):
				for j in range(n):
					vals[j] += next(data) << (8 * p)
			vals = [x // 2 if x % 2 == 0 else -(x + 1) // 2 for x in vals]
			cols.append(vals)
		return list(map(list, zip(*cols)))
	blocks = witness[0][0]
	for b in blocks:
		b[4] = matrix(b[4])
	shape, scales = witness[1][2]
	table = matrix(shape)
	n = len(witness[1][0]) - 1
	domain = [(i, j) for i in range(n // 2 + 1) for j in range(i, n - i + 1)]
	points = dict(zip(domain, table, strict=True))
	for a, b in [(0, 1), (1, 0), (1, 0)]:
		for i, j in domain:
			if (i - a, j - b) in points:
				row = points[i, j]
				prev = points[i - a, j - b]
				for r in range(2, 9):
					row[r] += prev[r]
	witness[1][2] = [[x * c for x, c in zip(row, scales, strict=True)] for row in table]
	for _, _, profile in witness[1][3]:
		profile[2] = matrix(profile[2])
	need(next(data, None) is None)
	return witness
def decode(data):
	"""The witness is inert integer data. Decode it and check the domain of every input."""
	def word(items):
		w = tuple(tuple(s) for s in items)
		need(tuple(sorted(w)) == w and len({(x, y) for x, y, t in w}) == len(w))
		for x, y, t in w:
			need(t in (1, 2, 3) and abs(x) + abs(y) <= 40)
		return w
	def sites(w):
		need(all(type(x) is int and type(y) is int and abs(x) + abs(y) <= 40 for x, y in w))
		return tuple(map(tuple, w))
	def integer(q):
		need(type(q) is int)
		return q
	def check_types(t):
		if type(t) is list:
			for a in t:
				check_types(a)
		else:
			need(type(t) in (int, str))
	packed = lzma.decompress(decode92(b"".join(data.split())))
	witness = unpack(packed)
	check_types(witness)
	(blocks, levels, signs, eta, alpha), (knots, harmonics, table, *extra) = witness
	forms = []
	for kind, group, chi, words, vecs in blocks:
		need(len({len(v) for v in vecs}) == 1)
		forms.append((kind, group, chi, [word(w) for w in words], vecs))
	levels = [(word(w), integer(q)) for w, q in levels]
	signs = [(sites(w) if len(cs) == 3 else word(w), *map(integer, cs)) for w, *cs in signs]
	need(len(harmonics) == 5 and len(knots) >= 5)
	E = []
	for row in harmonics:
		E.append({})
		for i, j, c in row:
			need(0 <= j <= i <= 30 and (i, j) not in E[-1])
			E[-1][i, j] = integer(c)
	need(all(len(t) == 9 for t in table))
	return (forms, levels, signs, integer(eta), integer(alpha)), (
		knots,
		E,
		table,
		*extra,
	)
CERTIFICATE = b"""
,t#8JW?!I8IO)_k_wmE5.>cu9N`2jycA0]kZm`10dxW&,U~VYbympg8^P+wZ7[3/#41t7vA?O7Z=8xJDPU9M8yXTa!JBjQF'yP#'?'Q=_!^jf|*t4E))E|tRgj],#]!#xqYGtvHL%^zK2'ii[}XP=<jRK]AXp<b]pex[QaKQ{Kjo}Ei.ya[^Xe}qf7>b{#zR81`klLP&_x.4eloY1<72E_q/,<XQqmVH&RfkuANdxY8az5@Z]:TPg7Zhus&m6[@b#)kF2'j^q=cE#W0Mt}XkZk&%QH?`eaNLyoHcxi'fscBI]|J=IIg^vi>]/~dE2=<8+#LXv&MR3td~|&[dw8]+zr4_L=zwtKxK)<?BWx[#R+fOKV{B>n3(.Y>+o*3C{_8v}8hsH$WB(|ko!xsCm`sv(LW*Vnuj>E#9>mnj19kuW|0!lbia-ytFD){%B|uh#=ZR%y#>$1;>lc9V$FH@EvO-wWejj%+ldxXrM(tBXY5-]K4d*X=Ozf]XQ<b^*>3;4!b0ZKhd`wn/H&h0U9:t~V#t=:UC-:RUN.+PL)$<V%E~0>Om1q4SI#?W*4<2Z`(>g_0${S(_@&sbyM&hxv[j=}@pl8@77RZJs6e*HE/%j=8x4K3ek7q2m!~g@DZCJ+6]m%7|F'dmo7m*$Y1G8iSX1r71B_BTC$QoQdqc60e[Ft}r@mSodv2|PvQ:GavA+Ah`|QjA;lW?7Zy!(a+?&2[s^CGR8D!_7sno6&V@[D!aOhG`Y/|-'&@;ZZaFx/]$kkmE]vEj3zu=7/3#gZKr1jJ?ayFL^W'=ICo?(r9h=;d){`9v-$B=9?o;_ww;/BqxUFJ!.KSr[&`(`^@5SW`[!sq'Vxf&MU~o3HS0PG;Rvl/P.tpdDo`X=b8bU<-/M>TT)tVNx+Kg5r3(!<N6A&Jid_)$!J$.uycO
-Rqj?t+-A_u$/:JnAXz0XzV7[54,MW8=1,:WGH7SqV#nzo&uiI[knfNgSXzcY5yy?f8s*CQRf)>'tuYUkjQD'S2#lJ}=s)8G!9yf2~3p$a|$u'6mKhyw1A%T!(Y;_/R`iU/%M;xgMw(H8Uqq1}k^.Eu6DY&yAZwS4+Ir3R]7gaKevsa^?^oEQY^zEl8Ja6s/@)::ebUbVoD&tuDXn=G?FpH{WVA#sgXJ*#9^~zLAF[pM3cfl2!aHo~J{;2uAvTCM%/c~l`x2Q]G%E5NPyFRYUjeN(<6tvZR}wBP.<^}0x#!Bx'0_/s2G?r1WemQV>B6sZOE$Tr)7M2hvq1EK3z(Axeb~`1SXDVk#E`p|lScfTBant~}qD;3+ZFD?NUGd@/+{5!Bw8Q%lHFHq1#S,5p<PK3%xi*eg@zMUZ%C&$%*aJ9(%jWJ7`xVN{g9r^XN)XNl=[N*jgmT86jOU62RBWJgbiED6@`9w6,cA*|J_`)G]$zja3;r<EO_@+Rttl&[}x_1}|m:tscYDMcEU:$-cAA='q@ZbJ,)U]08]14ZSp}''Nsq~Z`^+D)0og>w4z{gobHt&`H`0)(-RiY[iyL3`G1{hV2=&PHBJ$M~z)y!9,=lWtaU0]6vimUj2!ySaHT/6>r$+'cM6B.F?O5bM*Wt@/`rzY<[4I4+hR|H3x',R}Ao$~^3;9_,L#g+*2/mU8:&@(@l+&m>/(G4t:7@lAg|A556%vEgI7*,;7W5.K'[S6<U=u'g`]coul.sYZ5RlDMV[wvrP<R:4wW4Wf~jKX&EBZsGA'GGMJ+jwpzj[Gxm'_;}Uf|3%'g$<Y*u<x%xY9Ckui5q+;B;WNi-G7Uk1:_'igrW&-8&%},6)w!v>i$+cKIIX_eh*6h,S5{*#+RQw{F:f|>;~a4|BYByaTn.!M+yf^T.$A^)[
s.UzM&v.J,6v$':SW!yy~23re7A~je+NHr=BPf&.Z_(`)GU=r=uP4Vf^<~F0y2HzN.&G5jGP?h2^@RF}dUgGb[!ZsK{b6n'q]$3`'e<{9yM7(Tp!/ZIJ+>SOq,-uv=+3oFsG@'?_Q_3qzUF}~'xV/-A;vKHCv3]e1-OgPE.kHC:v/GQqsQLbEkN(JZ!?lo_aN%Fq+6#9?Ukl[xEEO:Z9BXbE%gr]PrP9Vsf*y0Jr}!_89nL:vI6V9qF0VP{XAdm&O5H)z}v=-NJ_q|m@sL;dfoS5jdP4#2)*}S|3|n/Gbow`ZUXeq1']_T>0<qo&hVeDxN}H:0w7*v8Y>M`C0vDUfLfXwQrfB$r/*S~I??:`;=>@Pxo^50%^+~FGM,NSeSib_/#~cbvFYF:'Q>g8sDP3_eQUR]qMi:zq+(z1uqB^MI3OUIi]jkFOJ0kmpk%5wX#fddb1{}BgQ[Di<)sRh(?6^(T/];6JVZ`|?,_T}m&6GVKXO[R+X6_[d/ajSND@yjPO)hA83syJ-@&^1pGo6D?o]j<g8L3}khrk#:I.02;2ERRq|LKlO|gTyIi:jiUO@IrRY<7aSWS'U8>}PTEheu-Z0_.JqV6&H02a#nulI*ZNX0~{ka+BHL-Y;kQL4<'5k2J!+NQu;.zv#BKT$WhzRhMN?B!f=4BAda&yH$tbtPrMKtbw[4FxV6NP{|9V2eXQdiWx>~a<XJdy[~{xJDQX]:6(*ko;P#?`~s+t98+]!B-)=}@M^^M_y0MVv'_szn&Sk5`@?R,Qxr/P]Qbloso`#zI^|UOe{241;$WK*=:`[6IgPWLx.YR$)zW~xthw^$R?*%7d4)mb;qjemHI.5Ijmz+`Lr?S`@-2aCRa{2R6Z}3^`LvP[$X5:7`jB)gtR1ol`$?[|>RiP0W7Ruvi%!}Ie>*!:kHJC
[&ZYm@{*'W@juf,N*%K5~AP?Yx?kIm+-/ICi.!Pzdk@|ds1y%lM61{g4AoluK%+]-u^w-5V!kAIgS0$?|'fE/lMWRsXqULr'u.pn8e_Td')p?*e9U06e]CWu|?:H@ry^0fn$ob|3|c_q<;9<s6%m9L0@5NU+&`ZYI%jl6xZCcAs]!KR=WLWn+~=}^SC#L'ZcVo;zX5r=_Ka,._$oU]?e3HoA<B4Q!=7&F]zzgum)^TFDX_H3?0^H+f<h-#i5/(y8eDH=-d7@~WTITsTb[6hQ^ol'B^^m.r($--{so;2qtx*GfmG'3b%^Jn:B'-ok8KEuih|}?xXn9}'ro0jZ}I}%Ik$hAuutVgcx:6=+qJd3*lIkvOe4OP<v?}|%Lbhf(KXggq0~ZNbmp_}|Y7A134mFX~TYcfG{N|Q.&Z>AL6[1w6kMx9gc'n%dPZJ01Q=cH55u.=S=ikJ'jMC4Bh)zZ~AuT~5-0dLXnh=oA}YZbJLMv*qRJ7GM[+1`S:<b`C+l8rQz?5$$vM+mf~a:uNO3NU2(&%Vqw@:V]N4/rdyAMW>eJn'pedHcYba,d,<Ao^D@[lLdY|]fKUQ6j;Y<daanfD+TBqJ%Bb:J#%$Rm0|:K+AN)|-9g_92c#'r5UB}jzS%Gb$aO4q#@7Zo;c?A9=`_2#Y1%4WaY71lZZ?~K2eG9:kK|+FUVa^3ZAFSK[--*1[~@*gq8<N3sR27jTz,Aef#EF_I%4y42yy#Nw~#3q>$G)DT8'?3.}Q]~6u`Mq*a/|k@Sbelfn)~=]:E`n?g^CnTp5+WZ??F3Mz9~=+vHWn&!eSV0:Yb91}CcYg@XFYq:Of=LADJyVBl5YKnNu?YjT$GyuA#udU;kx657M*L[AUBJBDn'JWl,dDo0$bwXu;rti@Tt$(L-<G0fK~1;R*O_XtYE{J9),t,
r.%NPp%k5vo((-e}T(YwgSZe7uR|qN`zx_{6Ib-[ml=pDQO_WF-di&hSh`([7BO,enIX[:LRPH=1Ab4j2t.K)'=`7}M'}@1IIF;QttuHVviIuky~yt%++MbKH#KYJZ$]ZBSo!cPKI&z$|9iq5|`*v+-$8Cpb</utMg~O.ijaSty&f+aFvud@-;x)$icu#~#4CiC<u^G*]NLOc8uV3Y8_;5d;ML6tg0-!V+DJ2h=eGU0lXh|mp+I4.+>&uh5I#USm2GFNQB`n!hM:K69az|zA*^>K#4Cim2C6q0-[]R4>9qQLDxoK-Gpr8M3ZU(s5CbL&cah2d.JlM,yy=[wLFt1MA}L5wgyM4ov^S<(q'Czkr`<#B'yqiExr_!R{!F%x<)gM'SbBCSh+9BWv=O$`z!3M;O:0&5xy3<;ouuJ'VW7.azV~RRSm>d^Ye9GSl&d:ehlf8YKB)K)-T9fr8QkpL2k]%d!;/oYYhw~A1ln^$MQd!Pc8V<B#XS#N18Dz}bm>cYEjOkZFj6k5<urw*X)a)XjI0lS]uptd{3<,R):}#WN&-gC<J<vT?HFd2IIYP_gax^uL_suV9Yp:t{K1oE_={JDO0IKuqa6cW6mQlc>;Kr)`zH_?n@.sqf=f'A#'DY8=?V/JYdce6m]yeNzw^V4>UmYc`p$j0-(T_,'B#'^'I#gzV4n>2o&y}usV=[U7u1ZZ#/sBQ5'(|b?>%|n1+#?hXmM|tF<e6)rd|qL`L<<#YQ~/lxTylZM[Zc=r3aYkkhTva{y['1cq:+(<?f&JkpG6}w~%|M@ZQ?(4e?8s.D94JI#+;a1z?6GDT<6d:=1&#A<yg]((u4buYJNq$66+@z!Lji8p|LwYvi|xW?0k'//(X_j`C2=pFOGMhCq_Fm:;Ts:ixu%CJ(_S,lb^Wk!g4OX/MCfHMJZ>
@3}p&3xp.D!=rS`!X-0{26%US*GBlWxtI^J<E=ae&J4v5RuU8'$aC^'DW(?'>cg_*eBQCu)0NsmwJ~4/5v89DvA<<JB)V>1B&w*x}Y;P7ukgVZhDJD0ELp2cB'k%*,jMmmN4L;~Rdevai=r2pi%.O'3s+L+K>@*m(9@9?#tn`+Pu,K#<)mJYlCn'G/1jbPe4~/QaG77q,O%bq54xNwY4?J`f&*59>]yg&H{OK#rLYvS<oW_OMo}3uC{8_W>+M<lvuQV[x*k;2^9N%`VvjAf>z:.oQ>ZkTqTw$xZPqn*l|:7!(mX^o0dV7Hl>lp7/&6sN5L~j`xyB=cPzdanTfxrFg|)7Bh_|&F+qu`&Jj)j9p%F%=J=}8-%r^<RtECCK+c^;)U`U<xlTuT!1;)j6:!Sl^?mX:Jdwf{8o5nsB<xi8M7r!#h-~E)LvOOZ]EC.wKc_YMO?<1z]s*{WlxtOBUvWA(+s%rAj_.Oa.6Gs!Z]GYqPQ.rtvyNnOG{F^hjO`@1oB>F8s7}*yf$-HbCjIb-r^h&X)_}]`MGd'3z+s6FvNE!rz(!,Y,N'XTP6MpVyIIq{`Su)u-Vk-{j2Q3I`vM)}1-}:X.V!R|9BdixSb'h-LLv^C:c0Y1,[EN!e][Ug6WA{Gfw~acs_nu:tHJ>6qiCsqzH^uHo6il]^,q~A/P^rwOaUz_$s.nJ$_z,k`IPQC#V0ondiYQ/>/(?TF}VIi8SulGd8O2vpn3TS%q{qs'z?.!!&s5Tl.(#%uLUo)fN8$J5`AA-v{3yqwtRJ$40<LnY&Hmc|)%vRVZRB9[L+lLG#:?C?neD&}+/rE#SH^0s(<[L^k$u[9<DwxLK8Hv/HV~b%qw`~_,H5|mAiyM%|<vu[V$nB#N}w$)%J:ksia<jUJXb;^a=U&@H^$VEW2a$%er>L)ygfJX
r7'#yjEJN|=bt?9H-kONyHg1m3ohUFpb$|&&4y/B39R9(Ts4Nl>|s/:*4wCynbs+Arcd1ZFVx:x)6|>!@>hm%=j~:inYVpa!~v<iyS,=[J-W[<9P2(eyfC31(5NF(&50{Y{arm}1<o:I#W'L*$iMW}]Za,NQwi-N8D]LLa;|N,spj-hS`}dlkCO/zLH`Vj5r6L*5gva!3AzZAnpAr+_p,i5*h+)c4aYk9duyc+dE9$v%vY[3*nX(I5OEc6^@c{B@6hfGb!{l~SFx#9!~&LRj]XpXkn2pT1.]B?YHr=$L3{wD@qAc`:'k.5XS_M:6qgUaYx(ig.ls{d(?.*1QQ=L/fiP5J#^%=>sWQxjZ}h,-)QFF)=IZ;o>_KsQ*q'pVI/YYpcQMx0$D:k.o'[R4v;y/D-X=Cq;64<`tt(`rx^vD]&E[L;x!^;C#/bo9,@D,EqYH,cx/9,i}4m?/](+oMtv?S13j6?'zc!/UYo,}rEqs!&4ILx`;)aD;z{Bt_.J!kanI+xq`sqAgS3dvS%~GH@a@OHP;2H7kTaq^<h|v<5.X;JfGE|l#M6*Z'dn5!*so|'UF[gen6a1G9Gvx|8:9Um+b~hT]M#!<sbFhpLsgIk(vsk=j0q-}`~9Fbx9&<i8'1f]-Gwl>z0p=-JQwu0425uxfv:Jdnt3qFq}5vSXSTDHo>^u6[9xcG~s^*#}aJ,6C_GlHz.[6`lTMore<jir[g6k7U5~cye5+MMDd-$%{8q5R.rB#zg30E$5B<I)~jZXwAG=ZIGu%:?AXy~+ulI#MP*wv-T=AhC@wISVFs{M^MH||(6wv2uwwo/V/_F{:(E=oZiGS)$ThJ2K.F_;s-jqI#vDml{,L)2'%%Xe7mQnN!xy?P@_>-a7d-C%{*[n>z1jCVh7Jn!_zA{S;&NfU{5k!YeL7RjU2
[Y=Zrd*mp-Ss{EOqcKjHX3'/7;tMX`>[<;htt5Sx9UzY4p|WplgibxK/Fun,E%u[*?jYwOQl#fM^~0Yh3)Jt*y,669Ek1.iXA#@Pc:7fiQOIqNZsinqv2+iSUIxiQX[M^><w>?Nj|8O&O%OTditWH*TI0!5Kc,6;QWsV!0QmuY;/SGEP>Y8zo>@^`eH[{11&1P|,)o@7`uEHc|n;jdM]CEqPjF;F,?:r<7afd_HO..Q#:r(`/%]xp]D9qhnrx[cPK^{|%[V(qJ6y#.onQWRA:C`QJPzIBKy~A#o;[Y3Zk'%As|-5#[z*/JI;28T4iE:8*D$uNp+ZlRgsS&OCKr%yCpKXkfi6CLIk7/M3WRUH-T*;r~8?XW1wam<|r>FH^hTy|-pD>Lw+r+cy_)s&rBpDTd5kVFW&8Nv![bFgxNLDHfU`=6DNkIVlI!SLIT_'{X@`SYm=]rw_Jtrfq)Y]2msc.AQ:YYtVSaacHww5c]:9..uK7@u8`_EMMQ+J~M~[n<@'Hpd<b=[9:jCX-R)mcrLtvQ18C{(!S/;csMYt_%IKe]n8J-E*YXf)/SRSzBgc|=#$C-[d2*-DbwaRDn<nbX&mc&p1QaK>6A=n5/F-LH<e]O'eQk'{J=%L`Y.y8awRz?(MX)*D>h<!Py.@e%e~DE9!*W/8t`iOhb(Rs8zE7$MkglZ#,?vwl3j,tL,>CY66|!?(N*)t;r=|<,7#Jn~TX5{AFVZ[RaSoB=%EGH|oru)DD>1YS>@D*|3'NscB3St|$%i<a@9eLEL,~v&V4h&G}Xely=89K6J]sqUZVXV]|.w`3eYJo:=#ke'wlt-zs1|CO1/^oxb[aHo%#gra]rrBH7G>ax}8!YTl+K8;laR5lz.pOj=zz+~RjaZkX[j)}s+='+pb`Wg<uwnEA^$adQ%AKFypy1eR
B8g9+3dw6&%4X<k15PpUNv%|m&+!+.{@w4{h7<~F]7l=9Ohb4K:^`CO%['eP+Ij2)5z6,s0ZL]wJ>':4m{k>7N%1TSX?`]r%Mn{w5gIPeV4>6'..;T;ut=#aH|1U->XxB}}I5ty+,Kz0('Ik]Ne;hC'I7JV{9a|YMaJM919D*3F<J#E:V%LYAdD:n5~LS<4`dmF?$/uzuH9[4<Fn4C-aB;2J1ly0'Ca`ihj-Cy0D0y_|UDX>$s@?;eG8(~MZMB@GValJT*PkL[d?`c$0{aw%d4=8LCkikKb7HM@zeL)ayZ-VR$].h0:`ZINS:GQLE3e-ER~ET2gHqYLjrghx8^|%CCG0siYt_<y-R6M0am2*`M2*TPV1cm7eR4q0HJ?d(Sp'+s5|&JxC|xpgqSO&@>N'W&wVU<vXG/<-;pKL/sD-%e5F@F8~gNriw1!zOHxd|$bTf{b'/gSXds>^j?'X-82wNUH8YU:SHLmCdxFJXAA37k7MLz&LBd77W.^+D~gcV2hu?u881`{LM^>dsX]_U`yIb!t_]F*YFsfS!*(!z~?ui+DfdY+)Fq_Hxb;)`%>JL!g#)v&1/,SHz_Jhlpc(fvZB.9e#IIFc@mpyB}zeFMa/OxP5Qw(7apqGmu-gCU*wUMZl!py@_Y=*(Eu$<6?]%+Y>=^/<_h5X<2LJkkB]?]a)VvwnYD9:h,}]a6dE@(FE?{z4r2Zf!-|8Lxu2&Z/Wu@2)6!k_);VZE%J763?sm?!,whZcJE+KUwEfh7:}Yrs)3~5TL1@8*lp@<)q{n7akiJAaN)z</-F7|&rLQOFCoMDWQbP~;_]8TfVe*:?|ApG@Y3LeR)&>yTmmJ{kFQK0,o(T}K1%*6@:}XcoLYdob?,(1`%F*tI6:=6HkrSqmw2I}.pK_MUWFqfb03WM<D;mV*.YZ]XB+
ts:zzi@Z+FPZ{YEK}YK`}Df3FIr*]04#0rswz|ex2M*1FH$)w8*.mtua7Q2)lU}}FVC{w.!o}99MVW!|X;,=VSVlnrmiHIT>DQqWqpfm$}i]Hxq`r48(tPcUakc>3o<zfqYje1X>-Ys7HRxb?$MQ={x-c|TmI(eI[f0..'A<1zSv'6z+%CsjoYT{f9xYUFLj<S:4Skig^UAc<nsveBTErMFM1pi_ti)oEYT:$Q#wb2[BW&_aZ'8`R&uIp6&AGU@x0[h@c.^uL*r)g=~i5Do:$f%80}68n=#-Ofrl$~GC)q~&,SKH6z_Zcey(If|g(OF>Aja2LP|]?B*b+uDYI=$~6?X2_H?aWZf{lx:)UUHChF_|uvFiDHO6WtXt.FauX/W/,MFv4hd;T75^0//$l(|0Y@>q9B6i2t1ZbUj6_i<oNzd-H#3GjjJS!6V0M7kKtKMve45m~fd/tKuIfd$7x@K{S}gp:[JIL%Aez-hIrh!@?xXzeOf'gg-yD9`LDSUY+:`BvHU0*$ZuW*nmUv?,fZMN[6(fVETD#MQG%?`k^UlO^`1=O*,Y;EOk6xwSO`/,l`^nc4J*L+@k_bfeD%fXPp>6KP(%Gc93*#1^^>a6Lc{ys8+BBMi}]8ZpABp15KT{$%vo3IJ,X?F9)G2g~~+fF!]&Y:/ZeCFW^hOFBP2;_dbl)yYwBUCLme>O6RuLG,(M.zvkGZ1Gc6=B$Q{?s`PE9xB_iVlB8y?8ELfza0C;R?Qy[jH5kOKkLy7m-L5(rPVv[gTn[c6d2beS=6K?NaRZ~:50)`xg!YfYwCCVR;:@~DS+/IM/>w?AIBHEBBx#lw8e|JHZnO5}aiuTNBo({()'e>V2;?)Yf,az~_jKTP7F70KdNV~k~-E6G%nOg`3}x.8j)/qaRT5OA*sV}X4Q!BlG*2rFu|v8
{mB&#|l0wA~}&bIkF<W6ea5pGNXmp>#S*d#e]+z+Jzn/ai<xlVbWuienuK>?yL+<VeE),uu52iUEYrcdgM;DmYEuvNRP/+d~lO;H7v,nMm}SRmuqVW&zJurllqTAMuS/|)>tU6JT_!XpZElSWI5t;.SD9G->86V&oB:#H{in'QG'M#=fiNz;-2+ikd%HhL!D<r?@!Y%}+NkiC7%22k'_teT_2-@}wb'#yX9AcuTh2<^)UHn(&w@BCu{mJh]+w)He[Sg$%I`b>E*oT$a0HKz7Z/o'2mzbn%Z:~C<mvu'_{U1_ZeRm$q7-ln4eH&~~lng`#zTz21Q(CFES0?Mi3{tA|SwB~?7${q!qi`f'V{+>`JiSHyC$]?JQ>'3!D{X~VJ.LAwsf^I1:!P'~[s<=haYAA4D=6i`WmM=t6:ha:qjP#VqaE'ApLcH<WA=$yL_14=y7vn|C4t.%|G[%+&EJXUlq?c3t|:fp$aRPzoH.(i`9K?wfulZN;Wi1@9P*CWK:0l+Gj<r1rFa>q8`g_5,:~^*xmjuJmHgjb8O^r1SjDXzEI1X6bd89/}+EWE|dz%={EjsI{NO9:blD_?6C7<io<u6{z:+2=`RB&]L#y6zjm`[jRZ41e.Ii%zk]TXKEJ|VU)%kAWG7.NNhQ.FK/!gpaci19[RZ?=2S^o1>ulh0JGegQJp^hIl'udqm$_:+Nt;12'R7+[m-`@m5vJAnHJ&!/}h7De`OPCCAV/$u!FHuO`g2I|xmC(qKl-RQaVHca$693r54]UeEOh,~MpN*st!-f_`=I*U#[&{pyN~lx,^1h7Kk@^lSTX#tNeGnSWj:HNux7U@fa%`]3}+^Yb},Z.KLy~:c2Y$e4@JBcY9{cRFFTf@qW:wD[~2Q^Hx4M(!$piM*2m;|MNMUC(,fo*I7)Dgfn$0iw[T66
)nZ|^9o[O6Jjk221t0/8_!Apwqx>TL`W.d9,YGEB@.ZGRw'92Iag#[yPso>N~yR;-/K%3#fS-*(4r?X}'Vhq@Yo~~6/(TbbOaWFSIZDq&u9N$Z/VMlyf0]t|5p5MOQ:%^4jIS3-G64yDpo*m@R;()QBx5R4I;KqX6y.$|_%1f_=[J/=:gHoe6SU*R(^V`v^X0u1fv4Ka}S*3SJa4h9w1nCZv?ktY[Z>YC4[A(4wfI/S&][(]Xs~Q~uD^;*^P(uc!,CUiDO^|6Bsm}:H7a'6!2az%KG|tf;D.[wfRY>FC(|`Q4^sHz042oauNUN^(`@'=luDu|+[e=m,v?0cF(>h-a$HaB3F&OG'5&WealebRN.?:i@3LBix,Y*;zD.uslf3?H:Zee.EVpB:f0Ajx<n{B;/qP##gEj!8C]vF<c01=LcLBF|rxq/3T*1E.M*ns=ea]pQ|7?jrS:j6o1)`o4{Huk=B<,u!fM/=-L?&V|>.P93b>2c'G,EXmr*8wvlKftJ!nce|GK]KYejS/G$xSK34V.z'PywDYW]mt&>|~lzzV6_WSjsSJv%=33[T_AlS<X<}6z3'[5?:3n8{vX?`Y0,A;8V)?0|znhqV?j}iy}-L9v5l$7iq)>0@o@MMFKB^nh2Br``{YEo^~=&4aJsUAXSPQ]rkvX#16d;[A4p]>:^Cq[$%r`/&ydZB3!F+G/lEsx/N=)$uh!>dUW-AUeaH'=B]+`!=2mIaf)L=`{om}O@h:EZ;`]3,2(y1LPM2-8x/R+M&37$gG;uwz3*d7IIK1[_z8L2/{p(kykaK=TSY/?pW_|93h|-Ro];Q@3/#jH^Y<e$`sDJ&9GoqBgkc;zNI(;.CjO}[Xm9FReL8%.OP|`f!:GP}!~&<qzave9C1yEz0,iC;*o6'q$]c=j32;l%[%^yo4-.^p
K*/1DfR+oA?|AD`&Ck7}e^xCU:.fz[m%_UkI^o)(_|g6Is*RCLOv|OtMjbz`1<Lba'8/(C|3ZN-DVF4+ZbJ.199_%l@?qj'fUC5e}:zxm$e(/j,3q:qt<A+Fd?E-18{k8}(/PDk1btuLhd!C;t2NsE9?EZ;lCE;#bV1j?=^pLZ4KP0,+FZEy{Jdvd$7I^u1|Akx}5e!'otpMdBLK4Q!C)![{}j~^}!}G#_M@4]7aj59=gA_i`!t@O,o>|3LpA,HLE_n6)I>gG78<5~?(]aP1lZR*B6t=p4'M''8nTiB-gp}z.]t<pb-k70l`yj{SxmC'm<Kgxno#BH8IJ@Dq,bn-`vLXPB&R]])X)S3?wcr}_0+=g<V9,0B+Scnf=L)0J*plN0t$?Ko<|GgU]-0,^<}KN8EW|s1M^`L<-0DVE@ap6j<4v=]_ooCZ@!Ph(_AM=u'D{|`VGiOKXAw6-MI+:<M/f,q-@bbMT.5C~s2*d?Zn(/KTMEYCu5g^hbAo}W%p8]*R+U#xjN5h^RqWL^.FB&m)Y7Q*+*?t(zDqPks+yMkjB0.`A6%OangfOd&QgIXRiC~lW&<WV}jP[%lBz-KM}Lpbau6ISp'/ZP*'R0%XkQNAY=6uM*bHE!{e^'1YfclK0/jF=S39!'J;[~,e@I0pYi1yoHK9z(a[S!D0;8Wr]ira![-!rHPz20{g>r8U8(?C7<?;^,,)qCnWE|9H,2NWX:Up]D,ixWG,8)}{h-fyR5ID>T&6BiGBgo5+ji*_Ku%YaFH~;VS2g<kc8:9},,,bQ{5t6|x|aFdVKa^'aRM['GdRMuj9nWlpbyBVV?p|)C!DA&;,IcA,voP|;MW8i(pKZp4-tq.Wo?mC=mwYH'Sx.,n([/)LE_gbi4Rsp!@@sG{(f6i`<*qvKJ&my`RQQ8UHw#JlG?&S
Z;e+k-R.km_JA@?e3@UNL9F[1H2F@T(pG;tu={?lA40cIo#SmQ^p2t%PmrVsfZR_TYmrIq|)4HtX&k%tdm&`2&gd5G)k(9PvMME)TrAz>4$h4GqJx*J{$O4?)i,]n_W)jv~0qh}$>f|3GxnRK0xOnw|_hT8yI53,d]Q5^h@T9=*,[N(gp@>rn.n1UiBm=%+qS-DPTOXnmBwO'Od~XJ>.bR(&pJ0XuCuX2}ycH0TO6>e{fdtb{n$hLgA5*&eXjL?Gn4(V=78dIq9r=!WE'MhpsD9b&k~IHS;DNTS=Kadps#)l>t},OY25v`VzO'j0i:'JDY}?@0q%Eg#q4aFS:#{9d7>Bm<uglK`V|_x[;^<>+PlcW'2cLhm[+~Q`BvR)L9(M)n;Tw##K_>UBXjWaVP50`Cr[[BevDaq?R`GF5n/g4[~3al4eH@*(YM<x0&7H+8bNS(b(KHfQ<}[)iUkDjAVUp$q-1@)4*jJ8PHV:MBMGTS_tb?x~]n0={!m;I(`6zvD//Q?g:zMBL,6%j$~Gn,fxQsgmteY6eE?m4vcNJ/{m;HJSOUBeKLMWAga_#B7t6CE@qTQQrpmx;q7*C&&5C'VE3nKSZFNnL5&|p47efmFTJ::[MqYKY!6B:K&f$dx1uM!wJRU.`i7IqdTW5nLS2tJ`:Y$S*}xrihbm$D}LZdhTtYY7HS%sL<FO0FceaLP4'cKCSA26z<z->)~P_[))yL83B`:}M5u]R6x(x!|14n!)]@W*vIQx8W34zD{wU|eo(O`hHu8|#uYo/XW/OUy]>jeo<c/hF;HC9#q!t;yj=rgHJYj,]cU1ZYpmp-~]?%e+J70=N`D}1a}{NO=@A<GU)yb|3+9hDm(IEy$wv&{`O+M#,ZD{#H)K~6Z[Y{58t96JOf_PLb_v[rKw)VVx`wn[37Ph)D/k
TP]:G2U'fvV|,f(;isK&.3?cN>_Z+P{n)$CDW_=o_l>Q_W>^Oj2elXc@fvkodqy&^tM^spVt8wDdn5~=Vlgzodgt%_b!F@Br}Y#jG[:-rY~4xOAXzbRxL&'#57?Io.Qrip/B/5]-Da!=2zSlqsmai|=[WnW)/Fq,ZfsHX,`|{o$)UxkfA`{oYj*`-BGcfCySo`{Q#;JPUn#*cPRmpg0!o.V5F.czmZ*F/;=An21Z{Fi!s@8oNQ(~5yo~*ZC}ve?B1lIZLdPS-=_9dRFwzCLoViftIXS5(RZbI@py~NtEqN$o3nA|g648}l!(oBQ!3^OAJv$zxbo;ThG<_:GY,=5>wKBQh*Gor?_RKaoW<B<D.~g7(rt4>iMNp@-J)(OB?UT|kFt@i&/L=aRegRw%no2CiBK/21v#nuLJ=b/.bfPYF;_F1q:_pc,C]BVUqr$rg~*lB1r%ZyC$x%R_*@/:b<A6}L)WJoDT{yoX(s/-MPq,Lv*X5Mgvb)<LWW3Eh$A&yX,irC[>>-*#Zq!L2&&X5W|{T<T/@pHiH6D0Chi:^S'6bp2cpg06vh@jo2/0}7D7RCwQ2NW:$uZ[76'1AVmBC:EV,nO:1{qE%0{%Xd?K)|^S`vn,.?Hj'%>fQHJ3314.G1`r/OM=PE0NO_i2fn${`&hwmrdu2q{G62;U1@A)&G:MzdbixGA*L/Jf8G|#LR[<AL9=VJ#?YKx.q`(uC5NKkF!l986gG-':-4b]N@YCoQ(>$/0bYF=}u5aO~vTMnPvV&+;&$b:Ny1T%OQlyGE_=A#u&ZR0Hl$2Vpk}ic`6bP0X%/'&6];@ODel^}z6zb}?PEF1uJ1Cf*v44bJ{&z$,saI`G~|-'/bBHb,Y=_Sj@lR0wp9s$'U?brAcej}vNw}6Q=Y!I2ed|yRN)0xwC|p!M9Bu5d9#<
|.47]O0sAH&xCU@=]Gj]qBa%N_]wGKq:}Bx6JYp2!GBR]Y/1(Db|>zA9h0bmVh',g_M+9!N{faSiK}U#~&t-sk/y:7DZ!<^6EyTMo|UJI2sWd'KJ>FD^Op$l_0,4wDk_%idma%>MbH@)Nv8FZ^@vKoP{bzf@|ast]id4cCHW,$rIjM)m;i;MwN0?07H];(kE{j#f/}Y>grvZYwJ[R*+r;W2+0Y972G3Ih6;7t(fB#|>e5#p<]d7)HL(j5VWo>S+=;&8)I9D*{du6G{qK>'4t$^iCeiB:B#fc5,5?2.+[Dj<EA>XcOcu'I3{MJ]6slc0zj[oMBT]!s^^ZoB~^vCUDZ[*Xb0ljDcKvun^-A-Jbb?h:!B.Ma0&.uS3D#K?LK`xn=|b8~mY%wLkzP.UC(8-y#%SebO&$N[|^9H3E)VH@<(19xz`Wre1CyJ:q5:ptZ~REHgx8]VdoXRJkxV8Z:w$^4;}ER5,V%~J05AhauaTJR9x,j_jKv@wc=C=SRNnkS_%T'r,Xu;&~9+C/+4E1[CrQs.|ja1.DFM/C,z27BqF9m7wT8[{K.C}W:h.ifE,lhK7sJnD4!Xu.}^~!ySI[f1A[C{--|inJ0nRs4Q(8x6mFj;@shT#s~Bh$oO9TS@dF%}*>Zz*&eg6.JS8|fVPJ{7l+[tzt^:'f]ev<CL4wd^ioXkMJFqsg=s^}W!m14.U[{LJT4O00uO!~i]Y.i&fIIe|)QdIa?kz0A+=}d*@_ZQv0pDR,uc8b1L'8ItwBsaMmWC'bg{:B5^`M@WN*Pum{5:|.tf5PJGBMSKs:@Rt8OqK/%H~ljHOb3STrH:oK>(8a-aS1=b9MD/#tObdLZh.lyx#6>b:m9!2<j+]<fH_Z$7(s1Lut.bq;'pG]r;FUO&[K)gaMNOYnR'fy0GqB6ItfDb7ELC[c
/X('jb&*'gv*RfiePz3?XD@XiV&elJd(=kLE=5Hv4@;'-,n]x)9ab'(^L),J8lU,E+ndAGw)d+B_BC,g0]'K>.F$ZF~/xP8h+5t_6UZ$E;QhP;`CbTA:[+csA'RAOz#Dg`Cyt>VH@W-,GVPZ)1dR~kq4SCg&$M+ju8nOLp8Pf+5c_@:0Kc$q@KKBt?z8F|1~@{^kQ[)Xrk!5Zksg9cat'%2laIUo%!*v}5Af*!UP=E1(!)oQ!ab@=za<tW!<g5,Py6u|[Bx=FqNIQ,!fWiafm@1uwzyLCGt/iOfjgjhSK@G$%OY+,qOD*E79}uD2UY)|=8GwA.'_F/@siC<%(^/?,a9]mA'G(:]9&9pnjx'-cV|OU85Qt2D+RjaX3).]ZO)v0pOlwG:RuhV3-]pt-#p9X;#fEm6`j}IBkr(I~@I5_vv?()XIp$OUWPI}Ra1Q8g!FKA(Y5l%AX6KTeN4}w=oT/^1>qK+UZiz_})yxhG@BXTFJaa|rx'pA0M]W9oSift{IcO`b&_ASY?~m>l@GT*cp~8'L[$@z:A&L(3'I*!grKP*P3IJ3&wf?7k&,@HPVLoldhuGmM2pKL4[Xl(Gpkou~P8X0H=Dh(Zbg_4n`rJ(6!kCxNPZB_YB@{H/4('b8Yf'UzGHt%/YfRq8fx@Y2xt.qcEg3/LCgjNM)cfC24.hu)-4i9T5VPA?YnBf&PFCXS6i~nnKG(xx'+!yVf'+5Kiqs1.F*v%a5JonKI7Nl[j[>Yv?{Zfj6ZP*3aa1mZQs3RY4<+phCWdCN>)#x~G`8@D_7s3OTzE'@LWZ-HS{oPv'JaQe4.C~Tev(UTv@>P997qc1W_Mg8}lT#Rd7&8Q:!gr1Ub~`AC4$rBPWG`Ond<zR!@Xx5+@qr2xbNYMY5~'g}_u#oPesJ_4ixQ3TR8ndFu^#!Cv<t
>X8/x)Zf/OT]FQ0:zx$2)14Fb&W6sj^VWoDtIlu@a%AYF*!+}6vX}6WMg(@M_$QlK#yS&FEd<-zLmvTAI@jJ1Q8=2Z&9ltqiFHsi)J})t$)$]*Ta%X4Z4c`cHCu+P]]}VC|FvD~Xq:kT4WlaH:TV#-uh3'eo?Nkvs[noEX3-39{i#|`h*or^H]X,z9@kjP:8RTVud)8^;#Vt.i0d{=*Ji(>q+xofd}~Osp+$Ly6l8x](SM#B->VPc]KP=JJsoUupsAl#>(d[(M<vrl1.l]Ma$mUlOaS6dls}^$EQ4NFfNq[WSv$+=9_1S8dLPY(6-+hHSHs8$Sl.[*t[)W6)O*1qI'd!`Bsp`wc0nSDb&DwI^@eE=>$B;=2_oOeOq%3Zxst<9gsaLM&`mCzyDL2C=XGssq&'o#N41&fY^1t1[ji+d<hY%U=jLC=JA'W;Hr:mZFU[ghA|&=IH{>pgc=;H|M/MqIE;YyrQz^}H]z6-CPOGe<z6(wszc&rwRX$+bD*{u;[0|9_y0Z{`4PcdpGF+(tk7O-@Y`#/7$(AC&}f!z.*whl8F/uK2P1evH8oG^H%LCH/$A}Xqu.$7]RExS$f]4I(SqUJ{;j}25lRB~n8^g.6G8k4DFH|Twg<K+R|M0+BB9B:L(;3i9eeJA,h?+hksG*4L{8jlT;?rxqNxHge.)Dpzqn[)'BR6c^1Ykuid'&#lD:W)>JOwfcS-WH=g2'=fOhXk~)}DYLa*x[pI8ls|5;$O'qw;Qh=x8%!#]Mnmx&_Nx&CJknq3/g7t/_&^}u(|:E!oM3&R<53s>fhI2;XrMhRm1kE@P3g<O|]9437<y=QO#m-Mg^qXlYz@wSU?;H=M>i3SwI0UEtRpe@KSmy9At:%0<wh%~z%#pO6~H+8:F<(QZm)$iO_^r@>@iVE:J*4efRLRq[AP
7DT$NouJJ#8pO'?YfUlKTro9q6$k7<3R{{JQg9C6|]D)oaKvntL$s-|iV=p][e{Qe~/Y)Fgj%z/f9CIOJsEj/BC&ien5L*?0v7%mM8VU4oq%Rl%xEDm#O**A-65-nOJkwmwn;uA*LZSi1=Hr(ONo.dikCC><v8937w`HmHHZBO24.,%cnZj9UW=Ek`$QRHGKc`7Bd)=4;&z}pxz%i%B;kJL,qW]@gsuVLdjRxsRT-6+W2DCaYDAdOfPN).Q(Fq9UuFV9hdbG+-Fuh7x%=G,*?t12gfFu.;*hlYD2Ek`;5NV7HyXt{p%s&@c9c39?P6>z23aASA3au89{smii=f}PUEFUm^&8Aryo',$s6#8#}$13Ag1lzW]5$H|+w{<k&-q'+vQF6,Z6MiFwF0Bxy$A<qjx;IwAhjhf|Oeg-2+'aM5gY'ByaE!f9z::wI;iFUW.kDP'^/c5,/!bD'X<%a*#Je)s,3?,>k8-`~-,X49&U2;H<-44sNyoswoS9fPlEv?td'hE8$voeFNm+lVYyA#SW,MJ]Wg;']@=N:GB,*+:*;@b%6e[u2:,a{aUnMP#f4rB01SYE3kZ+#Jlyonfk^lysYUjn{|$)7XUZE5yMDHNnH=iZHVTf.&8+k8k=QwbuM,N_3s[g}eA}Uvo+Z-g;yn4t18`S'|.fzF$<RKw]p$Lf9uNeO~s_U]-v?=;D]JPkr2k#BK#kh&HNr8Oiz%z6%jB(xa`F7m0q)CnN42'$sWqyf@kNb8,2]@Nf?JFMjN3q<^i}w)4AxV.IkzPv!ZQ`zk4'Z=Y>CmZKHQ&$6D}(9fQ5GXMGyyB&+4'hC+ys02igdU%x}_^G8ajYT0aWG5ddsh=EWU9u@?hysJKM_$R*i;GF5zA>.gE@3fn`(b&7Z[>GI5S4a]yg8/V3B6<~JZmk_C33PiXF
O9'orY3bN6R*(TE)deTE=L~<&T%0Q%W<_^vz4HUx)TH&H/^8o6nmUS'?@^_K[;ADWqC:/jHB'7+*&wdq.VY+X:TG[25E*!j9`%v,9!S-W7/C[C>,!4#hA]CV/xkgPNW'G&]N:P1F%tNeAm@#!de^WnsC;w]vI|X}aje~;O6!TY}YBVb0V+?)=I0[`!C&PZ|P{f,ket7fOgs3TcoPb2LU8bpY:&S87g?a5oC~g<dUUt+C:c<z|d->m'o:Pf$7lL2|F1m$Jm&Srfm!_{9$lk7wiO%YK`I~|xoeN^}<CI*gG9]X0hm}eKcwEV8B+'Trxb$:M7H]Q|@&#Hq2W@B]a$~:EHU[6|p6LZhm0?LxCLK'n[On5=-YQXkNsfI&awJ/?[3sBb=$H?JLp[8!>d~1R@V61|jlhQSRWz:2^E1K#O#WX7RGn+[qKK58B5ScnWtuDe9+Qxm~w|P}?Gc3l=kMr%nlj9(:qaoGtgsHvDU8Pzjax0Cq_&M-:ETm/5~un0#,]y#s0a)xN>Xt$3'[iUPugAN!y@},=uDO[t>@pT%i#d>AM6g=1xHndi/_vOesF0*fqYJz[s}&@0ml=:vCE]iB1EA]5Aq1rSxz)s8Kxcm7P<q6=k(itYzOv`!>on8iU?'xw,Tl6%7o^,8|q~itgo`q4jDCe3^>yMF:y(a!7t@N*[qv7u*@LdZP:c)5m_n8=95Sa[xae~oC3H|__@N*6R.GVqHpv_k(=9[2Perz)e2aqUAzDe]]y9'QWk3.BiV=*:Xe%'vxQ>IGM^Z&qjOi^ox53fgt#l#S8BHA<t$Gv9BPyiFkQt-glf8NoEeK0+1)4YI[1BZx!Dk'gMY?_~QdEtqB(FSY6j_r9-/;U%yrqx7[{FM8]P+;V}7A_$*!L[bHBEZlG4xls~1EZQ_q*/?$,gCR,a*sI&HI
H[96wDXF_|5KwhK#M:(2VC/-2hsg,pK=^]6U`9&{+oAiHeKHP}dkW`A|cxRkaLjllST<#ih`i2X?(v:e#WmeA[2E7L+@m_gkPNj'glzRk`MbseKN7O_`&Ir.6(Ae2X+aGR14HLZYymFg)g=O@#sx(xB0=g::?Bii-'gRv3&&pF^UKV+.P<i6dA&HSI5NkiV(M=)v~J*1&5]#*Vfs{&p`EpjOL<Wy>IdY4Uw#Z/1,P4E|&}<,S/Z3iW!uho5+vasuGFB-Afc}1y!-oBc*1KKrxQwrDR+#GY;Dn+iqtF+=iVmONQCYjLi`%!J6>L?gMxDdi`$-$J;!jo21yCG?,.lG.88Iw@PP6|fnwQ{v[cD$R_q<17PM`ZHOzIcmKd2;RL4:ObW12mM%4/]hcQ:Cd,)QSaFAt;|P~F/H10e9Wk&#q|DwoL2:4OZem4/.e'/)ONL1!ejS9N/[HV'9<>ys3-_TTdd*$]XH]zUv2<u:^KoIFBgCDlUV1<{6>&t:?^@`JWm5h|LWoegICErWc6VDb&G(Rg?y|-MZ1SJXSj+cJ:l;f.A'EW=]&mqPVKx=/seZP{6yPE}![5t:MGgM[V4UOo%]-`%MpP@)X)EodNGxR6@I445|OS@xe7V,y1U/jy~ac+?nc_k9cZVx3<RL}*jZ?j6vtLcbL6-R)GVFc=6$`}ac4z[rdl5St/YMk*Y?lr#4HW@>ml3YQOBn=V5S.'_s_I)@:$p[hrh8e)4QVL4@:XCy4KB*RXT_ff~%})JGm?Gr]&OIh?NlFtO4<`VIonGQ/,$ByX6{`wlwK,zYX`Z&]2puIV.=q|brR7'y]p~yfp0_&.MX'_!xyVmWb:'$&Iv;~gdr]UQqgUp/`lA6:aXAvD`DMH=,Z@Z6~~ts>,pB1gTJ'ydO]-!$tB0@PnzFZ5?4]?sKgN${
x?gm%UC};*J<mV1Wa4Fi|6?fuK,L'Tf/^,j](WvO!eL.OcN,<{'0+DPR4]sJxx>vdN_NHJW&RM'm,c4m4myG#=y,@**%7!h@VTfqh`_ni4Lz0#S1P@<,g!/hOg&087U6re3S^iN%pm2dX&nXmxbZLeky:Vnb'^Zak5MWTUWk*=x-+Kh)ag2<_.=g}bmgs$F'E&MEos=2G{r;7ZZFgXzzLB)u*xQ$q(&c@QLn1Xfp'zxMU/:LW8}SGY;+{9F`6A)UH-$6OqsZHul%JjTX@HLr)M<3&R,1setYru&n?GY_w9,wl[Rg@fpq{nP|&HbNR:et]wPQ7slLifNNaSFnteb<8(Ms>_hs2ncs?h/X4rWdvTG#&:ZnBn{4>hFRDGR0=X4BUlaT<rIg(FAS./0|[!{l]4a,s!$)>2nP4HblN*')$$KtTs#G{{u<w_Vt{$XC))vB}v&46m1+57eD.4Mv>0yU}BXW{kQ1bO%Rm+>6E&1G~poT#dTw.NHqso=QM}jA{y^9/7|K?m]*D;Q[yxRC+Z?k1B:o5(/0D%FbLeWz&f@=>6Q^lh#t*h'xf#0{pQPn*CPG:0V&~ueVn29nWMB0'z)/l>F(UE+1X2bqn/GUv~r1lphO@az$_$U>6?,XOh?yrsiR|9oc`.Sf5>L=Jk3e7SoQ{;4X2B]N>1l~p^>O`pP%=tY]9b,%+o(h$Fyrh;m{F~6^_'eCDN3R_5WFU*S:k'EXP[>23ckMC/Q7z#Xh0wdLYeP4}8t5fW#,X2elG^12kV*OHf_B+'NV|#ePq%cv=xk*y@fng'[,~OyJ!zN_.tT[P^Q<Ld&ePXIDTxSg1ZFu?lCPFp~s(~S0~jN:Sw&IKQK9}FnYy>fnI[A<HNGY=c:Z&88=$Epx[)pa%FR2f}VlOZ8S;0jvO42|+T%vL?_O,#pLuy<[
5G;k)2i%J@*VvC(R,{??<u]DG!$EO.~BGY@HV_O;H^xcs.!I:k{Q0cBFrb)bx}MC`G2UvM$W*<@**|Fuh/BR*)X})Z:d$_DweI*~sFB7^Sa#IsuiF$n'mZy*uCW/pvr'w-S&_9`qH+dS&besY;eq:.E$@lYW[dFyG@n*LYZi>U+P~I+gde.40`Mf#jy9G^:1*PYd4&,-<:4lKE-*e+.F4a_8R{+b@r6AYTVFx`4Q,BirQa9e2Z-,V#fmH+-a+&L'j*5XXYLy_EaH$<Yhu'Hn]4dLnX=];NCc$<*,q.Fq/zY%??FP+(-MOp)avOC_w_zOm*4J{y//,fFRD2XH%$(?Z5elLlK_,S.Y8IW1;<bzN'r-ncvOe/~@Af~<s^;[`A65z53l*D&A~VAr|UUf;YRo`y#pX/OX|C,F%W&Ff0V>%$gkAVINX}nnA<kM2=.7HvufOOL8UYH?~A.a@IjDt&p%(nx&R_kp+Z6RzuFvwc4.OTfGJ9E'k..jOVJuQ+*ihE+_br@id27kA.DdKC={?^a3uE8S/Z$b]uh<&g4mM%ZKxje)hXNY=Jf8KQ.&RGAQ]K?*H91|{|jLE0Di#uT-poN_$_eKV'5Oz>mO4d[J_Ow$TismLuV/BB<!k!r{$u*d<sbbcY[4_mArx8OFPx>Mdu)eko#>j||yLt$>4HTHQ)y,)F>#*eJWlad6.E-ZhF}dG-6XrnOo*FN@7,wfwJE0nnu$S{+hmZYcRw]>p$9L|A8:AIy9KH<sxcu`.VtNxRHc5#rW#<qshu`~m{B;Vh3WC'S:HTij]LMLW8aEucczY@A9mOY=?cgG1JC-Au):&-tz`f->OGLjLC/J=&]#zK&UNxgjlcbD<@pJijuI{586baEI?+.~3vXzRz=qr:k0nk)bxScgooRjmlX3&o?W8334>=RBFuUA
4ZMOZ>D(pazu'<Qyo/NeKL~v3Q^m3H1.V;ThFp]^-E)nXfy({vj!L@pWt:nSPjH!vwQf^/c'N0`6uLa/W*YRngcRto/HJ><dA1:1w)zl{_z8yYl521d@4|fRyE^>!)?>BM8(%Oi@'rNe98,C1T&GSzrsx:yidp'_}v9f?:*L5@+G?izwT7+jsxP'mh:K9?dM_CGHJ;,oR_2p*6+V`QEzg/9qn/>X;)<wYQUR$s6ik3J$Y]}MF$%htXL&Sk-+8'ismgn.]2vq*jZTVPw1C_dnz4<RnXpw[SW%O24i(C`0QwOz;v!E'h7mK}2a2b3S1fyQ?T~rV6z?{fa|N3W=t-w$&)`14Ecr29.m%FZ}r~hRfqOxIR&7L8Z<Ql:F-)8zYKZ%H{qk?@:S+|98-hF{(%t</=];Sr]$A[Gv`yb:p&5D--]qX1$yOa5(G/;d693(y#`zF{qC3xbL-x-$mfk,tWNt9lG)4ZB)y+Xw%([6MWh)Hnt3[rntm.>DrVdHfC#nak,P^j4:&bDU_tW^[QXCSZb)h%;;@;Jd|E2f8^2L*c{ATFR8*.&MQbWbgM,HfF9aeP`-O;+jKcK(t7!-ag)i,R(!8Y&8_BM%q~laOe;*,,J6HC0eB+m=8>D}KNeW9gUTk~b-+71GHIMx|/axrh]KlX,%iaN5Hy#a![`p1CH=6@9o[hgl9~8RejX%}F/^m*ed+4$p_*<546uzl8)@<'&SgyT'#jnkvB9n|7q]N=+;G(NeyH!fp%Z0nr<}hlQC1jsJ^?BDpK5w!t&jf}`Z9HG1,_>@kJ.~)*7dzU&,-Svw66yU/lC@hYMVLhE8,;r5Q<[Hfr/!{XDN8RJb9&67_8BTf-;U|weyMB*[NyGSHiaqPIC}:&fLMLqwCkkGd:b]pI0*UwQq)w%?X[oyX%BalprVb$;1+Va^
g2Dbrsrx~}RPmp>dh|mj#XOsg(o}/S&P@<YMP-!9W(a`EPy-Yyl_QGX4PqhEv6Dz9OW+=zo!E$lWcYHzn-vN*QY/g(.56,zw&NF*fz?}b2g{#83sYQV[xBi:{oigZ]X7+4|LYSA7;+(g/iY4d%]S8=]3'(GFxh7ia5G)s*3dzQOa.,~|rcy2Rf6IeA(*RA%x2$mZg-FI#l6ZgUNDR^Rki~xO7M.;>'FOX3`$/7lPf{m0d}e?Hf>$[}lmDwee{Apn/QBLo5{)<ez$LHZr-bPF>e_M>//nR+(Q/=wV?s88~Sp=n.=DzLd?)H/Y6IbfhYDXzU1]&6lpMuQA;!L$>Bq-UD66%vKyV8FcNRGL5RiB<g{EHg?a50K_V9)?0~J7(G%K~8UEAK7y$;TA`=0o$=L{OAk;Iof1L=x0Te%%]YDj=38JMU1pbZTI6Pc%!Ftw7I3HV<oth44`70RK2V|6cjKiKsKWH_dSJYZm7{Ic?fHBpNAN3LRn0La@'FTb8;&W]<SVGf]_p%OeCfIh5u%G:&-'OVp^jud*!*zv]oGVN_m7KpAe54G!jrz1BVE0+xKaQD-Q2xFE?l)w;qpDiTAjbPhS:MqiGj$Vz|xtVjJ*mHH^At&JBa^|6{6ZaT;b77@=[$5U@c}:;?Z7m3&tE1dwm;*|boaI`TH16e%EK(Sz|tb=@>8?Q>l<ibCT'NLEvVoHO;U$s?QeS^nZy#B;gt305;p9c%N0`'4p?D9~i3Q9O$K))pIr<uyfqq)Bw:Y'?sW^.8s`[e9LgfVK}f3p.`5@pRH`F{8ve/fPJf}@wB)sej#h0v~s4ObElC6'DpI},Q<T=Y<}JB_8&'k|cKR2*!0EeEJ)cGIWD.E#mO/sZGsw&yS|by4I*(8dzY81)|vvPkC^&g1QK4_-t<T2sN_Bl^v*_C8C8$`^
*>Jx;4ne|kExMOmz)O0:gRUbSi$Rg,)]h6RdBAX[c38OlCg5i3LFhD7?tf3$F4&.uo+B9e]mPmMBb==y~Ta)xUUP:C-0#o65iLZ6Q,OM~wTHk>Ln(Y!Zg_&kpXrZ1=z,eYpmqUSLV,:qj-HY$rTtutBNmmv(SEiUHz|pk_@DSgww(dx!`M<k?G~+xM0VyvcIv54I%dxK}l+0T:TH>(<W|5p=ZPLGH_e`];7Ht|9&O]H|}0[j(tv8t(RcIikC~v-4&@r;*RasxJ@Kh-om=sMg,X$h28`L[?l>Q%^NK1[66'v[;'S1&`s.(E7U<sX).{<Hza0feL=U+d>w2*y}*]=IC=Orcf*E%#v.8Zq=i{a@hOb2O9i+m97^fLJ.5#vOjj;SXa+,l^.DqqaI_,lTkQ]S6IZmNkV]`n+*t26_@8|>l#(W#b5sR2,#=YbR%HZPf6ohH!zho{i?HLmN:K+0aDwDZCj^TR6*.}U&3-c|A3lEG,@JVLc#[_B@3+Vo@)Pu:Kg$o:AySBLzz3P|a3$!a3r2Uw3*}9GDvu^-s:}0*ydA_3&UbkNUP{<Gg7a6[`Saii/5=pthK)-i.wpN4]-0^K>0ndZ#~KrgN9qRG:i%J;LCO1Dr~:n2ofl$ANW?V8aE|guFGgkS$Tpz<#Q%0f+cF#Ud?X&MZ?~ya{}Q|Qp5jy$4]SRV:%[4}}{cb%{Pp%c({>bX[B-<4{=rM#gGpSR>-%xrIK^Vs@4j?l]]c_}y>/dexHpGVe5?2vbMw[m/!/}m.gP@RitDAG^w[2jc,~luKiH3<53fXp59ApBX,Wu3CQEwYn4~g]HL''+F8(kMI([bp*K(0sfo6#(labbf@C_@g3Cen'?K]$hl4:K)@XLq-./L&*!Fn2LS40Oj.E5OnhR^KC6sXCA$MIr05NeH]J|<8i@wv3E`
>dc5H~Ov5Tu!cC)]gtl``{xZ}KiTh8)lv;Bf&*^BcL!tTVeF%kh~!<BS5MuXQeo^V@H@nLL[TI|9]SDIH2_[.I3f/h]E6Ntz<gnRT@`{S@z<}.6V(GGG.=MUM8S++C;dsHlx|Qdg7+~z0)VBxiD2_W(_I!E?YT-3,2Wal1I:r:!}l>~*Ae+h,L>>8s]6P@>=J#d,PDBT0r.)X+aGBz[aG|0&lwqPQ)3'lKRVIits8oFi[]*VgtDw2Dg)>4h^0Jl<sem8$A^X@@'.Gh[Phb*cu^=Vkf=[Q)>Z?umcFT)&7lu^l+p:M!B;U(1&B6yX%|pM5Xwn0?PuYQrgtV,zUY(4{Taud`,KY8M2d%[Z-4a'~Oj#xo/BP1SSNaLbs|Oe8fcX)NBQqa~PqQ8ibr(6-.t]aP!~>B(,W@6:Jidx[T~SWSb#Y#D~|eE9!#_O0L@aevPzZvuiEW=QHTA/jF}CdHQHhI#M#~:!&4!!0*q46c^Ioct`avh8.9crJuQ[c7IqAM3YSZ0gwU[hc)ShpHVtptQoG(wK)T;Svw9s6UNqm]z_3O>$ht5+)M_i`ZDne]{IR<T}hxV-);&3F`p8VTkCk5Kw&0wZy!dnT,]!?5afkN=G`T@Y1V5|;.S]cT4E,3[<uz.MsY[_}ZPYny$WuwVBgKQN94%o[GmiRP1f7!f)mwg,EvHz6&Xe5B?Jsv-6a]h>/1bHib=KG[s3OoDC8s.N':-wFt3Ytrp|'P}=.7#A6bP7(r`DGKOAo&&)0&o2yAs/*yo}hS33))h`h&2P6t)4VE-urx=j!&WR;m:'H&-5jgfAeVxID-!XuR4*$grkhRZfDJjfwzvr|tFHQ18CI.XJ[s=6]R;a=(1y'oPbg4t)JzmS-Z2tae-_Q,??'zG|{!o7cFZ'Z(Y3L.XvR70Oo3;4#:X{Y4RZ
([QT*@*@>yz=VV8tB`:.{wq|[/L-ff`C9v#s+<GiC/S~/I->7T*Bcf#=h&&~uD+1_gLsV9Yg2PjisfOmHNjO*xMxYTe_S^Vg}^M%fZaIiud4Ow$ncQ$qj&F1:aq@lsfW9hHy7i=us}]q#]q?Gx#Y/.#EU~DX!J?7}O)/Z!I_[r{@<A[tLV?,:*'wX4lSAklt|GX/Nv*7Zpsi?GpWa^^UKkO*^U6q$cp#[IC6KAwf[4[7w(x_d.SPv8%JQ'H~YkL,+`leijcV2?~=5Lo_st}Se?2f[hCaK1g+DMOei+mb``E$~Rh]lQo;@PcAv0n[81$F$a_.KT-XN<_te4n}^MrS[~1Ji4rU{v_TDZi99j[&Gs8F-)u4hiHh2n3wz-C#W-MOFK!^j4?l1TyVfsZY-T2WwNi1RH4o%KQ8eE.=VI-1v88)$=Icx3M)]PhD@&e%2NF1AqRN:zII4H8D{lx|h[M|{1&N7TG_9?C/Xsq3i/0%GR9#ib{w:VE0sIUln9#0tu%s/wA2d43$#w%-76oBN%:w/C*urQgT6ey`.lHk?`<hed[|ot?4m0dB+jKlW$LrET;vJ`^ndDIH8E:%Uf>Pc}zIDnuvmhx>!>fZ?-umZ`4+H;TK4|wsjLf%1aaur!'p%b9oCa+dz?*NA>}}uX%n9i:=2N0a_4<%Mk#;BC;_Tkx7`B7'F0F[+NULU#u'}8T2xSsj^1{p<YNC-.hHJn,W8zu~pvUH[CUkT'w3{hA@Ob;C&Pe)II,j(dg[{gf/)c_XBJd5@vD$H7h?p!9kw<>ViR9Y!S}JGQuW-|7z&P`TFH&fGXn:Pp5~?:=uJX24T7JQ-6)roJFUo,(QwXTjaS$sCpM^F4GW9=}.d$^7[v;r(VR7Bw[&uC!fr:245cT~PC,-aWtS>Vw3c75V-b4&Ly~b4x49HKe}
OdA{gmBsjml;</UDB`E%0g6b*q3CB*qmph$ikqpo#'?XR0|zMk%]yRcX/}w&{Wx@$=tlwh~g?4|lvg3.WoFB;u9zMVzn4rEg[dGqU3!U;HZ(@Dp4~|kQUE`T7?Ka1h?W{Z~HSTX@%v)dmmJ4=q6dD[OusY,,o$.%o7<=/`]EhQ4tZLRB09Le;.E[*BXILwTM-<8])-='$6tQk.argI:ph@iZEJXgaSJ|_M0Hw>f.W+h(jhsCSS[?EZ`L4=0kL[76lB|i,yLn]7jD1pfmKxJq$f6/>2P?D!txp;8~}PQlKq:FHz/8pf;iW0=kDQ&:LY-I`)6?Z6GI#dy$!O=Dy{uC}5y80C)zs0V_Pml&ZC;E9bU?1|-QYlDx7w#x/2L}%^QS!V*pv?c`ixwolSDi]5APhYoBrAa*5`c@fzuPRc@~+>G39[|Fb~jNe6TI82O'32c#W4cKtU5Qil,aPjdW0:VTS$.tyV@[HBfPOGzj}`:VRk{o4w`~blI=!m^A3U~=X%lV^_TV:B4'WVUL&QktocTG_7@FHh($/z&AHAm!94'A@eNuu*Q0>rz$Rd_#k&4!5XVj}_!^8Y.~[baI;%;n*ZoU4/h2T.DbFESy:<9K2f&xjWSNYpjJi#r4N3.Y%:i!b+-V|Wd]|3;txZM-#!FMYRgV<>$P5V#qNVN9MW:xY2|8@:e)k$RN1_*dUZ=zaz?mOg-4l{iQJqTS~6X,dp5/G4j({lm1:s}60GU$<c?`T<'tOhQ6,upZKP8P+-T:fglwi?1POU}Z`)bA=wi$59Tu`D5|CzBb*dxk_@oAzJlKY}t2RmH4r.u!2nOB0iRgwq.rR?`w@:D~#1^6lTU{`z@rDujLM{(Mw2j(Ug_,n>qNmI)(g656@^s`UJt`X5:Ot#s*L{28mgV0Z[)$F%$l8!<JIAZ~Xs3/
YDs3us,{1>vj#{n<{|vb~$cDF{D`o=$q+*Wwx#bQKU`'`jsYoNmVW0l7}to,*4ngha|l,JTIO<I`UMLU|7Y_a%5g?5ARVR1]:~X=D-BZU/_puQzX:!m,OBn:g'Gvd3X?VI(={oX>Zae[5w5L=h.Y;*mm/:U+-3^M!;*1&91xXlg:H!{g6A^A#k:{GLk6hdEIYfaQjiqG8#71Wy%F<U;3V[801N2Oh+C8!K/<CZdL~Yq;4+kF-)PPt7OZYGtIblH'2<r7)oJR>j+G:%Q4Eb?IX>>>8uTmH|IwlhrF@QCilixyd?m2K8hm$2~Y<!7*sb9=S=B)k`ou/X8~ZR$~V:/5W-$svJ]ME*Y9w5$aB73Hc474-E?lwL@{%>=WBBa823*p$Q+M[Yl6*3nv|q2&0;@0a{ca@cO|E)3I5TDujnil>jcNnB0x,.af+Ip3$KF}TrUELLlR0VJfM)sDbZgffHMiQ$`W6SG(16qpCx^jP6V074y`XCw~SQgt+5N?fH}9]cyzmvwRLt=4V0Q'P@`B$m{|6#7SZ1_T}?:Qr8IX^l'NyIOi)MqFRj.so7PvWN'm%nPZ1`oeBfF$PmY.LoKS^|N<'xCdm'%WRU^W{IfKo_WwLeh2q9JW'ob8wH&^M1S0+vd:ylwT|@K8*zeh)v6Q6Ep}UG/-Prk<=fi`Fzk3W>hR0$-s9V[3)<b!@q/NG4XZlrC]Ta?y3@QG9=E(ezmn*+e{*5bmH:6)1)b}.)|XTVu%>GJ<-Ld3UOW5`ojXf%I,/ApVsznA2pVz%lMgBg6F'}&4yzJfnz5%%x1A*tUrb87I1-FBiD=l++svZ`_C1lF&ClZM.uR;E,6bH+F9AVgdgok,Vy+XRCt80N=wEJ*2njvxMUxY_&.0_=z6W&/jcA$=D}_S*'2Gkt+Lu,K?6a#k9U_rKnhT
+5aW:yT4SB#vu(e]y(tg>)t7]h5wN5T:ByAn'!q[Gjk)~iD#HKP]vTIh=P_U~1#vAR/<<f(:d`i9~OZ=md0sesJ*GGtH8d|t=VzxEb5w8Dd$JtLIi[nRFIK?>9-$>>-;Ck=)^uwRu|E,T+qhR1u/Sxx`J^TyEg?j'geK~=@l*?$ov+(x_ZqigmF598{!SLi2SIJvEaz2<~%0j@S~y0Hr4zDhWyuJ//8xNN*[]UQD89+BW,KRIMow1@0,9Gp8{R6eE{/=8A{bQw.P8q?{m^}muhBw$sk'lWM@%xace&^HbZdkPPL3HF1z0!Vrl{>/JTz4)8_uoT<'H|InkX`8seEbS3Di&[y=eem&b&l5y_&Z@P*_(8DDy*C-9N}bAj4]F~%+-bY]42EcRgbOygUcbGnf,iUaedy7.4#=wzN]CaqiL{'2}%cn|'LFe:[(n2cN'AwXumhFt:IXTi71H@`dHjdgAS}4}!=$>]_|{sY)*&6m)F/>[~A,r']nJUddhQJ^+-mNT)madup+>K4R!!sJxVWnSU*@@b^Hu,CaAyG)t|{Yj&ofl-WQ$!PM|~*5DK>HcM~Nsu*O1d_ilkwaNb_x,R;0Tbppm+SkiD?Rjh]Xl1j9c.987~%T+%4Q'-@rN15oFqngqn<$EmXOnrBAyUEZXX}8ZbdoYES+@!qo|_r@mxXD3.HL!J1L8`LSbv30+F&S!!f%v=n;]VLPsFbLa02g#apD=Ae`OLSXW^CH+dUi6TbdBK.Mlo,kLz.`=1>Zg]dOV.<dY~S],Ttp;yL'D<OKCnXHKQu)F3q@E3z3{^:hIZk$GJnWJL;xS!50-74x1}Y7_Jfys~yMK~,m@f4:y@t4mRy5H*m<U>2er':OJJCWxJ<akUU1X^Ahs~,woVvKpiK,CY6a,kUcjX4A5*=[BV0hBg3MA!Gc
5g3WdT]3P.-bIllHgBWe{'d{(MJWDA#_2co+]^f/%88T]$oRr&FQ1wNoOgdj9-pw3ULTk8T4x)YK&u}7z{l4J`dHA@(,V6z|qr=V^le4!CwB@K`z97,Q<zn!?4'YcWpzll[lRxv4-(EI0E@-4}^0qN%-PEJy|4$+MGEum-Pq=x([FP|R4a_lRV^q5(#k7=rhxQrnS+@knEr!(-{=8(~%XL-jIt[1`PW8Upo[;t<XvM)K[_25'%[_e;NxST9}XNuBqpjB<JBo:}Cnq*Ap>UU[E*:ehsQ?HNJ2lFsBLT,}>GRP-?C@bb5R{bL/)-$tSm(0^!V`wXzE=ptenM>`jG/TVw%`hhk)$N(X~^%d8ut@Cwyu@s$E9Gr,=%2Qe+3oT%(',QIcx-ctu!rQjY|B:h+Kox4E6gU14HdvfRcS2OG=I?.2%H@r&=$IO;V_}T:?:pk{yH^~>ke=-</aoriWI(u_A5lxLiU@B^0ZzG,)YF0&??t=J<'s7{*F,(}3&,NL#@qvEZN0mO;Be(&r`rxJ>Avn%hv7t2YR7}3k]14PA|TgQSp!VDowB6`#LrjUN@I6Z7<2V[7'J[{P2V<}]BH[s#D.C:Y'r-B7!K`L;9BrN]a/V,o>tj2sNf]8%Pf.>;6WhFnw;!TqP'3}7?%Fq|M1Ebuiv6*5EXsuj@Rf=7g~O'9}G&pMG05Ssu$*~$6T2f0WSWt-g2)PH,+pn7qI#J%}k_1=!{lTX`95$L{Et&C].<o308'aP^c?#oFdqEW0je(jP,~;<sc]@[;3L_O1OULNUUcv)^sw3~-LRhgv|li4'MKX5[u@@WP!*,|[Jw]zb`A0#i:6v1VgPoT)x]{t~{.KLq}xm*^f~a>MMHc58DNtf|sYt.j^%JXWql{M6F@+g;RLjiQ23j]L^I)sG/{L-aG*bL+RNk5$
``1EeeFT@voWQ3Y3]jNQ@&q<:r:/8uC_L!0!Z:;gZ:8[u.gD]+<gTJT2>M?eVxlL`-(FWTSB%yuTQun8]*hQq2uW}d^;&2VWgbj3DIOX!D]qgbuV6:zt3Q-9f@%a5;T9,0=ot-!6C_t$b<fW?vm[Lk7(nY{{`Zd5d{OrrMgw!O|I~-yCMe^j`S/?&.SAbN95@}|i(0E|z7g=!S4Gv6'gTGMEgC?{a%l>q%/w'r~Xgl#*9YQ:$Lpy6J4j9EGMa59h2h[%3Djq[{?l`)a~vywgOXw|vO8m^e=awl{9c7n;$[nx2>oq:Ql[.6}@~aDbT;OS=k?(:uopV]C1m;nodeb2mX57qQKEq+P^fRQDDwjOKti.D`{3+b4w6KTBN@;xs/W^9o5Z2I(4j3eoo[B9^6!-CPY-l*~*S,}Pi69%pme<}8*/Lzr!-lnO9=V9K#]Td-JX-Q>y3,<CIu[,{qz^g]%,me9ID?*kdx=[4]=n'1oDybqFov>aQeq:rcd@v6nU=5Nv_wSI0&ekg'td@ugp#=D*&NK,X]f*sBE`l(xg9#5[V]d&q~sg>w4*l;w<F0hs,}:rN!fMOxZ2M$ly#t4,A5L4RwJ1LJ.UjX|mg3hs]021/AJm]B;7~ppEeH;t^cJ0OHI7V2`ax1R*>><D_,!(~;S:;=lyM4uTqXahMGy6(#oNsck7d.FW:=nj76N9J1y)h-}S(i51A>`e+Te=NH_vgY4sE5yt>;@:P5%Ai7+opT0]|#(hg%j5WJ8}Qu_h*9B,&<$sAI`DY^=S1},tpP(!{K'Y,vjq)GI[|6^FMw&{y1@#Tf&t1A8x<+q7Wc9h]6O}TZv,U.Z^|wj`u]VDV6_;:%-)_xy;j^/q/@xm<b,f-]7!Cw9iqd>Mo8]#5AKO+fJ1$ocA0c=^+'MoveKwW]}ud,{Ub@eH
6!qq;pgn)@GjA1LJ3@z~+,eRo2:vwVQB4#c1$!sx8n5SrB@itGy9v~')^Uq(B7<Q*wIGZb)$4NK5M`EFnw-1O)cRVuVZ+U-mdHnMqqkiGED_@2Dkd[2I@t,m:~!)Q|M,'m'Vg&NSTQ8*qlg,RfEaM*,KpEQ>2e>BArk(~w+z1I9ND1`3HihU9=+ivSHnL@#=sRuJ}5`6DjR#J)bt(!8z5-'+::fAu1+2SUC7&ODERNMiI:PL,?4~a~M3DTNhA0xrK$jG^vP@.ryR>_Zrn[-3n;KMHbE)Clsf&EY_mz@bumNo>ipK$7D.AI]F|'aP!a(H:`g=|IB,Di=U#hTwQ_x8kFe^E(+CF*CK=zNM^h4{?OS^1Sn$.RppR}b+a'A^8q;=KPe-^[RlWYxN!5kd21Z]H]eA$qW9<V)Y3:=suc2$7_FnX#v%HJp2_7juWT(k@S~|gQ4s@bB@?O8zj9&?QsOo72L#7$Mm6o[<hC{>FMF[5!G8<|DN!1>FU|W2E~/m)BTL?:B.(}ibF!e=:;(11/i2|aB*/R6>uT_wd>UQJlW.]B6m;J17+3^Nt>4h5N/El$$}&Um0bw91kNbnCy[]*TCS:{W@Ly0S8+!_u?BuAb2o%[;f/wy>_M?`ar,O?rCYV9V@5xS@/:{B+Wt%>-+Lcz]?_N~$MHPSDWk-_c0=#9JN9ViI*frJ;v{2fm,1ryz#__K_:^sHslhdTV<^]EPJvUL9|Y<1w^hIAA:$a[W$o1+)t`WVaY3?&BCd(-Yoe(M%'i^I|A25.uO9T+D?mzB}^Lx0$>/]<V.8RQ$b%!/0x[=+@A5A>f6H.o3d]q_k1h}k3C8rr2Kb!FwsQ*No>HWqC,r`q@~C{{c$;Zp=hXv`%XjdA@;z+:WLSn'Jh$F|vx8BihLwZnzC=Me:x+RW,_R(/~p4ns2Y
fCv2yx{?UXz;>|XKU3c(yu#W66*{`=;eP[;0fn?~[z51k.5TsvwUKcTW76TBOjE0hjbvpMlycuc,{Wv#;4xi!|yH#1*A4gJV90fm?3S<IGb)}nq<|u6>l&gXErtwq2n`R9ZM4y:V_]z^823+nD@y<n]pLLGE*$0Fdm~*3bGl78=*3w)e/^J~7acr07SF#]'?`GFI1~m0}+nWE!JD*![lSa}3_RV~i,Mei.6=Gl2*_Z8<Hi~v8F+d)nagdBZ?Yb;=9.>C>tKJ>fyc,WDM!{#]qegI{+,0wBCl,yyy<S0z'D%a7+dOWKj3BY`y7XK&:>z%!/a3ABb-GJ{bV-vf7DkdV#<S01bpw+3eShoMk@1H@|sUKzH:Y@o:7T>}C*OV8%e%+KP*luSE-P'siP4U_B>7Sps]M[C4,H%Tv-M')SutPekxyZe@AB|WR/Y+j>k<)W.B9wT)T`am-$7LO^t:S]8W`z:AmQwjEt1.]r`T0)d}&m,1*@3J]g`R3^?q)hS}F&%BPU#sNerN&ek$Td6nPL$}H0Q2`*`D*q=Q$R4@.Ky;kSXqO>@T1_BoqL~<moz0@uyq3eut`[5#b}mr8+NLEp0uCTgVLSg=``pb.gzN?fY1X[!l'PXa(d>KzhofkG{trR.:CV@op0;rk83xWFYU6s'S=|2eia<xHUhFRlMqW)5?EHLS'SPx='hYiLJ>z/G^C;wfB9;zi%ZsOpn.s3&?K$U3S!TW}Y9T&}bFvGllmC?`#,?(MJ~oot2mN*|,ew;`&w,sBNh~#*v^[jB>?P|T%-zG3J{kQ<)!ai%=Y,MgfnFqST#i+ds+|-f-W4#_kGv]@2@r$ZM$|.IU=ixfRq#Jn<;E(ycs.)OT{AIJwrX>'xK)fx%lRDDc*JEjE(%;N]'pmdbq=vh}?``O/rWhNM_9~]<|^~Sy
r9)ITG^%?/DVa!G{/sN(Sg+5Tkd2P5RNX3SLxl0_I&D8Z7/_b)P0_Wk%h!;vvV#[Ow1JV#Jn*o7`gF&.Xa(j37-0:G}^DmUdd?S>+&-UCJYWmrqB_CGjWpROqWma>;AFC<)-{nYsd[_d@@8ptFlmjzpo08J,A?%!,Rcl[Ht%G&eV%R)i$>LC8g(xMIi+.p6~([2p.U*E}7V4UvKP)rnMVz9$%/]mYUeK9|/D8W>j}j:qub+-yGq=PU+StDT:$S[x#kR>V_96OMw{X6Hc6w.slJ*JYL1?65)g81=Ij'7=b%-7px@p/^;Z:[/P;3/bNq|>!9.?9HC4P`X(uTFc{e,kK[-_Bg.$hKgP>14Ix?VL#B3]v-:0gGvfhJ_BVY4k<-qbMBftXFs&Bj/2tnr^O<OJ&Z9.<_*8w'Gw+Qx0wRw^=i4/S,y'/~/KJnQxj$G&!H=`D&K]V]rF{6`&rM[7cM?d>u&&glD>waop5]q?MV`lEjqSX,(W!MT()E^:fC&TD}l7@_{q(/+;gKL,ZitZMGM_0CYU(+7uc<9k#zPB|z@j(p&N/S^NM<?J;Z;6c@[1LL5A(oJ%om&<AszM1#]QPo;pl+Wa4kBn}+OYpvXQ9@U[.|6<Al#)`fp?-*^95gu-Hn]h;r'**_s+2{VV}>a*^2}5/[~d,Y{oNzR_N30m~_r3W~Xt_V<l~g`A%WlT_WYeeHDT+bAeUHrCwqpDuU(='M(qP5.l.d9_;)Ejel7OW3uV6MtWCh0g3y@E&D/:~f@kvv'6GpD[^fXix*^n~$-$+kX;}oL_S?m(v,!%LqD[HMqmU3f3NS?ewM|Z0(#<*'|2w%e@_><bB`yUcf>tsc_g+{TK_|rENTsMs1]7cOOQ.1X{Q.cj;Dq~J/?=rW__>Hl~kMl>_=WZ]io28nGyq]KYswfKkUnF
R-Z%P]3R+)+4;ML84LULRRQqWO[C<h8D-STFA_wbvh1>?y7$yR#gO4!djjfHxJB?u9[&}&MUN4l-2M*gzH%mW6[NbjwH:6HCU9y6CUN/($u)}rmE8i?3eH#gGyY'1EUn*h0J*f*0xUoeS51@wK}UZq&&*5a_<Jm%u.JhDDTB_SCur`]F0wvr]XxL?taSEn`JcB;W{o?J?seK9AH?)!p-!JEuKe%MvSLO=m%e;W|-Xe]08%(yy:`e3Al4{Z8i-/OHjb3baturJ}oy)nB0j+(o_:H3)1?[l=(B9%RFQ#+=`^SkBakD#rB~motI.>LPsh~#nJLYpBkq]k)/W=|5KNnxRvaDzi^4*KQyxdVrU&.&GD^?rnF_hN&UJcTeQDE(]>eC~{[1mJ2|d*f~8j[(JLZ~EaXYXpRV]4l9xK%00,BbeTB[lp@5n[3=k0fdN`guH^_g?%JME_7Py$*!)_,u?+6]7g&8UyEOp-=JCVYZ6[{S&'Ij#!o}e14AW?vpdqSXW<.L3WQ-{J)&b^b8$AH'F6_*L`||psXt)d'9hhV<Ln$uApM@<UYx&=h8,70-t%59k+NN|'{<:L:OSg+p@k)J`sJ0f&|TDlV_,EjL^dLIJhRFUF+)@pr,#]|X=;lgcfxX~XVuZQd7ALoE21c?2qefZeJ$?YQD,#|&n.u-5g3`K_Gpu^eMZklUt!#Kg:)[1Gn9Gf+w}{xed?;_u[GoyyCwz]h{tH^i?4nS8M{ww<:P'ooaY9Ef1[B|H-4'Ev7r.+kZuE3+LckEy,D9'4atJ>Wi}X_}K[?mln3AhFs-DAq.^H>Z`}p>~tyn&crk,Y[`f~}G*')AI[#bh2%=ZY3mS~&Xq={}7:Bd0gncgt]tVf?[#;zte%<GqX,w`p^9a`u!Brwo%<I_61^S&b%3d=:7k+J::D||RPs~
f)R97Q6CVqCBDL8U.x2gU<+AF:RyMB~2;VY_GDp,=w%eMG^Cn1GK/lF!(0#0bq+ZG~fh*[~S<I1X+;,tji&&i@e23Qh#_/PbMg8gDS1RmPMv,&g9Qe$?[+En4MH.0*TR`Np+PwCG,EA0zlBFCu+N4x^mnko~!B1h}P'Yk1?v`maD`r3Q!EES*@.;!PIaXQu~7C1h]d?yr[^)}R1jVIe4P.~Pj&Mp=g.RT$~r-2z^E4E.mE,.qdL=W!ZlF,$^OxxcCHQ4c9Yg<?=BQD;rttD~cg_E~4E[_-}%E%5)Q(y*Zy'/|Ox*aH&GA]WPv-DAdtd<AQ88S=:N<]L-6t23**|TWxDP]c3rS9))yLo/n/4PySF&NF)/^)}eyxCteDk@YWW139z^@!+xhxLV/pe?WGkN_`#dt(}a(PmCcxi[i_e{-$FPtr0~4ji#KqLADExYFp(X%FMU[FZiPrM|$s7'ft9Pzx(~M}IIJ42,ta7y(Ln:*9nt'kPz)&ePO7U{Ama4ph8BRPE$nk7nHF6O79Hf'D(r}rJ:(LwN<mPahFWCBpWNAJ;yX{V<I#83EPthtUGqF<Uk80h7w4*!{hh?Ie^A>bM)C>9D^k$97(p>`F3xGYO-[;[n,VxC*%xY3g7b5&k<{Nwea*R#b.mX$1sSwjnUVc?4v$nAcwg%SJ4!HM:osD7Gr-3,1!wN:CTy09MjKA)Ip{?B}T_&9LvG;F9HQbG4o;Ib6V(UXtK0R`P`I/&<sJ<~EP{eA<+.c|god^NR=2Fy@ar(i#r/(Bc1bEXbw|(c}sk[pzU3~@5!Ik32Z's9(3_{O[mYB/6/be!hh[g+R/*}rP{)EHGmP`o[5t4Z7:d9h*wVt0s6<B0d2F}Y'ujA|Yq0%~IXM7QqC-CEV&Phc/AW{lkN24p9o/c%ht%K960va,#*RfAE
@mNuSRPt(C/&VJycf%*CX$Mk4AifvIdj!f!,)0[*LCWK_x#(XVP6AK_8}wj1emm+60]EyGlcH5Hvd::O_-H$L)$ys?*A;3*|RP'f*%ZP]8NM2P-43;PLsOP-E1$s}M{DB5U/v_~J`~m#Y?7HgQ<{/}ycY`V[][?2gl2>]A{k&KSq&9/.Xwnx$B.>i'wGo@a{0Vk{cQE)M&pA0zHK18z(VBYJDyg.m=X5L]Nq@,Sd9Zd_($k;?5=M~lh_0+0XUR*clypUVso}N+sO,yT(7_(f~^hBSGS+o,6Fw)O}rXHlWy$MwfQ7yz`aMsoN[Nor$cq]rA+4/SWFY+_%IVG@#D;6hh}Is[L3#*)+{|hR:>fbblR'<sh/bLXylzui7r<$Hb0!f@Ig!*{86QbmG[c5:h-i11`LAr6==3/OUyUjkb;R?$t'Mk'ceQDC4&Q7E?IJK,/YBtm*/s[J;#fs{Tvi8'?<.1E:NZCyH&X5bRH-C}'cX8D9?oiJc6bs?6M=U-qw2>-V[CO}>(2u<7R,Tj*a='C,n30eJYEDMWR?U^.zHiV<-izp35YXk:qzs`Y/&H$sCZ7aaD_.c|r}L,Qz}_9zGWxykj0'F<kK=[dokph,-fV3d4P9[8*,9GRXw)L@_k7eHK28%G{GCasTnQmr9]TL-SiWC;d21J6^L'^+$/1Xl=Z,b#E31L'B0]moZ}qp90I?1~TApMrJ|$_C|cU/_zZi3{PF}gJ8XTnEoTWbXD,)%8HPqfj#Pe>[<6nIAkweiL1o2v2MX&!EYj*e>g`?40P?67Y2x2.,$vc3~yIuNs]:jwP'VpIW@P{So#Yu3bl'x$OEKg?6+snCZ;AjCrf?j;H[<`4XNGTO(Tew$ePEpxJ6M9aJ#N4o#7Fj!Lqm?uv76Ec%?(&j<e$byX[@~g@A%>b900U9d9K#
goYuG^VG{)(L(MwYV`r0]H6oX:/y4O~D.~6mN/JgzyCMg;rxc,OkAg$So.>TO``P;ayeNSd/d2XYV(zdW>E9}orR*#0ec$?r.03SUoHA=%{Nt;q7Xx6>fu?]wuY$CR##`Bsqw_=`vaX9Yg+<drGHmH^[yF8wd?D=MmPN$?lkZ2IR-C=u}IV~1o&:/&[D9mYxa)@5L(8>+*'^E:p,R]@lscb/<~AL,|zvRRHd'w*9O<7+SN3&|wBk9#'K.9Y#duAhR)|:$j?}(j1s?DDb|.+k#Q)L{R.'fg)}pWFT0)L=r<:{KCbFcd9Y#'U}+yF|Ye9?i~+M%FAA?niOiU$3J0J/C8{{<bb79$s(%Z?/0<k)P)/<bb('J2H*a/Wb8`C8&Y=h|ky_iit+>g-XOV7aBbs/eW2|'*$AfvL<[RO@/65L&~(#|HzesrdpvG}}KE+/Rm{^jl&4oE*A[,V?.#I3M8hJM'<(Wh_N0o?CD2ccmX(Td`ii]?lm}=[<Vc|#gvjbv#>NA8.$hs)NH+Y_N?/&cJDmNAZ7Lufl+$=$VN[UI=cx-b[Sh+pN4~.Et{`~T};r9WHA57j/[QKC%{gJ1n0rBvl}b3={:o'@!91wy2NdiW{~U~M:Q7:k_e&6;)Q;zrvm^puB=bz#s;k:YI8v&9sWgUdv`k?AuU)]AXj(roy%8M+*fkxaQ%[`JO[La+`&@_$;LQREGKefkQ#.Z=N}.f}Y%$*!.mOR?6fd6?}8{mK*25b#K/=QTO$R_=@wa=]ZwKwehum~>8_z0srF>G:xpp@9Rk&yf8DI~8sCm7{@+VVHKuMs3ehN++Ml~rv#AmBiVy)xu_FcFGc,&.?;}T(ulKq?o,Qbxp4AtW%m5ohP%1KUK~wE&zJfQ@;]@e|yI[&=h,VkQdjSIxV#:Mh`rVDM`,r]qp%`8-'^
(39TqVgr3xJ6U(iWU{E^]Og4k<]r)MEH&-ro~Uc)1Ira$c#J#h'LCGo*Dky<MYld4f%yz/|B.)S*eTS(+gHrA&R[d[h!g?p]4t6i&]@.~o+jCBqaj>Np@JC=slVwU|'I4KD3`nl%g}}~A^|pe`%B7[8i?PAX^#^SLqD'Ju*q4XX@=y*33goQAKK^o_R&jT!=KR%!0[eM;<:%yv=v/L,RO%qI&KtKY=:nXimL[6WG!]1VzlV$(a;4y&0VC>TFx'PwigZ~199icG5HN/2*^2O^Vma~,HFdj7jw?}w}K.j+ze.Od<%)OXfuoGT8$qP=VD|~tjSfhFf|Dd--NoRLC{q2x&=P=DmfwQOM`P@koncfRjsOZV@!.`o`7:2~1.|&Mk;c(ScF2P2e|m)AA}{fN;A*(oMHg,j~Mpb{Q#Lj$MD=+_WOEw3'k&8&>(=dLB~Ez.wY]u,^_9wvQ#>'M3d|cuvm7!>LPGY*O~d?j_v1S:`3RRsrNyr2MP(:suw2|.Rz{*p*K95`Z2qnQR)u'uY~9:^Ob'7MyF@BzAkr1>73L%JD+LuGA~6`JG+8g=,L_o69LZ:z<:Ky[&GZ>3WXF}HewY7-,'UqtQf1{[2rU1Y|u,ui_=R=JO/^lJUOx.=LE|LQj)R=pLY._:lRcU0UnS.t5*|n;)jU|I]4`6XMw@@hJEJ~T&TTkrSQ%n$~eFb]#+$NSs4dG:5orX7xEJmiP_(w,c{e~xmlMYN=,5>*2XG<aj!~{VfZEiqeJW>1j]c0q9LN/qveu>G[*(cxnu0HA7{h@%g$0=5&O+.}a*'aMAU-vSBRQ3B4,8}BR.AM*vY`8hZK*;M$nk=s}e9>c+}G#7Kt=Eh1e~#]|ukd*;&Sm&^MzBa<M&'?oIzy`C$a;P^XYHg`ySF9l0l]O{=X*3bH1^#>6K~)t7]f
51pw37v(gXKKa~zl[FBjS7cc_vRt+#F']Kq&h]l.kNlgC{yqC(7rB5+.g&@[O0b1N[d*rV20T^=dA8~VQV<T=Q*D[VGnx0/;3dUnFr:i@'^?{J?-*gzk8^/Y>/0{^1^^[TAL+,)!),Sxy]@UM`%Cy6nKcH''`R2Mwb'MY;{>6gJ3Bv]X^=1f2vpld]s+mk`Lm5->Y)k&k[g57N-@8e9xx=}G)Wz?G1mfU9n?hhlDX;vnF8G.cnk%Q2f>eZkX.:=Zl#SJZW<1+7Rp6obxrQ[T/`9z[m|Mg6}`ZNpEjUS}4|S*5u$L-:y`G2*580>24)RY;.mbw<==OW#uvSb2>!Ly6bVQG<aY@'w?a9^p[:hl*7`=Y(wn&'xL+#a-x`+>9z=gwmfgzOp761vyR)SEC=;U=d2F$E_V!{Gmem_XxlV#)=~^B~KWX^4#6j7Z[(5v:#,t,u5*V).N$v;7$VNmORblr.2`Qq7S'OQ+&Z)+DF;u-S[Lh}I!SCC|'?tRla?~oUx,2m4(19Ke'P~NIf|t2)u%#yvXc_!4,&N)$DxFcfKIlb+X#t0FPQ%uXAX(J*HwFn?v$&wvC(&6}>qs3Mj8u!9Q[a~5>v9#m9#a9fvq:Zu-M!|X(}^cAnS[PenJ@aM4mgM*1OVbZ^?dRAQU:H{b[_5}b<K9A6]MPUk92*+|[eeaCr?4X'@S3vGsi<3E%9WR~J^1YvxF2L[^S!qasaeex@~0gJ!CU6grN(o<}(?W{4HZ.kl:3bH?jZ}RB@R4Uqz-RcL,xJ'R&ekm*(6/F]mrSfE^l/.9u6lWa'}2pqh)e?[i.PY9MBb-,)#|@jm^Lz</;R-3o4a/n4Yr<mub'B!n{q!I*vKjBg]yim2{H$:6u}Sl/&Xb|Iue%(/xY&%qm6259UWSX#-A]VmB,R,d=wi.P_N3IMA+
vW_mk]NQbv;Vk~{#Y>;hn!C|W7Xs6O5=j;o;W:uh4,Zj?_iymt8LS4LQ<LrKbVmh;-V9xPkUNTaUUDgtR?6^%n$yN1R39]U-'[aX{HusgeuOt%ssGJ)'8k}a-Nw#6<t#K4Ym1/:1|Hb:iTh`'GaZi'Bms+(jmRi3MTVuYl@U`-c3KL2:oA*7lKwqA^%-^|3p(+1Ebg#9wd4Q=$%Tub.'X)2.TEa{ocLll(1Qo~C8:v/|k?XOc/5jMeevJ38p0uJP#<adS[:&#WLxMw[6-PW:+<!<(:(}4!.o5{Y'RwsyCr.R!kk1:FY!!}3)3?O/yFv54[]dsF.c('zkepuX9:f,iQsZm/enDtXAj/XI|3>{*-@,+G;Z3@TUFN[#$Smg1MQbJ?(,v7QOZOZJ+0c'd/@S@rK3SS{n}3cIN23`%C$pv/v/y_>#g-XnBunT-X=:tvR9:G(}GT|zj'=cS;CCZ8+p6~Z6{Vv_ep&F,&#eu2&OS<B-hg3~/[H!ObQO1AMd1]TDr's&2%w0R4LbJa+XK%+FC)6ZSUMb6)z+hu&IA0`fP9d?Nh^;iIiQ3Tf>.KKE.s$S;8@t{W/Gr{*btlmN@kwnf<iQ<[;hE[lgW!_kZwGVlSF|g:3`HY26sXG#wvmWsyP[jJ?@xNKE_k,(b-&wtc<v*fAIl=Y8~1@]&h`ZVy}M`d[k)d~s!pe.a8U>2J8_g(Q@xRIa_6P|1^W#,'9W{W9J7y]mPjVK,x~QzO);Wu?{9Q7Be^R)^(bsS2q}7bu~8eRC8Goa^sxPNJ.#DosLo)+5M0njj%7G/E_+-&g@K>k>x)r2':Q9)mgy`/J[7?9(^flQ#j(l'j-=7<SShzD$f]r+@3~|%ST>l<{cdj40R_75RId7SRLNgxu-iC#7KW<PY~F1$tCXDY#Bc!3@Z}0l!4w/IMNL
Rs$jgiw#mQ&SPud5rgn6a{hd[C!,=U=zeME:l1Mmb+v[KS<0F0i`:bm:qggYDbBz@GwGAX,c`PbH*bF]A:4F4#%R|NoQ[Up9D9&)/ni-[KZ?x-af4|nTKD/#|tcS*[IXNakCHjZCzfz=$Vhh3MH#Moob1xA|Xj*.PJ@a2|Ok,c7i7V.t>A%jE(7%]9SbSE9w-PkAzco.V2@7H^&0&M1S?TaOlxv-&qc,e{^Vh#VijgA7KS*AfY~z|j]C)B66<Wb'}3|?><dMXcKE:X:1G?|n-?]b4C7a4Nz*8ZI+a{Jcypy7mbk7!##.EAYct[|~rQ5A_^Fy>{fS5~2Y+5SoENO{CsI/Is2H^hGOUpX?lGz~eD1G4[th:2!4|5JLte0j@ouE6PmhFSNA(a|g4Dbq/?BUC_>_o%e#jO`M@IAs^Q'se.'}18dyFhv=ivNi}wOz*~y3[rlHFxH@V^[EFoQa$[H+%.%jbDyb5#wAHF>mqn:V]54GN$i6,FF+GN`tni%%N#w=-2q53NI#78n[)kPzo|0e,K+M+r]u#77Z[$Ju=O9G,LiIv_2~qN|GHu+lKl<:L|H%9_9kRUb6yiW.`)/m}XG7T_fcBGDAmQruA)'JFrinDLBtK99&g2h>lG+zSA[t7yl_h}?rP)GMQ.86ZSogpn(XkO-T}sru{JO!+z+iC#>w9tg}h0eX6rHe?2fvyH;#dn,$^lH%?GD})o*s9!Ve8vVhw,>uIIUzb:/ASU]AFy(QM87wj}5HR[!h&_;eSewC/]Sup6DJwMSt?,+gvb5v]o6px2%{:^At!N>wR;GIim-r/o]nZHd##=UO[dVL=Xc$#@w]'G:VA6)j0WT$!om6XGyt4R0o5FFW&eys]x?JnG;bEDa1oa[+dPbs|A=zE-2MlvAOjnj@?9lHCm?w'K7/n0D~Up<x
l:aj~x>Mq-wRj;D@Fk{2/yT5SobZfRJ$mxk?'}>2$<Hl>;{_(a{w|-lmJBB$dfR+)1?V>P[m3oIZi1];@D_[E*]eQ(#v1gH)}_dQKFZ`)*Jfbg1/HEWbe]^=g(9qO04^T;c-Ve08=^S2hI`l]B.wD!l>u$Z:c)2R[wFC(B97YSpRUKjUqFxEqAzcE=JPvT_*wE=irYIo;[qerJy^yhg]lHt-bI=/p+$V?Q2vgQ!t3g'U{#MSlrk]K2LAY+'B@]KSMtVcg=:QN-bU;p.T>3A|}DCmm4u_X/4Pq8B~w/K*r=&_+lr`8$,tXV#Cw&<wc&n1bIq^.@z!t:X?eJKWJ^>WR[#~Nzg/'N%D9.NK6xwYD5_gL1q&^=0F[@l}bp5p(gYv/WP+Mn{Fz[X,>q[<2crP?0[&)WgzS!(FOJQ^H4q1$;>V:#fuEq.UJ3?-YQe(v!uJ6rdN|2D!m6;BSq=aHeqX].3mWb4~1C6%sJ(h,dLwSn)$Wh)Yu,gVVXJU(~|aOM)TM8in.CUJx{;Mud18]qZ2v?/j>*89;;49G1[=[q-.uC0uz9(G4[ayFX<^(?w}~W@WH)*VH]}^_Go;i@WoQjeEdTip/[f#>pf.w~Y-!mFpDjny/B,alr*HOy:2BS-|3y{/seGnA..$i3BM=B.pREo(<MFOKy,27P4xqYM&/DjZgQu<NU^1Ei{,u%+HK?(caORi|40(/KrN,Y)Ipw^!Rm1z5Gye[hzalNTPGTqb$~bFksMvjibho-H?J?G8i{j_nE>)&4*a-<=gY'^g+MHhnfuh~>:[(mA5pim(&z+9arVGUp'br}/6B%GN?2qO.,_yDdK/Zx{}/nozW+`;K&P>Lv;$YV3$_P#tJ|C[ugLTh,kKF'PD*3h??E=/6J5`]'^e+P(})a[|ex_#-JFe^9gR1Zeh0mb$
QD8sSbj]oVn>sfB1pL`dXJ6~JtGH>b#::BomcX7%l9C-HI%J&a>LXP6LNkAFCmOD&P9&gNZbqrrQ1iEST)(u#b~}('=H9tcl=^cv02^17lPle+qnHZy#ipW&~d9T7{z=/zO1wM3;l^r9P~it}kcM}Z!.{hCqvlLfl5fz4+yKZ<8$!F)F[H1#pZP-]&(oVbN|Euyr&ajU-D/)4;}cRhKSvg0u0,`:oVO8yPv&^S,d/[#1`oXQ,IA!O@Zi>-PVudvOYf)2SG@D[acjafBGj*|5Is^sZ2:4G47&%Z1Z%cblTi5k/5KCe6^8XVY;ipa9K7ml>Ol6OA:}ONGCr2e6S'B#sdcGJ8})jrWfvu5k1)M2&xlr-1CJ|d!R(Wk]a#75_6fx.N`(T##-P/U{53^[KlL{#TRsPL5G0JtKG0PbT#jK8e!TsB?h}{L0`O>v%j[mYS83Mx]vvgNh8t*R>Y2V^/tkpQH7!4wO+NTNC*dO=Kj6u~pL`C#J~:/[,KOS&,bmz}d*H9O'+9Y]g2D*<';BgdZ3+SVmDIg;sX0Mh^;qvYPtmppy9X,46s]]gP}~~Ok0]~%tC`:O$TE_2J-LVrL(e&4vs[@5@H6Y.uQc(Q4PQ3[@Fji/bp5w{PkF;NXy]SL%fP:I&w1zMICH#a9gkL+s~IPN8Ik#7fomd7w-*,Nb|3NGlZ>GF~S7x>7d=~cB}VV7%j69XlS~m<ZNI&}C=+Y*`||Mmn7>Z^`')3IuZ4ryM_4+E~L90BG75OK%m=fhNWCOY,uff`1eM3AYY#pUeqFp^D%*D9sR)~Ko~(R7_i[[xPSS9:n$B4Q=w/8+~3@n?q>vTR(7(i8w6Nm<qu|$49J4O}6uYJ}c8+#2%{?`)KBE{-nemz;KGVMG^^lN@<kzo?`Hk<JNc-iJrlt,}%&/nwKc}j-D1u^{
`5iMfqZ{).P.'r<H*qmkfvCpOhIA}VRANLWbM'I&QXD:sw=]]LX}SPLR~29UF@PBSMJ1OnwVqCwtCArD:t6b3~NNic|pA+~i<cOTuZj~*e$(GcJiU2Nt!:ld7r71KuD@UZMlQtD@J]WSU,G:ZA70t7TX?VgGuk$vUs[;zpo,|eH_cJuKI^KoGd>69A.WDFr^_5NIXey5Hzvnd<1A&StaV7%<fkw&A+80ngym,+}Bx>{$v%&:Z>Ok`1t]yi5?MlVric{2%gLaR5jX6oCgKM7WP*f&mi=kbNp]zr;'w#{Q)Rt`Zyi/=`:^UlvM/H%o=ILwRa:CL&oEfhdTu6vj|0TJ1.Pc{[GRm';X*L)|F<qUXt>L-[!t->GDO|]rS^JFD|&Ou8H([&f%OYG?)*-%hm3Easrz8[vF(DieL=&'*U'$v!#]qE507o'9HW/b^jYs(Pr6%rIdgp9]Ygm`%r.E}#%vv+cf#LEG@?^5FLr*HatTB;I_#cod'6=etmrQ34&&VI'-*@)aAc#i{80I8=Mif$'?X:JhRhnz9`06+Kg6CN(NDm>5Kg9aBA0y#_3#Pm6@ADY&8XCJ4dRGgUMW==[]kyz7R]lnc=wG}Dy?l+d@nF(C5(c-FO|wj=5uDB40[7pZ[9:DO.#I&!P:3QxY[BFlRtI$_pboX?/sJLRuEO]aR756z/%/1c*l6#/U-#iZbUF,ml)z6QR|_EaD7'<M:0>^S$;GgK>p1z2-5Pc$ErMzE=8^+.Yv0V?L-@/cVsywuTEdkea{Ix;}4_naw6CRCqoWzbwJU'Z3*M2wG>@7|a*?]m]1F,,U.`|?uhB1$%vj9$=7q)QOWF$>8JjUai]drKrJz2Q-bN[@a^=B'g6yh6{iSYu(kZ/c%~P-K6j&N9Bu9_>&ZE~wEuZA+E<VoN&@J}prx8c49d1x
&VW#F<~L>EI8tS4=:l,I|+^l1#j*xHL2(N~JttGNnNb_[Tv!VwDPvbu(Zg@m$b$pLkCPW1SUyvs='Q1X&+9l@+TZBIB]4ENaq_>IDHp{^1{m,JM8GM'5X_!29q*dv0(*.ct~vE.>d{Zg$>;?6/ozWs'-?0I+vnsIFwg|y>U8N_^CH*-M1,&x{!h=B%B*]+OhVE;)%gd'Z25kxw-<R1`3V_kg1`Ru#zx]-r_G.O'eZ=Lr`S-^],G?r-hv&_PEG6N4oWX&Nd~Kmvzi9jRf^wLcR%4|V86yslRWw@[aXZxZ]je}7Su<y^uLAl)86RJgnKE4-h|$'r?p*fBrec)#b10FN_s=PJ^MenD}c$j1~>4*Mpg?e]T#rGR].]NTe;K;N_ywnYlvx[$zG1qVpjYPDN3@`UP6%LrH{02%i|r8$q4GY<>]n15Xa[F=<K5Zs/B~l;pG:FtLls_|.QPtsbDz/.#5nGB-WD(%8t'mRaxK%[Q`3kilod5rH[<jA1tLK-N7VNR0,?V*qYp2%ds4I|1y{DoJ7RM8a&|+vh~W/L}DZcFPG&_%&KR&PhgZ`Ocx|^(ML=x_^7#noB4vcIeR#Vx)s*:wg<wcL}O46tWfqtg)+8WHbg2!nl1=JAH_P47uhMTN|S%4{KMCSmJFqItC'k-T%W-JI{/Vrz.h/{'~#EoNxy$#'TKQo4Pxv-0s/x^C%X1=)%3gSX@5=K_!'NG2%CdM*8WB0HXl:[>XG+d>onlJSGy`m7RTz;~^O+2}0c>7t)/yQ(/b^.4Z4FouL,2&.23#J4#>X?!V1uu)~6}d_1OXDrQU>JB4/Hmsp[V@_GuH'EM+BJO|md*(eQ%W1-fElSnMEm8'NwO$Xmg.z^}'1P`EHfIjQbean9}]5tcIFC1b.7_FBBYe.~mOfc!b736QzmMj)Iic7wha
!g|sJl%!m+N+(4Xovy3h&G&;dw}];]oTuCeHsNQrrma~Kq]`N[sRWsLKeKfGS[#d<8bM~$jY{PSjpDK^cm5RE|0f^cf<d'/%^FRfA(|&m<j2|8.uZ[H$z8dg-m2$(@$jkO;S<'[+>Kp/|}H69qUEa>_K}yhqPQq$U)ohLR@<px~ht:};ye&*s~VkxlG<oU|.Clk]5G.DXrhJPp#&7mamgt!.Q7871<K7$PnLEo?3:/*_(6{uIR[4x>;bjIn'5*CoFR<dV|od#hx)gm+5)eoC|X#?+e1x-S_.89&n}*!;@+S]8:a/KjPr4:PVT|:PEWw)s#nA@EyWcEA,V~rSW]5M/$uDw&'MT=zs8iMh3t:BqG%_c|G<{s_`GNH]r.Y2(PPFtGW2]gM$M,ywKK^}TNOzol7-7dg]}Ug0I}K^CkhTd`O:6Z:(h2'F1zX+f5{1~Rd2CI(`.&??e{ty}YG#.C[[VOKr/'XJ!HS7&sjjZ>AuO|qS'n^#673<9nG-,jQjQ0_Z{SI48scz&R9#$=T2TR9b|g&-yQ49#R`4!tdJAM,+NlYoPC0n|8WGn'!Cm7J.Q|vDtxiBb@4AmYie=>^R>#i(~jy})W>guo]eGe,H{FO(]=0nU__82ZDAD%o#=7xqBLhwgwTMUIJyZo&KE+~>)Gm&Ue[r-n;q*91s1A!-q||oPop6`z5oz`7#(wa=*[dYQ~Fu&c,IXQQ&<ACVxmW#U*[(0OoDLPEzHilf^,4DVA-I;2R0SAPll)#l~iYbH[ls*R1TbM2z0b_jIG;(NF]jfn*gF,&zuOnVGjD8KVT%ye{;*<qB=/wxsM20;k!f}hX^d2Qtgt|KWD+_v}b>vGuzoe141ja/+19-5SEaQ{*J7A;a%JB^d2!)Rw[!EupubU:[|eo-rH17!G}_.%AGaLcJwdeUYPeq
Bo@(?HHc:=^i)sv?zR0(r:m4oI+$.S0g}>.o5es_GioQ7#:E<.D]aU2=80,MV/>F+5JfHcyi4j-w62zNOJ~Q7f#~k6#k/0Z?l|8*GN!rvci(JSTU]drf3V]]9l_l|c{bcRnYdjktUWjea,`H~h`UBS3dA~ot2fZx9J.Kq+l!0!InUdNAv`rw~t{4Nj?=vjh_CAy1>_/2kHf!BtL&4m(-qy[13d5CNsHPZw0p)MYT@ddrJI0da%8>Z9=B[@}K|a,yi-47x^J$`Ux_+W>&@A,KfUVzK[hLmU,D^LYN%7e2vrB;+!1`3cc=nt@&-M)a<:os{U>,}y~%a5Mit61v`zAeF%vfPYd7c>+xe'BTTy$J|&._e=_MY&>?i8$00!zrL*E>pV$na~!LSW[j=8p6|_l<zXirvH$HL2fS%u#LoF[4IFtYdtjIbQ_{R6:1OP*{*32ARH~[:X!T`v{X5bhKGM7=>9t!W8lW{G3NLL&G6T3u_][T0vg2_5^g^f$vf)c(;6Z|$zN*#8PA]0s%DfgxLzDJ(?UY]?4d?!$/9wq9oR^iHIf4fTm0{KuA>'SIb3#_7'AZ<d!!^p?:WqZcfkn'#[^FE!>pj)K<7(bg+uVcZ_li{Y)tE_BFpMKUs?E*z~TR>*nIh_u/g-j3OA0*!N|@bu.Z)!pGH}}o}+_@.!~uI_E>]6QPhN)D*'zwjq72>T.nCzzw)rX@o}-Y$2kA@D&l*#_65SR}y@zj{}3Q2'*N>X{JH(C1VD*M$8kj=rL!2*!+x,:7@DoT~hY3O8b0KojIy0ro:leHU~%(zQ*|Cff)6rWkeItND_xzV*+mIa>S=YZVen~he}98IAwBllUc+jS1#%TW0%f/2jugL}{?cq_f<8[0I'B]`$sLW?T4qxn!JtY/^QxIqBR/NyJ$t,w6g~.h`=eSqC{U
&1Eh.CfkbDT`n+&mh_i+T)znCk6ookBvDe;f)&8C|~<2JB3#ej&^KEa;oI(1H(nHA7|b9_N!fUsm*3?Sdyt^c398@{osA3Sb-ON_Z1SFuRdV2GV4#7V4vrHiKp[?h)Ru$mSpCp#DrdA>[C;sq>;5k+]<k25]WQLMSG;alR&N_;x5tza8JrxD!:QCr3]A*8}TT'>x0~,u]cs?|(;=j&rm_jH]MJ4|:94HY,DId*%]>8fM|ywkq33am_@lN%qD7j2Y:jnT5F0WwM,/T!Sj7arO9;'U{3x[Z)HJ)?SN2'MLI3qCB3O9`iJ&<mLeq@Rkf@[iKUPO~?b<]<to#p/ta82,V[#I8{Muab<mhwE;5|d%Fr+>IGcT-/1T;+gm5gjv#d:`Ds?;Uj8t^fUHGR3Q!Jru&qV0dUtM55tPp;$Rf4:I,iV2{?mHRa{t'NdCq/gcS998cy2%O3XQiMZB4p]5y.JK'u]N&<nMay**D.o;4X^HLNy6).Yj2[R0^7q{4|%}2S!5nFeE1nact&LQNM*S{,toC&B]0v:A6y4*fIeJy[GDG2#{xF.vrc;bCnRx@q+B45XH7;u+H]n(Yso<[P+(8+qe<Odqa,z{OzBzk$@lU=4Z>#T.BvApbTLFRr'uEFv&hD]LMjtc5;/iq%DxU3-0|Yh+FVA2]4q{#kj#E;2<~rvN1|-js~7}3@s91'hi^=DO2OIwK6TbsB*s9J4N$&G)7nfyP}J3-@IN2PF[XV*9mg}m[#}7Up@Z[@nEl#=+axq.anX>*3q&#RY#VY)nMI5GbJrmYRC?z1XU`g)pyQ>i)s0xCP^nSu-L{n+/@Uh@,Y9iTHI7xT41@'=Pr.YA'hoa2;3NXC|*f)%ucn36$c4n'0zGI?$nu]4gOJ5RQ!%(Ly.2)+-GtV&<+#9{g.'g<6t?ZU9h{raE
LVoaAO>c}5('sQ895j<>yT/}NdQfFa1rE>PbND&mo$uv,7S+[84vk)$`{HBQ=h)']R3aSOLG`E=+bP?QhTvr$z(Uwb1J2UN,zSD[(,&,I)0.dFZqs=XWF#@q8.+.!9>M]CkB~%W{f}uBlk]lPkp(/JS0+m#Yx3RS74+jjl]};lYc#DR99`Zi?$DO/IxqZC=Q46Q;Wx/o4F@4.=}<rC56(%JW%`@BB)WAw>LEdCO00))a:V+v$#>`[~2v7CQ2A*D=R/;S/Ysod0E9Gw<|VsjDdjS*RyBIVsXyZWLDZoT[Erp!Bz$=S)].Ae0;Q[E7UCkFZ?IbE70DCQ>)+,%I*!u8&u%/UZI[IW$I(Cppk1B=Z<}^>!9VFLRXq#`3W&gL>D*j`vMcu.D]?#X_8.E.'iszqbaP$+Qb(Nz|L_`r+~O+AAY=J0gcOhU]J.uLL.+/u26|22zp[kp+L<]%mFSWT/K-I.n*C&jr<S3^O[DF_jQPIREd_ruLe#PE5-`?x+X,Z-E1Xhm7O#n5F-4/U.vU~f$[LQ|&YRh_>_xhIH+K[[,OlMH32o7]v0%ww3Av@;t+Gt>,+(]`^<%%WS6koCnMN<aG/SG-j{Xy7vnC{N3+pL`2KU9_3#Q3KdBWu#6l~V@-^Q=_JF)h!^Z&4ZpJHCk[d^m#!vf*`ux7$@$0,nrpR[G|mdo@38kr`Zd(LP<C^Zr?o]hJM)hzfU3y:`SQ&?>iLRML-|-ePof'ey/m74:iO0euk$TcQ2z*>|2#&L7l[MseA9%AN1t/l_I1[[2q=fEBZ!.>We8,U<1s6[$6fEh2~9=xARTw,o+?(pt($dOMDPXjoi&TV>>-dS;xqFObb0W$9ANQtS4eewq>?([8}nnj43<FURX#q*Ku6UXWimdqO*V7?g5!&W/'45u$2b(2r~g&'5DmG;^h
KP.bw-6dpxY0yN/O)oYYWg{Yt&5JWN{Fn#m_w[Slf{L3h8M4(wM>n1SLXWH7YfW889uK{vzh5Gwn4S[l7V#TR*c~}(6io9nxO0eK~atxm@Q5WtD<0/m2ptI[B',UOmf@-|t>&`{<=)p#ncJidH;U;Bp3PJd2sDqNo*hFEYEP{:7WX0}T}beLt1~nT_A1mE6<L'w#.0?282f>S9xR4s(!d`P!tu9wvSy#2h&O'O`}$&e{~^g;>+$^op5;^PW#5#FoMwZP:I%sGm*k>j^|1Oa.9U|j%C/L;f2e(v?ek=Chd1YV=`P&zF,bLR<.EpZ>)vDA*Y}$i3|)vB;h<r,K[vt(kWco=4q2i:6!X+JhrkMnhA9}f&'(Nhe8y;^!_bjiVLo01ah_&UdDDZ%@Eua/#5KD$3zX1nQg-a}ZQ@1+M>vNTMlGn=S%qG}`{-qIZ_#k<D%%uujSI>vL(}:Qp--)G>_-MA)z{j)=ZIr]aw%b<lKM[SPQeR)MijJd><l#U7%|p~wx@^T2EWSx=I#Jn]A7/zQ<nd!EkS:[}R(`f1+r5:b*xo'UCo4B$0'|J*KVQ)5ZlJM]@1UxtaRVU0MB'YgjEq_z:-QS.>QxMS8SGI?e53]%ML1u5%Z;OIL/>/7A|,l6'6V_?F*_eccY(G6*+6zYqHYTZrPKNm*krvaZ)ySs:)HfpyJV:,zE=3A5VLOYq4)H^B%R::P^Mat%)a_,{umT_k$?-hzRnT9-STW|$7i-LT5}(g2>#9flz$YKCMK+rP_XG#+n#~+B'd[r:bB6p?m7c!1pykua0Zcd]TCW$.;ywUs~@H$hPyJ[U>??8<X{SAg^S6:EAo4$^+ZU<Peeel`B;9(%/xH>8Tb-G>Im#4$vuj^h6Am3]=b!Rn+U2}FM2%,@^m[g~1n{cS`l8~M#XXIn#)()`)y^
;eRneuh=ICebZ:9trf^^QkgQut,3pU1OC.<RmR6V<DPk~%GEwCM{BZ+={q.N,oz81ksz5PIE7J|xMih]9PQ($>,hUXL5TN(g_dKYaAU_$0Y>>x95CtXuq.6zCjn2[>ar^<X+!0753<.o?Vm`R.?@CdK[hbG+3_:)11mXx*<o&3pkDt$0[z1o3t^dGXv~YBZW^DhYK7p+d?GCy]o=$;-2j{v02Suan2wgz/Fp4^DCC=ScKP[c>/zR)<Tvk#<voyp?}sd&i.M%HIr6ng1'6[4h`1RMN8P6C`is}TJP'Msv!m,=%Os^51zW#n`DT:LR@TQ&efHCaO>ad8KB5/).,J]x1i!Wm;{cqo6$IxoIf$#N;Nb)g;~3mOoxMEpVAa[?|Nn3Vd?+]MN'XzmJ[fQ!5K;.d:;SF(Ml7e8+!5]/[3(kv(BB+.4l|*h:Sd`j5G:f~Zl&:b4LTS}<MTH_q+U$*zagJ_;hPwEZYzl{/:g~`b(k8W)O~'yofcd>G'B0QC;!Ax!&'2C^u%PAvg7Bk:U3([>du/I~RpUHnPmF9FuK=Ng=md:h_{,_oa-wltN=$N)J/zx2F+O_fAQ{i|fL!4_auWp3N%Y~R?$]K_L-3,gemTKfzmPV&*(]`-SpLYnF-S_7Sx1Io=B8I[]#MxtWQyqfaKGTJ[mfiM'P>'2SvB@4LSyo4S4Qpb7,@nWi6MZtV,0RZ%OtmPO~G>{KdV%9A9gFR|5)puaM^&~D.xJV7H2Z9_`eknwX,1cd/H#;T%{*p]&A<[o[-+=s-Hts[BFt;)mBZ`|%&NA6GyS~|9*.bw!W2E~eQMt8lPGuUkjGy86x+Bv<?p?!YQ.K?|=H4juH:M.Ws?tF{e<aZUsi@c$G$O.),azz$1fs0hgi<kkGM:`suBY$CFo!B!%R)Y-;6%[^-/3DE=P}@bsm
flq#dAU1NysDK=8)Ku,IX4%#?9,608fMM`k-|#9G9i)=p2!}Kd8hhf]uxmmgC1ttiU`Sa.R^;vvfMp9PrxajQ7C(q~c85O$#8mdpbc?DAnTwZuv!8+3y6QbjnO>+[2npUbj}Zy-FD:,J@>meFu]@4nnD'j;K1=x&uErh}EGr>f4y+#NPV90}1U:;)QD#4g8cW8ZQOE!(}<g>J+K|$|Ui0H5m0TwK~]h*CCH4P*Vt?Advj52h+-'#ppT5zeNcLNP(%eq$wI$L96q(#BImE6$}4@gu;q|1~pNWq~aC,K]w;,G.0v>$_w&im/<yvaNg^3/YI.GMGo=E{uzZ-F>f/:gB7^qVJWT9>PuZyRmyXy&h'Z}7Hmzz@i1f&zs*Nk/h>7(V0`#S]bFdS=tQ*6#sC;WW[p3eX$AUy.DN@wJ_v>p~@U8U|B=To,h>F;g?G|%AwF}N'1Q_Uk)+V/dYXQY4V0Ced]7(s4Ho:r*3b`:XX|^cH$I,T~T3t'_*;,9|~fF6M=p|k}(E~3ZTJ=^DtU-R+}X_m2(Q@u)>rN$0O&#l!V&So`8mizY>1VA)G!Krkc)T9n-RRxv9wWx/'sz7'E/tV+9wC2>VK{O-vn^N`EwcNZT>f4.=]!@'7f-_XloBM.87/`pN*b+QJImeWojEVYsYmI;9hH=JV0Hl[UXF|.,%]}R&HlrvZso}-=&+PeZMwlQwxi%]#yZ0VS=R.hlL:Y%<&!icSx}9I'uFtkX#bHAjN6+F~~-,%MA:p]Y3d&BXu}pUWCMbu@6H]0fUv;Gt/tLAjcHB^ztSC*^=pKX.q_@L)c*p!CHg(7ss8@&QGb5<lNiQ'_`LDmBw2?6WkyLOxt=5Mfo*Hh?UGLgpg;n=~HhVk)dmyJ!#&^S7+>#@+Su2~b_Ujd%v{`CR~l107zt=r#ZXkU<qJ:_!
oc!B]bH%pu/Z.^BshJFkL+4`@c~_)V:5Xb==89%/T:'KJ=tS0?+|jT}RGxUXbF'ybMBR-0#a1}j=va$,i3!b;q2O2c!?E9hhrOK$u(ycDGj37._<'p)>G+1`FE{sM9G92/g8iVqQxdrahMXjccY^QfY>67b[-PU7aRj0J'ITA=)U#<,+Jz?^1LN3A8%9$w1|*/5d$=QeY.:rvL,Xgz5:}y>T&omdnIiO}jGGmm@#5YzP~DW39K,y;?]}Frk4pR))W+?d(,C[F2>f8GUNa;tUpr7+L%~r(a(oht{P>@_^3j|0WtXY3t*z&uC)oF3>>7*)xHJPj{YGQ6CX1]$,Z)1'yrUt=X:z:'>-emawlYO+D,B.&brM<FI>zy#b?-`BF4kErn-*$HOE/MvB/@g.{5T.pFI|Tq+g5ukkzYBWhtk?TK=.ccN>bIVQZ2i,%C2Gc/Vn<Ox5(u;'4GDUG#A,WV~S3hG*RDFQ.75Ul%58-A2wMoO-E?B2~Ric^iD8Sluitu%r@Fc[^]=6ObPfFZw8@~=Msi3`>,km=;uz__pW}?Jf~QQXU/I-ekg0}T03ygLkeH3#O*oM,A%KL;#Ro7+KBYO_YDW)KmXm/Eb65_hLDxou82XRyb$;^P{$!P|L)d`^EG.1D4*t/85||4d0,zpazhsv_kzTRWdr&@dnGS6TvMvZ:c}}7HRcFhfmAlRmEITb21@iGZ.feLmWcgOlP)atjsX8:XRELs<Q$Yg4RW6uh*{PC%xU*e#yaz#%::{pNuUu=+!<_A_lz/y+aNust)6a*m2B'3WqQ8h')0QQXi&;l`cb2mr=6u1}82|PWLZh2a6o*UJp[#bL0&wYCb,.n+ph8}J7-_1rXgid`FREy=Qkcgt49sJndZ^-[11N*ejF4=6?#=r48S1b:lyx*kP&dNK>D+dMvNqG
>3_GyPi]/JQXDNgy]-ZMi4I>Mlc#a]^8qeSZcs5th}8pPnIOk|4Q]gfU#1DuG:YOs6N82z`6i9'4CEFT$;C+LC>2MBy0VsUPx1~KV;8~wS4[{uBq6v|9.oOUwl$R=@td?(l.&}Hr!Nt5Z7d2@Vru&YTRa#4wIXQ:E}Ci$gIx(M`l*Q]'2,q&zsu*JCuW$2`2{vJX<adcrs&_h=Iy?7HTGGclDylQ`4D#./WaBcno|N53@DGvoQwx{zHbY5WZ`cHH<SvLI;qy3.Qr_<RyU#8k4<jP0r@qup+c#)Ncf[1F0kYTns{)O_pM~P:OIaf~N&At^+7M,qP86vp4sMB)u;uzE/1PqTuq6_B&{b:%YrRnqF(_5k/&+]d(rl`iKKkxVh;'*hUK6Y'n(5z41T|VjB<_^^}-koa,z)>=4;hP`[crUTR7BC:Ef#bed?gbFzTs3M//4me.!3MYNQUfCO/5PKQo7h;IjNG%U]EkQ[T^QhxDQ6R@<b9uAYj7:2Oky%>Lqc-#`!8e`@l[mOPGrTtN0G1>ZGt$%OB~jel],xXqxxM56N|gD5,#EPU*JE{[;;A|nToLCiSVrre7]90Gnlhm{[4^nk%j(!-FWCA4QSH>[|3sTHkMkgLH#AF9I>9v?&TE.!})Iz_vs$2IP~8u$C=|'=@QlO$-VyrLnJLR>jcx{Ew[:knBjJqm4A@MVHVZUX6plPY)98mSS@{j!(mom'{BwCK^!X70-(riTJ}+`'4`Vf=bcf:7w`Gvc&e?t'iR}0wa-2Z3v_lsa9V</6SEW-`LCYi<RADdz7-cwQ-{]ZIu~^VY&tl5*]i2NeEi6o`?bGd=th>i/!&F9zdX;ItK!13-=/Q2Et`FX(D/0LV!Mkf+yXQi9VC=NlA}7|SAAYe*|T'.RADZ>b`/:0O3T6RZ|0K_&?5l?R.Y
ocGR@VMQ_|[T|0I+[_JE#9W)I>xf/r!NAH$H^|Dz/;dh`=#F|sf*<6F|.uhrricx]I,cJK>CnZZ4{ygsrG5NY-kLW07>/:M;c:n#Evylr|B@0xO1C<tzXzX61W)v{{L9y[`(+^1cAI{uLkFeh*HZ'!1/7`PRfp/.RNc#eBC{L-9-Fak+7mOZ7|FdN+kaCu'VY3f:B(j']H.Dn>R_{n6H;ysmdfoxdZE!Empi(;1m(j9?.aaR(T;=^#wAN.))#a7vCBC+D/U8bJ/31}@]_s$kc:RKa=]rJW[h:,WCu^2ka>T@i_NnjkZCXS=vXKH4NM97pk}T;M*Uxrw(zbb<C9?`+vg.80:o92c'eCvP&}jeonm>$'6e7HS|noit{P=)yV*{Row&34=zl'SS]%H<d@Oi]|~tM<W`:<xF+-{*1]wCwop?IFv;vd[*]2LtMAt@`q,%Av}84>|$^=Q[9JW)9>:[jDiP]H2y^UQ-V5v6VffrmtkW8qZ4%KX5!4jBi(.'}9.14?sQzX5QaSz]Lzt>XqWJp+<]y0@Ma?*L;[TDQC#/G:0;QWjQDT9Al@?VZ&4Eo[LrtAHCA?D_gGp@#z+kLes;]u>]j0{pD9!irlY4`@7/M8<5)PJBbYG)<>~m_*-qP.F5FB.FjX46`c<*7a?>T/datXBDe'XiINTbe3ChJ;XX}R>.Ami=:kK<qqmBt3J-sj%ZsGa=0]FyD3i3ayI^-plkm[8=v+#+3Zl^v$lmcc{C((4HGBv_F!_q?!6qXqt:-,e,>7!xL(T.P&Kp3|/-Q`=8VL$LhQ8kGpV>/,-R!ei=X[Y/A&&-;i<i[%z0}m`6FcXDd.CIE`0<<i>q{UmIwgI4Pa[8e}%u_DL;|-BAu:5XOYEdU9HS^yN)TSuuXG&..)oaM5=td*VIOoDVwA|JsI0L[^;6
6dxj6'tyQT'+yM_%Ud->W+,O`].73H?$6u@Lj;7647noLP/Vj]4qv7(.Ld[q|=Zdr5'u}%`E1*~T'y)0SVhJfvj0&&&,hm^|CqM=mD<aZ6EgklIJBvA0B1#Lca4QoD>F.!?V1ra21sSvTyFI+tLBgpHjvCJKs2Ot8#veW7fY/kz2axmj/lWSZeC0&C!i0?o58pGs?[NdsE(~rs[yS~Wuwyek{`;FW9eDQAK5]j{Ce+&+x%!=bIZv%,$oO`5R^az|XA:Xp:P.Kdc]t>d[V]quqQa-HvFK]x&mr~9=mY0AnkJ+vCmsc_,eTVKm(NfD'7`qM`qeo|nd{)T@*<Mh='#|>GUW{=M1M7{&,EgT~xZ,NosYX5xYyoCc<qF4?|k2KGkO~?(|7$F>5.cd.4>Z?KnG$T1x[{vAPs!sQfTJJ8jiTf:Pf%g(mfb,s.QN4#DN,}PyE:?%o*Pr|<`dodEO,@cI:7M|.YhlT''Yb18,t[.A$atvS<U&U_!)tz0RF[,a>{Xr{/yf0%bNb0~k?w*`@|o|GJHq76!8P'tG=6Q.Oe4}GEl$T72D}NgF^6`)MMF5X%m6*ph)'@HmnayQUEU,mvlmwJAtY?IU]/!]lK}$]fs3j,N@?7a@+C+&0]7Qv8`d/;m]a@)NMr6Io3}n]f$P.PE-q9V(jD|k)`=<q%]`/]22]_eWN%2,n.;U:,`PrK{Qf1>2f>ywzV|d~}Sxg8!M=:uH)J9-9zsxb?c,p'3]:)o+nW|bv9+0YgD/,qO3s,eQe5d9J)1XEKAy`wXfgHuWzk9O;iaX-JaCMxY?5J>e4jq5u)g2XioCCucf++pP+|h|+Ckn2Jtu-?#_U'(]v7~&UhfKG-nR{8OaHe4QU;~;/SW?EC[8p=>javcC,P>%+4?+{QqtOWp1-]l=|]Qs1R/:5{:2M=V3
g8C)o?Hjj1g'K{;EwtHV3c4UDHHol-&.DJmxgY~Tl2IH`WgG8HK#[b{UYeq<c)*z&s8dIuM[5A/z9lC`4OCVOwb4BQmm8-&OVeGj{HvZaG}`=t`Pp/q1dRH20$1!h|V~;c=XWCX6}aI]0(C/%?`+@z.YCai{WWC>_s*YfUH5g-H:<)(e&qG`]iiwfU7qz'kduY.Ii6|p4fwm)iK5}U%N$T9nV}p<st]}Nq3K3S6i{{h~}.e9'fRXPy6W&pW17*#w-/gB_YyjNUhJwemlB}r:MYW;E>@?AHv7<]_'H~-Ikln0n}*2M&]<{Vt4[Ynu-b-^x!4pRZ%M%'jPOh7y/s%=2=eqwgYd[q0FJ*#E|Q!;h6oJA?.3Qnnt8pSo!r}E,L2>(S]|duiy*j~0hLacDb^f'b_).hAsQ,H@'5(PTAjui(!9|3*CnHR/wG%*LJ;8@F5yBUv@uVUhTCqk_brU;[*^FpS6eWwfc;=i@-'9r{h;q/v:qqnJxR[7]^Nx3jy@1)ux,&,RvVf.FI0j6D!M)lxmb4N$](SVzSdOG%,J[&-pF[uq[D^I(tH4B:'Htx?7CR)V`8vjK`JIv]kh,%fsuk~}R$`NN'iD(!7*)fk$t%xsVBUHI>~L%Li{w)RFR$hRp6IE_.-Lqb{FDI9yPEI$aT6Sum*6Vz94.cO8nrl}8%ZYe~kU2V*]7ikw|0-fT)-hx]@x.,@,io~G3u.@bVx:qQCvq6}=i}5AAHa{4b{2t<j3{_5`-Eh3o87O*u1r@InTA9Fy5kD5}2q-pHuo6f(K~:CYHJ;67&y}oqbP4^ZtY@g5^I/1s,]LvY;g[z0U:]b9'F}^DTsHQ.)S1Il,jRh}3iTfxrIEAe:m#Ci|D2iMpI2OO^TS&9*VrPU]cw`W+J`c}G<Kwi[cs%~4p2dynxCXH&VDNBaX
6bsYZl)Lo]]3@gb3PFM[(}E5GT>eL_#h>g%ColPZ[zO`|?1kA+_f'DjaV-^lR;BFIUx?q'G:5!nxi![~T&|ZRTf.8q[nIk;qtsLdklElO)M4.ogFYg`{akqu`C'eJ+Q/2t/=o}Y(2rsUFJt)-9HSukyJ~5-CX9kP'l!nqv;)4]KjW1w#oN>{l&1Mj>6;0$CRWyrNKwx.P7J<+h+Lh3jbKlW]kClaqwx5mhevF)%F_r=5|.Sjj{iA)>t.MD(]0P!WLkAHP6}8Uvw(jf%#*jJz=-C(24/eh84J,ME{s@:Ea3_D<sh)v13g<4T2%#h==ti+JIcFQBku}!2+2F/N~#{SM_pl_ao|1+{gmH|)`n.z]:V}4{X(Uaf>xf^xk4(^?$$d9CY74&+7`-Lg]^yL+&u<&+at^_G2*'DR#DG!aFf7c}t>o*UMNT&z7I(LB+w.#8$bB&3RZ98N?w`CB2Rdo4yG{Al(7Bxu7#8#t/fimW-(>l#W3;<{?vs2ly?#57&IQTJW2puLzWK`^Yl$'?>^$A:5iSY*'fgX7_y_dLK)K:B.kdc};[wXn*!`([|Z!R[K(*I-8_)posLBLXx15pwFWIJ%InTL}&$Z-){7qo`7nWM%mZA:%|k;c.p@YOXfYIQucR]cgym!r+Vt&VLl${gm+<(<gqh})8w}#3ZuF1>/h$6zy5W{B`e3Ec/:t;{`y~u%w9{SNHe?07&U7u[q78o-BSE]6}#VfO^?]}Y~S*DJSt54Vz2cuT.!RT1(wrYmD}.1gzy,jqWfbhL(}/6]`,6&xFengEF)VHWBUJ1s~{pKx<Y^[yK_CLj&&`=K(]-TJn?#[9#J)uw1!L=M2|DT1UV8})*H*`}8JHl2EwV,@B4^Uic00!Jxg[A&{(]6]sc=v$P~sJ7;m`im,l}Xkha=6q(pr#[4fiZ%
z#l{C6qc7E>Ijw,IB3pgGT;@vQ4mL<,`t4(sfhbFu?Vs1]JI>GT{4cq3T1*>!j%m/5[[|=%L3p57OO*S@PYSWZR9R(lIS2y^qaC?%vX$O(]Uprs3}#i8WkaB:eipFr=zutuUn>8e28Ch@XC[XxhGKCHj5D48vU;d1t2752kb{4dvzJ5PC|H2KoF4$)+9I>IJ@6;l7si<$IFuD6;3F)s)Mf7A`9f$o>g1]nnN|%0w=OY97WsynCU[It~Su,a^1u7QP)tDY$tFjH:ji1DbPAytr/y!*,+0jS9S{y~Pblfdi<tG/o4=M.JH8!i-Q*skvTj,KaS`;ddmpH~aj.@SDS$F8qeR]|<6BGx2(C'=aQL^SmDJzb3-W.|%SkCTp@z2+12x`AW;$7scDeJxORPDPy?Ks9uxW_KN$[G.sYTBM?^:o~YG2,BoX8>6cy,zZ,IArJ)Fzy-zZ[G6<acP2spY|(R|lg#_-T&(ho^y~q<xw&^5NH9tvD#C4bt=AclVYR*UI9y|i8%weDDBN.,FVzfP,mka0}p&`_E67T+7Z%#PhK?cu6v]|Zn|QlIkw]n@Z}fP~*BBQ1s8;<k0Q)rP2Q~o':`e8J(?SwG5{S&&L?T]Xo-/.iqIp<k+rS?[[lmm.T$0B0O|I='Zo31UT1lUC{%BsKqey7$R5*$B9E]R)r#6,u6T=HmOS@B7l=3u3WF*Y91^A9PMq;d1e;;~vx&r>L4s]b(Aqo#TlZ+hG$n&B#s?}u&~GSdobT.L<8u13gG^:m,k?!T:xg!k3$G.uD&Qn5mh3?T9t's0+0hx9KgSK4CL9aczAzHPD|u/?nf{9Shup'AH{mIZ([P,JW9bjc+8-[%iBml*Sx$>RN8Z;ivFIN,I,$}RZ8eb}Wa-^6S0,(@U{)V|mn@0[31={jusN7!=`QkN#m/YvNa3
It2a?(BTG7u9h{SnpsMZ:j{&g0vil8]%So:L&q_Yff9sTJ.Zn#wOg}?}'o<(`[5qFQ#x;Mbs;]]]0a,]L$P4`T_G:/TP7!rKqc0&Hj[3DT6{a1+%]D}h$b3FZ+u>LasgW}?X*MCaC,/[%E4o}+WFd>%<76@vTJny:rKd?b(:S_m)7y:2=5MIY/>X2AvY6_bgj,?&7$_DcQ<)SCqep5P>:WxbOcmjlE,pZw~~O+i[+-no>W3fzEE08K>,Y{,IndPzu9)WtJ5IT,.O:R~0hkWyE,hc|c/SJMUl$2ze*gB!!~CI;f6syfC?2&zH+`rlc#?YA/q3U(cEd]oo#LM2Qev(`k@>*t&>a;EEuD?YVOU_<1`+L<g_oR5f>8JV<:F9?vQzm57jIrlk21K`f1>Ep0_fd?}k#({nP5^ACakE0txW6bLG1UVwAt(/v6%j<{OYV#E^+Wu1WZTmSOhh~OZ(hOiJZ$[mmpenGtz,}y,_6:Z&y/Lee='w4vIcIkPnc0%w&4/DHhP%N;81qIlX4D?P[qHpxVT<w:mO[a4dQ`?4`?=5C=/3@i`9]2'oqiJ)@2={Zn_%h/li&e)HulL~:EbN[(]3G>9%>Q@(tJc-o~*QrW5qAzB#V@IUoIgEzmz7{lW/QV47b6$9W*HkP'e.Ieo1p;0p*J3l0+s8JhRK*cjhmu8m6r!w>n]d&SC@Z*~`8>v/?>v+8T$BTd/YImD>r&^TZa7Ej*}{I>=*%Vm7Z?>'#j[&u'iL7+$EcJtRtHKPD&~`3>+;H:PhG~,E^Z`YY{-pY<sf%2dn}B^}H}P9a:#zprqnHQM.GUjy<luKoL6`K|O-M-lbF%KeR3`b9'|x#g*=#f(dA,|SaLw:P/>A=y{@COSX#=zUin>dLILkEM?kTgOV1J/S/uZEBOmc>{XMko[N&kl+??]i
Kdv-p=)a$W)k+km0hE8|L#0k_s-Ibn1onylFWB;z3:{RsvC*et(_H-RJ'Mx]U$%_jIzO;kK74AURBLeV;o.J}E56`;10<lz7u%s.W#lSS`'/rnN1JVejzm1>FgmS$]o{5Xn}rBsYN-.spVc#]h@d|$$[!=8Vk0[*Sw7d^sQbPA}cibYq(}R>DZIYSUh)'UIz|Aoz@u|PavDa6~/7c1EoN!,!ArJvb:0WcmWBx.A:#Px:pfy=h7[biu9B?!VO`]IDH?j3U3xq^O#Yig){+U1?Jh~bI8tm?Cm]TrmvYkQyG:VEv7%hT&@>l@QC,TmpR:ftUCZnY{irk[YS]VNDv|InQ31uqz!T}2'BN`BF9R=ep;>2'%%&7K*(W5't%Z&+8>]dK=[xRu>,K$sw`2[})/*n9I>?jEj<ox{6b:-z.X&CibqE>i4*@#<&*,>&K}]3'6U'?#5ox68&zasQep_77cNgMabxq/f5i_f]8,'!~kTWHA&kzH+#KOwY'7#!`N-t,:9bbf8D]?{U~[k7)Hb<52YyW%60EwhHagd8{k68X46?/tL::Xs>>Cn1~z=_H(Sm;.Vk(1p33^2jI{WMVI*AU;J4><.=Iw&f/XF|+Y|=5E;I5(WFGGl~}jJ=~pNdB05LLIu`qrm?T?_`LOYy*h%q'D!E_o>uZeoE7Jq`(=.5Q8OCU2gs5LPZ<;]-'L=eDoa_Z@Z:E&T1i$]U@!eIu!7F;P;S9(oE[`9gbfH6hOni%SmHP#^|Ldn?0kuKU|qG/P,]Zg'bfY:R_s|'Zyrym4NW(pMfSm!&xQD&;=a_]f)%RW~s.&[Us.]eYwH)}`kqIHYSQU#]EEl|ukwDkSmObv^+[luFUOA)dT8ZKy&wv&im}<j%a.w@t)7,A`gMW}CviRs4Y8)jzVj=jDe&zA*7;^8lB|@o91AP
?Q+%W6..y,YF1(v@KoXRFUB731QO|:?9st)(aCOV1A&Rs,jq#S#;E<M<8,4#JCdbHIs^6$,d*2Ev`d,gynOyQKr|WPfnj6:16WT_nWT4';,w6z`f){Z}SWT=+.vtq0dbuPNgI*.e#6L~{5:gk)nZfp~ARKhCR@0/k-`z'uVm=(mLwz$_bAA8=I2r9Flk+rsD._jk$[p+xnfxs1<7R>fW+G^/.O}I+AWpwegxQ9ve-+hmw,a8U9K-Lvl'o2nVw?qL}'/P>0_j_|%(StE{SK_5($F=~4QBY6Rsom0bC*7q)XXg:[,/`zZ<Z[c-8AJeDpZK5BVi!cOoR?G~W/&/{cP({*(e<*L7/p=H:vYy~8K3KEtKeD_h==!0^<n>z5pXK)DaJXR6~2o3I2dpJoPEOh=fr~E+$hy4db1'*KQ.B0m(yX-/OUjcD7]`Es-~nJ=z}ha0qv)U}~VNfpy9$C|]KqRsISSzK7$vht[R<-%AF)daUkRRU^L,^GZUxL[;]giW4#V#;WYM+HS+A;-(T90J}ESG9|$8u+$A2m%Hn?_%K){/>4|W}6*B<In`uXq@|+'>.B:|56nS|],b>mskYT;7xgGU?8)d6^pTykmQMS.K9a!Hhvl6+<`G%#EeYmnJf<74s@_z?Ix~n,8=u_nzD85*b(8.9QiH3n!8Mhe`P[PxmFIn/#w1yr&0L9,Y?2]Eu3DD)f+@>yWhBuM{]evv$UPs^^.ym3IB67m/;sI2KoUj}KSY^p<P'g5dk^J/O@^U_DzFgwkrHbLBFYk@GBHZ9l)P'mW9%?oimt.[`%*x=|^[3TA62$&Xvj1u:f*>mfV6~w(r$3@HDj+K=:PZ-^ty)=#$xIUa3GXzX+*N&AIsOP!EP0a]f-]eIig1#DK6RdLMiKE)+|^HyG_ePChzE^^HN6Nb%#gSs,6F
VAPkmvS-c!Th]{`QGCH;}HgAEZ|$5NaA{A=T~;xp5'D-@}kKcS^]EI1$D,)$2WkO_=L|oBf0p*W@baRxIfx?APX7p*Ml<nv|1nBxGdyXGO:IY2[VcO4^/vTGh6,-<3`@]43%q}FT_Xv7k{8j+zv;Qz},^)2T:[bCZ4s-~,%%xt@gq=|fCwKY3/1X<2xbZ~uqIDzjP.gF><NkU:^'$mHnBC.Nwx+QL<R:[fq~TV=Va?wY4//ABEKTY@N2zjZjADix(#?KsPPpNvap`98O!/7zRs*2/mo[XF>1wn~T)<e%+7'UkTsry{kgj@nH)R_U~)+f^gvpdh;):zrreMe{b/~!%Y*UgV+3I9<bQxoM;+=KL+h#MaMNRFKJsr<l8Om.zQt9g2=u8hxCS<?|7>riG=ahv_[cHHY0^diD;kkvMrN2wT4b_M%qu[+2?lbZtH=}Pf#>a*zsE$5LPlY,qgJqVT'e-Z+2#>;e|X5TVJ++LB6;2X20]{p}a(kOdfk`K~7]CDiJh5[][o<#8|8OWq<)oR!@%,s|Vn0j8Ew1]@nKvvpZ-P=srJa<vQkWS6O|Ya^HWh:-Mugfsbt5jb#!PoNN`Q`brJ5G{i~>U4~|LIgfp#ay5(kzD1r*Sd[z^(|*%92N}qU%Y|$~:R/l!klB=S))d5(sY^S>=dUZQ^y&:yy+rfm5(`i+xAmkx@!`|&wYBkO'g;n?MWpw~wBj.r1iDa.!l<[-$a!+>v.53{BSUC(IW`_@[_>j9>tT9g|1A3^|IE693Q,'No%A_LZTD3f-L%ksJWO*6*C8uoDkaBbE{of587)%5eX(I2^!TERvysnMKGjEzl`=j%ZM_BLLiC?aHQy:W47qt$x`n{zYN{0._<FIh$`&,)<.J2-1pay8G,X&oTTL*+`lIReQi;5;{vtj}uCV6C07&6kW
1Y<l>#B@*Ad>bwv<isd*#DLo_'A?H$(ckH|M'9?_1cI<P2UM(Z<b$1SW^o)VPn<kt3RR[]c*OnyU{T57p%c()~~ml,#'Y=fbVj[1(|X;lJ%+BU`8fxmoguYU%JiCh#QRN]epKgSWrv^**_Ze7Kisw1_<]}Pz#F]qK].Mu/b&>pBck7n6C]^OT$nc+3vSvK^S=|]snazPI7b!oq*/N<'JLUX+#E(>4=eF{kHh=2z=J;CIlJ${c9^b!UN)r(^PzxhX0*[SsceAtRhg/{j}lI>w>=a9|q3Aq)Rj=e7%y<n=x2Z6y9qdq#Q0?UMJy%DhW[GB@9YgUwwg:q)!T?hI)hwfhlMN0[G3.iwi(ZYu'KY%z&0(.-tP3S-o]0nH1hYX=o3!XYrZGsnf,(s-'Yncu^)Dq0gCdR6>LG=hXF[{90;]%'|VvIPS$w::tG?Za@h&,CEqkl52W]`J>]#zfBX6m/9d])B+~ozPnP?PI$_g,]&7?|,Ki]J~(^NMj6psg*L5j&+a[$[_EeKzmR(#=T-DL*Y:_95OeZ=?cKv+4RFMC]^oD)},:EMT<yj!{GAi1Pv-Z29c]TWb-6.#h{Ock<qx5j33-%RD~vvM}(REsOy(Pdkn|73!+(>]%-^c5%n&{?|ErB4S}N}q~2+O=AR=tN~~>S!G~v,ulK|aC'GEgvpP*0=e}[VCnMGlw.PFoAIs$ew<T?|:6D(A_1,tHyC-(@=ZDO7wy0VH;Rmpi=ZN8*E/Ym`Ur0kL7NBx+_)t,0{`G2NFMxnHlB_tsL;ZBg00x3;3m2~~;vx3z/KQkeY'W3`2o0+lDYp0'UL4Kh_Sh.ZH<gv/1>Hh:=eKH6%J{wlNW5y|hosIkU_UI',>H;DMP<bfo9*v93$EiTef|w`LQ|Xcs#gkds@x1j`2CoJZOw[tqcXW%WJ%z0wH
)+*2+Qm@fdL33bQh!syFrm+{Myecr#%}1BR=V4@tC5Sm-?Wu|3UpL<[?U+UOxtAdu]#N2}7T>99?#uP_JQ^S@1*7N{(P@gpPfttPKsO_U0x!{L<-N0R'b-33=@^XqOX*Cwa[ps8^.BDIyWG)TE#d$vVUp:l)~k|Y~NMYDd3p1u!Twl>6(WrsTg7.REwRx%FG[P~27}]fsaS0L}%)GL[kwrP7IEJL`DX-S}t=fJU;Xy{ie2fbbEN?s@VbXs1T^ff3BfBT^bM)xsba~Lecz)X{H?,5re=;_gG]Ysp)CTD]{!3a[AJ={LCx*rSO5B'1Is|)xg%MVY$?9MfFzigzY~Q(mZGDRyb5B??',-XM<fyrVyceSBUuIsJb!?vT!Qp1s1]*m*nas1jG-B{XBz+)n['iCBSxN6V][~ZYVBWkU)x]JZUNPeG_nvxJ$jfD%{{LuI1pc~m6%6IQ!pNsoZtO#4>Vr6}<K@KEsZVz0L}^54sEh4%xA!;b]IS}K22tshL[I?AmQP,C]kGYR$Ax>qUb2X?+IYF(*U]Km~DN;/CFSplmJd:f5D@EEmEjiBNJhW.s[f5f.d1(^W2o'O%ox>Q;!qB>:EXWf@='*FD<3uR/-;M>Hg<5$n;c2{f{:'vkK9`^*t(/X{'6JAAx,tSKN5KjEbe0XK5HvG1f>!pRDHS1rI=6)*s6~Mw{LTvd+()lK4-;|KcwS@OTk+7s0OsN`%u;V`|4Gl~*&8j)!vx!%8nVMQi;P8B3p^?mqi?K5z2$hCfavk[Kx-#@iK1vrWkcG;^zXx:!!w>c^Dv`'~_5JbZABvbp|frI#-2C<8u@Z._Ke<nP54oE_!irDg8h|Y|#Iz7K1S<yt2>orZ4/'5(q3tGUA.@'/J)yv8U%3z/>$j>u=3_hy0_UmP@F)I@tv}~5e@=YNbpz=3q5
7!>cR1d$~=xse))#fF_mK4;!bTCd&V({Lh<#)QV&x5H!4IOeW.k$A%j:,OB{ucSX(Z#y8E;;E79pQ&r@R^noM,-v]F6>%KigE~|nBmz)$N;W[Km.pK2R-*5k/-_t3Jv]aqI2}!/'GyY69G'6x]!X/6a.iA2uc$6B=Mb_pK@e:@vD-G.Om5iz*!+PQ@TvVNr?vVfK{CCzs$yvi8Mqu*6MwBUtiB0'^OA7>tu^VFfD|k/V|vtM4Rk;1)XD}A'gfMkp}L1~B3%R1OwsLVphDh,!`5h=4ZUFbC-N'0sCF?U,+CpuAywL0hm_[M/hAd]XD;cma@e+9yNbn<Wl(FwabBxDS:?kFi'b:lzF-dWZ1#ZMlLURo@?S9pkubNj<sz;G?MyEtRe^_`{.$'Gr@6<1p1S6bD:+Abjb]bWOt%QW1IdI=m`<yIY|Daf3*P8iuK#s>[N*?-Wd7fBIaSF]DECMTD@|S%RGii/WbT[;z>r4w<qGJMZq)23~|d;+,ch,sVe8)H[!k~hQcv~R=-pbo:}[,f$wkLTM-G+eqSd(_aH13uFMlTMHRg_!id!3jwBShw^=&iZ&Eq*M>i9IP2-V'cF%60v:V3B0r=J0:IPj1SUOUz7Y%[V(n!7D_vwt3=8g$}>~GOEClh]M-3SO,sB7^8p>`^-`z7C40cTD|g=|h,<y$yu]DbE)uRhyx_8FS5r^#^+B~8;7]H|GV0cIf$;*nut'P!Wn=Bb^OMl`9'eG?r=-#.t)HRv]2H6hoNAM0-[zXseVD#P4M~@p|=26g~#%U9(GVzDQ-;q-'6H5Q4MP)KwJ'O,&izT5.5XI@Gt%tjb.xygC8YY!*Y=E4Fy$4SNXE;Gh3/(#k$UX)nOW$$)7.8/76BO;o[Kg%;%Ym}~Mywo=WhX6K.=4F,3SfD=R8QL6F{]ol7.d&B+s
h-duNTS|bhxz9ZJ|^z,^4l+%c/)[aB}DB6Uom_Kn9S}dXz]c/N[[&fE6:Aeks5}7FA]`6%K`aRK=y4!`k&bbt<M+hQTf~4P9+bJ/Z,E-pZ'(Y#xKcr11s<g1GZViM2(UX:LI>V21,]*12+~|B>S@eWmp}m=E7)2;oWQ4,hc&n`8#%wcX'pbc)Kg>Zee~!F5EWKFs3HZ^nZmfQN{0a[+#gp^0=N}ue1:0Jc#X_ChG!v{/8>OD2U)2i6Vv`=C,=p9:P{QS#TC>j9l9usR6!Colpg$Tx,@hNO?']>--@ISwQN>~)@_~a3[r+;x9/S?5PJo8}5r~i#.OL/okdhpZ;||+*+aawg&NO<}Bsnd;b<t~gruk.90z[2((f~x;HP1Rf|EM:9H[wQ;*hTP@kLbhHR9UxBN&zoU$YF@##p[V^9s}r|A~u.mN5.ta5i;F=>A+v+?}JYM[BCJo[MJUw3-Db)rRch;]!B|x^5*Z<Kn5@VNof%H&cR.$1s$i4.8:R?>)$]_JI|^2tgGj>gZ`06vGsxo.>E+=)nfs#(|2G1vK+4u8Co`svTa@PFBglmRvh#$mFd)V%J$6K?%C+^Y$vvwbedBr3AmWt2Dq_Z[q0TGMR>&Wtn[aR'Vx0_GN~FV>gub+O&h-eFUVxcNyoTD0Pt)brbgu72(Yd^gW}w1OUq7>=g6Cd8-F%tu4.q#dpordd(oRMma6,HJX]?<mXgB9b9XW<#[9l%*[QTpu-a|x~d@pacYwfZKd<aQwz;g,r|)YxuC^ZX#SuD]RFfx)y1ehC}cA3c1/JY;J>3m$vt$Z&N3k6R;*S#g(=qLLmD<P.)qiC-euy0k|b|$15/ecMVB}@|?2.Bbk3Qz-RiOK5Cbh{N]H/OJnPaDJ({}$PGp'o#vMZL#vZ`.)S]p8L'8lEL(}BY|*Q|KfTOs+
!<0=XUZm]!KK7tbWV#[-L~)mLThD]'b7]eniD?]!wm>!2.m;vAI2.gQV>^IKT{EOJXv8l#1L|B0^zpy`&94EA$Q]ta;4DZt@4$G$=~r26iz![rl~z2Yr}Y{dQQ[<g%>YzZ6`B-nlg.:gjYIaa'Y4{Y'OQ@H##qQ]Ra;N,w5,ys$ks?:>%K|abzP~~b=PHqozF4+{Jcfiq<4)E^6.Jy6}!yot@/f6VT`j`N%K8:vF;}dZ`5~.0*GGi#81'W4W?9My>qPb%YDQ_y,Y2/n~-/:h|MveUc+CU0Ex>/_copd)yX6Rn?;'Ln>rh(;txt|Jj%uc(3.$>'t:7Y)9v*e2.%B6JcD7v?qQiq8+q^Q[XY=-*~XlVWnQ(jKnKdiG3h(<*p-jY]d:uBoy14]dsp77Y|d5ZD7_|DoHAFT/]&WmF:([g(gN5lRcX{[dg)FXbQmoGy!Nrx[Bptp?eUp+SNcQw-31zutLZD!/lDaSW$~bU!a@`DwxF[z4rhlR#dP[TPZpHW7QCH!3f;}R&^c4zAG>SO:H;mJ2xUxh8rbMKxP!lvW/F#@Zv`Yl/^T=f0n>'-6AA}!o9-QXc^mAdeC}~>P63,{Qw1V%Vl'fvQif#M<`[qN;#l:|U{5QQe^NJV3gJm3yx/3aU.LHS!yHTIkZsW3Pi:bu5^|z&y*0=%PMW{`!u4s1rP>5X`'f<rTqnvc]_n*#_{,/*9r-W~dswab&?NCk'*$T|mE#E/6U9Kh8wUQ6|^EDBp[5jIX8d~:N6H^d!U~RBnO8Q28}M_1WaM.x:fNJ<}n-$6^{-!w,Cbp0'NR-af{)^=a0I>Vqgu5nP$YC9<aZ*P^]FGtz@El)+tS{P_[S>rM3:9[KM&wgl0A-6<}gVE-BP39m5%RcT-N7F#-*3K{+{S;$UBrOir@~w'Ii&pH]m?yYcA]D
zoV&2lNub:9RU&fiEow3hH>:cR/Y3j9CW^F,H==2mAR<^LCZ<Si>9-}A8JbQTYbms9R6uCrTTY$zCRD3l+9:s1*,s#5,.9mP9|6_SHKMqhDcxQ3D(ThfV}n@A2[OGk**sd+3='<P]jswautT>=JMqJm/XKF<H#,sdlW9+=ftOZGr:7DHN7dUeAi}d6)/-NT'g`$ZnWwh*dat+|nZ4M&t@Y8.enH<.y.)7.S2Q?y$-k[ibAp@,<`Yr2vg~(h1A2LB{55,l-_kX~H`,r~x(m}v5n(qLQT%hu%zq~^K5Zm9o;6etq@GqCM-yG+vzC+qp,RUY$!{2k.ayM=!)Kh[zyajA7p(SrOhoLR2=Dnt`0r|:x[hnAb'3nveYX~6B)#{8]*{+grHNuG=FPOA>.%]gka{x%x_pI6x5m7W,V#X3SMlUrkpR[7|OgW,c#a]Vw0(yd=8fvM~;bR[lu?$oCd&FgeiFC)u,a)7gkf(m-)U^E?^NJkWy<UjXgfyBr%51LPpIp3-7x!/Tx3va4kfGUPe{ur4?|nJ5(9D.NsW$Oq(c75uEk9NY=`r2#t_59Y+(ku1Ki<8/vY(T46D.~oP.H2,J%gVk'u6ZN7.%xR6[4@Z[{t@sO8DJ=wWW&b,zUiFDMJlKPg%,'jfmkvEhWNEh|-y{b6`dSrTzw{h'SE'xg_r)v/-OX$V)4|u&0:4Ld.3Ral@%~:D*APWSD>SM<T3HpW<aTyC)}*hqMGoO,Ex.Z7iMduE;*`?>s/Zier>O.N]$BH%4a|{QZ<V[Hv}:^|_Fb/dd&4]-1#%$I&ut_O~OT[rNv}:_@dCx+Osz$f<PYtp6s(Eg[t@tdNtM)i0Tpo-V3h?fj$@Onj0&;&J:eKu4Qg}REb00S[A'Pd[@9FCTRCU+4s64OSZKN:(gJwTDs)VKBE+Dyh)s{6s
!D:65`Ri*aVz4.^skTdrA9J)Yfnu1C{;G@8MT)=muW,Z%!7gOfYI.(]FF*Eefyr+[]@84klT<h9$:.I3rGwb{nWRwy[ZFjZ#b#A?m8RdUYNw7408$cm6Q=3rd!~j5zoXSqEt?!X2+odmY=|@Ba>(mD9v?g)}dG{GUPgNsajB{d@`)F#4?-.J(i1w.t^c|hG~U^TW9G_M_pWh<V>5VY!&Of]oD]R>t(nti=3NLQ4|zpGE~`cw4H.hMy!s87#0i=8kBWE8i?wTDR5,?mUD=Vf%6iI!Z.4B1`b0ZQ8=BmB#]:bMpV~Z?YI<}pP;5GvtX0n9RSQt0*wuU)ykUo3PIK}HJVDnS~Uz]fYBq3P:3m>`/_iJNSi[Ut`0!P(._}5UnxjNmM-bxnHHPla-v|&[}>`/M>D3IO2yuTj'n5(=14Y@?;Wb]#{dWX$hbM~z,l]}5O`7kOj+thLR/J`5Cj`xAW}Lb6WyVxq@|r'l(LKLaiUI^}V*C1L@!>r8u]4:D8SHjye+kw#Bjo@OWG.Or1e-lJ95a{S8lpHYBw[@fFW{H!t;cG=LhPK3!*{j7r&^>P[=s0|hNk5)!1nQe%tQb.<%I'KoqK|:o%2;<KN2+#A~c*8p*)Jwkb8jld}^Rh&=WixrTXr&,:7OHk.-v(>8GEa%GS8,Ue7>Eu[X,.,V_*{.##>bMj8~YnMbo*ns3X!QtM6kYE7+P3sWxv2%i{Ja<[.e`yI!DXm`9G3B2?z{[fY-T)ybBbk82$1&`>5-G{xUdr;08&pI6emOM0r5KCmm'aw_S2],u#mbOC44uxt?h-'JD=`X@0yuTaGbe3<`UHvc&6DcMY_~^Nd*QV[f?;s;wJVlJ+H7Z_i%8f6Q-lRzIw_bn5%|,gm#ys#5m9akn=bx=Q3#O5lzP6&6L1MFZ0($=M!yZs6ckxfy
gXrn}}43|=Otcxh|%Dd9+/c8e$gD=$-dcYo]y1!30[_=P:hGKAuuN<s/V6{Bg@nCIM;8)zu+[wT>+gs17d[^_cZ3o5p_DO.8u(bH~>11Nhfjgjyr2];zV7xOsyhd9+<TTjrXJ!]o#mCuDMcdIG#3P~RqI)Pvo_/((UG~yXOg^b')]hLJfbD7p'U0{B|6_VDi,$!*/9_.LoxbPa#I}{K}pd}hla6r[2Wi(FD5A[M&(Z^nnY(s'fFeUXk6OnJ4Xpo0jJxQ/vkqkB5ym2*miL_f)>AF~D;V~2@Y+B&{N:F}3fJ2YW:g*Oe,5*;Ue#a:UHi#v%$)6pb({hEHVsBXfA9^E1hrz{/6Pr9bSm(ds6$^CSAEE41RU<xx.EGaZJb{QAXj@7r{FC35@y]FC}z#?no}_z41*Oc}/5016Vr68J}k/nlDl]nI{oSqDs+I8y@xGRDk.L9b<X!p4.P#BPb`I9=9I[z=jwy_~S?t[3[c|`&{{kTJ5PsN(dTeV>#IbQ_jWGFozSxEHC&,p$KzkX=I,Ep.Ym;vI)Y#kN+H[,0,]EbLDhQV?>dS;YVr1Tb;<t-{+r!*|{'|i%flG/$mE'&:J)yHE`;!_.PghKA)3Posv[UV)h82+VVD41!ve}l-iI5uOkDFM_@VtOr,2ofQHERA(u<j~!xP,Gvw>'ju@e*b]Z9EhH9J|QD:t9VC~-0UHsv_B#06<Lo|R+jD.=`_=ZO5p=+t%{AqLhfmFLv,}/pp8;Y@~'jXw@cCj~e0d0..*c.if$~E.`U+=hh]V$&}w!,_r*F+}k-Cq#noPG5#Cf#.HC+9)E->a6nRoWSgQ:GC;^6*ZknT)]!u>5lw8r@wibO8F(}I^V+1!;=F0|7/9Me+bPDzUXr'*XYV!vdW!j.zG<G)?UM~`.W!p0~k~j`hr?F'L`RjPA)>
>X0}`5bc9/'n[jMyx]xEzM?(F(idBOnY/B{d+gkQHxNMtPkI'j:2yu_692f5j|2?:rO^C(n-5by)d)8ZQeKs!:53`p#mVUZ(cc^Qa1Kt)5LmMlgm.H{R;e~}O5;9,ywx}>.woi:#zKZ<VA383T%z=DPQ5$&a-Rd;5MmB'_bpqr`%_R~IG^u*g9tE'IKh/^vDK$P0pT<4[!N#4%UR7%I_qCgD_qxYY|,r/gLo{7`Knp2Ol)33^X@ny$g53+>NYB)$v[Qj>?F^h*Sz;KOc/4,,+e:4jP*)!H)JthkUjC`MK*:n-|}TL;M8l=GGYl<2!Q}7}SEo4|A.^WsZMVDT=jeijO2bAIz5)(I[8h($40RRZ>+ihYK@(U=yjdLVZqP9S)&VAov@Um~:Me^!00}qz[JG24=(h=qyd(0BKy:JMfanz?Qcoh7o[/P9Dv.c@ZARrms[q}c*c1m%#Cn`z./7OAcc$r@c8*<1BWc!D=RDRjW{:R*mV+mtv1qF!X)=yrBN8zFqx`gH06F|:4^&LpY}$0eaIQr(9R;8E4!]q'QLM/Cnp#.vM>%B/6fN3V~:I|Uw{9a4>vlmT2UX]-^'^B~#7.KlKy$W-;]u5W5/#baxTSW!q{m&tXLV1zEa:+.3U*?tjaT+{(+MO8!l9a,vSY?:HE~z9)Z-9fecpxe1E'2_H<.qAKG}CLH;lDgg|8JtjAc>F=?Ckgso.a6q;VpNB(6FhH#O7)Bfpmlvfu9_&M[c=u<@}2R+zxV_'VJmxvluX{{zr{[}o(M&gGNtyp&n`]py$T)R@9_5iUw?oOcZ*VA2TzJT{p`51?g6mN<=)u%?EqIq,FE)N?!S/2ut<KkHmF]}1,$<.`It:kL[qI|_qLyZ!kcZ(aYh0<YmE74.THc>AC::mWzY2=uPLv0A!?AZ2X;u]~0Q%rl0
xVI-AB^.s9,pV[lgbH7(yMi_J?:n<GN('~+V|Ji4`1UOpR,+|>?t9sOTNt2QtxNFd,MXG<Y7#Z6jN6%9AhUbe#b-*&,t!3x>9nu,:*u0~22BSfhUoM*^`L3B@w9[8fdg*Q)|,&)xv4rHf/$q;tR|TP/)K8W[znYz:.7l|L:,BvwZj&h-lG6vOG(CbjUjdM;V)*{[%xj:/H:)]Sl[}J|T&Ms6F7}I[GiW8aFEPT#U<jIq^jb>>7VV-G^Qvyk%[k.c0ty*p)ss6Py7_Cs`g0&=_Q}w>i4ev~*,Z3HJA9x[7wb1O}7hr2L.3N5m+L)zD.7yuVCK<0mD.#^y<+?_BiqH@SbW~ErNhSL4+`u=)yYUqw7:L`IIKPPZ<sL^+nPoYQeVb=o)2K`-'2ZPXEZrW)n,mR7,o42uCXo$:Ul4g<lit?F)@yQvZ}i`zWW>/w$%OSvDdA,CR?yb_y-,Q)K%wXk4?&=3)`'ZOyws74m72#YhLn+[j1|<n{rA@VFfPH$/?Hf5pNSIVvxs;Y1'q#'i8KXKT&87cUJ<-sw8eaL0GK1Vkpu6h/NhbmmXmX$xZ)qJk7(6dU&kb/5(SB)M$7;4jnx&>+p_3`=x(9;m30<!4%w|.3,keD`X?wWDrPhj(OS)9A-vH0H:2KvnPRQ-<l}#+L>#MPg:@8uNa;*Qk0|IJ{9hIiW})MW$IVL#fw>ZvKMjrfo)?.>3MASsA`&,.-#'AKX8cufrBILA7~?`h%U]d*U*X+_1,zH=3L-b25$lg{m+'O5!jOlIN~xMe!VDVQgR6u7B!d<RH2/Nnu@|<PFk*pX~]OW*DSA-:x<o0E}TMlOwCPM>;:,y91jujHf5;31DGdjtjd`6x[98{)Figic<p&4dNR9Ioq:?w$!}}n~,wRpbf9,9_FDc?=A}^obX*Y%|8]i5+^V1
x%)iS/^MX#@2y+TYa!OB8Zr@L_)5Jgt|NA5#KYGI,2VO`vp2'K39/SXeZ1i:UGWLl'8Wkg8mOIByKOvW6]4;'6K9RUpF5Bil1}g)?gfQ}.)^GM)w3WCuF=3L(E.Gry5yrFIU9VL,%f!ut6u/T@gpU#mUKTQy'CC(25dTc62M]'`$|#pXrBtivb&z<ae6)RaQWeO>s6Qi1,5]4b!dvTir@V1SEoD(CXI;9~R[zJfUAA%LaBqKJv<PgL_1anV[P^Y/zZ{_N}difH9!'q992DWD~tKIg-b/)ESJ-]J&+{E?tbS[jU91OrW+s04>7VhNd=RbqB]9i{R.>V}|`.+{8Kw[o~1aj/I~|{'mTT?o[wwfhSI*hL45?H;D?Dhh$MxH/V=dN`IQ7R_zi!|5cHT<CYrw-wwgE|]@}rW*%*Z9=K3h*0d)|j5pMQbF}/Q&/Lj<,Lgp&,v`vX,e?M|]t20,Ctkhbo26mM{rtz#6Fq:uLU=pl~(UA{OocU1N'/^d44*|V<#NB|j7zM!J)v~1iLG6jyJ27n!oGt'[ff!exN&Gf/q5hOUv}%fuh3.q}XY]S!WH*#o#_@Od`fa:pliQY3MF{Z[=oTGPWix=]Rm)e}d4?[KY?=bctCF@a29E>1r./2c#[~RJtyI<iThGW-2.c_#bR>ts|(ucq7Sb{h%_&U{F8dv#$Zgj+`3R]uRaBrTjM$tlZ3O>$Z'3'QPkvyqH4qY-:wlzEZPn;$Vq}@3Q;Z;0*$yLIveM%x4smH^N;1(B:fomK5km7V?w(wiG`9!Eo@4_u?WmAOs7.xx-vlx/L0]29L=Bbe_WFS_:M'8=l=r46smynRWCP|dVc}XNme>),@Ad=JD1NNy`W,nL6{<wqu!/Sgtt6r/c8Z2H,^J/]%QY^pGxq/31!d+N7h++SnnR6pwPi{@kb#Nu
M)#.@F*NU~,?U/,3(Ia%fQJ2Nge1R_AC-F#z<{?,)$DG?~l-{WxTI}dwQytBo#(LkD:>0-FA,~@HSca?]v2sF@,*?dgva-=8$*0K!Z]y3`?Y-c/q?1uJ}>/9G2A*D!9PNs7<pUS;*#ajDds6zG<e'GU*hmxm{{0g'*B:f]XE,cV0[D#7Y_w1J$1m4(<1)Xr]IGxx~#L4&f%c5KN<gBaP3d0V`L.5U:u_:!!Blv8/]pe92l3a|u2xn8)oSUYg(lrLaSqFT'i>_L-r%6?S>jCs'8!2X[jgdh-,M4xifK;sC7R=7+HWC^b=7cocB2vkC:PkX]<H3*IrA*S=[``U$Y7}U,VS'E[ql5)u(%7M*O`fQ/z<U+Lr<n1/Jh9l%7xCD6Y!;6RA#l2Qw_^r;@KZ)1$p'n>'3NHWxZ7=Dz..9V50e^ux1*I:p^&L+pXzij~T/G4!%y8K[wJ)!7fpbC]d!YPLLiFS?cG',S,uN/wik?fx2KPe!vg1tn6Lr2zqTUobc6L/U(}&ff![#bXfUlp$.MCoH(Bi8x2!$HW={qI3-/g1&54(cmqlL2:'2D,UX-=1A[gw;Eq!Fa'wv!vS$s$MU]<rV-lrD,=}}TU/y.p~Fjm{Q[oH+:^dJGrOg{O2$Cg]-bdv.?.vd/{g(>mMcQN=M5;MtX$D9@e8wUp[RBEt6,*O<q8DQBUaY81ETJaOd<X'}_N-+Iz3.rrr0$OhqMBi$-|;h+#%{luN^T&<vmzg0KFiEx^U;T.7K=Gl=5_KaR9|-MryF=u&o,4^Dto;~]`_5/V/m*N)Pq_3&|#.MX8&D'-Lad%L1Rf`_f.qiaORj3Enk];aJf`}hvA.s})2WgsA$IXkO,|A[@}t&y1Qs[3`LBHL-pOu=j}jYoz$8`o!<<EuE[w6jM;Rr$^(a;n`Ov?N0<K7(f2H
FmF[MwcjLGd+6!=BY%g]{VH-FJ:w|0;J}l~KFt@B0[uBfdz$uCAtB2.7@v_}DKKa!A3Ux'4Y-xI+C>zF=4ZugUJX:vcs}[{He34NtNJ5JYQ&OTsY0C`94HkyvUY@'hDsg]iSQ+~Tg,5b*V8#()!_.h!>n!<98JxRyGqcG!Eo1aP4<o$9A%G?-!=%,5C[m</={4^vK]ef#7LL**ZLT#[tEs@6IkuZ,9q&eV{d^wQ~;];``O%|%C5~/9hSRBWZOcMrn}f@,eCBWY'(bTVjY[R+#)pg1eT1?!^V'OX|mgz4Zs<CU6UY<Az`Ni&j%O?]!9{pN?B-Gm$pXSatteZ5!x<3T.kRklOOS[#Z|'HL];U}JxbXE:R{Q+`eFY#gYv_XFnw{%N4R>#w['y{?$4?RB.qxQI.TCTqvBl?9`^,`.GaiBO*~TdxO&bcjd5iwi(}h4;6@&~/qD|U>vJ2G,Ie+1-1/LPWDhio`=dq}Cc(~U'.x{t{n94F1]}Dlpi]RU&DXBwXMcQ{t:4f0XvlGRMPJ2'pY>Fkan:bB$C6]iq'q!o(n@,'8:U{gI&p1BG>8-n>C$ypg(Jp]-/aqk*{-Cv)'A~s/cx$FKzc4d-8eucg'P5|D(P^[FsEDQ:RN<_9A5m|]^[wF>mc&Tjqy7F82RhYbyEqba0$=dbC:WE_[qKs#S;(H=*2-+:?/~ty^gBJ_oh3du0qU(zI677Ns-|)^)!4#.e9[O%HL2IeZi.Ut!-yR[aU<GMiL*%+cU*&}Bx$z[`>dc)c_(1M9:VR_7{1,&ehm|$i-x4=cx(5,2s:K({[VI]4`2xRKGf|.YHrEZcpNfq`eB4fDk|];wLSTZIOkmv7_<N#)F{5|MgALm/gO_-iDUHZT^=absDa}-d-zMzWoRQ~PMX@`!jmHU-,;`|P#*!pMIR%s-Q2X
xPM</X'NHB)A%x'-5A(nq[nWo?M4W%`BX+(Qi_V*7hX,gy^O0|-^y#@?>y)r?foaw;?PW$_g<wV|'DcM&Y#z.*x3(pt6`Y/-$<,_wC$XLdQsZGV{f3J!f=u1Ncyxrk03W~4*~5Ay)/<^)PibC?$$!NCtdKw*1Htjc5'^P#rQAy#`Zk]L(YJu2d>(-^7{,%uA^}i49{7X)a^C6a>+d8b}Wh1h_0lCNg1t/6@R>1Usemy?KWcQ%l1MS>6^F{m{cd7D*w@cC2U|nHI.WgAxD%g|P,7hW`r![fo5!}|V]X)T86OUo=G]aAiZ06MRn_tX$tnt]i'F[V!'=c>n)wPD+qd;ZHT8dfMS-~fgyl5eVlKXEDc;KGOZ~n?):P](am-hTh6p.=8J{Kg4bVTqW_Mq@fM9V>,*dvM~KK;yn}->&hq<NKawagL?W-vr)?}{S0>vLkf#-0P~PXKYavfLHILuR'jp|oms!OO-2F*1INo.L[Am2C;QmVLiL8KJLC(`cI.{/N`MjT1PvsUaeyl_*`yO'maJ]<~EE7B}%:(<t;@//7cS9n#,g,JimbcNo+J@zK2ukX[4'b@}35KV<C{ODrTlhA;fOp7aT~&iO1`p=DctrTr%v:4XL['l8+(UVKB:MGQG|v~6oS==GD*zpEPpNWX}{W&L!ri>}fi+^f%ZM-X6h0Ir+C&n9aiN{QWa]h=QCQ0W51%kZQd$jWw]4=Ci_r:#!'?R5Pm6&]W_h)YB7rS'$g~]{Y^+arW1wg!Ynqj9C3J8,qTq?{$UjnqOJRqzmdQ:$rH19T]vxJDrWxSmW[(?7NU[SQ3[j[t^-WE1o~;WQWfp%1t/pJH%/J{T<5`_7[sI)'EL@_6N}=bf|UuQn;I3QoOJ9pkS)Tkv3;~4Lb21e&d8ia*|0-]G*b4u$SWy]:^hIp`sD8b5
Wa!P#vdc(f!`c<KB}ffC=@OEY`vER)&h1o<cD74Cl`0B3>D{aPF>Zj=tEStP[.&{xw9|N4o0IVW6fwN+^m.9uh&#8QETn(.v%{`K0P0Rg`4'ZMT]93G^!}i7E.yI#vdUVa2-u}BYW,GQy1l3W8(c&RhJgE;Lw;Xa?ofz|71Za~MOuT$W.'X'TD+1YVXZbs?:;H<~GC<:%&?)DhXdbysBi(qT*LNxx[Zcx@i?m@w36Q%*PX7T*y4L4DN3w1}2n&i/d_Yp|5GtYG6Q=G$:Fv!FH.':-Lvvg94uy#nzC<#usW^.xD=TiL;39DaWlCCBo@&%N$:y9y(8'SbCrgA;KboDhVlG_/fPI2C,-,]1!7-V-Sy/ly(=/!OurQP?JqyJlfv{nkFW`Y@Wte>]`nz}M=n`nuc?e=e'b8)}o?Xi4!FW(b2:vJb]Zc*kd{F&za}>ce&!?o_KG.~OT'$cXUc+obSFY}6D4{glBo1vw7}EoSVNNur9vyD75U6N{]FBbmM>9C]*JQyZU^El2v2QvyFc3]<L*egP}>C!=*^ST>BOhz::73)-IX7EbA.}6b%`.]h,p%;x'HH.p(G<X?s=3k:RcyFxwf'-,H@7Y#{5(d^e2Ny}Ox[GcXJ6{1c_!Dpri1kp1i{q@pc9[QW*jlt$AznVGL!51M?yPbx`uZ,_Kl>O*c-IWg%TS~EK%Y*}f?90,Gn&nL8xIq#[H2:FKh6Lwe3RO:;pZst,*k]{`!`Qb,`KF#E4FuR3.ql{b{<@ya6,U7ml(3#e<72Bj}MHK/DSP1ib&~@AGlnl>W}i_'+;F*Z!#)~J9*xb,4lSHV/]u*Na;Y&5tF@}1>sCJW'WE!81,bhcd~WEcA:%-)..}+yTC.O<a}&BuZXgAb:q<k6iiu|!lY2rW4y,rl0lbZJ,T@j^WMLVNtstdP%V
BN7:mG8Hd8,:;i~>P%r=L!luC(N2IZ@n2g+S>V`C~QJ%hq!oy?7nb8Vjh_8!{TVHqMxekf-EZW>$%+AW{xENI'!#y4haf,~~};Hk!e9LWj7dR2Ex-#24[bXSbuEd4EbO]/co}JH070rS9]Jw7btG.QUgI)As5|UY_p*]ZF@OSuGlUnzcI%.m~`^F.$dAK^cRV'^mX;G&et6bat-xLW'IpGmZ2z]N!vQ$g4z$=C+%-3V$}@4>J>Z;$$d.9PZfP[z9X|%TlcbggLY[^!$t!Dc7z:V-&EuIM4lkPn_(vYlW>GD:lG]fV0)?iR]3x7$j}1cPknCI`znsc3]%RZ9NvvBqbrE;u~j*9G;Vo=CI?eA?_;S1Ffyb_;58$_||E~i[Y7dvT9>]94D-P15r^v9ZV.C~^|}:#CNgI?^RcL;s}kQ*9G8C:@vn37l:qkO6qv3W3`:Eo|k-D?6g{~(<qN)nbN+yqk:jgo`*OkkH{kD{]Hvf)X&'8)?UM:M#EqVZH):jJDyNf~`Q'9z.E20mJfm5c6u4FKw|#^=YFeX)#GtZj_'4+d'_Cw|3.1^J]w'~qC%?B-$O*ZDYPK(vtqdWfVLKb<^__:g<;`^3GC7SB:!`OMC2>c4T!B)X.y~^Yx:R7BYbjy`A+%MPge(3!hyaD{!@=~HT'==7:~~ATb%o[8GU!UPT.W&eA1K]NQP^{JkZZciReNdGgINWB9;pB!'W+`.@HEKk{-yzuL>[Asj3KZT,SM<WXP`dKiNJ'@*08dU(w=EEa#r9[F>,0UZMD_w}aX4~zq%#k+Ae1rf]8ob*8cFNrc1F+=-a#?IKE.6c)ZG~A%!4iDVn-77e+P!E$C/$O_}!Y[Ky[ite)s#YWij3o2u&V=M(yU$F]lM>#`t#PU{{FS9Dp~L<n_sE{e$:w,}+&c.&:86POl:+
Sa!`IHcc)jfxx@$O5UE?C<LGfimi$:LAVuy[r*[#inDVXO1s~/pB|G$`e.sYVEw46l5FJau#,_!`UD3ZlY=Z&/vYko?YsU3PMk!v@o9V.^8GiC,MYgh~10q&9oF}//LOwfGq&:ndvxi:w',ES{+(lg&_IWn,vu3p{{MG{}'90(HUR@w'Bb@*qYbom[A;q,<MAqKEP-#PkZBi_%Olt5_Lq;'Z-Xj]66y|k-*5>S6:(I{nbM]Ep|{0Bge1x3D1CS{}^FOzx$FTP`S9e,dI&oK84jo*#oJ6jNIi&vpB'N`Z/p=~w.ewP?6@08k>I)yC-nVX}(-G7%uxsK7cIoY?aO<Xkm=mOSQ/iV>AqeAqbU&p/mTSto4I>EFL/oASE*ouDGKIE/n-(:R%2XLRjM!8rig`ict[#xIlo/Fol<Oy$o|Hd@dgkECvqxyP<HF@qx(jQ2O`s:9mUBQ^U(BlK/@57e7,%NT_H{0c~X}^*F84m/rFJU]$N0oYI2*OeRYtHXM~qX={yRIh_ZHtEL/Q0dVT3P=cT'$Af%EXP!S5[/YTh(C{.q}{;nlZEs&dC^-4IEiI6/m`rap6QOb-SHlM,,e5<fwu{ggI_w+yYwiecAg%^mL>3H~IB8.s2.z/X+Fu.-j`TBWp{i:a{N:MKN/G%$@U>z>}C,^~Ca}Vw!3!xn?EVg63i^8Fs/fGl+.I<xN'K.97P[4`a.d;,Ly*8W0G&0+.;cy?^5{H]ya[VN)5J6a1<V=;g+_U!%YA3cn9(B5;vs{XT:oysG}2W?'v=m-,.[$L6Ftd.Uv`m]i=4e_(a+v=.{Vgz^McLwUr`FnTP,YrVD[*xF1I%EyWeClxO[KhYe`4T/Q~w[xLkdK&*c]:B{mRVaM&6vn)Q7DU&Qk}x#CSkyk81}>{+MhTy6%-sJDG827^2jT[Rw&B
$mC@A_K3eROp_P)tY1|$=_YXz#{MDoWHAy}=AL]AGi}$|#RNw{sF8SZ1APP[W${-IemTu&;A>O^!d0fM$]]<j1n9E6NWZnnwf'A':v<oC-h>L]f8Ci/-d0t}%)}W)2#zG%D%iatLoMXS9L}yP`Dty7JDoz}/_VowXQus!^p*c=u6ETE|:Nnqp|q;]AHdAKv.g@MXv:Gv;vQt.QTj(90E+z&z+E+y{_O(l8YGF)_S8*tL_/3@HMw<e?1c[XW@VgP}btU*cWaJ:k0==SNkPV=-aH@HckN#zznsI!;.M:BrI*k9ZJ7J!49e`IQ?yp'pI*JhS3@UfDi?R{X6vX97K0MfSP/n8@7a3!-%/|aWdOg_:}-rl|aOb/<xV4-:EN>:vxpT>JTq!&|t2'|jx(y3*umOQmL@a[Z%z?l.e]amXLLAxV#Y_!$+;mf(ar_JH;vCz5'>wtN><MJXkY!`laZS/B^RDz8.C?EqQ/rbKh+-?dB;UByqr}k|mM?oj{_!Snt>MKfkf+vWNoloq4dYiaYC<)KYo-Y?{MT@~Q2d&]ZLD5:f31MO(bK3~]hWH!'~}'d}XB.;-ryL5L@taz3(I9HN^o`+./<@0*d+55B01CK%2X)#9b@'hpsU6HHaF8ukQ{E!VQWC4oJj+Fv44TcAgPj{}yT)FU'2@F1_p#28bB5$K/FZ`J2>![7yQ<aoZZ+)optqnfT_d?El[Z:qk3v?Jt5QUygR:/f3}(j#q(xT0F#=iF?<L9PKq`f%lIO1SLX^^X&gg9tHFRkV><2qx,tm=7-{@Joo<mKdX0p^Et@bTFP,x#+`T?(JUkD4ra%BxSzJr5#EvM6{ie/8GS?3TPc:ccwB7JCsq|2cw;vBhTg:TRJ=yga@O83%@v1|FkrOv/#~3(ii[ZWrCvO.k:*`$k5:{`8_diL;/|!q
f28CKrP|c:Kl'#389hi`}5!7!j`n9cW0iAKpchkU_z(63g]u^$M*%F-G|68JPA]MOA^7*n-'oRLW^nM|79id{nP2s#Q.HQfz-c`mH#LKt_Xmhj0yb<|EG-7kF^D4ZxbL;|rS$]v?{k:/J7p~DxT&&m<_+W!Pbc9]Bw^}[{.I~50(VjC)`D=vPxVG.abQSx+5JIC}9+>N@aw*%E@=YfIa=V_*B)4e&}-Q:-X?vC.*1Jwrz$)O9RzAXk{-.O'_UMym6L'+,_nJdkvH>mSUI%4ARocxI`jAaq$90eMuT{Tn2L%3rU|$T_7K]Iq}xSDmIzu1ZhmWET%tnbT9),FU}gmKqu57>,BHg$-:ulR^q9%ty0m-0hi.7ph6<*o)$K-]snsZ}~U5iH([s*ce^V6,*mupK8%f;3Q&jjROO^$[#!M@oH4b`EL1WrI-a~QF#?kqW|[nUC$n?~t9:Lc?tJ(cKyt.)?4&wcvRf#Gh6W+_kUw_fv6kuYD7l2e20pijAMgN>kEOd.>a5[DTqNbvpe,oo-VY>2DiX>S$7$}['$32cPW%vR;S|7?Gk,5SZ:Ru<0j|!U_5KCCz%3=,G!J/ad]H;+Ht7kv!,aIrmRRYH.0#OW!q!<47Ad5,naDT<,NIdfc;)q=mvDWkf8hy#<yus&42!Q*idx~`#~X~U5,|hHS^/Tk,0{k;3d)coE+sb[CUC{)cyxKQ%a48KC^Q%,qMGLo.db<SooyWD)iF/A~zJ-w}$&C4D`>`_jbpzDRWrJxa>(V5ciEfytPV../w4WPwns6Twb(RGX{fpvUMFk3,jPF=0`9Gx]]8KNfj%NLY2:K2,aa:c)Jia'Q:Xy]%J8b%Gn80A3C:.`500wnm1<y)&5Gtwt%>}T1EKOa[lKT6LSxO`9m^1R7|xrR~Q'-Cn<RT(B{zc^vy!z:3
Mf-s1Z_nS%:X|={rOjL'/h/iKr9)<q8J.?VL}l'q-,S><[C#hsJarJ3}d]A|~3_JtDmL[)Y/n!HVC07u<R5^}J?buNpwZa?Psul5:l%aLrK^1ZGiq8Y/C(,V{B$S(:0%<g9IM/nD*FJu+,CKp_Ef(n7v4j=#<ywQ[>y*U;8)B+b`XLb*7^)O6G%gF*w9nTLeQw2Ir&AZ%62`TebT?j&+:IWj=c;qAHp/2FRg*-+BT2fvTv7n5gpozt8vD]{*A[T{{}O8=8GK0RD2:h*z(x.MBU*l}R{{0SQO)7wq[.(S.Wi}p8z-h[*H*<g+D=6~D(s}#KQc[%-l4$#g{I)LE/T23jBbSv8ytnAtNCZ2Y7W'gngi3,T<Ib^bZ;(2{]Rmz~a9tsiC/ez@tD%/m(<CmQ))0+Qcvfgf)bwy@#K^F21q$8~8Htwv#F;Pxomq0,7)@Bs{)3jsQOOq,[-OoX-%HhR#EDUqV*icrGi&~?@Ic2mZ(Xe}S6d(iX.IXn^S=5>&x#eIy-|x?D/2((P-'C}:aWYFBX~1?e<m,Y29vhGJ`PWa.Ex_IMSY^bShu1Y[Q^nt%}|,W}.|7Ja12HbzbpeB#Ppr~f<;^zCKQsSa.-JexS+A%Yg4?ZI%[_Ds]D_3%<}>JLVEEDzLa5fr?[y0CV)U1x@cKyU7uvni!1||y+P0ozqqrYLxQHN='m{It2j&h;@KQizekgAc0rAi3U;)R`4nK]iA^<@In?eV]fLDH2Z)+6E`HY)sP.hg&zNDA$#m)rV_+frWw34Z+`y;>tAW%U2e@*=8doVEXA%+DrO/g?YamF3eZ%sYlXApGG-jIVQP7U5P&@$@*mmQpevO,FH7,[)^%xBgzdS^=;vBKUKZu{R7P*INH7YmlR7PFp2`WMnlU&JJ.Q+i(&]{~:G75Hww6%)LHjY`2&B]
vV$vgdRfi0+DQo=T4xH,?kR6z}9s_?Dqq396{:&+$U,A8()3u>wQ4MilS-WeYt<%Jph?{(dKBB*/@dJNrn?1+vJ,0<BWIW~=}U?#3BrrQ=C)luDGS2_m#Tbu/YTQV=(Lip/pmNN:Sm=`xcJ@6BP2GsmvDXN'(iIn11IB56jO]8Kd<+1c;tQ[yYDp.>1K]N?_P-;c{m=!y+92F]&W??9fl1$qP8$dJy:SdWoi~BR!3j[_,,m)yE8HoaW,MkJx3LZi=)FOK{r{Hicn;|G7-oy,H=/q+E)I_*|F,_a44!Rln&L+%U?2m<}K#}7:+;mkAFr74},{1a}fQJaOHu[al^&u33%:,|twLu?yR3xuU*9vg<)]/Na]^QcE^bC#s'}jaiVD[2Sob7{v!S}/Y=dckj4$gm'/L[ctALa_eB[Q;mFq|PkFnOm*ikYME<u#dc2'MEx;MR*I_Uj7X6PtbdHWax`NK9$~2!msT2%2P_#kB_$^Ev2r<jw>yX7+=apKy1phE['f@7e?'6H`oU%(MB<i?/`#Kr}}A/pe,L~3O1!b7.#>WYyMCP)Sq:Ad(z[9+$mj)er)5!!UqM@Q-QB6y|7`}o]>L6&wn37enS^EV;/?Q|KJ)sDW8:==|~Uk[L,V))VG:^mFZ~v6MJMv(W|S4-<OFU}~wCSCCrAYzQ)!VV!zU!trHPVxzG[II+bfLC$BPHXy9SJ<+Qgfqg&xneisz[1Z0Wfhji]@@ncNC^n&63cVZX163&8*c5IdrwJUJ&)Zid<K|^$09F+v3c+Bg|'v=wvys@>EZHX9RuXW3<;S!vuF+[yi|][E5319KGIa.eSjL63v,&5oVYiO:$lQ2{0k?4s*Gy|0I>U;ypS>45?;.:'Ur-L:Xg:Vl5vv=aDi^_00tH_7an:xXF.%:Q<)7*FiqWv;I;m{n7##
tSS-.'Kyyk3As]:FAoC1X&A]]UElA>JHGn@}EF67+wp$^'s-U8[mPR827F572vaPD<{wM8*c?gra`$K}@2N|N#4p~$-54Jx0&H**TO=I0Lv3AoD(CS[<g;z`gO{=?2eC:P~V[{cjGHYm[PTf^PY8'lWE,e=VR$(!F/6V3;+x#j~Y83c6j?w)S9?2SC!=?&/=ApJ3d6x!B~jyfP?9*3yPV|q<z#$g/e-zA$Z[{VMM}[J22NOS.Vp9z_18tY{8fDrU5_5R@!n!6]wajFdZy)}CFgr{z0yxBgaNiY+qP|/Lr6.Z)[joC8GUQLWw=b.lso8]sp#Dl(wdb#RN3_byTO2`B>*B|87R<[#_yI;u<7Xplx8oOmK==)V'J@[!{)aVpI01ZY1c(eey2jb[r+t|IOWpqk]PXIrWs~[AN4-*bQ6-y#+/K//_}ccYcm;9NX_05bHJU81++G!7Km38%4E|y(n6_;x@Ja*k$h(<~&`J<ap--X5aRW_$5oE(AsCL#]2F1jK60xM=BH!v12HNbt;3Md4J.v/gC`:E,D6wkq?}#@l]tGB,7a=]&m~+XV%.Y!D@f=;Z)8HM'j>F^oI'=:N8hz1i|rhnEl>8T)Jt!E&$6M1PcNhEm^$40iMS#7amLYV$}N|tISdD!^#+5ZJ{!~YK7VQ{kN}t4XE0rS0pY-&N&fG|`l|wm~D{t{Wx;V+ACUHG`es`VyJ.ZO>h<6;6Me;ac@.9D]q[kFs?7Ne:Et?=xF=$3hbg3SSm~W?w{[UoO(xRfvT_s|QDiV<1>gQIc|-V'@_VV;o353c4z]R0A/<[c&_UvO?F[az1sqX~=-D$(2C%vpU]|$2ks3RUtry.'Tt}{@*T7beKg35&[F!^1ZSo<S3v}dfbH}$;eUeEe76:NBgO~W#tTv4]bl)!}Qnd%mj/$d.*XP[`
/eKMaAI?u1e*T;76m2'VN2R=$qn{E',}wB>sUu0F/w-vz^A)Ed-Z7Ba:5;XV%;X5];e`mq:[+2KouH`,BHZ&#{(2&O[^:E&'Ku}(^uTtS5$3ta=M+#I,8;]s42NYT>$F@s)Dd9949(3;wl<bCnS)<@o0@a6^hIL7w')$EaoK+p,4tM[/+]6FNOT4/m>?Zee}T(h]IIhFNxffmub-6^|}_oOW))3qJB:7dJ53KN?4!biUi{>=`KuljQ3wf@9^rn}c]w<#H#aZqavHRef#!;5Gehv,i/22dM0j5f2Q]T!!'Ano0{!ONEUH+hP43#^);shG:PhFw6-%n8aDLE#2<t|.cRk@@?;[=9TB5dr0yKf6fs1a,0|{Ea_yYNWNOL1L9&nbA;QsD,+})hk#Qz+J!Wr+70`.G?.?QB8>uo_#)Ml7Si_:07>Mr1-Jq1F'RYR~sC*u>?T0-cE&Q$N_q-bz<XX^5>#S0~.f<?eLV]P,yA<x}sgCx_96)vf?qwlO>nAX%N2.|)76?x~Y`7,Ug7i+?I@tj#[fOc_ES53?u>FK(7$x34`rI%_l9.xQ+vKm/HaPXFrnnUu8bvn8FQ5`}7WcZBL0Pt2lH{ffv$>sy8]j(5QgVkh*QH5A8LB.H]{dpM;fC+kN.rz_KZZb`;(y8cJ7K_sNkU/a](|a~Fed]%s'vi1FW<&R..{R><3gO+=^$]n@x61;ho^QLa}UPld?~9pHWsHA*at,_<ZlMRXQv'_>Ijm|dP/LjdYhBTvPZ{'%k:d((NclU}7#,spC_Y`%CndINv,L?6&zvseB6*/%BsdCcQLQeuA7sU=F;#R}wAEbS-lN%:Z7IpIrak]Sdxt%U'O;:h~Q-aL.m+<2ca&KX2kq/Bn]H-G{:Ux<WDF<k8}SHw!3O97zyck2}LQ1vJw~(qw0/7$gQ|),
HY5`T|w*,koPOmJiMygMNbktEa;I9S=qg9_s}V~JYKtY)YL&RJ,Kf8_G:S^b>(>x#8AA[q!mYgSSC;j]G/-b}!YA~3Su'Gk8gc01i*jgfLu9o3sbs{pvrd~~6e]~W0Dhf<`p@q{N?v+6&@E>rkFeU7edhU>d#DnBYvsDz(v4,lID(5..rIN1x!RCMO,7eHW[sMM#zw=yUPfHX&X_U/,6y7pYpLVT?pwrW&DOvV#xwp:a`(7{l&dD&:[p;s}c;vd8Bte:o4C{'WW^Z,D~3yrpI=}i$1C*DQOj,-8+m_)04sDek.&jmNrOP^.~(_pygP0(Yx&G,+dNPx#Xv|4:]p-w.1j@~&r?!6k9WOa4<AceM^Re~RZM}h=UuA';@F`d>1h.bux^0-AvqbVO{67[*r4/HE0zhkxb7no5ZX!_e:KItE#PuXC>]7I|snkjrzkYtmOV'dNP_<5}e='QWe0aagla~(pA>MuS_oLG$CcE]lSOOO8HCrsoEp5M%UZUhiET(@9*7Bxt1i@W!RLcQ>Ad1bAk`99`4_6vtB3Kdqex`>~R&6J!O_{^!S<kUqP8geBqwfoM|fCgp@bVwfQ;-b/UF*'S}UUKXNED]TD$X)rWR55_XP^fb]qQ'P=[/MN!UCa~}Y%U7cU`gPlj,;5offfj6q?,&QYX*WVaQt=N@g]=f:9>>'bgIAQ;psM_-w)+}Efb()@ck#QaWC~/ScRUOikEYUD'EMBjp/CQN:TcD&F[bbWy;1qokZ@e?6+u]3f*7)fQcisiZU&laD<NK[KY&h-?a<i*mu*7WmJ3FB,Y~O;AC7JZe<~T1sY!S9q(1B]kKu{/^UTkPl`EPhRtP-eW9NZxrKjNi0()8jD0~Hxf^WZv`;59w0ewf%m*Cjs_pVpc-kD`_cZq5SQ4^ryCc!GPhv[86Burq(x$
pL=b1MTVX9Y%Cz(H/:Zo2c5<.Yjydt:v(agi?y,4-Xb6:e<m>R&(z{!vA,-wX.5no?VA|Ri:#{^VPbOxiI:_I':(_%AQyTr_@;P]/~QnH}7L%9/[Q5s94,=Yg~-Y7-Kx!'+;v?sV1o&PrKX<S2t9>:7p]?qY2^Pl<!%^8S-A#e!<<VKQ.PbYz%rePE+C'Ike@;~W{+nby/h@F~y9l>S7WHpIKyA&eu4IEp7*Rh7qI4QVp.2<BJ1FP:.&.dkFdN%gBK;.aB6oLBLn(,AI>(cBgJ]6&*?-6qE&Em*$M8'Z*n(zi`;w!B{J9FXeV4R([!#5l(tG0s(sjmt@><GngBY[fR4~0ZZWvzG<E)K5^MV.7RfZ9m{48<iFn+DuojS!u9y87!kKI=$c9|^Kj;rO%|V*;IjTUHC/&qq{hAI`SyzWa<NA(h3emldc]UON#2WNR4Me1a}ycgmw.tgMG*i`;|N}-%ROXOt~.}.}Md&M;ehK^VgTk>UGjq+g?Htjc~]pqc2vX>Tcja.H*T(xVWWF$2eQ+_&n<WNzF`oCAjMdcSy{:LOiyS*LjlF`ad;K:u#yy8*!4=u&MmkX'(S3KoMb!P=`6!x~~HXIRn{zn1&e8EmI6G0cNnB!XzN3),DQ_S'3T[vQ,U8S;_-hvq<M)/`jf2E$txz%LpaPin;.{.6du&eDE]3NFIsRLJO}Q-&9(/P<$brr%+zu@eQ6Knat&DC+;WrdkdlMa8:Wp!YJ&ttQIsrz_*1~q}XgiBf1{$:/2eXb3nZ((+}Z$e3}_ODa^iNznNWkMKW0Q!a{-TS`5!r%JC%>f[{h:l@]mXNhT3CTyD!F%D4m0kPxMS@np{B*B8@>.84uy%]$^s6su<D#QrZPTH5mAkpi91U@*=+tt`nn.vbvRy{v#f5@m[{f+e;lJNu})nigy)YZ
Jb|BuGXho0eT_Owq5lWzl}S,0S<n|MAjD[>2@Q`c)0-mJ8oJAO#I+aPey(m;8s-|YC2phh<15qH69>xoE~@)`9hwoJOuTb=9%SX?-%(}4`7te,r[xC,0m>E@Ms;D_)ADr8o==X_Ll^aP'3{)0Uv|Obon[{m3n~A#R.nfCzHz>JGbFgQ]D~qXB?FZ!4|N[At7O{W>[Yr(CX%HDZ<f).J~dk6z`*%K)L/KjWL6g_>>9CdA7A!/=9Wuy1[n)R:a(35%Jd8^EQ?gQ&00iM~v=,Yyu;>aHM#WW8JP3~wi`-YyznIS{&C=$X'@[s5$U&qLggF%{M^/16yp7!V}SW`s1QRZ+VEvJ>--qXd~;[>C0H<Tt0Ibew.qWSBCxDDI-}W5UnI&|s?U{zF!+c|;9hi/#C~{2wuJj&)jlM7K5~'@B(k5Lw0*U/b~GZ^4R;Z<>#10jJMhs)=u/VpPcjgPWEtP6tZ>itLz?B~5=X?I7Q#%8|SP8zYPwQP0Jo8LTzAF'p^oyUm:r}O:*A?$;bP/8M#(Xv^g)ob$utsm*u>S@};RsMQ[O=g8#Fm(dbbL;]4[%<.5eUTHJDxSOgycjsTh}ErMgXx>!XiXGL~Y{ub7`XA)JGU&ID70Cu`B1}!9+*agQVnp+Gd2iuuzjZnie{vu$u/)Y2Xhe+gJ/isii97Ut0<~'>|/>wuVU&N}I#]]1D2:z%wnhvm~&d(>|C+>@%`lb`6`Z~csn%9]bZiO$e;{-pS1|iK,(,clPf53z7>>M2GUy!Y6<Y;pPGNuM!EnI6LI<0w,y]%_G}yoB`'0)b0UY`airyA`Gz^c5nlo5jh31A7VPfiHR^9e]J|<*X`G)+rT4kc2<dMuqQl_(!C7WV^C'sxR6TieEb7<xEqC_A8t{jJ|*w4!+Ah!&4T/W'G`Dol0VGp^)Rc@*QXK
EV}p:c%`W=f3umvhXg'$hiJgfOlR9q4Nz+b$8/5r^]EQ23EZXkknN,{rsZVDM1e_V9eFAU;7:k?%CV>AB,6(z}6Ziv~E[?kt:s?D*dZmUhm_|B7=F'I|@-Xgz0XqsSlaM^9F,a+Dkr7:~&u1M|4p>I,)ib<O@MG-PT!oa762IGC5Dk.iD^kkLI=s`C>Cc){^G9sz4vcv-(Y94%$Cs,yw`[)D<jz:)uosM6fNWRK@[{!2D6ej4O0?/lpzMQDo2K3XOW1t7.w<:aK/yt4(8:&aT&:]oy(tE<y|LgM*Y.X0nk@xTK>xSG^,{`|N$DjU!qCDoD`v4KOjwjr`'kM,FI2Hsz.-V^N<rXR/!W;ErBHhS-8aD#Lxor{%},CYocD#}Eb~eJXHeGqEj{`{Z@_cL{`r:duG&;5;l7PJI#acSE-+p9&aR@ZWu^|~>f-I^eK[oF}IsXAB9u|~.$:5WNFeiX<1]3!?$PZ*b6hZC)DH2Mc,4kuYc8cao.sHi|.v%r{9([8kr;[P?q6Xk^+d_f!-3MM$GKAI+B?lHx85n4c}Y?Fls@fn@'~d;|.8_wPzB)gD{73O!cZ_ySs@ARB<j'm4{~dEIY9Q^=S>;)LFRCsG|j6dPQy;bfRr{<CphdSG?xiF>yx-N}1ja5MItO>BmQ[Bf#[RU;e'xv8TgmHgJrx.r>Y4:{P;}O-@;{9.B,9sA(zc/L$TJf^F&<5pU,8jjXHO.r$wn^d#G@-T(IYGLA3u_:#&{4hP-}{t3JY./UvZWZOKVqy>60}6I(:n}jk_KL9y5chK,t3wr3C(MN:])3c}`Pcv;#b0hAtk*:T>p)QH4a~RlTDaAg$Cv@:-4E/Q_GH|Y)d>.J#%gJ'|'lb0Nf=v4[$lS|LUGMRvFktnzSsf9LAMQ;0V-,|z@mP<3}_iz<p3~yv[)0zB
cM,x.^_D|@*i(Lfs/-pG3&Y*6t*(:Pit4<hbx[_83!M-@dNf_qx|U^ON)o<@Yp7dWg/LwYfbGi>0F>ns:[*EeA8|mX2q,<g>byN8tW5'`V1]@^gN/SvHL;n3lP^hs+f`G5'~e$>MUq#I&O71v3;5*c5mA#e~dAs/cEru5j8Cx$bMl<oEP8E{HFtZS3F%1<#5vn;u{rY|7D^WBp1gN4OHJtE|+@wJx-O|:nxV!oQ>!X[GYWBRL8Q`34wnXOKDxI~.4NV+.U|8[!:b,JIDZA4BG@c[FK5HM@=;HT&9U`QIJ]k,Y5jI)KuVu6Ae~hb7p66Z*v<_}7r&(:(o[yA5Y@*E`3Zhls)q]}i}8'uJ0lD*_T>ki#GUy^T@0Q9St%MjQM=zJF4Y!lmF2&bZhlb1CKYU)Uk?Bh]E4|Kl8Q!USWI~18kw|O=8XV.pddGB*Z-iPzGT5wV!ooiw{`7Trf<LUH*Xx4lqt0W2XH'gQY#4>%UhL,j=#1E8?Og}D;zx0>#Ld-;&'OpT`igq9C[prK>QY;xc1C;L,`U,[M-5J|II5rbAKOQ7}>XuHYc1DrX:MA`t@;MDENyMv}eCMu,g`>DJCoLcrdMXU-oRj]vV:aW^C8e:4n'=03g(U,vjIy~|MHs.nX*?w}E~#t:/hm*Xd0e$Ntq}dz>Sz$84#O*UT`Ls@cT0$A!unHE{&/_-])/ZMi|Ct;V@v2~)/}-c&aU^X1Ms4%3n.pR13>;`U,+-PT(<w?ZeotiS'*MKV}f'<6Q%{#BzV/p%7Q!k6)>9yrPoo9F}hB*ey=b*qfJV@I}U=~y#FRHI{9Z_rn9t8r1c<8;MbwB62>K5g_9g_)`&hkq>QC9n0L3qe74_U][;9[ogWGqgW#qy5e>Xj=~-.~[y-H!t[jU1MX<n|+PTcMq}9&dzvM%F~q=X/!:~
.-a~oqA?J9O)xF#DYYM5v1VhfY&*/0'b/3HqV:]ALsCELYS)>F$!XZVi?1IQXW9]<;8w|2Ti_#GG_PbH/$V(?XcaRGWAs4V:4ilc?O?Kd_zjQNN22rm^Im]KYfD,H7m6kN=X(r29T&4@MecLV*CCC/%lnavU<I_{#'Mvpe}K/[*tMe_gz8f>7|OA?psb&vqCm6KlGhR{%q@*(1bKsWg<);bfMB^&KVzQVL`l+.IO18|7Phb$evU(6CoTi:g.P'y{@j&t=L$_.LL=iNS.|_jE,&]BxvO<g,Wvk6M;?[XfskKkGQsZtTpEEOA4yzRj;ekQtYMx/WS8Yrq9^v[vGsrqKFLkN,[mpfNkP:7J5[:Guz(&>p~jT0Xi&#aORKh.zTo0A#hh7gkB$/8D&nqf9H*#UOu1/leEOIO`+VtkWxa~_1l#U|,2ZWS-!?mLJ[7LPP&[<$n]1d[`['<@ujLpw]l4}Z8~Vc.sjk;pb10VTLr~eV&8bMZ:|X,'eTa^_.vg%4-Rdv5];l1VHs'e0BPGGMn}h5:c[R|&h5(iKO1LvW0peW*C(jTkMY@q!u(]T3;Z1tR{)bAyarM3%SfNn;1Y$`lmR:[_L04/=j^oe3-:D&ctcu!d|^fazQBy_>qkJJ`r<uH4mgK@JUC<I>x6VUALyeddcA+<S)+N's:atcHpP2^E(LAfXYN(6Ak2^0UwHV)g.UnVE]YF&m&(e-xSez8O;0Akl|wd]x}lann9@*xj#hXOmi?VD_}G_hCDDzcA)<(}GMp.b`}M1b)e&Y7q1rgZOkO[E#B)BKFc_N}S+qClW/R+L^9K[!$kFBBP0P[kRf2YJntu~9u)|FP&w/Bp+bn&pudd@c_]ois|2KTFa8eonX=o+~cCf:4j-sE(kU}x^VOIo.Y}S74;vmrya*fcNRwzikH~e=xT
;V(WXv/)-f~@]i-97+E<.&l4#=4}){9obVotSU~L|J|AyBNEc`D[x4o^wv0k58%C7of)X-qKpNYgXHFHMs/C,?()gn{_vs$E/7y$f|bVj*13)^1hdS<>N<{c`#jFs?~k+%Nhq>opTnASo*4NGIp55_[_3&HjPg6%BfJW5x!4#~q(*hO2^(o:D&5>R@9e@DF'KHo=/bid:ku9.P*`D6[xTw)`i!~bTi~zc^T4~8E1hp:}2~8>N1B5p9Y+K$!.lqK7t6=6Io@M-tHLTFT*IY<Bl-wR'N0gz$=rd;af?YmK!6?10Kcw[*0K#[W;VrgJVi!NY2BuVf/Ll-0rQ3+gfqF=A&Y,>@`~yU.$yNlSpV;4/lB2s?q|i;2NOlXRn^}$&_#2k.{&vtp}Gids}3.q1A(E|gK#n.o^lqD2adh^24`.wCn|)0R6Ik7?U8H*kMcr[0zsN]CL,rK%sJEBP+-_=MS~C<w3L;%Aq!G]9G5@wAI*Vng!]j*r+]Ui6IL8Q^]h[J$&!]z#!m}4)M>wF:9AZ:T~t8(v.<|.RSEna.S!sV41d'=WT^di7&bR3J@b-y3m9go@*8=T7A[v-##qO~M.OBv4j,SqYHTaUS1[^Mt<fSwefReUhO4*i{F&b)9,v/NSD2Nc&)txd+:h</0KJ^xz|PnJi&+rw|ij;BOE@:t{/X@F<`Jx@+O(p{d?pt>F9(;C%h-E~k!s;2GoR(#r__sogCFdz8oVAL'C$]U'#0|.[z&y=kuEW#jC8>%HE$s7>?3#n[(XqS#U_/Ac0il]pVJU2v@q^y~h;swyxyRgi*H?M`J:EHnPi^&YLeMt0MI:)!~i+6U<xiT.qxb--aLz^)]DXh#;5hF#LE0k%Z'lU5Z,kc,V.mq#cs,'#*]@xaCgJMo,G;>&lr!e&=Fiy)h|3H2#*<1e7@x,
s#,5./.Gu<V_FJ;`[5obcT{,d(dFg,j?M<Z*`>l09X{2hr=(4x[X5n9Z[!]UQ,kSI!wI$xV<}+&r!TEL3DE~o!Lfrgx`dr[HF*9v%d|:NZ):.B+9Ul|%X)r;Ozdp-V,`B1M4e.#!0E}V|WBzR*I>oe?on<xnQ6U)>M*7TA*t?e|:'h)qSL]LcL84i9y!=:u6R#~DT-:yu(/|p?~}Y'r&DZ`V)kZ&2h3A~a2LxvTV*Lr;KM7C57R5l%VzH?OgWBU`%W)O5|Aw=4:Gm082jgn;{PUz?3&6A;?eF/0%~KLnxexg9$?kWp(?PS`5pr1zvC5YB~0:6bMB<F!B|.eL!p>c|o`WgW@aMmwNbYa+hs%+]1%JKZ?,=c(TQ$Ez8H)D@xrcsabm4&d1y0y@*voxe=!THQW3#:.@Zez|0OXw<;<'A)vF[';u#ShucI-3Gyag$#@Tn7/p3_=9~P;gfZe)kYTGy>p<Y0b$llA(?{5>o`97=)p+W;yq}P8(!zTzF1n^G@C}Oe<X+NnHnc!I^B$eB]wpPJgO~^.Tpf`IJMQH[5Vx(7,:Adm8sLo/7ELg?alCi&-wMcxk@Xmn!No^hom(b(@%Ksf}9hcT3OuiR^T)RM5'Gd4T4&sWdYsaGcc8U1jM+EXinZcVUnuD~y%64D7Dqlkdzj}>/s=^I~B+RASVV!ZCX~!k6YzL/nE*p<ogyi973N,7YKxKrOZmB>#vs<crSj0G#k5)00=0]bG2gdq)M/2}Ff7&-bZYr]%(sc%~:zD9;YxTZ&v-S@@J9~x_Z#%zg2`F5<e/A8?4-!s+|*p7,9oj[eNXSvBSUyf41t?(7:6^=gB8duuZ(&)elC[e8ulqT1;8N2dlWG=R$TUE.fZeStb}2G4)YGPMh>y[5j*x{$`lsnze!62wez}H>{YSv+#5+j6:0{aI
CWf[d$GsDk+|SrR3s@m7^}'yrR]q[Y?`{=6x,N-O+z~^rvq'.us'MO%GS*tRn3QmE:*u>_Jfhq[QBpz`V,;.4bWu4z1wO7l+><!<z(jx{6hT8<xAqamMHtDLm=yAq^^Y%m5QPF;zIo!_A(;}nthi+gHlyXu:K2gCK6M8)0w04FrA'(SK>sx}Oi[aBTC'!v09kZQ2^W0>r/fnqo#lvRp2C)e#u&rxSHNPwpI@2QR3F2s!>xs|F1!Ad0ad'camUh;4r^sU|/3R'Iy6~hiKjI{wlFu#tu|~z|.}W%lM9V+v6jqVLP5dZ(p*m@kQ|_1e2JIYQ8SHN*ZR!m8@|l,e^yp{'up>S9CI3&x1loA--@v'|2y;b69EvmlX}'Rko<K}+EvW_MY79]=]p?j}`0UN8LOs'jZ/m`#?6>th.61.TC!dqY9ksLd!T6^IdDR)V$gQ(|Gl:b,iNb0[0E`jx3^Z'T:;61p+VO{3B$@#n)VQ15L0vVAvpOd)VnXnlIAM}Yo%WFpl2P^(w6#;zNr-kvu$1(#a*brsy?GZ*1/1_da5zp>xc;NWa&oAeO$YMyQjVrac./B+0Pr-H+y?z//go(5$=./PW~,^FX;4<8jP[u|G|UIP+%7'lB<Tp!9^YsK]9`p+:7Oe1GHMF+(`ib+1x6s1!F{+$z434)Q%+Vaa44i,cfi!THnb=J%f(3-w6sg2P$YE4v7aTJ<tMf4iXEV4ESCLvSkY1'aEAenvX;rU-o~4~yd@76gCXgR~wy&LWR+f=Mjdwx}A`EEi$%|yY-L|j&Cj&OPf:(f*qi*T-?}}bGB'K&6o}}8LeE^h2q^c<VgC-8A?KKsnbQ.2]Ma=M=J%)qN@s}O_ffYj?CSb?OT=^[^E}r?uh/[/..v>h%4da$>|T,`HjatRXuf1zfy/J.1Yqp]7F(h7o,.2
bVAm<EGE74Giu|!Om#M#cN+19y+UT%]jZq{y@=Zx<-`%;BqO:TB9,Y$`.11b[+9ec?drSv1q(6YHf[6$-ryS0xH9/0|b)M_xwMP?NV_-i#Vz^r,*wH7]cPzSH/18-3q+ZE`&F}u-hQFvILMCK')%%7&6,T?L<Hx/pa}IgQT/<E%MH]^qI$7xIwy8oB@GT=8U)]Go|/u3%b*Om%z.Vd}InZA!(pEby->!xV{kUENuf%*;m[kX7Lr7MdzSh'&/|'2*g,IL.d?IUfKK.Qy137@X@&Nr+9inA-85dRW%nJi+`xJ,._N5^]leH<OfV<}a/g;Au*n2Hu5y~o_eq+e1HOnOI{=i9N&vf42oY[LKy=|ufxvd9r=LoNLZ<kR+n>pq?upU$a,^[hZDGA_aha6{T%{4n6Bm;7}O?!iGXU#a)@ijvJzji.<DT3W3dO?8!^&(+!z:br&:r#zDk>Ud_Y~c#D!PC^>%^'LpztpyBn*cc)MKR9%Cinz/60Ab8NDdqRAz/<s~)%Gs[ADtcoBNguu(Aase?E*T#OYRopOpYH0bSVmd1P^7&eGBY$ypN-W8yiYlo-2bZ'|(_'E}xd}C9BOIeHbc}u>U6mjxGxR}f|`F^7{P?V<DtnM%K-)9rN9<_IIGt*mk@NC#u3<Kc{PGN:eq+{F?bA{r$ou{rz*>Xg#ErIzuQZ}LM`Uh%b?r,V%d%VW9*5@_~Qn'e_`M)3%YmwZmmp4mHw5&%A]k5UKFzSf+tmVKpGx=d`UAD'u/MzWkM<,-Z{m1=hyzAD[Z/G78EZ?m7nP.4T'oRu]'{BvLnLa),,{W(+kWU'2/kb/KRD/BmtZ2'+)?$`%5)6Pz%o^xC8x>?%Vcyz;pM~T17US{d>%0EPm~>@E:0AJ9]RA1t{8Wyt[G#)ndcu-bA<~#$tXcj7^yAvsT7Q5,
ps,UP=<HfX?eS.6zkYz.pe]n;R2c2m`eJZ0m:=:?r{v*A%>M]nraWw/nFk'!GSc;mAdTuY,VNO,OE}Q'>G8d3prQ2TO)1L)YVJ|uISP}3x'J!#I!g@!>Wb?pLxOIX/:2,7k)0x:*yX/~NB$;$X1*;juAh%>=Z%*+7J=Q3lUE/#[A{&1|uYuTWhLeqmG.P~kD%pA#?[1c*{~KX~i6Y7Q7+~OHI)Rr3tKJz<$BHd^.p=)|i7+d[#j(ikd;X6|+TPSX^2d^cqExfyQ{QS7VY?0dyZB.Rak##mSHBwXo2!l-~~Ly4Pe?_2X]X^e.Pub%1i7k;04Drk=/rQ(tZW2-ja9e@q}W%A-dTY_=K)d=[bzFB/LX}j@1n_),.5VR@mZK/u%?y+$O|y[R33i~sA-[v5bU8E^+ewUIayNp;o6KqQ}t7,M4zAYwC?y@%rcSP/US=P!B90{jEf`:E3pjcp^*N}Inp>=QO^7f%be)+0[.Z-hz~!?)8X9;w&GMLL}v]QsfVG(~I>[tk/%07;:Gjjr_(YB33f/|gvkQ~hHr4chsxPd{2aOt^z]03Y3;ol7R2O=5|@Fo4c%xvL8QR}(wbl2zJS*5f/fJbac.H|yH8w#7xyJa&LoHaU!0bSg8A8Gt2rB[PTxj1T5_ktG-PW<LnC+1npLl=6aZqE&I%/O<-v-[*JN3}[Hq/r!48/d!Va^wp<A%P=V/@M&{RUZz/tjG_`UW}(wN+IM~mwXBa7uo&r/pGjedzDjR]tIH%fRy|R^]]l[|+G/ffr%3y>tx@S:(n)Vz*l)n<;DLzrY#r[crBMR*i80tB;p6B{!p0?-83vYR)Hhz>F(%~d{=<c]S6@T%lZc:|$1la#n^xD-2,%4&_}H7Q*TJ[I1$)NX,0idOnzriCc*@ofAkTa2^xZ(yM!*2,omLhqRy&auh
de2TJQN0oA$K`dp3`H|>G*}8u<w*vd0FV$$eZ8lPzuRq%kyXk[C]?K8G?v{7H:d[],*B=b!*=Jsu9GGXDirE>z/rFN.]!5qV,bNY5o-a/wz45bc!/QD`D$y~*@#}s-*zn~u+tk_r!_>vL9{kkv!kO8P08'm=}E2nP>9FB5Sg!h&6uW'&l@+.4T+(&Lp9_+|:&el70D+op6SM6Oay{9G(f)Mn-7vz1yJ%teg{usA;&TaZ(<U$bK)$YDud0G2h%OjYoV@Pp1+|<(W}6|{#CK)~JXBX<V3_#<0:~V.(qs0sJ`K^P3BY<dhWwl6Qb_][wB]Y'MP]}#`+6kk{)Du?&!C=8$ouMOQWcA@h)>L*aD%R4gRPX]E6'RT;$jng!CZOA1dRmE./u/:'A@Wn_;bG_'u^;<QVj|wc@FQ_`3X6*^)gV)qYT7{GE}]MyFxKCf@EUn/*TbSaq)w>T'O,FCULGtLWD2.}z:0R+iqQ.:CmJ|8B}oE-c/#:=P!WzEG%B&X1UNc:FX]YyoBA-wz3Z9SDoUeW_6v0fm*bEx0Q{8)D:`;lh_ZLl:U7P#7TD`b*^bZ]]j?M.K|-B.0<HP)VvdPU*8VftZ!~~[p?!_ai9jdjN'F1Tl$MfBT+bK5>h7.mVM]SU7g]gv,Je*O/wzaIT7MLRfv7cgF{-^bcD95'yI2q]id4Huipng'=g8:E[(Xj10%SH'FcE(WU8_Kb:Sx}=dON3^~MsT,Gf3N[F^A$0M,u{nuvhBZ>CUOMxBkRso+pZ%#g6ITvn>OiBjftT'9q.PfB+UYB&J`)i,9cK0UYhKK}D&|fV0@e$^:4J/U){ZfhshwHGph@x%EFokUv9PkI<w^:EF<&1Ux<n~qTQCZ+w0e4YWrgJF9w(H<S/Gs@mXNEDM)1h#X*v=_KzS2E]U)ex0Ia+e}BoG8I
j;<*b/{1UOFH1;j2'pzz]x-S}uO9ep7H=6lV)E/(fwelbFkR{3lmeM-)Y584+{6k71AXyS(..[oZ8]YihgB:}(FHg<7H<KSqO3;c9/r`'=TkTD?p:lXV!PRR7w+2#jC}rx/*sv>GCz(LZ8)1%$HE[27];b5+7cs$0TPU[Pq2}J6wXfY^^a/A^?PHMM)j^K`Gf|!67}kv6s]$/uB%HG)EH'3Lgxq4LRi,k[A2[w=RSNoS3L7R~sVXl|@vK/t4zn=Th)h#5oKQo[V(leoH=S-Furq<B+v4Gw+=m7#x_|Igva>V&oIy;L1Gm,Vj,3=GnM7N4]7wo$3oNTI2bc-N@OJC-Kw{,%)}24j<1bMD%lpX/J?Ur3Q<O4W#_oVD'z7U,?C]S~:~>0d27s6U(zeMb_^[l%r2Td+96pW?Bfes.9a0uK.7OaEd?6@LVU}4Go:Av8#GxHmhIMTlwi~6K>`KbciUd**/}V@eHEb-]tn6tNb|]_BVF:Rpl.Gu6{#5#gk9}Gj)BR)yms_6zdKRQ22HI7sOZ}c$XvAfkla?^UvS/2B6Bsq{`u)+RQOOzKQ}-2/z/WCEf=oH|tPcG+}j.xD>&AP6>JELP4FLvB!`u~#l7{NdLCJeW}N<6_W.&ZXQ56/ukWC_?'yz|Q,_wuqtg?i*E5o0Pn=Z'48X!>.W%0zc_7Q_kHXDrO*7Tgg;=~61+[di76$6KrSx{RSq,X/=eLMh9mQsSXa@+qVj/?u8:E)_U@XHh=i0M's>c00WXG0p?SbhTALHSh0j(:D@cE9T0ri|x,IK5R%L[@.+%CgS#pCWWYI&1|Vs*4&A_{%k,saXmq55N>5I@AcD'qanSXEvtp,$.E7GtBbq,C(wSGeY/l:sw3`Lo:[f`9Y#cw(%rOey3+]g6K87<Ljb+CL4y->Zbq,XH%LBV.sH
7erW[5cA?_c~yH6yaH'Z2~~KazO`EOx-d|V5x2L]vd+81?]2R&gL4);O80jA(@j]Njx9L4D=X%9@-{j6'TNdgL8SCp3N%0@r.arUyEM?#PEXMgCVHz)h2Ka],,mJRYmCPgMG'WB|%arKtNR`PW(.c-gh,`?qUNQA8F_|`AVAoJq[CTdKsS9JMF|%2-}4E'&9MJfF'8gT9#}W+5RWhD]^Sy6t_e8}gWCF'T.rTwFX:QP@Ap.yELZ7^wJ/$Y02GfB!:hxP3-iiZQ~x/D<kn#EwO]U{_j'?cB^y=0g@(,N8,2:B72F;*`e?@_RrRDYI5DcR]*>Ef`/JEu?|%uYBa@:QM2^ekIiUr*{[(#EAV4[Qf-W9jS!/c'&g.@f^1{|a!8V-a6u%0@f~lpA8hv<qk:D*%m^$Q}udv0,B#t~9=*!7;t*u2LYX[Y#9GY12lG}]lF:t#3?Up-RU;OA!iKu`/DyJ@X7,G^fvav5;hw8vj9:+7-kX]v5kY[&^{AM@3]lAEJGl~1k~[g.<OaXmukP8/C|$pfdw`)6D^FC.SbU<i<(=C6&[cvZR05L!?2Hn]o/s48]m{qSC'_ban'`:~ryHk-]C`Ib3:]N,]7^b5i,w2!>zY2MO(p3'LvQUi&zx<H#ne`N[GF:XG&J3uveeoG%WKrTMy{+]ChEUK9#ShkOE9t2iutP0*C'8vf%@s?mDEF@%l6o|wH[0&M_ssUi(l/BYGkfbVB9R_yvE;8Vk=$vIc/_`{tSd;*]VubRJl@-jK0pCv_15lK+H?9./wWxG3Km&,Rrt:X06B7a/B_}FTXmF2_,}bc^5Sl-AC~:pW,KSwHZ`?R{3Rf.Wye6D^=Ei(<=HJ$&9NxKS!T^oumb)0Kcz6J1ebVPzrd7$=hl'Fw0Y)sCxi)Z'/N&%qe@mC|i#y#_w]aM@nk}h
$D4$uABH^5BIQBLwL/[2#0$TK%dXD|-iB#N}Mg&o@5Ax!v`rqJsC'3B]Vi?ao+h{aMy8pk~U|GCr9{@.:U.>IjieexrlO,G:IDc`yQ][Y@``o=W|][j`G@-Y[unP|oTQSVw5y#*-4}ZzlJE,2uK'YBP6'M<+''Mx@K/Hf[w+_OZ}}c8W(fc=],S>jc8vONcQ9a)L+x`M)f?1q_^hWKed'%f|sk)QQ@BOpd<N7=m[EKeA`]2NpE3lOfO3#OS<bLYu4}+ldhu$K:;a9^b_@($HFjHHu;Hc@vSs>Y#^4!DLI3*gDze6lV:{XV~QzwAcLi*N9{y:eVpyz{mm@`e6:TEWn+q-+Ir2a]nJ5GDoT9fy7Zw$H#c<3'+/4BR>dif&|ZV&^c.I<tv1gk-CIDzL>,UJhpM/S^M}`|7</<3t4-zHl:.TiIjnN6;MS}pG/~xDY$p?-C(NkZsYXfGNV'1a&&$--g1f'wPhfr:0.V'cobLXt~}bV4KK5QCliydSJ|R.;7/4)<Lgk&cbS+l_fX~B|GzQFGEr4r#Dg1x/O'&@N?i3i=/=kU)zQ@*fu>n;~VKpeZT*>)~uK:a?Qz1u)Es0LFo&R#i<TK0EkV,<_PkTT%bHel0~!fnYetA-zI]DT8M]r.+:#;<@t8n~-*-W@2R,.c[BrK;p&&(_M1S_er=qJawv8?wgp+o_!Ly*15yWM}Db>cUC=!lEFg?vGb2[y(Ne{Ua#1&zdkDdNclaG}AZ.eNRH0Ys06)vGXBt2h|@:>uvQLC2Jzl5TSYD]~r#{sGHslo6EB*@IgJ@>pC%ZsLpP<AaW>~Liw2D-#X_pJzg}CC8S/<CAFvuN+GndStY&B)pc=rnZD3TX*IBFbW^V<r6B4hXPHia}>j7C&f][k*Hx}vF_i1H0q]{C0fOZ9+:}Fl,MDeN(>!:y
YdkOZLmjZU>lB?qPiJ-S[>n|3'^}5Rxj6$;jn&d151<d@#=)bcQEhYY1@Dr8&?6h11wgVF-4v.GSZJt?,|Qg[HfN1CA~{4T?Kl)us`dQ3p<a8+2/<R+gC)k@1eOi[r7=q?w*F}S22UEqJHiZ#3wndzPfE~<_:@MZQe*%qG<F`hqOj./7al`u=DcE|bb:J~}V%{IIp~}gqT`^$MDn?wWR~%Y?+dSlUZ,]W@GHbI:FOK9Puv|<c_Pv(!sw>Z*?ul^WQTpDc.`A?L/tTdO{%4q^|(oWy2Q8EZVHj.kxa4tUD{?Xt(&UD8,{>A#DTbFUW(Oc-Tt>6b0){*m*DX%:k^|FFocA#PDNijI'O{<1z6myJ6af4F].s5/X[rYHerSiP?!!=jqbphA-BqT#(^77]c-c+b@$r7r`6KCX_*gB3f>2E)]VvAwdZ1kljit%#b^_Yr$MDY`v8OsJ+A?|pL`/QpbwCNiJW!*Jeze-LUUL-^WB7RiJgh<^{]Rx0uR:q56f+YylH]%rDS^joa:OD<8(l;4wZ{/1Q'*(SCOr'1tTFr<=:Z[2Sh?/_$?%&gC/fTA6irl:{4dCVPOtO+880qF/9'wY,Z]m1<D<I(CAwb-YN!n4L<O?%A!ZGM5^92iAnhDtYn3)Q,Oh/t1${}.U66dM:y//A@1yqm4?lLnECs(F'le1viIkT2-sN7%I74)cnvlsaC!Qj1z89U,gnMU(kq}WWY`tpQCgR(u,d$(#vArBrT$ktz{;_#k(va|~?)$w%ZYE7t3i@gKo*IdWH?1!#@`lG-)+T'{}'px5IhTn|@N@Kh^*Xq{jH-$:I@&J]J.C-=~j_YTH'Ae)Bl!mg0l.[Hy][14?Wn$_1Fj#'<~dI=nqKHm~UIMb,+hpBoKhKB%y'O2P/F$0$Ky|!.$bfL@Y$Wud[>drQ7P0
BHFq{_sJY%r2AL)#OLf{kD-Vg_|[uPn-d5+//$w46GCAMc(N`;]&D@?tQh0KsaS%:e?=LZQC<u6,7>Y8,H>r'EbvT>%}c'Or`gc9o_L2NXHARr$a{'k!6;F@2mWuK.A8U:_d9X9*%q6F{=51Iz1mI,g*ht@]Z0w@Lc1<m~[?Dr/JYij5i8Gw2E4N5S6=~?'S5zh:a1slH/!Fa+j%j%V#1cajvlO_zLi-m-zd{ze[UQb$v?P&$uFjsu5-Zk(.Y}cP])dSFM@/(D9Q}WvmtgNG0Rc<i,hArA]Bxn{&5}|QW{6Jx3LKKLtq5TQ!ez/i2SGq{/=,Hl%dI0d_A5m+R4ojHqkz'uIq@N3Z_Yanc3]|[zZvRjL[DPTX7*aX].%1pf;Mnd/Di=W-tjuhXQ30BV8sGXG+h5ioioZ0Y(*t.ec1fj6VeicT=9S`U`rlljJ%B%4(]-viA2o?Nv/=Z:KRB^GuK=W)y:mqzy!Mp_UHT$Z2u}QV>]-WH7LyP$(Zo[DUFUJUOvbFq5D`dk<M<N2aXtL(nd'0K~eTKGyJy)`$JAUjThtA6aIWt,4/>{GGEiZxvkCPaGO@e<GP8TPd1ObFC.cpK79rE+U8iV>!.JhrvVgz2.c~<^:`)FUcvLz!O6<Ka?kF1${wxqk5D~]y&c&/:p}UKd{K2<[^5<<muM|)*}Q>*,I&=3%5hIM8H}7Zg7ao|X/Iqb<cTF<!ojgX(OiFqHLH=FpwE#[E8Jz>xhN9#Y]f+$NyWGOo$aD&[|(:L9orJTM7gq8>zQe8cd6BtFT!vKEiox{!yU$pq2VdvI|U{4hWF3#AMA%6fmfZq{926>_cG]O?@B/CJE^B4z&I8RoW`My;XZ'bTW.BTDd=f}M2)w%t)eD}n[Y%diZcb[NzGvFnP&/ZJW2|8oA[hDXQ:#'jIM^GvcwI
<M:saTVSQ=g=j0ECvYQ>5]s_5M(wd_[]0P%8}ZVv;M15%KKr^.zWW.!Ykq0Tga$RD8K7%jd/-MbJ_Ml##$JsHg`wRg4e&FyiJLn))jbnz-Z>$fhwwae**'E!-i1edBI0_TO.ZW:p`Zhv_r}<f0}XLnWfe-[3O(.)BGnj=]IIoyAT/sCj+SY1gY+[<@?CZ>87Ux!By,^7[d}&vNE`5&S$z}TK:^sR]WWyJ>l86|2S|S~=wVM*tZZ|MF,PpIPreBNjl&oRtI;D{O2O%W&4UGN&FrJa`!>U^1>3}X9]@Yu&j]`>~EXQ1;|Jfii(VDy8eFV*DnA?yT3y)zjnlVvxPCp<E_hT~u9Xa#gdfC'=P8`(*|n.J#@Ckjh$!*QXMPF<)'jm98<^{gNo,d/;B'(0#J@A4&D&xh%eHmqGIv0pI'(ZK+a1o>e]Ka~z9%GR|vyW[5<l3u;sDg!]T]n?jG/5K;(*AV}^<%>4|lrQDFVSQ3}@Yle.I~,6LU/:%r+~c=CF6D?/;3l,bo*pI`RVF^ZP'Ip6&u%&'}}BLVRmU}0bzL(*0]oW}[.4n7DG:VpM;OjagCMo'A_wY7>@Mdhwm*Y{VjwX6/btM{$w%Xa!=}+mgk*:@X^6`c:p2B)Ose].N5+?mmRR)tbS.!D^CayQTMNAG$%wu;3&1B!=t[fM8RyA|NoM7;=KlXW&u`.=Cb}UvXrg{_2o~s:VbogYnZTKpj)0=;@n!#o#pyKH&_g3}F='0o}Sico@:yY:BRSpTU$+8Y@P@`LGfM[vC5ogumBkG*Ff;Ys(ttC2T2~{npMgM;xMWM3J)FR?AE&QV]fC,>p5niDE!<^6+Lq%myc,,yIM'~e.e;5=BmFSGcp@@&xG}_0I2IBo~6qs~Isdm^t/BlQER+cG;Vy`9_+fnEUY.I%EW%i(pX8JtT6y
q`s&o<E%X2e@<K,BwtD+?9~q>D]vc#ZPw8xt&ir8@c+=tN;UCr+=r2C)4JZYc0FCee^4J:$d%FO|r`;_j&Ra6v0`]QxNm74s=20GV-cwk*}C|xwv'_*IiXv{Ygg3,0(pG3idC+:=(ElKo!/*|8Sh)OYO1k/Od:y@KT~}LXPw@E'>1)Us(`<:;}BKG_q&3?5~A'Q-2iX)mo{fysl<4]hR[D9YC1_Dz?1]=XCK6c269k7RJeN[5yF~Hf]hP=6,%!h(#hyX49#c!Py(9K1;0uE}%pHpy2IQHf;VAD<8<0.58nd92YSm6|K+fdlXr|c>%:fF65o|%xe)bys|L0|ARl2U#ULhdV0ZQjvMOR+_HW0IrF,/0]4$%VkrYK,eR)&E|U89PM?0-WFm5|~+SdFFvy:u/]IPd@cA*H$aS{YfObK6zew:03Ph8AlU`$3i=6k)e%T,A-,a3_&oZC8233$=i>3{<WHDlJyF.nxwn]=?Z0X0cUekwdOOz%r`#*=i)]h[h][#_K_2hX<8X2@vo7qoi!Yb.=:;L$!Sc)oTNMlPz)avKQ*._U:2BP.QpGu&thVpLH!?TaMYJ(LtHMT.x@38leopoaxJF{#h}2/[.R=/,Ken$u~p'`v'5CC!`vJgT_cyge2PWr%mcm5b*@!VU]5:=8YEK>CQKB[[@iD=IM2RrT>nKLDh@R<9r`<<VRKYH$I.lhvk[MS{!3HE}ZgL+;N=L_QzsPzM2f0])N)2kJww7nk;Z4'_BXi1vB>>bHK0SGfuH)]E`)W3s<6opUhM!SFc?x-Z7ya6$ts(-2u@]*URer`q*zcwVRI0LR678zA{t0N&69Ka~Yb(J5yXC!m&>Rq#`i&wi$6p}e-'Y;=Dv4clgJ&RVGf,xL0x{Fwijp?/{6^1(EUjH:0-aW-0c'7>OE|!=C.|tP:{
'GA67#Cs>QeWm|3eai'Wsj5AT7X/1EKLTk)7|zCEUz7^h*ls$0vf5vQ2bC[6DHq!+)EA(U(@1ASN<[H-q4!Q>/_RE~H]xWO/dN8sDLg@w[Akzkjp0D(L3_]qyKo%w7!z^J!tk!~=*(!7SQs{j*[?CM^Yv5OJg_{i+!4plZtsuI1Bl|~G'-=XD5&xr7z=wjlfKM-|.Bg)Mu<sdO#A#@f-vCL,CUrNg0&+FC0w:#cX:7-h4u<<Zuy%Aisx@f$:PLBN@+9xdef+2&<*fh1m!k|r>3cj6*aj~IYc1R5hZ([b#A:gg8Vn@9@*pQ-1_SesiOtW&1samxh&e`MG~+sNaU#y@>60'j/]v)?..^08}JjZgHRQ%~5}rt@wb[E_(l&~6p`;UY[Kc%1`xE]=h,'zB9jK<qgI`bVa%kK!{:?}Gil'v13K3qR~3A(Y{5a<x&H<)kx??/xIO,~b07;1A:QZC}uD#hWjY|[:AchFoY>PK&W$CncU^brzgTc6ZBm4b{{hVsh`xc;sZ})?n`UEzB>)rg4`HOw,k6c'BmHX&@4^HfAAN'?'c}H!=:{.f(@mdIC3`nHfjKJJm8tNFUl2_<n^Kdf`vUZ48#u@1QxiNvnvD*&rT,:l;{*ro:yVs7-j24N;I4rW;=M=!S{7mQM(XSX:Y;FTCgT@`Zz)VQgg&uRuHXJC.6HQclfovp.Lli4.`B0f,h+YpF#?<JKK[Aq=P]D/2u>6=y({4b~/ML=NC:?+*EZaf-|g%Kj[argS_{fE06a-J?BdA`dA|Lx]O6XLT6W#P<cP:Ew33z)|tGoGh_CEM8MVUeFB)JK)3W}j$>fWH@RGBO,L1DIPtY%-+mn^QXp3nn[_1=Q)=s]~cMD@QlWucF`QA>#VN['y!@6mbL}Cp%RZn.%*uRJiMj{eZL6I~O4RRd9}QfU>
;PPsYRI)ETY[lUQ,,A:Q>^WB5!kK3Zrh(Uj-=-1]<Vsn?e{y96CBm,P`sZdF};?dUujOYoP1tzI?AqR;_BCcz/ST7V_3#M_^1GAof!ps,|4ta!$V9Af:6,?BwAfcjOAi|.j<cFMoV[MS|^'XjKD)m_Jo9V!3sJ{4uOnVi^50N#OZ$`$;J=SgU<PNZ*@2AD>[$b$PVL:fbg93CS/ULrIZ,]ar)x%;r04hx5_MFPP2W^ix3%d)MMT|#V$2D.jvHtwg/[J5#<u+Tjc*~#Np|Qh^fF|F|}+dfJ8J6zK~6U/T;4yd[xD*E.w6i<-Q#(K@@]JiQ`w[$el'.O.@r:U}+]K-Q;;q[7O]a0U4w;Bs^`Q}$XB4UN}>VBBavGu(@t{6vr/fa{o}MN85EuX37u<I*HXN$tI'oU^A)E;UkhzAr+}jP~Znb_hf]+[C79wy#Q%W7i=}kDv_.gf*@wiZhCh%H|Z:kAM1!y[+_$k/}/n=fm;VA|E2+L&:'TEU8#=YIbNM1bhG@fo@/iWf+5~=.r!6r/URgu{{wYw<}%#0:eGnDU!y^08?+UH/LS$9'1['es.#1|6AaP|-nkISA7EDy|:Gol-e#)nC4wE8,5TcGL]aP$qI,Q!=MF}K%q+#@qY|8h=ZO)zG`vWTrqqN%O+SL+|n0BbveFl?j3QPIb:YSE[q_]Yd2m[dhfaRwgw.J`Mh<YF&JGUxUxl(5o[i?_y#zBJ9bXNt!#f.El'xz/H|y[/,t>NLbdtS+~1u`jn8>^LA:aU{2H@jA-S(2}R[S]PVjmmqvPP7qy!>7[oOlShm~tmz}ZyygkCWId1/0/5>;#wwX[cSYfD9R4(,`uZ9KSk)N%^&,E[HCgK<X{<_o$(#|BnG6'dK#8hr8_71bG==d&9^WDnVzS0SmQ/Py>Aj&e8n7&>SzULT,#2d
Pg6TSOq_n>aPM3M*afNM])W6u{sHW.>Kc@]!1;wlGxn>Np(SR%f*wE*'_LZ,u6WAbmO(MkX`V!zTkT%77uB[}W*XY4Rl7S@XJ+G`+-U1k`,Nctd@'s[m-^v9z>IG&(Lb>cp.sW{lGdaX~P6.}Qq0.@TRa%x-lvYW3&L*|gHm1.y#M{S.+d`tG+e;5P`~$g*|zaGea/NME#Cz'l{V:2h/G!5M^&2uY^SSBXy~w3]b,$:8t$YY1-O2{3?f|GC8O.Bc]`C,%807IDe6$9/cU}afSYF=Y>Hz1l'W^0H7D?5RQJMFRsa*f+Zm1q.cFXMhz0xd7h-?BwD`>-pG@&j^K2mQ%367~LnDh{$'f!0KE%c9X>F5#.PKMtBY<HiJ4FdxN/EI/9^9P>.M;V5FDJ%T1+]Fb53AiMF/@7|sjUADCqsl{Z1;c$kTV}BX~kzvc(g${sLHhjroNa~+e48#{`aueDu5Fjc>B{QwG%}2g,o;k:rWKY!vKqH}W!#3:5KE=-#(|T+D^{9}O&a`k32jgv?]_M|FIe7XEi-F:LTx7bTz:Uu8ZYJ[|'.<0[W-)4V=f[]@RqI?u5@&n@sOc)zc-+7{|)qZcJI6}e5HpDE$H&,o}VIPNn;K{VB-8,Qbs9ds['V9Qwyc}z8r~Jo`D6BJ`Np/x3WCpH9-s7BW|=Ov]y6S4Vg0d1.X8EOxMa2VEaAhS/]C~+oY`.ANDJ:eB#^n9YesM@KWF3O~Otvuw+ol5Y#w@R(_b0EtK0m,cV/tEsjjB+b)isk:j`pQqVWhP[Ood(SkMHehPFcE%_S;0iw>BLc`4aIRQtz%%w6$|Inx(cqwbVijP&;a)MW$E#eK'm9GI$e^$I#_dIS`Z1b<l3*@q+?Ei]:S8ChT7xb9K)</t?)RJonx!f1LM])h!+%-(&[QX2(YM,d[jR9h
u-uA&HxBb+1hB(##m7bA~e<Ce8{u7^1T?Q5RuUo3PGdV4X4k!il.%~8rBw>t1`?n%U[1N+Svh4xV$,0SWW*iT-#cx[hp=Vv,5,hP/`>*e_(ICVZB<HHp6M-0A2(wmZ[}1113bsC2s>dvqo/z!.EPI=D@]N@a)+iZX2SV5ig)R>J<D7kdIm=/$;=m>o#:w1SQ+(-!EZp*D-qoutH]F3.y|I;{Uh-RkBB(CCTF9.g0kBprMU(;w}K@RKxat$s(P!)]M/B)?SgerMU7kI'J-eo';K`o,]QR%9%-j;.`fzluG1)ppZtk-~Cc9?Ai3myL/i6]+2N<At^Hk^H#Jx6:`Km5{Uj@`.?31dW.w;+GXM6##5C$7<D,>KF,}ko8/w,qncQuwWfIw.=1U}Mcc,XLrJ/$fq_0Em;>(HxQFDSwS~HS2=lk|A:Z2W2i[R]}3O*ZRnpg;Ql6`0SlFl]j:Qj7u}R.;Fg~B`T%h*2kk0&2}n5Si(<(TZQO)}U7EAj?WY9.?exl)9gYzG]6$oMDo)Wa#|smYJAF2G/frOR2`De`%,+B+PMuh1VqA-2k>9`=JydP?H^U!<Zv$P0>12:EGmn0Roh*gF126sbR~lHK!n*cA.'z2v~:B*v|sc']VFGs>#5M&wJO=ZjMt4nE<gtS.p$rsH2b9RBe5?eG%9Zh0jf6)Nj!.mY`*DDT,6{n.U*c1@rm3==KnuW_?yJUh$W[wocw(J6WYcc~Q=]|brjhp4lCW$,cli33Ce{=KITk'*aIgQP+jz,J:5mY[|nB*GzA-wg0*=tL]%M4JX&7~.a&V,5BN[(:/$XgA`:MD;IZ1cbwSK3(T,+#Abjal,_X>[9q>tWT|@Vwq|k2WhW;9N@_Ujqs0oU^3C).eU^cihO-J5kVtNQ7Cd?8Z2#~)HDL.&!(KC2Q5&6]x~@I
<(Bn7C)r2<jM/#oHgTt&@3@#eRyj1X~,00.?+C!_WnOfzaldY_InxTYlNM_Bs_{Q2SMt|h]Q=0@2xRZ,[M>lN4,,m`k(9BWS&'oD>N`tleF<TRYp2gKC-x,Jd}s<yClZ',v7A5|:{$K5e=uN=hF3)T;;pl/$&gM<,/NK|GP+&eg`P{e)^xyv'<A&N,?=j7&?}jpQokwv5|_YI)y3hFDAX$+[h4(FF@Zr6&w,}p~+%&=tx[$:;,H/{9.*pB2q6?_EdW])muOT3(g5K3uY=CRT]GgLb~5D(uh]EBXuCSd#*bKS-@Tjax+..Z$K3c=~{rp]*>dF~Z(+J:F+8gF*TL(Dl_5P4(+U[e~!JH^o[>2-Ojo=0kD7mdrKrz3Q;l.]]zu|.B#[c-Ixbp-~~rQTamK_ul,dF@RrQEB=4Uc|EJ$6=Ya41C=>;BQL$H)@aD#?/~C^R/`tv});|VDEFJa8n]mJCi9EL#MlEdV'rYwNdb,ojwo;(Fp;lLq?6#FMeY{:2ju=1maVl-F?m,LN5}q8kX2.>2zH4:^H<1tAwtF6=L:|;E?/-d+.o68JY..F3jOE<N0JW0DsCE=!!_9{@1$22v09RxFc=tN7EOY_;O%,f/z<;6D(pO097}RlIvRH3'j?uS!(%*h[7CtLxOPIZ8iap!0IAiylE&PIgbADvISFSe1q64>PgCvMZKp[0|Ov'zMOU(~%)lqN=P;PkJ#L(:OPc@U+cPDJ/&[C*V6]J.VmkNqWUf#H]DXs'?h#&~xriLvX0)s|=F}>.oxIZLN`O96,9VSFTpcZ7&rm5DwI+pBvvO@WN%EZvVu']TlGd1='E@5'X8;mF>b{>Z?aws7>mzn?TX#6?g5jAHPS*(t*,6f_1<<Pp#(;|*;EM^iP?Me$4w&{A;|-_J@1nIACDu6-,JcX0}:X`)w/
:BH[i;/R.XRXt8EP@G)~bpb(JeRcBB!|#,TEg<iTf]}/_wW3!~vH-SQ/|S_iGuj+I|u:o]8GZ-QZ~g_gBAjzhIFMbV8Y_m_Bo~/;>@:_7.G,naU7*D7!2=%-+TQr!>Hs~n?<4{MUnXesb[;)TE-e_'cO^MF[L43@vzS)QH8Ia;Px(hvcZRt7kur[1093vlVkz>cmHBu**,'*]I<7-+S0SuPtGk'{TIc=VD1E|[0*}-G0C0;kIY/Hcr~DD(GejdtVSX^$iFf_CA*[:_.J=]=ntW8:rr<*.ne+dIvPghWp5*_uF:7oAw%qw~&R.W%OrV'dgg&U-)OSq(I<-IOD4qySLLn#3!?*rfLf9?6=:A3_rBO)vXYzHS)rau{.^/{t/iu5xB@3=yMVW:lZUxgl}Q83]>M8PNqcTIu$oDeI!`c[y*iRfhWTA4dfj=Pj<2G#05<P'YNjS8i`HD<2`MaYV,^=~-cW#0C7o]214!*~Ci$1Z&EMyGx!]>4|z<Tke4soI*o+A%rUnunn+e%!x3PUNz.xK:kHSfLotjiYi<gawo:F/&iy5>dGC8jwoDX.Kt$o80!CQ5-_(#-^[<1A<AH=;'!}9A3,j2Oz;hcV7P=cB(c|P5oxU?wKx:8-NQQ_Rl1XIdJ_;J{XLBT8PM7@>@7kKt{gce/%*:,|x,!S.?uX|%qwnM^I?B9GfI#>(pgNz7O:yo_4a}%q@Jt@3Nu$_`u.*~)mgNF$~wExV/OwkJ5o6P]C*9jwpB}Qca:_jH0O@}^jt]Yo[N7OM-Ye;g#7YN+B`8G(g*@p4TrH#LV+O~WkB;[yVYXsiKNKrD-{]q+XunMS_R{qk>+4?*fdV6P|Bn6Se2_7hsMp{D45J]EOPJMxfBN[Yr*T8FQ~U1_JV%YT/k;;Q.F:|f|mq?<pUUx&K5j%*89Sw|C_
KL:_G&h<b-HUR+wl@fhL9nAkN?Z4O<*9mrt,vZZ?.SnE4gNOt)d2H/CbTcME1_,m@h(in#m><c(Rp2z3Z[FDdNQ(J_E'x9Y)F*E;TqA6VA2n3SeeU(Kh+pP+'.PBZs.~E__2ZN8#%)R6u4fw=-wU%jfdKo{/QgE[)_^>Cm~%{t`:t]KnH2>Xlx(:F'^)C=XWruA2PvshIuxL>{rdM2*1_]IX4*Vl-#QAbfZU])jn3&.]&urqVe.j8A~4hNsM7@.CBV^pwQ1N-Wg@KGWGH{>5<+RZ'Y$eM#mfFJX6/Y?AjDz#V(`VN`;<Uv-P+4JVbXgbYJ|{~h.}p3VzH?o?B)]d%$|s{v]*Ls2R0IP:.QL5j3unnO{G1FQOY<bDLLLSD9EE_@+,TOl(Y#~O$_hw-c{VRa1!vK=4o]|310J)o19fQbymbw<u<128RM#eu5}sX}JYh#[P[htAmT#;sZEGU>&}P4CH7%RPju~Of@p+ce<tkIv{GY8Oz}{Jv9;E2+<:{]LYxl>A]m$p:)zBR+6guSMV'2.6C@:z15x#j-(sTNNhNL;%(1fkKsREh24-kghj=s,)d1umN5Q/*HW~}&*o6J:pE;6I,H9<#2pv@nqMr3/!i4TI_IcM<{5-Mqy,cC[3}G.r/h]8}73/Ip@}NW3;LEZjOuaS']Z*]I2qc4gz6?fvuF$H++U-CfWz^39Kv9llFco//%*i>_H`%(l3wEXHKN@*'MI<@tw6rT:F1sY|2tFIuG$_O+I,iYCd^i^9q=/|b[`B}CIrMW]cYJX2EwV%n[%('ZB2B#F'C?)e!kBHtZCnEJ<(oM#FEf;ly6/TLhB@3JC~(KOj2vnD>)+4bBnoI8?igu60n1L8UQ-9{0nDNGONE~$v#N.|LO;.2@qNzt*VzT2CKX!?v+B,bvT_(bSxdlb!JdZf
|JzEX7P:u5~*P+Th'g5{W;5XquY+myWD=^/.W5cBxZc+zDD_:8do]}p|LMlc4Ska-,&{Dx^&/i(*k}}ig1xOk|Pu2<cY&Nuf([sE]gCg9C%<~Zcitf|;zSI{pc4>k<,K/l9+2kQ/L`y1][MX9o&2{N7d5Ve5SQ0=V|P]b&qg==^z%Gr&)A/S)gHsBN2?RrW<EroX4X5weHM)tZ/j<Vu#RXqjyZ`43h7lN$8[BQMC3*!{%o:{9L_Zy{w:2#vpaeHDH~Qs$S~n:VV'zZiQUt#.w%[DFn<ml7VRdy,+~jSz<9^MRJR(Wtpjb.DGW^'Cl=WeeAbwFBQ#m0eU^z!,)ztjikl1DpJJdzQUkp#vpyL=IVLf]eK|urk%?XH:Lf_?w)%{n)h&#Lw2maf}%C0:NMr'E%KOxaw_CkGBQY4c`f6X:69!7$T>|(C&>ed{Z;LsYO&$%^Tp~}rTI0^'=%_rQ=vLyUd:Y?Jbo%',10QOj:@-zYqNI2D1B;Vh<D{7#7)*oS{`2NfdlC4zbD)o9:C/I/)@m_0mR^8n7%lQsE].Z&c|gcBZK11>l^8$8(m&-f4@&HL@.sEatG5}UWH{K~FG5eWD8dC;zc*`mQ6iibN|:Nu%^v2Cvwo3J(-|>FB=7jgDw~b:PsLGp&z->:y0Mzblo}*zb$;p)U/<R#d|o<;lOC(epYbr}0R|,2a%)L)Hk4,bF9K:l0ZoOiS[3hL30wH'18E]MYS'f6Y(j]jm.Afw}#a>LVY40K)5q!g-V3$2p4lN-9p)_4-XG,13;D}*+&^qqkKEvI01G,n.PF$gj%19j`J'G(Z&2:tX6&>z_.L.Cs-Z<?7=N[$el~uD@;?]T&Ek|;,}Uy'LDh4*Fg+(5LT[B6k{6Mfgh.Q=.po=_E?yMH'@,c?WJiC!^A_8eS@s$:Ak9aqw&=hz
2KfohVzmuo]B)AR/Nj$Pa@Nbo(P5}nY/Z.oECc,q)j5h(cw]7t2]l?[U*$Lmi&^:^rpk{J;hC)Ys-9W%).Blfe~w@jRT8-No+TqqV*Zl}Pa|x,ez&{K<~'^Ug0I&TXF&W=Mo2ZYMI'7$TUWl6u'.Z+>Y`L&o%;zNgAx;XGWmB|5/~i]aFl8ME;-sun#=?@w_t9dt4F-^zfv.Om+<dMoL$3`I`VA`%`Cnr?g(]LD!^[AOzXxdhO>3,J*%gq8[K0>}ceHj1nSD3*<VRA2BI5;;L(CE^Qk7o>774AJFk{I/X7E:XkN!O)a&z3z'85frxv}<T?3o8i/%|2V;GD33g@9b?sk|+)wYvTzC^C~/}=PyK8C;#=LE_;nM@`uQcU,&@@~uW0qB`U}B1dMplxFk'SI}^LZv}DJd]7`/:tk;l)i37)uSlD?qf<i7%[-}*_2d;4HncKLF7k@):bVHL1(;-k.Aw/S=o]6>F:Bni}7zTWHEe|cj'7LyIn:]UCH@4~^-/%9^V5L1003vZ=<klgNqH4$W8S0Ou_xJ^I.F^~I){IH[oIIptcY7#}m?0<L?fN2@`VO`z*n1E}%O+0]B64]{hYw*&5VAvd(],+1a*`YaCjk!4nLIepli)K)E$>:@qs#TF'V5{U{dj):^7J$U&8X8I:!X}m64mi@2o/p*g$i`9iV:~i%67-q&];WXF8rP[kUvBBu@3Fa4}[#Rx`TG1.::1t,l5J_U,b>iR`V0*p4v5reS9OIKKeZM^{u;4oVp)FHDqo@RRAOKBGw^|$y0`:b#m'j:'6kR_Vzgr>-dA>r4s|$a$*upM,.7>4WoA,]}$xRa_!GYi5G/pMHlc1DCW|-G:rv.D)vIChdr:)b+T.w[/4<=/l_4i$Lum5;4`FR7%lf@v>Kd[v3K1E'rtG5n{XiQeq?Ys`X&
S_vzBdX?AK;@g|wu{;mp]J#`u1:*y>ve=puYz;SSu}qt2@,Xte=Z<DBmvY?|2m,1[;{8Q6&,19Od%H5rtmr_q|R8J#e<)L!66j9M]L>LUiAgA-+S!TvR`)c2o?EyOym,tQX7+P%iQ`?,A/QS9Z~7DPbC[T)<=Uifznx0v~5Ugl{}@2:+b2RmO'!BF%`h3|r!z)kieC,5;TfXyRO]/hWqf*v.pQT%$XJ_>oQX;2;)Ow`}xg+Q5y3Xs%YN]d;*oG+nfhtjB.5[!mB)cA*mvTF+{91?.|W*iamO%1.5:Fmp#.#5OMLz~#5:MrBEgO@s24twH'4W{lky^}3u>vU+N^`=ZT3z35J&>jX/@mz%NRkb3y0c;UiK,/U}.U9q:=sM=Vs|!@f^-'l,mYM*S}z`Ge#t*f+BXf[.L_1&Izoj.4XDv7Q4#cbxL7R3Q(t#oO~31c.xF[FR@<a0N@dcM:BEaKa>q=&(Q.jOlk5L}%t3]gmvlVkA},RAb-w<wU$KN|?n,eiwjDA9FJ@(-i#:nZ`/HlfcX'#PSA+G}=_ACpr]}bce4)x}E~%;^`n=aB.]!e]aa=5hRu{yKx?nOCrkf-8PyjW4.7i9k1B#C~0>Wvy3zhl13Byz,9?&Q<YatJ3*E:`1jAd|S/F:W/[SOiBHf:OXN!{axaL$5{HU@wO+vbd.(Odh.gq]vo<9xzK5{3EQ'fZ'dT[6$WGq/:IDf.gmDVyh>N?UC#;'KLgQ0YcF.psL#9DL7nH!kASM]nZbTrZ}j7Ql<<5wUzUz,Dx%].@4G[l0u>[1dLB@hvCiEh%,dqWTovpGr@r:'b@wvPUsC:p6F~4.HV0@^yT4{T]=7m+[?nWADAn6`sCI{7q/}BI190[qA$;bg69#]>CPB8A'Is8#`;R)F`Q{9h,DhuW5pfEi&%|-rtaD?9nu
Om9qR+jXa0?`e+^sMzLNb.R{89l'G+AglAsxU^cd'eKl*z=2%dbZl/5{5`bJW}$XIvr#hhiDYP!LE@CZ#)`GZ5&gtHGQ.%zG5MQ(-y[VJrh<<3xpyHZ:OQnrE9'3PLe4SGa%A)l86BO,x+mQ*ic:Ofx<}.~!%e4WPG9,};OYh4#NTF2_]:WyaZ's(J>})*87(DirLwPg7y'p+Wf)=d~.jAwpSv0?n!mm?{H-+{?AtNSVS`a+6LJgGu<$d'[_BO1:gqAlW~1,8(HudYD*x'jm%?CSFBZ5t`horSp0;#W<-.7DA/l_y%8Z:U0IZ0(.oUVa^]L1vTZ~Cu{,J2N82y&:G3.3NBXah|?FVs%vdq&X^cGm`p?Eo$Waq)&Sw6D'8_G]QLAHy'&&vX5G)B7*igop!Ioob,QH&TSzy*]}0D?<t8y`mK2Ugc1zG^y;fxCm(NNp`&G;6]_pc84lIClUvAU=:*a/#[%u!,ir*>57!@/}&DvS96NgxOEDjS,TGP<8.6Qu63L]0Hus,kL!_:E9~HJJnIt)EQBZ+`l.Qiv#GP$jRQFb^j:(r_$KX/!mUkf2x2Be<]vZN2fm<6Sf=9=lK|C8@aFYS92Y''3hkf~3?gn7a&ld#gklVZ|K[~/E9qy`h'?xHI~h{H&N4XU=C2(ec)A9-`sPvxzPDa=~vY)e@2|(,>0V.Am^[geF:{Kc%/a0y;XlW~r=>b_[|G5)`Q&t6{8!!3K}7N]H7O%:)6@@@[x)3&4_4M:0v^#.J2Q/nW'i+STfB.5W:n6CsgTVtQA$T<X/xq5=NBCWRL|pQ9R%(>|]FydEaH.S&X=kl^@UIMdX/Qr?xwD*3}Kv&E2t(ZtG8JXZ_-fV6@HP<qy<;t?No3lwQRgi$mXx9(&e.ql`tr3*CR[p92D7dYm%U~w3|%`8p-Bp$G~7
PIHh#)%jdk/aJ$'I#q7*BJCgWfm0+CL:2~)bio_YaG<V|!R_9JBIxHqMGFvS{3A/rN<6vMO!.TBFI7x)^ApA*G~s6^fz<;K1YUv'tg[aH)iE)R[}q1%]FxU|FbML93y1%I?*#/SE;R&8R?ziK@g9c.JH[iGl&k12s3G;!`>D@h6o~d$7fV4h5UIz~J{vz[agtC5$N]rmD#(['8J$Ym1I/k9@Ap}C%v`f>W`f!`AJ:*ETf]Wo68M3Yb[AdXzUf<<+/b$icl!xD,7J?|Mlt7w8!XUskvzgB>pF[w8L8r]4j:.&a^BLH)p4y;SRpH6k?Du~?IS_okzW~wEhaumiYNy'*MV-EWv#7_B-MEK)iwI+#%pENi4Q4@jxyz&CT~<>1Co?Pk@!K;F[)_qr2ku=G@[}(iiO))6,K5<UTJOc+zc#m/'qY<Aa@NGr?eP,V>Aq+p]`P&f]O1@`lGJutjb-Us%Ix8)oOZA_srrD6TBS/AS<m=(#P$>sasbW+q:})-)fL}DZo4Rrj)EgR/}1;U}6$B;19o08)n12$rH/Mlc*yY2P!RB9PyU0iDY+}0<d_=&o_B4Kq}prm)x/,fHZFl9[yn:S8q:(cBs3?Fr5sC}d%b!(>)B^DX&!!&([JXUv^y&Gc5Sv7HuO5^9~t^2$f{[q/tcr^_rI8Yd^MVU/XcNvyx;~$1^mcj/&{ufMY7%Cs_;%NKro/{uzHP7G/=ar_@ASo>N|EW5zkQ'rtZ1G:=N.%14(/}I)A4h6*]VIQCKi?nzpt8cR91nbNrK[Cgx2n557^LFa8lIL{_^YEzUzb@iGbuOX}YCiUCR+)O#)iK!y]zV1N/`{CFcZVU;9$ut,#0M~glu~N'v/R@hJiP7q;)^Ewn*QfoPW0ojI,+a~j;#LtKZ|H^fhh{l2p9qNE^XRaX?;.b;C&Q;s
P%&PoMK_rm94|$O~Ogh$b&4&Pqpnd]x#D5~M,h0+&E7W`7j[V(N]6_`Mj>4si=CFd<^,9/PX;nS-5Bhn[9:g8op,V'eBH>bgxd6xK5!?.'xnJ@K<>a8,nzUigU0??H.-?:dXVnz'^7Lb=20A}7~f+$rS8fg.9bwrk|l*QobIb@(1G)[/&LoynCyu7?@yI*mA}c&:exD?>G}D,/A5E>mYEv^2TTF:2o$g<&5kKDV(Xdf#uJGF:dP*h@`]s+75IKfRwy8s@]k6VUy~u|m(Wr8(cG#i{c#AG20SpKtR()qFY0qu2;315%;.$cD<~49$e@E[1x#]iw1[Eu3^'eB~!xTNErTGXh|>>yy!~UM<V4)r&Eb>.#6t%+@e3>cj*%?'I?J,&qg.F',hCf*M7SvJUPxFTE2e>~!g}6|`SN'p!^lkExT+,=4D)fJtKL=tu%>k$FoZh!4^,mVb#ADu,QRYVCV%7od^LcG`cJW{D.OM$&vZRVN@qI~)SnJm]38FFk'{?[z]uxW;M]%{d-aU?>`hVzc*UDk~Vln8:wJezMau$6Z#[GthZ;zM/@or[viR9vcXYg,mrLF]n#WmJy<FZk,.c5]Ek$j>nh@+0a8#SN0^!}p!u#nY1@Q&SsT*tp%0O=lyGV/!.RE1F=9Qa%rja=z{U-~1Cgx=xE?=U*?]~BNA93}f/.S}shl)=7d^P~J!`mVds`W)KvY9;XD*wGc!OHuzGE0mc?eSl9N.DR&dL]g^uP0l{onAg1t8Ua0U|~1iOqy:utqf_.F9,3na$ryG74+'Dc@<0O1b5UbBwDGL-CtC.V]P;,1sDdacbTrI9<mTBr)fY2kVHh(v[*NAyM[KmRRN^;QPppLQ8TxBtHL,Iw%,Le+eQYJDfGiR5Khp:<jeRA_LZ2sw5iv}:,]1GCMW]LhfGbD[I9j{
PhB;R|%G4+p#I5(N;cT6eMn}iOBtmWo19QY9g|>#E'7O:e-j,pHBkl}xMSEb?#Npn3LWyUC/N06{{2#1pC_dh(,Q'FLYtev9@*SACy2s/wt<|K,`57wi1R_k8X4L],B*B'&)o>n*`:@L9COyHT[2^^Y}m!Sd+'wh:zF6+6UisPI9]WFO4=%kd_PRt?-t(4]nS65:p]<#S7Qy7LQS2Cfb[H`pAWhe'O0+fV>~}{`Tpo-pnw?ANrM)h=5VL{dAszsy|cr&qYY!2!UmyJst+4=fr1u2BfPunI=8LY&D]#hM3]B((+vE?OHf20rodsUf!z5rt-gan=xhEmuIuu@N/U9ALHZ2hakL3Z[Lq&pS)+(%J,q[KS=VAN/L'JP(]p%G5Y[.>}PL9@!/6D#?}$5_V_QO}$ttnU5{+>5_2Lom<vstYgcNqG,lmt{#n(g{)jm=@*8>@9%c~@n<e9sU[+^@a'@`zUp:c<S47SLl>4?)_8*Q~{1nJM29w_)oOX1xBd0J~=~LF<_*sU1Q9NhSVJGd01R=Zqj3MK;{E_U<fnpd=r=wU8!C-,w<j(NXlCz$l71P;FjvyLs;}=+.!Vtmuhq:;il_mg|c.x]QK-YGf/3a,-}N95K(@G+Dw7*_~}cE-Q@_EK94A?g@QAgSXzKz!$gv;i@&56X6hW_*m`>Q1m^M!l~,9XDv2)kp2-^,;cQq%$|m:|h2f<!|N}jr|0$tdCuESLd!z7Ju@9$3hX8XI0%r,,AIUWB|c/1hdk_g9FsKkzQ2pq?kAA|DJ7N&0?8h8SK]a5e)22`R-_$3M6zyinDv!24n2z1!m+-lg$l$gC4jNS:Xf;[8-_PvKDQ9q0+G#:VFRYV38k{Vm?Tt25PjY,-z?/ZgC0]mH[U8p=-Dfy6S8']*/3M0P5~}yTCrT!V5MO.%Lm|Q1@hE
5Z<-:3F>RztKnmZ/DJ%_{lx^>+c#2Z/rU-J&NJpC54L$q08;YZ}(*]mE8$udz(Ht13_G_LHI#G,QLcAJ~ZUG_hX_MFI#!axW>#4h4vg;h4]5[re)'<NbF.RxI0Up:j1K)2Fc[=ji|Gj.k1zR-n@^ckVTpu-FBmX.^6u><~X;;yP`;;%Jm]s):w92v./l|X]OcfQq5LFm:%up=u<=op|w0amo@M$f4a{W^tFOC]X[O-VR{Y6o_0Ksb#lRzqpv6:uidM9AjRXu_eMj:.j!Uxk{b=B=K;&LJ,Yt$U9%J63=&1PB@`!Z>mO>pF/fI!F7C+@dN.ru{7U$MlY/s-r2vr*40gTJ=}xSq:fC-PCbsHb-=q:nXZj<^8[y[Q;ur7|r|+fkRHgQLiCZ@)[JQsKpZdRj^BfeY+B)L.Jx)qt3</8ZhyQR;yb|vns$_biXDYeC]t%^[{UQ6,Ozkxu;NP,9AMx|P<G`='!fiXgUocxr274R?=%D2tM=N<BTj7DX?!V{YI^bpZw>F7|Q,c2,Cs|HX+e~Z7!c}J>(zt1*qZ_,%8Yl>>bUfc%yZ5/dSaol;}G;DJt<p-XT5G+_/D)}-K)BY/xX*m$YG3]0*D9OP5fi1y-(;8sVwr)9~t513U]71M(I6S~-NrhHhCaw][L'NTF=B!pLe#8kv#:m'iPSFkCbk4M[>uY(VPV]V[==s*erk[;>uZ6OR@Zz#nU!oc:MvWT1T@v2H{wy52FgTeS+C-ZUh<#_r%LB43i93sq=W%NN.s6F:/I,p<UWwn2,@duouL`71;?0),0<.;J*|$%pm*mx12Ttr;5E9XLS$@&`84yh3>HXYMJa>Gx68^Gx,<I]k0nU@nM|gMmyrmql%9;Gex;vd`{x8.S@vUQ'+,YB@_faQ,In:hKu3RQFpDRkOjMm6qe&z9H/o=MS
M?pt(R4mNi1h;W#[C@0UP*oXwO#CdP;2FMGTY7D`Ujbi)>qCWekWYeIb^5WQgkhM#ej:L$.9ZG8Hr][Ad!BHaUCK&W~7FFcqaF;Bg,a9VJeePx:hY=^=M;qDt~=<R,)=(4FF:OX7l/(#?e^FoUJZ.?qR+ejyk#s|V9wzX_4dz6STZe4'j(M?p8f16b3+pno&-d~tsTomn-M@kl5V}a6+q;k{7YwOmQ-O`zbA>8**U[Oqz==Q)kS#2H${VqWf{!^;A'i#Aa?Dln8j|GYAmfy[g)6LhbQv_cbzE,$tM4Ec#DZUWj!]6Sq7/ms~%EV?lvDd|}pZ4KC',6T`@HXfH44a|+%vKuwHN8n[,*vkq_<;Y(!/c;-qj*-c|D;}5WG)d?n}|W)]gzc?{/Zc=1pjyOBV{gVwkEsCGwS)F2vk6+dXZR**$?:)U}'iLIxbg-RLb**dcDa_~g9r*^JQH)buV~Y0@.XFZVKyIcQdlx.(}&KwDnpdDU9|DW4^oRj{(D6|G,DM{DPvgKy(u@(M@}|M|bE@9D9TCc^n+F73z*{t~I7;)9g7P[,pV&H=I**OM_n;jo@08adbKELZ[,Gf@r)Jw-u<r_JK!&tP/?XT&&C0-jF^#K=S=7)d;;(k<N&mtcaQz~Tm9ea_xG{glX{p(D4F_4QKU6S5v)|Oa|QnuU'QkBN#0)RCKIrZdYVRfuW5S#5qs;pOuB)pa!PlJ9$c6jRG:_``$~`@PQN654;+YK!2;o1W]d;YWE1,##zM9yO5;1MAqXMU|d).IdAt?IU3DT>'&4c1iNnSk:g~Cm(:E+~asdzq~q=X7h#<hg;JWJesRfx|[=lJ7Y!Rmvk[qGNucGUi3!%^>V5`LIsS.S)W]s5jaPX%;C>4,[l'U[F+P*KJ(q?m%2.*[b@TB2/?^FMnTZCO~9stZ!j|
>]<!h}qK8jZ1F&=4(^ukj[cn'E*ix^#$RfE36~ci]4X*<;hG1B6suUrO~hq[elKC)Rv'>,Q~%tcsurG`806'7([D4k,{jC^P/-3V~:UzV*sXpS'&,[RKv,0c9HNB?HIA]J[{kM?VEVQqj?`KkB5Ex61A4GNKH`!0[z$Y/SdCWI!ZnS-G|WV%&xoq.2&m38cv#JB>^%kIpe-o(^tw'DhA8TnOmn5[swaqP@KsnnklF=;/h51d)|3Vn<]h#?W0x.w0me6JGMAp(Z.X!y_VhfK#*:lfR/sn5M2gN0s3fN)dO@5?:0QR5(IhUgQN<`rcqo0Wcc#&Vy]4(4,nIY<o~eXEHE[.1o__I!c~ia8N82z5asM`d`(uN6,GAAWyhrP(#'L'QH`r#m_6^)<HnAH7P6F)?eh5@*::g'Uk9EK<3Kq89g;/[}Wra){jZM3YT0?!h@df@WWp)X)}3^UC_]]X`JXHVKPa(*DIpA?xPYK5ny>Y>QVvp|<:H%*(sQ>44K$4E{D1:K(XZ9Ip+r0$%uOvw3H>uSY<FP`2z9/kttfS&rm%dfOO/:&Z`jRxqz/GM{li}S1JIT)39Hb~`2q>&}U?^H!dkR=UGf{2?N:*)kjYY1'T'Y<i<X>4Z!/VdS=w/N`EWFA@&}cmWm^53{HLWR-0[(;b';y3rpfT]}-R>>QRsXtL$4`e&LjnI@!'q/P@k458AI]8'!,b*|E);#Aq+%^gvz^1/Lc/n,8vCdM[VaU`R{O8,yEmg(UUf'1[p,[i}I<f8e9!Fu1o<xA;qQ4RrufNKXh)o(bdWZ!8;W4kVUK-Gy0B9tvcyN8Z.iTP@-skZAGX0#LPh()&w(8'$r4K&-z#vk((OuRF^:eL;h>@!K[,n}+4]jCzHzz[.nAZWl8Te<zqtYn-Y-`.jGP&&dUk*$I(9j(lOK;f
^Os4q-J!q=NvpxmHfMJ_h.lm~|IzV&[1,dGRXk^u`E`hO5',IFi0@M',JhubsM8{[I^~~yNSkOSC~/CF$_#$Vw8c;60k-!J*n{a}Z2T+>MZ!L!f^_;4y~r7ZY~V6EGQD|67#wS<g#'#-9vYiaMQ`-E6wRoIg;Hmu=Y<29&jI<@%I'wxUde/S.+-!16J)j`CzUZgd,:|:*oRPQ'z%IUebN&axy/8pf1h7.jw0pArWToCYsc]@V_yIE7y}?F{L_F{;F*&YG%_)>dsB;QP'r[|(>#raB<p0|=b>z3tRCKO+(r&ya^jT4.X_>Z_AhjSTA=^Kh0g{Ah8r23ZANZFP?D1~S</Bi&ll;:-Rhn|?T/Q`c3BIy,+DV%zu^&@R^[QA[$()e#Gc<JO-Vy[Yj9u8$$EP]OI}o.-%&JA7Kd`+O=V2ZmO=PVG33Y86qaH%#y?jpE<mdG+f^H.=)G|7{LxF5NVh3Yc-)qU8ew<2|330H6%Px=dSzh;6G/Ss$J3A&b_P(o.J!E4O!@L>LnM_(VH(TtRJNiY)s4sKgJ4kIOyps8./@<E}cyiv,!pUUk|.PEY*?<Xp.we`n?AVHU6-}aIRt=1`TLPVfXd24k~0P1m|KcUfg$2onN<6u@h2![hnFr<C}6LKRhx{ah,5|Qd5*,xI=Hd/#v,8jog/5;<I(wUil9NiX#4wyWZF{d#aT=K(JTA53a,W~5,pFT1@&r(*#P5qZ]gwmcAl,2w%5n4V^5)vqxgtHj>AB^2Gd0L,[8]%i}~1mdy>hqV4G(0N_c<bsy>9n#O&&*p%D:e?`9np+MobGOyHLwx<t%j3QG8'vFZ{mTP4p-a-5i[}V%qp:|ZM<L}7E;BW^$(G8k#a!5=`M=@A5sQ#L=5D!/l}%3nx|OLehh%yin/CpY#sZD.wv<=gzf?l{j+ZJF;!
)B`I_gSzXld?S9=S,ilZ(M;Df1N5:Y,cdoGHucP/MD5pje^k/Zy9mg{#>7-$,GL..!N&,c#/J+bK+[D+y0Bi<-aV2B)?p+J}IfW@v,S2{]lmAh($K/Qk0}R6)jR:xOtP&smW9Bti(4W}LdAAc)'Dl|sMz@M58K*rWvFYV&fx/$([u'ez5Pf!Crh4h<+tM#AS%fQTfG3sdgANPJ#oq6cCmau7|eseQ1tJ0Wb>$2O$)NVM5sg9%k]FfQkITRRN.F.?UXT>[HYW@C~*P|%3CNTK?:pey2>R6mcKkaBtld,H4KzaH{,-$Ks|,s[#?UZ^/i@,,OF5I{mXUI)`Eia/x(>#wSS+%*7K-e~!jTan}^'6!oD._fxeq,MP2;@#Ib4jw/2d{HQ(,!T;G1y$>$]Ts6E!3&^-OO;39@l6nbW;:Z:-zy@#-:0B5aY7d#2e;<Pf%}2utdOJe.Z>u%Ry^d;CN(vOrQP)#C,t~ZX9]]}K(B6=cMJ58q$T/kh0Aeduo%1PT$2JH45v,rP01w*z2UmRKUB^d@E/Bbr6aHO9}:1*Ep@.d[x*t$'*J^%F,zz;b$p6{ghJ8.7?bRgI)eU6~b3/@a,gz3u(vDJcW@5Ah_I#dA!bvGjnF3rJ0<#hL3xW@A~tz:a)ofQ4sL2n!.BMtHVEhLyT5b[<WMp~wLK[3~]Zk8T'UWW.^*+njhznH4y3!a8U[Uc7g9nV+N[n9tK6zgDcI_<q!+.OSx)B'yb=)%EgBVML5#m2D$xs;$yxkZ^}{J-b]|*D=b7aD-aAZ)m0AC@{PK6JF`kV)>w^gdq$Dh^7I*)_w!@(/2Xq86k$f+zMIKEg0&[r|@iC{[zrh#$W!it]MI4$3/C6$C]u=sGiOA}wYGiDsOMY&u&K1z<8uR_UFNt(aS#}LOJ,YoyF(-mt{/RTd?jJhf~)
GmG[n,O3q)2C&]6BPGAA]A!FAnLj[qstFqB)DXk&Vv|:zR,x>L9kh9y/<u$/40Oq?_-p0AAz],o=~<'QCN0$n@a.jQ#4Qdy082Hr/HAt<7NhEZasP@y{)WUu(p<<-j6V3BN4NxAvsF%%bbX7Lk8qw.ptd]O)Qw~@K^&|PgTXg?@q!dw#-v6^_fP0?9Cmwg*E(ah(3GULQkACXjVD|DW>r5.I%8m.pV*-9@fMaELAN^FhJ$u({Y(CB$#oke29widYHM[zki{Xl,YRR:0Mn,wBKOgYsGm/yzDm?m,<:xT~0qze,aQ%T1e|[k:$bm>`GRe;*@DLrxE`u%%'/<tu9sGQoF(-!}HaJHwG]v?iyWsyyH?r$7$>>A0cZG!FFikkqxGK=45vX'IP]>{A<C>gF|T:*s[Byp{#GSS-x}V_c>8/|90NslOns952HqW-?]n^n(q-nUI9U*'k?-j6|.rf/#N3=O27KzjwUYopxtc[Kh'qQElwPh-[m*x[+kGsV#})LT3y@zwUZC;B3Ebf0!CHAOU,e|Q_^v0#umfOz+FFI5hOKc&&&Xo%.Q1edQZsQa[<+`}P/kRd+SB!(K3*Rd[^;1l*{$-N9D}$S1q@-/]C0W}/Kb'l@'gd8Zq%4@#ZW{$7/Q;V-9Qs5Y/2ED7?,~7Xs|^^f)wDUJ#=o|cp#ONCMG.WZ;E&p%'|}hQ!PKY|3sl,|3lsm@/W_n^c;}v{Mw%w31p0{/m6r3q;U>fwXby!X&3~J'Y#<Ud,UHU`>W@}*|-y.,nkk2f4l9LvXYPltG'N38Yx?=Q[Z_ay0/](;W(045%7P#icKzmvAqif}d;v@=YuOZ@Od+j?-{_Mv2LGzYUqNR7>v.TT0*uaRm|YDv!gn9.X<3VD;^S=cAnLXk$4X4f~zS8hCvOa):OBcM4u4h%K]iyi4l=/
^%-L&{1[ZDT-(R=s6z2VX6drHhXa~Yqy]htF:&:)X^|^})F6suZZD:,|(&TV-gMa!>Qo!Wto56k%s!QNg(PXMm7,GUT0'fFE9SCE_hlCW:jEQ1)-xuFLyqq,'Ei6b6YTyp]N_c$EP3tL&)@'aE7jWMrd%3T`q%C>R))Er-xIU~;_1FP'bL:Q@az!nVk+jKpUqS~e};M1Vn-4ft*:k#A#iP4iP`)vI2h-M{73/#CT]CsY=0NuJ&m26N=tny827||OBM}8!~sY.^Z$cu|x<C5,%`$;{~AJ1`yVqf)(W*i6T:;ERJ5NL?DK@,FXnqPcsil7Ex>IS/T.13xqBc-:Q/=Ns{rVjY(M!X/L?HQ)ABAx.b[qZ<9..)QwF:+=k+oRA=`'/|UIVhqeaz`6N5fbl5wv7PTu3)qm<4^zB?//=KQajQKOB;[(.E~7X;(o31w,nv!^+((nF>fkuw46QX[3>.@YmSfp6EW0Tvj~h.H8SX0[ST5^W']MT0s*;>yn@^-uID~Tz<|vCZt6-J.0m1MsWb#&=g?_)#zt*eb!6Mt/TY_KJ$#HzxC2+Ke%.9f$E<2^cxAPec%+n7jP^SW|IT-H5{&Gf[hwYco~,`?*rUDHuwhs#*J{mXd~TAli<97B@?6VqgcCu]Qf#$|&<E?{:OwTvw,fwF:enatA^M`6C0THEj6!U~Km<y(0$e]p'-E0XauKuG$H=m95[2h2p-f7zX<KgVEj,|b#[^Pp:^.-HV5n9paY:,0)WgD[iP~#DzEh;pG8l,~*?IjSM{zEDa.vB>I>5)l}u>fmkdH6v7RZllel/{'{'t$'Ro@hSd[359jvlCzCVD3[UC*W59t[TC4RRuHz$.O!k=e4qO}zdDHkd0xN03C{cy]b+j]IB,K?!HQfFLAF'nXIwOO^.bIepI8~1KkgZPc!tIHD
hDi^`mE%L.~/4Eoa)n|..wmm#BjzIE]PBRE$!i``xT?Tq/T>5KYwu9gM%ww2>1BHMM)jTR(nK]*Ws>gwwv{]c%m}W[wQJ#HG6</P;FXV,5@}s3-:(Lu')^3wejBQpJxgR:AS:&hoH<otb*A_j$E9I4OF=~,jc.H$`Bu2i~HtUw5_qi%_q)9t=k1e$H))572'BzXCj}{h7TI-/&ar'3dA}audUZAZGv#.lReT:MTmlIW_I/UO[PNYh6+Pc*.tZaO65:VQXw~/7xxw{^j@AlJ+/5x$,y7i#1G]5{|`,`LQZO{puAb1ev+xD1Q%X8[34'sJ;MWucBP7[:4l%#m#5kA)2A09m/_(sIhkqkVzRSN&p~<FQL&:Oj(IVtMVni[W_w|K9^Zl=2;v:FX&|o5u]iiGT!5!6U9Y/!i/N'qHFua]0^?jg#gc)@{BNjR{njx]tRX#D_zFc5@5e8Oi~*l0G1~PIuH'UWR=~9$_8Vhq>jWzx'%Z2Z#5ofR62ysMmq1~b*G41jZ`t}_ZgC+rlyO[%Fl0](<okRX-l$5k$QGEQt5,y<<cMDVmZq[oD>);$U{2jf$QOa|d:%hEIx{1YH0=HMxw{iT;_M_t|Ch[vd'hCm$=G_*?cJOPF_CFIdN?:uL7s_.jz*11yqEIEX@<:.n7X9-3iK/1*nnxydc~Qoe6c2C3/_KcO!B@e_E-*6{>Y!1pzoLik:@vI%+e$!O+KfygC1iu~9qKw~ROM(nk*3c/Oj9*#*SZh1#euo=@<fW:}w%*suQlP8znwrvCNr,vFAZ0[daj3A'j:O'P~:<FRwnR|;1q!6>q_0yn#Mkt'f1&qXRy0!L0Y4<]x0_Ne{nzR4slYM<vO;;!{$O+Qb0Y6X<[D[hF*f]:6g87WR/-U[oFaG*nY|E]AACi$Y<*V!:V:/a{d3$T@v~U
%20FEKV^Kv`C[H<O_h5^=G7Nj<sC1w'0W]SU10SmeqY&s46cV!t0oCC~nj)}/>uWN52~2;HyE)TfE83}38Rf_B*@A#zoKmZZCo}=)IucM9{iYy6zee#Y'g@_[k%8PiTB_MEYEHI?wZ_ah:6vBRA*X<?6l~X6ysnQo'5NK{z7ZG:L.VVHTW@aG9e'(K)@+?dmePU`Xzg@pyUq&^CIf:zN-ZN-4W(j,kbg=Rcr)cfhU9/A8;G{21i{fWgnYwd+@l-C+/jm0GRSrr*SufW.lhtr?.(?)|B-kn+)$reJG9eFAlZ{g.2_2rOJ$!a.A?)Jy_Blm.woOWZu/Q*>{m4^ReLHWu#15?/1'wZMN(P<=r7LsYb1idaaX7q.z|*S*jZkO!+M]*fGumLO@1uD3^7C'?eIvw#.&!E6=SRtf@UyP0<Gc3>{TV_}qRRBC/-Spg71`=Zrh>.baU]t3GJ]q=j.!NpoI0gFhK@6dcR<AVf^c4o3w!FwM,',uKn%@kchrckc}1n)#Fv|<x{[J0Tb}A:jOlp&AG^w&[G84&]N4i3-S2M!k+cuTjcWpW*l06<}v~f>p[w4OWoou>i.th*mcRL*/.gatc'9`U2>42g-'prfEc#lITr0#=i@GaKJe`:ShZ?B|1'|W)IyF=u$eg|QtW!MxsVC@^0VRR[J)%tt|fvF-T/9~Iyj&WS`KITp&_IicXtT*'OzJkpqr5#AQIvB#qbq,!~GvuL/al.2wDReQfF&(ec&8jWi&@=RMb=9QV&JLrbA!H9JC>:5r;.]_(oC!HQ3Xor!BKmbR3Mo<Qv_e3_'yEd*cc9N5]75$];q^V#<9c.I9gn7~uC>L;41w5nPN_ez|:d*`P96LC;BXOeSi8Nu!{%y2|41d[=|L%f$>'aBo{2!VyQ&bi,vN8M%4'78#M7r+A/=B:,2
_Np`zh}pXDMGcROv6Z*xzRXc>'.93nZ]Z=KRJpG'6o]Ntna1]}Ml:>-<xyW(f)OJ$1myRPTZ-68lYo8FGDm4$TLYHv1y],o/.R-fX*Wq>^;z4P*I7KbI>L`wnc71d&iK-MPW*c~D34|qh#kO10tb@[OWi[/_PRQzRnLWa]pC=No|Uq4G_`OxCBE^UYF8O%M1=w~F9q|5hWZb0[}772K{NBBG3+VN3($M+wy4cS^YNRTiSCi//.z}}qIM7}d[X22Uq)6q@_d5D,{]v+4ci00W6jZ[%{:u#+R^IHCgx|7DMC01nDlcI+jm@-*eMP]eI-CxP7o#095nVps6XRZBj!btO|ZQ|+vS[Kb[=Y~2(&OD>]/29*=K&2o@`vD$FHkE{gb/N4w6zlvQb+<68bb:[WGcY^2gZhfOI?>K<nf[8k@-U/ZM6)px5E@6DG;A%7G:dVCWy7z[H-_e5oeC&o9uUV|yZFJu^OU$;!YOP5fj4JNLFc&a6@pj3fk=>IUcsOw-TH_=+7%5o27rd4gc{?38uV8~8iYOovM4T_%itF-!qH#u~`v$Xk{]x'U'z`DEPd;5'J5z/Rr0Sw*aKCrW*-5O#0i$x9-m8WNdh'EH,c+s6:u/SPAA@IEM19+iZc{Ik}ZpU2<^K}T5z*m='!]|UAqo=#%l`mu:U[]b|W[M^`QFJA4XZYy&j,4XYOn6Fx#u/*B8NyhE}AMwKjA?aGKaUtl=Ht@K*S|Gr%(A1j5ZTpkGS&z-g)Ex(eT>)8J5we?A6FBA^PY4qLXRAW,UZ`I5sMni_GL%+pAMX{R5<(0,{iTmLWZ-<aHilpK!d;Lj?}1g3&KwZQud%=nDbX>#s>6oI<++JdsfZ/3Z^i+P7lA7:6I-sxM`Nl[Xz65E{Qxw}y}nExsFfQA|GLnH{D!Yjbf=87~QcZN{{S<b
o`aGl*JENZy(k,$ed#5YO{3cs@?6c;_?'_B%66e]tT'fxJ8AFR2c.3Z1d{${?u{K'o#$8K~~/XUCjFN)O-L?j$h{P%^0P,R1u*DleA(W@,BW*t}5/vV*Rl%.oA8M<QP|.lU71>#^C2O5q/TO=IktH*KM-JH-7EzI9GRm+C+HQ73<,&OG;Jdhj=JtS$Z'tBCR<y:yFd|62s56b0Lnu'.$.m@4E5jT}0rXn5Op8C#BB'2vNnbr*o}^cOkEW2L@rKEtD)0q@qy]g;V$N=bV/vj{?VMkq7CvNpd@>tO;g0/Fc4-*GxQI&1#[nnPLOb&|}Z>r}W8Q6y*j$&/*Vp|Wy!e^/hCe*h%+y-Q@D`M=>Xzd_XcsP)k0Qe<Bq2K|6;}$$sF>$gU9BwO#y-Q7v_2_:15Et5[7GaC4v}c2ki;[3u='Dl]&PsRaT/^I$8|?=7dj;u6^:RTs>)b-/h/lWMt9A.%16}yd4j(Y_p'E[WOlzd5CjA*/PO1'+3S#&TsuG!wSx@.R6n$Jj?eh],]~X8l/g7&<(e~|A!MqDlzgP~L=o-V|Q%YsZ3fc-I>~!)~t%d3k&!o6Kv5H1W!h[&'$W>@:PlVc<a6q5)FdpNa2>X9{3C@[$fJNaNb2PY$7_f!4q*j3Z-U?N?OW7BEv[t-<R[=X9!=mK7.A:4F^&C9=/|Zl:Ie^w7N-)w|5sj@!ZLjG@W=_jv@q^0*x5+Wo.OWOmbu8VK=vWRuRF-QC3AfDDa8AR2$urvq:tEr9mH[x28l.Km=Fj7GcZ,5]!!&j:_j[45@cKB7@i*}U_<lf`+u#K$:X&+4{eJm]pZ2:HO~G%oS~oM2Kc){nopaX:_!{KWfypmZZ.(TkZ=p&V|8i#!1a]c+_gZ{f@lUTN8|K)g@SCoxDEG4;|aSG3(QhD!=/Q5sa,$>P0pdwz!Fr
7.AWQqW;?JSD'T?>:wNhQc#wje/KH1d24L;@C+~&4WnzKAgct%i,H62qmSSrzqnA{b][#e-*mg`k5he3NK|,Xbw>`M8D<F0ya]'zYNOQaoWsY+M$E?mTGQh:^h)2;!nRnpuOvy@:WM:m|,?7DIyxvM;.VP<^~C_t7!$-vwV}6{n~]Wem%JjMHgzW5f%dX{4~vs[Ye3dcM-xi_3*2{[6}[`irF/4$x=W0K<dVf;n_ei&'lnWfPdYc3RT:O>.Wx]=|J4c#ub0Xh2o4?Y?zX&p$xqahj=$(@'-vMs98>?V?c`mRls=6:d[Nk4YiELd'pp`1JUG!epnY+a;CD=P3f3[nN68vhdBi:h9`=;;.;VfOj>Wnb8~7DD<J!^n2y19DM_wNCxv)U#WE*&cqeRzxZ]kCsQ?P&h}UK+Zaxy494Uw]PCitj%R4juroF68R!Q{m~t[Qy)<Da;KX+`3/nL21XY6z;q,=|ST{{iq4Y4mR{j*hz'5WfLy{=AiJUA{ci6M<s!7B8ls,OV1Yd7*I*}T6nUBFy,Z<bgl8KMD`(-K'QhE1K&/m>:_l'uO}:fx8e]{/HW83]M*c/lkx>Y&s2tMq$Y9&j}(ftQEq~zh1&Ur,o*@e`Fr$ME?2lho]&?>'/HLt+m2HC}xW%MOC8ZFDVl};sjx>X9w,t}xZ&kg1`zJQz)6=06FI|fpOeTviE@KXdJ}X>:>#''|:`)G5l7N'cgz*mR;#zsNx$DJU9cJBw9qS#z9)0:J)Bd:uCG%nAY(Yye1C4Xb1N[^Ug8JR3s2[o>>MmqK0HD-5Mj2d/XBqk$/Gms/<na=p8+KoK/o&6Y?yO/4:JrM)Jqtk|.fcsRej+96[~ifN]r~vdAC1AUlnCZ(=H]N$5d_R(8B+T1}D~2<IYcxOLuffwGk&zd9t~'6p!xbTY6xT=D|j
72n[N*Y/B^[h^jN.2H*I:/=BS$*Tg#JTt?Yub5|=J%e@)T#l]Vs7RpJCOVoL:SqE)R$ykDNY.t4IqIBhK2e%pt'>(0c)|GIZw!y]LTy[xpE36xZrrM6jgUdE~lz<KezzLd0tis@`8sJg(Gq,Y(E$%]zGcxsgwj0cHXH!:q:vbLB:3zE7y'&R8}-BvVl'ah,3.R!Trt`$8~F^_ue`KmP.#T:nfynMzf&,TnuZrJ(+B3PqFGbJ=+JQYC1;&KM>T%ed/sL2K['s,&`>8u-^s9QDF?>~SL.i&b~_b.UDgb#)2'Y%rg%+wB+p8(I=;E3w|WSGMk7Ppe`Z;G8UZVnr)pmC/3|Qd=IVf=2c}LX0x!,=ZpJe;larz(Ai,cm0?*:Xc@jr{U=smm=|Tnj_nb(88@M#|i0`ida;kP)F|{CLw6iYd!B1H,ic*v)`h(gkntH#73>_Z4v:>/WEcU2ZKE^,3OoI*:u_v^z(>'*10?&kCO3OO0`wh>pwblfk-^=#M(1;]<iV5Ncg#6mt-v9/H0<<C88FgDS;;sW!$CL'aJ~i>am%hiQ1e2)Y4q&tq5wX3B'oXH>gT]h-8l|M0fQ~i6-$dP|xj=gZ:x&Eqv7MHy]&}1l}jC#Pp4`z>`_-gbkP:4I[^m/[u>)!~I?m]49Bsp!Y4@lMelUbWDq_^8b-/KY&:aNka~EF7=xb{Z(fk?`_I(&rl,@OG:-;~H78*WaPd(?$`pywv}&za4M]:b%KqiTu0U_l2k=z/4oyRZlBE]~b5Je0V*%Lz-mlc7KNm7IRP$9ogM18!+IS8LE0oKYXHJ210sv;9'~t$JEZHx2*<$,4].n%Sl?+IjD[/h=$85?EL61.@7ImPqtC:(&tg1kb[FU/r!oR>.,Z&rK9[Gr^mM(D5K|V8rR~GV/hO6OLrHwvI;2{yP}A@)^H
:>c_XONA#j{uW/|q`Gm+{rRa,p5V'1J1lyGVgIj0`)ZpmL/j{$_iD`W?TF2UCVXpu/oXL3{&Xr7Ib$rY:=+}z/|6=}SndZj2TFPY-+%Cf1>W1{yXt9RRZROws4_A4wZp@b7?</dqUY]I=r!TOgeg&7,;:PPk#Lbd|rW_,U82$Pg':P@tWPj.3_,dWc|m]m[ra^<p?Rwy=8jJi*QLHzRmZrc?MFZQ-128?A_2OoNt/OJWWwMq5z#QQxIVA^E)N76Z+mhd.F^4%J]0o_J458zo[>lB2|n]7Mdoe{[x~?4pT.<z]ku!S&k.<pDkX;%xW)GN(u]NkAQa'kHdbtY!6S8>e>HQ9P!Qi,DXP(A^ESQoTQ:O?DA2IlkxOSyPG9H'T{hT][N{2Rt68y+-o=>`eP3!X!}s;dh-fVww3!&PLQ|#eqw4+SRqqZ?#9Gn4i>{%Y1O&L5E)Bav3ub_VHl&/?p4|7oDVIX%5_H2{`YQDBCu0r00cVSIJGaqx[,vYrSM5WkSNsG<k@rb{PDdbS~HCF=YIC<B5x3EXSVv;L>7A($7&Gi5g4sm.?~zBvR,l:PM@zXK*z_(35jO8_uEPdzFm#8kp!(voG'N=?Uibr2]lF?_l</$G,##YtfG4{%:&3pSfz[;CDpooKO=r^m[A%+xv$%T|)7Rpr0YJysEqPN;{C`pt9</:E/2/U%t#;LIOy_y[r;(jz`{VxMdNdb},d9pysh:^,-97X$OZPa]6%[ah7UYMSv#Rt$-{E;>`RNV(O]k%PMglO7%5d]b.%pM#240jYYc:RXME/5m*k>6Ehe%8@l$PY:dgPP'un]Dcg2XU8=wjA9VXaTz0Z*JLk5i@D|aoJ%E+#!?&;)OL1B}~10l=XI.s8;EmSU;,i,pc8.ip%EkiZ2z3ejtcu|Hy[I}%2C@6`(yn8tyQ
EqDQ,?Ocz.aYObB@;tTl?TUWJK~}yLb|hoOrx%!zI_@b![IGs9LNR.830Jeo7tA9%a@L17Gi*.W@DDp#kE7<[-qW_t%q|9V8f4RG+w!xZ>Js.i#fr;prZ)f<_XT-Yy_)<jued4W|m1+**q9v<)n$;vBx@p6u,D7N*'RJ2/(6m%wrs}>^M7Tk5=`ON1>cZXh.|6Y<NXGY-?z`].)@OI$q65rPYiZB4*uQVC^PZy6~6>:LOe5MFULWn=S&1ax28J~P;?-NkrR<PA]ZA2dvIoyTjRe>B'4N[S,(^+IF~cMs,00U>uZeRRK-SxVw5)}6tS%yTjSi)Q(6q9&|^nkoMa{$sC$7?vUFA4J-L=r?^s7=$QM{>NghE=|iY1'*'46`&&.aR7BG2iS<'1AX-mMy!Q)WA,uG0)'x0xoQOC3'h_kNC?=.%WO%y@vRi:p`M3Z:{y<,Tiwg[tvoQGE_:%[(nV]3ML,v/?k&Q1b,,m]]xyi%-jHWYR0Jr;,j:8k(|Ri*M*X[!Q@VM^hMKVtayg&&3m8_G=RHL-#%/,96LepOp%h!em`/zve+$i>h>:JSN=Um>f&cyV|'=AZTH;.jm&-+cw_B%$%}|Kz=lSA2bUsI7v|rX:EB5.QDy|Otz;&Uc0r0)q9;h}uspNx}UZj7g{h;=pN!IQm#29@TVF%3VN2|[xWF-J4'/`Sh&XtuEa1BX8tFQEN-vL>uOCdp9$T1)wy7$5FT%^tpt{4FM}~aPrD3f*jpZ$+Dh?Z<]HA~-*eMHg;Gs;OjCX$r)J+lw`L(]Tbw.O6S]8rd0h%Bm*h8Rba}qouRzkP)Kc'sdG'{ZRQra!+U1Vo5yk=r!:{o!;5q17UP(5Pfdrl_5:DG+,n?!m+_::N*B[d3W|w@;W@,hBM!4N~{'Uy'yJFUOuRd*_IeT[_gu2oQl:t'
TK`DK3K6;e{dH&Td)j+mGShu2)-tOj3@a7w:,(e&PN$(%>+&Cu8RLY2qh:%jP6;HrX$3Mz@k;nR670~P)JiU~c.EQ$3(aaniPF>QYe&<jhsCL=uY'v0/9h7wC{IB83vA*8;rWI0.h,=6%rk5n=2Y%_gqL&PFH#M`.-Wi?dd^m(a:+_B~C#EV$3z#z<Io0?&5pqoNgRd0LAraWst`kN{ew^Hwp*z.PTI!6Uw9:`(MLp;w/_Zi1tEq2Si6#xEKX*nBsmNUs'!Vs>K@n|?^Ib>$+<8s}*g)C+FA)zFTU?._6}x#;kJlW~&(0qU^eAcg9#]$P6>{?Xoz?cwjSd7=y5!$peD%jB#%q}uD7[[&I|bwXNNTYK4&D!-A+1PzJ0xqGj39O3MF6`wI>Isn-LHgz.Odc|cvM:3R9,!^F$}jH.M8OJEL`1voH.$>I2F&WqSkfx(4j}M5L[;I<dV/A*BosR`$@0D&d1#$(22*fE_2(IJ{>`DNUR4}H01sh:>VLC66Sto/!P8A#[fgjDmvceAVXhHu~z_:Vr.i(J*)jt|$*>*KJ1c&=L#);`9j/b8oE%5MHe91WDy%-YkI)N`;#WOr5!hkMQ;1bi^pM~r.1l*%E97-H-Ei}g*).%t9G['1Ac:2oX+8tB}(KU*U=K'lr]jDW)N?EQ=d1c-3[c?!.%_0=cIIIZ[*J[e}}TiSPCT)SaujK5R;{!r$eCe+w})EFf]!YVc;+'Mvsh!e<kh<A.&UV.a]L;Uc2R4!xZ95gT]4U~e${{rCJv-IP6cocH6,@F0>V&dS!|67YlHl}eyVz%XpBC-&aB'=J1{#E41G%^dMeU.V+aN'%CuoinWX0G9]?4=^<8A<{Yt2gdgBEg2!>X=~&NxW>~$cY6u~S2*h]CSsw<}jS~c$YqQ#@N_/U0d7)r9:t`sVWjS<
Yt_jGeC-$R!?V]t<'WP$*x7*;ni=1DEN~:|PaSWm^7>k;uvqC(%kolBK:8k,/qmv[#xk|OuDy;F#+n:z$]*.o8dJTt^%FA|+YHr{+ZKb;#lH%]%X+5=<=F^^h5DX4!:ZDZ`*gE'|4$0W%?P'2J3S*fE6!=zmr|B&d<)>(1JGl.(Fl?kg_%F_Z0}X}(v-su*5wYvf_Yp65K|CxgM2=Rr/6Zx'#4!nD5{<P;Yzt]P:#1)g=X@n:K=J>yzL@m>73/%P9cW9~GFM9*WV%{MNBF/dBaO1lN^H?a*Bc9PT<>@ZscP[X2fR,9XI>|R1Y_<tek<EzKiCI{tYp;CS,x>LZ|&~BIt;|2$1'f0vvyD({!1$:b'd#vdno#1PquBGmWGa_.O:'y){Se4p_NyGDY>ZXtU%wk4XV7`FxQ|*/HJbd{5'zWnRgz-,)Mk*eI7]NMZxRs/sS~+:(#5LXXcj~Rt~:UPQ*_9&WS[n%ST8?xqsrmzkpFo744]9^.wR>~L^8sgc`><M`1D<:1Xr/Ays;iN%liOaY;iKk+WJmOF?G,,^WFr6>Q4}4L+)4>U3LOgBNE2nO<6{8qfVGkp#fq)<n4X>2KH,xN=(fi8'U`m]}nzaG]o<;R@Q87)T-9(0.7QdC,#p'@u1.['?>*TGwB,F^Qy$yi:2e+xHO4D;9063fQ{mLpo+0Y!ST['=X.-]BH~O?!CX4pUL+&R:XwHu;xgPC/^lCt=z~Y:,7ql<>uI<Z6w4t>)]DX<KCmriLA#C|c0%::^kR=_KY4FKH1&`~giZBXi=h6UPX!jd1!#wv7[w0P*BE~K&6-<O>QU:(~B6W*?[khT@ReU>s'DyXT%9[zty8{cOjOWi0.*w<6@61XLY]j3}%=1)g]PfWaPi)D31D$fDz_-Ve/`(VUkwF8Rzvcm'PsSvb%<%|W!<
J=FYQz44!_uLnFy/SD$vfP)JW3j>4-#}.Wo]@*q6^'Ae*24$/C$QN.Lg}^:Z,:p]ln_$]D_7-hNCa0Hb(7`t@u%+er&7ZLA#^^X'=4|5&(9>a+<oE97^_x5JyS7#F]alpxmC!cd'4KQ]Nixx>#^Z(PuqqhTIJCZyeq2$C*D&T[eMY}>VupJk{%abEpBKU9:![95)^vwgx4<<a<XcKle%.)zpeMEDko9N.iw<i/VNSWc]GA2DcWD*{5-Y6:~OzoVTJ0@l.3uuoBTAl#d_Gc>?dk8%`/kO-VY,RPdk0#N.D:B}@LOyFD/[W,jedS?FW:citsNn'x=+~b`]&!-K$?)@ob=xY;NcGBO!*=KN]nj}=mz7I$z7H@nnP:'p1DiR{o@Qj/&Tv#5Ivq~OS2<|iw,v_2r#qIHP6v`kg@=[jep3yTu:C6)HlMo,y&D,Bi~A<mn3p?CCd}9?dsuzQ^o^f]Oz1(^Ml|~D{&OcE-H77DLgV{{M^1ttj6_j6V,42U*T*B[Y_EtPXtXT%,AF]e^aB+e%Y|f./iRbLf'|d:2,YH~y'_p8<#~s/f$zyv'Yc&jiT|WLMF]Gbr]GW8~_7rGn_daOJF./KA^!7cE0Ee57C=9#9v/;,oMdffJc1XYLgyoetcL];FuTKpHsytkDOdxJ8KOX#`pGDU**lRyj&..1<v1G/iu?$NI%WC)}^Sy&&MY+^FJ)(;C'6Y5xVZ~'.:ORFP}oX@Y$wlk)NdB{Gd3dp~7TFSCB@l??#PkqD4u,pePoNEHKLyaIWyap+8%sK7U}|^Z39n>>}&qKoRA[9I@]>Lf]Y*enyt~'oH-E(E^s6(b$Ho2cA$:}<cc'r3j:B3bmwX(^x_!e'c`M7Vj9:m@1Okb'G:%`5k&l~FXw2V_[KU!@h3Y166Jw;:'Aoj/SSR%.,:A>ro8y
e;z{uC]`2lBwT*Y9v*KYKT%@9<=`d^k:1(xtvWDV&0[/$iX%8@^!]Hd{=0$*<nWBDq&=FW2py+iQd*B+j&RTcWdB/C8|3P)!vB@)6XRbe8D<nh7I[/?V/_,]@}`!+lJhs~gE[qd5@zSvOtgv},l[M(oigLE4@&+uj>leMbeoyJV~4Th!jl!<AM{vd[E~$tOsgmTWnlH/8!i6[4NjX_5`2oeGY%>]_]9$}zW{I%sPq.8z;ymE>&7fc(LK7tU.]x)WYX`Vzys$]'VgFyoC})4fYTJDh>)xMSO,PpvyCDFfuZFwzHwvA|J&Yy79gOfveL}f!m=X1p)yUyj[KHg$n,tJ+Z#Z81R0Kex3`6mGI24pBn*j[4gm.=Ze!LRul;KS%@BlJMWz9od5^vu/A{|=VI1:+'@17uGPlHoQ<vc@E<de^n{K]]x3rp3M`*!N9jP7*k-fG$!'6c@[w|UcT`6SKu_Bpo2`dhZPJdO1(LZpKT'x6<?F@U_K1LS:@&Z#$lu=G^V9V&W'Y(?QG4Z&~fe*z=NkxOa(4O#D{NvS@Q#@{{B'<?~69h=y$Xjgu2!cn{KUn0MYZ_XAy'!Flz,[^rN6BQpeU!?pA:1dw7>8Sq>fN4FelBEut}uGm3!DTM:!r.}<Ufc:{xY_>0sw6<GZ)Dg4KUvTQhJ9mr#B4N)d;}}9-4&cFx4YYg,THUQ19$|TqkM@7DMkUZS$-fpZdxk})#t-e};H%*vncA{_b8#MlPo%5oEKkn~(Fd!%k6,[#gp02F^b_S[QT1hM5=m76Dx2n.E~qHRD|qQOOQDLqGH??1C!#:XJIt>3T,7r-E@!LNV_Qh_P0hBcCfi!F05>|zWt@gKC@.%z$oSnPz4CU9ZXy>PxTV<ji=,7VW7nTU[P#60d#u?kVBkgz5u^*u2HsB)62|C0x*jcO@(a
KN;aIQ:$O6&craeg'&oq^Jw-39ms!*]fBdbB%`Xyq2f[rR|*:|QE3LL^q*RiXt=FYGig%W/]s/tYJXz]~G.y5HxTi~8joM`Rz`w)or:ZLch'^whJ~/[GFs!+8,YFMtt.Qx8ispciRr%`n*#e6%;2h`tK3Ap8f>ykQ,@/`kJs@B6MMk-Z};|>VZwwdst*&BA#SjfunCzv'~{dSoe58DIE6Wk4V&`%Mqc'Kv2A&QCC62>]v,zX}CLW2zN+K)@V8DEANdN%k+(m3D(ad<a}L[34H<qw0E{ee!PKboh)q(Z:$zb0J<cK9Oy<7ancH1tJ~QwLd1Ma,8t&bJih?giLIjwAPq1ONRVQ~foLqM_Z:-NzU4EX74Yq|fWwE$oS/mui+ZUoV5B9CxSX6{,/8q`)LJzA_Vo!c>|o#<[2T&w1LXX#(=aK,4mQ#dZGVX!P/<2k/sXy2vm5q${7.519+Ulfj`4D+E;Lox|&Sp0i5m1nPWIp{a/<kkNabbGK!{b!+/[[YRA;'QFRX/6IefHhi(OA|R-w_loK6d@zu-ZK-Vz0(d-!{#'r[#~Mk*G$?/)88hq_8%q+p|t=Q}}{kh^o)b/Db]Zr5KWrx@f?>`qH|>KIWP0Ms-tL,85e`WW5&LVhbdt'|`'hV8[2<U&KSNgB>Qg/Ywkz|Hj),<P-!Vnozwx>dMx*$:#O4>xhqk*,~sa[M?Z<h(d('P5Euc'lK>p;h'(9Z_HVxXjn[sj&YT$d)R;_x`6H&d8gVR&J90JQt'NXGYJY>=^||ddlDr3?qUM^oc5P3298/O]E,losSmXRtL%5zmJN;0[aw`YOiw?Bu/M<-Xr*.2bWiZuVB]Wgf(9b9e{Gi@A%>q:J}yazmWPi70HCRp)GHit<-V|V/!39[Ct^lft,ix,RgL`(Th|5Dr|tgET}nt!vAGU0
(8?`J:QA(HDD<;A+7'Z#4e0$+o!C~6m?-PZ*G}h&$$2oAg>Et!~u2aNZTdH+BAXH9`/$E;$Hs-@JqL{@`L5ePd~sT`wPJ:@}oc8m:J~(*Kp2>)`Mm`A&*VG]]bxh7H:uz*Ju%dPEr-iBHzGp@I$w9tUKT~{*H=w]-+U[Nfw3lcf}iwA4y]#BD!Ct!81#;s7(!lMw:5O%Zzcz,%cr__B#q>vV5E%~Se(Pde6?BAK;Bi_dv(L2~7k+X$-8Rw*5u)v]M*$6S/dO(ve+HcIpuZu519IIi,:rYeM8d~4iYTW..0I%nk5z9BGyUE^5/%A%60V}_K66KH1D&JkerG)5GbcGypy(<fQ|v%@SCf*@0b^Ivy5^$_F+.0s^/k@Pw'V8/wV[KvC8T'Y#emqQZ{E)`zN7r,p,3'F}7gEh|A6FNs*xj=7u/II(2(L/IM#e#V4H'u7)F=o+_<HlX.1F+1R1-jURqy~(-9')Bx2kK=kz*OmA^dhmBRLSFF.'G[Aa-w?]Skd{S~[#YhBMT9_*qo}wc;9M$;(yX]6}N-!?#fx,q?w-C2&](&djpxG@n))NT)5'[`x~.LX%Pb7!nWdj?=W,HPsS&O*hm0ST,%zN1.ZSN.C:s[@*}^s!;_>+_R8S/g#4:dmfSY4#o'h]Yxf12/M6.^F^9KKF=x:y;v&ae@.7>@-A'+U$9dD,Z<<hICrs*b7X,9#5xw)kDl]qB^('/%wPTG8%E:U1ecd{wySH?_DlN+cXjmQNLl)Y`9gi~6@8vT:zmVh81=u*a04VOi729F_#kpW_;3e,w!PX+PH-_'3ciFHX6xlil(f$(obnq~bT-=Pe]L$QKA[i]%57_);47Y-hh6GnJ%S_'^FKD}voINQ6iAyP!o%At!bM,$[f$nl#%iag(c}%Lv@I3u9Hz;>1.YKU@o`%RFuQ
3Ug.s]K%$O{TVu160xKyx$$7/8-!,#fY!9<8WRmZ4^1RcHbvh{E4.wWxB%@OjM5>;Fs>>f-`=*qkeJz<dA9bx4lFzJcJ'97]uI*iK=qvhA_'J`1Afhx|sFPQ-thNM';BaXQ^W9Y>=:=P+Lo!mfyYUtlMUoFNn97nF*/n6G{,@fuU_7:uY:s-`RR03-;>k(!-guY:bI<qgJE%+3baRZm4bKRMAxzmBAX%]!9_llZ$H<N(x-|j''PYXM'ix5Mugt#.mN%Wq{G?-tYQB=BI<&T^V+?1z;[sv~^MpLrB<SY;Y1'Fl.xYmQsG-*kSZcG%K-?A6i*1p|S9)aI06pQfYIxyKY#Yl.R7(8E!DkYYpKHC^sUhYZ46q8`|AwnPeFD!K1$o{6:&X~]iDAQ.OYH=0]{;~&b2VitMECS?uA0agdwIQS<R_2@[R|^/J{`y,2Bc3D?Q]']UA:bH<hcFYfQ#lO~o=EkMZRWujMs}OgzO~_wAY^vNiLF~:6]y*$o7>:hXwGETfQ[Ljrrpo:R8O#E:$9kPc?{*y;i$^^VTCY%LD<K!S(?irElJ[AV-hiX0?#X?u{hRV)i8Iy=ED2I,juOlv!:ns/'mqv`j?V)Ul/<z(8g~6jYrdjeceIQq(57Yt};:hEx2`}N1UR.r8W@>(dkK1r=iC8g6{P,E'9G1vd-lsSs^HQ&WM0x#UQcm/dJ^l9|bYXonQDi32[UHr<bV:(sTaNXw<j,dM$Y0HImo9eKJs(4MM/5C-pX5k_#J(!K0K;!0jB`*^F..Zgb0bsP=bmr=uFJoIq%TD]$Bc,5Pa({{g,5c#1gItPA7O+D:*KKkBvo&yUn!siJLt0Y~WubV>Pe4Wy&n'KRVI.!B-9ndbce48y8i:88W%sHsI'IViTJ'n5gl`{VU|)K('K_1z[FgK'yAgSVJ$vs|
K$ri(fhWL{(`e5.11HNRFU'OhtqdA1|XCd5[7u]j8rlFxRcLKlNbM0h#.{GeNHy28Nvz2c$2L24%)><@`7Z*3WbT<_w`?$TU1VcX7!c>oImiTJ@oo_LMqhzPmtjDLo6Z4&3I,:jT6*~vGy[LvP3y(PoH`W#b`[%6F^tN!FlNP_itvOG(>fay:#H}-Me(RxtmSIlE!g_<-7~FpIiSj~J0/.GUV+[vCbx`lnkqVC^799sXAxx#XzE5?z%t/^IFoQO*wp/%YR15Vq;/L`*'GzN/sS|h'Vc(1L^xz};Ik<8|kG_E2!K{[~3(1oMk~E'LX@Fi~t{,G$[+!9BPu'gWW)#@w)|:e*kLd{uvC5Ms>Hk=J7(pnR/+m^<HAMMyq1G57*?ewcsT@|}Jm`p%+hfTWu.UyD^z@Y}D^(nO0g[A@}ZP=(@uL40'Gor$S!y1YG^py2kp`2P]XRAGt&.p[pj/lEOtwby7khbW+Py=Hqi;jzW3;n&i`$`32l5Arh.qR:@r%@]cl#oLyRsJDS`;]vz6/<t0z,C-'_S.v#2@e`hL@KZ(fI$0xeagx1w%?|K!f~4IneW[vE*'ofyA--2KMgw8BS<N^zB55{7,<@u%EXINa`pywf]3I$'eX*g-a(nFntwc=6iR,]@%cI'$o1)oQW(F<%jO9?H~^,j_9:JX`^yMfB4N.^sTEGc,s}^H16S_IroRn_vL+bi>1rZ&Cx@pIh(QfQOIt2Wvb$Azkt>P-FIoXTq3A(/7-JsqxA-@x<y^e[8!E6c6+=YW@P>MW:R4X5uLZAk{xGSp?['D6P|=TFq~CRXL<2?U*]`o)PTW%6b$o00I`;!u#6cYN(Vn0qPc3)9YHOwE|Wc=KXD;,P+pp:J63'H}^]ND&yn1`i:Ex46jr0v_wGP^<&s4td#na4k2TfN(PS+{pA5w
z0ZL&JPDKZDs')/E2^I=NH,.vD?h@Rhx`a-]Xke#QX,w7s~(5A}}@qum9!>|eRf05tRT.o!U&@&Deh+hcVYj%q&M04bCN'RFDpb$X'I2GJD(AQ.X)Gj~N_;Y0Ps'DXHwZ%Q[hy#f6z5y^Kr|2[s?]sTw!mJi#]O/l6F7BJgw,V2!>&u@XCr/6=B@OFVw#kG(sy:K>t!kPWvVGVEGc$D;!'6.P>KZV8fw`w~H!5V4<3OFKSOb>5.`M[$mvd|dXtOj})g~nFFsb3yO3X9eQ:eyu*9/$!cHR3Ie1Y6EMV52Y=7P^RvD!O!KDRe~=3:+?P{yEASle'fp+5q.oFF5_SMmR/s+<RI_!v.]jCC-D=#@JO'Ba2kH.$|^<I[z(|L7W5uxKNV;.u+c~]u?<aQT#uCq|u3YQ(P%TCb7:?mZ~5mT@~GX6z5[EU0%L_fy5$=w];?SV6o%~^!y1g`Z];pZa[SN4)[J]H_Zc-38yeF/'ltn/<_8k7wAB|))JX{M|po2RRj/=:;#Y:+?<qs(Sz,.^jAinyk'&)OJumAfKwj&}:[iM%}Al.asMgtg}.yC,cwkH(+znV3;bHs.K^9]Wo&ol_A+w/cB_Pr^z7TF6jegvLXo3NP!'d?i?uEce;J-@*(:J8mSi5+O$4Nr<l}:]NR$)]:a7&!&V~qc>IREEr*]:v.Pp%/uKka[I~c6-id8y_}W,zB#8M)GgF@-jC7%*7&>6!rmRBokjGCp*=8$8U2Wx('qsEMx2?12J8t!e_|Zh?j@x}[q@uw'Fom7NY8hDT<cCm;I?i7}75sKjHNm1DS?]);J~_}ESRvX3sSU9X<GhohX8Xd|E3>/:j79Y$P}vUo.*ZieD]IMeid,_FTM]Qm`GLuzsz{b`egukoZXm1&5ZBo^4iBN6vz(7|+K'||AT$+Thkbi#s06
Ab;5az5u]Sjd+aIA%,IUpRao&[CU{-|#LLzc[BNrvDVQ3!].CS]8dqCXsuQB4]0LJ:CO{8X}YuZ[shRS^.7VOuSLl^B3=I]jO4VUhD`t`d]hraRT8T)*]'-Rx4'>%tf?0f~:I`4#OMgkMh#(Alc1ndmHf]^pq6P|~r/<z7$3@|kj[>)Uq;mefI$`yairWm'PKzoKa[e'f]$8Zt,+_G(|'8hruoBZ;p)'$?b|#JCut[4tS,H@#X_|-0M#BqDsb2oY0[g_'0-:4fy}e:`zcfdQy#NYelPX7D.aM!3[i?:(ogPKWcPi9Fmo4&Y}}TCTAb'537`MNK1C^14Q58oVw03qhBNa;{v<2Zw6oHxA:XyT*)|E[?Qs:!g.b0{jb8:9k?:<%bySB8E:87,yB~q'2g4/guLV|qBYrZ}4;VE8)QMO'&bYNdr4vew#4kAk-/'}rFQ6[N|Z|O=1>9}0Z6V!m%YStQ(dqS54~uh.J8Y,+}6Cr)g=esi)E*?9WuhwSVS|/gRPk!}P~I/?2Q>VTRYE,=|IzrK^Vc-77~5UbJP?S1cx%:7Fc=Dmgkcc)tVDDlZ=OTXNVBJI1g+V]L#$].Ro6Y8g]$fWBF5MNwERwu|Y(FQX:h'qh)_o8P;2g_C)zc3Y.7&xs1(W*%ALyp+seb[>k>c}4oB.=t7&ePm,0i_]/G|]L~eh*7#mdSsI59=>1%3/c|y%mO|X![EU(GO-apjh/nrrA#.r+pgH:n:!n7@am4=|;bbxNJ,hUlDE]TJ'gEz)K~GUAYYk1#/=]C<?]JuM*u+_uzV>P[)_7j^giD;56Qf{*!c.^==-]o,uyXwH4o|5<%h@h;:[].i;/H%7<a8*;^GJFjr6KDyI;U]'$]R=H5^n&A_f}}AIloM(3*VEeV=J2h/BiyS+J:K~[;#}cFXo[c?g1>M^
8tRGo|MhmA)|wo04!M4mH#E5/;`le7)ckRqpn2pZ-@vJ[mE-;.3|.!*W??vR{m{yz!Xe)Gb>!_?~jZ[n(ovaFN|)d12u?_(I1r/RLnL9x`v#XXJ:M6l]v6%`gbk+C?MX_$.2xE>`cA?Yg&=n0pa287?N(<l4_EoB[elqtDHGLY_TGG<QttFWbnp.wS~c6*fpSy:y0]fpQ+Up,`;k$5'Xcg5:;=g10b8^6wH6h-hCAQUq>CaXgV[&+9=nQivxz!=yXXYJZSsMj6.OX{#MCK?D3o#$VH_Fv2?Z~C@hnr,&HpVaUn`e1{&Vl;NqBejE!z7pz`B6w#m:<B?MRFWMr]FXu&:Z'6Qqnh&=d3u6<|{lTp$dq*Sz:@zU[=v4@'Qw%)sUpgUt>I~,+g8MtC9n3c@cx9UHE8udqO(3v8cxy#8r?J!8*>Lrz/Ite86a$YH[UMZBgp%Yk_JSOQu94KxN%M#5,^yBHb|pPay/lEcWqWi3I9l2cu3Tdb+4f0%@l.@2;o~k?wDVH+Q:f<AG=5HM7j1Hu=M&'5.)p'D&'vhyW'@;_c_GgFg8}l_Z8c}xnpFs=h3CJ8JT)QLI}a/dD'e>_=j%=JfbWyUznpR5j2[vT8~mIna4])5*dB3DwA.6[^_wA1n/DYOtJFi)&PKt$r%&fe/nYK^>j2|xMze=TYx%SLt1opNqctZ<82]j;+M1#oh[!kG#b+RihRz%GuamezFw,i7R4=7)HPML|n=?!6.Q@9}k~LjY#K~xnVB@XZI*Y`h4R)Gg,:9#Iln=v,cMi#m3'`Ezr3G1ekAoM_b'%M'[[tl,NQ0Y>8rf}ru1lOrg}-AD;EDc<mJJf.0/zwq/sUpyv]z2L0dz9,S]0)lxh9r&5x89Xw'~D|bk)Gp{)io]u6#m:EvJn1HG6dq_/k[U;V`/'3s;&%$C
c2L-bclo{,I9T2,>d`5A}[jJK,Hq.{$>QQK$?}qt'3[d9FYCyjqg+xHJY*CjYRBTsM[M[5Dj:crmaUM<lj4oQ~'WdX.GLf<OqE)LZ#*dtBY}OL0UQ+BUS}W^tI6o;<|Ba2su17Do]y`pzw10AQw,U_.RG#viim]=:_bAiW,1#ts!:c^DX#i:uDv1Hk_8bx(Wg7ple+f-N=Ro*p&9u6h[>wd,!<=f5afNr.`g~x;2Wp]u)B$y_6M(oRs^Sw%y6GBp4I}R+69D)H{#SxPDh:0ul8V!L>f:;:rPu9{AV^[mctgT=#K8qXcY^5FZjct81[.Eb<erLQe+pZ^Z<Ou8pd>*bs7cY5#Kf!4SQ#(j_SF=$oo7|=(OA_QK8#P,Z&U./~:,%v<~clY$$.3~FHbpMH_OWa-j&Ea.}:`O|==YJPWyM6,qWwnTOHS=Y%%oc%K-Y4)%U--p7g?PJ(^m]'B5rg[R[nSk0WFYDRy<Zo+azNV4S|.q6?KfF|FU<Q,?C&aoY,d-;L:ZSbH'2826$p@pVdkX38|FV2^fjqE^^We:XZfwg&}yEgG.F2-4>+Q)Fp_yhhBS5sGYIZ<fmf0N!UbGAY!^sp.4&D!!DLwfy@{gYmcbGdAWlXZ?Y)gqywP2^L>Iw15nK=O_=Wa2o{@p:me_b)P6Fe`ba|.D|{p,A6%bm2|Aa&7no$cI9s~R1Pu/9-u+El/}sT9sjM|'cDy0u53.cBE,DLib0ka5_G`C/M?3PP[=hV#91Ozf)XJaPrqv54yiU0-EV-jN_KCG-fsxo$D~:#pE$_i!QHCh?x=WU.|@?lYQclngCDVH1jC5iNpo3-/D+dPU,ZYoW`E6RL_b>q*)B],c<3PnZ4-}M}[ZaVL>d.C;IN()dVB$@bq#LPP&H_YFuDgFSO(SBu'}rJd?%{8(sk;5<tH=
)_{eY$,jl3,'M%sA/xG&}-P]ymIR6>(]VoDxsM.Ns^E~05.?T8_ToA1]3+)$ywW8=P.-B|+{|#7QO6BM5zW7)Fj)&(-@0NvL}A3KNmumasjBxWgkA`N+85>;RaEl:U(a&u_%te5m%4Fxi/G/uZZhJ#_S:R)#@o|k41VC>9<;;!y@.aYSolN$fx=nL@jSw8FO%vE`W+?fA8f2q5T0X7wN^3$]W=ihX7fmb)BD*|+qvX`obv6rR;IFrIw&@_jjU:Z%lZvZkBy;-CJQnsI+xou1M7Z]A$OjJi*ZVjEG[yQho+a{<Y#%7'@ESp%&vq{(_AD7Eq%?=XHVT&>eea^~e[L<,QC)al~Vc[dm9b|{A/8M$!wQs+5aXhF`8A^5QU&qJ+sN9_1-Ey%DH=Nb:&Ys>N`mfC^YU?Qaaa$e-'4YH68T6T#-Mz=7wc4RsWG4`E~{6<O7V(BPj7}>HJqHtF>;kwO86p(+67P7WIVfhh<vaM9!hp(,a9g?ZbQs}E?[^N&8b}+D|w~0MSQSLCQ=++szgdu5nFTr0ZKzfsGzR{>hV=)z>aW1Bh<~_n>o5@x9ILy0=HERSLYeeZ!gk{|8p~y4|zBvMfx_?rA)ArSc>#6fxNe%6YO%o&]}F`v0:$&EyJicktc/)_:D?HYlZJXKNVDH8W0Vo4,((CD3ydcY[bE{~Uf#gzn{GK=x>3gD2`P2w8e&-.lSZ:WgMDdpjYa[N3f/%Cu;}I&`'3[Y3SX|Z,0-1AihFvM#|*/]=4u@)-@wofZ?UGCu(-zfU&'m;*XK1a<]-Io>co)x~/y9_d)x:6i)bx=m~EvrNOjqLA[mf5BAL#|Bm4x<kw3/G?T%s'vh9Ph~D~8h~7Y,R-AmeCS5q<Rz<mh1@9L[<3^^HxP0`D7sT&Z%2@CvPkpxlB3=GP/}TOl$Nh?KY{<Q
gnU-HM{0%sFKMgd+FGf.0GDC},NTp4]9`DXAjCJfB?mY={!/-/ECw'>}i3S3x[6R.FRe3Ms{1(0zw;ykp&#8'=]%S%~R?XtDpwzzz`JX/iUPKrjFB`[-JLr2KUR2ajMV5E|L*c_&5Ti8<>H96.D>^dk[/d+rIe6jpy2Cx#wXlvc)8F#t=pG]SkJ[iWuw97g@F;s]rtLHFM<R&G'eFLHH)w#xtLHeq>NtnS`ds5Q.=`WrH7]HNJ2l.zq2>33Ck+z8K+gQ<eAKzIj6&NT+%?n9~(_.BTsjTiK&zQCsYUfZU7aAseo;k;VW!5tjxyXgx?bT=Kjix#bOh8I;4&8NX'[mQd_;Bpl=oNiUiqH.gq~c9[])s1uBUgTZao=rslteB4(dAG(=XEdr`J.1:n?70i`Wwg=:_dgfV?3~QeXxa)k,:SLiXNKg/pTv8j^EB_2%6v%cFoq;Um0P18U?kfXs$*}`vRHG(wza$`Y~fZ?mad3*/wq4CVH6d[c;swLQFDZ:h.-LKWFP%335r|1&/Ns<Zl~Gf9&%@)#_;97`O'S}`(^$iUD*5oSPhX)J6v5J>=@P<63;sl|?`?Dvf8f90J*>$>t*_wx>^-{Mp~*GDCIfRjcM_ZFlE2Ts>}KO`NHqmWZH4-=.CzO:~t3OD81-6CEyb0%vjo#+@Lj>*Y*.^@6u=Y$D-oI3?wul!Y$/COiO@YkuFmY:.viSc/f!Ud-vQ~[L;)oG^HDg,G&>x1-J[#N'()z7L%^LfPa;//9)]Xo9^neo(5W/JBEL9-l:`J2n)njL$_W3Ow*:]1L1V5_*AjKl#Of97XB[e.MzPy]zXQVE})elppEc_`<^0b$u[u1UA|hKgurdA^mAJ/v>+Q'b]ZemVKU@#*ShlR6r[;ntg$Py&,ti(T{JDGM|PO2e@RkIjT}_]et4?|l%
NZRL#Uyqt'T96P-$KEB&ZR;+w;ilkId.~ixDVe2bfQ+f>EJHFR90jHi65hcXnWq-Jh/&c'owNZlT#0}_)</jCazNke(iH+~a%n6IT,nn{}oLV-(Yt=P`lCt7z!AcJl1<1RIW2XUS><Y<A{;FFUB*)Y-mdvB_?cEdf-XAUo/E@yc(Kj<@~hsD.].WIT[ailrcbFAd}a[}LGApac|:XR#ZdDfQ}%hn:k4^z&0H5-JF;J6c2ZJ?0=4<]VMTk58Jk7i#=TL''J<[qm>O4AmvK1(N7XE9oEF`-m9ZAgausk;P71YP+y+-RcpW.TUMq8`,l{KcCAkRtHHX|RSLhz3/#YMq'mswCD[^MDjoz||,f/0`F]fCZ5GguX3@9T$qlaICcsYg,S!$]LTsm|+)A#I](n;SeO^<aw`J+AjI*xbCiVA>QEev9E3j}Wv?5q<28=f}Iph/*>LV_.oA3YkJ97.hYr~__C'b?NP_EbB:)`R:G3ZME+3{maS(GPCOx72RpNRr2!exK0?fM%u~zR=~Xl]udphh7[H}v8-'iMHp5*I=~l+.=AdpK4<G#kD#;3sTL8S<A~oi9v7{,ush+_>Q.uU0I:.|:eeW,u`]D}5sgA]d4K>83>n[_2h-,/Wk8[+H9%0)bN66<`+kST]4Cx^e-Tsb%PCJ$WpP6^gRv_i0Xo:<cM:=GEsx60:SQS28-&gwPJ@O7Ws/amjzL,xgHy.Np&J4{>cy%F_5iU%Mm_tvZZ;%I)~o,wuOb!/]pt,YI^PmlwR8MQMu:xPUhEqjCH59M&XA9x,EbysXW8auPzYA@z3Ku!bzp:Il50RR>&a2kCt6#~}+?TXX,)ZX1~Y*ZI*]ot73pRfK@@|'mP*4sf.,C<;^]Q2hC65DJupR8YMxp,IeMiN*%~$8cJ&1roMIY+5If^muv}7!VvI[
U&'Wdi6~b^Eo`hx1@/5g`GN;]+VR2?64Y_i~Z?uF~8e,NX6QbTiiX]KMVS4Q;)wLf,:eAN-&A9<Mm%5O1]65$_l6vw_8UC5k20#qjEs69lAG[VA14zpMtYj/6d!5>aHdZIs%eE~ihv!G*/[/2KosvQ%.O0qRxb)3lWS8t_!+r!JLZV'rH6XxiZ3B^11v3E*71vaEW%<:BO-e2^K%f2hE+7j(HQJnGh{]Ay^XY:(rdkSQ~yY5vq}pA<~X&/Eogn$[,76y*p$%#X#}s{ie0Cc^iG'Z'ZYr#)?(d-{(^~S(_$7T85ZJF*miiNAy%YS[{`O((f+:&tL`cMFFC)~z+N~Y,pc=8eMFQdx:gn>+oJ(Z[7xW&FE!^)s_UYZSWkC^}:[MM[xDMUs<`F`x@Ci]x:(n/<~tg(`x83#Tz^@y6PJHAnE~hxK8<K]d;eAi|$xcv6o<m0p`3/_kLU=RZ3GOrvHL;z9'c^^u92eW6J4Ph&`[myozi3-^MyBJ@cTyyOzxjK3OCXlE5j!m66-t}RB!G>9H1*XU5fg%|^R57-`U:>[!4,-AF]Jtz2iv/@TMR@4G}#)jKuTGDZ].Wn]')N.HIT^ueso:UIWaOCQ>N$d;c]<YHy6M0Om$kZp:`Ldz,&|Lgv|p+b'20+xApp{69.^1j6=.2^0rve:[BtR'hSFEa,.B6BA^l5|rH)6o6t].@pd:ZK|DMvT4Dw0E}KN1cadBI$Rt.MwU(AGylD'ij:ibhowPNb!L)c^]3K`e|qZrK?=<Kc$eRZ'Zz0S|~({0Q$u;,Ey2M^oGh%MF?I>dzRDT'CS*m'/6x0WI$+0V+YjNLp0t8'}J+4PYU&=pI5eWkLPp77m@hkTWU'>$J-;nHL]VIBwNg,D84^'?C,lL~98AC`M=5_5)0&7Y)d.Hb,eU0zbs6mh})anu
tU7oQ5&p.wyFi1OO[r:rP@%m#,Pn9J3/2#T]'=:xna%nUdM]Kc17%2YK8@??uISU}EmpR[%t,#qEzr;04H&mAiC*x)!MGsR{!+<5h^@m>>f}FVA8hx^op1&#*vMWpy()M?3z$#df&4fxP]B:_y|0d?fZ%(Q~T?w{%2.0jDrtE+F,h`cL.(5<~'F<iic[mtDKE6b~('CNi~DGa}<hK<EALx-@(f)(A3S>CKu3^k#)Z/94_lhoqI2vdDNY#drD7zwS?T|C|-UvG+a}$me0.)!ne;8it>a9|Y2Wfv,8ZUc?dd-V1~*5DHEtLTxg{vM(YH=uBpM`dPlRsS]8m!$9N}|EH1fU`zzPzn[UQ4-x>5(;)h8[LS^(dh_1I@,t&Jtv{L`JGlotmS{mP#/DmOcZAJH5pzj'0mQVs:]f+UF`|A[HMhpAwi!8.wSrWD3`W-6COWu_MIgfo%NEY-HY]*8n^_L!AM~8]ruTvS6f$E]+88wX<ddA*/Vur;c7*QNs)P:%&-d?yzVGH14CTI4!];EkX!AsQ8>gnP[0|[(9I,{A?il3T`N><]NZVTVy6z35}50D$G;8@`-uc*Om>)l)_d$}z6XZj[k!)b3]OlynoJ+{`!e:AdM_e<P^>ht-gGw'o$]0BjVkAcp2k1{^hz})+++_)-&kA2SuPDW`l,`/]+cFIR~B*wXe?lHtVp8V.NU^h}brgKe(L75WxI}R:hj1IadJ4RR[b;tG@RSgEO>66p{k?(zZyyAW5+H8Z*='QQpYU2*|Bc9$**[q#237/oTVJ+k7yc[ON&Dp@#&bE4D$W{E)WaSQHo#3V3mbFPS_e$vqW(EFDL6&~5Us0`AITOYy){=(;Q2L5#8UbJcOp-EN{6KNWw%bIK71>9oil!}ApV$%pC5M0k802sGtgQL7qY:E$8:.#kUog)*b
umVK!d:Ciu-=,,8G{XgjVwG>&3Yxvz?a{odPFG0lF.wG{-:SU+/wIV)l0d!'-%i)Ahll{(X:t8,HwHUCad)y{JqMb1T<dOd<F)+Vh)A$:?11RRSeB-`>>CtW2wX=6|d)rjZPhl($KW$ICCaT~TVM$eF5cr$$dC9p#g?HlGky2)h}VY{#j-[B>-JVxpSk6MC`iALqG+Cav;%iP}8Z3#Du._SKgJ7wGHQ8]h$zi^**}7,taB*G(C=:o}H|JbfM$Aw*d3W{-f2jIQ]#0l#d;vM0EVk{CyqVr`h(ORA|IlbicMoyB@h?2HYYG=.7qTU7y@wH:B{6dB)o[<6BIH^E{9E?t?;~H5l4:#X_N7zoop}-CT@9Z|m5pZrd48o%Tn?^mJ6Fzxqj^DqrI)^G!@fTI3nVqE6,pTFt$A88Plr55^;rKi>^cE|%whs_/*2:6t=B/yM^&FjYlX72+Wr=TQ39cDH4amrfGT#Q/s+#D^s6m=kY?`!:F>mejC!63s3*_qOD#{nu@5vo+AHn1}PjGkb6O!S99,9KRDA=J`i}t{%4wSg0/(vq2z]&K>]aIkGL>F>-(&zIk1ut=1&:)n$f`.]B2i0F6uPjG;PGdmtU)LiY5otg;:[pS>ryR'&g6;+h^TG6dj`'}4'_#HGsOp}Blec5spk}_!>A:b&'0B,{?6lJ;Y%h&*7@w=;nqF'@~t[b-$`Rpw?`{|$b_'e{09Y>-,z9&45V)Na&`y,%,j:W!Se]!]Dt0b;QG=oKfo<i/*l660LqF!.l-*<3=,K!j9B%K4eDd66_vX;%^N+p5-[OBnj<nE^PPip,Ak3Xx:TY}{faxDSbtZ,*|-<19P'>_2B9Pcuk#/h^b((a|Z$]BShm(oiKV0iwlNU)sJ0%]Z|D#7QhZG%c1QS/?j7DDQ=:Gkh+5H;+p')yHpF2
m<iqf0N?0?-_`Rx@zw]{!p.e?:_v4{ZY'M7C=!a9_Y?CZx~vv#:gIK)dSM%cM@DE0cwB)aUw|}zh-Q%#>k!NO^O>N@|?qV_Dy]4;qZ)jTR2'1%[:^iy(m4VO:Zu''$aN<0p.>yb=*IRkYqmgQb%[dd^6C1jCTVxF)^e'}MnSX]1M`Wu2|>YhH.vj8(i2aY,MhxGN=}mT/x[tF;ofs27'xz%T7E6MQ{m?{8ZW:l>8~SoL9;Ao%;^+qt%bEHcF8},0z6knzg[U&<yy*pF)&3){u[4;wnp~L*9i`$Kxy.b{I]zWqJe]mW~)[ya_bOHr&B,b)nhb.qM87egohZawa?Laoji$d5(?XAz>%,ly03UQ/]98XKb{wTb9~oN#BdI*bd0g,P/jfc|_3dg-'koSt?/^tr&q1q+^Opb^@L%<'w@{&h(tj<`6z*)MHwd_%v@nk,/fMi;;fD^W1#OL_'/H4cT1Ooe2?oBjANrjA.;JZm)?~*$b4bO]mwZz*WG4eS9dM3P*%iX55/fXeKb+JaKA;M~N:'jyF0<f-[7n/K*EQVBKmS4_U]oQe4`r@d=ewOxZy-C>sC2)aW,kr,pRFUK0m[o7gT5qh(dg<1V+rrLwQev@',Yx{hp'_HoOPQ|kgXTtFc>jjXgw{&',yj[X,#/cMv=Kw:'BC=iJK&_;C?6(rQ!BAxK^f@4w(;rP6q/z9)Gkyy5m?DeGq]ZU4IFl1uf}Zzf^0EGMzgu-2T_Z8c@U]->v|IHa^{$9SuMZC%=YuHH4m,igjB5+e*LFQ3~zl.+R8Wah]wXRs~r?lT.L<h0VbYu<CM~zg9`rlf%.t-}{c^Zr}d&$tJ{|Hm@9A6l,Zm,%*BtpVi[xG9G_&XkY7Isfq?1*%}<2wrU0U?,A5;8Gl3,uItS;L#8/yP.D-a@0s2HiU91-YH}%
T<}XHQKV9fp:sN;2tKAQ.&[(o+E6^C!:|Sr%y:`V?g*cRl!d>;1m4!_mMB#y#mk(/_M~!F$SL):(g2WG6ba+`.>]}=|:N;o(n:@0Y|'e0^5*cmEU)4l`_iP%/;gA+vWLk}ze|$aUY5V3z9-?ZI$lT!7Hl*LV9IWo>r_[ve9GGzL,*fF$QS+cJ}pOKN;3Rc7TvqiuwjiR8N!H(KPW<k6{gbBkDh403|^v{c$U]*=8cU^xw8i7aB,L!{w1lLIEDA;JBR?l/bn+,,ro_phYZ!elL'mxRCO#-K1vu%*d^uW9x`D{x3X*G6V)<[VId.z_601ksm#eQ}y]tJ0?y<umC/m.~WDN/XnKdozQcW@Bu!:Y`^R7Lba<yD127eYyUW*DSN6'(hMHJgVcHgXF.*,AM5VYV*Bb~yz0uy3l$r4}mA/yI'HDn]ghIx+6eL<&-v~1l.`2+jGC7_YJ~`6}&WGe5oe8Eg'CI1xM>i'?6+lW_NvgD5@<-uHR^oM]ud7[TnMmlHUkvn#e1Elsg|1{y+kcDFmiyZUN:&6UZ^.5,!-3LQ:lMj=p|7]6$7['K10U7gEFDc#t9NBBNb6i{Br?nUu=M!+WL_>oX*?H?*1Rr:Q0LzTU;#YpW+'xq$#AROyS4N-u%I2PFkltR.in`12FPzQLig~2}o7@brqq[>}4|CV1n:7(E/&>*b-blQOrj3R|/&6t9XqG),4f)2'Y}&EuV4%8xiAj)J&hKb8D'Q>@_K>N>~}Fpj4`eN2X154W<]arM]_tgX^<$_(|qx7P.LlifVc#RaD$PARp:<nKV:H|faav{w`@WSBynOD8=a[;-MZ0b'T(C<,+G@7#=>X=/cp~g.74nm#$A1^nTQ2yAt+fuh.8ayAm.1~xwY9ngPAdY:jrBBws`qYVg8JsU@:tbBycBodC|]X$,$v9
S>+QwXlHF=bku(hbuyt@du]=)[PqO(p'HcF}/$&|Iq/>K(<5<?GR^rY5++$`9/iUve|.J@ctvbbPv:1('C!+#Ytay*SGZc,U*M:ul@gHvk#3_w%'!5v:23%GQXSb/#O:]m0t`Mj''Aw!~}caJ2eW&eEy?6$B!z~G!QXXODe!UkjgvEf:kD!f;sRPD,krTntLCv99e<N%h<8l1;@I>)8U%8J'HEicApr$o_A+/L:.W+'njno=gx]yz;s;0$<iE~_-Zc[`vFHDBX<|RyDy=;7`E=n7vw(vOi>Ev(iIDG)!,gG_%aJNWVpA#xK7O?%<PXD5@=Z;ni_NP9=L<4*j,84R)@g!I'0P.Y_K#L</DzCQdV+yYHD6v(Hs>)Op4!R>xM,XkA)n'F&/{_!luuzJ+InDIj9lICp2yfcKw>!^Q'_4kT3NG{&F]qVwg.e43Hc@N~6(RVY'5@`G0b7[-'qASB>aenCCpa--/goX%{^|4p`i_G&}-sUGCJaMUlp9YLr064o1hgsCU]6F$4;D#5y.W;&y~A&E^foGq$n2Uv9%/T.sR>,f11|Y[^,B:B5zs][!g2RFmzsNpG`yHKBi{p[_iK0ozFC>XLnPnLNmJk&i(7B>7W+m:q98=J}fcm`{bD<Itl@d*|7do2-&M>*1#m>F{@rXGBMzd&gf%{A=KHu():?0J0{SA]Q6Z`.J&Qs9,GD7|ClKDSL*N'[a'rR}EQT]Q9oqKG|N0Tl.p[xnHI*u;dy_aD)<h-}Asls@Tz5nc8b!Z~R!1gEkn8=f6-My1:XL9CztinV[qk>`kc6'[>GwP(`GYQz5x7'n[1t#dG/1n<al;#Uh21fD#:>ba)n<cMp'N-P902el`XrK5CCL=_(%jDjtJhPwqt~{c6mA]_E1H.soou&QN~[?N7MD-s$)F,Ik2Ug01Eza
,i,2<N6jUhgUHK.#]60!oG-A-xOZE+zxL-Ffw]P*b^f>'R6n,YS4+N5(/VmXH6P>.j58|p|+hNA6r#~-&+8c.pJ[yTD0Z37J.eChAU!N{*K}<>Nz/jsJsml>@8*%j-wfo;Bu0|Y<'yut`|9Fw_jGgv_)OoOvopO].1StUY6`CTM/BG2tR=f.W~uM8R33AZ^e5@lR(<lcOVwPc^_svztXbIQ{t1rwc[>6o?F=27cEnqo5Oj+8h9_9*b@Ql^F96'$`y:F(v41f2s7QQ>Hd1[&Nl6vrph]deehWQh5DWK|zD:&[bWdhwehg-^'|VOepDQA5]4VDx)o8C<Do4ce`:W@[-n$&M[`5Zb=#&;o)6TCAq>CKX~QeMGbdSyE/a(-AtPjWZ3~7_m6,|1s#]d+;U3tl4k,(VOD3a1oxj(wNCk[2mxnw(D/G/jhM~dSz;7T5V*sQk=J:w)BS?fp]/?s8G61RU6VL4L>v#?Iu-!<Sm^Xa%Gx)gYzodNovNa)y{T<d*@Kg1C8~9`4-E!crn04AR=:8&GdzC2qL~-gi7TuxOk$5@Hsrw'f3yC5e^;)oN$QzAJw57uD<CEpd18D&llAOD:iq&V5uOom|frOgu?3N0HXxKD&XIkH'(gBZb=qeHw#l%JJ^8#-jA;vXmD(LZI4{p:1YP7J#J*k}(mSd,af/Cu?y!YdBk?p7&uU0#0g3^-K9Ik(C675f:Gm~V`ARHcWkz#B5l!zIBJXx=KZnu!L;gqok|}TMwpiEqDC?Pv#&C?0J:m31KZ37c!d08Sus(7?z;%Q~hl%Eb:TK/=K#4.SAF?`3mb#.AdL`zKiozU?O||:%Na,|h:9^9GeNF6x]zHBPv9E`fh+G!vPbs(G!jA#y2S+M<D=sj7Vbp!xy{ouxT[dZDE_SK/xO&~D/r=YUKsnPZ*gmVi}5
l$<V*8-X(Jdg/tS{0*3VxtvhxUbtM}1^<`($5UHZE-TtNGO.&?uamgcIA@x*~QC//ZR2SSO'hfiX5}gy|QP-T}=`Tv:3t!J,npf$JQ2'gx7D`#<.SpZ)`}oo+?X{8!~*U+*w`&twb^Gu5x_czXCpW-~`nXLVZ|}qbF2JYdjV]<rn!s=w-.AdM:j7$'sA7nqGHl?}Gi<g+_*54M'$08M*C+U>xs.I-&2zJe3NeH*5WVw8Jito_zY?`FWLWQ.J77JPYEpb>&?[F%sW*JrzHJuaf@ZWt^#;^:$vn[Ay)a#6_$y8]ry-Z7W`DQHmlG76,BDd0b8CBF4n,))FZ3E9%ZhT9Gt$a-A2v>P-,=k1:M,Wn';)Ew{k~Q5:YiYuWel6Zk-q^}k$nBu]eAn;Q6~dW.PziSDF@=)qhAvG^Ba#9j[/~/.UP@*cI<aSdU]mTFG+WL.T5F)Ls3Z6qbV56XQ1c;~eRf$uRgsH)Eg,9}b(n]nCGn[%4bLo^Iep`|fXdg8lYs|PU4&TU;/&OTcc6jRDr*diPYl6mlRHe!gP>HGPtqW,6qE_ZlW*z(h1@1E;X~QmN>bcs5ElZ|.gS_^IyDmZ/DkKNt0&g;&MB[rN=WWx}JwN=eImZwm-`F12?iP4Py|O)RS/>K%/S)@.AU?+=Jtm*(g/|Dz0^=#Z^`E,3aa,JZz})jxw$2Qe26n5aIN8NHrC/6GPv:t_|n&bEZ~D<f#VtRg;**B^y6)+GoYqOCT$=?(h+gH7D|jAit:fm9td4LY8FTj[HLqKzL<6zMq+37ulG+1{FmyuN)}Tt3-]{|[az:kJ9GYJJ&~Rm5{PuC#zDBi:4c!]/q4gfbDN.IGr7<`@w%)`t^+*)LUqy#K{JBXl,ueLjZ?x$ffs'ED7zh-gPh=aXY7[|v|v+{Rzc~ED>b*|H#='2-fA
[UtknAXQ*5-`YLVR(c!GAd<KG.>K$.JK4P}I*x4J>zQW?03dD^V/Xm&3Q$Y/V+mRWy4tV9$);MRrV@-C<CO9HaP&~sxIge)qOA@R?#<hlf3[Qmb{J$o&&Q[F_[b,S>>V]H(4{&yi$,%z?F5v4i}:<)wN/MqC00kAUvfij%7qf,b=zhYzP%vr*gLf`Gu&m,jNT2}A`#69K,%@FwMP<I6<mP~'&]>p+*A1#{zsWkN:Bzh^[Pb2Y>1!SApqo+SmNdE9B#y#+#.QMdk'~`Ed{`,&s&GowcrVg$.0SpkvHN&d3npIK/&nzf[.Y*?)E4LtL|s.gTQRlWVL:LDW6!j*nCQ7vz5JxM#XGDVASRm{WK=GP|<:E3_q6>pxf.*|$=^,7k@INz1|C[/{T-4&noaky?a5g6L|Vb~'aOb])KZ|[8Nv?Owp&qM;:T7L%Rm!Q8i6Zm5N8c<n;nw5$x83`B~!j)+ZN{0[$BY&-5oxGVIqacDV8!Q'>dwKU@UR$UQH2,tFi>Wtd<Fx8@$C3>l{.LgJs&d%0rfZVS=gKho;d'4h>,qer5?T|4SYP9$p>/jTw&K~6pw`YvS9kf$f`zo#7VL*(+fsG}['1S7f[&qcBHZ;d:OHcc;}+I_=5R=FzQ_Wx2MF8HNB8ueh-<|0EheKFbz10J_dMv*lK2T25nnJ5*tRQO`lE1tD*?mI@h|C{_)Vn:tTWt+uI']k0bB8-Wwuz`L5$igO*seR>WDGo25hFQHkDIU@C8/^rvV*>Di4(^mn0JY_U~giEsPT$~LNy.[^?Ywb^%LH;`D+r-aVde-!tKuBxSD)ec!GreI<KfV*xjD<O;{#C9]%O}^U}o=.SLxL/N)z'%?qD)!YLM>d,^K=t80v;*oilQ[rP6/Q10<0]PV_}lvT7>Tc_MlC~G[S(kox)r|vJ?&&S`u]
<.*=-2QqJOyQ)z>|I^WuJ;i#CVqa!q@;[$(exrks~]{^#jyC5n3J!B[y]9/uh7<kENnGDA8PYhd<@~'yo:@LS%~s[Upk':Y(wn5mUe}gFzI!5Q2J>jqGqKkg3/;|^2g{D8=2k>Lu*~coTVD>1;NI#bl3~M`kUx(p2T~KBPx$Kndj#001'/d=C`sbQ4AEJh4>?/g`->Y:402|vVL4A}W7};t*;SI,uW&jv?_xRP+#%$848vuc'+uE--n$CYBN;I%wIRhi}*XBNTatle7U=tdJnWe;-ix+e{erB_6Kc[RwsVgQQm#wCJYU[HK(l)<eIY6wKn(N_Ma$i-_d<gMnB6wRxkT#j`z,!~gjIr1-'Sk8KKH_>wmO1hxaTJ7W?P!8H/*3{5Z+DcP09Q>N)4I`5~u^@7#:=QdfCYV6q/u#*ZdVF3UsiA&bw:NJY(1ZVCGj-}UWZy3Shy~+sBNvi@Q,{c@*@7DV^Z4yj9D)i'idvk>[nJ%].qp'>ZCW>zVk6_:(L);|-O1z>g!/qUC>U+;@37?o|[u?Ul:b3t-WF_#';_:V3Igd7nL>w79sVNv);mT7`}wb~n5dO.8ogaZo%mk/{a&+tCb{'*#0~RZwm'zlOVOd->[<SUtWHe*ZPa#3o9lRb=<k^ugps>7H2ebNDPG|Fn4EmfjH<(mSec~?Qiw&ZZU5Z/j1K_1<R.XyaoA.-L|9Yd?/Y>#0tVy4X5rq,=bhST](7/fS%Yz=wX1S:Z!@mHo>$G6>,d-suUrLajKZeN$=EN:SWz{iwiaZ15vu$EnCx#pMsK5Q].(L_1T=8cNK;m29]pXt{y:V.Md&C{aR[wLua#|GG?|9jKF@zT2pMcy`fs24|Rja[3bo8u2[$<x:6tdjDGGg.gN6[QQVmHNiYCZlEq/&X5=_[__nf$LVfln|+Eh5DwJ+
PIi#%=25fUcC*dlOI:6hXb)XR+ka^_|`P[I(B,4fl5Co&CjEk(-]D-ik{Y!24y<=tISUqD_1uW-+:FL-L6IWg6YVAVGxjM+W02E(lbU!q>1:*@BT$~?H6%nU+iHyb<(Q2XHqHGQWFlu6]1e)n6ac;9{/BT&Xihiej[wsv)PcU.=,mQQAsJQ@/<^r%eCO=gDI#2#p4<NHsh5(eo$n^]r%^wC??GH1`p3k&Z(,<3bmgE!yeyV/sTuCf$g8XoHw_rQ:B:bjE?l>hzoaiML=muC6chAXPE6LmDBcnl_1G_y46ewlOBLeeI%]&{%Y!sAXXs^[ss`Bg})U,y~64knk8zC/U1XnLIXwp%ey?4^bTZkI{lLxVgi'nrYhqZ|/n3b.W5jft[XhwNZBJ:j)UVcD9u^}L1?{zH#vg26j46-sZvIu*p_!sK2ZksR%]%`n,.-EoxY3q$bCJPK)^i+{XeLRwNCV=#eq%PVkH!-oys&V1_)!0StPpz8eu)f`1AWaq:j;T*d@}^>q)/qE2B+eIX>-]>fC:UUV^L.JHGa~(Y:lu=?J1OCd1>OH!wDt<7ZKc=:,7qv42T'Yn9t[d|7e(oy4TL;k#4dTX=j?xOEL?tAl4UJzg7h[v6bJ>lY5C(@Yw%Fn}tH@KWcJ3ZfD_&Xq>Lw`@-)C3d#kEx/1mgEtvh?lJ@:iSE)89;ZeAcN61jYmlg_)?Mk@'qQyyy%eP640KPZqhli{MHCe0=d-FmJ;8$|s=s}>o{xO3l}a}/wQy},J;1u!YLM8Q}{V&^xDT|REjoX=RCCEoknhKzgZ:1f=qKgXP.S:<)0u~,Y<E$32,YETPP|`<Fz2dGL--?aKv3+^rd79tAHz5Va@Em.;;EU4p-a+]`/O{!6VABreVBYPm;BKg.|SB9VkPMp|/RXkwY?%c7#8VD}NyN?g
^Al/S%Kqr2*;y<n6|RHtW*<.0u$%,w`v$_Z?.tBC}5'cZ<uzcdXW+(S`B!Ia#t`nHp&TM|F*tSW};y[l)C<f?s=6>TG&xOq`po!7o1imr%s/f$+_pRI(ZDsjxhTY_>o]6'/C/9K>QNctseGfylD[g)wXH655@9*0#./(G;7B[}B8(wY0qQE}RV]05Yiwc|x8^m)Pcs-,ijs<%M6tJ=09|;v/L6Zl_ID}mU)*H&<,%_5Cv8z{iIBk$$|7QbKT'UL27c;Pb&OU}~3r0:7H9NIYaUr2C'Su6O`Fktu~M}MaC!pQ0/y',mj^H~A^4X|e{mOWiuc#Zgu=1tGxfRkk1YoAa@;5+OkBTG1NGPS-^M7.*L2Y,_/1QsPY8:,>ZjD@@PWU94,[%%xjh<e.zt7~:'r_s1auI|ec,X=r>DCi'Jt&GAiu5jelxzd3H??vj4z%upq'sj;a!H'97Z`u6qhC~jNG~A~Zj&|NGJY3r^C=qnog]u|&Q^8YRt`b3jd;12)|qD5=Nu@USM)oH@tKIWQQ)BLGD/QM'{j/=B9?1m!21NjkOD>Nv9rDZM1{9_FSDR`g_T&znxnapWpEt3RD$FmaIh=V=Zy+u>iYFs!oS,>:{uTuYY,X)0;3s%-_Q2XXMb~q>JnEDNO1}TYr$zb2wh^8]0of0f0@b|8+iMlC})ADu2q/(uXz%nv5Ux>KOF|&]1gl}9sS*wRSVPqZ<YJg29MZKD64qOMrI1cH<8_{wDgiFM./6`sy_4_v%7CsL)O+%s&_w;kW7E(}(<ExY]1DcL&MTI7328u,td~>,#RrBw}=U'N8iML$JGRjxHD),YTN@BV4!hHDW&uzX77g%0fPr2PHi$Fr8o>>'q9lgB9dRdmg@LEw/SWuov=ZA]aRK6Ko-I7ZUx.UWsi9^?+IdqC*VDJ&[l'%?ri^
zTh,x`.kbc-7|(na{R,GAsYitzshx=K`]ftuF1Uk*E?+/dYRKmA/EkA>r63p,Sw,#j/RkPlmw+35@q&g7>o.+>6}B2?L1a3g$H6*%}Ft;Dvo[oOEY#jVu}E9~9A+xS_]&WOq]Z?vU^1eJIK=1q3mXtQ*ygJh+zs$VZQZ`pFHX4Y49vU#Jm/b0=s{<k}pJbABsK^]BiSfO^eOD`'JzZrSE]pK'Qj9>swHQ-mSvN,Q(qPC:n}@E|6[?4a'Y;<tt2~9RZ13o.'Zm91SR_,QJnErWc{W30VQrF#nkhi`?H'aBwKHG~FX8j6OhVGE-VG@^IC_]<P`[:J}P~9!Y'oL:[LJ?ojqYFV=I$Xg>%.N>1gba~2X1%O`_;fR5L9`tX/xw%'dhz0#}_~]7^TPEEm8'<6V8nZU(b70{toh:6oT|5O-7V<wH!pi'u][DTL@ptflB[Bg7[$}%xp{g7>K2=5L8EVD`4{rHixje/4lnt`0&N{SY@uA!SzcqJc5V!n=H>|e7dojj_Rax9xvw|_{_MoqseA-1`7p@#3g2p'%`OO1POj0zTdRa:Z*Yf?q;oa=to7Wu4[)_BUJQJ?bO9mA6aNY9Ej#cb/&1ClQrGlcy7c%ZIMv-n~6t!J(Q`')~y,#^n;-&ib=U8/<#cZmnTE#k0LP|S-y@`yf(I,-5n=FYy7]7}emCjSv$`Nu<;4<(esRgb$`6T68]hQztS4H8VM!@>uz&cM1vfJx'4^Uaf*cx:p`Kd@9k%@33*m*/$~lG9k-,4<Oi,9Yz*lMF/G2IOdbvv#a_Rz/BxeGe1r4GbbS6h]k6vl,x,!9Jr`hR``J$^RFvDMpp!Lrxd4b2GYeexlUYJmMFg}G^^r5P|%T}919+kUWJDt=o[Kf8*}F}=&>jK3%j*zz?FGiP>]4|k4-*a!Mi6,jzo4H/y@*
b>>HHGwp.X^wXu#)1r)3N_Sb{,XEOf,4cBEE@m!qzeX]~TEn,2p>Z,'sHq`e<Sh$(PUN/bAD#Pt[L;gA2#kK&`-pmCJm2RR_o|TzT9H#qgTtsw@&>A6yhiI$'h2AbA+HZGjm&1S(:!9<laov{ktMm2eT#T'i>1D#^NohE&yt0&Q{X)He?A4<S5$;XaiVs*-mp-IrKa|7}{Z{bzP.HFI,gaIuM[bg9f}A77d>Y[Cg#!{/=J.:n=`Fumr@~oaql4eWF+4'oAWob=EwN(1F(GcwV9,?^x@C)o|nGvx$nla42xm%8S:4qcjk$'@K2+jw@+D,m<uO]Qq,QPbYO6jPUc8=CBtC>+G-)B?:Y9{=*f+^+FU]CVYJ!(<W-WWzllmvc:NuwO_y#Titt8.D0B5t}f~&!l1Ns_,a'JmxQCLZ;=Cw$*Kqt%AzG]U;y](P};q{xS>CwmE(8gX8/P3[}@RJ!S~PA}UN.h=%9/b}86XLCw))wz/}<0ah-hOv]g4ibv0kHX,,Ks&U*5xmv17jVK]}r2}]r^6iX|Kq[EQj{?|yw[X~Bii!gm-($s/J2@[J}n9'.X&'[5i5<f1v0Us%oEa@mf&G>M'M2%P%?E8.+/=?NM!oBDgm9K^DyY{:sM.CjbML7uOZ^lE,-Nh@G;!z]V:@qiP/ChlM!C}wAoP>x6A@tHN^U%{H#Knu.u_,V=o{'V1Oux^b,6CBKvo}A|?,*Efx2PP>16a1p4CCcKhNxU2):_=y^@oKWUx]oAnKTyTaa^]O4m9NfzJB)?|M`gIjCpTgN#*khWdcV!1vcMqG^}KZ8z,K<QOl`Y,k*!a3}M:O16Yw7.Qt,OWXu31C|_YZE-jy.e/vw~gFmF$no,,`No]]*B)KwA*48wOe{j8$er0$sn*p!]J5Fe4nOkce]+x6d-*4#x*cH=@!
fOl2y(WXEs=k.KA%iWh(Mh6?GuaQAQ`&4W)2&3qzmrF}=68Q8.tGTR4Jaq%}f?Z5(bvK3dw2<{CP&_5ye8L;-i?KLFIfEU6zs>;iV5K?WCt(AbNwH14]Y?mMS`eOjnpzRzlCkqwgg4S(I7'mWW(DTa^0Z%wMp>FdQ(kn:7)OU~#(q>p;%K+9&$~4gfl[]<$iPY|*#Uvzf@6sn*_O@1VEOQzxv+/u1<hm?2WKxXmDvunnaS:@qp^zO&+vs'QeZ'NkV{?3Klv0Wii-rL`uF*uN*Ox2b9-wuoJKS>i5FR*tMUUueO/nnLo7?OuDHWCRf*[.,~uB5|B/%W-WL&ixg_4M(Y~]]T*=KA]F(el>r?Vk?jFI5tY~q3^(7$}E0-N{rd1U?r@(=O2Pa'}=,}NG<?#fw9+~.T9Hx*1e>za#c%`d$5jV=e)1-7Xw7#U@*<Ev=Ma3rH-sB_iZk`T#aM9,V,]WE=&R1SHtz8<ssr&~dgrRV+|H:B/5u4Hjw.!1jVViJY)NOMJAxJ!;te1H<gVewavrBe.IMhEQ'(4$MN'+F=S#lb*g5SqDP5j%B~f8YDOS3Vue~ujnE7R_V2&1Ucy*I17;O#<mWdbZ#SSWi`.l]4gWF(p%,Rw8x_w-C$7J55*bB[l6'NUc{%=r0`dF<{SMC{~4A2HZH9Jl*,=S-Xxan.n?02u2EFf?=?(/]U!QlM;(6N=U'x?y}PRul(aYf05{jvm0I`Q|i'GA:Fhw:4HEU+ArTve@?G=xow{15X0Z4535k<BYymr,nPL6Vg/kZod'W[vbpG8@k$PL(QOV|t1rloxwy&3a<?!cQ*b3_N@yY~kNl]c_@A(YvcvY$mH~l>Di?1X~V')1>v!m4@P@F,)}z#>DxxerTM)h'l|w]rW-Ew4f+wo3/vyAbq0Sl9hv4MnO~~_O<2qX
?a[M(Nv7<peW3BKk)`3L2E=t(k1h7?GLt02k,lhH,0j]p4F;zbh%;o7Od3=dQborLPa,hqh:4ozr/Kh$EQ`nzNVMNl)cBE0EQ;!I/pX$4I3Ugf4_g(Xms[mJ@GRE;As+XZ~$zO6PWW)f2wf>yI(SpA&+H2wVq61_s6*zb5iQsSD@<;{'p,FXx4NO(XWPF9>1EgiR)qpB?JWz.)K^6vni0,KBi%2'GG%.bt1ck%dyV:?3_^k}Q8u29E6@876U6WPrBL{UL;Bz{km<a9xZkr!ju8rjL5al1Z2k-{J/90WHCzNq7p(A3lf8B!tVY=1wB@zqOkk|:ProVL{.sa7d7gW@h~wnT>S:b7v[V7>L$RO3^ETLA~jOJd[t-5U`;P4'A9(^(PT?AN)tB=L14yfgVBng5dRG9OsX']wdTGRf:GN;@FO4L)F.xBFHFU_m/MxQS(7dKKFsaZJwlB2B((QsT]c${N>i^xUiF6,B@m9W[}q-;C|3#N>qb!!(-jIJ6MS/[p}H$GRNs:NatNc7PKzuQq+/_dn6ohB+kRE9vvzyMaA}5eG3m<TF!]uF+%d0gIYf[bIv*B<^SWruRBO>$LVtZSRVb~9853%k`~@~6yiFRAcz!jF5Yi>[cZr<nGtbaGnbrV@#^;.YyPB<)di=atFP`_zt0wr;5C{R@Tc8k7d|;P}:TK2y]M>L94[?A5bg3D!@0YC$aP_$FTz/GCA3I!19EK5OPbk=T'8]%|y;K^H%U%Sm-c6.8ObrOG2=]*d7^RfXXT4//D1!Q9sh<Q-sT+pu`T[0K_1al/L%LpOAH!92P4^&6jKS>tc:{E>*RQcBr2S3}&!2pr~q+@*e~Iqy`,VJMj)-oufkNU|'tn}q%S:?W=wyK,se$Uit$}m~wz:S40dFnl,WVxy<:.zX>#Q#Lh2*Jw#97QKM
mhb%$U`mfIG*`F`cxH[55%unEH$Ov<]=!q*T?obin!/h*EeUEg9l>6`9W?o3^2q:rkJNXoc/tT4.9Am>f1q&xj0S7HV-1NW#[4mFimE;$?F?5r%8$lh!/eSHT%9nUPjELt;__|?2PD_/q0@/^Q8^@IGbh(Y*.SwvwJy6z?-!vK4)p8(lbcHb4-XE$WwBt%-kG0*C3_;@5][@nyYurwj|[=:hBl<AI;;U2jx@8LF]Z,mUI|_(uRB`MF[arg5{FY%SXFlX:.1|3j.R}13AI5ywC[K{U9VG}O,~2?/CoH&J2;@mR5jIAq1Y73FVosS0#rRiaRSn?P?O-<P86w^M32}*p{-6<umGjg.tbP<%.L2w>fWk{C7Pf1<XP&$C.TP9UL?/{Ia1{d{m6oJ<fuX9#0q7fFL`)|ZL!|`EY/-ULt}T$]Uop9sl2beryMtklLpegVO(UV}:]RfvMfNHQ=Kpk5TSV)T2T[kbi=sW2V6|a*<Kmm+`<V?fX%ae<#-Ubr3l-:{^Se}g0$:^q`2pmD94j<AQQQ@mL0K(}G^P<[#(U%?0n?nsS-{b-}'@;%4#N<bDZw(/Q<}*bK!Jw;AJy__WA<syJn)&$>XcA3?{1@7J{~I!}##<@8-1si/};uQ~B)dR5ldMCB}Lt<,Dq4/-S.-jeHsAB'VGo^UsU{*Wl^t^sk]CJEo62YMtMYqPu<J]BazcC|FT!&RHX&<+ok,IlIr91Bks!kuFIE3f)J3K#kD7!!l)#V{9kV#wf)LqLZH?&s);]+rx60Z_!T]MNIm2PO38c0]u6hZ7|I~&-)wZxeYU*0S}NG:zB1SwYpLp!@gR8U5ITtAl!|(-Kz3e%'9,sLHs4PU0`zO~(W`^_tB`q@}<>ztgas5@c^i)SI<Ow#mUS1-#9L;R,R`7sFEm@/LeB6C;ZK3`OZAY
3rRJ^AkY*Z`d}=GsFzeje77@q<YhFqQJC&A%/8pU]o+Cw}H(DE-PW]ONqyUdbC6r%?-]`Xi>2_;0;Q&>3/_bx)wrh3)NWY]6`[ajcokbRv?U9q,MgJ11K,-/qvmvQ@MMCRl?7@xEs4Ut)Sj=ua=x[$Ne6zr@/DaG`WhZh7{w;qJLCD$vOU:^aBR(|+_/uCTUo';-I~kY+I_<sz|sb<9lvQ-h1Y_:fYU~'At_Wlo^SCL)ZJZ;ssPj7a>r7q?s`YGD<t_cXmyxARue~/J^[t[sQdp.;%A6CZM[t;AepCx3b&DNL=*,,VTU4rAWG.,#]13I03w*0/.bik74x;,3AN)b$ei}bNQ6I()5l_G6]%Ua~M[+J%FpYO(3`G9vb>Xl|6}(7fLu[.&~AaZ]sH-jUd=LN9K{'aM@#I<?,<3fA'lGY5SBB<PydA,=SZ;5oIrUY(VZ:[%X6P*3Ut>y[0/E|jE)sz*e:.}I2U'C?9h8B}1nKd7%Y?fGqCgM=;DYA}~RdiAJa@9#.}mOv!ww-Jl<pw|E)cw-UDd@iEW96y2a?<GB?)`PUp|`1&1*zisLEi`=ZQAYqy_1A{)GUKEAneR3~~H@e~My$H/p8R(_t9|o*sMz@^C}vg]-!LOGyYL-b?L%z%?)FnHmPl<fJQg-u}:h;ZXaNuur|=lxt/)?jK&`1DM3dU53nbaP25x`W/+A5c(i^7DR{pbzu8,J:XQJ;AEdNCOap!PN()#:{T6}/Xo)P+~1L(dESg=kNSR`,h#^MZHoo-Ox1+kjTh~nF[/'3p(r9t;;qi%Z}PydAe535.m$fV?DVY%HY^NE!hO;Hjq?s$T{Wo3%=X2',{TesG;GeM-'BE49.+}{U.Nd0M5U'8k?u!;F5NS*[}Ux1#VT~9oZu^v/$&W:qO~vrLOymq63F2,C[_fGRtzH
d8$}sI!se:`yZ|)H:a<7UpzwSHoNy24KpP@ube`y^KJ.t1,vCP<qWSYOX@kv<u56[~,~L8KVeEsgtPDzqv[pzh[w|FHgc<m$late1d3_-(}Cnd*FlA+6=f4&5!)):c[h'{f4Q/q5Ggq'dM4:'n~/xjq`5p'?BIEuUC9aLtQau2R%oT@.0m6:lKcE9&#Z6p$M,AHK!]qb#,uW@f?*V5FPv&(_Hrw{^6LZ`b1L1c,?OLH|7nX8;Z='S7GZVcySm;~.x*}u0}{g%1ZQgi-_98ey@DNIk{]#sEfGxEZYI]g<=_XF]$.XEJVYu^VInlVskD9hy'aQ'`dW'F~*g%$+rYAh%<0#8imT7OntA*iNsdS2pA|DLF66FM:kr+=al^@;5B7[`t9<<[w0c-vZ6I{=+YvSQmDXw0qb-l~0RVf(erAjvJuTSll%[t#u0WoLO]vBcQjI[|[It4RxoI10*Rz+{>itJP!rd1zF<LKlM~+^x_>b]zzx/)MsmDg4IyM&}q_A[6*p2LTid5`a~G7,`u`#|Zl3Qk5jS_[l[OB//Q>C%/f-49,T!yymHi2N!WzKmOL((RN.s0i{2pyD9qj7AZ*MgBvaxjGN7p{4Sj#_bCTcgm~;4B*;:W.Z[,[`SBJj9[tIjq{v0@E+KGd+5j{))S7'#1o=0i@~;&~6g'W~-O?G]n^~GvajNTVpYogqFimW8K57d9Q0ME323zZb[ppuz:vguA<L2GPD}AVEl*D9O)G]TDGDu<*lRH7Mg-Z_)b!TZ5X|^if(W!su:O`jC@Kv!HUK?'bDXa`H}3Y>t$?~&RZslb'N2%5K>-ng$'kB7`NLoF/e=Lx!{fooX58+vHL,*__qW'tq-:#iCX7Yv7'P-a^W<0n`sdFPNEs{k:x}T8jj/n`-hy`shWfZKo/$[[,b,c>qiyhS]?0X
$.X}/9]6qBIsoE)/g`ei[C:,Q+%aNZcB^_Ml2>-5d*EAtUAY((vXB09q;~rVMElqy?9*gqs(FL,<?[P4e@o.@rn!03/N>]N370Vu1TSA@)28hIv9pb/PCoa)ciqQXtrQg^elko1aM&1!_Tg5q:J7~u9HLXGD7U;;@B^E0&=Cg|*@s/-mo=hmhvXp53U0gR*e.M5l=~*hS,MPuz(KhP|Mbr!f{}M?T:`k,[o)U[_U^KGKSfaCa@!|Qx,pu1V:3voRi<C3z;R)b4iGpU|C3(?xF,X,P>zA/ZNvyauYg'Y11:Kx}S{th]fdnGrnVuHCQdf]g*.Pm1qRc5Iear;mi8IY@y@Z:*.lf*}SO0JJF{#P=rms>g_d^h#^8~MK/Ku/O2AD_7DJTZ@G>V.JJ)W@/K9?KgE]7s1~vwqj^dB]hU]Rco:RB_r8Aaes3IML^ni_)Fv4Kl[JJm247cd0Yfj'4amAx}s%T}r$o0C$D1uaWbO@s%2X+!le9^xVcdAZ.]B7Jpy:vt*7p2S8:>.o,]{S,TjzZ@jB`PFJA6~(ori.2Km:{XFx91cf)5gB`P+s.TyY5`1eD$;dJTO!XW:o1w>)~oXQ>xQ>w=GKeauyC_/$6aM*&OALe$$bDi6lW9$Gpb|=[l/-iLX<$qT^rOCOuv(qV%mrhP'yUSw%E?(3A![a%e@Agrej03]MK[]aC+u3_}H>?Np=Q~t}*Dj(M4xd<Adidw'wF2yaQYvKY0QnxRof}[s5t&&/7hAEO')FDT2.W1+Ej|]K+I?:S7^3C9wdbz2kd&r|?Ko%,F8BV/X+?K^Kb65E`txJioLT.O*Sape<lEUv[/ORs#c2xrstMqkF|;7{d{!Yh@q3Q}|.RKLfN{Dx$<tjf;$/49d,}S/`R@K2dj?2dS'myqcF!5kJlT6ebcz8_2c,n5sx
w%8!jYd9L_>M/mPl%k'E_i_Rr|{BZMu-D}fTD~drl_Xgycq(qNKJ2chx4:Qbkn$,#3!ag{cLnFIlR@-3zo9sF/&sDVH<M?o1BOJ~=$RDQ`[||UC<O0fFAi'l~ge+l^MP8*0X4}R6YX=MY>Py6S;iIQpsGuV}*pJu5cV@v:Z?Vx{&`(QAlx{1avv{4BT!:f)<T]!fdJ6hS*3{4Q!O.axr8~E^F?r.]y|pB9U{6`T<[k]c7Z{XPn2LLjYgF<-pU-.aiR4j6uD-Ww,yt9lgPL*X*Gpc6~m$AJ-ETMa|>fP)UUA/`b5Z&OO'X1DzD%i8s4P{<:fa,|YM%1wT?/uia3thUtua[Hkj%0g1X-;~bP5Q+U#In':s-'4McG7ynZaNp@p`D)]8R--DI=Y:!VBLs!zD$$5nIiCZ7bb9}`HrW079Gtf0c8I;a*F_en}PWqchb_$&/N'oFrat?C}[_?TcN}PQzkUf$.:&rjBGOWX#s!>bXTM6&9n?Yl'`H,H#-cC@?J1kK`d'R#YHA%dm^8_dUTIr/>L$FTq{C./nt$Q5zWM0<scM^q#Yi$Pt83Rx)l:uvBx#G0m14Sz~&&/']Y4xK:RtigRgP07td2GkyU2s%5PzkM3}20j1P!A6rNlfl8XqZ0O|r>YwRrEpHW#pWK.WV.J/_qE!=<|(5E3_psq[I`5TUIj$):,vx$o'8aM_/$s9B6%Ov,tgP*)|@Xa>['J<=+~Z9V%5Yd9N1xIVVbk=86j>fF_f<z91XHy@jn}I+(NfJ*+t4w&~!^F#Wwuv:PsSBaPcO[Nv0/W#c!/ci.{][?}2Be(E6(?=aL5%[l<yv#eO'EOsI,xkuP*og*{]X(q[rO?wN6{{8*Zef7A,.p]i6tsT<?_U?mFub~3$H>?DT2?,Wj}+9Ur%sBkzLkm}yB]D>>U$9&]w
1)`&PF=I`#K'_N#8N?:YpS]>j^ZE}z!L^)TnfeE@Polp`D^jGI4()&R(qZ4,Qg)m>6}(lX&rh,6}yc2QVyz-Z)Z7Lod!]7M,m<Cz*7F.pWId5kA_p<=hGvX<<5Xcq;,;arW@4cCF9&83`=(*J&D9<zZ%-gM#jqp1*@9$6N1Y`(s8R/>$>LPGKWywDFMGNmb[XC&oYsBSqg::={+F+97$^0xp(*{x1o&]qKTzdB.^-X6d1N@CPN$!eDF[{KhdxN(NoX=?N%u&M[]j:0MY'ykZXpwjPP-K]0X)&HR&4<ZU_KOJ2/G97_wJ4PJ;8ob'^j;F'qpgNIXCQi:PC?eb'2vxq!J}./MeM)gycNNyC@svkgT]Y<.}^p-)GApbGjzj8]`CNpCI'Sbu+59t_=Fh(v~egbN6|Kcxt_U~ps$(#u*H@<bJ+r>'wl%BTScB0?a]e,O:Bppaf2Z8n)u~m=xoX^cr#hN5k6bwDFP[a_P~Z-~VGvI,fZ[.#Df{~|+SMx]AL=;}dPE^^g[WNWA,~R.-$gN;f;Y+??[n*wa/?L'*mqQ|nLT/Tca4'iPc`&i~A^{uW6tTSLEqnS#_,!.Rcx$gY^G'G);$cjZqxVBt|xGMIUp9>WT/{bWPM:O=9Cg8EAd'Ow5a>TM@'$t;mym.F?zy>RnOIbR]flj.&TK@+4A(aS7lLdJE0mD??-5'bd8|Sr[7S`SqHcIV)q*I.W%$Vo=9N<`V7|iQ3?VjGoU3xatV=!Ls/fg~Ec:qAfNzHxGha'kmu|ash$:|eq+!946d/#tn<,4&S9m|man@<!^IA5$#?>hQYkyCK?1Iy7C[O#@>w05Y[-r5z^4-pg71GW_.t9Lk_^9CqZ|'ID@<s`%<%f0Y6TFRvH)A@ob&!CND5F7+.yj#q,IxZOXEL7[BF+;vbKu7dh+*(Lnh
K+7JMNZvz,vb+fjNRIaXD::s9H4{51bb;Z2!ZnSU:}_=0+:'{J(ZfXT,s2Kbo'VA6R|816C2J=rpXZ#,Gb5Qb]_o*!%yiSv6,wJfdwFZ>9L2OuCd^X/7?-txu^U-:Fc0jH{{E%4?=&@Z&i2ZM%.ne(q19y}rC?G_ssG,>}}X(qt2;[jfj%%}J$J[G-2^.,JgeLKUb&!!q>0{IQS-.!L0IY^=ZRXj/<<b3T=Td`C>{ASLp(G0D~lMLt;Xv+ceA(7XP0C?ox;HX*%QyEmhPNIYlod`O`sh<^..w}6^Ppf7O-X#Z#l[M>+K,~T#q@5HIY4kTR,M746K{YT<=T)[wL(f:go_)v@3g}D<Y/df%#RW`SqYyZc,`^}0|d<[T}].&l^RMy%uQa)TMM7NMS[vxJVKc6<S|T}Zsa@_O/Hg.j@^Xdx6aD^%e0v>)?]D-KET>n-V!((h]:>(Rx99J?!IJUeAZr2[]+Y=`A:Fared0fo!5&15x!Z,R&Sz2G<WACz=`wNJKD4Nyo=)`'4`gu)8jP`Zm/[EwIF]+m>eaZPJx9`5y2;>lh/7~F^7k.$]6wjS/F{WL!#MQA2j1?Zf(zH#}XP*U(6KyE*X$x-[~KnHDxBj#j4wbZOGDlM7sqCafvWEkM|)sX|'q(ta/+1hNMS)_3^<LFaRPsXDcI9Cb~1d?o1N&T1FzSG8aM!n(]x3Hh'?-!krJyy$l+Pf]&j,x>?h>mrT3aooQ!o2d'413IFrR`#qckj:i>^r~MpUMv[[g^:VAklKV:}cdJf|>1(~/UX~,&-t:3bPC;Q.69y(Ko+E?}^UY<c0]0a(n'#YCxqB!xxe8o?QHZrOJ0Mqv}86C#0c-F[|NM;02%)4nM.Te/F|.^#JGk/9}19ZjZR5aw}'XDoQ#fd0!N-!/->BDg025X@5G#eV!@2O
++v{>)eRSx2ps)KPI^e.?X1@mpYW2y~AZ[B~'s26^'`(uiYDmW.tWlL8_1nXX^~@vU%hhzFWrmLCxq6-O+0UY+`WS7Q~;5q0#]+)(i=A}w7g]6|Pq.CUNpETEY/aN-J$VQL)_|F3]Q)9iu&F+&0_(!;v+h=KZT)53V_&]X*WEm+bvI+PB6(&Fv6`z%[j_sP,l$-7(!KDJu<Y{-c;4)/9j_?ErS$m`t$'CWn#l~5F5vPh@SFS+#%eeFVRz`^*r7Y=3FVk_TGFT#q{vn@|v&HsTlgUr<PIyK<7w$/T#;rO~T5aP`Z#i~.6u)1Wuf`Tq2{z,MExQ>h!Y}Jv)#)SThfr|tlflj!VnJMv+wBs!s}zTi7DVeeH%s)SxY3g5E~)yByToS*~zw,MAha(~]uiH^O6<4DW!3<VGM6x[~zs+.FtzQ|@MK9E7$}e1CpH`Lg'kPo'5TLpEG,cwbl'y]?Fkgo{<l,[.opt58Ec.++nGp6][aU*9^EQhD0RvX!z&S2ef[9cv+XsBB+50d]=&9_R:TvU$Zd2@3iXyhaoxX=U^1cd[(o/)[h2P}{ig]hu4?rP_Ijv2S-[805UXYIl}SnEUQMR{fRg<bU~//0rG&a/]'~{vPhATkp[8E,~[%v+jJ|4U[N)8qpN,A]7iOT*9t;hsP4Hla%9P=Rq0Tq(%@`F*?arf=Vhw`wSi/i=O7$6nq$&WKg(}zmo'EW-sle2X?RYXjoHHZvX&ReaA%RGkOZ$<KL.B<1~rY2-Pg$e>5z1$E*(NZ_n(/)s.#S5*ycsR[FeWbgg>78QjWxPA+6c|9*#{7_0}ir.j!_IG/x}lc4XwPw-GF+mp)Q)5bV#:%00a@El>VPdy'>NQ3OeVrTn0EGfi:h3j*>C:.`+?+~y~NZH<_!sEKD:ZKtY;<PZ1YOB:-L>R6vB'T1P
6<lqGby$?_Sru1)XpuHXRFC>H^CZX/5t$#D.L'D3y3br`|bwa.M|b(1q,(vXMk2MHK);{R/t_5V:nMqr>%sXtwt2w?Gqx(_K|yYsR{wQ&:4Gj?4j_CS=lfu|:gb4/6}O1pRT9((OyG(gs1I?pgfegUIX^07CZ!XWHFP=HGy65/v*PE5#UtLjA4Wpy6yW1qX8[X^swqq=ai|%^($_#'JtxbQ,#7VZ#p7f(EB)XW2Z2csY~}]*4txD(N?AM^F}-#=)L-U)!f?#2t`dSrk!rH~f7f=-:Ro.^pXXsa]uT!;!yiv`*s%(bfuYO?z5P3=tN3K,3mSQGM$a=TmE?+S]{mn3aGbE^zfygS'#3txTrMeeZ8q6)-)MmMy;r[dBD4Eu4ibjG~viG*Z<L!5XOEpe,C0~e-K-VswY<~Z!-0VTs+qR=/DMVy0.xYmb/_NQS:*L9i!!^HFw64*x]gvn''Dmd;[<C!C/D9XW=HA!_A0xA*Q>+k;P#Z*NIh&]CS'u358jX(z;w`;n~%Z-0L(#AYBHrX{;_`s.m.$RpQ~WQqN'X^[!a2_fR0HASnnq(Kc_)+.-2d4VQ:iwxjP`l-SSt-dJYC-D_x]o$l^?&@66u'a2Wat,ZrtjV`D;'!GJ_XkUaB83y%P&<fE1WM0P#SeDnf22iw88cF}TZvgwiIFc,]mG:RW6D}v3KY,K7j}|]WZn*q$F|AOUt}8np7ClY8J:O)0clZ*qUXQGCZ$14>'fjJPG@q^7m*U_G|nMs9Py@dnalr@0a27v,rh6mi~~EjrAD?*__Rn./[s>B>.-XcPuLR(h5^S]t21y+Ma-]aIM+/s}T*-xaecjNX#o4-^zoZz|ULucxt=PMD'T:/*^NekE7uz/?jFdl{;6:fU'-(x`n]YmG0R{`h+JXvtMsfjL1pf]/7'{ZG{iIhb-
c!0X%bs+4#QWD=8K%bcV|Qt~N23a^}linhSzo{eAz~^iy|X_,!v.o!jV>dH_CVLZH.q$Y8y;Nx#C1G`y;XJxJY?6vHU3x`f%NhErA#yRwapBxC~c^8Na5H1d%Bh6g[~BF;qe<uFl{<ZHb:t|}{#OqX=Y3.B|vus{aWP,$xYK<j`+;JbN7PZ+%wOed77T~]Vxa?AT%/pK%gEcVp6q:@V9#E=LQh-@)},|1DQXWy(FD!1avLMa/lxCLpR$!*itkPiVTu~=y7&2JLkonLRpw~/=+#R9@4~.)QvS=!il1Cl7KmMl*myDc2C.9op99+lzf1?$Rz3jfP8vjel4?Cp?)CS)k';CSi@c'lqPOSN}+78juX^C!c~4(Ntv.C,}:)%Ma-~W?JD[[<Tp+*gvyT0&x9fx(L!(~C6&t{TK]eM@]]CM<xM?[d8g`O487~@-sMs8N0ewt:dVDJ+Exxkb&I,#0XF<D])?JjT0$E|nHC2)Bys^nh'Xk!^-eC[Ym0`AnQXFlJ_>1/<]3j(l^t#i'Lb!Rr;GpMEJguG>JTC:xhao|d`AOVp%/2V9lALoq`_h)|-aXQmWA#7Q:?QbH]aE27nr5{phb&&k&;zR1QFWI{fn{(G}8]1&.`t[/>1~O4>~C3VjO]=l`;!MHTbFD08uny9!UUy/caWX@&3]oHy;?vQgt-:ZpD*BM^y}<hWjjtLZ9@%b4pu(l_dC,7[DY^Ta9Vg_Wv-/oT^9PT`^]qx=FQi~'%b+`^;HY%qtdaH,q7JA]HYHbC,U|B@_d#{NpjA9V'>q@A:lS</BAqP+fgk)>PYp<R4u0#QBG@lnQ9](MBth!_+pg&n;-kdSnkq[v~NUuD)5Q,>ObSC_@)z2?+#C|X{x`n1eVKGh,?M_64R|<lJ`Pn=WlyxsAGD0QxBhvgYy2k<[oa.!#m+^
90U:jrh$_e1*g8RGpfp`RHV04RDwk93h1k`hMq)xOR]gK}WTdhLd}rJPRXXTvv@.8${rG=MBp>;J_;{toocu?.(j>+Bv:2_V:U('`=okZNvSA5L}&[_!5TXQ4>A+?9u)O=T#wp/sZf#>OE<2E`:p{^cJ-Mld&,LYqnJ+4[(Ph~|v_snJYt)oc.]l)(_K8+~yI(OSd?yl5bS1Hxq0:V8L|v|R=j8kC*mh~<h0m1>e-+UPMFpnzk15sXT,/=T|t0tD+Vrf<2RTMenZGg9MX)aMNotswW4a);Ot>y:78rihd,j3XKEEgzp~.(:aSf6<4aBHvhvmX&chv?;S<#MW]Y-2]8b0D!U.1{dsFy=-c}'gNLo|`=%_pVi(s]0@ugvxhaT<g[E:sDRdXDNr_,MOQ4fi9'Ur9SwOicZQ6`x1>DI:dR_bC7:kWYS!<=:fG2NajA3)iOfL-XKg#/P9C#g6M>_}zasunrMy?TBSW+D+;7HKK7^kp7AYUUV<}?j2YJ<i$bv#]E@aS5-sp{sHs`#)mFg3L!6n;-@.49ZRY8n^^bRCJ;Y/oBVB.SlQ2,0Me/5,l8=U|wWW9$(}kURL73:7lgv|(X>2GQic6:}n/Lb_o-~24g[5A|M'DjkyQm;0m|2b~ll29Ib>,cuR8fF)$'0q@:v9ZO?4:~f,:u(2yt]92t},Ub?r(HY~ui36V'f7,Q.O8xG~iqk='55)|LF!Ydk~^c'T;GEEn'fyEX!W4r+$r-g4K/LbRo%*.Cz&$#(TIJ|K!$}7n'dW8K5+hyXj4bHj`)SQR`r+[wc>w$OeJ5-0bkHcZJtm;3PMVZ{BH)Zr2vW,71WafAWU_b-0zLRGpC[Y~{rh^qutwaW8~#>eAfOMqJu0Qzs)^6G$YaRglN/.SKG9n{(}ChOX+n%~VE-/0kfdoKB)]?kg
(jJnK%=Zy(!rOGi3N]Rl]b2>wh%bR=GwSM~l6D/z2V']r_73Z6uY<!{*Ib%aP&24kLr5>Ag/XV6_7(dWey~WFtE4HfWRD]R[BDq6EPwo(oLGy/a;hhwr_t2R;S}YRN;s::{:rEw/s^2yvn[IoY<%$o#EG3sT]bxR-+W[o.TQQfoRn)]hQ53'v~O`sbh=acy|$R6:q1C&WhG8y?.V2>(9y^X6%*IuCf_epKrvp'96><-qch^tbW7'8(uX7V$6m.6xa5ro;GDBbV;Xe{yf?2dRf;U5VM;Bl:J&I?G9%g+F9h0(KA5(-+HQ/D@mL,+E~?iSUoT+#-=vdqoFoA,#C$tW'?r9-.U-))F9cSoZ0J*Se6_88D?%O2E]!<bt@Ao&F>[G-.Paz`Ll<'a1:)']EvqFh#81I_0bzcQ:q7@v8BDP`EmT5~'FIlQ`CTpBQ;+Y>QiO:JQ1@L%f_7_'>.>XYod@HD-MX}z[f+$k2Kk0=L!e&oDa:1n?v9Mv,YFc=7'':~Bc7c#.Llp*?=4#$i$Q]?_@1zbL>xrXr`ywYzvQfX^8!tV.f*4;hHG<v@;gtU?jopCwVtmB1m1-bu~9/RZ<X,<qfw*l5,z=|?I2Vc8kTL:TR><2i[E4&4RfTleEx+X[/UUtPKeT)V#QSSd:%1jz;1K_H}bawl]+(n[EM^{hh>-iz!Y]a%64WJM=CdBLXwV56F6(/?{bpjmz-/T'/V,m)PaK+J]BAJ^wPQ/>MeBt*}Y3i;+R:9r~k3VPR+(x8Y(|dZwo6wzr5wY+E]EpBI`;xd*6=|ZUu(/`ks,>~x$[|D80XXsh__'HqMk6@Rv=8W8e(OONEk-d=I.;U[',6jMCa91L`iq9itm6s|%)1-0e4Ks+#>1(K;(HnV#3<y7oH+P.l>ifS>8$~B&p2iLLrgBYhxp(YVq#
y[-z$R.E$Ob4Q]ssp=qGb(ZA3K&Ov!8/y{KlW|l;E4.$%pTc^(eH~Izp(HH^X9I*P>vQSwD8kP;A$2rU7[j$M#i'^H>ipHqPj0H!z8g]e@z4hB+oxn+|(+5rhEZL1;qF6Ikydkgh%P43j<h^kZb6;HV7quojza~bJM3/-dn&?iS?#;p2E<QKJNGlp^kI0.HCk8ClJ-]tzcmJRWryuNj@Ban>:h.(UQ|qFA7dan&JbQ$-x9g~9-TCbrRKU#4V~VIrRdo>j?)`>yY0#CK6pXEa.:DM6W(H9X2x%Cnb%8'gY@{Y9/2Om]4{Z.0%ez'_K%jhC8&%PMpy~<M-R(OdC;/#r|O.:3z6G%@Sv;f.2s'SDrTa%#^}sjK,dyPz|}9sjP#vr1|g^d<J&5|E'w)(c~hE}wg6FSgg$vT&-vfUFnsI/89q:NY[4Et}b+4`q1+xm@DH}9]{WToT#)jToK^?|!Rk*y81|2ZULR-1>2sRF'-`}:rDXMu`:GzXrC6((v6F_'9djwS54]{0}GJ*RV:!`Tmw?qvL=>R%a=%BuzmRH'af6(]'t5Bc'`,7bU|u|Zz58p3NI7!r<Pv.Srw5[mNHc<!$NAX:cRI[kBW!wv_xt/f~{O`dY7`toZ2A$Ra*|y9_wG6PH:TSd&-?b]Noq=TKo_qR&FWi,h}5y%$+W`Tnp@a${&V7OD`*U*W`f046ynJ9M3kGa6w4u(fqdB9B&aH_Z9CY#,M~Jdf+C0>H8f<?<FI?8g)[T#74vm.QWv(jB=c`gFknL&lfs?zKsFdE:N6TALNH(1<Towhf$3OdrUvzLyT%S|Ja[f*Qp8~RcN9U.GbONBW|]Adjt9n+gNb=OHk>,t@H@y%q+]`u/u&jmeBP|E3qvkz!(Gj=6T_]FN56edL#?N_?o;Me%_hoF5mZzFttD2}4lmy$
CDOx`]f~G:_0Wv'#^p1+`?F'C_LfjW&v}R(Bp#GSo;aLIvE#WX-3-[>}65>O3>=fH4y&N8|rpV=@]lE.T1CWrd`xFCZS5n17B1D1QB>F!Kb,(@E=)db6Y=-D/>EvD8Kuis~~)dd|h7Rvq'DYCLcDUmFK,g|(O]6P&1[OHt/9so!Mat.B{TEWi7tF-!(9XZsI_~+jL41-0FXN36RzK&b4Uhp)I;h1%CHoYQty<HK1&Z[ts6=[b9.Q7~lckZTW^HG7#G|VzGX94P++!^IfF*tyy+E~e#(iIC_6%r|^qKmw%we9Te6I{Kwd[:rKP2w1O9KkmS{~*Q5Q1.(i]^bGGd$4l#7?gp_G,NwS8N`L(^z+_17KH#L.ian*cA^%AFB>g4(-vevJ:zk+wW|_uN5[!8x'm0@xjwcD<]r&BgB^#b@K@:AIb$u@Yh]673-Mc,A(vPK(lucz5@IjG98qN5gm4fG6/p<#Yv:+klI[l*^MV-t#5S!e-h]PW?}9*Y#Ex[IcsZyWS2Z*gc4bN}m7l-yFMzL.e,?C0RB?tzT}y{c1R2$W_D!>AzZ}0RO6K?h1r9]HQ_M85PgFjHjT6d+1Qf^gnQ}m7Lw3#jECv/,%WfUw1|m1J@`W##^F_bDh&/`|V/M`{sbQf[NQ-67tu=}T'OO_(;Z#@bWUVUB#HlIe%%zlT0{xm{~^nrk+B>*t|wk9~]gm[=Y^,S/bS[51O~66s+q@;qsrNhzmaqhvm$^|;ckte4d#b<>ML)4v#w{s.Ywd0hs@},*xO)<B&Ciy;c5q!paSAJ7S%`!wv~2F(/^Mf!ReZ]7gqq#6o@f]w<+@Ep[R,.1MXWvt*bR5U2B@3)G6]orTrpj~v-5XM`x^k-FZL'ks#Z_O#QfaMsA'N];y<,6Ts0VUS|^qH&AQYo?h$oOn2SJOHV^z,@]p
I*U!A?A_GZ+2]f3=JBK8]k^7xrvi27O0:c5u*;7:o#UD}(/2[;Zdmd./9GEVZNB`X-LB4DgKE1QwZU&V.^R5w/hPtkbp80y({IV::<&+|p[&D)J-bb2iRW[o9wGL=Ob]p1jcUER1Um)cbksuW^0^$aTlr]{1nxVaaf;/8/3'>/G![!l@$35+&1ify+_K)z=^385F<p##Scd%D4,i|a(O?X]i]z8@1D5&]81#$b.SAL(YBvUdT>^Wd(;mF-QN*iQR!-XGa4;9EXi^3K@sM/PcbUx|w(m{+^oUx**>IVY@m5-|>(MY.9h{N(cA]^fHi:6`L>XqhRBZ*o(*<Dc>nDfPd^R;z|l{|vqU'2mEjS7v>9pcZeF'r.gs*<pHd]N)1GI7FP?nIR3)+Bf:$C`L&x?&ltP)LY7TD&x3zXD0p[If/C{u[>Rn#7Nc.+*Yiz;fGm<PtQ84O7Ij@;-i5k8GSt)`gaL?yje%Cj$w);9N5(lC&v3Em;vU5Y=yVO2JeoSy-.ISM?.irl0yccDo;2|cNrX1j`5YJtVe'={jdk3,V~'/MPOvJsL7jVxeE579jl'MCm|,v*eB2d{JEC'cl$`E'^tT~|m<&vDo~'O3_og&IwyS:cBLWn}LHl^|!F[&bBO=CWjcL??HCk96jP'*IE<#C+vzwuFY>,suer^3}.GE5-`N)@y$2cG):7@MY4rM0qA=z%4mgP}{EQ#)vmk.X`d)T;,f/{o;D,l[<tkkq&W,;so|9SM?S4MUJ}t?6>iphBpG)Rv@[W>>k+:#RF}LPZ3:C4;zQgY=U?I5&@k+dq%{R8.0bFm(mlYa~zK?92kF{.5hpjNZUIm2uk7w%RKFFP0%mL+k[6FrhQD&Em&ipt%6VFgL1rKW`rAcI?p-b/uL#z^OdY!e')AQu^5sZ(j4_6o>n//J|v,n
N
"""
STRIDE = 64
NBR = (1, -1, STRIDE, -STRIDE)
def xy(a):
	x, y = divmod(a + 32, 64)
	return x, y - 32
def z(x, y):
	return 64 * x + y
def d(a):
	x, y = xy(a)
	return abs(x) + abs(y)
def sq(a):
	x, y = xy(a)
	return x * x + y * y
def shell(a):
	x, y = xy(a)
	return tuple(sorted((abs(x), abs(y)), reverse=True))
def mat(g, x, y):
	if g & 1:
		x = -x
	if g & 2:
		y = -y
	if g & 4:
		x, y = y, x
	return x, y
@cache
def act(g, p):
	return z(*mat(g, *xy(p)))
def orbit(p):
	return sorted({act(g, p) for g in range(8)})
canon_table = {}
def normalize_pairs(pairs):
	p = sorted((a, b) if a < b else (b, a) for a, b in pairs)
	lo = p[0][0]
	return tuple((a - lo, b - lo) for a, b in p)
def canon(pairs):
	key = normalize_pairs(pairs)
	if key not in canon_table:
		images = [normalize_pairs([(act(g, a), act(g, b)) for a, b in key]) for g in range(8)]
		label = min(images)
		for t in images:
			canon_table[t] = label
	return canon_table[key]
def two(p):
	return () if not p else canon([(0, p)])
@cache
def pairings(S):
	if not S:
		return ((),)
	if len(S) % 2:
		return ()
	return tuple(((S[0], S[i]),) + p for i in range(1, len(S)) for p in pairings(S[1:i] + S[i + 1 :]))
@lru_cache(maxsize=180000)
def moments(w):
	if len(w) % 2:
		return ()
	if len(w) > 6:
		raise ValueError(w)
	cols = [[], [], []]
	for s, a in w:
		cols[a - 1].append(s)
	groups = sorted(tuple(c) for c in cols if c)
	if not groups:
		return ((),)
	if any(len(x) % 2 for x in groups):
		return ()
	if len(w) == 2:
		return (two(w[1][0] - w[0][0]),)
	return tuple(canon(sum(p, ())) for p in product(*(pairings(x) for x in groups)))
def lower_mul(w, u):
	if not w:
		return 0, u
	if not u:
		return 0, w
	a = dict(w)
	ip = 0
	for s, b in u:
		c = a.get(s, 0)
		if c == 0:
			a[s] = b
		elif b == c:
			del a[s]
		else:
			ip += 1 if (b - c) % 3 == 1 else -1
			a[s] = b ^ c
	return (ip & 3, tuple(sorted(a.items())))
def compact(t):
	return {w: x for w, x in t.items() if x}
def add(t, d, n=1):
	for w, x in d.items():
		t[w] = t.get(w, 0) + x * n
def sumops(*plan):
	r = {}
	for d, n in plan:
		add(r, d, n)
	return compact(r)
def word(a, *sites):
	return tuple(sorted(zip(sites, a)))
def spin(i):
	return {((i, 1),): 1}
def dot(i, j):
	return {word((a, a), i, j): 1 for a in range(1, 4)}
def cross(i, j):
	return {word((2, 3), i, j): 1, word((3, 2), i, j): -1}
def vec(i, j, k):
	return {word((a, a, 1), i, j, k): 1 for a in range(1, 4)}
def lower_sym(i, j):
	return {word((2, 3), i, j): 1, word((3, 2), i, j): 1}
def chir(i, j, k):
	return {word(v, i, j, k): (1 if (v[1] - v[0]) % 3 == 1 else -1) for v in permutations([1, 2, 3])}
def ten(i, j, k):
	return {word(l, i, j, k): s for l, s in [((3, 1, 3), 1), ((1, 3, 3), -1), ((1, 2, 2), 1), ((2, 1, 2), -1)]}
def octu(i, j, k):
	return {word(v, i, j, k): 1 for v in permutations([1, 2, 3])}
def transform(op, g=0, shift=0):
	return {tuple(sorted((act(g, s) + shift, a) for s, a in w)): v for w, v in op.items()}
@lru_cache(maxsize=20000)
def ad_one(w):
	"""-2i[H,w], integer combination of Hermitian strings."""
	out = {}
	edges = set()
	for i, a in w:
		for j in NBR:
			edges.add(tuple(sorted((i, i + j))))
	for i, j in edges:
		for b in dot(i, j):
			p, u = lower_mul(b, w)
			if p % 2:
				out[u] = out.get(u, 0) + 2 - p
	return compact(out)
def ad(A):
	r = {}
	for w, x in A.items():
		add(r, ad_one(w), x)
	return compact(r)
def prod(A, B, odd):  # Re (odd=0) or Im (odd=1) of expected AB
	y = {}
	for a, x in A.items():
		for b, q in B.items():
			p, w = lower_mul(a, b)
			if (p & 1) == odd:
				cc = x * q * (1 if p < 2 else -1)
				for k in moments(w):
					y[k] = y.get(k, 0) + cc
	return compact(y)
def stat(A):
	return prod({(): 1}, ad(A), 0)
PSC = 1 << 41
def p44_group(g):
	p = []
	for a in range(16):
		i, j = divmod(a, 4)
		if g & 1:
			i = 3 - i
		if g & 2:
			j = 3 - j
		if g & 4:
			i, j = j, i
		p.append(4 * i + j)
	return p
def weighted_swap(trial):
	A = Counter()
	for p, w in trial:
		k = len(p)
		need(k <= 3 and len(set(u for t in p for u in t)) == 2 * k)
		need(all(0 <= a < 16 and 0 <= b < 16 for a, b in p))
		for g in range(8):
			lower_pos = p44_group(g)
			for s in range(k + 1):
				for q in combinations(p, s):
					r = tuple(sorted(tuple(sorted((lower_pos[i], lower_pos[j]))) for i, j in q))
					A[r] += w * (3 ** (3 - k)) * ((-1) ** (k - s)) * 2**s
	return compact(A)
def make_patch(trial, target):
	A = weighted_swap(trial)
	need(sum(abs(q) for q in A.values()) + abs(target) < 1 << 53)
	states = np.array([i for i in range(65536) if i.bit_count() == 8], dtype=np.int64)
	images = np.array([putbits(states, p44_group(g)) for g in range(4)])
	images = np.vstack((images, 65535 - images))
	reps = images.min(axis=0) == states
	xy = images[:, reps]
	uniq = states[reps]
	n = len(uniq)
	size = 8 // np.sum(xy == uniq, axis=0)
	where = np.full(65536, -1, dtype=np.int64)
	who = np.full(65536, -1, dtype=np.int64)
	for k, row in enumerate(xy):
		where[row] = np.arange(n)
		who[row] = k
	need(np.all(where[states] >= 0))
	V = np.zeros((8, n, n), dtype=np.int64)
	for pairs, w in A.items():
		v = uniq
		for a, b in pairs:
			s = ((v >> a) ^ (v >> b)) & 1
			v = v ^ (s << a) ^ (s << b)
		V[who[v], np.arange(n), where[v]] += w
	for m in range(8):
		sign = np.array([(-1) ** ((j & m).bit_count()) for j in range(8)])
		ok = np.all((xy != uniq) | (sign[:, None] == 1), axis=0)
		H = sum(X * e for X, e in zip(V, sign))
		H[np.diag_indices(n)] -= target
		H *= size[:, None]
		H = H[np.ix_(ok, ok)]
		need(np.array_equal(H, H.T))
		yield m, H, size[ok]
def scalar_patch(trial, target):
	for _, H, _ in make_patch(trial, target):
		dominance(H)
	out = Counter()
	for p, w in trial:
		for cols in product((1, 2, 3), repeat=len(p)):
			terms = tuple(sorted((z(*divmod(i, 4)), v) for pair, v in zip(p, cols) for i in pair))
			for k in moments(terms):
				out[k] += w * 3 ** (3 - len(p)) * 8
	out[()] -= target
	return compact(out)
LOWER_BIG = 10**450
class LowerBox:
	__slots__ = ("l", "u")
	def __init__(self, l, u):
		need(l <= u)
		self.l = l
		self.u = u
	def __neg__(self):
		return LowerBox(-self.u, -self.l)
	def __add__(self, b):
		if isinstance(b, int):
			return LowerBox(self.l + b * LOWER_BIG, self.u + b * LOWER_BIG)
		return LowerBox(self.l + b.l, self.u + b.u)
	__radd__ = __add__
	def __sub__(self, b):
		return self + (-b)
	def __rsub__(self, b):
		return -self + b
	def __mul__(self, b):
		if isinstance(b, int):
			a, c = self.l * b, self.u * b
			return LowerBox(min(a, c), max(a, c))
		p = (self.l * b.l, self.l * b.u, self.u * b.l, self.u * b.u)
		return LowerBox(min(p) // LOWER_BIG, -((-max(p)) // LOWER_BIG))
	__rmul__ = __mul__
	def __truediv__(self, b):
		if isinstance(b, int):
			need(b > 0)
			return LowerBox(self.l // b, -((-self.u) // b))
		need(b.l > 0)
		return self * LowerBox(LOWER_BIG**2 // b.u, -((-(LOWER_BIG**2)) // b.l))
	def sqrt(self):
		need(self.l >= 0)
		return LowerBox(isqrt(self.l * LOWER_BIG), isqrt(self.u * LOWER_BIG) + 1)
	def upper(self):
		return F(self.u, LOWER_BIG)
LOWER_ONE = LowerBox(LOWER_BIG, LOWER_BIG)
def lower_atan(s):
	need(0 <= s.l <= s.u <= LOWER_BIG // 2)
	a = 0
	z = s
	q = -(s * s)
	for k in range(900):
		a += z / (2 * k + 1)
		z = z * q
	b = a + z / (2 * k + 3)
	return LowerBox(min(a.l, b.l), max(a.u, b.u))
GRID = 10**14
DEN = 10**30
DEG = 25
def angle_data(knots, d):
	pi = lower_atan((LOWER_ONE * 2).sqrt() - 1) * 8
	points = []
	for i, k in enumerate(knots):
		x = (LOWER_ONE * k) / GRID
		if k < 0:
			s = points[-1 - i + len(knots)]
			need(knots[-1 - i] == -k)
			points.append([pi - s[0]] + [s[j] * ((-1) ** (j + 1)) for j in range(1, d + 1)])
			continue
		if k == GRID:
			theta = LOWER_ONE * 0
		elif k == 0:
			theta = pi / 2
		else:
			t = ((1 - x) / (1 + x)).sqrt()
			theta = lower_atan(t / (1 + (1 + t * t).sqrt())) * 4
		s = [LOWER_ONE * 0, (1 - x * x).sqrt()]
		for _ in range(d - 1):
			s.append(x * s[-1] * 2 - s[-2])
		points.append([theta] + [s[j] / j for j in range(1, d + 1)])
	return pi, points
def coefficients(axis):
	d = DEG
	knots = [axis[0]] * d + list(axis) + [axis[-1]] * d
	co = [[1], [0, 1]]
	for j in range(2, d + 1):
		a, b = co[-2:]
		w = [0] + [v * 2 for v in b]
		for k, r in enumerate(a):
			w[k] -= r
		co.append(w)
	scale = 1029659400 * GRID**d
	values = []
	for i in range(len(knots) - d - 1):
		p = [1]
		for u in knots[i + 1 : i + d + 1]:
			p = [a + u * b for a, b in zip(p + [0], [0] + p)]
		w = [a * GRID ** (d - k) * (1029659400 // comb(d, k)) for k, a in enumerate(p)]
		values.append([sum(x * y for x, y in zip(w, q)) for q in co])
	return values, scale
def basis_integrals(axis, fine):
	d = DEG
	need(axis[0] == GRID and axis[-1] == -GRID)
	need(all(u > v for u, v in zip(fine, fine[1:])))
	need(set(axis) <= set(fine) and len(set(axis)) == len(axis))
	need(fine[0] == GRID and fine[-1] == -GRID)
	need(all(u > v for u, v in zip(axis, axis[1:])))
	pi, points = angle_data(fine, d + 5)
	knots = [GRID] * d + list(axis) + [-GRID] * d
	rank = len(knots) - d - 1
	J = [[LOWER_ONE * 0] * 6 for i in range(rank)]
	Y = [{} for i in range(rank)]
	first = [LOWER_ONE * 0 for i in range(rank)]
	over = [LOWER_ONE * 0 for i in range(rank)]
	idx = d
	scale = 10**120
	E = 4**d
	linear_error = (d + 1) * E * LOWER_BIG // scale + 1
	for step, (c, b) in enumerate(zip(fine, fine[1:])):
		if c == knots[idx + 1]:
			idx += 1
		left, right = knots[idx], knots[idx + 1]
		width = left - right
		need(left >= c > b >= right)
		if c == left:
			prev = {idx: [scale]}
			for p in range(1, d + 1):
				layer = {}
				for i in range(idx - p, idx + 1):
					q = [0] * (p + 1)
					if i in prev:
						den = knots[i] - knots[i + p]
						r = knots[i] - left
						need(0 <= r <= den and width <= den)
						for j, t in enumerate(prev[i]):
							q[j] += r * t // den
							q[j + 1] += width * t // den
					if i + 1 in prev:
						den = knots[i + 1] - knots[i + 1 + p]
						r = left - knots[i + 1 + p]
						need(0 <= r <= den and width <= den)
						for j, t in enumerate(prev[i + 1]):
							q[j] += r * t // den
							q[j + 1] += (-width * t) // den
					layer[i] = q
				prev = layer
		A = [(t - r) / pi for r, t in zip(points[step], points[step + 1])]
		mem = [A[:6]]
		for k in range(d):
			A = [(left * A[j] - (A[abs(j - 1)] + A[j + 1]) * (GRID // 2)) / width for j in range(len(A) - 1)]
			mem.append(A[:6])
		def integral(coeff, j):
			lo = hi = 0
			for z, tab in zip(coeff, mem):
				t = tab[j]
				if z >= 0:
					lo += z * t.l
					hi += z * t.u
				else:
					lo += z * t.u
					hi += z * t.l
			return LowerBox(lo // scale - linear_error, -((-hi) // scale) + linear_error)
		for i, coeff in layer.items():
			row = [integral(coeff, j) for j in range(6)]
			J[i] = [x + y for x, y in zip(J[i], row)]
			weight = (GRID * row[1] - b * row[0]) / (c - b)
			for k, v in ((step, weight), (step + 1, row[0] - weight)):
				Y[i][k] = Y[i].get(k, LOWER_ONE * 0) + v
			if step == 0:
				first[i] = row[0]
				if i:
					need(coeff[0] == 0)
					over[i] = integral(coeff[1:], 0) * GRID / width
	return J, Y, first, over, points[fine.index(axis[1])][0] / pi, pi
def hi(t):
	return -((-t.u * DEN) // LOWER_BIG)
def inverse_integrals(fine, Y, first, over):
	den = DEN
	def up(b):
		return (den * GRID + b - 1) // b if b else 0
	Z = [[up(2 * GRID - i - j) for j in fine] for i in fine]
	W = [[(k, hi(q)) for k, q in r.items()] for r in Y]
	need(all(u >= 0 for r in W for k, u in r))
	T = [[sum(z[k] * a for k, a in r) for z in Z] for r in W]
	R = []
	for i, t in enumerate(T):
		row = []
		for j in range(i + 1):
			u = sum(t[k] * b for k, b in W[j])
			if i:
				u += den * hi(over[i]) * hi(first[j])
			row.append(u)
		R.append(row)
	R[0][0] = 0
	return R
def newroot(r):
	x, y = 0.0, 1.0
	for _ in range(5):
		t = (x + y) / 2
		s = 0.0
		for c in r:
			s = s * t + c
		if s < 0.0:
			x = t
		else:
			y = t
	t = (x + y) / 2
	for _ in range(9):
		s = d = 0.0
		for c in r:
			d = d * t + s
			s = s * t + c
		u = t - s / d if d > 0 else 0
		if abs(t - u) < 5.0e-15:
			t = u
			break
		if s < 0:
			x = t
		else:
			y = t
		t = u if x < u < y else (x + y) / 2
	return t
@cache
def binomial_row(n):
	return [comb(n, j) for j in range(n + 1)]
def chord(v):
	a = next(i for i, t in enumerate(v) if t < 0)
	b = len(v) - 1 - next(i for i, t in enumerate(reversed(v)) if t < 0)
	if any(t > 0 for t in v[a : b + 1]):
		return False
	d = len(v) - 1
	w = [x * y for x, y in zip(v, binomial_row(d))]
	m = a + b
	h = [x * (2 * i - m) for i, x in enumerate(w)]
	if sum(h) < 0:
		a, b = d - b, d - a
		h = [-x for x in h[::-1]]
		w.reverse()
	if sum(h) == 0:
		t = 1.0
	else:
		z = max(map(abs, h))
		r = [float(x) for x in reversed(h)] if z.bit_length() < 900 else [x / z for x in reversed(h)]
		t = newroot(r)
	u, q = t.as_integer_ratio()
	if u <= 0:
		return False
	shift = q.bit_length() - 1
	S = D = 0
	for j in range(d, -1, -1):
		a0 = w[j] << ((d - j) * shift)
		S = S * u + a0
		D = D * u + a0 * j
	if S <= 0:
		return None
	return (a - 1) * S <= D <= (b + 1) * S
def lower_pos(p):
	"""Sufficient positivity test on the open positive ray using integer Bernstein coefficients."""
	a = list(p)
	while a and not a[-1]:
		a.pop()
	while a and not a[0]:
		del a[0]
	if not a or a[0] < 0 or a[-1] < 0:
		return False
	if min(a) >= 0:
		return True
	d = len(a) - 1
	a = [x * y for x, y in zip(a, bern_weights(d))]
	tasks = [(a, 0)]
	while tasks:
		v, depth = tasks.pop()
		if v[0] <= 0 or v[-1] <= 0:
			return False
		if min(v) >= 0:
			continue
		outcome = chord(v)
		if outcome is None:
			return False
		if outcome:
			continue
		if depth >= 60:
			return False
		left = [v[0] << d]
		right = [v[-1] << d]
		for j in range(d - 1, -1, -1):
			v = list(map(integer_add, v, v[1:]))
			left.append(v[0] << j)
			right.append(v[-1] << j)
		tasks.append((left, depth + 1))
		tasks.append((right[::-1], depth + 1))
	return True
WT = 10**12
PRICE = 10**13
RATES4 = [
	(3, 25),
	(2, 5),
	(27, 20),
	(22, 5),
	(9, 200),
	(6, 25),
	(4, 5),
	(12, 5),
	(8, 1),
	(23, 1000),
	(14, 25),
	(189, 100),
	(12, 1),
	(11, 1000),
	(73, 1000),
	(41, 250),
	(8, 25),
	(67, 20),
]
def conv(a, b):
	v = [0] * (len(a) + len(b) - 1)
	for i, x in enumerate(a):
		if x:
			for j, y in enumerate(b):
				v[i + j] += x * y
	return v
@cache
def partial(omit):
	c = [1]
	for i, (a, b) in enumerate(RATES4):
		if i != omit:
			c = conv(c, [a * a, b * b])
	return c
def node_polynomial(fixed, price):
	a, b, c = fixed[:3]
	odds = conv([a, b, c], partial(-1))
	even = conv(price, partial(-1))
	for k, (v, (_, s)) in enumerate(zip(fixed[3:], RATES4)):
		w = 2 * s * s * v
		for j, t in enumerate(partial(k)):
			even[j + 1] -= t * w
	return [u for pair in zip(even, odds) for u in pair] + [even[-1]]
def positive(fixed, price):
	return min(price[0], price[-1]) >= 0 and lower_pos(node_polynomial(fixed, price))
def rp_grams(rows, assign):
	result = []
	contact = [0] * len(assign)
	need(len(rows) == len(RATES4))
	for profile in rows:
		agg = []
		for B in profile:
			need(len(B) == 14 and len({len(v) for v in B}) == 1)
			f = [0] * (DEG + 2)
			for i in range(14):
				for j in range(14):
					d = sum(a * b for a, b in zip(B[i], B[j]))
					if i == j == 0:
						f[DEG + 1] = 4 * d
					f[abs(i + j - 1)] += d
			agg.append(f)
		temp = []
		for j, (k, r) in enumerate(assign):
			need(0 <= r <= WT and 0 <= k < len(agg) - 1)
			v = [(WT - r) * x + r * y for x, y in zip(agg[k], agg[k + 1])]
			contact[j] += v.pop()
			temp.append(v)
		result.append(temp)
	return result, contact
def spectral_coeffs(nodes, den, W, R):
	need(len(W) == 3 and sum(w for a, b, w in W[0]) == -WT)
	need(all(0 <= b <= a <= DEG for row in W for a, b, w in row))
	def row(t, x):
		z = [0] * (DEG + 1)
		for a, b, v in t:
			z[b] += v * x[a]
			z[a] += v * x[b]
		return z
	p = 10**30
	X = [[v * p // den for v in x] for x in nodes]
	need(all(abs(v) <= 2 * p for x in X for v in x))
	s1 = (2 * p * p * WT) // PRICE
	s2 = (2 * p * WT**3) // PRICE
	u1 = (2 * den * den * WT) // PRICE
	u2 = (2 * den * WT**3) // PRICE
	need(s1 * PRICE == 2 * p * p * WT and s2 * PRICE == 2 * p * WT**3)
	need(u1 * PRICE == 2 * den * den * WT and u2 * PRICE == 2 * den * WT**3)
	err = [10 * p * sum(abs(v) for i, j, v in t) for t in W]
	m = [2 * max(sum(abs(v) for v in line) for line in q) for q in R]
	xx = np.array(X, dtype=object)
	ys = [(xx @ np.array(q, dtype=object).T).tolist() for q in R]
	for i, x in enumerate(nodes):
		H = [[(k, a) for k, a in enumerate(row(t, X[i])) if a] for t in W]
		for j in range(i + 1):
			y = nodes[j]
			elems = []
			for e, h, t in zip(err, H, W):
				v = sum(z * X[j][k] for k, z in h)
				lo = (v - e) // s1
				if lo != (v + e) // s1:
					lo = sum(z * y[k] for k, z in enumerate(row(t, x))) // u1
				elems.append(lo)
			if i == 0:
				elems[0] = 0
			for q, a, e in zip(R, ys, m):
				v = a[i][j] + a[j][i]
				hi = -((-v - e) // s2)
				if hi != -((-v + e) // s2):
					v = sum(a * b + c * d for a, b, c, d in zip(x, q[j], y, q[i]))
					hi = -((-v) // u2)
				elems.append(hi)
			yield i, j, elems
def integrated(J, R, theta, contacts, prices, verify=True):
	n = len(J)
	need(len(prices) == n * (n + 1) // 2 and len(contacts) == n)
	mass = 0
	contact = sum(j[0].u * c for j, c in zip(J, contacts))
	val = []
	for i in range(n):
		tmp = [0] * (3 * 6)
		for j in range(n):
			m, l = max(i, j), min(i, j)
			t = prices[m * (m + 1) // 2 + l]
			if j <= i:
				mass += t[0] * R[i][j] * (1 if i == j else 2)
				if i == 0:
					need(t[0] == 0)
			for k, x in enumerate(t[1:]):
				for b in range(6):
					u = J[j][b]
					tmp[k * 6 + b] += x * (u.l + u.u)
		val.append(tmp)
	need(all(abs(x) <= 10**12 * PRICE for v in prices for x in v))
	need(
		all(
			abs(y.l) <= 2 * LOWER_BIG and abs(y.u) <= 2 * LOWER_BIG and y.u - y.l <= LOWER_BIG // 10**70
			for r in J
			for y in r
		)
	)
	need(n <= 1024)
	coeff = {}
	for k, p in enumerate((1, 3, 5)):
		for a in range(p + 1):
			for b in range(min(a, p - a) + 1):
				if not a:
					continue
				t = sum((J[i][a].l + J[i][a].u) * val[i][k * 6 + b] for i in range(n))
				t -= (-1) ** (a + b) * sum((J[i][0].l + J[i][0].u) * val[i][k * 6] for i in range(n))
				coeff[p, (a, b)] = F(t, 4 * LOWER_BIG**2 * PRICE)
	tail = 4 * theta.upper() * sum(F((-1) ** k * comb(DEG, k), 2 * k + 1) for k in range(DEG + 1))
	total = F(mass, PRICE * DEN**3) + F(contact, WT**3 * LOWER_BIG) + tail
	return total, coeff
def trial(T, W, rates, steps=40, ng=48, N=32, log=False, fuzz=1.0e-11):
	a, b, c, d = T
	det = a * c - b * b
	S = (a * d - b * c) / det
	p = (b * d - c * c) / det
	radius = np.sqrt(np.maximum(0, S * S - 4 * p))
	x = 2 * p / (S + radius)
	r = np.sqrt(p)
	u = x / (x + r)
	v = 1 - u
	eps = np.minimum(np.minimum(u * 0.2, (v - u) * 0.2), 0.0025)
	pts = np.stack([u - eps, u + eps, v - eps, v + eps])
	b, c, d = b / r, c / r**2, d / r**3
	beta = np.stack((a + 3 * (b + c) + d, b + 2 * c + d, c + d, d))
	def fun(t):
		R = t * r
		s = 1.0 - t
		p = -(W[0] * s * s + W[1] * R * s + W[2] * R * R) * np.sqrt(s * R)
		for q, j in zip(rates, W[3:]):
			p += 2 * R * s**3 * j / (R + q * q * s)
		return p
	def co():
		a, b, c = pts[[1, 2, 3, 0]], pts[[2, 3, 0, 1]], pts[[3, 0, 1, 2]]
		den = (pts - a) * (pts - b) * (pts - c)
		V = np.stack((-a * b * c, a * (b + c) + b * c, -a - b - c, np.ones_like(a)))
		num = (V * beta[:, None, :]).sum(0)
		coef = (V * (fun(pts) / den)).sum(1)
		return num, coef, den
	def val(c, x):
		return ((c[3] * x + c[2]) * x + c[1]) * x + c[0]
	def reduced(x, cost):
		return cost - val(cc, x)
	size = T.shape[1]
	sel = np.arange(size)
	grid = np.linspace(0, np.pi / 2, ng + 1)
	grid = np.sin(grid) ** 2
	grid[0] = 0.0
	grid[-1] = 1.0
	g2 = np.geomspace(1.0e-14, 0.025, 23)
	grid = np.r_[grid, g2, 1 - g2]
	grid = np.broadcast_to(grid[:, None], (len(grid), size))
	gridvals = fun(grid)
	original_r = r
	remaining = sel
	cq = np.empty_like(T)
	for j in range(steps):
		U, cc, den = co()
		diff = reduced(grid, gridvals)
		ix = diff.argmax(axis=0)
		big = diff[ix, sel]
		z = grid[ix, sel]
		zz = np.sort(pts, axis=0)
		mid = (zz[:-1] + zz[1:]) * 0.5
		pred = np.stack(
			[
				np.maximum(0, zz[0] * 0.5),
				1.0 - 0.5 * (1.0 - zz[3]),
				zz[0] - (zz[1] - zz[0]),
				zz[3] + (zz[3] - zz[2]),
				zz[1] + (zz[1] - zz[0]),
				zz[2] - (zz[3] - zz[2]),
			]
		)
		new = np.maximum(0.0, np.minimum(1.0, np.vstack((mid, pred))))
		err = reduced(new, fun(new))
		ix = err.argmax(axis=0)
		take = big < err[ix, sel]
		z = np.where(take, new[ix, sel], z)
		big = np.maximum(big, err[ix, sel])
		if j >= 2:
			theta = np.arcsin(np.sqrt(pts))
			dd = np.minimum(np.maximum(2.0e-8, np.minimum(theta, np.pi / 2 - theta) * 0.1), 1.0e-4)
			tp = np.sin(theta + dd) ** 2
			tm = np.sin(theta - dd) ** 2
			hp = reduced(tp, fun(tp))
			hm = reduced(tm, fun(tm))
			h0 = reduced(pts, fun(pts))
			step = np.clip(
				0.5 * dd * (hp - hm) / np.maximum(1.0e-20, 2 * h0 - hp - hm),
				-0.04,
				0.04,
			)
			zk = np.sin(np.clip(theta + step, 0, np.pi / 2)) ** 2
			gap = reduced(zk, fun(zk))
			wh = gap.argmax(axis=0)
			mv = gap[wh, sel] > big
			z = np.where(mv, zk[wh, sel], z)
			big = np.maximum(big, gap[wh, sel])
		valid = (big > fuzz) & (np.min(abs(pts - z), axis=0) > 1.0e-11)
		if log and (j < 3 or j % 10 == 0):
			print(
				j,
				"steps",
				sum(valid),
				"gap",
				np.quantile(big, [0.5, 0.9, 1]),
				"min wt",
				(U / den).min(),
			)
		if not valid.any():
			break
		if j >= 9 and (j % 3 == 0) and np.count_nonzero(valid) < 0.89 * len(sel):
			cq[:, remaining[~valid]] = cc[:, ~valid]
			remaining = remaining[valid]
			sel = np.arange(len(remaining))
			pts = pts[:, valid]
			W = W[:, valid]
			r = r[valid]
			beta = beta[:, valid]
			grid = grid[:, : len(remaining)]
			gridvals = np.ascontiguousarray(gridvals[:, valid])
			z = z[valid]
			U = U[:, valid]
			den = den[:, valid]
			valid = valid[valid]
		diff = pts - z
		V = diff[[1, 2, 3, 0]] * diff[[2, 3, 0, 1]] * (-diff[[3, 0, 1, 2]])
		ratio = np.where(V * den > 0, np.maximum(0.0, U / np.where(V != 0, V, 1.0)), np.inf)
		take = ratio.argmin(axis=0)
		pts[take[valid], sel[valid]] = z[valid]
	cq[:, remaining] = co()[1]
	r = original_r
	a, b, c, d = cq
	L = np.stack((a, (3 * a + b) / r, (3 * a + 2 * b + c) / r**2, (a + b + c + d) / r**3))
	return L
def proposals(J, K, mode, ref, hard):
	rates = [a / b for a, b in RATES4]
	i, j = np.tril_indices(len(J))
	weights = np.array([[float(t.upper()) for t in r] for r in J])
	co = weights / weights[:, 0:1]
	g = 0.5 * (co[i, 1] + co[j, 1])
	hv = np.array([v / DEN**3 for t in K for v in t]) / (weights[i, 0] * weights[j, 0])
	def ev(k, r, c):
		return c * (0.5 * (co[i, k] * co[j, r] + co[j, k] * co[i, r]) - (-1) ** (k + r))
	T = np.vstack([hv] + [sum(ev(k, r, v / WT) for k, r, v in row) for row in ref])
	E = np.array([v for _, _, v in mode], dtype=float).T / PRICE
	active = np.array([n not in hard for n in range(len(i))])
	sol = np.zeros_like(T)
	use = np.flatnonzero(active)
	for k in range(0, len(use), 1400):
		s = use[k : k + 1400]
		with np.errstate(all="ignore"):
			v = trial(T[:, s], E[:, s], rates, steps=49, fuzz=1.5e-10)
			v[0] = np.maximum(v[0], 0.0)
			v[3] = np.maximum(v[3], 0.0)
			sol[:, s] = v
	return sol, g, T
def price_tail(e, p, b):
	for q in (
		4.0e-9,
		3.0e-8,
		2.4e-7,
		1.92e-6,
		1.54e-5,
		1.23e-4,
		0.001,
		0.008,
		0.064,
		0.512,
		4.1,
		33.0,
		265.0,
		2120.0,
		17000.0,
	):
		v = [round(float(t + q * x) * PRICE) for t, x in zip(p, (min(1.0, 1.0 - b), 1.0, 0.12, 0.01))]
		if positive(e, v):
			return v
	raise ArithmeticError("price proposal failed")
def choose_prices(J, K, mode, ref, exceptions):
	need(len(mode) == len(J) * (len(J) + 1) // 2)
	hard = dict(exceptions)
	sol, g, _ = proposals(J, K, mode, ref, hard)
	prices = []
	for n, (_, _, e) in enumerate(mode):
		if n in hard:
			v = hard[n]
			need(len(v) == 4 and positive(e, v))
		else:
			v = price_tail(e, sol[:, n], g[n])
		prices.append(v)
	return prices
def pair_norm(polynomial):
	from math import lcm
	sites = sorted({x for w in polynomial for x, c in w})
	need(len(sites) <= 13)
	den = lcm(*(c.denominator for c in polynomial.values()))
	need(sum(abs(u) * den for u in polynomial.values()) < 2**62)
	n = 2 ** len(sites)
	parity = np.array([(-1) ** i.bit_count() for i in range(n)], dtype=np.int64)
	J = np.arange(n)
	groups = {}
	for w, c in polynomial.items():
		f = z = i = 0
		for a, b in w:
			x = 1 << sites.index(a)
			if b != 1:
				f |= x
			if b != 2:
				z |= x
			if b == 3:
				i += 1
		need(i % 2 == 0)
		groups.setdefault(f, []).append((z, (-1) ** (i // 2) * int(c * den)))
	blocks = []
	for f, coef in groups.items():
		v = sum(p * parity[J & z] for z, p in coef)
		ids = np.flatnonzero(v)
		blocks.append((ids, ids ^ f, abs(v[ids]).astype(object)))
	X = np.ones(n, dtype=object)
	for _ in range(13):
		y = np.zeros(n, dtype=object)
		for i, j, u in blocks:
			y[i] += u * X[j]
		prev = X
		X = y + (den // 500 + 1) * X
	return max(F(t, den * p) for t, p in zip(y, prev))
@cache
def pair_coefficients():
	from math import factorial
	Y = [{((0, 2),): 1}]
	Z = [{((0, 3),): 1}]
	for _ in range(5):
		Y.append(ad(Y[-1]))
		Z.append(ad(Z[-1]))
	X = spin(0)
	T1 = {((j, 1),): 1 for j in NBR}
	norms = [F(1)]
	for j, u in enumerate(Y[1:], 1):
		norms.append(F(sum(map(abs, u.values())), (4**j) * factorial(j)))
	coeff = []
	fac = 1
	for k in range(5 + 1):
		row = {}
		if k:
			fac *= k
		for i in range(k + 1):
			j = k - i
			for u, v, sgn in ((Y[i], Z[j], 1), (Z[i], Y[j], -1)):
				for a, p in u.items():
					for b, q in v.items():
						r, w = lower_mul(a, b)
						phi = (r + k - 1) % 4
						c = sgn * ((-1) ** j) * comb(k, i) * p * q
						key = (w, phi % 2)
						row[key] = row.get(key, 0) + (c if phi < 2 else -c)
		row = compact(row)
		need(not any(b for a, b in row))
		denom = 2 * fac * 4**k
		if k == 0:
			need(row == {(((0, 1),), 0): denom})
		elif k == 1:
			need(row == {(((x, 1),), 0): denom // 2 for x in NBR})
		elif k == 2:
			test = {w: F(v, denom) for (w, _), v in row.items()}
			add(test, ad(ad(X)), F(1, 96))
			add(test, T1, F(9, 16))
			R = compact(test)
			square = prod(R, R, 0)
			coeff.append(F(0))
		elif k == 3:
			test = {w: F(v, denom) for (w, _), v in row.items()}
			add(test, ad(ad(T1)), F(1, 192))
			add(test, T1, -F(17, 48))
			coeff.append(pair_norm(compact(test)))
		else:
			coeff.append(F(sum(abs(x) for x in row.values()), denom))
	return norms, coeff, square, R
def two_letter_norm(T, slope, s):
	norms, coeff, _, _ = pair_coefficients()
	m = len(norms) - 1
	need(s == lag_moment(T, slope, 2))
	err = sum(v * lag_moment(T, slope, k) for k, v in enumerate(coeff, 2))
	tail = sum(v * T**k for k, v in enumerate(norms))
	r = F(3 * m + 4, 2 * (m + 1)) * T
	need(r < 1)
	tail = (tail + norms[m] * T**m * r / (1 - r)) ** 2
	tail -= sum(v * w * T ** (i + j) for i, v in enumerate(norms) for j, w in enumerate(norms) if i + j <= m)
	err += tail * (1 - slope * F(m + 1, m + 3)) / (m + 2)
	return err
def lag_moment(T, a, j):
	return T**j / (j + 1) * (1 - a * j / (j + 2))
def improved_positive(p, a, g, v):
	den = 10000 * PRICE
	t = g * a
	q = [x * 10000 for x in p]
	h = [q[i - 1] * den + x * t if i else x * t for i, x in enumerate(q)] + [q[-1] * den]
	for j, d in enumerate(partial(-1)):
		h[2 * j] += d * a * (v - 10000) * t
		h[2 * j + 1] += d * a * v * den
	return lower_pos(h)
def time_checks(T, a):
	assert_terms = [1]
	for j in range(1, 10):
		assert_terms.append(assert_terms[-1] * F(-2, j + 1))
	def moment(p, k=0):
		return sum(x * lag_moment(T, a, k + i) for i, x in enumerate(p))
	q = assert_terms
	hi = q[:-1]
	qq = conv(q, q)
	need(moment(conv(hi, hi), 2) <= F(2042, 100000))
	need(lag_moment(T, a, 1) - moment(q, 1) - moment(qq, 2) <= F(8, 1000))
	for s, terms in (
		(F(6, 5), (8569, 0, 170, 1200, 2300, 1200)),
		(2, (7615, -53, 358, 1200, 1200, 1200)),
	):
		for j, h in enumerate(terms):
			v = lag_moment(T, a, j) - s * moment(hi, j + 1) - j * moment(hi, j)
			v += F(s, 8) * moment(qq, j + 2) + j * (s - 1) * moment(qq, j + 1)
			v += F(2 * j * (j - 1), 3) * moment(qq, j)
			need(v >= T**j * F(h, 10000))
def order_terms(T, a):
	v, n0, d0, m = F(1), [], [], []
	for n in range(41):
		x = v * (3 if n == 40 else 1)
		n0.append(x * lag_moment(T, a, n + 1))
		m.append((n + 1) * n0[-1])
		d0.append((n + 1) * x * lag_moment(T, a, n))
		v *= F(3, 2) * (F(4, 3) + n) / (n + 1)
	single = sum(n0) - lag_moment(T, a, 2) - F(4, 3) * lag_moment(T, a, 3)
	mid = sum(c * d / (i + j + 1) for i, c in enumerate(m) for j, d in enumerate(d0))
	extra = sum(c / (i + 1) for i, c in enumerate(m)) - T * (F(1, 3) - a / 6 + a * a / 30)
	return single, mid, extra + T * (F(1, 3) - a / 6 + a * a / 30)
def overlap_cost(T, a, b):
	single, mid, full = order_terms(T, a)
	return 2 * b * (single + b * (mid + full - T * (F(1, 3) - a / 6 + a * a / 30)))
SQUARE_WEIGHT = F(158, 10**6)
FILTER_WEIGHT = F(1792, 10**6)
FIFTH_WEIGHT = F(193, 10**7)
def interpolation_cost(T, a):
	q = [F(1)]
	for j in range(1, 9):
		q.append(q[-1] * F(-2, j + 1))
	q2 = conv(q, q)
	poly = [c / (8 * (i + 5)) for i, c in enumerate(conv(q2, q2))]
	n = 512
	bound = 0
	for j in range(1, n + 1):
		u = T * j / n
		y = 0
		for c in reversed(poly):
			y = y * u + c
		y *= u**5
		r = F(1 + isqrt(y * 10**30 // 1), 10**15)
		weight = (1 + a * (1 - F(2 * j - 1, n))) / n
		need(r * r >= y >= 0 and weight >= 0)
		bound += r * weight
	need(bound <= F(174, 100000))
def improved_bound(J, K, mode, prices, axis):
	T, a = F(2, 5), F(3, 4)
	time_checks(T, a)
	interpolation_cost(T, a)
	grid = np.geomspace(1.0e-5, 6.0, 1350)
	den = np.polynomial.polynomial.polyval(grid**2, np.array(partial(-1), dtype=float))
	probe = grid ** np.arange(2 * len(RATES4) + 7)[:, None] / den
	j0 = match_cost(T, a, lag_moment(T, a, 1))
	c0 = 2 * ((1 + a * a / 3) / T + j0)
	table = {}
	single, mid, full = order_terms(T, a)
	for k in range(80, 131, 5):
		b = F(k, 1000)
		C = 1 + c0 * b * b
		D = 2 * b * (single + b * (mid + full - T * (F(1, 3) - a / 6 + a * a / 30)))
		table[k] = (b, C, D)
	b0, c1, d1 = np.array(list(table.values()), dtype=float).T
	corr = 0
	for (i, j, e), q in zip(mode, prices, strict=True):
		if not q[0]:
			continue
		lo_s = axis[min(i + 1, len(axis) - 1)] + axis[min(j + 1, len(axis) - 1)]
		if lo_s * 5 < 6 * GRID:
			continue
		hi_s = axis[max(0, i - 25)] + axis[max(0, j - 25)]
		A = F(2042, 100000) ** 2 * F(2 * GRID, lo_s) / FILTER_WEIGHT + F(174, 100000) ** 2 / FIFTH_WEIGHT
		I = F(K[i][j], DEN**3)
		J0 = F(J[i][0].u * J[j][0].u, LOWER_BIG**2)
		need(I >= 0 and J0 >= 0)
		factor = F(83650 + (12800 * (2 * GRID - hi_s)) // GRID, 110000)
		m1 = 1.0 + b0 * float(factor)
		g1 = np.ceil(10000 * b0**2 * float(A) / (m1 - 0.0003) ** 2)
		t1 = g1 * (q[0] / (PRICE * 10000))
		m1 -= 0.3 * t1
		score = float(I) * (1 - c1 / m1**2) - float(J0) * d1 / m1**2
		score[t1 > 0.001] = -1.0
		if max(score) <= 0:
			continue
		p = node_polynomial(e, q)
		h = q[0]
		slack = (np.array(p, dtype=float) @ probe) / h
		margins = np.max(t1[:, None] / (t1[:, None] + grid) - slack, axis=1)
		opt = int(np.argmax(score - float(I) * np.maximum(0, margins)))
		b, C, D = table[80 + 5 * opt]
		need(F(8, 100) <= b <= F(13, 100))
		g = int(g1[opt])
		if g <= 0 or h * g > 10 * PRICE:
			continue
		m = 1 + b * factor - F(3 * g * h, 100000 * PRICE)
		need(F(105, 100) <= m <= F(112, 100))
		if b * b * 10000 * A > g * m * m:
			continue
		guess = max(0, int(10000 * margins[opt]) + 1)
		for v in (guess, guess + 2, guess + 8, guess + 25, guess + 100):
			if improved_positive(p, h, g, v):
				break
		else:
			continue
		gain = (1 - C / m**2 - F(v, 10000)) * I - D * J0 / m**2
		if gain > 0:
			gain = F(int(gain * 10**30), 10**30)
			corr -= gain * h * (1 if i == j else 2) / PRICE
	return corr
@cache
def cos_table(j, n, m):
	j = j % (2 * n)
	if j > n:
		return cos_table(2 * n - j, n, m)
	if j == 0:
		return m, m
	if 2 * j > n:
		l, r = cos_table(n - j, n, m)
		return -r, -l
	a, b = cos_table(2 * j, n, m)
	return isqrt((m + a) * m // 2), isqrt((m + b) * m // 2) + 1
def mean_abs(W):
	n, m = 512, 2**40
	u = 0
	for i in range(n + 1):
		a, b = 0, 0
		for j, v in enumerate(W):
			l, r = cos_table(i * j, n, m)
			x, y = v * l, v * r
			a += min(x, y)
			b += max(x, y)
		u += (1 if i in (0, n) else 2) * max(-a, b)
	return F(u, 2 * n * m) + F(5 * sum(j * j * abs(x) for j, x in enumerate(W)), 4 * n * n)
def dynamic(J, rows, assign, axis):
	T, a, b = F(171, 1000), F(575, 1000), F(56, 1000)
	h = lag_moment(T, a, 1)
	s = lag_moment(T, a, 2)
	h0 = h - F(9, 8) * s + F(17, 24) * lag_moment(T, a, 3)
	eta = s / 24 + lag_moment(T, a, 3) / 12
	c = 1 - b * (1 - 2 * h0)
	single, mid, full = order_terms(T, a)
	tops = [-GRID] * len(rows[0])
	for i, (k, r) in enumerate(assign):
		for j, t in [(k, WT - r), (k + 1, r)]:
			if t:
				tops[j] = max(tops[j], axis[max(0, i - 25)])
	e = two_letter_norm(T, a, s)
	e = F(-(-e * 10**7 // 1), 10**7)
	need(0 < c <= 1 and T < F(1, 5))
	cost = weight = 0
	for (x, y), t, profile in zip(
		RATES4,
		(65, 105, 0, 0, 585, 2483, 12840, 0, 0, 25329, 4670, 0, 0, 367284, 17628, 1505, 2159, 0),
		rows,
	):
		if not t:
			continue
		v, l = F(x, y), F(t, 1000)
		need(0 < v <= 1)
		save = 4 * (1 - c * c - 2 * b * b * ((1 + a * a / 3) / T + match_cost(T, a, h) + v * v * s / 4))
		save -= b * b * (4 * h0 * h0 + 12 * h0 * eta + 980 * eta * eta + 4 * (mid + full - 2 * h))
		gains = []
		top = 0
		for B, top_y in zip(profile, tops, strict=True):
			z = 2 - F(top_y, GRID) + v * v / 4
			unit = 10**5
			p = F(int(unit * z) + isqrt(int(unit**2 * (z * z - 1))), unit)
			need(p > 1 and (p + 1 / p) / 2 <= z)
			V = [sum(x * y for x, y in zip(B[0], r)) for r in B]
			d = V[0]
			top = max(top, d)
			W = V[1:]
			W[1] += d
			u = sum(t * t for t in W) + W[0] ** 2
			q = (
				sum(
					x * y * (p ** (-abs(i - j)) + p ** (-i - j))
					for i, x in enumerate(W)
					for j, y in enumerate(W)
				)
				* 2
				/ (p - 1 / p)
			)
			g = d * save - 2 * b * (h0 + 4 * eta) * (W[0] + min(isqrt(u // 2) + 1, mean_abs(W)))
			g -= (
				2
				* b
				* (2 * (single - h) * max(map(abs, V)) - (2 * h - 3 * s - lag_moment(T, a, 3) / 12) * W[0])
			)
			g -= b * l * q / (WT**2 * v)
			gains.append(max(g, 0) if W[0] >= 0 else 0)
		charge = 2 * (b / l + 2 * b * b * top / (WT**2 * v))
		cost += charge * e**2
		weight += charge * s**2
		for t, (k, r) in zip(J, assign, strict=True):
			cost -= F(t[0].l, LOWER_BIG * WT**3) * ((WT - r) * gains[k] + r * gains[k + 1])
	return cost, weight
def match_cost(T, a, h):
	y = T * (F(1, 6) - a / 12 + a * a / 60)
	return min(y + F(25, 4) * h * h, F(5, 2) * y)
def spectral_auto(axes, W, rows, assign, ref, exceptions):
	points, den = coefficients(axes[0])
	R, contact = rp_grams(rows, assign)
	need(len(points) == len(assign))
	mode = list(spectral_coeffs(points, den, W, R))
	J, Y, first, over, theta, pi = basis_integrals(*axes)
	K = inverse_integrals(axes[1], Y, first, over)
	prices = choose_prices(J, K, mode, ref, exceptions)
	c, coeff = integrated(J, K, theta, contact, prices)
	b1 = improved_bound(J, K, mode, prices, axes[0])
	b2, w2 = dynamic(J, rows, assign, axes[0])
	need(w2 <= SQUARE_WEIGHT)
	return c + b1 + b2, coeff
@cache
def oplabel(terms):
	sites = tuple(sorted(i for i, _ in terms[0][0]))
	need(all(tuple(i for i, _ in w) == sites for w, q in terms))
	return sites, tuple((tuple(a for _, a in w), v) for w, v in terms)
@cache
def symbolic(a, b, place, odd):
	total = {}
	before = tuple(range(len(a[0][0])))
	for c, x in a:
		for d, y in b:
			phase, w = lower_mul(tuple(zip(before, c)), tuple(zip(place, d)))
			if phase % 2 != odd or len(w) % 2:
				continue
			groups = tuple(tuple(s for s, l in w if l == j) for j in (1, 2, 3))
			for match in product(*(pairings(v) for v in groups)):
				p = tuple(sorted(sum(match, ())))
				total[p] = total.get(p, 0) + (x * y if phase < 2 else -x * y)
	return tuple(compact(total).items())
def fast_prod(A, B, odd):
	x, a = A
	y, b = B
	u = x + tuple(i for i in y if i not in x)
	need(len(u) <= 8)
	pattern = tuple(u.index(i) for i in y)
	result = {}
	for p, w in symbolic(a, b, pattern, odd):
		if p:
			k = canon(tuple((u[i], u[j]) for i, j in p))
		else:
			k = ()
		result[k] = result.get(k, 0) + w
	return compact(result)
def valid_site(s):
	return isinstance(s, int) and max(map(abs, xy(s))) <= 10
def valid_op(A):
	for w in A:
		need(len(set(i for i, _ in w)) == len(w) and len(w) <= 5)
		need(all(valid_site(i) and 1 <= a <= 3 for i, a in w))
def rho_entry(S, A, B):
	up = sorted(A - B)
	down = sorted(B - A)
	same = sorted(S - (A ^ B))
	t = Counter()
	for k in range(0, len(same) + 1, 2):
		for c in combinations(same, k):
			s = (-1) ** len(set(c) - A) * (2 ** len(up))
			for p in permutations(down):
				u = tuple(zip(up, p))
				for v in pairings(c):
					e = u + v
					t[canon(e) if e else ()] += s
	return compact(t)
def local_entries(kind, chi, ops):
	need(kind in ("R", "M", "C", "H"))
	if kind == "H":
		need(chi in (-1, 1))
		gr = (0,)
	elif kind == "R":
		need(chi in (0, 2))
		gr = (0, 2)
	elif chi == -1:
		need(kind == "C")
		gr = (0,)
	elif chi == 2:
		gr = range(4)
	else:
		need(chi in (0, 3, 4, 7))
		gr = range(8)
	sign = [1 if chi == -1 else (-1) ** ((g & chi).bit_count()) for g in gr]
	if kind == "C":
		sites, B = ops
		S = frozenset(sites)
		need(len(S) <= 9 and all(map(valid_site, S)))
		need(all({act(g, i) for i in S} == S for g in gr))
		ops = list(map(frozenset, B))
		need(all(a <= S and len(a) == len(ops[0]) for a in ops))
		def rhs(A, g):
			return frozenset(act(g, i) for i in A)
		def entry(A, B):
			return rho_entry(S, A, B)
	else:
		for A, u in ops:
			valid_op(A)
			if kind in ("R", "H"):
				need(all(xy(i)[0] <= 0 for w in A for i, a in w))
				need(all((len(w) - len(next(iter(A)))) % 2 == 0 for w in A))
				need(u == ops[0][1] and (len(next(iter(A))) - len(next(iter(ops[0][0])))) % 2 == 0)
		def rhs(O, g):
			A, u = O
			if kind == "H":
				return [oplabel(tuple(transform(A, 1, n).items())) for n in (64, 128)]
			if kind == "R":
				return oplabel(tuple(transform(A, g ^ 1, 64).items()))
			return oplabel(tuple(transform(A, g).items())), u
		def entry(X, Y):
			A, u = X
			if kind == "H":
				y = fast_prod(A, Y[0], 0)
				add(y, fast_prod(A, Y[1], 0), chi)
				s = (-1) ** len(A[0])
			elif kind == "R":
				y = fast_prod(A, Y, 0)
				s = (-1) ** len(A[0])
			else:
				B, v = Y
				q = (v - u) % 4
				s = -1 if q in (1, 2) else 1
				y = fast_prod(A, B, q & 1)
			return y if s == 1 else {k: -v for k, v in y.items()}
	T = [[rhs(O, g) for g in gr] for O in ops]
	if kind != "C":
		ops = [(oplabel(tuple(A.items())), u) for A, u in ops]
	for i, A in enumerate(ops):
		for j in range(i + 1):
			t = {}
			for s, B in zip(sign, T[j]):
				add(t, entry(A, B), s * len(gr))
			yield i, j, compact(t)
LOWER_BITS = 16
LOWER_PASSES = (130, 185, 215)
LOWER_RIDGE = 2e-05
PROFILE_BITS = 16
def local_positive(blocks, station, scale, k):
	bank = SumsOfSquares()
	precs = []
	protect = []
	for (kind, chi, ops), V in blocks:
		need(len(V) == len(ops[-1] if kind == "C" else ops))
		bank.factors.append(V)
		precs.append(31 if kind == "C" else LOWER_BITS)
		protect.append(0.01 if kind == "C" else 1.0)
		for _, _, row in local_entries(kind, chi, ops):
			bank.append(row)
	for op, w in station:
		valid_op(op)
		add(k, stat(op), F(w, scale**2))
	guess = bank.guesses(k, {()}, 1, precs, LOWER_PASSES, LOWER_RIDGE, protect, scale)
	z = {}
	bank.exact(z, guess)
	add(k, z, F(1, scale**2))
	return compact(k)
def spectral_linear(W, total, coeff):
	ops = [spin(0)]
	for _ in range(3):
		ops.append(ad(ops[-1]))
	def t(p, a, b):
		A = transform(ops[p // 2], 0, z(a, b))
		B = ops[(p + 1) // 2]
		return prod(A, B, p % 2)
	def phase(p, a, b):
		return F((-1) ** (p + a + b), 2**p)
	D = {(): total + F(1, 10**30)}
	for p, w in zip((0, 2, 4), W, strict=True):
		for a, b, c in w:
			add(D, t(p, a, b), phase(p, a, b) * F(c, WT))
	for p in (1, 3, 5):
		for a in range(1, p + 1):
			for b in range(1 + min(a, p - a)):
				add(
					D,
					t(p, a, b),
					phase(p, a, b) * len(orbit(z(a, b))) * coeff[p, (a, b)],
				)
	return compact(D)
def residual(lo, w, scalar, patch, local):
	energy, alpha = w
	need(energy >= 0 and alpha >= 0)
	k = spectral_linear(*lo)
	_, _, square, R = pair_coefficients()
	add(k, square, SQUARE_WEIGHT + FILTER_WEIGHT / 4)
	for r, c in [(64, -2), (65, 1)]:
		add(k, prod(R, transform(R, 0, r), 0), c * FILTER_WEIGHT / 4)
	ops = [spin(0)]
	for _ in range(3):
		ops.append(ad(ops[-1]))
	for p, q in enumerate([0, 64, -96, 52, -12, 1]):
		if q:
			add(
				k,
				prod(ops[p // 2], ops[(p + 1) // 2], p % 2),
				F(q * (-1) ** p, 2**p) * FIFTH_WEIGHT,
			)
	add(k, {two(1): -1, (): -F(2 * ENERGY_COST, 3 * 10**9)}, energy)
	add(k, scalar(*patch), alpha / (1 << 44))
	add(k, local)
	return compact(k)
def lower_bound(k):
	need(all(len(w) <= 4 for w in k))
	return -(k.get((), 0) + sum(abs(v) for w, v in k.items() if w)) / 4
def loop_product(sites, matching):
	word = [0] * 6
	for a, (i, j) in enumerate(matching, 1):
		word[i] = a
		word[j] = a
	phase = 0
	for cycle in sites:
		t = 0
		for j in cycle:
			a = word[j]
			if not a:
				continue
			if t and t != a:
				phase += 1 if (a - t) % 3 == 1 else -1
			t ^= a
		if t:
			return 0
	return (1, 0, -1, 0)[phase % 4]
def permutation_loops(p):
	remaining = set(range(len(p)))
	cycles = []
	while remaining:
		i = min(remaining)
		line = []
		while i in remaining:
			remaining.remove(i)
			line.append(i)
			i = p[i]
		cycles.append(line)
	return cycles
def loop_positivity(actions):
	labels = [u for n in (2, 4, 6) for sites in combinations(range(6), n) for u in pairings(sites)]
	rows = [
		tuple(loop_product(c, u) for u in labels)
		for p in permutations(range(6))
		for c in [permutation_loops(p)]
	]
	result = Counter()
	for S, b, cost, weight in actions:
		need(len(S) == 6 and len(set(S)) == 6 and all(valid_site(j) for j in S))
		need(len(cost) == len(labels) and weight >= 0)
		need(all(b + sum(r * v for r, v in zip(row, cost)) >= 0 for row in rows))
		result[()] += weight * b
		for val, u in zip(cost, labels):
			if not val:
				continue
			key = canon(tuple((S[i], S[j]) for i, j in u))
			result[key] += weight * val * (-1) ** sum(d(a) + d(z) for a, z in key)
	return compact(result)
def load_lower(data):
	import json, lzma
	head, raw = lzma.decompress(decode92(b"".join(data.split()))).split(b"\n", 1)
	spec, weights, patch, rows, sta, scale, acts = json.loads(head)
	def factors(shape):
		nonlocal raw
		n, d = shape
		out = [[] for _ in range(n)]
		for _ in range(d):
			m = raw[0]
			vals = [0] * n
			for j in range(m):
				for i in range(n):
					vals[i] += raw[1 + n * j + i] << (8 * j)
			raw = raw[1 + n * m :]
			for row, t in zip(out, vals):
				row.append(-(t + 1) // 2 if t % 2 else t // 2)
		return out
	def restore(A):
		return {tuple((s, a) for s, a in w): v for w, v in A}
	grammars = []
	for (kind, chi, O), V in rows:
		ops = O if kind == "C" else [(restore(A), ip) for A, ip in O]
		grammars.append(((kind, chi, ops), factors(V)))
	for row in spec[2]:
		for j, shape in enumerate(row):
			row[j] = [[round(x * WT / (1 << PROFILE_BITS)) for x in v] for v in factors(shape)]
	from itertools import accumulate
	axis = spec[0]
	for _ in range(7):
		axis = [list(accumulate(row)) for row in axis]
	half = [x for t in zip(*axis, strict=True) for x in t]
	fine = half + [0] + [-x for x in reversed(half)]
	spec[0] = [fine[::3], fine]
	indices, shape = spec[-1]
	spec[-1] = [[i, q] for i, q in zip(indices, factors(shape), strict=True)]
	words, shape = sta
	sta = [[a, v] for a, (v,) in zip(words, factors(shape), strict=True)]
	trial = []
	for code, coeff in factors(patch[0]):
		need(0 <= code < 1 << 24)
		pairs = []
		while code:
			code, pair = divmod(code, 256)
			pairs.append(list(divmod(pair, 16)))
		trial.append([pairs[::-1], coeff])
	patch[0] = trial
	for item in acts[1]:
		g, shape, ids = item[1]
		rows = [[g * x for x in row] for row in factors(shape)]
		item[1] = (
			[[-x if mask >> j & 1 else x for j, x in enumerate(rows[i])] for i, mask in ids] if ids else rows
		)
	need(not raw)
	E = [(restore(A), v) for A, v in sta]
	return spec, [F(x, y) for x, y in weights], patch, grammars, E, scale, acts
def energy_slope(rows):
	E = {w: 1 for j in NBR for w in dot(0, j)}
	def mixed(B, p):
		t = {}
		starts = {i for w in E for i, a in w}
		ends = {i for w in B for i, a in w}
		for r in {i - j for i in starts for j in ends}:
			add(t, prod(E, transform(B, 0, r), 1), xy(r)[0] ** p)
		return t
	g = mixed(ad(E), 2)
	result = {}
	eight = {}
	for S, F0 in rows:
		n = len(S) + 1
		need(len(F0) == n and len({len(v) for v in F0}) == 1)
		def entry(i, j, F0=F0):
			return sum(a * b for a, b in zip(F0[i], F0[j]))
		add(result, g, entry(0, 0))
		for i, (e, s) in enumerate(S, 1):
			need(e in (1, 64) and not {0, e}.intersection(s))
			need(len(set(s)) == len(s) and len(s) % 2 == 1 and all(valid_site(j) for j in s))
			B = {word((a, b) + (3,) * len(s), 0, e, *s): v for a, b, v in [(1, 2, 1), (2, 1, -1)]}
			add(result, mixed(B, 1), -4 * entry(i, 0))
			for j, (f, t) in enumerate(S, 1):
				if e == f:
					u = sorted(set(s) ^ set(t))
					if len(u) > 4:
						need(len(u) == 6)
						U = [(x, y) if e == 64 else (y, x) for x, y in map(xy, u)]
						q = min(
							tuple(sorted((1 - x if i else x, h * y) for x, y in U))
							for i in [0, 1]
							for h in [1, -1]
						)
						eight[q] = eight.get(q, 0) - 4 * entry(i, j)
						continue
					w = word((1, 1) + (3,) * len(u), 0, e, *u)
					add(result, prod({w: 1}, {(): 1}, 0), -4 * entry(i, j))
	add(result, {(): (sum(map(abs, eight.values())) + 1) // 2})
	return compact(result)
def affine_lower(data):
	spec, w, sp, form, station, scale, acts = load_lower(data)
	total, coeff = spectral_auto(*spec)
	local = {}
	acts, slopes = acts
	add(local, energy_slope(slopes), F(1, scale**2))
	add(local, loop_positivity(acts), F(1, scale**2))
	result = residual((spec[1], total, coeff), w, scalar_patch, sp, local)
	result = local_positive(form, station, scale, result)
	return lower_bound(result), w[0] / 6
DATA = b"""
;t#8JW?!I8IO)_k_wmE5.>cu9N`2jycSMNXYRMUkzoFc[?OY**)O#2|b]9:&`<b(&1]tPOrXVxV!J3Qej9.cSH;E`wrJ^dQo:h$oFZcyW9!^W3<-uir*77L.nql5_0sy@r:oeLCP*Ik@|U5'w,&9V={Rr!E$eR`}i.4aKlG%ajJ'l/PNB:,AJQ,~LB_'s:D5|Mz~-Jug#gR$3'CR^_el,&mCnUdVjIfQ??/u-0eo|b.3n(eJhU=M8MKaa%w((Gv86Q^<!}(TPmU-fRoheyoy;+Fc*ZqzA5Yfr*(YV2jx/o$co9zoWyzxQ$=#<<[4hwffxk4AH*}em2XdCwskE8mG7v>K^U<pDf/g'YHk*T4Y8auB^jezQ/*7k#v~|j0$K2t:&;`vv7IDqX`m$@hA-o%*}GQhsj/$+1ivF-4c_'|fOJv7MS}<;j@|sPJzWU)M`U=)laS0-{L$ZlBekJu2N7qyZMotN8z6<RHev^Ka%xj&%18#x:5=To):VMtSTKP9j&(Gh2VQoFtVm|8hT%vrfKI$`8{B4^{yZn:et-AR+Ga@fNqwueW]2':h0o{7;.B$aQ%WSsl%v{kpM.OfO'%#9|dM#In_hzqRPgn1E_~d/Iz1pSOU2qs)3%&7RmK89s`NNN@pV#JY0QEhF83L]FVC:5_>Df?#$ubu2s1y*^zgu?)t6>ZmjPJR$l1zu24xBA9Ke2By}EiR$m!NGz7duFV(eD>53:PwF{R69[>P_n])'~Uk~RS+-q1%8VSm?JKfcP..'lrMiPj1x2DYXu/K0*`78gCxHfJ'%ac3l[pQv]=R=S!uwrw;iWrCPEEC<K,<zwA),E^;[bitS*o!nt8DI=RbN@Q@26^`2)bZ3@MuP;O&S@NX'B#0aV&CSbGXX;oTXxuPyN#Ul]7%S1yICJc>{W90P}f(CC[1
>Jh-ewvl:=VtE]91xy.cD$)A~<q,QhX{qp4CUE~o:B(xY_#nj1JER|@^ZGVUF8U_Ox!]ox--[pJw.Deq_e[K9{t&>#>_T.JNpt(L@a%$sdU8`}=]+lk*6kBV6zNFIc#d:uh6S%UGpACz)DIwsi]S5CF)}^@(m>X{6c3Zu%l(VSe-9n(8v)'KXEx5c3;+-&X5e@jrNc0K00c]F)~?=B$YLHB`%wSIHkABcHkSPPK|,OnQ;<+W-M*/cQFZ`/[6+o~6F2$c_1[B|>~D84KsgG,W_bzTVJRU@xXtu*jq0nx$DFe<b-$BGgctqmtC`iLy[}qP$gB/G:e8C&V)rS1H+'E{2-Od9-Z*YR+'`:B(vEo}3+!;tiDANAVa[iQkTBVht:)LSVf9/)z8dB[iPAwGH:cL@t'oR#q?Ssb+Y)&_3!M8#`S3JCsOV{SQbJ>$@JKx7[nS^S7o1VOg*ZMb9j5od2+)IpGN{0#iL5dwKZI^}ry5VzE69'bUGhL?xnmk]gq#|FxY38-5DZknely-a0-$yHHuYx~P>n1cf'|:P]*8<`W:aUTf!OXF#Be@i@qw$ma^Tr1Yg=;n=a$&UB0R9g#V4uV^*K{<!%*zl6o|1jZ+ucp?Sr',}](=(GjyuZkxc;r#QOcDF='i3gGtcbwDWgHCF_gZq`6|n}vo6:ls'z7uY-%cr+-2v&x:/][EanAOVKY%B@COTH[OadN9!!WRbR[5?N!I0Sa8F`O.@T3jfCc~$fDyA51716=18U_/o](D_fRJSQIrbLY$!XPuk]JlTX<}GhUA;RdpY(+&USMh5XvLIMs,v'+3_i|aiZh6{ar_>^L9$&C|;uE#KU3z`G>+9|e`l>+^--2Lt!s*u_Om^.H}vX@#&fXihy0S>S[2)5Ao|-csrgOan3LM3ut6<snAAgln5'tpF~Hd
FejpA`ffyB'Qb:&uLZ2$?}xx1P=JPG|N:$((?a/'5yubQXY=P!BP^hEn8(i74zTgIwEqo~8D[W]s0ds18laM:napBtq$;/blJvF=G[bify.~(T^nA>?mi:0>!6tX0|0c2P~[Is/ZKLNy)zA@iZOH,10o.!y$g,`ZDpTZ[d8ogN1^,Z%D8>NZ!].*B<~'R]j^jow]H}E!>.D>41HHw||~zuGKow?_>_7JXnO06lx8!:@t{qQgkZ,qYE<}kBRw<uHq)@D0<?aF'1~%E67?|_IyNNW!OtXa#C5k7_lk{|MGX,nU*<dip}d+mX6ygPlcrEf?k_kd8:#%AC[u+3kPSFgexR^AXq.w$E4s+fX,]PQ{*]WY!*s!!c.%j%s)mxd3wVKj%2uM+|,9I!N$Aa3MgF'yecWv.Izf@N`DjJ#v<~:WSgels_$F['ieLskAq?$w@RpAG9|T_HhReqXT$I#r?-gV_*ZTa!p+/EfM]oOtZNp^4,CQpS~y-?|<mb612H}Sd5K[bPAL7-_;kWaMKi#'PE3l5L//e5>D@,1$'jdk)^q7N<D.uO[ptQ4#rYP>b~}'n;JN@j{][:XZ?0m6/'O<f<PbS@o,9P.#?DMnJMM96D},mPLy'+CFAGm5lGGwk=IYF;,QAvA{Ha?y*z>'5UG-4P*,<$sv9U;LCK)tZ8ZaL*b>hj/`)br:Z%fS<B%{eV]sdEA>Gb~A44zK0=q{L!*i9dh$QC5BKLSEj!|p9jAA-%;D6VMKhdLM,_C}xhYs:WkzGTf3(yS5MExjJ0J0$Dt{pk%TIrS<Yy=':f%[p*~Au*3sjf.@mo~}brO1GSkq7{yQvCyYG]ALj_ADy~9c#t]Q&ybyj%U,5x-I(xowL@:7n;&f)a{k;n/xZe?QI0KvHf|%@~kqS-Q)66:Dub[vtSaB|#rt~i.@
95Q/U:6hV6q9^jgI9iZQo2-Fwx>w$9L-_Z@']ZSw%!D$oE'K-0.4~x!pL$^KZ6I[L2b3Jr?z[.oPhWxvC9jstbJ[VQXd80!P}6C*jl!2!8P9BTb!?H:}%jl[Unjk:]kc}v^Bw6vNiiuo.hHj{Ow(JZ.m%SUNC/C=l.Szm?Y(*4(Zb!0dy8<6H-&Y0d|2/d1=,^J$Yq'w,S0MkbgzR>K{N;&u#p|)pOLZf{`$utSG-r~w%7VI.zAYU}$6};^;Y&gt.q!^=:0r!EcQ**9BH0Y_:CR=XesF}>Cr{+;)(jitBR<5{'.3#NU;RYZ,^C'T^K&.0i)tV!2XK_B(e{~oH&sv{Jar[Tbj!-Zf%'#|)h=~ZEmj&Y<$V>,;9(:2A<PKc/lS5Vvdu4$H&fxZK,RWL?Q]DEg$aR`z!PR&/(X)=Fw-+>mmaB$b9CD4IJLs7e2L|aq>1LTCu?4RTTYIP!z{0J.k&)k.Gbvt$x|0!f:,c.E=hRCr|k'@wQ,i7==Mu^,2IQ<D?*-7qXpx_Ie!0N7O1mPkL!I[[9L$:o<0|acVH10lWlQ$.NyF&pJdB:/{{<zx3HgkWz1IY&*gv-=BCSiH'Fx-2/eScX5bBcov$}'/>U`{{lA${dnn,4w<Cbir+=*,'~2+3_<H}_$IX_0c'oI<$}tk^=h?>X4P8M*^fw@Ajbw,)2682l-mt&WbPH)vsqzFGMt_Wwp.]z!fJMcq8MG!bryG<}#nb(G#|NEfK.%|WYDo@7N0s%K4!-F~hY?ZYoR[qP],x4Gx@e&Af$NJ+?Y32;['X-Cc=7eX(O:@cN*}Xj,>/eo#@Pco,mZr.(+xByh);rEzwplHAmJZ>!M0B>Y5u(7LG!((w`W>'4Y=xgrrmd:?'`31:B:2PU{FW(W<wZ~z,7v#UZ|WyjgnamOdbb&[:6~)cOlX
B<a,|1=?q-y#r0@OgmYes1G-(GO./BQ7G5t*[Crb`GrdTIk6zqf&jusI?p@OhH3=7&tJEgqIgxY}196N^cy$U@CCL!1!wEOmGjoTdH~~9e{uhbjk0#iYWs(O)2N[rMc7d.>;57a$9N%-Rh#NXN`Er#=$u97.$xeHdx[AkH.LtSi:(YEq+NI1*=t{=n]a!]!OS@dyT'U=i]vy?s[UjtQV|OSOX4<FFZ+KlTv<wQ[BHO7UEr49`!uYFi&QbClI+S1Qur*6e/tAj|t6(5UY!S0Q<*]tb|iK18!^9L,8Qo0f5h%->^4+}3V&)oe'Vz}V5NOd,A@1t<v2<+4(3pS7*02-cVab_U^'k??^[7%4aCAKVGT|nje@DUsf,`UDP(_`J%y6$'Jt(@xb{:1,~JojKx%SJW;JvJ|sWnrp1Sj2ZM4M,pEV:#mZLT/j5^S^^MVs'8E%aZrPk[zn}xN5%^QxC4JecH4XDmX5lTA$P`@aIY#~Rvf~'*E3YLNm&FI1|<*:9uJO90Tt8<]|Q+Z`=BD-t|)P62Ll=0fo.s=YQ8pA?4TbcJ*!k`C.8~8IVKOZI#RGQIGh^jM]JAF]64y-(p5@Z19w5:kPh^+}<)D=?$';j9r+*=OI5l{^8yzm-[2jzq:`VS:[P)g|1`KRTt{AIJIF}ispNm<hQdHJ.!/ZmEWxp^GXZ4k<M0},'M`5+Isr%w|(_/+QrK8.oIw&@o#MI='^eu$m!-<>oK+TX:dUt49[e1j(tM,,'f?%r]Hd)q=(3cF{mZ-{l%IEQ}[xs>ysQfDagO=yDR[N|hef1xL#h_H~L!>m0TLB`r<};HVT6lRui7PF:&jn2+]YMbGqs(~:IImAPo3}*W]#NSq!x&WNXBMs,'!&fW?AUNsvJ9|ptbUQp.m@I*ApN)9$v@%H}s952|$l2%V)u,i2
m.=v5#3:lVo1aia_jS^7V9,{*z;'|pBkpR/`*1alqmW,NXTR,?O[Ko^'X|^Q,[<~Tu~v_'RY$HL&kT]Y?`v#E|780S;^3>7U<[l@~A,q:k0?|U$>4p2?]-hN.IjGF5~f`GMkwA(O3-9N/~Be*bA9X[1%IGV@b!9&,u0X6r=+|Oe%,j4P&+:,DUi`][l~&z&$EsVqIM(Zc!AMNb;1ed?8_}9HqOzP$.&s)kj'F(!t8'4z@G09J+TIJUVHkoGD4yTiVtXh>'3`N4>JbVqDXsJE+`s!{|LKeat{v_694{JA33d#i-n.Bdo24]3]~{ue4D0=M{|/EsIZ`*)kvuU_07Hnl40T{>(1%M@vK]M*A8#LVb;jyNQ).$+io7.*juo+R5x>VQfr0WaZrTX@zVz]b'v_BKM`-nA_W<ik>w8KIZPR;Yd9yvAk6&NGUZ+8){ruL2VZohOu7R:8Pp22';*1iH;%U]0k9`-eVq{.A|bJ,mtXq/Ji+87PBj~ughy:src4xCpq;C^xEH$:2m{y@D24;T;a|bSE/1xxl(?lpvq%lC:@yD_xg]7v:::X(,l@??E0l$eiKl9cS;;5nc`iv~}07lsd{W~2Z5a6z'#5_r8,dR&Uyopo0EUt<fMD<$,F5:f>L5pwYA~GQ:s9DM$]p[$u}iwJJ:/o[29B^7nXF$S=aF=%'$/|'ZRzM;_8T^28_F#B(TJXDH7r$^;<exVTcEDT:$RPdPvB4FSubnyt|i|'i+];aGr{)TQ:l4Mh-'?Wq]7JJNrGSY0K'tZK&EL4>n1`MSW,k@ZO+RYl`Z5`s#n)*SmO@bnq4Bxl&$NHNWY-m4EV2%$0$-6}.xtJ*NB,4n7qsLWU7a]6+X2OJ~g;GU`p^zRz`DluEaX!['S54z#bre_LU$>n%>7.3tu9WOd&IWB.lJFR4a4T
0U>v2whddbX(U[d]*u9vdC.#xBhd+}U_FV#@M-1DuHq^B1oS{T{=A>pQZro*CPUW|F.)-6:YB^Lj]w.;WTDF38SB>bPA/26L;_VbSRUiX.yiy8QliGgHOcpqE+o5ci[boJoPL(VL~vPk%jy!E4=axV4|i$efJY_0i'~~,t3eWk|M$IKdU<81II8wA-tH|a.j;R$kPgV<W_U=K2bB%au[{T%+j>4aS`4+o@63pG$yA,fGsO8*4|iX>-d6iAnrF7;lZbd^{.jR7OBrXp'sSloL3_)1PItugJf$q`kw6#2]t:5INBBpgZ1mS;1MxEIu8I=XFht`PL0:~x^fFMr,<}Gu6H{(S'3w|4q{W1cn3']0i|~5R8.7y3[@ZRPS>e>@PYGr6:?z+=%5xL'nX&ERnE:&AteNXW1-k?l){g#C%=&`H+r2m)!)VLUFdr-]ef;'BgC6z4oys&%0V<3XW>ip?,@qFPS4o1Tv-5,}sm`|^yp2<(1*[w(q0/A;WO'9PgIZ`>3vzXS].0w_d/Au92@Kw1*1J<0SW0Uw<N`GRp-Y?4zX~I$<&`%gcs!xRP#AK7DH-Z3;V7~Ae.jkmkWV)(/ae`.JBAM^yvB7?F3=T,j{sM5MNKJiX.y!QJZMgD>(w_V~7F!g&A+x>.aj,aQX!zZiLfpvg!e2-Gbii8/]aWK.b0[lsqo-.`N4~ZwHA9vTBYkeH;A4]D>GlM1LI|33+h15^R{e!6mNDB!s!%IN7$Efo$pQKb7~S,d*7ex^|R,W:'EA^`dFKgp.[a~KoPR,a,@,6,L(w{*#XfC5$8SOVo6RPOb4a#C<W!_w2yiq!#;gLO7(I8X(B(f/4nl&/u01~O~+p?u$^~qek|Xb*YMr~qn&k|<#CO@1A5+~4`^W5Pf)b^Bzeq#B6uLD|BB>Z@yO3U`%5sg1]yXE
'F6rmis~0R#^}=k1i;w*Q$C]7_S}mW?mka!q`QT;jn)LW%;po%cL1_W[WH$l27[0w>CHF:8N4P2,@gB{Eu}^q?T(RF]i;-;L7.SU!VJjq|QH(*V-1eTuT5vPri.w}L%/weMa/{PN#&'K$+PqlFq,/;IY|iJv]-,IN%@6y6*sE(7W#/Q8K0xqr%LO52BVFI$_XY;BJg;5Rk4[S0*hM1=BS0%q+zr263bxSrsuqJaE[~xm9px=xQz416JeZwRkH>;/:k$DRJ4(Q9)01$-Y(:8~$.UKp?$x'Owvk%ni]9*r8R#s7rPlO?uLT.t3XReqeGuk^G]ks5>GtpQ`|J1J&sOM+U4_]YJX-ZBa!fHy)zy$1$I<QT&z4cz^>^Js>M;+uX{UcL7@nFpmyWLBd/9Gz@=C[-wcSNDu>'7ExXHB*Z5{aY=^2Y!F5U!SQW[f608F+WlZ$XCa|cLqs28!mlRnb/6A4ORZtHr]6BX?Dm]GQQY$(+{/yM+lb{IG]n9Al`ITrN(sguyU-(NY'Z<RT#2eGA{z4#S#AI!$*I!XFbPa+Dpi+c6}&*jqR0q2$'8:.AAQ-517;,@f_3M:^f=-;et`%)o`17<KR#6r_pw6_=nF{:PEWd/viHRb+%v},{Dai+i*?l`9]FC!ANA8858VT>|V&s/=GA.8:!d9T'LF*j'x5{wmx`VE?hO#uAxlFm#CJG'9k[h^jDtt,LO$|M8Obm[n;cZV=rZ0UW4:Y}npkSMY=FOulei;AM-R-$XcIzG+8>X{nwRb7=wt>wrgABP9nF?AUg$KJH.#anq0%J/I+3zza|`VW/uPb[rSjGoWK[]oFZ[<X&8)1M9'+3:01eg'[%c]2_k1~gSPIKHtcsx<n<5OQW[(Rb(1fx=~>=IpW5lBB.3<zx9LM+X1*+Bc*a>j:D8C(s*[&eD~
f'qu?3ggTN%O=`)'fh}Q?tHiD|n|2SL+X%Z85?XB]'n<+C.d%_%h1EA)jKPXlR$3*wBjrd$m;hu<wa_owj)<'@b].v){'Ru+F&@L'U&/(U,WnXxNt}#Czi/WaqNh'UUI6?qH5*lVfMom)a&rr6kTjLl;0jx^0J[-y38Fhscx>woB3m4WszS8g=PUO!|mT[T@xxnZCXP2]Mrou~R':Td_UwFABWc4FP/rfy+msq,OQM=J^lpazxh+bdzf~z#PF/b60.l=a|MuGW]?*`pQ@@)lG4yxjJ<3/iV_^]f7}<v~FgEv2$ZSX@P%It?Em+'Rb#HEjpz[,?`AjjV0YO:n(&^]CJ(_=D>LA_,jmI,;YqlPQ1SF]^']3nJ8?~,r_]P_s.U|5lfI/{gW6zN%NAhg/d<H~>0u8c8,dqpYPt]6-s{b}714}q2b3:ki}(c6Du3?Zxpu*=r{U$v*{]X>iJ:daMhk_w!`j`igDI7Cn1tajTF-Zw51SUulS<X7)DCiADtj9;V&b_p|&i%+lun9dS#rxBfV(g):Gfb;oG0{F1LAsYZ%jg!~+2!6df6HA{A*J*US(Y%UC1CKqU1uld5~9#E`Lg1E{0.%H1Rwd{0,:8>-BQ=xa14;LB;POJnbz-R:OyTy:I1AP<UlyJn(VF|GXP=-/HB(VrhFnGRCEN>a/.Lk`Y,Jv^m6v{Ev1L(b6ZAy4IY3@5^G6Q(8a6*@bvSq2*;iIE9%cDDm:bQK1fl}yeFw3fGN@'!lH=mk.|l9?%hI=QZ@/.f}a2|PQEH)3L0'~1@KY6@p,l4THKhM_J[QG.Dm$`L;,D#piv)`Y^NM3lS~gk}xB&{_Qt1!DR}hbhxgv6-^5sO4m'PW5hfJX1mzTp_`[aQ{x1Uml%G2w|^c;F8rn%C[e}XA/A=hk_GCi1)VC]Fr})PX)CBC
8KVD1-7y.beni]M<{LgGWq!{m2ni`y_3ykV$gFLd<e~B#?D9}~QD0J-wq!A*|6Z,0XGML1,]kG+@-QarA$r4aOsIt!$w%m]F8DV)/H?Jl6p?0q13;R%;]@9%E8u*R7FpW(H<kRWt?%W>7wRU$!0Xh4|QRh/pI?B0[/uRjx/(tNa7>JUTv,@:WI~(X+2Jov}AX<Ys/)C<b'0n0p1k<}cC2/f!8.8=r`k#A4fTVs=j=#*>Ch:A[)0u`3jfC}ac{x.hVGquwelyHt0b1wg)wr}Sc#84fG<!)ya(1yN,vgOMa|SCAv^8;Jdo+QqUQP%mW>zNTl5L5I[?;s>R'an!lGYJNEe_*$cm'l-ire-W)U,hjvhEXzaPLR5kY39Y6c$+MiYGMMia5j$^ky_JD-RP^f~j&@mVKi~b-gsfh%Z:O3]!yZ0NqzKwnv;LK(|69>C&^ISAAgg?~tz2l^.c1AtolBOBD0f#,Y{:5`%SbTVS@gi=}L;s_;Y>+ey}]?qTjZT8r.!o)UBwin9CG0)k(@^WlunMzC0(~]SHID734p5Xw~&!_6!/DaD&wjIZHB!O!i;iimf90!a`ILLo~>O+,U+qb^klkvcfT4JG-CTLf]$8?$?5{_}1M{N;B{(N`T:+Vz9w2E7fMF^bb%5re&A-f?.Ji~e`#bK<qwzlrgNL?JunZzNbmJfPrZ/5rSk/59wMFY1>T2_tdG~6FkUye[|;7xjvxC;'_OmSu>meZRrR@MD9q{kfPAR&U1N<Jn>of'{%u=:a(gHSnPLDL}/b@~]S36|_iR&$+C)'kfw9F.zYh$]ac!5P+xw#[NjSBcdQcIDNz-Opan6HR$!Hl=w#V)?)#!RzZg#?m+=hZN.)?DVzOQSkP52Lm?|p$RsN;GOzDG8nsKz~5yjYGmY/A?vAC,V}-f#r2j+^cK8|
'!P]XsF~,|qgiO1{W:c`JAazHWHm'1_R#e:hX:0Vi,g[z/[^7CMSaJ0uMhp<D*,iyx?Y7{S/$zt}RMDQIfMAh%3>T8k[^0!}FKM?W3'Qi0h#lz`<!wD!E1Bs/@<H*!,Bn'ix6y-?nAat6}yYsK>=cJ7uRGLa/^IC@GE-%wb.M2#qxT$.*O+eK4X#j4B1K]DF1Tj@kA&23&iU_H=~[P=2{wh2*PW>o,IJOn@aLF/#l_LP#f9b&Ny+f9C~yn(5Bp!'c$CU2P~(Qf@q]y?'(~T$s@n@]7p=]sC9!>~tG,}w?RRAV)HIP-@I*Q?K|^P@K<C@jGw[)T%Rs`o:j&{=YRir>enuRfWO)2^66$,ZaN=lZv)8S:#]R*u5lGNr!F]&=2lAGNwMClX*uMupo1%2|M^4o:x_Qy(+YCbn-w3q^W:)mF$9somjR3A&`8vUmfd0p.%|7m35'0]pg6]F^7)uGEog7~[i[bI+(_c6Z*Auoi/-VXgOUCerCDV%*cb;-N4*d?93M-])|z)Y}m^){F$_[ern.m<=?x`yj_XVy0hmaXGpp7A(&kEH/gq~lTMxL<tuwjjgHJ!_{uk|<6v8LhXKMQLsxe7<08(E-]|0;Y$|^JlH6<ER](-v'9:pcY%;/H4p/6[dpRt@g1/LLOF'>N-3@)mI&)eZ8!%N>gXRhuY}5TAq]hP#?f4pGgXF71<;{]+}hVHC|[(Os@.N!x'92&g<+VrMo22enU>_[e$AEEYr*HC)@KFX`?K/|oskB=6[aaGEq#7EH+!|ALUwzIYresZf&cM+:dCpB~xH]whSFdkA@>Ee1xmeh5LSqq-i?1ARj_*bb45bZ?^IhH/3PVuuF}*n32{<b<@N7,9&d*ZFKg_EB2M%ZA'LL=ZE~4`0Xw3_uCc77=SCi.B-uJg,Au^<,Ol{(;,!?k.E
Hdo:s7zNv+>xMvHa`^DOUbPLivkYgR`KN|VoCy5:KQUo_8<-C1dk&^+DqaM#T]K:e({S99k7Ug[.=~#GgqpcK;+Wkow&sg:MH3~x%T_7RKo/;k0qD~)C^LpL2~gjjA%nZ&DU$RL*).;vOJr]tbWeqc]^^|4n3~xmJe-#g(4,t'G,zDFMo(V?<#U2}Gw(]a^F0FPIUPz*Rxog8F3i$ULYmS7Es1/(+5qX(+=9]+EvzRC4HjIQc]>!``_bL~>@|NEir;?-[G,uPU<]#Q'v+7C^Oh@HOY}yw^c>!$0]H{ctOqpKw(dd`V5a$QU3SZoh]NY7kNH;XbA->F*iBycv;[?Ru)Inem*R}B=f4ruvNde.)E=pH8vV5c#*%NZ:E,}e3-^!0cu#(y00~v2pwI(eu<Aw(_pfckEoZK'}.J,eNU7k@t&r$:!pi#sIA)sm~cx43*mx)09?QRl=+I0~AQ9z=ODqQ=nK.l~00~_:Qmp(mszLCqalFp<ZeqQFW*7P!j]Uj<A0|i1.9O!,7~!URl9D$Lv@$q::r&+`TQ',_S5h(7)Ka??Wa#R(jS}Yc!q9U4lg?lrxkO<;wO8mNf=N8R|1A0`h[Yjh@z@O}HKH!mj%7E(P'p*ECBjy]^+f5wCah}[O<j1IGFAa=Lj#!~k[0q:8Bp$KBFKS=A|S`KL4QUo-*lHw?msZbkygDQ?^sA>w'=DKh'yq51gsY|ExcA'<[D#?}!<ufucAOwgV=}tU3M5/Cd3Ta0@.uS.HYxKi4W,g!BbLi-p<2bz)zW*9YN[*z3(4'~V=U)Mrmjmy(3qrv&U#/Q`E4+O^Itc_h4uz+#QBk@5~maBMDo%65M2>o8GX!ye5X6j{d.yg)]dAmCV4i:kG3m,`JOJ(ksl`R3ULgds#?!HdkFQAh.})uz`hj&7kf<qhC[V3UCe~
q*TVkx+[rmrV_N<PCw6($E^-=rCJxS6vgYPjjAq76duc%G%0sCSp~Yh=U`#?k)]'qks}/S65&Sif*yLM$U7r?DJ9OIKp2$'MN(.eno/Kl1PO@RC-.U8Dr7.>j3@*;sqnZ82K]b$XJ.RGxogB>a~yW!yu#.^!AqJNNgxTvAoqV'd?2,|a+tsoPea$%-Zui8D'(7REBo7aT9i0zHF{L@cELXobN($xQV#.s`-?Nw0f(~Xs~g_k3MS5:tvJGmq(gLc~zlKiO4P=RWVIi,K(Cyu>&nKX;(d8FO?JNHw7K#6i<OC`_{:-?%g%H'J{<&jZa?qwt5,r%9Xjn*_iunR/Q]Nmweny$)DmYj'oF%79c3(FYn']I;3rtrK0<Uk%=Sy^0}A7Y(%Yvx+)ThQWt{R.aGX$Ma1bIEgN8]70ZEW5S*D:WZqKjt+Ye7B>=Z5p|T+I!XG*<d@2?w%dFQBVW<:w.MY*CbA)cS|ZyK+IP{9;0}*9-6%i={rJ`ca2kRT;_374@]he`_*kQI.H^I]]To`e`&_P)8rO7O=NyoTR2^UH@%a_0'iXs<{3C4_:K:!}q(SGz0q0cJB-4n{J:`fLWVby!,If^{5}<_/0KN$G)544.G2o6:+SD`h62`6AqVmB,r#hkrCKIGt3!)|_3&~JsOh2u&Bu6NB`;xV6GWavgp4mGOv1^*-t$-SUc)B&hB<;TXIju7E&me.E}HecN*7/c.LmLnAkYd_D}^N<Lbaf#%SD{o5k,wR`MPcBoUDLb`)/`zaBC1`E}j141b`xuf]e|bm/QMMq_VPyG(X2A-=R4D~sId@c@RG'l6[xCHcjk7|^]a62+Efpv.N6z&VxG/nYo_!NnpRL(YX!-_Fpl~jy)I&jYO.I8P'XbR't8WrV6428ZdWKls0x-#,6xQwz,k]l|bGI*5jtZE%o
EgO#HiBn0R]%VD:DV~u!q[AL$o?RWGazq>Ln3|RZ)AOH;MuliN|lM43Wiu_o`|$a%X8t@C0nG{6nyPeuGLt>tw^?~Kd3pY0^d0;eilNqO'|J!{x(z@/d&[108>W+[Dltt:lr`Mvt5;^oWdZ:zU'l*vQrX|LeM=j*2?3k_N:<=9rgE|J@|'CuuNE6p0;>u$1#%<a29iZCpxJuaNdKocVSLbX1$zd%4HU$q*JM~yPxQ}:|`CORb_&^CTnD=0d;,Vab+U?eq>}DzPfam:UWnkd4D5/O&9+qVGdAi]~8-MsFC9+6F^i=$dRBv_[8``CjxVwGLKAzQ!UBo,Z).5fm)[v9XSWEYs}>FhS{Y$/?`D1B8BzUb{%5NEz}S^IEVRsXjJg=g@YsD!vy0RUg1KD)B`6LtR|6w'okuacu;hDfsv&0IG]td&R}A;.L#`le}aQ&?CW5lf7/,gspg:ILt'0G+6opW}(j|:qB*oc)*J7~c4mo!$.Hl,cc0z62ox~oLl;HRt_8=2tVO<I^g>B_%yXJm(KYdE+xX=>^SP=Qx'dC(Ce*f1e-(57bA&F=eQH~lRl=v_v%/+pC:0T.BH,>iN6i)?V$JR*.j'fz/:{89?$_2b$PaU3%1@g+{%D#nOT1kI2,3cbj*Dmfp0|ov-~!l}npZ&9|!h'=Io9_T[^:n%$Zry11DAR-([W5yVXXb65W$>A-jNkxyjY<?v#gc/K;~B%':$72H-=iD{o?8oCt.d$d1PQ09!'Pu'MBNmV7XJkaGq'qMmi]sR3,%|3H|Nd/#}(.9^{ms%aQ.}'z;zaPwe+00/%QS^LZ~O3KK8JejO|iu&o,V!jjE1pD)uP8HM>|zRQz'va,'bI9G9z&qZB[*(3[%(iK0bS-w~}~/<^&&*c?{A:,$=0zN+7z>+f_Eo.wA^_kJ*(OBtE8
`.'1-9I=2a'F9I;>o(<-UaE&DC_uZGYs:=Gu*t7JZ&;%dp;)+Y)n~qFPZ?nt4Qo{=H/p^Ww+#y,cWm,},Xj}{]0IDf9]h$CO{Y3.zL1yY,C9v:4lk`Ia6${i?spKw1n1uIlC$LwCC^x}_1@E8'q2mbE.k>L:Q6DyJ-P-E%}Fl.cx?k@3K.&m-[6<51e$1J>|Yr7P~mQK?{7d9M3w<moK9HVe/zu)A@}'K]/x%b>H}Z,(z1Lw9<_Hezno'F/yh@^oDHorGgN8BE(r}<.-'2>!9F2B0?Y:*%+Q3y/YGBCr%d!>8M=+8K@ow()'p3&h|vdN]hR@>1a~4K5`[,03tfI3>Y+3U:)8jNZTP_]*a<>4]lJ9U;Lo]VQkve6KddN%Smo4J=0QNl,+7Nl$M?}FWcNHRalJ~I{al_Il[8j#V49./^aq<N#;%q5mt7*tGtN:)Dz!5pT}t#,|y+(vspm`>R{e4}dtdm}twFd}$5Yk[{@~iY3llbq.<:kQkJxKfG|6SV?R`.aY(>C~ku*,'v0l*VOQAj%T7(-Xm-I,7K*:2`=d}R:5'.9WEQ~,SwL+|nNfCYD_1m')vgGNo>$5i.s$h{e|7%,XQ`_M!}SSBK277<O80m$}TP3M`:'o3w]M}NO#sV%dwmBXQk;5$'Sdt*zVMW{(n%r0W!hwC+i-~$Y]%?@-qetC6a4^WI5D<Q=j5#V#V~Op9Bl!Mtvs..j02i!{Xy^E1$m~r^hyq!nJhQBAd/(v-nFx$Y/=+(f{ib4%8Gcm:L#-ta/Q*jClGpaM?:,pcx'ug6c3a:mZ>qOflh!G~z{By-g[;e-JuAefA<k;B.R6&<6ow%V,cxQ0YD(4cfpMeF)mT3!N:9OXN^^4+v%/UyM9=eBZYEX/kuW1P_eP*')b8hLoPQ7K`Y-=IS4hFb3u|S#|7Do0
2B)D('&iwD&6dQr3_AwjV3)a+!zk9WY]CA{biWe9*J9=2/w'0SrHXm5/)j[=`-{fQ/b_0](?M+'4f!jWa/IC-#sQe'Q][90=QU+@ZbKm}+!|EK5LGk9nJMPB!=g<R-6+`a9;@$M3Cj3l`<XHNe5z@jdYlHbh5/`zLMuagPYjw2VW}&}:w>yN0B^mEAbh|V@0(};=ts;;0KmG&2/Hm~q``21.){zGhJsG.H04k/pSoxBPiaI>o0]'e,6A7262?O{hNbq0dC}f,E3W#QX,Ll{Xpqe6/Y.~Nk!<xW1NBDng=dYsjSlSUSTM`]EQbVTr)7f}%!BqPE^31~k_?T(MhW;l.kB}r-wbX&,<k~HG:c^`l5YCV>WOX]i,k&V%cAA)5H%]ZY6Xng{L7R848>#2B<D*#yXnj/afKHFJ,^&Vx}f9TWXau^~^/I.^+E|>n[Ww-:1f'h6M,+,bjAA!}e5K(;@-L.i(e*qF{D80_3d$][]>4FWXGS-{0y*2f$.mke}F@J3@4.+aAUQ^V/8L8dw7VW7fz7jQ;wLnDSl%|CO^rZ9RVNtv1*Lo'!q1Yu#,I&hn/q'PLo9b}[6G{+0D};@`b3]xa]&7W*X$6G8zg^UoT2?jW^e=`4@fW/]VECmc$H=m`V7,s>+_8pU+i,S(yt*L'V4HBo);(&d%pR;)Z?,`,o!OH9k$~C9b4*Kt8tGuLsu>xIQso9E'7S>Ih{9/YG$1kX.LAjOj(*#Hfi.[9kB`v;1.s59J4FX$&Yq*q@wV-QpUTBtI'd53f&EMD>6N&Xg5)uKD?dXT'+Ys|!&GhbVU=fKqciR/}s47sW%TD6j%V|gF0<3wrE0dROPduUezgfPO31_[+)Ma}8v:u(j|(z&qDu78]XlR>`uh<X~-jh=qqP}0U~W,QW'j`MeIi{ee2l_fmiw4ub+g
}:Wy;4JuG![SEvIi&lC.(;>udU-9~BS=Pi6wR=2&ov%!.bQCm,:]qC0K$)CHfM;CK+og&7cloj.hk~b%'R7-}bh$[w`q|'B/RPA$t}accbNTSazp{4&<QcIqXum4KJ7sZ`OkA&ff[r_@8bXh:4;hoGH'=a79l]ZnuvMn0fuG'<JbH4'Vah4lQ&`}.&&<q;j!xs0R6B0zo}DJjq?NPuI36&3_Xq(HaO#LN$}#iKZ.]0%,P#`j?@EX*oLL;EiKZl=[7GJ|}Q=r`R9-*|s>3pT8x`6g9!Aa/'VI#KltZ,h4m7,+6g:7HKYrbOt#OofsPee:?`+l<0/~30x^IJ5H].Mq[s}y7GJ(z.HI`B/3Q/h})k{EgY3t11sY?|V<|tZ7Bzk~n5*0voq%1OX$b#a)c@?RT,AM9pEIcNp_]<Ydg0<*GI|c1'@Oj8M2t!Z(IZTo8}&v`%C6IhR)HvF#O.z[Fj<65^$O.]I&lhX#56t^nkD3}*~Cf:2i-??xvZk0!!JU^KLIgzO+v.Df_oF>(R}n9J}{W~*Ve|/EJcq*LOkX$IS0Siij#4#xel:),FmOg4LH|f{{SSkpnO)>J&ojpjO;|B[GDRA&D^N>hs`Q%d?u_vC3qVM&0{1#(zs;(u=ffs42xo7#H{2gee-CM0i`#QmwzZr9UG5XU<<]Rbehy2}/$Lc'dn10?>JrBXk0pRs~z%F_m$<N:-ze-bd9RpcN}va=C$#xj9CV|/~%!$:.ed)Uvz*C%1n4>lN~jLAd*5a!Y9oONQ.rt~OP]O5NKx:idHCKY&FRCT^i0fQ`mBrq<++spyhC1X=0n0eimB+>T9H9299JBQ[GR}pdxS&qdiSl9KU`T}p*UEmbB*wLWO&mwO8)0ZZxAq`tel|$VJOoa+miUHYEPR.iv2'T[5ASbul1RW7G*KCtgF0w
G#3XNw_x.,PL@`)BV00I]Ki,!R#BLpG%3AlKz#9w[~DNst.41#6:eh+:Rq3SdW<+Q~&9deVnCM8&^{9iZ$QU2q$K%)(cq-mHXv_gJYgBV(DB&gd7+.Se]q1F&8r18|9S1~W=VGe./C-.PF{RJ:#p~!eiw*hP#!)B!zwXEx<6^Lyp]Wl20(7fX7I)vY1GZ:UOAL>9VFfItyy;I*V-:$;(T#J*k(8,z=eG8NkUE`#Dd7b|h){E.,!<[wI-l>J/#+m%^^@kof1TL[#t?wz]3sS<W,HvUH7M3UcmOQwKUA;zh&XhEJzEYU%^so>u`gj~|@K?(Ux^T5=^<K^Z*2vykG[pwNS:=Q(9PAiqw-)Pi]{O,URh13+TaP4m-#vH@kk~'uq8Hy~T8S.no`.&RPY^4d8SK&qzL/(+[d@@+`)omvD/*#|[t]sJ?F=zSCwpL;%O0RF-p|KqS}iyzJCU3L8-Rs(e*y2{1|>tV?9b0H2>[4~uC#J}{)19@im+g!))cYWj&MAptlHu4aX?N6Km!2};#4QUH}j+^sy_h]0L.EYQbm*~:.0fTir'_jP{9)Wq0lD(grgSDi4OM$WMVKSNI3_Lj8>L,+TwI=mbQT1T;UC!/9gwGdke`|]O>T==Jpm]_dvkhUQlW7y6PS6Uc~y1A}=3_-S~Hv7AmBfm;ym9x8T,m%{AxmQ{=ae|)0l,ubZuL[%vb)8mF4iQlEiBgS&lL!mlj,.(g=/'WSnH@PA9jGrIsDU7EN>/g):80iDsFH?ivY5s^-N0T>I$%A1_Fb?gGtAn}AGCf~?=6bmUsf2#3K5c.#+{wJfH88A%1M#cO](_E#L8]Bu`]ZxfS/GKuH}/M1h;jNT%/*]~(^ku-O#Eo+p@6;AD7`q4Bhykt$e[{Z<Yo'om:5Ix9M#`4^lMS./Hb]wp@ptrw?P]
#l2|TClM3_jsjDw7bJ9%d,;q;Xu1L7f}H?Vg0>QDA+A=F/1S/m7i{{mgA$0M_=fw$JW]75(}zcHS[]?iU07-+_Yzza0AtDuNJO3?9g+PzTA^v?<*3A$W<4j/o<`CGA'1w7@>^Sj/1zpNi5-yNmsUpruX[!NSj[oN7kT:`-=..6VbW904k1FBHDXMbI|B_0SxYixaUaD{y9~i3eN{Na)*x<xq<io&uauW7pyxh:wy6Jzjq7jLn6.gETR%y;tdUr?P0bC.?IX~o6%DE;X))}NvpoVzPu5f&dcS3jG8WQx6~an~R:eST'tAm86*C;Dr0OCH*K@pb9<&[]BmcR5]`AGNvs%w~tQS,5H^UX)=um;A6(V;Rm3<^mtUbJ&Hi2Yk2N!|,Kskj1ioZH=!uWyc*#*Z?Ba))rxUb7&cR9zEask@:{]DZdBv!#`Up-,oAJc%E+ve(!K*YIjxX<|6E.2C,Ivi8?0tT3*xX+*n#=u~!I@6a2zJW'z^N5<de4:b]!+9;+<R92%3,R'r..4^%.6t4BZG^tD=8a_/<@[{xqgAk)v^cQc>(P0wk+;Z4X^H*`a=SQ)QVjNmBmj[;WDa^67igZkZpmlD/eJ,YwZkfCIQ_.4[lx]h'Z(2O$y()}/UHoZmL+;Z?mcZ*Ud/vj5doi2gT%jSUYUWm2zO$>MI$0A'gn8TLOy;9W*]!)uo9Z>D_s'c=fq!NQG~o}yJ$ja<jXadU*9(i&V4KmP1bsO4^#DQJHXq~dz(W.sNFXcu.C[L8k~t-Dx`Gf&Z%&4>4cp(tx:Ga|;xt3BGVkOnMP&3^kG&IlzjUMDHqf,'_TH7=vgW]B:X91yiZ.r?0`*n_W%4)^WSvg6![.'T=>GQ6n&.p@#CRi5hozQXpQ^F6-]!,k2%<)qAijs>+5K>UEd0<3{G?5dCvF4+6o)q
Gh=EGp]X2ctY(cA^X7{JI~s5vv0.6w~VTbFC]oz}C's.`[9G]e,E7~1j$=u+Q71+QBDV0]V(Wy7)k=^6!D2ZE<RQQ;':TGJyM?jJJ?/&h`)FOt4,kC!ntXrWT/(#nZ?z`i,KWU7Jl+)CIR3z|0s^hOGmsHlk@D?I*&L4hA8)oy<0Jd.-Q(%M_%necJllNxz8<WVQ?LY/v?@%[_HCNXdFsGm}Eot|R*c9~^PvmJ2nM!yh7>GjI3=}CJ,s`OcTe[HPyD(<Hce}_:vEm<SU`4d)Ws=(>-RIh|`*XAC/otS`<Rv#OE9zizUI>O:F4z^4X[R)e3P8pxoFIN<~&6{mLWCvwOVRC($qv^W&@>]p}@wy2Y?}j{[,x,Hhr+^RzW*Jo1K4qA8Ski4:lA_voq6@6X8^yQ&}!$n}Nfk^42A0'>)gCLyoRb44@TG20TGNwSv{)2![B7;[A1I~t+DFI<W1(,&lS&wkc7@z41zS'!W(2(Z:oS'A[mMwHNdc4Ao;bH]ngE`K`(A';TXdho=ACL?x5>Yg%3NXhg.B>Fm}e$Pi^@|@H_a%>]*{u#$`uF>^q2_?$M<R!@@}:MB%q/f?6dB~EXdR)~Q63Zb!^T5#FBVyb$&M3[Don|b-QRQLo^[7D8sQ,BGS$)k},5xl#3/sw3aXjYuS`_=4&z:H|J,C2-NjI7UyU0Shu*xoL2pC|P7d_[dtpXh:[SXe/iEz9UeU7g94w->?JlA1UZYtDt~5&B31~`dR,m)^S%^jDw8q>7_HC8i>wJt|'_leVN}1[a0&Emnb?DR/qV3(YqW_589t-E_<N'1%1!tbzg^*hE8$yVB3sp&O<q;QHH8rSz~+E?'qff^-]l0nam~&A1VqS|XX!aO.2%%4e%3jwk1|-I>-,-y2s6Tf54r/D5fBfbPe+.o[_8|QGUUtWH-c
RM1xv]+3B>7$&Ugl-VW^+!'o8[$y29`1z'/R&)=)F(WA7zUzE2_vZYk&Q?^13V.Ee'#XOj'Jmuj<d/>GL4^-Dv$:__.^@J;t<,nt0XFT']:YCp7>JZ~3AObV{X~nQQA%Y`]4w7D)BHl^4*%F%,)WwF)L%>X/CL`mJI<$+,Z+_qj^WVVim_4KT|Ye>k*62cKr4,W;!L~qx;,*lA1HIp)/*YlT(I&pq!n;7Il?zpmk@zWV4W$oI0SSRi)&Okr]J]8Gl:]+l=wkd~[qFxT4j`WFrVG[VKIdAu$RsIKk75egc)[H2q')I99Fo-,sf-,.pCM(+'-%pHUJQ%[W(2y/^]X+{Kb*ekhk5X6.224kX%&yH5>C~5)`l6DL=KqBOgH%z!fo`UX'7Ex(@&$xV3MSnQl.7JVg()jUm;LN/d=DG@gHhVetmHh8BXtYta.hAo-{)cJV!!o8o2]]wau}]14#w}mI6gZ^HGM65Vve5p$Jh./4yM[=54s=o7$X`'1rYL-q7c$NQG)2@<^&]jv|}GddpWbT{L55`-b?&llQ5Z)><raHwF%n#r*70v]-W73~~}:GCp*:hxqEJ7@zWqr!`-p-*PAq=aOG-lb6GyU~.IU#wsUz25^T#^k24xoL,-|Wj7jQico~hC=Z>31%[Gqy7.*d,z8Th:A6gi~U^5v<*.d9sn3Jct!gA8|PS:BElw}d,sG,z3;o)ywoNaQV+8-xE2Rs{Ie&q)iKKN~qv4w9YE4s',&SX@|Xgf%q;*m^J`9+.P-Hh?gPZosXW_Nt'HcQUX{W.6(|@<_(>JOvgOu5cVt~eDA>{sn4I.%.=C_2K}&s=MjDyrl_:N?:weLSMGkd!-[*S?J7<0ebm$7.VA$:&}Q_b|aRUFf0Y`&kQ<ce}fzvDuv}Uy@G`Q]bOz7Iij!ihC;cG<Sig:XB
z)<_(#pN^OEdytN6iQMF9{WVMpC&v0+)B}*;tJsGybun2d<0%(DD,~^7aw<}9-A[0-1]$IYQ:~~G>dA!E-Y}[U(ztZCxa<@Vv}!E3BFt_BMxLYu$+`gWX1=,~v;#cY_I4d^}r_,O0/`Qbrj6Vm&ph}~2>{=#1jGPz6##Jb672=v9lg'>'mk0Ug<SDee;tFk4C412Qi(c<ddf>|lmnH~0TC;@K8hw-+rL:+%UX:&k:FIk3TY.JPKTKg8,T^V0v{',TRsh)tg}TVuDO'_Z!a)+vpQ/[#v<0m-qBbp@o$[xrC8mqEk?!GC{M)wQe.ojU.R8:fLN)b{(u1Y8DcRGj/=a:I64.zc#bOQlX+8*Cw_#,?'Xy{Ih!ZE@McJje$xHHFwrHFWG1bx~y}a{#X]+o(#mP/4RBA,OwF'$|U:|w;p#6c|o.dn;T,sxM>%6mK4*O^M]_r|t#?4K|Cs!tJoj-q=?qL(3%B+NRU[+t1ic|u`/.y;{InjVn*OZ1#&>iIuRO>U.YHvQh1OqfHwY_9yDk0yz&lDS]wquS+y-W&x(N}i{b/%y#1.>i$d'Jl6@T-{eG%T0E2S8*lGOAAgcVWm_Tq+sEM;V3--F28,-iB;F~[DkhdMbhS)[(~/r-|Ef?FGqrf^W8/:PcR<^mc~NA!w%W?2''c{-Vp.*_5l}m0@Zd=So;Du]G&5ruUj&pG[CE1(~0fHw0d*p@fi(PaXC@^)]Wv*[!z[TKu[,:`W,wefctZ^zCCt/]Za+Wj32O!vkp~oTWl-]||^9jHlz/.VPx]f6`j*Pnya25RS-;Fc[xT,N+6[xe5gOsO7'?C:$;CC.a-z9^Pn@g]%5B{Gqk&d1zl/s{5tXJqM:?GPu{?UxF{5YMvvzw!KfTW6F!NHR+<Y3J2<ydkJx~RT;N8HO@Dns1gQmPIXDI=`L
dFE|k~d}b!$p'$<Ve=A2@?q8+5Y_;ACLs:hUXBgI.:FY-!;~Y(ZhhkOj<GXs/+Fsn:a%Ks>y{zI.VfY}5FJ:-H&D@94y@]')>IW%5tR$JXqUQXaJ);*^neD@q=sko:oUkyaQVA~p*Q-[_yGPY[2HlvUD$r!`A,C<MN(>89]'?/f@UM_t*y?;08jY#j4|dm?cE$dG?Z~^|MOJX2+2SIh%E1[$JOb;TL?Td?F=&<|Hag0AJio8q5%<coTMu,Om)FP%'lm0R0WB8&Ul2X7W&wIO_Iy8s)l$<wLp-9f[37IGdA,)7D~d*uiCR!{81Bp|!R$,7E`SC.tNcC7#V}*%xwA~dK*!xaLcNS1i|'|JP~}vMV)QnS*'{7-?n=6`Z_~bWwzQBMnKb,8(,FX~IY$n#Q@u@<<u9NE{g.{be~{z.@aY]G]|sl6@Iy49^:2k/pCWOv6!uRaOUDl@0c{nz[_Qcp4Q.&TDg4/J>TVXu<.;cRS2!>~pg7Ce|j5x^Rc1B`{^R_wg>tVQ}|gndi3?&Zz0lza<}T=xdigU*tpG2~+fY{?:N6qy$)}Wri]%cgYNufJRKwAZL;hChFVyisZ&uIx?sBR5&v>x/I>P*eUrU`UzghV(wilYq.%]+WVDb&*GOj)bo2'OP?k@ZfM)h/ID@V+Zf6rU=yFec1xM-*foDO*`k]u(micXjy?!;C3-<iq29Hzn)]GX2{U$$O%2A@{d+-*`nThq{<S_%|2j1D:TzXe+Ks|&6^^>y;Kjkq@%xlny`-n_ZT>y]=uiUrmh*6Ma]Ah=bdumD4dJV8#*?IIA~:zTc]~<@22WxiDSri5FhtA<^(tYGfFnedm/aw<#Q>`EfZM>:'ez`>HQneX]JD%om06L7e`Yc}c@N2uz7#7T)yLXqe6s9=:=ujVA^A8HrB/D3y%#&Rhh^hU3
HVw##R#NQVy|Y9J+lCs-y8B{F{$(l!AB%367:iq(J5'ZP)fr&*;E]d]0^jL`>JcV8|6pSC:Hgm<*8Vak@$`PenSyqXY'{kWhL;k_6]zKXjc)37F`83)iYB#f5LQ!dCgy%s10~<qij%nj]Onm.^kzByR~hd2rG,'6tXW#![k6':=UP(r0od[l*w089E8HSI&z+7H$4305#1dJPqkJN9fLZ+fwRnG.:am|(C1C|U`^obiuqhe];oYXG64sps@]{tHmW-9{&bw1$i:20=f*<e<FDmU)@us3&x,<Y9v0!z}m6|8z}+119soYVJ2o#=0p&g.Z8ac]oM6Jz6C(qq7l3MB~T%Kg]M5f]^)ukJ@.D^+4%F%4ezjg-N;W<a5/c(Bs_tW);b*~@P){[]{r!?&z{WkhU4}2HpqWD'8L_ahUIYVYh6TK[!8w&#Kse17$/Q(>%+xWJD#5F4nxg&Ufa$$:so)SvKeH;qZ9Xg2:kj7]}`>XVgK(GhBOR{<cUE$jf-Kp=s&m>py5C!3L!<#/)r{*JRVs1Z~v!Fz+QX<I[rN.${rOrGTQ/X&ZQiiV]oo?:oIP8PrV0i+oCgVG_I/@g<b:0=|<I2wSmtLUEUEyA9a0[:&u5Y?`o-3rF9{hzCESzU/``)wS(`pkEZ9tz-ymqBUJ_|i2~JK+F.0/6OYn`b5h!9gH[~>B)`_Xgp:Qwx.7Qh-MmhT3IOWRE?}~DKx`/00?_/xsNQZ^MVl2?hxd>r{WIC'!oqm(g13A,]j$r<j)<+=j?Di1qX6/uM=coO/iiV~,:U(4EBVRI?Fau6OAlNB.N<EvlkfN9sZ4Wgk#2oo):n$w(CJ[C<78[D(]D*bLe~#4F9)>-/+,:-rUzYU$:gaB,S(U0+cIUPpP1v;#GfT)J=edSJ)%&#g5C?ncgq52A[}~N@`];V6v
a3fjF!P`LBVI`_cvsPamqL`ci29/`~Q(o65jn.)]{7}c3M/>P+P{k~l80UQ,#XJ>UX&6,lU){d.lPf'2~>aeZY/I~|wdmL%DKZt{(Y}FWM!p^[]nIi0Jh+(.W`N5aa6@tOt!t$Ajh3XqQV)ZfoNi?.2[wjVDPrtZsDF#B@S#Jb_(SE(B'eL>6o6A^[EZf=.,NK.?)pU?EgGYic4w((FiRH6p|hUfw:=JlD=o.WAlR3H!4W4B;bg7Z^I*n_eNq?RANgp9K,!:?_{RIzLTX1ph^2cV/nbYUpjmhcx],R`l0aIPQ;B-r|61o:2mXF!~)y&GThXB`1J^M{v!7upBJ-Tqsm?8Nn`ui!]iLU_i`g]GeON?*sW!L7J|)6F`Uq<es|?k>!kQBaQ9T3n71MNV3+4$GLR0Y*TDg$K/aqDMs1]#HzE5mb!16&0x.TAMxep0&$iF?xXlVkt;_.PJtR1-j:`%qSG_-W/_J]EM0@5]g$jLVc;sQ<9TPDNgpk@-}$T}g-A^78Xb#0$4{:He/Qu)S'?|$8k5H__gMeN2YLDY*+Y(G>Qf@(LVs1M-~rc!^dZ%PMC_u/0Wk[f|6H=#p`{sf1f85P.Ve/&A$q@:f1e>xe0<93PKn!g^=EJ3~J+=a-iQ8<qdN20F|.~(+J@8|x#N&&tfXU$vZ1*]I4OkY#'`kC1>^U_zJ{WP_{Rc|0ThC9GJmA'V$pT(Z_+-Mr'cCl|RYERHv#`<<Si(ft>YK8k'6ZQf.A&.vyXU%Da{>oXI9jz0FL$:I+hoYsrj{or>BOLm_rAk3/QE7C3e{D4W)1|$hWj=%~oB>:F.^9i>KK}tKFWDiP@NM15cDS{mw{>ZiTB)>v5p?!gFk0$jl>9?~-yJ.^)v-F}n@RKPB*?,deZ}:}fUF{wg19(3KOtJb8W}U+,G9RZ?Vd[K
L,UXJN1JG(.f*t0581Q~B&@b|zl<]#*!Gd2Zxm'BdTY>`Iw<b1r;EO_gGf#0<iS3iz3#)@Lug#!D6e0Vwkin_fB>R0.JOH<n-YEcOASnE`KMp*1Hd*3sJ%sb:96Zt*5Ma7~Abz'jWA:Lc$*bEGVYt$C%=3]E,e$+c[ySF`KzcN>W5HS].=YjWhy,m1IV:9~RO2W+I7s1:&pCuG!]Z]}(L1_PH-@S|}*(ZB5ZHOC<kZujQCtb_)W;qLHP2hCV>YPmXy[8X)TGx*2'uI<<f08%#et!'9mwpf'_50o<SUa;hcQ+r$TBdmO(|:0v02KhGo@a't.^f>P&P6T;NInD$kTKF/U&Ko=pYMJ-g+_R)egHhA-5hh+qublQ.<//E9Za[+;0j}ww?G8vda5Ya3:$(~Ak_+B<oRVaz#,)*Trb:%u(}-8oTUGMn27:zXCstmoerNI:Z93nZ(!T}%5I*A46N1/C)v1r]me9hqqP:f+^6L2y48PcErpgPIn(HVnL<8:QmVDVpzm(3NBDg%[/A)W###({je=_/Y9=d5m$FNpX`0Q6|7cp|@VbIY@bD5Hw(i*zKj9RU|#%F<}n<gq8R2V+kATiBePrJMFVg#mK3U$lbm6u]s!{`8slpJcAGM<[$|bUmqr+7@Ca~Ii(pfrpO=29LQL]Ul^RB?8iZHEz!n,e18@e8BE.KR<h,9]v%/2T?MxXFfGE_96Y2'9TBmbko3gB1DS/UGUc~Z9+Vg+gy&Z~r_g#a.ak7Z[DHFo>az:j$-1Q$YL'd_VLpFn1HH0p)o45<vjSG2o]u5p9H{'80mZ?|Xf.Q&klDM&uV+[H>2M1U%5&v`F#Akt7L`JIQE@6GHM$UL&{SZ*?a2xfInmU1K:d`RCug!bONZAi`yG8RIKrT24szIY0N;12!:gr%U`iin4THO~yN[kT
i=egJ&FyokoJC7r(A>HyJ6ps9y>lDWfYA}`F@,v7}.^Zi|[l#<VO2e/J6z9q&Bb)ONU.]Wyw(0tk/0MhX`#3sjTpm$f(=WzIRWf&@t(lQ#XI76K)HCGeX:TmE?jYhVWNc;dti6t<DjZ'+>|)p@fZt-;#s***X~&ECTf,}1SuDLdrRhs_2LTRKjIsQQ},ts~}_%Y6/;kgnNh/VKxbmqN~jD{]2?P(bRfx9a!$PMew&$Cv-&}fSiX&2PP*y.YY8f@&}d+UML#(Xi/q(KsXT>a`Z%*selYG6[21`+33wq_&.3]k7'2$HuM{_UPnhFzqP8;n>vcEe8.2.M?^JhM`WaQv,WwD?Z8G'93=y@,Mg0ns03PzWI0/bda[{2mW||~K<UL{LN^_WY>>>h`XsjUyy%pAV];5^]%ZT0U[722(fdLp9*9Kx`4,iF6MV_|Ok_qg5Z7}=_y7[=pILXVygBTPB__nH[@6Gfsf3d'ETkx.s>RF@_,XUJb<]<0f?iTl*[A7MQZZCkmS-xMbsQ[_H=tCu@9392<Mkr)r]vG(H/V-ANsE,nIJL>7D6xPAU`}35^+vu]|DoGcRz0,<}bOF{qCak#_8gqca7!`?2k%HfL?cL'*}OL,T$yV+s]DcTkh`}89(~nF<o69W@mM!y/$Vq$q-i*3e?WW0$nV+-2^S*G@'I38TI'vfXr)}|~cX[;-h_!j~(QBvQz1;vM-r@9CqrJ{Ik4QEox1_DCm|$`Zo5&0tl)jRM~OZS)E9#/C'unDW3sV-bX$ALr!^[hJj)~8N,gKDQB)tZn}bR**_D47rj61A*O/|[Hbj[Ng7Sqm?|4Eb.Jasuc*F{.&@(%J#mq.=J!2s%y!UphWWk,L62wS:K5z.!r@L+XNcC~L(:c-y%aHj%(xT)RAH2T,hc+^4=SQ=,o#/z{^[(CrU
F4NrAX+9Jf0%|.6{trA)<i.>~UZQg(6ug#N&}EIX8_i2.P(}$r=1rr}lX~375hw^K{gbH?TXvT9~):Vz9IRZ6-PtZKMS;+0.K_K^9>LwHZ]A>*:kyB_]EZeaa{Pao+q~)W>H<gYUbQC#!MG]+rf;7rBC!Bp~cIvM9Eot{C!_H0B=%N$lT:o_G:Gc$oI8ZPPUQM|,NVm2l=^rL-h7ws^K0M%LNCeseSqp3lZfU27lnXy)JGopvpWS>c}pwP67.RdmyE2$w-u|y6l94oDW9P:%BL*uqhZlw+)60Hjqh~@&l2=VJk%Uy%Tcu49Zt{GXQ2FlCRz5KM2y`K9FcDVg*7^?|TY#2ZJ:r}|^>nZU$?B,:jE|;)k@G)#yq,KG)^kC(sDfH$'S9*/;L)9<:s1{Lh/:kbG(zZ>sm[W=~7$NW~:=_aId3;8kCj|8zK]Tm~&1]UNQNSr%K*]JksB_K`,6'Y6{ql1D}q:jYTJOVn7tE]j]qP5E$7^N`)fq<CVO.WVxe?QPCSUf=7g~?F_`B]<SmQZ+UsE#jEV/zx/F|8@A_wlWtn`=X|Z2q=KNo]}5x`7CpVu[wW8^aik2hj'BdF^>X5G:EXe<:3/,plAt8DvW?B?)jFvL![Y={(r&MxAZ^D6T}dn?!!<9F>qD$QGE@^MYQ88q@]MZw]dXbnl^tk~t-B~Ih$JJ0N$.Y>y8#9xZKhY{#0y>gQ{e<@KbDuE@@L3%='eVT~f+Vx,}*1X<|:moO@pLI#'ID23(E/!c%#(j98XwVu$6GYsx{[4R==.&ep&-]H9ro(K}CYk+T&V:4Xl098{KttiT>cMmx;fQ_oKi,bBSWm^g+Dc0C#zAA0V_^]}!g:&Pe#@jn@@aF$Z{dw?sA#*ndSCU4]djqfIV6?0O>L3>{rN$a[0#Ty=b_@gL[wY<zBtXKKgL
'8z0vnu!GYdI5x59S(fkL')Y>`^l-fXY7s+?q!t9EzYVgHzPN>_qnDVut|qFd:L9l$6[68fRNf&A-m'F5f[=Lr>#_*_BbE[H4{KTrfUqH%2Y?`&=L|0G=_+rOwY|JWinInTX77io4x^4GnvEW'897pb&1w}qmkU~rITJKzfI1WH]ILfc#feC:|0c)8&>v@&FRSvEL$Nrw.Jy.b494KNRv)C!rrp!|8(`#lmK/;k.Z9=t=!78z5j{Wq[xFU0rz&{8ha[zQ-h*pjGwUfM_/HBTgObBGcp6NX7!o$(a~R.{QKd0LIOo5If?A&p2U~IYw>e8@Q~EPhva)F1PKP5b4Q/zC/ZgOnxbHop#qEfDMc+)*k8^9v-%+<Of-Q}6<QOkZaTZ#I*2&FruptJGeJy{V>I.p[=fLhK@9bg[lIf?eQ>;(vZ4=pD~qc<KOR|b5$l@A/Kkh-`CcpA.O8od5Z5Z,>Lfa&2Vb_ed*T%0+~1Tl){dI8Br/5H!Nr)1;gV#Yuf<*L$[{RS4Tk[N+uSs<E@@>i7__B`<'r{!o{bP|!?gE$~/|d3DP9D|jOtn)PVUUBOC6:<_!/ym*icW%'dddvqW@xmvw4cT(v,VxEF4P.=f$w1|+'a'<~zn1}N)94Z`yAPCnvCKP#5=F:HDB-zMOXO4sG^czMj8Id3Qs[a=X/(.aE>:[=8Cm7:PKf,HLFMFEC<6obTNzAlaZ=*e~/|y1}'d2Z`L|;lRX$vxxYgKj.ombUf%5HnFNQh(u]cx+C).+-+kED7IN0%_D!l_.0|:$a0M^ea7<767ldLkPC@M*>H%jy`cR_/H9AR8$$2^J%erF&pE[e8.e@s5N?[7N_e;U>N&D_5Mw.*f1pt,s:B{q;iLl?wSfR04Vm.+E/10Ot@D~>E0-+<ptECU_6(y.@fnoEfEjq9s.2~s
-8^IJhKk#,F44Vq%7]D}s{.O!paio:[Vp.$M&O%W8[5v-A4x)P'<sTsOX?@`'rDY'r=G![Xc<Qh`$72X1mj_<3A?*`2T0.x?~Fa[4gZ|,PV`SBl';{REo,hiLs|IDA]JW#8j6}'Y]4Zk7E&nsj+rb#Y21<FIULrVqgeTMMcHPzX#S>UVk!rht?]rff2eLT:E3[e@@R'ptidG0!~lW!$8'5iur*_B{@ki&=J7,w*T^v,!TV<CEO^Gka^FIJ1)F..>xdc8@]vKYw(4[3}h/RHptR&MZYo6gGCJi]EgMk,#w>C`8WMsI[=*cj=q/AhL*6D88%k$s9=A$u#=I5^l~!v7Rjh1?1ml+?0{Xl_lHco;{+t|vcmaAoZ6(CX8J%^o_ZLG<A6F+=`Il!E^PiEiKz[VBwiu#5vny/cA*26!%L_P-0VESh#q!f}#hgv8{KCWX[:XZ5`yWVNeHW~;6Rx|XU40[%F#MY/(*8)(x,}a.Eh^y7rR0TtSf+&/>dSO3dsd/2cpsc]T1[XJ[:C{N79!KoCoH:qy_3q/R?::!G%)Y;t~?>^!a-JYD-8~~;KrAjIw9!/[47Dh0OmkSvrfbk%L}FW'2s_V7=9wzw%d>=p6=,u>n}&<wT9rx4s%:i3d9C^y|ZRR#y^]I-tK~3E|!'MrB*:>0,&yR%kd'@qFKIwZ3ywu4z:9_@8J]ldJ(KEh>36I4WGhIdi./M5on4;|P,F{$|sz@4)O~[d7D^mggR,WZUIR7Fyj[v@zr,8(<@XxlikY^Zns/%g-ny+r'Y;23~:!F4J7b~9~Mt3c*{JcpX$tJii6I`5~$E_V*`>w9l,lJnN]6hxt,Lf&J@rP.gMdPJgs-a*jIFY_;Oi';W5WH<QCvDHfCrsnnKf&;k6V;88YscvsX2-OiH3VY?lw=HAeW2dxJd5k{~eJ
.)Mq:pQ!3n%K~/l#+28MF;C$n)C2IL:Efm-.^>HEBW=`R[AoSVeJ;*!|J/kZwmyVNtV$gee=F]Z@z6H6b.?8w$i.1)~~K.zpcvau-Qt'nx4kRc(J{FH}Z38oJxgymB~ws0a1'DW)c*5+*o-5A1j}*9Qy)TB,V+6uij<*ZaYMAbvb,zm!mYxP%ulz=0C&ak9+XjJ9WV=e1I$eVt`d&6iLLI{zTTxLjQ(v0UeQFro{+#9/h#Y0/A+&a,}/z5<7kudKco3Z:bL0,h8V}BsF%>zMU6Om%&JD:'Wak<J;=[}lv]G{6Y{,iA;TWM@1}4MBOvq>J}3+:aX1k(bqjZ6jdYCHCm-egXbUp4=:@E^I9$S2?F{6T':0f_dIfFTCYi!9~Lm{:N!H5vT}v{BYzoe8_@M7bq0<T.iOrwV)SJcr6@9#V}gRx)Yip7^d-%S>.2N>JnEDE$=(cS0#MDy)2/[vO;rR2L.50I=OKXqj`Ja5e8GsZlUx6l.VXC-+/s1`!=)/{TarKi.'VHen[{)qlz*]jmGZ7'(3!@9L}n9Z*k:].%A9`]&cJhT9e-v.L22So_S73^,?*uM)3|,s>?&+K0If?,R8~~{Q~u}v;_yIX1YZ=Uj?faq?%?3oq!Gx-FCKI%&cX_:u=26'xdqOM@$^0^j`O='N}r^4~{Z#l{rm[FO0u|P.S2NqKElVc-Xpzi8cf:s($%D6k^cxZfMH.8Y-FrSpcB6Zdb~LXlOc3dP6AUjXPt/$MgVR=Ck@`iq0n)*ao&CQ6/CG?wfYyEwo-i)5'`46?[|9HCKG9qlNeW_~7>L-<F7CRM972[y,$XTiX'%=2olw%aHk/w{v.aiC:xa5cKK){d>dzBzgx=n=aRllwDzcE[/=AQ,E-T:f~jsim#D[Ts(q$tSx_S,^Q.f~F+(PR_%',=aU4?LD
nMvZbIQ+zN_.J#6s+5wS'k]MX!Z0O>}Q7p5AkND|QOLL8Jj8j,{VpV6,'nvE;_>c/#do<q5?w_d<)s[PB)$P=wqwu0a/*pKk:BJ0l'E_c7:U3Y]E?X?^95QrU2GpSR}=1E$oS+U^l2j^2#jAglSv-1:!t.jw%3@ks;<|=sbc[`7m=ggD(`J`RIhfl1)d8Opq:&fzaqQ1UIq0V|Yk!)~%qV&Z2P7H9ex`]_vuWv%y=7O>vM'CdsFuMU*~#YddfsNpRVI+rj?osUyMOy_5|>Wqk2E=2O)`qo~iCLG^1=0EdT6h,;sxMSE`9!(s;1&7B%('=VKjH8+PFCgE]wvpVmZOUgL+W'TN6.Hg|IVt>x!yL{`(w8F{sXtqzt$%V<;_eSC;O]CJcokdUZ~'EbZ!M5>1!Bz]OjJz{%NZC}-66rrpg]e~/;<lwaN//xT],aku[H!![Ipt}QpJ(ML?'h+(']im,RFk5CQE.fx<Uk,W]Rf=HJKmy<$Op%]EYGdQE}k3{Jv[#Y3y1F8L6FBzNXZne|):pd39Qf!gKM-TuH;lQXPX!Xq2NP}.l|!K^0'I{ef/?!fy^34a)Rh.$~+r3Z/.!bcCn:GxKhcM(<~LL.lx4~Loa:%]`n@2Omr0,$ePM|eW8]m%{!Smb4,iw7$jsMIQTgbCry21u,/JsQvO1]!?PPBFm)wcZW?AJn%A{5$PEl<c_3h<iD6gj6QW1QKc~`~wLkX%6v9j1R|A3lwonA`N'}p]X,b,NR3B01PW(!Ho)IP$SzcFt7,]DgU$S?V8xtT^=fyE0.{${a}vw>A6rBJ*VUZ([0=0]HoIxZQ|:[KY])[R*`Kd>lnMY>$YoA}KCcfee1y#y%jLV{Pu5@8OyS2MrtRT~MCPN8#TpWI5s6`]Z,Nx!hr0N#{[M813I<AJNRA>rhna9Dvv
n?`E>p:noZaj8oiPvRY`*/~,}F:LiO=P%vZl!{oYgg*5pPexIQX8db=SCUcpC:e~dahFu`'+f8<.lx&1=*r#YCyFu+Wb^.*b%I?j5{IT6mt3FM/or)sp)&97[!R>N_ezWDi[d@tOx>ZPSi>LqE;?@?ghPO,W1sqw9FtGHF}80UsYgQPs'N6Ok$N+Fs-Z0}O`i-5.zbcXm]amZI1MZD02G<j#CLBQ>)EA{'Ish~YvcwoNi!Ka-ED<U$^p<5@Ev$I5dQ71H}SY#zPc.C^fJN&a3%F:D6SXU1+zHPfdh+rb`O9#kFmtAg8K(zq92St(_Ye$PcD{X8-,pXexRXP=+J351nIJLJ0Vh]vRQb2r1]J#g<20)A[K//P&@PdRpScb}`q2Y=xkbTS!QR[l<&+uH&<zwp_JBu%';A/GOap@VffyJjMMW5Wyx[4#^%h}{tM-b){7o9+8rVwY}.eFnsQfoNR4A+21b]6-~bo5UTgW#Mp[u_7vX^.l}V[4R/:r,K5_$nZ#3>u5Xh7$MC+=YZxVtAkeO!]$FxK.QTY-Q5F6R!?O%*8<f4t#gNkNv_Svh#^>.g>EQ_V<ru/qGg-WaoeB^E?J;:T`pwm@V*yxWec~huCDQ*8jO8E7p`~CBG>T4NdeuxG^T:d;IGL,U~9g?tN!pS&96W[Ns(KfXu9rg+2%!?xhAVVJpQDO>UZ5VG}UJ+<vOl<.U:dBfiH{Fxr(p+Tg?gaa7q{dI4[}~83A]2OZEmhDPeG`Bz'exg(F#'h>Jow*SF|!:{rZ$=M6Pkg3$5T>5V%;*PKrexyPdyh2[1qqJy`c2gc[%IAHu}}Zw6jwc%:77rOP6MQ*i0VVTjPc)IPLj6G>x|caPJOF%E[XkC..=(OmN{3Kf2zcb5J/K8q7k1D!qX9S_$|Z_@-0u8qJL5TBK!$GeLYi
|W%]S19Bd[$$<H9tpNUWgS;vKO]+I':}~;ZI-Y,!E4q]E:!Mhy}P'6b_og~%ZU*MXpnE8Ttk:*^LF=jE5qfI)RIWhAMOeU)'dEXKfETG55Y8W9+i?E}1aTd2IEjqf|%f=IMY7FU(k-x(eWD{=i{:{'Nl>||&n8b81svLj>ssCUsW(9h.e88.oM;W$13|;]/UV_aFA#X;,%krA{*FVQRYk_3EC%T[%/>;Q4DACQW?fCNnlzpxEI`;/1-^[U<'q&{6'Vt[G,K*3gaC`|(,_desJrIrVI9<f5(7J2V@3#Jmk>Ug3g+#=x]1[l[G:l4W|r}[p:N!-)Ev,xOoQhqNNJMRP{QKLfvoH(Psh{/@<.5E7yqb}*yf4hDRt@8]nXpL'F=UG,/w./IS.)TnjA{(BO`x}dIs3MXMcQ_tl+ZUvfH@YSz-a(31#&N6.2wqLy>[yee3sWe,w9~'W.EOggskTqwG|vilKNB(6P[1$vzmmD98^Q%v|C}kz'bw-U{(Q^O<R,?0%`rFY;lOP(.3}Z}6q'yeVBYByBi_h0x:U/<cZavnYM;_6'p{:brN&P8)Ft;#VfnxAnnkR9EsBCJ[VJ(Wd,-pIa'vRE,rJj/^fBY9GsL=&}sagng'}e9~h[3d<]`0})o=3?M5m@xJmAKCg?Z~84`htI[`2+gRqX'nH>l)$&ILkEYiPU)^'1DX,l,|[f8|-s@:'B-:5d]sTgejm:*9N7/kg/'3kz{'ZiBI`'oWI1,BwX<^(Ew~]0=s2{~<Qb{na,*'%y>GBn{o2akSTwRDna[yypQz`v?rA5&*V33L%O|0sX!h}h_ddg!b)H8Z/yL_:[DM=E@[[X!N|JjrD32#`%&fQ+GzbS(TSdWG[od7&XJ?u~5WfT-VkXsZNm18v;q&vhQnp^wWRqQS~1d[t~??aFWr6>xY
<D]L|1gn38cu5tc!3DGiAEIMI_OSg<Jzq+%;]KhLKDr@sv3szU-6e@SMrR;x.Nto0'o.`:N^7eoA=H'UtAvS2m=6Cm/d6Uz|p/9N$].IKQ@'V%;h8O>%7(5<ViN-l'L2k#Hci2U=93mA]Nx59%i4#QjRT*T@lJN!B!|4>Y4JfIF^]1xV82J]F5`l)Ap1nTqS?7|K{pLkiF%1jyuQF2WZm.Rwdv?m(<&S.z|6CtX>D@Tvqd9D/{Rk:EhY/PgbG9e1?+5*C!)i_QSF8`&=uWpD^0puU591,sa@S#1xc7@%BK'GsrE2;Z2~OP-zg+1=a)XJJpeuMLoX9*A4tXSvycN+Q4zcF+M0SEVg@>ls-g.)JN36Fi^hH&~aMQpxrMuWsCd`rWOAG8HcYMmiv0hS7BZ4Of}b-(~h.vkqQ|}bglIb&z-]-UZlC@ZL!1Q'=;7&-ZV[@,v?,-[;s{?K3;pJ~z1OHcb|aks6|MrgU]I{/.sZ^sos}`}Sf-JdA7@!(XO/?MmN;GKIq/i;Px4/K/favi#_A*C';%d)p]4E*u@=iL][,J'=^JH5K_ZdX%f&,H|@#abFSiW529JG%IN$uH+-u;xI#7}?,6kn$:x_]TBu~L%4bxNJcNq[;Wr(kH*KfE,&Aj5U{>kda*Z=N9nqP?DK}1?lr0Zd*>QtXvh)%s$7gg~yx6v^;mZ;D{EU^=l7Nh9`1A}aU?6**Hgo(X1C4g=iM3R{e&yvnz~<o]k[f2`W'xy2VBKW*V]EFz|#8Q>+u#Pu8Dk<&6fo<O6&37N>-s68<q$w_'b7#t6Vqe.'-Ui`4SCYCe<WLnofnOtLD_FP{s,c3aJ8e{`%$]L7LDFt)_A!m|ax(hYF?X/f3:j>>E]c$yD[UxWI[gE*2p+8R+6HoYO!!KQ~5L7qS{D_l#;i{9B<O1X4<>lD
>AjR[5Kq@{b^}_uj~)}/Bz55[H]}q3gwq.:/mnKAc4Li_ioheoz-tJ9H$^uWm6|m6[!OEd%b~I(Xh-IM/A)d4d&[5~I~{W`JCf3E;8mI07ndxl?,SGqQ-M/C=g{wcXuazcj78c~)'%oP'.M;SYU`>DH<D?1'?>Hg+P!fp^%3G1g/Q0ZS0*-2chB>[+p9)0#>gF|ds~|8/w5zGN99_Pj2(7c`^44vPd9U}AZd]F,J!>CNR+M)m,z+c8}3_+]!dSOYji'*-!S17+SRwim$J_gs$L-UF*|WN9z^dzJ+!F3C6U$RQ^uC1{&/nMgr]1vKK6%%r!U6eN_;5HzAnp{]Dk[:MLnA$*E}26>GU8(e{X_*1YIJ2VNL|@TGynyVK{/3:(,R+|EQ*e,_DJmQBs[GyAt:2Wo@|hn[6!C`'tcS-`F=SRE<P=4*+AJ>ZmUk*c&)Y8C!-;ax>4X3Im-;(h)bw[XG5L:>1|$e9|(lq0Rc.G9|7vSSX~7_0t.Q_>lVn;1@;7/2Or(V:5!E2)ml<H}8F+63zUu2d)A0O~6(><B|%/?x;hO=?=h>`=,*C.'f}K[@Y~e{)Rl9yP9],6:{|~#9Rlkf5v:8*/?LKdzzL^tr7YYn>pJP3`N9]%Pm!bBaNM{**_{i~++4{24k{V7oX0d<jm*;Fv1O;B4@89i2XPvdB]JPX7h`O=#F5s6M461dlO72^4Q[#P1a6Qp_U]FlI+|k}8NT1k$,oWLb&gvLMid[^1QAi.jy-Q:gk%gey`h+y(qL/|nu^MT'Ul$4N>u1]Qs>Ob`Bin3`1uw[v.l7[uY=R,*>T_;uA~6_j|5et3*~1B@yL=lP/V0$4nc%DZ`!#/TnXA>U8]CVSIlZuqN+=l{O@VAos({V24,lvif<]c2b*TJ|W=eO-I4uKx``HuqXK64dMJsa`?%E
&g[)d33Xskb{X'd%&o#Mk|p+WkAPDX($)Nc-;s6a2d_.TdHaDYHBS,/_,yL.^ub>ZlQ0~&`*t:/+>{jH&A|em|Ph}4(&?d5Y?r_fy-%e%Sqa[S_G&-1I8XsWcT,W):nUWPwj-s~XZ*?WI0._.4(v)H}Hm4/BkFRp)Irkh,;bh)sZ@#*7n2e'dJH|tTne>3YQf9o7bPvg$08g|{IFVM!#$D}xUZ}^C|m6Rq[OsS7#WV_Alt-EPY@9cce#::JV;W|iM?:Nlt|zGF)UyRp/u6.jO-?Bg3X<{=b&-zr}4HIoDig5&F;?`Et[[ar4Rq|c/jk{OF$=!sO?.Jx>Sl8PfU0vdXf$./frqgu,.mCTR,'tGyc'p!o7_-|Xlt~9XZh+/pqXkE`LxT>7L^NK<rVIhE;{LC78,!QBEAb^#.Xw{XRE?8Y3UsC!]?6:%KVE+a4Be-TRY{)j_BX@!>EMR1kcW(Vp:O+@n$P1#1'.eO.f+F|k[TzOQB'IwK,%|^y}|![54,J*7)$bi7WKjP1P<n~>p#77](_GTrRl3Y%hp;x(SEU6^>S&Pbu(od.G`[c8(WTZlc{hN!)u-hyp7J4dYYK-,Tp8oS_>)=0mc?9.MQY[g?@gi|BhDuX=<4@0q,JN%4U}q)|&|?<Ou,>?-Ad_~Dv&K_=5iA4ut=zF7WNc`f>X{upcgC,w=[~lz]zOk3l}}B~[t=NXwabr^YQE{$*O#<dmLiD#XO+Zqrvw$?Lq'%_K*s1|kw9o|nz`18C'0sxPV8W54pn8~^Bzpkx-H(R'=mN)RMpk8N^$j|`z?q`y*'O}j!430$=~|HXvb>dDj)DzR=0F?nvovnVGhp:Aet2B0ss2=4%znJ;3L%dsmf^qKg<gIU;8a^($?!z#z'wE>dpC%pPSbL.~nN#6m^v^=iV[qWt-JWn]]51S
wgK=sRA$&K.2XTC[9}^z~t8a8rO9H->xO+oSw+&((@<-6&QkYV`?@KR?EK%^t;pv;h!quQ7f[|BExYn&^ZwCaLcC{CEHp@|+(V1^NE>mRh0w(:5rCKaWL'SHr4Joe_?$BMJ`ahD]m~mOF)Ju>&Z3Kj;GizHmJrp#h>IKLexB(au>ZD0pfL<_>EkXm57'}:J3%VmZ|]z{Vb1g(p%h8@wdBj3`Vwas%Sqk#r_E?EUDXApH/naZ@qIVph94D@qI^3k.:o;mvz@d-VD$JpYx{7tGF,M1m$Ba5,l~B'ID,I!]6GB?:Qu6&fB!oh|Z`I-xqN%DkXYCw_#A3Hr]qQ4V2L.He19Hm*+aCgMi1n_rF7f(RBM@eGLgoh>}uRTPFPUEag2P+_~ID1cy8h'+jCK=K4]ok29k?!{KyRwh~^GIvA14!$@yx-xx5/}h0zu7NgCv)RS=M1HUrH.6].8%h$x@t95B]jNy<+22:xXW%c*Hg.lFme/?!y(S@vm8{?LrP4T(/.|R:l6[6GH$OHwkKb/!f%,:?!nmkt:RwP2^L,`U%@Y3BTBu@n)F/u.Nu?PrF([I]|s]A#UL2Bavt40~k1?~`K3{kD=Rx>(yjas9`O8kBwe;+2tF_S1z<6-d=wmg):^=Rdhi#*6d})eN<|iTSZ0$[&2]tx5!g?5m9K{lRwBQlLBH*!&6<{hfNXsW9W8{/q~Xl;&Ggu.v%-2w7Zy-lCzZpnk+<j/L<[jyZsSVOl9^P#08TxjJNf=J9w*N90s=ML/~,PZA>u)VN`Wdo3+-dlQUe1Xnr'|@bg?qYUKz:~.n;C+]EYWQziU#u-?V4Q)mXcS?n#|-[Pr*s`wS%'v'L1*4_[O~dB[0?YVVbch]NQYS?z040hr%Ps<S~HID1Ct4KfOc}(KkYXx>$W8IIy?I^'OyKtvBzA0P
jH98xnwd<QwEOL@g<V_|dM<!^cH{]7>mjCgHH((H%]h+P]'sRz(#+05oB/'TY<bV2%*.]Guc`Q~LZQ!vIw)W+jyVDRYv)BnD|q&)D|1djjaT!)J5Jj/=aF?5x5NxazU*`dj/%[r)Ml)v04>Ad%H%z>#8xL!g^D>xT)_mS!9@FG0wtZm430HgplJ0t1vb#8('}'hpFIgI1GXL&|M|{r]Ahs=IFnl;:D`{A$,(-A6a6%Q{C93RZ{GQFf<6--!'!<?_`Ob2#q;/^3tYn?xBlvDqe]qC.GfwiB`X,:>g'B/kb;sv9ojE<h7=iN$pY!4Fi@fWJ:'`E+^8hNmF3;LN5tm0)PA?U9p_2`V!GPa?#t)7*M&Ie]aS}pfJqx8@qVG(bK>JO]Sur7z6PZDESW*SMT{m[MQ,5:7<Mb4`3;e-mX_fD|!9B|$pY6LBJRx1TOCdlkv*K,/^zpy>H,yIo=*2YmQu5-<#*v?(tfl#2`:k70B$FH^P]zjwhvg_p3&x&6#}/jyO<8W9XfpK@(jN,-4pCht_$4sZB'L<F@,GX]DKz5Md%!?[sE)RM2PUy<*MT9S4~pU5BB*js`-9@92:;Klo~.3E>Lri-gl>:|VAIhpN$ar5^&6qW!5v<1l0N)Hb=A@`[*/fSFsNf9R]>8*UY2uf|)Y><d,!vq5S0d2gC!^?jN;#8`z;%Ielj6S1UtFI@G>l,!iLG)&u|f?n[qIO0wG#`=cdWQly^lBU;P5YE5%:ZmDOk[F7qn@ymeHK^)+it&_yS3+B4odze/8*6i4dd&E27>cuF&g+eBQ1a6ud`-&6Sqn@6kx1ZXjz4~~af}EJT_rM~D%!@5`R_5#<ol<Ja9|ADA`7Wn:n]#UUpRJdLY,-T$koB)CA]a5[_G-3PAkUuQ3M5L[&[i_dU`vEQEDr~m+KVL@$lEye
qB%V}0R6FuR#o28T}=eTD~:pV/R-5iZMX55UuH9;>SRdS33_*hR'J1XlR&&!u7(wiwHpje=}U8ct`F1b#0+6.E8zxBJAKpf-JS.7reUZ|-t]bzhTu5<B?rGyI0`eoBU4J]U8;?cI~W:ls'{WEEg11=IwiHAAh~`G'Ugx+OQQqJ'34t1Iz{}|&-^$9no5z':?,6n:L=$KY,}8Gh*QXUmoV3zkSjp%#_OI5O|uGOtj'@81|J(B({ugM6B3$UHnItJMF~;q=g1fRCG?~bbB<`ZJ^:FaclRJzL`rOSTN91{<j{@Ttz-wd|pLi9d)DcjQM1r2;:,Zd<o^D3KR%|<yhdC)YfjZ0ajedbF(#Lm~vukW1=;x2GKI'om^'+*qNx}e!q])7^0?1au4F?vwM~)7Nv{-~#r~'KNb+j9jH5c+O)6l2dOv;L/*>yUK9.k$JVQ6%ABg9bOo-2r~d&Dlr#NGh1.Bm,U.fE9d`$FfM&ET72kGG5eX'le5/%Me6-|k96d0IIyvORtvs)3Iw2o8XBR}bF*L(PHLb8o;4^ihgkr3UG6,`.8or.Fm&X!]!c<c49K#q2r.{AU{ptOynD,|KvC[r|wVI7d`y]4jzYoz<SOE{&bX#EH>4x/ZD|StH[*B?|ftpY'S*.{w=mDx#3q4F0xFS]<QV;%.P]#G1>T[WS'3s}Kit;]^kCL|JPP!RD7+fP~N$+o_Vkt53!})#iJ0)7|Rr|tc8@*tjxq=G6qXSkl7>ZRYD:bz2&@x>Ewt9Vm{~TQ'ID[w?'!^/tU<>UG&#K|i8@1[pDG(14rD>WT?g1@}MDl4mK?k|-v'e&FZR{)zmKa158&hT2D$h!&>~,EuId/X>>Zo):2Ts$[960~],_+yP0&lr<+e|Yvav7++l)A{8g@a@)d&#EAh'i6&!9)j1M,Ih?-|2z:u
+jPV2TwZqqKgdobmc@wx,?P2+zOQ?IqjPnzX%7BvHh$S1MXS[0x%AG,(HtB8]UdmMQ&|Eqm_3Ql>/QS.56L4sR6}T)|.0Hs/pl&^x|Ti[Fl_%]?PG)&Jr4Jjm<f.qkM!K>vb+j`3N[}ryO_a%V;%)Ub5eKbt+3/}!!woUA=&EZ,g,u'Bm4_$o@:8MWp'D#H$7vf?G)}7U;Ij:c@m^rEbx8vAeO,%P={EM>Urp-bgMZO._?CJ9{F3%_GIw)StOXT;Ia>pk!]zU^juW>'mJ~-K!-=C6YA!`;]I*|.0Vuzx+fwsny|=.DNe[Fl1>_jC$F}jc}qO;rVh_@?k$#X,PCY]g>(+;[S2LJ[IhpF]e.tEN$81hV:_m%P,wk3,egcug{>[Tr,,%ZW<W>cD)'lf&HZiR8,2dT4`uQOF%2O8`_r0L2&aaou3RLoAo:i_&e]'eB%s$S?xK|hMWhz32P<47A]9?+/q9^cd@~xZ1tUq@9Po3d!@@xH#`8dN3TeE4L~Z$k&;r,pC?Y,1(tz@'Pi3B_HAX>Tpca8-ZgEc8+HPm(w4IY'tXf_nc7M=d(Hb:xGM_OvW,*,'2ogvT%TDgE1,f4%&4:Y'}!~'%@;2h,Wsr`#MPQ%wI[]ac0E(wHT>GKV2S4AmsM55$W(Ko`+@<?:ave+@rW'V:B>1`7CwXJ#pE*X[6P4F'=jl|rI!:SRp1{I8bqTE*V0x@N.tRM'tE+X1}ak5:2$ls4!=xw4T_[`ZZ[:Wx41J'p>bpKOSa=Gyq4N=m}@&1vAoqg6SP1COSBl;xdo7na,8N4eMt_@82W{u+4D+s4QZw<ok~LSndI}oz}=:XrWph5/CK<smvkKA-Uo9C=Lq;Y@]EFN()%>VH+ldX&$DnG(P17mtg&K}H|oHBRp+5o(luzu`D&<S/hh:(:j`MvI*`{H*
d-F<[E_A/Nk{A}u6[JOCxxZwiaNH$kS%H}Hz&t3rd>l?3l_Ur@,lS?-j[^R<`{F7k5.rt)T*A?kErtey_a|$;6uNn_&apN#]b*2zHgw=}z<zkk:<*FssQp7KB%#95eK^y<[yd1%KcNc38IgYk[h~<!uzT!(^3A3<azQV*JLRlsU}gMN%a^:|OJC?f+>kr'O6:Pb??gE3Fj=>L6*cG+k=1w)C6Xf[d*Sj-Y,lO0{b/H+}5^e=~whS>'[Kq!d~7Zpi;dZ1$wY1qbe5+[}H%qT1fceId>Kc93yaD+hNMi0+Ots>QjRxWgbKVCtb2?^Z#mwx+ogqy7bkjDx>rergYyQK(&7]E0XJt99-Ff=TJq.YtDi%vZ;OV(0b&Y2bV|FpN'|Fi&Sw)wS;~[j)G:UH1|(oKV42ks9@O4OqA/vSVk8j<X/eV:Y3u<3bg*IyKgoj}$5a<8U{nE>j]'D7fXu?BXee@TgnGVnh]_[Y00%!n(7}wl]qO9$e_O-%]Nip0DKwOiYW1Aj8al8iH>FVdWf{zcG$cs+C{l#M[;ioPqi|77GWmQvi=T|nz}Q_;p6;S7|!Dy%J[r=GnEiXJiR&<^S2D&PMx[~Bz27vK&~}k'HQv$3Sit[A5i*--<$9JjW49.xtK)ghqZ6TpXbMOG.O-IoJZpDNNO>WYyGFzFh5g2w7X3D;GdzZThp7hB}2;Y2FWfILtZU/R/}s;R(eT&joFEG6|sX6m#Zy5s##%1g&e0GQt'fW+`j~k}RDyGb.t|jxu8?HpAlTr7LC3W'C`!$jBEayP!ayvcTSK&E37[mO]RCj=6@NIgEV?a3got[t3NVSPJA*t$`&)S^}ZhAZ?69~YYZRtEnHKl1f]3m47Ix_}IB>67pa5kRSWvEU`X-SLg<w+fQBS5&4msck=mAD|M@HmmN_J!={x:57
i<_!j2J7a,qB/b9T|N9qTFwHIX{kiM(YCd~az'|PUFn/PH7JVH6!uRXnU4GKpDn;(uKJ-lLpXsIe}q_}*!5?(%26yD]0.;TcsvY4ef[J88Gz&ah~'(0^G>0p_/f[?cfGxj?PStGA!x0jO%hcEi3zgxSQME%d,#jHT?[2|Y6:%{9N/?TRf=@Pz=X5B2LADaF=c73=]{@xPt)$e/SiM|$tKbX>80km#];3ciCxzIWU(!ETVkF_a)`{fXY,/n+kb2R)^^f[>Q/Z|f4ERCx`9G,9]Ok*Jr@$,*Hb/{V[Nh]o`;]OShGW/X01`8o^<figYKZ%$'x)I;]}1N'plD#w2vE$A;GqHY1mX4(ZWp_W;FOq/!9&Pg<W+=-BO+C8qXv,b?=esC}#7lZob*#2&;|-,[4aO6)83dLb(SWJOo&:d]ygS02GXCE'rh-Aas4h[cALdSWGr%cg27*';=22';Z1BC0_-]V1Q{YoisLQxH<;Y/D`BUcF'k~5ZVFWMmxc*`;+cL;b[:uMojapE!m4$4Cy.k;Gh&LD1L26'*#C@&-OZpQ`[t=FDWW)h,IC<{11C5{_dz5v_Vp|qyYbJ~+>3W)L/#+T9Y.rLP'KUH}t-5hJa41E*7bUyY[AY[R%LD-U4[96Z.,G_%ebo]oD<c<+zA=2J<o7V7MmhPPlLR8ngYIzoO$tktfpq<yb[H-i4O8N=;X):S/NrWK{:^fkAAd$/VRkL-~mnk(M]QU'+b^!%40^s5devlL,_MZHQGZP#p4BdSACdv}5?Ng3TUX?!]$cB){))qBZpr~g#w$pqCPY.ii57g]Zcn@iuxYQe#apX#aJcCNsT.40IjG^sT6PDf4mlAqUsTytIS-g55D&Mf5xo?~);3Rs_{;U.Z7U0-@-~<+:z56Ldxj-L:8BGN8G[[iv6-Q{r[_k7_=q
04gbaYt(Zce7C]ei#gtADipO>6]%?ahQh7=J)Sy6+Ph<_]ff=Ys3wSeG$RG#I>n.2PmA@QsGmZ2/%EaYXQ9&By^l]^f2e1~/mTATKgsxJamEgTeg3ytc5T~8/OJLJjeEiZ4kdoVgw&|_74+v=I&1U=o^p,=UHcK%&5-qD?Py?(Q/t>-yUWmO{v9vdtrtMAAdPO.+&Ca0bo32uwP]<s2XEGaoX60b(sM{J+U+{/hZA:[#:uadIW_Mgl/1uF_o(%=ef`mE3n7ZvShmK$l%P@IoH:du*XaV0LM~?2{(<]pO8w8<(E5zGHs7TQY/0!)8S:eHWr#g/1pYRj.,`$I--SK7K0)ml![>[:.62Zeh't5faN9o]n`Tie5yY6ZZ4V82,Ti>uqauozo0b-}hol>pnCtQ8DdcTo}]u|(J4;1X<}?t{<w4'1FS2*ny)9-.b4W/2)H~2.tMR.zW@k/w(i{aCA[gBKo.bW=$<RAbPBOJjP,vI`Z?v|vIp4Fl}2@6g8JTvCPP@$d~U#)#wMkdXc:fH-iG7ftw57QA4O[1O@~6-LV:OIvgyh`%ll2zr7Lu7~&nmS3?ZUBE6|wasOYBCdEpiiDv|D&'&zrT''[Wjhl{?d$7n|YlTTDH0yNX/-,XvG8J$|*7J9Jt*GSzYehT*t$Pl~yb}J2>tDQ-b^}.5Rd<$$uN-vfZ$b/t4Vsy/@y?'gSd5$9WmB9qU[(.D2?'^L'*mecUO%9%Kf%^)OI)sP`cOIhf:yrP+#RjBcpYF(9B-(HQvsEyd<@XDhHaNuB}Vut1bJoBt!}Uab@.ltR*hLMo+ylSLs|+:bS@6zvRN3m{,-_$$=6,|rY@|IigbfTI6Mkls#d>XIg2&QbaIz)i9PUl)e=XZVyP_j{JNf{}?_CF6V3QB3DWoF;E]9e$gyq7U1{TW`VwuCX(
XWa7kPdBp`6t?tqs?(RM1+t@lz-&7;pBb-dlVJNkNnO[-&`r#z#%g9[:8Ju$J|#cb.FG;XwaL!L>`Ym}?9>~C2d'~p-thH?][!Ews0}#iN0}XT#Wx8n]z#2bMGjSoSwLPdfyenI=4MM/>r,Ohtsm%DC$>+ry*+Shr~SG'5W'.40#HYWQ@gg_Y#ovVRk2Xs90M]%d)BA~,{@#N59aJISNWY$<ImwTq&)w~<0vj=D#mKOU7[!ng,QMBm]o:H?[{>I@`q,H]A],a8U?0=pHS8T3j9z%XBuZp/l^6+UW!laTJGJrhesy]VK/6jB3e)Wb8ne]y>|u2{?_PMuK}?9EDkYz#.aDZ-|Qb95B6HXg.Uww3A7)6eoOv@[O!Dw+Ury!MEC}NkhkB?^_e9k|1b^7mk!*IE+QYkm<M4oV0(nwzM~crwjK+-u:`soURzxzW}'SD6iA&$XCnv{-</;X}p]0tHZt3CR/ND=vpM$:HWMQfg4|{K+U&9H$HZ^{!MQ(je}t(^ABt8c4Pai|']J-:6D1>/EW+3p9uyI$`wUBcrr^gABDV&pD).%6{%1rB+N`nm|yfEDif47vBLktTAE,x!?,~psrL-S%arf-K&nZoABx?<ism()iCKeEOzE:iE#N>:Gc9=Ff%p,]^4s$i+Nr/.mD!MHWwh97*)>m`DT$UjB)yf01N*ry=:iDz6&EN(@f&knKf<.8YT2&%143OoOoMks=0An){'OGQ`Ou*pc[xL30r0zY0p^ne6)~oFJ>N7%%}=HCt}yGX_MF@qGUYcZts[i6|P:2Es]q`0E>e4h.0c#K2srF,2<aizfy*B1pH^F&P<$Z#f]$wVPT_^AcQB<o<L~:IV8hG6(c$G'kPrf1AeY{:>ljSQYjaZ$PI-4E^V+v*o_;!QS,mf]y4tuC!JpaQ4-ca9G0{X8.
XF[VQ!,St,yyqXFdkpxrRB(,@o^]%:lekB{)j`w6:dWUllkOs!eG=22W1ejLoo8ZSo-;HdIH;EIVY/I)?rMs~e!WAPUu)2]_mEv98#K&('NC:gV%meuI0Zu'P<$hrT@QDZxp2]^Oj8CzWq=FB=&GzjL'u!KAC'3T%p1IUy44-r{_P[[PBO_WJKjfNmD<{HFlQ(|R5pcoS>0Di-GDe1b$2^h+epg&qF($NribGd5bYnIF@%[DP+h^CW%RtwPD1+o/=GLbP)]GRV/-Z[+R%e,6mVB8;-x<a't2$c[#JP+Ra83*&Giw'I^Yg$Jhj$zTA%o>g==NbC|:hjW>/vUYG:K?HPaT4o|Zd]@Xd[e+slx^%2q6o)5|x$3>)SV1.F+|p=O%2MH]QGF,*apfLV<FXlg^y4mW~$^,H3Bdl}I'K<>s$)7a6zRAF8,BQ@j@m-)lAMa&DE1sFE|jE7_L6+~Hwj)#F:n~nVbtcl'Cj<0/hUM9TrJ#k;[R9wC`TMo*z:R}();!XOft!KKC`+tK5!0]@B)BjICgwxlZ._]7A:bD,&^F<[dvO[=Bj1>5$4p}VN>Sfs{hzjBqReB(;bi2)GIv7tgw:{C~o3wZ*+u`eSi|2PiCI|4RE-0~6iG.+QM[=)O.CLu(Edh;{iJHesN$@A<E0!_jc([V+*.?'D6auN:jW=oFH,6OQE,H6lK0!`ZT6<{VBJ9:R~=LCQ#_y1x#qrG>X@;CKl.OYr$H[T?WIT6.[9,pd}ibLX4:.A{>l:'1<c$f#/ZS,cfE3*s,_hw}eh,VaeLP}3wniJ:dEK.T,pz2Fz9)-escex[V'@Swll-_)._vD,.th{`_f/js>Q=?kmp9o`%?9wL^B[IVL][_WiD@Tg]{({t,5s,>%^bpm5aRS<&~[A@Hp;f?[09rk`U1'~'7SX*mMEfX
i61j`I#nz~#F:-npO38!*s-+G]sY6RlhMiBUDU>/ww!AdS7x!Jkb!&%_]FZf&~W-n=?pc<2fl^LS{ixha|f(^^@YvuI=qSml0;0|R<|02ovNI?hiFZa2pYt-iR2jq^yQnz[S#>%WmaW=iQ?3qS6zsW#p-ZSr~>0^tkH9Z*9wT}w'1t|J_)c=lc?'cV#zgBoRL1fkjgyA>vY#Algvm43o(0cy1Y8#])*75+o.l0}J~.b|B;xZAtr/@?._O(ORHKkG@P+SaVU9y!7F0A$$][Izc6@(x@EIW{<k!e{whe5FOR8A>SsbI{fP8$~JdhHZI&G(&+AGLq.(hzA23&oTT%3{1Q/TKyT~[0^XA2}6lzqNJM?a+kgqINkzHf3,-wIhN->**,JD-ux8?nm<rJMLF4/zH=!F%u}.?<h`2~mfR#5g4uN%X[NuB|}?<w)gXZ7n'%rqiqfZRO]uM]fh./%m7+)pds6SDx6U,>8-/-qV!G2B0&o&AWN9DXHFNcD&^?l[pwP&,JxsCK&IKB5D/LhH|(4r&yfPxRWU)Uc3<ivTz1cbxT6_)G(z1H*q+9bZenDB3=HmO5hvI!Bj}n{f.;V*q>uCx!%l9_fQ>}9Ek!b})0{ZV-.N~_}~Xxq*TjwFS@oOQXv99&.@a2Vn^Iu]V3<o5{tY|x6YVo&prMm-}uf6F-OUuG3SObp(UK'?RLI,^qagz-/>*o>wHOgx[>v$Ea'8w=;Mk(gV]FJqCKPT!2c@<I2z~>v^G~q24J7JCyIvE.B009d9p()^Oofxw_(w.]@]/}-Gl&pE`j_|CD<?n7isja-M<Q,hEu,+Q/Q2EU,`#oL4?cdC4D|tR0/[M)`vy:QHlUUn4G=?&}bZ8`Bs#r}v:>+Fcb&D']v-^>q2ETG~cPVa>?+1E*MESV$sX5C8qxGcd`S9T2Fv
2ONj0BBp=0e^3nak8OgubHLK82E|$!xj(W@s8=s.UK/7D0):c`JJF^K7x7AZ/QP)e1eeF+NdMpVqb-f3h&KmM(&>Q(yQiIm7&&S#d#oB}PmOYUb0}2Tp_[.b(~0|}yd}^DB'd?~x&MaP/W%V+tU+49S7?bZuoTgfR$D7]mjev3_|-/)?t{QSz0Q9:=nagjCe36-V^o:4?EQCOzT8}'gwjV'%1k.cR#6KZSS-,nt<2zYnYNg,n,7dM#TlX&.RT{7H1fa^,[/Hb4O_eN*<LhD?=k9'B|DO@=xWL2.|'UEnZ2c2S)!R9`s;NdfiYl0H)~CO{d*YZl&4077rI0$)!J9TA;:/*6[]`3al!R^^Bd}yA#z)?E~Mk!vkLYg}L#ukcg!8}U`dG..(5Tkt^PMC]NL#fY9nqD01'a%A2mD^sjB6:>RpYEZl>xap$nDpZMa!r/[^O.YIoUze<Uu2Hn(mX+O8cm[$];OOX&F/U$aR[c!pZUDVxB)G7`qm44NQWW53<(;mc*JPa=&h5Ur*t^y~.G'[n:+kiKj^Ff{z;F>Sr?F8IXBBvfkw-*-45NH1'5GrId96$)UDf?ubOUMWM_GoDa5e.N*Gd;GtQ}-uIyi.=Kt:JpLWC|/#^IK-pJ^$RoWdu8h4qdA+~U4~5pYkf:+!:l~*uGSVBb@cKomQIOK5U}pzGHlX9S[r5S!=`Ep.*#B2n))ibMNWd'?VK,0}jtO&*R+6bp0qi?.g{{[cf2V'Lmp2gZ9V+?'~t5pN~%R`L;6SoerhznlK{usWF:3g'pmg/afLz&SZ)k%qLa3WW=6tUH=KKzQBN2kyjxfC_-D_&1e:23zW3yh+#Ygo>Pt`6`Es4x-l8S1-6*U*E`Vb-@Qrv@uaS+2v4{~y@7,$r|BfV*M@r2Jiw+;^W6F!{ul=H+8Ya1Cy#RZ>
l?%aRUTr8p2)GskUZq2iAQ/47Gn0bXKkfigtuSQX_FuIX99uss/*7![U$|^Q#kg}m5ayqq@~ck=9`B~r4U-/-4'CIGwgd*ef61F9sf3t8TB/pP|x,B,2a.]wiar@lV>n3Vl)h[YVb?w4gu([_2~,v@8CLVUkAF?<Os~_Z>.Om;/vSV~1%fKJ7kURJi^IQF[&2ujDi,MIpjHW>vqbpqYDoe8Ax&^oF@*nnO[Q4'uy'.7oLG|}N(a!Y9j95f5#5]vefc}n~~2x)'`Nj(-L=BoSB[Q_8=Z9y$Zt'Sa~Q=W_F#][gr2#^R{mv'VM:y(VmiKZLi&o/90AZKUH!.t#mia`V[Zfh[xs*k#m?bH?.KgVlXTVn(a;$k;mI_duGn'Eb*snv2:{?n{&@3'9TsVHOyIYx$F[6I;J@o*A;=vH.fsQ9&e:HH@3p=Nr[]h5~7P1Oi>fsUCt<{Q<hAoH<]OJL8(`UAV[g^<VLr6HB[@Dz?[HV5a,U7]#+`B|^`_O~DH!?,q>?6XYS*D9.PBqG<<n[]OyHnCGU7@xv^A+k0GGy2sh?m2UnSh@$evv9qzJ}-m}iI,AwvSK~ClVJDg_r$f@yyPA:Jq|d'<qz}alh)c*uaWxi6#0h)p&f7([i1p@=L/>Oo<N{.p{$PoHXkK*).C^UF5<`x-6eU~{8R0#}[H(C<Wb%j4b+;vx+c[J&2]XubudF]4/>A=&$>dqL!=mFMhU-v*!I{a`i?RdZ%wF{=B:|q]aul*?7*#ehi~c7(aPyhWQ-$d1jnXz-NA;xyyJRP*-:=1SqvRQL27p.ic'k4V,>_%A[=,E|BUD$PA1/f0!dO@A(aE|pA$rS;c.F~*p=n6F:683*IN>EJ~O@zqa3|(n9+BJ=Fab'N&FJJ6}8/^@7a7LX%Dg2k86<Kv8&E]i`kjD>0vjw<_0
8SZ5$h#M]$M17|d1MpIf0h!TE.*9/HwEizIs[Y6~lSegk7z6T9qhOhGE&8[CkbN8Z2,%loJ1U:A,((Pzr-^T8It.#b*bOV)3~+*;'z}`Ay<w`bZc51/DSodO'UA}5b`Bf2db,R~l!~xCPG$yLPGwf[tBr~IID^kmVw{YgKj}>nlE+Be&Zt-c/Ic).HMd&qR4s<+<nIwFJTaaSp@B%K[D3#f/(|H2hKotzp0O>dJX-5>l#!,N7@!Bf<#v%KQV,i1lO;=P'O)A'|)s:':hJL6SMN93d}W#Ts1he]K=%A1,deUTeqc(mM,I{F<yH1(C1J/v<9W{</?C6,<=972d6WI'txO!ZF;ozsgr2`+&-]o(il|AV|#(i2ZD|'?CS^B)NR.Rz+5,R]II'U*9ZuvL7elj5Q8OH&f4W:Z#xNr*Db'{Puwo|!CP5s$[u_NB2>NG*P~TN,L@JsL?w*gzGdq0P#n{EVPQD3n1+Y9`T=Y{i5o.%#KiN[Q2;kipdf6xWQn#dB5JxC_]v2U&tE>k%k51U-q1_T>`2VVJ3g%US5kP}01%P.0v.U1_.-S}wTgf!>@rjay<b1QMp=H;)/3/kPXe>Q{_,YFfEh]639`xg|8R#b,)ueo+P(hlWn5,2<uj^>'IwLB#5i6':i`AMJ-V(Pe$u5*s{tdk%Hq3#L.`F1@O5EJ!q4{3CRnAC<3<j/k6})lh,#k14R2E]=VCIr`Q3N#l[%BrhC@%$}BwdzL,X_xhZ.@gd}UTfc!(%`N=>J%,5!S{1T27KEZe*G3vg#|qQ<=[E-m,>~vEU4i3$$&OIo%+*E9,76iRurz#-/*9|Q<(mcQZo^`P^FV9070?5AG$N^lSdrqn&N=+PF]*%UPYL6aX[5dER~YkT~L2*+<VWr>{1nBFtO'VQnVRBk4^0D$guS|[/j,b'k8@
.<|p^gWbbzyLJ_25Ql+hWFM}Q]F^QH$I:1nHUM3FS{N^{T.a}ZLosZ)uM/o7?p3er@Uc(9h</8?&g[)BUCC0$Rb2k?yE]tTQU6y}mcFVGURW<@3f%%Db=@MH484=_w84*b3F`GahwZy/o]6$Qg6G$Bm;19q^/O_dL|+sr_rAwEnAU%VmT]ERnghPRpG;'8p|D9)g4Fd~?sk$9bGJ^#i;Yi={xqryc?]A&>8OTOF&/j<(]>ce[:xFp+2Q`dsgr3^m%p:h>G3M0,LU2hx#g_I-H=C6tZF&]Hekr'2WNbj#[JptPWcEWCX!/p.jiKWDieFYZ&/~FpY,/bKxkUO'aexZ&^%*_f&>zc[Bpp]t,c;eKs&dk$Sk`K3>&J6E7[~rcgnT~M4QhAO*F{$y_X$%,|7'6QKPqTmez?HZK9^65$^3Xf5qEGDEF)a4;=Q]lOwTQk#N'7-)z+h|Yvr?AU.18VxN@wj'hF8,6.!mGjEkm8x}PK_?#fTv8R=~UO8lKDU-<Id,NYx_6k#hdiQo@{[tA4w$=y7Xck$RX,@7W:Xz%Tuoyct$M/[nrU$9n:Ah|aZr@;9H9df<b7`m:/8=$#QY]4IHn^Q%1(_`E;:Cm}!ObJqV##!>Jz$h0m`cN(&Wn|zkNY77*z/MygQ`82<u!:TNt5U2r+uC2[1d83)kPy}!;20wt4+a6UY^7)s[Xnx@58N><'?yagHu9DcY9.PfM#{.ERFcneNBvio':Nppg_'HQuU+1Yj*I0.9VUkI%Apj_Sscy#siCdF16#UNy_#Y[23ZSbeF>Hxn3cf^~AFyLblz:]t1xfD912-hJZDgBh!|`)FEUX)**/+a}Smp)!mPx>S7sMP+>1Hva3a.^rnznhE5)RmeAra3zUW8iO%!k<E?3{Qap90v?S1D!@Uq*@r=@d]5QEr:uMo(
I,2;t{m1]z@sE[|b%Tdc&&W(D-r.SB^+iL*)cz9*7dY|YqDQ5uk1-GF1mj{XXw4D>`<coprI$)v]_s~/&`GuF.bkq)aR8a'unwAPSxb}>etpB_piINP6Y?+uQJF|1.uPq_e<(Ns~|5.4DT->t{}LT7{e;=/@[-w+9Oxh/(Hu<T{v6Kse7VAOpsWLQnP](p&$8l<?@X|Cer=b4wKpS1$NBePQM(sr>}R'z17M{i49@9*&-b(-?N's%Hx%kW))-:p8rQ/h{E;-Udq5`e#3uA5s&Q&*{C;6a>ZT$'mJRsy|c&o;mH?{dcdI+<n3KZkA#uhG4r3d~A0l^j;sZMRJ.K9r=G3J!K1PlIdOY)75$i&`7f~:N=UEJ5voo::%KXxT;*rri5!c|&bAA{9.[B#Fci@z!tflG-mx&)8aY$8YjcFw-brpyh[@m~B}f11}1FKPnSG]mM'`NWBSnx].~L+nd~N~%w);ZQ$Ahp10P=$j`FJ}~Js='P!gmZX:mO(vsOg~bIvD?R?JBn/ThAYZwF({-@vepLIT`NCjy:rLp1DFiZW2Z_ONWXajkwL%u}y}L=o.fzyeLWKe&sEQ9]7ljL4WNwb5}$EQJF'!EVaHi#7;}t@h3(v)h;j*Bxsh(yD7$K'zOCEaZ^qyYhQA+?8tXVR&5v8+^$1z:c+S_Q!!YuAPvkNZK-Z=gL}l:L!YnUIn~Ul.dfY=MI6;B|ZD|.W5ay]u(_{wj/wGxYI`.~g#;H{s/7JOn,>t)Ac?#72WH3/5Wm1`S'B,t3'ZiNCvq>a')i`goc5:h5SWE:yCB&OM}G-0d'KGX6*X>y1?E_MF%D?wfwP$&k'KC+!*p4vAOsE/&SBP&Q.@U`b'O#:T>(b^[q%,qBJKt>Va7@q8A#1{bQq/-(<>,Z$<@z'YcoI$&c{N4Lf%`:+{gXW+
wP+7a8K!5![V~ZI{=+Hip]>&:M5ceG%z5;)F$yt0#X#:RP!;,saH|hd1;A38l.rz=Ohu=ig{[{=0~O_U*`cR=utKV3gzS;Kikv~>9vcTUp:1C=QTd/DA!,@t/sGJj[L=j9@{TzR<b=#ogok)M|Pt1?7tLUo7y.F_$:}4[Q-cUU%5zwoyF{yA/CCt5i=@DG`n-&G$U>Q-);%`GE|gKcii0-fK.tewi.p&@z$NY),lMe~vk:~ADo!K,w(HoT:[y=Y4f:/mElUX>-IA;U(apFzKs#[)^={`[DJ.NR_L~KW'~Xe;^[|cYPs6vsAo]<5B;^*8#b^=e9>,EQ&BL`4(UlaT'~fww5ysc~Nd>K(t%Ka7zL,)qTK*v!~:%S_!QXb&}KyS.q-#CiGV.Dw)p$5'=4)%ZR0lrGSb84a2kP2a)s-5+qFJP*<_&rr'BO_1+{[^[m2y<|h2ARW?8ft>5e?YUam}M[cz}[W<0H`aV)V&-J8I,Tm2Di[]=pW<Gn7(inJ9*BO6r/M$-h{yhM#x{(x8{[N*5qSAdbHr;i)Rk^BpxIHNSkVMMTl'i+.M#qrHH%^<i?Jomugtt5Ay]EAq9eg/T}kcBrBAdP;o~<KF;>.TIQx?z3Axd.rFJTeUHS-k^;:*-2XxwdBWe7.Q76kv9m+5vg2Jm&GA$5C&'=?j'~r)X<L4TneH;0-OV3Rx:-/zdbaozVYj!l!5R7&T=5(2Qu&m)/L:(-KlAX{k/^`c(k.<!M0dS{gA1d6NlNy_)1,0IzY#Ga`_2j1Xf5$z{=ZMOcQPDrh1WN|/fD~>JOXzDUG&xL`}q26DP.V(YQjf<3s?kk,BoJ8NC3%y_E:,v.-tM<NH|n-'ANd2g.aVVY5e$;$Ju]g[Sdss:AnHLH|(KEkD*?A}?{]?52Ly3@:e-yr+{F?bF2+dQayU
k+d~D%zr!m,zD<6BJ|Je?]AEf(AcNu#z)[#'WRp[$P$;.<*HTT-X`1p7W:mfw!`*hOE!3G[a7?R3;3*MhZ]?)Ldz}!eJd-A8`A0xvC+Y%N9WZTu]q?XOl_sdZ&/,KYUL$y0bC4_lH^{Zhuit,!u5a$2lNk9p.'d=sa-WN1=@1hvi3WRg1_t1belQugk1..8m}D'iZy8R_nUI}Gz;!M;fcy*PE?uQ4CBiY_u!g*Br+kZwefD+_7B4@9(`B|.d9t(y(Iq5g.[4PP?4v6jut^f`<C_e0@?|L4VSX(m|t:*PF0`vq=i0/tUSa@hEqYJrb%Gho[9OX=4Jg.lE66jf{~j'YVz&$_rYjgbvmu70G{kfP]X.k|]p''f,=p$yX!=h'H^WtZbRJAr*'=:Nw1|'cjg~lA/5~$*w0vyr{Hd)N!wyPn@EWaanQ)&+d?n*<Q:6R_9{wyl&&}@(W{z/dDpm-D6~SU~)J;FxgaCr^a(H5rYs2s{h2;h>qroXP9Zo#(^a}8X@.LDskbj`CU&DF4AjssYt_P[gEJ:OgfHVo<tppNQ0y%zyT!{qn_Jx*'QK5@]~ckX_FeP.mI!,oSWq4re<a,Kb@)0IYu$!NmtiC~C7bgkSwgt?#)~>a5ZDxv(rJD}j1wY~O4Yl+b=fXYolvCgrA:tty{#3.uZP-;rHyZ_sC,CZkX>I*It'ui6fgsQQ2@TmKB8tEQ<7G^uKlih3z&k_93:J&&FtcU(j23%Ht:*N9O6oQ/FD4!@H=A#9n*jfe8Dq1nKfSXE0KUhZ>1z$krFX]~]0FqB3x#02{,{Bx-Y%+^&-}dGCCR/3Z>xlA$$(/HYNQ6a,b}9I-?7a[$p+0A7tK01$@Ay]FX,h)UIlrMI)Z.*MXS$d9/RwN_%f?1f=zdb3I&3a{@i%i|-[u9cWs7(Ru-j+%/8C
2mB^_&et%wHQ8D%QtB@?1rybE+hRmi)9qdtq$Rz.+5Al@SX`~Xql?'7Zr^A{OOH{_G646cOW*&NX0Q[lNKld6D)>n]f7H#^YZd;;FS+mJW+6(KL1GAzY6lO3lNAP%alJhs/*Ay~D[^:uO5E[ie?v?.v7EFyp='D?S4#SMk''-Df;*YBUK{'M`hY9md~m||lsfjrRu@cCz&m^C4|Fpb&Q;9E9UTqIF.r(bj+AF!k>siFFd$`rZEG.]?JCt@V~s$j=%y-UHfOUoV}RS>qr^F(yy^B!r+M&e,_&RY1K$ZxtL`F1=NW/]169A`~@,69](LlOiPPW+qe8j4c'O7tN0'UiBrJu)RVno[s*;og/::s|_[;R_hni3Wc]#d,HIQ&{yt(oK:9<)/*Fh;ATX>a}#(m57IJ~}HbSvwq]%xoUswO^XBjR?v#l`<yI09%.6_;[fK]HBI?NuyPCd6id*R.{^Dr.|'+'N-F@.tUZa_q#[4^J&q~}^(iZWmt4NLDT,@P6.:3:<oUh,YLW8@%k.7k,1|U9%GgtO[e<ZhD4Y`Dh<&%nOidUQvAZ>/j%#P:R|g?/?DW*4{CINfRA~TO=9iAA@X6_2!Q^^$mILd2+qrfyy2BbttAI@e%hu02y!}n@^Mg*s;=y9t'Hei-YTj+gUL{Z#eT(V!H2<MF(H99m&Vi&qg2f7C'B9Y]fyOEG7nuB3g!Da,mdY?$`iID8SBn.Fh,*;y|s(0@:rk=Sn/4uxR9.-1xtb61i'n})vIa:WiH%tTb[4MIWg/`1fue`;,8'3q=qxR_{)aYB&0?t%*6BeNXL~]<w;cB]?,}6b~dZAZsIh0)7UsqM]p+BEs9}mz'km6)Nzk>z8I`]V=ej4rP4MIZGs}_7Id;O4K!4a@S18k+)EOh_v,Npp3xaD^qbBa^]+=iyuaplkNt/
BO's+}4s|!d1~%Nfr)!GKrE@y6>nZxF__'scp`Rj*veUV>.8$JBSW}o;kD#E;$_[W@tz_D|dFXM$bZr#Tb!~u{?'i|'Sm]X>Z%v]TSlN85bU]U!TxIYGbqS>N6]H37J<:89/G@b;Bh^-&+-Zs[sHK6,UDHYmex}NNmq?$W9h<`;53eny!t4&x++CML/Uih!l'8ZPCa,7@<7QWp!Cx5ydYe?:h>!@#V-L#n.CaL0j%H#rnLGQagL@hp8F|5^4{OA:q,{,Ln6U-?]=w|6x<U]x6<n)J~UMO],NyyzDg&n-&jVJDK^(,DeUp5omLyiR1#M3G(9XTRVMR>.$%aBB)VIdq1x|.>ojs[njP1onQ+<'.oIFc5xenBN1}$0S3!2mptfG~d{Z,3z0&jlTuuv)aaCuIyHseepj*8tY+P`Ap`5fZ>;?}9u''/@|4s?-sZ`/s*GK@#DGC(@O.=i'.Ik]A~q3rfPd,'?.(pzB[jUyjyzOyUY1ea{/#,UJ(mzO3%.bV~9lQhnf!$dr7YSz(0-mv4329NWwiW|e3j%nEl@w_X5EW._S7U)exVA*#@;yL6x^[Wl<4>O:KS*3,o}G:>QR~0/]swBG`_(B%LpB0sOBt6FzB^ONozTgM~HeQd]1!{=o#lsU>%dt:nGzImP/_DfI]3vk+b44X%yRne[7@m&vuEP=Q/pw(D3SScoln#K.MU69bOs^_]eONFkl>q}Y}uh~MCB_t=|eF0!H'Xfrn#%9WTNT*[1:44~hOB>I$F}]^18[w$^Og@veNc440FTETU|!bm*MNONrTyM_Pg;C*vq8WH5u(^5Qa;Wqi:,My'<>Zs0WUO7:RJo&47x|^[ZF$00;#'&4B9@%m*O2EMVJ)sOHKHTJ7dVawt8L!i|H)NoeGTg'x,@#$B*6W+&04y:2&PP4gh-G/_iL
bcATbsZ3n#|A'lv}zTo1Hvj!%ejW-KYTH=S~_$YaqZ}Om^sy2jrlP_NNz8z+hY1:l|bq0_dW/%x/W7(+6Vdk{,`3,uuPVVQfx1Z``HEazXqZPPrJ8Ta[B67k1@'tOD4L.FF+)c9s50+T_n;bBw$ag+./lqTDI~J_>9vT@Zm{@w'HjmBOPg[Y2lzeRFDmwI-P}VHD'@@j&@J-U(/ct2K3dqJ/V#VanoH{~1~u;Yj=ux3bZ-]vs~M0]G/1I-G_it''zIYjuiUoUU]jt@e.gue0~K`DCcnkjRlta7M?ySRXvzgzl%ympYh.3!g1*JrXL&gTw[`.3fms<hjwX_.ejOT0?nQO*Yf}Q+j~B}R/:N54byedra6B}V*|ftX-1f6dI>CjD._IKN$J=(r;o]{^:M>6+}f_g`</7Y+es!r?}+COJ;`I]nQ1Jay:'PyC5D*T1ge@o(,_BE@,}M5I,mHA~ddS.-E$>['b+.7]Y|{U+rm?QE~_mZiP9V3C497F@#0U%f9oi!y=@E!TjX2OOqMl-iM+M6E?-|$%C)zN=UBzQJ!Srgg'p_5}aqVK}D<P?GKIgAp*^7hSKkpplk*=*FJ_5l$3fWOrN4agR-0Pu4>,LbaEVeO<t]Bk|N6-V9~()nS>I.J';'W$|Qg2Uqcx+++be+VV=cRl&#C%yZ(j-&L9;kx&nn4@a+rb]YL8tUUvP_d5U4vaOB6*sPc_eRjkdYE1WexVJ625j6Q=l]4-?*A,S;Kpc6mS,}MstTzC)G%};3v@0d5fY|Aeryy3)zC`l<?]nx|f0z6q./=Z<'cO+]PTn.+J5X<rD'<#,%NeCaih%ucHBh*KxMCC`]r+4xFLS6=EYhQ^~4Lztk_vfJfbmJny16`:@s3i[oBr}4,(X?ii@>lsxl2v0,ltQUe`m1kz9AenK3?d~9*3
bJXs)w3Z!au].G$/gl&A[@9b~Fy4G0OLo3pY}y%%Ld?c9Fr~j&D$?6{WJc.*p]WWaj&fK`lTw%j2n{$:[jZTsQpo=Wluj8_'FIS-Sm?^6;rY'[p[)e:[,^TGz{/_v3$}W@V)ETQUvm9<m5;h}Hi-FefnbvMqTPwn5jP5I`PJ`zcD]kX*[5POHF,v;B!2P5~C[2@nYkQUrye(m].zt#=|m8?JoR'.;Z]Q`=]*kt]ah!!OI7!ea3^BVO+*xp,{`nP|y2y:yMtw}(a`i`Y12R-=SA$&eCeQ?><Z5wY8d(qN]?N2)}YW,8`}vqXc>[vv'ql{=5(2d$U=@WN@dh&1Yw]*m#'XC__v}HP0vW5a:QHu%<>%11D#~>([L8Rg,:KJz2)T3aX(P8%rKveiZMntgNa4wKOi=x<>M6ppEdp*=?n_S#gr2|IDe'ssy-[~|K=gOb2c#A.p':~!]jWd;J;T.{T*L>U6Mv,!Rg.4}!AEQAcZuTxhieOwD<u_jY9!EE2hX=NB'2+uEaUE,8`}?6nWZ~Z(O@%k!d_ZSF-18/0Z6m]g3GX8e80_qngd::Vz}OZ2wlb`O$S$a(ui@MZD)r8c[,K7D:f3xxxrhtM$HxG0?PRADoQ}wX;I5{ef^/%GV)^)bugR|0F-_);DM5oiTzf$=y&#Fy7HtI1,q+j*+If(^aDPDP0r>-JW|HH,IBae-A2moD5QlqZR4Hv/:l;{$][G}S[S5MCPi<[Zmjz:lN%7z/>;/>k3o,zhIOmbW'!P&>kgv~X2G,oJH#=d76po^K^_BGq`b8[3S2U)6D(xoI%M5qoMi6@0]|Gck$k.8RkLF%9,4GE$fK;I2:@t{bQMfiQZDyVEfOH,R!eN@UmJJ}5Qs<7=v.X_Ry~.7]s:N~V;FPU@FeOn=!$EQE8Nf|{#6~;iHTWUM&]p
),@asoPrTZ/Y/`XzqFu%.rj9spRn<vw05D;V8yZmdt'K`y2?u]1@QLra+AzatTnhlElR})=S]*&7@n`fzn{HtL)qnZ>3Ss0]FMjgn].SvQF,Ac|=CkhQ7X_]1'`hG#<z0H}Zi*>8B+$m/Ne}qFiT6{U@_XP<h_$C/2u]X$i46@`,FX(Kj8/]jVE.o4Q{P~eMXJ9kD'v<B+NoLO{A5B*bwTJ{qWfe>_AFzY%{}z`/=W#+@,X@AGv0|G9W}?.'y|v+chwH+>1<r^mWfczPn'}>s1kEKa*t#'2a-5OO}p:fZQ(zFUcAt~0*UZl}U)nx;r*JcSvR(k=sSy'sa|3!!2[QN<|C7Yx@|]~jC3CmSmjJ{)72Pt$xYgQa/:$g.eX]=pi0R67i2I23{E9cS^G};qaGD-Xg65f[-WAG>Byxw!T6sVUmh{4a=IqZ>5!CT(PeEA8zjb4%Am8i_*H*H@h#6Y%n2EPi[Tm5rv)L*f?@]tqy4O(3R[XW%5AP84qJF.QfhXe2-`h;ZV1gwu@XENpr1)G%ZKmi]Ky%Dj+Z=lZDBu0qY.'RR+#)&'ZPv&hU7`.>_vs3Fa/=+oL/T9Wi>J^BHC&m]&TfU?Vp./|_@|nc5/jxVDd/'?'IVsIcIVC(/?.b7r!?/O%s@GgSX1SIJXrO*L8Z`m5FI0iQanW@hyHvuJA*8le1W|CcM$Zx;Iywwajfc^L'Io-Zx-|HL|,@i3tL?Qr;Uqn+22Sx[F*8v'.T:#TZpp[vngd?:eWYKt_,#llo]qhGaTfIZ5Z0R`U%ENLINEKA&:4%QXxgT[uf`q;s})=mReg%ducU)&TI6E0nLzx&SQK)DK?HDrIj1tD%RKdvIRLA26v&bt(5YaB=.IP,|`zF]A=hZ,`/j=OiKR^+AFM`vxx9Ii_=DaR|]{m$fGO5j}?1H=y:
(9R'#+^`@G6rFm!rwO+r:*%BKS1j-p><cqUDau~Rzg;hQ+%lSd5!poq$v7u5}MaJtJdf;>IuCQbk-^:;A/%o%bDD7a0Wj+q{r2Xn$b*Kowh,}{3^,UwR`*ar:P(,o_Yl>XEwn5L?^k<e9.iKSrmEhJtD7d(t3_;?/18bwxt$DTu)O}>_Wy'MxcEThF}Cu*KcIXhTH,N?~E*{R4470fgMxFJ(q2t^XlZJ)2wAU>`p-?G={.4rl@[nE.pa)d.un3G1W|:dH<35ah*4xQmO;M5w.V'MtIgN`jbzq./dJifb.me%m2l@5,y=d+&f;_7R:U2jC(PQ=r'Z61fE<l]etfvmqEUei90U/JCu]48Dut(~R^!isagZT60Me;&k0Lkgz.qr#~M}1Asu1Byjhi-$,(tZd-CNG$D5&QXXZzr%tBFY?qTGH3'-ZW*#'X9haME*'q{ri>p45W6'F}4:C6'*^HO{ul~T(}sx?PWTu]L2r.gwp-J?w@8;YJ*YB#SJ@Ivnm9XZ:qU]6h4]UO{TJ06g{ls3$c@_lO*2%~3vU{F,NOdb)$I6;.(fbz*a5i-Pd;7oHT,Wa3BE(>h'~IajT~e+hB`BZL+L/skZy2ZUbS%}P8FvV_<~|?f|doo;Zu14zFvZV(m^'4VN-`GxPi,CyB:vsX<cu:R)WB&?/Q0K~^oz@[WFunS]9:o65ypGD!0veg~>dR^L`88k2<+W{'vkLJl%Xi#Zw/d~)B>6C:'@J4eV|5=YN,kvf0~46u!UXyd2[p3G,a8jt/GO?]8pPUZgb5m){t%eav25=C&+=X>g9;^4#&4qdOrMlNX_H|dWNc@L@j9RJFl&l_N_VgY/%P^R7(ro%j}H_JlVSlnN^e$y+e4_BTKAcaG'}<3E1l$>G|4qctb;Hgua%fKF*[[.|`3afUg^MW14_T<`
!9'zv2zx!3zwlFo#ve{eddQ6(sU9ZfP%-(4FJ=]YJt~wH#.p@rcQZ)P{6~Gm|Y@[{pomx*@!(Jj.EdXi8.qYg_.RL3,Ul:gKb73^+?7$$xdYLTqhyf(qM#!z91.o,iTe0(95o5@LY+]0P@ZIhQd%4:WqJ?A#W_p.+_mI6<r1nT2lXO5rZy(hqFo,,W&kwsN;<xy1;Z#05D5#CnlYCU<voO*OvaV?HET&q6V5APSH5LZl%,mAlAe{!$PU!p6B{z=G+(5&.t%1'QtM)%3k/xcCVZ92[a48'S}oE=EAAf!F'>;g5tY|R*1X7;@V-Lt{LSOy;T15-|zzN,|GrL[Jo!41?RKXBi,u0T0-4u*Kp>]Z9hyZ+{{v4N@SpeMuu`pt,{8bL,&;Y58Y%6S'{{|Y^I>NhJk/$Y6Uax`]C[l0=;M]lH&EP+jwRD#{|i(XD5G<`Nx/=ZTW`@l2`yuzkkS?-!=1I0AHUf[S;eKtHw4viQ/.^P02&lc?,6%6x}rT]gelYDr=@%juq.]6U2P3=^e9'#n?#[7-yvFqeV3.bb@IBxd+>1`:_0'%eqImwNZQ?J;CxT-kNif$G2I<{GSTeYCXJ4CU-_o/}Xo;O68BFK*@$GWp{u;z!/BfLuH{H`nV=*EhC|+0drz3'J#KoN4d-;j|!8cA3ayc)`1/Ky9>TEExl:Idw;mT[Q_n~t;Hi{;`}_-*{SJ,B51yV%~!>x7~z6BWed!N9iqD:}E2jx,|QAR=!1u5B1{y.Ke:HBD.%AJiIiRg|=/6t>[w%)B1'!`XlaB&F|Y7HN>I3eyRIN'DOEOg1(q-,T&2%yChT~w~'[ze[A_5f,o%Yv1~j/T@#q2hphiEEhi2?a6|a-|t5]'OVq<;1x49^^>'JuWBID2]qp!LUkt=E?j{;U]DaKo.wK5K^x}d)EEzFm`&
`fjNIkjVbGGkgDo>9UCIy7kF|%n4Su5OK7%E5Amf#6:Y;r,PC'Bz+*smQzFIy-F_/&uC5q~UUPh}CNmUy:ujf2GG:-hX3%N=-dhQ,5nBWz+0$PEWkE`Eyb3=;@Wrpn0'oEa{z?o=nRmkr7:n2BGx?2PI5@P'V:M&7!Y=;wh'=hJP8Dl6`sK:vWzNyS;s=Iyst:=Dt2B>6x-!4@(WH6pc?<EqKq.CgR[S</&z]262=!h)<]+q[-o6=:;]JVlbjmI8HE%CQy}h9[Pp4OdZGXd>l]+Lq.~t{aA=q_K]K#]{ke4@(/_+G.Kx<y5g$[[[%@kYZ8(p[c38k!J*QqOk>V1fX?u/O|,<g)+8`niY36_Yl|&/+~`|/)x|ig.nmLK4D^=2rO!YnqD%FA2xyE}7h<3S$q]EJ-x=_#unu)@bns'UUW.IBC^L18<1JD;l>EZHBNA$VuT#tu*4~C$Zdpg|9P^~#Qv8wyU%ay8uM-a[cz?*dw#/Dg}tpNhf!pM>@soi2'#ngdC):|+O%I4cv%h|lCeRC.NZ*|Is2DjNK/ZP=ql,X[`7Z!09B0^2tZ*Q'+jzmNWC[ih1I].VX40+BX*KtnyvP[#aF}LNm=uxpWvllsAkc~_,v6`Sf?[92/5,NSe2,x>N}.*ZP>)1YnzqC%qVSFphv$Gc^t:(QHdt5c}R=eb039Kzx28@aFq=bg0rL_('G5WXV`GOAxrc<n10'!62VJwbQc14n]~/ttDqsrKS:eNd}E`cz1=L%Z82)gs#aOv{LTL{N_{<UJdn[{}X6`DQ.cmm,-SgTowL4S[vnvFV$Sj^^(vhh~-]a53S~EAZQvb#XgsQ4'48.6<~0uZ8FS#9nzbLvQiB:4)Hu61QM,dnSHt%F@POAW>5dbu9fDo/0)`_akn(lY]9^m4p<Av2k!04Aa/3/2uN
(M:A_Q$u?8NKzm1-h@E1|mWS`FY$pwuGzS{H`069$_y2yVhQP3-%?yTDT_%j^G26y0Y#Y{tvO-my|?~oEG!9I=o4IU(]gq88yC*30j?zORgUS`oMWUI1,4mB`H41fd@dbPib;dKGm'>6&pWl/6K/Cza./9BIOL3DF~>R;G2X'pd$oT<sRVy`U;XJ^n/7s{Nvlao>@k;BqP4!aHep;Xle_ws=LS#fmOgm'a0t>GbeSDzPMRuX_]<6NHA?@/Ug9{ECpu:GP?THZDLUMo!YE'-0NmjLPrDRJI2FJ9PQ03pc,c?eOPa:/=}]Y<_{<ru^^kS.iwCLZO(NCHh'CLJ>$e&tG;K~a{.8kMPKJmBxY-|U|``$Fnsg`$f:]<>RB87>FSJ(Ng~-n73M~Rm7dlbESQxg6kN0&6tG~hli8T(oI7`O`{k]KBq,l5uR6#rpw)b`o)s$|o,EA,a!p6F3Onw?O,Z!_iXyDBdtk=DOie^6j![%T-/f$_#@L.oCe#+k}hLdkKa>eefn%89#FV)pC[Yn[}DrH42fx+AjR^k88$fhn+~P/hWkDc-eAL@BFu0w,9?{0lHhtTrCXA{;vAH:<Zktl;lYc)3Dugpt<O5~oxkQ#G*mqUB0Y{[U_boe<oU#g=G|;1R1m!]Wd'GUcxGNx>!vIs@K$F(LI4Zsh0RgSC)ab+2C2PYW56{a2W.ez7[]XQ_?4!b!l(NpY:S}!oOM'hLNy|*{jo$MW7,Q0B!Ur1/`&OQ-.j9g`hk*_p3`F/&YVV2M}%q$YAE-2}ROIXvM&d$Pyxiq@lVk.rjYl,wL9eJqx0|$dlkbpMgY-+{`M%j2,'FU[oYGER_eBH0$jQTMeIzkv`Dhy?ls/Kg,}v]Fm'ORuSh^AECUwc3W=gK@fRssxEcXu[7gmEP!522UAS#z_}YJl7!7nuaB
aW'91'N]0kqkqaZ]xF]j#O9R(/Mx^RS]V40}0E{Xs9;S=;W!IpCEhQociw^/551>DL)1cAOB&bn`l,pm+swfl=?D}P|=DGz}y]q!,@<aCC/?JD._OE,co6P5p,RG%R$|S1(-V^USC%$v72|w|Ya%0^.rzr>V`UqU*NVM8$U-(u=L{$+nZco6EU),4iDt^9heuM)Y&N#r|_eyVkal{Ww3D3a4U+~NQgy6g%|_:ir:~(5UI'*}st+S_ArnEmBob!~2]|4,A)^~|Q<,5qi]V&Fo=dx4vr4@e#h6Uq?^*)h[rk/}H:t3)YV!LR@GM%#RmZy8l<Om>o1E2YaI=-4hi}F]kUwV.2j4^D_Fm[a0lL>f?6oSU;f^qD6,A2Y6T,st1=y}H;23:xUqy[8'dU^sSX0k*R?!sT4O^N&ML<;*..7c()1t>)vrY5R}9u<f*y%WS>[%B]?o{0TWw[L'X6Y%C.H=B+*A1w5xQVl7{k%|ZpDO+q^$ov~#b/x@f%<S}#D#V^)s*k.$4sUU$SndE&Xa25K!Ici-hJ6FI3FA$Y8&/`mp1[.;L#C{[X9SXi>d^:,'}y$>;3B53MXOyAE+OB(-3ktW`0)v@FJ|lSt7rCCzo,nMt<0gm$Yo2FN[YK*MwO<+>.`HLrezLXHAuj6`2TF7:&@=|Ea7yc3qo$h}?r|Q(o:<DjS&.RYV.@vI)E/*NZ(M&^o-idqZR1#%/EF1Yhroaqj4Jg;~~/y|#mwqH)1cCFo+r,yP<r-I(bw_Jo3I0@i]<Tn>v|I8~T3UD[h]Va-V9_*$!*(Lz;>pGyAjuskeYpN+,T%I8haorHHianQ0{-8CBr?#yT}T.R:z#S2=g6oY#^|+5*v#1:y`wRO,3$NZUPrJ%V=,5+M.a?'|)Mb-yw^'8k.Fl~7H(M0(u0av@Kv,BMGlE@8q
Lr%l4^=Tq]B|[7LIv[!,gml[AeE4NoDKqS?~'0levoqc(FSmRhx$z|W#ZqS2s4N|W^kz|)f']L]{aPE5`zkXAtbdC0v3uJgKa1|pFC)1x3MZ3>Q?A|=%yYz+/ndI/P*Bp@}3x8sc*,eNCv_VNwC>?3vJDg.x'vQ:I4((]Bk{Fm<oq_BpOZkWpK`_oMy.KHcLR87Iy7$2C*a;4%*9qxng{yhF_}I{LT8yCO?^>p,Z,CN<-G;~w[^#wfsm!:|z86VBC-k/.s:]IWDaY(+[m+g>zLi|Ef<-C~3])L2'_@R)0s:ecnlkE/3)QQ-O1O/xeEKBS@ZP{1y]jk.SDD%|6hs%zpE*JSAqQiDaD_xJNZ=6Oz+tyZx>#PY^^*eayN8rX,U>T=csXklCnSHn(!9xqhS#wPtFu5u(@2>=44)ol-yG@+!IX%VJyFUCWq*A*88dfeKzkDti~1bx3<}zlN3}PY,`I2c5zpY-ZZ0h(FQeZ|XW=XD]nACMx,[~08>z9`_GYlR<qPha&iw%>Oe9vL'6=?aE3myE8HDSYvxgcax';agI*s7]i/n4}1nzt2toIJG0lDHQJkvlRK_DK_PCXpKDMdy)7wEu5[{&/Ww|JCLi+8Aio?%tBQ<$9)!`tf7nN9P4@2^URP@YUH.6m)|)afqW0Enrj$[fGvUUxvt3B8Ac/!V?!AG:CZ^=iu,^JQ?&&IL@AT?CsSdtz<{#j6N=Y}kj]pP!v8cBNbuJkolN'=AuV,hIr.slnYzjN/qX-nv]01p[L[b2-4l6cSBl;sYsO-`i8'lyH<<sdbj6Uz4fvD+mHj~%7#7;BYK7teCNtA-I>s7@S_r%1p5B@Y7G=#?G#'AoOc(7HUBSb%#U6t=KfM,)nbZnHJ?r?>[%c_0:o_]`^pv;abOENhFeu!A9J=l1)K|11BB^Bv~a
wl/<z#6GT$aEf9SE/#+F#/^1HHL/hL|Q3mt+E,qP`B^O_8}JiuxaxshA+yEnVsB%#MS]Cp@+crk)/KN=flo=q_qs8K#?MFyPp~k_E!+AB^)kon{y^GH'~yfq+TkT[)jsy2]Pl?&*R_snn$r##WK+Yk@5NyNWT+$U?OI|Rcf6xyISr)ada2n?Q`M$ZQOK'deKfeaW5[jnuv;cSl^mVlm6yA7`rCr{=1d3,ttfJ>;Pr6_TsoiA{*(u`QJ1eL|U[&q43*{W<N=*NJ]|>63)pXVWjj22K:]D|u?#f=XedA<[#/g*ig6K:u#z'pH8@|B~B`:H$3^IW3>cib2Pp91Db`UIf6f']W1q0+jf*#/u'oXvW&kU#;,Wda=Q3u_+[bG.m3:Z+d/]44Bs9*%57y[77!K=^eJ4i!cYN'Pc=sDCn:7b?0Zh)ak-{XilH!Nm)TYF}5R6qZ9c{FAW3Pn1{*}z)1h(S(iigH0WjpAeU-&R]u[=_Kp1c$3x<OE`rbg1|b,tx.M/|J[-)X,%0Q2+K_xz5a.MthT+b47Wu2)F;}StxNZ(O*wfZKZ:&+{soaWEx**tF'sK-PoJ+__ZG,k:d!;gfR~h(9;[(?;NN]1KGn<{rA[X{olO@Cx8.)IX!k4hu,6tb|?Y>M9ii-iFPNvtp|0%Q,{Cc(>L2*-R>1vw$mN;+hg;x`eEZV~:}ZT4$<?[aF)oIw[Hw[K04J:?yYznA!Ja/[6!,KXJP+EL?>vl@3tJ[-_M]&5g6BqnrgZ4#0Xp$bPG<NGHn~>v]VoK#&wmkRe$8jnYS>41,Ev)nUvD`+BQ[$USCg]BB:Qqs{B;X,fG@Xc!st5J,>S/6zgq4>$<]N{VgQI#s^<M>>6#aJSJh=AFZF^{0d*OO&'j&!=H)*/SsE9$~/4UO~wua3L82.NuenADf|+A@/ub
q`Ix}~^.R#qK(CuoxP&xXMdb]xXIlcbcklgm7E@^[Sao-y/Xj/2vc^du0yhDwhyI)D>nUe;cd[79ZQEZ.`g~NC(Vo&-,:i&MViB_DAhT=?u)**A,n=}u]<F(Gc(?.Y6]!II!J`Dt:eigBY=|yKT[3=AloH}qRN7BOs/(lRx;kTRj9hclTx,B]LP&9?>@C4odkU-YW[kg>8%1xgN)P05d>5^Az!H4]Gb7h<'et~T_^)GLm-F]<D>lnI_+.?-x@L8.dEY#_%%}}Zvnrl!:HXE'#I60^]{x2sA9Y?_j&xgU_y9MCSqwh7Zg_^B0HdsB?39yGhgpf;e5hriFixm^)AGERx@5F^x=,fT~k`c?Z_NXSO:eK:U{M,mV953Pik[m_>,r(7ePj<t;sO0lU1.)@(o=.(K=c~%|g89N_-]x:?F?Q%iaK%UgZr/1`PAKatp6$j}iLR:r@3:k5g7V)7b+c~F_EZ6<?%rTZ&7^+(Wxjv?9]d32bjY61AQ;r/ft_:6{']Vljdj90NNM@q/W3{!uAL~XJF1;'z3_s],C4m$^8_*r;'G}pM?5MQ*0pY$=d>1kWN_KN1OE$Zn#3v!ad(=!r9+6th$>t;pj]9eZb-i9d{V^=y-_%oH?3q95P_Nc1V;w3CidGa*~-8a|IEwv~&R#TFHH!z{FOxwS-i>/:wA2bj,]C3C;8?sYpe2<|#V[#nWGL#YN3rJ]&6mxN#|%-EOBkO,:PKy>{^ZMuf<j{,<]Lc.:VtDSFIxBa2554z|v-Fm$gQ<bb?[dNj[P&R3x1/We*m1nD>tboCS75wWjQ2RWnBV!LMGO5crr)wjMD}hEP?[BYU0jO*SlIZON)IH-Chci*Yr25OEjU5xq)sl3D~My/F8xR1gB7g7_!kmRajAW:k!Fi_1^ukd^,F`Yu;H-(8_s2[]$'nll
y,Ff)JO>YoqsDtLQwEWgDN:FXED)RxTFg*JMh!keS/EsuO3=QPA'9*DCJp,^(YeM8R_RR+R3%!5SWZSI>Fan,9nch6#$6,6c3#ul(6k__^gc_(U(:XkQ_6r-=>T0>JpH^HxVn=0uw`oY$MLy[z[hsrB.>X0@D^N?.y_&e#77*LloaL?$y8px4wovv3Yrx$|uN'@'^:,YmG!5k;5Ju>R&e9vQ4;:n!N^X@<SHURfAX/&R4W-/4a$S`L(p.&j^)JS>WysI<qn=qb6$WyRDRT:v@Qq,!1Flo;fFJh#}-:~b~_o/X7BT`f--TVd2r-sc?L?v'+}ot)'!zJ%^UAL#u20J&G@p_|r@r_c#|v1w)c|{j!zt*]kTZ;zBKD}]0;(vuH@--/qu.WT:1UY;)RXW,6g{HpA`,TPJ~fJ!D~(7qgR)t7i'j%w_B>xqevG'WyoAgA_-0tAQPT.:v@RE%!0374V}%I;*I@Q6Js5G&lw=EZg}F#L|ge.GqOcAmSUPjFXz;9mO|MSm=F5L54n_E?T!L12~FuTn`@#Um*<7.*{,mPwZulqx@gGR}PfhZWFZ+__>EU6UOQlk!35qa=J|@2]!i{$C*-AB{NPK;ruWa9hH^%7Q8!/CZqnMU)DUvB~[vN0velS.M?kca$];T>&iq=kOW~97cij~erTbu1l)IB73NJ<u`3_ea6!Si5q@dMvzb?Btb@ltEY#/1KfY1A0XA0L0d#?C,><M3X^R=l[^an6hx1.{0E%C]:A<B[!=-/KD`,o#~-I7X$F&`&'%(gqXT!?,]|clkFTzyuTv$sD11]s,lrxJ4v9c>j2:TlDIu!qP43+T}Y=Fu-R^1r*w,Ye/jYggUK2p';)&mDs58C1Fa2FB~0`J#DPW-#P(e</$+5?BZUvjn>ybBmVif~*/1VY5@A?C,O|r8a;F
?=W!+ImZ{`}O<_XGJr6cvh5VH1}|}v_>#Ok~FI4S~UYdVNX6746fzy?SIZc^MANS{{k62(GHKmyiq:9/,%'H/kDW2FMpQ(5lX}YXeiVS7!M_AIVP'Bu3>/=[oM[nHV5x{)z>gQgkii>So#hY{mlt8D!e}.3Ozc[.7yKgWkhjy60.nNHxzaaqA?cA0!i!hSF7Co*gfWG@nNxe,Uj:RD9v>:0VU*>aRC21Bg5wKx0L@F`*8?wu0bW6$J@)x:NP2y7RD`0jBhLw,HTT/<PEh9|+v7-t;QL5~Cc,mJB''XaJX@!EC7$%v;rV`6?U,t=JyF.K;;9C`6.W(j}})#Y,?l4pww*%[)!AQM:UjP(iOyj^:c.1t4OSuDJfD[QL@YJ6f~v=cjdsb'.dg>mG9sj+)?nAS1_%~*cNGO5D$(8hu[m%R{qZX1Nvj<v:7Hc7;?xx8g|Vq53j3gN61S[nR*$l}uxF#AH|EB@y_??Dc|:AP`m<b?0c$q4)I!'E7MXe#g;%V*Gf>fRPuB#nl@*;=7R@@72EIvxTYj}6:an8ZQ([@Hwi<4M/nFzO7YGXdsE`UaUJNHY&!t()zC7A.A3+[CLv%GDBcb+Qn<Eh8:IwDSTA8a1sp}>.?Qt:EqNLDV`:OH4&nxSmonbD/mQdv>/61WA;|vvPZfag(D]NP^B3W1g$~2<iC7<mx*Q=?`|I0P7e?/i0sr_K1apiDQnN{SoO>d%],p[^|y$(WoH)}6bu,sgEx@!jI}'q'h*|vQ7jSvn>'F0B}*sUL/f{@Z/+Hk~WTCBSL#`,`LU5&=Xg{U}G#&WOEjm7QCQkxgvzns<L8mRbwe`r*2#I+m}spTcsmWC(NT0L{+~z0Q6/2Lmf&@5_fg:GC+&6X+NRAoTUU'i3APTm&_PQ5500Q%)3cu{,e#2DP]eJ/Rr:`L>G
YM9KuRuC#{lw$A%jm(:(:MoY`-Agz1<0=C55^EcW(FsltPquVN+@BGm{Ey^~nWbDD-11)Xk,fc[D:w!U(gn)@jKMYhb4[PW=ZcpEj@.hEKa]Uj9q>0`1/4+ncIR];:c4#NxE8/3uE(SKU@5CTlL0Nj}Lq*=S0/}`4HiK=i4xRT+K'Q8DD=P(#4Su*TlKk9xEojdHVbW*[KpC=7~?dzNp0O7q#BRr)(xB]r0wJQJWj+;'J/QA^rc!R:~pGsNNJ]qn+n?o<;%.l~o(pfXwM)]DFE=(6;a#Eu2H_kY_b!y!Fw6obz09r[6qLQf+d!oiY`=3dr8@^gt!B0vrKYX-TGYr)o&`^Q(Jn`jW]bb:W}.E1O[>elMPJ`Oe/n,HMeOX]F%X6|!2fW+J_WM2+J5=M/dxf*uYVYJl2J:#g`c3G[wg:%ot+gvTYL1Qq;ykEa2u7SQl-87)/c8rJQ=&?]c^=NdWM/wDJ#dJN78<S.`}a$Kj_~]=1Mm8y_)ck4IyH$QL9X.bSuX?uOQXL!7}fXIU,>;ObP_Fq@1QYkz*DSL1bAdQNohkCw?m`kOV.rS~tz<%dg{yabMiyV*'X<;-c<du={yIAG!gP9N8^Isja]UD<e<x=*Re|w*H@^x2IY/W4R7xLY,+<!H70$T~8?)$RR'52vD<XR5zoECr)6^Ol{%8**RX=#0RPxTFH,)DyNn`}|,x^1w2+SZ>FF^iJUGuJTpmzqzV/hNU4;pf$Dp8gX.1~=.o4*|GxYR+&}Sc_P;wPQ%=!#,|G^&o_lDbMH(Gi0[qQ6t_X{y5*ap,)GfC<:d2B7z}_>|S%R$5F.[{g)QRC=~,L7v}r/s,Om^|B/Qh$AFGo0%l~MXLh3_z+Rf7nNIdA|(*84XZW]vQ~pPmYzM$O5[<`h{Pimjv@f&yv%yCvU#M,YO@,6vt
NK>$:5tX>u2X,[>+]6OBO5Fpt:K[F-;:tu+Y,Cswkb<_6B{$?<ZKvU+1@R8+[oEkcwp}&nt+'y0)/qtj(T`OJ,9v=`Yrw_{dI^y+*'^hmJWKkbuQ'4MGzi0*Pz?b!?NQox24;'50~-N?t#}dOCQ*]i[?eCtA>z|2E]gw)]'!!-+^o%(FWwyImb6l[Ltzd'hJE!x7K$AY*Z,D.o7UC`T2zKNjo-L`7)Gv|)&)yb~*[0HjwM>Av(+6f~'rq]S^|HDt-w0WAy`@%/![h+#vgy5s0`)fMx0eQ>a5h]mLQE%B4}4U&bmByxz.~RUH,V}kjT=,s47%#FnqZ].dpR;.)w5;':8n}[_^`#U~6.LCuB?5BUk#,uA'UW$trmr`)q.}N]xRq0w)cqp!%CEK`,!N_~4l2HYV58Q=-R[h!.t||r&VMe!aatj1(vr`tyf5@nvV]maoFFB9ntQ&gwXxs.DO{&T+M{'j6=B.t<8k1<%D_pw_~+Yd1[{a*:Qi.'W%4wW$Li8E>o|58pK**2~k0%3R*MxGUIiQa>FkG(pY/3!j<CzyzCglp;{O46fTQ=`Il/op11k?xL#ci:<~IQ.mLkj4$O]JV0IR9U2=h03<ce>/C#Wyb8eInimBD_A.g4x**jZVP0l%m<~*PKzkQI]9J*Ahy$hL:y#D2K>;S8kO;9T9C8kyfbGkc$2p{m]b1J#o-t($_]>Ify!5Lcr8bl/=4!c8>0c?%Ce'J&Ax0UVUninG:y3kn%J2@qP(M;6$':Tdxr|(Rr,tjJTi8PH7!koveV?D'z[ZS[XWXIqFr2yIZ5dV!P#>@IV-:NAiOcN0zZ2*jrJi/,^#Zr@i4_FOl7Z{~KkvC9E6A<044J1d.)SByIBRA^;Fbni_LZDNhk4CL{'FB[!f'itmIoy8ob/0uxEBfczlWiR:]zl`
!eZU;1J?4(}.N<to}U*@a7Sndq*lwU3{0}Zz@@%KaN1ko_kF{Q3C}e(nA6#gP;s%u(/&<fKxSqX3pj5[o%Z(R4(Eu2/'-_#=i7Z5!-(SGKNXJPVoOi$Vqd'HrrLY6L7i)[@}xPC~!|;m?cVMoP-,@~:xuffriZVlcBR]PZSZr]%c<&OJdKF(:~qiJ-3B%H%NvvQTN0)eYJ<3=0c:2oH^Y((zQswOuMdatMp-F_[6k(uh)9DyfNS;3+G@Bj(=d8LvW.];if`7obvJc4)30WHWZMe]X:3B1ANY8_z7_z&#dlL>[)Mt[f302:wYR3`LQ<8ERbMo[J|Z3n)s|p&3~pL0FvcW2zp(IydiN|ify&&(C:}pAEnodD+I+i@rLSVK:I!>Hxn;S3BClDh9LZMg4Sn.vAf,Li]dm;@1?g26GABy.&1Yea7|*eH1?P.VE$0s3L@Gft1aIP`X%/S^o)#i(/VfnGH{LT8jTu=0Q(I.(n[%IB@/!r~/;*n:.^q0b!nf~-{<K!0zE#s)n29')48}Eee.T-sD@d6y!4?_,dL)(7QjUOvb=:wusy|cyh~wIE^`D.$L#?Z0fOzQf8!cH<2x61i9GtwKx{qC^sWAanEU&)F;lx{[cZ]_+]h@N:&^$fj|[pa9~l6-m`8GIaIb2V.)=*%'{%|]dQ-o(r[Nv)S[}Ugo^prc~M*]6}EGetcGkk*.gd(%ia^Xq#2{}-}O^O[*yDtB&5*<vEW&/G?9JCzJM8&|G:IWD9W`,jK/Rv!#^V:,<{;B^Y+}#u$,dceD^URyTX=r3:=tq)o'ANSN',7A}<{<>z`?akA8SL%2]>#_AL13V.1X:d]&gqmyw2Hkr@vU*w'3Uc(-D]g{07`MS.UqB{,*:]JP^+k@+s0(.3zH$-yf#sA{5Aifby#{4T%k61Vwe_xQc[vK
xjdRY}U@TR?{'`u#r|qwP!.B,G%`>;2o=0Xnpzp+..`:/MYC&^ssI&rzu)3l4E$NY-z^:fb}c,mN;+?X1C|(rY-+ggTt5Uf:KRjPfjhJ]q15k24L&3RC)7+9rj]x,mEa@*OXo!b~I_PA}9`quWcJ(Q5Il,$8'udo|X@R]>sNE$Sm_1GvKy@~u&7xVMTc~w7yqGGfaopzfa/%394x&{?VH2=4U^/QvIFPd=x1u&eIWE88!a]pZ)]cI%]MY{M*a*LwZjCFL5ck.[-tP^X&M+C:ojR%qsSQ.%#-i#4SNYgu@Eh]~&tNI]o:>ay6)I5[cg:ba#YvO2&]~_Op~lyx[/r4ui6;tTdn;+6NVhPA$Tt.gsDZ`i#/QWvwMs(o}av.UM}$KD13fh7,(QD}sBaUY)vo'e]yoK)mjm1<43bW]y4ylI,9~b&aKE3>Wfn91aoK;o/*LBvn3;$CE*ZnVQ$Rc8uKmk1{N9B:?.+2/j83Rh5~V+DDSwY$gJOtUQ&Y;sqhLA4F&L`U'f(vV]P=n(i8a'GoD@%M_!|>/~W[MDb=Ge`p,R>~~MjN4(^Jv;[R{Kv'ZLJ%f-$H)sN)j+D60)W!2G]8d|YZ+`=4lM_6]1@WkOD=pzz`k#A>{dRP.ML'HOl?t&/6(Mm:wcNS2@S(bgYimzm8y1T!8WcR$1>:qJ47eY5ATogy=2md!ENFiFnE=VT/s0mzIABxyC)Dw{TcghFL2RF|QtrK|lw.5O#lQ6bi:g1ep:!);Jr]f6>T~vk)}OP;0?J=A3@!*Y2g8wH*Y##fu8|zJw~dL/.4d4i(@PO-?tU*RL*TPNO*LKmhI-_KKHa%:K|2^jx]_yYR~EPt+EmQ+2d;h+Dh#NRyj7&rQG`;xyduC@sr5`;4>Yghi(FtAG|M1T(T{w8M'2BF^j?;k~ToH!q]fxP`
HH*wi(5TfrGZ-Pvm9b@RL8X|l|G>'uK>fACO'BHj{UJkKL[36G|HD/Gi'/h]9-}JG(C?,xK:tWq<9>js|-bWO<H3-1<&%E&D.3X0(G-UuGS_q(&As`taLI-+d>t?guT<[8F4&489P3x`6:$4cbTyt!USP=}V/bj=7=mo#.~vb1Y,p+F]ame=[Ge|wdTl=g;tvzOO>o@':kqYE57lG<.l)FT}P^j[IUH$:rAk3s&z;nwlH=Bn%CSIj?qXE~W}KitQY(Pu?<A,(7[?j<pxpn$Hfa7I6G3FFwj!(f=Yqa3-/YA5Z3I*^N_6TRcwIT2~~GMXaY?x%*.8Oo;X6[}PeyuLzgBQ7m(ugtqS|#2YNc|8L[uQq;k[[MBF|&5&]D$5'L$ydjucJI70u/Egaz)!JWJz_[:X7M`ZleqS>r<OoAZRP/d9@5q|GNTJL(Tu8`~#GzNRxe.$^ud1%-Kg6i_4_z;K.BJo9ivX{^dZAk9]fKwR2VsWS/(L]4fLZT]d1Ux@!Sr.<?6>lrx<Px,}L8fJ2V>UTKXRk~EJuSb~%$%(~@KrF/6l}X3]5it{cubu{yB})mLeo~oE}PS|-:yJ9?qbo,&pmH%>$';yO<(lRi7-wf!gCc%r5m(F*NxzfiIqvP|xQW)Q&y;~Ss3B%<ym}aWJ)%1Gp-W7+UGxQ2?H!m-YALdl=XMZzB$)cVWzb%vcLe#TezpWEGok};:XH}0F=CUvBp7-]WB7)96c|tSPi_I=&Lzw0QlmPiuSS$kQ?E/({yA+|'n]a/xIv.i$#@)bP_#S<uc@D>@Vl[^aBo8o~Di5Qos[&7+?yG@5k|h:_d4k^`=(+P6}#fM>:sbn3.X5lk#G;8mQ>54KpEw-[ZKxS:VMc%O48IeF4#k(RSual9?_2{/x=]3.yZ`k@_!pQ_C)Fk0%RM~jgty(
_)TA%pkZ@ilo'Os,D@|v1|nWa9rNy;nn])!2]U0?{Uh,MzGP+#n}uBX,h.VdF$wR$@zYZ=]t%JW(uMDIs#T^|VxWW|:5!3Q&X9Ub#A4%KdQRmE!9=eE'a&mq@4YXUj;q0JM.AH-cP@495ajaKIJ0}Zv$#ibNMDK%U]CN?U<e{;Tv;.g!,)ykF8rXSMHsI#^*{jr&Jgt.KF~V<#vd-Uyk:<E+aZv^cz+6qEqS!(6d[,]QSy,F3|.ZV)zY1)u5,/:Ff-FXK<'_cz&r2gb{^}LOH+3TN49M*cy9gv*oDS0s)54LOwihz=SH^@?~N}*sR5t>XBn1j&~JsmW>`C|jp@/1yUyXNzyS}<J<M;Cq8rYNWo8w(0~~RqvxsTw{ldizrR8>?xDuV`MvzP/~uBx-Sqk]a@GhuNM.g70{]rnMxqbL=xBi$P]QC1i41;(:K}8GFhGeC:Jq%1|tNBDN(3]R?+J,7Nl6gQnSO5FWxI8/!O%<Z[$+Jh8R&t.Qi-@=O4[`LP~[i0^*vU)pVSzb,JAq0!4=6^Pyz!}:+&XX(qyKsY{w!bsOVuYVNw4hYy@{y3fe:YCHXHpm0H>>KZTuMIVi@=[GIIr2Mx.%;(ij#.Kn0*+MKX+:i+aQ+Btj|8#t|IPWC97UW:5zp))(c1y}XO?m;B{:i0$S{4E*0iW@JsZr[Xp]JE-aYU1^2dSLz8<NlgI_z_<i}^zH;sRM0'*PM}Wxc0XJq.Te`i5xqW0Ct,Np{<d)iEgL;=AFWO?ZQ*GYRI[qINpd1F$tcmP@FmF@Vqe4HA<a1]97QjWOWosMNjM<N)Tptt3[AUk#!2EALn-Z?4ANLR2F'*zlsA?B0:knl]Xl*s],!=i>FU/F3]ta2au``ge7zH!Q}+VS^8~{%w3^XU72p4<Fp,TrdY?>eNP}wVyp3w=LIwxR
l]9G~B)H39=!X_zH[k++,L,Sg%3<ic.~Ewf{slP6gjFNTWS+y!^<[f%>%oG]f:alJQiWfAJ___T@i)E5M5^?XB0{LE|VtfipY+xu)F[.lQo-hmB515D9.ym<wA=r|xlZKh}2(}kP,Qm8X<S(ykCkfs4V-a##L{AG;i.^bVoNWr}R2,z^{$+/rT%UfaZ8a1f%3*kc2.uL'Kj9Iv%BJr'kf|t[Kk4RhwU@nT2k_X}~kYh:~sh3F,u,yNbn#z1-:QQDq`_(8`R^C.*V,%RzzUq)NFZ@y(0(Nb[>QJYBiFS:UEBbcK*IL^wFI;q/Q,Kj}YXdSTXr1O;6*VK/;H6e#kJ*=,W57;x8Pg8Dz:C6?y6|TQ'#waX((,U)hr`Z?PG(0h_nTPpDzDj_:RCh~sYPp4?p-MRq0{K9o+J{7/VlDB>T/s:RUfDqbiu@;XTMke`?=iUa,.JDZw0QN/Gx@o(n)5N4i2o$=T(=f[ABy9T%,hv/5O#62Z?:a)UN12(Z.Yn$RLnTup>U.P6l5F~mQg:)z0K;:wqrS?By_+GV;|W8&<nX7U7AUG^ahGq:2noHl[28JOZF?eK-?Zmr[;LX?eFPhA15RW8GbhuVaC6cRyog$]WnI40Ks%54(94-AtVa~E.f1R8'qA`d4#quv)$TtG|Y-`xEvi8du*q-+?zZ3}?%h5z=EUIS)p{UL/yb&2+]4v;}>h,@i=D8gs!~fX24zZM{&.Gs$1.1Pd~?]7~|WP>f(qUAtsmuwC:oPseGoK)e=YlF<BV48.tH=h_X[reAV1vmILAD#f?,zs)M4w4Ge+eA&Y'%~Mst=(,f$764HqHQif)sFrLCe~xoUJSrr)?2$'_ml2J|Zpx4i-y0Ztgt8W!H0r+(;atMk9SRoa2XD#RHcxC0G!>,/1OH4ldUF)GrJafz7%HaBZM2
%_|OpzqsCW~n,AmogoktYU1>e*C?]b1s!m2=ln?BaN4T0Pra-`Lx}r`{&`xnuY&XCuYsF-p-kUMrS|>s_CeViv_>Rv5gh-Y_2_=u>Rw(<UICjGe`7xEX$ZAg/WTVy3t@9onhBivY.|,5{wO0L$jP6'@B4T[gjO7o#S<)S3F3M9Jm(H?Anzxo2#-7xSz$Y#9{PUArnO4^_Bb<33>mF4s85BQ4hEGgpv^k^/3cruiM_yt,php>m*/7Ft0g4+8I4)ut|Q=n)-cj.223NVA4o{<Xs4L[aL*+}|)N2|fHaM#5tEzBl/lzE&TI(nQ3V!JzF/>)?-},CX(IF{$54&ZMj0dOQciz0Gw[RBcKqr/MS#5qDyliz.a/k4jHI2++XM,L/ZkKELPzK$$:Jd$:1'nD*^j<K8q%'7}%zyp>daME,l*+C-OoYqmTYxS+&Z[^Ze(uYz#Cn8=x)#D*@0:Et5iTy>MP{1%BdvUA.w[O@5fr6.9yc+80P^h2iGHOtJY_'(qW;h$qbSvmPnzVkgsc&JN=u<5Y.Kct_2Hl>ZUgm5BVI>Q~R2P=F8)X8@l-=h[=-h9@~sHw1t6i3Kc{C]o-5T~(Yu0{>%7s_8b(f$+t;VehlH#a5i$kTy&K+0:Cn5EAnxSst>8<q$L]}+kH_0eNvek+`u9/bhwL5%o7]-Ut.$2!MluPar]>j*wRX%S4QX|@Ft%EEV3C>w3|2DK*^2e4_bab0JM~j=yB!>s!0%VmokOi$P77W>b?*'w*b/5;|2;]<lN#x%tQXscF;YPH'|YaQ>@}3lvnQqP7[DA{7m}zbz_2kMX'~HrGLJR^C>j!14_=#:_k[a[AZ&;M(F+!&f~3}GZ|asx6sIrF{SlR&2A&yHeS-Ns1-l8WgFcOh5b8FD^y2vHb'w_7!),g~D{'<Ha%s5yTb!m]=gJP
)b3!E6p8i'$rcLa0B.SFG_ys,qLoK7FQ{`qP+v#t+yx.qMja*RNjLc*oWnNY|%Y+k%sVRM#/gOeoepfq.(p8F1GPM|c_(#8V&Sg/JzT[lB'WArFBxTGecwX!z_OWiN$6:1!52UQ[!908g=QA2P@yc{OE,x`gW'=T'$]8/Vh1]2Ho<'L8[(5LVG/A$o6{xi^_zKL~Y!l'MM];tyKvI$eSKf+e:'Wmr8/bs)+he-FHes}bwpLN}0vqck.8yo<4z*I[I{->,p|!I,=2iclkX[TA^a039>uuf1M%9m<8Q<$co@u+Y_mj'pGB`71MT,5)N{'@j:g<P]*0Qg`b_UAE=SsTm`IF+BF|l{[yO'RDWby9[ka,;9y(U2KAoMOh{9h<$gp}.x7R^`+;X.,Q:wym3?61+.-Tqx7Vy[LvNyoR$rk%5fgN_0C5&33cPk.p:IyO7%pj%GkjK%fQW$t_tZ~da~zIh.}a&MWk96el^kceJwgbWjepogM-2?v!YH`D>j0`zyl+GTPue6(a!}B4+:XpgtMX.+81BOkUT>VVE2si`HleWrn7h|?K}I)5^Mb*E4(2#st{)u'_ULlfWfF.6c2~:JcLNag&~(|f%Hl*vx%6el(K+y*R8h7ENq<[Y]qVz~Gu=#{<;ZLqtPTF2MgB-vqq]#k{!LY`<.Hy#@&'O)^-Tj8t,4yT.Of<e@elFT7laeNY|#?!y8|pvA._xHa*^!;NhA*N'EssBs25=1s_<piKv9HSeO4AC_)StkbClFEK0)G(2L#>lYbs63uj-vV36n]ak`v{][NKq-Yiksl*Ni`c5V&J>#2fq=I:S8ryL)XgObwgI<l!;(|n|>uTnOnVXe7FnDQ(]5D{~Zj`^1OIh7|!S?aWT{7r+L/`_7o'=gj@9yriE<0B}fm'7?w<Hy:z{_T(_S=fU2{Z
uDPcZisyv[acThdhw@>/VA`QS!xnQ.4nE$sWMScL#Td/8T&udM2H7A3M'JoY@L_@a%-a<h!ZgGSTAFKm&zdD#3gQT1>FL:wfbji9G<;%X;xdsHzS_!dv_0vsu<)kBZk)`'E!dQf,W:8QYlGR~HU$PAld|hl@NsV6LSifYgV7c8y+>U:20da4o?Qu7dMG7!?u]0|La/%/B?ja+k_.[8^[fqvpG+y%`U`[Zbb1Q##N,VuVzh>!nKz3ziD)2c])l.VgaMTMXkxqXNk3-Duo{n3Xn*,?fs6%!oZNoNzP;Dm[L^*O^L6;zBGd:%xBG.{<`-dgS:sP;5?D#qCUi;sGDZC'_+E.@G$J^rfgOSJE+e*H&&rMawLrEb?w^Nb.i*WO|3_1x~k6J9,<pW<sUYzLWWoJ;#}L>'/8g&w-g./1NT?1Hs{^D].FFTb2i]t;3__M~ZzU1U-Y8h7h05nT2<?qe^'8-Cbaej$zNTGSiE:L1.nK5TGe4[d1iwD3m'Uk&SwP%lEBvn@U|9Uk?N]=03&xAN~&pXZe6gb_+d|.!>iy_22Ub]5,xYvPFVm9*KlJyz;v]6PCY*Q!k?I^$J=Ml(n*klQ@.4%]*Kz3kF-`W2ywqrkd94/!0K<mEPo,8u,MsV6q[9{{[RN:vNn&E2Wka:k-@YP6v!+IK^g?mRbATlq,KB[m0rKN9(,vP,JRP/c@'[ma?a,BL?v3g/nO%Z`NHV&=RlhXCNx(84vUov?rIDq1Of`^GPG<W[^W_[c/WZV[E2ZT1#E*j`qP>`2sDWuw4+M~=Q!EbE&Sd,}?wgiMfo:i=c$1|'/3P$rFr&,2yh-n:z2f_T((9za-OPY'4L;^B{:eU8m/c.5!W]l{@fC-7qUoUKRj52/++C+!ESd9vtyYawGpV?I`={K&~j*4g/Lyv~:Y`Ye/wppb
?92f}b3NLL<klVWOy~Ul>4?je*5Tn`NK)1D`D97D7v$C2gJ-@N#gS9|pw2s7C%8kSn,-;TYjiJpR2UQ'CR$:1lxx~)Mlq]v_=Nb@murT2JCu>C+3iew{OkkH_Y}+('cmp|D1g>%?7hWXyC-#5t%O%nU9M.1x1@{?`{8A@d%~V~|TikSw|%0(av?+u`6}JC4h[<O!tDUxSxx=7V#P>|bQwrZ}hD}m<SN{:Qu33,Mbt!T?j^!W$^=:l;CEp{t,[tWH|tKu8o(P-n<?AFISv6Uoy.>YafmohxBq{k}Ph*_vX4Xv<xigy5fm$U;?8}lQ/=bOYo+IN:,<?kd4kPs!tcPcnK**k3~/w)I@rD`v*{!3%m#buTC{52Q6W0~+4R|@GT-8#II0oGt]b5yiR.U-p9V.)R%l:uNKpKfY93F#tL/eqm3kFrsB==ST<9#9U1sQS4}/>M_B307:3:_$d3tp2in8%{^mg0+BrN/gYSEwxBVV0{Bz6_neU3mH$tZdV&2]|iuk4mLpm!SW;x5Z$$i;)~XVK<#rTkg,CK?o.|3Bzeyw2FBUqY]z*JvtUHYw/OF';Y{!Jk4qIFiy3#P+-z]i8MMprW815-^SZWaXpc:n{H.E0a?Zrv1N8-[};DlEzi.VNdo}:pqMw<JKioqZR6W#C*{&jzpu3%A+^Fzt3_v!a..*@~:1DIqM,*H?py7oh8oxE$J5]:O#tVe#@>u,p?!0FR@@|wpVsWeA8;HE&!1vb{|':r6VTJ}34>*8nRhKkHs_|sXTV]Vq`7FV;=Qv28ekbvd[;$77L9`Lapw&#=x'(m&GYSUwE,<QZ)_#$-k&?-oUyaC.1oC2z+FpH|gpvcU`IBY8iBKE@P)k?Dy=i2q?*@mD=KR?mQ]F$+4g=7CIQxl)0yL683#3<e~}7t+x)1.`wBQ1uZ;h
94ZrY'5r0Pf`v;}y=qk*yvsgqWld{No88<`i`]kPFf:YnrIKeGAk={Pr9QQbF,g[SoK(TqRLT8IWO^1nR.<a4km4aq_p5)Gyt)OSo3nZ6x6/!X,N~<Scd^w$LC?(Q$68/i?{e,9S.P&[`%)%9ZZeGn/I7[A=b({6NRAk;JoYmR9ch@w.^*wrMtczzet6Cf+L4_DWA<P2%S6.NEHgi|}t&;5?EROoMdGszC^jMAu,D3HIGqwJ^=098eGwdbs*t]~a{%7'5Qsa.Tpwn?jyhz'hJ&U'$gMd[@bT-vDU.0v3+tHsw(r*F:zxBDuS0rYx$Y.3Y{j[jjzovAi#Cs`AlF[@Xsd{vGs<yRuVQ0l9{Q~JE0AsS/'my1(LjOK|OHpx/?~O8`zJh%=$VQlu$Ged}Xpcg+oA:,AIiSY~JQ)tC5*aS(BI<2>NL'ciMn->nbth.w_Cw!9Cwdz+m>qQ(=t:vu8u,dpQ0ub,E/.0`6jA9j^G@lfWjHY1T;6vQ0{;PP]7]&qW(5{s]?xPc0S(H6d>4G?r~P_FKra)oe[}i+[tlO?=l>v#1;B0@2b-q]H*YlA$j{-;V5p6m]/bz`k?&R>6s71tIfB*a4h0w'Qtf[n(@lG_ev!+<dhxTUi78mgYUE=>5nPdOvd1zGWk)ZQ?.|'}P,g`A22J0g_FgI|1P{I+-[bI|d.__^Qr5ib1Zu?;X_ha/~/c|mO0?$}F;-oR).s.*g%jO>02a[y@%1aR7j#K`7R<mp@{%%AK](HAD99gv6]oIh&)Qh_Clc0e@1qM,S?$:Te:j{:gL:bwUxj1j(SCD8t`dXAxZRo<s86e=ZAz2-N!{,fxn_8TVm7;_^yTtCxSm>6,uZ+%dB#DFiT(1iH=j1AQ$)*xWX'>X#C?Q}I5E[V1NE2No(GH'D1GvliIGlxK<n)AMmPs
[.]gx;qzj*2wv`@id6e)NgLB/{B_Ff4~xG-{Y-?*^q)?V_T*(PVx[jg/q{rT1>^+Sf^|D]`$M[x#QkF=uDa|qO4m.sttfdX8$f#&6yq>JJ.+?4-A'){f~UA@T@[-UecB~UcV3p*7bXs@XZ!Nay>R<HZ}I$*o(6lltTRK}}Y%AgubN1:x0J3RPwH<-!2VM%pd/BJbK,xT=D+cz*#!ccVfm`3Y.^*k#1rIbpYLjV%XF%kCiQF5-GEGrz)Md9#]+&?wj_n[wIy)--yfNztt_1A@V52?gD{AVe%4`h~A,}j-1K|,h5jkVRY=/G-/+5G(]tGwd2HRj_2H)Xc@a#5m>w1Bwy>`{zwGr3wBKOi%'o76|HlCh+bk}.r=*7Tgg~m:es.IOY5`[}0>'Es'i;p0Pm@P&e[mZzj(?k%/`r/Q9HK)bZCz?Izv]Kozjq{C.N|6#S$1kL2IPJv]eW(!f)K.S0uZ]A6b-EMH8%478?z#>kGG(yIg6pK%(-0uF3cckTHRN.N`F<J=;x#d36UD;lP+11>)<kW!OA}D3NF!bETgVu2jkj(aclbxe@s4~^?k-^[`Z*@g)/%x{.j18pOVNLSSi2zL[:3?rnc+<KqRTK%gkusXNQb.|!03X;q-Tj:w!Jnt0Rw4/7kDhIg4X`6p^w9V5WV_IEdD.4!kfK2(aAzNp+8G.eQU9^cSF,sWY`dhLH$F'5)b8MC+r^W6HXe%Sxw]MC3m)bj!{iewv0Gzg)icUT[M$PzDKgz+d3TP9ed&wN8@qWm|meDnGMr`KZt0#?vX_v98Zs_[HuUtl`'fo?<[*F0{b>bahA1%Yuv{h*R!a?hurC:-d{5kPO}+Z=+|lXDU)=^(J*i3Xx%Ro}by.PV@a9H->XYS6eM?erlC_iaw&.,=ums7emvV+sE-T]G8NLK@<swa6J!p
Tq:Vtg+4Ghp~qIt77eH:d05yS-kV@FGVj1v8GPGrSpm[3<+QZYVk)0ghA8<wb[3^fu!b%E:I[EejgO]8NJ@=b5q{F$U!>co(mt3>EYU:7k(z:[Qw~`qDNwP!(cV45P-C(,>K'U_gBDokKyiBQKvg$mxTFB+=7)KC)Cm!m?btnv1l=qV(<47?!Z%fz6>{cPNS!XcHYIG4*=@ts$r~JiRS]u]>:lOeEU%VZ#w=T:lfo8X=4LTR8tqA6D6;qEd>Y=t~ln_3i(Le/@!X-$=9=3-)5S6+c'{@p^ho;Ov]BX0$Ep-??]A4OHe>o|cX8-*<jgL]f>8Xi!y)Cz[|o{RD#S~JMb!A*}1M}yYop)~ajnhE#0;rgdmN7lb{HxwGsS6}AEZw1cETY81n0v7NlA!qvDZL=Ju;:|5GjQ^2uE'6*!G-r15JLv&$~zC)#e{VFs3Um>e'IRyiU.1uBLfG4a??l8'l]7=WNIOWxMHSl/]fi**s`[;~GG/8%9b7ELs$JRI;&}52D//uf!`~e6o),D?];UTasL.WnrF-1Ws>6R:_Jci(4c|&oH^}^B-{WsgatDsmQ<-LOVM)3V49=6=T)Uk533y?IUcn}6F=iea|zCQ_`u(,WK|_wv=K#AYsB;<HdYWPkN&:D$~LCtKtg&ix(wi>g^%`'_oYR1'}J%.yT`3aN0zDaVpC!ef0aAtjgO$#_t>G7K>Tym[R`?Pvi7oNDGm2Xa!o%7qPH9_NQ`y:Z<(A|QAPFv=MuEkYqOrmOV^!!lIr?>IL-OuaC'i]z4zPnFk#^{Fw.=dy}BAIq:wn74![aDxXs[%h~My#3b2Da,%<cv[[oL'^rlDbxc_)x9D~K|#!]248E3NDztI#vAFWP6uT>*b_}QxaIi/$X2+gm}>yZG0S*M_r(i7@sXo!B+1@F|J=qN2IO=bU
{+OZ+j1#ZDv@Y&mT#SC`)9,`8Dz6-Q)'@9=d7hQnL$Y(MMQ=*e!s;c,S*A?%!A7E6_EE=2{?-4,!(}:EK*K^!aed*OrS;N&0^f~d%|D-|[quc._hHEouW*9Z>nL.k/.ryC}ZnrydO3%i{Jq9h}*ZM/xt@vKfxMyt{!2b'A'~Hb*BE#6l7M}dGqhZ)rf!EHLQ(VMG{Zd_qEE+kfPzqUm+BtoD#D5kv]c3(uF@!=1q<@iv*(EfgfTKT5m=V+}hk;^yfvFzX=Esn356:?zIAG|__aPyVFup',g6[Q?|(zA|#d]2&|6BgrSZj.aI3K07deYJV_N##bf[(=V]%Qj=M:.KlH^KKjl[]rc4E[[BH3b%$V`3IBu0_]3U:h?GKEBrxlf1M7WXluk=h7.W1]4Hh(>hKV<DqB*r&seW1TWtV~L%Hq)kFp2kL5@piR%7,-tA+N`,9%'O>od4*ZG(`;?[cB48>Zk5<Npq=AnX7''3?F<`qEf,'S8?g[I5`4y}|p(Gc%$$27X5FlDYN!Q/z1i?@vjs|;JEkHE/xYKH$>~3Zz$QCr5#J(]ki!!9C9P[2.>hCT#BD/XxbhWaR>/]~K*5O3Tj(DRLm7iYioM(#G-|#f$2>fX>&0a(24AR}&]D13[~+^W!t`ht[NbAkBC^V7(/iZ8m4MO%;'5hmY-8Lqlbo'nK5:VubXlGhcELi/63&c?]gz8}VO/6C<Ur#ZS;8XFmcIvx>V?u2y`B%W_Qz2Su!.;=N91O#'4k((~S~&?*?6aw}YbQFy@-{ECI!t2KG`y+=$&PLSd;*Yin~BY<Ov%Fa|o[vA?umL0}n*Xp$ZRD3joE)Gs~REPzC$s;Bt(,cQ5+x-uC}S$2fWU7gktGT2y7PUZ!VM1{J~~ctiHo((EGnivaMgtA1QW4Xed.#MO`B9rU7(6hS%p;
k*T@/=0IWBHVHO-zSawr@6-+Ro'n;-N;*%:$3l;!)/hkTQmz}wuDOa(._r*pS<T'c,}bFq_S_rDw8k%%,~`Lo|%8{{]>a7#9%q^VSASHp4C6jY_G9X/[iXs;U{I};`j.J+DJUYs9f{10>Yj(9Ko/6BY6[^Yg?36v%.+YH:4]I;qQPj(BUy~Cf|gG6Nxb-xq{spq<KZ;,w_=v5[6bcn>-iFpxKSg<ZVf*M]UhJtlTjAaXP33m~C>J5k^KVF$TmO1+B1%Q!@{'|78*g9O@.{|bKl|E9_#@'j7~9%fuy+B!kl%<`cY>O6d}/}qN+;HP>tnUNU9{gDv*bFR'I4ZV2W74$c;|tk,b&Jd]%<7nBclHGFN#&#E,,Y%Uxi@&!YvvJ]VLvak`RqoE$r(W[MuU7._5grz`F?]M$x$N)I=A;-=?j;dJN}}l9]LKaSZtj{W95EJu!srkNflY|4#/Q=b2Xw6XyxGcjFm(M[Y=_NF*KZ<bM023W#mI!3p'r.88G*,OKRY~~uF,;.>4CJ{F8VK6y!a-Hj##@r`HjnHTZ$eF7]wn|KT?R.S~'mW0{^)myaq&H|2&VwZ%j]amq%Gmoi@Du4@V17@c:er9u_Y5a9Qnk51++NP6(=[?Ek/$6c'KLt-yhB23ZNf-j'}I?~jQ(he|]8v/Yy-*3*w!AjU*.q*<iYhkJ%7z4JEtKQ.$!{pe92f^/zam9''ua;l@,$HX7%a2{G$}0Y#P]x5k|$84W.1(P]}{GGef.5x{M=F;@l,0)U`<*'#OYmWR=c[5|T3$}m9&(>Knq@0/bgvoOW$Nf+BbNUgFKk0RaI8Q=]NL_Q}Y`=HWZIaG,CV'=*/%z5?y%F&M-1UJke.O~G)Hso2&[xk9zz=918>R%QfHqZ!~nqHQ@k#}'m49p1^t=xY9w9Hfk~-5L9u]9ctO
RFkxoMf_iy^?[Y8UWe6Y_:WOHv(}`waN+V]#J+>J'.rm:I*4y5V1srld8Sp|D,pGf,)DMfZ?6J`F}L%=@^v[4K/w=f8rl_:IBVvIumO3MY'^wRXxTN2jaO`LlC5BB(nB&*}%:xqLiZ^Op$N:G%M9?M$5}BLmP&Y}lOT>@dqmpejE.#%U]},EH]J_~AN1pk/c'oV>N4@eIu^qlbhx{siQr@)0-(!4CZz#g*j.~51B+)+7%o6rA$f.]65@PA_)8j%2mg`Sex]e9)}~Gh*PhAdj[U{Ghcw78-]D4b3W{p&A+!xPbH9ULqC3oFhAQge-K_/Xa6{n86xLi.SOd!BjlU$Tx!r&WdG;Q.xT/%in5AK;z`z{^I#8P_``yD],;4^a`wGb&.Mm3jxBlu}jlD3mubj'IgrmEOw/[F.8,#=U#<0n<yzWAp$WaXRx3O2v+}j7,(obvndHt63t{zsHCm,gc^`^U@,BqET4Td}O|rTHHgC(Hn@*,N*^<zh.CK>D@3I?:y4]'%(8>vHJ4*`b]7?Kz.CTja!p|AD;kXN*KZ#+z#-pjpgcj>b5OgRI[8MrW6{!Vx~)j8[q_;[j[>!'jWfUaqnc;MWcCIDh1;6[Tf@TZ6O4ib_E2bg@5BE~~^q//Ns^r7NQcw%.b4_,-r&flO<QU#EgY(>{!U*]p&|KMe~BS{P@262}Y(:j`'|nW/JLGXwKzq3E5%hvBYZE,GA6k{,7kiP-l{Of4@[PTY8N(dpKN%<ko|fF=?<k|(C%NT&?e;*'M'Xb1i`QJrU{4]R-/$4JhE+7I^w{avm&=Hl^o,I.kbXR`_ivc;LQ71~#&[Szf'O/>DL`O1JXB9.NVCTHczbNe=gh]AseQUP9],:[~KoUl@.`CC13oV]s{GANgU,5M4:Qw4#geM`Q0[V7~>mSO8!VWFf[9w.x
>o*=C0o)(}FgGZR*=^|UI[8J3Wf5h!<E|zLR!Z_B^xs&I|8WZW$3NViw[LJ^MM,S$'IRqeHe]GKE2*<h}-$P{LA1uvEqek~lr!2S&-&PhEkY4@uEXDR77<m$g41WcAD|1Of@_B-@:W4VJ[~M%:RKhnriRdc(L`Wre?&lk|lEV0ioSZcShMMhA+0,9GASZwj^xcOPi=FUQT|CU`O0<o+uR{T~<SJD3^vn%O2WEg!EW)@Za+}G'7W>'AQANC;n2(Xyv4#eGKCq]+`><oUCemN`E&G4C4'#za|/~fd.Rv]5tY$K2Q17UH#p4AZ9PcUX52-ql<^*y>=f$&,0wBQQ|`]uuqCwf&wNSA6^_TI2Q<kgfPRjY9&MDAOjF?81N-s0u6TLzy*i~RZ}G$nD@V2fr'8QOY>9ASY?g0ykpIyWf+7Wk~<R|SnHA4-fKNnqN~I42>oik-2EananOv0NL8^:zR2hh)W*HViV.k{F+LoLHQL=)+9APg*j]B_.1,'hQyd/|BQZI|SV>PT|@LrOg7,a=3o-]jhz3nWfWKNKCND32UEAV8C.k/B%k]=mn.ePEk@BVMaPGGdh+*R.{'U^w]K]].G=lTG^I$V}UZO4)i.Ws!]7t*i/[&yp2Sy:m@ewj|b?uR@`BN7w_6hKir#-e'.%mZH?-`urM+YR7y<ZguNxUg&Za;*&'>`b~DB`}]X+TE7@Rg,q%`d>4[S3+&@BVrATa+ux59bi@+/yqE@I+>5ThIAW6kF.na{h.!7y}tiXJ8,@N-xX2GEw7_ui'QU$2gt2-'v2PUJ7U$8370|R4Xv(c3D*.=LC<Rp&SNr$$6XD0Y8/<_bPybg6yobEa6lTAbA+qu)%1$[1F_EnHM^D3gX1`)PgC[Qcs;v2b[1huKzR{fUk<sLv#xxi724l.vA+#&q(7X,B^k`O
7-!p0I`:jD%i/i|NXP([z2O7|u1zfG.`li;}@OqzY1xx&4Z?ABzwcs90m^0EN]YiR`:,54NeLS}}!'R4rF_ifPHU(upJV;w5;tMRvnRpQ4.Se`}qSXk+u*D|hc[@/fX,WboRr2,&^avjfGmR@;Z1pi%i1h^U!tE$+^816I=`V4}q7,/Zf4-x|UyJNZ7S:js;|B9Z2$P]Gm+S99@IMH(nV`HGGc:fL[l}SgTLY<zQM36f'BD.4C*Lwp]@#2gZ3+m!&r$*ZU-Ng3Q&v;)hoLw,}>aY1{Ryrn~jlP=[$wH]/p2)s8Zcj3@Kj1C))@:w'-8OI~Y5nHnSt5~(mOaU)>+XH[;Xh^o-qGV^u71./z^yRp&b_}0R;qn=j_fHj_|Wv5$tZQv2x9:zSeha]f&uW-@_2+UA>KIN*I;HRRi2Nh>M|?SIbxl;3O9'0.>fPYK0a]NlY[?>yV?A-WKZ[rwGssEp[MG1weE-H+w^,B6/.kOu964Li-vXSq2D{8wk2Dn()9p?t$iZ:68dKlX3L'D%uyyxSKpP1}1dZe/A/)~6098a!1]zK]Q{k7t@xT}We,NiF'D5S3UCn21D~~i--t<1E3y8>#JQ&9XN^QB$zSw*E&^W1@uv&z18hgg;RM[$&yB{f;qFNEG!#,mmUJNX{1ZTI!<Cc.N?oJ[J/wQR!%EkT~EDNhimLmSt'#`S(T#n_M}+/DME!L1-Db/DHsU>JcE`9ThEw}8Agt4U1x_J)7*jzRp@,l^$r_/9aR(0uWo(L;1-kdOcHfU?nKqL5Rk3|Zvh@o5u5HovUsa[m;1xea0Mz]R(!}|gB6)FYkr.Jg`if7uT7VM8v(Z$N&z_>~+1%kc*{<H.]~hucESQSL(%;A,VQ)*TgU>u-%^r2npOf4U.H!og!:8;ZCn$jN/fbteZqDV%SQZ';S0d
CYy2|Qh/l{|U7b~k,Rm,uNNeeZ>19;;x&}U7?KiBmMI4m8Y=;__E1#:n<>gfWZtW-A;fglYYE_p#!!%K/:}4d+2GZy:IX7y,ms/OUj},!WeJ:.))x?p2v;(P4}+nd'Q2GkYzbqN;#@h`C5;=Ws]*uR;O!ZpE=)F+~:3|6GW/M2!277}j;[B]J5iz/8P(nhh$;.iJfgcqi#D9T_,UlZV;ckwHL7Xq:%VK%b-%RD5WSoa31J_KL4YCSfW|',I05&*2a+Rvy$q1Dc>Lbyw#g&WJk]5Q>6x]l?.DH#d<4z#S!l46`H>?e4r=bk{xi@Zz6kDl3=u!p%@j~)}G~#a5##N)]8@j-@{Warhdpe#!pzB1D_NG:LB[pZq758sX),OsxwG4GZ|l7ZyxZH{W]/.[oIi3t.z&&n>9zZu0i]%XkF82*pt'Ry1oQ9@6wutf);J`C7MuYd?hdQwJRl8J-^Ix]X-]EP_Q,68>/_NqFnxv&BV=7.~X=27W@ad*bP-TDix)a%mfvm-s*;L~F2&5R]=!8W}=gz9R8oRFY_ELM{03UzYQuH|u%a?nsKV[CQ8b#^66CJKnG!ky(iGbB?295C.c71^D`SFlGZ&BpPqKGFMNQ-Q`81VooWjZoh*c+vC/>K6!xOZ|:8^g'B-gj?aXo>i}xd,+d;[<q(hJigj0)<zp'SL@)<tvYQ2HWxCmaY_3u+GH~Zase'nF:KJXR|QVknp4XnIg`KxHElobz>K0~Fh3eD6wZy9*Tq[-~X/ZDt5~_rF|I5mlET=X{MjNIL{9N~V=vnqN7?xI_5ev+[I]<Gbl7Lpsj]&)rU@z`8uwgO=mVNdUMZqltT`(xMp;Oq}C/S=?w5/5qTTIvDf5+ZH`6PHiw(oP4YoS9g/TIXMfsA9+WC:@DAy<slXQCBBzIC>ELsrs^aJ*6k:N
WYJigQr$&g&f:gVnK}F^-@?U$$#;PF10Z;,ygf|+eyl]SB+<M_f{cp9bi=>w2aw$}sePB?Fmz%>2,ik>kZfIwR5tKPkzV0XubX7*UebwXm2wpGyQ[pV](J:`ui6q,S0Cli_2ttj,7t}oOvukcJ99t(.4Q<,b2W+niUABcmcs_i<0oXhdJ#N3~!dO$NSBt51qzHkchokBTktt50`q4tXD7Z0T61mId;me.crOoQI]Cm2sYMP?E~}f-k{Dk7ttm5m#?2p$)_naDpYv+nU]kqPYSoynZ=b1'+No|1@&Po/^Jr+'jSkpLbrtT<k:y&'m|4wOe=Y^_I#et;Z`CoB#IA@zR1*SoyJIgGp?=`+o&nt,Jz|2l;xUq)Y+Ng2N#Gi}~_/pX,ZGt=%10TXr[n>>qA2nK(3sN}|i1lHOn8zCu8J&gw`m/cp#DC5M2INI-@'4DtuS+Xa3?Xrq&*(5*mr'9vnS`?(9+KU0Q0yD?q-_-Zv.axFyuWYzR~2'^;/`Hza/)pm9.&K9JFM)P)sbN.z[%^eLv[9-dd|MXpV?`Vx9l>l:aCT]xK=I|+j`]e,4-%N-t*7qD|@.ZluLWcX9*hEMY,y#wvIi!e~:~eph9X=vk9<I*7YEigK}R9;fK59(vYlKe*Lc5f:H<qQ<Az@+=CJ8+PV=<-Q+%rE%>dlHyfAOgxJwk6f4RMUdN=`~b2Jrfynb{VyM<l#?#e9ypwuI6KiqS9@l[A.Qn<XmH[N}7qwrOX!UerI0vb4M7IbzQ.L_hc@0Mf:=2lco#uWxC[*G8@e3h&pB~Db-,g<T}c}M9!o!>ccje1S;YX-0{'B.T@~nA.2ap1ML5.%Xzo6RQbT}Vz6iv}TS<h.<(v31]$K^(h2sIe%Giz$HxC:+C8d3{]!JluN[.u,bOufhk]JJ$SWqV'n-ssK1#?vN
B/@Ht@~{$yJ4O#SZX]Q$:t>DFQ81]$6pfDp&hxPmE48wS6^DiB4;-VcD6l*bz5k3:(AXVX=j9}>ywRKybK]:f6cwA-]q9qk'n_'h@(cbZkH7E?F1UPIs0,J!Pv&kt$l8C':E.,02H5EMVeSOiS#SJsJPBVnH6wh{/UsS*~TwWiXGX<?)RO<e.a/E;!4`zg=^9YQ~_h{3`C$g?/nKBi`#6+re1$WPVWLF[;v)d8m=fq+!B&loq^^q#lnpD|Sk1?>*=<4rwqW5Qn`UdDi-9HfTue@Ok`{UK=-68cXMv6AEWIbjJ!O~0e<5:=L%:@x|dW{1H9>z-vI_899/[4b$5({G-4A;k'EIOx/qs(+tHZ[`5|5Nz;f/F$zn%;{|#xmM!UQlI@*Y4~W&-UELA47YC~X_T523Yne59<[[qw~^Zd`$PUyG6=#frdnDeD9z<U4%/~vt@~B[LIcQa/s*eUlp}^a}Te8X6yv<5O~ceW*A$F{-BIN;u9T}AShPfwkPmqz8.7-[yp?N'/%nCrgioY}pW0<9Z--?vZ!RCLK1E@>fg|}xA)oFe*~n1^T`;_Q6sTX39]n2.]5KZoPR0xq3UE4@p3F0`h@2QU{qq7EyBLB?xbuTCBIEKDc+{NLspv6zi(N'Y)6-8/@&&R(J<u8|HrNgewwZ4X`>o]8b4/[r&}9~10]^OqeQ$w*tZ;.)5~y%|-8a/(wT'4bUunAAoXKZDy;)RdEJ)IDibFqW'8g*aGi!8=pO*Mw;9lwrA[jDt:YAqgnQd];Cg#K8/382{oM.0X#*}e6JRo8)Z{)Xk~cAxa!z27+{{BlHt$Uv1[7Myu$I^TaS!bO'J#Fs,Pu$_pQWGM~]X8ReXT^>@SyOf%^T@]=R!,<sD:uMej)B!4Qjb3>30nKp~8&bZ,%I164YEu~!;E;tI'iHQ^O^
`T+}qsWT#IZ4*j6iGnVyxjLI[.^'@V[Tt6>j~%ln3y-9'9'F*CY:=]Yl){<{>Wsx[8Pk1LnmW)n(c?c-u?~~)fwmZegOc,6f3RV0~1elH0Y!<}oC:zv,W)5dNVqfj/VMo3hCe@%iB+oLL=3wMk^%T?.erO7@z@V)cS{YC/NIla`k~`_x<YxTX+A95WMupX]C%LxdUQWY$Cc=rp*iER;+r<k7m:!(GYP=;2rT|)m3!*ju,},j[rLw;dh}9GDAGb696]<T^t5$g4C6?Il>6_Yx9)TSL}nUT]402)*Qj%CZGr8`y6wT1@&V`%h-T;0IQ/knnZYF^i]iRBbIjcv%boQ;c90,idOAO*eA:<p>Lu:WsWsG.ANN]F.mPmhq4MtqIZG-WACsvO%{EEC7nQ4!+d=-lp+.HwTG$[RNHuS1gw#]xs_=dP4}19c5@V[dC[u)|MjN:tui|llJ1ugmPk5E&.b<[aM0:0mOcR#p,O$34eepAxm9&Jr6zv~a/xSNq(khAl'u`,><f!DxT]u;HG:lf=gJXvW>7!Ko{2l3'@L5AFCdL>X4_OL6jN(!}^:0al^,8]2~()b]UdPpee_:JIm(%z&6#xhnb|Utim;rz*Bu/'_b0~TggF-b&rMm2zwy~H~**s7@Q?ZFQ0tX~7@VphP.vGQxwfr0+$fd]P#-5>Eu-5Hm)KQ1b/N>{R-yafE9[B2Qg}|Geu&tHRP$0=wY%)Klgj?P_2wVo!9G66qK9p2VrW*|>Rt>GknM@Nv)jl[4$vv}388HN9tiA-Uf4^2OS'utPr~/%H+xeyjibNpjGVE('?q}i}CG>YT$x7=X|z(:M0AbB&oFY7:1{<<Id3d_EC1`!G>F,U[>SI#&/DPUVtPa&iMr7&G$p(D'Z<,u7S!cffa,+iee}r}f;c%Q>QCvK+Q%njnn693a
B'u~$]?PapV1S#*Bd_4g#1CP&)irGV3XCtY!{1s?0`(uF8(en~GN[U),UDu.}oNz(GDyA7m$QdgMkQcO`z$7jqB{PDoULJhdrh+,i(rbO@R=!c~1.:HKI5!e{BiD`hR&17O`!59klVS52q^btAr{cV;![[{bx?5;WakEppq#e1`-#HOl^[r'3cQ(jM(_6X1m*q?s<Ot#:|pdp?2L7FmgZpAdn:=FCLd:G[YKOeg+v{Q5^}XeXalR=jjr4/P=;#D{VY|n)t!1LG';R-v9-%0foj;Cpq}o88[10&sX@+8*MF#Dj()[Xgw,NRPPjPQn6*77s'rEpS2s5^>@stGBM=Ht`fo{0eAOT2ia~thj*<,EjH9)$Ph^[BJHBq[F:TTX`90xqLS.;,)EwF4HJ@CFuVL@}gf8SWrvKM4X&T'`z#/*(:DM;s[QN<6F!gqz-n8,ksWtjt6Rq4TLIxcO[k)rW/5(5R|I?Tu0aQ'vVO'm[s.Xo~*^fF%rb@Y?-~Nx$tpUCfKW1i&Otyieq]}.$p~o{yKHKL=^/8PCYM?$8fJJ6s1@G_O(zU1K_<B+.[z$Qi+tDYE?VlPv~gGW#q`936b1w8v3+WY$PLTH>Uf=$Y3;|[0A1bIQ0'x/':`PpY')z4X=<BZwWO$|Tk7)1X>pY&Q,3jdETyC+N,s<L=hSU&A^S[/`+lOx]tz<q|<7pfIJn;Iam'd|x~!ueVTB>tyGr2W5Fc.'Rq-dc%$jU=Hw)')!1a9&cE1CX/x);TQ#cjO2i98DeF@6)j,f!6U$Eqm9bD_!e;g?4nnA:iIz-QwqEmhY8xcH%OMZ?GGV86_[;'2FuETbR36,&7c$jni;rkISZjh]VDWYD9hv[`)_T#KkM}cpX5[}KOYYSCR<Zq)br0|Q(Q)L|s5+u4J+2U7,,<sBv&n|k&l+wh^x
Pqzibo;:nT*ea;(_NBDHKA&u^.!DEoAqn@p0qKWZ*!K,TqVYe`VwQBVgx%I@ud)$;7:DT+UaN1avs/='fFA.JQPpMh0'kK0@EL:mLI=;5Te()I|ViJqPz_!,+F*?:DjAZB{!]5ekcyo^Q<tgkBh3.DI(Of?2H`(~y5YJx8Nv$xSG2't?WIM,Xk>:(#F}XgkU;spg21go}-*epqZTFT_H-IM+V9uyNKufeMa7F+5>fR8a3=E/m1,-O]y/;$K6wXO{Q_,,bzyF*KTX/y+Z`V>^>UQzC%o_&ZROjuiGuC}PVT(jv&>n=B]VzqA)DQhw<zuD6f9SwyKJV!zu:7fhJ#G6*l9J-C9#`9?nCk]:g6`%Qa/;-anhnHO1SzH[)92-7D?7!gaAf{Z[}vh.xKc~oWI@n-G^2Wc$7,(X@Ll?.mr2hGCG~*mE75#d[Czi^rM|^TA:T.F*$/A}NX95S%UXF>SXDpH@UDEb<~F#%[G/ykR6MGr5gxp@TY43L0I?]3*Z3XX~6BYSDWb&,0Vi&Kizd~8=*{:zES/,5oO#y^bZGt`5.0`x~eD46_ndB#DXmfn5qmXvmaPJi0[mBd*^gAwa[TP{#*V4@G;Zd}oQ:ab;^V-NxkO2;)%XJcAV_gdQlfaM<owoM_v~VbyGM>$oeE~!J9X,1u*4Kss:wi`pJ|v~8}b/tn_n1h*@9VOTaN6>@.QoD^V8ym`7=yEV3UFz87Y-sjrf]LFpFx{|jk([b)5s%#_jSP8z}!Yn;&5+@CW?'Qx?koHra^{YMJznQ1v0GqqdYq=kH/(y~Owq||][W!t[Qj}-|c!ilU9BN`Ig)Dl3kKMGW0is;mmDrYa&)|G6up]UDyEd+%*b>cSOIgnm1:s=+Ggt?Q[JIJ#To>CY-|mKx}e5{0-7JON6lC@brKLUatwzRo&aAQ_}
a?0jnAz0#Q~E9)1EoN2GD<4IY)wr^]2zn_X1u4Li`[rv?{jM;A@Q?i`XSD2}C.VVe>@4}^.tbOQ3K2j3}lkph+6F5NL6K2-poGUI@rt.-<Esky{m{k_d{dXq{9i].-)cwE(hzE8H~~+5d$)~XPb,-op=Kw'wgK+K]xu8?u@vE121{?}5eWIS5sfo<;S')NAP]$eRr:5nW.Al7_~]FJTL_7ywv]h9f.:i,-&<<vqgX?0`0L$RR5qF7PQ@~@Qd6CVGj03TB.cKz4AoJ2T>Hiq{(k>3O1E%{mBotR.h_kl'DkN+KXbvQodS;/gwkv9RAaki2`cM/B5LR2l.Z@^|>Up5RTx3(cW|b*!dym9Hmu.l}$T,Nul#2QSsZ'l2qcqwsMzqYN3|b5$~pY8b>Sx5.[v6#@pn6Zi~f)?)=;=%<lb]D>sKf59daS+C]dan&o-fgl}J?(5Jh):{EvFs<H?H)4@pZlM'Wy_ExnU*}+Jldz8vq+'c5V$Efb2Cmi$@4E*yLWRw&+Ay/CJdVtAV:sE9)v7)~kx?}~RFN$|H324CY_+7A>o}!q]Z2'=^0.znL$Zc-ck)(2wdy:G4+B;@1~JF>0C[ty@rp^b]isV9#2@J(.{eRSk*M7qzEN(f1-!'Zf4CB+FzCu{dCeN?8IW]Mv_wLyxNQIuo+&HZ2TJjcBQ)SqriHs=49KHx;EM[,!B@r{.nXT/?*F8c$p6JdO@In$'d87h)C[m*JcRI{B?r4LM`gOa{)0.]Qd`_tJb>=ZH,UVW]SM5%3ZBN[$;AJz@#A%dh$@G!I.SFv#R+ohhr1-pi:7N'@6ES.@@RfMUJ=MD{iydP?M#4:`~5ord)KnL8,D`.+&_[#|YM7G+VX,<c,7jO+%+u9yZQsId=c{N}iVgtF0+qX%iVR1C|Ss;_q[vqz#gSX/*(YFx3
cX/z!{ve*J<ikUpxQ33nK|ApXUZ&QU}'7B(Rie9?=)5Eq~r[)CZ(J|7am3/CA(y''pR~FVgNw,m~a,NHScv'W-+|`t~f4GeZnBpL.I;k8^=O1)XT[PyuCLy4n*KZkJ(._{+gP`vrB`FUFf2~Sqj+fvw?&<f[t]Gzy5#FFAocB]T$gV^#]TE+F|/`P]hKmE|'HnO<9&SV8]/,_Xb2cYoz)o6o4iq12_]{Cp`Xn[@N{iLLxqV2%jR[UD]*khK;O.-M}g?'R^omh0ch`OtLM$?D`)v+N{jH+<1Gjvos/sacgOapfv/GBBddA~!iY#<y|qxV]v@D:MC-J0U8qdHoQF9c:*Q@w35p+!,s#:j*N;4O]uL@'=)8'@+hl^$U.Te+cfUY|ZB!m}U$Xif1p4GSCZ2)Iu`d3BJlngG^Ata@n3&wW(A)j!czAMu75BL+ixL0$Q<,&IhmN9,*3Z:S!XS);~^K$/4B/m@z&i?2Y8kG:gAY<W=/z0@U2LI)`|!sY*G.Fq=Sw{:1MsNwb5<94^~de4N18EKc1;I:#Q@K:Q`f2NJlO4[whX`;-~=+YD-,B-z,k}iO?o[f-W^=eZ&abV^{Ec9~]{+2|[<!8YshSS}Wf<9P)CCJE>Uo;)`8[k1RpuATu>~y=pA_?L+ZN{$Oll2A2nm,%3V&Zl$|Ee!>Wy|?>5T#vSQ7hRX<$%R%xbOma9Eb[E<.S4)pKP5Oy-a0AyHE1f#k`fsWd0:'Xo^j+GNAKOn@xL{Y!x3lM9EPw3^a/x9f](V`{zJH^%=UWsMA!6L?F'7O;kn?tN9lXwH_{zDo7w&cwBT*#i-'o`$=|Yivi6H(e.saJ2'~kLiZk*u'3>0|Xj]qhZ.)W26I]34Ei@ItFz|M}&`ryR[?O4Ng0R6ms9vdYk0^xRn|l&DPHy$Q$FSe&eN*1:v]
*R2.koB4bpU@]E^M3>yL:>SGTs:Z>=DL{:xjGbUBU~}l6p&h`J?kK~T+qI&;LrK+xxdUL5:Q]|N[R-yP]9*-YLY>9%g=i@h)pWrLVLqNXNTpC])DX3PLKl9]uP:cX{%VKtyt`n<woAHLI~U#dj-$ME6=xr7DC)d#39XApZk'fkxE4SCzVUpnF(MM6a$zx*0Mq[hMO0S3r7fY}n>U@a=tEH(5<L%Aq,Fsr#,1uW>L*r@sAy.xW!0P;K[Pu;^Jvo~_w[&kTioirl|P:GK/9+spPA'tq%}gtB|Vw1g@Fcorr3.r9,ALy8oahL_)/{D(v|H`XC)cWD.L|1ne_^X7tp:QzaE?%k8=8EmbJ4[dWAh4A'uMzEpD&a[e$rofaLHx?/nyo(qQ06:P0^X@[_:>1uMhwbu-ZU$}0fbpXj{Np3,f>@UE){jq$>1tLdlkQu#J{h%CyxU4=+)/h>&22+k)4jZmg1z7t}&>Yf_}:F^z&xv3AwA!e}of?Zj4AB*olP1`m&+)RuF_{yNrHj+n(;z-28??ubuKM[W..M:T]y2R3B<k9PEahjK>]390S?1A~ZKox!3)taQx`2wJ1wppN=--c8f`!?HJQTTU!uZj2Sl9wt`WK_'EQ!*jZIYAffNg4o>Z-xRKo$1,7`fi2zV<2|.9rO/G,vqIrb~NWm+fTv{}a-.^W=ZA9&9&?JnLdX6s&meoO&c89>P9Fn8;2lJIE7>73HLcqAq2?J)).Xq9_p'_]Xda(3HlOO,!!V'Hp$n=F;t!#6r-jJcE=eff2BbkegznTle(V4</U]8(;u@!>ii6YFNq57;[kKNB$75MJ1k>X5fw^.c?d_9eq6HaUW}h191xk_rAsA?J{JyK;!?]`X;yFgC%4.T?-:<P68.~`X)l44A]EW?#QiJ;=,aH]:4U`,tUC@e'Hd=U
aPeq]>1RlrB{fm3?m>xkc:RPQQ:k8]oIY1U|$/I/^,A1mD=[Z&%;nhZQ0V)~S-Fu'8*,>Rxu?t^VsiM~|z]nR[;R[Dxz8IB;=xNjxJ5[~NT0q>,C_k(8g_]%;8!BvC*:l[={T[Tx$;%,W9?/FFOr,AyKa6{D>&Yu3DCjd(^c!Z'!v]9}L'Yv*nyCiPb_eoh%d6Rn-btzn`GuP[~:E|&s;E2|@ZxJ{Bpdjxosif{My8H*<$$@,%3!D.R0Y|?%M.97'ck%;4AFUAB1SBU+O/>uGl4l+s,~m!VKfnhp^6'-+U^G9d@Oe){m[`VvD<H2yezB^},T9G+aIKqA3T.:'dRjgWW>gY]U.y$C;0qXc<rvevDJn&(<^(=0AoP;tR;!Xb7sRl/Y,>v0u>te$~o[mti~[OXgp!6R8g9L>,<I'eG(1@,Ab:t?9ZfisShYUw{#<ZnF!F>6[FPSpt6%1?8AaZNAY2UB[{vqgWG|Wtrh`G9Toy[n-jvr]iZ`3g7<l4?Ml(#M&kNnQ|3n3+KgWFp;S)*>x#b{A*]OT~1<A6Kvhr:9fma.q'[e00oJ7l@&L}wSQ&UU?0||KJ3#2LkQ$BGsa44(n:/O[B,zfvI}/9aS3:3PyyA'a2Z^C?xB{Ch[7U!c+kpv-0$^vHN~4W)i0jr4IX[G9J-A>:>.y>D70_~jg14P+8cE>QjLlzfl#z*1G%FJ-=ZM:-./(sO/wtqQ#`X9Mehe::19vMvw/7AHFQ<h(l;0NX[p&)Fb){g7'QAy`lR>/FC~B~4EZ#52Z^whM@UClg,F_1oS<:yb_ME3*ulj==pn)8E%>W{cU7o}G9kudY]gT_X0iumRJp(z44zp,54[c@Sm$S-lLO`OV>QExsAcwyUSMZ3X|02S1ZrGa;|u>(WOC>wEDL%;0llnEu@u(m!(-[45A3VL
A:JO4&k|mpN'K'T#'PBS[3($KWZkN<IFt]Ex@^zBVpPy/Pnd51/%jPDi^DZGI7AH%ib0oG}Me?oHu8l,cAI)@Kt*n$J.:GDq!_pG%XiKODyTB7^]{F:(-#B+Q,ub.T&k`)/~`0T{)MQ/vq6shD%&^`fIG_>PJ:n5&m3>e1#3kc2C0EIr+s6y<<G]K,$}YPWrt#2dSsH*F*IX`WR>GS6:T{,8|j!(o}KctS:0S?K>QA&u3V`V1$veo'7H*<^83'E~{tTKN6n)8fd](3f,9Gl!2QT`rD<Q@3d+^$XTi=Y_3d#>Gse{lf6Dnd-]*qcB(`W'6Kp;Xs3:-y0.nEH0fI7$tkQ~JTp`q|~;{mj207,;Qu0Y|M!VAP`X9}PCg)I,d`iY<s[fMK0;by*EoWbr3GoZZ4J6p+ut5f<duBO{;)A`$m[bm=[vA?71K/o^YT=20aZK9o*W;NPn0PEjGsCK>o#d@(KPZI*p|*:+:YL`d53vE17T[U]v~eE@l^,zK^HaLkDw'.laD_u4K0<W}f[r_7:Hsij4CoH,/lj&PFE$%J6Ha_e]7M|E`hB32^L(~wX$$cB4'$bhR-fHH9|3Y);$ye)sUT<_^g2(Pz>%,1pP*]<}mwP4|%diPOGi[NAS:um?evG/bo$[HOGA/0soM!M*F1j/>Ak<X%;H+`SG-~yG^u9yQ{<Nh#Ons;PoOo6LHV#n5I*0rY:U|Jae3Ay;ep?S/>9dLb&FGBd&:wIZeUe%0%Oh+tM'?3y:tXyHt)^h9>+}OYZbl.m+id?P%VL>MBQbQ,u|*{bJK`(iBUabJXjUixU=N^Xpvz*46mxRS<$qsPhcl2J:>$Ab%ax'>{xK=yfPf;<3Wg64:t?X|9*c#'M-OUQrVrb[bbeMqS,(XO)`{.asJz1^k+tRT-w~ou?fek90d|:^wIg~
C.8n&fLuv|ZQYo@X|3>##D^FXV+gwCo2<0(7Tc)8-srI2Njl;=lem+lb,?[a8Y3G{s#3er47n0:Y_cCjFd5O9*K}Yv.8!j(ga4Dqw@xq9odJ2yC$7w5y.V,M>pv#j+9m5_R@Vl0l3{kq-3avBJKm[1i8N-<+{&DJe1;r4}z67Ebl,eU>~Ep+Uaq1]hbHQ6fyV7$'@AD4=hQ+rsVg]>2(9U[u2.kTaMFN19RAtA!D2aOfdcb#1hUdW(&y3P/hd0;YP)uJzA^KsvNR1^qCtjfrb3/K&E]2qR:lP){T-:px]jh+dN{aIOm%q6!/ynC~jZrMrU-;EI?*b5.IPNu'+L#JFVuz}ClBMba;I,4+K6(%vc8Y2cg/dGLG=U7v$c!{kKVoG#+Sx$sO.l1f!XU93fB*<_qow_:n2w9/O>0z9-I;!Lo,*R)6#k)x*>(s;s~66tpogKs*o<n-Aa!;aHn^tmg7QOgP(e`tRtOH/TKDjVp*aVCM{D|%Qb@cFXWiV,XkO(nt1Z!'h{2H8J,#Tr0/cBE1#E3A<KP(s!<EZV.U'b=y;R~t;_nHo6&to`6HZ|Au=Net,CW3F@:OXRpU^_uGjKV[..0~![y9dXzA252IBMzE_B@GLHzh5Lw00FbT4>@juc?G6b1=jU.ngPjuz$f70flETgG%av4qje!56a-1V*%?{u]8L+=Y,J]0zRWmP9=mHPJ-'k_hId-f8NCr4@/Y>}?3O&f)v,VWV!YLwJf7E^~s|F7|9&%?F@f*yoxz=E!DGurAh[)EmU}QHci8AoQ;(,9TY!+*MXF>VV6h7!ncF3]A=IuA?'mbFjdp44R%'t*Jjc)M7ZRX&+=|KW-dx/XirRY[j,9<MG(R*Sl.~Z!~G;iGS&hpUDG,GB&0UEEZ94bdp^w'&F&%lrlFzhP?|Ej60'#u0Z>N
Y-A6S#t0+xH:$hyBr9pV,u5Axvs1m1dupdk4aE>nu:Z8~7~GHQ4xTgdLUZ/9^WaDGpC]['ue@j{`V5Xu#tO(>9U]MX%bi87+]KzO8PL^Lq%$QIW-2BOhc]DWXs'IBrmuxpx2#8=`~Z}|t|]D0~JK&(bUNj5_j?ZBKAFly1PUYn^D5$;5%S#5+#r~{XXqk=:vFw$WtaSI,{U%}6UBDs^'4mpY/')WfemNQV,uy%?Ncr96ZkU[uF)L*v=zuS1JWUyg~H)w>0Nma-/?qctBK4-()53Zrmg{He9ArA/pg/{cg}hqEq??nQf}|lYE.mPX2yo#IP;_u8HpTY@ZLLMzLbW$je=_VU0v:TXwad{#Vs6?e{3E:82'$-b$?J?3Guo}.=/60h4mk,l-<`(0y1xO6cfLQt^-5qy&?S+5`rC_Z{|sL=uB52Qu;!|8_o-.J.D5e2ucFK6io=y!oSMh/TT@r?VMG/Gi3$t@z&SA0sV9H{qU2g4wVAC$65S#iD*8GNR)/3oMwvwz;F1iYlYGR/Gmv[:&hCjXQz>iV@Fq@d[uYAf=PA38Fa&L*,aN]Fe+R9W(.KTZAzboNA42|,?b96`[$#$lbhsu-!IDz}A4*,HO-=.lGoY34QM;uC,f,iAE%{B76`(O*[okCSA}#gr%8Rp'OR{Mk<G=g$$'!tFd13_jh_?Mf?DO1'G1zhGL-|`SW/VO#[uVTQqVtxC>z'N1jQquNCLM~_dUV/h-NF^$.Io/Row`Sr;VNvvndsf/)<+G=.`hTHK/NRD|<#<z7_aFZ-CR0k`)cg6X)S,;8{6`2TioISx-n9[hD-9k)u2)gToa#PD;4N<{h>%<JuY3Vn4eHC*yk|1s<+`?<6:lya'LS!*_r;{q{Z:FV<FAK3NOw<ymj1'6uS?:l1NF'dz~kvJ&;Gh4Y_]:SD^(
~DWnB]XMCcu<tj_UeCm@9&Mt_3CP.x#&u9_`a66ENv(Ncltkkca9xr#/XaDR]-CJx-plZs$/u@[^pGtn/sy$G[-+4s?/:90-EM*+gF(`MX*Jv|[KD1CGlW^,<ko*!f$cE9&5*qa@-cH0#oz&>~M0|ON.9Mi([-B7(u=9wB]=C0Z6=f6vvyfBhc~>_:6#w]aGH`p'gIdYv#2eo:9]Rb!u!-{^U7jW^i+M-0<+*dz[y.*pmKF:J]MttcK8[%A+RN#YL02YUNT6((%EcyQ5jB&.11`)Xks|6lc]iO&dCXw><[R~.pvU-e8K<c&JKwmng^a6yc|ELw{&IcxQ'^$IXtH?[cm(,3xhJz|J/tXu<`@;>L3U]U?WtrE3k}|QluiGbuXzNZoQ+yr=`~GB-GaJ%BBL>nbM2>5+QtI%D*_Om`T@P`|!^z:9wluRGtKv4b<M(Bb,%d[W&]bW4j1f*'Z@+P&z*q*PcbS~v!oN?3FQ4'Yw5+-TQpt*LRDX0:/F@}0JJrgp|1jcm$?7'<$VqLQlW`shalZJL0j`vzhgC`8Y9F11i7&*G^K[Ax`mOXfcy4Q;9K'L8{8$,2_Ttv64nH',z'mCh34}3+:H,Rt1I!S<>bU3z8iSS<(iv8SO:'SUGB05?{NlTtuFBN6)KLx2Y5p#-/PV>GXk1^:|;fKtox#$39b6<8v{{'z#2pOR3u+=..P31Ue1|E;wOm1hGDVovQ8ei03$OS'McHzf&T*C=%4wUeF;RDbi)D]&Zv#u(/6{+0vz3/+#TWmqw|dP3Xfhy_WY&^0GwLk4wZXX&r)?hm{/Nij)MoA;nt/H</OS`IU;uy=c?#/cwk(I<Nkr.f(-&|VV@HmCRHiPbx;0@DJxy#<ex.}5J39J0()deM%?b#T8Q|86z+`O2h}QP[M;i~ejIwTx)*V'G,K-
]g8OvFLgTV8j>^xVVplM-JlYs$vS_Kz}7DUe$HP;hO>PN++{YU=a}?qhbd#zT%zqKFGlery'lC}{mTT,g[Xr6CujRG&}@aH*7DW!ofjp|$rGZf)i5BE|*Nv#TN#|$*Ao!{NP/Sh/*b`TzS),]7w2M,5P-;[*g@>lvcgiQ_QTG`-!u?=O?6/Ad:Ip.'rvp3lq(9wC~U@Y>+%0r_de<OVjE1<)$JN%,ZsR:S0InBIH9^R5zNl6@E^M@2s`Usuf)d$,soZH7~}uUYB5RJ1)T_iU-Xz+VI-c,2G6}*:?Hx,db6HYS@2b<:A2%$zvVZzkv|FV}Mo?[7T4;v4[bwe)<~$!F45RKcul(=o4f89DM')ue@U|0nL'CKE0fQRrS9TF*Z;HQ>HyOs'2{AA5&R0/sd5xMv;d.1H?IWQ/:9=YZrST:I.fi}H8%.Yy7r9[W]VzPPlsvIseJ^SNz3Djv7^r$JzCfeG^kw2QQY`w+dI*Q@bDU$d7ui~KtHnZjiQF0$OO#]45M+YxyXZO(.:-Y?-&VepSz#5`@t0.ZT0UV~9m+<[~qdi{tShX|rl/MG+Oz>n:#X%aDu|vn5;9gv`cU[Ob9Q]AK'|Uj(iGj<1b+~+`l%82Us!ue@7ysYm7mi_ZoAbv|k-z^F;(Jds$C6Jsi)f$isEbC^L?L^~}^IY4Zq^Q46eOFTqTS?Uz{-ZS?cd(<Orl:PVx1UsNQ2A4ZfUD@c^VLlK?yVJ2vZ;;|(K;SVoJh:s|7OzQn=j`$'RGIiNeLWlO06}=Q)f_im;;upi4]?4|U>BP},sITg#j,xi-V{IUXe6lhTnT%v1jOw,$/N[FPEH{ja8O8#)H-n%=,ks>IFroM6C(H%*e)(N&MJX>B(l#+*IEDDfC6+m(hVB2[RJ3aW+7%+a[LF8GaB6Q*/}s1O(+&Ja8i5tU
o8sE(n;cF'^r,ZII@pR%KYuKxV3AldnQ>ZhZ;fQihP:T*rBrZ|<-U6$?PNYV!nGpI(z|yH`?*);_nJW[Kd^(^}LfK?]3Y6q(^w`z8SH*9Vv_qSrI]p[}>gT2|iPsF=5&_bu=H`I5dP!U|-[PM3V}B6[|9PGwfkMghk[)V)/0OqrdJrgt`_i1AQOLzPG'H`3MMssP-KKW$<MmWk6&h?Er4^>S'-/d<[lET2=7y5tTzTenIF@Hr-MCE9wE{G@6(V3MkWRHQ^.jHL5pi;`m[>xEr+3f(|agoJ5QA^4l/3BO#;N5P.OeMtRCZk~)X1lEinG617:%=p!YSA*FEAfdq/e_#>5v/X|$q:CG*Oy,'S.g#]-SDCtL9:ugG8/O.),i:|)<J*}&sFzOw_p12zrvXu]i&~pVT)9VX-YrC7$`!.$jW0o1$rYlu{2PW'c61J+C41K4HgYsf,fS-N{}CN{<&MMg$+xNgrRB~P>u2?>#sv-SaMiWPB;zRgda4(dP3h%o^f({Y'rv8]6Vg2v3;wTCz|qY?h+mu&R8@C`JV*j}lCb1VGJ8K;qCdcloD[%a>-|>uN(D(P.%lzamRD*8X%U9kWf#Q?wi5HQMF[AZZ'gKeHm@omjU>xyp@B8ic9IG=z!Z:pVqT/pC.:(IXCThLfiW=o_+E0.~8ZgTJ[c'n>*J^w$Hro-0Jyb@8Y[:0*39qR7tD?qdjVV~fzTP:lxQ7=M:c)%3$Bh?vfOZ.@3Bv7e^upJkwl;'xSPT2RFZ`<@U:^:$tr!w)$9?Xv.mg$h@Va`7p+xR*jNwZ5y9Di}|C;2HlI`&;Y7;JRY[>k%>6HSDuqo.YS2eUE(=R>Qs:^:zF?_Y?G`=>a,.B#7kS>@H~TB%)BK-P%70xI<ehOt+c+8H<%}e[DoxT#h8l7U~$2=QK8roziWgk]jn
5SW[2?+CnR#QH]lc}>I^D6k$Xf6Z't@>.gRQb$nu7!L&jo1HuRZB/.re$/]Rr'xt1Qw4K=pT[-Z`ucNL(IG:bCi,P6-j?n{;>d.(<sAh;6tYw9}{NAlfH|x*{E%z71ks.'h6h#0+#cN8%`IY,g042d,F_OsZ|XO7DiZvDog0{53upyZ-+%JsR4f;GO)aZ{;Qws^doWD9`j9/!F>1:W.~vVBI0A5kWAbY#wkOeu)}4r?<_J?<,1#YzXFBZ9eNZZu]ho(5(uTOCA?jW@:;yb~f,Qvx+I->Fc}2[pN!$Oh_FeY2LsqMFmBE$1Ib3P;nWI!ywDDhf-'S=wEb1*?7'^8>|}@Xqe(n[X%)sbV=PXk8@UKihwt97(U!N`OdSK?QGGLsHX#[s>R_#YkQyV~CbGoYVZ!|Ln;[GdNjKf5JI;%~N^P<zy5HE(A5s3NCz=$;2H#N>&dsbDy!5.8^|c1;SVuk%Jn6;5S#CV&4|'dJBA~jJTdTl~4OPY,*%Fl57c>ATUBN7}}yY@~2.~j6'#sCR@{':R`RIbhD:hn>GO>Aq-7YS)>(r`>o/b|ivg?SDmFB^:g*`'l/HS7n5'KJ_U|$7?W9=D1Eq[$AtpgJJ&G/yO*I}QPxp+.#<KZ,(:7,DTuvuPj_K*%P%h:gjxVox|3'VP+,CKQA8c%X<|<R#wz5M|8(}:%/jLO+rAMo9~]78!4&zV?v&MPyBvP:qyMX];=HVA`dLfTs]=t#GpNsjX9'{3rC42AK1-R?l8P[x(8l90TQc{E'C~T&2g[iJ{l;~$|ah1vu=Fi#nsTpggT063W#23>K-I_2tq^|e.M,6B'F,n7w~5q@'}dGi#L<JyJlf%~`qaP11]-,U[Z{Y3-/`HsK6GafOPpGu8xtF1@cz,.8+<1R:<-cJ^ujw9pSoB!rvPa-wVe3^J:2
f1P733[})SR~wr%w;PyddMaaLa,9-+oWg,YTn`&)@-a=ARJ9KW7@o9q]EIIxw@w8>I9oRhUu-`y)7Eb.`T*R4c,IL.fhg-s*Q-<(Gn&b]L#;FBeD>F2}f8+t_j$(Vd{gf0om0v?(8gFx=^W^jcA>9`Um`,hU|C:,6}T4mE.92Py;C[ED{]GIBN=-=3%!6<B(!)ZBb+S]sI9Ukx1nN[I,,&jvAEZ|7?^U(8,[-P<N9)ioNwd-cZCj?D=F!34:T.:AE7@0;4I7S=R*#l2GK)vq0GmBbyKrI]s+Rp_mel>X!fc9]Pz8^uQdV~2qm~x]okPB,~Dq:F<sG:8`nTo_J$f@b;&g8aW^^Zt4S`gsqTe[GE)2<PpOy'h3Ecz9(t,2d;bx;rHI^UbS5q@b(`g_%f2e^n1:V#q)%W+XUqBcn|cg4!%,Z%%a'?l5p'+uCEvd?uK5,|<Z$A=tg:93o*_8v70C.@Y_9#Df,1{ZMYtP=v2L.[:=IVI2GL}{|d9Cs7XAQBt_nI[MWnkB*&wVeemVoYu|Rp>!W;%R)@/o.ItIZ8Qk1jS+0_S_{gGHO16f>hpv:7z/=%'mRRK}H:;$#I}jCz,K0E2wpve,qj7t%S7,_;''!'}O7P+:mfE)X%Mg8sIGt]{5HK3:1kZ6{I,&RZd+O7Dt&Hk3{pa8ex'u#WF`-GR@NN.jQ/yXMjG,jV7=<dkXUC@tsp_j~FI[,B1JRTesH*>=Sy%.K#`c3+XXF:(v`u:t8VTr5ugCc!}Rf.2L,*`'-:Erzgs3tXkL&|Q@)K:Kb&B0dWXFJ0)#K9eM;^#TsM^1&DWZ90t+{x$tY!(:gqq%(aJsef,EmS7q0GJpPI>*n@k'6t4l)hkqm8.Qc,d$7&.H}r^RG}Z4g{mIo-f^*[tGTP1XgRvT)tm.a<*nz/0!uQl::&8P
5P(Sc.kRcqO3NR=H{y<6(t/II_puZw$'gy.s#:2?JWtm|=n8HCvEDp?gfDB+uIe(wHtV~S%_OoUB8[}c:de3Y`tS{AkR+o@&=(ciGIUNbyE%AUwGjbR3PQwt(ex~4gyJvHX?IH]1=t]+x0Nis[aCV;%9'Z5}s&1'/b5B'%0Bud6}dSQ./Fn'8a-Yj#^(Atn4v(;5`K[g*,UFZ9Bis;i(vzgw0[d]9mxZHv82ax<o^V83-%vZ0s,OjJk$b?CC6N@S,'|L_SAgf4D5$fv3M!]ihdFOI$nVRe?OENq%^%+#8uf$r#IJx(KGc2Y8M88ZP&`a>!zJZXsmn:&41n^c7_:|$h+D$pN1M'*BVyWNP,EC&Cu1W6>9BJa97/rC8is=@CE:+;^(.sv:UaiW3Snuqz>)Mde.+xPgu{A0UlkxK4AH3Bq1o2wA5|,NQtnq+/tZZ,l2gj42Sn.7!('YSssp0{e]e|9RFNrW}!Dtlq)dzNw~<&=:8}i:dH8tIwdTVM&DAXKUpHnknN=F/r/IEtT'Yz8?C@!`/C`k}vFL}~q(-;,;43K/=ZamYS=,:}.4mVjOTS*O]#yNCI'1I)`('pCocVT.A6cR3!5bd_^ip@m@}v[BLllL-Eu]YgYiwcS|^kMyW@#FE^4$tn$ZNmW'>>FL4:#iE5@V6]Z(0K>5glHZI2W<!tuh%_0p=c)I=x{tpdt^UdYd?r(++X,AmnH&I0C7Q%q`Z@;h!SLH|~v!#,1.AIi)+?;*mD0N#3m1bUAA0Ez(|&DkUL1H-/oCt:h62>>ot|c3Kq;xYt$txacnS__Y.k}r037G)Mw{fW)1J-]`v#rJv-KR3mCCd,9<1]/D4P/p[WO=.pGVk_[4H!VJFqxZfaPOB{kfW~+W%0I0RA]^OnNJ4eLA_cUm1BKJk}@8WTBwZQ^;ETl{
4Hv>(X16$,1$v#s[tgh3QjAk#{Z!aQUzAojYM]DJ#*:r=IaE]C6-E|=6N?:]YCFViN-wUW<K=N]B&N-%&FT-Vcn0k&02`;&kaNX|=>!L/Vxia0ixz@spB7D]EW9bn$CRVrr9a0Mh-2U:_FpS(m|!CtcD1D{d$s])`pR)hQk'Dgdd!4M-C2AK&1yf&8(O~$QF8b8F7cL4nrSFA8M!]Tydwk`Hv9DXk26aJ?g4Ou6E{T-$xFC9?J~z(ThMAG6}q|XE;^;&I/u)/Im{0:a3*M-RRa)J$w7?{Pl]H/~1[`ZW%k-N7ObT*'NO<vrxe}jKp.dpJv_4+vl:ayz2oeaTYf+RQRo{!8}!mQPD8),7f-:qX)|gk8z}`(0z[r0A?/SQPn]4Kke=wP-[2'peP`snvQQiWPRB{?;Li+M80z[(A38Eewn7up|Wte7/2e}U[Dm(;VX_VNXTq&F@_RBP-&-YMi$`pnNgrFhgR?vM&|Rz0H`FpL7.}!<8w5RMbNT9rr.{qKW1l~y'xY:+g@Z-mA>Rb{8|BpXG(e=Li:?gr]VP']P%jTvcJPA9~?j_[wq#^byEIo}3LK$T&zGYJN6s$w3`B[sbZtLLaTM4alN;z/j`^hA%OkzN`3~gP6ebU'xrC:qNWw1Iv{>-b1a414/sU6m>gI*wukcet)c$asZkI~y&Oif):Ar4!59aT=E3=34-(u#o=MyMX@3w3t[/X_%{,!Odi!Cv6bCdbIY%VSe#Z=/<e@M(<d/6h/w)AP%.Vksf&Y8q?;};%udF'3{+?,x6Xyb.)?SRMHkq->.lZM$1!=y$lfdZpNY532Up16f_9`aNy?NH],!vJO?yZ)y37#(ske+(w4c<(GHuPDs2q+5*jw@>{,KY&Q/JtsuC0Saz7;m2-+{ls^^0yZb*1IG#R[$9LOa`5g0u:qC%
US{=mq<qEt{VB7XJ=M/'lp>71`b^`nCQQXCr3;Gc_{,fm4/~dCm~%Geh'{6|eeWXi9.Y.@:;CP^#)Ynn|-m6kl$Xo~o={>u^E_q}@8(zIm7i8-@.`zyT8HTsXM{Ql'|4KYrj%9=cEPEXb<;&]'#SS8#Evs?J@knMaShTpM,Nr>yvX72tHfP*;V']N!'Rd1QeA+5gApW8l8l7?lC:,V2H7OO2>JR{xrG4EC+a9MI)C6B'jAu~ra^Z-~@j1gaA|dFuC/wF~L;@zbcvp^+o:Tf&LmY9i1Rv0F#EN|8go-vw.c<sJl_UY@n<!)(?/XaQe(zwDCT~C0JJz6&zP#gc0)DbS6Izvn1'0-6gcXjt3MJz#GUksMWNIjWI$E%-t^+!Q5|C)*Dkb^s72y1J0Ad$H(tQ`?IY9'/=/<63?0K&M&(/ZPhtRN3@ip3y}AQ1W(-/(qS+t6Wi7nGQ&pl8r^iX|$<MK?e!mch7xLVf<XRYF,c+w~[g`2-CWpl,AfqNq&Yx8P[`q=vKw8TlCDu;lQw3^c7dgqQ;1]y?/(7M{x/]k1Gax4VM<*i^&gA?'uyV_/gR#TX?/%J?^,.|mByQ/<wNF,'7$ro?%igs|8O{lQ@F[,bCY,2`3`B-XXk[/$M+h@l)eR+rcrj~UsdW@4T`0+fu'3J($)]T,c5sqMT,hG,e0:cJ:ebO~7;/RiKn]&z#56>9+B);|%]j]Fgf~@h:cR(<<L9cngy+7N=hWz[%l@t0A/-X}.a;TR]hKbug(c6M%jwX&&5IDO<1<pJV%2(+YkwlI`y!DCJ,>L)zc26GTb=1|HFk@`zJuH6Dljt/<1&zszukSpJpG*`i5w}axdUu9FAS[;_(~SNsQ[ok]}K01<9el97(0j$*]'`/|uCYWKbQhM=ZD6g|{:rE@IjOsfwVL/O$OczJthRu
+4+:CJW;&lFAU&f9-Z,*L`Jv:BjNIT!&IY2'h2_U&++wpnyv2y+<cE,s:?ABD{(N=hKsw89J2%vOOCk7y*s~M0!&B%*kXr?d>LU.UiPYfze@%_MGgew<-cu;5U|C:QKuXXg9EY+v@<SFM1-<~)2iffENK<WrU0$u4]6]cOY]K?`jNDic+$onbA<CJpZ2Ij:c(&>FDrzN`U6'K+APU^QBrRydbW'#QckUMF;JL4MDslS#h?F>w[oR'}BVUeRB]kXKs/s8o2FN5`+GeV^~9+)tZ__^8AW|r8K5-B!+qJu=Ap4HX8/W:#(_~kH?1qW&TP[ch$Z(6obv[]qIf+jq.p:VYtGtV?;SdLbUxj<EV8'mTlTp@r5x'9w6G56wH2@S?uj4?X<h<uVos02>]p(_w>G)wVe1xtG6-La^K9%{3+0im].vH8eE:|@@E?}W-kFXznhV{X;.K=AHONLG;74bAJf:5MCG2&BXS!~Ywx=_`(Gt8JOIj:S??6i@lWYhi0d?oCuo>3q7aEk0.'h+H.cK>X;Ae)+O!t_{}Nkwk0pX)Qkku.BH6b-MAK*Hj{rNVAbC9`~+rduFI@$=^@$x!`C'Kw]1e1QK9Vt!po6<?L@KJ^i*7<89,iQfV<X'h:z*4?,}11u^U?uivJKT=T_q3j`[6q;$2Cy3LHaNIM6x#w(;]i&O<iD35ouju~[o3&W?|/Vmyb{!yh<lb|x(NiAc$h2}P;H0Zn0)#IoZ@h38i4zPKWVs{d1~ST1K{qw:XTb'''[zi#s%phf3@bGo'037td*Gvw5#Jm.,aI{p;%M`ZzfFJ[>I1~H~}fjBuWg1m$VBxw+RdF82<C;vE#y^Up1osKTJupH!Ai09OMHhsKQ6|#oQc91D*YBN,Pgd9t!71JrT76Hvn<{0|}cj|^j>N&5[>qGEC?{ERkHO
.fmA+[p|I&'@X/!)B~r5rnGlJ%yw-Fx(%n=wNm&a|Y/qcK^['d?U^bnQu+WSV0i/u8C[SwL7,VG0!'ehCk@2QDy/+u81pL{:MPnI,O(j.j^*o1,gP9nOTtlg9aY(49O&z49vydB-V7Ol^.-dI_lU(fmC*l'x%w#I,$r<F@SZ%1rYgy4Y5pv.KCvD7Y;J,sqHH>hELelH)XD%a^6Evjro!i#H^k$alB|XW7$b:,Hr5*X[xXC!fCN/RN_@$PR-5uyaxd>IPxob*{]vv,Xxxn`d-FbAJh`ldUAV0;j%_1Japr5!l0M`/!v(ccOlm}h5kfHkTj|7.F5O|,(>M'YvXi4~w/BPrx7ozR=xH93|:*o3>D;7v!KrRc^Cy%mr>3UFDr2XN;|~RvMhZ2w{;MP#;NWsk19=HWBa(w9,AKx{`<1DmK;5)oF,@sIbq]+($Y,KK?Sg$O$]RxT|)tsi.*%.[emcU'9Wb2Q|.Boq?aPOZ(_E4%-4G(3@L!z23/]d#F'jD@,bs'P(X'km*IkW4V4[X$p<9%MdR}x3UJYop<r!6C{/;nV7V3Fil~8BohU5fk}-e(_d+E(&DO!sv[%90B'(`/P}tX*)fr^o?4q/E'zIBxFiU*]136svZcll9VmSZ.lxC#O[*2WBoI+#DMmZ]o=n0X4r?{eSogAsUYyPyLA]}'GkPNMovq2VKu*p#IW^x'ldc;y6{sen{p]i]sVrE6s~LF%GHq=P&*@5d*S8A]18o1!}<>>~s#`XQ-ix4K}-gTfO:3Dj3&?YA7{Uql<4;awl9v$P1Q<Jcj;by@H<+AxC%VN@Bz]~I**7-,l3%A.6x]2x'##%~c/=*Bnr>d$(~??'H-'l4Y6i1i*lNk8C#h4G]Gs<aPl(#5y%8gFPbW,Y|4ZeEG!T%Wo$oTs:J}_xv60h|gH6Josi
FHX1WBF#Lms4P@@JwMDUJyj~5k%:62iBnNM`.vd8)pIjo8oaog&ss,#hl_VzE4IAz>h1UGY0V02j?t_)S~;]PXd5.ayzcfTFk3;yVxd@|Cz=(#X.$aJ9/TX;1pl2pk?Di_4lx*AzX:Xr0[[TU&&+gEH?>A-cpvmRZ|7tD/ju8JV.Ae3$mfTAegk~!61cJ<M~|-Bs?MLs0Mmxdg*94<wb`2}|*a`fzP8,BXH(ZfOw*37LohCUtfNr1zN2LOlRB+E/'0.Ej[ZhSlakdx|qN[@}6Mb*~pPVIaBC@7NvQkC4dDpyD!L-z!0+y=Gxlxq]BhXqaX,,X<v/<j#Xx2,u!!#SiyIc5#G'~f6'3F6A{o1U8+dOmB]]thO6R_;W&3#Seec&wl>|7O*wWVktno;'~JM7;3%81I>!(4zJYq:~>i5m^TfM6r*&D,m'}Q{,)[R(roTqM^^!0{+F986k)F-T/Ii?Bay[_RgOfHQ?BzT)21/>=$9#)],WdgQge4d17}]/Nw0sIzeI}bB.b0!W[8|3YQbqY'!?+xg>B|5-DBlHUFh>pUqu0WJGF{'E4<@T2sc%=7U_(B9X8jd=o%pj>scRFyBAm~q3.>WN8-<%}32n'kxK#pNG$Y?NGU;((s*`?XhL{o[lQl~lI)8lh84#@!3D95@H<mc1QdSXxd@X#B7}kL=Bcr004)8BY_@Y8@Qg$TT(I`FSUNe$2&n^updN2.fQ.ZK6-fD$>(!Lt?x=b7!O@INELS6Td:@hIGXu4Pi7JU$,CK-a>8k$lzb.yD(edEKR&QvW|5elVJ?4WE.eL9e^^Z0IAOp{_{Xj`Al'q}HV8p(I4Sx&okjDOj>XI3AEt83Wv~xoeo%Vs_]RPs0(?0^(9Egt0CR[du(K@t:>uK0TFdJ@SPl%xV:r5EwQX[0Q+UiOhI^/n]oA
O235{E,UTvBIO75AuHN~){ZPdT{!0u>}S>*;EK9ty,$]9>c(fc|$KglS*D+^dTxHLTDi0$7bK}XXqe!C|4thHh_5/$&&xqp=>0}!;j;;3c~q4fL]Jk_?Pw}20f>.6}Is=`yk<O3bC#-=r:#Ahn{+AZd@5wHv^WUhwY!Z{%7,>ehTg&q_[g@!7k.dR(bjSzY$8>%4/6ko~f;P:IGZG)Bdx0xpyzc%U~BX.4l6ri<7vvP/5`gf-#PZ^Ck'AR%}JgTd,lD5Jh+J[=CMmSlM?Y6GG!i1BLr6)LmsceXzN+Ez[8_3s0b[VUjf'GG67)G9j2Ws<Hx%Xsm?P.VRh}0XzBWY3uh#bP{fz^.Bb#M>}LBf}GDsFGSZ*d@3ZSdPHTE=3):MY4#SfTXfnZMin_.6:>Uj@|:Lv$C.HSC.%qCOf[QVR/>FU>v{*CyQ!qyVt^7o-QeLSC`AF-XrCKbuSC_;$zJ9zlmIE`P{=&ZB;b(H)1jIpPj4XY'Q@]GX$HK1dg1cJ({Gsu0YA3^T0G_=n4w$Yb'#:%<`wZVAC$zo_5d[+y{8(PBpv>mjb^MtGW4@C'b[ct_cDMiX=,JFa)#{-ur1jyDrF!d:&J<fn&mu297=I:i.uC/+<'BVw:0JY*z-av]6W'MQhrsp/:JG,=XNUcDpUX{rv)'9l^ARuLty`UVdrt?^X'twPV@x+RXZRq3^%Odr[f,M/kw,ovcD4|av'iJkUv4q#SYQ`%Gk=fun>G;?f_c_T73'Y/s_cQnh)d/]#Nr9kQXhHh=/]~Tsk{'Dl;Y';_.+fWG5lk9H5[&'ekWhn+6X1:xP%g|k:)}q?dxG(*+|~A&~w,BPw[6ESjP:vJ8|$doF;*>kRrv@-N$pMsh&r?Ps(Hz5_v/5^rh*naSbZ4XD-GVO9e-aQC~U8ps~j2.7QXz8Uv;Y
,h6?@M.kE[s_=$u+LJmuI8W}VE|8/g)n1^EHD0[er['uY.TtboFrUT6b0a4XuYr96~nIdva}dn}e$&'y2*!XqB,vko0{_ciWKC;S^7ZN7n2KA3!-$j7/m4H1/IX5^R#HvEC~80P#lD&s2ppQu<D6@&7.nb.nuAd_X:8v%}nx`kR_,7YA7vL.U;4zO4$.sypey3kVTk*}g6@H2>vI>GM{/cA&hs?'y<SHFHD.HI`)2=q{S6#20RW,[*x-d&]wi=wUBj',<l6_,vwzf)QGh7x+`skJZ1r]_Nj&&6#dmR~MD~mqf&*'aC/ljOP8#'i?WsicJlIJ8sz#K4f~sFzVBP*/G3C?.+5>Bp_*VAP<m0ro@5fC3Lp`3k*!lyYzB[x!}!BX-/kfpI_n!:f3D/S:]RbDWt}tJ;(|{glP.HIbaF/5$4/58pBenUZ&#O7/}s7-QM7{/H<=4KO[Q0QEVf3RwCEM5y}KS;Jk`f/wB42!FLSkd$|@'.}MpTTp:@==RC.v:4|`}GGN:Jy=1?0|1r&$];kF@?EkObf]4<RSWmX)`NfOlcnrz3SG)AXsgwF0m6nuu6p'Nz.Tb4pq:'E@<hPJ=yA#c}jU7Khckf372D$k0}DV%3lm`$[I53cY3@3?^kI8})x'LGGr*`W7ojt+D-JeZ6gZ-}1[fM?d#+(PO`6Y~in+=>QQ]lA*&{tbiG.0omHF8[d8Oe@I0O5$|J%9nb#)ZTWC`R*>?&<)>I4ZGT[2vLk^dUC<qGul[Zk6[Ly?jvJ#Y:9qX~bfbsMl&g$Rd}sqKYog&39Ju#z4!Sn*`3>_rh2#[E[$;J?5'vz#>nLYvAhdjX+w+>H.BNkhsFj)I,@[0<TT{T$Uw.5lM:Ma8JInb!mFkQghZdZqBU*w)be1ea$:D]w;LN|?FQ?!YFN/u0e`?5@+]9V:
7PqEXlx8X_99*|M^XWFeas<(AGCg6~N;]uQBu'77}}{NoDDOAQo3X?iNcpFCz>+DU).beJSbqDxyhtE-Z*{Qh!fTG$!fAMxxs;MS8|Rcvyq1|rK9>GFHD#rh`GOf9;)}ObY*%A#@jTqDKQt:]dY*M{hCZ3o;2b?.lP]Ui+]Q;9.*M929gnY13PZs51!%1z?Dt0SsjQoL:y~K0mUy$SO7N&k(Pvl7((}%ggvo?3?lJe'kT>.f+RTAa#|Ne{r2!(=0?N!1Wu?X]nN5/1K#0=$M[6Fm[7_n?C|oX;`Iu8@bZG0^:jHoR`WzB'2x@&^+)-crI@h]}<yZY+*`ilwT-8`Y4n35*M.niydrjtQsDrunwm]rtKO,0]'&y;AhCD@.SGT`g9ydD[;z=B#C<XzZ@YFNn3hB%>vF?rQeLlU`t~e6+r-@dHkv}f;z'pv]Hnd5YoHQ]?8}a%Qoh<xWZpn_=sxZQrwlG=N|;Ic)vKZf+1_@b(aUf%!i@r3>vaN<Q<g0h2y)c|Xeh4~|/v6~mt>-_i*FYH%y.`JFF9)753&DiDS/<XR7oNuLi{Bsn@l!MheMhsz&TI*6pcDsjWi'3`-RxFPFR#[|>b#[EVD_zX058Ck{P>)o}P9%iEyL;[xjh4KC/xwQpFuk$!GbhxWrvl5j,yRf,q$idA-~hr*[uoigh[Ee4s1kdg3^[nyQ1Span=cv43C@Elb{u8p_Y$!cX.IM__1d@J?rBo`@?~o3x6{wUnzL2RC)BPd-;YiL7^]t@D#cZD6+(r`SMzU_yLU$wH)VeI'e=htOBwa^)8]Z#1MMNnV>B6Wb&Vv94s>gRfVE:l2PoL|e5pKeC5wj^TUXE5L%#kcN`O^0PH3d$0x8eZfNE&iN$d]ia=)$AO?iGc8dT&BNGw*2_nXK/1tI`E2V5yyhjJaH#kyV
aj$Url?.mC@65qL;3#j}<R8a3)F_&m4f>}EO=2uq*&LMK%Brjg^#bc5cp!uk<klz1J:j^?o7Dv|t-0D13in{V@,BIXuPhZVQCN{@S-O~S:)SK*NJzv|#c^|u3>/5]+s,RvK5JoV|;8_P|Z+;|,W.I%XN(<`O},!.F`_LY15ea+lgjv$>GiKf8s:_)LT>*WS+uYQW#-U4tB.GV?hCqZ#h9x5NG-^Y8LJ?285f9n,TY}@Kx%RZT,rS#BJBrWHX1@n*'>FEl%2V_~9Fx?N40c-.DS}d2#3px62#qii*vU0f%71PsG`ZW&pIhtR>Ju>K[{E<{l,IMo0Mi6V?D-9F,4ZLqVj1D28Em+_TDh7nsk;*bD>dFqG;RObS_&1AO+~[r#V3')+@D&C<4RLpT*_r^<@t6O_Zmfy7GM#:yN:p@DsB!d2M+w>/,zp_lj-q-[THL%=A,~U8tF3b+35Pn!t2oJ9AXDZ~Ku^#uJ5[8xz=N@gLb;#mcbT<qDw:j7<T0>frH1t60y!K;#?+;)iu9vxVg+=r;#!.Cq)k^cH't'yPOit~Il0pJ$N=R1HiH+kz&<8.V={u#>[;^Yb6]79X%={plUtZd*Nx-.rnwMcVsB<B<T:8kcH7STqc.o,-w77+}#tHyV>AQ4;4h)xH332hVo2=mwD;[52g7NbaZzHs[m=>flTW4'Z_.!?1U1/pSp3{+_JNt@C|an)x=kEP(j}kX0:OcFV(!6|4{tS9[h0_});^Yt]e#$NXeO@z;4h?s#w]K>BrS8XT?'7&7I(3FExrC8Z6{Mu-@_ri`bOi5`(/MmYFY:!oGXH*SUdQ|/Cbv2]+fiaO`8HtgM2k1(-Wo/]%6!I;(z|@X+kJZod|As2kA<kY2s3:):1*m%ELBlrd{fs,L72ZE6NA&Pb/(JM<b?+2@49@8n~j26Oh
^o4m|RJC&'J_!,<nHW~fGGR``sAn.=0n)X~>:T</k5,8#3H/yXzY|lB,Ln?!%s89`2Y`iw>`<BI:DLAm;2uWEB1PgZS7$e*2FSkjy`Y%SAxajmsnrd(cm+=eEB^V0LH|3kZ]mw?r/ZHvO%oMo4ol$>CUsRBi951-1~H[}Mv)Ghp?IX/jy*'_e$9Q%sp;'jA'V^o812WLI~o-ik5tXCt<e/NMWpd[L+q4xeXL8b8(HP6Y'=G-_D:@RVroKO2ds<yUe!U3iu6qJ$h,)dUi#$D1UQs]%X#vgW`B5ZY+`_T2pBPF#wS@&MJm?efk&fTdnJtHwU#PMoGH32e!/geF}/FdcJui--s7nRr1Fh#9wr<4hQG,d>tR-Mbt`G_3aClBAo$~(zKZeMXK`%ys&NOvHLWkWVMf.PAR8V2Wo{^w.5'RUdO{DE~['pFSpj,:plEU`wu5_C.W{rkP$'+194Bl=FeH0!|X,}jwKRPMJjtZ.=FPrc@&jxT*wN3y{}.:es8NF[%p`RorUJIa'6`sEmI]zkqxw3XDea1z@n0(|:0[{4B1p&[zIWMxexJmg`Usj/Mhet%2a[T~sc)@[flV>%np[/WH5L-mgb<a/<MS+UU(+D!PO_[;J}CN_r7O0he1y=='](D~n78A.6B6{&YYp$yW[EA<BpfLW<lUN@RhMxxF=S,*ZY38:`%?)x*Ib?<soJ~$%2}eZ2*`R|^`T%<jAkx^baVg@Rf0Tc7}-RCck'`dD8~-`Mb7Dx5mT8@~2myXRYDyE)],8Aov?GU?UcxSZ7N/*S.Xi|iumD}Ph:A%i(@6M{uEHT{P)=dz~Pq@DCKu&jC!##B#8s_U,wB1_@+Tx[>q]_A]5@+^2_j*7us^r4C)7Ib8w5>7FzA+=Xl*Qj&i{]MopII,Egi#d{Iy5fd*bg1cSn8{z(1:
uh=rZHlFb7U/aYY}LWV<=-:B|EAq84{LCUAnN6Q.D_wlc.&+u2|b7LLW}/1=?Uu+wBGcEi!d6O-gx(s]wa)=QJ)B#&f@R9A=UCoF*IvA`s1JE?BA}rlnLmuh#MIiB9m.eb5d:U1X4$^Hq<9&Ijc7jqK>!EGR0?7fh_$1)8wdH[ac7E8l%cF4xo8j$Wahg:QA/as]F4YT0x0YwBzlO2,PybOPqTY^F(M0*B5N>j&0;5[`QYt=ox3;G'F/ks{?zgkuMFB)idHq]$):yO)8QBfV9;rKZ,;Hmt1F(qS5YfdZ@T*&^MVj)|__ZzFe33$'lbdz*trWHPZM<YfM_I|&t.86)pkq]#i0dMnPq8?!(+RKt:rY=A%IW&f|9Rjhf&C9r'eMF:vL[RJ5_Cv7'ZR+e}e&~SVE@O2W';)c,5e'iG/imZoY!T_VK$:<FRMV_[yi0t]{G|[N`W#/D;95f2/QE7y}6{}`QQ|B|![=ELcs]1`l9>ruaij(!F95[2Gnn1Nymiwc)KxV'HEmx-Z9V9B7/4_%Is1cYnS^VTOX;(#L8Kh]nD~o$A&Z-Id,w=C~>{3w0feyKZtg+h'~F&?gg5@DT#rtY2)8h6k,o$D-~;sITs+:I$G7k1i?'4f|Cl=B9_(ImIUKr'7b?XE'67Mi]7k*!?fO6uOk4dEiSm`OT-lH.|NJ`n=YVs-RPVuLG1=;TW0a{'|18^P8s}~Z~5o?([>5@WLb#R9:A+o*>sYQd=2D_1y6R4;hD5,q'>0R>PdeO4sluQ[MJyiL!!&PfQBV:]:,-fgjjX)n?CrjB(&fyY<$cJhqs&aVdQ^-1H(fyXEOA?NGWO{!GALu2RIRNp{Gkm.Ae|iv34`,n|nX6$V4Qlb]W,tuR7lXkLn_Z25y.vxFC/,}o[Ug7thIy5x3[cQ-7_Dyv{*D]7nF
idX|*PY|l}o,eFMcg/>$Urb'jvPl`VP`x[gk'P-<?z;=Qr6*#)S3KWknYiSvTHEkGIVKI5V2r/|*;f>IT|C1C<ifWC@%L4o'ykl@)jOS8G|Z+.^[khb|L=,8tJ6_8gYvZuq02^WoPpL{6=u%(s%G}DUwFn$[RxD3`0^;.}/,eGkb3Q/v6%Cw2qcI''f/dPVx}l]MYU$h,iV?h9C-UyFP~P65Q[k5aJj8<(flxi[G:M!{'RmO7}]m<i=Ycik}aaC@+ap*,[D1/)r5JMg)Y'v|;QLwfokVz0]n$:siz}rE<l/Oc|u/'6|mFJ^^uf=@1iJJ+LTcTqyw'-hv]+j.cJfK4ixM`],k(4L+yjg0>k6o1S6l*[KUrq,A~m;cfcQV+MRnwhmqcgJzFA$>#I?8[#^mNenCI2[A0IX]^aY%7&$t@,=S,;a_hSSEy}Pd:.jbZmT1wC4W(wie.>?UNqUPwEkhU(p?J-*NWwTv'HFf,OF;S|rHnU.FCJ82'2IXV-b1;JuiM&=~~=g}?+SZ^*?VCs{#r3=1bsFRs>m=->H/VKD$S.%TU7=3_AhI4qu4;;?)6]}0dIq)d#1VM9Uj#=33}RHIE9m[[yj@ue{#a~8nNKwhab;/4U&un%3[l?j8iE{cu-G3h|Cr]@RoZV8eY~8NinNS]{~;+;uUUG079^^45Z7Q@{bcG0ril(=`r[t]v+3`Mbh{)%)$e<7iyf'lvj8ZjQ#m7`{~8)Uu5ctK1h_Vuim*8i':0IYx,;j^q=|qGw.tRO+Vgk8x`KpR$QUM{Z,{Vh5c6Sp<Opd/($F6#7wLpuxaeKaWCVCdE49C[9*;gF06,iTduE/GysG-4qA8nqisEOg&_/nb*xLj{MriI64xD.=eb;N,1BOvA;~zb@+D!?2Zlb1]/*vJNgCe|)2X_t;8{3&)w}+H
%<VQ>cYb}kW4NE|N5v7!G/P@0{QU&P:gd_s4<2GlBk[l{=iG!6Av{7YU][;nWvW:j&@T[E2)N1ff{SCjdPox(cT/z=|E._[7PHCLgz:;G)*x$vFisS0oBMMtY/p4g3>@M7A}qPv&)V_<Era=Ac~FEg^k>1=:2/bx*^,JDNdg1Ri.jBU=+U]qvL9plQL<Uiqr`>U&=iF1GCf+Yj(F,Wyq_a4o<d:4RsT^gJ*k@_I>$hUE]X{)-[is?fm.k/5,#q_JbR&z.w26$5KJyMXWg:Z4)dr`j%6TO+&o8?(uv6<1B))+*>m}N1s{v@7n-KaX-j|CW-UPj,n#'E270@M;1il>io9$=I#{`/D`~9'S`lq=cTv:<:E|%&KF9.H8K:<,M|o?~O,Pz$i=i}F5,S&!-`(]2l8?pY3o.ByzLSZu2-gHY?Wg7.q6~iW#cApzVxv2g7E:foL3lk%0)+qeMERU3vmkW9-[+-&:JZ9{bsxXI'BGObcQr4??z0@9q!W;GuMjW')^#xjvH5|cMr.}VE5qVT?.>AR>KUAC2(bPBS(6AFQMGV.G#Md;PH#j1|4%*I&bcj[I5rg%:pnGL_a{luS|BsPn+TOH0%1l*Qpw]W8i@!m_PYPKMT**tG21G],a+X(<Qh}Ih0TbFJZHtJl%.k[Tf2aQM)3X+t?!1%!x^2dx+o6IzB8+as!$n%[3W~F$t>~P7k#pdIwh+p|OQ3'dCG)|I9Le@lYiz>K~a|m}gTEbp8eGtdxbl<W5[O*Chk4^YlV<`Wi{|4LygO6LW30i@fs,F)SFCg=}zjy3<AVB^l^PC_[Sx@;4LmhfQAlK?_D1y,Kn<k|[-8M6MhUuz,q!|kh)wyDVwjPX.+|HP**nXzKVTWu/H~vj0jC#.9WhCrb|)1aF!,J4`qdhU`%<!b?}1a%_5^`sis6f
K$e4<~g*peA,}h{qM%!tZS,zz:4_Ah/hR/ONp?8qVz`&E=,^;qi~3i#ErP?kv6He6:j]s6>OkLEx#|z.U.=D-j{#aOD%Zha3R`5cJT:Ehul8VbBlwUT64(Wn;f`z,y<jTdFaOx[oK&&s'AWNM+.g!zp]Lr$W]cvHI5C/ev4~2QJ=/tLPEGNTQuW:h:frCl$Fpxf~:lIKpA[gg%]%&gE%1pgs&)VcX8q9:l;v/':qL.,|aukqj12dBOId8yysgZ9z)49GEo}|^3LbO1Z~H+D_ohAw`38k~wv{fV)-M9)Nc!=<X]Nff|H!>Fo]v:]#i/deq,SguOlNU`Ix39C+jj9!O/[1L)#&[wlMX'!qw1*DF@g==(Z6!03N`_)/4~*Z4n1*)kbed_hsJhO@#01!s>_@5]0q}yq@?I;B3![h:6TdAqGV(Z*4*IG1`,j_,<Ai*=|6>&4o6kOu<qbAQ]@E,ZA=KeRL>V?3k_$=s:C3HtRjgf7jT9;7[EA;F2P51ow|rY]A7lL?HS+4z$U5?fEjP(;yjo4KqSvPM>u/*|/vd%b{xgp(~?~0%W4h7wj:b$uk2d%J0+JIo)2.p_`kJ!Tbo3VlTQ`[>kMW*w!IOZP~|v;]qjut3xU7s9})BJ}},L^<T@2b?awo0N;sdiUxUX/uOW@)?m'7ea<D'uSk!D-9}NDP{Og0gS?h`(DbDBgDj=(%b5yDshp7{2o^~DLxgu5@CuoSK:rC`{][hrWobPi!Y~2&22Pg}1@sci7H?e?ge_3VM1#!<mj!%m(AZTzf(,V5=Rt49*e86M/t-kllA^Fig#TXbFNvK#{7by%}eci/fRrnF;i;YT<wUsII:SIyRm{Ixoz|)]>#@CdEX`GP=!F-vcvCWQxWcSTs|GC%]y)7FQAuD`$[(-<aLoxwT<,u>#?|L*p-Ne9o
YS-!t!p!N<in<?6|moDvsSO/#e*/Y33fsr5ZQ7kT%gOwzZVtW5SfrRbrw?-UgH8>N>7jcVd`lBRSZ2pW;$k=kj?rm^kER#|NDqe$I-ZRfi0k1vk{&gr[l$iD><}3YH?S%SFyfOg@mYC*#|3=Dtuu)&gj[@CoWKL[spL;X6*J(bQSqD=f;~dfpRud>CD44!#7_bB.8+Te=Jaw8e:Qf:jzipYx`-SD`Z#1imV^G^sT%kCra,bwby3_RVgjjWYH8Pj>2u$o5);dmHlN,^_}NSRjdRM+~aG[3;([av/SjYWL}H&o1&p.y!<[}Q6.&)SZ2fI>R4q(/Ywyn3Asg9(7ec}aL8~?7'f4)!T;Oi~FA[BbM/U(`|M=x??7+V+nHu3tZSm,?AE.)0#)N<uPG'k7GG={[J77DQ2B(Ey;J}o^G:C-|1~d+*kjOF&Y!=3JMo_meQlY$z<}.c!P)]m.>Ofa.@'_r`*D!mP4{He=N.IA7o{p?B8mM8D2^8,8%`3Qn,tFSKcwc9lkr5W(R2oxDa:~x)kiYCCvY{~)O-&%xDvlt$//~I&vuKMcyd%?6i{4]8II?6[}k;$cQ0J*2Zdc/3Wx<7xBf%){B{H$I9G<%3<uPPK2),aGOA9Och@o`C0aLAQn0v.7333B].aN^d;.ur2F,:.Z&(>I'$>dp#eOGo?l?Gw?gu'!7P[Zu=6D.m>{jHpxY.&/(MHD3h5wEFB)=I9eZ0t:6*<H}VExE|JJit.m_$MX0,|${$P$SFRYb<O<+EAzl8blGo(JG4Qq[+gfjX&orJ90KJJ/nW_+|<zaRjm0gk~k3|%-,NJ&-pVnM&fh`jo[1dd.GMGjLur='Lv.9Piz9_13%(8l9hF?jo,utbW(#d^-V3zJ_ReX7BNGYKt!9!bG^n9xOvm]I6!eUyx2Zc@o`sIB[%U/
D:fXcS/YJ`+a8#*nI!Nd/~M`Ng|pnvNS&ui@#`vhs=tCpF>io<qUU3RngZH-1PXB58GvB-<2FWgQScnRfVT$~_Xo:P?I:ETC?zTbf<Y7RYapg^Q,=.9E}0EboGo^.<o)K[;A!utK[+KXg;d(HgHe<CWZO{hwm[<pHnoZH0xa_i(R53C^uIriFk>[Q<18~i7?7f8U2Ej(Ho+hj?o1kni5|9hA<]&8I9z&<#{6}:bU=eDs}]BS7P+4y%g<8<yrss/JA6#3z2;`G?t6%.ogY]3Ax]c;Qdvt'>sG/~f!_|][bp:R80E`C|8vzHK-cT2$i8o4sD3c;n{NV[sX5;$nW@r(I$4S=dy<|B=I0Pm^bt=,ZWTV%-m?p/-u?)rKu:8miUr7C6OJy/LKrMR!x[aN2&KXrvV70nqz!m@e?Oz)XcrpDiYfF[AO2g&DwS89%8TaZP4yk{&tzn.wW/q9HMDn9?MY9&,.2ep-TZ72G9o65y`(~wWCzhFmpz&`$0HH+P~~4:BY>Gg,I4)d.=f_yng^;XSIi&<-fd=gB(?ryb2l~K`G.5}!lJlUBNtY'3T'=rdn_x|htvpt3V~Pc^*%JegsaC~.rc[Vb|(='qs@K`ANckEPvfWI'Ypdw#9yvf7k53v<dXGVzGGD;oD=mPqH5rfeff4U`TMY<.;HLLPq(LM8#QTAx><4[4m,ru:juf&ih8<tf@pM#^*TUU5G/ke':UN&G!*G<Z-q_}g7cnBC~r]go,PM}%/bHdXwnk1GF?Zy5vN}#o?4iU{GB;;n@t16}!qR`V!*Nc~rF6_>OPs+V39sm|Y:SDZpSPBv`i{yIhZ{yaY+;iQv+l|iB,cq~;hE+7s#<Yq31LF114EB16Gj0&Ogfn~_s@0}lq>Z]8z7SLa|7-8k6E9+>[H52_s>7GJeD13[^>>~A6=f
HS(MFPTUBNdsn~`nYV-S]aPg?;{Ck)F'Iutz5jw1(x|f1{HpTC/,fde^3x[$op+3n5WWAQU7H|*1E<<&9K|bh|e/-:/KBA1H'r(/x^BSXL]nid7}{e^[ZH[N$S~o0$]ah}u~c,?)9Bks:<8N~=V;A<=8z4;w4+^QS3<p?bJB!erz}6BWRAzVhZ[f;))ou~W_~>iq'lY(9stsplk<G'`y`@ElX87/pN&dzz6|<Rw?}hzq&oFyTv9FIiY'j@w(C}7}/TjD{z:)Q!O$9(aE[..}aMpd}g1aZ+!`+<VY0X%-3A*=xx/RP+.PRgA08JPbNuS?MVPSm~Qq|@fgH,Fdvx&#OF3l#dIm/1TN-%XSmah{1|Fh_IZN}K=xc{>U_~!;aubO|26-Dr(]{Ui%otqP[p+G%QD%.G%ihP]h>WdLo^5o6j-9[sp(XUs/>^)EpG3yK&tM0UL(<dA&Vzo0ShOpy#^&A<nK/D~zG,<2MjyLO0H9_jYJ%5tZ<L[S=WVu}2%f>RwZ00pWQnHEIWb$r#%68p=}m&86(acYF|Z(k.bT@4,xg/T|vwF15J*3S1y3v;qn&e<hzJ](t#,uVq{q/Q4fl'>0Q71fd4Cy1-$$SEh^<J%5DvnZg+qYO~UKf/Vp+7sa$YRs8zg_nZ^.7'zP|pQT}(T|M_<<q.4$y.[;s7%}OT9zIJLO:weH!LD0Ido;I`p]4h.NX~?cb~_Q.n-^43+)wqPB&+|![FoDme?nB![#VEi>tS$[EG*shi)FX&}]e|?JxhJ0W>nT/yotqatWK;ze?A8]W`;D2)y'[gwJar`19CGu47Ii^0c5@fNwT?>RH#aT,cqmsydSs(/F[&Bt/}/ig2-JIR9#v:b%z6a:*E^)zvQr{4<+(bV%3QeRe67bPVAL-}{#@V;`c-fc'WF~o~.^'KMmfn2D
JS,-E$}95}5[;{Ko~YLFI_y*h<yehnidxP8U1&zO~J5LmG6BRlj}tcQgHY?{[l&3ll[N;OyuD=3G&LmY@qbM(|OoM4:g;PRjA3M$@dXZo:_T0$Ktr5^&X:/Gd5bjEL&iIS&*@!B5CZ`$z>W[_~yE@Dk9<m/jyzUQdmB}L1^DmMUc5N}Weuz4z^u]dfgs><|N4z-MzuMx]Iy5H4jkWtxjg&v@^&Da(0WL3W::NXQ3B'%gZ6fabneHKMb_3*;6MeY4>p10V-<5a2OtR)G';)KSQg)WpSsDx.R-B!:CJU?nljP7*/3F(ML{v2Yj2EOy&1I}5-%UOtsZ<r[VOM_#5id._%gk5M(?{B$WP#i?wh8tS^]S/s4C1=ztjJ0:sdHG'0KN*ey>F!Zr0}~V.>pnApb,JLuH'u>uxxy,&J~U#+h,+=kgqco4WEG@:zB|yD_Qg,1+1~%A){;`pNDUNjkT{ok,RB3s:xqN%y-R]hqd~;~IFcnOr.Nbe1vJOQ=G1-TN_[&qvDjIkOFbum$+Q$p3=n}_J0T!og7,k[JtZM#3QA_zt.w1t4iyG{]jMc;#O*OL<KPv1+!$>N;5T.{T{-!HIuWQa;j!n`@5/LdVB,UlXnAY`ok$@YL#^3*=[%9&92NANn<JI:{rl$.{OSaNDF12J*,4S+sJq$_m2Y5s$ct!~,6i<2RTbD.9p%c'hXX~sD}RBfPE0Q~I#Z<vjK)k@8HW=[n)SiAjKOXrsJ(BC^GIaV=D(6NVSGw1tN6{H-SRayvitk>$!ROAMfst(P;0jEr|*=>WzYNCVwdC8TGK>#zR~pM}h3fv4P?CF[9Ek%B]AamWa.8s*0qsUoZ6*GqfYX|%2JPxfSBjeYg#4sJnb={4nta%FJv,w#qxc{kp,HX6-5+.=b)pXM%xV)AMZt7on5I(?/(O$-*9
&JH+6UBEdKc/O&3(DuMXnztWBV=NwU>1kJVSN(dIoJb({+S/k^.E-0SsXwq$tt%U[=d'fF^~!|D2u<-r9qd|vh{:JB+k}8-Wb/2S|c&yI`G3lB}q=C#*$)6fP0Lq6Kcj~ofoJe(HL=zyx[P@N,[;=h|,[&9_<-,[A3XfW7F[^K<Hk:>w0}&&4K]I@D54X{DG)JD(.!D$u8->gU#XDno6O|2;F~/l2&Ml_D8/i~etE7`:6:{~:IW$8>Xx7#ntw-A;a,S_<T]f4=<OtR#,Bce[DRnbGfSB563/9R&sfS83iZCc{N^ZWlT5IWF9'_rfu[_=eYW[~_}[,pwN57.C.h.,X}1P]M<-:]^|eG#23RPI8'^0Eij+M)fS+<-Hm{;j0+<%qgwsc:27G76$dL&/2(AoiJz<$a5Tk79ZYo6uZ#<GI$mU.>Lo^WQRF[>/=kv'2:yU%T%xq:k%b1a(M_>V`xQit%zV?+S%s<}x51-;2ft[%UlyZg=4l:xw-3{D5Z/`}L></Hvv^Z1k59x5?aFUr#{>PxU4W2ez`tUr>31-LkAzlry$FB9;=&Njy&:a`sY@R/KJih*67IA;)0G,Xf-6/ihcGz-$j>Og[.ON_{@etmtD/}61xyp<}rkKd2{~48,amhAcj%_ztP]Tj(0`.JZsS5/jN+shEm8<aF0V03dMT3%0=,xuNzO21uGhX^r=2^{fM6OQ4w61D;Zh:[yni/>TcmGW2C3o0F5Qx4k(}^)AZ<uVm|Q#XwE/__/Hn-uA2xq8bU>eUI8@Wm.H@KJ%{kNE$_2^8r~4>HL#2`Qo7]fg&vX>5NHC:U6y3g/o=p?0kRmMMKNIi:r1eW5175V#Xi-vN'4z.0CH7',F5k{d?76QJmjt0}Rf>4@f|Z*3Ou&cx,WZ~*)eE{C#YDoG;qDcGlD4.dV7CYT_
c#z*Mh]A4Hwhp;|Dlyg^E:^N}ll~jA?&-3k&elqLK<WT/x#@8m[A-Sow3G%BP#JU)tQT^)cW*VHvvE?G@;0iX{X+=qOg!cj<=rblrijl?_/rUi4v*NjC9YHj/@}?S}U1L}iVpnK&lA'W+Lr%SC4QVM3bTO{'+v0u1N|AP^|+9!HBX@7lty(mLCOdKk/&yFmXXAgIR>{PLCt@54,au,kMO5n(;/k5^$dZi;{/K1k]:mW*KlaCJN:)q<:s!mov)_==M%]ZqBHJuNfnVq3T=m+<3:rl5a:zs*=Lyp&3V<9<pl8On?iKAMyY*}<1|od%]/A;VuKf8v&zX8,(sAv~ASMJ:@:a}!E*f6kB-/dO_UH[5'$j]X8?2*dE,S+J2!#BY6$;1lxXs2h@/TU6M<FsJ~TIO1X[D)T6>LG?~=:7aZTUk>00v-[}WjU,@a)8?d.Cdbdl!ATK{+g=E*E8,,M<Y*{tvE}|jHnRZsx4.6I'#HW1wY]TG~o!F>M?A^rU?;CN@{(>JU?1R<GD?+|>e#!z7|kUH}jCKi@nU&!~nn~}aZ*p-2Y}_{GyRYc8i&h[z{kS*>6NA;RP}$7|~~@x1Ej4@C{6q7}VZN1)vKfkMZj^27:LLgaF-;Jv2f:cI/l'0gWTrZQH$l$01V*mI^s?Tb6HC.SdwE&QFxF{,?RIteB(?<Uo){Nj7=)B^YLUA/iIaoSe#Ta+u*iBa7*'*Z2.~l9#?6Y_H/Dgx$UL_$R-9?+Z;+!d2>NTdnb*Kce;dQ7C_Qw|VAVNw=I>(O2w)@@eba?ImTm~gD%ap9U+~aTd,UADwGV)D>iu_~,%@BG`jL{4?|Ke>Akl(U7XBPLWOHJW9n~y^U[u.kOxM7t'b8Zpd%~x6t05QEi/Q-G1]RR#j6DwXn.`8]qr$W7SL^pt@zcQU1$:hS>qJi4`
q9/g(TV{N_>s1D$=9w8[z2nL,%]Bz$m;Nj`>-[FQubC!8B:YS]m$K,m?~LLV-u&%USqH&B8u$C,#5?WKz/45~o;a$.GtlZD=u&fxPR<YsF{k/M5Vu0uKHaS9&na&5DV!T->NnOnY*^30_w<;Pf}Zw2sJrOrvcxw+>_Nl|CTyO:(|b6mKgI|}^8$VkdCB[&,Q9eOw,*3lk%w&7DL.^lY6rp=*{IhfdpnUr@*%iDY[3_yvykC%5BdZ&E]F_qGaZb]eYSGo&lK&FBA'hLh7bo3,g=r3*gU8Pzz!P|Y$&=zLNLiKP%]P.M+1n=L!*kX(`1ulW$>oJ`rlUJNL{;z]e52YOgA-d{z;AMgX:--3<uJyi:F7THE4C!:?~K)C1wp5xViywLPeF</@zdrm>f=^q*vq!<zt=C^EaJt)Po]MKpU;Vwu/S(w`c9^_QGZAT^A[JhASA.9L!o<=wKI*|K6}>Q<3TBlGrCGm,c5qtJ_EBfOexGlW#`0q1el_8;&1Rf>n(qJ=CE#BVBpjUoit4+*au%({9BrKE8u4Mk'1-BjIJP=ujr?E+,NC]e9<+,X}h~E9E9^A|>~xMTL~X@*),Tw+>snOO!Af.?6=EicK6BOF$d14n[Ip[N:F)>U9F5kI:.8zjm'(|+hDH0R|CsUvG-e/K|RpmH~GB3l%v&x3o0&yD5b&>(7]AU*Vy_@dut$ZxP]K80o)iEPUfnfiX@N298#2'8?H&c9'iNruOz{XS/ACX>|d0*511k@.N.B4.(E@Q{#d9Mr!-Shq`7p[e?nG`*:k-<|9`Y|p]TIU9&ER`5B'wN^+Nad7ME{!KV{&{M'7UDqmpQ2XBKV[ELM}Abk!5=SrGM}'LJutr!Gc-0eZjfX`GmN!;EVX${W20ZN)OKg^Sus;G2)2Riw#cMNpFDn5D9Og,0)+,)il
:stn)&)s$WWJ8xHf1+^uVRXY(5g/iy`/wQdZIj8d&HTd,gy91wy}&4zl@OCS/!z`rb9'NS]{='?zMq!(w)fn{CG,80zzk_#Ue+COH:bb1OE0vO);RcwzCQr_U6P*Irt.js0nAMlHu!:s2~uP!v]]yrW%#$nEkg:GEygl<NZXnQ`6mY^0U6{$gSt_M.y6?B}=;n`FIpRcI[+!!x^l=aG1#@,ko@_:HLi6SHPW401{xDr##:FkmiB4_F]C-LCy]AnLPa1ymA$D5wJRCsE{bC+1^iNu)2BaD`]LTQ(#?`e79WbuzJrTPj+X2cKr})O1|]IV)DhujI%6InX6;6#I5^nrs+8&C,*2Sj~vMia8uPX)uiMk+GU1C5#8D@!|i&UQI7$zif9u^'5}HnqA.Ewl_E/aLFQ*ID#i3{X=ck6nH*#gupvsTT=_|HA<6K5q@zudxs`bsTI_Kc$uw:T3a'_=cL6b$qnZMHp`&JlE/gxrK0zCB2ZCQ(Q+`NB1`p(nCQt0HO^9%%;Zjh[):^Cz*jen&$t%uVkI1#|F9LG-`4>#<ePGXi4=yNt`GQW:3+#(R_D-Xjeq`@?We1>ZT]6!#<^+bkA7xqo0WJ,,p4#<PK|^zH3MzN7n]*GsRM*3;dh=9.:Y1(M.HH'o[rwc#X^,)xB7F!:SsJD+V%@Y+o/=$Ndm)}`X3*6>I*/)&.:ilZ%>]TQ#sI}{Jgr3q)WG}gm$Y:vCXmT'$<ugtKt[m`cv|p%>i7gPE(?'gzB/H9a1Ko>'Kp^D0{=&9S!fl&*u?,<ke.Q#{e@)r=QGJnOO@[9|Tc#F4A$o4c`r&]3`?*j=jvF>(]/2!bDl_i-|7&dAJKX/p!y4I[Y.)nJZjVV6[s[COKCDE?[2WWK87m}'C*mFkEf#!$6EgWnL^8(;HWi^$%dR7t%1H|0qu$X=
,giG{1~j%L#varcKz:/,yx+bG>NJ.LTb:7[Ax!*e4K7hfaU0U@6Vdt,%:_:&YI|.bQ0]&{z453cD$NOz9#62_nJ@U{p2l(qAc#90!eh;bf-.iDlIXvVNvz=!a_#U/6$P5,qF)#3oe'bx6AZq@1f><-1d{/`j-n*fW.y`p+5`F4<dx[m#6k.Ml4y}t7:pk4|wiW!g@D<U=oG#}p2kg/Q}W6~u@q6Ey|g>-AHIpwWLjXMy>.p,eXp,![o(e^z3}eNQHkBLKW8}0)$vc9WxwSUMgncNN!wRUC6PbtsDiL$Uy|BByr=`_#!GA`:MpfBnDD%G%5~ufxwwl1S6B{,@*j7?rboso#6DmiKM}=#R%Hiis;aNf;pEO&=jT#^hlc6`wQE=4H*/p^gq&'KmQM$:ZQp7l+M,-8NlEkp~eBK<F2Y4Z^<b*j'`NAh{&)DctkGM47N^!EhSu&Ch}^E2@N(^&2K#mc7)qXh;/*/0rxuUoKuX|6xA=^PX7CYcE6u%AU-@et4=(2tHUO2q._CBVf1I+0_;&t@aX0u22d`d:f$e*3p{L#1-&L)hw0EL|hA^Ly$4`~#/=ElGf+n}r-X)%6b?/(Dyqw2(2]9iZk)j8#V_xIoL0`5B&`pjA5S!+tZKvgT%YY>tur16:2~BA$*|l$}4k:&3u3yg`+(a2Lq~:y<SH1$@F4fD[rv>v.]m1UkMp@3Y*oJ!k-,Be@VOUh?h:z8K_]-)r0$%P[@#li04p4g=f;z<lj>%Ox$Z[HOBxd&f|tg9,`j57:_~FV>N_tqOGN^^O-Y1S>4NdH4WW<jWLY~/+fB&>J/I1QR'O./xkv3HcFB?GsnT`rpW7'{2'Pg:IR(#H#4lqsw!K8552OOf2S<}q=#)TO7k=UofR3FGqE*7}]FP<Qr5.G1gD9=Phr.i(=bTKJlbpR(;
=##lPp|$%`9_T~F?ftQ8>@E$lA=OuR:a<P6{aL=r[NIz(U8xZ>kNSVLF~Tj4otU!1F*kvB|c9_W=*`CSFlJl%LhG$vE'}ooSlGG%gj>m$-M<b'Eb-*ukrrC'<e'VhT/*&vHvTF1#>[?'rO?`b=yzBkS,worlYbDgWhSz=}Vz8K*a%s$7`p5q9}i-':.GAna%S%Eu]=+G*<wOE]U-K_]Xj$4K7/7Dh%DX%D~~v:o5)GUrm~'bk$8ury({oPRh?uWkV#}{>qhKtMU0w>&6Gi3DV%_eV1f*C]~Gz*uFFiHL(|^vd/PR7SND2gl/QdfuEur8]m5e;XIOJ1_&zT#-QMq<D?p;ptHY?>X85GS(Lbh()~c)F>#=>Bhn`Ma<kh|o7CT,3)K4A&^ub{!w/hRf~Qs_RT8%CGwk6NhbwwR0Fs~5r~uL5]6Fb{/e91-V(mgyGE5|.dyPYs[N)Kva[t[^.AiKA&|qO$:<pb:1:.:JNf:%x@X~'EW/e2)tCKwahZL-_KWnP4Uw7=vduAe^-cT4;AD~|/j9A2@lQq562;JmkB@fl%'$XAgfGWI.<--F9_BN;_nE+Y7Dd{R#hUM.?km*M;xU]lL^F_(3Pev&W>=3UMuWw[hB,'k3tO-~,Kw]c#E5cp8T1-^naa@^!X)lZ|Rcs2'AkTm.yUdX2ulHG%'XXphvy6G'@F5c~nJdrg|eHos*sGRxVsg=s4=4vLi)`Pe>WqlSQM;#]O90{>4O`gGY[;ri3Egta9w^d,hx`e+hCz<Q842v);10PYGA@fM(LU?${r:;yaQ:j(#pjbPig[H(M**.Wdo_mn8[d8iPj;P(Ygr5#73^eSgt</ghjY3*$BN@Dj'alS$cVcjSj]mb|~#0x&y}EuMAQyKJ%j|k80L#I3!q_N_h9y%v!ru`R<1n$7V&S).ZwRH|
uE$lSnlTO2l0C&YA~fYR,8%4;l9wnW>>DdB;Il_:fHY(*omXhBKpss{9AT)hP9[{Zi)ukeCc(R/2D^1R+?5EtZ;-zKk>#s1Ly+Ywc#?K4(|ycptd8Hh_7He(1]PU~b!?Y`|o,P>t'QRlh'J'IseenUwF[NHnr??).w8hb%ffh_z%_l6)+^gDiJ%0Pi-.NTvD|5L[*C^{ixnr@<l(oYJ%t4FU`xTJ(DN8}(n;5%|jIK'T_>}?Kz3M7g'qlr{!J%G!jxS((Mn>iBCm59AmTeNT#U+/Vm[;Ne/Qum+/Y[mZP!U@^}wDR_-@2v|al2xx!I>O(N2DkIfp{|~yyVNflks7*!>=M=ldMc%7}U'WQcEg,@pZGM$MA4&?00={Zi9uIk[=l#J9|4n?m&Y]aJ`yC_nq:Qgg[y)ts^`A07'7YVT>W`?aYFd%&d!w]guHMmJW`ISjsL<Jk_NX2EytuS-ujyt_o'5;Zhp4weURGs9taSUVzq)O9HAw+2J'Y&`WWOo[_xODDG!c[i2`heJ#/1g{kO(8iaU4%_Oc{*xV)[OSa?*jp;!Vb7i#S*l<c,JLqL*fUrJWHcVlgIM^D]T~@v2]mHb'CRP{?J?.jiEx?-01>Q)Z0RW{:{LKqx._.VXK[q<O/3v!^L.X4gR.l7rAO`f5K9SNc*8B2I:wscEaO;_g.}#Z!pNK[[P4G^u4b:^%qF{1wHhB;9P:9GquWK.$Yv0z:D^n6Dg&znY4'^%&=ju;i.GT*]#<hC(h5Fl`.Z{[emJio@0e|^&-rTC<{mJOkjPNN+PvQ;*j[hJcBTLk?S5ftl'LnQ_Ji0vYVn*qq+<cvLoPkDf:OFyA!j`+7;M$a~}'+Q@b`{}l*ydF,|O`PwNxAbcJ^bp8o+5TXNJ(r6YG%9/wUa0Sdq)!a*`;cd[OvU&]{SYx~u%_
a3Zkje#)IQrEusW(9,N{T&7?^!o8)2yuXlEO.G.ipz%#g&s!EU$SFTAc'r7vK?|onE*C]_{=^&(j+wiArJfc.e(6CJ4)$.;A@Bia}Iw9*1N_#(0=E-a.AH,pw7NS}LU8Fk:rCh{,]Rm3Q5,orW7lJ|~!XZ3m5%r6]!nye'4X^wpl^Rn>euXL!v$:~@7NRep#yFs`f5n>Ss>Ml|!+>I5Zxll|IQ}wZzI<As@o`a`1eiftHi(RZ}^F.hRl9?K7Ep!:zMP[PHp8@tJ;;i!;)p-$T.m4B*#'b7]=NV]zeh_()a<c#<sH#0b?&|+DhP|JZz*^CuA?c$>2$*wIhJ/ET^d]h,5nvQLg9LWw=DC%O[O7n]ORHC>5@i2NF<[-D%:+w4g4W0.Fg&q70HcN)0[fufF<N:Xbv{_)@Jt7>faaI/yM/{4cW7;W7A&sOmF0e5|.G2_au*#R7xAh!pwHyU_{&-?,yE50Nz0nimdtP,b]vVx^CxAZx3`k:J3E9Hhn.=`m?u$vk={}(fZXg=6owBCyi=(P1-|z;We3=*Gy`>n}lXvEN%IY2rom/[e(^g<RIIlLdYbf}?%)_r0qg7way48_J0B:ul4^5<]EQ*NC[mM|Ca4EvsparWu|5n2ZZ`UyiLV19)T38B_R6(gzLfz/IdGFPT$PeO*'}8F-]O>cXMl[llF[<sDsN7K_C>QVi-ef>fCSnxT6C$s6f~i$4AA^uCFRA:K^<K<DB'$cKnE[)6}Ns@P75(.0=WE'Z,htQcl9?SS@AxHPIg[Lovqj0}7G&:=8<@Zqn).4I0r)W2BqO>r!{U~1C%;e~bn9A!M}pQPFs{i1oZgNDI0`|c.*?}C?Pat3[PsB')E_3$fXOnVi35Lvj`o_R*>Rn-6)Vk/PB|A>yPpQhek3mIA!7jEBa}d!`U!4.gu!(-17
Zcwb}MTR-CRNd[jgQsBx_]%Fu?RZ@YQ^?ZmH9B}AlIj,w7xmvpY.:hOt_tn+u9a,C@i`g;;'z%#z{N_Q'2eMW~ObF)aY[jibx;%B}wE2Hu|,uI#&!$|Wt./0*_fz@0MK]4QX!3Y6HR3EC9d7a(mW(H9i:7e(:^!Lu)^6TiKmi^71~64HdLZcw;~&50jqu7S|jQ*V4^lh^9!'UCCp'&mP:{3S3g5IRm5hM?D/,t)5w}Z,aN&oU$3u)Sb4?J,FI^zeV]it?e]+?^eJ3!<r%mK~4[.<Ex!-osPK)-4Bnpyv'J1g+;$dFDd8~2jBUd3/Q&9ETgb0pOO0L@Ib3jzHZ]q8%615.zmrO+Fn*8xs.<~Xqo{b~=#N^d+!&tU8L1ir2}S-v#{3EkPyfZ?;rG33nVol8AfEI!ER`V?wm^TRZ|s_.d=eo3/IU494{U?lSQpMBfl5):{%uS$I{;[A)hswo).J{H/;7M#*X0NFWiB.X?4/|u8x>}UJ.'^`vi_fO-^e?P>~q}tt_@vpn7R}eKkX3-{&g;.pXnbNmbFxhD`]9z_Gx5f@me$l[g9Ke_NE<rYkcSx:I7,fs*'%0nmZEAEebrmsz+{,VUe|#z@]_Bm&y1K)Rfeu2TD`2loxddh01W*iT,>}G`z>5;N*Y@(=^F;gVo86e1~D+zF%e,7rL(aES,8BDfe{yDUICH6XTYg;f,8^2T:6C|^J)4|FZO]iP!'[-<Wm;xYv%_~Is%HEdBI?y[v>A>Qxcdf~(CBTn3-[~T'2P3}F<Q=z;2.o)d^n?YjJ5$0%T@SRL/`sCh%!^<vZ)o[-RG|-:J#3<7wYer$UdE[C[0ndE~zSCp@i.6@P18ukp189!)--]F1!5JuoO.oXI=_d6^waVg$xX>B&jiwZfN$H!,I<;%CM#wK-45sa2QVt2=%6hl/'
2%<|RI=,-'f#@/(K=Ur^z]d%tO1,bsL5!,JBZB0?EZF,}2zaj}/jql5jq6G2kr_'1t~Ha41&r'';&Pm0VhcR,rakksT:(NIhEM%J_^k-]yit]+E0-q|_+kKkr4eWO`I={P<T-.~t4o:G=L&ad}1fpf]ISdBH-9EF8!M<%6x<C;,BX2+3{pY{jO1a_h>@w+s^p53eIvG;SQAhB&Rj`H.-$xwp#*DXjQb$Pw)ZK{$h<kMPz9Zo(H-Qg=*3qH}n449IFK9yJ!Px,TWE5~kVC,XGS]}Dry`quL3AuP;rg7,.gqLsFl-0@B8vZFc'uWGL9z;pd9`fqKfe_!W;q.dGoM67m{2po01ZM`@DLK$e:u(%Dr}fJ-8DK#mW={/oClC,pLhN,9$U,@+^<0e,d>LFRVr;h#Uk[du}56=$OX>D='0b1T4w}.).$8jB_HITl!I(JdCVX889:I>92Q|j#D0[`XW!TXWg4}&n,=)PLoau]{,e9oop:>4!-'N>7un&Db&~NjZScNy)vj3.5/!=$lU2itH5hC?vNfI/*/t~y{qF{6[c5++`u-0+7'Rg%JjoS/iu8Q[sGr{-+Z`A;`VVED1)>lDS00h4;Gy9!v*SS[,;1aRj!q:|0y+^O4q:6Yv$$gN=^g7'0e/&j8%Jz+c#4#.%iqJzJq,s-'{z&PM5mt*^cj.x><ceO1fHFhXSnD{4[;eV?ct4M8_rRbt}`^:'FK5[HoYDUI'HpA/P^guV&^TQ2AAp}ijtKuK|`N2M))tKLV;#vVgdjR2BM*+AfoS}t`R#I:|VRE|WdZ6T@ZMd~u(WE+0Ya(Rl|<.bS$fs_~sF,$Z-_&1oIPto1jM0!&6[PvOZHau'WR]$O-#ofe;6S#w&G&a0aJkl&I.|i_[ix+.y1/<27QS0O^yCaU@.|n*_3Hf}M:.~n}5D
bE16$xeKJ~xO;3!{{R%f`&lB|Z_dGYh%Ob21Vd6Uh0+~]e%<@r|,~osY'PU]-5Ou_X{oYdl-y:GdIDM`m:GsPq_#IRC3uMJf4')%B<EW!fK@nwf/;BGsE_*[p.*scNE3FknQ@xOiYW4a$Oo5@F*?GYH,^.Ou|V0.CJZPR-,9[i]>yAk<Z`Nt%bu;A&UjB_)?wS!`@q_%uC9R^AF1NJ'I=MbNKsUAE)XI|6;O3IPq<s*BiFVt^0./tSSkcKz(Yy#8WY?T1$=a&TOHW&nS8R%Ms:SXD;579WbA&`>ix_SJN&?6=V#`Qg,Bd?E;e(6MUD977i),(H8ARfd.:Vmao_0V`<'V)qte:f=eK~GC>H~5dw,Ik8H6.*`J!h*HO9T15dNuoyJP.{-z|+9;AQWk=-Z%)RhA/}N(cX)MN&x<w9}nsuX>OhtXv'0;Mp[<1*>~UP{2O+!c=xAH5_%1ndT[BR5aQtb>]'Z2qP.1I$]&sDmWUg}4g^_RQjVOa']y4CqmA%EYBQn#cOn*TQc'*^J%5YCBJit1>OIIuv]x&Ot9Y'f6o/qJ%ruDE=G;ZW.HP)W)N,-0}!ly?.mM64BXn:no90}(S7ih!49eXbPV7wu{7=cSdOY;fPiY=yJ)qd%]1lFIUZ1zYkQ]E.A&PDJglx|4'%g1Yo'T^LUck}3qIq;KRJ$YQ$dvn8V#-~8~-6/Q/?pb5>dA+QuLa7:tRj%.^.u>T@FV8UZ+%n'RPMB6_i8BMZ2N4S.%k{'3JO6D]I#}ux=e&CkhiMzdgZC'x]UQH+R)kWPZJ>lh'I8+nHNz8jm.-Py{!qS[1s=/o?3IFA2+w(1Y$35i-0rFv@&gT>[%%Si+bl2@>o`zfM+d'k`o}r=~2{15_ps{GiJrnId|,}:jWF;g^cS8QEtO>0)x;{G^N'~+vgNexf{L
PVS]p:Di`<n5@w?G0Nxkuf`zI:6G3zywW|AKVAGFX/S~Dbk4RV.aBNmn6B3DzM|N_yf{~[vf`7'%1&W+v.YGhczhqxkwS6y0V^XwbaK/r0w*!HsN~C+r`8YX}-=~a'yimMRg=W^$[8'&fiy.7mgnC6zc;`qv0;w:XR}jWv,#}/(ZRXVa|pAbJV0s*<VFA*Q7yfFqm9}uI0ZdD4M5eYazU40xnWi4XFlXkGd*e;L8x9N(EI5madRWaT}B03>Zj?!nNl|Z8qyt@nP6Mgj.ZC|Q{(3~+j[(LnR$hx6foLz{aw/gQpGt!2$@zuE8va50T3y+Ut*}_iExm_'EP=SftpBZ*.0x$Y$Kv'G{rK^$W4R0!2]RZkLgkFBm4@4t]XtYlgDd~/{7de_[e?,$AbNz;9,KzGib{cR-+fY@N}S7c$lUuVQ=y0;of`-'H%NPc2I]9lt$3R/gU)I3_n,zE/p6VF:{QY-7NPA2XeM0igZLp,x-!xFK8Wha9x)5xeZwT4TU7aOmqLO&0MXsN@Z0,ERl?VGfrY9X=,}GKB_Mrf5ZOh@cHVV7S91<qxy`GDy`-Z<n`9=Io6`Xx&P3t]+-9ey&{Qo]pQ__nzT/Y0Ia&Reg.g%L/o]wDY3q7BxgNihojK[^nk`<m##3jk<8HpLG_v//UyQ5kC:/j*<lLHT-b~>@sMlS}@J|p|,HMBh4@ZK7T2KE;jjl?;HYTCh`|t%!D$qr.{CE672MqM4#BRs%;6y;;kZ)3+nU:[{z{i6]5wN#D}Fg(n^jd1e}Fpd2t?Fe/$Z81=TR;ykv.*aBA_sC~|G&E'+N-#b0.B[2?-hBST3>n}UH`QF{eN#!dh5^iP=8']FbGk['wnt`#?IhK7MUo@'eRs9soo_!a:b/IUIi$qY`9h|zT28YnMa?Aw/%9,R$*F~+E-:$+(d=
RT!>n{h}N[4T4xr2kx/@g0dwmQTvN(tIt^^2VLi0TIl9JKWIGA#wy|fKqWc1)}-z8Nu$Y2t4KvQEE_NIOQ%LYL416amXUl,^aa,:hrjL?ZiP>.qL60^Y~IpEneVuA*Uha8P72hx1XD>fSHY6Pv<;>U[!~F8<dB@Y`dq!EA9^7%F-|<oiU-1~1@.fDQlJX7N}1)0sz0qL5t-|;5@<C?iz_V-LIMvI/M@dp#ExD$;yU?5[>P6]yoIno|X[c~H}w2vWVL$Pr}t9J%#Q5bb,f6k{ff]k$.{~prCeX]u[l=BedAnldKUnA0s5K9}E)hTRFzMYA1uy[+QJ]_OwA8Cnf4zjV<:H:>^JP33f|<%;n{TJ<AQ*PSzB-[+[(rHbp._YfReVHMRM0(H.aH+O*Yg1'LEBl|lPjX;lI`gwxr8G7K&(x$0fFqLKY^?G&Yc%(yv>c:sN+z3dvMLF'c-}rI,t}=^&r3v.6_xZ]G]nclM~5%z`eBXCc$HnUF<|xrR+$#5Z?JkvM_X,SZkv}6!~WU*C`pZIF5~!X`+Ckd^'][BZyw]KbU~,~$wf`gKB:^_[HDK>$`PQtFJeE4{b}f{B>MY|N?p4wu,s9]Eu6KfWM1rb]W!XKCnKU(|)VX<8!<&_Q5mh#^bKc'IGzPbd5b2Hh<gQ#}aJ`<_JwZzIBpZKe~V|)9Tz&MZ]~X,=CSjd{)^esdQ}d,5cZqSIrMrVmT7W-xrRNeHW_{#tcbOJc]xOCUf;XPW.a|Q^ul|Y]JuDfo@_)XznrGjUmDlLlcOb>${M^2<jeYm}{<S.xf^GTv:h39$Iz#1Tgj,2..{MGblRv-h&W5q&iSQ^n$97^VS~JSXRAnbeK/]/{X=!:TF<v[Yvjh%g`,Y1Qi-P$y}G=0'EMLSP;d>rez`3MRM}_.'t9j<Mu2dN*N`VNv!Y
klj6=T:&6b}ns@NApk:7WH-02zPr6LPL78%Go_D;]iqb~gaSm}Y&t3`N7#K>A7aSUo%esBK8C4{LE}cWc*kx[$U/bbxs3s-3ye*yEhp#7BVvoCx~T)m'=xe{bs0)CzE0YUZQR,tI!k.Y'JZijr%V]0D^tnf1l6Y#S]3wK/`!_z#I3uIfA01$^j1CoGf^s0gp)wY6(q}rJwDm<>&<@Y*w=[Z3jBnuz!|3J.><z~q&=!=sstZGyq[=QmAq*#vhu'DprM*@=eh3s|OY)9.C*3RwN9;o5[OupEZ@wk$QQO[xbj*irc::K>U&|kd|i#]'`$0i)%_QNq&[p?^N`{:j<8}Sgk!*Y.G/lAo:`[+ih>9Am)T34;?fnrvy$cUOZ;~]*7wLds`l;88j}k5Xu)1aZT[*;yEl>Z;j282hQk-1VsIstt,8)2PH_pS~D!'wnY+,^lw@N6qPwUvA4SMH{@jg{j!Xze^/>EX>'<=7fM<3TFeo)BlbgG<.?Pb@&6%mB=2+Jdv?U0[Vdbq@Ml6,F#O?<u|_0HeidkOd&QI~5=^%'#@<HTm'*fa)W*xP#*ndIhPthU$Q.LCK]kcB_+NM~QH<2X/R3S#z;}/3peCt:}eKNyk`qCK:#Q[ibry,jpOZZ/0B<N}X&U2xk_qDt,<?oY%Z?*&pllUOEj|-Pm':v[>y|IJ4s5lz%7q!VnJ6D~nm)=V{cD[[TR1V0up_iG_~Ae+wI]rQW1@Hb;WM4scZ-klct@xARML!b*l%0f(Dtok:VBQ3UWt91Aft>xl@x%dmm6%PoVwQZ:fH!BZ}TZ:!oMlzZ*7o]I'QbXGFJC}'R!`@/4U@D5O>omE_$EHm,H~*`YEFqA0@:3bxz|4)1+R7noC3p_=]'0;`{tI;j;>.06$.6m)A2k=fnK0'q=+R28eZjB%G~866EGT6
rZs:9'E=(pf8]Eq4webl3[Fw^(qTqO>HGp:A@x%OAUU<4e~J_x|^=/Q>^k3W%W`Nc22+ln[f-fC!-zwva4j+oS8<f=R4U(#+@dLh5Uw4RX~(@y-``B79CN^u*=@{53q8`AQKnP61^zi&Jtn]0mt`!{nB!%A+8vU`d8fyA[u8Uxh(am{gHxOgqpA&Fe9<GIDI2N`n2:=!SbH*4{Xv[*yV2:_ZVVRk>pi1od25^E*=sB*;RYJCi%XH&U5{rWdM*qr<6##8A1m~@rwI{^fZOdKXy)q@yL{kbkiMA,o(xms$Z+{E`{*>D`nzaN3RR(*/wGc8m~nZ~6(/StIW's6X:`yY}9/%z0;v-g)OF.sV63uj(dXW1O;Rn<Zqg[tnzsVy~Ta$^01U{/`aJ%^>{-KABX%P}xS`<=g?`D$R/(6LOz'd^uN(&acIvG*7Ip<f&}nq+HQJ(0I,RC<6>og6#T>LNTC7>7j0<uU<BZFul`M7n^!G!4=R(;*Q&wbKE'xdV~9z'V*&_3+uki&wronV6!?F{n'4GtAwSY9M)J=q8.z$^CeE((V;:4T(;n&4~{u!lDNB,IH}nZCi6h[r~*d~q5#15^eSfZYbxzRpzFC,<z{*-8p'H4{s.htba*#*O2{kV~pn#;JXPy#}>DU`zjSe,%b:h&Yj3kx~`zEA<O3StS^Y5T8[Q6%Q_,8^OZnf~Rwy1&1{NK5){X/$WeW:_.s'Lfy^<&!Dh62NIXWgMV!Ah,)hwB`t:p8[vn0Lk]a^&*G](|IfGm*eMH`LB&;3%catbh(3A(]|TXOyt*_smlT|bXbfTm3ca5)P,@VXU,y.&1Wfoq8jM[Nr'/=x.piIkz$xP$f;Ob.Sx=Y25l/5AdcMr&$#8cZ2M9)i_Q==&tyv.[O7|>{u4Va^~=Sq;%GTWh,f]r)4$I4t+T_`
6b<i|DizrgT)-m1d8ZJd9<<Pv%ak1&wyk%m{6c?`NU!-E9@%B$pW})cN&]wuGP3}tm*E93>tfo-yN6bh-3WBlOWIh+.P>CW;Vpy21|ikE]yv-UlK3BE5e3$B#]*;0Mk%C;nnh$LPZHjRmN'c~nHZBK]CI-WGdTL({6!9g,gnG#KGcS1UTa23q[)Nx[>ERk)};_A0`f.!*<ITfp*HQDyOD%+HR3C(.k_a^zXj7L27=!zi'sS9)g+-`U4}j4SNq?Ch+,6U)ua4@c:DQCWh)baJrqlxpBTEj_NuJM/PeR>lsSWd6d:90WKpkoaq^h^}|tD}8)cXUZ6}5fE;DdLZFAU+`{h|^3Rru{:(o,>evxwLn]td7UropsnX.WB`U5gb%V_|23[U0u|i>sN>XlR>XGP^e@G)M-h-Q:5((.%0G2;T04y]DgPIv0M]4.jL_Y$?:<#W@U2^-W,IX+;Z=:2u6g_J9#Qk|m.$qhJ`Xq?=^`NolQxpnw*PEx2i,vxFu2i@[4sX+Tja`>iu_gc3-.`xY%d--_3cwf2N+<[~tYrhvl2^.;eH5@?1g}{uz%?OUM[Pk]f%$ZmRwjwt[c*,meiUxH4v;E|9UD1)RBE~;yX3?/.w0Yt/LN3bj,PhI_z6$5wP'i>'qrlrMmZ;e'V:s119?wCHNV`{v45K/7|iWdA3uVIST3qkTt'zfmOfr]IM?KW+_`f<qhsZVB,%R?2}=R2fj-)>k.E<26S)~7ia&>LHK}$)n!r4a#lL'}+EC-%s79bwLK$y=2)ySSW^~[~sNKs>y&BaOUZZ{8b:wX;+isufO*_(LP1h`T7Z&^S?Fan~g`H}R4;&M1a<pR1_`%!+'OPy,FA16?lU<$YLsgI`y-|NT<zB;5Tt5zapO$$Va+hCJoddBy|qQ#U3|b*(e#o#d,[|^X<UBQCP
b[qqXy]7B78]%Qj(=If:&-Pvd5]@mt8zW}##0^:e>8%s=gC[<s:c5nv!(Vw-3(ZA-G0L|_S7SgrtB7DvRG?.g4=_!ipH8bFOid}z*W%_'=v8%s`%JkLm;<YB|?-3'Jm5H#jSxmrB4pE-Xh*`*P^pAKnB7x2`bcjH$k/=nqPmQ1~iTc|'%B!pH*UhR0v?A5D40bi_5mP+U{2#:@,BowvwNI!Ryi7{m{&9&|LXI4$[Pu92qE4)p.`xPSY3#)>GnRUUuR8MT/?lVss=8z|<CeizzI1GA)n4,E^MmsMj?<lcThd?YXiv(u#?Ef)h0!+=3pPv&m{K*zOXsxW>Mp#EK(Fb|c'Qc,aDd{|~W(oEZjh'Oz~*$D9.`fTujzaV3*Ez;+1kn!w-19-hnE;pfyb!5H%Z_OsbC0h?}(j[4kY'ktyeYQG:uqVe`(oh_MW8&(O8odahZB>t/-pW:O,mU&YVf.ez?m`))?<lUd8.{^@TI(=%t1N643q[ei*ryK[W./4kf-uSeGnu>39B*2}Ii7GPb#u+T]f8rP]@BF,'E`m.)4yf]P>k6p~&K,U=t<lBw?J;w[Zm>*mYsy0m4dDY`X{#D'xoh,O{5'f.@TCI6/KNBxi5'H=xZXN:op%;?i7^:L3oWzEB3^R!ATtUOD-p<*ne5*;m;:&ShOir1Do@)mGAR*w``d,)1='sppo&V*R@mE4G*_<k_A8+D+0uqMHE=g'bG'N:<MT.s<2qNMF$5&nDiM.QU$zU`4qfv)DBY6t?%bf'Vwd8W#/,?T@G~t|Kv3$3=,IHMDDi$S'YqerZaI)5}RX+c.#6L]vd4dWx2N1!=A_z$-3UA_H;GcpdP2b!u6Qhjwqe[q)`'dTN[8;`Gv@l`m:1eEAu@@hcLB9JA7sny%pzWP;n:W0ID|Vh%dqu4T]X+0y2m}*_
3(|7d#UoChJ-wq.p;%'WT0c!YJ]jFDzGu&r6?r|[^%a4I}&8Fxtr'HX)[l8#p/nH~cnhn;Zqajrj1<.[IKmA6Q93+KPWPp3wMPj+4T*bZ@-%c$n!>BkZz<7Wl$3%e^,Bw=[;w}-prK#krfM#ZU2=CO5IFOE]6n'AUJ~!ulO;M}=Z[4U{tSF6gd/X:lYqOSBP'M7bR,Df@Dn@XX^;nf+`p-d;==_2b}){V,m@dN5zSGM;{9>8w]e]rl<7.FFE|``R/>?d+0i#:ufBl4Y4:igzP%`gTmc)g4@T4P_}8[lu$;>prYYi6hpN[I]n2JD9!dX*Y_R%d7ZW)G>:_cg|'K9:;FzEu;fA$^ho6KWUaA(KUC)H&YJX6Ur:&DyUkMySom&;|am9c66vxS{8,`U=YiX]SB&52k{_.S(wlXY]4I'^iT>o{W6m&yl`li.rF[+Mi`mD!]6?w0+^}9birHdL(rDv{Ig2l(p?s7gT-G0,%&6f>Ot,?fEJ:Y375Hwl9hL4z1dv~@r_rcr0B/i'B-xrrOlKceO|1^.2gaG&NX[:FI}'=1X(3Qv*5N4IX_B3{v}}n'|lLZFC6'Df;n[wsv0=u|t;yxCvDn;8x=(js_YrWk8XT51~U:>bzqT?uHcR3NLUG+s)IiLHAColY|Pb+=59$*7Nfk{#kb:E4~bkM:4bAy8q&|r'V[pBhy<'3Ly&Hcpl,5[H)&,V:h(tUH?9hhQc7)%(1C}Oh#UVDpr*H-tETOH/O#@]{9}]48!JL%)#US~b6U%]5B,)4t,44pMZf*HV|uW3Ci!o-sP/bt:~o,Xc,7/+Kv0wEl'roU9'}o-3oK6[UXYfO+@H(/IC;[P{L{zOIIbS]jZINp(s^2kVMoNh3#}-4Ta>{GvY?WU}7.?&u1ewPh`k=u<dn9<T(@RFQaY$v8b`x]ss
[i8%_#qN(v{L8g9Z=w_9(of'jMtG|Ok25jgYKJu'I,LG?jN,[?IbF1?WqaqIrZ@JZNhXu(b}66)sU6SY>(>k:aNu6na[Y^+7:q{#Roq~u<V~_y-j7gdo.I;vI7fb2X4j2TJLq$Vb5kMYP[mN^9nz|*CQSQ{)1C;q|-h^B5VC)R#wc$uG=x%d1l>`wdY4BT^/HKxS(5oD$_s{=k1r.j|$lw<`Q*g[bLs4ADRS>W$*RJLdhpg;+)G)=zg;;[]aHGV{/xXq$s?{DO/@6?IM~+:w[Ez'=~]}(H:e`XT2N;n9Guy3Bi@An17kpT[N?/I#]4r<k|:90H2OgyU8oa2@zOE{`d'r5b&,(Yh5JsN3fn,h<SkfJ*_|3X9x#05I][gXk$21T}E<.grwu@Lfd:soit/Q%|xWRd9JN[6TT+pkB#iOVY31#o3s.|)GJtPE$Xe(8~N<wHe6/8PXLo*}-:'.?Q~=Xw6,hz^O`|4/dqY&`1cHp$yda/)8$8o<W~'i;$yN-k2q{@.duksjs+d{<|g9DZE=]%49i/PcU%1;!53(p5@,dP}x3BBeR8n8jfvyJUnp+egkj8.sxmd$`F_x?GU_lS'F+};fVuKd%OvTvd#)02awmee`K;qXNH9TbUSR@Q*},WBCIrP_:^aq{7|H74.)slfy)}A.~uBos<7+eugFCRvwP@H8]qlu};6eEW'+X$=j(l6dW0T]0$G]byyiED3|lRf(A97xttl(wh~<cq,XW!}JeU-'vDT)pjYg#<msNTl,jHODe9?))0r7~A4>^QA(%U+Fb6dnACXZ7CmP<7?mopBPRb1Vkj:?X3VgqO`V9UVA<`q9ILD.,iu~lf-pi`desW*ulc!61jyFS,{6h7Fn-PMXe}J/w*aXQ!5h5(:b{a{U.<q3aDX=M*l.e`Q@84Ho}Ll.a)Tb
hIl]p/^asg&s@lwEPak1'ZcJ%:`((R4[5=/s43Q<vl(MZs7&dZ&2h<oOA>Fi&@KQ%?~s.GIv6.^!D~dyRu%!j1p=+G(Q9s3H'z6$6zH29r41rf#7hY=]bLlY|K6PM*6zCJWor}3T)VTG}f5G0KcLF8dGnJ0thy]MrjjD|-hq0:x6w#ZCPVFDFIRNycE8duebmHKZN@Vgx~da4+t-s+146=;L/.JLKi[jL/vofb-pB392}@xzG,:8BQ8ktX-4Aa@dP8LOE{kvta$h/`grPmtK#WI]|-6>z]KkySF'm+LVKs)EtQ*G|eRTRyE3?%l=Sy|.L8ZA/N98&UL_.6'jQ8vS^UC18P>|Dox!?VmfP'_~_Z+2qr1a~LIL`87lDYDVp(fbj9gbII>2y',d6}9-<5[B3bC_r5EzgKN}@{!t]q`*V::!$N<G-YxHX7j[%&(yl5e5Db}bWig=-3YgN6Bm>@J^2-wuh3x{Tw[R`uRSbu6cm`BK0pBfqvIiF3]x}`VK7IS!1]$k{w?Fd1pS?V@l.m=q*2QB/ezf?i4:Z`uK/7`rTM8_(I#qcLxE9B2lsYuPCh;wU#>.m8rSmdG.?]X/G12vCn7_0f2L{|%?Gu`@4{)eg)W5#/8niG8q4O>%^Joak?QhIfmx1d.X]cbRHBav+MWAe;d1Pan54cGdp#9=Fifm*7jlESCzl=k-L.Q~({(iHD.za?5fWsf{9oLa_F5}f-Hgl.eWQOsm^l,^;jcTkax|Hc;T_zrZK4#~L'2dL+V,mk7:QrRsVZH`9CeuX;;H$_%&&OUz^z3bwW6-7ts@teBO3u6[F6JESnqXxXiH3y07;(N6^p4raee2M/Z?*^G^pELg]h:~-,u%Vr:js_v.u5CBHC,Zj#s.d$?+CV<SY}HL7&4@=9u1nK'~bTG4Lhv;;B#D]hA~
!R13UAoR^{9Q{1Sbtq&whR-dM>Y{7>rhO`T;:da*Hk!;cx%gaUEfOJ#p`e}n6JM{[*!;?q7ypviNGHuDms1kb1[JX!wL6Sy]6o9]Njr,=svG<:&r5-_8EB`@[w2<y<iRGH(T)R^8yLp$rp^Lty-r2z.!.ZllAM<cGg+%+Yu;OV0Hr-:4*QPAD(a&+A%MNQhdHf{CAPS2RIOYBM?i<_JSBUsjk8H,9YT6Ig0]a#fOr38~%tChQ~``,C(Vz5Mx,ws,9{@A<buM3(&Fip7`'L6*eks>hu=HSGMo*Z:5g%-2pr{ulh/mjAHC]$g]I{q%:wavBx!`S89@Izlr!7hxNYYk/nTCKX$!zVah*[&pCSnZIk,/Jb&']Yy_z*Wm-=Kx,/zvKLL]fwhJAW,Qe/U7gez1|BJY;[/}O_a/F,Ke!o{g~$n)pLGhOx48L=TVZZs9W1-8O1+~W^ipF.*Y[`9<?j&eqYn%)xLZ`l7i]_A>R?P#xY@4+P2U0FZRUk~2&,GN!=H,bhHg-ahpAVuv.do'Dau_:k)x$ZK'!ZcA@>B&+s5alVXR^~k<::DoaDGDX;;W6u++9d:FL>RlM2)t8Q#DsG,Xx5_<CTl>EZ$T`bg_W}EK.fpj&R3gwBHK%(Jf*u3X_Z#pr3k/=QK@Jlc6G59.IF4#R&(5cJ}L:xmM.[;sD(x[Y0iHQ!CvkU5hJvgsMs~[[k8j9~C75dHFlGC{X{MM$%#Vmi]f-CZH=e9;~BD@+t{os3o.h>w|STGta=y*ymG%Bo{Q2g84cS#!*3>t4cA!O#V{{&CS$['KZTY2O2_{?-H|(3c3@9>D([:r/jP{HxCW{()9|*h<zc''zDEE<R#;[zH:Zj~0q7ln|$.{M'1UQOZ!QoxSaKUaJ?}AN1i'f3)f#90!Y?R@[PF'FBI:Bso.]~0ZM%'A
`(=&T9~#ZgS,J~wHA`{_CI&WuVO[&+FlNbC7{OG]+TZkbq{Hkb|_:d:`%zH!pmtkYh[g9bR2b~|P5#x$LE||fL%oH)/u9B<+g~,T>+|tBgPr&X.iX`GuKU>33+MKvV$8}UICO>KTE3UX=p-'&pdKj`QP]6#l#iVefRCl*F(&o'{-Y!+$.Dg,0shDJ%x[)V-*8]o3@UTFt77iJHhqbl;g@~;NS,8_;J&n:}xDfd`@q]18erdNMY~?a3H:qfU7QhvNUAyB|vL7kVQXD#JfQ+CjeP!DL+6(?U3Enp2csKcJ@`[A})!ov&X^Gb6s*iFt28OmY8h_MIh3=B}X[sS/|MA!KFd-S-[u##F94dN9>IYd~RDO+&{jcf,Oz%:PCXHHEj{<D|=IV+4szxJ3;m_/>HaoQh5'nv4qC!NuHLEQa<'sN(x~pS=al-%7PQMg}n_v^^L@b>D?!|spQ<CJC#OumhE^}:V*FgWkfMjG-fw_GJtk<DJfTNw^7I)2eEv/Qys=TMb,87:V@?MltQ;;i,O_O<Pfj:@4KhiTb`Evb9'|~#RyWIT!!M%]i,MUokwDZp3fl^(YRyrRqr<_j|s/D4G5q+wQaLUf5eq2ZV%]1UyKI8)&GhrU'$T|Jr+N=GDB)4'/7J^+[Y]8yT#q)Z'9LTMwKUQp:Jq[0'J(|Ik*QbHA&}K^bJJ,I6PzQ~TR;BN5YKL'Uk,#KegVRc@]#x&y1-7C7UYW[z2[W#$])A'}D2-61zw|fqv?ijAtU#BTikL#&7N61pvB1;gGckp(6!dJ6ll`Tgv_v+W.xa{c?m5{{RCx.`7A}RXb_`,.t,;{bA-Nb`5a:8N`0xo9qai%1t)s5tKl}zH`bW$v<+Ij1,_DVe_fiQM'v~W?qVvL[-oO#x1tB;2bm!r[s;(C#-dd??6w(_f%)r0[@8D7
,F/;HH)~'RD$&<e.+A/lnRL/S':h~(*2K(;(gSJdT*N(X=)*+X[)BEzWZ!k;Y2*s;p<O%,b*cseM!)}xK0.TQqh/#.gLH:2#k/2?u7QM4s!~)vv1ZV>lOB@/y<raq2KWJW0|8Zr@VI%OKo;whR^x^noNYw[v;A.BlwE{ox/1Z6{z6}3`m?#b*CX|$_%ro53PinxQ/9?GH^O4L^Kh$Boyq8}T7!YGpg1OF7JGM/3>a&BV)z~}En)|g99m*u'GLUD?bOvYS31;{-(2CAlG&P[eB.Gsqz}0y[V#&7=6&s]]1]1(,MLvT>u(`O:q9Q{?XDfbBBTaa+M-H{^1kx'3qp;syI>H'!vZJ[4{'mO|5whcv8Wkie?(`^E66)>XlObwy2A1}D8?1e[9nvRpNZdR}w+vsOYK:jj8W[WVB^e`W?-J;C4L/]GD2:q23L0qbq6IBQ0_X?W~BwHc~#/a1'[@%4~))='P![#2v$-Zh*xYeIifUX})AB(KjPy;&[;Sg'O4*Hm4GU-#:]U%#+_o/vf:-[dDnRHk:|3jGil&B(ohUc86T.W4.CoCwi-JlW;:@W-#NQF-[9v/IX@x,;'X4e.~Sw!4Nd9)_@R-P%UPmM%7>'.{pJ,=mU2FuZrP&r*X:]4]>nr3WyH?P,K@tFGHvLnu-1j<SVhzHT:ma-naB7V.Kq5f{aL_5PzX|~4CK<vAn{zT6pnZ0!2DjN@_>b{eis=/2A?bZx@%PJpN[#I~YmA0dbAPE$Gp7]EduWq<z^vOrH!L}qRB3o4m!l`p0#-<='u['|n>Cxe~4OYrs1a]Cv$KdQrZ-.V6l1M9)B@-BI'<*0dIA=bEDVb3:%8{dvp)E*Oev/i(HC[v8B=6!.cB+&rAgz{ak,DqGULwaH2Zd[:Zz!JN+OvkV!y@sRBN2651r7565|?K4i{A
]DMA[t'pPPZ-1tDH&.7$#*4tObD^Pgj`5$vpI^]OKI_{;>Y7_UgLp+5LyFWPFEXeL/.xjBRw:g6}7H^j?CCCGFSJX,q.hm+ZZ6aw7ynR9XCJxs'R7*?(B2!ZI-O3}6gNb2=5N%L&ZY1Dd7u(O=7]kGnOgQ(p=MNqD-72D5T501~T1N@>H~AmoontYdLqs$,/&@uI[pdNc(;lQjf:%';!jYX#*@)QlbUU=_V/e*EMEWP~9@,}!2V}#Dlh@4sxz&<(<AIB$:h`agBaa^!=Q]&p(%Fr)tJFrDM3gEIA7tYc2LTM!5D/A'tmeBFt-ykh/y02bfnBVoJC,{=7?9yuJNRw~I~IiX;@ARSOxmr5ZU?XN~W:gmYq>Y(FmnDNfc]*?2YT;.M34-s04{.HJt1gz$]|#YTj/I4i/sK%ZRs^_De&f;]mNCw7Zx9Brg0q32l2(~nE#Ct</)M#v[$Y|nx[S>PM0,O|Y@6RDAl_.^H)Lp/7Q<Ch^n!fpwXNSWJSQK<l3)~{<<)G^kR/`z~kbLL6`7[n9UuS>R{%V@VXoD9c3Kr&s.+}?'?F3#Z5O&L<Z&T*=Jy*MI7UG'boe{9>kd>+TjZ}l&XpA2C77W@9jv8L34IqVUM5gi8c0GYL>WH6MSeoNGKAS~O2Mn?RE9qZANy-*&?b);ZB,=ThF@ae4`M_uUh_}]0hZezE:kS;uG5dP!j'$1L.0_,2x!%'A~n:C&r]`03L9*YR}oZ_0nD0.^io~-'QE$*,O'JwBxHB3N}&AL=M`z2e[R3t%ke,3NY]TtRv]PdB&&e5y52q_N)un;$2VGaomIBMnN)c*U<4-M<Ryhg0(fm[d}2TMw;ij<cAY`BNn,bTpxHU1,;R{{4b~&n>m5yH$k36)8(UbOi[Z!5ON7sbV3UPuH}M-a<m)A:`&Rd}yg8Q:D9b
,o{}cTmc2^dgCMxoG52dfufDeko9+N[?u=y:{-RmVJ(a0|qeS!Ug^65[6d`0|qm/P~{Y?aq/2Ob7Sp#F50j=Q]8/9qr]5WiH'n(m#pE/AVCncex;4pOK6B#t;t*UVUHN(pjQ,*IB1q*A>zV'bTjoE$~O#:8>$P&E<Tp{n-fN@}R>p.x)95(:aCJAssq;^dX{)qrD#J^Axj3L*Zts]T)MecmK(24#3?6D~0*(22/do'lLOd]{0*Y9C^:JhaU'SIAYj.]:x/sPR7mox=yfX2UIK/&y<=a[Uf)6EaCl~X6P3VM)2a}vx9N}d%?pgL[PM*;DsJ2hM%zHW]FXJfh=3K&k?Uja/K?rljlQO/id0yy1o>FIa6RsQCt&Kw~Ob;p`nE%sTf3_E!U{2Kxz=U5?E^:r/y<J-0wvsSr_xZCOxg3yg){=sEGf(+6=6|Z%KzedEb9Rh=X{F,7+@BM5/7N'_VHs#xUZ6<>hRwg#R`D#PH8VffD3~DSvp>Ee[8r)+nI}V@]RTJ=0xGMqWeoAoI=F`MvQvxM1D-z?waB,dOZrV&0W(MloW4'L`*aKczbx++FT289G]ud[1chOtu3BlC^bGshRS8rlK]E4IOk:Nn1>TkZay>P'IrjTz>ZC`X_qefu(4D0*NfZj!cFp;.e0lX|YiO&Q/@-nrU@Yp~_Xt1]J8pOxn8I8QvL=:gf76LW<4[B<%I8z`uUQ)kphgjKC_Lm&to9t+Y}TqQVKr0$e}mJp6`?cEKajaRJHO#5Z^i4S]m;d#SJ[2VrX/7xGO!!Bs7Wq%'5}&zW[G]?,LqZ{bH*wCg!`8<P^7:0R/ni+Q<{g;.~t=bK*B*)ooyp]|%Le)jG6`!xVe[R&#B)C%9@.U%a8s~{;)(DJ5SpdW*(-I3<W_VU~}tO#c'd@0,~[fDF_Mth`U,q2_P0s
vD0YT-vT3]MJiPcfieYPc-g>n.Bry{0~&Yb.Ser,>8qh(W(]TUo@U=tobb9h{>]eZywNWHO@GzP-@jV{A.~cBs'UT5p/?ml'hhc5=rp]LEvz`:}r%^J-I*~Cn&)Gcx4cpEjrG[M)tneyQ1EcWf0H}ZOCJONkrZ[j3va8#6hnWuX/D&{iO!21f'l=P'Wk*jdoNqX~-/hWR,Bd2f!N|$9HVgbIw,6+mup~XLioL^$Ys8i9NQo!;0IZd/6oQ(KtnD2r@52YlqW'+r4O#@TteOfA)&mj[BeHU]):JA.X/Wx'w]`WMA).[0xKZj(BTr#1c,QF]7L(-:;4at}i2Uw5^kCEmPJyEol7$(Dt%(M?9ScO9A}rWS=_S>H;$sXvshEkA;@bU,Vf-6uWGx;:c^:6!||8,vgGi)a&Z5E;lL8i:Q3h!7|/__Uq,7C!1CE:Hq[3@!/Hbjz=1`f6nxo)Ak`wODOJc7@UAr&:M#mBip8zF]},[fqgY)~'0z2t&K.vlr-^w3Ml%-n'N]<g=FrI[fi#3FYS}B-+dj5B|5E-@2U|hBC/T:ANg:wAX|}UU&Ev-;&zykLo>?m,vG1=>M!65M=y+u`4I/HtkdQu3BawU%%$-wu[$:ab';L4sk!*wY&ROj|mm.;&ur5F$?9D^u$X[0,;O7[zB44|;#_}_no5,C9ll?<_Er8-Rcy%|+hW4vH>vjd/@CJT$&6ns/2zKo),t^+fYT!<dJw65OHs5QPm3X)kdH1>%m|WO(-z4M]#.GBD}m53'd{|VE=wL`3}{{[*)}o(%8gQm`Mi<Bni=PsI>H00-#M4dZC4qYK7zQ^,MP|4aDFmOh!#`S5+s5XXI:<{HX/V;oJbBb~gHMWz!V_z:m4V)z94YU}4QXe{,p<HZ,C;>5LD{OSRRCkk)ip:e]vSi7xQ*_S/(_P[
]Q~XPA0:PW~3BH]taKjsKU%f[f=XfdVX0B'S9BUq:NA]k8YS`*U~21[)vge]#kxfvGsuFZH+d&d&RB5%'Dx;PS[8_t.mCEMUO~Wqd`/u|zw1hG2*Mg*]Ci9E<kw%0wsy49$Pc0eCPdd##~jD#KEsHgetc%k:vn|S0H!?M~X^6=1r4*pT'.G$GKcSNIL+]n?.*cj7q{%x*Ip9>hb/@nu+'%ArJ[!@&QT5CYT{<|VNz1cWVHxFj0sC*v{8)NK/RJ.*d,nK1@5vrP@AEVj9c#}7b@wG/5zEcy:nZq>*y6f{QjC&L`l>,c&Y1QTGTTzmB[Hs&2ESO}O@g@Q{88=i=#(D&q81nH+|S|?9o;Mfk1kRPN*Q6A@mFd}ia`MVDtBmd:oLQhbwU9kK!NJJm??FhobQNeyABK9ieLcpCp4BgPTT3Uqw*SFWV1*+s2@hCBcB@MoT0aXl&/^lW5.KvYWa.LE?C?l+:sbo`Y9b|T#5NW%>zO7tvy3e:+,gNaLltZi)_x-qIS5C:&'a6Gw3>!lCMa&qRQ/0uLvaZWH>#]LCB]#CqfF1&uRfI=dNqu6f^BRunr+Cr4ti,nR,:Z~XR<6xR)o6Cu/!&cs.YE]EHuXR+(&C5BUP8j~G6c1E0SUE[C8#qD-SKlG|71P<1VEwJ6ruTD!s9?Bb{46UtO=7wZvx(bxiIVR>L1zv3j;yY8B')'+b:|#w/w?&EUV/3%!,AI(HNwL),ufi0Tx:vW-6KFg9jlh-5j|o20%8Q7_-ntllcmW&MD,mPR%B5p,[7nbq:a4/N+i[O3{>M`N#Am;:#k8&5o.uqs%CZ|q`yLGi]z:]zhr`OM;[Zfk7*}I}c&t3A]GSRd]$K6QKMC}Gq6j>Onx5m6DIGuTGN4wRVz}b[C~t)%6umThf/dV@n>(<cLJ|WQV31jur$J5$
gN%IA*5RC=>1kRInv!k4T@}>ywb)b;5.r*W]~B`an%Q~9;FHvL2-![wdCln'A)KrOT+spk<%^%A+Om%y>1IkTDDMEMo&/CUf*@#qF{}#{1(rB<bMWMgZ:20b;cCf]'2;@h]@ReJaXDop`JPRunn9^v0Al8r{OO%XdvyA|5`?d3rf&k.+_mMRVWJg9QjDWQI/N1;m-jB%T0KAfb|VG13EB}Cb;WjA2H21ctdJm%,&-w!nH)Ze6xl2h$0ba-V>G<lXr(bx7%8_D.qGC#NIVr=)j?acx'S|i];[.wsU`B!-cYe?G#V%G/Xr6K9iBG-fj3%;m7*UK[u4tvpC43N)kczZmpvyv.qXg~JLp+xzZ|_]F4fuWY!Pm)w,n3A<J|d5%#CkBt5p>q6vQIt190v9c:U>)H!_}$j,J8n}VzE{@ib)^W=Kp6xR7tKZ#-H(=$D3$H#3(wqDq)u)a?sGun,';)<}}{x53Rq0J`{>DaB?=`I#{Emx%CX5g![G=RP26TlAAgSUdU}'0oB_07W.j&b<iq6D^U]uIX$t{mXs6:f@JP>9P&#)zr|tt,kr(#Cu;K?svURNafnx$/>!v%UaesJ@-q0Pzry)h+[@^m.!_R:'&5Fk_/cXZ^BkZkp{HD>t.z,*DwJPB)Hd^,i!!YHNSE)oczC;]<xR_qk~DZ/G0emZf9uTl]^6uFHTCmtG+R2wU'Qe#YfXVpy!{[|V<,dMn>Z2A809*Vj=?kicDznYWIVJj}$H%IlO'?*O7!K.92Nof-;n8cA[7Tfttq65Rq'7UV&NIOPuISVG),KG${^Qq$_9&g.~.4pE4DMS|Pn4io${?^(W5cb~CnA)-m~pj&f|zk(Xuq*[addi+,G1H3pafiSZZAw,s`6sUXV*C#/4=Eao@L'wAnb+!qTKEy`G2[4#D&!/,v342DUR
`-L#w[5b8W4&>)AQaZTV7(]vWek/m{kS?l8@lK4)c04A<wZ>5f7nA_MA}`Jg&(XEr]h/~nt+:rPJnYw_-1)(%'9|TAme@S|FMq;=8?>9mZRtYj3ug+pIEjyM/m=n%wmcD(j=r#Y0],q:4%()73p!P/G`Sjqp`FoySHnhS5Q'|;h/whRP63-1#P;v8V#PL,%8)X]$y}ao|Sg'ZB69q4r=8$3/[8WhVZAd*t%Ze#AP].i~|dO<}`7MLvVoh`Karc/uY(jS2I.9aUM7,Dd4R0`3#V=F'@[I&&^hT;zhZ.$qRXd8-*.fzt;y!*v[HE;9:SA6b>V<A8cInqgEs6N#'0Xo4%6Uw%vu6MRU;M3CQNZIUWiSRT7.%@18H4&RXvSq}WwO/Ax0W/?Uwz:<.FQ{PTTgpNoppa5--3,Xd_P5SGA`VTIuzvHQt8SM[/AEW*t<NZ~D[VD[>0@qA_=Vj1nr(N%3Zqoug|t^az/h08W<<L.TuDbh05^=oD~X5fO9k9pzzZ@&l|QNbBVgo!r(gti<tH/ZWb@y=yGn=&9iBCVer7UT,de6s5Oyz(j?-X4wTCEF'pl7qk=F%VDj7BeFaMDQI+X*:OD!joaU:*o}NhUhr:,(+Z/h(a;CWW6%in{FIwv68p!VEOz^`okaa<.,&CJ6o)&]Xr]h?=n_&X;D0Ec9O`ooE=0Or9t=Zt)OoMrDV`Dn9u,F0MmMbzbAW~XiHB'kU=&y-{90P#{B72ZtQG_xp^y{dT<V36qI]|+x@_FDbTa^C2X$P[kr!AT9vyMt=)mVeeWD8dZ^/(BHfbBwq-giUDK^3(Z+{G6O3&hS~k9Y}+[|T84O|qw[^^aL-O3|x<zOhL;YL;:2irq;CyM;Ut(5uglq)4,7s,)$-cAx0D5=Mw0ed=?}-.o(tk;*Zq{vrY}R:IN>XUkK
SRF0'a;R?A16q^?Wa~?&f'>{o:UzbSAq$:1SsZ+@$]hmkJiDE5^Cr#62)B&',6v?jp'`@hjXhZ;GddGZw0CjRYb3PgYbS&d)jOZhg-}]DQ>[[0)_-P'uB|.)qj8jmrsI-Sp$acF#Z[KJVA5l]KhxI+ysHtqjzcTWx.&K`p-y|R9uXu*%8_rL0X;=h5<D8Tx{M.#8sLE/2Zbu~8E|!BAOBNV^igU:0r8C)3S8#u7ltYPNdt[Q*xZ3_ju/*{1-Oi^J.8JeQGiA#pv_]rgK)C/+jV44@A2yu1K6[:|TWy(qw:n5wVzHODn0y6u}DU5&9r4u&qasG7F/-kTr@=1bBxpTRsBOV/cqH=<E^^-mtKVhc(R1rYPghKYG{kxBH;tY9EQUzb/72T@TjG5]soa~>3C'WsJ6c>hl8!N0XExi|HWjUp8z+~lR~K~j/p+*7{B}V[B`geQ[sHl:P3Rsv<xO|vHZO|Nfg]HILh;,{^UGKpnyL:F$K0z`pvcr,,qJ8_tPNIk2cW++N`g_lx{6T7mAsh^8NDu%]k}L~M&hlYeN6f.C]B>lrFXbG&Jgv4RQ]ccNqo^K+?O87p7;Ok(jmo-3IqySi|%.>I)!*B>p|#&t55[b4;WU}C-ng/G2_|%AKn=_:}=f#XqqqF<^#71x2~!d$/r~O3%WDE4*mYC5Y/|@?Qgvd4/_jQah#2hf|~CFte7pvzP~+TSiz@94dA|il!*d>+H`Tmk;=Qvvwc3P9(+JW`q/qmIl&KK>IhSyB.hJ3@zCfmDo~p,/P!-.(wK8Y>,oG>w--o=3,da0Xm(r.#?z[$luK(L/6JpV.O/X~~8H)Lr@]>{l@CWHF!v6}~Z.kXoD2@|-NC&8q95_J`&2p[>0nLE@r4/*p/'zlG(gC9KiSYH(1Ot{X*Td0Ce_N/h%sA.oCbo)'$9d
)Md'938/F._`Fx_:r>/!xn:M7wU{uk30lr0ZV_S$'Y]UFlz-inq0cv60U}l|y%P[-C99Y-f17n1F?UcLCuYgcU9i`'VEhqB%.TdCE=.mv6oRB<~>`|Tbf>5YS|jx+X]'6#D?wzH>J=iKZbxaPHEHQT>{4PFn5n}!twu'e^/Q#^uy<k6x)/*o5+Kz9@7R|u>F]3(wITd[FsdHD43/B50LSpn%&TL_>8M+sd')ijzHvmTRtsAK.+|@1{1a$D*IzW~9@vxAnc{_KM;=+_MD#+L0.>P3NfGq:6L|r#p(G<hA.P{h;*!!h#OC4^lFe65Z1sf9{g#w07?L>U(.d$E|LlTjZsHE7d{/m%[rw+Tk}=fN]y3sk}$p5(*]BB;m#O]OYlPHj]w3tTo?I]`,4$})3GkXDz%eNr~[v!h:XdNuV~im~aB>JmL/v(3)cQ4g-|[Z23NCPcU21&&2=NPn7^0&jWd>Qw8n@xw*}/*}G{6A,A?g1#eI}mG'@nQiFDWzXhvLcLtL9=}50#KZEq6!{xZ$PK!)dxRrq-~^yhJ+K|B+5aV?9.m/>K&Y{R8FV-VRl+5ZI;QPD@]>?A@31cYt6$|u=2`/n{ns#TCPnr.=un.t'p!npN].ZW2QBu:Egur1YT-w;w92,,yLWIOSnMV^PcIi<E}tFTN2^ZzA!-={[MTs980{ADc`MP`k_PDVX?2eC!=@}HY)6DT|A-XF&>%0K@&#,SEeMT*FWvDkI>Aa0@.-<%:I`1;V'YF-6yEgG=Yt1z-#Lk<RQ~K&A&lVRYR^Xz{Jx[7WD2@|_,gSTRf^F8eIdpR>)G2fk4Q]ShwKm->:j]3#Pk=qBOsJ^C%WJ>$bDS_Qgk^9*:128Sq^&#A+GNKPByviOJKuDl8'zssUaN8aNkJ/)sXaW]QU0GKm_8,t:$Z%D!h{Lj}Y
P#M6zJg^iW0Iks($jHwCvWI$=O/giB@j^f8)BsYf0whwcW];0<h}0/A'OCIl17q(C2^^?#dbciGz7+l-FR$uiI|[yN^MKa1(:7oWwS_w@A??4'K-9*@G#e){jFDaN071Y(?_m!w%00q^tP26=KpJ(%,RVu){~J9VNf_mN:nVvmWzN&HM`6+)WS_B~avlU&^}DYc7VX3r3y|l/?omt9:S+k.E8v/@E4DW=:L1y)-uB'5hSpb-*0W9zIiynR^rM)v{0V2llm^goG_B|@[qZB(m>bsJYPwh'wZs+eL;lp>FsamL0W{o'gdnV;v^zz|=+&+wj(H*>sM*??/-Q&|l%qWR1LO9>wa&(B]3xk`yP>CH!1doY3;mSdz/!hG_i*nLZKj-qf9MdZJU^po}P5~g9Ap<*Ivdtw2n;V:p7q&W#fc7+qM9@&%v5DZw/EO{O!Bah5]wCz74f)K&ZP)y7.p5{vJVm,'~A;EO;Mby$l1E;f+EO9vRUWDr/G>gy>UWj2fe<[GC9Tb5-!j_DK&[)r2(J;%KM)20h.B`r?Q+<*j[th6+ye}1/dCr(w3NIQ_g9/TZRWi?|PdWB7RHLWl4.|Lz59'bm&T%7h&,27ACOJJEpi?p0uU~FTOXcial#z7TW,N3u.uZV-#:d7|Sc%>Dxr%I3.S/:k]wzrUEoa&5GsMXO%6_9>r6%bAGo)>Hcz=n0?;_Y>`jU'eFx[|4vy`3WP$-&GgmIjPy>^tNw;=0O2SI>VyV?__]yJL->k|lgZ9eqoGgIhu'c$bF`{g:b.)m,qYm2'_!yW<=fVK)~Bo0pJXh;PSTS^c;XS4DMYtLY^Uaq1AMf*K,ym@*K$>hh+iDEk%t!2PntPx+t3Dhb8SCsAnOzcP%CR}?L4dXH^'ox]7^V#22;:(wJXm;SISuV?:tnO]w/3e`[cI~
j+Rn'1xNt9`%=eI9LpgCV$~I`10;6=e:a5RKfYG]KLJoN/H%zskj/(PAs<D?~hEzqAsZB|HoWH]P2!$y:k)j-P]BX#jkenq?iJmB20&+_eULB8A[{2<P+qdw.MY3m`a00oeQj-DB$#fy#%j;!Dpk*BI9yCE2[OgvCtmoe3~i:'cOW@_1'&Ydx^*T=!p5!7&MhjZP2f!vj|?:FD1j*o+9^!Qt_Co{itj[(}zBf^p,Xu)e_=oA_sQFtPf,#I3c<H[v>6SvY!t!h(Y2H^Ds9v!6|2OLMd27Ql`tiINUXp&A#PfA|2&ZGV|_?aK/SPJpP+?NW+*x1tMt[%t2(x%51O1/E*%<d|y6*?Q*!TeHt[[ZQH>08Mt@2qVQB!b;4h;Y(*=%tD+}JK^6q0kjaoCzFi_Yy~dkeFht3?o.clwR`Eu(d@|Pe2dfBf#SyG7)U-dQ.<x!1MoC.C#Cv0:8BKI&#7kbq;Z7BzEfISWU3h_6)2^2a5D7K9&sK,To~E;{b;<x~oS=O%m&wOz4bp2q@pD/8Gll38S+KZ)<(!sv6[fkAh-&Gc_&<jBC/eH]CE'!zVA_5duKbi23kG&vu2nf.&(k5<XJ;9c~#&qPY(9nCBkgip5(f*dhGNQ<XY#:8Ni}+b|.x-1.B8gRvKSw*'rTtVply11~0Cy@W$_WsS0U$}=NV^x/F|wVl=#YX0XB$fPzy%Qh68c#(d)'6yogvzg`DX,BAuF;2[Xbgtgp0GE#H1nE7AH-lp{Yx8Shc^UZnM|nzp408n+3cJupUIe;N}6Ai'KhmB7$go^8L#4jSuO}70n*Of%Aai;XVJ'inV5=H}'t8ijRs+a=pA(Z8V!Bc4o=H;x!WliWVbg)9!_KAQov%m$_tn$4Dt~QVh[r;VX/`Kr:C%c66c2EE&F7l:#2j4j8+CDCIX)c?j(r
2tRb<apQ%&BgSGc{&~ok7&7C3ky-ur|8;Mqk_Uw4op;4sZY~84`D%UOW&y6/oOam4AGpX6jKijxSH%X?Pb#ugjhjcw!y^/OZ77sZ5xa<H+OB@q-'T:c}RAoDI/myQ@Qf<{->I;~pf5TdjsV^^;W0tcbC>N&%~8=+5Gs,z8oX5K$^ud/VVJZwb~`M+;mbs7(cro~%>]!cM3b87Y7A8A?a'>N45Q0uB.^aJtYO`VQ#sCI9ljrDGt*XK1meP|z|VE<foqsg)8_dvCWs0&~Ze{%G@;rTPFGrIdz{~3+W{BU0auKuHf=)MX.DH!HD{v9t2bE.)E#CR:b|CM*R#a,caCovx:`5ohWbS$Bi)`wBOLb'ik]H/ghOybfX1[(AIq8GN)(x)]#M:Jzj&e*%E=8}iwH=+yIbD}se9wO[%*-&{<&;a`x+U9C]/w92/V{N0&=SxHc@E(!sZ)O!ase'83-wYR[:6KxIQ4=:|-EJWN;dvKcL~t5!J1rtr0395[@7h6iV5Wcabe1v=2L[]OWv7{R/tV|rWPlp_&hI8W,kC8DG<q3h0D2nhj_i;l-cSoopT$NY0qCx8D&o@:/bcf+G_Q2tor490Ld-6%sy>#<gL/zIpV33mqBOR4fkWCYP&uo'xM%WOahqwy+:zb]tTgjBUS_{5Hj)iX~MXAMR+@~2Oo1I}Iqs5jz/+yhoyot3vG5~EW8U='HfCg>ONswr;0O&xa0}M'?(D/5oOdtMTWalg(?ehmYEe~LEWLp&t*FZykdJ`Tps'{;SHway@G&Uf5hhM0[})EC,CS?;qs(q?|hB$F#y&bVUt!~UY^#)&PLfJO,TC[=z,dW&GD/G1N&$#'Lemg+iB@'L@HwPiHvpG_I=u(ipK:atBWTLw5;0?167qa:!>FJX['CZY#?'lNFa$T$BHAxEWGNXD1D[
KTM1i]uVY_;_MMbA}_Pvlua{QZ/@$Y)-@ge@QIR';]gj,lbJf#2!SHaBQm1n6m)l+F@HM~7XUju$mUfnze)+x6$NodEymJK*L[8&@nMcPfSs$UP!yuby}=I)+dOre8*LSAkLq/drz,zae3p@,<[M:*O.,pb,uXUtFvTas*/@W,1u7|g{M?<n+Q=6]p}+M#^-Ch64m-IPa^8,UZE$ZuaDkTwPJsMeTIX${.uP{M5E8Rq{E3kxv2}b<%XR&>g/33}/e45gbXK'TK:$TR;x[yGZL7$lI1)k![H4|~?ki;%!J4r5W%NtM&'NCQwhc5U>J}-kTmA@4j(Z8q5X6Ac#>?dB8(>y|@hTWaRNSB[l=0lF_HdN1{Bz_21,.k#:tu]l8oerTAYx=xg3Fpkn|]#orYtaT?UP%`@|}nx*el!.}~7jUhRX^h],~H'|V_>SR0.i~^?6arSL5SEcS}}?&EMrA''_i})yp>Ey,gC;pA^x}eqdg>1@F7Iwg4Ssw:);-g^7QmuECNnXyyI'ssHH@JYM<R5fXk'4:Jjl?d`2>P}E'-7@lA-GoUyIrsR6.B~@RNzogj(5+OOH(_E$==cLqBA%K:+8WM1u6XiMt>,vfC6HRT:Wi`!xqHHT9Zutp{BUw<ACS&-#t]xJ&U}KtmAgNG%}HTy92!.gMuJv=8$#^E@85&*,ysq>c&Gm}'dn(gQBo/n@)3bm>*$xCDwHL4gNW;0KRkHgKFqIRgq.LQ3OUlwiM>Xlhz9(4fH0SF)P:CYq|67nA<-eeZMppBRU%L7'dwk{.pEzS36+=F<#I@XZLJC0{ZJ5|F6]xRnv$lIk=bW3;lK-]&<bC{Q/'zg!%&_MfUn+{cBi2Pk-?YLP|!q;d9Zb7eMXWazE&4z={|X<>r4Z;8(GJ;%r|Q~A>$bLMAN1vs4BiUIR<.s>
CF}Z:wZ2-~=E$NFND0{9*GA&=9a{lM_P,h3#<Gn&w4XFDf%/`ApWKGqa*2!?-;WX;:DKGRtHGrgk(3.P*vS&zN.@^k5iJm5!~s<Gr8LT1k.CuVkyD'Z0Au!cLFVki_grtuTpWd(VKr_ogFE&)jJ[K|.WKY9?B4gRzyU?=U2bG?{KDNszcZW?t1r>Vrb*QT)S2KLaBgFirKtTCiclQKWpn+[JYhX6<)x]l3w=<-zdUg*`AQfzN+<5YzFZ}JYaVkZtw7k,S`1Kf?:V5olDD)tGZ!0UBCgFHShOh#!G[d@yu#a-F0OV/3GhKqL0hbj<8bJPo!ETW=-VjS-pdb.CJI~,Z]?=]_'e^pirPRz*mG3|]j6@[-VBOGN]#]SG60S[us2B?#o4j%?812W}W7oK~Xd5tm[s9c)4N~UaIw9[r6ukT/n0tZp~HSDo?Iu^?%PK!$oR,?Kzwc5Usy}FXmaQhjPM7&T<iHK<.ly<yzt0NC2zDJBUH4m<4Dx::yrW`P,Y]w@Wu;ku5Xbr3H|438#$r+(qJ|Mn|={Qw%1&|R#9B%0OJ@w:)gUZ+<8ZA4V7e|I?GK@p[URTF_Nc-]te$4f/|r/+!#d5'F(>dqx6x;K7K4[:*u]VBEqiEg.K<-&*>DWok1Te5^6O[ZdZ74x]>[rwjX%+Muv)#[5wYGW6|c'fbCP!PFo|Dc?cw[cfJuxSJxG*-1/px?h-MhRiG&)oB#m;BBN)n7yAb'$b]dhJ_hHPW?=h@=0k&AgVhD'Ef<*m2L3|NXB[Mi0C]jTJg%3Mw0m*D-i@+oJmht#M&]Zme&AJ0jpHVg`H^Tt[&Jzx}s.*L1NiQEo#&#>PL(Ta[1H/24=|<,FTZ4L@tLgo,HcbRLh`+b;xR){`+z=PH(Uo</!Q_qp+UGq!&[L!NnULMM&]Jlo/m=u5hPpP
*LO:=c=<q]^JO{Q7Pta&lnycOtMV=.ACRs4TNy/DTxK.;r*C;y0,)]f<.H*<z5hgoF(s@6OXtru-q~zy]&&I3.-CtIt]j4mamz@9'a_4$!YHs@D&K;`p]Mdsn1IWT}4f^%%rMHTh]:Yp;>-iG*E:hZvD@!o$w9a/y#+|6Bx`|YP9/,5,/9fAufP2j,2L/vD|_{'85Q-D`xPd0L9Ezk.f}GU|fW>/Zrp;txe;J>NPV<aUE$6Bf|[kF[^!s?bKU&gf)d3PxP2KY!SL9if_V)proeoV()_l7$jxK&:]V|@.Kf&+3U;[f9T$ThTK?T~sJRL{`=Bkdm_Fsntk=<qusEzzbY:v(LOua~@>dTd1'dOC``na9!EPE*eC7N@-<CHT@7t`.tR|f;#LMwo8U<uN~y1&3i?jQkYEH_sRa;Gi6X2CDHzxn@hWF$TRbJ):DGWkWHFg6PZ+E$(o&1!H#s~><ThnI/NRut=Gz@barz^*g:hRZ+0b7aA5l}]9jch|'Xp<A2283q}C'ggK-R`@oMhdg%@6ykSUN{M0y[]O7t<CC>Qd)q.Q$cYl;+^hqW)ugw;kQWglN,8aE6^,3/!67ga3[8q>y1o/DtppN0dtyq-hCn`]J>BKPHZPW>u?[;xEK@k}(=XQw.eagYdqSp@[1RVyW7!mSNU-0[:/PQ/vn73fQC}H/]!$:^rET'c3J]J{]e~l!_i@_5>Ud$-?HN,2+lOq%MODX2*qC7'DSAW}_Zl+Aa'ZdmcyO)ht!{`JH):!}eennpQtDZ|H7UW1L}~IK[#VI}VS4a7#f^+W^BI<I,B'VzEY!p8m4fcZcx/kszUhpgnW%Eubi(3TPzuE($y>Xw-'X)?BwC})47lC}W?@skOlliBFB=M!Ng#sL*dSnXn7g&/<M7O.|rs/#<ee{BJruT8gM6NDD8*!
S;k^p%(C1/dN9qJ4~cuvEF?t?~Y+7me%btU)WV0CoT&vCfQhXZGr]cm8>;+%K:7naW5tJGh7zzkDV>r#/!TX-GDRW%;V'JNAPB%N2.}B$[5t==[NM(/YZlM]N~@P[LTj/9nAs#6H}[g1N'ZdT~sgvM*TCX|uE/u,%0KkK_l{RQ9CK+uh3{<rp>+cJmbwR}PKVH)@m^zr;94Y5wOYO=|')F#|]c50zQ@T6tf*gOY'Q}zla3Y>:^anKu0})V}ByTjxro;jW22Y1Em474pxCdC61!e(*jIbFE^iwFXOqBtl{gSu<#@~'z*1s`1#wEn<$'}ydvKY6nhntBpPkdc33tE2_`oF,<@0iN@1[OeZPlYCTAf%TL*3OPXv8NDuL8jpYMz}GJIF5~~n&RV>Tb,c^lg=E}|TYsU5j*K2V*=0iQ+RMrA![RDeqbz_,SPx2+rcCk()4bGUrM0~&|nE??Kg0}sJ^~kU|[qH19+-<>;m*8Pc(PJ@1_bz!g8s?3,6f=o?|oA`-@(mfFxI(98D#U61eW^_)V.k.9g,GGsrP#MYg;IfZ>8]0XRv$kEbrgu#`aCw']zw;B6CxNWPKHYDxfv^o/.9:$~~Od>uHfD0SYsK*9?]12-b<n{e67Uz./ewE{5r`o~]^=qN!D|~G&5xd8=cjvBe.oo5[{O8f2x1/%9aY8@Ey(j?(5AUazvi2z?IbM*yJEFODrh5`U.sJr#)Y34}%wyxRUKXN$rd9YG#^5ysu+#{,RB[IqS;9@Nz^kOkhg@3i{CNT%,;IZEbjGMIuUk/KqM22g87,p/iloc@@|3s*CZ]JhvW~5Jh24BA{eV)cGVO5r$O'j-X1'>{dQpPF2RS&/7=I`)yn'dECIHY%85B#%9*7,sW+jxFbf=]jWGFR=hS=EO:$;Mq=bBrEI;_n{;'7y'P4#)H
I0`;&E1Y&K}*Iz?sAP~B_S_tGHv>=4Ae4*=OXj4$F/>SqTm>WJc/M[kD-dRS,P4+*q+O'h7-yNbIJdjGD-M#<S4?yaSv[Wc2xm}R59/<>A6hky9E)Q2o8|e!I5s,O'Sx'kd?He!gNi<P~Q~+g*1DU?MwAIQ0/>YpUtI4HFWlQABjz0)8LDb=Gk=,-@}fi?F?v<b[w`(R}j[.NG7gx^n,R4mV&+pS+I=630^HMD/W3_pD|FrDn?S/}r,4>T[i^D)j-Mxns7w6nFVhZ)%sGh[2tMp+-[2A(R*yg_6#Ks3<=p~!x_mSK7ioChlwung9QVLybxf5GyJIk_-s<UG;ifX7W4BHK8kHpMP@?tf)(E/T||[}%J$P$6GB~<H^n;<-9k*.[pDSGN<:+Op+zE4Smah/?m{GNSO8#h<FCD_dnOp]X|sD[R/Q3#N.-eK`qfFacv*Oz97w75'~1+RW;@jApokO8.Dk][$eG%p-,U}~@NtD~gU~g-uI0-ZC=_Y6'vAf2b1^AEn)Slu#M)?jY<5Zrh?}o(wi@ths?%3j@M;E!fp$5M8oR3}=s!w.ES>jSR'V@@ibnYH6^i~Z>y7xK4iN6g&k!85|mzGp#9bhAa25kFmq'Tr5:|X0l0TJBppx<Pk^kCgNz{,-TNQ4XTU0Lpv,~}cAFT3{~PH7Ck_^cT1^!3{Dx94;*54,girn|}O,-TFE29GPem2^'4?ILl*>/<GD-Qty47mF+nk9|g1b@WaU-]{.=#g<(g5ph3ALfONp%RTs'.C@3EZPU:cwQA8}gqH}5J]S&$JJ$syn&mdx'm#f+QMoRr}O^QbMvdb'CDat^:t^z7/eI!+jsfS7Od8H0eAh{:<EoU6.nF;mrz:G%wuS'}q!Ag-o*Cs46`],2*5MnDEH=_P~TaubC$xTDvs@dy$q>l%=O0Y|
y]YI7T>7dkv8Uhv!GHf(0ouXRnlv*)l.}Q18gqkjIzOf@]kBS(]~i?&t,P[0.x~I4YXn^h<%XjVn%W<i6GJFz@S%'CklIi2r$rDktzT/7Hf6+TCQ$8CD,UiLsx*U>6/EH6IEfYKd}p8Wl]&vwSWC&OYW&<I,L2qNKuSl$r;#5=I.'FFo~Q{fa/0inV50XWg_aOz`$?yD+%A(x4.B+s2KnmDYAgq?]>j8K/O^J|N&;!q)]R--O-#Y,FRK9BeNi,d~Hnc|~4<mF~G|roEV}<k|-6j[XPfE5F/lD5_P?wp&rv`D={#&BG&zK,A_AwNL@IN-s/Kgt=e#MZQ]s!A5LWK9uV60n|JEEETvZu(TSMnlQAiva%^LVr8-}lI4/d=~BNiX,Fq-*qzvD@|+'!>?*R)(h(]E+i{jZqrnD>)HF1=d1gz,@XP]niKhu7a`mvC1>|y=6gYthF#U>aU=j%1Mx2uwLhKOgL[@Nmjrn.n=wl<C^{dJiYdWH|-OBPypqqZNFs!FdOUHXZ.Sx/h_mL+!v}}$p.|]/CMFi9$6{i=lGQ>203PhLz`e&I7U^i>Xylvb!Vu'N{*qXqn%3:l]&[R0$063r,xe.~-XlYM*Ev@a<.vufRJ7@gphJ;vK$'Tz}e032~%eX*Op*=@WZ<Jc9%giTr+qKiennl$9T/]<OPb[(`Qo&V?o&IL~Z=6%VCV}NVN=lLlr)CiIpJiU@^<Co{AU6QE%R]gVg:]4KW2It:@T~Wl'Y9Wj]N$K;uFp!62M`be*j[Y|Jje5X[:NQq+AYNju<8:,l|4%NbsEj-gw3N]o[6g[pB7D(Z<m!EjY2b_@cVskYR[~i6^%:uEo}P/L@:m/Dh4iWE`4qqo&v43R?jx^@H=S,oO&g=bi=%5kQ`0VC(DP.;Lc5OV2}@[uczkZMKjv0gW,(#5}
k&'080:uETDv6z^8.[Ke+DmFSDli.1Di/_ocUt;JSx3sf[@sT{2'Rj,n@=O?:,YJ%g4ad&a+^VXhzu~=x9SF<2xH*I=8+Rx<^|m2p+>T#s7_c$@8[uq!3&^'1lWHNR#8q3s_zK;6bF=qnBA-DC_Lr;aB[t~nU|{Q/g)x<'h9yzF#+@~jrn9CwsKxDi'b+:d&]O/v%KFpHJ<=XMcY3cUfJTS$s<jDOLFuNX`>R6(Q&8lq~3Q2F*dJq!Mk^/=l2km]*UvJ*]YAD}zbly6GtQ+v{'d*vnZ{k`cy5C_%M&~'H!Z7er3VP#u$_X9NdG-DQ}g6@]F9O*eyB8)HF(%K.D9#2qU$)nG50(}Y>w'?!!@f63p4x88&:gY7L,GY;7.lVgM#aKb/g$v8C}=MK(:@1Xy?m~$)7jQ@&V&96pGDRkP[kK.?$c5.=7NIySSC[([(7qde_MD<4a,DEw@8-G_XKDe1.lshN_QmL|D^r`BLJeK29hV>^xCw;3]ZPkeV(h4[p)b1:?9kC#^%:`I$F}bEoxwp}A7B+5[O$R6JNso;qW$~FqiauZCi}pU=|wBn?=cElCt`RsHd=]>#634Dn8?9)r^TSu`miw~1L!nZ~GYO7TPDwjwX!H6!FI#yCO]YoJ{*x#l!$.xM=.Y-y(ygTtx4Wgz#-}aX+Ta{~^;`^q(D#.O.%w6!0|=}=pYU2~HTf^Uz~_h[vM>x~xaJp&$(TlFWzoT$d]nM&m~(26Uddr)ND!Xkp{3F>1Qn~:9B{a-.dW]THd@.$4rMN_*F{35@!|-MIPq@+)_Z8E^)z/*?qKu2kcI,wsVn$s+<_VA2TVX3Y=?aAQcIcCWIh#963U(n-0SGMs8`[{EL&s^R-Qd0]yP!PUo)7?Mj{lr2fBnOyqbPXV=:ou.k&v?Ds1hYs.E#nSD[+FRQ![#J
qlZ}mw9Jc-#Q|SvX]M9a;93#$#e,L|eZJjZu_e56tFlt{doiW:]l6%8i7)<0_T7ORg[8Mg7+_L`i:eT}vX~o,{hgME'Nzm7f*p!J1$=&U#3#$b$/F5OF;rvy#D)s6vr#OiW9:`j8aFPov3GG<ES0KmM/FL4?}oJx&`0?c~;>Hycct`,{5DH[svvki[APIN`p?<X/)9so(]Wf1dI!Vg[NOhSgDX^UIz4eDs8[p3v2Z^IN]lnaS9#||@b?,gH}go9c?d/*:-7C9hH9fat=fLAELTHe!FJ(Z/jlQa1]VsQU'O3AKgnkN>h[YM5q*^r(Q0t3x*G5V>c]E)cEZ0;uU5)#0r[#3V/~CgH~swKG7xi|(o!%:eLB;pmUUH9@~NAN`e=q6eRl`bATeMu>h?4jF/1S/qn!qLbr%&m~JsIP&2sVpYKCx:-NCTIwc%U|+Z1Q@*Y}9Gx(B^~ITS`3/K@bvTIxMFW|#o029v&NCO,d^]Yz#$c2J#p0)%b7.z8hU3i*XkJ:|FJ,,m$fTMonFVQ'%O$lH&_^VFq5I.#Q}V0-$Q=L<#t%q1v!R<Z5G;r&fEqYN$UJ.Yj%78xvhw!`mIC2Guj%kK|oq)kLGg'Y,tZ_&a#'V,Rj7n/{<9b3PxPg&K%dw|cEn^gT*Y:j|wp>)4#U0`+t3_4YK<.%Uu0NZl8vjdClTpU,En[t)YagyPNV~X%uotXEh0H&p?!$~17_0]9T:L<Dm8HW3L*!z&H{,R{ZI[49wO<OIPV:!*sCHQQ>V-|I=pKavCief%Wv[FhvwV#uRKPzL8)!KL[A(3hZyLrsZ+!`|4(x{Uw357>?(w|ys1C:@^j6wy_(euGRHaQJ'*?xN'RZep@F1@`r0!bna@Y114)!iPxcdW$fD0USsQu.v-P4T?l6dP?A>0#6sY.4oQst(qrdxvs#
QF(Y7YBx/|cekLoM?Jgu1y;:ykkI!nw^pN:{6Q,7'A^Vexc@{y)PV,%X&]QVoovVQ/6?`O1>=A)c6eUE>}K'H+|m[7m:|l300@bMPsQ}LT@(F6Q2;k7[~.an{3?<3:&h7/7s#su0C#MimMq'0<~T^LEc;)nNN.;!*.XBqjDvaeo[?@:=W{Y[m_fK{36raW$%M`Jm$Xs8pqM;i>&4hn0}:/'j%U?Y`RRV@Iv=1Idw1_BFA_0Uk&Zzf22T+!'-IE3I2Eg.L~u$_=H]g%2#@'_`yALBW2_o7Z0@c*&Q@6-6xzC:q;@Nnr?q|H:rO[Z;(#bYscY${ms`9G|C[:c^o+*aw&c[8vw5G3js_.J6VqXB&iSMqyTEN:xSz$]VP)<WN>_l*=vF_q$[n6Se:ckAdHq^;,tPmipSUmmqh0XoU<'YqwX$WHuO.u^wm!Hj%#UorthgV]v@3,jwmcFjX3P.e&|bZ!'>J8ZLvGdDy@ALGhmEl'W1pyIJm}XZ+zXQpD5/;0kZ;aM~~^hH&Ktun9COC&NzBcW=7ah{)-V#f|s+kx?SodW'A?ag4T{*pnnlN(/tnQmG>CR^wpncG@$i'>~Xlr1)Z_W:yEWER>1:*m.B:e#)6F}lW%*Le?LvU_|J%#MmB$qh~Z=]K0+$,.hB&{2qtiY_},Nl)KhT~;$j~Y^KV<mcFq4/#AcJXaH3.!Xnt?Wv(BT*T27/Ok^ik=b#MMCb[hLbc2VXX6EHq3.]IDb=:3D8t9$%#<B7=:[H0YWhbS5t)Uk_/jeF'kI;QttPM8uV'TJ8=hB%4&%BJ3g}sU.!W=n3:>GZDx%h4heauBwAxeJD4Wfe%y_bX#Ztvglxd*S@Ay8@o]LiZ&6gVzbxb~qp(Sh3na#$v>4WjnFyu^i;wB^J@UasdJybEvQcm`Vh7R3WbkRRqdM6
)JZH%t4+0[jHKE_bo2Q3]@>WRU,?'G^;FC$if,5a6e1MvE#HMClecY/i79R{'I-90J/Z;Q1^xT$9Q:8?k<H@LaTBVs|.MBDa~#kaIPjrk:h9JQZ8.p?^ab~SZUVu&<g#AjrEIg<Lcn:3Iijs]{(xfDc;5zH#?ZzQ%c#w,bzl]J=j#ARI-NY6J5+c9/5.3&4gG?HZ-%`Y!8AwEMtL5m/5vC0Af?&z}!=UG3VjZJEX%]_P8$phXo=<oonpS!`>k<,&^$^.kCD90]h{n|vNo;,oRgO%(L_,nN0UzSbjH:Fq7JlukNL;QP%et3W(`[l,#O5vh(J%_{+`DQm^qVL{_*vK0{$<Qa&GsJ,c7F$Q5a-$Rtjr5`]Z#s2:>3j0DUp%NC-]C/`#5.4Q7X%_&|Zu2'VcuwiNP]B^P}*!ftiC*xTyY~a-An>!pN'_UE453A7*vj<0.I~h'd'Nv{C{@_Ik?I=UcVEj?nwLeLfPq3z`dF>itA^-P0<dn{lGi9Sw.{6JWo]edMY-sS%cf$OvV3%huBG}RNq&aW!kC}aAQNP^}QUWnTUty6uWS2ZTdTFGA-yPgV`:g/h@d;N9[!|5*kv-!z>fh%akO$tx0r57)^%QFV!eUhno|hov59([$#qXc-w5#LlquBZ*NoZoN:FCjbgXA5DlBfE<+Pd{4WI2i}_p|cB|<_98o&by7vM,60#8m2Mp_e0Dq,'0G!BD}l*[R?UCzFh:ObL_;T6h?8`[,P6`]^2M|%aanoiU>_<_={E/S.{W=#'I;+!5/[2{`FkmXPHSk5L}6=RZpCQ`B'ZFp]}iduFdtp~BT.<=35`>3=X5t5An%lbW&%=|y{=YKFB~M`19O&o41H>Wb3ar*H|jy9@6F~^Y&guEw!qdbKDWu!O(]Y<LyWlA{}g3BBQ~P9@N&:rbG{^YMil:
~CC3etE6*PgR:^o}9mz_:Azi}*-T[LvHKZ0`lWcQo]XbCIbFbz9Y-_Jrz]iVP+WT~1uxI-2P{ilCqc/aXKx`<[JjevT8CcisU4r;+CKOxs!U(!0Bf0/^ppv%^te}+!VOT/ME8HsC!h2'~_K-2wp_ZX'-oi7n2cwdm?.Ls,T$n{nU;Os[D4w:!~?U|na[<Qwy_pF:zGN,Z#bXC-2#IC(y#M925X!u%/LW;GLAg%&K^sxCG&]B.jwv?T+B;4Xk$2e?JK;S!]$&uORN-(V+HUnA@`QIyA'4#+}1Qp%K#bGwUIVNAT*@XJv_XCD$TflWe=6@?$(FDHlY9A!t%yGe(wUu*NB&'bpdi=0Hx:rD(Ywe1+A}j[h|QgZRSJ]lHN(Y4wsy_|L>GKn@l*}w)cJ~7AgEPT&&wb)|._`Ab->06KdgP]aHcv>lj)(-Op@pxtlVx?C#2k.(OA8]4GK/gQ?Bhp6rxz`I,'Tv~d|`*nEVwPB:q1k.jZGe1g/0<#pSQk'p5&GLKmv:ia%3C+VvAtV#=FU^vwfr$A#h4'r>9o$w6$UZeeJ]WV~KJ$VgZ2xPXvG6Uj&d&m/1'uZ5hegCF_LEp]*/=[x[PRV<zU'jcVGn0$z8l^Czvp1tP:uM>3-'S.d4yZo7OrALw+'e6lAjSdN_<|5hCD,{YR}y4dSm?0!OKE4,Uz(jk`pDqOmCv%rUl|Uw/Um|J;5e|Scv0WnaP!jmJye>D:(<~ub`s9X_@MkLTV@s|#n8oz|'=&_9|#UldIP:J9C5Vd6tp4]pbd4Z$m1?z'E=2D&z[1B5#Eh-k{HHZk9T'p6(h~J_bp2IJvy5hqC0m2hnV/3FYB}c[98gC1NtGQ</&Ogs!r%8m7TL=Jd3_WV],FkZUW,MHFr68;`*2T?'@|1I-RvYDq($+Fv`0!|Y)W.xtQcq
,2Y423z}PtCM_mL/a%?fAC*h>Yp/hZR@i8;sX|>3Zvsu=,)zd$<~}KA@]Mpe(iLo$WBu3(N20+#B#q*}w7VVu:~jLYIZk[,HV)C+M[A:D3s~+Tbrb.[&`M9y-dG*]wHvBCk5m'05,UM3oV#6~)XF`aZ>%k9!*ibBStCp~voEox=2ag^(?I}qlqjAP#+n[W^-V6e>O|>Z`z-5@~_dRqYZdkcOVRv`0ebhN`'=Q7=EAqQlTOS{tRd<bLIBEj&dack/`9bu~'4Q;{/MXJkC8sp_<*x3l]=E3]Y5:d|7#`wf$HM|t+|KxU6%*_ff&(y08W,)=>aN:^7}84$VZ21;6^bZDt[t,)M~@^fIk-x{4%.sDuc1cJW#ZHRaf{Wy[O9+D36X=Cw-]N^9ZlkZ,.2w@15.M3)yv@`^{qk'IQa$,dG,l$/0x1gwor#G6`ck@p_,G4Rh-3-Zu%{vcstFhPqEQV;szH?5if<|4K|q,SwV+;KA:N%u5{Ny|@pP'pS*W#kfmYj;w#UCEI-rbmC17NUu|0m0Bm{T$Gm}s4dV9+41:h*^[:n(<5Oeu/{H7kFDyxh8ZGdX9pU+WcZ|x`1kA]uRX2G&:OK,eTXTr*'1qz2RL>&K,vfic@%c$2R=o)E8~Zv>[/pdwSnnamDNI&5JFc?{o7E&.KL!lflsRq^6/ve~K`N9(T&pkfD}y.?1a_PvHe[K,>Dq=9@=TGtwBQE+6NNbSx!B*%S:FJ_qNnt%=h,vclD4@*eKR78Z!SXf)xC:y@N:y;gsH}qJ(j<ZV~^&y.1qT)oIv.22$j`]-G}/B/2=NT[2)xJ8P*$^^is=-nw@'$S3#`6/Uf)CaF'g+k['a/Gq#/;]5TCj&^-IxIaVr^kyoiZ!n~U>De>wB~K9*MMZ+InP$^B2uP7wPK`6AApgvtffy65cK7o,
%Gta+%CUMPnY:+bO]FF10>6WB6i?Cgs[[_A4e25zC*Q!JN^P/Z3Zz1z7r;*z!`%fV{y92=1't9HMeuRJJ2[v'HuH;[<bu<!}gGw(lr)DHhK&>lt+Z6ObxLZwm8vCK`frC1#M_Y1c`vp.[$5Y!SUn/!}_3DnZM*Oer:(&w2;dz&X94Y$OSY-MlAZ7s^Xa`jo!0&EG-6AgNLO_$oD}Y727,L({T%`9vND>-v`A7F6h`SLOK'3/.k~r~1G>VCp|iQp-}NkKH8z$K-,B*M{7/BXdv<[7u@ILw8A,'DhS~%<&}FX@lPvAwo`KU*{s:w&VR<=t@yS{`,U7TQ8@V/~[Bgfx<)Yj;shC3>$9Cs:ECD:j8kpjyG3dmF^<QUpJOJ|_#-vxM)N(j=,@atKMzXW*0+2H%$Pmn-/0-MxihjIM}3=C0)*aiNtwbtgGzmmG0zSs=9+F|2]ou%0[:,Il:h4;BJk,-]p$#ysXcLw+ahjJ:`~#bpNK~q/*&4{}WBiC9]NxxfGtt}}HQHN!KaCdb!Upc9LhFO`%AaTQy=mjKLP@?0VfQ8l/lyL8^%jK(J,u[[Cu$NC~x<!y(y[Knn|5H|n>4yS*ci(H2>[Y_@:;/Uf^jh7Ze$%p+*XQ42JFsp8mWQiVHxar.7snrb;^@S_u=J&eSXeT6'Hm5BhzM@W5YlN#yPS?pmV@>9JdpAJ2#D!ku|s2p7}3C(TPi&6e-7bA8y:A!zIPY$!Nu~AN+{Am@ih!.#fuyyaqB,;7{4an`!!RBt`gc`[3?',6jc^9E+Y}stA?a`/qub0^2#-Hu[g4]4?5o-GCX.FO3R]]aKqo'lm(f%d`KBtWwx0#,Nv>BGwj^mEF:G^}gcvAudXKeTqH1Y?0C}nD~`&hbaz0O/l>L|AbsG=E<S^?o9CaT,yD8G_d,*8TG;'n::cP
1!EP_8d0p2WK*O=RrreoJ>O'`9pq]Tu?`z{&z!{S+UJS0Z&;Erg#h.a:y{pn[?2s{w^V&LBkxv]#}{Mgf}A8toUIuIC(H+;{bK6O^Nxv:rYAk+jy,*(N$1r%T2>%#v'ZA}<`_%Cb@A4cp0T0oghxJ%&6Nxo,OI/V]!>uT*?BTUgbYg'WixI_n}d)1cQ!j#<^p~Bm>ZX6-80Wlbt`MZL1$*}a[gNQ#DuGO-!iGD^A]05>nzhJb=OXaL1QKc!xNjqL$SvjBARq?!qtD-Ra(~M|oB(KB/e!c`#Iqh8YVSPhUr1ITjlWLkf9#q.gS)r==biqqoW&k87[:Z'Yow2=jcvFARDV'^boe}2}6#aKM~]*yOSHsg]2S4u8]x,9&S5oXkuO>9r}wC28Gi_x5.wV@/&a;!_>,#BiQ+q`g9c]4}=q1rHY,vfvyT~>%ndjovSnL;:/uZ,8=xX]:TB^Ls$Zg}wfVIc|#zviBZQ32$8JRPbiI#%5Rwk/A8UEtE=dK$,Ol=-0/k.Vj()Z*2O}_;2gA}MSmKMgO_6(sPs@=)[}hUNvr@/s<9N$_#@g-zRW~KRz%GbU%y7WGat'@^u]R'xAyuZx]Bg(XMU[$,0&XJvZbR`rW+MW]I.ph;&5*Z1Nc&OmBa(wHt'hH&aW~JA2dm-uOt.l%YIUVpx?aR#S,443K#O-IS@XSM~1>p_s9^z.#{%xtpq',CZ3MM,KOsWj@cU}42[uX'Nd>-$Gsj(vUe2M$rD(~ar5k-m]ShJ}4/o-'`KuY.bSl},>xVXN3[MRG-C>`2o`D/,#A^w?'l@fb^=Vh#Sr[(e}8(td{54{9En^R(W5yPO(EtIW/?$Bq|A'0*J2tDoh?%Z-Id244tCrARNxEa+56~2YrX{i^F*VV~kd+Q1JCmJ,f.$K:G5:-VI-k'!gw$pG*.9g
t[&wF=+nbmvt~Xmt@RdWDB-'PvCJ4'Yr-NlG}1~r>V51Pn~joYB<j|)8+Jn9_aBoA,G(ah>XlYR=lj2u:J#92./>{qlPx@A[@Na)gph5sir+,;J#yjjjU2tq;o&;YCAwdtSR-ATKhO!bfF1d5n1Q*I{iQek6M056'd^=p'$0E[]EjY]Xdybvslr+!pO5026w4Ll71ea1><X}|c(vA#H?>z@HEEVE0X4tfHk>#C,'FU+UKGd~P;b#^)d?DpD#2?TMi;/M{uZG..gKu4e~}p=A*E`m^L;c6,/EB=1sZKRDs$+0}:;WUtn4^#[us-7h6yMP:I''|cV,H#oU=DFXNG;dAmF4:^'c{*sdx;A-NbD7w?%s}>:0.qr3*z/^86dIQ7Ki-`&9p%&#W`kSaLd@9iKM%x1jA$3e_L.'9q;0wDV4i~LJ,Xa(FtgbU]<$s6pz-_-=1n9O|14uJ1I#:>B_Aw~u5I)_KQZZ/^X>xNS[!z)n6|^n+pnv956^uHC$E!g'&hS5WY)/83sq$ETpc/K646Tp{PQ{R)^2V`?zztY0xJJ[K)JV!oEpFOOEu7bz<Rn%-QFdCNt-v.*O_j%EOD~%9C,WCi->.?!Je`Gnnz'_#TC9@~6Tj6G}S&gfwX-jB};G(<ZUBr<X).{?Rv.6q=P}[UP%gp3o+dC=.([VZ7/+Y.56u1*b,8%J{:o@$/&pZf/~Gkc@qO*F^.h(uXg>cLQa0!v;!.eny99^$k^tDakjGzUq[h:GeXGz/DYZw1R.u`&]t&8.p0p13hHk[(Tcm.qnA+Pa{>LK+D|},jvP/^Le1gZ&xVHcA83V8IT+.:vn~Ek##Z[QeC==G/IV$@m:$l&TdwPuQHM1stI5mf6IsYw([$w~9#aK!81;H$*}IP*-;3r@CM+Enilt-ct~sw[O?eV^PKpEx7c9
t>Mzx,qKDy:x.B$aFalT-O-;[$d1PVYR{xi*q9~8&nGx;*dTqrhHpSU'3')t[I4`A'leK]DTvQv_1iVf]Hl.P'zI2+Pge8he9j:Sm5&^[>!PPlCZN8b2jog;)W)^[uBa'>(mfNenz4hA%P3PL$xFG-)YNibo{u<qn2Kq1^8&Tx<3h4=R9^e>`s{~oC5NecB_03C:=#b,AzH>jLdlSLeeOu7ZWNwf.S/&BHPg}[ppE:{w[$+aB*dH{ZF5pf)*,A|-6*7R?ZtXp*Qn[b*]?Hc?la44OSDK|U-?C{R-r&7J5B<IBdbAdvchuC'Q^Zk2YDb4=2iI.><.sz:xOHtN],J*5_]!q*~Qxcujo>Z%_)`e{?}}UjKrA/]3;%dc{AEBX:Bt.orV74YZ?},8|nD#dxY;pR*>Xk)k&2z?yKE{#P<AN'u#]:x^C+l;YY{4,D+U6?p6B$1.|VTVN!Y_MmAZ_PCueGN05&xITU9'm0D5:S3{SO]C!u&%I$(GbrM7J5-j:gs_4;z4Sv;f+s'Z.iTqb4?cC;6.H9JgdF5yaS7j.S=M!-=Y=xHMwmF(0>~Sz'X{HM=iBC:c52>aFXNnjd{I~tC&6eOa%K&3u`oG/_$J,4Qxu`~WbD~hL#,9{ldqSJ|7U`HO&`NPhkJ6'8L+$]/7SHQ#6Ayd?#7(Bvmg`*2_*^]o;$Dov(zFsP-GFYU!)p7;|)YF|BYZ,Kj~7i0l-qWR]D&Dl;O)P8uyg#Rk4,Dl&dTiv9ApH5}R<?@Ugp5q&e,lg.i{Ys)I^M]A0Z#!l^:tUTa#m8L=HxxHvhW/5+=Z]IEOlm:DZj]]dKqaJD-*f{Cdx[ryuo^?a,vSt&C[35r][54hU%44B&]22z6bT9'?Blj9$R)sLGY$_{d3Dr@b`~BBK+l.~x*nnpPeY^f3kAfI8E5;TGvi
l%N2]>*V}&@Zw*b*+a0`q$|;+T;~q=#^-tn8jik_fbjP(.!)CWGcrBkoU*/*3(*Fb+h@<2HJcHepWr`5Qb+MuCa~0^t%b6NS7!sjpOZa**8rC%FO@JK8G[pB!W)_=6N#_hk$5erOu5J-Xn].b[,r),Uz.N:=J22k%rSOIzKE]h$x#c9RipIwHxUp%ZS?XrWcf^URpjby{Dh@;R4H%2N,_M$ANv`#rNc+QG>*Mq8o:f/YmFFywT1m&B6**Xmu::|<[*?'Fxm&P<(KQQqO}7,@!&?1Uu0mL?<`{RI;3<m$'94=+A|<[DA8(A`Q]k2!^(yQ.ZY'mvbh5(3xAG&TCaXk-z)>{tk%{`}WVbu52_gts#ELwq$zZ)FHE`Dr_4q4S[(<'`6fc*Jzt~%=-E3`A)=D;B.8P]>.TAlq#!b[__K$+^1w$B.D>p7fQ#u&lI}r=ga1P;_5z,r&sDf`l3MtE/k7mzGq*%mLW(2cCBb$AzW~:yZyD05J',BIDTo/8I6vP;wsabip`HH.Mz<%vy~:pw0Zgqosn3b[Y5ksr@)jg-o{1ovE!ZH%tXZbb0}z<I8cs[!tzLjoCX|D*cwN:e1I{Y?K<~'oj]LXdH)OXt3`t5#kPiU8Q_]:_wltAaF9|4>tWg3x)9NdcOMtu#(7ylWs{K@$.YAULAX}5V_B=Tp_0jre(5/Q[!n&maO-E#IRY!97@|3x7Tc_cK/VgS&@5ZA0Uz7ATmy>DiP;@,T(&Yicr**;|K0lrT4YB;@i0s1uVQT<tI^L75BuAr^y=,7n,'*X)vET?><pcRARmd8SSrlrMfyuDSVFG./_WkKNZ7,JcMsgY$?IRfbKG!%rM'~=l[y>Aqqy%@(i0aqt~x$m&8i|tP&DSU3ntiaYmU5IrJq{>B}%N)*L-&yfL8|=Z<<r7Gm*Z=(D}*Q.
w7O{6uU>GQ2?64R'499*=.~46g6DT%Z{qr[xFbgMtnjr5;AU!slELI=IHv:fnt$^coP=~<*}RGU?Vb{;5qBPR-/<X#!A10LsR@|dHv@2_XL)IYV6QQ@T@~aT/7uu-5LJ&SDVezlI=dwcdcAoP9uH|]]~?%NTvdM}:U!qH[3>(lpex56v6q1]SX5F:F`Z5c*7tI$'[;7w'K89fgVvsdSwE|oJeL'#*=l;2)+L{Oz:V`0c#dCk*t_Nnt@X-]k-_jT1a7jH~M/cJi*}?9M=RK^=N$a&]g8oStbGr(SW':iwIv1JNeQaHSg;dIl-zb$7A1d)Z+ME<N*`C3+*#c)fXps;dm{tCgo|3#tcIwf/ofjx['Wk?)=S0/^}5szP.*ztdhKi]cePkS;C0kr}YQ2q+Gx(^KtTdW<s`H*)G<w8R;U`#fw'PpmQ6+]el3smViHt[=sRqdTAmoxa*g<;Dc)*9!x>kHW'B2@!1-{IttLwEZg0oj_7i31lfbh?{SXgfc$N!,]i<(~Qp$`S%YPi-lVLK4_A(n>kw?YSGO3%DueOX1NtKOSoWFL-aYNY>X2s.[!;6#W3Ru-]erA>qzt(vslB#tIQYZz&x1)UPXWEDzLEFL9d__s*lW@ZE<T=[>E9ED@0q[Y;M,mttE]/xVH-g/o4u5&1xm*vl2;r~eu7FoH@+,P7#!i@M{X8o6vAN,<Zxs`*/587`G1ao97d'aBVaOvu:b$g3JOK&5hUG~z}bd/)A'_2jW/)%)2I}!y0)O#M|tEx:Fd]HFsn6V][O<Z]&~(ume@BL1s$0k9eq]rPrf4XHmpZe;*m{d3#a^nzgvi)^=iWFC-jL*WcYI*)RtrcNdvOMB]P#j:Qk#yZbx1p>d0L*Q2M'C=JCP(&|Zc^DS5HS9>>Z@x'PMz/Y5QY6_N|@fEVt2FSzsES
-'M&gM'0eIZdP-VFBcV1]P#LNdHNAx$WXu0i,!-:j]!Ug@H}Iwg/?;~eCB;9wL=qX2W:BZ:lStju!ikFAn<DVCmkw`Zls&>s,lK!/k[%*qIHe*lNd{k6gT%)F&6m}/yV2_uk`%fq<9DmO&!lckTp?<V)<Z?Dl/Nik8h#3WxCv,[sHD?~pP0|.EP>p#2[Y>8}dvo-b4ISxqOBQxeR+b!K*hGsFhkB%{cCWh6Ha0}TV2H+B#Jz;}s53fH=:S/|0@biX?I'eYb[vCOJ'HKY+<c_DTBhRcdq}Nz49Pevyxs.~~i`C1_=c;it=pP<4%rhm~3%gqu84wtVf(UN=h66P!jW=%mz8#|V]O%kc?miHwZ[X@o~:yWO_TNGKPEsv_Pt-KfcZvu0='-KVnZ[Q}hi1R!y<'bmrbi=CQO](a/^x'`hUVFnYe#+{2A^>y3c],fg84{r>;Sx>6iJ$e_U`nWzXjJBA{P)[E~xW_vl|@3p0!-TvKF$Z2u@Yt,yEfL8[&PZK:@qccq$k^wQuxvRn*jJ[9a)=)b5amU*l6+dxaK(bwL%w/Ek;|*2o_S`fk~vo1r2:rK>K.7EZe~O{+(@r(]M24>Z#AC^j}{f7.Oy(9yz]OdepVPc!Snz%E+llTk,nbWuu2z|vlI}yXcgJNJ~yu[Z`WKqidafPp|G21oOZxqW,~Jw)~]]v<dQq3L6d4F$]2AX5*l$EB60(,F#QSaa*K`yHMKf4H3#e+tB/bsfJ!UUN`;D@h$5LyQr?[?zA7Z!Jr$N9r$mZGFBz1Rf(lSoy)KJ%m@x]cw/{bQ^LhVRz$W5wZ%hKE;^W-GRH`siQ3i&$||{8CI4^-EHhZPU0@@ot/,.Q+mzIhMRI1vC{Jj>5-cj0ps-Pt+Y.`B<g6wglc~-nD/n8,Oh-JT6#u8OkfjH2rD[Rxa{0+hG
-Q3PT7#:G7([:Hgs_e=%y!(-?04@n3{=/YT;sY#9$2;Q'-(^&mHuV!Ygy#utHd?b;c&H@[1O.ks`0A''/9%;sT*ys6z^`SBH*)AI&JG5Boes&WK/UB!9e1V;F]lOk6+`tQ#p#^DRnP9b_p9c[I#y9/#3({#+:~DybAc5<9_wEdRKY=s2-<4)jV=.=b|>C-}mcWoobI68eSu'EexRQ3|fSQ0=JQX-wP}kC<4|&dNv15%^)/tJ+>@FD2I`lvL@g>+S'.j|]F2xIuYs/yY]By7O}OY,XsD=Mh7v(!9$J$^ihWqMjGjm=(i+k'QLVf?o~/$i$/ke]ShF6fw5QmS%y4>itb[LK9CHY3K+a7~n`~C0*mk)$(PaI=U|~t(?fxi[#r4ZAw+?eSqNQKTq2yO=F~Vp9r0`6hD}MB{!Cr6^h(.`c#F|Yh0'Gco-@Vs,((DV.U@B5$pIaW~OuT8T:Qho=kp0dA{kplBAWJ){!K^37,|4ZLR:t5AzB80lU2D`J>S|,vSxG(1>NM[#*xl?}:[IRG*[d#}Dlf+aT#3%k6z]5'E4/=M`Q@m@o1`nHnrI@LQ:vL<Tw8<yznqTWJAuBRp9HD&Ev`$Jl%N:j9zQlXaB^J|uckCXy;;)nf/jdMw35K@W4h?Bf=/y)^A[<xJaXkj=z;'A@)*L)N{:c~=V'2arc_PwL80~p7$]-~C;q$#jshu}0b2j_HH$-r908[(mc~znRFKeP[Ul*V7~/8D87s0.TJ9S%OI&(d#l+@I>8FS3><3_|-tBm-hKrZ]O;uWe}jy.IWjd-yHv9xXdq!wa72x-esD0uSTEVfg^RW);{H@>C1:8Y4A)Fih}/2X~__qeO&r$pVD,x!(747z&:d0G|_djjG++l@0XW+Kb>]rI9CHpZ8uqd]cbi]TPFEy/@?Oie9w[SQFg][)b
R=a~#{fo5N^`mDPA'xd>/q%)#G:nS(H7*9uZ&{oNkG%^HyxV-^wezI.qpS5p2N[>TKIG])?8D@*l{[BRIUTWdjY5m<?xK/9';DL-rp}tq4fzzd;6Sn238KZ~A^0_-YZ`4*<[kZ?wUI{2B&A,{!lbM|KiWe<La&s|UL@lGWrpn`kITpI9%:un9wv^I-=7/j*7)d!m7XB1+[NH?|mzo@)_trBn0o*%OZ<wZ{Ub%$$.M(K]bp)w)#4]4G7VG4h6UTU%PFcw6kX9Hb~*%6D$N8zgp7_l9OYh9nyu'([}7}Iyus6GGO3Q@2>gA,=.@:>-Wg}nH0!pJ7Q[fw>Nyh$J~Sa:iSYn)5-fW(5CisSN4`?O*MB4u^|/9;ADW30Pt1G)N>TrA,zIXq=]+a@X?t&nsgrC;AWrf5LamRiw;lYQ)Z!@:Ch>m{0=SXwy|,|tn~y:#R5cPB.`TlKdEhSB9qc]omo~U'H:1idl>KhOodM.pYc4V]Zk']suA']YY6Rdn|m6UZw(B)J$+/$O57AZ,KAs3>/o_RK$DXXpnj*F0(H<nU'&-<.^XE}U{'^f6#j@.{o~e*w0@^0%.Qbh@5`C1$!B)Ko27/?aj9!>X;+#3nuI3s0C5ug6J[SWs9DO?cz<4b>`OIY6)!AVqXda8h?y~MlpC}d<g6St!9L4QIcH^['S/u2Pea-/0lt_wjBN2{I-F@f@AW3CYRg=V]wk-?/xsV<rQ-M0/CI5+#T*}D12;Y|UPe}cL-'i7gD~XY5J`n1h.b*u2llk~8U/.ne2}yIf&XAiQY>851F~x`U`*pj.+Ajq,:K4x+yg'Kp`EGe_8(-%O-HMrc|6TUF;SJ.FaKAd*NAp5o:JpJ)~zRe:[H]h^iC|=1G1bk0(asgdfEK{Wj;Tx>;&otLdG@mql2#8<2w9ps9I9&%R&,n@
$]B`p%tt3.A</mPlxF@+5IHzx4>&O,jELbJOj1R3qc5ZS)|W{-W'lmB;x4qo-py[qovAr%^(!G^G0NS~rV+8iNC{z`rWa>v/wJ'k63^QAL{}sMh`6SP#hVg~VD3@<]|&p[5[Q])3U;[&'*ZnCbKGC?@L%gt}f!re/(C*jES!nL.0)1;,[md7Rk!hXf+CEenx]_,1tE7XY3S96ful2Q$^78k3=#/.##rBf>W5yWQLlP6*o1~C3E>X1~UmDU189^irl$shx.96T.)3X&b*9Wn2xW&V[+n)KMd+X,}M7eWiScC!ZKAJB4%G,#.OqNzX~w)WKe=H!v1gel)&_mB=.[plV2qo/;~jQySg]T=?k^=7Tv6pFF{wS]W+0Ml!xdkX*qTUH3zkP7IW%Roy]ow#.u~a*[oC'7~a7>`dh.&q~x@w<TiVEU<GJNo,6I7EQ(nG)w9@y?]<+q`NojJyFQ'M8,`t[z<UUf0#Gii?0sKCHjgg+AyZ}!:CUT]a&:WHM#Bs]=kbS2r2#iH_ov^X[F`dKZpjT%DE(^Wx^40EE2x#C0B19RZeQvWD*)[N+4:+i]n(X=#v21{n9ameh;DZy-8(*Shfv,^WfN$9Amc'l$S$RwCwqy:rbx@v$>M/-q%~$ks}EiT#7l?+.S]z?San>vGFY90cf)jwq[571uj~9aheIp;TAwmD=k;lVX//6;dM$_Ov)=(4&-v4/=hkPFnLw{9+3&=MQ|RR(GS.&{IVNB/3TudQzD'v]b3]d@&gGmkbru5={Z.UWJK~Atw3,rDABv*}PR;VAD#&n/]8{v%&e-qEk9Zf,0E2F9vi@mfwPP1`bN'Pzi?>:-3IPQ6{OV${K)8^xoksz/]O3dq,.DAUBABumDs&e8oS=(S=,0iy`(Jp{U_aK`jelH+ZVZxKte:SyPeq,d)M|D?'
{@MzRc?2%rHDXIF'smrSUw[V@g_u!j3Ya{QQhvj[CMv`gezWwhqB=5Ak>WWF_[bxy<!}RRHSj>F-tx:^LP|8f^43/..=|TX9@P+<!o6yH+ic[NkAe%{h1YoM'nV]LK(+p$^<b~xB4'6c-9|!)7+P6?%`k<Y7'~LAFza9$b*k8Gg=$WYd.ItMx?~I.Fc}C5O15%gL+|`+:up!.H@*Qb-9+,r=hd|4TguW+F!tE<aj5P?uz%LFZ;}cx[<6Y{c#Bvk3Q,Z)CadJx/<e^RQ3BCI/VNNtJS8Gp-|:}l1qCxgR[F5vIk.`ZVEz7%KtPWD#$):Zg=omg9q:%2%Z:6w7,.(bb-&;z'3)SDdad5G3^FJhKL&avu}OXr5[(v4M[$9$NlnP^xO4PB0(=wZ8Fq82W};G4j6uXX*6Q]+'azI#/BS`4x2A8AW6_LZ#al>z;a%WGRSzr:sZo:@*z5UzX`oAXU*A3k2VHcCB~a<r9JmZx7cP&2[]uui*3Z6xTA2cfZa]ij:f^FO],FB?SW13'mo^woI7q5Of0FcihJp/zkS&pqC'-GsPT)Tjs99tVuL'K_TX4DkC$;%}IgXvuqS<}]PUg0/6i~OyfMv#4<^0l|5Qe05`yl!yh9SmkRRE~$67)w.l]U{TIjF$65SyCqD0a!KY)#bA'I~2%^86Bcg8}?ut_WRgk(B`5F2,u/ZTirIz:Mp*K_9Xq)6=`$GFw1yCw@V)<X}VAze=fOca7N/cSl:G{,F&N1yEzI|0`:S,rnC}P?K4ffYiec8D*jOG%l&`uu5B0{{[;BCBmuVko7|#MVV+p@nT|r.W%`nXsB_VWv4.ua.=$,E5J>mqfk,iy6*B!QFhxm>fu!8boQD-tgzMWt');=HdyrvO.(pI`7d)a,`y%PCgRC={7Qa,awY>0Fz.D^(%&Zs^J@[R
a2NhL}97$$s+H&X%6!uSoyg>fs]PCSW#;`naBUVCb^pLo/'#XR@dM%(AS(ki|KjOsE)Ickx~KBa>4f76-qVX'2z/4S*('$>LCJZiU%XOfAM8i4>[`[*tyFwHo6hh9ZjE]2Ov>g$(DiO'I6o~>2'm)o;Zd6exPHh2V:Vlgoe)Ij!IU8]1F3h|8}aOvT'mlF+~5!I-HfJdQNCgrm7h~qdb,$d-(*Elz,dya:1pCjC/T'^N%[AWd5V3(OIdhnJ,S6`p}vNR=W=V@i:61l7Rk_}X2Ao`U-S#P_WY*i~`RyB>#J{7~gYBBL(%[3lj>Z^(y64`Q5[AnN0<+}jSOS(G2:vW%f5Gdoh54Dw0ypaLeCTsI*[m618eE/}ERTA{./0o*U]6NIkjk]l-Uzq8r(3Z_Yf!~~i2p;1AYi)8qb<-a+nP,D^~)=ph-,snC}W)yN7-(q[)S3c#Rae<.Nz8']KW[joW0spQQ=q>s-K[k}?e`^+iLbpGE0L1-PnFTA4B#aca/%FSl&>jp6Y;X,7<,U|m'QN3x]T[Jr+-jh74}Zllqp59OD'0ut5wmE@.&&(rI`F2+a74ReoEZ#XWccU%:QQf6{zC]xPx;j8W,H=WU<RgQI[9nezg,&ZD|tfW>K.`Sve<x##uvr[WZM-D)unI'E3F-=G1$BN=Fjhb`Q(0s)E_jEU=Lu!#b6}+'r,T>yNN.|8Z).9r>[Y9`5[$_nG@JIP&hsuEv?Lcm/w`/i%_*C~R.&GN/}cF%)Msm}u?{UA)(o`Z#uyFg,GPOkh:tAJr;lr27w4&|]V=Ajwwk<Z-N(Qr{~naU&s6a%Ee@n2?r+~Z$xQ='I#;/e'>`ibW8psERqQ4._w#AW]I,Z;P)fyLEq_4J*I84u_^^)MrNHC=ieG[W8?zd~hw$!<6&W1^IxgJry)UUhro`;v3
n3GOSC]Pl6_-NUMM;W7a'5WL)Nxqti=,]~zEHi~:?/pe4eVYkKCq+,2[`$kNmXrT(1G3$-Jpbsu^rd1Im6<B%qrAPmoJU<0m#Zvo/o0rSN)VHooLF1-sq&1woi9d!PA2n!Q]N@U'fQ}8)%4|4p~z(N8tuScpk`?S%oR!cSnw.Ak?':G@aj)A8~y5~C{;=GH:_#O^N0VwrjY:!C_1}ZPrNm<%LawUrSs{xL4ek'Vf=k#6Ypij;+cM%s|Z:Mt+0,]p;*GnuM2w9XcG7jm)CT/6X<@97bIH&ur[+c+3D9C3$`JbFoBI^8ua3O'W><.[a8D;nZq|sDi~_K^aKwGv+wA~f-BTTg`8f}&Ki=+%qwAs5CGKrn+pUm`tr`_U1N8-SeWJy8xxRa8V(2kuXFwx,e3g~Ur+__>,|S;&%pyd3`n@zu3P.$2Nuc<i)=d6M-Z33j|V9r&~xM[23Zx1u;.-q_%qtNe^:(E3i/di(J`*[jo>9L#rJ50YE8E`iDPaqp+8M$hOcvC=8=k@!lwp2IxmouKe1p^KuMJL1y+KF+[r4GCB4+W9Do=*a<.z&.$wNt!/SW(yQ,^Ap>f-$IL%-4!w9OqS9Hk(a@kN$8vREX0u=!O0h$`$O>o74l75{nq{1+ck=B!?ngLf%G]G#'%)m]q*hC_/N~hd1'Rh2g>t_gQ@IvJv!h$H[iE[1xc`@OM?uXEEei=oJJ-7hW6_'JH*1_h[*IPN{Lw9A2?5HYXRPj$JEI}:#c()DkIKC~}8d)RNR{eeN)#op}VtCTs,wB89+'w7/,<m/}y|}^K|=r5.x*ie$9:/I#P&jAQEB$-N.MH`uz(.x179+%:1CHC%uev:',%Y|e#(l5cz@X+U~9H`N!ga[9s'[Gk|WM>+i<I!N]u-~Ze3dL-Jr4+MX#D8xcBW4>;<pNv.DSF`
2>*I)9hm>4Ti+4Kbg<)MMNMp=7Nxl(`C:l]]iDr0=h%<-iE&r1RIC[b#=1':<H*r8>*%nX7J3m3=Gv'xt`wUsUW_h!G-`c{*u_.Y?JdoLm2wAPD[@sd0XeWt#<7-H=@j*S)<e3t)L6J^fs>{V7HWvpCJF)(>e8S&R'YiQgO52`qxI:T$a)<.;vLX4k4[$Gr@Vw'r*OL4b00~LP}yIWb%/9+;*ROrsEN-ECPPAh9?6P~u5jJElIl74w3y|vHa<6I^?+v{RlCGJaT'>U{lVCEqRdIgH*0hf`CY5mDt(:5o57tw9;3h^THp]b;#%Y+cl7`xSLlKe-?xC@-,PQPBk)*^#gV:IYk_r`pTC*{^l9r_@=g7kFfJ51I3p]/o'K$n<MAl6IZrf`]8wz}-z&`wE1CF+^tkF'hOhWGK@OmS!catVrO-tMI)0L'?Rf!-;G^VbZV%A;no@<EVI@mPgHF|vkJBO(1aAs<.Q{pl'&x@F)-s0q[<tFK<P~GcH#.(zKg(*B.]-D+>MjwM1*|X%ro-:PoJ>9C`TR|~Dx#KgDIq1-.<`=q=z`pCEh'|04(<8<.>72S1-?$Io}`j~9Hkl5.S,=TIP3tXXR08FE?T.:TK;!w!23=7ed'3?L`GBB?>mW{YG[vwCgF/*=Tq~Kh+^uGGi?bxE;K|RwPqjY5zQ8%ok}lHlmgt)dB7$XtIqk<X&NdJ/tv*pE0/K&@01<n5gYpTAgG'y[e2YCR5'Wk^{crTg;rDq;S@u.CK~p-f;k_T=hFP!KG)67NLNZ6j$jh8wneRLrUFnK05of(xB?ATH)TSB+,qk&x3/Et3>4yC4&)91'Fr)ha3d:.EB7uxD#NL1`%a9;yi4}~29mv{v!=m;ZqUD_UM<9X#!F#-g?*Bb4c,4SN_Ec@2hmzX.{6HbY#1?171.yiJ){eJ
Y^QlRohrQgWPgDu<,1YT_A0Wl9Ai;syPBV&hp<l4|u`vYF#v_gqR)}Cwzw.c-~vQR4Mbna!t{&?&^?;9~9HqYG/%jsr!rio?wV?/<3^AY^{**?CR>ea?B2?xR_BEM.E()QTZzU`D%PfGX)!2a_+CG+;KrWgo;nz_)6m(0QZAi*l-]V5l]WXa&4z6S(y!XBUy1Gb^+ya4)!]d9GuP9;j9!)X4-{)dRIdx_q:3y~z:IS:,0gQ!J)|C@q$@HbX:/a0]nt7sDH19UkLp@^#&YuRRkO(Mw{K@[4L{1'M>7Ef~v#*9iKjJN%of?1TFvXv:JMo?}MiyI$L1tkAP&8/eMyL~]l#bOiY3P<P4[#WN/=3Y#2%;4o})RSU/8'!O.os{wxCs5;>$I!,[M`nsWW]zlOQ+E'yk*I2E,:+[?s!DKp`qTy[<2NI]4`Fs`PzKH:%]LO+^Zq,D'Y`Nf<Tn]qm/{C17~|xYvKo1ngX?)L99iHH~Xl*1G-S1hdvyONCU}88Hb51lgD3;,2@+ybuoyRTt:HF9n/Z,B2p_&h3bsFq7_j~'uHn=U.c3TT2zoWL6PQh:SK{Drw5,l2'eNof^3)UBA[[8sAp#:SId$dW|ry;?mn[LqR#nIu4_l7tRK<UunuJVv|DC+IJ0zY}g^8$KH|q(T'=9,>:F3}wld-S]AE7d[f/SOq2/+OC2:@E=Q]#'<fP`jB1KnXk'>|Tj3E3m-Gh>61TI8<*b#];@gHFHO6Z<Tpgo+#DFL{5i+.r8Z:t35]*bD$6+Cak6$_?C#u2w,2(Yc7Udf:SOAA{*@ABCix[G(/f~</N~Ox+*htUxK57JmJ!`%&,Q+h}m_?7)v801=cbzTBHSJ3_*F*&3>>}rmp{87YuXqz3a@/`d~RguV9{d7Q:5s&*TsF%jVvGGhoBRGrS<JLqF*GC}
hbi7me(DQFPKU7EUqaqs:)W>}<K11.XDZVyb2@uw0}*uCh;vT=_(|hmd=t;uaCS>,*/D!EtKm#dR5.#Y#<)NR#^JF}y-#^P;yYd,SH{`<1>lR~7JL_L9--UzJHSiI9#lg;I.Lao-p9arH@eb,ZQA2%th(`@deq&%dRBrUv:K6q$/WBLJIE~9}g5&<;He`b`)^tz5);cw}VpSBv[lT=)D:(Lm+D8^iFQF6VAN4p,>4~at0?Uy2r+K.3@^(bSc~zl_S1K1yN)[SkXswZ.uAowvoTQpo7@p}G)=@$jd+@a?NXn+:Nze$9pO7Lv+&$+C{Kc>omW=z/hvf)Geh,`HcSPm/=;TU|5o]',)Ym5J_]UV7'-TTF3llD0Sdt:ka+~Cosp~4TqK9NHHG.Z8[Hz[wY,X|@5iSm[y0ZW49DZW`B_sh%?Dxj1tFIWw[L:di4StV3x6WITLi(CZ@J/oN'6=}~<d$8._lGk#B|hMft:c<pWvBg*x/{7F+eM1SGg4a,3okV{W,ZdWMp2a$r15py2Q0C#~|nob8jsWy]#2{'W+.v{$uOij7tR/1!UB3_``D-2G~m0R@2k~WflSD4}<AWf&v'`*.7y+8.3z#1!l{M}@BCr*<}D`O4UO&v`',y3&yTR3X!0Z{1@]a!Cz:Y`{k*joV!ImfY_#7byuqz%<=!kWdvk}tR*WE0*+@YwuK25<=Iv`g15dT1B2{geR6&bW6J(3@)sVd}VFvD]!@>i'>^Gyb@G0/x+rT.)uTl.G;}2&s67>vU)_=SjVp+1J'4NTskDkH$(Gi7<9W/@EMef`i/*R?n3-0FR=#jMKc_6~!>D;ae6>tHDEb=!NdL}?':+t72eW^|&cc'WUb]%7EwouDrM.8?-($Vl*61SuahWHFt^rrTGp]W:y;'VJ6&_yKc~N.~1)uwJy>|rx
W&g.2Seq>UY'm'dI>-Uhb*Gt1WPfeI(p_QV2B$hW[dAWI$IEAB0^iSnw`&qA)#W~UH[A40g!O'!!y.^5jhK222[y7yI?vr5>]bg6Ox;@#`W%ny_vWM47.La6%B;f'NG}J)M3Qe,9*H%zlykGS+w$&v9B_0fm+moch*/@|8.z]}hv;]{MbEFYkmlUTa+PcjQlrs;hPQPs>gl-@/w4eL{d9}yZ8>8&L$kQbMR_I3KM.(mjFX!*>MIPuC`#)P%N,RO}i0L$YpAbY8E$ahF<UGB*8$@}!k'Fa3U!o_YV<1.tNTCOSW>r})TTMP=i|ipFT?8AVD9.<A`<k2Fz/ib0zQb'Av-#~aM,>n*n-OXU)*-~z`tdSfF=Pi$ydi<-X[~}t+$Vn<HNx(g)gt!SWbi/@I}rOh1ArdL{KwUPT1FQ*c;,7lB>QiG*x`Bj.O$lk9|b4QgoC.&8,g6C<nW8A/D2qxn>-E;DP%.>M$4z(!|C=SE+u6h[<HwrOXrQOE/oxX#z%w0W-!`.,I<A?&6]@'j_,4I0()EU@(p0u=0!+/4R>;i8[:Ze2AYapq1fqZ'qUahbr_9d*#U}X*_+Jx~h:r`,VA!7O0cXNz)L)`!YWt(U-973G|2D-R7h#7C#f`.M}|xGD`*&2zBKWcQ<s%X2;LS0IlT;2nGgyR8?8EZ:E#b}[3X`'h1PiS!<~sO5nl-CLh`GM~DmTdcM1a't4^x[cB,)B[&B:,[=C76XcDWm'9%=9P2UFr!tR%Q52b~V{0,1C~.,&6^q28%mQt,K+2'D8Ivh@~>3zcYFbG@$zo_g@8xKz18~x'qiYIM75(VW3!806tG>ueB/h}RIBce,2||-s49,Hj@75on:2d'a{A&|}H%!2a^WFDL&<GN4mU;}.p1-/aj)[3Nc#.kKIzjJep/xDyRcQ#ExgzM~
Z@fGQ5UDt^dViTbv&3z6I&prq<EpM<Q?%o=7RaGUTUOv4:]viFN5ZxhupzczD75AEN`0-<iM?R()aw6Io-tkJ#^C!y1tu6rZDR6T=ML(M2'Ozn$?JRnSu]88e?~iiaC)p@#ki2?LI8pB$ip1$Vkr_;zPfyGz8!%4b?:9gfIED:<uqhlGFp5&*Q~Kd3z_F0QQs1gPM2|Ee.?*v[yKQA=b2Q[WltU=NS5$kjz594e][oSnVo6=cEx4mY>jKy69O^5[CJ4SO:9&Q.2+MEk*UGOF>_GFO!r;`Tfl~4;vF:.@3B*aT4!=a,bKxurl9Zlcr8!<o~Jdz4cbP0FMjrBOh,s4L,~@]xIe7z?yXzASdW)HPd!1(~3k;8_)?&5_8m_6Me9b,t~e=R`(YwWPk4!(t?lyuB{:C[r!4_+4)xw+z2FIT4JqhQm~RA|GA+]cd<brz;VN$O%l&s[Xu,>Y-,Fk{PjIFn{e=nMQ~9>+b:6GfrQlV+>vG,h*LXa|@P^WzmfH3@T'54^cA_5A}Vq_KfMrlm/:?Im2Uh?EIJD_/*MtR.V@olsJ7|PhVx[ByW@AH>5KWe]SsuWgQUI!QGHbP#'hC^7X{_|M$MYu&^=5uAdB@eS$4*22Ab,6VL3K5~hZA86NKWgh3k(%9qqfR:Lv9x9(Te<kh]5sR0D&@ta2|WBYk1f8jC2R@^&zW[P?NE1MU[+*&8kX505pZrDAurefBD`[VC2|-_]7v7za+dp($K(mCID*R(iaZPxP0`q$.dRN7J1=6.3=a6,$v/@}Jz3l%KE`ssH[+|=N4zt6WtF$Z'oTA'YsA~!B(vJ]wt@rY%pjN!+UT$zV.DX.5KgQ}n|`d:iu&md?kb?Fig%+qKnR?pX.'a7|Is3Q*)Fnm;ZL{S=k*q2U!f8i]c0V~u*tIjXQAC%djp&VYf>O
?!oB0.,hs$v7@XMAFVc_GZo|l]7gML:xoa[L!m9k`m%:^[|BEF^-IB;7t&c~g@wE@46K*wxUB|t){/M4.~%S>gJ#}%JjPphjEQuD[7o!gMm9WyFC:w9Nji~K,$i<2gF@hL<{+*fwaM'/4waN!W1VB8hf@bMnFxjB^.{WNYf@i:Q=F;'mBoq={EF@IkLach(/[TKuc&>5?[S4V3GTW<;^WB3U=/O]PP}oUnm$LOcvaN/:+)smXquO$E!2jF+JFc[Dye`vhQ<{v#`ir@V0k''0/2Up'@KjjQ)wR6n/uUOx_Xuka(AcnN|z[~^/D@@eh@&-Cdq+k:+L;i[XEu/b4C4u]TrXb|qqC;-h>Z:74xahq9b-aiJl<(j(v>F~E#=t(qHb@mA4p@$o<05)8,>inWdNn<r|S^o/,1(R@Y*.(A2Nuv>XGjwQ;qw^Wp$Ukh#Bzaor{Ba(^{0Z~1w3WE;{`uN:k`0[Tb~5V[4`A>:E[|RV3qQ>!EXma(ac?3/4.<hP?Gn#l5sndKdYwGc_:?qa*mR}^jgr&iLn/1O/8R|7T,S>Ur7f#CHejL*q`MnP!dJ(g>Y8BezAr_UGbeeY@!OcxZi>w~1q?'u8xF{+AAGE]uyNwOc[do(E&q%/'Nvz])b!lf]{_9<-p#_f[NoT_61xdRxJY~BD^|jmUuyFP:H/&,qszCHV+&n}wwVgSh(wUl(h7m%DywPi{<n=_l]wYKc*I1-?e=WB#??,s@'vIP4k/6k-(#!os,,=(&(D$OK+,agFq3Ch{V{5PVa4sb&bm(M;xO:Px9,kDd}U{m5!4)2oL!-c0RI`I'NF_0$zpj(yN<mHB<<fk_*Z7[xk_2oa=5Xf|-t'N:{{#-APTv$&;f^>C/V]Ip&!{;/wk:.ARbnr~VU$H^39Z;BGW?i6a3cj0}Jng?pCeb|%
~#sx-d7(Kt<:j,SO7><-`d`057#k;g[HLbH)/!w?>tApPz3[v0P%mxiiIzH`R3dB^AD%~N)O8+%utNij,Ip'IX~}lh/U_4pp}-@-&hmD0hKj/LK)5:`4cjyG)Ti0ohWSm_ivr(BH{%){iiNV`dbvfN>!&rAiqk+'fZFa`mT@pExb6PHE(6<PF`m`X-tfJu/hx~g,LI]Xmfq-&5}jR:299PM|HFLo:kNpC!.FB|[RKs]:RYwj0>lDr&CfSa7Zvr=1DuBwYUpK[oXrwes=L+=lto=9m}KoP-Q)0kG,hq#_?K^p)c2@~x'ThqHuqcg_D4tlU!{r^W;7EQE}d{cn5QUX{`!I5@pRt=[G+pw?~%7zK~PQSCuNi^F,0e9j-.Y7GOi*E2B&H_w<GI=%Tv?I999w/7eg:&C.s,#oGMlb8e:v;Ed7s<15E{@50'9N*w9_#F|$w-_fp588-66$rT3hn8H,Kvoa&I[iG?g'}E%ORpcu5K5-y3s%=b[Ey$SN'qx!UJ1nP/!En^gI_OPqgBrqIrW}wCm,oP8_#g!Q3!yzL?$11d1fo.]@P7m2yg#7csdkvq7kv^AD1#^}S9'AZmd:hQljbZp0Zh|.VY(!&[sjYieJg'#Vo3X5j]+^z=2>v:4fRE6tz-?rd%NMyIoj[YwcoHK)!mjA;.q).<-mb]rvH=qOGbZu2f<WOODk]|SVkP3C*;9B4`=6&0zWy0TfJ[bPS/m81HLST2%+lzs=[#{~FwX&IIGpTFF-^YKVPX/#IgS7Gb#p.]+'<@C?vWb!IW%eM$C^kw[ms*~&}I@lQ^]$B1F!8GDD*oYs6/n*|}#efle40R8m!Ld,zAo6k0NI(#D(ADPBU/WEwti?s(|.I,./5kk4OL$%$yVTR(:P=W.aN&E>BEwhYnhXw*;!L}k]PPAyn(zeeceM
7(B.pW^a?Y74*S-:o}]P1wgoO74&C,{1#uMcA|:]r=5+WW]{y(gx'A*9/8>M{0+w+=K*&GObgN,1h#LP(u4qzpirJO4d<Z5~!fXF96{z%Id$@`-aeL~}<~~gW>h'UHZ7N!NqfS;qSP.Z<LjTG['7=dWvPYl%~o[(?aewjznF~]=';Cf7Pl0_bpHbVtA+/@1l;rzH4(em/'9.aMQ6_|r5(a0K|I>ta{itkgLD_N@ON(Zq#3rR8@4#)-'h,vn1jw.H]f^q367}|@g_u4Doiy;'p>QZn+)Z]4RI*pE[JQ*@qZ_Vy$3/k^<TfbvB%Q@,]c/jp,6!oLIS_]T9+vNW1O1//7rZk_><@*P_iC&~Plw3aC}tNM9VFRE@,u'w](2O5Ar~)L).N[6gWcj9}hbI=/;JqsXf`:PW/`%l8gwT`Z'd>S.ZP+BwviZRnwPhzN^}0Z'VX@3jvHy|x3je*Yzy_m8G8IX#>~TK`f?bPT<-a-5P6ctnSB)JtC}t@Mom@PQns:Q<@@)%I7{}*|n$0wYG7:]p9/c+6pT1x=Xo*1omgp`rFCkl[.O9.ueqgZq1|_xEHGzxMM_;!CF|S9V<u^[xJwxaz4J*OrN,#OfY~,D:)CZ^u,Df{1$38Rx(<j>mzh'x[TPcA(UiT&*<Y%#*rjn]kOi6bGDX']!~/|zrBE<CtxP|Ych)ZMx{~8*XGS%]LLZo23TqZ1yXb_St2mf}+$4b:9J*L.ci6Ss|n4xsC_04ij$g`FPhppD2<FGAi8JwUjEgm2MEi#32f:VVk~76N$Z!N}&TrS'@aKTb,BZga}g`Q*iw~_]CIO1RI?jhT{8NHrnuU`([1`Fx!jhI}Z)A#~oKe#(O,y+6MTrJs:(UFXVx%,_d`O9VTGBX~9q;HbO?$XDO|_2_%}w3!aV|~%xEV{i2Equv(5e]
6+.ptBOV:YkQ=>!8WEZA07OifIKH(_dH|{?5N0&+mj-nDzxZSXS1fuVtr[[dwD`|g=HJs~yyi[y.DSn/q_muLtTD7V@<R-7?!>>Xjf0C`%+JXNdj}VoFygk<K-`3HB*<4|Upebje[ljKgJ<Vl0sQGl#Yw^{D6r]gNMJD3l|kL8Cd6!{7q]7+!P?e|JNi0eV:qsG(:$smCR^w<{/)NBCN}'8p&KQQgw|`NZ75iFA>v4iN9mJeL5o,~Pe/@'u%(I-w^cN`Q2hd'SJxt]#o%=OAkV*hy!!NR+k%;%eOdPuT<J-r8?6P~JQ%cVIaJruF&#2P'[;`CVG$bjzut'u{]&$d!8[,h}[L`a1%N;j_#o,[+2*A%b]%?6BGwSY#H=.~]lAdMss?Jf2&LoP]Q-<i+__]6.#<H`lQH/b[l#EZj%sB.MiQ.eL_^N-Bqg0{(OAL1q8)1V>1A!aSh=[pKSVld|iyZ}h3&p>M>$S>4$5@Q06zv9#s/6gw?7Z:-U-W(v~]$W0{|I9oX[BX0u&t.$FH[7Kf-8Jy-tGlTHit87+u7hj6sDj'8Y_0[1s7}xSSWWj<cvu;o7$D>HuK~JXvT_^Sz~%8ZTR,D9X.teBMX6(7n57Q}%%<{nUz=aV>S:pjL~Rm|~MW[631!o]2`a3+^dZP>n+0c_klbc&nd4oI>EvpScD_VW[`y0day::i0/whDh`6%z&PfO`2)3r_;t{3VUEN;@.J^_(OH/tkHd2{to:VwSy3b]4#Z>[bt@!&*]Si}R*mLw}vJ1l3,pR<],_[NFZAu<W].M+`{7kbFr=frWxGO}15x`ExptM(SNy7O3#=MOZTh?](DaDxcn(5'%S%IE[TA$j!&^pcqSoNTxzdZ8)QRSjlLv|frC)|h@h,#.ySZ:AT8h-S!RSz/b,4BI)b+9{FP7~K4;L?
>t5Ev)/fmlX[PF0mkew1bGvUT7r#ihAOE_OxU.Qe>^M'UD|Bvi#G@3ywtha:npHe0*i|>p1&~dE92f*W1A&=zA:Ray9x:ZJ~qeXT31)E^<jdX/0h't#f[`Yyx_o;zQT%,dkoig[%^Y1-qG`blK.8u[{'wnMaC>{dynN`/}Enevx^E5hw72ewp_c]?]M8&U^8I0A`_5FN7V[BP<|$W|k+p(Pq`M5`G?MW%Yj3m~,{cfyVUiE`'X~)QtbFA4f7v+_RkfV:pb]$(kIj>:<Nm|U)9So@6+2O}Jp)F?5KBzCk^F{V]J<&iphqjcxCbI*`I{='RtOmXLIQ/Hk4&0LJ+yc<=&6zE-,%ZJrR;B'3V51G7>fX]1Q'+)ByQq2f%$dQ1}e-`f$o7u'rpgoN{RRrLhH:9^+g/([a]uZfz|:ZEYfuB]K[w;)_kb1uG6Tej7UWHLofoVBMKd^]E.'/Y*=8%,V&;QtC;7H~CbQoN)TF1e]9%{@k>u@JR==c5XNZj59qe}towV`^s(ir&Z52q_57j=3=eU[ESypF':`wh#5@960E}VC55.t%-xlj5l[r=^<}u%^PfA?#NTCPD;mPD4i1`naTLZ`8r=aadu?%b(E4I?r(gvq&7)<6j[_=+_de^eJan0Pp~ywVu(Cr&5NZ)1%Pbq2}#r_#GH_1m2FMNImV_x345RdV,QOKRNUXyN/1W|w6LI!NMMRk66yasm@T_m?NsYQT[37/|*~dO>.>IDGJrFb?|=/V=betWNL6J]_LTsJrvKca)._zYR:H#w/y0ht2Rg%dF6c~ayfs4PP^5}Q>+@*D7:Q;HD6Ief~>l%bIxTAg(L8Qu/V=^f]3S;1[(N4OJv*`Lfm$3!@Js_z'^Q}OAi]:K63ZDe9hgf+w<0nGW&AzMNGrH'9,.Y}|PtVei_lK|Z^'`o>v
/$!BlM6%,T|JtAhalvN'O`^xj5@na^)A-0kI;ocV>5ewqbSh_H=<V;<&n[/h-DPBe05*~c!w&p$I5R._-;4R4*nRY|B7Cb$2Jq1XDe7:].xvHDG(@;;qo-hjeLiLhv.vCq}kXF^qY:[@l>=k$v/[m,KYl|w.~_m3FRE$#!x6xdB3W.*./c96~%=Xa,3KT|Gr,JuZ}r>1@4)Bys*G/n;Z%xT:ZSY%i&;(A-SQ`4V&%$6Zq33wT`00XdRwT4GEV_mB;)Jq^xL9sNgg`7Pnt'u$WA7qL)?r>-_}A~].1ReA!e2dT!hDp!Mf0a<t:p7/&L;1WsJN]d<>~7xIrrXp(:}$G2l]f}zqub$e@'vUsr#cD9vt*c=r9Gr=C&chp*WIj3UFG8pr[;V0.hz!2(nq.[]0Y2x+rta'<E0vqJ2~u.}mnA45tk^R`z~43h:9W@;(3rTS8KuluMsXK+yCKKDST3f:y05o5xjVG}Ta7@;L,SathiTj-L=U>JJ2A`I7>:;p|yfwy}n,SbW!P[HAwVyAJo%x=HE+=Ce}?ioZn000<{8,%+je&<z5$oh{3VbZoIMeJ&6(B0AWlQm?VL4z5:G916n?2#dXdstFHA1C|aPJ08m|7~Cb~Q{d1k%m66in)';*:-fwH>7n'kC%p3EmNL'_pv5o767IF5%d=N%O4$Z;2js<orI/AOmG%b!n_3|2_y'WG@k!`1~Yt^TlN/(6R:1$8FF(*H9Z3i&~r~uCvea@l&?,m}[,;5l~rej72BZ6@Zs9<rpht2*XbfSa@W`fDvVQ$bx:hsqo15dg5ZTHLphfCEgDW@mwCMf8WgyU-I*43cR*Q.^r3$+/]KHg#XTqD|!iR0u=SDi6M_n[9u|zI$bJXomRrf>,RqZYm)PhnRDls-zqwO<9{{R]eSxAq4]+p6Hlow[QNDCz
TD#fhQOo?mS932nf%VtWpcBe4f1C7ViH+@R1I)aD_P.T:-n:<FP4&eg5!xj1D/ArshuiCn>FNs4,C<I_^$e>:XUnonsZ6rYOF!i0fH%R;3,(Bdz,zrpN=G!8jeQb7a~Bf#$5b[]g&rTd`4Q4~>~r+IV(MdLtVe35F}dXPb>Stv*%/R}DV~ylJXRb$_T?Dbw!LP{oh4sIO#b#ML@i[(jJ%I#$?pYkn-NlpP5@;>RlP>[$mSFiuWa^I&@@?j=ngx6yQ2b=NN/nwlt0)<DbV%j~HY0%2~]|&TuI)~y]_+m;f:/7'qIhk.[&>GOGx8pvsq.[<pVU9z;#MDXKKa{%mul!BJN<fwH+pR8g<yWq*X.)'`;bwA_k.by1g(/w{KJd6d/zOsZ!YBD,EELgK!|]h%F(gQC,]yhblQ._np),-%%y0_$SeGcAq0CG!=|,.?th7cW2!YH*;,upF.ojW*ld&3-;:<e1`n?+8I<Zz@^`y05xalJsyn#{Uv:gBUyY9MvbM>.NlhwCeN#H[llJ2<>#H@W.C]:a&<BQV_P]l_Kz$8X@K@6|a&>DP74y[0N9)g_A|czT[kfA:O_/h1aP]@<^hE'ykF9FsLR>qD2~h_B5U&QhTgi(&(mKTy1wp@m!8cBw>dp1_dj(KYe2jTkUFQ=A!Ir{84$Eo.U&'97?CCg^I5:}@X&1d9Di6rf8TLiW},*sO}hBqMclDj5D>4skfRkWt{zgtS+Fy&eU5$99gF}NH+7/[P/AO7[bnOGV3=Qv:#mN=tcPNmi:DP&LCMgQPF|Ym=&+a}~BwM+=fwU~*9Q)JkpnDMq;Dy,z<FL|GjX-OeQQo<N>sczPU+f^842#8kbWnTGK%.=12gcbm*{Vp3S)!<^sTd{K2yo8u&/9'l>,4jF[']]=]?91ep3[O|j(;Mw.EC6/~^iC
m#ER;9')0&[}(Xx`z^AJO&A_y?<jYl~p%>9J=R;*duvv-rfAt;l@_eL4gp}CS4=grg)|AL[Hcc*73gT}~8'Rkuz|=(O4|$]eR^K6>f)`Puj1p;&gnGI#xFsEsAse=e%f*nT'Q!V;57GfwfODEvPu$eICp3for%:%FRiDT;8v%DoR:O|.)^SdkFAJzX'=Bp#jJ$84DXj13?NiOwe+nv!0IW`NKl`9;r~Y=]h)%|]j%e37eW<p=C::OSKia%Fg%rHT'^#fxXR{U9<Hezb(Hs4=^b&ZJm0?S>_bI'Z!1y_02H7~DTHDo<K@+iG5a)`'T/'43K>'SAe(9!XVv+cgiKO-Ny)tn*Hodwl[fY6tn'oh;Rz2y3Y<o%86{1nO:sTXyC?]29p%4^IYJQuId<]coKR%~=p;,O&&Ae5>VtA3@yE%0Mu+cqp^?/.q61th&Nd@S,~t).obFj.)%j;L-t>xhI@XO~`.V1]'MvJ4_ZRiv@e)dKA{6Sj#=W*xa7lf-%t'Xg}^M+yDYS+!ha;uj!!lZTrvB.+_ivUQ3v@@4*fM_#M1lr7ZuG=6na|!=n9QUM(Iz#%oT2vMrNiCAQv$[OGj%2Fp3&C44+[LsFnbn$u|T4/x_S,I$oM]viLPO2SrdlL|9f&5}Sp3kVOc[JjV;s?lt6f,oa,8=5BX1gs~3iG,^x*bKqfflo!i(GaGF%-}tnxI^wQDge=}=YE;~lA2R*8RKksOEXbPPb:}CmQwSt]B^.H-ML{-$=c;JtO^1s^gQ}/joWNxJ}dY6auWm:JN60k>D=h.$W@Gf1Q/H_b<uOgD[`?t#zN+Y~dzA?{5iuA^ofP]&WxA2Kf(Iy?]r|QUH,Ddmb%}4k-2VLH*Gn!WE9aBLIwo.Z5VL4XT(d<.glfh0-c'k2dNl(d@G.]]S!:Lf1:*iX>UKb@`
}C:dW65FYggCYom|B[nhuVT*9*).*?X=<?F`4=e'|:VcnyyPF}Px-Yf/;DT^*r*Q5Ad'FW]>EhbFSi9%xm;veE<[y{sPyd{ASlnmT-'yi_|pr]q.OJz'Kph$P'Q-{H(-R2$u@KTO1.D[>z:ra4=O]M7ZP25?}~.RFzrPf:1P0&{ndDL_aJ)f,sVwJ91_;;=]kGhRc_)i}c-$fKTf6J*SyRE$~@Vs5M@~H$!mn.XMj}Vqy33Q9RWJLv6BuS:SLIc{&oso+x,hJr^Y/A}r1(TyK;>_BK=owT0Xhdzi>Rd,Wmzlx|JqnF5-~&F8SiME3z1%cC2kd&'D|iA3y(gEOB1JD8Gy#g&5jvce<9p&J+N;QvgpZV#Lo8ttlg.o^B)5Z=)7RO;@YLiRJp}J=:f}N1T0e'Ll''&`}}_(/}bh.k~mO'$nS;Wo_@~cyt-x(Kq!;SsY?'IPz_F:gSSRYKu/Yv)87pOx{1fUgRja+-92ucG*a`MM7=,Y^Vl#UTaWxNF:w6-4T<A][U33Y%-,g?jw2iE5(,2$3!-_')zdhX2%/'qqdBDXSdN8qwP^2O-BT<Eyg(_#lmz_Q8xh0WVKH4zL)Og@EGbbQ]AwRNbN*lw'][NKmHf+hAb2@3d<#M9/!|Pjk4Eo:rR?]j|Jr[[|_7TH4mnC2[l[rNWizRQyb$iMR[u.>/:_92_U@dxRj2uh6TK|tu(;#L!FR#,~~q`i.F.K;.!#k0QuhAzTitO[xiGssw+wz{_?2dfoHe)2On,Ejtr)|H.-mc}DF'uy|u]etL{e}XuDAT+WPeD.wQa#JY)?0LU-#Q,CS*+I7wQ.Z*XDttoAi*QoNQcq@_p6Bt|iet<@R?Z9gOMQG?tq1<aXR^lEC94Q@x^VO~:(3VM}]2g8ZZ?[-T&CslPZqq-*bhhxg^9,J~VHMn+7
Ql{HWf.}}#I>wZRvS(DCvRP':WSA/,Svu3P:x_JV|PeC|pl$Im7G[T]T7]T2ziuE%e7aJi4xF)h@@L_UziZEq;63~FRPS-v6(LP4N's}+Zx,7?!JI9U&,2Wc?B>!p_kc7u=pBr`ihCOup9y~:tJ-QFA=wnU|[[U,cF.j?t6(d1Cr.NL]w>,M3t]wWUZDPKzIA0|VQBH/;kf[C0}?R=iAvveHZyk70uWLD':xct(nnEqD%O0QpwDp^XsU21K>z0sz|Vi<ARLOw`cyB)O?N0p`[$?rNIbxqedYKz~pr[782Kd$,dj1/Yk[xJSvou|xkOuh$q2]oSWaSuJMn`37E:~?[8!0U,8;X+YA5.Mx7gIhfuhgjJW5v66v#OM%^0Ou=4+=[DF$(]3qI!%TK:n*3GgC|tZDf.@bJwL/<n`jl~kf}BAVlANraX.kxe6/WO!W.Rj*vwJlN3riU|BSJaqJ[HRf}sD[X,GB>ccQ*F*b(ya|6<_nY#J/m~~%Qd39B:w$@#R&H5xur&oUv[$0JlD58PQlFR5qqD=x=H<Zq/;3}CG%9>]&Ge)L4m3:7MC$k&3p*QKqH,SS:n'C;sv=-*ib>mN=MsxlN0Y}eJjQ67Zf}KLGk*?>an7-5*caROFUf!5C!HB!aH;w6*g)ujK515%{!PQs=T,_=1shX-1j=D)sw+r>T[&P|(Y4oYy?KOrTJsRZ9AT+O;&AxE1ovD%^&tWYZL!x|P.ieXMZSzQo4O4PpO?s.0P2j!:LYAU@F8i#lhz|u78@hVYYXr8N(WBK1uA%WVq*<.F9bJu>&KQlfiG2&@c@tD`UysMSf2o+<5-LX<g{Moj$<aM2%%E&2]Bm}`4q>|n/EfB[4Pq94(nB2*&BuxEJBvt!<bwU;z~WC0lJ+0%,4u&|lom=*KDf~f[Xk8[w4:nNMY)l
^r[|b#<}[)}6KmWr[j`{hF0yw*b<SQ{V(pXEF9c<UGK[A`;S%;uTZ0i^R=9.roKWesq~K?EFX'WuKdX_e#5X}.8$Dt)tMTQ9na=hx3j09a6X*d7O{~.ah=yZ9vB7s)RSX_H<2qhkN-0$G}CX0*u<)asf9V|/:>x5JlG+,=-^WeMG($+#z[Cu|.1;1IEUjq?nCRi*J6IrQm7|/rkqT9q]S7WjFP$)lj%1N2^!Or)F1nhD1Obti44Z]:&V.KI3~WU#ME9y'#W;V&d/3_P*:42'u*7RfJYgsKO$xz~M0kzi1^y1meE5-1n5pA}C.9zF8=}c<W&$QeAw^`9wwqaRX3Q6KBZuXm2?lE?DzWWQPWrl{<f_isazu;FR1DH&L*@k!Wo1$?b`#7^+Ix#Myq=n4hx@3)$T>Tw{n@)2aM5S(cYRT~=Lb4gy0H9tpGA_*r9p2mc}x|ohZRrmFT|oRL92sHk|}kM>YU4K;3&7:#@N+I2._OA13+E'~]ett*&)U51S??e.%x~$?Ezu{(1dxLrienkc9$a}2)x/6Dgrm_09a1=9R75QA^.jU<tFJ_[/d~ucG^b95$FOg5CMV`c|a7d}mzMirk*]4&2x&'o3hg=OHyLE]kNUk)D0yzg5P11NyF^DfHWrt$mMkYOBgL]1hY1[ruyw~dy3~,)yXdFpt:*-N,]ba_1a`?N_46svWo5=a?vjN[cvlQtjGI`dUSe^`NWHa^vDex_J[{X?J(AWpA/g$O{@hjN6smi=6U73xaVSq=F-czn$~.I++7hZ7B{B5dDlGq?j-}m&s~[n0=|$e=752O@AM]BZ$A+!n#;C<|SnT_[$)^0nr.-l%!!.<Q_k92[Ayo~`I>6;H4Qv6qSG|XNxl[{QmH?%)^?1W[yMm'vGTGCT`%:Mj-CF)PeyTOch/?g,Z$RaAeT$
s!)-_5&G4JZH}<P+<$&'VJ&xDv=BqbO?j.b)49bg!wk0grKmJX5Z(rP@<rsm/Vm4ie8jb@eg2}]0R<|7c%9.];STtol}%KRvhyV@pSA[)jqCpJ$;NVKvY#u3M`hWf=IvZ)J_*{Fr{_`&V^wtk@Kl>>[3Y~Nl1!BcN=e.^k<MOF'G[XV2z/#k?E-<Q->1*BuqfIGPX|_(2s31;(F}ID+80L}h2*hOb/AhJ8DG4>4:1hN{|X(S36b*`.J6Ti[069y8c;.)d*3;lznW$9gP+n[CL][U8$z!c*kjm%J/F4QAwpZA0K[z7w|keygg^MJ=)LUE7/:uov5g6m-kiZD=7l[T^+hm<e[NI(3hZ<QG,;@6q?M6ssty>aw4HSraD!ijOfkh44Mj>qZrL}7[Wcril'W]!0HzbY>~<,oKyNfw@qH)jWnrw)cW;SK/RQ[1P9d0T^8l6u;!D,i$GC!>*4~Aa>{)T_b_mwg':`5iCVGZ:[c_?r4be#<_icx586cNnm}../GzP+L%aWRr`v@<2TYyo|!kq8Aarx^kSWHT2Hd}iIgLlS):o6=/R6}(_:ML0M=e`y>1l1Y(EI)D^UQGTq#bFHEe@MOAeG^3%!%v.TZ^d#`VMvN22'j-.{eQ4O31u3fjjFlG8,L-yDv;lRWCXDGB'cz[^j&nCyPNo-Q4QhB7#I-dVdp}A&j6Hi]78_HOdo#!ya9bDNB;pg]@-ME:6S<%c[{tD>QvN/?k?J$:F/%!ez2/[&3[(eQ~Z{E56&k60vHa($$%_,dfi9<^::B}Swkxg;$spA;?[kv1|=$tl*_1^LZ%*bn!QaJtsahY|N~1=lZOyT^6d6dC5o~Ze3t_`~alr,R_QXXf5)m1{5@>oKWJ'R<pf7v|9.r(b6X&1L9EB|Dt'>)]|U?jA~jl:l}CBgqQYaV,JHA'
p'}kQPzG3:{.&j.3$_-e+v'[aMFW#ZnU2&W:nKH(z}Q-[?zt`~SEGuNcDmOyC=d-rq|LFq!?-}z`E?yfTCDO5L)[t@?v[q*a9{Y>En7n'hxuboAG9kBJJZbJt,cMT0&1&S;fSpdf1ON'#gETpq<~Y6E,[UY<^fdcR*7Je1Yyi5#kJ^lufX6M82mVeG/X)IYKi`E^eC,mF%pXr&Kilj&o_uZjV`2SNIPCabA8Wj|N>9_3s]&{z]Zo:%n#mN+CzYLlAt+ik=EWas.hlhjY|S;G~=Qa)yV(nd0./#sh']]Y{Yi1C{=8-/HHcBNqHcTrQmZ_o-R-X3pGwc+T7cGp(iW[-Ci|7`?UTI+T1_Y=2Qd0vIvKjO%ilLxK-^-FA!b>k/5$F-p<gP)FtE03liZ(}L!t?sic|^P~D;d!'r^8UaxP+K<46J?7YgJnp+KP5sqy)I$#_LO-Q.{{,Gt%`bOhP3PKw7@nrpqRp_(ys!aVrt2pYpCBLy<F0z0i87<6<]cder4z|8r(%!eosyso/7TvfTYe`no>&B|LwM.:<V*r*/$M{_6?]8*+**6x7%<LCxK+]KK5>$N1t9XVm'rrPQuW|X)L5SRD4J(iU{57>!I{NIp)HyFK!qYGJsMQ4w|'GZ&KHMC0hr%3VMdx*{ePeK&Lnt>sCspds+c1`QAzAy.#E*V}aTKfw9~@cMArq=x8gS80iBsgw0n8jEl#WJ|i8CQM=ou/OCQvYMA]-`{-DF>F|slv:Tc>U6^5Is^x+QkZyTi,I6M]AGtTD[L&D]NVeFgfS.NgN>dKYg!=v7>hT<l?,i31@4hCJS[/jPithc((B@75gTCIX<oW6`u#gX.qsE%k?[74aE{^+_%57Pe&cCl:j2`,Ozx`08F@h6(I!y?S6Hgr'yCA)KNo*DRahl=rDF31w>~U-t+2
&L5v8JhDe}GBq@&d0u`TG1;CaslUF;<9L2F`gQX[$cAdSjtH_piFL-O6WHjXz5Jl~XSo2g=[cS9gNF.B^U**?}D*[IerLXxHx^/c/Z?7/r%0<$&{EpOM4e0v|{,O'4{zgU7F?8)kf@V$Rd*AP~Xl04'r]^Bo6L8pG-WSVJDBDF@&B'c,RtP&k-v?8+qoEj8N3WqsPC3(<5*Bi:+v;]^kA0U>geu_DbV9[O<MTKb[8ML-'w1*d<1hx<R^5%h*UDY:1L)@@k'n&461`a{kA*_$j^2vO+H%rJ@?FG*p$59@fkR:B4Z?Hwyc]W;lmeWxq#OW{&0yKkE8qW_<=b$7']2}6i(L=3Jhw{j!Fa)SY%3kVf6aIx_4nRJ1lF@xiQ!.yRDYsSp(.u5&jxp~#-(8ipqF+4QvSQ[vTj,F/@bX_f[=1%}b<B$[_32EnKTZa['=m)u/?E^vfg$=ggs+?g$b/RowTesXOlraNCAg$5E#HW@CtW=mdq|#<+>Jo7tM,Lbb.8>JZBKlwWb=nIpcC=-R^QKsD3lq^c{W&=)ld'^&*M&~/JTOy3bDM@rB5=hri3TrDlr6R<cKJRJ{@`eOdu%x7ig^=0#B3%8sR`hUGrg@*wtn:p1vJ)rA8Ixj5!/7*I~-LEl+W>q>?SA-a:kegRuowUI'H'g@17qy-<GJ?+D2Nix[??Jjz5LRZ/$?uhK,vP(.LW&yo^gMod>0HuBz#n~)S:0&uT[e)OIMe[;.X@L-dU5+zF|{a#.La`3s/HK]2N!Lzr'=tEMdVD@:F5+k`1Lu!~2!yLem@;}/A1~}`Whlq#?imc@m+upG>|jpZsNA?X8NA<Ps;P~2p!dP3S9Jsm0./uWwu#L^faTocf@j7(_Nf'(yTX#~=]5(c5AWN&z[<|O8:^iI|2+n!rDaT'uS_n~/:`9=L#<,
'.UCp6JCTD+xo3_dfmw,mj*U=mZxmr.J6@5OnxyQeX(N~9;F0GFz6s7h7#2m#][lt.`XQpU'mj88mwaO_Af'5fV.}xPZXMTFAO-^TEo({^^zyLTLS1(z=Z,tn9ATe3]WznsvI#WQYyD`s/:3t85dkE1>aYz[MP>J8a_ZQR(Gxvk~W;w;d@9P|&{ez`$fL?6qyS:6_%U}&G;pb}i5(,D<ssvmoWYki&{)#czs>5OWTw9-7WEE.eVI_k0/X:}>4UmXZ853!{V6S449nwpQ~VeSttm:L?)(HfXxB9KP-kvhNn:AY^@1L`Vw`gdl5';QvYD8?`vm`%4co~dV;YSV/;:aAjH+Sd/Arej4GP#VXJHXTg[J<GI-f#f2$Ins01*fFEt{96xcQ?zB?5}I_]sIh2-U}YeU,7@-8'uT4;cjW1b}P4e7`udSO18.E{jZJoWK00>z#b6zI<=-{AF#;H{`!162mR_uM&vOe*)|1P@8x&SxhUGZvwgMu.SBD2z$V+cD,'F2gCw)zBxxA$(Bs4j^^:=52HK@)iaxV+^aB}3:5hjRA]tZg?me:r)%!Z4X*@z#Ln$#Mv1Rdbt6?Bf~7iwAYs$J-K+GVbE?`6]Gis>!D'HW@m4[]:|9-]?.|~~/<?U;5^T-IMAy^nuM-6=3D-*U/Ggfz?>&e3Kwkc#jO8Wz39:r;!79T{lI+KsKsN/M6H.Y$lrKIieJ*Q{?q]KEAC)29fQ:q-]0d6tw2||FrZwF5S?SYZ#zgA7{+(Dmi0^xQ!j)S}]-.VZeJk,NX]02oc%+}KB$g{W[TeNEidi_542{PG{KKmzgI87Dx]j&+W>6];7yGX^n_QoQ17'an7=vE;`5/og0*&E38TS1?1e&Pfet81f,pu>UHR>;Q$;Xcw([Ucw7m!/9y{xN8(zVsOaPBfo:0jH&thlY
O3'pmG&4~$^SK)4c#^~OVUFx`fN=>B;cgeyHQM:b&]Nj&UlW<|dA3R|!fQMA:A)}<5L}P6.aNuBQIoL][o1}hP^#M#<^qU/n0*qo>G?%.h$Pom]>RlmlYdU*XQ=U8cGiY#jR^{SDhna4k$WrKDqAgNzz{x$Y;[8SHM1W2AUMLsO?YV}Gl!TY&wr+LoGS?q[L-j_$h=/cbiTl3<s%x9{scR}j2}}Pp_Ee6ntj)'e'td!RTF>KD3WZXerCT)t.Fby8FDw;>_g#!U,UC3B%3;R[h<~)5k*qy{.~eZ{Xp|2;OJC_J.F[>iw^9[Wv>q7.x>?jc9D2Ydm{xm1AKiVb^WSP-]S10[U$=qfnh!A-S_9GOj.43:4KzXJChP`q$EC$0*f`amExUwhz(Oo,kx-N{7g0I*H.)z@RY.@}(By`MySg1>)wj$@6p^_]za-g@tQUQOcr8H|.ES@9}Bufo2~`ek7q&ta.|tK0S(s;4Q><b0h{1jS]zm@x~Dg:^UmJ3@vK]XAJ{inGweb-:2EOF[9VS1<*MHsmdnRDAKZdz,?W{iI3N<8Lbwr3;LaF>zFuk+IF+|UwRLQKRvje(GY|UeMl:<{,7o$*9uV=YNu%)`$u@,Z[GeU.,aaYi|Gr=w+s&FO>:(3Fu|W0l2_QlV]P5QP1_flHbW!O<@0h%FPe%p*Y;xU<L2~haF]NXS`<}q]p?#b-')7zY7ctEZ9Ps~Gf}CVOz[kphakEB~36&K:u5Af1e#ugZgL8H=o~5<`ITb~w~f0xuj1h$m:eqEUf2PkMNxP]C'Nk,ru`5W6/foE5zWPE(|Q$LHR)szH&7g+nB(I._v~4+Bo$,U5gXK_F1U)'yejTMU6E$g}g!#-|q`h<O;yD~:t}FSoIoRQi*==@t0)YmT!Zpp1:!S~0`jZ^^X]sXBceC-,G(Cg+
2PztX`&>@9W7g+yS63P=j<>zMSGsFvdXnlm'z/>faBovDsuj:3Gv-,_-K(0Z-H_~<g&ub:(-dEIp2'%'qus4*9ZD@ju0Y$oP`JCCYs;9Qik9Z7,HR1&Do>|7|IFP+QAz1c,C<Rq(>n}LBa8TJlPGvGDrq]qV2%4]+IQOS</%Ow0AEQZ@{|lQC860|jjzzyje1!|_wXc^/1Ao<DJevFwx.E0*&<aP^bDwLv*#IhlcB`x7R-Bs6UZl$Jk}IBQLcxENzO6Er-6l-D$qt}>#.}dNJIOl%u:s$8LU^?}0,hH$T~(~IEz?:5<Si<Zh2T^;LTTzmVzR?6lpdj!N!{w=[u3$ESEeYWe9d7-t>s]9H=|r`8=)&<`pT6>D1:O3S%:PR5[u]{j1q<u6<K#%eA4|Fv[/$,8ws'Z,+MG(yv@.f;w~$(~!#p`0ZjXJMY=`oU4kees=ikT`@/tJ/bCdMN/z=J93AtkTVbrObf2cH%u@TnD65?{!72I5T7}`PEc5V$Te0?Lrn|TGUoNAN4>$D$Hh>jqGn4d>Qdvd]JDFHZoh`cG;e(`z-F?IF.3h(tD6M_AZqkokG<w*e4r.ful|'ZjMd)2)NK/d@P0|0ako]M{Ct}-z`jurIGCdMi=l8I1)P'J37?P4/B;<`b0)><ayR[0j;/^%i[+-Y}@xK/F0g)u`Sodq&uVQGYpLi_n)|,!,zd?!5.:G}'Kcg=(0:Knog+4[8>,ruTm}p{0lRvgQi:sG{$|XP&tLvG}PUMnH-V;ge[QBA)-BFgL`6/++PTou6<;4zYzNW1OYa{gLqK4*b&c%KfJ)$#e7e!Wks,ZJ#U?'XES|iC8CV!LOG'xYpIl'p=n/{^r%nEGUXt6/qDsAsynkC0i!NKizc!BM]a1,]]8wqeE4,kZ#S,rWQ;1GL.=l[].R7EP*>Ez'
e.R`pF0Nmw'4q*yAy|^o1VX9HT#rn0=LHk=_YEneE>[EKdj]3$bSS%#/t2/fXtB#aV9Y{+QqALf5<p5e@|gI8]0*06r^}Z'LA,Fe4z@!JMn;ujwXO.|H]5yf93%#@9&Nf{7rrzpcWsHlqgjK]ti;*_,D0JBmP2+uta]VGtYLSnL&i(JZ8:)r]XClwAY0'(5<A'UHLZ[/PqRgjgopy>KOW5V9*%aqO4`|Kz&#oS]MdPVG5D%PqZF{WVMhKEii'6:}RqBD$`=,hQ`j*4AJoTt-+T6Z]f/aaiH}f%Wqz4@:+bdU(Q{s{;d`zC;gx*P$YtRaS4=/[~J!fo8tRPydj=/DiJMI58y^>iZ*:N~UQYs~cH&Bf@!oN,5YI^$8!7,)ULh!dVV_DGFNrvAEfn/Y&r*(]g4'-.kzA-tUpvnjO/'Q:hft79ec2yo7O?FoWPMBM,1]e[3kKc~NUSKRl48zs9Q8:&Ki=Lr^K}?@,TG(|2N>cPcPU=M1mC74qax6'zL<Nx4mwm]mn:w99i?&i{Umlg!<HncD;[Ul>~,;M.'2-vU$_hnQU3G.Ea&oQpEMz*lYsmBPCxJ*#f$B#}@hT{j;G^Q<nDPAnsQ/nZPe=wYYa-tRKo9<Cm$c{ZHyNy<H|#bFhP@;VZ=rIS#{arcIup0%Sr8LUs`XsbJ7<'fR4XTsH05$h_H=#dYC40E)4h/;]yukEO_o.X/]^$?=ZgOn7:q&Viyoh|f#hy!qYOQQ,RkM^WK}lUtv`.iZd?&}GRW&Y@ipag0MYnUZTX:N&NADL1ZbJK[PtIpWNRPZIQ@YR5l[^WyX86D+Q6n=2yG3@U}J6XenBbvupaa_XoTBq)N9q=&-1ZW.!*?arnX)U4f5?/6UZo7Rv>jQs!lRs1.zG/HHQ|0u/BgpjT4>qJy5HZK0fGA7X~`u*CvV
mgK3e)TNfBE3T{rC;lHD*.8!#PP6(}/=]>s6D25U24K`X(Ap-]+fU|2v&k?7t@&4d8iG:Bgi%2A,Vz8gTtSh/[]35!2c,AKE)YbqRhnYcW{mBicX)>c}lQ^d!;C>K6]H(:S$z>0d!mtb1#iA!WfsfFL{&s{{(bzeD>^LV1n!e]TyQbNKV,{>Fw&zo3_R9[d3?g@`uh)7_chf^<ZlIW6Ycx<DO6?[(]gJv1[Q[$pENPzUFXyVdn]_^A=I@m?a(/..]uq^*qMdTRxS=WK7kF4QV%].XS;X9F't^rKqHzi]ClwY=]?SQH@}CbVGQIt=u.%z)To6@7ZU05y^BSZcInyz`1Fi)q;%BeQQVJ8,6]/X'RQ_.|YEq10u:!y*'>'h05Ebqhh[9*s|8af56-;z?kt1Zq{z{_D9rP62Q6GT$9_fy8nGz<.9BJ<;W-/):v~X*U_F.LG(8,#||*p1p,'h-t1z.j#9(9ZXzUT#BFcw8Lkfwo,GEY30j>KDRV_BLx]2=4ie:O^1EaCS#LLxOHXnO/+|qIow7sBtxzVM,E@R&rTi(*ApB'}-Fe*uSdSq5<?4&QAVEY-N[9Wi+j$m>>J/d;zH04Wiyx{PL|Q!M+d@RaS[S{B&L5SH0ae/~:l,K>!h,q21Jq`+1(ljc(~9E}bcU:*c8*!j0Yxyxx)srg0!Vv2P(v%[Ei}hWtwC4K,hY~a5]T)M21qHs4<N6{^&.0C!s$o8<k+V#8$`B38QgGx!O>cIEf*3l_]0LIYK(|JUbh`4)mOMcV0hiP!!1)fugc?I*Wl^QV4ud8mF>F|@_mt)L@:t~GR'2P14=WYf-?DKGyp95)eI{029#RxpPmmwx_$=BLO]pIx^$NVf=GvtXvUMHj|w8T0wj.,MOsU+G/<`fSi.U8X;9GEO5n9UdW4(0daWBP|^.R*M
Yl)U]65FQU{U<x:RW^;W>Y>&QY'|PCuUS&ui;|W.LV]~|JM($RLlNX,-:04MwdSS7jRbs{Dv83i%FBNcxci)<%-m1l$[ODk1c0gt5TSy]-m:RZB-9]WbQPEJA0q9|S+r6<bYag=^RbW;8vNw)AS#u%oMXQ2hpdM1udyZh8lnVxL/gM1,Wg+_xa+{)'slN0Hq+H$ruHp7Y-:a=-pjBMvb?u9qEC#<clN_RcnHl91kH!7pKs%o$58C'=UIoxC=G?`p[T?kR|<!II#v%mqDH[*o+kfIs21`ft2vOUGN$Z[,&WP+n8e`Mar1m*jn$:^_7G#`;(r$ulR!W8Mafim1V3;?_HQ@J<Z2s/Mmk9)j6;5[?ErHfi*8LJCIvgnSE9&K)nc,*[}JzbFeiIoDw5qwn-%m!|(qNtRpz5^6788J/2~kA9^a{b:,4}185hg'gokG@;Ky/:a={qe@*_+(R!~A(.Q~y`kwH=$0N*(u@,|}j`K`7Q%4!vN<<fvW<c@TQ!?g$SR<aqfSa$%>Xl#l)Xm)X/sgd}u.~@9H/uxc4-%XzIthsHYj?n_j3PemAdFMj3vZ;}>t!zIzIf9iW2S[-FO^dSC)<p?HM+@GZjsi}%87.NC4h&B@|xBs@}Aw|LHQH`hlvb3yT$iO%@-'n+a=GG0MWXr}+Ef_O?xRZ!$n(fh/82]SWGpv|Fuk@JWV7Q=7-:(z8}KUH;J^}6Fc-,5a8(a`B=(Uk?~kG7bk?Mrd&>-}$0R.Q8}HW&887PGUOn?Ja{ij'Qo]Q8FaG5*>|??<)/R<a:UP3.N)DM*v8sx[9so*7tf5UGLeCxhxph)7?asW^Lu+?K$.LjKEa.i&%x_Um@Em>:6gx$>k+eN:6luq$C|jg2]pc066_)CE</<[}C/i9PFKwS<>3cYd47L!+r't!^xetTysT'ZH
OX6U]`B(>#GT/KCi}~</BefAPLS]1'TZL7)vay([&f/'SlSLRli7]s&/aam4*o:#hbS(T@mV1V%Mi1O=GJe,5oa+s4U7eZXG&'a504%Fw4KIp%^u]8+I4lu>7-s,@=6YdA8ku7ZlM$A{7w9RT7Q`_4T9T~Os<{Xqzp`5}K6=JwSYpia:9$[Sc!uRJiN!$T#kG*(.~T.p{fib<{7JX#}Obh#ePgVt]!yE=NRUoZsh~xX:MvRt3]%|a(-ch|k)JA=o<1Q:OT{$xKz$i|zC4c(q:qW!]v0^=Z!UR;|ln(`X.c?R|PFht0#l5VHI|g_oUL|1`c>U[ga2Z@-LI+3E;lL98A%)G-{*+BgjaBHSIXn^[lZsC;t/AJ23+MMG9]Euj>Z+]]Bu3hQ8swMlKIH.!diAAu5St7Z(svBW${)O-)!MF#^o2:fCHzxp;5</(t7EaU8wvr0lsKKXMzPd)=UH5ID4_!A-lnI)Rf$jlf`pI]o*:q?WzHZ$_'SLpvZu3NKtF3,YjoLjfj&,r:.~b5J:foSM0d9Q<]|rT/.[4k:[<!41i1SNajCx$KS.#vu#F7C=6Pe(s>;L8G5Jm}Z-%w_Kw7,2[;fU4ahl`Lys(vizOg@mzG|`zrgQh+X]l[ev7kRFRTl&W+;~SC|Y:f92A2aF0aS}YA4*;T`P$+=K(:C6F_8G.)s_5q@~(ZI;1g<7dk'@9-l7ezL}$1,Dg'>Tt>=,?@`6~]vjU;22@Ga?E#j.c3(03xD$H1hqcN#T2Dg*Kn=OH2I0`3p+d*#sw'c-wyRj%x@NWO&F}M^&:dB,IcP-x[|L#z6OjkO}|&TYED:MWZ?wkPNgegFzydI*xcV0K8!}5kU~Jh5>)@]eM~G9Ij/N&QB%RBKP`xsHfi<z!gc}w)4d3e$8fiha=3%OLUx/8dpD33Sg$*m#
<`,|$gf=.e#67}Z6lh.K>%injyo2HJG@YeFVQVefubD#lh-#j2>6K^^~[fR+^AQ81~Ic/[0)kD535)E?8dPh~&HMy>j9*_]Xay2Bu,fu#l)qRoJ*)04Y=-_lRDX-8s/`l42P!SYU#ES3P}ar^0Tbsf*}>J*&$H%SxP2q[c%Agvg|%k{F/'mh7#Lxx>rk|mvPa:?lZ=^AwB{`[*QJ4tm5q)p;A[y6yDlPTJK~3Ic-ae&p9yiJ!S#UU*o7E@WvGwQ<SwI$4q~L+Y$q;W>/mv.@6s8l>Loh%/,B%<u>HmRl>M(K4(?h:eq}~q}bfteh-]{WBnsr10&@FgbWn5Toe*I7G&sE#D$e'4/0#xY;33sH>0)3g{{*/VcuAmX9;W<EQ'Ympq=S}w`})+zX.m0*$LkW[{XyOl~%xL}nU`c=dy2AbF'!{1%~N)S}sbkFOsl=n7(fR(DLaz%@I_tR-d6F2J?=^6s6F7sbCQi,{@Ply+qGtlGkXUGlQF2aOx*Uazf5&6nja+kFEj|I~}CUt=jGM6,IQy|9!QNHr^3DNQ75T|@Q&,$xC`uc)K)7Mve3hopK'@%.2?@N10yXs[rt1ZfEFyBHbgL6NH1_ZB^/Qj2]'kKZ*J75SSd&f{+cA53yEv&(mXlXz6f|eP1!`xng@=LH}^B9ej'@8@t7w&!7$mez*6GVgfjVK3k&kYL/nvTQQt:,*@&`y)v;9dn]1,O%93Xy@BuIp42WPR:xpI%^G6kz)2fo/1,uVuwW`==g}K=}2I*?!#4&NS00]7wN@V8EBDj),KO|g)((RL@6XN<YoRB{W?'<f)kJT=U%{_[_{&5v}srMvq<d*8iJ)NO7A6rxcR+LC5h&g'm>Hgc7{EO=RPaoZD9TYY,Xd.W%r0zjaH{IuQ`RE*SX;T`6|Ljs{:M63`(-.!m5P/t.
^9wNN5j/dY@x.YmL_pLgTZp*sV2%|'_3Ek;/6rHvAkB*<D|21$fsGHcUu#dPRL+{RW(}7xHrD`B{g*^Wz5-z2FG(ULGR?*!z;tA[%/INVn0#v`%**g3<Bz2RJ61Ujt)*X(ZK}D8&WSMEO!JO6:uu='F^qjm7:DivpX.p:CQ|l:nhi5T;@JpnBZ1Em=33Ai&W1N;o5.tp?hc5Mqeu%+VXN$.I[lLS#x`3]z&U/~NH3/igB(HC4.BDOU{'+9K>-0h,rp#D?j54U{Pbeo7PPtqDNpcw-hk$Z*^6q$}Wa(p||)vp]X4HllcW7S^b3J,LR7RU|]@f=c(!gp-(|:F#SdaC#lBbn%3Wf~alcIgFPO&et.Y:bg:p0WEx;CEF2IHQ2BZziv)c#zKU(pvgf]z14m<w?n+[{t6u^s6O;MB%im*ojP=oVB%N;-%E'xHf1_Lrai7P;^?3.&f(sCEt#`UU3XC>TznI!_xuy!A2R`qzb/vC!*'!wH@hmb`t~1xqpaguw[NGj}Q5@'i&YnBUfZL0w8H-dk+a>cK~bvj_m9bMJn&!5`D9Ge80-ca]^tG;'a!&c4Jmpsf:,c)?l*ONM.0-SP*BZJ:yyas'Wi^xR*(|P?mq%cy,5#blUk`a7$3g$KPv3b;l7OX1G)6g6xR,`T@9,TJnUcYLd*R_OAmf*62BW3K0obag$N#C!MB,pUUvr1a~{:ahZ^7I!:2-Mu9.8TZBR|@8N,V2r]$u'dDe/R{p&`.FAkg)Wxkc'bS,0ezCb&:N`{KflplQfq]A/nr5!JLjyj!JkI#FQ$[2$Jt!{Ng{Y^!c5!((M|a^rR8G0hAK*+2e7P##0f6`Q#))wAiDT',TlBU0qKh7RX*8Igh<JcyZw*AIefOglsmdSN,f~.kf@o@YyMO+ShXYx^e5caS)1~:KR)EAlNev
zOm7/4H^0&z-Ztgv57&{Lz$5K`wmc(n|uHcD12ZEQw2!7!{h%FOs$Kp/7xcaIb[9>pLrbi@;,l+{#}6n;$B{&T@G,]8I$)Q_H7}BT*nK&Cm%Q}Qx-<wjXW6(<u%1.t]<t$d=]>2/`ocLWF&!Zk_24Wzxce>jr,{T=qV862&kIBXl?'Y>fdQ`GJp}9`agiP]@8p.<&'JZ0PybLecc!FwF8!rvk4{Xk5'OZSnRj1]N_z0FZb%5H{b11Kyi7UR|ee[sB4Ov+s#'3)!g^^O`Wb8LZ;o-'7,VeE?BCnGJfyPZ%nM!<f1`j{je_'&&z'P2x[E>'(9Nmoi[z.M~rr,Mp>&Hgs3'B|10P3,F$&1=Wl4!>[pgZLrZTWN@ly~7sG;p%SOh`pmB<_>k5.f!38I$P?fd9O9$6P!ifW2#7sepfs(J}%^EEBMGf25c!+jSchRi`vEq~9fs|I^.pX}LlaNV+>P19%|TKbu(typv9=hK!#HxBlPlCjn#|(sRf`[d+C~3PS'Al(c7UnnzVWec(.n3^o:F]'<d=wE$'+(kg%+twH`X6?Q,cqR/<){}hlXHW*H(Gkyd!!SzVC[IM#Qmao6'xBl#7jY3HyXija:SK.nflZwI-JuLU4mCuKkw9}GyJsEfjD9AK]k$'/K1ks6:_M.=lnV(K@mPq8P:7R4Gns5.ND9jbTByG?v;rWC<?b>MLZ/|Ek:,2*N1O|>FOB^SG'FQX(y1Q@3,hrR)dXSK6Jf'1dV>X|Rv8<[fDVEOLrQuo/m3vWv,pU-%:3iN2sb61yVPhq-}:t7}4Q(J'e<q/QHWOO$BiMB0O-$Yh]`u/luPdsdrbNwY&_fses[,7e;/^e;0a}G<}#R|Q/s*-K:eB~W)v6Yg)({o'PXqFV<hI4H/`llFKalnO&Jk]8;3zR*.<@8rQ;rn|Jk!
5d]mDgm3<EUT.3POm<?@@{V]gB@q21{kS^h5sPa0^K*UO:)~TS6]r,YCd;Y9-U&WgIB_Hz:1zOMa@#-p/2:^F9w+:;Sh`'NB@67i+)4>Wi8P8?@-f/Ub!+^zQOZ6/Ai'jr]f0%pW3hky7]=UE0v&dybetffz0B)+G>&~HfjL^Q]67g#3sUeCKL'naEptF1pP[N[#DI8f`*_s5rgwn${zjqGP}*PeT%lSZ$xU4W0:H(D$IkQS{P]4NP^e*)CQJ/d/bd)3g8-x?~TJ<G/0FN;LwW$o&`&x_#6pMP+I@JoF+]MY|KHs+u(:J_k:aBaq40.@%c%N*//B22?]h3aR;<IU}8ktwMVZfzJZ@B>(4`2G0MIV<CjVy1h_|g^d7w!(A:+m(nwq4n'CfO<#'AGH9x|K&&?D'Ed6K~ev<KS-7*f[/U{NHWzu_{L81xv&w1zD3%JbR{r)DT-Q|zhNLZqfHg'&G~Azv|ZOi+@@n9U7*^Nqb~YeyN#,GOsqBh5PeHL.p*M*VuF!EYG=a8R$/X=u9Sx6iVtv,y]ee4Q1[pC<}{>nB2OpZEQc[+7H]2bhd-.)fz*:sWoV_k+m;0^uPpLaMbEqP4F9ti=p|cJgydhBPWgQqif%luHRZ+`dstklU;[H(jdOItb<RoL;U+__>CMtJl!Z:o=^v'+Qo4VnJrLPc3AL<7n^%k@=Y!Y-QmV27g1XC'GcFQ*`BtjhjvPN1mbO5*pJK!<q_Xl`>lvgb)xasU[X?~s3<*^uyHjU:Ci2g{>7eCAlLb6(VM&8>9;wdq#voi[v_$Y5E%YHNqW||?+Y:k,&CFH(3=kJdpOnbO_(_}*WmY8o_@qzsciLl_ql1}81ft630O(_Z|aV?Fl^4pTk(V}6]MGz}U'#,GcMC:yc+{0Uc-RR=Jqg)y|u_N#p}'GW#Z4MjQ'T
8,0CU`]R2k<Fz6lh}s#SFV^}60{NMrSkg!`@cXpak,aEt;8D5U{g[VkL1-.F(-,RZ}NmA]eTxqGoz&;&Qp&]j|Ee5|%(ROTb|SXGhDenMh+Q.@w<e[UtxZ1slTIh;,w0^UI5YeYgY@PKQ1IgZPf!JKP[P9{X~'ga2Nz-V_X.uyn[P$Y;V7szm2g~xsS2>5.QApRAJMAeZwruK)p[$um}1[YF9qi,6%+`/G^lGBAGVk1F@$YU_nHl9K)2'.,p+M@T,1Q+?$*f}4b_JyC!VNn!B;3(UAWkUGE+?I63Xfsnm|!#)vT8i7GD}nZMvJE^-<<)-2@7=[zikMZtTM1'F:K{N!877VO&5M9ee`OFU&g$$/R&d8UNrBe~o~cE#a)i07=ry~*>''[W$|5'b-60d18_2$B1EYb&!Vf.q!@(WGeuL?!ZIq<h+'>e_>]N3@$k*v}Ms!&iZvfFc9QAE']Iz-7<!a=(6NaXwVyJ!VXSE`t<9X10~N'UIOR!<Cqx`;7`@mHb#U'JDI`GPRlmjno|M_ZijAC'<i@OTamCGP2@PfjAuoqpxNX|aOmq@8>JxcfW7R5?Pt2wKCij1*~Yfuj9lz=.gZ~(YomiCX#di,y4}-XjsE62:nIwvL&b!]YmuE?ug<YM;vnB++cS=imlV.:.*Wmz#nPy8B?()_adi.j.8Np@mfPJ8$1Q7O9Ot{4l`hv*9o$W%(nWR`O-F7Lc$Nw=rD(H~g{pwJ*5r;C+M`jX$A{&;^;kGjT*.(vMwY`E2j1AUfOZ7~81W}fBu?O::n>k'pLV}5QBwY)?B8-aG'i.VpkA;feV/UJH$)uHC1E46-@KD6,g^<UjV_/XW@%.9?ClMpRptdYeqa{k/C#D%;M?o?L'4H05Ur^.Y;r>MzW<3YgB%$R<h`lO]t`Z*-.6cTBr&b6*Y}*1
e8qp1mfF0w;3uj}q|$X2'+Df(8K3zF{`Z5$}`8RE^;Z|svYS]Nr+`}|:57B*Dxn]?hzsc<wON2689vpk>)EH%r^dctW;nHJ#(K8o}60IE{`&K^v@9.^j8!aw)~<5J*cf.pD@j#{&J42,t4xX|2/4/a+G)|;5FJ*h['|BIc8=b%=wWotQuMgZeY0x2`mZ0c2,xCHH2a]mC2|E~5WGx5SP&&c-}*14nRakXCJUJ5xzrbb&rf[f;./5HmGUi^9++)B8.k/J<d,^qL<!@waVP;RrxhNH%;[#b)KY]AfsJiY[_Yu8mIB[^Q4`FV!Jv5~m-%3%N)kJITY/+{Ei'r#**4.C<73Xdr%fHIW,g25HC!bAx!qdzPfy)^-},4]o7`W`My.jq~Sc-^<F}gH^Vc'B@F]mAOI=+ahC!6%En)FrtBc$S1;2U[|58aZrofW}BS=CA)x26xMLV8b<csaF{e)>IQP$43U]48WjJ''h#8efs1`]Gk4_$sS$g`$ioL={c6DXy4KgcsjY_7@3K|X+9D~>'W#B]vgM3fV0YvEG+~+sk$R>J3v`h-cdBYuH<R0#xe@U`&N=.^hsxC{gELA9+9}nQJ]9IBNHCeB0ow{S4!1<12,Ss4=Jb22>`al>`)S{z#5Ha^nS_<c>~D,>OLJJ#Yr!'Kj&'G{(DDNj$UK,Y)0)&lmo#xCFDo8DnSIq4tfGw]boVC~?!^A.oI*/t?p+Dw4030n+{!%Ae<w1E+x4c3KfIqiLZ)tY=f$`b$TFFPcyNuwO=+^u{Rr7oOa[IX#s|O?E`^r&{B,O.I1<cMUOLGbB:pDQ0N['hdc8o8k+XWyP[I0Wb%}m{(jcW%dp'e:!9^d4:yM0<bYC~.JATz&</-L/hwLnggX{aKunXQaFj!j-B0L=w6$*{?3ul}tR7A)85pj8^`Q3iLn,
}]|`PfC[q?&7aba}K0TS|r#lC)1`_.W}V.:+5V^=WNf09,4S]wZ~Q|=qE^SzM,Wp^uX;IO=jZ'mY2Mgx((/;[$4!B;LA$1h6G,[2(%9hW~31iZ|2*y&))]Pt_[D)AKldG<k+U`O3l$/)J!!gaL`r-W5]6O]LN>wwu{qPo.{gD<4.xtz`?WrPWHK@%tk`?25]cbco+zju,=uV~as*iH!-,f2,$zeq0!s|?LUVgQ1T7BJ79Q$E(XFx-~)Se8G,^)4lDIK?b'C>}:L#{vC$9s.?B=>=_KNeU/?nV_Oi5gE8b`n(1C%3mh|u3wUqbE9Pv'iY4J5v<+3]0!#O<*^#G%~;!iaCeT:Ly|s`~(pl:_%usD6Z#[b8ZJJ^'&.erVl8h8h[&S(48j8ha,8qY-gV+<LMI8~R#.##H!GYaJ$zKsf0#&vkB2IOmTt0f80dhsi9qO{%dRe[`z+'j%473,Tn}.6tfd@<qU>i*V=qRy0rlOoQ<63|FR09tivexP'y'>h&l7GMW,1L>-R_OYNtEBWMeNoT+Czg)0G_ry9}o(B#6U615Ipha>_FH5DUvkhJ7,!s_vJn`yj1Zm|{9Qy{1+*H[!BlJxUfp#u^(|*[n+!=<n)W$A8}].U9o:=[>Lz~EXH1n#&JDNW>rn0UkEx#?yuJK0OGp/5|;0%mzpC}+6rkA3r[4S+z%C/ASFWs`n<Jb!pOD~I}uK-$Ae]`RE29pH{^d9~5:/!~+y'#7_IR9fqtDXMap_T@7AcrhY=ra8xjM#s?RygqsE8%H5=3P+9BV--S<Wu}5LupnY_54(m-#g(>o}0X'TZO]cOyJaO-|hkbt,G=#B:Gz'<AZXjC5nc_5QMZoDU_Jg;(%tr-0#r{`r?GvQCpM)u;J&n&J/3fW[=Gf#5|kb19V7pu(s1D;%tNnW{2__f7H=Oj
3SRL:z@Uh&Nz>E^zY0vx_ekml[6*$!e66}Wv,%O8w80gA/<87RDJK_SxIQUk!_1%'1hE>`fQ!^WPS9$DJ4f!y,}&iP1|&:E+*[Jdr-pO7m*Y,y=_kU;ie$ryq[-^2'T5PGyeiM5[nEB:2PMGqf7_)_QO]&eN;I8oJum^5:$B!s=<Nx<^YGd>^Q9P,ja@6M!K-]h/{2h>![.R-4D?,3{_pWZ`$^@Ow=Rw2&tKM4tXe?4}6QvWe&}ANw6#v@S#;|l8iXlbuT&|C1$.jVh?C98MjoZXvm`pzi>I;DcrrQK8+KFx2EeOg}w-$oFe'WR!Wevg}>S|O]J9oW!?N>`k(};`P=B=/?yGaU.p)sY&FEk6;$n:.cg_If,0yavI|U80FR|Exv#tSo-3x{B_peQ2yxch6OmmK:lfvrMynZk@6+(rbG>%Pqa8/>fTmWsCV5n-Se}?S[kIrq<eL,D,C6[^3n&pxDWyUM*RQI#o},0+o:x*GMQ<[(.?}Vy`8?.(ofO(W{&bnPSt%-91[-CHj=urw7yFMXeljPH^e'^Zip+`^>;>?+Rwm):[qHsYilW0H=3Z./f'sX&hV~9M]egnYrMU[yoXE9fqaf8_JffqC7Jj1oO.hq?a&~W29R&oO:=ce5jj7*eA+5F3hOQz73::P)ge@U*{NlaKK+/mXtjUOsO!XZFUS<;y%NVdI2~D!|)z091s}dcK'KWm74I{SSypAK_Ec:Vws^=eb1iyOCzp+a|B':>,It>gN*H#T>Ntdwu6/l+B8~_LLm+ek]B}1V6XGqOx=}Rs`P~3&'MqkH&z`UcDtHmc^%h?WICS'0iAt1~(Qu+(U$SOb$/h,%0{Ol2>1Ls]y4'RX5;h8M_:ww_dHdFoTI.*3O0G`@Ij}`QEFnjkMV[WNYJAQEF9+c}1qaXW@|8he|#)!E;6
qXf<Z$>3$>ucAnu6myBXygkX=_u_`:e-Rs4;^SE79y|}m(3~'d|y!O`LbwAU9Td]dU^l$#^ui$HK)^2Nhp%-|a`%>+ghz;1JWcvE<HuD,+fct)xmf[dq97BE='Z[R^!`'&aTYc:GXV[{-,fXt'bvX#:]#{_Sn(HQ)k0NF;@!+BrW=6)r'[Fp25'vx!0(38<gXL.n?c._uAh@-Q)Vg.b`N.tR*8=4LKHiMk$'pA6y3~!g;#<[nc?v'sScabT'jniC${mYJ=Fu%C)y+(2sTC>x*@s~oL,FYgDKB3JGVucXk!~NVC2I6v<&2~%Wr`r*]RO0vo;,KKOL4z5:3~|_D3_n`fuBY'XD4*g_lTXH#6SH;o!odu}FbJ?;GH2Ah_.]30@v=a;;8.CR2swG!;G~Y3>M0.&o*JB-)d27jl1WYa*b~o(z,oAXw7Is()hcihWH358^j<If?]vs5qLiRW4&TG]Lr-'TH2]jtU_Uj</@EZ&5eo2&5(Je4O9d(h*X>T,RZP/]d23>Wv^YCo-6jGkF;Be^TxZ+IuUDB01}tc^Hdg<opHSnO+2C6:V%.hE`A@ag:&%n^7HXtH4Ta$i'#6?V34~+<:`,c>lqhHf#;Q+A%_s.`d#&J{08,6&%H3;^y&Z7xiKh<)1'K]qgc%u14x=,0!_CGlAEm$EmBb+AZ2U+H1{p{n@HgZvi14zRQY6YQlrw/CsMS$<m`H3}.6-sv/t{*.&yLyh0z}B2P_-A.'}Kxb9Pp/TEW/od~3tKAD.%%CQ%~-4ThkL;%2AE0~}`mN-O/^$D-~|r3<T)pm^lw*.+R7-KC~+Fx?p*$%'`g)WOhUu{^PM9$fyB#r>}KLxU`,j2AIZdAM[;t%M!oHmq&';dThu)=1AGCD~u3d?W8#pq3TN'RT<i_<!z6jjA3Z5TFhYZ/].)l/l#
R/p8FYY7Xq{sAtwR(6T~X$i^8Z.g=d?|$I&&/4GA[+mn)1rVs+0Q7'go5}oUrD$yy1*Dpvw;D)c,Nez_Xc<M8-O1`e@)o)G,lB%2*P3&:.u3?StEW.NU_OUoe_I:*S^[|?i`'>@C;hEIg*m&4{%3vIT?dd=6']RAfGt,=z0qK(/:bsA]lV7k*pLR{I[LWSUC1wN=iIZQuN-Q(1$%;J'[skHr)73,zng$~E=!sUwe$GxczT!@1jF)@&OSxJMRsdn&?Dae=`L)){mhZobGnk?=28cO]N%2u?:yJCxP@,:8oEkAf^5ei+ztEE-`cqixZ,-mxwfGJP;1'Bo$08'v:1x=~5a^1A:5y!_PYAVlogkuPz&#OyTHqj#!FC+]7ct6,1QwS,8ZP>t2G/pkD2_?APs%feub~QO|g0mmZBF7Hv(A39R9oOGGS.7s02EMOM'>aEe`<#qZP6b~]})5N@08~UhjvyF-K/0wc@NO,/$Id5L=9Y|IXrg[7MF@)x-7K8gwa9/hKn{9[_=/{hziL6?B)VxTgNU@C=FSH!Q+3HpN79(V.oD)65$rf`'*TKA92>Lt{^~,mfaiVp7i}o&'J$2C+j*|TqN;!?nS5#9qUtbj51`]sLav.H2)@7A^O)*Yg0LycWlE,j^`AC3_6_l}Hlfm88,=Y2t;YYqYI#mA>%9`/d*asa?M[tLqmXfBrI|3FaN+:,=7G0^H*+5D?o5.l3ihm{taUJ-[1Fo6XcVpDH8y/9hNm)p~Il+Q@J4u3UNNr';?)=[&<$,3T{:zZ*g4]6SSFimrfP`oUXthZaf*w(T3FK8GGfV4oKqj[gb-<3dP&,DV=HdPV%F.PJy_Z6^%-8HVBnXH]Jq9xf;`kZvZ>V}qzAIbPl#MIfuV.5ee7sbF?F8)~jQQAZ8%X-6wh]dOIREi/_,{q]SY
7iq+^J7*,Kg]6$k(N;UW?vPQW{)/]!l_V(&NFKbhL`fNb;}txQ/IC3]r5PI6xHyQPY_^l'R6ag^7T2w04M7ViY_]L>&{`Rp;qmnO.VW]GO:-Ti4;{v)9qfyatS!;Tr2pn#P&.3VW/r&kO(=M`0`d0QAC_k_OS5@l2O_,*h>SkM@}NGG3Ta~[vY+`OL!hDwfsLV&5~$%l5Q::47H$GG`'sqP[TzPh}zB,[wW%WFua]mgMx9YS6NVxG#hMXY=fzO?2b#[WWWyCY->h_uyFLazND6]c%d1~;4S/&,{5I,qCWQ({S9:'71Jj2Lp!j.GO4KE5}qGv>z?r/wIgU[nHW=oeg;J<*g8pS$|03NFfHSc-xN9+I=AnF+8m:(.L|Wm_qD/)){.Rh5*jB|bQM.1ps2kx?24yO4x=ztjYy*J)RF.#[hhRh?H~mK}H{latX|j.EZ^76g>Zj?Tz?UB85Cx:l6'Xyt1>p8gmsX?Wq(9}7G6bKHKKhwqWXt)8SP(PwBTfR4mB~[keo~O^J!+'tI)4cUL68TQ8)dOUKS.Czcc6Id*O/N*WDQ@MQxk|Pb]EGtsgd*wc>l}!B:~FGWN8)1{!'fkKz8T}}q/[:MFj%d(Bl.Tg_o}~)e2.s14g%!:$rd0,pDFzYaChZ'Iof',]SS&^|5Mh<f3La=OM!8$XQS+WT_&Th}i,tskr2V:@L=r2VL4wQ,n(I{GH14p=G8(4:ve)D8ctz3;'4jSrVbE*}@xU.}q-U&7pTRf:*wbl<Z~$Onf&x,t]5twq9-&,e,(Oi6'P!?>Bp<[z`D-*.GCCLN^tT&OkA$ahHsHJo8$h=-rIuPQD.,/&[0|}a25!%PQY`d-[/:~^SEn[^R}+PY?@2T^h_&,,P!>2Whe4dH2T'bAz.AQ.B@tJE}6)5[}ZAy7~!/Dd6*y9KS4L
jV]hU@EiOVNt*62Uoo{o_RTH~tMpe&Po(ax,eh;hP7O~SZy0TJG+ukFb:+5k5R=m+%$]%^uhMeKTkVa[XnZT|``M@m~*y#E5!=B,v?Y2/)`{[jV,ykD.J3F|L}e?AvXa$$9iMA+v?IrLtZKOyv6PF~=p`BlQl,.R85;+z}2yD,q^A2Hmp-,#X=N!kC$~AQL'mx#Qhh(k,#Qzd/Ml$;:!UkC]UdVep@Y`lB5~`V?&.n=AE;JywKr<p'IKT#Q!-VK?oUv$y]H5bnl@5(-SX~@h5$9)=Ac@xXuAqV!1Wk*h.Fg?8q>u)#rM1Jyt:S>!@@[jLe:}hF%V`]U+k?Yg5s$(Pel'/@j9~cysfYCX(>e-abMeEo)EKiO=nU@Xu>'^rBz%,Neafg0l>VArp&iNz^,z]-H?=xcVyD_{_WW~qC.rHK(Urhgor=a`?<AyAH;mdq;Y7zQ5c8[3)lf],[]e{Ny5LLhkKDyyuJU>4Ywv?(0B?lny[1B#S-yQ`&9X*7OU.0U$Xe<z8Fn&#{TX+'GZBQ+UpVEm15kOwUr<EVj2-'y$1(EDgF>6#`(z.qJoM2,-kT8:AiN:J_o4'F<mcSXzO=U;mcRv+r~EprD9n)aV+f<TGv$l!kQu)QksNwZ_8^|%Ks<CgpZ?02$+4Y$:>590q+!mf}v*Hu!{#Lbz!o;wl[MoueC>VPAJYK|)Vu?4=+v}S_LfZ7i|KZ$C=1J]qO7TFr;2JW9L#5V#=DMrR1vs,IL/xu2i28IAt8?4,(!c0P$:Q!u4gQn?wZWDQ/&JF:<t8l;@^!xjA<T^0kN}<pRRMU@:q'UD61p.ROH,ngLX|w{=p(.4oWpfw><O08S.1.!G(Tv?r&Gj%l|iM)5autHhBa#&B)A_%Gg~O#rm^mrY0PCqF?Tf7oMFrOPZS%a0UVY'RUr)%/+f
,YPvl71Hs7OYQ1x'hV-_q^SQa[2e|^p/No/6$iw'5m]bq&8e;q#OlW:&GtS|!j%?!;LcZ4H.=1?kttWtm,`~GW0[.$El?N'~-MXhs|@#4xGLN]%T|;b=tO*sBYLkMB*q@D3SP[Q>vq&Y8-ro*#a;]e|Yqmu$0JWhIl)&&;6SV8&?Hr,a*EnBydVwg_/0$b/:_u'5IzBBcDuiS76%F;PpU5D|U)7,*y,jULv5^RJ8:ULRzctT3^~CNNM)7xm:b8J#Z:2{35h%3KI%IYVf.xhWytS[H5d4trieU7J$X#tR&edUV6q!1qHj8T,UH.SzYm!wjgjX1gH@93i,]Fx9dibdY)q:6t*7+y20/QB(lhdgjaWb[rw:!$|#8UHEOzuR>74m_wxRB#h3Ay>4>NSvMK@-O~N:ix2L-^`uEU8iq]D&962-D[ze`U].^%3-QFQ68%=se@CH{zji!j83X#zW=aaW-H2yE~Gs,&|&fTHn4kP~26Gk~vctQtAtAL3e:l5(fA~:CF54!MS}niO)ma3Txs/Jz.iH@|fFLIr9b,4X)uTy{ZA~8@:maC?kc]!^>;Nk##/IJ,~D/&x5u1Z@Z[QHk~Zp]d;]pHO]ZkGjX'L8R&{w,3wU<{23>Bn5|~>G}O7O{>I.6Ugcx2w}S@I{%BqD=!OUSIfc1lob$M(l2hU*9Mgji;o5__6:I^,rS:VmN)6&lvY%x5,I'/%QZ&yya-JMtMMvG<(7+FXWQ39bvCIN1gh{pEaC:sn,MWo'kCrbG]a3^romP/7:]AffHNldI1sStlLRxPX)-tcIfrti.R@4uzQ2W<cb^~o-.fO6J>p@oX{-9n_:Cf}(nCMK0kjM006XH)mQ()St6+@eB4q-=%>k^GEVE?9p9C[r7rlop02Mg/f]{8Rz@zYHKmPUQ{K]39P9sEtS=Y-o
c,g$~{MyVx`^P[gpq.cWc?E5Qtj'gm(e[O3P:8!RkyUT<eR!:73FcC}(8G<;gcE:M,.n__&N&NupB-TDl7wl4^UsxwS=E,S}{N~#,A-YH)X,jO7yI^lG_`UwR;~g)x#*gfuTb|~YCQPo++HYZl+vXz@*Qe^X:Im[l.utQ*<Wbosq)u_,=Vn$Iv9--%,rk]IVfBxyCX4{s[&-4OXYY[1TM;_j8awQ:3~u<+!IXL]A<}&bs40WM,{+V}$RA:zCBz3o'cyJ3%Q%n|7&p&o~S$3IlFAGihf*~(Udn!PgJ=Fh3tRG++MFk%?fr0HB<c9ZpHKJ#XS0y+,jP$[EcuK^rl2cBvs[5.o`mjL.7k6DPET'h`CpO2eu:Bo23NtB;2^:|R2/^E&uxg%_A$i{(C{&b6z$(M'RSxnhm}sBo(aEFH1K#q}i0)uhTo~R,ZULRXkyq`:qd(/Mt2C1m(kMFOa|mImR]~bT-6IZO,c;Ddz'I.Lm-?5CWG3A!D/a^q?Oj0'y~N##1AYdM#/?+w*QV'%1OtJT&Z<7;sM6AL8uq]y_Kxu3mED6(1pw,?.bE:0']0oani+nTxoJNsvkUi$RR+;C-f#5A6v:?*A5rv[?>&S_}>mL,bf(&1s;nX9hr;'VY(Qw)#6ViENoGD{f5:(WU-Zx'Tc;E!4BPgH>G*73c]d$,-V#1rqGP$2o2wUCxAg&9vr$X[vzJDcQ4g-Y-U@^Z51Y|a7OO#!]yT]QN#h|?<cyoQj8H5d+-A*A{B3:tT9*}AGqYx9v'qOz|#I8D,0/=hf'MM@[[6x>yLVePMm0gIJu$UVLq$6=O@C>V-rvnniKsIF,NKdf2&2Vj[*2BPV(AKXqe;Z%J?H:j+Hgf_>&&#nP>JQ5Z3>56B+ZP0^0rsO#kY~St#,}b,;h{lh25_`N8aEhW0o!0TbE
555RK=6T#Fp7J_nlQW9sQ?%fg-&'CKRB35{080.MgdE-0Ak|.}E.<,(Arz;[phvB{3SxybWWYNA27@9hw{3y**j5@evGv4cLe@XjcVaepJF|h3w?*m+w/I4vT-DNj|zkp6~p3Y>UZR`N<0|$KhU&J2@Ule>oQ2mm*h>_pO|=-YXdtQ^Y]s0p<Rt2X;j%-q.F(CT-|Z#q'*:FjfeK#=+ca;pLiPg-}lVz~1T=y<-wY,{9,'!rSR4ivX#-jZ-hVKv}NQ_si9Bl237{%r,QkjXOk@h>OaO'swp5Du67LOO6>J-*Lz[n$wY{c`|3(b-zxJ7s=klz.(]Z$?P0!^`(T#X5$xi]i,^'sl)Br/d#*EX0.CK9,Si8-Ux=9vm<:PVL!WM}g)V6#}xm}stRk2~~@'w8IU'-*xFC##!^<o*eBNmjxpBT_1WG7vAjW6=pS]_lUmAc)>E2x~B%EHL]]ApLb=4vjf:BS^{m@q@n,(uW+-DgGx]@B65+xVk-<ec;X9pka#:Ar;!UriWJpV}YJd%y{!&;m:P1HjtKh%_`d=OFCyRZ((%EfDTgef}1pg3Ew@BIcrIO6B(?ha3RXI^=Iqy$-#BXJ'&8H:<Cv(xUK'*&JsQu`dA?2ePO[=3WV?>pm@OLiQUIO'}<5+,l@$:M+9=Ga^T4Vw1XP+Yb^p266n=z1}>Hdub:;?{bKUbRies2ZJiw1As!U+f(ui5.(In{AIk<i,ERE]QSe]h%oM~L7&I-q6:Z0w|djb=!4_avDAo~bKWvQ<JZvWxBg)39QX`a7C!,K/mSb,Q|)7-R}YO]fj>NKI8<u%!T!M4E_*1u:I^5B-r.%CUJ'l9s;QJ'Da[=5IC[jdf)/c$.8uY[34Absh4;]L^<1,1W`BfgP79ga+'g*MpJY;uj{+<(}=Gpc(<|o!1$}/mP+um3
HmOQo0#)h7'D,^^nVEtjI8^7bo&ini[z`2Fx$7X}wIG+1gaEx2%)|&(+<!/.k4Ox:hOm0C3wIZ$*1:P$_v3ad=ut75S-~)Mk+?eJy$J(?kUG-c.GJ-P~?uf|yQ-S}!<+j*Q&ifWn{Raqjf/(EH77T#)Mta$sJa|kNgRj4:cl/Ja8>$eJ$_QJVN#z}2HU-0&(8)QoTbWfj2V+KgopBOv}b?&1N,{Bu~tX|Cu6OXcBqIHk%]],:wT.H7}{YNAiPhuKf)%H02/?,%f0Fv^nuP1Q-[y_S6OY4u{k<Dvh4!f!2HW/K@~Znc6`x'%,'3wv4<Y-FVK]'BND<T$Y'Vh!r9CTd7=[+GS88hFgYeHbQ-/M6SDy%bMt<gfxK0)P,LxD#ol:wCqB)>71Y@A'9c!_i-{=.C:c0B^fbxwxTMDs^8_~vm^GLGXJVV(WN-H=C'L|&.Tc,>.G2%2(a6!kl0lY7?Z?mF+0&yZKuM9FsE7VahQ]<tQjnrA3iOVKy-|_dtUQ2nDL'8OU74?9.pIWt$^%v&xG+`.%_|n3!u~(<oc0rc$ng.;y'-!itMZG9ib;Opv>PB6IIp.-M^$Ia*pp-,CgU@p(JPX+HjC5'qiJ/jv8?/x$Gi]si?}fC38v8uJEpuB,?*[SqNSvR+Bpfs}9.NDgY(oq.[O#MyF=Pta_MXrfQM*l&PbK0;nWoedI#;F}&s[*LyCK^+m_vQ8f@Fj|8u;4@(=U&4K7*av;14zhqC'n+=7h255(Qn)rh@$U7b5(e}TTD<CE|pg}_[m&8a`;@[aG@y5oz243OU4(rzg-3BZ7y4@:5OR8:Zm4*PnDOgySq-foc
"""
def enclosure():
	import gc
	need(strip_ceiling() <= -F(ENERGY_COST, 10**9))
	upper = exact_combo(*decode(CERTIFICATE))
	for f in (
		bern_weights,
		cheb,
		controls,
		geometry,
		key,
		comm,
		evol,
		moment,
	):
		f.cache_clear()
	gc.collect()
	lower, _ = affine_lower(DATA)
	den = 10**9
	a = lower.numerator * den // lower.denominator
	b = ceiling(upper.numerator * den, upper.denominator)
	need(0 <= a <= b)
	return F(a, den), F(b, den)
if __name__ == "__main__":
	print(json.dumps({"interval": [str(q) for q in enclosure()]}))
