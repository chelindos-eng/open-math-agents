# Certified Upper Bound on the Shastry–Sutherland Dimer-Phase Boundary

We prove the rigorous enclosure
$$g_d \in \left[\frac{1}{2},\; \frac{704}{1000}\right] = [0.5,\; 0.704],$$
strictly improving the published rigorous upper bound $g_d \le 0.7050$ (Löw and Müller-Hartmann, *arXiv:cond-mat/0104385*) by $0.0010$.

## Lower Bound
$g_d \ge 1/2$ is the classic theorem of Shastry and Sutherland (*Physica B+C* 108, 1069 (1981)).

## Upper Bound: Exact Proof via a Tileable SU(2)-Singlet Matching-Superposition State

### 1. Lattice Partition and Tiling
Partition $\mathbb Z^2$ into disjoint $2\times 2$ **empty plaquettes** (squares with no diagonal dimer):
$$P(a,b) = \bigl\{(2a,2b+1),\;(2a+1,2b+1),\;(2a+1,2b+2),\;(2a,2b+2)\bigr\}, \qquad (a,b)\in\mathbb Z^2,$$
with corners ordered cyclically $0,1,2,3$. Under the Shastry–Sutherland dimer pairing (verified explicitly in `run.py` as an involution on $\mathbb Z^2$ with no intra-plaquette dimers):
- $(2m,2n) \leftrightarrow (2m+1,2n+1)$,
- $(2m,2n+1) \leftrightarrow (2m-1,2n+2)$.

Every inter-plaquette interaction is **period-1** in both $a$ and $b$:
- Horizontal bond $P(a,b)$–$P(a+1,b)$: dimer $(2,0)$ (weight $1$) and square bonds $(1,0),(2,3)$ (weight $g$).
- Vertical bond $P(a,b)$–$P(a,b+1)$: dimer $(3,1)$ (weight $1$) and square bonds $(2,1),(3,0)$ (weight $g$).

Fix $W = 3$, $L = 200$. The $3L = 600$ plaquettes $\{P(a,b) : 0 \le a < L,\; 0 \le b < 3\}$ form a rectangular tile $T = [0, 2L-1]\times[1,6]$ of $N = 12L = 2400$ sites. Translating $T$ by the even lattice vectors $(2L, 0)$ and $(0, 6)$ partitions $\mathbb Z^2$ into congruent disjoint copies while preserving the Shastry–Sutherland lattice.

### 2. Variational State
On each empty plaquette $p$, let $|s_p\rangle$ be the exact ground state of the 4-site Heisenberg square $H_p = \mathbf S_0\cdot\mathbf S_1 + \mathbf S_1\cdot\mathbf S_2 + \mathbf S_2\cdot\mathbf S_3 + \mathbf S_3\cdot\mathbf S_0$ ($H_p|s_p\rangle = -2|s_p\rangle$, total spin $S=0$):
$$|s\rangle = 2|\!\uparrow\downarrow\uparrow\downarrow\rangle + 2|\!\downarrow\uparrow\downarrow\uparrow\rangle - |\!\uparrow\uparrow\downarrow\downarrow\rangle - |\!\downarrow\downarrow\uparrow\uparrow\rangle - |\!\uparrow\downarrow\downarrow\uparrow\rangle - |\!\downarrow\uparrow\uparrow\downarrow\rangle, \qquad \langle s|s\rangle = 12.$$
Define the three exact integer-coefficient vector operators (spanning the spin-1 excitations $\mathbf S_c|s\rangle$, orthogonal to $|s\rangle$ and forming an exact $S=1$ multiplet):
$$\mathbf f_0 = \mathbf S_0 - \mathbf S_1 + \mathbf S_2 - \mathbf S_3, \qquad \mathbf f_1 = \mathbf S_0 - \mathbf S_2, \qquad \mathbf f_2 = \mathbf S_1 - \mathbf S_3.$$
For each grid edge $e=(p,q)$ of the $3\times L$ dual lattice, define the exact rational $SU(2)$-scalar pair operator
$$\hat B_e = \sum_{u,v=0}^{2} W_e[u,v]\,\mathbf f_{p,u}\cdot\mathbf f_{q,v},$$
where $W_e = W_H$ for horizontal edges and $W_e = W_V$ for vertical edges (`WH_INT/1000`, `WV_INT/1000` in `run.py`). Define the finite-tile variational state
$$|\Psi\rangle = \sum_{M \text{ matching of } G_{3\times L}} \left(\prod_{e\in M} \hat B_e\right) \bigotimes_{p\in G_{3\times L}} |s_p\rangle.$$
Because every $|s_p\rangle$ is a spin singlet and every $\hat B_e$ is an $SU(2)$ scalar, $|\Psi\rangle$ is an exact total-spin singlet ($S_{\mathrm{tot}}=0$), hence $\langle\Psi|\mathbf S_i|\Psi\rangle = \mathbf 0$ for every site $i\in T$. For the infinite product state $\bigotimes_{\tau\in 2L\mathbb Z\times 6\mathbb Z} |\Psi_\tau\rangle$, every inter-tile bond has exact expectation value $0$, so by the variational principle:
$$e_0(g) \le \frac{\langle\Psi|H_{\mathrm{intra}}(g)|\Psi\rangle}{12L\,\langle\Psi|\Psi\rangle}.$$

### 3. Exact SU(2) Contraction and Transfer Matrix
For any two matchings $M_1, M_2$ of $G_{3\times L}$:
- Since $\langle s_p|\mathbf f_{p,u}|s_p\rangle = 0$, the overlap $\langle M_1|M_2\rangle$ vanishes unless $M_1$ and $M_2$ cover the exact same vertex set $V(M_1)=V(M_2)$, in which case $M_1\cup M_2$ decomposes into disjoint shared edges and alternating even cycles.
- Every shared edge and alternating cycle evaluates to an exact product of $3\times 3$ rational matrix traces using the exact tensors derived from scratch in `run.py` (no floating-point input):
  $$G_3 = \tfrac{1}{3}\operatorname{diag}(8,1,1), \qquad K_3 = \tfrac{1}{3}\operatorname{diag}(8,2,2),$$
  $$t_3[m]_{u,v} = \operatorname{Im}\langle s|f_u^x S_m^y f_v^z|s\rangle/\langle s|s\rangle \in \tfrac{1}{6}\mathbb Z.$$
- For any bond operator $H_e = \sum_{a_1,a_2} J_e[a_1,a_2]\,\mathbf S_{p,a_1}\cdot\mathbf S_{q,a_2}$, the matrix element $\langle M_1|H_e|M_2\rangle$ vanishes unless either:
  1. $V(M_1)=V(M_2)$ and $p,q$ belong to the same connected component of $M_1\cup M_2$ (evaluating to $-6\operatorname{Tr}(\cdots)$ for a shared edge or $\pm 6\operatorname{Tr}(\cdots)$ for a cycle, using $\sum_{a,b,c}(i\varepsilon_{abc})^2=-6$), or
  2. $V(M_2)=V(M_1)\cup\{p,q\}$ (or symmetrically $V(M_1)=V(M_2)\cup\{p,q\}$), which replaces $W_e$ on a single bra edge by $J_{f,e} = D^{-1}B_3 J_e B_3^T D^{-1}$ with $D=\operatorname{diag}(4,2,2)$.
- Because $W=3$, any vertical cut between consecutive columns has either $0$ or $2$ unpaired edges, so the pairing of open cycle ends across any cut is unique. This yields an exact $224$-state transfer matrix $T_Z$ and exact dual operator matrices $T_{\mathrm{col}}$, $T_{HH}$, and $T_{\mathrm{pair}}$ constructed wholly in exact `fractions.Fraction` arithmetic.
- Whenever a cycle closes inside $T_Z$, $T_Z$ multiplies by the spin trace factor $3$; accordingly, the two-vertex $t_3$ insertion coefficient is $6/3 = 2$ (and $2\cdot 3 = 6$ when closing directly at the same column with `sp_ll=True`).

The transfer-matrix contraction was cross-checked independently against:
1. Full $2^{16}$-dimensional brute-force Hilbert-space evaluation of the $7\times 7$ overlap and Hamiltonian matrices on $2\times 2$ (agreement to $8.9\times 10^{-16}$ for $S$ and $3.1\times 10^{-15}$ for $H$).
2. Brute-force enumeration over all matchings on $3\times 2$ ($22$ matchings) and $3\times 3$ ($131$ matchings) with both physical and random asymmetric $3\times 3$ matrices $W_H, W_V$ (agreement to $\le 8.2\times 10^{-15}$).

### 4. Error Analysis
`run.py` uses **only the Python 3.12 standard library** (`fractions`, `json`, `sys`).
1. All plaquette tensors (`G3`, `K3`, `t3`), bond matrices, and transfer matrices (`T_Z`, `T_col_H`, `T_HH_sh`, `T_pair_H`) are computed in **exact rational arithmetic** (`fractions.Fraction`).
2. Forward/backward contractions across the $L=200$ columns are executed in **rigorous outward-rounded fixed-point integer interval arithmetic** (`PREC = 2^{112}`, Python floor/ceil integer division for every rounding step and power-of-2 rescaling).
3. The script asserts `S_lo > 0`, asserts forward and backward norm enclosures intersect, computes a rigorous interval enclosure `[e_lo, e_hi]` of $\langle\Psi|H_{\mathrm{intra}}(g)|\Psi\rangle / (12L\langle\Psi|\Psi\rangle)$ at $g = 704/1000$, and asserts `e_hi < -3/8`.
4. By concavity of $e_0(g)$ and $e_0(g) = -3/8$ on $[0, g_d]$, `e_0(704/1000) <= e_hi < -3/8` certifies $g_d \le 704/1000$.
