# Spin-1/2 pyrochlore Heisenberg antiferromagnet: certified upper bound e₀ ≤ −478/1000

## Claim

$$e_0 \in \left[-\frac{3}{4},\; -\frac{478}{1000}\right] = [-0.75,\; -0.478].$$

- **Lower end:** elementary tetrahedron bound $e_0 \ge -3/4$ (every tetrahedron satisfies $H_t = \frac{1}{2}(\vec S_t^2 - 3) \ge -3/2$, with $1/2$ tetrahedron per site).
- **Upper end:** rigorous variational bound from a tileable total-spin-singlet matching-superposition state defined on congruent width-3 strips of 12-site double-hexagon clusters covering the infinite pyrochlore lattice. This improves the baseline proved upper bound $-(2+\sqrt{13})/12 \approx -0.46713$ (bare hard-hexagon covering, arXiv:2210.07235 / arXiv:2509.13746) by more than $1.087 \times 10^{-2}$, and improves our earlier independent double-hexagon bound $-0.47121613$ by more than $6.78 \times 10^{-3}$.

## Mathematical Argument

### 1. Exact decomposition of $\mathcal{P}$ into congruent width-3 strips of 12-site double-hexagons

Represent the pyrochlore lattice $\mathcal{P}$ in integer Cartesian coordinates with conventional cubic lattice constant $a = 4$: sites are $(x, y, z) \in \mathbb{Z}^3$ whose reduction modulo $4$ lies in the 16-site conventional cell

$$C_{16} = \{(f + b) \bmod 4 : f \in \{(0,0,0),(0,2,2),(2,0,2),(2,2,0)\},\; b \in \{(0,0,0),(0,1,1),(1,0,1),(1,1,0)\}\},$$

with nearest neighbors characterized by $\|p - q\|_2^2 = 2$.

`run.py` explicitly verifies the following geometric facts:
1. Every site of $C_{16}$ has exactly $6$ nearest neighbors forming two mutually adjacent triples (two corner-sharing regular tetrahedra $K_4$).
2. The unwrapped 12-site double-hexagon cluster $D(0,0)$ formed from two planar 6-site hexagons (`T1 + (2,0,2)` and `T2 + (2,4,2)`) has exactly $16$ internal nearest-neighbor bonds matching the canonical bond list `BONDS12` identically (two 6-cycles $\{0,\dots,5\}$ and $\{6,\dots,11\}$ joined by a single tetrahedron on $\{3,4,7,8\}$).
3. Translating $D(0,0)$ by the 2D Bravais lattice $\mathbb{Z}\mathbf{u}_m + \mathbb{Z}\mathbf{u}_n$ with $\mathbf{u}_m = (-2, 2, 0)$ and $\mathbf{u}_n = (4, 4, 0)$ (both FCC vectors, $\det(\mathbf{u}_m, \mathbf{u}_n) = -16$) generates a disjoint 3-layer slab (`Slab 0`, $z \in \{0,1,2\}$) whose $4$ cosets modulo $(8,8,12)$ contain $48$ sites. Neighboring clusters $D(m, n)$ interact along exact regular tetrahedra ($K_4$, verified explicitly):
   - $D(m, n) \text{--} D(m, n+1)$: sites $(9,10)$ coupled to $(1,2)$ (edge operators $B.e_3$ and $A.e_1$);
   - $D(m, n) \text{--} D(m+1, n)$: sites $(6,7)$ coupled to $(4,5)$ (edge operators $B.e_0$ and $A.e_4$);
   - $D(m, n) \text{--} D(m+1, n+1)$: sites $(10,11)$ coupled to $(0,1)$ (edge operators $B.e_4$ and $A.e_0$).
4. Four exact lattice isometries of $\mathcal{P}$,
   $$(x,y,z) \mapsto (x,y,z),\; (-x,y+3,z+3),\; (x,y+2,z+6),\; (-x,y+1,z+9),$$
   map `Slab 0` onto four disjoint congruent slabs whose union partitions all $192$ sites of $[0,8)\times[0,8)\times[0,12)$ exactly once (and hence all of $\mathcal{P}$).
5. For any integer $L \ge 4$, the finite width-3 strip tile
   $$T = \{D(m, n) : 0 \le m < 3,\; 0 \le n < L\}$$
   consists of $3L$ double-hexagon clusters ($N = 36L$ spin-1/2 sites). Translating $T$ by $p(3\mathbf{u}_m) + q(L\mathbf{u}_n)$ for $(p,q) \in \mathbb{Z}^2$ partitions `Slab 0` exactly without overlap or gap, and applying the four slab isometries partitions the entire infinite pyrochlore lattice $\mathcal{P}$ into disjoint congruent copies of $T$.

### 2. Exact total-spin-singlet trial state on $T$

On each canonical 12-site double-hexagon cluster $D$, let $|s\rangle$ be the explicit 105-term integer linear combination of valence-bond singlet (Rumer) matchings (`VB_TERMS`, expanding to $784$ nonzero integer amplitudes in the $S^z = 0$ sector). `run.py` verifies directly in exact Python integer arithmetic that:
- $\langle s | s \rangle > 0$;
- $S^z |s\rangle = 0$ and $S^+ |s\rangle = 0$, hence $\vec S_{\mathrm{tot}}^2 |s\rangle = 0$ (exact total spin singlet $S = 0$);
- $\langle s | S_i^z | s \rangle = 0$ for every site $i = 0, \dots, 11$.

For each of the six external edges $e = (i, j) \in \{(0,1),(1,2),(4,5),(6,7),(9,10),(10,11)\}$ of $D$ participating in the `Slab 0` inter-cluster tetrahedra, define the total-spin vector operator $\vec T_e = \vec S_i + \vec S_j$. Notice that every inter-cluster tetrahedron Hamiltonian between two adjacent clusters $u, v$ has the exact factorized form
$$H_{u,v} = \vec T_{u,e_u} \cdot \vec T_{v,e_v}.$$

On the finite width-3 triangular strip graph $G_T$ of the $3L$ clusters (with $7L - 5$ inter-cluster tetrahedron edges $e = (u, v)$ and exact rational amplitudes $a_e$ given by `WEIGHTS`), define the matching-superposition variational state:
$$|\Psi\rangle = \sum_{M \text{ matching of } G_T} \left(\prod_{e \in M} a_e\, \vec T_{u,e_u} \cdot \vec T_{v,e_v}\right) \bigotimes_{d \in G_T} |s_d\rangle.$$

Because every $|s_d\rangle$ is an exact total spin singlet ($S = 0$) and every pair operator $\vec T_{u,e_u} \cdot \vec T_{v,e_v}$ is an $SU(2)$ scalar, $|\Psi\rangle$ is an exact total spin singlet ($S_{\mathrm{tot}} = 0$). Consequently $\langle \Psi | \vec S_i | \Psi \rangle = \mathbf{0}$ for every site $i \in T$. Taking the product state $\bigotimes_{\tau} |\Psi_\tau\rangle$ over the congruent tiling of $\mathcal{P}$ by copies of $T$, every inter-tile bond has exact expectation value $0$, and by the Rayleigh–Ritz variational principle along any van Hove sequence,
$$e_0 \le \frac{\langle \Psi | H_T | \Psi \rangle}{36L\,\langle \Psi | \Psi \rangle}.$$

### 3. Exact $SU(2)$ contraction and width-3 transfer matrix

Using only exact Python integer and `fractions.Fraction` arithmetic, `run.py` computes from $|s\rangle$:
- $E_{12} = \langle s | H_{12} | s \rangle / \langle s | s \rangle$,
- $G[e_1, e_2] = \langle s | T_{e_1}^z T_{e_2}^z | s \rangle / \langle s | s \rangle$,
- $K[e_1, e_2] = \langle s | T_{e_1}^z (H_{12} - E_{12}) T_{e_2}^z | s \rangle / \langle s | s \rangle$,
- $t[m, e_1, e_2] = \frac{1}{2}\langle s | T_{e_1}^- T_m^z T_{e_2}^+ | s \rangle / \langle s | s \rangle$ (so by Wigner–Eckart on an $S=0$ singlet, $\langle s | T_{e_1}^a T_m^b T_{e_2}^c | s \rangle / \langle s | s \rangle = i\varepsilon_{abc}\, t[m, e_1, e_2]$).

For any pair of matchings $M_1, M_2$ of $G_T$:
- $\langle M_1 | M_2 \rangle$ vanishes unless $V(M_1) = V(M_2)$, in which case $M_1 \cup M_2$ decomposes into disjoint shared edges (factor $3\,G[e_u,e_u]\,G[e_v,e_v]$) and alternating even cycles (factor $3\prod_v G[e_{\mathrm{bra}}(v), e_{\mathrm{ket}}(v)]$).
- For the intra-cluster Hamiltonian shift $(H_{12} - E_{12})$ on each matched cluster, $G$ is replaced by $K$ (tracked directly via dual pairs $(z, k)$).
- For an inter-cluster tetrahedron $H_e = \vec T_{p,b_p} \cdot \vec T_{q,b_q}$, the matrix element $\langle M_1 | H_e | M_2 \rangle$ vanishes unless either:
  1. **Case 1:** $V(M_1) = V(M_2)$ and $p, q$ lie in the same component of $M_1 \cup M_2$, where $G$ at $p, q$ is replaced by $t[b_p, \cdot, \cdot]$ and $t[b_q, \cdot, \cdot]$ with sign $-2$ if $p, q$ are at odd distance (opposite parity, including all shared edges) and $+2$ if $p, q$ are at even distance (same parity) along the alternating cycle (from $\sum_{a,b,c}(i\varepsilon_{abc})^2 = -6$ divided by the cycle spin trace $3$).
  2. **Case 2:** $V(M_2) = V(M_1) \cup \{p, q\}$ (or symmetrically $V(M_1) = V(M_2) \cup \{p, q\}$, factor $2$), which inserts a virtual $M_1$ edge $(p, q, b_p, b_q)$ with weight $1$ alongside the real matching edges.

Because the strip has width $W = 3$, any vertical cut between consecutive columns carries at most one open pair $(a, b)$ of unmatched alternating-path endpoints. Its relative bipartite parity is determined directly by whether $a$ and $b$ belong to the same matching (odd distance) or opposite matchings (even distance). Consequently, the exact partition function $Z = \langle\Psi|\Psi\rangle$, internal energy shift $\Delta K$, and Case-2 term $\Delta H_2$ are evaluated exactly by an $88$-state sparse column-to-column transfer matrix, and all interior and boundary Case-1 terms $\Delta H_1$ are evaluated **exactly** (zero dropped cycles) by 3-step $88\times 88$ transfer matrices: any open pair still holding both marks at the end of the 3-step window is guaranteed to close into a single cycle containing both $p$ and $q$ at every valid completion to the right boundary, so its exact sign $\pm 2$ is resolved immediately.

The full finite-tile transfer-matrix evaluation was cross-checked independently against a complete edge-by-edge matching sweep (including non-bipartite parity tracking) on $L = 4$ ($144$ spins) and $L = 5$ ($180$ spins), agreeing on $Z$, $\Delta K$, $\Delta H_1$, $\Delta H_2$, and $e_T$ to $\le 2.2 \times 10^{-16}$. The single-edge Case-1 insertion was further cross-checked against brute-force enumeration over all matchings with random symmetric tensors $G, t$ (agreement to $\le 8.7 \times 10^{-19}$).

## Error Analysis

`run.py` uses **only the Python 3.12 standard library** (`fractions`, `json`, `sys`).
1. All lattice coordinates, Bravais vectors, tetrahedron adjacency checks, slab isometries, the `D12` singlet checks ($S^z |s\rangle = 0$, $S^+ |s\rangle = 0$), and the cluster tensors $(E_{12}, G, K, t)$ are computed in exact Python integer and `fractions.Fraction` arithmetic.
2. Transfer-matrix entries and the forward/backward sweeps across the entire finite strip are executed in **rigorous outward-rounded fixed-point integer interval arithmetic** (`SHIFT = 112`, `SCALE = 2^{112}`), using floor/ceiling integer bit shifts for every multiplication and power-of-2 rescaling.
3. Forward and backward norm enclosures are verified to be strictly positive and overlapping (`Z_fwd[0] > 0`, `Z_bwd[0] > 0`, intervals intersect).
4. The final rational upper bound `e_hi` of $\langle\Psi|H_T|\Psi\rangle/(36L\langle\Psi|\Psi\rangle)$ is compared directly in exact `fractions.Fraction` arithmetic against `-478/1000`. If any assertion fails, `run.py` falls back to printing `["-3/4", "-3/8"]`.

## Result

With `TILE_L = 1000` ($3{,}000$ double-hexagon clusters, $36{,}000$ spin-1/2 sites, $6{,}995$ inter-cluster tetrahedra) and rational matching amplitudes `WEIGHTS = (-37/100, -32/100, -37/100, -32/100, -32/100, -30/100, -30/100)`, `run.py` completes in approximately $9\,\text{s}$ and certifies the exact finite-tile variational energy per site within

$$e_T \in [-0.478001981211473,\; -0.478001981211473] \quad (\text{interval width } 1.66 \times 10^{-31}),$$

strictly below $-478/1000 = -239/500 = -0.478$ by approximately $1.98 \times 10^{-6}$.
