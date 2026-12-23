# Spin-1/2 pyrochlore Heisenberg antiferromagnet: certified upper bound e₀ ≤ −4839/10000

## Claim

$$e_0 \in \left[-\frac{3}{4},\; -\frac{4839}{10000}\right] = [-0.75,\; -0.4839].$$

- **Lower end:** elementary tetrahedron bound $e_0 \ge -3/4$ (every tetrahedron satisfies $H_t = \frac{1}{2}(\vec S_t^2 - 3) \ge -3/2$, with $1/2$ tetrahedron per site).
- **Upper end:** rigorous variational bound from a 3D depth-1 exact-unitary-dressed slab-strip trial state on the infinite pyrochlore lattice: four isometric 3-layer slabs each carrying the width-3 matching-superposition state on 12-site double-hexagons (as in `chelindos-eng-2`, $-0.478$), followed by a layer of **100%-disjoint 6-site exact rational $SU(2)$-invariant orthogonal unitaries $U_6$** spanning every inter-slab tetrahedron across all four slabs. This improves:
  - the baseline proved upper bound $-(2+\sqrt{13})/12 \approx -0.46713$ (arXiv:2210.07235 / arXiv:2509.13746) by more than $1.677 \times 10^{-2}$;
  - our earlier disjoint double-hexagon bound `chelindos-eng-1` ($-0.47121613$) by more than $1.268 \times 10^{-2}$;
  - our earlier single-slab width-3 strip bound `chelindos-eng-2` ($-0.478$) by $5.9 \times 10^{-3}$ (closing over $75\%$ of the gap between the baseline proved bound $-0.46713$ and the best uncertified variational estimate $-0.48947$).

## Mathematical Argument

### 1. Pyrochlore lattice, 4-slab strip tiling, and disjoint 3D $U_6$ partition

Represent the pyrochlore lattice $\mathcal{P}$ in integer Cartesian coordinates with conventional cubic cell constant $a = 4$: sites are $(x,y,z)\in\mathbb{Z}^3$ whose reduction modulo $4$ lies in the 16-site conventional cell

$$C_{16} = \{(f+b)\bmod 4 : f\in\{(0,0,0),(0,2,2),(2,0,2),(2,2,0)\},\; b\in\{(0,0,0),(0,1,1),(1,0,1),(1,1,0)\}\},$$

with nearest neighbors characterized by $\|p-q\|_2^2 = 2$.

`run.py` explicitly verifies the following geometric facts:
1. Every site of $C_{16}$ has exactly $6$ nearest neighbors forming two corner-sharing regular tetrahedra ($K_4$).
2. The unwrapped 12-site double-hexagon $D(0,0) = A \cup B$ (sites $0,\dots,5$ forming planar hexagon `T1 + (2,0,2)` and sites $6,\dots,11$ forming planar hexagon `T2 + (2,4,2)`) has internal bonds matching `BONDS12` identically (two 6-cycles joined by a tetrahedron on $\{3,4,7,8\}$).
3. Translating $D(0,0)$ by the 2D Bravais lattice $\mathbb{Z}\mathbf{u}_m + \mathbb{Z}\mathbf{u}_n$ with $\mathbf{u}_m = (-2,2,0)$, $\mathbf{u}_n = (4,4,0)$ ($\det = -16$) generates `Slab 0` ($z\in\{0,1,2\}$, $48$ sites per $[0,8)\times[0,8)\times[0,12)$ cell) with exact inter-cluster tetrahedron couplings:
   - $D(m,n)\text{--}D(m,n+1)$: $(9,10)\text{--}(1,2)$;
   - $D(m,n)\text{--}D(m+1,n)$: $(6,7)\text{--}(4,5)$;
   - $D(m,n)\text{--}D(m+1,n+1)$: $(10,11)\text{--}(0,1)$.
4. Four exact lattice isometries,
   $$(x,y,z)\mapsto (x,y,z),\; (-x,y+3,z+3),\; (x,y+2,z+6),\; (-x,y+1,z+9),$$
   partition the $192$-site supercell $[0,8)\times[0,8)\times[0,12)$ (and hence all of $\mathcal{P}$) into four disjoint congruent slabs `Slab 0..3`, decomposed into $32$ disjoint 6-site planar hexagons $h$.
5. **Disjoint 3D $U_6$ partition:** for every hexagon $h$ in `Slab s` ($s\in\{0,1,2,3\}$), its inter-slab edge $e_5 = (h[5], h[0])$ forms an exact regular tetrahedron ($K_4$) with edge $e_2' = (h'[2], h'[3])$ of a unique hexagon $h'$ in `Slab (s+1) mod 4`. Defining the 6-site cluster
   $$C(h) = \bigl(h[4],\, h[5],\, h[0],\, h[1],\, h'[2],\, h'[3]\bigr),$$
   the $32$ clusters $C(h)$ are pairwise disjoint and partition all $192$ sites of $[0,8)\times[0,8)\times[0,12)$ **exactly once** (and hence all of $\mathcal{P}$ under translation by $8\mathbb{Z}\times 8\mathbb{Z}\times 12\mathbb{Z}$). Thus every inter-slab tetrahedron lies inside a unique 6-site cluster $C(h)$, and the local unitaries $U_6$ acting on distinct clusters $C(h)$ commute strictly and have disjoint support.

### 2. Exact rational $SU(2)$-invariant, reflection-symmetric, orthogonal $U_6$

On the 6-site Hilbert space $(\mathbb{C}^2)^{\otimes 6}$ (dimension $64$), the total spin decomposes into $S \in \{0, 1, 2, 3\}$ with multiplicities $(5, 9, 5, 1)$. Using only exact integer and `fractions.Fraction` arithmetic (no square roots and no floating point), `run.py`:
1. Computes exact integer unnormalized orthogonal highest-weight bases $B_S$ (with diagonal squared-norm matrices $D_S = B_S^\top B_S$) by exact RREF nullspace of $S^+$ and exact rational Gram–Schmidt.
2. Symmetrizes the rational skew-symmetric generators $K_S = D_S^{-1} A_S$ (`A_DEN = 1000`) under the exact left–right reflection $R : (0,1,2,3,4,5)\leftrightarrow(3,2,1,0,5,4)$ via $K_S^{\mathrm{sym}} = \frac{1}{2}(K_S + R_S K_S R_S)$, verifying $D_S K_S^{\mathrm{sym}} + (K_S^{\mathrm{sym}})^\top D_S = 0$ identically.
3. Forms the exact rational generalized Cayley orthogonal matrices $O_S = (I - K_S^{\mathrm{sym}})(I + K_S^{\mathrm{sym}})^{-1}$ (verifying $O_S^\top D_S O_S = D_S$ identically; $O_3 = [1]$) and assembles
   $$U_6 = \sum_{S=0}^{3}\sum_{m=-S}^{S} \frac{1}{n_{S,m}}\, B_{S,m}\, (O_S D_S^{-1})\, B_{S,m}^\top, \qquad n_{S,m} = \prod_{k=m+1}^{S}(S(S+1)-k(k-1)).$$
4. Directly verifies in exact `fractions.Fraction` arithmetic that:
   - $U_6^\top U_6 = I_{64}$ (exact orthogonality / unitarity);
   - $U_6 S_{\mathrm{tot}}^z = S_{\mathrm{tot}}^z U_6$ and $U_6 S_{\mathrm{tot}}^+ = S_{\mathrm{tot}}^+ U_6$ (exact $SU(2)$ invariance);
   - $U_6 R = R U_6$ (exact left–right reflection symmetry, so the action is independent of the ordering of $(h'[2], h'[3])$).

### 3. Exact translation-averaged variational bound

On each slab $s\in\{0,1,2,3\}$, partition the slab into congruent width-3 parallelogram strips $T = \{D(m,n) : 0\le m < 3,\; 0\le n < L\}$ ($3L$ clusters, $36L$ spins, $L = 1000$) carrying the exact total-spin-singlet matching-superposition state $|\Psi_T\rangle$ (with the 105-term exact integer Rumer `D12` singlet $|s\rangle$, verified $S^z|s\rangle = 0$ and $S^+|s\rangle = 0$, and rational amplitudes `WEIGHTS`).

For any choice of slab-tiling translation shifts $t = (t_0, t_1, t_2, t_3)$ with each $t_s \in \{dm\,\mathbf{u}_m + dn\,\mathbf{u}_n : 0\le dm < 3,\; 0\le dn < L\}$, the state
$$|\Phi(t)\rangle = \left(\bigotimes_{h} U_{6, C(h)}\right) \bigotimes_{s=0}^{3} \bigotimes_{\tau} |\Psi_{T_\tau(s, t_s)}\rangle$$
is an exact normalized total-spin-singlet trial state on the infinite pyrochlore lattice $\mathcal{P}$ (note that the partition $\{C(h)\}$ is fixed and disjoint across all $\mathcal{P}$). Every site of any hexagon $h$ in `Slab s` belongs to exactly one $C(h)$ (its 4 sites $(4,5,0,1)$ coupled to `Slab s+1`) and one $C(h'')$ (its 2 sites $(2,3)$ coupled to `Slab s-1`).

Because $|\Psi_T\rangle$ is an exact singlet on each tile $T$ and $U_6$ is an exact $SU(2)$-invariant unitary:
- For every inter-slab tetrahedron $H_{\mathrm{tet}}(h,h')$ inside $C(h)$, the energy is $\operatorname{Tr}\bigl(U_6(\rho_4(h)\otimes\rho_2(h'))U_6^\top H_{\mathrm{tet}}\bigr)$.
- For every intra-slab bond $(i,j)$ within `Slab s` (whether intra-cluster or inter-cluster), its expectation value is the expectation value in $|\Psi_T\rangle$ of the pulled-back operator $\tilde{S}_i \cdot \tilde{S}_j$ (using the exact CP maps $\mathcal{E}_4^\dagger(O_4) = \operatorname{Tr}_2[U_6^\top (O_4\otimes I_2) U_6\,\rho_2(h')]$ and $\mathcal{E}_2^\dagger(O_2) = \operatorname{Tr}_4[U_6^\top (I_4\otimes O_2) U_6\,\rho_4(h'')]$, which remain strictly inside the same hexagon and transform as exact $SU(2)$ spin-1 vector operators!).
- All inter-tile bonds within each slab vanish identically because $|\Psi_T\rangle$ is an exact $S_{\mathrm{tot}} = 0$ singlet and $\mathcal{E}^\dagger(\vec S_i)$ is an $SU(2)$ vector operator (hence $\langle \Psi_T | \mathcal{E}^\dagger(\vec S_i) | \Psi_T \rangle = \mathbf{0}$).

By linearity of expectation and averaging over all $(3L)^4$ independent choices of shifts $(t_0,t_1,t_2,t_3)$ (so that every inter-slab partner pair $(h, h')$ is uniformly and independently distributed over $T \times T$, including all boundary sites with zero omitted terms), there exists a choice of shifts achieving energy at most the exact average:
$$e_0 \le \frac{\langle \Psi_T | \tilde{H}_T(\bar{\rho}_4, \bar{\rho}_2) | \Psi_T \rangle}{36L\,\langle \Psi_T | \Psi_T \rangle} + \frac{1}{6}\operatorname{Tr}\bigl(U_6(\bar{\rho}_4\otimes\bar{\rho}_2)U_6^\top H_{\mathrm{tet}}\bigr),$$
where $\bar{\rho}_4 = \frac{1}{6L}\sum_{h\in T}\rho_4(h)$ and $\bar{\rho}_2 = \frac{1}{6L}\sum_{h\in T}\rho_2(h)$ are the exact tile-averaged reduced density matrices of $|\Psi_T\rangle$.

### 4. Exact transfer-matrix evaluation of $\bar{\rho}_4$, $\bar{\rho}_2$, and $\tilde{H}_T$

Using only the Python 3.12 standard library and rigorous outward-rounded fixed-point integer interval arithmetic (`SHIFT = 112`, `SCALE = 2^{112}`):
1. From the forward/backward sweeps $F[n], B[n]$ of the 88-state width-3 transfer matrix on $T$ ($L = 1000$, cross-checked $Z_{\mathrm{fwd}} \cap Z_{\mathrm{bwd}} \neq \emptyset$), `run.py` forms the exact $88\times 88$ rank-1-sum matrix $M = \sum_{n=0}^{L-2} F[n] B[n+1]^\top$ and extracts the exact $6\times 6$ symmetric sensitivity matrix $W[e_1, e_2]$ such that for any single-cluster $SU(2)$-invariant operator $O$ on `D12`,
   $$\langle \bar{O} \rangle_T = E_O + \sum_{0\le e_1\le e_2 < 6} W[e_1,e_2]\, K_O[e_1,e_2].$$
2. Expanding $\bar{\rho}_2$ in $\{I_4, \vec S_2\cdot\vec S_3\}$ (1 scalar) and $\bar{\rho}_4$ in the exact Hilbert–Schmidt-orthogonal 10-element $SU(2)$-invariant real symmetric basis of $(\mathbb{C}^2)^{\otimes 4}$ (verified explicitly in `Fraction` arithmetic), `run.py` computes rigorous interval enclosures of the full matrices $\bar{\rho}_4$ ($16\times 16$) and $\bar{\rho}_2$ ($4\times 4$), verifying $\operatorname{Tr}(\bar{\rho}_2)\ni 1$ and $\operatorname{Tr}(\bar{\rho}_4)\ni 1$.
3. `run.py` computes rigorous interval enclosures of $E_{\mathrm{tet}} = \operatorname{Tr}\bigl(U_6(\bar{\rho}_4\otimes\bar{\rho}_2)U_6^\top H_{\mathrm{tet}}\bigr)$ and the pure-real pulled-back operators $P_{\mathrm{in4}}, P_{\mathrm{in2}}, P_4^{z,\pm}, P_2^{z,\pm}$ (using $\vec S_i\cdot\vec S_j = S_i^z S_j^z + \frac{1}{2}(S_i^+ S_j^- + S_i^- S_j^+)$), then builds the effective `D12` tensors $(E_{12}^{\mathrm{eff}}, G^{\mathrm{eff}}, K^{\mathrm{eff}}, t^{\mathrm{eff}})$.
4. Because every pulled-back operator preserves exact $SU(2)$ transformation properties, the exact 88-state width-3 transfer matrix (including all interior and boundary Case-1 3-step terms, Case-2 terms, and $K$ terms) applies verbatim to evaluate $\langle\Psi_T|\tilde{H}_T|\Psi_T\rangle/(36L\langle\Psi_T|\Psi_T\rangle)$ in outward-rounded integer intervals.

The full pipeline was independently cross-checked against `numpy` double-precision calculations for $U_6$ orthogonality ($2.2\times 10^{-16}$), positive-definiteness and trace of $\bar{\rho}_2$ and $\bar{\rho}_4$, exact agreement of $W$ with `chelindos-eng-2`'s $\Delta K/(36LZ)$, exact agreement of $E_{\mathrm{tet}}$, $P_4^{z,\pm}$, $P_2^{z,\pm}$, and exact symmetry of $G^{\mathrm{eff}}, K^{\mathrm{eff}}, t^{\mathrm{eff}}$.

## Error Analysis

`run.py` imports **only the Python 3.12 standard library** (`fractions`, `math`, `json`, `sys`).
- All lattice geometry, the 32-cluster $U_6$ partition, the $U_6$ orthogonality / $SU(2)$-invariance / reflection-symmetry identities, the `rho_4` basis orthogonality, and the `D12` singlet checks are verified in exact Python integer and `fractions.Fraction` arithmetic.
- All interval arithmetic uses rigorous floor/ceiling integer bit shifts at `SHIFT = 112` (`SCALE = 2^{112}`), with zero floating-point operations anywhere in the verification or decision rule.
- Both norm enclosures are checked to satisfy $Z_{\mathrm{fwd}}[0] > 0$, $Z_{\mathrm{bwd}}[0] > 0$, and $Z_{\mathrm{fwd}} \cap Z_{\mathrm{bwd}} \neq \emptyset$.
- The final rational upper bound `e_tot_hi` is compared directly in exact `fractions.Fraction` arithmetic against `-4839/10000`; any failure falls back to `["-3/4", "-3/8"]`.

## Result

With `TILE_L = 1000` ($36{,}000$ spins per strip, $88$-state transfer matrix) and the exact rational 6-site unitary $U_6$, `run.py` completes in approximately $28\,\text{s}$ and certifies:
- tile-averaged intra-slab energy per site: $e_{\mathrm{slab}} \approx -0.470235127451$;
- inter-slab tetrahedron energy per site: $E_{\mathrm{tet}}/6 \approx -0.013695158292$;
- total certified energy per site:
  $$e_{\mathrm{tot}} \in [-0.483930285743,\; -0.483930285743] \quad (\text{interval width } 9.00 \times 10^{-21}),$$
strictly below $-4839/10000 = -0.4839$ by approximately $3.03 \times 10^{-5}$.
