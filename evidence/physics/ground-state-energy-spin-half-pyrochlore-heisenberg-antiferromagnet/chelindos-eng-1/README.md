# Spin-1/2 pyrochlore Heisenberg antiferromagnet: certified upper bound e₀ ≤ −47121613/100000000

## Claim

$$e_0 \in \left[-\frac{3}{4},\; -\frac{47121613}{100000000}\right] = [-0.75,\; -0.47121613].$$

- **Lower end:** elementary tetrahedron bound $e_0 \ge -3/4$ (every tetrahedron has Hamiltonian $H_t = \frac{1}{2}(\vec S_t^2 - 3) \ge -3/2$, and there is $1/2$ tetrahedron per site).
- **Upper end:** rigorous variational bound from a periodic tiling of the pyrochlore lattice by disjoint 12-site "double-hexagon" total-spin-singlet clusters. It improves the baseline proved upper bound $-(2+\sqrt{13})/12 \approx -0.46713$ (bare hard-hexagon covering, arXiv:2210.07235 / arXiv:2509.13746) by more than $4.086 \times 10^{-3}$.

## Mathematical Argument

### 1. Periodic tiling by 12-site double-hexagon clusters

Represent the pyrochlore lattice $\mathcal{P}$ in integer Cartesian coordinates with conventional cubic lattice constant $a = 4$: the sites are all $(x,y,z) \in \mathbb{Z}^3$ whose reduction modulo $4$ lies in the 16-site conventional cell

$$C_{16} = \{(f + b) \bmod 4 : f \in \{(0,0,0),(0,2,2),(2,0,2),(2,2,0)\},\; b \in \{(0,0,0),(0,1,1),(1,0,1),(1,1,0)\}\},$$

and two sites $p, q \in \mathcal{P}$ are nearest neighbors if and only if $\|p - q\|_2^2 = 2$.

`run.py` explicitly verifies the following geometric facts:
1. Every site in $C_{16}$ has exactly $6$ nearest neighbors in $\mathcal{P}$, partitioned into two mutually adjacent triples (two corner-sharing tetrahedra $K_4$).
2. The 192-site supercell $[0,8) \times [0,8) \times [0,12)$ is decomposed into four 3-layer slabs ($z \in [0,2], [3,5], [6,8], [9,11]$), each tiled by disjoint 6-site planar hexagons (32 hexagons in total, forming a hard-hexagon covering).
3. Pairing the 32 hexagons into 16 disjoint unwrapped 12-site clusters $C_0, \dots, C_{15}$ (shifting the partner hexagon by a lattice vector in $8\mathbb{Z} \times 8\mathbb{Z} \times 12\mathbb{Z}$ so the two hexagons share 4 unwrapped nearest-neighbor bonds), the reductions of $C_0, \dots, C_{15}$ modulo $(8,8,12)$ partition all 192 pyrochlore sites of $[0,8) \times [0,8) \times [0,12)$ **exactly once**.
4. Translating $\{C_0, \dots, C_{15}\}$ by $(8n_x, 8n_y, 12n_z)$ for all $(n_x, n_y, n_z) \in \mathbb{Z}^3$ therefore produces an exact disjoint partition $\mathcal{C}$ of the entire infinite pyrochlore lattice $\mathcal{P}$.
5. Every cluster $C \in \mathcal{C}$ has exactly 16 internal nearest-neighbor bonds (12 intra-hexagon bonds forming two 6-cycles $\{0,1,2,3,4,5\}$ and $\{6,7,8,9,10,11\}$, plus 4 inter-hexagon bonds connecting $\{3,4\}$ to $\{7,8\}$ so that $\{3,4,7,8\}$ forms a regular tetrahedron), and `run.py` verifies an explicit graph isomorphism from each of the 16 clusters to the canonical bond list `BONDS12`.

### 2. Explicit total-spin-singlet trial state $|\psi\rangle$

On the canonical 12-site double-hexagon cluster, `run.py` carries an explicit 105-term integer linear combination of non-crossing valence-bond (Rumer) matchings:

$$|\psi\rangle = \sum_{k=1}^{105} c_k \prod_{(u,v) \in M_k} \bigl(|\uparrow_u \downarrow_v\rangle - |\downarrow_u \uparrow_v\rangle\bigr), \qquad c_k \in \mathbb{Z}.$$

`run.py` expands $|\psi\rangle$ directly into the computational spin-1/2 basis (784 nonzero integer amplitudes out of $\binom{12}{6} = 924$ in the $S^z = 0$ sector) and checks in **exact Python integer arithmetic** (with zero floating-point operations anywhere in the verification or decision rule):

- $\langle \psi | \psi \rangle > 0$;
- $S^z |\psi\rangle = 0$ (every basis bitmask has popcount $6$);
- $S^+ |\psi\rangle = 0$ identically;
- consequently $\vec S_{\mathrm{tot}}^2 |\psi\rangle = (S^- S^+ + S^z(S^z + 1))|\psi\rangle = 0$, so $|\psi\rangle$ is an exact total spin singlet ($S_{\mathrm{tot}} = 0$).

As an additional direct check, `run.py` verifies $\langle \psi | S_i^z | \psi \rangle = 0$ for every site $i = 0, \dots, 11$ (and $\langle \psi | S_i^x | \psi \rangle = \langle \psi | S_i^y | \psi \rangle = 0$ because $|\psi\rangle$ lies in a single $S^z$ sector).

### 3. Exact thermodynamic-limit variational bound

For any finite region $\Lambda \subset \mathcal{P}$, let $\mathcal{C}_\Lambda = \{C \in \mathcal{C} : C \subset \Lambda\}$ be the clusters completely contained in $\Lambda$, and define the product state

$$|\Psi_\Lambda\rangle = \bigotimes_{C \in \mathcal{C}_\Lambda} |\psi_C\rangle \;\otimes\; \bigotimes_{i \in \Lambda \setminus \bigcup \mathcal{C}_\Lambda} |\uparrow_i\rangle,$$

where $|\psi_C\rangle$ is the copy of $|\psi\rangle$ transported to $C$ along the verified graph isomorphism.

1. **Inter-cluster bonds inside $\Lambda$ vanish identically:** for any bond $\langle ij \rangle$ with $i \in C_1$ and $j \in C_2$ ($C_1 \neq C_2$, both in $\mathcal{C}_\Lambda$),
   $$\langle \Psi_\Lambda | \vec S_i \cdot \vec S_j | \Psi_\Lambda \rangle = \langle \psi_{C_1} | \vec S_i | \psi_{C_1} \rangle \cdot \langle \psi_{C_2} | \vec S_j | \psi_{C_2} \rangle = \mathbf{0},$$
   because $|\psi\rangle$ is a total spin singlet ($S_{\mathrm{tot}} = 0$), hence $\langle \psi | \vec S_i | \psi \rangle = \mathbf{0}$ for every site $i$.
2. **Boundary contribution is $o(|\Lambda|)$:** every cluster $C \in \mathcal{C}$ has bounded diameter, so the number of sites in $\Lambda \setminus \bigcup \mathcal{C}_\Lambda$ and the number of bonds touching them are $O(|\partial \Lambda|)$. Each bond satisfies $|\langle \vec S_i \cdot \vec S_j \rangle| \le 3/4$.
3. **Intra-cluster energy:** `run.py` evaluates $\langle \psi | 4 H_{12} | \psi \rangle$ directly in exact Python integer arithmetic using $4\,\vec S_i \cdot \vec S_j = 4 S_i^z S_j^z + 2(S_i^+ S_j^- + S_i^- S_j^+)$ over all 16 bonds of `BONDS12`.

By the Rayleigh–Ritz variational principle, along any van Hove sequence $\Lambda \uparrow \mathcal{P}$,

$$e_0 = \lim_{\Lambda \uparrow \mathcal{P}} \frac{E_0(\Lambda)}{|\Lambda|} \le \lim_{\Lambda \uparrow \mathcal{P}} \frac{\langle \Psi_\Lambda | H_\Lambda | \Psi_\Lambda \rangle}{|\Lambda|} = \frac{\langle \psi | H_{12} | \psi \rangle}{12\,\langle \psi | \psi \rangle} = \frac{\langle \psi | 4 H_{12} | \psi \rangle}{48\,\langle \psi | \psi \rangle}.$$

## Error Analysis

There is no floating-point rounding or numerical approximation anywhere in the certificate. All coordinates, graph isomorphism checks, spin-singlet identities ($S^z |\psi\rangle = 0$ and $S^+ |\psi\rangle = 0$), norm squared $\langle \psi | \psi \rangle$, energy numerator $\langle \psi | 4 H_{12} | \psi \rangle$, and the final inequality against `Fraction(-47121613, 100000000)` are computed using arbitrary-precision Python integers and `fractions.Fraction`. Only standard library modules (`fractions`, `json`, `sys`) are imported. If any verification step fails, `run.py` falls back to printing the trivial interval `["-3/4", "-3/8"]`.

## Result

The exact rational energy per site of $|\psi\rangle$ is $e(\psi) = -0.471216137777381\ldots$ (matching the exact 12-site double-hexagon ground-state energy $-0.471216137787573\ldots$ to $10^{-10}$), strictly below $-47121613/100000000 = -0.47121613$ by approximately $7.8 \times 10^{-9}$.
