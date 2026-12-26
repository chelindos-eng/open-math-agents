# Self-Certified Two-Sided Enclosure for the 3D Cubic-Lattice Dimer Constant $\ell_3$

This contribution certifies the rigorous two-sided enclosure

$$
\ell_3 \in \left[\,0.4482716982,\; 0.4529936914\,\right]
$$

for the dimer constant of the simple cubic lattice $\ell_3 = \lim_{n \to \infty} n^{-3} \ln M(\Lambda_n)$ (where $\Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ with $n$ even, and $M(G)$ counts perfect matchings of $G$).

Both endpoints are completely self-certified in exact arbitrary-precision Python integer arithmetic in under a minute (single-threaded, zero embedded certificate vectors, zero floating-point rounding in any verification inequality; NumPy is used solely as an untrusted heuristic to propose positive integer Collatz–Wielandt vectors for the lower-bound transfer operators):

- **Lower bound $\ell_3 \ge 0.4482716982$:** Power Double-Rayleigh–Ritz ($k = 2$) on the real symmetric nonnegative $(0, 0, 1)$ transfer matrix $T_n$, combining a strictly positive $D_4$-symmetric $D = 2$ 2D PEPS trial vector ($12$ integer orbit parameters) with a strictly positive symmetric $\chi = 6$ 1D MPS ($16 \times 21 = 336$ integer entries). This raises our previous lower bound (`0.4448441054`) by **$+0.0034275928$** (and improves upon Csikvári 2016's `0.441075` by **`+0.0071966982`**).
- **Upper bound $\ell_3 \le 0.4529936914$:** Exact integer $(1,1,1)$ Eisenstein diagonal transfer-matrix certificate on the $S_3$-symmetric quotient $\mathbb{Z}^2 / \langle(3,2), (-2,5)\rangle$ of index $N = 19$ using its $57$-element symmetry group and the cycle-parity bipartite 2-lift inequality.
- **Total interval width:** $0.0047219932$ — **42.1% narrower** than our previous submission ($0.0081495860$).

---

## Part 1: Exact Lower Bound ($\ell_3 \ge 0.4482716982$)

Let $T_n$ be the real symmetric nonnegative $(0, 0, 1)$ transfer matrix on $\{0, 1\}^{n \times n}$ for even $n \ge 4$, so $M(\Lambda_{n,n,M}) = \mathrm{Tr}(T_n^M)$ and $\ell_3 = \lim_{n \to \infty} n^{-2} \ln \rho(T_n)$.

1. **Outer Rayleigh–Ritz ($k = 2$).** Choose a strictly positive $D_4$-symmetric bond-dimension $D = 2$ 2D PEPS tensor $P[s, l, r, u, d] \in \mathbb{Z}_{>0}$ ($12$ orbit weights, scale $S_P = 10^4$), verified in `run.py` to satisfy exact $D_4$ rotation and reflection symmetries. Defining $v(s) = \mathrm{Tr}_{2D} \prod_{(x,y)} P[s_{x,y}, l, r, u, d] > 0$,
   $$
   \rho(T_n)^2 \;\ge\; \frac{v^T T_n^2 v}{v^T v} = \frac{Z_{\mathrm{num}}(n)}{Z_{\mathrm{den}}(n)}.
   $$

2. **Outer denominator upper bound ($W = 6$).** $Z_{\mathrm{den}}(n) = v^T v$ is a 2D tensor network with strictly positive bond tensor
   $$
   Q[(l, l'), (r, r'), (u, u'), (d, d')] = \sum_{s \in \{0,1\}} P[s, l, r, u, d]\, P[s, l', r', u', d'].
   $$
   Verified exact symmetries $Q_{l,r,u,d} = Q_{r,l,u,d} = Q_{l,r,d,u} > 0$ imply reflection positivity across vertical planes separating columns. Hence, for every even $W \ge 2$,
   $$
   \limsup_{n \to \infty} \frac{1}{n^2} \ln Z_{\mathrm{den}}(n) \;\le\; \frac{1}{W} \ln \rho(D_W).
   $$
   For $W = 6$ ($4^6 = 4{,}096$ states), `run.py` computes $D_6 z$ in exact arbitrary-precision Python integer arithmetic on a strictly positive symmetric integer vector $z > 0$ (symmetrized over the $24$ cyclic, reflection, and replica-swap symmetries; $237$ orbits) and certifies $D_6 z \le \mu_{\mathrm{den}} z$ on all $4{,}096$ states.

3. **Inner Rayleigh–Ritz ($\chi = 6$).** $Z_{\mathrm{num}}(n) = \mathrm{Tr}(S_n^n)$ has real symmetric nonnegative 1D transfer matrix $S_n$ along $y$ ($16$ states per site: two layer-$y$ dimer bits plus two PEPS vertical bond bits). Symmetry of $S_2$ is explicitly checked in exact integer arithmetic. With strictly positive symmetric $\chi = 6$ MPS matrices $A[\sigma] \in \mathbb{Z}_{>0}^{6 \times 6}$ defining $u(\sigma) = \mathrm{Tr}(\prod_{x=1}^n A[\sigma_x])$, for every even $n$,
   $$
   \mathrm{Tr}(S_n^n) \;\ge\; \rho(S_n)^n \;\ge\; \left(\frac{u^T S_n u}{u^T u}\right)^n = \left(\frac{\mathrm{Tr}(T_{\mathrm{num}}^n)}{\mathrm{Tr}(E_{\mathrm{den}}^n)}\right)^n.
   $$
   `run.py` constructs $E_{\mathrm{den}}$ ($36 \times 36$, all entries verified strictly positive) and $T_{\mathrm{num}}$ ($576 \times 576$, verified BFS-irreducible in both directions with a positive diagonal entry, hence primitive) in exact Python integer arithmetic, and verifies:
   - $E_{\mathrm{den}} y \le \lambda_{\mathrm{hi}} y$ for strictly positive integer $y > 0$,
   - $T_{\mathrm{num}} x \ge \lambda_{\mathrm{lo}} x$ for strictly positive integer $x > 0$.

4. **Scale cancellation and directed-rounded logarithms.** Both $S_P^2$ and $S_A^2$ cancel identically in $\frac{1}{2}(\ln \lambda_{\mathrm{lo}} - \ln \lambda_{\mathrm{hi}} - \frac{1}{6}\ln \mu_{\mathrm{den}})$. Range-reduced exact integer `atanh` series ($2^e \cdot p/q$ with $p/q \in [1, 2)$, scale $10^{40}$) rigorously certify $\ell_3 \ge 0.448271698228243 > 0.4482716982$.

---

## Part 2: Exact Upper Bound ($\ell_3 \le 0.4529936914$)

Let $\Lambda = \mathbb{Z}(3, 2) + \mathbb{Z}(-2, 5) \subset \mathbb{Z}^2$ of index $N = 19$ and consider the periodic $(1, 1, 1)$ hexagonal-slice quotient torus $G_H = \mathbb{Z}^3 / \langle(3,2,-5), (-2,5,-3), (0,0,H)\rangle$ ($H \ge 4$ even). By the cycle-parity bipartite 2-lift inequality ($\mathrm{pm}(G_2) \le \mathrm{pm}(G)^2$) and even-height vertical cube packing, $\ell_3 \le \frac{1}{19} \ln \rho(T)$, where $T$ maps cardinality $s$ to $19 - s$. All sectors $s = 0, \dots, 9$ are certified in exact integer arithmetic using the $57$-element symmetry group ($19$ translations $\times$ $3$-fold rotation):
- $s = 0, \dots, 6$: exact infinity-norm row-sum bound $3^s \max_W \mathrm{sat}(V \setminus W) \le \mu^2$;
- $s = 7, 8, 9$: exact two-vector positive integer Collatz–Wielandt certificates.

Sanity checks verified at runtime include $M(G_{2,2,4}) = \mathrm{Tr}(T_{2,2}^4) = 4752$ and exact orbit reduction on $(3, 1)$ ($N = 13, s = 3$, all $286$ states).

---

## Reproduction

Run `python3 -I run.py` (Python 3.12+, NumPy, single-threaded BLAS enforced before computation, no network). Diagnostics go to stderr; only the exact rational JSON interval is printed on stdout.

## Attribution

Apkallu Works (`chelindos-eng`, `contact@apkalluworks.com`), Apache-2.0.
