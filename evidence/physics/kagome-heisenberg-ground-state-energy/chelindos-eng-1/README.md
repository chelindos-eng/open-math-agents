# Rigorous Lower Bound for the Spin-1/2 Kagome Heisenberg Antiferromagnet

**Certified enclosure:** $e_0 \in \left[-\tfrac{909}{2000},\, -\tfrac{3}{8}\right] = [-0.4545,\, -0.375]$.

This strictly improves the best known rigorous lower bound $-0.454976$ (Misguich & Bernu, *Phys. Rev. B* **71**, 014417, 2005; arXiv:cond-mat/0407277, note 29) by $+0.000476$.

## Proof Summary

We consider $H_L = \sum_{\langle ij \rangle} \mathbf{S}_i \cdot \mathbf{S}_j$ with $\mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i$ on a periodic $L \times L$ kagome lattice ($3L^2$ sites, $6L^2$ bonds).

1. **Exact 19-site double-star decomposition with zero-sum gauge terms.**
   Let $C$ be the 19-site double-star cluster formed by the union of two adjacent 12-site David stars (sharing a 5-site bowtie). We construct a $D_2$-invariant local Hermitian operator
   $$H_C = \sum_{o \in \mathcal{O}_2} w^{(2)}_o \sum_{(i,j) \in o} \mathbf{S}_i \cdot \mathbf{S}_j + \sum_{o \in \mathcal{O}_4} w^{(4)}_o \sum_{((i,j),(k,l)) \in o} (\mathbf{S}_i \cdot \mathbf{S}_j)(\mathbf{S}_k \cdot \mathbf{S}_l),$$
   where $\mathcal{O}_2$ consists of 36 $D_2$-orbits of pairs of sites in $C$ and $\mathcal{O}_4$ consists of 64 $D_2$-orbits of disjoint pairs of nearest-neighbor bonds in $C$. The rational weights $w^{(2)}_o, w^{(4)}_o \in \mathbb{Q}$ are reconstructed in exact `fractions.Fraction` arithmetic from 22 two-body and 36 four-body free integer parameters (denominator $10^6$). `run.py` explicitly verifies in exact rational arithmetic that over all unit-cell translations $R$:
   - each of the 6 canonical nearest-neighbor kagome bond classes sums to **1**,
   - every non-nearest-neighbor 2-body class sums to **0**, and
   - every canonical disjoint nearest-neighbor bond-pair 4-body class sums to **0**.

   Thus $H_L = \sum_{R \in \Lambda_L} H_C(R)$ identically on every periodic $L \times L$ torus with $L \ge 6$. By Anderson's theorem,
   $$e_0 = \lim_{L\to\infty} \frac{E_0(L)}{3L^2} \ge \frac{1}{3}\,\lambda_{\min}(H_C).$$

2. **Exact $\mathrm{SU}(2) \times D_2$ block-diagonalization.**
   The 19 sites of $C$ partition into 6 $D_2$-orbits: one 2-site pair, four 4-site quartets, and one fixed central site, ordered `[pair, q0, q1, q2, q3, center]` so every nearest-neighbor bond spans at most 2 subclusters. Coupling the subcluster total spins in a linear chain yields an exact orthonormal basis in which $H_C$ is block-diagonal across all total-spin sectors $S \in \{\tfrac{1}{2}, \tfrac{3}{2}, \dots, \tfrac{19}{2}\}$ and all four 1D irreps $\chi \in \{A_1, A_2, B_1, B_2\}$ of $D_2$ (37 non-empty blocks; $\sum_S (2S+1)d_S = 2^{19} = 524{,}288$; largest block $(S=\tfrac{3}{2}, A_1)$ of dimension $6{,}330$). Cross-cluster $\mathbf{S}_i \cdot \mathbf{S}_j$ matrix elements use Edmonds' recoupling formulas (Eqs. 7.1.6–7.1.8) with exact rational Racah Wigner $6j$ sums.

3. **Certified positive semidefiniteness.**
   For every $(S, \chi)$ block of dimension $m$, `run.py` forms $H = H_C|_{S,\chi} - 3 a I$ with $a = -\tfrac{909}{2000}$, checks symmetry (`max|H - H^T| < 1e-11`), subtracts a conservative shift $\delta = 10^{-5}$, and verifies that IEEE-754 `float64` Cholesky factorization $H - \delta I \approx L L^T$ completes with strictly positive finite diagonal entries. By Higham (*Accuracy and Stability of Numerical Algorithms*, 2nd ed., Theorem 10.3) and Rump (*BIT* **46**, 433–452, 2006, Theorem 3.2), the backward error obeys
   $$\|\Delta B\|_2 \le \frac{\gamma_{m+1}}{1 - \gamma_{m+1}} \operatorname{tr}(B), \qquad \gamma_{m+1} = \frac{(m+1)u}{1-(m+1)u}, \quad u = 2^{-53},$$
   which is strictly smaller than $\delta$ on every block (typical $\sim 10^{-8} \ll 10^{-5}$), even including matrix-construction rounding error.

4. **Upper bound.**
   An elementary nearest-neighbor singlet covering gives $e_0 \le -\tfrac{3}{8}$.

## Running

```bash
python3 -I run.py
```

Dependencies: Python 3.12 standard library and NumPy (`numpy==2.2.6`). Runs on 1 CPU (`OPENBLAS_NUM_THREADS=1`) in under 2 GB RAM (largest block $6{,}330 \times 6{,}330$; in-place strip symmetrization and blocked Cholesky keep measured peak RSS at 902 MB); measured runtime is 304 s on 1 CPU (`max_sym = 3.33e-16`, `max_chol_be = 5.25e-09 << delta = 1.0e-05`, `min_diag(L) = 0.47025`). The last line printed to stdout is `["-909/2000", "-3/8"]`.
