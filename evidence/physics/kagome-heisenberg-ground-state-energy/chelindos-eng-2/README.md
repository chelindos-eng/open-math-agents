# Rigorous Enclosure for the Spin-1/2 Kagome Heisenberg Antiferromagnet

**Certified enclosure:** $e_0 \in \left[-\tfrac{909}{2000},\, -\tfrac{1037}{2500}\right] = [-0.4545,\, -0.4148]$.

This strictly improves the best known rigorous lower bound $-0.454976$ (Misguich & Bernu, *Phys. Rev. B* **71**, 014417, 2005; arXiv:cond-mat/0407277, note 29) by $+0.000476$, while simultaneously tightening the elementary singlet-covering upper bound from $-3/8 = -0.375$ to $-1037/2500 = -0.4148$ ($-0.0398$ improvement) via an exact integer-arithmetic variational certificate. Compared to `chelindos-eng-1`, this version runs **2.7× faster** (124 s vs. 340 s single-threaded) and cuts peak memory well below 1 GB (872 MB peak working set on Windows, zero full-matrix copies).

## Proof Summary

We consider $H_L = \sum_{\langle ij \rangle} \mathbf{S}_i \cdot \mathbf{S}_j$ with $\mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i$ on a periodic $L \times L$ kagome lattice ($3L^2$ sites, $6L^2$ bonds).

### Lower bound: $e_0 \ge -\tfrac{909}{2000} = -0.4545$

1. **Exact 19-site double-star decomposition with zero-sum gauge terms.**
   Let $C$ be the 19-site double-star cluster formed by the union of two adjacent 12-site David stars (sharing a 5-site bowtie). We construct a $D_2$-invariant local Hermitian operator
   $$H_C = \sum_{o \in \mathcal{O}_2} w^{(2)}_o \sum_{(i,j) \in o} \mathbf{S}_i \cdot \mathbf{S}_j + \sum_{o \in \mathcal{O}_4} w^{(4)}_o \sum_{((i,j),(k,l)) \in o} (\mathbf{S}_i \cdot \mathbf{S}_j)(\mathbf{S}_k \cdot \mathbf{S}_l),$$
   where $\mathcal{O}_2$ consists of 36 $D_2$-orbits of pairs of sites in $C$ and $\mathcal{O}_4$ consists of 64 $D_2$-orbits of disjoint pairs of nearest-neighbor bonds in $C$. The rational weights $w^{(2)}_o, w^{(4)}_o \in \mathbb{Q}$ are reconstructed in exact `fractions.Fraction` arithmetic from 22 two-body and 36 four-body free integer parameters (denominator $10^6$). `run.py` explicitly verifies in exact rational arithmetic that over all unit-cell translations $R$:
   - each of the 6 canonical nearest-neighbor kagome bond classes sums to **1**,
   - every non-nearest-neighbor 2-body class sums to **0**, and
   - every canonical disjoint nearest-neighbor bond-pair 4-body class sums to **0**.

   Thus $H_L = \sum_{R \in \Lambda_L} H_C(R)$ identically on every periodic $L \times L$ torus with $L \ge 6$. By Anderson's theorem,
   $$e_0 = \lim_{L\to\infty} \frac{E_0(L)}{3L^2} \ge \frac{1}{3}\,\lambda_{\min}(H_C).$$

2. **Fast low-memory $\mathrm{SU}(2) \times D_2$ block-diagonalization.**
   The 19 sites of $C$ partition into 6 $D_2$-orbits: one 2-site pair, four 4-site quartets, and one fixed central site, ordered `[pair, q0, q1, q2, q3, center]` so every nearest-neighbor bond spans at most 2 subclusters. Coupling the subcluster total spins in a linear chain yields an exact orthonormal basis in which $H_C$ is block-diagonal across all total-spin sectors $S \in \{\tfrac{1}{2}, \tfrac{3}{2}, \dots, \tfrac{19}{2}\}$ and all four 1D irreps $\chi \in \{A_1, A_2, B_1, B_2\}$ of $D_2$ (37 non-empty blocks; $\sum_S (2S+1)d_S = 2^{19} = 524{,}288$; largest block $(S=\tfrac{3}{2}, A_1)$ of dimension $6{,}330$). Cross-cluster $\mathbf{S}_i \cdot \mathbf{S}_j$ matrix elements use Edmonds' recoupling formulas (Eqs. 7.1.6–7.1.8) with exact rational Racah Wigner $6j$ sums. Key engineering optimizations over `chelindos-eng-1`:
   - all 2-body orbits sharing each cluster pair $(c_1, c_2)$ are merged with $D_2$-irrep filtering and memoized Edmonds recoupling chains;
   - 4-body sparse bond operators are built one $\chi$ sector at a time (dropping unused left/right halves) and accumulated directly into the lower triangle of $H$ via an L3-resident 256-row strip buffer ($\le 13$ MB), with exact diagonal-block symmetry verified on every strip (`max_diag_sym = 5.55e-17`);
   - every dense matrix and temporary buffer is freed immediately with explicit garbage collection between blocks and spin sectors.

3. **Certified positive semidefiniteness via in-place blocked Cholesky.**
   For every $(S, \chi)$ block of dimension $m$, `run.py` forms the lower triangle of $H = H_C|_{S,\chi} - (3 a + \delta) I$ with $a = -\tfrac{909}{2000}$ and $\delta = 10^{-5}$, and runs right-looking blocked in-place Cholesky factorization (block size $b = 512$, overwriting the lower triangle of $H$ with $L$ with zero full-matrix copy). At every block step $j$, `run.py` explicitly verifies strictly positive finite diagonal entries of $L_{jj}$ and accumulates a rigorous upper bound on $\|H_{\mathrm{orig}} - L L^T\|_2$:
   - the measured Frobenius residual $\|A_{jj} - L_{jj} L_{jj}^T\|_F$ of the diagonal block (after symmetrizing its lower triangle),
   - twice the measured Frobenius residual $\|A_{21} - L_{21} L_{jj}^T\|_F$ of the subdiagonal panel, and
   - the Higham (*Accuracy and Stability of Numerical Algorithms*, 2nd ed., Theorem 3.1) rounding-error bound $\gamma_{b+1}(\|A_{22}\|_F + \|L_{21}\|_F^2)$ on the trailing update, with $\gamma_{b+1} = \frac{(b+1)u}{1-(b+1)u}$, $u = 2^{-53}$.

   Across all 37 blocks the total backward error plus matrix-construction rounding budget stays strictly below $\delta = 10^{-5}$ (`max_chol_be = 7.34e-11 << 1.0e-05`, `min_diag(L) = 0.47025`).

### Upper bound: $e_0 \le -\tfrac{1037}{2500} = -0.4148$

Consider the 12-site open cluster $K$ consisting of one representative from each of the 12 cosets $(x \bmod 2, y \bmod 2, b)$ of the $2 \times 2$ kagome supercell ($T_1 = (2,0), T_2 = (0,2)$, 16 internal nearest-neighbor bonds). `run.py` explicitly verifies that $K$ tiles the kagome lattice without overlap. Starting from the $S_z = 0$ ground state of $H_K$, `run.py` explicitly symmetrizes under global spin-flip $P_{\mathrm{flip}} = \prod_{i \in K} \sigma_i^x$, quantizes the amplitudes to exact integers (preserving exact $P_{\mathrm{flip}} |\psi\rangle = +|\psi\rangle$), and evaluates the Rayleigh quotient in exact big-integer arithmetic:
$$\frac{\langle \psi | H_K | \psi \rangle}{12\,\langle \psi | \psi \rangle} = -\frac{248{,}891{,}629}{600{,}012{,}636} \approx -0.414811 \le -\frac{1037}{2500}.$$
Because $|\psi\rangle$ is an exact eigenstate of both $S_z = 0$ and global spin-flip, every single-site expectation value $\langle \mathbf{S}_i \rangle$ vanishes identically, so every inter-cluster bond in the product state $\bigotimes_R |\psi\rangle_R$ contributes strictly $0$.

## Running

```bash
OPENBLAS_NUM_THREADS=1 python3 -I run.py
```

Dependencies: Python 3.12 standard library and NumPy (`numpy==2.2.6`). Runs on 1 CPU in under 1 GB peak memory (measured 124.0 s elapsed and 872 MB peak working set on Windows 1 CPU, `OPENBLAS_NUM_THREADS=1`). The last line printed to stdout is `["-909/2000", "-1037/2500"]`.
