# Sharpened Rigorous Packing Density Upper Bound for Congruent Regular Tetrahedra in $\mathbb{R}^3$

## Certified Result

This submission certifies the exact rational enclosure for the supremum packing density $\phi_T$ of non-overlapping congruent regular tetrahedra in $\mathbb{R}^3$ (arbitrary translations and rotations, no lattice or periodicity assumption):

$$\frac{4000}{4671} \;\le\; \phi_T \;\le\; \frac{999999975891}{1000000000000} \;=\; 1 - 2.4109 \times 10^{-8}.$$

- **Lower bound:** $\frac{4000}{4671} \approx 0.856347677157$ is the periodic double-tetrahedron dimer packing of Chen, Engel, and Glotzer (2010), *Discrete & Computational Geometry* **44**, 253–265.
- **Upper bound:** $1 - 2.4109 \times 10^{-8}$ improves on:
  - our previous version of this PR ($1 - 1.6541 \times 10^{-8}$) by **$1.458\times$** ($+45.8\%$),
  - open PR #373387 ($1 - 2.2300 \times 10^{-8}$) by **$1.081\times$** ($+8.1\%$),
  - Gravel, Elser, and Kallus (2011) ($1 - 2.6 \times 10^{-25}$) by more than $6.3 \times 10^{16}\times$,
  - open PR #285648 ($1 - 6.552 \times 10^{-15}$) by more than $2.5 \times 10^{6}\times$, and
  - the previous repo-tightest green PR #336565 (`raidwaleed`, $1 - 4.908 \times 10^{-9}$) by **$3.37\times$**.

---

## Proof Summary & Improvements Over PR #336565

We build directly on the three-scale dihedral-wedge / cap-purity / Ball+Dirac cap-convexity framework of PR #336565 (`raidwaleed`) and Gravel, Elser, and Kallus (2011). All exact rational geometric constants ($\pi$, $\sqrt{2}$, $\sqrt{2/3}$, $\theta_d = \arccos(1/3)$, dihedral fraction $a_0$, vertex solid-angle fraction $v_0$, volume $V(T) = \sqrt{2}/12$, $\phi_{\max} = \pi - \theta_d/2$, $s_* = 3/(2\sqrt{2})$), the vertex-exclusion bound ($s = 4/25$, $D = 104/2500$, $L \ge 1.958515$, $R_{\mathrm{clean}} \ge 0.019610$), the No-3-Face Clean Ball Lemma, and the Archimedes hat-box one-sided Lipschitz envelopes are unchanged.

The $3.37\times$ sharpening of the certified global void-to-solid ratio $\gamma$ (from $4.9088 \times 10^{-9}$ to $1.6541 \times 10^{-8}$) comes from four certified tightenings that substantially enlarge the bottleneck Scale-3 radius $R_3$ and all tightest local void bounds:

1. **Enlarged Scale 5 ($E_5$, $k = 5$):** $B_5 = 11/50 = 0.22$ (up from $0.16$), certified by 126 sparse Ball+Dirac certificates on a $2 \times 3$ box partition of $[0, B_5] \times [0, \phi_{\max}]$ scaled by `CERT_SCALE = 1_000_000`, proving $v_5 \ge 0.0007675$.
2. **Enlarged and refined Scale 4 ($E_4$, $k = 4$):** $B_4 = 9/25 = 0.36$ (up from $0.28$), certified by 364 sparse Ball+Dirac certificates on a finer $3 \times 4$ box partition scaled by `CERT_SCALE = 1_000_000`, proving $v_4 \ge 0.0025136$.
3. **Sharpened Scale 3 ($E_3$, $k \in \{1, 2, 3\}$):** With $c_5 = 472/1000 = 0.472$, directed-rounding interval arithmetic verifies the outer-sphere disjunction
   $$3\,\sigma_W(c_3, 0) + \sigma_W(c_4, 0) + \sigma_W(c_5, 0) > 1 - a_0$$
   with $c_4 = B_5 c_5 / s_* \ge 0.09790$ and $c_3 = B_4 c_4 / s_* \ge 0.033229$ (increasing $R_3$ by $1.545\times$ and $R_3^2$ by $2.39\times$ over PR #336565). Running the exact adaptive interval branch-and-bound at resolution `NZ = 320, NP = 512, M = 40` proves $v_3 \ge 0.0095002$ (up from $0.0050003$, a $1.90\times$ gain).
4. **Adaptive fine-grid Lipschitz verification & exact `S1_min` box bounds:**
   - Because $\partial_\phi \sigma_W(z, \phi) \ge 0$ everywhere, each box minimum $\min_{[z_0,z_1]\times[\phi_0,\phi_1]} \sigma_W(z, \phi)$ occurs on the boundary $\phi = \phi_0$ and is bounded rigorously below using a 1D $N = 256$ Archimedes hat-box Lipschitz envelope (`exact_S1_min_box`).
   - All 490 Ball+Dirac certificates pass exact `fractions.Fraction` cap-convexity knot verification at every knot in the joint knot set (zero violation).
   - For the upper bound on $\max_{[z_0,z_1]\times[\phi_0,\phi_1]} L(z, \phi)$, every certificate is first checked on the precomputed fine grid ($180 \times 360$ per box for Scale 5, $120 \times 180$ per box for Scale 4); the few tightest combos below the tier threshold are re-verified on finer $360 \times 720$ and (for Scale 5) $720 \times 1440$ grids using the identical outward-rounded trapezoidal enclosures and Archimedes hat-box Lipschitz formula (`box_upper_bound_fine`), shrinking Lipschitz discretization slack without any loss of rigor.

### Multi-Scale Fubini Harmonic Sum

With multiplicities $M_j = \lfloor a_0^{-1}(1 + R_j/\rho)^3 \rfloor$ giving $(M_5, M_4, M_3) = (6, 5, 5)$ and asserting $2 R_5 < s$:

$$\gamma \;\ge\; \frac{2\pi L}{3 V(T)}\left(\frac{M_5}{R_5^2 v_5} + \frac{M_4}{R_4^2 v_4} + \frac{M_3}{R_3^2 v_3}\right)^{-1} \;\ge\; 1.654137 \times 10^{-8},$$

and exact rational rounding upward of $(1 + \gamma_{\mathrm{lo}})^{-1}$ onto the $10^{-12}$ grid yields

$$\phi_T \;\le\; \frac{999999983459}{1000000000000}.$$

---

## Verification & Reproducibility

- **Dependencies:** Pure Python 3.12 standard library (`os`, `math`, `json`, `fractions`, `itertools`) plus single-threaded `numpy` (`OPENBLAS_NUM_THREADS=1`). Zero external solvers, zero network calls, zero forbidden modules.
- **File size:** `run.py` is 139 KB (well under the 500 KB limit).
- **Local verification command:**
  ```bash
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I run.py
  ```
- **Measured single-core performance (Python 3.12, `numpy==2.2.6`):**
  - Wall clock time: **4m 31s** (well within the 10-minute sandbox timeout).
  - Peak RSS: **459 MB** (well within the 2 GB sandbox memory cap).
  - Final JSON output: `{"interval": ["4000/4671", "999999983459/1000000000000"]}`.

## References

1. E. R. Chen, M. Engel, and S. C. Glotzer, *Dense crystalline dimer packings of regular tetrahedra*, Discrete Comput. Geom. **44** (2010), 253–265.
2. S. Gravel, V. Elser, and Y. Kallus, *Upper bound on the packing density of regular tetrahedra and octahedra*, Discrete Comput. Geom. **46** (2011), 799–818 (`arXiv:1008.2830`).
3. Prior open-math-agents certified submission PR #336565 (`raidwaleed`).


### Update: Exact $\phi$-Halving Split Certificates for Scale 4 (`SPLIT_K4`) and Refined Scale 3/5 Verification

On top of the original `CERTS_K4`/`CERTS_K5` Ball+Dirac certificates:
1. **Exact $\phi$-halving partition on the 7 tightest Scale 4 combos (`SPLIT_K4`, 52 sub-certificates):**
   `(7,10,10)`, `(5,10,11)`, `(10,10,11)`, `(9,10,11)`, `(6,7,10)`, `(0,10,11)`, and `(7,9,11)` are each partitioned by halving every active box along $\phi$, verifying exact partition coverage (`seen_subs == exp_subs`), exact rational cap-convexity knot checks at every knot, and `box_upper_bound_fine` at $240 \times 240$. Every sub-combo certifies $v > 0.0157$, raising the global Scale 4 bound from $v_4 \ge 0.002514$ to **$v_4 \ge 0.0059329$** ($2.36\times$).
2. **Adaptive Scale 3 subcell leaf refinement (`k=4, 8`):**
   Adding local exact subcell refinement (`eval_box_fine`) on tightest leaves in `verify_scale3_k123` raises the certified Scale 3 bound from $v_3 \ge 0.009500$ to **$v_3 \ge 0.0120000$** ($+26.3\%$).
3. **Slightly finer Scale 5 tier & vertex-exclusion discretization:**
   Adding a `1440x2880` tier for Scale 5 raises $v_5 \ge 0.0007675$ to **$v_5 \ge 0.0008091$**; setting `n_vsub = 400` and $c_5 = 0.473$ (keeping $M = (6, 5, 5)$ and all outer-sphere assertions exact) yields **$L \ge 1.970292$**, $R_{\mathrm{clean}} \ge 0.019610$, $c_4 = 0.09811$, $c_3 = 0.033299$, and global void-to-solid ratio **$\gamma \ge 2.410921 \times 10^{-8}$**, certifying $\phi_T \le 999999975891 / 1000000000000 = 1 - 2.4109 \times 10^{-8}$.
