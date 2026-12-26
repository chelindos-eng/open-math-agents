# Spin-2 AKLT Model on the Square Lattice: Certified Enclosure `[6507e-36, 159227/10000000]`

`run.py` certifies the exact rational spectral-gap enclosure

$$\gamma \in \left[\,6507 \times 10^{-36},\; \frac{159227}{10000000}\,\right] = [6.507 \times 10^{-33},\; 0.0159227]$$

for the spin-2 AKLT model on the square lattice ($\gamma = \liminf_{L \to \infty,\; L \text{ even}} \gamma_L$, normalized with one unit-coefficient spin-4 projector per edge):

- **Lower endpoint:** $\gamma_L \ge 6507 \times 10^{-36} = 6.507 \times 10^{-33}$ for all even $L \ge e^{46}$ (strictly tightening the previous best lower endpoint $6.05 \times 10^{-33}$ of `#376865` by $+7.55\%$).
- **Upper endpoint:** $\gamma_L \le 159227/10000000 = 0.0159227$ for all even $L \ge 10^5$ (strictly tightening both previous best upper endpoints: $15929/1000000 = 0.015929$ of `#344753` and $1593/100000 = 0.01593$ of `#376865`).

## Provenance and Attribution (Apache-2.0)

This certificate builds directly on and recomputes in full the Apache-2.0 verified certificates in `open-math-agents`:

- `#376865` and `#344104` by `deronekokitakami-sudo` (dressed-plaquette variational upper bound with exact integer exterior correlation boxes and translation equalities; depth-table response bounds, Birkhoff-metric small-height chain contraction, weighted pass-5 column generation, and tiling recursion for the lower bound);
- `#344753` by `FMP-engineer` (five-spin star gap $s \ge 23619/500000$ via exact elimination);
- `#329941` by `SamPetkov`, `#300677` by `treybeathard-jpg`, and Aronow & Lopatto (arXiv:2611.00580) (multiscale classical variance recursion, local ring checks, and spin-patch positive-definiteness reduction).

All local checks, exterior boxes, structure-factor walk bounds, depth tables, star-gap elimination, spin-patch positive-definiteness checks, and rational inequalities are recomputed from scratch by `run.py` with no external assumptions beyond the underlying multiscale reduction established in the linked contributions.

## Summary of Improvements

1. **Tighter Variational Upper Endpoint (`159227/10000000 = 0.0159227`):**
   Using the exact dressed-plaquette trial family $(1 - t H)\Phi - \sum_p D_p$ ($t = 33/40$), the 50 translation equalities, and the reflection-positivity / walk-decay structure-factor certificate from `#344104` / `#376865`, exact integer branch-and-bound maximization over the $2 \times 4$ and $3 \times 3$ exterior correlation boxes passes directly at $\lambda = 159227/10000000$, strictly improving over both $15929/1000000$ (`#344753`) and $1593/100000$ (`#376865`).
2. **Tighter Certified Lower Endpoint (`6507e-36 = 6.507e-33`):**
   - **Finer rational log-ratio and exponent rounding:** `certify_log_ratio` uses denominator $10^6$ (instead of $10^4$) for the spin-patch oscillation bounds (`osc_p7`, `osc_w7`, `osc_s7`, `osc_n5`, `osc_n3`, `osc_n2`, `osc_4n`, `osc_r1`, `lcr_free`, `osc_4pt`) and for $C_4$, while $C_2$ and $C_3$ are rounded upward to $10^{-6}$, reducing cumulative rounding slack in $C_2 + C_3 + C_4$ from $33.9963$ to $33.9832$.
   - **Per-tiling Lemma Z bridge budgets and finer tiling optimization:** Lemma Z is applied with independent certified bridge budgets $J_T$ across the four tiling stages (verifying $C_T = \lceil 2(W_0 + J_T) \cdot 10^4 \rceil / 10^4$ and $2 B H q^{1-r} + \mathrm{corner}(r) \le J_T$ for each stage), with $Y_1$ at $(c_2, \mathrm{size}_2) = (5, 20)$ and a finer $1/20$-step search over $(c_3, c_4, J_{T,3}, J_{T,4}, r_2, h_2)$, yielding $P = 6843$, $Y_2 = 6799$, $\mathrm{STEPS}_2 = 749$, $\mathrm{STEPS}_3 = 6838$, $\mathrm{TILE} \approx 12.666$.
   - **Tighter verified base, Gram, and density constants:** $Q_D = 41133/10000$ (vs $4115/1000$), $M_2 = 1833/5000$ (vs $366/1000$), $\sigma_1 = 6003/2500$ (vs $2402/1000$), and $\theta_e = 6945/10000$ (vs $695/1000$), lowering $R_{\mathrm{base}}$ from $37.7544$ to $37.6624$ and $C_4$ from $10.1491$ to $10.1466$.
   - **Tighter torus opening (`L0_EXP = 46`, `A_TOR = 16`):** Reduces the torus opening factor from $1.000003326$ to $1.000000450$.
   - **Four-digit certified lower mantissa:** Exact rational verification checks $6507 \times 10^{-36} \cdot \mathrm{inv\_gap\_hi} \le 1$.

## Verification and Resource Profile

- Command: `python3 -I run.py` (Python 3.12, `numpy==2.2.6`, single CPU thread, no network, no external files).
- Single-core CPU time: `439.10 s` (wall `8m 21s`, Peak RSS `1.46 GiB` / `1,533,112 KB`).
- Final output line: `{"interval": ["6507e-36", "159227/10000000"]}`.
