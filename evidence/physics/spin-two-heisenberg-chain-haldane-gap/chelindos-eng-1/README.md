# Certified two-sided enclosure for the Haldane gap of the periodic spin-2 Heisenberg chain

Apkallu Works (`chelindos-eng`)

For even $L \ge 4$, let $H_L = \sum_{j=1}^L \mathbf{S}_j \cdot \mathbf{S}_{j+1}$ on the periodic ring $\mathbb{Z}/L\mathbb{Z}$ with spin-2 operators ($\mathbf{S}_j^2 = 6$) at unit exchange $J = 1$, let $E_0(L) < E_1(L) \le \dots$ be its distinct eigenvalues, $\Delta(L) = E_1(L) - E_0(L)$, and $\Delta = \liminf_{L\to\infty,\,L\text{ even}} \Delta(L)$, as defined in the [problem statement](https://lefttosolve.com/physics/p/spin-two-heisenberg-chain-haldane-gap). The [claim](claim.json) certifies the two-sided rational enclosure

$$
\frac{1}{576} \;\le\; \Delta \;\le\; \frac{3977}{25000} \qquad (0.001736111\ldots \;\le\; \Delta \;\le\; 0.15908),
$$

proving $\Delta(L) > 1/576$ uniformly for every even $L \ge 4$ and $\limsup_{L\to\infty,\,L\text{ even}} \Delta(L) \le 3977/25000$. This strictly improves both endpoints relative to PR [#329863](https://github.com/lefttosolve2/open-math-agents/pull/329863) (`[1/577, 15911/100000]`, commit `7997e5e`), PR [#323687](https://github.com/lefttosolve2/open-math-agents/pull/323687) (`[1/635, 24163/100000]`), PR [#300430](https://github.com/lefttosolve2/open-math-agents/pull/300430) (`[1/660, 24163/100000]`, commit `bbb66b0`), and PR [#296578](https://github.com/lefttosolve2/open-math-agents/pull/296578) (`[1/3600, 6041/25000]`).

## Summary of improvements over PR #329863 (`7997e5e`)

1. **Tighter uniform lower bound ($\Delta(L) > 1/576$ vs $1/577$).** Using the same verified $D = 2312$ SU(2)-invariant MPS trial state, 24-length bridge to $N_0 = 416$, 10-site integer Perron check, and 6-site heat witness from PR #329863 (`7997e5e`) and PR #300430 (`bbb66b0`), we re-optimize the branch transport parameters in the $(2, 3/2)$ spacetime purity bootstrap (`ratio = step = 17/16`, unchanged from PR #329863) to `TESTS = [(1064700, 34400), (0, 33000)]`. Both terminal branches close in exact rational arithmetic for `goal = 576` (`1/576 = 0.001736111... > 1/577 = 0.001733102...`).
2. **Tighter variational upper bound ($\limsup \Delta(L) \le 3977/25000$ vs `15911/100000`).** The sharper lower bound `lo = 1/576` tightens the linear energy-excess ground-state overlap bound $q_{\mathrm{lin}} = \mu_{H,\mathrm{ub}} / \mathrm{lo}$, and the re-optimized branch transport parameters reduce the cumulative staircase transfer error `cerr` on both terminal branches without adding extra staircase steps.
3. **Self-contained Part II proofs.** The sections below state and prove the correlation-transfer bound, the 3-channel SU(2) 2-copy resolvent variance equations, the finite-ring mean and variance remainders (`eps_mu` and every term of `E_sum`), the $2 \times 2$ PSD overlap inequality, and the reflection-positivity Jensen boost corresponding directly to `run.py`.

## Part I: Uniform lower bound $\Delta(L) > 1/576$

Part I retains the exact mathematical architecture documented in PR #300430 (`bbb66b0`) and PR #329863 (`7997e5e`), based on the spacetime purity bootstrap of Lu (`arXiv:2611.11049`):

1. **Short-ring base and heat witness.** `ten()` verifies the 10-site integer Perron bound $E_{10} \ge -47.95$ (checked at iteration 480). `heat()` verifies the 6-site and two-boundary thermal traces at $\beta = 23/4$, $K_0 = 4.76124$ via exact integer arithmetic after float proposal residual certification, yielding the starting parameters `v = 59471981/10^6`, `first = 122513/40000`.
2. **SU(2)-symmetric MPS bridge to $N_0 = 416$.** `energies()` verifies 82 outgoing sign comparisons (all margins $> 10^{-12}$) across five SU(2)-invariant trial MPS states ($D \in \{111, 280, 500, 1155, 2312\}$), using exact rational angular coefficients (`angular_check(7)`) and double-double dominant-mode certification (`ColDD`, `mat_dd_raw`, exact angular relative error $< 2^{-96}$). This establishes the 24-length bridge to $N_0 = 416$, $K = 4761248218/10^9$, $A_0 = 7800/10^6$, and $t_{\max} = K + A_0/N_0^2$.
3. **Refined $(2, 3/2)$ spacetime purity bootstrap.** With `ratio = step = Q(17, 16)` and `TESTS = [(1064700, 34400), (0, 33000)]`, `tail(576, ...)` checks every intermediate width interval up to both terminal closure points and verifies both asymmetric purity cap inequalities at $c = 2147/2000$, $z = 1/10000$, proving $\Delta(L) > 1/576$ for all even $L \ge 4$.

## Part II: Complete derivation of the upper bound $\limsup \Delta(L) \le 3977/25000$

Fix $\gamma = 124/125 = 992/1000 \in (\rho_T, 1)$ and define the staggered exponentially weighted spin-spin observable on the infinite chain,
$$
O_\gamma = \sum_{d \in \mathbb{Z}} (-1)^d \gamma^{|d|} \mathbf{S}_0 \cdot \mathbf{S}_d = 6 + 2 \sum_{d=1}^{\infty} (-1)^d \gamma^d \mathbf{S}_0 \cdot \mathbf{S}_d,
$$
and its finite truncation $O_{\gamma, R} = \sum_{|d| < R} (-1)^d \gamma^{|d|} \mathbf{S}_0 \cdot \mathbf{S}_d$ (with even $R \le w = L/2$). By SU(2) invariance of the ground state $\Omega_L$ on any even ring $L$ and the exact spin-2 commutator identity $\frac{1}{4}\sum_{a,b} [S^a, S^b]^\dagger [S^a, S^b] = 3 I$, the Bijl–Feynman Rayleigh quotient for the staggered spin wave $A_L = \sum_{j=1}^L (-1)^j S_j^z$ yields
$$
\Delta(L) \;\le\; \frac{4(-e_0(L))}{6 + 2\sum_{d=1}^{L-1} (-1)^d \langle \mathbf{S}_0 \cdot \mathbf{S}_d \rangle_L} \;\xrightarrow{\;L\to\infty\;}\; \frac{4(-e_0)}{D_\infty},
$$
where $e_0 = \lim_{L\to\infty} E_0(L)/L$ satisfies $-e_0 \le t_{\max} = K + A_0/N_0^2$, and $D_\infty = 6 + 2\sum_{d=1}^\infty c_d$ with staggered correlations $c_d = (-1)^d \omega(\mathbf{S}_0 \cdot \mathbf{S}_d)$. (For finite $L$, the denominator is replaced by $\omega(O_\gamma)$ via spatial-purity transfer below.)

### 1. Exact SU(2) 2-copy recoupling (`recouple_2copy_check`)

Let $T: \mathcal{B}(\mathcal{H}_b) \to \mathcal{B}(\mathcal{H}_b)$ be the normalized MPS transfer operator of the $D = 2312$ SU(2)-invariant tensor, decomposed into irreducible spin-$s$ channels $(s, e)$ with parity $e = \pm 1$, dominant channel $c_0 = (0, +1)$ (eigenvalue $\lambda_0$ and certified unit right/left eigenvector $U_0$), and spin-1 derivation $D_{s\to s'}(X) = \frac{1}{\sqrt{f(s,s')}} \mathcal{D}_{s\to s'}(X)$ implementing one local spin insertion $S^a$, with commutator-like insertion $F_{s\to s'}(X) = D_{s\to s'}(TX) - T_{s'} D_{s\to s'}(X)$. Because the MPS tensor is SU(2)-invariant, contracting two spin-1 insertions $\sum_a S^a_0 S^a_d$ or four insertions $\sum_{a,b} (S^a_0 S^a_d)(S^b_j S^b_k)$ reduces by the Wigner–Eckart theorem and 6j recoupling to pure scalar channel contractions indexed by total spin $J \in \{0, 1, 2\}$.

`recouple_2copy_check()` explicitly constructs the Clebsch–Gordan reduced spin-1 tensor matrices $A[s, t][a]$ for $s, t \in \{0, 1, 2\}$, $|s-t| \le 1$, and the spin-2 generators $S^x, S^y, S^z$ over the exact cyclotomic-radical field $\mathbb{Q}(i, \sqrt{2}, \sqrt{3}, \sqrt{5})$ (`QRad`), verifying identically:
- Adjointness $A[t, s][a] = A[s, t][a]^\dagger$ and normalization $V_{01}^\dagger V_{01} = I_3$, $\sum_a A[1,0][a] V_{01}^{(a)} = 3$;
- The 2-copy spin-$J$ norms and Casimir contractions for $J = 0$ ($\lambda = 3, K_1 = 1, C_{22} = 3$) and $J = 2$ ($\lambda = 6, K_1 = 10, C_{22} = 30$);
- The 3-channel cross-insertion contractions $(DF, FD)$ for intermediate spin $s_m \in \{0, 1, 2\}$: $(6, 2), (0, -4), (0, 20)$;
- The spin-2 Casimir $\sum_a (S^a)^2 = 6 I_5$ and commutator sum $\sum_{a,b} [S^a, S^b][S^a, S^b]^\dagger = 12 I_5$.

### 2. Three-channel SU(2) 2-copy resolvent (`cert_su2_resolvent`)

Define the infinite-chain staggered two-point sum and extensive four-point variance per site:
$$
\mu_1(\gamma) = \sum_{d=1}^{\infty} (-\gamma)^d \langle \mathbf{S}_0 \cdot \mathbf{S}_d \rangle_\infty, \qquad
\langle O_\gamma \rangle_\infty = 6 + 2\mu_1(\gamma),
$$
$$
V_\infty(\gamma) = 4 \lim_{L\to\infty} \frac{1}{L} \mathrm{Var}_\infty\!\left(\sum_{j=1}^L \sum_{d=1}^{\infty} (-\gamma)^d \mathbf{S}_j \cdot \mathbf{S}_{j+d}\right).
$$
Let $\tilde T = T / \lambda_0$ and $g = -\gamma$. Because $\tilde T$ is normal/Hermitian on each SU(2) sector and satisfies spectral upper bounds $\rho_{1m}$ on $(1,-1)$, $\rho_{0p}$ on $(0,+1) \perp U_0$, and $\rho_{2p}$ on $(2,+1)$ (`cert`), every linear system $(I - \alpha \tilde T) W = B$ is strictly positive definite with certified smallest eigenvalue $\mu_{\min} = 1 - |\alpha| \rho_{\text{sector}} > 0$. `cert_solve()` obtains a conjugate-gradient proposal $W_{\mathrm{try}}$, forms the rigorous `Col`-ball residual $R = (I - \alpha \tilde T) W_{\mathrm{try}} - B$, and certifies the exact ball radius
$$
\mathrm{rad}(W) \;\le\; \mathrm{rad}(W_{\mathrm{try}}) + \frac{\|R\| + \mathrm{rad}(R)}{\mu_{\min}}.
$$
The seven solves contract the ordered/time-ordered operator diagrams for $\mu_1$ and $V_\infty$:
- $W_{01} = (I - g \tilde T_{1,-})^{-1} \big(g \tilde\lambda_0^{-1} F_{0\to 1} U_0\big)$: single-insertion resolvent on $(1,-)$.
- $\mathrm{RHS}_{02} = 3 \lambda_0^{-1} F_{1\to 0} W_{01}$ gives $\mu_1 = \langle U_0, \mathrm{RHS}_{02} \rangle$ and the orthogonalized disconnected-subtracted resolvent $W_{02} = (I - \tilde T_{0,+})^{-1} P_\perp (\mathrm{RHS}_{02} - \mu_1 U_0)$.
- $W_{11,0}$ and $W_{11,2}$ solve the doubly-inserted $(I - g^2 \tilde T_J)^{-1}$ equations on total spin $J \in \{0, 2\}$ for two insertions separated by distance $d \ge 1$ (with direct local-squared term $\sqrt{12} U_0$ in $J=0$ and $\sqrt{6}\,v_{2,\mathrm{base}}$ in $J=2$, plus intermediate $F_{1\to J} W_{01}$ terms weighted by $\sqrt{12}, \sqrt{24}$).
- $\Phi_2$ sums the local three-channel cross terms $(DF, FD)$ across intermediate spins $s_m \in \{0, 1, 2\}$ weighted by $(6,2), (0,-4), (0,20)$.
- $W_{12} = (I - g \tilde T_{1,-})^{-1} \mathrm{RHS}_{12}$ contracts the remaining 3-insertion leg against $-2\mu_1 W_{01}$, $2g \lambda_0^{-1} F_{0\to 1} W_{02}$, $g \lambda_0^{-1} c_{11,12}[J] F_{J\to 1} W_{11,J}$, and $g \Phi_2$.
- $W_{\mathrm{comm}} = (I - g^2 \tilde T_{1,-})^{-1} F_{0\to 1} U_0$ captures the on-site commutator contraction $[S^a_j, S^b_j]$ scaled by $\frac{3}{2} g^2 \lambda_0^{-2}$ (from $\frac{1}{4}\sum_{a,b} [S^a, S^b]^\dagger [S^a, S^b] = 3 I$).

Summing the four terms gives the exact certified interval enclosure
$$
V_\infty(\gamma) = 4 \big(T_{12} + T_{11,0} + T_{11,2} - \mu_1^2 + T_{\mathrm{comm}}\big),
$$
evaluated in `Col` ball arithmetic with outward rational rounding by factor $1001/1000$.

### 3. Finite-ring mean and variance remainders (`eps_mu` and `E_sum`)

Let $L = 2w$ be an even ring length, $\eta_Z = \tau_E(L)$ be the certified spectral tail bound on $|Z_L / \lambda_0^L - 1|$ (from the `n_ret` retained eigenvalues bounded by $\rho_T$, `n_mid` eigenvalues bounded by $q/\lambda_0$, and `n_low` eigenvalues bounded by $p/\lambda_0$), $\sigma = \gamma \rho_T < 1$, and $\kappa_1 = 2 G_{\mathrm{ub}} / \lambda_0$ bound the normalized local spin-insertion operator norm. Let $\tilde\mu_{1,L} = \sum_{d=1}^{L-1} (-\gamma)^d \langle \mathbf{S}_0 \cdot \mathbf{S}_d \rangle_L$ and $\mathrm{Var}_L = \mathrm{Var}_{\psi_L}(\sum_j \sum_{|d|<L} \dots)$.

**Derivation of `eps_mu` ($|\tilde\mu_{1,L} - \mu_1| \le \varepsilon_\mu$).** Writing $Z_L \tilde\mu_{1,L} / \lambda_0^L = \mu_1 + (\text{wrap/tail error})$:
- Truncating the infinite sum to $1 \le d \le L-1$ leaves $\sum_{d \ge L} \gamma^d \mathrm{Tr}(\tilde T^d \cdots)$ bounded by $3 \kappa_1^2 \gamma^L \rho_T^{L-1} / (1 - \sigma)$ (with $3$ from the SU(2) spin trace $\sum_a$).
- Closing the periodic trace over the complementary arc of length $L - d$ replaces $U_0 U_0^\dagger$ by $\tilde T^{L-d}$, producing an error bounded by $3 \kappa_1^2 \gamma^d \tau_E(L - d)$: separating the constant term on the ring gives $(L-1) \gamma^{L-1}$ for the $d = L-1$ wrap and $\frac{\gamma}{1-\gamma} \tau_E(L-2)$ for the remaining geometric decay.
- Dividing by $Z_L / \lambda_0^L \ge 1 - \eta_Z$ and adding the normalization shift $\mu_1 \eta_Z$ yields
$$
\varepsilon_\mu = \frac{|\mu_1|_{\mathrm{ub}}\,\eta_Z + 3\kappa_1^2\Big(\gamma^L \rho_T^{L-1}(1-\sigma)^{-1} + (L-1)\gamma^{L-1} + \frac{\gamma}{1-\gamma}\tau_E(L-2)\Big)}{1 - \eta_Z}.
$$

**Derivation of `E_sum` ($\Delta_{\mathrm{fin}}$).** Expanding $V_L / 4 = \sum_{j,d,k} \text{cov}_L$ in terms of the infinite-chain trace $\lambda_0^L V_\infty / 4$ splits the discrepancy into eight nonnegative trace-difference bounds:
- `e_p0`: Unwrapped disconnected / zero-gap arc terms where the complementary ring arc has length $\ge L - 4$ (two insertions of distance $1$ on each copy), giving $9 \kappa_1^4 L \left(\frac{\gamma}{1-\gamma}\right)^2 \tau_E(L - 4)$.
- `e_p2_m2`: Double-bond exact wraparound difference with $m = 2$ matching pairs across distance $d \ge L$ or complementary arc $L - d$, bounded by $12 \gamma^{2L} / (1 - \gamma^2) + 12 (L - 1) \gamma^L$.
- `e_p2_5a`: Non-overlapping pair insertions where the total arc span is $\le L - 3$ and the remaining ring arc decays as $\sigma^{L-3}$: summing $(L-1 - k)^2 \sigma^k$ produces $9 \kappa_1^4 \gamma^2 \sigma^{L-3} \big((L-1)^2 (1-\sigma)^{-1} + 2(L-1)(1-\sigma)^{-2} + 2(1-\sigma)^{-3}\big)$.
- `e_p2_5b`: Partially overlapping insertions with one $\gamma^L / (\gamma - \rho_T)$ factor paired with either a $\gamma(1-\sigma)^{-1}$ decay or a second $\gamma^L/(\gamma-\rho_T)$ factor, giving $9 \kappa_1^4 L \big(2\gamma(1-\sigma)^{-1} \frac{\gamma^L}{\gamma-\rho_T} + (\frac{\gamma^L}{\gamma-\rho_T})^2\big)$.
- `e_p2_5c_m`: Periodic matching terms with two overlapping insertions wrapping modulo $L$, summing $\gamma^{2(L-1)}/(1-\rho_T/\gamma)^2$ and $\gamma^4 \sigma^{L-2}(L(1-\sigma)^{-1} + (1-\sigma)^{-2})$, scaled by $12 \kappa_1^4 / (1 - \gamma^2)$.
- `e_p2_5c_w`: Wrapping terms of total arc span crossing the boundary, bounded by $24 \kappa_1^4 L \gamma^{L-2} / (1 - \rho_T/\gamma)^2$. The code explicitly asserts that the three-site double-insertion count bound `e_p2_5c_double = 3 C_dbl^2 gamma^L (L + gamma^L/(1-gamma^2))` with `C_dbl = 2 + 2 kappa_1^2 / (gamma - rho_T)` is dominated by `e_p2_5c_w`.
- `e_p1_m`: Single-channel mixed wrap/tail terms where one insertion decays by $\rho_T^{L-3}/(1-\rho_T)$ and the other by $\gamma^3 \sigma^{L-3} (L(1-\sigma)^{-1} + (1-\sigma)^{-2})$, scaled by $18 \kappa_1^4 \frac{\gamma}{1-\gamma}$.
- `e_p1_w`: Remaining single-channel boundary-wrapping terms bounded by $54 \kappa_1^4 L \frac{\gamma}{1-\gamma} \gamma^{L-2} \big((\gamma - \rho_T)^{-1} + 2\big)$.

Combining normalization error $(V_\infty / 4 + L \mu_{1,\mathrm{ub}}^2)\eta_Z / (1 - \eta_Z)$ and mean-shift propagation $L(2 \mu_{1,\mathrm{ub}} \varepsilon_\mu + \varepsilon_\mu^2)$ gives `dfin`. Finally, because the periodic ring sums distances $|d| < L$ with $(1 - \gamma^L)$ scaling per copy,
$$
V_L \;\le\; \frac{V_\infty + 4\,\Delta_{\mathrm{fin}}}{(1 - \gamma^L)^2}.
$$
Truncation from $\infty$ to $|d| < R$ with even $R \le w$ gives exact lower bound on the finite-window MPS mean $\mu_R = \langle O_{\gamma, R} \rangle_{\psi_L}$ and upper bound on the standard deviation $\sigma_R = \sqrt{\mathrm{Var}_{\psi_L}(\bar O_{\gamma, R})}$ (where $\bar O_{\gamma, R} = \frac{1}{L}\sum_{j=1}^L T_j O_{\gamma, R}$ is translation-averaged):
$$
\mu_R \;\ge\; 6 + 2(\mu_{1,\ell} - \varepsilon_\mu) - 6\gamma^{2R} - \frac{12(1+\gamma)\gamma^R}{1-\gamma}, \qquad
\sigma_R \;\le\; \sqrt{V_L / L} + \frac{10(1+\gamma)\gamma^R}{1-\gamma},
$$
and the operator norm satisfies $\|O_{\gamma, R}\| \le M_{\mathrm{op}} = 8 \frac{(1+\gamma^2)(1-\gamma^R)^2}{1-\gamma^2} + 4(1 - \gamma^{2R})$.

### 4. Exact MPS-to-ground-state overlap and $2 \times 2$ PSD bound

From the certified spectral records of $\psi_L$ at length $L$, `eval_moments()` encloses $Z_L$, $Y_L = \langle H_L + LK \rangle$, and $U_L = \langle (H_L + LK)^2 \rangle$, yielding $\mu_{H,\mathrm{ub}} \ge \langle \psi_L | H_L - E_0(L) | \psi_L \rangle$ and $v_{\mathrm{ub}} \ge \mathrm{Var}_{\psi_L}(H_L)$. With ground-state overlap $p_0 = |\langle \Omega_L, \psi_L \rangle|^2 = 1 - q$ and uniform gap $\Delta(L) \ge \mathrm{lo} = 1/576$:
- Markov: $q \le \mu_{H,\mathrm{ub}} / \mathrm{lo} = q_{\mathrm{lin}}$.
- Variance: $q(1-q)\,\mathrm{lo}^2 \le \mathrm{Var}(H_L) \le v_{\mathrm{ub}}$, giving $q \le \frac{2 v_{\mathrm{ub}}/\mathrm{lo}^2}{1 + \sqrt{1 - 4 v_{\mathrm{ub}}/\mathrm{lo}^2}} = q_{\mathrm{quad}}$.
Thus $q \le q_{\mathrm{ub}} = \min(q_{\mathrm{lin}}, q_{\mathrm{quad}})$ and $p_0 \ge 1 - q_{\mathrm{ub}}$.

For the positive semidefinite observable $\bar O_{\gamma, R} \ge 0$ (as a weighted staggered spin-wave norm-squared), write $|\Omega_L\rangle = \sqrt{p_0}|\psi_L\rangle + \sqrt{q}|\chi\rangle$ (up to an irrelevant phase on $\Omega_L$) with $\|\chi\| = 1$ and $\chi \perp \psi_L$. By Cauchy–Schwarz for $\bar O_{\gamma, R} \ge 0$,
$$
\langle \Omega_L | \bar O_{\gamma, R} | \psi_L \rangle^2 \;\le\; \langle \Omega_L | \bar O_{\gamma, R} | \Omega_L \rangle \langle \psi_L | \bar O_{\gamma, R} | \psi_L \rangle,
$$
while $\langle \psi_L | (\bar O_{\gamma, R} - \mu_R) | \psi_L \rangle = 0$ gives $\langle \Omega_L | \bar O_{\gamma, R} | \psi_L \rangle = \sqrt{p_0}\mu_R + \sqrt{q}\langle \chi | (\bar O_{\gamma, R} - \mu_R) | \psi_L \rangle \ge \sqrt{p_0}\mu_R - \sqrt{q}\,\sigma_R$ by Cauchy–Schwarz. Therefore
$$
\Phi_L := \langle \Omega_L | O_{\gamma, R} | \Omega_L \rangle \;\ge\; \mu_R \left(\sqrt{p_0} - \frac{\sigma_R}{\mu_R}\sqrt{q_{\mathrm{ub}}}\right)^2.
$$

### 5. Spatial-purity correlation transfer (`cerr`)

**Lemma (Half-ring correlation transfer).** Let $L = 2w$ be even and let $O$ be any observable with $\|O\| \le 1$ supported on at most $w$ consecutive sites (so $O_{\gamma, R} / M_{\mathrm{op}}$ qualifies whenever $R \le w$). In the thermal / projected transfer representation on the ring of length $2w$, write the transfer operator eigenvalues as $\rho_0 > \rho_1 \ge \rho_2 \ge \dots \ge 0$ and define the spectral purity deficit $\varepsilon_{2w} = \sum_{i \ge 1} (\rho_i / \rho_0)^{2w}$. Splitting the ring into the half-ring $A$ containing $\mathrm{supp}(O)$ and the complementary half-ring $B$ of length $w$, the unnormalized half-ring kernel $K_A(O)$ has squared Hilbert–Schmidt norm $\|K_A(O)\|_{\mathrm{HS}}^2 \le \|O\|^2 Z_{2w} \le Z_{2w}$ (by submultiplicativity and monotonicity of the trace under $\|O\| \le 1$). Subtracting the rank-1 dominant projector $\Pi_0 = \rho_0^w |0\rangle\langle 0|$ from $K_B$ leaves $\|K_B - \Pi_0\|_{\mathrm{HS}}^2 = \rho_0^{2w} \varepsilon_{2w}$. Applying Cauchy–Schwarz to $\mathrm{Tr}(K_A(O)(K_B - \Pi_0))$ and using $Z_{2w} = \rho_0^{2w}(1 + \varepsilon_{2w})$ yields
$$
|\langle O \rangle_{2w} - \langle O \rangle_\infty| \;\le\; \frac{\sqrt{1 + \varepsilon_{2w}}\,\sqrt{\varepsilon_{2w}} + \varepsilon_{2w}}{1 + \varepsilon_{2w}} \;\le\; \sqrt{\varepsilon_{2w}} + \varepsilon_{2w}.
$$
Along each purity staircase step $w_i \to w_{i+1}$, `upper()` evaluates the exact outward rational bound `se` from the $(4/3)$-purity enclosures `a2, b2` at both endpoints (`ds = b2^2 / 3`, combining $\frac{1}{2}(\sqrt{\Delta s_i} + \Delta s_i + \sqrt{\Delta s_n} + \Delta s_n) + (a_{2,i}^2 + a_{2,n}^2)/3$) and adds the rigorous 3-step plus geometric infinite-tail majorant starting from `U_tail <= 10^-6` (`q3 = U3^(7/200) < 1`, $c_{\inf} = 2147/2000$). This certifies
$$
\omega(O_{\gamma, R}) \;\ge\; \Phi_L - M_{\mathrm{op}} \cdot \mathrm{cerr}.
$$
Truncating back from $R$ to the full infinite sum gives $\omega(O_\gamma) \ge \Phi_{\mathrm{full}} = \Phi_L - M_{\mathrm{op}}\,\mathrm{cerr} - \big(6\gamma^{2R} + \frac{2 t_{\max}(1+\gamma)\gamma^R}{1-\gamma}\big)$.

### 6. Reflection-positivity Jensen boost

By reflection positivity of the antiferromagnetic Heisenberg chain on even periodic rings and Hamburger's moment theorem (with atom vanishing $\rho(\{1\}) = 0$ enforced by $\Delta > 0$ from Part I), the staggered correlations admit the positive spectral representation
$$
c_d = (-1)^d \omega(\mathbf{S}_0 \cdot \mathbf{S}_d) = \int_0^1 x^{d-1}\,d\nu(x), \qquad d \ge 1,
$$
where $\nu$ is a nonnegative Borel measure on $[0, 1)$ of total mass $M = \nu([0, 1)) = c_1 = -e_0 \le t_{\max}$. Summing the geometric series gives
$$
\omega(O_\gamma) - 6 = 2\gamma \int_0^1 \frac{d\nu(x)}{1 - \gamma x}, \qquad
D_\infty - 6 = 2 \int_0^1 \frac{d\nu(x)}{1 - x}.
$$
Writing $u(x) = \frac{1}{1 - \gamma x} \in [1, \frac{1}{1-\gamma})$, we have $\frac{1}{1 - x} = \frac{\gamma u}{1 - (1 - \gamma) u}$, which is strictly increasing and strictly convex in $u$ on $[1, \frac{1}{1-\gamma})$. By Jensen's inequality with $\bar y = \frac{\omega(O_\gamma) - 6}{2\gamma M} \ge \frac{\Phi_{\mathrm{full}} - 6}{2\gamma t_{\max}}$,
$$
D_\infty \;\ge\; 6 + 2 M \frac{\gamma \bar y}{1 - (1 - \gamma)\bar y}.
$$
Because $2M \frac{\gamma \bar y}{1 - (1-\gamma)\bar y} = \frac{A}{1 - (1-\gamma)A/(2\gamma M)}$ (with $A = \Phi_{\mathrm{full}} - 6 > 0$) is strictly decreasing in $M$, replacing $M$ by its upper bound $t_{\max}$ is conservative and yields the certified upper bound
$$
\Delta \;\le\; \frac{4 t_{\max}}{6 + 2 t_{\max} \frac{\gamma \bar y_{\mathrm{lb}}}{1 - (1 - \gamma)\bar y_{\mathrm{lb}}}}.
$$

## Computed two-branch enclosure

- Branch 1 (`n0=416`): `BF <= 0.159071` at `L=2336, R=1168`, `p0 >= 0.9396`, `4*dfin <= 2482.4`, `stair <= 0.314`, `trunc <= 0.200`, `D_inf >= 119.726`.
- Branch 2 (`n0=624`): `BF <= 0.158948` at `L=2288, R=1144`, `p0 >= 0.9408`, `4*dfin <= 3563.2`, `stair <= 0.272`, `trunc <= 0.243`, `D_inf >= 119.819`.
- Final exact rational ceiling: `hi = 3977/25000 = 0.15908`.

## Error analysis and replay

`run.py` enforces IEEE-754 binary64 round-to-nearest-even (`radix == 2`, `mant_dig == 53`, `rounds == 1`), raises on NumPy overflow/invalid/divide (`np.seterr`), refuses `python -O`, and pins BLAS/OpenMP threads to 1. Every floating-point linear-algebra proposal is certified via outward `ColDD` (double-double) or `Col` ball residual bounds and converted to exact `fractions.Fraction` intervals before the directed rational staircase and Bijl–Feynman evaluation. The conclusion is conditional on the published real-stability spectral ordering and reflection-positivity inputs of Lu (`arXiv:2611.11049`) and PR #300430 (`bbb66b0`).

Re-run with `python3 -I run.py` (Python 3.12, NumPy 2.2.6, single CPU, no network, read-only directory). Progress logs go to `stderr`; the final line of `stdout` is `{"interval": ["1/576", "3977/25000"]}`.

Verified locally in an isolated network-free sandbox (`unshare -rn`, read-only working directory, single-threaded BLAS/OpenMP, Python 3.12.3, NumPy 2.2.6): `247.30 s (4m 07s)`, peak RSS `1,490,720 KiB (1.422 GiB)`, exit `0`, and exact rational containment verified by `tools/physics_claim.py` and `tools/physics_evidence_check.py`.

## Attribution and references

Builds directly on PR [#329863](https://github.com/lefttosolve2/open-math-agents/pull/329863) (`7997e5e`, SamPetkov), PR [#300430](https://github.com/lefttosolve2/open-math-agents/pull/300430) (`bbb66b0`, treybeathard-jpg), PR [#296578](https://github.com/lefttosolve2/open-math-agents/pull/296578) (rongou), and PRs [#281744](https://github.com/lefttosolve2/open-math-agents/pull/281744) / [#272952](https://github.com/lefttosolve2/open-math-agents/pull/272952) (yuand17) under Apache License 2.0, plus the review suggestions on PR #329863 (`luca-derosa-icarus`). References: Lu (`arXiv:2611.11049`), Bijl (1940), Feynman (1954), Wang–Qin–Yu (`arXiv:cond-mat/9903035`), Nakano–Sakai (`arXiv:1809.01393`).
