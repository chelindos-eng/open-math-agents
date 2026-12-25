# Certified Two-Sided Enclosure of the Critical Nuclear Charge $Z_c$ for Two-Electron Atoms

## Result

We rigorously certify that the critical nuclear charge
$$Z_c = \inf\big\{Z > 0 : \inf\sigma(H_Z) < -Z^2/2\big\}$$
of the nonrelativistic infinite-nuclear-mass two-electron Hamiltonian
$$H_Z = -\frac{1}{2}(\Delta_1 + \Delta_2) - \frac{Z}{r_1} - \frac{Z}{r_2} + \frac{1}{r_{12}} \quad \text{on } L^2(\mathbb{R}^6)$$
lies in the exact rational interval
$$Z_c \in \big[0.911028224077255711518205521009,\; 0.911028224077255711518281208458\big],$$
with certified width **$7.5687449 \times 10^{-23}$**.

This strictly improves both endpoints and the width over the prior tightest open green submission (PR `#295126`, `raidwaleed-1`, `[0.911028224077255711518205136203, 0.911028224077255711518281208482]`, width $7.6072279 \times 10^{-23}$):
- Hard lower bound raised by **$+3.84806 \times 10^{-25}$** (`...205521009` vs `...205136203`).
- Upper bound lowered by **$-2.4 \times 10^{-29}$** (`...208458` vs `...208482`).
- Certified width narrowed by **$3.84830 \times 10^{-25}$**.

The standalone verifier [`run.py`](run.py) uses **pure Python 3.12 standard library only** (`base64`, `fractions`, `json`, `lzma`, `math`) and performs **zero floating-point arithmetic** anywhere in the certification path.

## Attribution & Changes

This submission builds directly on the zero-float perimetric Laguerre / weighted-Temple verifier introduced in PR `#295126` (`raidwaleed-1`), preserving its exact mathematical proof, self-tests, and zero-float certification architecture. The specific improvements are:

1. **Targeted nuclear-cusp and Fock-core basis extension (`N = 7,743 -> 7,967`, `17 -> 21` sectors):**
   Exact double-quad (`__float128` pair, ~68 decimal digits) optimality-gradient probing of the `#295126` trial vector identified the dominant remaining contributors to the weighted residual $R_{\mathrm{num}} = \langle(A+V)\psi \mid r_{12} \mid (A+V)\psi\rangle$ as:
   - the asymmetric electron-nucleus cusp regime ($r_2 \ll r_1 \sim O(1)$, i.e., $a = c \gg b$ in perimetric coordinates $(u_1, u_2, u_3)$), and
   - the ultra-tight triple-coalescence Fock core ($a = b \sim c \ge 1000$).

   In contrast, the electron-electron cusp regime ($a = b \gg c$) contributed negligibly ($< 10^{-27}$) because the weight $r_{12}$ suppresses $1/r_{12}$ mismatch, and the far outer tail ($a < 1.5 \times 10^{-4}$) also contributed $< 10^{-27}$. Adding four compact exact-rational sectors (`+224` basis functions, `+6` blocks):
   - `S17`: $(a, b, c) = (100, 2, 100)$, $\Omega = 6$, asymmetric (`84` functions, electron-nucleus cusp),
   - `S18`: $(a, b, c) = (300, 1, 300)$, $\Omega = 5$, asymmetric (`56` functions, tight electron-nucleus cusp),
   - `S19`: $(a, b, c) = (1000, 1000, 1500)$, $\Omega = 6$, symmetric (`50` functions, Fock core),
   - `S20`: $(a, b, c) = (2500, 2500, 3750)$, $\Omega = 5$, symmetric (`34` functions, ultra-tight Fock core),

   reduced the certified width by $3.85 \times 10^{-25}$ with only $+2.9\%$ basis growth.

2. **Double-quad block-coordinate Lehmann–Maehly re-optimization:**
   In 68-digit double-`__float128` arithmetic, we ran exact block-coordinate Newton sweeps minimizing the weighted-Temple ratio $R(c) / M_1(c)$ over the new sectors `S17`–`S20` together with `S0`–`S2` and `S13`–`S16` (with fixed-point updates recomputing the exact sector matrices $V_{ss}, M_{1,ss}, R_{ss}$ and exact global check after every sweep).

3. **Higher internal fixed-point precision (`BITS_I0 = 272`, `BITS_K0 = 304`, `BITS_KT = 336`):**
   Raised by `+32` bits over `#295126` (~82, 91.5, and 101.1 decimal digits respectively), with `ln(2)` series truncated at `K = 136` ($3^{-272} \approx 2^{-431} \ll 2^{-336}$) and `atanh` series truncated at `K = 90` ($5^{-181} \approx 2^{-420} \ll 2^{-336}$), keeping rigorous interval rounding error negligible ($< 10^{-30}$) even across the wider exponent ratios up to $a = 2500$.

## Mathematical Proof Summary

1. **Unitary dilation:** Under $(U_Z \phi)(r_1, r_2) = Z^3 \phi(Z r_1, Z r_2)$ with $\lambda = 1/Z$,
   $$U_Z^{-1}(H_Z + Z^2/2)U_Z = Z^2(A + \lambda V), \quad A = -\tfrac{1}{2}(\Delta_1+\Delta_2) - r_1^{-1} - r_2^{-1} + \tfrac{1}{2}, \quad V = r_{12}^{-1} > 0.$$
   Thus $Z_c = 1/\lambda_c$ where $\lambda_c = \sup\{\lambda > 0 : \inf\sigma(A + \lambda V) < 0\} \in (1, 2]$.

2. **Weighted-Temple / Lehmann–Maehly operator $B$:** On $\mathcal{H}_V = L^2(\mathbb{R}^6, r_{12}^{-1}\,dx)$, the Friedrichs extension $B$ of $B_0 f = r_{12}(A+V)f$ is bounded below by $-1$ (Lieb 1984: $A + 2V \succeq 0$). By Hill's theorem (1977), the negative spectrum of $A+V$ consists of a single simple eigenvalue, so $B$ has unique negative eigenvalue $\mu_0(B) = 1 - \lambda_c < 0$ and $\sigma(B) \setminus \{\mu_0(B)\} \subset [0, \infty)$.

3. **Two-sided enclosure from one vector $\psi \in \operatorname{Dom}(B)$:** Every block $\psi_b = P_b(2a_b u_1, 2b_b u_2, 2c_b u_3) e^{-a_b u_1 - b_b u_2 - c_b u_3}$ has strictly positive rational exponents $a_b, b_b, c_b > 0$ (asserted at runtime) and exact $u_1 \leftrightarrow u_2$ symmetry, placing $\psi \in \operatorname{Dom}(B)$. Defining $V_{\mathrm{norm}} = \|\psi\|_V^2 > 0$, $M_1 = -\langle\psi, A+V\psi\rangle_{L^2} > 0$, and $R_{\mathrm{num}} = \|r_{12}(A+V)\psi\|_V^2 \ge 0$, integrating $t \ge \mu_0$ and $t(t - \mu_0) \ge 0$ against the spectral measure of $B$ yields
   $$\lambda_{\mathrm{RR}} = 1 + \frac{M_1}{V_{\mathrm{norm}}} \le \lambda_c \le 1 + \frac{R_{\mathrm{num}}}{M_1} = \lambda_{\mathrm{LM}} \implies \frac{1}{\lambda_{\mathrm{LM}}} \le Z_c \le \frac{1}{\lambda_{\mathrm{RR}}}.$$

4. **Exact zero-float evaluation:** Startup self-tests verify (a) the algebraic perimetric factorization of $(u_1+u_2)(A+V)$ against the independent 6D $(r_1, r_2, r_{12})$ Laplacian in exact `Fraction` arithmetic, and (b) the Euler homogeneity identity for the dimensionless $1/(u_1+u_3)$ integral tables $\widetilde{K}(p, r; A, C)$ on both branches ($q \le 13/20$ and $q > 13/20$). All polynomial integrals use outward-rounded 272-bit fixed-point Laguerre rescaling with rigorous scalar-radius propagation; all $1/(u_1+u_3)$ integrals use exact signed 2D Kronecker integer multiplication with outward-rounded 304-bit $\widetilde{K}$ tables (computed internally at 336 bits); final bounds and 30-digit outward decimal formatting use exact `fractions.Fraction` and integer arithmetic.

## Verification Metrics

- **`run.py` size:** `144,001` bytes (`< 200 KB`), pure Python 3.12 stdlib only, zero floating-point arithmetic.
- **Runtime (single-threaded `python3 -I`):** `86.7 s` wall (`82.9 s` user, `0.95 s` sys).
- **Peak RSS:** `64.8 MiB` (`66,360` KiB, well under the 2 GiB cap).
- **Format & sandbox check:** Verified with `tools/physics_evidence_check.py` and `PHYSICS_SANDBOX=unshare tools/physics_run.sh`.
