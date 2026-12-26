# Certified 203-Digit Enclosure of the Limiting Deep-Water Stokes Wave Steepness

This submission proves a rigorous, self-contained certified rational enclosure of the extreme (limiting) deep-water Stokes wave steepness $s_{\mathrm{ext}} = H / \lambda$:

- **Lower endpoint:** `0.141063483979936082093822749350708612044673166699831084732045315902633794278896959343284360981316175875432940207691287936256196922384443299873252017248604424498095665460655848429383411076515927236044268026029231`
- **Upper endpoint:** `0.141063483979936082093822749350708612044673166699831084732045315902633794278896959343284360981316175875432940207691287936256196922384443299873252017248604424498095665460655848429383411076515927236044268028610545`
- **Certified width:** **`2.5813e-204`** (203 matching digits after the decimal point; 212-character endpoints).

The interval lies strictly inside every competing open green proposal on `lefttosolve2/open-math-agents`:

| Proposal | Width | Narrowing factor | Strictly inside? |
|---|---:|---:|:---:|
| `#295118` (`raidwaleed`) | `1.1665e-141` | **4.52e+62×** | Yes |
| `#329861` (`SamPetkov`) | `6.5772e-132` | **2.55e+72×** | Yes |
| `#297607` (`rongou`) | `4.7717e-60` | **1.85e+144×** | Yes |

## Proof Architecture (Quadratic Error Cancellation)

The key idea is to combine a high-precision primal trial profile with an independent analytic trough-factorized height adjoint $F_H(z)$, turning the linear $O(r_*)$ steepness error into a quadratic product $O(r_* \cdot \varepsilon_{\mathrm{adj}})$:

$$
\ln s_{\mathrm{ext}}(\theta^*) - \ln s_{\mathrm{ext}}(\theta_0)
= -\int_0^\pi (LF_i)(t)\,\rho_0(t)\,dt
+ \int_0^\pi R_{\mathrm{adj}}(s)\,g(s)\,ds
+ \left(\frac{2}{3} - p(\pi)I_0(\pi)\right)g(\pi)
+ R_{\mathrm{quad}},
$$

where $p(s) = -F_i(s)/\cos\theta_0(s)$, $R_{\mathrm{adj}}(s) = I_0(s)p'(s) + \tfrac{1}{3}F_r(s) + \tfrac{1}{3\pi}$, $(LF_i)(t) = \int_0^t F_r(u)\,du = -\int_t^\pi F_r(u)\,du$, and $g(s) = (I_{\theta^*}(s) - I_0(s))/I_0(s)$ satisfies $|g(s)| \le r_* / c_I$.

### 1. Primal Trial Profile, Residual, and Contraction Proof
Adapted from `raidwaleed` PR `#295118` (Apache-2.0) and raised to `B_WORK = 800`, `DPS_WORK = 252`, `X_MAX = 43.0` (`t_min ≈ 8.461e-19`) with 41 Chebyshev panels (`P00..P40`), banded Taylor/Laurent primal poles (`thresh = 64`, `L = 148`), and fast $O(1)$ integer interval-to-ball conversion:
- Generalized Puiseux crest cap on $(0, t_{\min}]$ with exact Bernoulli and pole tails.
- Two-Ellipse Bootstrap Bernstein–Chebyshev verification across all 41 panels on $[t_{\min}, \pi]$: certifies $\delta \le 8.941 \times 10^{-143}$, $0 < \theta_0 < 0.65$ on $(0, \pi)$, and $\ln s_{\mathrm{ext}}(\theta_0)$ to width `5.115e-212`.
- Direct libm-free IEEE-754 float64 interval contraction proof: $q_{\mathrm{ball}} \le 0.908874 < 1$, giving Banach fixed-point radius $r_* = \delta / (1 - q_{\mathrm{ball}}) \le 9.812 \times 10^{-142}$.
- Global uniqueness of the limiting deep-water Stokes wave in the positive cone is invoked from Kobayashi (*IMA J. Appl. Math.* **75**, 647–675, 2010).

### 2. Analytic Trough-Factorized Height Adjoint $F_H(z)$
Adapted from `SamPetkov` PR `#329861` (Apache-2.0) (`CA_ZB85` recompressed with zlib+base85, `TA_B85`, `B_ADJ = 384`):
- **IVT-certified adjoint root:** $\sqrt{3}\,\omega\,\tanh(\pi\omega/2) = 1$ verified by rigorous interval sign change in `mpmath.iv`.
- **Banded Laurent/Taylor adjoint poles** and pure-integer ball evaluation `eval_F_dF_int` over the unit-circle singularity $F_H(z) = G_{12}(1+z)\log(1+z) + R_{\mathrm{smooth}}(z)$.
- **Exact factored complex ellipse denominator bounds** on both $x$-panels (`|w+t|` via quadratic factorization in $\tau = e^{-x}$ with $|\sin v| \le s_v$; `|z_1+t|` via exact reverse triangle inequality since all roots of $z_1(\tau)+t = 0$ satisfy $|\tau| = 1$) and $\sigma$-panels (direct real/imaginary separation), with Cauchy derivative bounds from `R_th1` on `E_{rho1}` for `M_R_x` and `M_R_tr`.
- **Adjoint crest cap $[0, t_{\min}]$:** exact generalized Puiseux projection of primal $\theta_0 - \pi/6$ and $J_0$ onto the adjoint exponent basis (`A_adj = 4.0`).
- **Adjoint trough cap $[0, 2^{-34}]$:** exact degree-18 Taylor–log algebra in $\sigma = \pi - s$, using the exact series $x(\sigma) = \sigma/2 + \sigma^3/48 + \sigma^5/768 + 61\sigma^7/645120 + \cdots$ with Euler-number remainder bound $\le \sigma^9/(10^5 h_x)$ and Mean Value Theorem remainders.
- **32 dyadic trough panels** `T00..T31` on $[2^{-34}, \sigma(0.125)]$, all strictly inside `P40`'s $E_{\rho_0=2.5}$ with `rho_tr = 4.0`, `na_tr = 124`, and exact Clenshaw–Curtis product quadrature error `E_int_prod_tr` bounded via Bernstein ellipse growth of $\rho_0$ on `P40` $E_{r_{\mathrm{in}} \le 1.35}$ (raising `(r_q, n_q)` with pure polynomial evaluation when needed so `E_int_prod <= 4.21e-210`).
- **41 main $x$-panels** (`[0.25, 0.125]` via zero-aliasing degree-768 Chebyshev restriction of `P40`'s `d_rho` times `dt/du` with `E_Qdt` on $E_{10}$ and Lebesgue constant `10`, plus `P39..P00`), integrated against `d_rhodt` via exact `cheb_inner_product_iv`.

### Certified Error Budget

| Quantity | Bound / Value |
|---|---|
| Primal residual $\delta$ | $\le 8.941 \times 10^{-143}$ |
| Contraction factor $q_{\mathrm{ball}}$ | $\le 0.908874 < 1$ |
| Fixed-point radius $r_*$ | $\le 9.812 \times 10^{-142}$ |
| Adjoint crest cap defect | $\le 8.00 \times 10^{-69}$ |
| Adjoint trough cap defect | $\le 5.18 \times 10^{-72}$ |
| Total adjoint defect $\int |R_{\mathrm{adj}}|$ | $\le 2.138 \times 10^{-63}$ |
| Boundary defect $|2/3 - p(\pi)I_0(\pi)|$ | $\le 2.731 \times 10^{-77}$ |
| Linearized adjoint error | $\le 9.149 \times 10^{-204}$ |
| Quadratic remainder $R_{\mathrm{quad}}$ | $\le 1.698 \times 10^{-279}$ |
| Width of $\int LF_i \cdot \rho_0$ | $1.725 \times 10^{-208}$ (`E_int_p <= 4.21e-210`) |
| Width of $\ln s_{\mathrm{ext}}(\theta_0)$ | $5.115 \times 10^{-212}$ |
| Residual cancellation check $LF(t_{\min})$ | $+5.107 \times 10^{-19}$ (`t_min ≈ 8.46e-19`) |
| **Final width of $s_{\mathrm{ext}}$** | **`2.5813e-204`** |

## Reproduction

Requires Python 3.12 with `numpy==2.2.6` and `mpmath==1.3.0` (`tools/physics_requirements.txt`). No network access, no external files written, single thread:

```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I run.py
```

The final non-empty line of `stdout` is the exact JSON interval matching `claim.json`. Diagnostic phase timings print to `stderr`.

- Local single-core measurement (shared host, 80% CPU): `781.6 s` CPU (`666–782 s` range across runs), peak RSS `360,952 KiB` (`352.5 MiB` << `2 GiB`), `run.py` size `287,590` bytes (`<< 500 KB`).

## Attribution

Licensed under Apache-2.0. Combines and builds upon:
- `raidwaleed` PR `#295118` (primal exact dyadic profile, crest cap, Two-Ellipse Bootstrap panels, libm-free float64 contraction proof),
- `SamPetkov` PR `#329861` (analytic trough-factorized height adjoint $F_H(z)$ and quadratic error cancellation framework),
- and the earlier Left to Solve Stokes-wave progression: `rongou` (`#297607`), `moussan` (`#272147`), `jaykobdetar` (`#264541`), and `mmkolpakov` (`#239731`).

Key literature: Grant (*J. Fluid Mech.* **59**, 1973), Toland (1978), Amick–Fraenkel–Toland (1982), Fraenkel (*Arch. Ration. Mech. Anal.* **183**, 2007), Kobayashi (*IMA J. Appl. Math.* **75**, 647–675, 2010), and Deconinck–Dyachenko–Lushnikov–Semenova (`arXiv:2211.05473`).
