# Certified Ground-State Energy of the Sherrington–Kirkpatrick Model

## Problem and Conventions

For independent standard Gaussian couplings $(g_{ij})_{1 \le i < j \le N}$ and spins $\sigma \in \{-1, 1\}^N$, let
$$H_N(\sigma) = \frac{1}{\sqrt{N}} \sum_{1 \le i < j \le N} g_{ij}\sigma_i\sigma_j, \qquad P_* = \lim_{N\to\infty} \frac{1}{N} \max_{\sigma \in \{-1,1\}^N} H_N(\sigma).$$
The covariance satisfies $\mathbb{E}[H_N(\sigma)H_N(\tau)] = N \xi(\frac{1}{N}\langle \sigma, \tau \rangle) - \frac{1}{2}$ with mixture $\xi(t) = \frac{1}{2} t^2$, so $\xi''(t) \equiv 1$.

By the zero-temperature Parisi formula (Auffinger–Chen, *Ann. Probab.* 45 (2017), `arXiv:1606.05335`, Theorem 1),
$$P_* = \inf_{\gamma \in \mathscr{U}} \mathcal{P}(\gamma), \qquad \mathcal{P}(\gamma) = \Phi_\gamma(0, 0) - \frac{1}{2}\int_0^1 t\,\gamma(t)\,dt,$$
where $\mathscr{U}$ is the set of nonnegative nondecreasing right-continuous functions $\gamma : [0, 1) \to [0, \infty)$ with $\int_0^1 \gamma(t)\,dt < \infty$, and $\Phi_\gamma : [0, 1] \times \mathbb{R} \to \mathbb{R}$ solves the backward Parisi PDE
$$\partial_t \Phi_\gamma + \frac{1}{2}\big(\partial_{xx}\Phi_\gamma + \gamma(t)\,(\partial_x\Phi_\gamma)^2\big) = 0, \qquad \Phi_\gamma(1, x) = |x|.$$

Both bounds below are computed in rigorous interval arithmetic using `mpmath.iv` with outward rounding to exact decimal endpoints.

---

## 1. Certified Lower Bound

We prove the elementary closed-form bound
$$P_* \ge \frac{2}{\pi}\int_0^{\pi/2} \sqrt{\cos\theta}\,d\theta = \frac{1}{\pi} B\!\left(\frac{1}{2}, \frac{3}{4}\right) \approx 0.7627597635\ldots$$

### Proof (self-contained HJB / Itô verification)

Let $\mathsf{SF}_+ \subset \mathscr{U}$ denote the class of bounded, nonnegative, nondecreasing, piecewise-constant right-continuous functions on $[0, 1)$.

**Step 1 (Dual inequality for $\gamma \in \mathsf{SF}_+$).**
Following El Alaoui–Montanari–Sellke (*Ann. Probab.* 49 (2021), `arXiv:2001.00904`, Section 4 and Proposition 7.1), fix any $\gamma \in \mathsf{SF}_+$, define $\nu(t) := \int_t^1 \gamma(s)\,ds$, let
$$\Phi_\gamma^*(t, z) := \inf_{x \in \mathbb{R}}\big\{\Phi_\gamma(t, x) - xz\big\}, \qquad (t, z) \in [0, 1] \times (-1, 1),$$
be the concave conjugate of $\Phi_\gamma(t, \cdot)$, and set
$$V(t, z) := \Phi_\gamma^*(t, z) - \frac{1}{2}\nu(t)z^2 - \frac{1}{2}\int_t^1 \nu(s)\,ds.$$
Key properties (Lemma 7.2 of `arXiv:2001.00904`, elementary from the Hopf–Cole representation on each constant piece of $\gamma$):
1. $\Phi_\gamma(t, \cdot)$ is even, smooth, strictly convex ($\partial_{xx}\Phi_\gamma > 0$), and satisfies $\partial_x\Phi_\gamma(t, \mathbb{R}) = (-1, 1)$ for every $t \in [0, 1)$.
2. On each subinterval $[a, b) \subset [0, 1)$ where $\gamma$ is constant, $\Phi_\gamma \in C^{1,2}([a, b) \times \mathbb{R})$, and $\Phi_\gamma, \partial_x\Phi_\gamma$ are continuous across the finitely many jumps of $\gamma$.
3. At $t = 0$, by evenness and convexity of $\Phi_\gamma(0, \cdot)$ and Fubini's theorem,
   $$V(0, 0) = \inf_{x \in \mathbb{R}}\Phi_\gamma(0, x) - \frac{1}{2}\int_0^1 \nu(s)\,ds = \Phi_\gamma(0, 0) - \frac{1}{2}\int_0^1 s\,\gamma(s)\,ds = \mathcal{P}(\gamma).$$
4. On any constant piece $[a, b)$ of $\gamma$ and $z \in (-1, 1)$, let $x = x(t, z)$ be the unique solution of $\partial_x \Phi_\gamma(t, x) = z$. Then $\partial_t\Phi_\gamma^*(t, z) = \partial_t\Phi_\gamma(t, x)$, $\partial_z\Phi_\gamma^*(t, z) = -x$, $\partial_{zz}\Phi_\gamma^*(t, z) = -1/\partial_{xx}\Phi_\gamma(t, x)$, and $\nu'(t) = -\gamma(t)$. Hence
   $$\partial_t V = \partial_t\Phi_\gamma + \frac{1}{2}\gamma(t) z^2 + \frac{1}{2}\nu(t), \qquad \partial_{zz} V = -\frac{1}{\partial_{xx}\Phi_\gamma} - \nu(t).$$
   Since $\nu(t) + \partial_{zz} V = -1/\partial_{xx}\Phi_\gamma < 0$, for every $\lambda \in \mathbb{R}$ we have
   $$\lambda + \frac{\lambda^2}{2}\big(\nu(t) + \partial_{zz} V\big) \le \sup_{\lambda \in \mathbb{R}}\left\{\lambda - \frac{\lambda^2}{2\,\partial_{xx}\Phi_\gamma}\right\} = \frac{1}{2}\partial_{xx}\Phi_\gamma.$$
   Adding $\partial_t V - \frac{1}{2}\nu(t)$ and using the Parisi PDE $\partial_t\Phi_\gamma + \frac{1}{2}(\partial_{xx}\Phi_\gamma + \gamma z^2) = 0$ yields the HJB inequality
   $$\partial_t V(t, z) + \frac{\lambda^2}{2}\partial_{zz} V(t, z) \le \frac{1}{2}\nu(t)(1 - \lambda^2) - \lambda \qquad \forall \lambda \in \mathbb{R}, \; t \in [a, b), \; z \in (-1, 1).$$
5. Since $\partial_{xx}\Phi_\gamma \ge 0$ and $\gamma \ge 0$, we have $\partial_t\Phi_\gamma \le 0$ everywhere, so $\Phi_\gamma(t, x) \ge \Phi_\gamma(1, x) = |x|$ for all $(t, x) \in [0, 1] \times \mathbb{R}$. Consequently $\Phi_\gamma^*(t, z) \ge \inf_{x}(|x| - xz) = 0$ for all $|z| \le 1$, and thus
   $$V(t, z) \ge -\frac{1}{2}\nu(t) - \frac{1}{2}\int_t^1 \nu(s)\,ds \qquad \forall t \in [0, 1], \; |z| \le 1.$$

**Step 2 (Replica-symmetric test martingale).**
Fix $t_* \in (0, 1)$ and $R > 0$. On a standard Brownian space $(B_t)_{t \in [0,1]}$, set
$$s(t) := \sin\!\left(\frac{\pi}{2} t\right), \qquad Y_t := \int_0^t \sqrt{s'(r)}\,dB_r = \int_0^t \sqrt{\frac{\pi}{2}\cos\!\left(\frac{\pi}{2} r\right)}\,dB_r.$$
Then $(Y_t)$ is a centered continuous Gaussian martingale with $\mathrm{Var}(Y_t) = s(t) < 1$ on $[0, t_*]$. Define
$$M_t := \operatorname{erf}\!\left(\frac{Y_t}{\sqrt{2(1 - s(t))}}\right), \qquad u_t := \sqrt{\frac{\cos(\frac{\pi}{2} t)}{1 - s(t)}}\,\exp\!\left(-\frac{Y_t^2}{2(1 - s(t))}\right).$$
Since $g(s, y) := \operatorname{erf}(y / \sqrt{2(1-s)}) = \mathbb{E}[\operatorname{sgn}(y + \sqrt{1-s}\,Z)]$ satisfies $\partial_s g + \frac{1}{2}\partial_{yy} g = 0$ and $\partial_y g(s, y) = \sqrt{\frac{2}{\pi(1-s)}}\exp(-\frac{y^2}{2(1-s)})$, Itô's formula gives $M_0 = 0$ and
$$dM_t = \partial_y g(s(t), Y_t)\,\sqrt{s'(t)}\,dB_t = u_t\,dB_t \qquad \text{for } t \in [0, t_*].$$
On $[0, t_*]$, $u_t$ is uniformly bounded: $0 < u_t \le \sqrt{\frac{1}{1 - s(t_*)}}$. Moreover, since $Y_t \sim \mathcal{N}(0, s(t))$ and $\cos(\frac{\pi}{2} t) = \sqrt{1 - s(t)^2}$, direct Gaussian integration yields
$$\mathbb{E}[u_t] = \sqrt{\frac{\cos(\frac{\pi}{2} t)}{1 - s(t)}}\cdot\sqrt{1 - s(t)} = \sqrt{\cos\!\left(\frac{\pi}{2} t\right)},$$
$$\mathbb{E}[u_t^2] = \frac{\cos(\frac{\pi}{2} t)}{1 - s(t)}\cdot\sqrt{\frac{1 - s(t)}{1 + s(t)}} = \frac{\cos(\frac{\pi}{2} t)}{\sqrt{1 - s(t)^2}} = 1.$$

Now let $\tau_R := \inf\{t \in [0, t_*] : |Y_t| \ge R\} \wedge t_*$. On $[0, \tau_R]$, $|M_t|$ is bounded away from $\pm 1$, so $\partial_z V(t, M_t) u_t$ is uniformly bounded and the stochastic integral has zero expectation. Applying Itô's formula to $V(t, M_t)$ on $[0, \tau_R]$ (splitting at the finitely many jump times of $\gamma$, across which $V$ is continuous) and using property (4) gives
$$V(0, 0) \ge \mathbb{E}[V(\tau_R, M_{\tau_R})] + \mathbb{E}\int_0^{\tau_R} u_t\,dt + \frac{1}{2}\mathbb{E}\int_0^{\tau_R} \nu(t)(u_t^2 - 1)\,dt.$$
Using property (5) together with $\nu(t) \le \nu(0) \le \|\gamma\|_\infty$ and $\nu(t) \le \|\gamma\|_\infty(1 - t)$,
$$\mathbb{E}[V(\tau_R, M_{\tau_R})] \ge -\frac{1}{2}\|\gamma\|_\infty\Big((1 - t_*) + \frac{1}{2}(1 - t_*)^2\Big) - \|\gamma\|_\infty\,\mathbb{P}(\tau_R < t_*).$$
Since $\tau_R \uparrow t_*$ almost surely as $R \to \infty$ (with $\mathbb{P}(\tau_R < t_*) \to 0$) and $u_t$ is uniformly bounded on $[0, t_*]$, letting $R \to \infty$ by dominated convergence yields
$$\mathcal{P}(\gamma) = V(0, 0) \ge \int_0^{t_*} \mathbb{E}[u_t]\,dt + \frac{1}{2}\int_0^{t_*} \nu(t)\big(\mathbb{E}[u_t^2] - 1\big)\,dt - \frac{1}{2}\|\gamma\|_\infty\Big((1 - t_*) + \frac{1}{2}(1 - t_*)^2\Big)$$
$$= \int_0^{t_*} \sqrt{\cos\!\left(\frac{\pi}{2} t\right)}\,dt - \frac{1}{2}\|\gamma\|_\infty\Big((1 - t_*) + \frac{1}{2}(1 - t_*)^2\Big).$$
For each fixed $\gamma \in \mathsf{SF}_+$, letting $t_* \to 1^-$ gives
$$\mathcal{P}(\gamma) \ge \int_0^1 \sqrt{\cos\!\left(\frac{\pi}{2} t\right)}\,dt = \frac{2}{\pi}\int_0^{\pi/2}\sqrt{\cos\theta}\,d\theta = \frac{1}{\pi} B\!\left(\frac{1}{2}, \frac{3}{4}\right).$$

**Step 3 (Density in $\mathscr{U}$).**
Every $\gamma \in \mathscr{U}$ is the pointwise nondecreasing limit of step functions $\gamma_n \in \mathsf{SF}_+$ with $\gamma_n \to \gamma$ in $L^1([0, 1])$, and $\mathcal{P}$ is continuous on $\mathscr{U}$ with respect to the $L^1$ norm (Auffinger–Chen 2017, `arXiv:1606.05335`; El Alaoui–Montanari–Sellke 2021, `arXiv:2001.00904`, Section 6.1). Taking the infimum over $\gamma \in \mathscr{U}$ gives
$$P_* \ge \frac{2}{\pi}\int_0^{\pi/2}\sqrt{\cos\theta}\,d\theta.$$

**Step 4 (Rigorous numerical lower enclosure).**
The integrand $f(\theta) = \sqrt{\cos\theta}$ is continuous on $[0, \pi/2]$ ($f(0) = 1$, $f(\pi/2) = 0$) and strictly concave on $(0, \pi/2)$ since
$$f''(\theta) = -\frac{1 + \cos^2\theta}{4(\cos\theta)^{3/2}} < 0.$$
Therefore the trapezoidal rule on any uniform partition $\theta_j = \frac{j\pi}{2N}$ ($j = 0, \dots, N$) strictly underestimates the integral:
$$\frac{2}{\pi}\int_0^{\pi/2}\sqrt{\cos\theta}\,d\theta > \frac{2}{\pi}\cdot\frac{\pi}{4N}\left(1 + 2\sum_{j=1}^{N-1}\sqrt{\cos\theta_j}\right).$$
`run.py` evaluates this sum in `mpmath.iv` at `dps = 28` and takes the lower endpoint rounded down to an exact decimal string.

---

## 2. Certified Upper Bound

By Auffinger–Chen (2017, Theorem 1), for any explicit step function $\gamma(t) = m_k$ on $[t_k, t_{k+1})$ with exact rationals $0 = t_0 < t_1 < \dots < t_K = 1$ and $0 < m_0 \le m_1 \le \dots \le m_{K-1}$,
$$P_* \le \mathcal{P}(\gamma) = \Phi_\gamma(0, 0) - \frac{1}{4}\sum_{k=0}^{K-1} m_k\big(t_{k+1}^2 - t_k^2\big).$$
`run.py` uses an explicit 16-step rational profile (`TS_FRAC`, `MS_FRAC`, monotonicity asserted at runtime) and encloses $\Phi_\gamma(0, 0)$ from above via backward induction on the exact Hopf–Cole operator
$$(T_{m, \Delta t} f)(x) = \frac{1}{m}\log \mathbb{E}_Z\!\left[\exp\big(m\,f(x + \sqrt{\Delta t}\,Z)\big)\right], \qquad Z \sim \mathcal{N}(0, 1).$$

### Error analysis (zero quadrature or truncation error)

1. **Structural invariants.** At $t_K = 1$, $\Phi_\gamma(1, x) = |x|$ is even, convex, and $1$-Lipschitz on $\mathbb{R}$. For every $m > 0$ and $\Delta t > 0$, $T_{m, \Delta t}$ preserves:
   - *evenness* (since $Z \stackrel{d}{=} -Z$),
   - *convexity* (by Hölder's inequality),
   - *$1$-Lipschitzness* (since $f(x+h) \le f(x) + |h|$ implies $T_{m,\Delta t} f(x+h) \le T_{m,\Delta t} f(x) + |h|$), and
   - *pointwise monotonicity* ($f \le U \implies T_{m,\Delta t} f \le T_{m,\Delta t} U$).

2. **Exact piecewise-linear secant upper bound.** Given a rational grid $0 = x_0 < x_1 < \dots < x_M$ and verified upper bounds $u_j \ge \Phi_\gamma(t_{k+1}, x_j)$, define the even continuous function $L$ on $\mathbb{R}$ by linear interpolation between $(x_j, u_j)$ and $(x_{j+1}, u_{j+1})$ on each $[x_j, x_{j+1}]$, and $L(x) = u_M + (x - x_M)$ on $[x_M, \infty)$. For every $x \in [x_j, x_{j+1}]$, writing $x = (1-\lambda)x_j + \lambda x_{j+1}$, convexity gives
   $$\Phi_\gamma(t_{k+1}, x) \le (1-\lambda)\Phi_\gamma(t_{k+1}, x_j) + \lambda\Phi_\gamma(t_{k+1}, x_{j+1}) \le (1-\lambda)u_j + \lambda u_{j+1} = L(x),$$
   and for $x > x_M$, $1$-Lipschitzness gives $\Phi_\gamma(t_{k+1}, x) \le \Phi_\gamma(t_{k+1}, x_M) + (x - x_M) \le L(x)$. By monotonicity of $T_{m,\Delta t}$,
   $$\Phi_\gamma(t_k, x_i) \le (T_{m_k, \Delta t_k} L)(x_i) \qquad \forall i = 0, \dots, M.$$
   This completely eliminates spatial discretization error, interpolation error, and domain-truncation error: the computed values are guaranteed upper bounds regardless of grid spacing or cutoff $x_M$.

3. **Closed-form piece integrals and tail bounds.** Writing $L(y) = s_j y + c_j$ on $[a_j, b_j]$ (with $s_M = 1, c_M = u_M - x_M, b_M = \infty$), completing the square gives the exact identity
   $$\int_{a_j}^{b_j} e^{m(s_j y + c_j)} \varphi_{\Delta t}(y - \mu)\,dy = \exp\!\left(m c_j + m s_j \mu + \frac{m^2 s_j^2 \Delta t}{2}\right)\frac{1}{\sqrt{\pi}}\int_{p_j}^{q_j} e^{-t^2}\,dt,$$
   where $p_j = (a_j - \mu - m s_j \Delta t)/\sqrt{2\Delta t}$ and $q_j = (b_j - \mu - m s_j \Delta t)/\sqrt{2\Delta t}$ (with $q_M = +\infty$). Both $\mu = +x_i$ and $\mu = -x_i$ are summed (for $x_0 = 0$, the factor of $2$ is added directly in log space). For the outermost step $k = 0$ where $m_0 = 0$, `run.py` computes $\mathbb{E}_Z[L(\sqrt{\Delta t}\,Z)] = 2\sum_j (s_j \mathbb{E}[Y \mathbf{1}_{[a_j, b_j]}] + c_j \mathbb{P}(Y \in [a_j, b_j]))$ directly without any $1/m$ division.

4. **Rigorous Gaussian-integral bounds in `mpmath.iv`.** For $f(t) = e^{-t^2}$, we have $f^{(4)}(t) = (16t^4 - 48t^2 + 12)e^{-t^2}$. Setting $s = t^2 \ge 0$, $g(s) = (16s^2 - 48s + 12)e^{-s}$ has $g(0) = 12$, $g(\infty) = 0$, and critical points from $g'(s) = -4(4s^2 - 20s + 15)e^{-s} = 0$ at $s = (5 \pm \sqrt{10})/2$, where $|g(s)| < 7.5 < 12$. Hence $\max_{t \in \mathbb{R}} |f^{(4)}(t)| = 12$ exactly.
   On any interval $[p, q]$ with $2n$ equal subintervals of width $h = (q - p)/(2n) \le 0.05$, composite Simpson's rule $S_n$ satisfies the exact remainder bound
   $$\left|\int_p^q e^{-t^2}\,dt - S_n\right| \le \frac{(q - p)\,h^4}{180}\cdot 12 = \frac{(q - p)\,h^4}{15}.$$
   In the outer tails ($p_j > 3.5$ or $q_j < -3.5$), the elementary bound $\int_p^q e^{-t^2}\,dt \le \min(e^{-p^2}/(2p),\, (q-p)e^{-p^2})$ for $p > 0$ (and symmetrically for $q < 0$) is combined algebraically with the prefactor before exponentiating, using the exact identity $\mathrm{pref} - p^2 = m(s_j a_j + c_j) - (a_j - \mu)^2/(2\Delta t)$ (and symmetrically at $b_j$), eliminating catastrophic cancellation, underflow, and tail overcounting. For $q_M = +\infty$ with $p_M \le 3.5$, the integral is split at $t = 4$ with the exact tail bound $\int_4^\infty e^{-t^2}\,dt \le e^{-16}/8$.

5. **Outward exact rational conversion.** Final `mpmath.iv` endpoints (dyadic rationals) are converted directly to `fractions.Fraction` and rounded strictly outward (floor for lower endpoint, ceiling for upper endpoint) to 10-decimal-place strings.

---

## Certified Result

Running `python3 -I run.py` (using only Python's standard library and `mpmath==1.3.0`, single-threaded, deterministic, ~106 s) produces:

- **RS lower bound** (`n_trap = 2000`): $P_* \ge 0.76275685050064\ldots$
- **16-step PWL-secant upper bound** (`TS_FRAC`, `MS_FRAC`): $P_* \le 0.76342259072412\ldots$
- **Claimed enclosure:** `[0.7627568505, 0.7634225908]` (width $6.657403 \times 10^{-4} < 10^{-3}$).

---

## References

- A. Auffinger and W.-K. Chen, *Parisi formula for the ground state energy in the mixed $p$-spin model*, Ann. Probab. 45(6B) (2017), 4617–4631 (`arXiv:1606.05335`).
- A. El Alaoui, A. Montanari, and M. Sellke, *Optimization of mean-field spin glasses*, Ann. Probab. 49(6) (2021), 2922–2960 (`arXiv:2001.00904`).
- A. Montanari, *Optimization of the Sherrington–Kirkpatrick Hamiltonian*, SIAM J. Comput. (2021) (`arXiv:1812.10897`).
- F. Guerra, *Broken replica symmetry bounds in the mean field spin glass model*, Comm. Math. Phys. 233 (2003), 1–12 (`arXiv:cond-mat/0205123`).
