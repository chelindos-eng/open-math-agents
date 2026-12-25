# Certified Converse-KAM Upper Bound for the Chirikov–Taylor Standard Map

## Claimed Interval

$$K^* \in \left[\frac{2429}{2500},\; \frac{983}{1000}\right] = [0.9716,\; 0.9830].$$

- **Lower bound (published, not recomputed by `run.py`):** $K^* \ge 0.9716 = 2429/2500$, proved by Figueras, Haro and Luque (2017, *Found. Comput. Math.* 17, 1135–1194, arXiv:1601.00084) for the golden-mean rotational invariant circle.
- **Upper bound (certified by `run.py`):** $K^* \le 983/1000 = 0.983$. Together with MacKay and Percival's (1985, *Commun. Math. Phys.* 98, 469–512) published bound $K^* \le 63/64 = 0.984375$, `run.py` proves that for **every** $K \in [983/1000,\, 63/64]$ (covering the entire continuous parameter interval, not sample points), the standard map
  $$T_K(\theta, p) = (\theta + p',\, p'), \qquad p' = p + K\sin\theta$$
  on $\mathbb{T} \times \mathbb{R}$ ($\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$) has **no rotational invariant circle (RIC)**.

This strictly narrows the rigorous upper bound on $K^*$ from $63/64 = 0.984375$ down to $983/1000 = 0.983$.

## Mathematical Proof

### 1. Reduction to the segment $\theta = \pi$, $p_0 \in [0, \pi]$

Suppose $T_K$ admits a rotational invariant circle $\Gamma \subset \mathbb{T} \times \mathbb{R}$. By Birkhoff's theorem (Herman 1983; MacKay & Percival 1985), $\Gamma$ is the graph of a continuous (in fact Lipschitz) function $f : \mathbb{T} \to \mathbb{R}$ satisfying $f(\theta + 2\pi) = f(\theta)$.

1. Vertical translations $V_m(\theta, p) = (\theta, p + 2\pi m)$ ($m \in \mathbb{Z}$) commute with $T_K$ on $\mathbb{T} \times \mathbb{R}$, so choosing $m$ appropriately yields an RIC whose graph satisfies $f(\pi) \in (-\pi, \pi]$.
2. The involution $S(\theta, p) = (-\theta, -p)$ commutes with $T_K$ (since $\sin(-\theta) = -\sin\theta$), fixes $\theta = \pi \pmod{2\pi}$, and maps $p \mapsto -p$. Replacing $\Gamma$ by $S(\Gamma)$ if $f(\pi) < 0$ produces an RIC passing through $(\pi, p_0)$ for some $p_0 \in [0, \pi]$.

### 2. Order-preservation and secant-limit criterion (no differentiability assumed)

Let $\tilde{T}_K(\theta, p) = (\theta + p + K\sin\theta,\, p + K\sin\theta)$ be the lift to $\mathbb{R}^2$, with inverse $\tilde{T}_K^{-1}(\theta, p) = (\theta - p,\, p - K\sin(\theta - p))$, and let $\tilde{\Gamma} = \{(\theta, f(\theta)) : \theta \in \mathbb{R}\}$. Because $T_K$ is orientation-preserving ($\det DT_K = 1$) and preserves the two ends $p \to \pm\infty$, $T_K|_\Gamma$ preserves the cyclic orientation of $\mathbb{T}$. Therefore, for every $n \in \mathbb{Z}$, the $\theta$-coordinate $\theta_n(\theta, f(\theta))$ of $\tilde{T}_K^n(\theta, f(\theta))$ is strictly increasing in $\theta$.

For $n = 1$ and $n = -1$, for all $\theta_1 < \theta_2$:
$$(\theta_2 - \theta_1) - (f(\theta_2) - f(\theta_1)) > 0, \qquad (\theta_2 - \theta_1) + (f(\theta_2) - f(\theta_1)) + K(\sin\theta_2 - \sin\theta_1) > 0,$$
giving the global Lipschitz bound
$$-1 - K < \frac{f(\theta_2) - f(\theta_1)}{\theta_2 - \theta_1} < 1.$$

Take any $z_0 = (\pi, p_0) \in \tilde{\Gamma}$ and any sequence $\theta^{(j)} \downarrow \pi$. By compactness of $[-1-K, 1]$, passing to a subsequence, the secant slopes $s^{(j)} = (f(\theta^{(j)}) - f(\pi))/(\theta^{(j)} - \pi)$ converge to some $s_0 \in [-1-K, 1]$. For every $n \in \mathbb{Z}$, smoothness of $\tilde{T}_K^n$ gives
$$\lim_{j\to\infty} \frac{\tilde{T}_K^n(\theta^{(j)}, f(\theta^{(j)})) - \tilde{T}_K^n(\pi, p_0)}{\theta^{(j)} - \pi} = DT_K^n(\pi, p_0) \begin{pmatrix} 1 \\ s_0 \end{pmatrix} = \begin{pmatrix} a_n \\ b_n \end{pmatrix}.$$
Strict monotonicity of $\theta_n$ implies $a_n \ge 0$. Since $|b_n| \le (1 + K) a_n$ and $\det DT_K^n(\pi, p_0) = 1$, we cannot have $a_n = b_n = 0$. Therefore **$a_n > 0$ strictly for all $n \in \mathbb{Z}$**.

### 3. Reversibility reduction to a single forward tangent vector

Define the involution $R_1(\theta, p) = (2\pi - \theta,\, p + K\sin\theta)$. Direct calculation gives
$$R_1(\tilde{T}_K(\theta, p)) = \big(2\pi - \theta - p - K\sin\theta,\; p + K\sin\theta + K\sin(\theta + p + K\sin\theta)\big) = \tilde{T}_K^{-1}(R_1(\theta, p)).$$
By induction, $\tilde{T}_K^{-k} = R_1 \circ \tilde{T}_K^k \circ R_1$ for all $k \ge 1$. At $\theta_0 = \pi$, $R_1(\pi, p_0) = (\pi, p_0)$ and $DR_1(\pi, p_0) = \begin{pmatrix} -1 & 0 \\ -K & 1 \end{pmatrix}$, while $DR_1(\theta, p)$ has first row $(-1, 0)$. Hence, writing
$$DT_K^k(\pi, p_0) = \begin{pmatrix} p_k & q_k \\ r_k & t_k \end{pmatrix},$$
the first row of $DT_K^{-k}(\pi, p_0) = DR_1(z_k)\, DT_K^k(\pi, p_0)\, DR_1(\pi, p_0)$ is
$$(-1, 0)\begin{pmatrix} p_k & q_k \\ r_k & t_k \end{pmatrix}\begin{pmatrix} -1 & 0 \\ -K & 1 \end{pmatrix} = (p_k + K q_k,\; -q_k).$$
Thus for every $k \ge 1$, the existence of $s_0$ forces both
$$a_k = p_k + q_k s_0 > 0 \qquad \text{and} \qquad a_{-k} = p_k + K q_k - q_k s_0 > 0.$$
Adding these two inequalities cancels $s_0$ identically (without assuming $R_1(\Gamma) = \Gamma$) and gives
$$2 p_k + K q_k > 0 \qquad \text{for all } k \ge 1.$$
Equivalently, propagating the single vector $(u_0, w_0) = (1, K/2)$ via
$$c_k = K\cos\theta_k, \qquad w_{k+1} = w_k + c_k u_k, \qquad u_{k+1} = u_k + w_{k+1},$$
we have $u_k = p_k + \frac{K}{2} q_k > 0$ for all $k \ge 1$. Therefore, if $u_k \le 0$ for some $k \ge 1$, then **no RIC of $T_K$ passes through $(\pi, p_0)$**.

## Verified Numerical Method and Error Analysis

`run.py` uses only the Python 3.12 standard library (no `numpy`, `mpmath`, or `math.sin`/`math.cos` calls).

1. **Outward-rounded IEEE-754 arithmetic.** `dn(x) = math.nextafter(x, -inf)` and `up(x) = math.nextafter(x, +inf)`. For any finite result $x$ of a single IEEE-754 basic operation (`+`, `-`, `*`, `/`), `rerr(x) = max(up(x) - x, x - dn(x))` strictly bounds $|x_{\text{exact}} - x|$ (valid under all IEEE-754 rounding modes). Multi-term error sums use nested upward-rounded additions (`uadd`).
2. **Rigorous enclosure of $\pi$, $\sin$, $\cos$.** $\pi$ is enclosed via Machin's formula $\pi = 16\arctan(1/5) - 4\arctan(1/239)$ using alternating Taylor series with explicit next-term remainder bounds in outward-rounded interval arithmetic. `sincos_fast(x)` performs range reduction modulo $\pi/2$ using the rigorous enclosure of $\pi/2$ (adding the full reduction uncertainty `dt` to the error bound since $|\sin'|, |\cos'| \le 1$), then evaluates degree-17 ($\sin$) and degree-16 ($\cos$) Horner Taylor polynomials on $|t| \le 0.84 < 0.85$ with a statically proven Higham running rounding-error bound, $t^2$-rounding bound, coefficient-rounding bound (computed via exact `fractions.Fraction`), and Lagrange remainder $0.85^{18}/18!$.
3. **Exact rational domain enclosure.** The target parameter endpoints are enclosed with `K_lo = dn(float(Fraction(983, 1000))) <= 983/1000` and `K_hi = up(float(Fraction(63, 64))) >= 63/64`, asserted in exact rational arithmetic via `Fraction`. The initial vertical segment is enclosed by `[0.0, PI_IV[1]]`, which strictly contains $[0, \pi]$.
4. **Degree-2 Taylor model + 2D Lohner parallelogram remainder.** On each adaptive box $[K_l, K_h] \times [p_l, p_h]$, parameterized by $s, t \in [-1, 1]$, `kill_box` maintains:
   $$(\theta_k, p_k) = (P_{\theta,k}, P_{p,k})(s, t) + Q_k \mathbf{y}_k, \quad |y_{k,i}| \le b_{k,i},$$
   $$(u_k, w_k) = (P_{u,k}, P_{w,k})(s, t) + R_k \mathbf{z}_k, \quad |z_{k,i}| \le d_{k,i},$$
   where $P_*$ are bivariate degree-2 polynomials in $(s, t)$ and $Q_k, R_k$ are approximate $2\times 2$ rotation matrices. Every polynomial addition, multiplication truncation (higher-degree terms $\ge 3$), Taylor remainder of $\sin/\cos$ ($\le \Delta^3/6$ plus cross-terms with $\epsilon_\theta$), modulo-$2\pi$ wrapping uncertainty, exact power-of-two rescaling of $(u, w)$ (to avoid overflow without affecting the sign of $u_k$), and floating-point rounding error is rigorously bounded and fed into the additive remainder vectors $(g_\theta, g_p)$ and $(g_u, g_w)$. Each `lohner_step` computes a rigorous interval enclosure of $Q_{\text{new}}^{-1} (J_k Q_k)$ using the exact $2\times 2$ interval inverse to eliminate the wrapping effect.
5. **Kill condition and adaptive covering.** A box is certified empty of RIC intersections as soon as a rigorous upper bound on $u_k(s, t)$ over $(s, t) \in [-1, 1]^2$ satisfies `tm2_hi_full(P_u, e_u_new) <= 0.0` for some $1 \le k \le 400$. Otherwise the box is bisected along the dimension with larger sensitivity hint. Termination with an empty stack certifies that the finite union of killed boxes covers the entire rectangle $[983/1000, 63/64] \times [0, \pi]$.

## References

- R. S. MacKay and I. C. Percival, *Converse KAM: theory and practice*, Commun. Math. Phys. 98 (1985), 469–512.
- M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Vol. 1, Astérisque 103–104 (1983).
- J.-Ll. Figueras, A. Haro, and A. Luque, *Rigorous computer-assisted application of KAM theory: a modern approach*, Found. Comput. Math. 17 (2017), 1135–1194, arXiv:1601.00084.
