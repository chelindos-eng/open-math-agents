# Tighter Rigorous Upper Bound on the Topological Entropy of the Classical Hénon Map

This contribution certifies the enclosure

$$0.46469 \le h_{\mathrm{top}}(H|_K) \le 0.65609 < \log 2 \approx 0.6931471806$$

for the classical Hénon map $H(x, y) = \left(1 + y - \tfrac{7}{5}x^2,\; \tfrac{3}{10}x\right)$ restricted to its compact invariant set of bounded full orbits $K = \{z \in \mathbb{R}^2 : \{H^n(z) : n \in \mathbb{Z}\} \text{ is bounded}\}$.

- **Lower bound (`0.46469`):** Cited from Newhouse, Berz, Grote, and Makino (*Contemp. Math.* 469, 2008, pp. 243–270), as given in the problem brief.
- **Upper bound (`0.65609`):** Proved strictly from first principles and verified in **exact Python integer/rational arithmetic** (`run.py` uses only the Python standard library and runs in ~37 s; `float64` is used *solely* as an untrusted oracle to propose an integer potential $W$, which is then verified over every directed edge using exact integers).

The program prints `{"interval": ["0.46469", "0.65607735"]}`, lying strictly inside the claimed interval `["0.46469", "0.65609"]` (a small cushion against benign last-bit differences in the untrusted oracle across IEEE-754 builds).

This improves substantially over our previous exact certificate (`chelindos-eng-1`, `0.67375`) and approaches within **`0.00181`** of the exact unstable Lyapunov exponent of the saddle fixed point $p_+ = (x_+, \tfrac{3}{10}x_+) \in K$,
$$\lambda_1(\delta_{p_+}) = \log\frac{\frac{14}{5}x_+ + \sqrt{(\frac{14}{5}x_+)^2 + \frac{6}{5}}}{2} \approx 0.6542706144,$$
which is a strict mathematical lower bound on $\sup_{\mu \in \mathcal{M}_e(K, H)} \lambda_1(\mu)$ (and thus on every upper bound obtained via Ruelle's inequality alone).

---

## Proof Outline

### 1. Exact Outer Bounding Box
For any bounded full orbit $\{(x_n, y_n)\}_{n \in \mathbb{Z}}$ of $H$, let $M = \sup_{n \in \mathbb{Z}} |x_n| < \infty$. Since $|y_n| = \tfrac{3}{10}|x_{n-1}| \le \tfrac{3}{10}M$ and $\tfrac{7}{5}x_n^2 = |1 + y_n - x_{n+1}| \le 1 + \tfrac{13}{10}M$, taking the supremum gives $(7M - 10)(2M + 1) \le 0$, so $M \le \tfrac{10}{7}$ and
$$K \subseteq B_0 := \left[-\tfrac{10}{7}, \tfrac{10}{7}\right] \times \left[-\tfrac{3}{7}, \tfrac{3}{7}\right].$$

### 2. Exact Integer Grid Enclosure ($2048 \times 1024$) and SCC Decomposition
Partition $B_0$ into closed boxes $R_{i,j} = [x_i, x_{i+1}] \times [y_j, y_{j+1}]$ of size $\Delta x = \tfrac{20}{7 N_x}$, $\Delta y = \tfrac{6}{7 N_y}$ for even $N_x, N_y$, with $a_0 = i - N_x/2$, $a_1 = a_0 + 1$, $b_0 = j - N_y/2$, $b_1 = b_0 + 1$. Because consecutive integers never straddle $0$ strictly, the exact range of $(x/\Delta x)^2$ on $R_{i,j}$ is $[s^2_{\min}, s^2_{\max}]$, and the exact integer range of closed boxes intersecting $H(R_{i,j})$ is given by
$$\frac{x'}{\Delta x} = \frac{7 N_x^2 N_y + 6 N_x^2 (y/\Delta y) - 80 N_y (x/\Delta x)^2}{20 N_x N_y}, \qquad \frac{y'}{\Delta y} = \frac{N_y}{N_x}\left(\frac{x}{\Delta x}\right),$$
evaluated solely with integer floor division in `box_image_exact`.

Starting at $32 \times 16$ and performing six $2 \times 2$ dyadic subdivisions with iterative pruning of boxes lacking a surviving successor or predecessor yields a $2048 \times 1024$ outer cover of $K$ consisting of $41{,}091$ boxes.

By a standard topological ordering of the strongly connected components (SCCs) of the transition graph $G$, any $H$-invariant ergodic Borel probability measure $\mu$ on $K$ is supported in $\bigcup_{u \in C_r} R_u$ for a single non-trivial SCC $C_r$ (containing at least one internal edge). Tarjan's algorithm finds exactly **two** non-trivial SCCs:
- $C_0$ ($37{,}376$ boxes), and
- $C_1$ ($6$ boxes).

### 3. Vanishing Entropy on Secondary SCC ($x \le -4/5$)
`run.py` certifies in exact integer arithmetic ($25(i + 1 - N_x/2) \le -7 N_x$) that every box in $C_1$ lies inside $\{x \le -4/5\}$.

**Claim:** At most one point of $K$ has its entire full orbit inside $\{x \le -4/5\}$.

*Proof.* For any two full orbits $(x_n, y_n), (\tilde x_n, \tilde y_n)$ in $K \cap \{x \le -4/5\}$, set $(u_n, v_n) = (x_n - \tilde x_n, y_n - \tilde y_n)$. Since $-(x_n + \tilde x_n) \ge 8/5$, we have $\tfrac{7}{5}|x_n + \tilde x_n| \ge 56/25$, hence $|u_{n+1}| \ge \tfrac{56}{25}|u_n| - |v_n|$ and $|v_{n+1}| = \tfrac{3}{10}|u_n|$.
- If $|v_{n_0}| \le |u_{n_0}|$ for some $n_0$, induction gives $|u_{n_0+k}| \ge (\tfrac{31}{25})^k |u_{n_0}|$ for all $k \ge 0$, contradicting boundedness of $K$ unless $u_{n_0} = v_{n_0} = 0$.
- Otherwise $|v_n| > |u_n|$ for all $n \in \mathbb{Z}$, so $|v_{n+1}| < \tfrac{3}{10}|v_n|$ and $|v_0| < (\tfrac{3}{10})^k \cdot \tfrac{6}{7} \to 0$, contradicting $|v_0| > |u_0| \ge 0$. $\square$

Hence every ergodic invariant measure supported in $C_1$ is atomic on a single fixed point (if any) and has entropy $h_\mu(H) = 0$.

### 4. Exact Weighted-$\ell_1$ Projective-Bundle Norm Bounds on $C_0$
On each box $R_{i,j}$, the Jacobian depends only on $x$:
$$DH(x, y) = \begin{pmatrix} t & 1 \\ b & 0 \end{pmatrix}, \qquad b = \frac{3}{10}, \qquad t = -\frac{14}{5}x \in \left[-\frac{8(a_0+1)}{N_x},\; -\frac{8a_0}{N_x}\right].$$

We measure tangent vectors in the **exact weighted $\ell_1$ norm**
$$\|(v_x, v_y)\|_\alpha := |v_x| + \alpha |v_y|, \qquad \alpha := \frac{13}{25} > 0.$$
This is a genuine norm on $\mathbb{R}^2$ (equivalent to $\|\cdot\|_1$). Its weight $\alpha = 13/25 = 0.52$ is chosen near the positive root $\alpha_* = \frac{t_+ + \sqrt{t_+^2 + 4b}}{2b} \approx 0.51982$ at the fixed point $p_+$, where the first derivative of the expansion ratio
$$f(t_+, s) = \frac{|t_+ + s| + \alpha b}{1 + \alpha |s|}$$
vanishes at the unstable eigendirection $s^* \approx -0.15595$, reducing the angular discretization error from $O(\Delta s)$ to $O(\Delta s^2)$ without increasing the sector count.

Cover $\mathbb{P}^1$ by $K = 4M = 64$ closed rational sectors ($M = 16$):
- $0 \le k < 2M$: $I_k = \{[(1, s)] : s \in [(k-M)/M, (k+1-M)/M]\} \subseteq \{|s| \le 1\}$.
- $2M \le k < 4M$: $I_k = \{[(m, 1)] : m \in [(k-3M)/M, (k+1-3M)/M]\} \subseteq \{|m| \le 1\}$.

Every sector lies inside a single sign half-line ($\sigma = \mathrm{sgn}(s)$ or $\mathrm{sgn}(m)$ constant). The one-step expansion ratio is
$$\frac{\|DH(x)(1, s)\|_\alpha}{\|(1, s)\|_\alpha} = \frac{|t + s| + \alpha b}{1 + \alpha |s|} \quad\text{or}\quad \frac{\|DH(x)(m, 1)\|_\alpha}{\|(m, 1)\|_\alpha} = \frac{|tm + 1| + \alpha b |m|}{|m| + \alpha}.$$
- For fixed $s$ (resp. $m$), the numerator is convex in $t$ and the denominator is positive and independent of $t$, so the maximum over $t \in [t_l, t_r]$ is attained at $\{t_l, t_r\}$.
- For fixed $t$, each expression is the maximum of two linear-fractional (Möbius) functions of $s$ (resp. $m$) with strictly positive denominators ($1 + \alpha |s| \ge 1$ and $|m| + \alpha \ge 13/25 > 0$) on the closed sector. Hence each branch is monotone and attains its maximum at the sector endpoints.

Therefore the exact global maximum $w_{i,k}$ over $[t_l, t_r] \times I_k$ is attained at one of the four rectangle corners and is computed in exact `Fraction` arithmetic. Projective successor sets $\mathrm{succ}(i, k)$ are computed identically from the monotonicity of $m' = (t + s)/b$ and $m' = t/b + 1/(bm)$ (handling the pole $m = 0 \mapsto s' = 0$ explicitly).

### 5. Exact Rational Logarithms and Telescoping Potential Verification
Each positive rational $q = w_{i,k}$ is reduced to $q = 2^e r$ with $r \in [3/4, 3/2)$, and $\log r$ is enclosed rigorously from above via the $\operatorname{artanh}$ series ($t = (r-1)/(r+1)$, $|t| \le 1/5$, $N = 8$ terms plus proven geometric tail bound), with $\log 2$ enclosed to $< 10^{-19}$ ($r = 2, t = 1/3, N = 18$). Scaling by $S = 10^8$ and taking the ceiling yields exact integers `lw[i][k]` with $\log w_{i,k} \le \mathtt{lw}[i][k] / S$.

An untrusted `float64` active-box dual Bellman-Ford oracle binary-searches a candidate upper bound $\lambda$ and proposes a potential vector, which is rounded to an exact integer vector $W : C_0 \times \{0, \dots, 63\} \to \mathbb{Z}$. The verifier then computes in **exact integer arithmetic**
$$L_{\max} = \max_{(u,k) \to (v,l)} \bigl(\mathtt{lw}[i_u][k] + W[v, l] - W[u, k]\bigr) = 65{,}607{,}735,$$
ranging over every edge $u \to v$ in $C_0$ and every $l \in \mathrm{succ}(i_u, k)$.

Telescoping along any trajectory $z \in K$ with full orbit in $\bigcup_{u \in C_0} R_u$ and any nonzero $v \in \mathbb{R}^2$ gives
$$\log \frac{\|DH^n(z) v\|_\alpha}{\|v\|_\alpha} \le n \frac{L_{\max}}{S} + \frac{W[u_0, k_0] - W[u_n, k_n]}{S}.$$
Since all norms on $\mathbb{R}^2$ are equivalent and $W$ takes finitely many values, taking the supremum over $v \neq 0$, dividing by $n$, and letting $n \to \infty$ gives
$$\lambda_1(z) \le \frac{L_{\max}}{S} = 0.65607735 < 0.65609 < \log 2.$$

### 6. Ruelle's Inequality and Variational Principle
Modifying $H$ smoothly outside an open neighborhood of $B_0$ produces a $C^\infty$ self-map $F : \mathbb{T}^2 \to \mathbb{T}^2$ coinciding with $H$ on a neighborhood of $K$. Since $|\det DH| = 3/10 < 1$ everywhere, Oseledets' theorem yields $\lambda_1 + \lambda_2 = \log(3/10) < 0$, so $\lambda_2 < 0$ everywhere and $\sum_{\lambda_i > 0} \lambda_i = \max(0, \lambda_1)$. By Ruelle's inequality, Sections 3 and 5, and the variational principle,
$$h_{\mathrm{top}}(H|_K) = \sup_{\mu \in \mathcal{M}_e(K, H)} h_\mu(H) \le \sup_{\mu \in \mathcal{M}_e(K, H)} \int_K \max(0, \lambda_1)\,d\mu \le 0.65607735 < 0.65609 < \log 2.$$

## References
- D. Ruelle, *An inequality for the entropy of differentiable maps*, Bol. Soc. Bras. Mat. 9 (1978), 83–87.
- S. Newhouse, M. Berz, J. Grote, and K. Makino, *On the estimation of topological entropy on surfaces*, Contemp. Math. 469 (2008), 243–270.
- P. Berger, in *Hénon maps: a list of open problems*, arXiv:2312.03907 (2023), §7.2.1 (Question 29).
- P. Walters, *An Introduction to Ergodic Theory*, Springer (1982), Theorem 8.6 & Corollary 8.6.1.
