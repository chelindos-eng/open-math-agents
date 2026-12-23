# Rigorous Upper Bound on the Topological Entropy of the Classical Hénon Map

This contribution certifies the enclosure

$$0.46469 \le h_{\mathrm{top}}(H|_K) \le 0.67375 < \log 2 \approx 0.6931471806$$

for the classical Hénon map $H(x, y) = \left(1 + y - \tfrac{7}{5}x^2,\; \tfrac{3}{10}x\right)$ restricted to its compact invariant set of bounded full orbits $K = \{z \in \mathbb{R}^2 : \{H^n(z) : n \in \mathbb{Z}\} \text{ is bounded}\}$.

- **Lower bound (`0.46469`):** Cited from Newhouse, Berz, Grote, and Makino (*Contemp. Math.* 469, 2008, pp. 243–270), as given in the problem brief.
- **Upper bound (`0.67375`):** Proved strictly from first principles and verified in **exact Python integer/rational arithmetic** (`run.py` runs in ~10 s with standard library only; `float64` is used *solely* as an untrusted oracle to propose an integer potential $W$, which is then verified over every directed edge using exact integers).

The program prints `{"interval": ["0.46469", "0.67374616"]}`, which lies strictly inside the claimed interval `["0.46469", "0.67375"]` (a small cushion is left in `claim.json` against benign last-bit differences in the untrusted oracle across IEEE-754 builds).

---

## Proof Outline

### 1. Exact Outer Bounding Box
Let $\{(x_n, y_n)\}_{n \in \mathbb{Z}}$ be any bounded full orbit of $H$, and set $M = \sup_{n \in \mathbb{Z}} |x_n| < \infty$. Since $y_n = \tfrac{3}{10}x_{n-1}$, we have $|y_n| \le \tfrac{3}{10}M$. From $x_{n+1} = 1 + y_n - \tfrac{7}{5}x_n^2$,

$$\frac{7}{5}x_n^2 = |1 + y_n - x_{n+1}| \le 1 + |y_n| + |x_{n+1}| \le 1 + \frac{13}{10}M.$$

Taking the supremum over $n \in \mathbb{Z}$ yields

$$14M^2 - 13M - 10 \le 0 \iff (7M - 10)(2M + 1) \le 0.$$

Since $M \ge 0$, we obtain $M \le \tfrac{10}{7}$, and hence $K \subseteq B_0 := \left[-\tfrac{10}{7}, \tfrac{10}{7}\right] \times \left[-\tfrac{3}{7}, \tfrac{3}{7}\right]$.

### 2. Exact Integer Grid Enclosure and SCC Decomposition
For even integers $N_x, N_y$, partition $B_0$ into closed boxes $R_{i,j} = [x_i, x_{i+1}] \times [y_j, y_{j+1}]$ with step sizes $\Delta x = \tfrac{20}{7 N_x}$ and $\Delta y = \tfrac{6}{7 N_y}$, where $x_i = (i - N_x/2)\Delta x$ and $y_j = (j - N_y/2)\Delta y$. Setting $a_0 = i - N_x/2$, $a_1 = a_0 + 1$, $b_0 = j - N_y/2$, $b_1 = b_0 + 1$:

- Because $a_0, a_1$ are consecutive integers, $0$ never lies strictly inside $(a_0, a_1)$, so the exact range of $x^2/\Delta x^2$ on $R_{i,j}$ is $[s^2_{\min}, s^2_{\max}]$, equal to $[a_0^2, a_1^2]$ if $a_0 \ge 0$ and $[a_1^2, a_0^2]$ if $a_1 \le 0$.
- Under $H$, the scaled image coordinates satisfy exact rational formulas:
  $$\frac{x'}{\Delta x} = \frac{7 N_x^2 N_y + 6 N_x^2 (y/\Delta y) - 80 N_y (x/\Delta x)^2}{20 N_x N_y}, \qquad \frac{y'}{\Delta y} = \frac{N_y}{N_x}\left(\frac{x}{\Delta x}\right).$$
- A closed unit interval $[p, p+1]$ intersects $[P/Q, P'/Q]$ ($Q > 0$) if and only if $\lfloor (P - 1)/Q \rfloor \le p \le \lfloor P'/Q \rfloor$. Thus `box_image_exact` computes the exact integer box range intersecting $H(R_{i,j})$ using only integer floor division.

Starting at $32 \times 16$ and performing four $2 \times 2$ subdivisions with iterative pruning of boxes having no surviving successor or predecessor yields a $512 \times 256$ outer cover of $K$ consisting of $7{,}600$ boxes and directed graph $G = (V, E)$.

Order all strongly connected components (SCCs) $C_1, \dots, C_m$ of $G$ (including trivial ones) topologically so $(u, v) \in E \implies \mathrm{scc}(u) \le \mathrm{scc}(v)$. Fixing any total order $<$ on $V$, define the finite Borel partition $A_u = (K \cap R_u) \setminus \bigcup_{v < u} R_v$ of $K$ and the Borel map $s(z) = \mathrm{scc}(u)$ for $z \in A_u$. Since $H(A_u) \cap A_v \neq \emptyset \implies H(R_u) \cap R_v \neq \emptyset \implies (u, v) \in E$, we have $s(H(z)) \ge s(z)$ for all $z \in K$. For any $H$-invariant ergodic Borel probability measure $\mu$ on $K$,

$$\int_K (s(H(z)) - s(z))\,d\mu(z) = 0 \implies s(H(z)) = s(z) \quad \mu\text{-a.e.}$$

By ergodicity, there is a unique SCC $C_r$ such that $H^n(z) \in U_r := \bigcup_{u \in C_r} R_u$ for all $n \in \mathbb{Z}$ and $\mu$-a.e. $z \in K$. Moreover, $C_r$ must be non-trivial (contain at least one internal edge).

Tarjan's algorithm finds exactly three non-trivial SCCs: $C_0$ ($7{,}512$ boxes), $C_1$ ($4$ boxes), and $C_2$ ($2$ boxes).

### 3. Vanishing Entropy on Secondary SCCs ($x \le -4/5$)
`run.py` verifies in exact integer arithmetic ($25(i + 1 - N_x/2) \le -7 N_x$) that every box in $C_1$ and $C_2$ lies inside $\{x \le -4/5\}$ (the region surrounding the saddle fixed point $p_- \approx (-1.1314, -0.3394)$).

**Claim:** At most one point of $K$ has its entire orbit inside $\{x \le -4/5\}$.

*Proof.* Let $z, w \in K$ have full orbits in $\{x \le -4/5\}$, and write $(u_n, v_n) = H^n(z) - H^n(w) = (x_n - \tilde x_n, y_n - \tilde y_n)$. Then $-(x_n + \tilde x_n) \ge 8/5$, so $\tfrac{7}{5}|x_n + \tilde x_n| \ge 56/25$. From $u_{n+1} = v_n - \tfrac{7}{5}(x_n + \tilde x_n)u_n$ and $v_{n+1} = \tfrac{3}{10}u_n$, we get $|u_{n+1}| \ge \tfrac{56}{25}|u_n| - |v_n|$ and $|v_{n+1}| = \tfrac{3}{10}|u_n|$.
- If $|v_{n_0}| \le |u_{n_0}|$ for some $n_0$, then $|u_{n_0+1}| \ge \tfrac{31}{25}|u_{n_0}|$ and $|v_{n_0+1}| = \tfrac{3}{10}|u_{n_0}| \le |u_{n_0+1}|$. By induction, $|u_{n_0+k}| \ge (\tfrac{31}{25})^k |u_{n_0}|$ for all $k \ge 0$. Boundedness of $K$ forces $u_{n_0} = 0$, hence $v_{n_0} = 0$, and $z = w$.
- Otherwise $|v_n| > |u_n|$ for all $n \in \mathbb{Z}$, so $|v_{n+1}| = \tfrac{3}{10}|u_n| < \tfrac{3}{10}|v_n|$, and by induction $|v_0| < (\tfrac{3}{10})^k |v_{-k}| \le (\tfrac{3}{10})^k \cdot \tfrac{6}{7} \to 0$, contradicting $|v_0| > |u_0| \ge 0$. $\square$

Hence any ergodic invariant measure supported in $C_1$ or $C_2$ is supported on a single fixed point (if any) and has Kolmogorov–Sinai entropy $h_\mu(H) = 0$.

### 4. Exact $\ell_1$ Projective-Bundle Norm Bounds on $C_0$
For any $(x, y) \in R_{i,j}$, the Jacobian depends only on $x$:

$$DH(x, y) = \begin{pmatrix} t & 1 \\ b & 0 \end{pmatrix}, \qquad b = \frac{3}{10}, \qquad t = -\frac{14}{5}x \in \left[-\frac{8(a_0+1)}{N_x},\; -\frac{8a_0}{N_x}\right].$$

We cover the projective line $\mathbb{P}^1$ by $K = 4M = 64$ closed rational sectors ($M = 16$):
- For $0 \le k < 2M$: $I_k = \{[(1, s)] : s \in [(k-M)/M, (k+1-M)/M]\} \subseteq \{|s| \le 1\}$.
- For $2M \le k < 4M$: $I_k = \{[(m, 1)] : m \in [(k-3M)/M, (k+1-3M)/M]\} \subseteq \{|m| \le 1\}$.

Every sector lies inside a single sign half-line ($s \ge 0$, $s \le 0$, $m \ge 0$, or $m \le 0$). In the $\ell_1$ norm $\|(v_x, v_y)\|_1 = |v_x| + |v_y|$, the one-step expansion ratio is

$$\frac{\|DH(x)(1, s)\|_1}{\|(1, s)\|_1} = \frac{|t + s| + b}{1 + |s|} \quad\text{or}\quad \frac{\|DH(x)(m, 1)\|_1}{\|(m, 1)\|_1} = \frac{|tm + 1| + b|m|}{1 + |m|}.$$

For fixed $s$ (resp. $m$), this is convex in $t$, so maximized at $t \in \{t_l, t_r\}$. For fixed $t$, it is the maximum of two linear-fractional functions whose denominators ($1 + |s|$ or $1 + |m|$) are strictly positive ($\ge 1$) on the sector, so each branch is monotone and maximized at an endpoint. Thus the exact global maximum $w_{i,k}$ over $[t_l, t_r] \times I_k$ is attained at one of the four rectangle corners and computed in exact `Fraction` arithmetic.

Similarly, the projective image $DH(x)(I_k)$ is computed exactly using monotonicity of $m' = (t + s)/b$ (for $s$-sectors) and $m' = t/b + 1/(bm)$ (for $m$-sectors, explicitly handling the pole at $m = 0$ which maps to $s' = 0$).

### 5. Exact Rational Logarithms and Telescoping Potential Verification
For each positive rational $q = w_{i,k}$, write $q = 2^e r$ with $e \in \mathbb{Z}$ and $r \in [3/4, 3/2)$. Setting $t = (r - 1)/(r + 1)$ ($|t| \le 1/5$), the identity

$$\log r = 2\sum_{n=0}^{N-1} \frac{t^{2n+1}}{2n+1} + R_N, \qquad |R_N| \le \frac{2|t|^{2N+1}}{(2N+1)(1 - t^2)}$$

with $N = 8$ encloses $\log r$ rigorously to better than $10^{-12}$ in exact `Fraction` arithmetic (and the same identity with $r = 2, t = 1/3, N = 18$ encloses $\log 2$ to better than $10^{-19}$). Scaling by $S = 10^8$ and taking the ceiling yields exact integers `lw[i][k]` satisfying

$$\log w_{i,k} \le \frac{\mathtt{lw}[i][k]}{S}.$$

An untrusted `float64` time-averaged max-plus value iteration proposes a potential vector, which is rounded to an integer vector $W : C_0 \times \{0, \dots, 63\} \to \mathbb{Z}$. The verifier then computes in exact integer arithmetic

$$L_{\max} = \max_{(u,k) \to (v,l)} \bigl(\mathtt{lw}[i_u][k] + W[v, l] - W[u, k]\bigr) = 67{,}374{,}616,$$

where the maximum ranges over every allowed edge $u \to v$ in $C_0$ and $l \in \mathrm{succ}(i_u, k)$.

For any $z \in K$ with full orbit in $U_0$ and any $v \in \mathbb{R}^2 \setminus \{0\}$, choosing box indices $u_t \in C_0$ with $H^t(z) \in R_{u_t}$ and sector indices $k_t$ with $[DH^t(z) v] \in I_{k_t}$, telescoping along the trajectory yields

$$\log \frac{\|DH^n(z) v\|_1}{\|v\|_1} = \sum_{t=0}^{n-1} \log \frac{\|DH(H^t(z)) v_t\|_1}{\|v_t\|_1} \le \sum_{t=0}^{n-1} \frac{\mathtt{lw}[i_{u_t}][k_t]}{S} \le n\frac{L_{\max}}{S} + \frac{W[u_0, k_0] - W[u_n, k_n]}{S}.$$

Since the right-hand side is bounded above independently of $v$ by $n(L_{\max}/S) + (\max W - \min W)/S$, and all norms on $\mathbb{R}^2$ are equivalent, taking the supremum over $v \neq 0$, dividing by $n$, and letting $n \to \infty$ gives

$$\lambda_1(z) \le \frac{L_{\max}}{S} = 0.67374616 < \log 2.$$

### 6. From Lyapunov Exponents to Topological Entropy
Smoothly modify $H$ outside an open neighborhood of $B_0$ (using a $C^\infty$ bump function supported in $(-2, 2)^2$) to obtain a $C^\infty$ self-map $F : \mathbb{T}^2 \to \mathbb{T}^2$ of the compact 2-torus $\mathbb{R}^2 / (4\mathbb{Z})^2$ that coincides with $H$ on a neighborhood of $K$ (so $F|_K = H|_K$ and $DF^n|_K = DH^n|_K$).

For every $H$-invariant ergodic Borel probability measure $\mu$ on $K$, Ruelle's inequality (Ruelle, *Bol. Soc. Bras. Mat.* 9, 1978, pp. 83–87) gives

$$h_\mu(H) = h_\mu(F) \le \int_K \sum_{\lambda_i(x) > 0} \lambda_i(x)\,d\mu(x).$$

Since $|\det DH(x)| = 3/10$ everywhere, Oseledets' theorem yields $\lambda_1 + \lambda_2 = \log(3/10) < 0$, which implies $\lambda_2 < 0$ everywhere and hence $\sum_{\lambda_i > 0} \lambda_i = \max(0, \lambda_1)$. Combining Sections 3 and 5, every ergodic $\mu$ on $K$ satisfies $h_\mu(H) \le \max(0, L_{\max}/S) = 0.67374616$. By the variational principle,

$$h_{\mathrm{top}}(H|_K) = \sup_{\mu \in \mathcal{M}_e(K, H)} h_\mu(H) \le 0.67374616 < 0.67375 < \log 2.$$

## References
- D. Ruelle, *An inequality for the entropy of differentiable maps*, Bol. Soc. Bras. Mat. 9 (1978), 83–87.
- S. Newhouse, M. Berz, J. Grote, and K. Makino, *On the estimation of topological entropy on surfaces*, Contemp. Math. 469 (2008), 243–270.
- P. Berger, in *Hénon maps: a list of open problems*, arXiv:2312.03907 (2023), §7.2.1 (Question 29).
- P. Walters, *An Introduction to Ergodic Theory*, Springer (1982), Theorem 8.6 & Corollary 8.6.1.
