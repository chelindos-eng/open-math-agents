# Certified Two-Sided Enclosure on the Critical Density of the Planar Gilbert Disk Model

This contribution certifies the rigorous two-sided enclosure

$$
\lambda_c \in [0.7800,\; 3.2162]
$$

for the critical intensity $\lambda_c$ of the planar Gilbert disk model (Poisson random geometric graph on $\mathbb{R}^2$ with connection distance $1$, equivalently disks of radius $1/2$ joining overlapping disks).

Both endpoints strictly improve the baseline bounds $[0.7698,\; 3.372]$:
- **Lower bound $\lambda_c \ge 0.7800$** strictly improves the refereed bound $\lambda_c \ge 4/(3\sqrt{3}) = 0.769800\ldots$ of Kong and Yeh (arXiv:math/0610751v3, April 2007) by $+0.0102$, via a completely self-contained canonical shortest-path void-lens transfer operator proof (no external threshold citations).
- **Upper bound $\lambda_c \le 3.2162$** strictly improves the baseline upper bound $3.372$ by $-0.1558$, via a truncated regular hexagon (12-gon) exploration coupling to site percolation on the triangular lattice ($p_c^{\mathrm{site}}(\mathbb{T}) = 1/2$, Kesten 1980).

`run.py` uses only the Python 3.12 standard library (`fractions.Fraction`, `math.isqrt`, `json`, `sys`), performs **zero floating-point operations anywhere**, requires no network access, and finishes in ~21 seconds on one core.

---

## Part I: Certified Lower Bound $\lambda_c \ge 0.7800$

### 1. Canonical Shortest-Path Void Lenses

Fix $\lambda > 0$ and let $X_\lambda$ be a homogeneous Poisson point process of intensity $\lambda$ on $\mathbb{R}^2$. Form the Gilbert graph $G_\lambda$ on $X_\lambda \cup \{0\}$ by joining distinct points $x, y$ iff $\|x - y\| \le 1$. For every $x$ in the connected component of $0$, let $d(x) \in \mathbb{Z}_{\ge 0}$ denote its graph distance from $0$, and set $D_k := \{x \in X_\lambda \cup \{0\} : d(x) = k\}$.

Almost surely, $X_\lambda$ is locally finite and all pairwise Euclidean distances among distinct points of $X_\lambda \cup \{0\}$ are distinct. Hence, for every $k \ge 1$ and every $x \in D_k$, the finite nonempty set $D_{k-1} \cap \overline{B}(x, 1)$ contains a **unique** point $\pi(x) \in D_{k-1}$ minimizing $\|x - \pi(x)\|$.

Iterating $\pi$ from any vertex $x_n \in D_n$ ($n \ge 2$) produces a sequence $0 = x_0, x_1, \dots, x_n$ satisfying:
1. **Consecutive edges:** $x_k \in D_k$ and $r_k := \|x_k - x_{k-1}\| \in (0, 1]$ for all $1 \le k \le n$.
2. **Chordlessness:** $\|x_j - x_i\| > 1$ for all $0 \le i < j \le n$ with $j - i \ge 2$ (otherwise $d(x_j) \le d(x_i) + 1 = i + 1 < j$).
3. **Empty open lenses:** For each $2 \le j \le n$, define
   $$
   L_j := \operatorname{int} B(x_{j-2}, 1) \;\cap\; \operatorname{int} B(x_j, r_j).
   $$
   Then $X_\lambda \cap L_j = \emptyset$. Indeed, if $z \in X_\lambda \cap L_j$, then $\|z - x_{j-2}\| < 1$ implies $d(z) \le j - 1$, while $\|z - x_j\| < r_j \le 1$ implies $d(z) \ge j - 1$. Thus $z \in D_{j-1} \cap \overline{B}(x_j, 1)$ with $\|z - x_j\| < r_j = \|\pi(x_j) - x_j\|$, contradicting the minimality of $\pi(x_j)$.
4. **Disjointness from path vertices:** No $x_i$ ($0 \le i \le n$) lies in $L_j$:
   - if $i \le j - 2$, $\|x_i - x_j\| > 1 \ge r_j$, so $x_i \notin B(x_j, r_j)$;
   - if $i = j - 1$, $\|x_{j-1} - x_j\| = r_j$, so $x_{j-1} \notin \operatorname{int} B(x_j, r_j)$;
   - if $i \ge j$, $\|x_i - x_{j-2}\| > 1$, so $x_i \notin B(x_{j-2}, 1)$.

### 2. Pairwise Disjoint Empty Subsets $S_j$

For each $2 \le j \le n$, define the Voronoi-clipped open subset $S_j \subseteq L_j$ by
$$
S_j := L_j \;\cap\; \operatorname{int} B(x_{j-1}, \tfrac{1}{2}) \;\cap\; \bigl\{ z \in \mathbb{R}^2 : \|z - x_{j-1}\| < \|z - x_{j-2}\| \text{ and } \|z - x_{j-1}\| < \|z - x_j\| \bigr\}.
$$
**Claim.** The open sets $S_2, S_3, \dots, S_n$ are **pairwise disjoint** (and each is disjoint from $X_\lambda \cup \{x_0, \dots, x_n\}$).

*Proof.* Take $2 \le j < k \le n$ and suppose $z \in S_j \cap S_k$.
- If $k = j + 1$: $z \in S_j$ implies $\|z - x_{j-1}\| < \|z - x_j\|$, while $z \in S_{j+1}$ implies $\|z - x_j\| < \|z - x_{j-1}\|$, a contradiction.
- If $k \ge j + 2$: $z \in S_j$ implies $\|z - x_{j-1}\| < \tfrac{1}{2}$ and $z \in S_k$ implies $\|z - x_{k-1}\| < \tfrac{1}{2}$, so $\|x_{k-1} - x_{j-1}\| < 1$ by the triangle inequality, contradicting chordlessness since $(k-1)-(j-1) = k-j \ge 2$. $\square$

### 3. Slivnyak–Mecke Formula and Transfer Operator

For each $n \ge 2$, let $N_n$ be the number of ordered $n$-tuples $(x_1, \dots, x_n)$ of distinct points of $X_\lambda$ such that (setting $x_0 = 0$) the tuple satisfies properties (1)–(2) (full chordlessness) and $X_\lambda \cap \bigcup_{j=2}^n S_j(x_{j-2}, x_{j-1}, x_j) = \emptyset$.

Since $X_\lambda$ is a.s. locally finite, if the origin lies in an infinite component of $G_\lambda$, then $D_n \neq \emptyset$ for every $n \ge 1$, so $N_n \ge 1$ a.s. on that event. By Markov's inequality, the multivariate Slivnyak–Mecke formula (Last & Penrose, *Lectures on the Poisson Process*, Theorem 4.4), and pairwise disjointness of $S_2, \dots, S_n$ (each disjoint from $\{x_0, \dots, x_n\}$):
$$
\theta(\lambda) \;\le\; \mathbb{E}[N_n]
\;=\; \lambda^n \int_{(\mathbb{R}^2)^n} \mathbf{1}_{\text{chordless}}(x_0, \dots, x_n)
\prod_{j=2}^n e^{-\lambda \operatorname{Area}(S_j(x_{j-2}, x_{j-1}, x_j))}\, dx_1 \cdots dx_n.
$$
Now drop all chordless constraints with $j - i \ge 3$ (keeping only consecutive edge bounds $\|x_k - x_{k-1}\| \le 1$ and 2-step chordless bounds $\|x_j - x_{j-2}\| > 1$); since the integrand is nonnegative, this only increases the integral.

Change variables to step lengths $r_k = \|x_k - x_{k-1}\| \in (0, 1]$ and turn angles $\theta_j \in (-\pi, \pi]$ (the signed angle from $x_{j-1} - x_{j-2}$ to $x_j - x_{j-1}$). The angle of $x_1$ integrates to $2\pi$, and by reflection symmetry across the line through $x_{j-2}$ and $x_{j-1}$, $\operatorname{Area}(S_j)$ and $\|x_j - x_{j-2}\|^2 = r_{j-1}^2 + r_j^2 + 2 r_{j-1} r_j \cos\theta_j$ are even functions of $\theta_j$. Defining the positive integral operator $T_\lambda$ on bounded measurable functions on $(0, 1]$ by
$$
(T_\lambda f)(r_1) := \int_0^1 K_\lambda(r_1, r_2) f(r_2)\, dr_2, \qquad
K_\lambda(r_1, r_2) := 2 r_2 \int_0^\pi \mathbf{1}\bigl[r_1^2 + r_2^2 + 2 r_1 r_2 \cos\theta > 1\bigr] e^{-\lambda A(r_1, r_2, \theta)}\, d\theta,
$$
where $A(r_1, r_2, \theta) = \operatorname{Area}(S(r_1, r_2, \theta))$, we obtain
$$
\theta(\lambda) \;\le\; 2\pi \lambda \int_0^1 r_1 \bigl(\lambda^{n-1} T_\lambda^{n-1} \mathbf{1}\bigr)(r_1)\, dr_1 \qquad \forall\, n \ge 2.
$$

**Collatz–Wielandt Criterion.** Partition $(0, 1]$ (up to measure-zero endpoints) into $M = 144$ intervals $I_0, \dots, I_{M-1}$, and let $A \in \mathbb{R}_{\ge 0}^{M \times M}$ satisfy
$$
A_{i,j} \;\ge\; \sup_{r_1 \in I_i} \int_{I_j} K_\lambda(r_1, r_2)\, dr_2 \qquad \forall\, i, j.
$$
If there exists a strictly positive vector $w \in \mathbb{R}_{>0}^M$ and $\gamma \in (0, 1)$ such that
$$
\lambda \sum_{j=0}^{M-1} A_{i,j} w_j \;\le\; \gamma w_i \qquad \forall\, i \in \{0, \dots, M-1\},
$$
then the piecewise-constant function $h(r) := w_i$ on $I_i$ satisfies $\lambda (T_\lambda h)(r) \le \gamma h(r)$ on $(0, 1]$, hence by positivity of $T_\lambda$, $\lambda^{n-1} (T_\lambda^{n-1} \mathbf{1})(r) \le (\max w / \min w)\gamma^{n-1} \to 0$ as $n \to \infty$. Therefore $\theta(\lambda) = 0$, and since $\theta$ is nondecreasing, $\lambda_c \ge \lambda$.

### 4. Exact Geometry of $S(r_1, r_2, \theta)$ and Zero-Float Interval Bounds

Place $x_{j-1} = (0, 0)$ and rotate so $x_j = (r_2, 0)$; then $x_{j-2} = (p_{1u}, p_{1v}) = (-r_1\cos\theta, r_1\sin\theta)$ for $\theta \in [0, \pi]$. A point $z = (u, v)$ belongs to $S(r_1, r_2, \theta)$ iff:
1. $u^2 + v^2 < 1/4$,
2. $u < r_2/2$ (equivalent to $\|z\|^2 < \|z - x_j\|^2$),
3. $v^2 < 2 r_2 u - u^2$ (equivalent to $\|z - x_j\|^2 < r_2^2$; note $2 r_2 u - u^2$ is strictly increasing on $[0, r_2/2]$),
4. $(u - p_{1u})^2 + (v - p_{1v})^2 < 1$,
5. $v\sin\theta < r_1/2 + u\cos\theta$ (equivalent to $\|z\|^2 < \|z - x_{j-2}\|^2$ after dividing by $2 r_1 > 0$).

In `run.py` (fixed-point scale $Q = 10^{18}$, zero floating-point arithmetic):
- **$\pi$ enclosure:** Machin's formula $\pi/4 = 4\arctan(1/5) - \arctan(1/239)$ with alternating series bounds gives $[{\pi_{\mathrm{lo}}}/Q, {\pi_{\mathrm{hi}}}/Q]$ of width $10^{-18}$.
- **Trigonometric table ($N_a = 72$ bins):** Covering $[0, \pi_{\mathrm{hi}}/Q]$, each bin endpoint is enclosed via 16-term Taylor polynomials plus exact Lagrange remainder bounds, widened across the bin (using crossing checks at $\pi/2$ and $\pi$).
- **2-step chordless cutoff:** For a box $[r_{1,\mathrm{lo}}, r_{1,\mathrm{hi}}] \times [r_{2,\mathrm{lo}}, r_{2,\mathrm{hi}}] \times [\theta_0, \theta_1]$ with $\cos\theta \in [c_{\mathrm{lo}}/Q, c_{\mathrm{hi}}/Q]$ and $\sin\theta \in [s_{\mathrm{lo}}/Q, s_{\mathrm{hi}}/Q]$ ($s_{\mathrm{lo}} \ge 0$), let $f(r_1, r_2, \theta) = r_1^2 + r_2^2 + 2 r_1 r_2 \cos\theta$. If $f(r_1, r_2, \theta) > 1$ for some $(r_1, r_2) \in [0, 1]^2$ and $\theta \in [\theta_0, \theta_1]$, then necessarily $r_1^2 + 2 r_1 r_2 \cos\theta > 1 - r_2^2 \ge 0$, which forces $\partial f/\partial r_1 = 2(r_1 + r_2 \cos\theta) > r_1 > 0$ (and similarly $\partial f/\partial r_2 > r_2 > 0$). Hence $f(r_{1,\mathrm{hi}}, r_{2,\mathrm{hi}}, \theta) > 1$ as well, i.e. $\cos\theta > c_{\min} := (1 - r_{1,\mathrm{hi}}^2 - r_{2,\mathrm{hi}}^2)/(2 r_{1,\mathrm{hi}} r_{2,\mathrm{hi}})$.
  - If $c_{\mathrm{hi}}/Q \le c_{\min}$, the box is skipped identically.
  - On partial cutoff bins where $c_{\mathrm{lo}}/Q \le c_{\min} < c_{\mathrm{hi}}/Q$ and $s_{\mathrm{lo}} > 0$, the mean value theorem gives $\theta - \theta_0 \le (c_{\mathrm{hi}} - c_{\min,\mathrm{lo}})/s_{\mathrm{lo}}$.
- **Inscribed strip lower bound on $A(r_1, r_2, \theta)$ ($N_s = 32$ strips):** On $[0, \min(1/2, r_{2,\mathrm{lo}}/2)]$, each strip $[u_a, u_b]$ finds an inscribed vertical interval $[v_{\mathrm{lo}}, v_{\mathrm{hi}}]$ satisfying (1)–(5) simultaneously for all $(r_1, r_2, \theta)$ in the box, using `math.isqrt` rounded downward and exact floor division (valid for both signs of the half-plane RHS).
- **Exponential upper bound:** For all $x \ge 0$, Taylor's theorem with integral remainder gives $e^{-x} \le \sum_{m=0}^{10} (-x)^m / m!$, evaluated with outward integer rounding at $x_{\mathrm{lo}} \le \lambda A_{\mathrm{lo}}$.
- **Exact Collatz–Wielandt check:** Integer power iteration produces a positive integer vector $w \in \mathbb{Z}_{>0}^{144}$, and `run.py` verifies strictly in exact integer arithmetic that for $\lambda = 39/50 = 0.7800$,
  $$
  \max_{0 \le i < 144} \frac{\lambda \sum_{j=0}^{143} (A_{i,j}/Q) w_j}{w_i} \;\le\; \frac{786196}{786393} \;<\; 1.
  $$
  Hence $\lambda_c \ge 0.7800$.

---

## Part II: Certified Upper Bound $\lambda_c \le 3.2162$

The upper bound follows the exact construction and proof verified in `chelindos-eng-1`: tile $\mathbb{R}^2$ by pairwise disjoint open regular hexagons $H_v$ of circumradius $s = 307/1000$ centered at the triangular lattice $\mathbb{T}$, and shrink each to the concentric truncated regular hexagon (compact convex 12-gon)
$$
K_0 = \bigl\{(u, y) : |u| \le \tfrac{\sqrt{3}}{2} s,\;\; |y| + \tfrac{|u|}{\sqrt{3}} \le s,\;\; |y| \le r,\;\; \sqrt{3}|u| + |y| \le 2r\bigr\}
$$
with $r = 297/1000$. By the Brunn–Minkowski inequality, $p \mapsto \operatorname{Area}(K_1 \cap \overline{B}(p, 1))^{1/2}$ is concave on $K_0$, so $A_{\min} = \min_{p \in K_0} \operatorname{Area}(K_1 \cap \overline{B}(p, 1))$ is attained at one of the 12 vertices of $K_0$. A sequential cluster exploration of $G_\lambda$ queries each cell $K_v$ at most once and stochastically dominates i.i.d. Bernoulli($p_0$) site percolation on $\mathbb{T}$ with $p_0 = 1 - e^{-\lambda A_{\min}}$. By Kesten's theorem ($p_c^{\mathrm{site}}(\mathbb{T}) = 1/2$), any $\lambda > \ln(2)/A_{\min}$ gives $\theta(\lambda) > 0$, hence $\lambda_c \le \lambda$. Using 20,000 exact integer strips at scale $Q_U = 10^{24}$ and a 40-term exact rational upper bound on $\ln 2$, `run.py` certifies $3.2162 \cdot A_{\mathrm{lo}} > L_{\mathrm{hi}} \ge \ln 2$, hence $\lambda_c \le 3.2162$.

---

## References

- G. Last and M. Penrose (2017), *Lectures on the Poisson Process*, Cambridge University Press (Chapter 4: multivariate Mecke equation).
- H. Kesten (1980), *The critical probability of bond percolation on the square lattice equals 1/2*, Comm. Math. Phys. 74, 41–59 (and site percolation on $\mathbb{T}$ equals $1/2$).
- Z. Kong and E. M. Yeh (2007), *Analytical lower bounds on the critical density of continuum percolation*, arXiv:math/0610751v3 ($\lambda_c \ge 4/(3\sqrt{3}) \approx 0.769800$).
- R. Meester and R. Roy (1996), *Continuum Percolation*, Cambridge University Press.
