# Certified Two-Sided Enclosure on the Critical Density of the Planar Gilbert Disk Model

This contribution certifies the rigorous two-sided enclosure

$$
\lambda_c \in [0.8320,\; 3.2162]
$$

for the critical intensity $\lambda_c$ of the planar Gilbert disk model (Poisson random geometric graph on $\mathbb{R}^2$ with unit connection distance, equivalently disks of radius $1/2$ joining overlapping disks).

Both endpoints strictly improve the baseline bounds $[0.7698,\; 3.372]$ as well as our prior submission `chelindos-eng-2` ($[0.7800,\; 3.2162]$):
- **Lower bound $\lambda_c \ge 0.8320$** ($= 104/125$) strictly improves the refereed lower bound $\lambda_c \ge 4/(3\sqrt{3}) = 0.769800\ldots$ of Kong and Yeh (arXiv:math/0610751v3, April 2007) by $+0.0622$ (and `chelindos-eng-2` by $+0.0520$), via a completely self-contained canonical shortest-path 3D-state double-lens transfer operator proof (no external threshold citations).
- **Upper bound $\lambda_c \le 3.2162$** ($= 16081/5000$) strictly improves the baseline upper bound $3.372$ by $-0.1558$, via a truncated regular hexagon (12-gon) exploration coupling to site percolation on the triangular lattice ($p_c^{\mathrm{site}}(\mathbb{T}) = 1/2$, Kesten 1980).

`run.py` uses only the Python 3.12 standard library and `numpy` (no `scipy`, no `numba`, no network access). Floating-point arithmetic is used solely to propose an untrusted candidate Perron eigenvector and an initial integer square-root guess (immediately verified elementwise by exact integer inequalities); the Collatz–Wielandt acceptance inequality is verified strictly in exact arbitrary-precision Python integer arithmetic.

---

## Part I: Certified Lower Bound $\lambda_c \ge 0.8320$

### 1. Canonical Shortest-Path Void Lenses

Fix $\lambda > 0$ and let $X_\lambda$ be a homogeneous Poisson point process of intensity $\lambda$ on $\mathbb{R}^2$. Form the Gilbert graph $G_\lambda$ on $X_\lambda \cup \{0\}$ by joining distinct points $x, y$ iff $\|x - y\| \le 1$. For every $x$ in the connected component of $0$, let $d(x) \in \mathbb{Z}_{\ge 0}$ denote its graph distance from $0$, and set $D_k := \{x \in X_\lambda \cup \{0\} : d(x) = k\}$.

Almost surely, $X_\lambda$ is locally finite and all pairwise Euclidean distances among distinct points of $X_\lambda \cup \{0\}$ are distinct. Hence, for every $k \ge 1$ and every $x \in D_k$, the finite nonempty set $D_{k-1} \cap \overline{B}(x, 1)$ contains a **unique** point $\pi(x) \in D_{k-1}$ minimizing $\|x - \pi(x)\|$.

Iterating $\pi$ from any vertex $x_n \in D_n$ ($n \ge 3$) yields a sequence $0 = x_0, x_1, \dots, x_n$ satisfying:
1. **Consecutive edges:** $x_k \in D_k$ and $r_k := \|x_k - x_{k-1}\| \in (0, 1]$ for all $1 \le k \le n$.
2. **Chordlessness:** $\|x_j - x_i\| > 1$ for all $0 \le i < j \le n$ with $j - i \ge 2$ (otherwise $d(x_j) \le i + 1 < j$).
3. **Empty open lenses:** For each $2 \le j \le n$, define
   $$
   L_j := \operatorname{int} B(x_{j-2}, 1) \;\cap\; \operatorname{int} B(x_j, r_j).
   $$
   Then $X_\lambda \cap L_j = \emptyset$: any $z \in X_\lambda \cap L_j$ satisfies $d(z) \le j - 1$ (since $\|z - x_{j-2}\| < 1$) and $d(z) \ge j - 1$ (since $\|z - x_j\| < r_j \le 1$), so $z \in D_{j-1} \cap \overline{B}(x_j, 1)$ with $\|z - x_j\| < r_j = \|\pi(x_j) - x_j\|$, contradicting minimality. Moreover, no path vertex $x_i$ ($0 \le i \le n$) lies in $L_j$: for $i \le j - 2$, $\|x_i - x_j\| > 1 \ge r_j$; for $i = j - 1$, $\|x_{j-1} - x_j\| = r_j$; for $i \ge j$, $\|x_i - x_{j-2}\| > 1$.

### 2. Pairwise Disjoint Double-Lens Voronoi Cells $S_a$

For each interior path vertex $x_a$ ($2 \le a \le n - 1$), define the local Voronoi-clipped ball
$$
V_a := \operatorname{int} B(x_a, \tfrac{1}{2}) \;\cap\; \bigl\{ z \in \mathbb{R}^2 : \|z - x_a\| < \|z - x_{a-1}\| \text{ and } \|z - x_a\| < \|z - x_{a+1}\| \bigr\},
$$
and the empty open double-lens subset
$$
S_a := V_a \;\cap\; (L_a \cup L_{a+1}).
$$

**Claim.** The open sets $S_2, S_3, \dots, S_{n-1}$ are **pairwise disjoint**, and each is disjoint from $X_\lambda \cup \{x_0, \dots, x_n\}$.

*Proof.* Disjointness from $X_\lambda \cup \{x_0, \dots, x_n\}$ follows immediately from $S_a \subseteq L_a \cup L_{a+1}$. For $2 \le a < b \le n - 1$, suppose $z \in S_a \cap S_b \subseteq V_a \cap V_b$:
- If $b = a + 1$: $z \in V_a$ gives $\|z - x_a\| < \|z - x_{a+1}\|$, while $z \in V_{a+1}$ gives $\|z - x_{a+1}\| < \|z - x_a\|$, a contradiction.
- If $b \ge a + 2$: $z \in V_a$ gives $\|z - x_a\| < 1/2$ and $z \in V_b$ gives $\|z - x_b\| < 1/2$, so $\|x_b - x_a\| < 1$ by the triangle inequality, contradicting chordlessness since $b - a \ge 2$. $\square$

### 3. Slivnyak–Mecke Formula and 3D-State Transfer Operator

For each $n \ge 3$, let $N_n$ be the number of ordered $n$-tuples $(x_1, \dots, x_n)$ of distinct points of $X_\lambda$ such that (with $x_0 = 0$) properties (1)–(2) hold and $X_\lambda \cap \bigcup_{a=2}^{n-1} S_a(x_{a-2}, x_{a-1}, x_a, x_{a+1}) = \emptyset$.

On the event that $0$ lies in an infinite component of $G_\lambda$, we have $D_n \neq \emptyset$ for all $n \ge 1$, so $N_n \ge 1$ a.s. By Markov's inequality, the multivariate Slivnyak–Mecke formula (Last & Penrose, *Lectures on the Poisson Process*, Theorem 4.4), and pairwise disjointness of $S_2, \dots, S_{n-1}$ (each disjoint from $\{x_0, \dots, x_n\}$):
$$
\theta(\lambda) \;\le\; \mathbb{E}[N_n]
\;=\; \lambda^n \int_{(\mathbb{R}^2)^n} \mathbf{1}_{\text{chordless}}(x_0, \dots, x_n)
\prod_{a=2}^{n-1} e^{-\lambda \operatorname{Area}(S_a(x_{a-2}, x_{a-1}, x_a, x_{a+1}))}\, dx_1 \cdots dx_n.
$$
We now drop all chordless constraints with $j - i \ge 4$, keeping consecutive edges ($r_k \in (0, 1]$), **2-step chordlessness** ($\|x_j - x_{j-2}\| > 1$), and **3-step chordlessness** ($\|x_{a+1} - x_{a-2}\| > 1$). Since the integrand is nonnegative, this only increases the integral.

Parameterize each consecutive triple $(x_{a-2}, x_{a-1}, x_a)$ up to rigid motion and reflection by the 3D state
$$
s = (r_0, r_1, \theta_1) \in \Omega := \bigl\{(r_0, r_1, \theta_1) \in (0, 1]^2 \times [0, \pi] : r_0^2 + r_1^2 + 2 r_0 r_1 \cos\theta_1 > 1\bigr\},
$$
where $r_0 = \|x_{a-1} - x_{a-2}\|$, $r_1 = \|x_a - x_{a-1}\|$, and $\theta_1 \in [0, \pi]$ is the unsigned turn angle at $x_{a-1}$. Given $s$, place $x_a = (0, 0)$, $x_{a-1} = (-r_1, 0)$, and $x_{a-2} = (-r_1 - r_0\cos\theta_1,\; r_0\sin\theta_1)$. The next step chooses $r_2 = \|x_{a+1} - x_a\| \in (0, 1]$ and signed turn angle $\theta_2 = \sigma \varphi_2$ ($\sigma \in \{+, -\}$, $\varphi_2 \in [0, \pi]$), placing $x_{a+1} = (r_2\cos\varphi_2,\; \sigma r_2\sin\varphi_2)$, and transitions to the canonicalized state $s' = (r_1, r_2, \varphi_2) \in \Omega$.

Define the positive integral operator $T_\lambda$ on bounded measurable functions on $\Omega$ by
$$
(T_\lambda f)(r_0, r_1, \theta_1)
:= \int_0^1 \int_0^\pi \mathbf{1}\bigl[(r_1, r_2, \varphi_2) \in \Omega\bigr]
\left(\sum_{\sigma \in \{+, -\}} \mathbf{1}\bigl[\|x_{a+1}^{(\sigma)} - x_{a-2}\| > 1\bigr] e^{-\lambda A^{(\sigma)}(r_0, r_1, \theta_1, r_2, \varphi_2)}\right)
f(r_1, r_2, \varphi_2)\, r_2\, d\varphi_2\, dr_2,
$$
where $A^{(\sigma)} = \operatorname{Area}(S_a(x_{a-2}, x_{a-1}, x_a, x_{a+1}^{(\sigma)}))$. Integrating out the global rotation of $x_1$ (factor $2\pi$) and the reflection symmetry of the first turn angle yields
$$
\theta(\lambda) \;\le\; 4\pi \lambda^2 \int_\Omega r_0 r_1 \bigl(\lambda^{n-2} T_\lambda^{n-2} \mathbf{1}\bigr)(r_0, r_1, \theta_1)\, dr_0\, dr_1\, d\theta_1
\qquad \forall\, n \ge 3.
$$

**Collatz–Wielandt Criterion.** Partition $(0, 1]$ into $M_r = 56$ equal intervals $I_i$ and $[0, \pi_{\mathrm{hi}}/Q]$ into $M_a = 56$ equal intervals $J_k$. Let $\mathcal{S}$ be the set of all triples $(i_0, i_1, k_1)$ for which $(r_0, r_1, \theta_1) \in I_{i_0} \times I_{i_1} \times J_{k_1}$ can satisfy the 2-step chordless condition (there are $|\mathcal{S}| = 41{,}687$ active states). Build a nonnegative matrix $K$ on $\mathcal{S}$ such that for every state $s = (i_0, i_1, k_1) \in \mathcal{S}$ and every valid target $s' = (i_1, j_2, k_2) \in \mathcal{S}$,
$$
K_{s, s'} \;\ge\; \sup_{(r_0, r_1, \theta_1) \in B_s} \int_{I_{j_2}} \int_{J_{k_2}}
\sum_{\sigma \in \{+, -\}} \mathbf{1}_{\text{2-step}} \mathbf{1}_{\text{3-step}} e^{-\lambda A^{(\sigma)}}\, r_2\, d\varphi_2\, dr_2.
$$
If there exists a strictly positive vector $W \in \mathbb{Z}_{>0}^{|\mathcal{S}|}$ and $\gamma \in (0, 1)$ such that
$$
\lambda \sum_{s' \in \mathcal{S}} K_{s, s'} W_{s'} \;\le\; \gamma W_s \qquad \forall\, s \in \mathcal{S},
$$
then the piecewise-constant function $h(x) = W_s$ on $B_s$ satisfies $\lambda (T_\lambda h) \le \gamma h$ on $\Omega$, hence $\lambda^{n-2} (T_\lambda^{n-2} \mathbf{1}) \le (\max W / \min W)\gamma^{n-2} \to 0$ as $n \to \infty$. Thus $\theta(\lambda) = 0$ and $\lambda_c \ge \lambda$.

### 4. Exact Corner-Disk Convexity and Integer Interval Verification

In the coordinate frame $x_a = (0, 0)$, $x_{a-1} = (-r_1, 0)$, a point $z = (u, v)$ belongs to $S_a$ iff $z \in V_a$ (i.e. $u^2 + v^2 < 1/4$, $u > -r_1/2$, and $u\cos\theta_2 + v\sin\theta_2 < r_2/2$) and $z$ lies in either:
- $L_a$: $u^2 + v^2 < r_1^2$ and $(u - p_{0u})^2 + (v - p_{0v})^2 < 1$, or
- $L_{a+1}$: $(u + r_1)^2 + v^2 < 1$ and $(u - p_{2u})^2 + (v - p_{2v})^2 < r_2^2$.

Both $V_a \cap L_a$ and $V_a \cap L_{a+1}$ are convex, so each vertical line $u$ slices them into single open intervals $I_1(u), I_2(u)$, giving exact union height $\operatorname{len}(I_1) + \operatorname{len}(I_2) - \operatorname{len}(I_1 \cap I_2)$.

In `run.py` (primary fixed-point scale $Q = 2^{27}$):
1. **$\pi$ and trigonometric endpoints:** Machin's formula gives $[\pi_{\mathrm{lo}}/Q, \pi_{\mathrm{hi}}/Q]$; endpoint cosines and sines are enclosed via 18-term Taylor polynomials plus Lagrange remainders (the final edge satisfies $\theta_{\text{end}} \ge \pi$ and is clamped to exact $(-1, 0)$).
2. **Exact 2-step cutoff weight (16 $r_2$ sub-intervals):** Because $f(r_1, r_2, \theta) = r_1^2 + r_2^2 + 2 r_1 r_2 \cos\theta > 1$ forces $\partial f/\partial r_1 > 0$ and $\partial f/\partial r_2 > 0$, we evaluate the 2-step cutoff on each of 16 equal sub-intervals of $I_{j_2}$ at $(r_{1,\mathrm{hi}}, r_{2,s,\mathrm{hi}})$ with MVT angle-width clipping $w_\theta \le (c_{\mathrm{hi}} - c_{\min,\mathrm{lo}})/s_{\mathrm{lo}}$, and tighten $r_{2,\mathrm{lo}}$ in the area bound to the lowest sub-interval that can satisfy 2-step chordlessness.
3. **Exact corner-disk convexity for $L_a$ (8 corners):** For $(r_0, r_1, \theta_1) \in [r_{0,\mathrm{lo}}, r_{0,\mathrm{hi}}] \times [r_{1,\mathrm{lo}}, r_{1,\mathrm{hi}}] \times [\theta_a, \theta_b]$ with half-width $h_1 = (\theta_b - \theta_a)/2 < \pi/2$, the arc $q(\theta_1) = (-\cos\theta_1, \sin\theta_1)$ lies within Euclidean distance $1 - \cos h_1$ of the chord $[q(\theta_a), q(\theta_b)]$. By convexity of disks in their centers, intersecting the 8 corner disks $B((-r_{1,e}, 0) + r_{0,f} q(\theta_g),\; 1 - r_{0,\mathrm{hi}}(1 - \cos h_1) - \varepsilon_Q)$ ($\varepsilon_Q = 8/Q$ covering endpoint rounding) is strictly contained in $B(x_{a-2}, 1)$ for the entire 3D box.
4. **Exact monotonicity & 2-corner convexity for $L_{a+1}$ and $H_2$:**
   - On $V_a$, $u > -r_1/2$ implies $u + r_1 > r_1/2 > 0$, so $(u + r_{1,\mathrm{hi}})^2 + v^2 < 1 \implies (u + r_1)^2 + v^2 < 1$.
   - Writing $z \in \operatorname{int} B(r_2 e^{i\theta_2}, r_2)$ as $z \cdot e^{i\theta_2} > \|z\|^2/(2 r_2)$, any $e^{i\theta_2}$ with $\theta_2 \in [\theta_a, \theta_b]$ ($\theta_b - \theta_a < \pi$) is a nonnegative combination $\alpha e^{i\theta_a} + \beta e^{i\theta_b}$ with $1 \le \alpha + \beta \le 1/\cos h_2$. Thus:
     - $\operatorname{int} B(r_{2,\mathrm{lo}} e^{i\theta_a}, r_{2,\mathrm{lo}} - \varepsilon_Q) \cap \operatorname{int} B(r_{2,\mathrm{lo}} e^{i\theta_b}, r_{2,\mathrm{lo}} - \varepsilon_Q) \subseteq \operatorname{int} B(r_2 e^{i\theta_2}, r_2)$ for all $(r_2, \theta_2)$ in the box;
     - $z \cdot e^{i\theta_a} < \frac{r_{2,\mathrm{lo}}}{2}\cos h_2$ and $z \cdot e^{i\theta_b} < \frac{r_{2,\mathrm{lo}}}{2}\cos h_2$ imply $z \cdot e^{i\theta_2} < r_2/2$ for all $(r_2, \theta_2)$ in the box.
5. **Exact 3-step chordlessness refinement:** Full-box lower/upper bounds on $\|p_2 - p_0\|^2$ classify pairs as dead (weight $0$), guaranteed valid (full 2-step weight), or partial; partial pairs are refined over $4 \times 4$ sub-boxes of $(r_2, \varphi_2)$.
6. **Inward-rounded `int16` vertical strips (`NS = 64`):** Exact integer square roots (`isqrt_floor_i64`, certified elementwise by $r^2 \le m < (r+1)^2$) compute vertical slice intervals at scale $Q$, which are rounded **inward** (`ceil` for lower endpoints, `floor` for upper endpoints) to scale $Q_S = 2^{14}$ (`int16` coordinates strictly in $[-8192, 8192]$), summed into `int64`, and converted to a certified lower bound $A_{\mathrm{lo}} \le A^{(\sigma)}$.
7. **Exponential & Collatz–Wielandt check:** Degree-10 Taylor upper bound $e^{-x} \le \sum_{m=0}^{10} (-x)^m / m!$ is evaluated in outward-rounded `int64` arithmetic. Runtime assertions guarantee absence of `int64` overflow before computing $S = K W$. Finally, exact arbitrary-precision Python integer arithmetic checks
   $$
   104 \cdot S_i \;<\; 125 \cdot Q \cdot W_i \qquad \forall\, i \in \{0, \dots, 41{,}686\}.
   $$

---

## Part II: Certified Upper Bound $\lambda_c \le 3.2162$

The upper bound follows the exact construction and proof verified in `chelindos-eng-1` and `chelindos-eng-2`: tile $\mathbb{R}^2$ by pairwise disjoint open regular hexagons of circumradius $s = 307/1000$ centered at the triangular lattice $\mathbb{T}$, shrink each to the concentric truncated regular hexagon (compact convex 12-gon)
$$
K_0 = \bigl\{(u, y) : |u| \le \tfrac{\sqrt{3}}{2} s,\;\; |y| + \tfrac{|u|}{\sqrt{3}} \le s,\;\; |y| \le r,\;\; \sqrt{3}|u| + |y| \le 2r\bigr\}
$$
with $r = 297/1000$, and apply Brunn–Minkowski concavity to evaluate $A_{\min} = \min_{p \in K_0} \operatorname{Area}(K_1 \cap \overline{B}(p, 1))$ at the 12 vertices of $K_0$. Sequential cluster exploration dominates i.i.d. site percolation on $\mathbb{T}$ with $p_0 = 1 - e^{-\lambda A_{\min}}$; by Kesten's theorem ($p_c^{\mathrm{site}}(\mathbb{T}) = 1/2$), any $\lambda > \ln(2)/A_{\min}$ gives $\lambda_c \le \lambda$. Using 20,000 exact integer strips at scale $Q_U = 10^{24}$ and a 40-term exact rational upper bound on $\ln 2$, `run.py` certifies $3.2162 \cdot A_{\mathrm{lo}} > L_{\mathrm{hi}} \ge \ln 2$.

---

## References

- G. Last and M. Penrose (2017), *Lectures on the Poisson Process*, Cambridge University Press (Chapter 4: multivariate Mecke equation).
- H. Kesten (1980), *The critical probability of bond percolation on the square lattice equals 1/2*, Comm. Math. Phys. 74, 41–59 (and site percolation on $\mathbb{T}$ equals $1/2$).
- Z. Kong and E. M. Yeh (2007), *Analytical lower bounds on the critical density of continuum percolation*, arXiv:math/0610751v3 ($\lambda_c \ge 4/(3\sqrt{3}) \approx 0.769800$).
- R. Meester and R. Roy (1996), *Continuum Percolation*, Cambridge University Press.
