# Certified Upper Bound on the Critical Density of the Planar Gilbert Disk Model

This contribution certifies the rigorous enclosure

$$
\lambda_c \in [0.7698,\; 3.2162]
$$

for the critical intensity $\lambda_c$ of the planar Gilbert disk model (Poisson random geometric graph on $\mathbb{R}^2$ with connection distance $1$, equivalently disks of radius $1/2$). The upper bound $3.2162$ strictly improves the baseline upper bound $3.372$ by $0.1558$. The lower endpoint $0.7698$ is the refereed bound $\lambda_c \ge 4/(3\sqrt{3}) = 0.769800\ldots$ of Kong and Yeh (arXiv:math/0610751v3, April 2007), also checked in exact integer arithmetic by `run.py`.

`run.py` uses only the Python 3.12 standard library (`fractions.Fraction`, `math.isqrt`, `json`, `sys`), performs zero floating-point operations anywhere, requires no network access, and completes in under 1 second on one core.

---

## 1. Geometric Construction

Fix exact rational parameters $s = 307/1000$ and $r = 297/1000$, which satisfy $\frac{\sqrt{3}}{2} s < r < s$.

Consider the triangular lattice
$$
\mathbb{T} = \left\{ c_{i,j} = i(\sqrt{3}\,s,\, 0) + j\!\left(\tfrac{\sqrt{3}}{2}\,s,\, \tfrac{3}{2}\,s\right) : (i,j) \in \mathbb{Z}^2 \right\},
$$
where two vertices are adjacent iff $\|c_u - c_v\| = \sqrt{3}\,s$ (6 nearest neighbors per site). The open Voronoi cell $H_v = \{x \in \mathbb{R}^2 : \|x - c_v\| < \|x - c_w\|\ \forall w \neq v\}$ is the open regular hexagon of circumradius $s$ centered at $c_v$:
$$
H_v = c_v + \left\{ (u, y) \in \mathbb{R}^2 : |u| < \tfrac{\sqrt{3}}{2}\,s,\;\; |y| + \tfrac{|u|}{\sqrt{3}} < s \right\}.
$$
Inside each $H_v$, define the concentric truncated regular hexagon (compact convex 12-gon)
$$
K_v = c_v + K_0, \qquad
K_0 = \left\{ (u, y) \in \mathbb{R}^2 : |u| \le \tfrac{\sqrt{3}}{2}\,s,\;\; |y| + \tfrac{|u|}{\sqrt{3}} \le s,\;\; |y| \le r,\;\; \sqrt{3}\,|u| + |y| \le 2r \right\}.
$$
(For $v$ we take the interior of $K_v$ when intersecting with $H_v$ so that all cells are strictly pairwise disjoint; boundary points have Lebesgue measure $0$ and do not affect areas or the a.s. behavior of the Poisson process, while $0 = c_0 \in \operatorname{int}(K_0)$.)

Properties of $\{K_v : v \in \mathbb{T}\}$:
1. **Pairwise disjoint:** Since $K_v \subset \overline{H_v}$ and the open Voronoi cells $H_v$ are pairwise disjoint, the sets $\operatorname{int}(K_v)$ are pairwise disjoint (and a.s. no point of $X_\lambda$ lies on $\bigcup_v \partial K_v$).
2. **Origin contained:** $0 = c_0 \in \operatorname{int}(K_0)$.
3. **6-fold rotational symmetry:** Both $H_0$ and the clipping inequalities $|(\cos\theta_k)\,u + (\sin\theta_k)\,y| \le r$ ($\theta_k = \pi/6, \pi/2, 5\pi/6$) are invariant under rotation by $\pi/3$. Hence, for every pair of adjacent vertices $(u, v)$ in $\mathbb{T}$, the quantity
   $$
   A_{\min} := \min_{p \in K_0} \operatorname{Area}\bigl(K_1 \cap \overline{B}(p, 1)\bigr), \qquad K_1 = K_0 + (\sqrt{3}\,s, 0),
   $$
   satisfies $\operatorname{Area}(K_v \cap \overline{B}(p, 1)) \ge A_{\min}$ for every $p \in K_u$.

---

## 2. Reduction to Site Percolation on the Triangular Lattice

**Theorem (Cluster-Exploration Coupling).**
*For every $\lambda > 0$, let $p_0 := 1 - e^{-\lambda A_{\min}}$. Then*
$$
\theta(\lambda) \;\ge\; \mathbb{P}_{p_0}\bigl(|C_\omega(0)| = \infty \mid \omega(0) = 1\bigr),
$$
*where $\mathbb{P}_{p_0}$ is i.i.d. Bernoulli($p_0$) site percolation on $\mathbb{T}$. By Kesten's theorem (1980), $p_c^{\mathrm{site}}(\mathbb{T}) = 1/2$; therefore, any $\lambda > \ln(2)/A_{\min}$ satisfies $p_0 > 1/2$, hence $\theta(\lambda) > 0$, and thus $\lambda_c \le \lambda$.*

**Proof.**
Fix a deterministic enumeration of $V(\mathbb{T})$ beginning with $0$. On a probability space supporting the intensity-$\lambda$ Poisson point process $X_\lambda$ (restricted a.s. to $\bigcup_v \operatorname{int}(K_v)$) and an independent family $(U_v)_{v \in V(\mathbb{T}) \setminus \{0\}}$ of i.i.d. $\mathrm{Unif}(0,1)$ random variables, define a sequential exploration maintaining disjoint sets $A_t$ (active/open), $C_t$ (closed), $D_t$ (assigned post-termination), and $U_t = V(\mathbb{T}) \setminus (A_t \cup C_t \cup D_t)$:

- **Initialization ($t = 0$):** Set $A_0 = \{0\}$, $C_0 = D_0 = \emptyset$, $p_0^* = 0 \in \operatorname{int}(K_0)$, and $\omega(0) = 1$.
- **Step $t \ge 1$:**
  - *Active phase:* If some vertex in $A_{t-1}$ has a neighbor in $U_{t-1}$, let $u_t \in A_{t-1}$ be the first such vertex and $v_t \in U_{t-1}$ its first neighbor in $U_{t-1}$ (under the fixed enumeration). Define
    $$
    Y_t := \mathbf{1}\bigl[X_\lambda \cap \operatorname{int}(K_{v_t}) \cap \overline{B}(p_{u_t}^*, 1) \neq \emptyset\bigr], \qquad
    q_t := 1 - \exp\!\bigl(-\lambda \operatorname{Area}(K_{v_t} \cap \overline{B}(p_{u_t}^*, 1))\bigr).
    $$
    Since $p_{u_t}^* \in \operatorname{int}(K_{u_t})$ and $(u_t, v_t)$ is an edge of $\mathbb{T}$, we have $q_t \ge p_0 > 0$. Set
    $$
    \omega(v_t) := Y_t \cdot \mathbf{1}\!\left[U_{v_t} \le \frac{p_0}{q_t}\right] \le Y_t.
    $$
    If $Y_t = 1$, let $p_{v_t}^*$ be the lexicographically smallest point of $X_\lambda \cap \operatorname{int}(K_{v_t}) \cap \overline{B}(p_{u_t}^*, 1)$ (which exists a.s. since $X_\lambda \cap K_{v_t}$ is finite a.s.), and set $A_t = A_{t-1} \cup \{v_t\}$, $C_t = C_{t-1}$, $D_t = D_{t-1}$.
    If $Y_t = 0$, set $A_t = A_{t-1}$, $C_t = C_{t-1} \cup \{v_t\}$, $D_t = D_{t-1}$.
  - *Post-termination phase:* If no vertex in $A_{t-1}$ has a neighbor in $U_{t-1}$, let $v_t$ be the first vertex in $U_{t-1}$, set $\omega(v_t) := \mathbf{1}[U_{v_t} \le p_0]$, and set $A_t = A_{t-1}$, $C_t = C_{t-1}$, $D_t = D_{t-1} \cup \{v_t\}$.

For any vertex $v \in V(\mathbb{T}) \setminus \{0\}$ never visited by the sequence $(v_t)_{t \ge 1}$, set $\omega(v) := \mathbf{1}[U_v \le p_0]$.

**Step 1 (Distribution of $\omega$).**
Let $\mathcal{F}_t$ be the $\sigma$-algebra generated by $(A_s, C_s, D_s, U_s)_{s \le t}$, the points $\{p_w^* : w \in A_t\}$, the restrictions $\{X_\lambda \cap \operatorname{int}(K_w) : w \in (A_t \cup C_t) \setminus \{0\}\}$, and $\{U_w : w \in (A_t \cup C_t \cup D_t) \setminus \{0\}\}$. At step $t$, the chosen vertex $v_t \in U_{t-1}$ is $\mathcal{F}_{t-1}$-measurable. For each fixed $v \neq 0$, on the event $\{v_t = v\} \in \mathcal{F}_{t-1}$, the cell $\operatorname{int}(K_v)$ is disjoint from all previously revealed cells, and $U_v$ has not been revealed. By spatial independence of the Poisson point process $X_\lambda$, conditional on $\mathcal{F}_{t-1}$ on $\{v_t = v\}$:
- In the active phase, $\mathbb{P}(Y_t = 1 \mid \mathcal{F}_{t-1}) = q_t$ and $q_t$ is $\mathcal{F}_{t-1}$-measurable with $0 < p_0/q_t \le 1$, so
  $$
  \mathbb{P}(\omega(v) = 1 \mid \mathcal{F}_{t-1}) = q_t \cdot \frac{p_0}{q_t} = p_0.
  $$
- In the post-termination phase, $\mathbb{P}(\omega(v) = 1 \mid \mathcal{F}_{t-1}) = \mathbb{P}(U_v \le p_0) = p_0$.

For any finite set $S \subset V(\mathbb{T}) \setminus \{0\}$ and any finite horizon $T \ge 0$, define $\omega^{(T)}(v) = \omega(v)$ if $v \in \{v_1, \dots, v_T\}$ and $\omega^{(T)}(v) = \mathbf{1}[U_v \le p_0]$ otherwise. Conditioning successively on $\mathcal{F}_T, \mathcal{F}_{T-1}, \dots, \mathcal{F}_0$ yields, for every $b \in \{0,1\}^S$,
$$
\mathbb{P}(\omega^{(T)}|_S = b) = \prod_{v \in S} p_0^{b_v}(1-p_0)^{1-b_v}.
$$
Since $S$ is finite, $\omega^{(T)}|_S = \omega|_S$ for all sufficiently large $T$ pointwise, so by bounded convergence $\mathbb{P}(\omega|_S = b) = \prod_{v \in S} p_0^{b_v}(1-p_0)^{1-b_v}$. Thus $(\omega(v))_{v \neq 0}$ are i.i.d. $\mathrm{Ber}(p_0)$ with $\omega(0) = 1$.

**Step 2 (Cluster inclusion).**
Let $A_\infty = \bigcup_{t \ge 0} A_t$ and $C_\infty = \bigcup_{t \ge 0} C_t$.
- By induction on $t$, every $w \in A_t$ carries a point $p_w^* \in (X_\lambda \cup \{0\}) \cap \operatorname{int}(K_w)$ connected to $p_0^* = 0$ by a finite path of edges of length $\le 1$ in $X_\lambda \cup \{0\}$. Because the cells $\operatorname{int}(K_w)$ are pairwise disjoint, the points $\{p_w^* : w \in A_\infty\}$ are pairwise distinct. Hence $|A_\infty| = \infty$ implies the origin lies in an infinite component of $X_\lambda \cup \{0\}$.
- Conversely, suppose $|A_\infty| < \infty$. Since $\mathbb{T}$ is locally finite (degree $6$), every vertex of $A_\infty$ has all its neighbors removed from $U_t$ in finitely many steps (because $u_t$ is always chosen first in the fixed enumeration). Thus every neighbor $v \notin A_\infty$ of $A_\infty$ enters $C_\infty$, which requires $Y_t = 0$ and therefore forces $\omega(v) = 0$. Hence the outer vertex boundary of $A_\infty$ is entirely closed in $\omega$, so $C_\omega(0) \subseteq A_\infty$ and $|C_\omega(0)| < \infty$.

Taking the contrapositive, $|C_\omega(0)| = \infty \implies |A_\infty| = \infty$, proving $\theta(\lambda) \ge \mathbb{P}_{p_0}(|C_\omega(0)| = \infty \mid \omega(0) = 1)$. When $p_0 > 1/2$, Kesten's theorem ($p_c^{\mathrm{site}}(\mathbb{T}) = 1/2$; see Kesten 1980, Bollobás–Riordan *Percolation* Ch. 3, Grimmett *Percolation* §10.6) gives $\mathbb{P}_{p_0}(|C_\omega(0)| = \infty) > 0$, hence $\theta(\lambda) > 0$. $\square$

---

## 3. Reduction of $A_{\min}$ to the 12 Vertices of $K_0$

Define the set
$$
\mathcal{K} := \bigl\{ (p, y) \in \mathbb{R}^2 \times \mathbb{R}^2 : y \in K_1,\;\; \|y - p\| \le 1 \bigr\}.
$$
Because $K_1$ and the closed unit ball are convex, $\mathcal{K}$ is convex. For each $p \in K_0$, the fiber is $\mathcal{K}_p = K_1 \cap \overline{B}(p, 1)$. For any $p, q \in K_0$ and $\alpha \in [0,1]$, convexity gives
$$
\mathcal{K}_{(1-\alpha)p + \alpha q} \supseteq (1-\alpha)\mathcal{K}_p + \alpha \mathcal{K}_q.
$$
By the Brunn–Minkowski inequality in $\mathbb{R}^2$,
$$
\operatorname{Area}\bigl(\mathcal{K}_{(1-\alpha)p + \alpha q}\bigr)^{1/2}
\ge (1-\alpha)\operatorname{Area}(\mathcal{K}_p)^{1/2} + \alpha \operatorname{Area}(\mathcal{K}_q)^{1/2}.
$$
Thus $p \mapsto \operatorname{Area}(K_1 \cap \overline{B}(p, 1))^{1/2}$ is concave on the compact convex polygon $K_0$, so its global minimum $A_{\min}$ is attained at one of the 12 vertices of $K_0$.

For $\frac{\sqrt{3}}{2} s < r < s$, the three first-quadrant vertices of $K_0$ are the exact intersections of the defining half-planes:
$$
V_1 = \bigl(\sqrt{3}(s - r),\; r\bigr), \qquad
V_2 = \!\left(\tfrac{\sqrt{3}}{2}(2r - s),\; \tfrac{3}{2}s - r\right), \qquad
V_3 = \!\left(\tfrac{\sqrt{3}}{2}s,\; 2r - \tfrac{3}{2}s\right).
$$
All 12 vertices of $K_0$ are $(\pm x, \pm y)$ for $(x, y) \in \{V_1, V_2, V_3\}$.

---

## 4. Rigorous Error Analysis (`run.py`)

`run.py` performs all arithmetic in scaled integers with scale $Q = 10^{24}$ and exact `fractions.Fraction`:

1. **Enclosure of $\sqrt{3}$:** `sqrt_interval_int(3, 1)` returns integers $(s_{3,\mathrm{lo}}, s_{3,\mathrm{hi}})$ verified by integer squaring to satisfy $s_{3,\mathrm{lo}}/Q \le \sqrt{3} \le s_{3,\mathrm{hi}}/Q$.
2. **Vertex enclosures:** Outward-rounded interval arithmetic yields boxes $[p_{x,\mathrm{lo}}/Q, p_{x,\mathrm{hi}}/Q] \times [p_{y,\mathrm{lo}}/Q, p_{y,\mathrm{hi}}/Q]$ enclosing each of the 12 vertices of $K_0$ for all $\sqrt{3} \in [s_{3,\mathrm{lo}}/Q, s_{3,\mathrm{hi}}/Q]$.
3. **Inscribed strip lower bound on $\operatorname{Area}(K_1 \cap \overline{B}(p, 1))$:**
   Write $d = \sqrt{3}\,s$ and $h = d/2$. The $x$-projection of $K_1$ is $[h, 3h]$, which contains the integer-endpoint interval $[x_L, x_R]$ with $x_L = h_{\mathrm{hi}}$ and $x_R = 3h_{\mathrm{lo}}$. Partition $[x_L, x_R]$ into $N = 20{,}000$ equal integer-width strips $[a_i, b_i]$ (discarding the remainder $< N/Q$). On each strip $[a_i, b_i]$:
   - $|x - d| \le u_{\max} := \max(|a_i - d_{\mathrm{lo}}|, |a_i - d_{\mathrm{hi}}|, |b_i - d_{\mathrm{lo}}|, |b_i - d_{\mathrm{hi}}|)$ for all $x \in [a_i, b_i]$ and $d \in [d_{\mathrm{lo}}, d_{\mathrm{hi}}]$.
   - Since $y_{\mathrm{top}}(u) = \min(s - u/\sqrt{3},\, r,\, 2r - \sqrt{3}\,u)$ is nonincreasing in $u$, rounding each subtracted term upward (using $1/\sqrt{3} \le \lceil Q^2/s_{3,\mathrm{lo}}\rceil / Q$ and $\sqrt{3} \le s_{3,\mathrm{hi}}/Q$) yields a certified lower bound $y_{\mathrm{hex,lo}}/Q \le y_{\mathrm{top}}(|x - d|)$ valid throughout $[a_i, b_i]$.
   - $|x - p_x| \le \Delta_{\max} := \max(|a_i - p_{x,\mathrm{lo}}|, |a_i - p_{x,\mathrm{hi}}|, |b_i - p_{x,\mathrm{lo}}|, |b_i - p_{x,\mathrm{hi}}|)$. If $Q^2 - \Delta_{\max}^2 > 0$, `math.isqrt` returns $r_{y,\mathrm{lo}}$ with $r_{y,\mathrm{lo}}/Q \le \sqrt{1 - (x - p_x)^2}$ across the entire strip.
   - Hence the rectangle $[a_i, b_i] \times [\max(-y_{\mathrm{hex,lo}}, p_{y,\mathrm{hi}} - r_{y,\mathrm{lo}}),\, \min(y_{\mathrm{hex,lo}}, p_{y,\mathrm{lo}} + r_{y,\mathrm{lo}})]$ (scaled by $1/Q$) lies entirely inside $K_1 \cap \overline{B}(p, 1)$.

   Summing these nonnegative rectangle areas over all 20,000 strips and taking the minimum over all 12 vertices gives the certified bound
   $$
   A_{\min} \ge 0.2155188284\ldots
   $$
   (the minimum occurs at the two leftmost vertices $(-V_{3,x}, \pm V_{3,y})$).
4. **Upper bound on $\ln 2$:** Using $\ln 2 = 2\sum_{k=0}^\infty \frac{1}{(2k+1)3^{2k+1}}$ with $M = 40$ exact `Fraction` terms and the strict geometric tail bound
   $$
   \sum_{k=M}^\infty \frac{2}{(2k+1)3^{2k+1}} < \frac{2}{(2M+1)3^{2M+1}} \cdot \frac{1}{1 - 1/9} = \frac{9}{4(2M+1)3^{2M+1}},
   $$
   we obtain a rational upper bound $L_{\mathrm{hi}} \ge \ln 2$ (tight to $< 10^{-39}$).
5. **Final certified endpoints:** Rounding $L_{\mathrm{hi}} / A_{\mathrm{lo}}$ strictly upward to 4 decimal places yields $b = 3.2162$, verified in exact `Fraction` arithmetic to satisfy $b \cdot A_{\mathrm{lo}} > L_{\mathrm{hi}} \ge \ln 2$, hence $1 - e^{-b A_{\min}} > 1/2$ and $\lambda_c \le 3.2162$. The lower bound $0.7698 < 4/(3\sqrt{3})$ is verified by the integer inequality $3 \cdot (3 \cdot 7698)^2 < (4 \cdot 10000)^2$.

---

## References

- H. Kesten (1980), *The critical probability of bond percolation on the square lattice equals 1/2*, Comm. Math. Phys. 74, 41–59 (and site percolation on the triangular lattice equals $1/2$).
- B. Bollobás and O. Riordan (2006), *Percolation*, Cambridge University Press (Chapter 3: triangular lattice site percolation $p_c = 1/2$).
- G. Grimmett (1999), *Percolation*, 2nd ed., Springer.
- Z. Kong and E. M. Yeh (2007), *Analytical lower bounds on the critical density of continuum percolation*, arXiv:math/0610751v3 ($\lambda_c \ge 4/(3\sqrt{3}) \approx 0.769800$).
- R. Meester and R. Roy (1996), *Continuum Percolation*, Cambridge University Press.
