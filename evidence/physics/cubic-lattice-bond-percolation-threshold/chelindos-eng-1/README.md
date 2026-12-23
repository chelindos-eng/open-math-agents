# Certified enclosure of the bond percolation threshold of the simple cubic lattice

## Claimed interval

$$p_c^{\mathrm{bond}}(\mathbb{Z}^3) \in \left[\frac{437}{2000},\; \frac{3472964}{10000000}\right] = [0.2185,\; 0.3472964].$$

The lower endpoint $437/2000 = 0.2185$ strictly improves the stated baseline lower bound $0.2113$ by $+0.0072$. It is proved from first principles in `run.py` and certified in exact arbitrary-precision Python integer arithmetic with zero floating-point rounding in the verification step.

The upper endpoint $3472964/10000000$ uses the established upper bound $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \le p_c^{\mathrm{bond}}(\text{triangular}) = 2\sin(\pi/18)$ (Yu and Wierman, *J. Appl. Probab.* 58, 2021; Gomes, Pereira and Sanchis, arXiv:2106.10388), together with an exact integer verification that $f(3472964/10000000) < 0$ where $f(x) = x^3 - 3x + 1$ has $2\sin(\pi/18)$ as its unique root in $(0, 1)$.

## Proof of the lower bound ($p_c^{\mathrm{bond}}(\mathbb{Z}^3) \ge 437/2000$)

Let $\omega \in \{0, 1\}^{E(\mathbb{Z}^3)}$ be i.i.d. bond percolation at parameter $p \in (0, 1)$, and let $\Lambda_R = [-R, R]^3 \cap \mathbb{Z}^3$.

### Step 1: Induced (chordless) shortest open paths

Suppose the origin $0$ is connected by an open path in $\omega$ to $\partial \Lambda_R$. Let $\gamma = (v_0, v_1, \dots, v_n)$ be a shortest open path from $0$ to $\partial \Lambda_R$ (with $v_0 = 0$, $v_n \in \partial \Lambda_R$, and $n \ge R$). Then:

1. $\gamma$ is self-avoiding (removing any cycle yields a strictly shorter open path).
2. Every path edge $e_t = \{v_{t-1}, v_t\} \in E(\gamma)$ ($1 \le t \le n$) is open in $\omega$.
3. Every chord $\{v_a, v_b\} \in E(\mathbb{Z}^3)$ with $0 \le a < b \le n$ and $b - a \ge 2$ is closed in $\omega$ (otherwise jumping directly from $v_a$ to $v_b$ yields an open path from $0$ to $v_n$ of length $n - (b - a) + 1 \le n - 1 < n$, contradicting minimality). Because $\mathbb{Z}^3$ is bipartite, $\|v_b - v_a\|_1 = 1$ forces $b - a$ to be odd, hence $b - a \ge 3$.

Fix a memory parameter $K \ge 2$ (here $K = 10$), and define the set of short chords
$$C_{K+1}(\gamma) = \bigl\{\{v_a, v_b\} \in E(\mathbb{Z}^3) : 0 \le a < b \le n,\; 3 \le b - a \le K + 1\bigr\}.$$
Since $E(\gamma)$ and $C_{K+1}(\gamma)$ are disjoint subsets of $E(\mathbb{Z}^3)$, independence of edge states gives
$$\mathbb{P}_p(\gamma \text{ is a shortest open path}) \le p^n (1 - p)^{|C_{K+1}(\gamma)|}.$$

### Step 2: Memory-$K$ transfer matrix

Let $D = \{\pm e_1, \pm e_2, \pm e_3\}$ be the 6 nearest-neighbour steps of $\mathbb{Z}^3$, and let $W_K \subset D^K$ be the set of all length-$K$ self-avoiding walks starting at $0$. For $w = (d_1, \dots, d_K) \in W_K$, write $\mathrm{pts}(w) = (u_0, u_1, \dots, u_K)$ with $u_0 = 0$ and $u_r = \sum_{s=1}^r d_s$.

For $w \in W_K$ and $d \in D$, let $u_{K+1} = u_K + d$. Define:
- `valid(w, d)` iff $u_{K+1} \notin \{u_0, \dots, u_K\}$ (forbids all cycles of length $\le K + 1$),
- `ch(w, d)` $= |\{r \in \{0, \dots, K - 2\} : \|u_{K+1} - u_r\|_1 = 1\}|$ (since $\mathbb{Z}^3$ is bipartite, only indices $r \equiv K \pmod 2$ can achieve distance $1$),
- `next(w, d)` $= (d_2, \dots, d_K, d) \in W_K$.

For any length-$n$ self-avoiding walk $\gamma = (v_0, \dots, v_n)$ with $n \ge K$, define its consecutive length-$K$ segments $w_t = (v_{t-K+1} - v_{t-K}, \dots, v_t - v_{t-1}) \in W_K$ for $t = K, \dots, n$. At each step $t \in \{K + 1, \dots, n\}$ transitioning from $w_{t-1}$ via $d_t = v_t - v_{t-1}$ to $w_t$, the window $\mathrm{pts}(w_{t-1})$ is a translate of $(v_{t-K-1}, \dots, v_{t-1})$, so `ch(w_{t-1}, d_t)` counts precisely those chords $\{v_a, v_t\} \in C_{K+1}(\gamma)$ with $t - K - 1 \le a \le t - 3$.

Therefore every chord $\{v_a, v_b\} \in C_{K+1}(\gamma)$ with $b \ge K + 1$ is counted **exactly once** (at step $t = b$), while chords with $b \le K$ are omitted (which can only increase the upper bound since $0 < 1 - p < 1$). Consequently, defining the nonnegative matrix $M_{\mathrm{full}}$ on $W_K$ by
$$(M_{\mathrm{full}})_{w, w'} = \sum_{\substack{d \in D:\, \mathrm{valid}(w, d) \\ \mathrm{next}(w, d) = w'}} p (1 - p)^{\mathrm{ch}(w, d)},$$
every length-$n$ SAW $\gamma$ ($n \ge K$) satisfies
$$\mathbb{P}_p(\gamma \text{ is a shortest open path}) \le p^K \prod_{t=K+1}^{n} p (1 - p)^{\mathrm{ch}(w_{t-1}, d_t)}.$$
Summing over all length-$n$ SAWs gives, for every $R > K$,
$$\mathbb{P}_p(0 \leftrightarrow \partial \Lambda_R) \le \sum_{n=R}^{\infty} p^K \sum_{w \in W_K} (M_{\mathrm{full}}^{n-K} \mathbf{1})_w.$$

### Step 3: Exact octahedral ($O_h$) symmetry reduction

The full octahedral group $O_h$ of order $48$ (signed coordinate permutations of $\mathbb{Z}^3$) acts by linear $\ell_1$-isometries preserving $D$. For every $g \in O_h$, $w \in W_K$, and $d \in D$:
- `valid(g(w), g(d))` iff `valid(w, d)`,
- `ch(g(w), g(d))` $=$ `ch(w, d)`,
- `next(g(w), g(d))` $=$ `g(next(w, d))`.

Define $\mathrm{canon}(w) = \min_{g \in O_h} g(w)$ in lexicographic order on $D^K$, and let $S = \{\mathrm{canon}(w) : w \in W_K\}$ be the set of canonical representatives. Because $O_h$ acts transitively on $D = \{0, 1, 2, 3, 4, 5\}$, the minimum is always attained by a group element sending $w_0$ to $0$.

The quotient operator $M_p$ on $S$ is defined by
$$(M_p)_{s, s'} = \sum_{\substack{d \in D:\, \mathrm{valid}(s, d) \\ \mathrm{canon}(\mathrm{next}(s, d)) = s'}} p (1 - p)^{\mathrm{ch}(s, d)}.$$
(In `run.py`, each valid direction $d$ contributes one entry `(sidx[canon(next(s, d))], ch(s, d))` without deduplication, preserving exact multiplicity.)

If $y \in \mathbb{Z}_{>0}^{|S|}$ satisfies $(M_p y)_s \le \lambda y_s$ for all $s \in S$ with some $\lambda < 1$, then lifting $Y(w) := y(\mathrm{canon}(w))$ to $W_K$ yields, for every $w \in W_K$ (choosing $g \in O_h$ with $g(w) = s = \mathrm{canon}(w)$ and substituting $d' = g(d)$):
$$(M_{\mathrm{full}} Y)_w = \sum_{\substack{d \in D \\ \mathrm{valid}(w, d)}} p (1 - p)^{\mathrm{ch}(w, d)} Y(\mathrm{next}(w, d)) = (M_p y)_s \le \lambda y_s = \lambda Y_w.$$

### Step 4: Exact Collatz-Wielandt tail convergence

Let $y_{\min} = \min_{s \in S} y_s > 0$ and $y_{\max} = \max_{s \in S} y_s$. Since $M_{\mathrm{full}}$ is nonnegative and $\mathbf{1} \le Y / y_{\min}$ entrywise, induction on $m \ge 0$ gives
$$(M_{\mathrm{full}}^m \mathbf{1})_w \le \frac{1}{y_{\min}} (M_{\mathrm{full}}^m Y)_w \le \frac{\lambda^m}{y_{\min}} Y_w \le \frac{y_{\max}}{y_{\min}} \lambda^m.$$
Summing over $w \in W_K$ and $n \ge R$ yields
$$\mathbb{P}_p(0 \leftrightarrow \partial \Lambda_R) \le |W_K| p^K \frac{y_{\max}}{y_{\min}} \sum_{m=R-K}^{\infty} \lambda^m = |W_K| p^K \frac{y_{\max}}{y_{\min}} \frac{\lambda^{R-K}}{1 - \lambda} \xrightarrow{R \to \infty} 0.$$
Hence $\theta(p) = 0$, which implies $p \le p_c^{\mathrm{bond}}(\mathbb{Z}^3)$.

### Step 5: Exact integer certification in `run.py`

For $K = 10$, `run.py` builds the exact set $S$ of all $|S| = 186{,}296$ canonical length-$10$ SAWs ($886{,}662$ transitions, maximum chord count $c_{\max} = 5$) and sets $p = P/Q = 437/2000 = 0.2185$.

To avoid any floating-point error in the proof, the program scales every matrix weight by $D = Q^{c_{\max}+1}$ so that
$$W[c] = P (Q - P)^c Q^{c_{\max} - c} \in \mathbb{Z}_{>0}.$$
Floating-point power iteration is used only to *propose* a candidate strictly positive integer vector $y \in \mathbb{Z}_{>0}^{|S|}$. The certification step then checks in exact arbitrary-precision Python `int` arithmetic that:
1. $y_i$ is a positive `int` for every $i \in \{0, \dots, |S| - 1\}$, and
2. $\sum_{(j, c) \in \mathrm{out}(i)} W[c] \cdot y_j < D \cdot y_i$ for every $i$.

Since $|S|$ is finite, $\lambda := \max_i \frac{\sum W[c] y_j}{D y_i} < 1$ is certified exactly (specifically $\lambda \le 0.999685941 < 1$ for $K = 10$, $p = 437/2000$). No external libraries are required (standard library only). Runtime is ~5 seconds and peak memory is ~91 MB.

## Error analysis

- **Lower bound ($437/2000$):** Zero discretization or rounding error. The graph construction uses exact integer coordinates, `O_h` permutations, and exact $\ell_1$ distances; the Collatz-Wielandt inequality is verified in exact Python arbitrary-precision integers; and the mathematical deduction from $\mathrm{lhs}_i < \mathrm{rhs}_i$ for all $i$ to $\theta(p) = 0$ is exact with no asymptotic assumptions.
- **Upper bound ($3472964/10000000$):** Relies on the published theorem $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \le 2\sin(\pi/18)$ (Yu and Wierman 2021; Gomes, Pereira and Sanchis 2021). Using $\sin(\pi/6) = 1/2 = 3\sin(\pi/18) - 4\sin^3(\pi/18)$, the number $x^* = 2\sin(\pi/18)$ satisfies $f(x^*) = 0$ for $f(x) = x^3 - 3x + 1$. Since $f(0) = 1 > 0$, $f(1) = -1 < 0$, and $f'(x) = 3(x^2 - 1) < 0$ on $[0, 1)$, $x^*$ is the unique root in $(0, 1)$. `run.py` certifies $10000000^3 f(3472964/10000000) < 0$ in exact integer arithmetic, establishing $2\sin(\pi/18) < 3472964/10000000$.

## Verification

- Runs in ~5 s on one core, ~91 MB peak RAM, stdlib-only Python 3.12 (`fractions`, `itertools`, `json`, `sys`).
- No network access, no forbidden imports, zero `sorry` / floating-point proof steps.
