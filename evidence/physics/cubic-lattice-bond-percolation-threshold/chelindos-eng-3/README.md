# Certified enclosure of the bond percolation threshold of the simple cubic lattice

## Claimed interval

$$p_c^{\mathrm{bond}}(\mathbb{Z}^3) \in \left[\frac{561}{2500},\; \frac{868241}{2500000}\right] = [0.2244,\; 0.3472964].$$

The lower endpoint $561/2500 = 0.2244$ strictly improves:
- the stated baseline lower bound $0.2113$ by $+0.01310$,
- the unreviewed $0.22251$ benchmark noted in the problem description by $+0.00189$, and
- our earlier `chelindos-eng-2` ($K=10$, $\mathbb{Z}_2^3$) lower bound $0.22196$ by $+0.00244$.

It is proved from first principles in `run.py` and certified in exact arbitrary-precision Python integer arithmetic with zero floating-point rounding in the verification step.

The upper endpoint $868241/2500000 = 0.3472964$ uses the published upper bound $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \le p_c^{\mathrm{bond}}(\mathrm{triangular}) = 2\sin(\pi/18)$ (Yu and Wierman, *J. Appl. Probab.* 58, 2021; Gomes, Pereira and Sanchis, arXiv:2106.10388), together with an exact integer verification that $f(868241/2500000) < 0$ for $f(x) = x^3 - 3x + 1$, which has $2\sin(\pi/18)$ as its unique root in $(0, 1)$.

## Proof of the lower bound ($p_c^{\mathrm{bond}}(\mathbb{Z}^3) \ge 561/2500$)

Let $\omega \in \{0, 1\}^{E(\mathbb{Z}^3)}$ be i.i.d. bond percolation at parameter $p \in (0, 1)$, and let $\Lambda_R = [-R, R]^3 \cap \mathbb{Z}^3$. Write $D = \{\pm e_1, \pm e_2, \pm e_3\}$ and $\mathrm{ax}(\pm e_i) = i - 1 \in \{0, 1, 2\}$.

### Step 1: A $\mathbb{Z}_2^3 \times C_3$-equivariant strict total order on paths

Define a strict total order $\prec$ on length-$n$ step sequences $d = (d_1, \dots, d_n) \in D^n$ as follows. Given two distinct sequences $d \neq d'$, let $t \in \{1, \dots, n\}$ be the first index with $d_t \neq d_t'$. Define the local total order $\prec^{(t)}$ on $D$ by:
- for $t \le 2$: the fixed order $+e_1 \prec^{(t)} -e_1 \prec^{(t)} +e_2 \prec^{(t)} -e_2 \prec^{(t)} +e_3 \prec^{(t)} -e_3$;
- for $t \ge 3$: letting $a_p = \mathrm{ax}(d_{t-2}) \in \{0, 1, 2\}$, rank axes by
  $$\mathrm{rank}_{a_p}(a) = (a - a_p - 1) \bmod 3 \in \{0, 1, 2\},$$
  so $(a_p + 1) \bmod 3 < (a_p + 2) \bmod 3 < a_p$, breaking ties within the same axis by $+e_i \prec^{(t)} -e_i$.

Set $d \prec d'$ iff $d_t \prec^{(t)} d_t'$. This is a strict total order: for any three distinct sequences $d, d', d''$, if the first differing index $t$ is the same for $(d, d')$ and $(d', d'')$, all three share $d_{t-2}$ and hence share the same local total order $\prec^{(t)}$; if they differ, transitivity follows from the smaller index.

Whenever $0$ is connected by an open path in $\omega$ to $\partial \Lambda_R$, let $\gamma = (v_0, v_1, \dots, v_n)$ (with $d_t = v_t - v_{t-1}$) be the **unique** shortest open path from $0$ to $\partial \Lambda_R$ that minimizes $(d_1, \dots, d_n)$ under $\prec$. Fix odd chord cutoff $C = 9$ and partition $E(\mathbb{Z}^3)$ into four pairwise disjoint edge sets:
1. $E(\gamma) = \{\{v_{t-1}, v_t\} : 1 \le t \le n\}$ — all open, with probability $p^n$;
2. $C_C(\gamma) = \{\{v_a, v_b\} \in E(\mathbb{Z}^3) : 0 \le a < b \le n,\; 3 \le b - a \le C\}$ (odd gaps $\{3, 5, 7, 9\}$) — all closed, with probability $(1 - p)^{|C_C(\gamma)|}$;
3. $C_{>C}(\gamma) = \{\{v_a, v_b\} \in E(\mathbb{Z}^3) : 0 \le a < b \le n,\; b - a > C\}$ — all closed, with probability $(1 - p)^{|C_{>C}(\gamma)|}$;
4. $S(\gamma) = \{\{v, u\} \in E(\mathbb{Z}^3) : v \in \gamma,\; u \notin \gamma\}$.

(Every chord of $\gamma$ must be closed, otherwise replacing the subpath between its endpoints strictly shortens $\gamma$.)

### Step 2: Exact vertex-star partition of external edges

Partition $S(\gamma)$ by the external endpoint:
$$S(\gamma) = \bigsqcup_{u \notin \gamma} S_u(\gamma), \qquad S_u(\gamma) = \{\{u, v_i\} : i \in I_u\}, \quad I_u = \{i \in \{0, \dots, n\} : \|u - v_i\|_1 = 1\}.$$
Because the sets $S_u(\gamma)$ are pairwise edge-disjoint, the events on distinct external vertices $u \notin \gamma$ are mutually independent and independent of $E(\gamma) \cup C_C(\gamma) \cup C_{>C}(\gamma)$.

Since $\mathbb{Z}^3$ is bipartite, all indices in $I_u$ share the same parity. For any pair $i < j$ in $I_u$, the two edges $\{v_i, u\}$ and $\{u, v_j\}$ **cannot both be open** whenever:
- $j - i \ge 4$ (replacing $(v_i, \dots, v_j)$ by $(v_i, u, v_j)$ yields a strictly shorter open path), or
- $j - i = 2$, $j \ge 4$, and $\mathrm{rank}_{\mathrm{ax}(d_{j-2})}(\mathrm{ax}(d_j)) < \mathrm{rank}_{\mathrm{ax}(d_{j-2})}(\mathrm{ax}(d_{j-1}))$ (swapping $(d_{j-1}, d_j)$ to $(d_j, d_{j-1})$ yields an open path of the same length strictly smaller under $\prec$, whose first differing index is $j - 1$, where both paths share $d_{j-2}$).

Let $m = |I_u|$ and let $e_{\mathrm{nl}}(I_u)$ be the number of consecutive pairs $\{i, i+2\} \subseteq I_u$ that are *not* forbidden by the rule above. Because any three indices $i < j < k$ in $I_u$ satisfy $k - i \ge 4$, **no three** edges in $S_u(\gamma)$ can be simultaneously open, and the **only** allowed pairs of simultaneously open edges are the $e_{\mathrm{nl}}(I_u)$ non-forbidden consecutive pairs. Hence the exact probability that $S_u(\gamma)$ contains no forbidden pair is
$$F_p(m, e) = q^m + m p q^{m-1} + e p^2 q^{m-2} = q^{m-2}\bigl(q^2 + m p q + e p^2\bigr) \qquad (q = 1 - p).$$
When a new index $b$ is appended to a set $I \subseteq [0, b - 2]$ with $m = |I|$ and $e = e_{\mathrm{nl}}(I)$, define $\Delta e \in \{0, 1\}$ to be $1$ iff $b - 2 \in I$ and $\{b - 2, b\}$ is not forbidden. The conditional transition ratio is
$$r(m, e, \Delta e) = \frac{F_p(m + 1, e + \Delta e)}{F_p(m, e)} = q\left(1 + \frac{p q + \Delta e \, p^2}{q^2 + m p q + e p^2}\right) \in (0, 1].$$
*(When $m = 0$, $F_p(\{b\}) = 1 = F_p(\emptyset)$, so the ratio is $1$; when $m = 1, \Delta e = 1$, $r(1, 0, 1) = 1$.)*

**Monotonicity lemma.** For fixed $p \in (0, 1)$ and $\Delta e \in \{0, 1\}$, since $p q + \Delta e \, p^2 > 0$ and $q^2 + m p q + e p^2$ is strictly increasing in both $m$ and $e$,
$$m_1 \le m_2 \;\text{ and }\; e_1 \le e_2 \implies r(m_1, e_1, \Delta e) \ge r(m_2, e_2, \Delta e).$$
Therefore, for any sliding lookback window $W \ge 2$ and neighbor cap $M_{\mathrm{cap}} \ge 1$, replacing $I_u \cap [0, b - 2]$ by the subset $J_u(b)$ consisting of the at most $M_{\mathrm{cap}}$ largest elements of $I_u \cap [b - W, b - 2]$ satisfies $m_{\mathrm{vis}} \le m_{\mathrm{true}}$, $e_{\mathrm{vis}} \le e_{\mathrm{true}}$, and $\Delta e_{\mathrm{vis}} = \Delta e_{\mathrm{true}}$ (since $b - 2$ is always retained when present). Consequently, omitting factors for $b \le K$,
$$\mathbb{P}_p\bigl(S_u(\gamma) \text{ valid}\bigr) = \prod_{b \in I_u} r_{\mathrm{true}}(u, b) \le \prod_{\substack{b \in I_u \\ b > K}} r(m_{\mathrm{vis}}(u, b),\, e_{\mathrm{vis}}(u, b),\, \Delta e(u, b)).$$

### Step 3: Memory-$K$ transfer matrix, exact refunds, and long-chord soundness

Fix $K = 11$ (window $v_0, \dots, v_b$ with $b = K + 1 = 12$), chord cutoff $C = 9$, star lookback $W = 6$ (even gaps $2, 4, 6$), and cap $M_{\mathrm{cap}} = 3$. At each step $t \in \{K + 1, \dots, n\}$ (represented locally by $b = 12$):
1. **Short chords:** Charge $(1 - p)$ for every chord $\{v_j, v_b\}$ with odd gap $3 \le b - j \le 9$.
2. **Star charges:** For each $u \notin \{v_0, \dots, v_b\}$ adjacent to $v_b$ and at least one vertex in $\{v_6, v_8, v_{10}\}$, form $J_u(b)$ (the at most $3$ largest indices in $\{6, 8, 10\}$ adjacent to $u$) and charge $r(m, e, \Delta e)$ (skipping trivial $r(1, 0, 1) = 1$). Note that $b = 12$ and all consecutive $j_{r+1} \in \{8, 10\}$ are $\ge 3$, so every cyclic corner predicate uses only in-window steps.
3. **Exact / conservative refunds:** For each odd $b_0 \in \{3, 5, 7, 9, 11\}$ with $\|v_b - v_{b_0}\|_1 = 1$, divide by $r$ to cancel any charge made to $u = v_b$ at step $b_0$:
   - For $b_0 \in \{7, 9, 11\}$, the entire lookback $[b_0 - 6, b_0 - 2]$ lies in $[1, 9]$ and all cyclic corner indices are $\ge 3$, so the refund matches the original charge exactly.
   - For $b_0 = 5$, only slot $-1$ lies before index $0$ (and $b_0 = 5 \ge 3$, so $\Delta e$ and the $(1, 3)$ pair predicate are exact). We refund the smallest possible ratio over whether $v_{-1}$ is adjacent to $v_b$.
   - For $b_0 = 3$, slots $\{-3, -1\}$ lie before index $0$, and we refund the conservative minimum ratio $r(m_{\mathrm{cons}}, m_{\mathrm{cons}} - 1, 0)$ with $m_{\mathrm{cons}} = \min(3, |J_0| + 2)$.
   Since $r(m, e, \Delta e)$ is decreasing in $(m, e)$ and increasing in $\Delta e$, any conservative over-refund multiplies by a factor $> 1$, only loosening the upper bound.

**Internal vertices (long chords).** Let $\mathcal{U}_{\mathrm{int}}$ be the set of all unrefunded star-charge events $(b, u)$ with $u = v_s \in \gamma$. Because $u \notin \{v_0, \dots, v_b\}$ at charge time and all $s \in [b + 1, b + C]$ are refunded, every $(b, v_s) \in \mathcal{U}_{\mathrm{int}}$ satisfies $|b - s| > C$, so $\{v_b, v_s\} \in C_{>C}(\gamma)$. Each undirected long chord $\{v_i, v_j\} \in C_{>C}(\gamma)$ produces at most two events in $\mathcal{U}_{\mathrm{int}}$ (namely $(i, v_j)$ and $(j, v_i)$), so $|\mathcal{U}_{\mathrm{int}}| \le 2|C_{>C}(\gamma)|$.

In `run.py`, exact integer arithmetic checks that for $p = 561/2500$ and **all** $1 \le m \le 3$, $0 \le e < m$, $\Delta e \in \{0, 1\}$,
$$r(m, e, \Delta e)^2 \ge 1 - p, \qquad \text{i.e.} \qquad r(m, e, \Delta e) \ge \sqrt{1 - p}.$$
Hence
$$\prod_{(b, v_s) \in \mathcal{U}_{\mathrm{int}}} r_{b, v_s} \ge (1 - p)^{|\mathcal{U}_{\mathrm{int}}|/2} \ge (1 - p)^{|C_{>C}(\gamma)|} = \mathbb{P}_p\bigl(C_{>C}(\gamma) \text{ all closed}\bigr).$$

Combining the independent factors over $E(\gamma)$, $C_C(\gamma)$, $C_{>C}(\gamma)$, and $\bigsqcup_{u \notin \gamma} S_u(\gamma)$, the unreduced memory-$11$ transfer matrix $M_{\mathrm{full}}$ satisfies
$$\mathbb{P}_p(0 \leftrightarrow \partial \Lambda_R) \le \sum_{n=R}^{\infty} p^K \sum_{w \in W_K} (M_{\mathrm{full}}^{n-K} \mathbf{1})_w \qquad (R > K).$$

### Step 4: $\mathbb{Z}_2^3 \times C_3$ quotient and exact integer certification

The 24-element group $\mathbb{Z}_2^3 \times C_3$ (sign flips times cyclic axis rotations $a \mapsto (a + r) \bmod 3$) preserves $\ell_1$ distances, self-avoidance, common neighbors, and the cyclic axis rank $((a + r) - (a_p + r) - 1) \bmod 3 = (a - a_p - 1) \bmod 3$. Canonicalizing each walk by rotating its first step onto axis $0$ and flipping each axis sign so its first occurrence is positive reduces the length-$11$ SAW state space to $|S| = 1{,}762{,}293$ states ($8{,}355{,}805$ transitions, $404$ distinct exact edge-weight classes).

For $p = 561/2500$, each exact rational weight class is computed using `fractions.Fraction` and rounded **up** to an exact integer numerator $W[\mathrm{eid}]$ over $D_{\mathrm{weight}} = 10^{12}$, asserting $W[\mathrm{eid}] \cdot \mathrm{den} \ge \mathrm{num} \cdot D_{\mathrm{weight}}$. Floating-point power iteration proposes a strictly positive integer vector $y \in \mathbb{Z}_{>0}^{|S|}$ (setting $y_i = 1$ on any dead-end state), and the certification pass verifies in exact arbitrary-precision Python `int` arithmetic that $y_i > 0$ and
$$\sum_{(j, \mathrm{eid}) \in \mathrm{out}(i)} W[\mathrm{eid}] \cdot y_j < D_{\mathrm{weight}} \cdot y_i$$
for all $1{,}762{,}293$ states. Setting $Y(w) = y(\mathrm{canon}(w)) \ge 1$ yields $(M_{\mathrm{full}} Y)_w \le \lambda Y_w$ with $\lambda = \max_i (\mathrm{lhs}_i / \mathrm{rhs}_i) < 1$, proving $\mathbb{P}_p(0 \leftrightarrow \partial \Lambda_R) \to 0$ exponentially as $R \to \infty$, hence $\theta(p) = 0$ and $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \ge 561/2500 = 0.2244$.

## Error analysis

- **Lower bound ($561/2500 = 0.2244$):** Zero rounding or discretization error in the proof. Every exact edge weight is rounded *up* over $D_{\mathrm{weight}} = 10^{12}$ (checked in exact integer arithmetic); the internal-vertex bound $r^2 \ge 1 - p$ is verified in exact integer arithmetic; conservative refunds at $b_0 \in \{3, 5\}$ only loosen the bound; and the Collatz-Wielandt strict inequality is checked in exact arbitrary-precision Python integers across all $1{,}762{,}293$ states.
- **Upper bound ($868241/2500000 = 0.3472964$):** Relies on the published theorem $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \le 2\sin(\pi/18)$ (Yu and Wierman 2021; Gomes, Pereira and Sanchis 2021), verified in exact integer arithmetic by checking $2500000^3 f(868241/2500000) < 0$ for $f(x) = x^3 - 3x + 1$.

## Verification

- Pure Python 3.12 stdlib only (`array`, `fractions`, `json`, `sys`, `time`).
- No network access, no external packages, no floating-point proof steps.
