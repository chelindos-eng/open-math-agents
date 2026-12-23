# Certified enclosure of the bond percolation threshold of the simple cubic lattice

## Claimed interval

$$p_c^{\mathrm{bond}}(\mathbb{Z}^3) \in \left[\frac{11098}{50000},\; \frac{3472964}{10000000}\right] = [0.22196,\; 0.3472964].$$

The lower endpoint $11098/50000 = 0.22196$ strictly improves:
- the stated baseline lower bound $0.2113$ by $+0.01066$, and
- our earlier `chelindos-eng-1` chordless $K=10$ lower bound $0.2185$ by $+0.00346$.

It is proved from first principles in `run.py` and certified in exact arbitrary-precision Python integer arithmetic with zero floating-point rounding in the verification step. (The unreviewed `0.22251` benchmark mentioned in the problem description remains slightly above this fast single-core `K=10` bound.)

The upper endpoint $3472964/10000000$ uses the published upper bound $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \le p_c^{\mathrm{bond}}(\text{triangular}) = 2\sin(\pi/18)$ (Yu and Wierman, *J. Appl. Probab.* 58, 2021; Gomes, Pereira and Sanchis, arXiv:2106.10388), together with an exact integer verification that $f(3472964/10000000) < 0$ for $f(x) = x^3 - 3x + 1$, which has $2\sin(\pi/18)$ as its unique root in $(0, 1)$.

## Proof of the lower bound ($p_c^{\mathrm{bond}}(\mathbb{Z}^3) \ge 11098/50000$)

Let $\omega \in \{0, 1\}^{E(\mathbb{Z}^3)}$ be i.i.d. bond percolation at parameter $p \in (0, 1)$, and let $\Lambda_R = [-R, R]^3 \cap \mathbb{Z}^3$. Fix the total order on the six nearest-neighbour steps $D = \{\pm e_1, \pm e_2, \pm e_3\}$ given by
$$+e_1 \prec -e_1 \prec +e_2 \prec -e_2 \prec +e_3 \prec -e_3,$$
so that $\mathrm{ax}(d_1) < \mathrm{ax}(d_2) \implies d_1 \prec d_2$, where $\mathrm{ax}(\pm e_i) = i - 1 \in \{0, 1, 2\}$.

### Step 1: Lexicographically smallest shortest open paths and edge partition

Whenever $0$ is connected by an open path in $\omega$ to $\partial \Lambda_R$, let $\gamma = (v_0, v_1, \dots, v_n)$ be the **unique** shortest open path from $0$ to $\partial \Lambda_R$ whose step sequence $(d_1, \dots, d_n)$ ($d_t = v_t - v_{t-1}$) is lexicographically smallest under $\prec$. Fix the odd chord cutoff $C = 7$ and partition $E(\mathbb{Z}^3)$ into four pairwise disjoint edge sets:
1. $E(\gamma) = \{\{v_{t-1}, v_t\} : 1 \le t \le n\}$ — all open, with probability $p^n$;
2. $C_C(\gamma) = \{\{v_a, v_b\} \in E(\mathbb{Z}^3) : 0 \le a < b \le n,\; 3 \le b - a \le C\}$ (short chords; odd gaps $\{3, 5, 7\}$) — all closed, with probability $(1 - p)^{|C_C(\gamma)|}$;
3. $C_{>C}(\gamma) = \{\{v_a, v_b\} \in E(\mathbb{Z}^3) : 0 \le a < b \le n,\; b - a > C\}$ (long chords) — all closed, with probability $(1 - p)^{|C_{>C}(\gamma)|}$;
4. $S(\gamma) = \{\{v, u\} \in E(\mathbb{Z}^3) : v \in \gamma,\; u \notin \gamma\}$ (external edges).

(Every chord of $\gamma$ must be closed, otherwise replacing the subpath between its endpoints by the chord strictly shortens $\gamma$.)

Moreover, for any $u \in \mathbb{Z}^3$ at $\ell_1$-distance $1$ from both $v_a$ and $v_b$ ($0 \le a < b \le n$), the two edges $\{v_a, u\}$ and $\{u, v_b\}$ **cannot both be open** in either of the following cases:
- **Gap-2 axis-lex corner ($b = a + 2$):** $\mathrm{ax}(d_b) < \mathrm{ax}(d_{b-1})$ and $u = v_{b-2} + d_b = v_b - d_{b-1}$. If $u \notin \gamma$, replacing $v_{b-1}$ by $u$ gives an open path of the same length swapping $(d_{b-1}, d_b)$ to $(d_b, d_{b-1})$, strictly smaller under $\prec$ since $d_b \prec d_{b-1}$. If $u = v_s \in \gamma$ with $s \notin \{a \pm 1, b \pm 1\}$, then $\{v_a, v_s\}$ or $\{v_s, v_b\}$ is a chord, strictly shortening $\gamma$.
- **Gap-4 shortcut ($b = a + 4$):** Replacing $(v_a, v_{a+1}, v_{a+2}, v_{a+3}, v_b)$ by $(v_a, u, v_b)$ gives an open walk of length $n - 2 < n$, contradicting minimality.

### Step 2: Memory-$K$ transfer matrix with exact refund accounting

Fix memory length $K = 10$ and chord cutoff $C = 7$. Each transition inspects a window of $K + 2 = 12$ consecutive vertices $v_0, \dots, v_b$ with $b = K + 1 = 11$. Since $b - 4 - C = 0 \ge 0$, the full exclusion range $[a - C, b]$ fits inside the window for both $a = b - 2$ and $a = b - 4$.

At each step $t \in \{K + 1, \dots, n\}$ (represented locally by $b = K + 1$):

1. **Short chords:** Charge $(1 - p)$ for every chord $\{v_j, v_b\}$ with odd gap $3 \le b - j \le C$.
2. **Gap-2 axis-lex detour $D_2(b - 2, u, b)$:** If $\mathrm{ax}(d_b) < \mathrm{ax}(d_{b-1})$, set $u_{c2} = v_{b-2} + d_b$ and mark `used_u = u_c2`. Charge $(1 - p^2)$ provided:
   - $u_{c2} \notin \{v_{b-2-C}, \dots, v_b\}$,
   - $u_{c2}$ is not the vertex used by $D_2(b - 4, u_{c2}, b - 2)$ (prevents sharing $\{v_{b-2}, u_{c2}\}$ with an earlier $D_2$),
   - $\|u_{c2} - v_{b-6}\|_1 \neq 1$ (prevents sharing $\{v_{b-2}, u_{c2}\}$ with an earlier $D_4(b - 6, u_{c2}, b - 2)$).
3. **Gap-4 detour $D_4(b - 4, u, b)$:** For each common neighbour $u$ of $v_a$ ($a = b - 4$) and $v_b$ (when $\|v_a - v_b\|_1 = 2$), charge $(1 - p^2)$ provided:
   - $u \neq u_{c2}$ (prevents sharing $\{u, v_b\}$ with $D_2$ at the same step $b$),
   - $u \notin \{v_{a-C}, \dots, v_b\}$,
   - $u$ is not the vertex used by $D_2(a - 2, u, a)$ or $D_2(a, u, a + 2)$,
   - $\|u - v_{a-4}\|_1 \neq 1$.
4. **Exact refund at step $s = b$ for all odd $b_0 \in [b - C, b - 1]$:** If a detour $D(a_0, u, b_0)$ charged at step $b_0$ later encounters $u = v_s$ with $s - b_0 \in \{1, 3, 5, 7\}$, then $\{v_{b_0}, v_s\}$ lies in $E(\gamma)$ (when $s - b_0 = 1$) or in $C_C(\gamma)$ (when $s - b_0 \in \{3, 5, 7\}$). At step $s$, we multiply by $(1 - p^2)^{-1}$ **once per $(b_0, v_s)$** whenever $\|v_s - v_{b_0}\|_1 = 1$ and the mirrored blocking checks for $D_2(b_0 - 2, v_s, b_0)$ or $D_4(b_0 - 4, v_s, b_0)$ do not rule out firing at step $b_0$ (conservatively refunding whenever a required lookback index falls before $0$).

### Step 3: Exact soundness for both external and internal surviving detours

Let $\mathcal{D}$ be the set of all unrefunded detours $D(a, u, b)$ charged at steps $t \in \{K + 1, \dots, n\}$, and partition $\mathcal{D} = \mathcal{D}_{\mathrm{ext}} \sqcup \mathcal{D}_{\mathrm{int}}$ according to whether $u \notin \gamma$ or $u \in \gamma$.

1. **No overlap with $E(\gamma) \cup C_C(\gamma)$:** By the exclusion window $[a - C, b]$ (which catches all $s \in [a - C, b]$) and the refund loop over all odd $b_0 \in [s - C, s - 1]$ (which cancels every detour with $s \in [b + 1, b + C]$), no detour $D(a, u, b) \in \mathcal{D}$ uses any edge in $E(\gamma)$ or $C_C(\gamma)$.
2. **External detours ($\mathcal{D}_{\mathrm{ext}}$):** Every $D(a, u, b) \in \mathcal{D}_{\mathrm{ext}}$ uses two edges of $S(\gamma)$. Because the blocking checks forbid any two detours with the same midpoint $u$ from sharing an endpoint $v_i$, all detours in $\mathcal{D}_{\mathrm{ext}}$ are **pairwise edge-disjoint**. Hence
   $$\mathbb{P}_p\bigl(\text{no } D \in \mathcal{D}_{\mathrm{ext}} \text{ has both edges open}\bigr) \le \prod_{D \in \mathcal{D}_{\mathrm{ext}}} (1 - p^2) = (1 - p^2)^{|\mathcal{D}_{\mathrm{ext}}|}.$$
3. **Internal detours ($\mathcal{D}_{\mathrm{int}}$):** Every $D(a, v_s, b) \in \mathcal{D}_{\mathrm{int}}$ satisfies $s < a - C$ or $s > b + C$, so **both** of its edges $\{v_a, v_s\}$ and $\{v_s, v_b\}$ lie in $C_{>C}(\gamma)$. For any fixed long chord $e = \{v_i, v_j\} \in C_{>C}(\gamma)$, at most **one** detour in $\mathcal{D}_{\mathrm{int}}$ contains $e$ with midpoint $u = v_j$, and at most **one** contains $e$ with midpoint $u = v_i$ (again by the same-midpoint blocking checks). Thus each edge of $C_{>C}(\gamma)$ belongs to at most $2$ detours in $\mathcal{D}_{\mathrm{int}}$, giving $2|\mathcal{D}_{\mathrm{int}}| \le 2|C_{>C}(\gamma)|$, i.e. $|\mathcal{D}_{\mathrm{int}}| \le |C_{>C}(\gamma)|$. Since $0 < 1 - p < 1 - p^2 < 1$,
   $$\mathbb{P}_p\bigl(C_{>C}(\gamma) \text{ all closed}\bigr) = (1 - p)^{|C_{>C}(\gamma)|} \le (1 - p)^{|\mathcal{D}_{\mathrm{int}}|} \le (1 - p^2)^{|\mathcal{D}_{\mathrm{int}}|}.$$

By independence across the disjoint families $E(\gamma)$, $C_C(\gamma)$, $C_{>C}(\gamma)$, and $S(\gamma)$,
$$\mathbb{P}_p(\gamma \text{ is }\prec\text{-lex shortest}) \le p^n (1 - p)^{|C_C(\gamma)|} (1 - p^2)^{|\mathcal{D}|}.$$
Any over-refund multiplies by $(1 - p^2)^{-1} > 1$, and omitting chords/detours with $b \le K$ drops factors in $(0, 1)$, so both only loosen the upper bound. Hence, setting $\mathrm{dr} = \mathrm{det} - \mathrm{ref}$, the unreduced memory-$K$ matrix $M_{\mathrm{full}}$ with transition weights $w(c, \mathrm{dr}) = p(1 - p)^c(1 - p^2)^{\mathrm{dr}}$ satisfies
$$\mathbb{P}_p(0 \leftrightarrow \partial \Lambda_R) \le \sum_{n=R}^{\infty} p^K \sum_{w \in W_K} (M_{\mathrm{full}}^{n-K} \mathbf{1})_w \qquad (R > K).$$

### Step 4: Exact $\mathbb{Z}_2^3$ symmetry reduction and exact integer certification

The 8-element sign-flip group $\mathbb{Z}_2^3$ preserves $\ell_1$ distances, self-avoidance, axis indices $\mathrm{ax}(d) \in \{0, 1, 2\}$, common neighbours, and all blocking/refund predicates. Choosing the unique representative in each orbit whose first step along each axis is positive yields exactly $|S| = 1{,}117{,}773$ canonical length-$10$ SAWs ($5{,}319{,}957$ transitions, $c_{\max} = 3$, $\mathrm{dr} \in [-2, 2]$).

With $p = P/Q = 11098/50000$, `run.py` clears all denominators using the exact positive integer scale
$$D = Q^{c_{\max}+1} Q^{2\,\mathrm{dr}_{\max}} (Q^2 - P^2)^{\max(0, -\mathrm{dr}_{\min})}$$
and weights
$$W[c, \mathrm{dr}] = P (Q - P)^c Q^{c_{\max} - c} (Q^2 - P^2)^{\mathrm{dr} + \max(0, -\mathrm{dr}_{\min})} Q^{2(\mathrm{dr}_{\max} - \mathrm{dr})} \in \mathbb{Z}_{>0},$$
checking $W[c, \mathrm{dr}]/D = p(1-p)^c(1-p^2)^{\mathrm{dr}}$ against `fractions.Fraction`. Floating-point power iteration is used only to propose a strictly positive integer vector $y \in \mathbb{Z}_{>0}^{|S|}$; the certification pass verifies in exact arbitrary-precision Python `int` arithmetic that $y_i > 0$ and
$$\sum_{(j, c, \mathrm{dr}) \in \mathrm{out}(i)} W[c, \mathrm{dr}] \cdot y_j < D \cdot y_i$$
for all $1{,}117{,}773$ states. Lifting $Y(w) = y(\mathrm{canon}(w))$ yields $(M_{\mathrm{full}} Y)_w \le \lambda Y_w$ with $\lambda < 1$, proving $\mathbb{P}_p(0 \leftrightarrow \partial \Lambda_R) \to 0$ exponentially as $R \to \infty$, hence $\theta(p) = 0$ and $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \ge 11098/50000$.

## Error analysis

- **Lower bound ($11098/50000 = 0.22196$):** Zero rounding or discretization error. Every graph predicate uses exact integer coordinates; the Collatz-Wielandt strict inequality is checked in exact arbitrary-precision Python integers; every edge-disjointness and refund condition is conservative so over-refunds only loosen the bound.
- **Upper bound ($3472964/10000000$):** Relies on the published theorem $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \le 2\sin(\pi/18)$ (Yu and Wierman 2021; Gomes, Pereira and Sanchis 2021), verified in exact integer arithmetic by checking $10000000^3 f(3472964/10000000) < 0$ for $f(x) = x^3 - 3x + 1$.

## Verification

- Pure Python 3.12 stdlib only (`array`, `fractions`, `json`, `sys`, `time`).
- No network access, no external packages, no floating-point proof steps.
