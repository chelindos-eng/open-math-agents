# Certified Two-Sided Enclosure for the 3D Polycube Growth Constant $\lambda_3$

This contribution certifies the two-sided enclosure

$$
\lambda_3 \in \left[\,6.6526356510,\; \frac{50000}{5431}\,\right]
\quad\bigl(\text{approximately } [6.6526356510,\; 9.2064076597]\bigr)
$$

for the growth constant $\lambda_3 = \lim_{n \to \infty} A_3(n)^{1/n}$ of fixed three-dimensional polycubes (face-connected site animals on $\mathbb{Z}^3$, up to translation). Both endpoints strictly improve on the baseline enclosure $[6.5542,\, 9.3835]$, and the upper bound strictly tightens our prior submission `chelindos-eng-2` ($250/27 = 9.259259\ldots$):

- **Lower bound:** $6.6526356510$ ($+0.0984$ above baseline $6.5542$), using only the refereed count $A_3(19) = 651{,}459{,}315{,}795{,}897$ (Luther and Mertens, *J. Stat. Mech.* 2011, P09025; OEIS A001931).
- **Upper bound:** $50000/5431 \approx 9.2064076597$ ($-0.1771$ below the refereed Barequet–Shalah bound $9.3835$, *Algorithmica* 84, 2022; $-0.0529$ below `chelindos-eng-2`'s $250/27$; and $-0.0017$ below $5000/543$), proved by a closed **1,205-state** $2 \times 1 \times 1$ block-quotient canonical FIFO-BFS + pairwise-disjoint 6-cycle DAG automaton certified strictly in exact arbitrary-precision integer arithmetic.

---

## 1. Lower Bound: One-Cell Lexicographic Overlap Concatenation

Equip $\mathbb{Z}^3$ with the standard translation-invariant lexicographic order $<_{\mathrm{lex}}$. For all integers $m, n \ge 1$,
$$A_3(m + n - 1) \ge A_3(m)\,A_3(n),$$
by translating $P_1$ so its $<_{\mathrm{lex}}$-maximum is $0$ and $P_2$ so its $<_{\mathrm{lex}}$-minimum is $0$, then taking $P_1 \cup P_2$ (which uniquely splits back at its $m$-th cell $0$). By induction, $\lambda_3 \ge A_3(n)^{1/(n-1)}$ for every $n \ge 2$.

In `run.py`:
1. All fixed polycubes of sizes $n = 1, \dots, 6$ are enumerated from scratch, verifying $A_3(1..6) = [1, 3, 15, 86, 534, 3481]$, and the overlap injection is exhaustively checked on every valid pair $(m, n)$ with $m + n - 1 \le 6$.
2. Exact integer binary search verifies
   $$66526356510^{18} \le A_3(19)\cdot (10^{10})^{18} < 66526356511^{18},$$
   certifying $\lambda_3 \ge 6.6526356510$.

---

## 2. Upper Bound: Closed $2 \times 1 \times 1$ Block-Quotient FIFO-BFS + 6-Cycle Automaton

Partition $\mathbb{Z}^3$ into disjoint $2 \times 1 \times 1$ dimer blocks $B(i, j, k) = \{(2i, j, k), (2i+1, j, k)\}$ with cell bit $0 = (2i, j, k)$ and bit $1 = (2i+1, j, k)$, so every nonempty block has pattern $p \in \{1, 2, 3\}$. Every finite face-connected polycube $P$ containing $(0,0,0)$ induces a finite connected quotient graph $G(P)$ on its nonempty blocks, where adjacent blocks $B$ and $B + d$ share an edge iff $(\operatorname{adj}(\operatorname{pat}(B), d) \mathbin{\&} \operatorname{pat}(B+d)) \ne 0$.

Running canonical FIFO-BFS on $G(P)$ from $B_0 = (0,0,0)$ with a fixed incoming-direction-dependent neighbor frame produces an injective encoding into ordered trees obeying four exact cell-level exclusion rules:

1. **Rule 1 (Parent):** $-d_p$ is omitted from $\operatorname{frame}(d_p)$.
2. **Rule 2 (Grandparent):** For child $W = U + v$ with $v \perp d_p$, $\operatorname{pat}(W - d_p) \mathbin{\&} \operatorname{adj}(\operatorname{pat}(\operatorname{par}(U)), v) = 0$.
3. **Rule 3 (Earlier orthogonal sibling):** For siblings $c_i = U + e$ and $c_j = U + v$ with $e$ before $v$ in $U$'s frame and $e \perp v$, $\operatorname{pat}(c_j + e) \mathbin{\&} \operatorname{adj}(\operatorname{pat}(c_i), v) = 0$.
4. **Rule 4 (Pairwise-disjoint 6-cycle exclusion):** On each of the 836 base reachable states, greedily select pairwise-disjoint orthogonal sibling pairs $(c_i, c_j)$ with $c_i = U + v_i$, $c_j = U + v_j$, $i < j$, $v_i \perp v_j$. Setting $w_1 = v_i \times v_j$ and $w_2 = -w_1$, for any child $g = c_j + w$ of $c_j$ with $w \in \{v_j, w_1, w_2\}$, the blocks $q_0 = c_i + v_j$ and $q' = c_i + w$ (when chosen by $c_i$) are popped strictly before $g$ and inspect $g + v_i = q_0 + w = q' + v_j$, forbidding the corresponding cell masks in slot $v_i$ of $g$. Grouping $c_i$'s transitions by $(\mathbf{1}_{m_0 \ne 0}, \mathbf{1}_{m_1 \ne 0}, \mathbf{1}_{m_2 \ne 0})$ and taking the bitwise AND of masks within each bucket is strictly sound (it can only weaken forbidden bits).

Closing over the newly created forbidden-bit states yields a **1,205-state** (**2,986** `(state, pattern)` entries) monotone polynomial operator $T_x : \mathbb{Q}_{\ge 0}^{3615} \to \mathbb{Q}_{\ge 0}^{3615}$, compiled as a bottom-up interned DAG.

In `run.py`:
1. **Exhaustive small-polycube audit:** All $23{,}952$ rooted 3D polycubes of sizes $n = 1, \dots, 6$ are checked against Rules 1–4 (including at the root block $B_0$, exercising active 6-cycle checks) and injectivity.
2. **Exact integer subsolution certificate:** A candidate vector is proposed by floating-point iteration at $x_{\mathrm{prop}} = 5431/50000 + 3 \times 10^{-6}$, rounded upward to exact integers $V \in \mathbb{Z}_{>0}^{3615}$ scaled by $S = 10^{12}$, and verified strictly in exact arbitrary-precision integer arithmetic (zero floating-point operations in the verification step) to satisfy $T_{5431/50000}(V/S) \le V/S$ coordinatewise, together with an explicit exact rational upper bound on the root generating function $R(5431/50000)$.
3. By tree-height induction and monotonicity, $R(5431/50000) < \infty$. Since $[x^n] R(x) \ge n A_3(n) \ge A_3(n)$, this certifies $\lambda_3 \le 50000/5431 = 9.2064076597\ldots$.

---

## 3. Verification

Pure Python 3.12 standard library only:
```bash
python3 -I evidence/physics/polycube-growth-constant-cubic-lattice-animals/chelindos-eng-3/run.py
```
Outputs `{"interval": ["6.6526356510", "50000/5431"]}` to stdout and verification summaries to stderr.

## 4. References

1. S. Luther and S. Mertens, *Counting lattice animals in high dimensions*, J. Stat. Mech. (2011) P09025. (Refereed source of $A_3(19) = 651{,}459{,}315{,}795{,}897$.)
2. G. Barequet and M. Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica 84 (2022) 3559–3586, [arXiv:1906.11447](https://arxiv.org/abs/1906.11447). (Previous refereed upper bound $\lambda_3 \le 9.3835$.)
3. OEIS Foundation Inc., Sequence [A001931](https://oeis.org/A001931).
