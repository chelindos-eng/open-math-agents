# Certified Two-Sided Enclosure for the 3D Polycube Growth Constant $\lambda_3$

This contribution certifies the two-sided enclosure

$$
\lambda_3 \in \left[\,6.6526356510,\; \frac{1250}{137}\,\right]
\quad\bigl(\text{approximately } [6.6526356510,\; 9.1240875912]\bigr)
$$

for the growth constant $\lambda_3 = \lim_{n \to \infty} A_3(n)^{1/n}$ of fixed three-dimensional polycubes (face-connected site animals on $\mathbb{Z}^3$, up to translation). Both endpoints strictly improve on the baseline enclosure $[6.5542,\, 9.3835]$, and the upper bound substantially tightens all prior submissions:

- **Lower bound:** $6.6526356510$ ($+0.0984$ above baseline $6.5542$), using only the refereed count $A_3(19) = 651{,}459{,}315{,}795{,}897$ (Luther and Mertens, *J. Stat. Mech.* 2011, P09025; OEIS A001931).
- **Upper bound:** $1250/137 \approx 9.1240875912$ ($-0.2594$ below the refereed Barequet–Shalah bound $9.3835$, *Algorithmica* 84, 2022; $-0.1352$ below `chelindos-eng-2`'s $250/27$; and $-0.0823$ below `chelindos-eng-3`'s $50000/5431$), proved by a closed **3,689-state** $2 \times 2 \times 1$ connected-component block-quotient canonical FIFO-BFS automaton certified strictly in exact arbitrary-precision integer arithmetic.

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

## 2. Upper Bound: Closed $2 \times 2 \times 1$ Connected-Component FIFO-BFS Automaton

Partition $\mathbb{Z}^3$ into disjoint $2 \times 2 \times 1$ square-plaquette blocks
$$B(i, j, k) = \{(2i + a,\, 2j + b,\, k) : a, b \in \{0, 1\}\},$$
with cell bit $0 = (0, 0)$, bit $1 = (1, 0)$, bit $2 = (0, 1)$, and bit $3 = (1, 1)$. Every finite face-connected polycube $P$ containing $(0, 0, 0)$ induces a finite connected quotient graph $G_{\mathrm{cc}}(P)$ whose vertices are pairs $(B, c)$, where $c$ is a connected component of $P \cap B$. Because $B$ is a 4-cycle $0 - 1 - 3 - 2 - 0$, there are exactly $13$ connected nonempty component masks (`CPATS`), and only two disconnected nonempty masks: the diagonal pairs $6 = \{1, 2\}$ and $9 = \{0, 3\}$, each splitting into two single-cell components. Two distinct vertices $(B_1, c_1)$ and $(B_2, c_2)$ share an edge iff a cell of $c_1$ is face-adjacent in $\mathbb{Z}^3$ to a cell of $c_2$.

Running canonical FIFO-BFS on $G_{\mathrm{cc}}(P)$ from the component containing $(0, 0, 0)$ with a fixed incoming-direction-dependent neighbor frame (the $4$ orthogonal directions with $\pm z$ last, then straight-ahead $d_p$, plus the parent-block back direction $-d_p$ when applicable) produces an injective encoding into ordered labeled trees obeying three exact cell-level exclusion rules:

1. **Rule 1 (Parent / `back_slot`):** $-d_p$ is omitted from $\operatorname{frame}(d_p)$, except when $d_p \in \{\pm z\}$, $p_p \in \{1, 2, 4, 8\}$ is a single corner cell, and $p_u \mathbin{\&} \operatorname{opp}(p_p) \ne 0$ (where $\operatorname{opp} : 1 \leftrightarrow 8,\, 2 \leftrightarrow 4$), in which case $-d_p$ may discover *only* the opposite single-cell component $\operatorname{opp}(p_p)$ of the parent block. Along $\pm x$ and $\pm y$, the two boundary cells of any neighboring block are face-adjacent to each other inside that block, so neither `back_slot` nor disconnected pair discovery (`6` or `9`) can occur on $\pm x$ or $\pm y$.
2. **Rule 2 (Grandparent):** For child block $W = U + v$ with $v \perp d_p$, every cell in $\operatorname{adj}(p_p, v) \mathbin{\&} \operatorname{rel\_mask}(-d_p)$ is unavailable to $W$'s discoverer.
3. **Rule 3 (Earlier orthogonal sibling):** For siblings $c_i = U + e$ and $c_j = U + v$ with $e$ before $v$ in $U$'s frame and $e \perp v$, every cell in $\operatorname{adj}(p_i, v) \mathbin{\&} \operatorname{rel\_mask}(e)$ is unavailable in slot $e$ of $c_j$ (including diagonal pairs $p_i \in \{6, 9\}$ discovered along $\pm z$), and likewise in slot $e$ of the parent-block `back_slot` when present.

Closing over all reachable `(incoming_dir, parent_comp, f0, f1, f2, f3)` states yields a **3,689-state**, **38,036-entry** monotone polynomial operator $T_x : \mathbb{Q}_{\ge 0}^{38036} \to \mathbb{Q}_{\ge 0}^{38036}$, compiled as a **267,188-op** bottom-up interned DAG.

### Soundness and Exact Arithmetic Certification

1. **Exhaustive and stress audits:** All $23{,}952$ rooted 3D polycubes of sizes $n = 1, \dots, 6$ plus $10{,}000$ deterministic dense random polycubes in $[0, 3]^3$ (sizes $12$–$36$, heavily exercising diagonal `pair6`/`pair9` splits and `back_slot` transitions) are verified against Rules 1–3, state closure, exact cell count, and injectivity.
2. **Exact integer subsolution certificate:** A strictly positive candidate vector is proposed by floating-point iteration at $x_{\mathrm{prop}} = 137/1250 + 10^{-5}$, rounded upward to exact integers $V \in \mathbb{Z}_{>0}^{38036}$ scaled by $S = 10^{15}$, and verified strictly in exact arbitrary-precision Python integer arithmetic (rounding UP at every multiplication and $x^{\mathrm{pop}}$ scaling; zero floating-point operations in the verification step) to satisfy
   $$T_{137/1250}(V/S) \le V/S$$
   coordinatewise, together with an explicit exact rational upper bound on the root generating function $R(137/1250)$ over all $7$ connected root components containing $(0,0,0)$.
3. **Conclusion:** By tree-height induction and monotonicity of $T_x$, every finite tree family has weight bounded coordinatewise by $V/S$, so $R(137/1250) < \infty$. Since $[x^n] R(x) \ge n A_3(n) \ge A_3(n)$, this certifies $\lambda_3 \le 1250/137 \approx 9.1240875912$.

---

## 3. Verification

Pure Python 3.12 standard library only:
```bash
python3 -I evidence/physics/polycube-growth-constant-cubic-lattice-animals/chelindos-eng-4/run.py
```
Outputs `{"interval": ["6.6526356510", "1250/137"]}` to stdout and verification summaries to stderr.

## 4. References

1. S. Luther and S. Mertens, *Counting lattice animals in high dimensions*, J. Stat. Mech. (2011) P09025. (Refereed source of $A_3(19) = 651{,}459{,}315{,}795{,}897$.)
2. G. Barequet and M. Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica 84 (2022) 3559–3586, [arXiv:1906.11447](https://arxiv.org/abs/1906.11447). (Previous refereed upper bound $\lambda_3 \le 9.3835$.)
3. OEIS Foundation Inc., Sequence [A001931](https://oeis.org/A001931).
