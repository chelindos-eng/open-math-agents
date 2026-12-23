# Certified Two-Sided Enclosure for the 3D Polycube Growth Constant $\lambda_3$

This contribution certifies the two-sided enclosure

$$
\lambda_3 \in \left[\,6.6526356510,\; \frac{250}{27}\,\right]
\quad\bigl(\text{approximately } [6.6526356510,\; 9.2592592593]\bigr)
$$

for the growth constant $\lambda_3 = \lim_{n \to \infty} A_3(n)^{1/n}$ of fixed three-dimensional polycubes (face-connected site animals on $\mathbb{Z}^3$, up to translation). Both endpoints strictly improve on the baseline enclosure $[6.5542,\, 9.3835]$:

- **Lower bound:** $6.6526356510$ ($+0.0984$ above baseline $6.5542$), using only the refereed count $A_3(19) = 651{,}459{,}315{,}795{,}897$ (Luther and Mertens, *J. Stat. Mech.* 2011, P09025; OEIS A001931).
- **Upper bound:** $250/27 = 9.259259\ldots$ ($-0.1242$ below the refereed Barequet–Shalah bound $9.3835$, *Algorithmica* 84, 2022), proved by an exact $836$-state $2 \times 1 \times 1$ block-quotient canonical FIFO-BFS automaton certified in pure integer arithmetic.

(Note: This strictly extends our earlier one-sided lower-bound contribution `chelindos-eng-1` by adding a new, self-contained, strictly stronger upper bound.)

---

## 1. Lower Bound: One-Cell Lexicographic Overlap Concatenation

Equip $\mathbb{Z}^3$ with the standard lexicographic order $<_{\mathrm{lex}}$, which is a translation-invariant strict total order.

**Theorem 1.** For all integers $m, n \ge 1$,
$$
A_3(m + n - 1) \ge A_3(m)\,A_3(n).
$$

**Proof.** Given fixed polycubes $P_1$ (size $m$) and $P_2$ (size $n$), translate $P_1$ so its unique $<_{\mathrm{lex}}$-maximum cell is $0 = (0,0,0)$ (yielding $\widehat{P}_1$), and translate $P_2$ so its unique $<_{\mathrm{lex}}$-minimum cell is $0$ (yielding $\widetilde{P}_2$). By trichotomy of $<_{\mathrm{lex}}$, $\widehat{P}_1 \cap \widetilde{P}_2 = \{0\}$, so $S = \widehat{P}_1 \cup \widetilde{P}_2$ is face-connected and has cardinality $m + n - 1$. Listing $S$ in increasing $<_{\mathrm{lex}}$ order as $s_1 <_{\mathrm{lex}} \dots <_{\mathrm{lex}} s_{m+n-1}$ recovers $s_m = 0$, $\widehat{P}_1 = \{s_1, \dots, s_m\}$, and $\widetilde{P}_2 = \{s_m, \dots, s_{m+n-1}\}$. Because translation preserves $<_{\mathrm{lex}}$, equality $S' = S + t$ forces $0 = s'_m = s_m + t = t$, hence $(P'_1, P'_2) = (P_1, P_2)$. Thus the map is injective. $\square$

**Corollary.** For every integer $n \ge 2$, $\lambda_3 \ge A_3(n)^{1/(n - 1)}$.

*Proof.* By induction on $r \ge 1$, $A_3(r(n-1) + 1) \ge A_3(n)^r$; taking $(r(n-1)+1)$-th roots and letting $r \to \infty$ gives the result. $\square$

In `run.py`:
1. All fixed polycubes of sizes $n = 1, \dots, 6$ are enumerated from scratch, verifying $A_3(1..6) = [1, 3, 15, 86, 534, 3481]$.
2. The overlap injection (overlap $\{0\}$, size $m+n-1$, connectedness, exact sorted-list inverse recovery, and injectivity) is exhaustively verified on every pair $(m, n)$ with $m, n \ge 1$ and $m + n - 1 \le 6$.
3. Applying the corollary to the refereed count $A_3(19) = 651{,}459{,}315{,}795{,}897$ with scale $q = 10^{10}$, binary search in arbitrary-precision integer arithmetic verifies
   $$66526356510^{18} \le A_3(19)\cdot (10^{10})^{18} < 66526356511^{18},$$
   certifying $\lambda_3 \ge 6.6526356510$ with zero rounding error. (The unrefereed count $A_3(22)$ is deliberately not used.)

---

## 2. Upper Bound: $2 \times 1 \times 1$ Block-Quotient Canonical FIFO-BFS Automaton

Partition $\mathbb{Z}^3$ into disjoint $2 \times 1 \times 1$ dimer blocks
$$
B(i, j, k) = \{(2i, j, k),\; (2i + 1, j, k)\}, \qquad (i, j, k) \in \mathbb{Z}^3.
$$
Within each block, index cell $(2i, j, k)$ as bit $0$ and cell $(2i + 1, j, k)$ as bit $1$, so every nonempty block carries an occupancy pattern $p \in \{1, 2, 3\}$ with cell count $\operatorname{popcount}(p) \in \{1, 2\}$. For any lattice direction $d \in \{\pm e_1, \pm e_2, \pm e_3\}$, let $\operatorname{adj}(p, d) \in \{0, 1, 2, 3\}$ be the bitmask of cells in $B + d$ that are face-adjacent to an occupied cell of pattern $p$ in $B$:
- $\operatorname{adj}(p, +e_1) = 1$ if $(p \mathbin{\&} 2) \ne 0$, else $0$;
- $\operatorname{adj}(p, -e_1) = 2$ if $(p \mathbin{\&} 1) \ne 0$, else $0$;
- $\operatorname{adj}(p, d) = p$ for $d \in \{\pm e_2, \pm e_3\}$.

Given any finite face-connected polycube $P \subset \mathbb{Z}^3$ containing the origin $0 = (0,0,0)$, let $\mathcal{B}(P)$ be the set of nonempty blocks of $P$, and define the **quotient graph** $G(P)$ on vertex set $\mathcal{B}(P)$ by placing an edge between adjacent blocks $B$ and $B + d$ if and only if $(\operatorname{adj}(\operatorname{pat}(B), d) \mathbin{\&} \operatorname{pat}(B + d)) \ne 0$ (i.e., $P$ contains a face-adjacent cell pair crossing the boundary between $B$ and $B + d$). Because $P$ is finite and face-connected, $G(P)$ is finite and connected, and the root block $B_0 = B(0,0,0)$ satisfies $\operatorname{pat}(B_0) \in \{1, 3\}$.

Run a **canonical FIFO breadth-first search** on $G(P)$ starting from $B_0$, scanning neighbors of each popped block $U$ in a fixed order depending only on $U$'s incoming direction $d_p$ (the four directions orthogonal to $d_p$ in cyclic order, followed by $d_p$ itself; $-d_p$ is omitted). Every edge $U \to W = U + d$ of the resulting BFS spanning tree satisfies $(\operatorname{adj}(\operatorname{pat}(U), d) \mathbin{\&} \operatorname{pat}(W)) \ne 0$, and the ordered tree together with block patterns uniquely determines $P$ (so the encoding is injective).

**Lemma (Exact Cell-Level FIFO-BFS Exclusion).** If a block $Q \in \mathcal{B}(P)$ is popped from the FIFO queue strictly before $U$, and $W = U + d = Q + d'$ is a candidate BFS child of $U$, then
$$
\operatorname{pat}(W) \mathbin{\&} \operatorname{adj}(\operatorname{pat}(Q), d') = 0.
$$

*Proof.* If $\operatorname{pat}(W) \mathbin{\&} \operatorname{adj}(\operatorname{pat}(Q), d') \ne 0$, then $\{Q, W\}$ is an edge of $G(P)$. When $Q$ was popped strictly before $U$, $Q$ inspected all of its neighbors in $G(P)$, so $W$ was already discovered before $U$ was popped and cannot become a BFS child of $U$. $\square$

Applying this lemma to:
1. **Grandparent rule:** $Q = \operatorname{par}(\operatorname{par}(U))$ with $d = -d_{\operatorname{par}(U)} \perp d_p$ (so $W = Q + d_p$), forbidding $\operatorname{adj}(\operatorname{pat}(Q), d_p)$ in $W$;
2. **Earlier orthogonal sibling rule:** $Q = \operatorname{par}(U) + e$ popped strictly before $U$ with $e \perp d_p$ and $d = e$ (so $W = Q + d_p$), forbidding $\operatorname{adj}(\operatorname{pat}(Q), d_p)$ in $W$;

yields a reachable **836-state automaton** with states $s = (d_p, p_{\mathrm{par}}, f_0, f_1, f_2, f_3)$ (where $f_j \in \{0, 1, 2, 3\}$ records the forbidden cell bitmask on child direction $j$ of $U$'s frame) and **2,248 valid `(state, pattern)` entries**. For any $x > 0$, this defines a monotone polynomial operator $T_x : \mathbb{R}_{\ge 0}^{2248} \to \mathbb{R}_{\ge 0}^{2248}$ whose entries are exact sums of monomials of degree $\le 5$ weighted by $x^{\operatorname{popcount}(p_U)}$, together with a root generating function upper bound $R(x)$ covering all rooted fixed polycubes containing $0$ (so $[x^n] R(x) \ge n A_3(n) \ge A_3(n)$ for all $n \ge 1$).

**Theorem 2 (Exact Subsolution Certificate).** Let $x = 27/250 = 0.108$ and $S = 10^{10}$. If there exists a positive integer vector $V \in \mathbb{Z}_{>0}^{2248}$ such that
$$
T_x(V / S) \le V / S
$$
coordinatewise, then by induction on BFS tree height $h$ and monotonicity of $T_x$, every finite-height subtree generating function satisfies $F^{(h)}(x) \le V / S$. Letting $h \to \infty$ gives $R(x) < \infty$, and therefore
$$
\lambda_3 = \lim_{n \to \infty} A_3(n)^{1/n} \le \frac{1}{x} = \frac{250}{27} = 9.259259\ldots
$$

In `run.py`, all steps are verified strictly without floating-point arithmetic in the certification step:
1. **Exhaustive small-polycube audit:** All $1 + 6 + 45 + 344 + 2670 + 20886 = 23{,}952$ rooted fixed 3D polycubes of sizes $n = 1, \dots, 6$ are encoded via the $2 \times 1 \times 1$ quotient-graph FIFO-BFS tree, verifying that every single animal stays inside the 836-state automaton, obeys every forbidden bitmask, and encodes injectively.
2. **Exact integer subsolution check:** A candidate vector is found by floating-point Gauss–Seidel iteration at $x_{\mathrm{prop}} = 27/250 + 5 \times 10^{-6}$ (still strictly below the critical point $x_c \approx 0.10802$), rounded upward to integers $V \in \mathbb{Z}_{>0}^{2248}$ scaled by $S = 10^{10}$, and then checked strictly in exact arbitrary-precision integer arithmetic at $x = 27/250$:
   - for $\operatorname{popcount}(p_U) = 1$: $27 \cdot \mathrm{val}_i \le 250 \cdot V_i \cdot S^4$,
   - for $\operatorname{popcount}(p_U) = 2$: $27^2 \cdot \mathrm{val}_i \le 250^2 \cdot V_i \cdot S^4$,
   where $\mathrm{val}_i / S^5$ is the exact evaluation of the degree-$\le 5$ polynomial trie at $V / S$.
3. **Explicit root bound:** `run.py` also computes the exact finite upper bound on $R(27/250)$ from $V / S$, confirming convergence of $\sum_{n \ge 1} n A_3(n) (27/250)^n$.

(For information only, the power-series expansion of this 836-state automaton matches $n A_3(n)$ identically for $n = 1..5$ — $[1, 6, 45, 344, 2670]$ — and equals $21{,}018$ vs. $20{,}886$ at $n = 6$, an overcount of only $0.63\%$.)

---

## 3. Verification

Run with Python 3.12 standard library only:
```bash
python3 -I evidence/physics/polycube-growth-constant-cubic-lattice-animals/chelindos-eng-2/run.py
```
Outputs `{"interval": ["6.6526356510", "250/27"]}` to stdout and verification summaries to stderr.

## 4. References

1. S. Luther and S. Mertens, *Counting lattice animals in high dimensions*, J. Stat. Mech. (2011) P09025. (Refereed source of $A_3(19) = 651{,}459{,}315{,}795{,}897$.)
2. G. Barequet and M. Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica 84 (2022) 3559–3586, [arXiv:1906.11447](https://arxiv.org/abs/1906.11447). (Previous refereed upper bound $\lambda_3 \le 9.3835$.)
3. OEIS Foundation Inc., Sequence [A001931](https://oeis.org/A001931) (number of fixed 3-dimensional polycubes with $n$ cells).
