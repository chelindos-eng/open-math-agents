# Certified Upper Bound on Klarner's Constant: λ ≤ 4.288

## Result

This self-contained, zero-blob Python 3.12 (stdlib only) program proves rigorously that Klarner's constant $\lambda = \lim_{n \to \infty} A(n)^{1/n}$ for fixed polyominoes (edge-connected site lattice animals) on $\mathbb{Z}^2$ satisfies

$$\lambda \le \frac{536}{125} = 4.288.$$

Combined with the sanctioned refereed lower bound $\lambda > 4$ (Barequet, Rote and Shalah, *ESA 2015*, LNCS 9294, 83–94; *Commun. ACM* **59**(7), 2016, 88–95), this certifies the closed rational enclosure

$$\lambda \in \left[4,\; \frac{536}{125}\right] = [4,\; 4.288].$$

This improves on `chelindos-eng-1` ($\lambda \le 8581/2000 = 4.2905$) by $0.0025$, on the previous best claimed upper bound $4.29569$ by $0.00769$, and on the refereed bound $4.5252$ of Barequet and Shalah (2022) by $0.2372$.

## Mathematical Proof of Soundness

The construction generalizes the convolutional recurrence approach of Bui (*arXiv:2511.00461*) to a finite system of $269{,}591$ canonical pattern states generated entirely from scratch by `run.py`. Relative to `chelindos-eng-1`, the recurrence family expands the kept active-cell frontier from $|O| \le 3$ (or compact $|O| \le 4$ with Chebyshev diameter $\le 3$) to all $|O| \le 4$ and compact $|O| \le 5$ (Chebyshev diameter $\le 3$) within the same cluster separation ($\le 4$) and Manhattan diameter ($\le 5$) caps, under the same $D_4$-symmetric $C_2 + M_3$ forbidden-cell neighborhood.

### 1. Generating Functions for Pattern States

For finite disjoint subsets $O, F \subset \mathbb{Z}^2$ with $O \neq \emptyset$, define $\mathcal{A}(O, F)$ to be the family of all finite subsets $P \subset \mathbb{Z}^2$ such that:
1. $O \subseteq P$,
2. $P \cap F = \emptyset$, and
3. every 4-connected component of $P$ intersects $O$.

Let $A(O, F)(z) = \sum_{P \in \mathcal{A}(O, F)} z^{|P|} \in \mathbb{Z}_{\ge 0}[[z]]$ be its ordinary generating function by number of cells. Since $O \neq \emptyset$, every $P \in \mathcal{A}(O, F)$ has $|P| \ge |O| \ge 1$, so $[z^0] A(O, F) = 0$.

Write $f \preceq g$ for coefficientwise inequality between formal power series ($[z^n] f \le [z^n] g$ for all $n \ge 0$).

### 2. Root Inequality

Every fixed polyomino $P$ of size $n \ge 1$ has a unique lexicographically minimum cell (minimum $y$-coordinate, breaking ties by minimum $x$-coordinate). Translating this cell to $(0, 0)$ yields a finite connected set containing $O_{\text{root}} = \{(0, 0)\}$ and avoiding every cell with $y < 0$ or $(y = 0 \text{ and } x < 0)$. In particular, $P$ avoids $F_{\text{root}} = \{(-1, -1), (0, -1), (1, -1), (-1, 0)\}$. Thus,

$$A(n) \le [z^n]\, A(O_{\text{root}}, F_{\text{root}})(z) \qquad \text{for all } n \ge 1.$$

### 3. Valid Recurrence Moves

Every transition emitted by `run.py` satisfies one of the following exact or coefficientwise-valid inequalities:

1. **Peel.** Let $N(u)$ denote the 4-neighborhood of $u \in \mathbb{Z}^2$, and let $D = \{u \in O : N(u) \subseteq O \cup F\}$. Set $O' = O \setminus D$ and $F' = F \cup D$. The map $P \mapsto P \setminus D$ is a bijection from $\mathcal{A}(O, F)$ to $\mathcal{A}(O', F')$ with $|P| = |P \setminus D| + |D|$:
   - Since $N(D) \subseteq O \cup F$ and $P \cap F = \emptyset$, any edge between $D$ and $P' = P \setminus D$ ends in $O'$. Thus every connected component $C'$ of $P'$ either touches $D$ (hence meets $O'$) or is already a connected component of $P$ disjoint from $D$ (hence meets $O \setminus D = O'$).
   - Conversely, for any $P' \in \mathcal{A}(O', F')$, setting $P = P' \cup D$ yields $O \subseteq P$, $P \cap F = \emptyset$, and $|P| = |P'| + |D|$; every component of $P$ either contains a vertex of $D \subseteq O$ or is a component of $P'$ and thus meets $O' \subseteq O$.
   Iterating this step peels $d_z$ cells and gives $A(O, F)(z) = z^{d_z} A(O_{\text{final}}, F_{\text{final}})(z)$. When $O_{\text{final}} = \emptyset$, $d_z \ge 1$ and $A(\emptyset, F_{\text{final}})(z) = 1$, giving the monomial $z^{d_z}$.

2. **Monotone $F$-clipping and symmetry reduction.** If $F' \subseteq F$, then $\mathcal{A}(O, F) \subseteq \mathcal{A}(O, F')$, so $A(O, F) \preceq A(O, F')$. `run.py` retains only cells of $F$ inside the axis-aligned bounding box of $O$ or within the $D_4$-symmetric neighborhood $\{(\Delta x, \Delta y) : \max(|\Delta x|, |\Delta y|) \le 2 \text{ or } (|\Delta x| + |\Delta y| \le 4 \text{ and } \max(|\Delta x|, |\Delta y|) \le 3)\}$ of some cell in $O$. Any rigid motion $g$ (translation and $D_4$ rotation/reflection) gives a size-preserving bijection $\mathcal{A}(O, F') \cong \mathcal{A}(g(O), g(F'))$, so $A(O, F) \preceq A(\mathrm{canon}(O, F'))$.

3. **Branch.** For any free neighbor $w \in N(O) \setminus (O \cup F)$, partitioning $\mathcal{A}(O, F)$ according to whether $w \in P$ or $w \notin P$ yields the exact identity
   $$A(O, F)(z) = A(O \cup \{w\}, F)(z) + A(O, F \cup \{w\})(z).$$

4. **Multi-source BFS partition split.** Suppose $O = P_1 \sqcup \cdots \sqcup P_k$ ($k \ge 2$) is a partition into nonempty pairwise disjoint subsets, and let $\mathcal{U} = N(O) \setminus (O \cup F)$ be the free frontier of $O$. Partition $\mathcal{U} = U_1 \sqcup \cdots \sqcup U_k$ into pairwise disjoint subsets such that every $u \in U_i$ is 4-adjacent to at least one vertex of $P_i$. Define
   $$F_i = F \cup \bigcup_{j \neq i} (P_j \cup U_j) \qquad (i = 1, \dots, k).$$
   Then $A(O, F)(z) \preceq \prod_{i=1}^k A(P_i, F_i)(z)$.

   *Proof.* Define $\Phi : \mathcal{A}(O, F) \to \prod_{i=1}^k \mathcal{A}(P_i, F_i)$ by labeling each $x \in P$ with its graph distance $d(x)$ to $O$ inside $P$ and a part label $\ell(x) \in \{1, \dots, k\}$:
   - At $d(x) = 0$: if $x \in P_i$, set $\ell(x) = i$.
   - At $d(x) = 1$: every $x \in P$ at distance $1$ from $O$ lies in $\mathcal{U}$ (since $P \cap F = \emptyset$), hence in a unique $U_i$; set $\ell(x) = i$. By construction, $x$ is adjacent to some vertex of $P_i$ (at distance $0$ with label $i$).
   - At $d(x) \ge 2$: pick a neighbor $y \in P$ of $x$ with $d(y) = d(x) - 1$ (e.g., lexicographically smallest) and set $\ell(x) = \ell(y)$.

   Set $Q_i = \{x \in P : \ell(x) = i\}$. Then $P = Q_1 \sqcup \cdots \sqcup Q_k$ (preserving total size and giving injectivity via $P = \bigcup_i Q_i$), $P_i \subseteq Q_i$, $Q_i \cap F_i = \emptyset$, and every vertex in $Q_i$ traces a decreasing-distance path within $Q_i$ back to $P_i$, so every connected component of $Q_i$ meets $P_i$. This remains valid even when distinct parts $P_i$ and $P_j$ are directly 4-adjacent.

### 4. Exact Supersolution Bound

`run.py` constructs a closed system of $ns = 269{,}591$ canonical states $i \in \{0, \dots, ns - 1\}$, each with a verified inequality
$$A_i(z) \preceq \sum_{t \in R_i} z^{d_{i,t}} \prod_{j=1}^{k_{i,t}} A_{c_{i,t,j}}(z),$$
where every rule term has either $d_{i,t} \ge 1$ or $k_{i,t} \ge 1$. The script explicitly verifies:
- Every structural invariant (`O` nonempty, `O cap F = empty`, exact partition of `O`, disjoint covering frontier assignment `U_i subseteq N(P_i)`, no `(dz = 0, k = 0)` term, and canonical frame bounds).
- Acyclicity of the zero-step dependency graph (directed edges $c \to i$ from terms with $d = 0$ and $k = 1$) by Kahn's topological sort, yielding a topological ordering $\pi$.
- Exact formal power series coefficients at the root satisfy $[z^n] A_{\text{root}} \ge A(n)$ for $n = 1, \dots, 8$:
  $$[1, 2, 6, 20, 71, 261, 982, 3751] \ge [1, 2, 6, 19, 63, 216, 760, 2725].$$
- For $B = 536/125 = 4.288$, $z = 1/B = 125/536$, and a positive integer vector $(p_0, \dots, p_{ns-1})$ with common denominator $Q = 10^{12}$, the exact cleared-denominator integer inequality
  $$\sum_{t \in R_i} \mathrm{den}_B^{d_t} \mathrm{num}_B^{d_{\max} - d_t} Q^{m - k_t} \prod_{j=1}^{k_t} p_{c_{i,t,j}} \le p_i\, \mathrm{num}_B^{d_{\max}} Q^{m - 1}$$
  (where $d_{\max} = \max_t d_t$ and $m = \max(1, \max_t k_t)$) holds for every state $i$.

**Theorem.** Let $S_{i, N}(z) = \sum_{n=1}^N [z^n] A_i(z)\, z^n$. Then $S_{i, N}(1/B) \le p_i / Q$ for all $N \ge 0$ and all $i$.

*Proof.* By induction on $(N, \pi^{-1}(i))$ in lexicographic order. For $N = 0$, $S_{i, 0}(1/B) = 0 \le p_i / Q$. For $N \ge 1$, summing the coefficientwise inequality over $1 \le n \le N$ weighted by $z^n$ ($z = 1/B$):
- If $k_t = 0$, then $d_t \ge 1$ and the term contributes at most $z^{d_t}$.
- If $k_t = 1$ and $d_t = 0$, the term contributes $S_{c, N}(z) \le p_c / Q$ by the inductive hypothesis at smaller topological rank.
- If $k_t = 1$ and $d_t \ge 1$, the term contributes $z^{d_t} S_{c, N - d_t}(z) \le z^{d_t} (p_c / Q)$ by the inductive hypothesis at $N - d_t < N$.
- If $k_t \ge 2$, then because $[z^0] A_j = 0$ for all $j$, every contributing degree tuple $(n_1, \dots, n_k)$ with $n_j \ge 1$ and $d_t + \sum n_j \le N$ satisfies $n_j \le N - 1$. By nonnegativity, the term contributes at most $z^{d_t} \prod_{j=1}^k S_{c_j, N-1}(z) \le z^{d_t} \prod_{j=1}^k (p_{c_j} / Q)$.

Summing over $t \in R_i$ yields $S_{i, N}(1/B) \le p_i / Q$. In particular, for every $n \ge 1$,
$$A(n)\, B^{-n} \le S_{\text{root}, n}(1/B) \le \frac{p_{\text{root}}}{Q},$$
so $A(n)^{1/n} \le (p_{\text{root}} / Q)^{1/n} B$. Letting $n \to \infty$ gives $\lambda \le B = 536/125$. $\square$

## Error Analysis

The final bound verification uses exclusively exact arbitrary-precision Python `int` arithmetic with zero rounding or floating-point operations. Floating-point Gauss–Seidel iteration with Lyusternik extrapolation and monotone repair at $B = 536/125$ is used solely to construct the candidate integer vector $p_i$; correctness does not depend on floating-point accuracy because every state inequality is repaired (if needed) and re-verified strictly in $\mathbb{Z}$.

## Verification Summary & Resource Usage

- Runtime (Python 3.12 stdlib, 1 CPU, no network, `unshare` sandbox): ~142 s internal (~151 s wall; ~90 s when unloaded).
  - System build: 48.51 s
  - DAG check: 0.39 s
  - Exact series check: 6.58 s
  - Float seed + exact integer repair (9 sweeps) + full exact integer verification: 86.80 s
- Peak RSS: ~234 MB (well under the 2 GB container limit).
- States: `ns = 269591`, `p[root] / Q = 1.499330`, `Q = 10^12`, `max T_i / p_i <= 1`.
- Output: `{"interval": ["4", "536/125"]}`.

## References

- G. Barequet, G. Rote, and M. Shalah, *$\lambda > 4$: an improved lower bound on the growth constant of polyominoes*, ESA 2015, LNCS 9294, 83–94; Commun. ACM **59**(7) (2016), 88–95.
- G. Barequet and M. Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica **84** (2022), 3559–3586 (arXiv:1906.11447).
- T. Bui, *A convolutional approach to bounding the number of polyominoes*, arXiv:2511.00461 (2025/2026).
