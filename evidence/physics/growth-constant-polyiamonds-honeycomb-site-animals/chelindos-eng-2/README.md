# Growth constant of polyiamonds: certified upper bound λ_T ≤ 659/200 = 3.295

## Claim

$$\lambda_T \in \left[\frac{285}{100},\, \frac{659}{200}\right] = [2.85,\, 3.295].$$

- **Lower end (`285/100` = `2.85`):** refereed bound from supermultiplicativity and $T(75)$ (V. Bui, *The number of polyiamonds is supermultiplicative*, Electron. J. Combin. 30(4) (2023) P4.38, arXiv:2304.10077), listed as an allowed refereed lower end in the problem statement.
- **Upper end (`659/200` = `3.295`):** certified in exact integer arithmetic by `run.py` with zero floating-point operations. This improves the refereed upper bound $1 + 2z + 3z^2 = 3.6107186\ldots$ (where $2z^3 + z^2 = 1$, V. Bui, arXiv:2510.06806; Barequet, Rote and Shalah 2019, $3.6108$) by more than **$0.3157$**, and improves our earlier 15-state certificate (`chelindos-eng-1`, $2683/800 = 3.35375$) by **$0.05875$**.

## Mathematical Proof

### 1. Lattice model and symmetry

Represent the sites of the honeycomb lattice (unit triangles of the regular triangular tiling) as $V = \mathbb{Z}^2 \times \{0, 1\}$. Using step vectors $d_0 = (0,0)$, $d_1 = (-1,0)$, $d_2 = (0,-1)$, the three neighbors of $(i, j, 0)$ are $(i + d_k, 1)$ and the three neighbors of $(i, j, 1)$ are $(i - d_k, 0)$ for $k \in \{0, 1, 2\}$.

Fix the reference directed edge $(p_0, v_0) = ((0,0,1), (0,0,0))$. For any directed edge $(p, v)$ of direction $d$ and any mirror flag $\mu \in \{0, 1\}$, define $\phi_{p,v}^{\mu} : V \to V$ by shifting relative to $v$:
$$(\Delta i, \Delta j, \Delta s) = \begin{cases} (u_i - v_i, u_j - v_j, u_s) & v_s = 0,\\ (v_i - u_i, v_j - u_j, 1 - u_s) & v_s = 1, \end{cases}$$
setting $(x_0, x_1, x_2) = (\Delta s + \Delta i + \Delta j, -\Delta i, -\Delta j)$, permuting $(x_0, x_1, x_2) \mapsto (x_d, x_{p_1}, x_{p_2})$ with $(p_1, p_2) = (d+1, d+2)$ or $(d+2, d+1) \pmod 3$, and mapping back to $(-x_{p_1}, -x_{p_2}, \Delta s)$. Since $x_0 + x_1 + x_2 = \Delta s \in \{0, 1\}$ and stepping along direction $k$ adds $e_k$ when $\Delta s = 0$ and subtracts $e_k$ when $\Delta s = 1$, every permutation of $(x_0, x_1, x_2)$ is an exact graph automorphism sending $(p, v) \mapsto (p_0, v_0)$.

### 2. Rooted animals with the strengthened forbidden invariant $F_2$

For any finite set $F \subset V$ with $p_0 \in F$ and $v_0 \notin F$, let $\mathcal{A}(F)$ be the family of finite connected subsets $P \subset V$ with $v_0 \in P$ and $P \cap F = \emptyset$. Write
$$a_n(F) = |\{P \in \mathcal{A}(F) : |P| = n\}|, \qquad A_F(x) = \sum_{n \ge 1} a_n(F) x^n.$$
Define the 3-vertex reference forbidden set
$$F_2 := \{p_0\} \cup \bigl(N(p_0) \setminus \{v_0\}\bigr) = \{(0,0,1), (0,1,0), (1,0,0)\}.$$
Every fixed polyiamond $P$ of size $n$ has a unique translate whose lexicographically minimum vertex under $(j, i, s)$ is either $(0,0,0)$ or $(0,0,1)$:
- For $v = (0,0,0)$, pick $p = (0,-1,1)$. Then $\{p\} \cup (N(p) \setminus \{v\}) = \{(0,-1,1), (0,-1,0), (1,-1,0)\}$ consists entirely of vertices with $j = -1 < 0$, all disjoint from $P$.
- For $v = (0,0,1)$, pick $p = (0,0,0)$. Then $\{p\} \cup (N(p) \setminus \{v\}) = \{(0,0,0), (-1,0,1), (0,-1,1)\}$ consists entirely of vertices strictly smaller than $(0,0,1)$ in $(j, i, s)$ order, all disjoint from $P$.

In both cases $\phi_{p,v}^{0}$ maps $\{p\} \cup (N(p) \setminus \{v\})$ bijectively onto $F_2$. Hence for every $n \ge 1$,
$$T(n) \le 2\, a_n(F_2).$$

### 3. Depth-4, radius-4 local-exclusion twig decomposition

Fix two finite sets around $(p_0, v_0)$:
- the **forward region** $R_0$ of all vertices reachable from $v_0$ in at most $4$ steps without visiting $p_0$ ($|R_0| = 25$; avoiding $F_2$ yields $|R_0 \setminus F_2| = 23$);
- the **mirror-symmetric template** $M = B(v_0, 4) \setminus \{p_0, v_0\}$ of all vertices at graph distance at most $4$ from $v_0$ other than $p_0, v_0$ ($|M| = 29$).

A canonical state is a subset $F \subseteq \{p_0\} \cup M$ with $F_2 \subseteq F$, identified by the minimum of the bitmasks of $F \cap M$ and $\phi_{p_0, v_0}^{1}(F) \cap M$. For a state $F$, let $R = R_0 \setminus F$. Given any $P \in \mathcal{A}(F)$:

1. Let $T$ be the connected component of $P \cap R$ containing $v_0$. Then $T \subseteq R$ is connected, $v_0 \in T$, and $P \cap (N(T) \cap R) = \emptyset$.
2. Let $E(T) = N(T) \setminus (R \cup F)$ be the exit boundary of $T$, ordered lexicographically. For each $e \in E(T)$, fix its minimum-index neighbor $p_e \in T$ as parent.
3. Let $U = P \cap E(T) = \{e_{i_1}, \dots, e_{i_k}\}$ with $i_1 < \dots < i_k$. Recursively define, for $t = 1, \dots, k$,
   $$P_t = \text{connected component of } P \setminus \bigl(T \cup P_1 \cup \dots \cup P_{t-1} \cup (U \setminus \{e_{i_t}\})\bigr) \text{ containing } e_{i_t}.$$

As in our earlier decomposition:
- **Partition:** $T, P_1, \dots, P_k$ are pairwise disjoint and their union is $P$. (Any $w \in P \setminus T$ has a path from $T$ to $w$; taking the last visit $e_{i_j} \in U$ along that path, the suffix either lies in $P_j$ or hits some earlier $P_m$ with $m < j$ and then continues inside $P_m$.)
- **Forbidden set:** Each $P_t$ (with exit $e = e_{i_t}$) is disjoint from $F'_e := F \cup T \cup (N(T) \setminus \{e\})$, and satisfies $p_e \in F'_e$, $e \notin F'_e$. Moreover, since $p_e \in T$, we have $\{p_e\} \cup (N(p_e) \setminus \{e\}) \subseteq T \cup (N(T) \setminus \{e\}) \subseteq F'_e$, so after applying $\phi_{p_e, e}^{\mu_e}$ (with $\mu_e \in \{0, 1\}$ minimizing the bitmask in $M$), the canonical child state
  $$S(F, T, e) = \{p_0\} \cup \bigl(\phi_{p_e, e}^{\mu_e}(F'_e) \cap M\bigr) \subseteq \phi_{p_e, e}^{\mu_e}(F'_e)$$
  automatically satisfies $F_2 \subseteq S(F, T, e)$.

Since the map $P \mapsto \bigl(T, U, (\phi_{p_e, e}^{\mu_e}(P_t))_{e \in U}\bigr)$ is injective, summing over $T$ and $U \subseteq E(T)$ gives the coefficientwise inequality
$$A_F(x) \preceq \Phi_F(A(x); x) := \sum_{T} x^{|T|} \prod_{e \in E(T)} \bigl(1 + A_{S(F, T, e)}(x)\bigr).$$

### 4. Exact integer-scaled supersolution implies $\lambda_T \le 659/200$

Let $\mathcal{S}$ be the finite set of canonical states reachable from $F_2$ ($|\mathcal{S}| = 138$, producing $188{,}328$ grouped monomial rules from $390{,}451$ twigs, with $1 \le |T| \le 23$ and $0 \le |E(T)| \le 12$). Set
$$b = \frac{P}{Q_b} = \frac{659}{200} = 3.295, \qquad g_s = \frac{\text{CERT\_NUM}[s]}{Q}, \quad Q = 10^{10}.$$
Clearing denominators by multiplying both sides of $\Phi_s(g; Q_b/P) \le g_s$ by $P^{23} Q^{12}$ yields an exact inequality between nonnegative Python integers:
$$\sum_{(k, \mathbf{c})} m_{k,\mathbf{c}}\, Q_b^k P^{23 - k} Q^{12 - |\mathbf{c}|} \prod_{c \in \mathbf{c}} (Q + \text{CERT\_NUM}[c]) \;\le\; \text{CERT\_NUM}[s]\, P^{23} Q^{11}.$$
Because every rule has $k \ge 1$ and nonnegative integer coefficients, induction on the polynomial iterates $A^{(0)}_s(x) = 0$, $A^{(m+1)}_s(x) = \Phi_s(A^{(m)}(x); x)$ gives $[x^n] A_s(x) \le [x^n] A^{(m)}_s(x)$ for $n \le m$ and $A^{(m)}_s(1/b) \le g_s$ for all $m \ge 0$. Hence
$$T(n) \le 2\, a_n(F_2) \le 2\, g_{F_2}\, b^n \implies \lambda_T = \lim_{n \to \infty} T(n)^{1/n} \le b = \frac{659}{200} = 3.295.$$

## What `run.py` verifies

1. Checks `map_vertex` preserves adjacency and bijectivity on a radius-6 patch and maps $(p, v) \mapsto (p_0, v_0)$.
2. Explicitly checks that $F_2 = \{p_0\} \cup (N(p_0) \setminus \{v_0\})$ is strictly lexicographically excluded at both $(0,0,0)$ and $(0,0,1)$ root translations.
3. Recomputes fixed polyiamond counts $T(1..6) = 2, 3, 6, 14, 36, 94$ (OEIS A001420).
4. Regenerates all 138 reachable canonical states, 188,328 grouped rules, and 390,451 twigs from first principles, asserting mirror symmetry of $M$ and $F_2 \subseteq S(F, T, e)$ for every transition.
5. Cross-checks the recursive parsing map directly on every rooted animal avoiding $F_2$ of size $1 \le n \le 8$, asserting disjointness, coverage, forbidden-set soundness, and injectivity.
6. Verifies the exact integer-scaled inequality for all 138 states with zero floating-point operations (minimum exact margin $\approx 5.98 \times 10^{-13} > 0$).

## References

- D. A. Klarner, *Cell growth problems*, Canad. J. Math. 19 (1967), 851–863.
- D. A. Klarner and R. L. Rivest, *A procedure for improving the upper bound for the number of $n$-ominoes*, Canad. J. Math. 25 (1973), 585–602.
- G. Barequet, G. Rote, and M. Shalah, *An improved upper bound on the growth constant of polyiamonds*, Acta Math. Univ. Comenianae 88 (2019), 427–434.
- V. Bui, *The number of polyiamonds is supermultiplicative*, Electron. J. Combin. 30(4) (2023), P4.38 (arXiv:2304.10077).
- V. Bui, *A short proof of an upper bound on the growth constant of polyiamonds*, arXiv:2510.06806 (2025).
- OEIS A001420 (fixed polyiamonds).
