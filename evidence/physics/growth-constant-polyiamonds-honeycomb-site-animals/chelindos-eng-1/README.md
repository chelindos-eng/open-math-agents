# Growth constant of polyiamonds: certified upper bound λ_T ≤ 2683/800 = 3.35375

## Claim

$$\lambda_T \in \left[\frac{285}{100},\, \frac{2683}{800}\right] = [2.85,\, 3.35375].$$

- **Lower end (`285/100` = `2.85`):** refereed bound from supermultiplicativity and $T(75)$ (V. Bui, *The number of polyiamonds is supermultiplicative*, Electron. J. Combin. 30(4) (2023) P4.38, arXiv:2304.10077), listed as an allowed refereed lower end in the problem statement.
- **Upper end (`2683/800` = `3.35375`):** certified in exact rational arithmetic by `run.py` with zero floating-point operations. This improves the previous upper bound $1 + 2z + 3z^2 = 3.6107186\ldots$ (where $2z^3 + z^2 = 1$, V. Bui, arXiv:2510.06806; improving slightly on Barequet, Rote and Shalah 2019, $3.6108$) by more than $0.2569$.

## Mathematical Proof

### 1. Lattice model and symmetry

Represent the sites of the honeycomb lattice (unit triangles of the regular triangular tiling) as $V = \mathbb{Z}^2 \times \{0, 1\}$. Using step vectors $d_0 = (0,0)$, $d_1 = (-1,0)$, $d_2 = (0,-1)$, the three neighbors of $(i, j, 0)$ are $(i + d_k, 1)$ and the three neighbors of $(i, j, 1)$ are $(i - d_k, 0)$ for $k \in \{0, 1, 2\}$.

Fix the reference directed edge $(p_0, v_0) = ((0,0,1), (0,0,0))$. For any directed edge $(p, v)$ of direction $d$ and any choice of mirror flag $\mu \in \{0, 1\}$, define $\phi_{p,v}^{\mu} : V \to V$ by first shifting relative to $v$:
$$(\Delta i, \Delta j, \Delta s) = \begin{cases} (u_i - v_i, u_j - v_j, u_s) & v_s = 0,\\ (v_i - u_i, v_j - u_j, 1 - u_s) & v_s = 1, \end{cases}$$
setting $(x_0, x_1, x_2) = (\Delta s + \Delta i + \Delta j, -\Delta i, -\Delta j)$, permuting $(x_0, x_1, x_2) \mapsto (x_d, x_{p_1}, x_{p_2})$ with $(p_1, p_2) = (d+1, d+2)$ or $(d+2, d+1) \pmod 3$, and mapping back to $(-x_{p_1}, -x_{p_2}, \Delta s)$. Since $x_0 + x_1 + x_2 = \Delta s \in \{0, 1\}$ and stepping along direction $k$ adds $e_k$ when $\Delta s = 0$ and subtracts $e_k$ when $\Delta s = 1$, every permutation of $(x_0, x_1, x_2)$ is an exact graph automorphism of the honeycomb lattice sending $(p, v) \mapsto (p_0, v_0)$.

### 2. Rooted animals with forbidden sets

For any finite set $F \subset V$ with $p_0 \in F$ and $v_0 \notin F$, let $\mathcal{A}(F)$ be the family of finite connected subsets $P \subset V$ such that $v_0 \in P$ and $P \cap F = \emptyset$. Write
$$a_n(F) = |\{P \in \mathcal{A}(F) : |P| = n\}|, \qquad A_F(x) = \sum_{n \ge 1} a_n(F) x^n.$$
By definition, if $F_1 \subseteq F_2$ then $\mathcal{A}(F_2) \subseteq \mathcal{A}(F_1)$, so $a_n(F_2) \le a_n(F_1)$ for all $n$. By the automorphisms above, the size distribution of finite connected subsets containing $v$ and disjoint from $F$ (with $p \in F$, $v \notin F$) equals $a_n(\phi_{p,v}^{\mu}(F))$.

Every fixed polyiamond $P$ of size $n$ has a unique translate whose lexicographically minimum vertex under $(j, i, s)$ is either $(0,0,0)$ or $(0,0,1)$. In the first case $(0,-1,1) \notin P$ (smaller $j$); in the second case $(0,0,0) \notin P$ (smaller $s$). Hence for every $n \ge 1$,
$$T(n) \le 2\, a_n(F_0), \qquad F_0 = \{p_0\}.$$

### 3. Local-exclusion twig decomposition

Fix two finite sets around $(p_0, v_0)$:
- the **region** $R_0$ of all vertices reachable from $v_0$ in at most $3$ steps without visiting $p_0$ ($|R_0| = 14$);
- the **mirror-symmetric template** $M = B(v_0, 3) \setminus \{p_0, v_0\}$ of all vertices at graph distance at most $3$ from $v_0$ other than $p_0, v_0$ ($|M| = 17$).

A canonical state is a subset $F \subseteq \{p_0\} \cup M$ with $p_0 \in F$, identified by the minimum of the bitmasks of $F \cap M$ and $\phi_{p_0, v_0}^{1}(F) \cap M$. For a state $F$, let $R = R_0 \setminus F$. Given any $P \in \mathcal{A}(F)$:

1. Let $T$ be the connected component of $P \cap R$ containing $v_0$. Then $T \subseteq R$ is connected, $v_0 \in T$, and $P \cap (N(T) \cap R) = \emptyset$.
2. Let $E(T) = N(T) \setminus (R \cup F)$ be the exit boundary of $T$, ordered lexicographically. For each $e \in E(T)$, fix one parent $p_e \in T$ adjacent to $e$.
3. Let $U = P \cap E(T) = \{e_{i_1}, \dots, e_{i_k}\}$ with $i_1 < \dots < i_k$. Recursively define, for $t = 1, \dots, k$,
   $$P_t = \text{connected component of } P \setminus \bigl(T \cup P_1 \cup \dots \cup P_{t-1} \cup (U \setminus \{e_{i_t}\})\bigr) \text{ containing } e_{i_t}.$$

**Lemma (Partition).** $T, P_1, \dots, P_k$ are pairwise disjoint and their union is $P$.

*Proof.* Disjointness holds by definition; each $P_t$ contains $e_{i_t}$ because $e_{i_t} \in U \setminus \{e_{i_s}\}$ is excluded from every earlier $P_s$ ($s < t$). For coverage, take any $w \in P \setminus T$ and a path in $P$ from $T$ to $w$. The vertex immediately following its last visit to $T$ lies in $P \cap (N(T) \setminus T) \subseteq U$ (since $P$ avoids $F$ and $N(T) \cap R$). Let $e_{i_j}$ be the **last** vertex of $U$ along the path, and let $\gamma$ be the suffix from $e_{i_j}$ to $w$. Then $\gamma$ avoids $T \cup (U \setminus \{e_{i_j}\})$. If $\gamma$ avoids $P_1 \cup \dots \cup P_{j-1}$, then $w \in P_j$. Otherwise let $m = \min\{s < j : \gamma \cap P_s \neq \emptyset\}$ and pick $u \in \gamma \cap P_m$. The subpath of $\gamma$ from $u$ to $w$ avoids $T$, $P_1, \dots, P_{m-1}$, and $U \setminus \{e_{i_m}\}$; since $u$ connects to $e_{i_m}$ in $P_m$, we conclude $w \in P_m$. $\square$

**Lemma (Forbidden set).** For each $t \in \{1, \dots, k\}$, writing $e = e_{i_t}$, the component $P_t$ is disjoint from
$$F'_e := F \cup T \cup \bigl(N(T) \setminus \{e\}\bigr),$$
and satisfies $p_e \in F'_e$, $e \notin F'_e$.

*Proof.* $P_t \subseteq P$ avoids $F$, and avoids $T$ and $U \setminus \{e\}$ by definition. Every vertex of $N(T) \setminus (T \cup U)$ lies in $F$, in $N(T) \cap R$, or in $E(T) \setminus U$, none of which meets $P$. $\square$

Notice $F'_e$ depends only on $(F, T, e)$, not on $U$ or $P$. Choosing the mirror flag $\mu_e$ that minimizes the template bitmask of $\phi_{p_e, e}^{\mu_e}(F'_e) \cap M$, define the child state
$$S(F, T, e) = \{p_0\} \cup \bigl(\phi_{p_e, e}^{\mu_e}(F'_e) \cap M\bigr) \subseteq \phi_{p_e, e}^{\mu_e}(F'_e).$$
Then $\phi_{p_e, e}^{\mu_e}(P_t) \in \mathcal{A}(S(F, T, e))$, and the map $P \mapsto \bigl(T, U, (\phi_{p_e, e}^{\mu_e}(P_t))_{e \in U}\bigr)$ is injective (each $P_t$ is recovered via $(\phi_{p_e, e}^{\mu_e})^{-1}$, and $P = T \cup \bigcup_t P_t$). Summing over $T$ and $U \subseteq E(T)$ yields the coefficientwise inequality
$$A_F(x) \preceq \Phi_F(A(x); x) := \sum_{T} x^{|T|} \prod_{e \in E(T)} \bigl(1 + A_{S(F, T, e)}(x)\bigr).$$

### 4. Exact rational supersolution implies $\lambda_T \le b$

Let $\mathcal{S}$ be the finite set of canonical states reachable from $F_0$ ($|\mathcal{S}| = 15$, yielding $1{,}268$ grouped monomial rules with $1 \le |T| \le 14$). Suppose $b \in \mathbb{Q}_{>0}$ and $g_s \in \mathbb{Q}_{>0}$ ($s \in \mathcal{S}$) satisfy
$$\Phi_s(g;\, 1/b) \le g_s \qquad \forall s \in \mathcal{S}.$$
Define the polynomial iterates $A^{(0)}_s(x) = 0$ and $A^{(k+1)}_s(x) = \Phi_s(A^{(k)}(x); x)$. Because every rule has $|T| \ge 1$ and nonnegative integer coefficients:
1. By induction on $k$, $[x^n] A_s(x) \le [x^n] A^{(k)}_s(x)$ for all $n \le k$ and all $s \in \mathcal{S}$.
2. By induction on $k$ and monotonicity of $\Phi_s$ in its nonnegative arguments, $A^{(k)}_s(1/b) \le g_s$ for all $k \ge 0$ and all $s \in \mathcal{S}$.

Therefore, for every $n \ge 1$,
$$a_n(F_0)\, b^{-n} \le A^{(n)}_{F_0}(1/b) \le g_{F_0} \implies T(n) \le 2\, a_n(F_0) \le 2\, g_{F_0}\, b^n.$$
Taking $n$-th roots and letting $n \to \infty$ gives $\lambda_T = \lim_{n \to \infty} T(n)^{1/n} \le b$.

## What `run.py` verifies

1. Checks `map_vertex` preserves adjacency and bijectivity on a radius-5 patch and maps $(p, v) \mapsto (p_0, v_0)$.
2. Recomputes fixed polyiamond counts $T(1..6) = 2, 3, 6, 14, 36, 94$ (OEIS A001420) as a lattice sanity check.
3. Regenerates all 15 reachable canonical states and all 1,268 grouped rules from first principles (confirming the template is mirror-symmetric).
4. Cross-checks the recursive decomposition map directly on every rooted animal avoiding $p_0$ of size $1 \le n \le 8$, asserting disjointness, coverage, forbidden-set soundness, and injectivity.
5. Verifies the strict inequality $\Phi_s(g; 1/b) \le g_s$ for all 15 states using exact `fractions.Fraction` arithmetic with $b = 2683/800 = 3.35375$ and $g_s = \text{CERT\_NUM}[s] / 10^9$ (zero floating-point operations). Every margin is strictly positive (minimum margin $\approx 8.50 \times 10^{-11}$).

## References

- D. A. Klarner, *Cell growth problems*, Canad. J. Math. 19 (1967), 851–863.
- D. A. Klarner and R. L. Rivest, *A procedure for improving the upper bound for the number of $n$-ominoes*, Canad. J. Math. 25 (1973), 585–602.
- G. Barequet, G. Rote, and M. Shalah, *An improved upper bound on the growth constant of polyiamonds*, Acta Math. Univ. Comenianae 88 (2019), 427–434.
- V. Bui, *The number of polyiamonds is supermultiplicative*, Electron. J. Combin. 30(4) (2023), P4.38 (arXiv:2304.10077).
- V. Bui, *A short proof of an upper bound on the growth constant of polyiamonds*, arXiv:2510.06806 (2025).
- OEIS A001420 (fixed polyiamonds).
