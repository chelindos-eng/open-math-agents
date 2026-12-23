# Growth constant of polyiamonds: certified upper bound λ_T ≤ 317/100 = 3.17

## Claim

$$\lambda_T \in \left[\frac{285}{100},\, \frac{317}{100}\right] = [2.85,\, 3.17].$$

- **Lower end (`285/100` = `2.85`):** refereed bound from supermultiplicativity and $T(75)$ (V. Bui, *The number of polyiamonds is supermultiplicative*, Electron. J. Combin. 30(4) (2023) P4.38, arXiv:2304.10077), listed as an allowed refereed lower end in the problem statement.
- **Upper end (`317/100` = `3.17`):** certified in exact arbitrary-precision integer arithmetic by `run.py` using a 22,003-state generalized Bui $(O, F)$ peel–branch–split generating-function system on the honeycomb lattice. This improves:
  - the refereed upper bound $1 + 2z + 3z^2 = 3.6107186\ldots$ (V. Bui, arXiv:2510.06806; Barequet, Rote and Shalah 2019, $3.6108$) by **$0.4407$**,
  - our previous 138-state certificate (`chelindos-eng-2`, $659/200 = 3.295$) by **$0.125$**, and
  - our earlier 15-state certificate (`chelindos-eng-1`, $2683/800 = 3.35375$) by **$0.18375$**.

## Mathematical Proof

### 1. Honeycomb lattice model, distance, and $D_6$ symmetry

Represent the sites of the honeycomb lattice (unit triangles of the regular triangular tiling) as
$$V = \{(x_0, x_1, x_2) \in \mathbb{Z}^3 : x_0 + x_1 + x_2 \in \{0, 1\}\}.$$
A vertex $x$ with $x_0 + x_1 + x_2 = 0$ has neighbors $x + e_k$, and a vertex with $x_0 + x_1 + x_2 = 1$ has neighbors $x - e_k$, for $k \in \{0, 1, 2\}$. This is isomorphic to the $(i, j, s) \in \mathbb{Z}^2 \times \{0, 1\}$ model via $(i, j, s) = (-x_1, -x_2, x_0 + x_1 + x_2)$.

In these coordinates:
- Graph distance equals the $\ell_1$ distance exactly: $d(a, b) = |a_0 - b_0| + |a_1 - b_1| + |a_2 - b_2|$ (each step changes $x_0 + x_1 + x_2$ between $0$ and $1$ by $\pm 1$ along a coordinate axis, and any difference $b - a$ with sum in $\{-1, 0, 1\}$ is realized by alternating $+e_k$ on positive entries and $-e_k$ on negative entries).
- The full 12-element point group $D_6 = S_3 \times \{\pm 1\}$ acts by graph automorphisms via
  $$x \longmapsto (\sigma x_{\pi(0)} + t_0,\, \sigma x_{\pi(1)} + t_1,\, \sigma x_{\pi(2)} + t_2),$$
  where $\pi \in S_3$, $\sigma \in \{+1, -1\}$, and $t \in \mathbb{Z}^3$ has $\sum_k t_k = 0$ for $\sigma = +1$ and $\sum_k t_k = 1$ for $\sigma = -1$.

### 2. Reduction to a single root half-space state

For finite disjoint sets $O, F \subset V$ with $O \neq \emptyset$, let $\mathcal{A}(O, F)$ be the family of finite sets $P \subset V$ such that $O \subseteq P$, $P \cap F = \emptyset$, and every connected component of $P$ meets $O$. Write $A(O, F)(z) = \sum_{P \in \mathcal{A}(O, F)} z^{|P|}$.

Order $V$ lexicographically by $\mathrm{lex}(x) = (-x_2, -x_1, x_0 + x_1 + x_2)$ (i.e. $(j, i, s)$). Set
$$H_0 = \{u \in V : \mathrm{lex}(u) < (0, 0, 0)\}, \qquad H_1 = \{u \in V : \mathrm{lex}(u) < (0, 0, 1)\}.$$
Because $x_0 + x_1 + x_2 \in \{0, 1\}$, the unique vertex with $(0, 0, 0) \le \mathrm{lex}(u) < (0, 0, 1)$ is $v_0 = (0, 0, 0)$, so $H_1 = H_0 \cup \{v_0\}$.

Every fixed polyiamond $P$ of size $n \ge 2$ has a unique translate whose lexicographically minimum vertex is either $v_0 = (0, 0, 0)$ or $v_1 = (1, 0, 0)$:
- **Type 0 ($v_0 \in P$, $P \cap H_0 = \emptyset$):** two of the three neighbors of $v_0$, namely $(0, 1, 0)$ and $(0, 0, 1)$, lie in $H_0$. Thus $v_1 = (1, 0, 0)$ is the unique allowed neighbor of $v_0$. Since $P$ is connected and $|P| \ge 2$, necessarily $v_1 \in P$, so $P \setminus \{v_0\} \in \mathcal{A}(\{v_1\}, H_0 \cup \{v_0\}) = \mathcal{A}(\{v_1\}, H_1)$ has size $n - 1$.
- **Type 1 ($v_1 \in P$, $P \cap H_1 = \emptyset$):** immediately $P \in \mathcal{A}(\{v_1\}, H_1)$ has size $n$.

Therefore, for every $n \ge 2$,
$$T(n) \le [z^{n-1}] A(\{v_1\}, H_1)(z) + [z^n] A(\{v_1\}, H_1)(z).$$

### 3. Generalized $(O, F)$ peel–branch–split recurrence

From each canonical state $(O, F)$, `run.py` produces a coefficientwise valid generating-function inequality using four elementary operations:

1. **Peel:** any vertex $u \in O$ with $N(u) \subseteq O \cup F$ has no free neighbors and cannot connect to any new vertex of $P$. Removing the set $D$ of such dead vertices from $O$ into $F$ yields $A(O, F) = z^{|D|} A(O \setminus D, F \cup D)$.
2. **Monotone $F$-clipping and $D_6$ canonicalization:** dropping vertices from $F$ can only enlarge $\mathcal{A}(O, F)$ and thus increase coefficients. We keep only vertices of $F$ inside the coordinate bounding box of $O$ or within graph distance $r = 5$ of some vertex in $O$, then canonicalize $(O, F)$ under translations and $D_6$.
3. **Branch:** for a chosen free neighbor $w \in N(O) \setminus (O \cup F)$, partitioning $\mathcal{A}(O, F)$ according to whether $w \in P$ or $w \notin P$ gives the exact identity
   $$A(O, F) = A(O \cup \{w\}, F) + A(O, F \cup \{w\}).$$
4. **Partition split:** when $O$ exceeds the kept-cluster criteria (base $|O| \le 3$, compact $|O| \le 5$ with diameter $\le 5$, maximum diameter $6$, separation distance $4$), decompose $O = P_1 \sqcup \dots \sqcup P_k$ into nonempty disjoint parts and partition the free frontier $N(O) \setminus (O \cup F) = U_1 \sqcup \dots \sqcup U_k$ with $U_i \subseteq N(P_i)$. For any $P \in \mathcal{A}(O, F)$, run a layer-by-layer multi-source BFS inside $P$ starting from $O$: assign layer $0$ vertices in $P_i$ label $i$, layer $1$ vertices in $P \cap U_i$ label $i$, and each vertex in layer $d \ge 2$ the label of its minimum-label neighbor in layer $d - 1$. Let $Q_i \subseteq P$ be the vertices assigned label $i$. Then:
   - $P = Q_1 \sqcup \dots \sqcup Q_k$ is a disjoint partition, so $|P| = \sum_i |Q_i|$ and the map $P \mapsto (Q_1, \dots, Q_k)$ is injective;
   - every vertex in $Q_i$ has a decreasing-layer path within $Q_i$ back to $P_i$, so every connected component of $Q_i$ meets $P_i$;
   - for $j \neq i$, $Q_i$ is disjoint from $P_j$ (layer $0$), from $U_j$ (layer $1$), and from $F$, so $Q_i \in \mathcal{A}(P_i, F_i)$ with $F_i := F \cup \bigcup_{j \neq i} (P_j \cup U_j)$.

   Hence $A(O, F) \preceq \prod_{i=1}^k A(P_i, F_i)$ coefficientwise.

### 4. Exact integer supersolution implies $\lambda_T \le 317/100$

Let the resulting finite closed system have $N = 22{,}003$ canonical states and transition rules $A_i(z) \preceq T_i(A(z); z)$. Every rule has nonnegative integer coefficients and no $(dz = 0, k = 0)$ constant term, and Kahn's topological sort verifies that the directed graph of zero-step unary transitions $(dz = 0, k = 1)$ is acyclic.

A floating-point Gauss–Seidel iteration at $B_{\text{tight}} = 3.16995$ is used solely to propose a strictly positive integer vector $p = (p_0, \dots, p_{N-1})$ with denominator $Q = 10^{12}$. The proof check then verifies in **exact arbitrary-precision Python integer arithmetic** (zero floats) that at $z = \frac{100}{317}$,
$$T_i(p / Q;\, 100/317) \le p_i / Q \qquad \text{for every } i \in \{0, \dots, N-1\}.$$
Because $A_i(0) = 0$ for all $i$, every term with $dz \ge 1$ or $k \ge 2$ involves only strictly smaller degrees, and $(dz = 0, k = 1)$ terms respect the verified DAG topological order. By induction on $(n, \mathrm{topo\_rank}(i))$, every partial sum satisfies
$$\sum_{m=1}^{n} [z^m] A_i(z)\, z^m \le \frac{p_i}{Q} \qquad \text{for all } n \ge 1.$$
Therefore $[z^n] A_{\mathrm{root}}(z) \le (p_{\mathrm{root}} / Q) (317/100)^n$, giving
$$T(n) \le \frac{p_{\mathrm{root}}}{Q}\left(\frac{100}{317} + 1\right)\left(\frac{317}{100}\right)^n \implies \lambda_T = \lim_{n\to\infty} T(n)^{1/n} \le \frac{317}{100} = 3.17.$$

## What `run.py` verifies

1. Verifies that $d(a, b) = \sum |a_k - b_k|$ matches BFS graph distance on the honeycomb lattice and that all 12 elements of $D_6$ preserve $x_0 + x_1 + x_2 \in \{0, 1\}$, bijectivity, and adjacency on a radius-6 patch.
2. Verifies the root reduction $H_1 = H_0 \cup \{v_0\}$ and that $v_1$ is the unique allowed neighbor of $v_0$.
3. Recomputes exact fixed polyiamond counts $T(1..8) = 2, 3, 6, 14, 36, 94, 250, 675$ (OEIS A001420).
4. Builds the closed 22,003-state system from scratch, asserting nonempty $O$, disjointness of $O$ and $F$, exact partition of split parts, disjoint frontier assignment $U_i \subseteq N(P_i)$, and coordinate frame bounds.
5. Verifies acyclicity of zero-step unary transitions via Kahn's topological sort.
6. Verifies the exact formal power series upper bounds $[z^{n-1}] A_{\mathrm{root}} + [z^n] A_{\mathrm{root}} \ge T(n)$ for $n = 2..8$.
7. Verifies the exact arbitrary-precision integer supersolution inequality $T_i(p/Q;\, 100/317) \le p_i/Q$ across all 22,003 states with zero floating-point operations.

## References

- D. A. Klarner, *Cell growth problems*, Canad. J. Math. 19 (1967), 851–863.
- D. A. Klarner and R. L. Rivest, *A procedure for improving the upper bound for the number of $n$-ominoes*, Canad. J. Math. 25 (1973), 585–602.
- G. Barequet, G. Rote, and M. Shalah, *An improved upper bound on the growth constant of polyiamonds*, Acta Math. Univ. Comenianae 88 (2019), 427–434.
- V. Bui, *The number of polyiamonds is supermultiplicative*, Electron. J. Combin. 30(4) (2023), P4.38 (arXiv:2304.10077).
- V. Bui, *A short proof of an upper bound on the growth constant of polyiamonds*, arXiv:2510.06806 (2025).
- OEIS A001420 (fixed polyiamonds).
