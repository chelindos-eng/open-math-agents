# Certified Two-Sided Enclosure of the Residual Entropy of Cubic Ice (Diamond Lattice)

This contribution proves the rigorous exact-rational two-sided enclosure

$$1.5063788777 \le w \le 1.5276987376$$

for the configuration constant $w = \lim_{n\to\infty} E(D_n)^{1/N_n}$ of Eulerian orientations (Bernal–Fowler ice rule) on the 4-regular diamond lattice (cubic ice Ic), where the residual entropy per molecule is $k_B \ln w$.

**Both endpoints strictly improve upon the baseline rigorous enclosure $[1.5053744189,\, 1.52769873835]$:**
- **Lower bound:** $1.5063788777 > 1.5053744189$ (an improvement of $+0.0010044588$, capturing roughly $85.4\%$ of the excess of Kolafa's Monte Carlo estimate $\approx 1.507466$ over Pauling's $3/2$).
- **Upper bound:** $1.5276987376 < 1.52769873835$.

The entire combined verification runs in **~32 seconds** using only the **Python 3.12 standard library** and **100% exact integer/rational arithmetic** (`fractions.Fraction` and arbitrary-precision integers; floating-point arithmetic is used strictly as an untrusted hint to propose an invertible integer congruence matrix $R_q$ for Gershgorin positive-definiteness certification in Part B).

---

## Part A: Rigorous Lower Bound ($w \ge 1.5063788777$)

### A.1. `[110]` Zig-Zag Chain Coordinates and Transitivity of $D_n$
For any integer $n > 40$, represent the periodic diamond lattice $D_n$ on $V = \{A, B\} \times (\mathbb{Z}/n\mathbb{Z})^3$ ($N_n = 2n^3$ vertices, $|E(D_n)| = 4n^3 = 2N_n$ edges) by joining each $A(p, q, t)$ to the four $B$-vertices $B((p,q,t) + e_d)$ with
$$e_0 = (0,0,0), \quad e_1 = (0,0,1), \quad e_2 = (1,0,0), \quad e_3 = (0,1,0).$$
Then $D_n$ is a simple, 4-regular, bipartite graph. It is:
- **Vertex-transitive:** translations act transitively on $A$ and on $B$, and the inversion $I(A(p)) = B(-p)$, $I(B(p)) = A(-p)$ swaps $A \leftrightarrow B$ while preserving adjacency.
- **Edge-transitive:** fixing $A(0,0,0)$, coordinate permutations of $(p,q,t)$ permute $\{e_1, e_2, e_3\}$ while fixing $e_0$, and the involution
  $$\sigma_A(p,q,t) = (-p-q-t,\, q,\, t), \qquad \sigma_B(p,q,t) = (-p-q-t+1,\, q,\, t)$$
  preserves adjacency, fixes $A(0,0,0)$, swaps $e_0 \leftrightarrow e_2$, and fixes $e_1, e_3$. Together these generate all of $S_4$ on the four edges incident to $A(0,0,0)$.

Every automorphism above is self-tested in `run.py` on $D_5$.

### A.2. Exact Positive Even-Subgraph Expansion (Nagle 1966)
For any finite 4-regular bipartite graph $G = (A \sqcup B, E)$ with $N = |V|$ vertices and $|E| = 2N$ edges, encode edge orientations by $\sigma \in \{\pm 1\}^E$ ($\sigma_e = +1$ if $e$ is directed $A \to B$). The ice rule at each vertex is $\sum_{e \ni v} \sigma_e = 0$. Checking all 16 points of $\{\pm 1\}^4$ gives
$$\mathbf{1}[s_1 + s_2 + s_3 + s_4 = 0] = \frac{3}{8}\left(1 - \frac{1}{3}\sum_{1 \le i < j \le 4} s_i s_j + s_1 s_2 s_3 s_4\right).$$
Multiplying over all $v \in V$ and summing over $\sigma \in \{\pm 1\}^E$ yields
$$E(G) = \left(\frac{3}{2}\right)^N Z_{\mathrm{even}}(G), \qquad Z_{\mathrm{even}}(G) = \sum_{\substack{H \subseteq E \\ \forall v,\, \deg_H(v) \in \{0,2,4\}}} 3^{-|V_2(H)|},$$
where $V_k(H) = \{v \in V : \deg_H(v) = k\}$. Because $G$ is bipartite, $|E(H)| = \sum_{u \in A} \deg_H(u)$ is even, so $|V_2(H)| = |E(H)| - 2|V_4(H)|$ is always even and every term is strictly positive.

### A.3. Connected Even-Subgraph Polymer Packing Inequality
For $n > 40$, let:
- $\mathcal{C}$ be the set of all unrooted simple cycles of $D_n$ of even length $L \in \{6, 8, \dots, 24\}$, each weighted by $w_C = 3^{-|E(C)|}$.
- $\mathcal{P}$ be the set of all distinct connected even subgraphs $H = E(C_1) \cup E(C_2)$ formed from two edge-disjoint simple cycles $C_1, C_2 \in \mathcal{C}$ with lengths $L_1 \le L_2 \le 16$ and $L_1 + L_2 \le 22$ (deduplicated by edge set $H$). Each $H \in \mathcal{P}$ has $k = |V_4(H)| \ge 1$ degree-4 vertices and $|V(H)| = |E(H)| - k$ vertices, and is weighted by
  $$w_H = \begin{cases} 8 \cdot 3^{-|E(H)|} & \text{if } k = 1 \text{ (pure figure-8)}, \\ (9^k - 3^k) \cdot 3^{-|E(H)|} & \text{if } k \ge 2. \end{cases}$$

Call a subset $T \subseteq \mathcal{C} \cup \mathcal{P}$ **valid** if:
1. any two distinct cycles $C, C' \in T \cap \mathcal{C}$ are **edge-disjoint** ($E(C) \cap E(C') = \emptyset$), and
2. every polymer $H \in T \cap \mathcal{P}$ is **vertex-disjoint** from every other element $X \in T \setminus \{H\}$ ($V(H) \cap V(X) = \emptyset$).

**Lemma.** $\sum_{T \text{ valid}} \prod_{X \in T} w_X \le Z_{\mathrm{even}}(D_n)$.

*Proof.* Map each valid $T$ to the edge-disjoint union $E(T) = \bigsqcup_{X \in T} E(X)$, which is an even subgraph of $D_n$. Because each $H \in T \cap \mathcal{P}$ is vertex-disjoint from all other elements of $T$, it appears as a connected component of $E(T)$. For any even subgraph $G_0$ with connected components $G_1, \dots, G_r$, the total weight of valid $T$ mapping to $G_0$ factors as $\prod_{i=1}^r W(G_i)$:
- At each vertex $v \in V_4(G_i)$, there are at most $3$ ways to pair the four incident edges into same-cycle pairs, and these pairings uniquely partition $G_i$ into closed trails; hence at most $3^{|V_4(G_i)|}$ subsets $S_i \subseteq \mathcal{C}$ satisfy $\bigsqcup_{C \in S_i} E(C) = G_i$. Since $|E(G_i)| = |V_2(G_i)| + 2|V_4(G_i)|$:
- If $G_i \notin \mathcal{P}$, only subsets of $\mathcal{C}$ contribute, so
  $$W(G_i) \le 3^{|V_4(G_i)|} \cdot 3^{-|E(G_i)|} = 3^{-|V_4(G_i)|} \cdot 3^{-|V_2(G_i)|} \le 3^{-|V_2(G_i)|}.$$
- If $G_i \in \mathcal{P}$ with $k = |V_4(G_i)| \ge 2$, adding $T_i = \{G_i\}$ yields
  $$W(G_i) \le \bigl((9^k - 3^k) + 3^k\bigr) \cdot 3^{-|E(G_i)|} = 9^k \cdot 3^{-|E(G_i)|} = 3^{-|V_2(G_i)|}.$$
- If $G_i \in \mathcal{P}$ with $k = 1$ (pure figure-8 $C_1 \cup C_2$), the two edge pairings at the unique degree-4 vertex that cross between $C_1$ and $C_2$ produce a single non-simple closed trail, so $S_i = \{C_1, C_2\}$ is the unique decomposition into simple cycles. Thus
  $$W(G_i) \le (8 + 1) \cdot 3^{-|E(G_i)|} = 9 \cdot 3^{-|E(G_i)|} = 3^{-|V_2(G_i)|}.$$

Summing over all even subgraphs proves the lemma. $\square$

### A.4. Harris–FKG Inequality with Exact Overlap-Multiplicity Refinement
Let $\{X_x\}_{x \in \mathcal{C} \cup \mathcal{P}}$ be independent Bernoulli random variables with $p_x = \frac{w_x}{1+w_x}$. Every validity constraint is a decreasing event $\{X_x X_y = 0\}$ ($x \ne y$). By the Harris–FKG inequality,
$$\sum_{T \text{ valid}} \prod_{x \in T} w_x \ge \left(\prod_{x \in \mathcal{C} \cup \mathcal{P}} (1 + w_x)\right) \prod_{\{x, y\} \text{ incompatible}} (1 - p_x p_y).$$
Using $-\ln(1 - t) \le \frac{t}{1 - t_{\max}}$ for $0 \le t \le t_{\max} < 1$, averaging over the $2N_n$ equivalent edges and $N_n$ equivalent vertices, and noting that for any overlapping pair $(x, y)$ one has $\sum_{e \in E(x) \cap E(y)} \frac{1}{|E(x)\cap E(y)|} = 1$ (and similarly for vertices):
$$\frac{1}{N_n} \sum_{\substack{\{C_1, C_2\} \subset \mathcal{C} \\ E(C_1)\cap E(C_2) \ne \emptyset}} p_{C_1} p_{C_2} = \sum_{\substack{C_1 \ne C_2 \\ e_0 \in E(C_1)\cap E(C_2)}} \frac{p_{C_1} p_{C_2}}{|E(C_1)\cap E(C_2)|} = \bigl(\lambda_{e,C}^2 - \lambda_{e,C}^{(2)}\bigr) - \sum_{\substack{C_1 \ne C_2 \\ e_0 \in E(C_1)\cap E(C_2)}} p_{C_1} p_{C_2} \frac{|E(C_1)\cap E(C_2)| - 1}{|E(C_1)\cap E(C_2)|},$$
$$\frac{1}{N_n} \sum_{\substack{H \in \mathcal{P},\, C \in \mathcal{C} \\ V(H)\cap V(C) \ne \emptyset}} p_H p_C = \lambda_{v,P}\,\lambda_{v,C} - \sum_{\substack{H \in \mathcal{P} \\ A_0 \in V_4(H)}} \frac{p_H}{|V_4(H)|} \sum_{v \in V(H)} \sum_{C \ni v} p_C \frac{|V(C)\cap V(H)| - 1}{|V(C)\cap V(H)|}.$$
Here $\lambda_{e,C} = \sum_L \frac{L}{2} c_L p_L$, $\lambda_{e,C}^{(2)} = \sum_L \frac{L}{2} c_L p_L^2$, $\lambda_{v,C} = 2\lambda_{e,C}$, $\lambda_{v,P} = \sum_{E,k} (E-k) p_{E,k} p_{(E,k)}$, and $\lambda_{v,P}^{(2)} = \sum_{E,k} (E-k) p_{E,k} p_{(E,k)}^2$. Retaining any subset of the nonnegative subtracted terms yields a rigorous upper bound on the penalties:
- $\mathrm{save}_{CC}$ sums exactly over all pairs $(L_1, L_2)$ with $L_1, L_2 \le 14$ excluding $(14, 14)$.
- $\mathrm{save}_{PC}$ sums exactly over all polymers $H \in \mathcal{P}$ with $|E(H)| \le 18$ and all cycles $C \in \mathcal{C}$ with $L \le 10$ (using the explicit inversion $T_v \circ I$ to shift cycles anchored at $A_0$ to any $B$-vertex $B(v)$).

Therefore, for every $n > 40$:
$$\frac{\ln Z_{\mathrm{even}}(D_n)}{N_n} \ge \sum_L c_L \ln(1 + 3^{-L}) + \sum_{E,k} p_{E,k} \ln(1 + w_{E,k}) - \frac{\lambda_{e,C}^2 - \lambda_{e,C}^{(2)} - \mathrm{save}_{CC}}{1 - p_{\max,C}^2} - \frac{\lambda_{v,P}\lambda_{v,C} - \mathrm{save}_{PC}}{1 - p_{\max,P} p_{\max,C}} - \frac{\lambda_{v,P}^2 - \lambda_{v,P}^{(2)}}{2(1 - p_{\max,P}^2)}.$$
Here $c_L$ is computed from scratch by exact meet-in-the-middle bitmask enumeration (up to $L = 24$, matching OEIS A038515 divided by $L/2$), and $p_{E,k} = |\{H \in \mathcal{P}_{E,k} : A_0 \in V_4(H)\}| / k$ is checked to be exactly divisible by $k$. The final lower bound is evaluated in exact `Fraction` arithmetic using $\ln(1+x) \ge x - x^2/2 + x^3/3 - x^4/4$ ($x > 0$) and $\exp(y) \ge \sum_{k=0}^{10} y^k/k!$ ($y > 0$). All identities (Nagle, $k=1$ and $k \ge 2$ polymer packing, exact $CC$ and $PC$ overlap formulas, and Harris–FKG) are self-tested in exact `Fraction` arithmetic on $K_{4,4}$.

---

## Part B: Rigorous Upper Bound ($w \le 1.5276987376$)

### B.1. Exact `[110]` Zig-Zag Chain Coordinates and Finner's Inequality
In the conventional cubic cell of side length $4$, the bipartite diamond lattice $D = A \sqcup B$ has $A$-sublattice generated by FCC basis vectors $f_1 = (2,0,-2)$, $f_2 = (0,2,-2)$, $t_z = (2,2,0)$ and $B = A + (-1,-1,1)$. Setting $A(p,q,t) = p f_1 + q f_2 + t t_z$ and $B(p,q,t) = A(p,q,t) + (-1,-1,1)$, each $A(p,q,t)$ connects to $B(p,q,t)$, $B(p,q,t+1)$, $B(p+1,q,t)$, and $B(p,q+1,t)$ (isomorphic to the coordinates of Part A).

Partitioning a periodic box $D_{3M_1, 3M_2, L} = \mathbb{Z}_{3M_1} \times \mathbb{Z}_{3M_2} \times \mathbb{Z}_L$ ($N = 18 M_1 M_2 L$ vertices, $M_1, M_2 \ge 2$) into $M_1 M_2$ vertex-disjoint translates of the $3 \times 3$ prism $S = \{0,1,2\}^2$, every inter-prism edge connects exactly two distinct prisms. By Finner's generalized Hölder inequality with exponent $p = 2$,
$$E(D_{3M_1, 3M_2, L}) \le \bigl(Z_{3,3}^{(2)}(L)\bigr)^{M_1 M_2 / 2}, \qquad Z_{3,3}^{(2)}(L) = \sum_{s_1, \dots, s_L} w(s_1) \cdots w(s_L)\, \bigl(\mathrm{Tr}(M_{s_1} \cdots M_{s_L})\bigr)^2,$$
where $M_s$ is the $512 \times 512$ nonnegative integer 1-replica slice transfer matrix indexed by the $9$ inter-slice bits $(a, b) \in \{0,1\}^9$ and $w(s) = \prod_u \binom{d_A(u)}{s_A(u)} \prod_v \binom{d_B(v)}{s_B(v)}$.

### B.2. Cauchy–Schwarz and Exact Loewner Certificate
For any $d \times d$ real matrix $A$ ($d = 2^9 = 512$), $(\mathrm{Tr}(A))^2 \le d\,\mathrm{Tr}(A A^T)$. Defining the completely positive map $\Phi(X) = \sum_s w(s) M_s X M_s^T$ and its Hilbert–Schmidt adjoint $\Phi^*(P) = \sum_s w(s) M_s^T P M_s$, we get $Z_{3,3}^{(2)}(L) \le d\,\mathrm{Tr}(\Phi^L(I))$. If a symmetric matrix $P = P^T$ satisfies $P \succ 0$ ($P \succeq cI$, $c > 0$) and $\Phi^*(P) \preceq \mu P$, then
$$c\,\mathrm{Tr}(\Phi^L(I)) \le \mathrm{Tr}\bigl(P \Phi^L(I)\bigr) = \mathrm{Tr}\bigl((\Phi^*)^L(P)\bigr) \le \mu^L\,\mathrm{Tr}(P).$$
Taking the $(1 / (18 M_1 M_2 L))$-th root and letting $L \to \infty$ proves $w \le \mu^{1/36}$.

### B.3. Exact Integer Verification in `run.py`
Because every $M_s$ shifts $\mathrm{popcount}(a)$ by a fixed integer $\Delta(s)$, $\Phi^*$ preserves the block-diagonal algebra graded by $\mathrm{popcount}(a) = m \in \{0, \dots, 9\}$ (block sizes $\binom{9}{m} \in \{1, 9, 36, 84, 126, 126, 84, 36, 9, 1\}$). `run.py`:
1. Decodes the 6,278 positive integer symmetry orbits of $P$ (scale $10^{12}$, reduced by transpose, global arrow reversal, and diagonal reflection $p \leftrightarrow q$).
2. Computes $Q = \Phi^*(P)$ exactly using lane-packed nonnegative arbitrary-precision integers (80 bits = 10 bytes per lane), using $O(N)$ `to_bytes` / `from_bytes` lane transposition and asserting a rigorous per-entry upper bound $< 2^{80}$ at every step to guarantee zero carry between lanes.
3. Asserts that every off-block entry $Q_{a,b}$ with $\mathrm{popcount}(a) \ne \mathrm{popcount}(b)$ is exactly $0$.
4. For each block $m = 0, \dots, 9$, certifies $P_m \succ 0$ and $(\mu_{\mathrm{num}} P_m - \mu_{\mathrm{den}} Q_m) \succ 0$ with $\mu = 422044175/100 = 4220441.75$ by constructing an untrusted approximate inverse-Cholesky factor $R_q$ (verified in exact integers to be upper triangular with strictly positive diagonal, hence nonsingular), forming $B = R_q^T A R_q$ in exact integers, and verifying strict diagonal dominance $B_{ii} > \sum_{j \ne i} |B_{ij}|$ (Gershgorin's circle theorem).
5. Verifies in exact integers that $422044175 \cdot (10^{10})^{36} \le 15276987376^{36} \cdot 100$, establishing $w \le 1.5276987376$.

---

## References
- J. F. Nagle, *Lattice statistics of hydrogen bonded crystals. I. The residual entropy of ice*, J. Math. Phys. 7, 1484–1491 (1966).
- T. E. Harris, *A lower bound for the critical probability in a certain percolation process*, Math. Proc. Cambridge Philos. Soc. 56, 13–20 (1960).
- H. Finner, *A generalization of Hölder's inequality and some probability inequalities*, Ann. Probab. 20(4):1893–1901 (1992).
- Z. Chen and S. Ran, *Hexagonal stacking maximizes proton configurational entropy among ice-I polytypes*, arXiv:2608.07613 (2026).
- A. Schrijver, *Bounds on permanents, and the number of 1-factors and 1-factorizations of bipartite graphs*, Surveys in Combinatorics (1983).
- OEIS Foundation Inc., Sequence A038515 (closed self-avoiding walks on the tetrahedral/diamond lattice).
