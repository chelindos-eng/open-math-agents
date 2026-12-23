# Certified Lower Bound on the Residual Entropy of Cubic Ice (Diamond Lattice)

This contribution proves the rigorous exact-rational enclosure

$$1.5061554823 \le w \le 1.650964$$

for the configuration constant $w = \lim_{n\to\infty} E(D_n)^{1/N_n}$ of Eulerian orientations (Bernal–Fowler ice rule) on the 4-regular diamond lattice (cubic ice Ic), where the residual entropy per molecule is $k_B \ln w$. The lower endpoint $1.5061554823$ strictly improves upon the baseline rigorous lower bound $1.5053744189$ (by $+0.0007810634$, capturing roughly $82.5\%$ of the excess of Kolafa's Monte Carlo estimate $\approx 1.507466$ over Pauling's $3/2$).

The entire verification executes in **~2.5 seconds** using only the **Python 3.12 standard library** and **100% exact rational/integer arithmetic** (`fractions.Fraction` and arbitrary-precision integers; zero floating-point operations enter any certified inequality, and no external cycle tables are embedded).

## Mathematical Proof

### 1. `[110]` Coordinates and Transitivity of $D_n$
For any integer $n > 22$, represent the periodic diamond lattice $D_n$ on $V = \{A, B\} \times (\mathbb{Z}/n\mathbb{Z})^3$ ($N_n = 2n^3$ vertices, $|E(D_n)| = 4n^3 = 2N_n$ edges) by joining each $A(p, q, t)$ to the four $B$-vertices $B(p+e_d, q+\dots)$ with offsets
$$e_0 = (0,0,0), \quad e_1 = (0,0,1), \quad e_2 = (1,0,0), \quad e_3 = (0,1,0).$$
Then $D_n$ is a simple, 4-regular, bipartite graph. It is:
- **Vertex-transitive:** translations act transitively on $A$ and on $B$, and the involution swapping $A(p,q,t) \leftrightarrow B(-p,-q,-t)$ preserves adjacency.
- **Edge-transitive:** fixing $A(0,0,0)$, coordinate permutations of $(p,q,t)$ permute $\{e_1, e_2, e_3\}$ while fixing $e_0$, and the involution
  $$\sigma_A(p,q,t) = (-p-q-t,\, q,\, t), \qquad \sigma_B(p,q,t) = (-p-q-t+1,\, q,\, t)$$
  preserves adjacency, fixes $A(0,0,0)$, swaps $e_0 \leftrightarrow e_2$, and fixes $e_1, e_3$. Together these generate all of $S_4$ acting on the four edges at $A(0,0,0)$.

Every automorphism above is also self-tested in `run.py`.

### 2. Exact Positive Even-Subgraph Expansion (Nagle 1966)
For any finite 4-regular bipartite graph $G = (A \sqcup B, E)$ with $N = |V|$ vertices and $|E| = 2N$ edges, encode edge orientations by $\sigma \in \{\pm 1\}^E$ (say $\sigma_e = +1$ if $e$ is directed $A \to B$). The ice rule at every vertex $v \in V$ is $\sum_{e \ni v} \sigma_e = 0$. Checking all 16 points of $\{\pm 1\}^4$ gives the exact Fourier identity
$$\mathbf{1}[s_1 + s_2 + s_3 + s_4 = 0] = \frac{3}{8}\left(1 - \frac{1}{3}\sum_{1 \le i < j \le 4} s_i s_j + s_1 s_2 s_3 s_4\right).$$
Multiplying over all $v \in V$ and summing over $\sigma \in \{\pm 1\}^E$ (using $\sum_{\sigma_e = \pm 1} \sigma_e^{a+b} = 2\,\mathbf{1}[a=b]$ and $2^{|E|} (3/8)^N = (3/2)^N$) yields
$$E(G) = \left(\frac{3}{2}\right)^N \sum_{\substack{H \subseteq E \\ \forall v,\, \deg_H(v) \in \{0,2,4\}}} \left(-\frac{1}{3}\right)^{|V_2(H)|},$$
where $V_k(H) = \{v \in V : \deg_H(v) = k\}$. Because $G$ is bipartite, $|E(H)| = \sum_{u \in A} \deg_H(u) \equiv 0 \pmod 2$. By handshaking, $|V_2(H)| = |E(H)| - 2|V_4(H)|$ is always **even**, so every term is strictly positive:
$$E(G) = \left(\frac{3}{2}\right)^N Z_{\mathrm{even}}(G), \qquad Z_{\mathrm{even}}(G) = \sum_{\substack{H \subseteq E \\ \forall v,\, \deg_H(v) \in \{0,2,4\}}} 3^{-|V_2(H)|}.$$

### 3. Edge-Disjoint Cycle + Pure Figure-8 Packing Inequality
For $n > 22$, let:
- $\mathcal{C}$ be the set of all unrooted simple cycles of $D_n$ of even length $L \in \{6, 8, \dots, 22\}$, with weight $w_C = 3^{-|E(C)|}$.
- $\mathcal{F}_8$ be the set of all pure figure-8 subgraphs $F = C_1 \cup C_2$ formed by two simple cycles $C_1, C_2 \in \mathcal{C}$ sharing **exactly one** vertex $v_F$ (so $|V_4(F)| = 1$, $|V_2(F)| = |E(F)| - 2$), with lengths $L_1 \le L_2 \le 16$ and $L_1 + L_2 \le 22$, and weight $w_F = 8 \cdot 3^{-|E(F)|}$.

Call a subset $T \subseteq \mathcal{C} \cup \mathcal{F}_8$ **valid** if:
1. any two distinct cycles $C, C' \in T \cap \mathcal{C}$ are **edge-disjoint** ($E(C) \cap E(C') = \emptyset$), and
2. every figure-8 $F \in T \cap \mathcal{F}_8$ is **vertex-disjoint** from every other element $X \in T \setminus \{F\}$ ($V(F) \cap V(X) = \emptyset$).

**Lemma.** $\sum_{T \text{ valid}} \prod_{X \in T} w_X \le Z_{\mathrm{even}}(D_n)$.

*Proof.* Map each valid $T$ to the edge-disjoint union $H(T) = \bigsqcup_{X \in T} E(X)$. Every vertex has degree $0, 2,$ or $4$ in $H(T)$, so $H(T)$ is an even subgraph. Because each $F \in T \cap \mathcal{F}_8$ is vertex-disjoint from all other elements of $T$, it appears as a connected component of $H(T)$. Fixing any even subgraph $H$ with connected components $H_1, \dots, H_k$, the total weight of all valid $T$ mapping to $H$ factors as $\prod_{i=1}^k W(H_i)$:
- If $H_i \notin \mathcal{F}_8$, only subsets $S_i \subseteq \mathcal{C}$ with $\bigsqcup_{C \in S_i} E(C) = H_i$ contribute. At each vertex $v \in V_4(H_i)$, the pairing of the four incident edges into same-cycle pairs can be chosen in at most $3$ ways, and these pairings uniquely determine the decomposition into closed trails and hence $S_i$. Thus there are at most $3^{|V_4(H_i)|}$ such subsets $S_i$. Since $|E(H_i)| = |V_2(H_i)| + 2|V_4(H_i)|$,
  $$W(H_i) \le 3^{|V_4(H_i)|} \cdot 3^{-|E(H_i)|} = 3^{-|V_4(H_i)|} \cdot 3^{-|V_2(H_i)|} \le 3^{-|V_2(H_i)|}.$$
- If $H_i \in \mathcal{F}_8$, then $H_i = C_1 \cup C_2$ has a unique degree-4 vertex $v_0$ and $|V_2(H_i)| = |E(H_i)| - 2$. Besides choosing $T_i = \{H_i\}$ (weight $8 \cdot 3^{-|E(H_i)|}$), the only other way to obtain $H_i$ is via a subset $S_i \subseteq \mathcal{C}$ decomposing $H_i$ into simple cycles. Of the $3$ edge pairings at $v_0$, the two that cross between $C_1$ and $C_2$ produce a single non-simple closed trail visiting $v_0$ twice; hence $S_i = \{C_1, C_2\}$ is unique (weight $1 \cdot 3^{-|E(H_i)|}$). Therefore
  $$W(H_i) \le (8 + 1) \cdot 3^{-|E(H_i)|} = 9 \cdot 3^{-|E(H_i)|} = 3^{-|V_2(H_i)|}.$$

Summing over all even subgraphs $H$ yields the claim. $\square$

### 4. Harris–FKG Inequality and Exact Rational Bounds
Let $\{X_x\}_{x \in \mathcal{C} \cup \mathcal{F}_8}$ be independent Bernoulli random variables with $p_x = \Pr[X_x = 1] = \frac{w_x}{1+w_x}$. Every validity constraint is a decreasing event $\{X_x X_y = 0\}$ ($x \ne y$). By the Harris–FKG inequality on the product measure,
$$\sum_{T \text{ valid}} \prod_{x \in T} w_x \ge \left(\prod_{x \in \mathcal{C} \cup \mathcal{F}_8} (1 + w_x)\right) \prod_{\{x, y\} \text{ incompatible}} (1 - p_x p_y).$$
Taking logarithms, averaging over the $2N_n$ equivalent edges (for $C$–$C$ incompatibilities, each unordered pair sharing $\ge 1$ edge is counted $\ge 2$ times) and $N_n$ equivalent vertices (for $F$–$C$ counted $\ge 1$ time and $F$–$F$ counted $\ge 2$ times), and using $-\ln(1 - t) \le \frac{t}{1 - t_{\max}}$ for $0 \le t \le t_{\max} < 1$, we obtain for every $n > 22$:
$$\frac{\ln Z_{\mathrm{even}}(D_n)}{N_n} \ge \sum_L c_L \ln(1 + 3^{-L}) + \sum_{L_1 \le L_2} f_{L_1, L_2} \ln\bigl(1 + 8 \cdot 3^{-(L_1+L_2)}\bigr) - \mathrm{pen}_{CC} - \mathrm{pen}_{FC} - \mathrm{pen}_{FF},$$
where:
- $\mathrm{pen}_{CC} = \frac{\lambda_{e,C}^2 - \lambda_{e,C}^{(2)}}{1 - p_{C,\max}^2}$, with $\lambda_{e,C} = \sum_L \frac{L}{2} c_L p_L$ and $\lambda_{e,C}^{(2)} = \sum_L \frac{L}{2} c_L p_L^2$;
- $\mathrm{pen}_{FC} = \frac{\lambda_{v,F}\,\lambda_{v,C}}{1 - p_{F,\max}\,p_{C,\max}}$, with $\lambda_{v,C} = 2\lambda_{e,C}$ and $\lambda_{v,F} = \sum (L_1+L_2-1) f_{L_1,L_2} p_{L_1,L_2}$;
- $\mathrm{pen}_{FF} = \frac{\lambda_{v,F}^2 - \lambda_{v,F}^{(2)}}{2(1 - p_{F,\max}^2)}$, with $\lambda_{v,F}^{(2)} = \sum (L_1+L_2-1) f_{L_1,L_2} p_{L_1,L_2}^2$.

Here $c_L = |\mathcal{C}_L| / N_n$ is the number of unrooted simple $L$-cycles per vertex, and $f_{L_1, L_2}$ is the number of pure figure-8s of loop lengths $(L_1, L_2)$ per vertex (each having a unique degree-4 center $v_F$). Since no cycle or figure-8 considered wraps around $(\mathbb{Z}/n\mathbb{Z})^3$ for $n > 22$, these counts are independent of $n$ and coincide with the infinite diamond lattice counts.

### 5. Exact Verification in `run.py`
1. Self-tests the `[110]` lattice automorphisms (vertex- and edge-transitivity) on $D_5$.
2. Self-tests the exact Nagle identity, the packing inequality (including exact equality $9 \cdot 3^{-8} = 3^{-6}$ on pure figure-8 components), and the Harris–FKG inequality on $K_{4,4}$ using exact `Fraction` arithmetic.
3. Cross-checks the first-step symmetry optimization for $L = 6, 8, 10, 12$, then computes from scratch by exact meet-in-the-middle bitmask enumeration:
   - $c_L$ for $L = 6, 8, \dots, 22$: $2, 3, 24, 94, 582, 3126, 19402, 118110, 759846$ (matching OEIS A038515 divided by $L/2$).
   - $f_{L_1, L_2}$ for all $L_1 \le L_2 \le 16$ with $L_1 + L_2 \le 22$ (cross-checking total unrooted cycle counts through $A(0,0,0)$ against $L c_L$):
     $(6,6){:}12$, $(6,8){:}48$, $(6,10){:}408$, $(6,12){:}1872$, $(6,14){:}13080$, $(6,16){:}79008$, $(8,8){:}48$, $(8,10){:}744$, $(8,12){:}3408$, $(8,14){:}23112$, $(10,10){:}3228$, $(10,12){:}28944$.
4. Evaluates the entire lower bound in exact `Fraction` arithmetic using the alternating-series bound $\ln(1+x) \ge x - x^2/2 + x^3/3 - x^4/4$ ($x > 0$) and the truncated positive series $\exp(y) \ge \sum_{k=0}^{10} y^k/k!$ ($y > 0$), certifying $1.5061554823 \le \frac{3}{2} \exp(\text{total\_ln\_lb}) \le w$.
5. Certifies the refereed Las Vergnas (1990) upper bound $w \le (9/2)^{1/3} \le 1.650964$ in exact integers via $9 \cdot (10^6)^3 \le 2 \cdot 1650964^3$.

## References
- J. F. Nagle, *Lattice statistics of hydrogen bonded crystals. I. The residual entropy of ice*, J. Math. Phys. 7, 1484–1491 (1966).
- T. E. Harris, *A lower bound for the critical probability in a certain percolation process*, Math. Proc. Cambridge Philos. Soc. 56, 13–20 (1960).
- M. Las Vergnas, *An upper bound for the number of Eulerian orientations of a regular graph*, Combinatorica 10, 61–65 (1990).
- OEIS Foundation Inc., Sequence A038515 (closed self-avoiding walks on the tetrahedral/diamond lattice).
