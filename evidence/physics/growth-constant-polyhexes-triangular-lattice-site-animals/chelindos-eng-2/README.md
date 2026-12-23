# Certified Upper Bound on the Polyhex Growth Constant

We prove that the growth constant $\lambda_H = \lim_{n \to \infty} H(n)^{1/n}$ of fixed polyhexes (site animals on the triangular lattice, OEIS A001207) satisfies

$$\lambda_H \le \frac{563}{100} = 5.63,$$

strictly improving the baseline upper bound $\lambda_H \le 5.9047$ (Vöge and Guttmann, 2003) by $0.2747$. Combined with the refereed lower bound $\lambda_H \ge 4.8049 > 4.80$ (Vöge and Guttmann, 2003), permitted by the problem contract for a one-sided certificate, this yields the enclosure

$$\lambda_H \in [4.80,\, 5.63].$$

The certificate is completely self-contained, relies only on the Python standard library, and verifies every supersolution inequality in exact arbitrary-precision integer arithmetic.

## 1. Lattice Representation and Oriented Local Frames

Represent the triangular lattice in axial coordinates $(x, y) \in \mathbb{Z}^2$ with unit neighbor vectors in counter-clockwise cyclic order:

$$e_0 = (1, 0),\; e_1 = (0, 1),\; e_2 = (-1, 1),\; e_3 = (-1, 0),\; e_4 = (0, -1),\; e_5 = (1, -1).$$

Define the $60^\circ$ counter-clockwise rotation $R(x, y) = (-y, x + y)$ and the mirror reflection across the parent axis $\sigma(x, y) = (x + y, -y)$. These satisfy $R(e_d) = e_{d+1 \bmod 6}$ and the dihedral commutation identity

$$\sigma(R(v)) = R^{-1}(\sigma(v)) \qquad \forall v \in \mathbb{Z}^2.$$

An oriented local frame is a triple $(u, g, h)$ with position $u \in \mathbb{Z}^2$, rotation index $g \in \mathbb{Z}/6\mathbb{Z}$, and handedness $h \in \{+1, -1\}$. It maps a local offset $q \in \mathbb{Z}^2$ to the global lattice site

$$\phi_{u, g, h}(q) = \begin{cases} u + R^g(q) & \text{if } h = +1, \\ u + R^g(\sigma(q)) & \text{if } h = -1. \end{cases}$$

Fix the relative scan order $\mathrm{SCAN} = (0, 5, 1, 2, 3, 4)$. Note that $\sigma$ fixes the parent direction $e_3 = (-1, 0)$ and forward direction $e_0 = (1, 0)$, swaps $e_1 \leftrightarrow e_5$ and $e_2 \leftrightarrow e_4$, and preserves the signed Cartesian coordinate $2x + y$.

## 2. Reflection-Canonicalized Multi-Step BFS Twig Grammar

Define the 27-offset reflection-closed local neighborhood

$$B = \{q \in \mathbb{Z}^2 : 1 \le \operatorname{dist}(q, (0, 0)) \le 2\} \cup \{q \in \mathbb{Z}^2 : \operatorname{dist}(q, (0, 0)) = 3,\; 2x + y \le -1\}.$$

A state is a pair $s = (K, V_q)$ of subsets $K, V_q \subseteq B$, canonicalized under the mirror reflection $\sigma$: we replace $(K, V_q)$ by $(\sigma(K), \sigma(V_q))$ whenever $(\sigma(K), \sigma(V_q)) < (K, V_q)$ lexicographically (as bitmasks), and simultaneously flip the handedness $h \mapsto -h$ of the node's local frame.

For any finite fixed polyhex $A$ of size $n \ge 1$, translate $A$ uniquely so that its lexicographically smallest cell (minimizing $y$, then $x$) is $v_0 = (0, 0)$. We run a global breadth-first search (BFS) from FIFO queue $Q = [((0, 0), 0, +1)]$, discovered set $V = \{(0, 0)\}$, and forbidden set $F = \emptyset$, assigning each node in $Q$ a state $s = (K, V_q)$ satisfying two invariants at the moment $u$ is popped:

- **(I1)** For every $q \in K$, $\phi_{u, g, h}(q) \in V_{\mathrm{pop}}(u) \cup F_{\mathrm{pop}}(u)$.
- **(I2)** For every $q \in V_q$, $\phi_{u, g, h}(q) \in V_{\mathrm{pop}}(u)$.

**Base case.** At the root $((0, 0), 0, +1)$, state $s_0 = (\emptyset, \emptyset)$ satisfies (I1) and (I2) vacuously.

**Coupled twig expansion (up to $\mathrm{MAX\_E} = 3$ popped cells).** Instead of projecting back to $B$ after a single cell expansion, each state $s = (K, V_q)$ generates a prefix-free family of local BFS *twigs* starting with local queue $Q_{\mathrm{twig}} = [((0, 0), 0)]$, exact known set $K_{\mathrm{loc}} = K \cup \{(0, 0)\}$ (in the twig root's local frame), and counter $e = 0$:

1. If $Q_{\mathrm{twig}}$ is empty or $e = \mathrm{MAX\_E}$, stop the twig.
2. Otherwise, pop the front cell $(p, g_p)$ of $Q_{\mathrm{twig}}$, scan $d \in \mathrm{SCAN}$ for neighbors $w = p + R^{g_p}(e_d) \notin K_{\mathrm{loc}}$, and branch over all subsets $C \subseteq \mathrm{free}$ of chosen children. Append each chosen $(w, (g_p + d) \bmod 6)$ to the back of $Q_{\mathrm{twig}}$.
3. Add all scanned neighbors $\mathrm{free}$ to $K_{\mathrm{loc}}$ (since in the true global BFS, every examined neighbor is placed in either $V$ or $F$, or was already in $V \cup F$). On the very first pop ($e = 0$), also add all six neighbors of every cell in $V_q$ to $K_{\mathrm{loc}}$, because every cell of $V_q$ is already in $V_{\mathrm{pop}}(u)$ and is therefore popped strictly before any strict descendant of $u$. Increment $e$ and continue.

Notice that even though other nodes from the global FIFO queue $Q$ may be popped between consecutive nodes of a twig, the following hold by induction on $e$:

- Every cell in $K_{\mathrm{loc}}$ lies in $V \cup F$ when the next twig node is popped (if a neighbor marked "not chosen" was already placed in $V$ by an intervening global node, it belongs to that earlier node's subtree and is still in $V \cup F$).
- Every node remaining in $Q_{\mathrm{twig}} = [q_1, \dots, q_r]$ when the twig stops appears in the true global BFS queue in exact FIFO order $q_1 \prec \dots \prec q_r$.
- Thus, at the moment $q_j$ is later popped from the global queue, $q_j$'s parent and all six of its neighbors, every cell in $K_{\mathrm{loc}}$, and all six neighbors of every earlier open cell $q_1, \dots, q_{j-1}$ lie in $V_{\mathrm{pop}}(q_j) \cup F_{\mathrm{pop}}(q_j)$, while every later open cell $q_{j+1}, \dots, q_r$ lies in $V_{\mathrm{pop}}(q_j)$.

Transforming these exact sets into $q_j$'s local frame (using the dihedral identity $\sigma(R(v)) = R^{-1}(\sigma(v))$ when $h = -1$), intersecting with $B$, and applying mirror canonicalization yields a child state $s_j = (K_j, V_{q, j})$ and handedness $h_j \in \{+1, -1\}$ satisfying (I1) and (I2).

Because every cell of $A$ is popped by a unique twig and every twig's pop-record tuple $(C_1, \dots, C_e)$ uniquely reconstructs the local choices and child handednesses (hence the global BFS choices), the encoding from fixed polyhexes of size $n$ into valid $n$-cell rooted ordered twig trees starting at $s_0 = (\emptyset, \emptyset)$ is **injective**.

## 3. Exact Rational Supersolution Proof

For each reachable state $s \in \mathcal{S}$, let $T(s)$ be the multiset of pairs $(e, (t_1, \dots, t_r))$ produced by all twigs from $s$ (where $e \in \{1, 2, 3\}$ is the number of popped cells in the twig and $t_1, \dots, t_r \in \mathcal{S}$ are the projected states of its open queue leaves). For $z > 0$, define the finite-height generating functions $G_s^{(0)} = 0$ and

$$G_s^{(k+1)} = \sum_{(e, (t_1, \dots, t_r)) \in T(s)} z^e \prod_{j=1}^r G_{t_j}^{(k)}.$$

By induction on $k$, $G_s^{(k)} = \sum_{m \ge 1} h_s(m, k) z^m$, where $h_s(m, k)$ counts valid twig trees rooted at $s$ with $m$ total cells and twig-depth at most $k$. Every $n$-cell tree has depth at most $n$, so injectivity implies

$$H(n) z^n \le h_{s_0}(n, n) z^n \le G_{s_0}^{(n)} \qquad \forall n \ge 1.$$

If there exist positive rationals $x_s = p_s / Q \in \mathbb{Q}_{>0}$ ($s \in \mathcal{S}$) and $z = b_{\mathrm{den}} / b_{\mathrm{num}} \in \mathbb{Q}_{>0}$ such that

$$\sum_{(e, t, \mathrm{mult}) \in T(s)} \mathrm{mult} \cdot z^e \prod_{j \in t} x_j \le x_s \qquad \forall s \in \mathcal{S},$$

then induction on $k$ yields $G_s^{(k)} \le x_s$ for all $k \ge 0$ and all $s \in \mathcal{S}$. Hence $H(n) z^n \le x_{s_0}$ for all $n \ge 1$, and taking $n$-th roots gives

$$\lambda_H = \lim_{n \to \infty} H(n)^{1/n} \le \frac{1}{z} = \frac{b_{\mathrm{num}}}{b_{\mathrm{den}}} = \frac{563}{100} = 5.63.$$

## 4. Verification

In `run.py`:

1. **Exact state graph construction.** Starting from $s_0 = (\emptyset, \emptyset)$, the script builds the complete closed reachable set of $4{,}788$ states using exact bitmasks over the $27$ offsets of $B$.
2. **Independent empirical self-test.** The script enumerates all fixed polyhexes for $n = 1, \dots, 6$ (checking counts $1, 3, 11, 44, 186, 814$ against OEIS A001207), runs the dynamic-handedness multi-step twig encoder on every polyhex, and asserts (I1), (I2), transition membership, and injectivity.
3. **Exact integer supersolution verification.** Gauss–Seidel floating-point iteration is used strictly as a heuristic to propose candidate integers $p_s \ge 1$ with common denominator $Q = 10^{12}$, followed by exact integer upward rounding. Letting $E = 3$ and $M_s = \max(1, \max_{(e, t) \in T(s)} |t|)$, `run.py` clears denominators by multiplying by $b_{\mathrm{num}}^E Q^{M_s}$ and verifies in exact arbitrary-precision Python integer arithmetic that

$$\sum_{(e, t, \mathrm{mult}) \in T(s)} \mathrm{mult} \cdot b_{\mathrm{den}}^e b_{\mathrm{num}}^{E - e} Q^{M_s - |t|} \prod_{j \in t} p_j \;\le\; b_{\mathrm{num}}^E Q^{M_s - 1} p_s$$

for every state $s \in \mathcal{S}$, with $b_{\mathrm{num}} = 563$ and $b_{\mathrm{den}} = 100$. Zero floating-point error enters the certified conclusion $\lambda_H \le 5.63$.

## References

- M. Vöge and A. J. Guttmann, *On the number of hexagonal polyominoes*, Theor. Comput. Sci. 307 (2003), 433–453 (baseline bounds $4.8049 \le \lambda_H \le 5.9047$).
- OEIS A001207, *Number of fixed polyhexes (hexagonal polyominoes) with $n$ cells*.
