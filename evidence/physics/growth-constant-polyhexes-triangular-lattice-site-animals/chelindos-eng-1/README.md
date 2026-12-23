# Certified Upper Bound on the Polyhex Growth Constant

We prove that the growth constant $\lambda_H = \lim_{n \to \infty} H(n)^{1/n}$ of fixed polyhexes (site animals on the triangular lattice, OEIS A001207) satisfies

$$\lambda_H \le \frac{5783}{1000} = 5.783,$$

strictly improving the baseline upper bound $\lambda_H \le 5.9047$ (Vöge and Guttmann, 2003) by $0.1217$. Combined with the refereed lower bound $\lambda_H \ge 4.8049 > 4.80$ (Vöge and Guttmann, 2003), permitted by the problem contract for a one-sided certificate, this yields the enclosure

$$\lambda_H \in [4.80,\, 5.783].$$

No external datasets or floating-point enclosures are relied upon: `run.py` uses only the Python standard library and verifies the entire supersolution certificate in exact integer arithmetic.

## 1. Lattice Representation and Canonical BFS Encoding

Represent the triangular lattice in axial coordinates $(x, y) \in \mathbb{Z}^2$ with unit neighbor vectors in counter-clockwise cyclic order:

$$e_0 = (1, 0),\; e_1 = (0, 1),\; e_2 = (-1, 1),\; e_3 = (-1, 0),\; e_4 = (0, -1),\; e_5 = (1, -1).$$

The $60^\circ$ counter-clockwise rotation $R(x, y) = (-y, x + y)$ satisfies $R(e_d) = e_{d+1 \bmod 6}$ for all $d$.

Given a finite fixed polyhex $A$ of size $n \ge 1$, translate $A$ uniquely so that its lexicographically smallest cell (minimizing $y$, then $x$) is $v_0 = (0, 0)$. Run the following rotation-invariant breadth-first search (BFS) with fixed relative scan order $\mathrm{SCAN} = (0, 5, 1, 2, 3, 4)$:

- Initialize FIFO queue $Q = [((0, 0), 0)]$, discovered set $V = \{(0, 0)\}$, and forbidden set $F = \emptyset$.
- While $Q$ is non-empty:
  - Pop $(u, g)$ from the front of $Q$.
  - Record the ordered tuple $C(u)$ of directions $d \in \mathrm{SCAN}$ (in scan order) for which the neighbor $w = u + R^g(e_d)$ is not yet in $V \cup F$ and satisfies $w \in A$.
  - Specifically, for each $d \in \mathrm{SCAN}$ in order, set $w = u + R^g(e_d)$. If $w \in V \cup F$, skip it. Otherwise: if $w \in A$, add $w$ to $V$, push $(w, (g + d) \bmod 6)$ onto the back of $Q$, and append $d$ to $C(u)$; if $w \notin A$, add $w$ to $F$.

Because $A$ is connected and finite, the BFS terminates with $V = A$. Moreover, the map from fixed polyhexes $A$ to the BFS-ordered tuple of child lists $(C(u))$ is **injective**: given the sequence of $C(u)$ tuples in pop order, one replays the algorithm deterministically from $((0, 0), 0)$, checking each $d \in \mathrm{SCAN}$ with $w \notin V \cup F$ and placing $w$ in $V$ (and pushing $(w, (g+d) \bmod 6)$) iff $d \in C(u)$, and in $F$ otherwise.

## 2. Finite-State BFS Grammar and Knowledge Invariant

Let $B = \{q \in \mathbb{Z}^2 : 1 \le \operatorname{dist}(q, (0, 0)) \le 2\}$ be the 18-offset ball of radius $2$ around the origin (excluding $(0, 0)$). A state is a pair $s = (K, V_q)$ of subsets $K, V_q \subseteq B$. For a node $(u, g)$ popped from $Q$, let $V_{\mathrm{pop}}(u)$ and $F_{\mathrm{pop}}(u)$ denote $V$ and $F$ immediately before $u$ is processed. We maintain two invariants:

- **(I1)** For every $q \in K$, $u + R^g(q) \in V_{\mathrm{pop}}(u) \cup F_{\mathrm{pop}}(u)$.
- **(I2)** For every $q \in V_q$, $u + R^g(q) \in V_{\mathrm{pop}}(u)$ (already discovered before $u$ is popped, so either already popped or currently sitting in $Q$).

**Base case.** At the root $((0, 0), 0)$, state $s_0 = (\emptyset, \emptyset)$ satisfies (I1) and (I2) vacuously.

**Allowed transitions.** By (I1), any $d \in \mathrm{SCAN}$ with $e_d \in K$ already satisfies $u + R^g(e_d) \in V_{\mathrm{pop}}(u) \cup F_{\mathrm{pop}}(u)$ and must be skipped. Hence $C(u) \subseteq \mathrm{free}(s) := \{d \in \mathrm{SCAN} : e_d \notin K\}$.

**Inductive step.** Suppose $(u, g)$ with state $s = (K, V_q)$ produces children $C(u) = (d_1, \dots, d_r)$ in scan order, and let $w = u + R^g(e_{d_i})$ be the $i$-th child, pushed with orientation $g_w = (g + d_i) \bmod 6$. Any offset $q$ in $u$'s local frame equals

$$T_{d_i}(q) := R^{-d_i}(q - e_{d_i})$$

in $w$'s local frame, since $w + R^{g_w}(T_{d_i}(q)) = u + R^g(e_{d_i}) + R^g(q - e_{d_i}) = u + R^g(q)$. At the moment $w$ is later popped from $Q$:

1. By monotonicity of $V \cup F$, every cell in $K$ remains in $V_{\mathrm{pop}}(w) \cup F_{\mathrm{pop}}(w)$.
2. $u$ finished examining all six of its neighbors before $w$ was popped, so $\{u + R^g(e_j) : 0 \le j < 6\} \subseteq V_{\mathrm{pop}}(w) \cup F_{\mathrm{pop}}(w)$, and all chosen children $\{u + R^g(e_{d_j}) : 1 \le j \le r\}$ lie in $V_{\mathrm{pop}}(w)$.
3. Every $q \in V_q$ satisfied $u + R^g(q) \in V_{\mathrm{pop}}(u)$. Thus $u + R^g(q)$ was either already popped before $u$ or waited in $Q$ strictly ahead of $w$ (which is pushed onto the back of $Q$ during $u$'s expansion). Therefore $u + R^g(q)$ is popped strictly before $w$, so all six of its neighbors lie in $V_{\mathrm{pop}}(w) \cup F_{\mathrm{pop}}(w)$. We include these neighbors both inside $B$ relative to $u$ and after applying $T_{d_i}$ (capturing distance-$3$ neighbors relative to $u$ that lie in $B$ relative to $w$).
4. Every earlier sibling $w_j = u + R^g(e_{d_j})$ ($j < i$) was pushed onto $Q$ strictly before $w$, hence popped strictly before $w$, so all six neighbors of $w_j$ lie in $V_{\mathrm{pop}}(w) \cup F_{\mathrm{pop}}(w)$.
5. The parent $u$ itself was popped before $w$, so $u$ and all six of its neighbors lie in $V_{\mathrm{pop}}(w) \cup F_{\mathrm{pop}}(w)$; in $w$'s frame these are $(-1, 0)$ and its six neighbors.
6. Every later sibling $w_j = u + R^g(e_{d_j})$ ($j > i$) was added to $V$ during $u$'s expansion, so $w_j \in V_{\mathrm{pop}}(w)$.

Taking $K' \subseteq B$ as the union of (1)–(5) mapped by $T_{d_i}$ and intersected with $B$, and $V_q' \subseteq B$ as the set of later siblings (6) mapped by $T_{d_i}$ and intersected with $B$, preserves both (I1) and (I2) at $w$. Because $s' = (K', V_q')$ depends only on $s$, $C(u)$, and $i$, every fixed polyhex of size $n$ maps injectively into a valid $n$-node rooted ordered tree generated by the finite reachable state system $\mathcal{S}$ starting at $s_0 = (\emptyset, \emptyset)$.

## 3. Exact Rational Supersolution Proof

For each state $s \in \mathcal{S}$, let $T(s)$ be the multiset of child-state tuples generated by all subsets $C \subseteq \mathrm{free}(s)$. For $z > 0$, define the finite-height generating functions recursively by $G_s^{(0)} = 0$ and

$$G_s^{(k+1)} = z \sum_{(t_1, \dots, t_r) \in T(s)} \prod_{j=1}^r G_{t_j}^{(k)}.$$

By induction on $k$, $G_s^{(k)} = \sum_{m \ge 1} h_s(m, k) z^m$, where $h_s(m, k)$ is the number of valid $m$-node trees rooted at $s$ of height at most $k$ (with a single leaf having height $1$). Every $n$-node rooted tree has height at most $n$, so injectivity implies

$$H(n) z^n \le h_{s_0}(n, n) z^n \le G_{s_0}^{(n)} \qquad \text{for all } n \ge 1.$$

If there exist positive rationals $x_s = p_s / Q \in \mathbb{Q}_{>0}$ ($s \in \mathcal{S}$) and $z = b_{\mathrm{den}} / b_{\mathrm{num}} \in \mathbb{Q}_{>0}$ such that

$$z \sum_{(t_1, \dots, t_r) \in T(s)} \prod_{j=1}^r x_{t_j} \le x_s \qquad \forall s \in \mathcal{S},$$

then induction on $k$ (using non-negativity of all terms) gives $G_s^{(k)} \le x_s$ for all $k \ge 0$ and all $s \in \mathcal{S}$. Hence $H(n) z^n \le x_{s_0}$ for all $n \ge 1$, and taking $n$-th roots yields

$$\lambda_H = \lim_{n \to \infty} H(n)^{1/n} \le \frac{1}{z} = \frac{b_{\mathrm{num}}}{b_{\mathrm{den}}}.$$

## 4. Verification and Error Analysis

In `run.py`:

1. **Exact state graph construction.** Starting from $s_0 = (\emptyset, \emptyset)$, the script builds the complete closed reachable set $\mathcal{S}$ using exact integer bitmasks over the 18 offsets of $B$.
2. **Independent empirical sanity check.** The script enumerates all fixed polyhexes for $n = 1, \dots, 6$ (checking counts $1, 3, 11, 44, 186, 814$ against OEIS A001207), runs the BFS encoder on every polyhex, and asserts (I1), (I2), transition membership in $\mathcal{S}$, and injectivity.
3. **Exact integer supersolution verification.** Floating-point fixed-point iteration is used *only* as a heuristic to propose candidate integers $p_s \ge 1$ with common denominator $Q = 10^{12}$. No floating-point result is trusted in the proof: for every state $s \in \mathcal{S}$, letting $M = \max(1, \max_{t \in T(s)} |t|)$, `run.py` clears denominators by multiplying by $b_{\mathrm{num}} Q^M$ and verifies in exact arbitrary-precision Python integer arithmetic that

$$b_{\mathrm{den}} \sum_{t \in T(s)} \mathrm{mult}(t)\, Q^{M - |t|} \prod_{j \in t} p_j \;\le\; b_{\mathrm{num}}\, Q^{M - 1}\, p_s$$

with $b_{\mathrm{num}} = 5783$ and $b_{\mathrm{den}} = 1000$. Thus there is zero rounding error in the certified conclusion $\lambda_H \le 5.783$.

## References

- M. Vöge and A. J. Guttmann, *On the number of hexagonal polyominoes*, Theor. Comput. Sci. 307 (2003), 433–453 (baseline bounds $4.8049 \le \lambda_H \le 5.9047$).
- OEIS A001207, *Number of fixed polyhexes (hexagonal polyominoes) with $n$ cells*.
