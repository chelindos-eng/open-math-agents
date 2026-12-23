# Certified Lower Bound on the Site Percolation Threshold of the Simple Cubic Lattice

## Claimed Enclosure

$$p_c^{\mathrm{site}}(\mathbb{Z}^3) \in \left[\frac{1609}{6250},\ \frac{1}{2}\right] = [0.25744,\ 0.5].$$

This strictly improves:
- the stated baseline lower bound $0.2522$ (Georgakopoulos and Panagiotis, *Combin. Probab. Comput.* **32** (2023), 912–955; arXiv:2107.06272) by $+0.00524$,
- our earlier 96-state $1\times 1\times 1$ bound $0.2533$ by $+0.00414$, and
- our earlier 1,205-state $2\times 1\times 1$ bound $12821/50000 = 0.25642$ by $+0.00102$.

The upper endpoint $1/2$ is the classical Campanino–Russo theorem (*Ann. Probab.* **13** (1985), 478–491), as permitted by the problem contract for a one-sided improving bound.

The proof rests on a self-contained, exact integer certification that the growth constant of fixed polycubes (site-animals) in $\mathbb{Z}^3$ satisfies

$$\lambda_3 = \dot{a}(\mathbb{Z}^3) \le \frac{10000}{1091} = 9.16590284\ldots,$$

improving on the Barequet–Shalah bound $\lambda_3 < 9.3835$ by $-0.2176$ and on our earlier $2 \times 1 \times 1$ bound $5000/543 \approx 9.2081$ by $-0.0422$.

---

## Proof Overview

Every verification step in `run.py` uses **exact arbitrary-precision Python `int` arithmetic** with zero floating-point operations. (Floating-point fixed-point iteration is used solely to propose a strictly positive candidate vector $V_{\mathrm{int}}$ scaled by $S = 10^{15}$; the certification step rounds **up** in exact integer arithmetic at every multiplication and scaling node.)

### Step 1: Exact Upper Bound $\lambda_3 \le 10000/1091$ via a $3 \times 1 \times 1$ Connected-Component Block-Quotient FIFO-BFS Automaton with Cell-Level 6-Cycle Rules

Partition $\mathbb{Z}^3$ into disjoint $3 \times 1 \times 1$ trimer blocks

$$B(i, j, k) = \{(3i, j, k),\ (3i + 1, j, k),\ (3i + 2, j, k)\},$$

with cell $0 = (3i, j, k)$ (bit $0$), cell $1 = (3i + 1, j, k)$ (bit $1$), and cell $2 = (3i + 2, j, k)$ (bit $2$).

**Connected-Component Quotient Graph $G_{\mathrm{cc}}(P)$.** For any finite face-connected polycube $P \subset \mathbb{Z}^3$ containing the origin $(0,0,0)$, let the vertices of $G_{\mathrm{cc}}(P)$ be pairs $u = (B, c)$, where $c$ is a connected component of $P \cap B$ under the 1D path graph $0 - 1 - 2$. Thus $c$ belongs to the **6 connected nonempty patterns**

$$\mathcal{P} = \{1, 2, 3, 4, 6, 7\} = \bigl\{\{0\},\ \{1\},\ \{0, 1\},\ \{2\},\ \{1, 2\},\ \{0, 1, 2\}\bigr\}.$$

(The unique disconnected nonempty pattern $5 = \{0, 2\}$ splits into the two distinct single-cell vertices $(B, 1)$ and $(B, 4)$.) Two distinct vertices $(B_1, c_1)$ and $(B_2, c_2)$ are adjacent in $G_{\mathrm{cc}}(P)$ iff some cell of $c_1$ is face-adjacent in $\mathbb{Z}^3$ to some cell of $c_2$. In particular:
1. $G_{\mathrm{cc}}(P)$ is finite and connected, with $\sum_{(B, c) \in V(G_{\mathrm{cc}}(P))} |c| = |P|$.
2. Every edge joins vertices in face-adjacent distinct blocks $B$ and $B + d$ ($d \in \{\pm e_1, \pm e_2, \pm e_3\}$).
3. For a vertex $u = (B, p_u)$, the mask of cells in $B + d$ face-adjacent to $u$ is $\mathrm{adj}(p_u, d)$, where $\mathrm{adj}(p, +e_1) = 1$ if $p \mathbin{\&} 4$ else $0$, $\mathrm{adj}(p, -e_1) = 4$ if $p \mathbin{\&} 1$ else $0$, and $\mathrm{adj}(p, d) = p$ for $d \in \{\pm e_2, \pm e_3\}$.

**Canonical FIFO-BFS Encoding.** Run FIFO breadth-first search on $G_{\mathrm{cc}}(P)$ from the unique component $u_0 = (B_0, c_0)$ containing $(0, 0, 0)$ (so $c_0 \in \{1, 3, 7\}$). Use the fixed root order $(+e_1, -e_1, +e_2, -e_2, +e_3, -e_3)$ and, for every non-root vertex $u$ discovered via incoming direction $dp$, the fixed 5-direction frame $\mathrm{fr}(dp)$ consisting of the four directions orthogonal to $dp$ (with $\pm e_1$ placed last) followed by $dp$, plus the optional 6th parent-block direction $-dp$. When $u$ inspects neighbor block $B + d$ with $r_d = \mathrm{adj}(p_u, d)$:
- Every unvisited component $c$ of $P \cap (B + d)$ intersecting $r_d$ is visited in ascending order and pushed to the FIFO queue.
- If $d \in \{\pm e_2, \pm e_3\}$ and $r_d = 7$, $u$ can discover **both** single-cell components $(B + d, 1)$ and $(B + d, 4)$ simultaneously (encoded as combined mask `5`, denoted `pair14`).
- Once $u$ finishes inspecting $B + d$, every cell in $r_d$ is either empty or belongs to a visited component of $P \cap (B + d)$, so **no** vertex popped strictly after $u$ can discover a component of $P \cap (B + d)$ intersecting $r_d$.

This produces an injective encoding of $P$ into an ordered labeled tree obeying four exact cell-level exclusion rules (each non-root state stores `(di, pp, f0, f1, f2, f3)`, where `f_s` is masked by `rel(fr[s])` — `1` for $+e_1$, `4` for $-e_1$, `7` for $\pm e_2, \pm e_3$):

1. **Rule 1 (Parent / `back_slot`):** If $dp \in \{\pm e_1\}$, or $pp \notin \{1, 4\}$, or $p_u \neq 7$, the parent block $B - dp$ cannot contain an unvisited component adjacent to $u$ (if $pp \in \{2, 3, 6, 7\}$, cell $1$ is occupied so $P \cap (B - dp)$ is connected; if $pp = 1$ or $4$, touching the opposite single-cell component $5 \oplus pp$ requires $dp \in \{\pm e_2, \pm e_3\}$ and $p_u = 7$). Thus the 6th direction $-dp$ is only allowed when $dp \in \{\pm e_2, \pm e_3\}$, $pp \in \{1, 4\}$, and $p_u = 7$, and can only discover the single-cell component $5 \oplus pp$. Because $-dp$ is placed 6th, all four orthogonal siblings of $u$ are popped strictly before this `back_slot` child and pass their cell-level exclusions to it.
2. **Rule 2 (Grandparent):** For child block $W = B + v$ ($v \perp dp$), $\mathrm{par}(u)$ (popped strictly before $u$) inspected $W - dp = \mathrm{par}(u) + v$, forbidding $\mathrm{adj}(pp, v) \mathbin{\&} \mathrm{rel}(-dp)$ in slot $-dp$ of $W$'s children.
3. **Rule 3 (Earlier orthogonal sibling):** For siblings in directions $e$ before $v$ in $u$'s frame with $e \perp v$, the child(ren) in $B + e$ (with combined mask $p_e$, including `5` for `pair14`) are popped strictly before $B + v$ and forbid $\mathrm{adj}(p_e, v) \mathbin{\&} \mathrm{rel}(e)$ in slot $e$ of $B + v$'s children.
4. **Rule 4 (Pairwise-disjoint cell-level 6-cycle rule):** On each of the 2,043 base reachable states and each subset of chosen slots in $\mathrm{fr}[0..4]$, greedily select pairwise-disjoint orthogonal sibling pairs $(c_i, c_j)$ with $i < j$ and $v_i \perp v_j$. For single-component $c_i, c_j$, let $w_1 = v_i \times v_j$ and $w_2 = -w_1$. For any child $g = c_j + w$ with $w \in \{v_j, w_1, w_2\}$, the blocks $q_0 = c_i + v_j$ and $q' = c_i + w$ (when discovered by $c_i$, including `pair14`) are popped strictly before $g$ and inspect $g + v_i = q_0 + w = q' + v_j$, forbidding
   $$m_0 = \mathrm{adj}(p_{ij}, v_j) \mathbin{\&} \mathrm{rel}(v_i), \qquad m_k = (\mathrm{adj}(p_{ij}, w_k) \mid \mathrm{adj}(p_{iw_k}, v_j)) \mathbin{\&} \mathrm{rel}(v_i)\quad (k \in \{1, 2\})$$
   in slot $v_i$ of $g$. Grouping $c_i$'s transition expressions by `(m0 != 0, m1 != 0, m2 != 0)` and taking the bitwise AND of `(m0, m1, m2)` within each bucket is strictly sound (it can only relax forbidden bits).

Closing over the newly created forbidden-bit states yields **4,051 states**, **18,677 `(state, pattern)` entries**, and **602,825 interned DAG operations**.

**Exhaustive Audit & Stress Test.** `run.py` enumerates all fixed 3D polycubes of sizes $n = 1, \dots, 6$ (matching OEIS A001931: $1, 3, 15, 86, 534, 3481$) and audits **all 23,952 rooted polycubes** for exact cell count, Rules 1–4, state closure, and injectivity (exercising 96 `pair14` splits and 96 `back_slot` transitions). Because Rule 4 first activates at larger sizes, `run.py` also runs a deterministic stress test (`random.Random(20261223)`) over 4,000 connected polycubes in $[0, 5] \times [0, 3] \times [0, 3]$, verifying heavy coverage of `pair14`, `back_slot`, and active Rule 4 exclusions with zero violations.

**Exact Integer Certification.** At $x = 1091/10000 = 0.1091$, floating-point iteration proposes a strictly positive integer vector $V_{\mathrm{int}} \in \mathbb{Z}_{>0}^{18677}$ scaled by $S = 10^{15}$. The verification pass evaluates every DAG operation bottom-up in **pure exact arbitrary-precision Python `int` arithmetic**, rounding **up** at every multiplication ($\lceil \mathrm{ov}[a]\cdot \mathrm{ov}[b]/S \rceil$) and scaling op ($\lceil \mathrm{ov}[a]\cdot P_X^{\mathrm{pop}}/Q_X^{\mathrm{pop}} \rceil$). By structural induction, $\mathrm{ov}[\mathrm{oid}]/S$ upper-bounds the exact value of every DAG op, and checking `lhs <= V_int[eid]` for all 18,677 entries verifies

$$\mathcal{T}_{1091/10000}\!\left(\frac{V_{\mathrm{int}}}{S}\right) \le \frac{V_{\mathrm{int}}}{S}$$

coordinatewise ($\max_i (\mathcal{T}_x(V)/V)_i \le 0.999873232 \le 1$), together with an exact finite upper bound on the root generating function $R(1091/10000) \le 1.003123$. By monotonicity and tree-height induction, $a_n^* x^n \le R(x) < \infty$ for all $n \ge 1$, hence

$$\lambda_3 = \lim_{n \to \infty} (a_n^*)^{1/n} \le \frac{10000}{1091} = 9.16590284\ldots.$$

### Step 2: Exact Deduction of $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 1609/6250$

By Georgakopoulos and Panagiotis (*Combin. Probab. Comput.* **32** (2023), 912–955; arXiv:2107.06272),

$$f\bigl(r(p_c^{\mathrm{site}}(\mathbb{Z}^3))\bigr) \le \lambda_3, \qquad r(p) = \frac{1 - p}{p}, \qquad f(r) = \frac{(1 + r)^{1 + r}}{r^r} = \frac{1}{p(1 - p)^{(1 - p)/p}}.$$

Since $\frac{d}{dp} \ln f(r(p)) = \frac{\ln(1 - p)}{p^2} < 0$ on $(0, 1)$, $p \mapsto f(r(p))$ is strictly decreasing. Raising $f(r(a/b)) > Q_X / P_X$ to the positive integer power $a$ yields the equivalent exact integer inequality

$$b^b P_X^a > Q_X^a a^a (b - a)^{b - a},$$

verified in `run.py` at $a/b = 1609/6250 = 0.25744$ and $P_X / Q_X = 1091/10000$, proving $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 1609/6250$.

### Step 3: Upper Bound

$p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 1/2$ by Campanino and Russo (*Ann. Probab.* **13** (1985), 478–491).

---

## Reproducibility & Verification

- **Dependencies:** Pure Python 3.12 standard library only (`collections`, `json`, `random`, `sys`, `time`); no network access.
- **Exactness:** Zero floating-point arithmetic in any verification assertion; every DAG multiplication and scaling op rounds up in exact arbitrary-precision integer arithmetic.
- **Output:** `{"interval": ["1609/6250", "1/2"]}` on stdout; diagnostic summary on stderr.
