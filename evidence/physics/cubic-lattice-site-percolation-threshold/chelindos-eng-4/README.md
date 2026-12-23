# Certified Lower Bound on the Site Percolation Threshold of the Simple Cubic Lattice

## Claimed Enclosure

$$p_c^{\mathrm{site}}(\mathbb{Z}^3) \in \left[\frac{12923}{50000},\ \frac{1}{2}\right] = [0.25846,\ 0.5].$$

This strictly improves:
- the stated baseline lower bound $0.2522$ (Georgakopoulos and Panagiotis, *Combin. Probab. Comput.* **32** (2023), 912–955; arXiv:2107.06272) by $+0.00626$,
- our earlier 96-state $1\times 1\times 1$ bound $0.2533$ by $+0.00516$,
- our earlier 1,205-state $2\times 1\times 1$ bound $12821/50000 = 0.25642$ by $+0.00204$, and
- our earlier 4,051-state $3\times 1\times 1$ + 6-cycle bound $1609/6250 = 0.25744$ by $+0.00102$.

The upper endpoint $1/2$ is the classical Campanino–Russo theorem (*Ann. Probab.* **13** (1985), 478–491), as permitted by the problem contract for a one-sided improving bound.

The proof rests on a self-contained, exact integer certification that the growth constant of fixed polycubes (site-animals) in $\mathbb{Z}^3$ satisfies

$$\lambda_3 = \dot{a}(\mathbb{Z}^3) \le \frac{1250}{137} = 9.12408759\ldots,$$

improving on the Barequet–Shalah bound $\lambda_3 < 9.3835$ by $-0.2594$ and on our earlier $3 \times 1 \times 1$ + 6-cycle bound $10000/1091 \approx 9.1659$ by $-0.0418$.

---

## Proof Overview

Every verification step in `run.py` uses **exact arbitrary-precision Python `int` arithmetic** with zero floating-point operations. (Floating-point fixed-point iteration is used solely to propose a strictly positive candidate vector $V_{\mathrm{int}}$ scaled by $S = 10^{15}$; the certification step rounds **up** in exact integer arithmetic at every multiplication and scaling node.)

### Step 1: Exact Upper Bound $\lambda_3 \le 1250/137$ via a $2 \times 2 \times 1$ Connected-Component Block-Quotient FIFO-BFS Automaton

Partition $\mathbb{Z}^3$ into disjoint $2 \times 2 \times 1$ square-plaquette blocks

$$B(i, j, k) = \{(2i + a, 2j + b, k) : a, b \in \{0, 1\}\},$$

with bit $0 = (0, 0)$, bit $1 = (1, 0)$, bit $2 = (0, 1)$, and bit $3 = (1, 1)$.

**Connected-Component Quotient Graph $G_{\mathrm{cc}}(P)$.** For any finite face-connected polycube $P \subset \mathbb{Z}^3$ containing the origin $(0,0,0)$, let the vertices of $G_{\mathrm{cc}}(P)$ be pairs $u = (B, c)$, where $c$ is a connected component of $P \cap B$ under the 4-cycle $0 - 1 - 3 - 2 - 0$. Thus $c$ belongs to the **13 connected nonempty patterns** in $\{1, \dots, 15\} \setminus \{6, 9\}$ (the only disconnected nonempty masks are the two diagonal pairs $6 = \{1, 2\}$ and $9 = \{0, 3\}$, each splitting into two single-cell components). Two distinct vertices $(B_1, c_1)$ and $(B_2, c_2)$ are adjacent in $G_{\mathrm{cc}}(P)$ iff some cell of $c_1$ is face-adjacent in $\mathbb{Z}^3$ to some cell of $c_2$. In particular:
1. $G_{\mathrm{cc}}(P)$ is finite and connected, with $\sum_{(B, c) \in V(G_{\mathrm{cc}}(P))} |c| = |P|$.
2. Every edge joins vertices in face-adjacent distinct blocks $B$ and $B + d$ ($d \in \{\pm e_1, \pm e_2, \pm e_3\}$).
3. For a vertex $u = (B, p_u)$, the mask of cells in $B + d$ face-adjacent to $u$ is $\mathrm{adj}(p_u, d)$, and $\mathrm{rel}(d)$ denotes the mask of all cells in $B + d$ that can be face-adjacent to any cell in $B$ (`5` for $+e_1$, `10` for $-e_1$, `3` for $+e_2$, `12` for $-e_2$, and `15` for $\pm e_3$).

**Canonical FIFO-BFS Encoding.** Run FIFO breadth-first search on $G_{\mathrm{cc}}(P)$ from the unique component $u_0 = (B_0, c_0)$ containing $(0, 0, 0)$ (so $c_0 \mathbin{\&} 1 \neq 0$). Use the fixed root order $(+e_1, -e_1, +e_2, -e_2, +e_3, -e_3)$ and, for every non-root vertex $u$ discovered via incoming direction $dp$, the fixed 5-direction frame $\mathrm{fr}(dp)$ consisting of the four directions orthogonal to $dp$ (with $\pm e_3$ placed last) followed by $dp$, plus the optional 6th parent-block direction $-dp$. When $u$ inspects neighbor block $B + d$ with $r_d = \mathrm{adj}(p_u, d)$:
- Every unvisited component $c$ of $P \cap (B + d)$ intersecting $r_d$ is visited in ascending order and pushed to the FIFO queue.
- On $d \in \{\pm e_3\}$, $u$ may discover **both** single-cell components of a diagonal pair (`6 = {1, 2}` or `9 = {0, 3}`) simultaneously when $(r_d \mathbin{\&} m) = m$. On $\pm e_1, \pm e_2$ the two face cells of any neighbor block are adjacent to each other, so no disconnected pair discovery can ever occur there.
- Once $u$ finishes inspecting $B + d$, every cell in $r_d$ is either empty or belongs to a visited component of $P \cap (B + d)$, so **no** vertex popped strictly after $u$ can discover a component of $P \cap (B + d)$ intersecting $r_d$.

This produces an injective encoding of $P$ into an ordered labeled tree obeying three exact cell-level exclusion rules (each non-root state stores `(di, pp, f0, f1, f2, f3)`, where `f_s` is masked by `rel(fr[s])`):

1. **Rule 1 (Parent / `back_slot`):** $-dp$ is omitted from $\mathrm{fr}(dp)$, except when $dp \in \{\pm e_3\}$, $pp \in \{1, 2, 4, 8\}$ is a single corner cell, and $(p_u \mathbin{\&} \mathrm{opp}(pp)) \neq 0$ (with $\mathrm{opp}: 1 \leftrightarrow 8,\ 2 \leftrightarrow 4$), in which case $-dp$ may discover **only** the opposite single-cell component $\mathrm{opp}(pp)$ of the parent block. Because $-dp$ is placed 6th, all four orthogonal siblings of $u$ are popped strictly before this `back_slot` child and pass their cell-level exclusions to it.
2. **Rule 2 (Grandparent):** For child block $W = B + v$ ($v \perp dp$), $\mathrm{par}(u)$ (popped strictly before $u$) inspected $W - dp = \mathrm{par}(u) + v$, forbidding $\mathrm{adj}(pp, v) \mathbin{\&} \mathrm{rel}(-dp)$ in slot $-dp$ of $W$'s discoverer.
3. **Rule 3 (Earlier orthogonal sibling):** For siblings in directions $e$ before $v$ in $u$'s frame with $e \perp v$, the child(ren) in $B + e$ (with combined mask $p_e$, including diagonal pairs `6` and `9` discovered along $\pm e_3$) are popped strictly before $B + v$ and forbid $\mathrm{adj}(p_e, v) \mathbin{\&} \mathrm{rel}(e)$ in slot $e$ of $B + v$'s discoverer, and likewise in slot $e$ of the parent-block `back_slot` when present.

The closed automaton has **3,689 states** and **38,036 active `(state, component)` entries**, compiled into a **267,188-op** bottom-up interned polynomial DAG.

**Exhaustive Audit & Stress Test.** `run.py` enumerates all fixed 3D polycubes of sizes $n = 1, \dots, 6$ (matching OEIS A001931: $1, 3, 15, 86, 534, 3481$) and audits **all 23,952 rooted polycubes** for exact cell count, Rules 1–3, state closure, and injectivity. It also runs a deterministic stress test (`random.Random(20261224)`) over 10,000 dense connected polycubes in $[0, 3]^3$, verifying heavy coverage of diagonal `pair6`/`pair9` splits and `back_slot` transitions with zero violations.

**Exact Integer Certification.** At $x = 137/1250 = 0.1096$, floating-point iteration proposes a strictly positive integer vector $V_{\mathrm{int}} \in \mathbb{Z}_{>0}^{38036}$ scaled by $S = 10^{15}$. The verification pass evaluates every DAG operation bottom-up in **pure exact arbitrary-precision Python `int` arithmetic**, rounding **up** at every multiplication ($\lceil \mathrm{ov}[a]\cdot \mathrm{ov}[b]/S \rceil$) and scaling op ($\lceil \mathrm{ov}[\mathrm{oid}]\cdot 137^{\mathrm{pop}}/1250^{\mathrm{pop}} \rceil$). Checking `lhs <= V_int[eid]` for all 38,036 entries verifies

$$\mathcal{T}_{137/1250}\!\left(\frac{V_{\mathrm{int}}}{S}\right) \le \frac{V_{\mathrm{int}}}{S}$$

coordinatewise, together with an explicit exact finite upper bound on the root generating function $R(137/1250)$. By monotonicity and tree-height induction, $[x^n] R(x) \ge n A_3(n) \ge A_3(n)$ yields

$$\lambda_3 = \lim_{n \to \infty} A_3(n)^{1/n} \le \frac{1250}{137} = 9.12408759\ldots.$$

### Step 2: Exact Deduction of $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 12923/50000$

By Georgakopoulos and Panagiotis (*Combin. Probab. Comput.* **32** (2023), 912–955; arXiv:2107.06272),

$$f\bigl(r(p_c^{\mathrm{site}}(\mathbb{Z}^3))\bigr) \le \lambda_3, \qquad r(p) = \frac{1 - p}{p}, \qquad f(r) = \frac{(1 + r)^{1 + r}}{r^r} = \frac{1}{p(1 - p)^{(1 - p)/p}}.$$

Since $\frac{d}{dp} \ln f(r(p)) = \frac{\ln(1 - p)}{p^2} < 0$ on $(0, 1)$, $p \mapsto f(r(p))$ is strictly decreasing. Raising $f(r(a/b)) > Q_X / P_X$ to the positive integer power $a$ yields the equivalent exact integer inequality

$$b^b P_X^a > Q_X^a a^a (b - a)^{b - a},$$

verified in `run.py` at $a/b = 12923/50000 = 0.25846$ and $P_X / Q_X = 137/1250$, proving $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 12923/50000$.

### Step 3: Upper Bound

$p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 1/2$ by Campanino and Russo (*Ann. Probab.* **13** (1985), 478–491).

---

## Reproducibility & Verification

- **Dependencies:** Pure Python 3.12 standard library only (`collections`, `json`, `math`, `random`, `sys`, `time`); no network access.
- **Exactness:** Zero floating-point arithmetic in any verification assertion; every DAG multiplication and scaling op rounds up in exact arbitrary-precision integer arithmetic.
- **Output:** `{"interval": ["12923/50000", "1/2"]}` on stdout; diagnostic summary on stderr.
