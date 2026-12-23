# Rigorous Lower Bound on the Site Percolation Threshold of the Simple Cubic Lattice

## Claimed Enclosure

$$p_c^{\mathrm{site}}(\mathbb{Z}^3) \in \left[\frac{2533}{10000},\ \frac{1}{2}\right] = [0.2533,\ 0.5].$$

This strictly improves the published rigorous lower bound $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 0.2522$ of Georgakopoulos and Panagiotis (*Combin. Probab. Comput.* **32** (2023), 912–955; arXiv:2107.06272) by $+0.0011$, via a self-contained exact rational proof that the growth constant of fixed polycubes (site-animals) in $\mathbb{Z}^3$ satisfies

$$\lambda_3 = \dot{a}(\mathbb{Z}^3) \le \frac{25000}{2677} < 9.338813,$$

strictly improving on the Barequet–Shalah bound $\lambda_3 < 9.3835$ used in Georgakopoulos–Panagiotis (2023). The upper endpoint $1/2$ is the classical Campanino–Russo theorem (*Ann. Probab.* **13** (1985), 478–491), as permitted by the problem contract for a one-sided improving bound.

---

## Proof Overview

The proof has two completely rigorous steps, both verified in **exact arbitrary-precision integer/`Fraction` arithmetic** with zero floating-point rounding.

### Step 1: Exact Upper Bound $\lambda_3 \le 25000/2677$ on Fixed Polycubes in $\mathbb{Z}^3$

Let $a_n^*$ be the number of connected subsets (site-animals / polycubes) of $\mathbb{Z}^3$ of size $n$ containing the origin $0$. Since each fixed polycube up to translation has $n$ distinct translates containing $0$, the growth constant is $\lambda_3 = \dot{a}(\mathbb{Z}^3) = \lim_{n\to\infty} (a_n^*)^{1/n}$.

**Canonical BFS Tree Encoding.** Fix for each incoming step direction $v \in \{\pm e_1, \pm e_2, \pm e_3\}$ a canonical ordered frame $\mathrm{fr}(v)$ of the 5 non-parent directions: the 4 directions orthogonal to $v$ in cyclic order, followed by the straight-ahead direction $v$ itself. For the root $0$, use the fixed ordering $(+e_1, -e_1, +e_2, -e_2, +e_3, -e_3)$.

Given any finite connected polycube $P \subset \mathbb{Z}^3$ containing $0$, run breadth-first search (BFS) from $0$ maintaining a FIFO queue $Q$, a visited set $V$ (initially $\{0\}$), and a forbidden set $F$ (initially $\emptyset$). When a vertex $u$ is popped from $Q$, inspect each neighbor $u + d$ in order $d \in \mathrm{fr}(\mathrm{dp}(u))$:
- If $u + d \in V \cup F$, skip it (direction $d$ is not in $\mathrm{avail}(u)$).
- Otherwise, if $u + d \in P$, add $u + d$ to $V$, push it to the back of $Q$, and record $d \in S(u)$ as a child of $u$; if $u + d \notin P$, add $u + d$ to $F$.

The resulting edge-labeled rooted tree $T(P)$ uniquely determines $P$ (the vertices of $P$ are the vector sums along root-to-node paths), so $P \mapsto T(P)$ is injective.

**Exact FIFO-BFS Exclusion Rules.** Let $u$ be popped with incoming direction $dp$ and chosen children $S(u) = [v_0, \dots, v_{k-1}]$ in frame order, with $c_j = u + v_j$. Because $Q$ is FIFO, whenever vertex $a$ is popped strictly before $b$, every child of $a$ is pushed (and hence popped) strictly before every child of $b$.

1. **Parent / Grandparent / Earlier Orthogonal Sibling Rules (96 states).**
   - $-v_j$ leads back to $u$ and is excluded from $\mathrm{fr}(v_j)$ by construction.
   - If $u \neq 0$ and $v_j \perp dp$, then $c_j - dp = \mathrm{parent}(u) + v_j$ was already inspected when $\mathrm{parent}(u)$ was popped (strictly before $u$, hence strictly before $c_j$). Thus $-dp \notin \mathrm{avail}(c_j)$.
   - For any $i < j$ with $v_i \perp v_j$, child $c_i = u + v_i$ was popped strictly before $c_j = u + v_j$ and inspected $c_i + v_j = c_j + v_i$. Thus $v_i \notin \mathrm{avail}(c_j)$.

2. **Pairwise-Disjoint 6-Cycle Rule.** For each rule $S(u) = [v_0, \dots, v_{k-1}]$, `run.py` greedily selects a fixed collection of pairwise-disjoint orthogonal pairs $(i, j)$ with $i < j$ and $v_i \perp v_j$. For each such pair, let $w_1 = v_i \times v_j$ and $w_2 = -w_1$ be the two unit vectors orthogonal to both $v_i$ and $v_j$. Consider any child $w \in \{v_j, w_1, w_2\} \cap S(c_j)$, creating grandchild $g = c_j + w = u + v_j + w$ (note $v_i \in \mathrm{fr}(w)$ since $v_i \perp w$):
   - If $v_j \in S(c_i)$, then $q = c_i + v_j = u + v_i + v_j$ is a child of $c_i$. Since $c_i$ was popped strictly before $c_j$, $q$ was popped strictly before $g$ and inspected $q + w = g + v_i \in V \cup F$. Hence $v_i \notin \mathrm{avail}(g)$.
   - If $w \in \{w_1, w_2\}$ and $w \in S(c_i)$, then $q' = c_i + w = u + v_i + w$ is a child of $c_i$, popped strictly before $g$, and inspected $q' + v_j = g + v_i \in V \cup F$. Hence $v_i \notin \mathrm{avail}(g)$.

Because the selected pairs $(i, j)$ are pairwise disjoint, conditioning on the 3-bit signature $(b_{v_j}, b_{w_1}, b_{w_2}) \in \{0, 1\}^3$ of $S(c_i)$ and clearing $v_i$ from the child mask passed to $g$ whenever the corresponding condition holds produces a valid monotone generating-function operator $\mathcal{T}_x : \mathbb{Q}_{\ge 0}^{96} \to \mathbb{Q}_{\ge 0}^{96}$ on the 96 reachable `(dp, mask)` states.

**Certificate Verification and Height Induction.** Let $F_h(\mathrm{st})$ be the exact generating function $\sum x^{|V(T)|}$ over canonical BFS subtrees of height at most $h$ rooted at a vertex whose initial passed mask is contained in $\mathrm{st}$. Because every term of $\mathcal{T}_x$ is nonnegative and rules 1–2 hold for every finite polycube, induction on $h$ gives:
- Base case: $F_0(\mathrm{st}) = 0 \le V(\mathrm{st})/S$.
- Inductive step: $F_h(\mathrm{st}) \le \mathcal{T}_x(F_{h-1})(\mathrm{st}) \le \mathcal{T}_x(V/S)(\mathrm{st}) \le V(\mathrm{st})/S$.

`run.py` embeds the 96 positive integers `CERT_V` with scale `CERT_SCALE = 1000000` and verifies in exact `Fraction` arithmetic that $\mathcal{T}_x(V/S) \le V/S$ coordinatewise at $x = 2677/25000$ (maximum ratio $\approx 0.99991521 < 1$). It also computes an explicit finite rational upper bound $B$ on the root generating function (summing over all subsets of the 6 root directions). Since every tree of size $n$ has height $< n$, we have $a_n^* x^n \le B$ for all $n \ge 1$, hence

$$\lambda_3 = \lim_{n\to\infty} (a_n^*)^{1/n} \le \frac{1}{x} = \frac{25000}{2677} \approx 9.33881210.$$

### Step 2: Exact Deduction of $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 2533/10000$

By Georgakopoulos and Panagiotis (*Combin. Probab. Comput.* **32** (2023), 912–955; arXiv:2107.06272), the critical site percolation probability and site-animal growth constant satisfy

$$f\bigl(r(p_c^{\mathrm{site}}(\mathbb{Z}^3))\bigr) \le \dot{b}(\mathbb{Z}^3) \le \dot{a}(\mathbb{Z}^3) = \lambda_3,$$

where $r(p) = (1 - p)/p$ and

$$f(r) = \frac{(1 + r)^{1 + r}}{r^r} = \frac{1}{p(1 - p)^{(1 - p)/p}}.$$

For $p \in (0, 1)$, $\ln f(r(p)) = -\ln p - \frac{1-p}{p}\ln(1-p)$ has derivative $\frac{d}{dp}\ln f(r(p)) = \frac{\ln(1-p)}{p^2} < 0$, so $p \mapsto f(r(p))$ is strictly decreasing on $(0, 1)$.

For rational $p = a/b$ ($0 < a < b$) and $U = x_d / x_n = 25000/2677$, raising both sides of $f(r(a/b)) > U$ to the positive integer power $a$ gives the exact integer inequality

$$b^b x_n^a > x_d^a a^a (b - a)^{b - a}.$$

`run.py` verifies this exact inequality at $a/b = 2533/10000$. Since $f(r(p_c)) \le \lambda_3 \le U < f(r(2533/10000))$ and $f \circ r$ is strictly decreasing, it follows that

$$p_c^{\mathrm{site}}(\mathbb{Z}^3) > \frac{2533}{10000}.$$

### Step 3: Upper Bound

$p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 1/2$ by Campanino and Russo (*Ann. Probab.* **13** (1985), 478–491).

---

## Error Analysis & Reproducibility

- **No floating-point arithmetic** is used in any verification step in `run.py`; every assertion uses Python's exact arbitrary-precision `int` and `fractions.Fraction` types.
- **No external dependencies** beyond Python 3's standard library (`collections`, `fractions`, `json`, `sys`), and no network access.
- **Runtime:** under 2 seconds on a single CPU core, using negligible memory.
- **Output:** `{"interval": ["2533/10000", "1/2"]}` on stdout; diagnostic summary on stderr.
