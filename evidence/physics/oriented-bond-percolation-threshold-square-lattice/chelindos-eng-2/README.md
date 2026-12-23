# Certified Enclosure for 2D Oriented Bond Percolation: p_c in [3191/5000, 2/3]

## Claim

$$p_c \in \left[\frac{3191}{5000},\, \frac{2}{3}\right] = [0.6382,\, 0.6666\ldots].$$

- **Lower endpoint (certified by `run.py` from first principles):** $p_c \ge \frac{3191}{5000} = 0.6382$, improving on:
  - $p_c \ge 0.6298$ (Dhar, 1982),
  - $p_c \ge 0.63328$ (Belitsky and Ritchie, *J. Stat. Phys.* 122 (2006) 279–302),
  - $p_c \ge 0.636893$ (Couronné, arXiv:2308.11259, 2023 preprint),
  - $p_c \ge \frac{637}{1000} = 0.637$ (our earlier depth-$17$ certificate).
- **Upper endpoint (published theorem, cited, not recomputed by `run.py`):** $p_c \le \frac{2}{3}$ (Liggett, *Ann. Appl. Probab.* 5 (1995) 613–636), as listed in `content/physics/baselines.json`.

## Complete Self-Contained Proof of the Lower-Bound Criterion

### 1. Lattice equivalence and survival criterion

The problem considers $\mathbb{Z}^2$ with directed edges $(x,y) \to (x+1,y)$ and $(x,y) \to (x,y+1)$, each open independently with probability $p \in [0, 1]$. Under the bijection $\phi(x, y) = (x - y, x + y)$, this is isomorphic to the $(1+1)$-dimensional diagonal lattice
$$V = \{(u, t) \in \mathbb{Z}^2 : u + t \text{ even},\; t \ge 0\}$$
with directed edges $(u, t) \to (u - 1, t + 1)$ and $(u, t) \to (u + 1, t + 1)$, and origin $(0, 0)$.

Let $C_t \subseteq \mathbb{Z}$ be the set of positions $u$ such that $(u, t)$ is reachable from $(0, 0)$ by an open directed path. Since $|C_t| \le t + 1$ is finite for each $t$, the origin is joined to infinitely many vertices if and only if $C_t \neq \emptyset$ for all $t \ge 0$. By Markov's inequality,
$$\theta(p) = \lim_{T \to \infty} \mathbb{P}(C_T \neq \emptyset) \le \liminf_{T \to \infty} \mathbb{E}[|C_T|].$$
Thus $\lim_{T \to \infty} \mathbb{E}[|C_T|] = 0$ implies $\theta(p) = 0$. Since $\theta$ is non-decreasing in $p$, this implies $p_c \ge p$.

### 2. Rightmost open paths and the finite-depth process

Fix $T \ge 0$. For each $w = (u_T, T) \in C_T$, let $\gamma^*(w) = (u_0, u_1, \dots, u_T)$ be the **lexicographically largest** (rightmost) open directed path from $(0, 0)$ to $w$ (with $u_0 = 0$ and $\sigma_t = u_{t+1} - u_t \in \{-1, +1\}$). Because $w$ is the endpoint of $\gamma^*(w)$, the map $w \mapsto \gamma^*(w)$ is injective, so
$$|C_T| = \#\{\gamma : \gamma \text{ is the rightmost open path of length } T \text{ to its endpoint}\}.$$

Fix an integer depth $D \ge 1$. For any deterministic directed path $\gamma = (u_0, \dots, u_T)$ from $(0, 0)$, define random subsets $R_t \subseteq \{u_t + 2, u_t + 4, \dots, u_t + 2D\}$ inductively:
- $R_0 = \emptyset$.
- Given $R_t$, set $A_t = \{u_t\} \cup R_t$. For each $j \in \{1, \dots, D\}$, put $y_j = u_{t+1} + 2j \in R_{t+1}$ if and only if there is an open directed edge $(x, t) \to (y_j, t+1)$ with $x \in A_t$.

Define the event $\mathcal{G}_t(\gamma)$ at step $t \to t+1$ to hold if and only if:
1. the edge $(u_t, t) \to (u_{t+1}, t+1)$ is open, and
2. there is no open directed edge $(x, t) \to (u_{t+1}, t+1)$ with $x \in R_t$.

Since $R_t \subseteq \{u_t + 2, \dots, u_t + 2D\}$ and $u_{t+1} = u_t \pm 1$, the only possible $x \in R_t$ adjacent to $u_{t+1}$ is $x = u_t + 2$, which occurs only when $\sigma_t = +1$ and $u_t + 2 \in R_t$.

**Lemma (Soundness).** If $\gamma = (u_0, \dots, u_T)$ is the rightmost open path to $(u_T, T)$, then $\bigcap_{t=0}^{T-1} \mathcal{G}_t(\gamma)$ holds.

*Proof.* Condition (1) holds because $\gamma$ is open. By induction on $t$, every vertex in $R_t$ is reachable from $(0, 0)$ by an open directed path (base case $R_0 = \emptyset$; if $y \in R_{t+1}$ is reached via an open edge from $x \in \{u_t\} \cup R_t$, extend $\gamma[0..t]$ if $x = u_t$ or the induction-hypothesis path if $x \in R_t$).

Suppose for contradiction that condition (2) fails at some time $t$: there exists $x \in R_t$ with an open edge $(x, t) \to (u_{t+1}, t+1)$. Note $x > u_t$. Let $\pi = (\pi_0, \dots, \pi_t)$ be an open path from $(0, 0)$ to $(x, t)$, and let $r \le t$ be the last time with $\pi_r = u_r$ (such $r$ exists since $\pi_0 = 0 = u_0$, and $r < t$ since $\pi_t = x > u_t$). For every $k \in \{r+1, \dots, t\}$, $\pi_k - u_k$ is a nonzero even integer changing by at most $2$ per step; since $\pi_t - u_t > 0$, it cannot cross $0$, so $\pi_k > u_k$ for all $k \in \{r+1, \dots, t\}$. Define the open path $\gamma'$ from $(0, 0)$ to $(u_T, T)$ by following $\gamma$ on $[0, r]$, $\pi$ on $[r, t]$, the edge $(x, t) \to (u_{t+1}, t+1)$, and $\gamma$ on $[t+1, T]$. The first index where $\gamma'$ differs from $\gamma$ is $r+1$, where $\gamma'_{r+1} = \pi_{r+1} > u_{r+1}$, contradicting that $\gamma$ is lexicographically largest. $\square$

### 3. Transfer matrix and factorization

Encode $R_t$ by $S_t = \{j \in \{1, \dots, D\} : u_t + 2j \in R_t\} \subseteq \{1, \dots, D\}$ (a $D$-bit integer $s \in \{0, \dots, 2^D - 1\}$ with bit $j-1$ indicating $j \in S_t$).

Let $\mathcal{F}_t$ be the $\sigma$-algebra of all edges between times $0$ and $t$. Then $S_t$ is $\mathcal{F}_t$-measurable, and $(\mathbf{1}_{\mathcal{G}_t(\gamma)}, S_{t+1})$ depends only on $S_t$, $\sigma_t$, and edges in the slice $[t, t+1]$. Inside $[t, t+1]$, the path edge $(u_t, t) \to (u_{t+1}, t+1)$, the blocking edge $(u_t + 2, t) \to (u_{t+1}, t+1)$ (when $\sigma_t = +1$ and $1 \in S_t$), and all edges into $y_j = u_{t+1} + 2j$ ($j = 1, \dots, D$) are pairwise distinct.

Hence, with $q = 1 - p$:
- For $\sigma_t = -1$: $\mathbb{P}(\mathcal{G}_t \mid \mathcal{F}_t) = p$, and conditioned on $\mathcal{G}_t, S_t$, the indicators $Y_j = \mathbf{1}_{j \in S_{t+1}}$ are mutually independent Bernoulli variables with $\mathbb{P}(Y_j = 0) = q^{d_j^-}$, where $d_j^- = \mathbf{1}_{j-1 \in S_t \cup \{0\}} + \mathbf{1}_{j \in S_t}$.
- For $\sigma_t = +1$: $\mathbb{P}(\mathcal{G}_t \mid \mathcal{F}_t) = p\, q^{\mathbf{1}_{1 \in S_t}}$, and conditioned on $\mathcal{G}_t, S_t$, the indicators $Y_j = \mathbf{1}_{j \in S_{t+1}}$ are mutually independent Bernoulli variables with $\mathbb{P}(Y_j = 0) = q^{d_j^+}$, where $d_j^+ = \mathbf{1}_{j \in S_t} + \mathbf{1}_{j+1 \in S_t}$ (with $D+1 \notin S_t$).

Define the $2^D \times 2^D$ nonnegative matrix
$$M_D(p)[s, s'] = \sum_{\sigma \in \{-1, +1\}} \mathbb{P}(\mathcal{G}_t \text{ and } S_{t+1} = s' \mid S_t = s, \sigma_t = \sigma).$$
By the Soundness Lemma and backward induction via the tower property on $\mathcal{F}_{T-1}, \dots, \mathcal{F}_0$, for any strictly positive vector $V \in \mathbb{R}_{>0}^{2^D}$ and all $T \ge 0$:
$$\mathbb{E}[|C_T|] \le \sum_{\gamma} \mathbb{P}\!\left(\bigcap_{t=0}^{T-1} \mathcal{G}_t(\gamma)\right) \le \frac{1}{\min_s V[s]} \sum_{\gamma} \mathbb{E}\!\left[\mathbf{1}_{\bigcap_{t=0}^{T-1} \mathcal{G}_t(\gamma)}\, V[S_T]\right] = \frac{(M_D(p)^T V)[0]}{\min_s V[s]}.$$

**Corollary (Subharmonic certificate).** If there exists $V \in \mathbb{R}_{>0}^{2^D}$ with $(M_D(p) V)[s] < V[s]$ for every $s \in \{0, \dots, 2^D - 1\}$, then $\lambda = \max_s (M_D(p) V)[s] / V[s] < 1$, so $\mathbb{E}[|C_T|] \le \frac{V[0]}{\min_s V[s]} \lambda^T \to 0$, hence $\theta(p) = 0$ and $p_c \ge p$.

### 4. Exact $O(D \cdot 2^D)$ butterfly factorization

For each step direction $\sigma$, evaluating $(M_D^{(\sigma)} v)(x_0, \dots, x_{D-1}) = \sum_y \prod_{k=0}^{D-1} P(y_k \mid \text{neighbors}(x))\, v(y)$ integrates out the output bits $y_k$ sequentially ($0$-based indexing $k = 0, \dots, D-1$ for $j = k+1$):
- For $\sigma = -1$: $y_k$ depends only on $(x_{k-1}, x_k)$ with $x_{-1} = 1$, integrating $y_0, \dots, y_{D-1}$ in increasing order.
- For $\sigma = +1$: $y_k$ depends only on $(x_k, x_{k+1})$ with $x_D = 0$, integrating $y_{D-1}, \dots, y_0$ in decreasing order.

Finally, $M_D(p) v$ combines the two branches with weights $p$ (for $\sigma = -1$) and $p q^{x_0}$ (for $\sigma = +1$).

## Error Analysis (Exact Integer Verification)

`run.py` separates candidate search from certification at $p = 3191/5000 = 0.6382$ and $D = 20$ ($2^{20} = 1{,}048{,}576$ states):

1. **Candidate search (untrusted floating point).** `find_candidate_vector` performs warm-started IEEE-754 `float64` power iteration from $D = 10$ to $D = 20$ to propose a strictly positive vector $v$. No correctness claim depends on this phase.
2. **Exact integer certificate check (trusted decision).** Using integer scale $B = 2^{29} = 536{,}870{,}912$, `run.py` sets $V[s] = \max(1, \operatorname{round}(v[s] \cdot B)) \in \mathbb{Z}_{>0}$ (verified $0 < V[s] \le B$), computes exact integer ceiling upper bounds on every transition probability factor via Python arbitrary-precision integer arithmetic `ceil_div(num, den) = (num + den - 1) // den`:
   - $P_u = \lceil 3191 B / 5000 \rceil \ge p B$,
   - $Q_u = \lceil 1809 B / 5000 \rceil \ge q B$,
   - $Q_{2,u} = \lceil 1809^2 B / 5000^2 \rceil \ge q^2 B$,
   - $P_{2,u} = \lceil (5000^2 - 1809^2) B / 5000^2 \rceil \ge (1 - q^2) B$,
   - $PQ_u = \lceil 3191 \cdot 1809 B / 5000^2 \rceil \ge p q B$,

   and evaluates `W = mv_int64_upper(D, 3191, 5000, V, B)` using exact `int64` addition, multiplication, and ceiling division `(x + B - 1) // B`.

Before every butterfly stage, runtime assertions verify $0 \le x \le \lfloor 2^{61} / \max(P_u, Q_u, Q_{2,u}, P_{2,u}, PQ_u) \rfloor$ for every array entry, which strictly guarantees
$$\max(P_u, Q_u, Q_{2,u}, P_{2,u}, PQ_u)(f_0 + f_1) + (B - 1) < 2^{62} + 2^{29} < 2^{63} - 1,$$
making `int64` overflow mathematically impossible. Because all entries and weights are nonnegative and rounded upward, $W[s] \ge (M_{20}(3191/5000) V)[s]$ holds rigorously for every $s \in \{0, \dots, 2^{20} - 1\}$.

The program outputs `{"interval": ["3191/5000", "2/3"]}` if and only if $V[s] > 0$ and $W[s] < V[s]$ for every $s$ (double-checked in exact rational arithmetic via `fractions.Fraction`).

## Independent Verification

Both the `float64` and `int64` vectorized butterfly implementations were verified for $D = 1, \dots, 8$ against the pure-Python reference implementation (bit-identical for `int64`, max absolute difference $< 10^{-14}$ for `float64`), which in turn matches exact brute-force enumeration of all $2^{12} = 4096$ edge configurations at $T = 3$ and exact $\mathbb{E}[|C_T|]$ for all $T \le 2D + 1$.
