# Certified Lower Bound for 2D Oriented Bond Percolation: p_c >= 637/1000

## Claim

$$p_c \in \left[\frac{637}{1000},\, 1\right] = [0.637,\, 1].$$

This improves on the published rigorous lower bounds:
- $p_c \ge 0.6298$ (Dhar, 1982),
- $p_c \ge 0.63328$ (Belitsky and Ritchie, *J. Stat. Phys.* 122 (2006) 279–302),
- $p_c \ge 0.636893$ (Couronné, arXiv:2308.11259, 2023 preprint).

The upper endpoint $1$ is the trivial bound $p_c \le 1$.

## Complete Self-Contained Proof of the Finite Criterion

### 1. Lattice equivalence and survival criterion

The problem considers $\mathbb{Z}^2$ with directed edges $(x,y) \to (x+1,y)$ and $(x,y) \to (x,y+1)$, each open independently with probability $p \in [0, 1]$. Under the bijection $\phi(x, y) = (x - y, x + y)$, this is isomorphic to the $(1+1)$-dimensional diagonal lattice
$$V = \{(u, t) \in \mathbb{Z}^2 : u + t \text{ even},\; t \ge 0\}$$
with directed edges $(u, t) \to (u - 1, t + 1)$ and $(u, t) \to (u + 1, t + 1)$, and origin $(0, 0)$.

Let $C_t \subseteq \mathbb{Z}$ be the set of positions $u$ such that $(u, t)$ is reachable from $(0, 0)$ by an open directed path. Because each step increases $t$ by $1$ and each slice $|C_t| \le t + 1$ is finite, the origin is joined to infinitely many vertices if and only if $C_t \neq \emptyset$ for all $t \ge 0$. By Markov's inequality,
$$\theta(p) = \lim_{T \to \infty} \mathbb{P}(C_T \neq \emptyset) \le \liminf_{T \to \infty} \mathbb{E}[|C_T|].$$
Thus, if $\lim_{T \to \infty} \mathbb{E}[|C_T|] = 0$, then $\theta(p) = 0$. Since $\theta$ is non-decreasing in $p$, this implies $p_c \ge p$.

### 2. Rightmost open paths and the finite-depth process

Fix $T \ge 0$. For each $w = (u_T, T) \in C_T$, let $\gamma^*(w) = (u_0, u_1, \dots, u_T)$ be the **lexicographically largest** (rightmost) open directed path from $(0, 0)$ to $w$ (with $u_0 = 0$ and $\sigma_t = u_{t+1} - u_t \in \{-1, +1\}$). Since the endpoint of $\gamma^*(w)$ is $w$, the map $w \mapsto \gamma^*(w)$ is injective, so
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

Suppose for contradiction that condition (2) fails at some time $t$: there exists $x \in R_t$ with an open edge $(x, t) \to (u_{t+1}, t+1)$. Note $x > u_t$. Let $\pi = (\pi_0, \dots, \pi_t)$ be an open path from $(0, 0)$ to $(x, t)$, and let $r \le t$ be the last time with $\pi_r = u_r$ (such $r$ exists because $\pi_0 = 0 = u_0$, and $r < t$ because $\pi_t = x > u_t$). For every $k \in \{r+1, \dots, t\}$, $\pi_k - u_k$ is a nonzero even integer changing by at most $2$ per step; since $\pi_t - u_t > 0$, it cannot cross $0$ and therefore $\pi_k > u_k$ for all $k \in \{r+1, \dots, t\}$. Define the open path $\gamma'$ from $(0, 0)$ to $(u_T, T)$ by following $\gamma$ on $[0, r]$, $\pi$ on $[r, t]$, the edge $(x, t) \to (u_{t+1}, t+1)$, and $\gamma$ on $[t+1, T]$. The first index where $\gamma'$ differs from $\gamma$ is $r+1$, where $\gamma'_{r+1} = \pi_{r+1} > u_{r+1}$, contradicting that $\gamma$ is lexicographically largest. $\square$

### 3. Transfer matrix and factorization

Encode $R_t$ by the subset $S_t = \{j \in \{1, \dots, D\} : u_t + 2j \in R_t\} \subseteq \{1, \dots, D\}$ (represented as a $D$-bit integer $s \in \{0, \dots, 2^D - 1\}$ where bit $j-1$ indicates $j \in S_t$).

Let $\mathcal{F}_t$ be the $\sigma$-algebra of all edges between times $0$ and $t$. Then $S_t$ is $\mathcal{F}_t$-measurable, and $(\mathbf{1}_{\mathcal{G}_t(\gamma)}, S_{t+1})$ depends only on $S_t$, $\sigma_t$, and edges in the single time slice $[t, t+1]$. Moreover, inside $[t, t+1]$, the following edges are all pairwise distinct:
- the path edge $(u_t, t) \to (u_{t+1}, t+1)$;
- the blocking edge $(u_t + 2, t) \to (u_{t+1}, t+1)$ (when $\sigma_t = +1$ and $1 \in S_t$);
- the edges into $y_j = u_{t+1} + 2j$ for $j = 1, \dots, D$ (distinct heads, all strictly greater than $u_{t+1}$, and for each $y_j$ the two possible tails $y_j \pm 1$ are distinct).

Hence, with $q = 1 - p$:
- For $\sigma_t = -1$: $\mathbb{P}(\mathcal{G}_t \mid \mathcal{F}_t) = p$, and conditioned on $\mathcal{G}_t$ and $S_t$, the indicators $Y_j = \mathbf{1}_{j \in S_{t+1}}$ are mutually independent Bernoulli random variables with $\mathbb{P}(Y_j = 0) = q^{d_j^-}$, where $d_j^- = \mathbf{1}_{j-1 \in S_t \cup \{0\}} + \mathbf{1}_{j \in S_t}$.
- For $\sigma_t = +1$: $\mathbb{P}(\mathcal{G}_t \mid \mathcal{F}_t) = p\, q^{\mathbf{1}_{1 \in S_t}}$, and conditioned on $\mathcal{G}_t$ and $S_t$, the indicators $Y_j = \mathbf{1}_{j \in S_{t+1}}$ are mutually independent Bernoulli random variables with $\mathbb{P}(Y_j = 0) = q^{d_j^+}$, where $d_j^+ = \mathbf{1}_{j \in S_t} + \mathbf{1}_{j+1 \in S_t}$ (with $D+1 \notin S_t$).

Define the $2^D \times 2^D$ nonnegative matrix $M_D(p)$ by
$$M_D(p)[s, s'] = \sum_{\sigma \in \{-1, +1\}} \mathbb{P}(\mathcal{G}_t \text{ and } S_{t+1} = s' \mid S_t = s, \sigma_t = \sigma).$$
By the Soundness Lemma and backward induction using the tower property on $\mathcal{F}_{T-1}, \dots, \mathcal{F}_0$, for any strictly positive vector $V \in \mathbb{R}_{>0}^{2^D}$ and every $T \ge 0$:
$$\mathbb{E}[|C_T|] \le \sum_{\gamma} \mathbb{P}\!\left(\bigcap_{t=0}^{T-1} \mathcal{G}_t(\gamma)\right) \le \frac{1}{\min_s V[s]} \sum_{\gamma} \mathbb{E}\!\left[\mathbf{1}_{\bigcap_{t=0}^{T-1} \mathcal{G}_t(\gamma)}\, V[S_T]\right] = \frac{(M_D(p)^T V)[0]}{\min_s V[s]}.$$

**Corollary (Subharmonic certificate).** If there exists a strictly positive vector $V \in \mathbb{R}_{>0}^{2^D}$ such that $(M_D(p) V)[s] < V[s]$ for every $s \in \{0, \dots, 2^D - 1\}$, then $\lambda = \max_s \frac{(M_D(p) V)[s]}{V[s]} < 1$, so $\mathbb{E}[|C_T|] \le \frac{V[0]}{\min_s V[s]} \lambda^T \to 0$ as $T \to \infty$, hence $\theta(p) = 0$ and $p_c \ge p$.

### 4. Exact $O(D \cdot 2^D)$ butterfly factorization

For each step direction $\sigma$, evaluating $(M_D^{(\sigma)} v)(x_0, \dots, x_{D-1}) = \sum_y \prod_{k=0}^{D-1} P(y_k \mid \text{neighbors}(x))\, v(y)$ integrates out the output bits $y_k$ sequentially (using $0$-based indexing $k = 0, \dots, D-1$ corresponding to $j = k + 1$):
- For $\sigma = -1$: $y_k$ depends only on $(x_{k-1}, x_k)$ with $x_{-1} = 1$, so integrating $y_0, y_1, \dots, y_{D-1}$ in increasing order replaces $y_k$ with $x_k$ in place while reading $x_{k-1}$ from bit $k-1$.
- For $\sigma = +1$: $y_k$ depends only on $(x_k, x_{k+1})$ with $x_D = 0$, so integrating $y_{D-1}, \dots, y_0$ in decreasing order replaces $y_k$ with $x_k$ in place while reading $x_{k+1}$ from bit $k+1$.

Finally, $M_D(p) v$ combines the two branches with weights $p$ (for $\sigma = -1$) and $p q^{x_0}$ (for $\sigma = +1$).

## Error Analysis (Exact Integer Verification)

`run.py` runs two completely separated phases at $p = 637/1000$ and $D = 17$ ($2^{17} = 131{,}072$ states):

1. **Candidate search (untrusted floating point).** `find_candidate_vector` performs warm-started power iteration from $D = 10$ to $D = 17$ in IEEE-754 double precision to produce a candidate vector $v$. No correctness claim depends on this phase.
2. **Exact integer certificate check (trusted decision).** With integer scale $B = 2^{80}$, `run.py` forms strictly positive integers $V[s] = \max(1, \operatorname{round}(v[s] \cdot B)) \in \mathbb{Z}_{>0}$, computes exact integer ceiling upper bounds on every transition probability factor via `ceil_div(num, den) = (num + den - 1) // den`:
   - $P_u = \lceil 637 B / 1000 \rceil \ge p B$,
   - $Q_u = \lceil 363 B / 1000 \rceil \ge q B$,
   - $Q_{2,u} = \lceil 363^2 B / 1000^2 \rceil \ge q^2 B$,
   - $P_{2,u} = \lceil (1000^2 - 363^2) B / 1000^2 \rceil \ge (1 - q^2) B$,
   - $PQ_u = \lceil 637 \cdot 363 B / 1000^2 \rceil \ge p q B$,

   and evaluates `W = mv_int_upper(D, 637, 1000, V, B)` using only exact Python arbitrary-precision integer addition, multiplication, and ceiling division `(x + B - 1) // B`.

Because $V[s] \ge 0$ and every elementary weight is nonnegative and upper-bounded, each $2 \times 2$ butterfly stage satisfies $A^{(k+1)}[s] \ge (T_k A^{(k)})[s]$ pointwise, and by induction $W[s] \ge (M_D(p) V)[s]$ holds **without any rounding error gap** for every $s \in \{0, \dots, 2^{17} - 1\}$.

The program outputs `{"interval": ["637/1000", "1"]}` if and only if $V[s] > 0$ and $W[s] < V[s]$ for every $s$ (verified in exact rational arithmetic using `fractions.Fraction`). There are no floating-point operations, truncations, or external libraries anywhere in the certification decision.

## Independent Verification of the Formula

The matrix recursion was cross-checked for $D = 1, 2, 3$ and $T = 3$ against exact brute-force enumeration of all $2^{12} = 4096$ edge configurations on the diagonal lattice, agreeing identically as exact rationals. For $T = 1, \dots, 6$ and $D = 1, \dots, 4$, $(M_D(p)^T \mathbf{1})[0]$ agrees identically with exact $\mathbb{E}[|C_T|]$ for all $T \le 2D + 1$ and strictly upper-bounds it thereafter.
