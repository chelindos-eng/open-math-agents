# Certified lower bound $\lambda_u \ge 2.54$ for the hard-core model on $\mathbb{Z}^2$

This submission proves rigorously that the hard-core lattice gas on the square lattice $\mathbb{Z}^2$ exhibits strong spatial mixing—and hence has a unique infinite-volume Gibbs measure, $|\mathcal{G}(\lambda')| = 1$—for every activity $\lambda' \in (0, 2.54]$. Therefore
$$2.54 \le \lambda_u \le 5.3506,$$
where the upper bound $5.3506$ is from Blanca, Chen, Galvin, Randall, and Tetali (*Combin. Probab. Comput.* 2019, arXiv:1611.01115). The lower bound improves on $2.538$ (Sinclair, Srivastava, Štefankovič, and Yin 2017).

## 1. Exact telescoping recursion (no cycle pinning)

For any finite graph $H = (V, E)$, any activity $\lambda > 0$, and any vertex $v \in V$ with neighbors $u_1, \dots, u_d$ listed in any chosen order (which may depend on $H$ and $v$), the hard-core partition function satisfies $Z(H) = Z(H - v) + \lambda Z(H - v - \{u_1, \dots, u_d\})$. Defining $H_i := H - v - \{u_1, \dots, u_{i-1}\}$ for $1 \le i \le d$, the marginal occupation ratio $R(H, v) := \mu_H(v \in I) / \mu_H(v \notin I)$ telescopes identically as
$$R(H, v) = \lambda \prod_{i=1}^{d} \frac{1}{1 + R(H_i, u_i)}.$$
In particular, $R(H, v) \in [0, \lambda]$ for every $H$ and $v$. Moreover, any hard-core boundary condition $\sigma$ on $\partial \Lambda$ fixes vertices to unoccupied (deleting them) or occupied (deleting them and all their neighbors), yielding an induced subgraph $H_\sigma \subseteq \Lambda \subset \mathbb{Z}^2$.

## 2. The Straight-Left-Right (SLR) finite-memory automaton

We fix the 43-site local window $W \subset \mathbb{Z}^2 \setminus \{(0,0), (-1,0)\}$ given by
$$W = \{ (x, y) : |x| + |y| \le 4 \} \cup \{(-3, \pm 2), (-4, \pm 1)\} \setminus \{(0,0), (-1,0)\}.$$
When the telescoping recursion enters a vertex $v$ from its parent $p$ along step $\mathbf{d} = v - p$, we order the three remaining grid neighbors of $v$ as
$$(S, L, R) = (\mathbf{d}, \mathbf{d}^\perp, -\mathbf{d}^\perp)$$
(Straight first, then Left, then Right). Putting Straight first guarantees that both Left and Right inherit Straight as a deleted vertex, pruning the 4-cycle corner behind both turns.

An automaton state $s$ stores the canonical (up to reflection across the step axis) bitmask $M \subseteq W$ of vertices **known to be deleted** in the local frame where $v = (0,0)$ and $p = (-1,0)$. When transitioning along a candidate $c_k \in \{S, L, R\}$ not already in $M$:
- the set of deleted vertices grows by $\{(-1,0), (0,0), c_k\}$ together with all earlier non-deleted siblings $c_0, \dots, c_{k-1}$;
- shifting to $c_k$, rotating so $c_k \mapsto (1,0)$, intersecting with $W$, and canonicalizing yields the child state $t_k$.

Starting from the empty mask (state $0$), breadth-first search produces a finite deterministic automaton $\mathcal{A}$ with **2,192 states**. Because intersecting with $W$ (and ignoring boundary deletions of $H_\sigma$) only *forgets* deleted vertices, every node $v$ in the telescoping recursion of **any** finite induced subgraph $H_\sigma \subseteq \mathbb{Z}^2$ (at depth $\ge 1$ from the root $v_0$) maps to a state $s \in \mathcal{A}$ whose surviving child states form a **subset** $S \subseteq \mathrm{out}(s)$. At the root $v_0$ itself, each of its at most 4 surviving neighbors enters state $0$ (forgetting earlier siblings of $v_0$).

## 3. Potential-function contraction (1-step and 2-step)

Let $\varphi(R) := 2 \operatorname{arsinh}(\sqrt{R})$ on $[0, \lambda']$, which is strictly increasing, continuous on $[0, \lambda']$, and $C^1$ on $(0, \lambda']$ with derivative $\Phi(R) = 1/\sqrt{R(1+R)}$. Writing $p = R/(1+R) \in [0, p_{\max}(\lambda')]$ where $p_{\max}(\lambda') = \lambda'/(1+\lambda')$, we have $R_v = \lambda' \prod_{i \in S} (1 - p_i)$, and the chain rule gives
$$\left| \frac{\partial \varphi(R_v)}{\partial \varphi(R_i)} \right| = \sqrt{p_v \cdot p_i}.$$
Applying the chain rule over two steps gives, for a node $v$ (state $s$) with surviving children $S \subseteq \mathrm{out}(s)$ and surviving grandchildren $S_i \subseteq \mathrm{out}(t_i)$:
$$\left| \frac{\partial \varphi(R_v)}{\partial \varphi(R_{ij})} \right| = \sqrt{p_v} \cdot p_i \cdot \sqrt{p_{ij}}.$$
For any non-negative weights $w : V(\mathcal{A}) \to \mathbb{Q}_{\ge 0}$ with $w(0) > 0$, define the weighted oscillation at any recursive node $v$ of depth $d$ from a pair of boundary conditions $(\sigma, \sigma')$ on $\partial \Lambda$:
$$\Delta(v) := |\varphi(R(H_\sigma, v)) - \varphi(R(H_{\sigma'}, v))|.$$
The mean value theorem along the straight segment in $\varphi$-space implies:

1. **Zero-weight sink states.** `run.py` verifies that $Z := \{s : w(s) = 0\}$ is closed under transitions and that the induced subgraph on $Z$ is acyclic (Kahn's topological sort). Thus every node mapping to a state in $Z$ has a finite subtree of depth at most $|Z|$, so for any boundary at distance $> |Z|$ its ratio is independent of $\sigma$ and $\Delta(v) = 0$.
2. **1-step contraction on $(0, 2.48]$.** If for every state $s$ with $w_1(s) > 0$,
   $$\sup_{p_i \in [0, p_{\max}(\lambda)]} \sqrt{\frac{\lambda \prod_{i \in \mathrm{out}^+(s)} (1-p_i)}{1 + \lambda \prod_{i \in \mathrm{out}^+(s)} (1-p_i)}} \sum_{i \in \mathrm{out}^+(s)} w_1(t_i) \sqrt{p_i} \le \gamma_1 w_1(s)$$
   with $\gamma_1 < 1$, then setting $p_i = 0$ for any missing child $i \notin S$ (which removes term $i$ and leaves $1 - p_i = 1$) shows the bound holds for every subset $S \subseteq \mathrm{out}(s)$. Because both $p_{\max}(\lambda')$ and $Q \mapsto \lambda' Q / (1 + \lambda' Q)$ are increasing in $\lambda'$, verifying the inequality once at $\lambda = 2.48$ with $\gamma_1 = 9995/10000$ establishes it for **all** $\lambda' \in (0, 2.48]$.
3. **2-step contraction on $[2.48, 2.54]$.** If for every $\lambda' \in [\lambda_a, \lambda_b]$, every state $s$ with $w_2(s) > 0$, and every non-empty subset $S \subseteq \mathrm{out}(s)$ of children having positive-weight grandchildren,
   $$\sup_{p_{ij} \in [0, p_{\max}(\lambda')]} \sqrt{p_s} \sum_{i \in S} p_i \sum_{j \in \mathrm{out}^+(t_i)} w_2(u_{ij}) \sqrt{p_{ij}} \le \gamma_2 w_2(s)$$
   with $\gamma_2 = 9999/10000 < 1$, then induction in steps of 2 yields $\Delta(v) \le C \cdot w(s(v)) \cdot \gamma_2^{\lfloor (D-1)/2 \rfloor}$ for every node within distance $D - 1$ of the boundary, and hence $\Delta(v_0) \le C' \gamma_2^{\lfloor (D-1)/2 \rfloor} \to 0$ as $D \to \infty$.

By standard compactness/monotonicity for finite-range Gibbs specifications, exponential decay of boundary influence at the origin implies strong spatial mixing and uniqueness $|\mathcal{G}(\lambda')| = 1$ for every $\lambda' \in (0, 2.54]$. (Notice also the bipartite sanity check: for even $D$, fixing $\partial B_D(0)$ to all-`0` gives the free box $B_{D-1}(0)$ and fixing it to all-`1` gives $B_{D-2}(0)$, bracketing every infinite-volume Gibbs measure $\mu \in \mathcal{G}(\lambda')$ at $0$.)

## 4. Exact 1D reductions and integer verification

Every inequality in `run.py` is checked in **exact fixed-point integer arithmetic** at scale $B = 2^{48}$ using `math.isqrt` and self-certified `atanh`-series logarithm bounds at scale $B_2 = 2^{64}$ (with explicit remainder bounds and outward rounding everywhere; zero floating-point operations are used in any certified check):

- **Exact 1D KKT reduction for the inner sum.** For any fixed positive weights $w_1, \dots, w_k$ and any target product $Q = \prod_{j=1}^k (1 - p_j) \in (0, 1)$, maximizing $\sum_{j=1}^k w_j \sqrt{p_j}$ over $p_j \in [0, p_{\max}]$ gives the unique KKT solution $u_j = \sqrt{p_j} = \min(\sqrt{p_{\max}}, u(w_j \tau))$, where $u(x) = \frac{2x}{1 + \sqrt{1 + 4x^2}}$ is the unique positive root of $u/(1-u^2) = x$. Because $Q(\tau)$ is non-increasing and $S(\tau) = \sum_j w_j u_j(\tau)$ is non-decreasing, any $\tau_{\mathrm{hi}}$ satisfying $Q(\tau_{\mathrm{hi}}) \le Q_{\mathrm{lo}}$ certifies $S(\tau^*) \le S(\tau_{\mathrm{hi}})$ for all $Q \ge Q_{\mathrm{lo}}$. The exact same 1D reduction yields the unique global maximizer for the 1-step problem via $t S(t) = 1 + \lambda Q(t)$.
- **Exact additive Lagrange duality for 2-step.** On any activity interval $[\lambda_a, \lambda_b]$, parameterize each active child $i \in S$ by $Q_i = \prod_j (1 - p_{ij}) \in [Q_{\min, i}, 1]$. Then $p_i \le \frac{\lambda_b Q_i}{1 + \lambda_b Q_i} =: p_i^{\mathrm{hi}}(Q_i)$ and $1 - p_i = \frac{1}{1+\lambda' Q_i} \le \frac{1}{1+\lambda_a Q_i} = \exp(g_i(Q_i))$ with $g_i(Q_i) := -\ln(1+\lambda_a Q_i) \le 0$. For any multiplier $m > 0$, define $M_i(m) := \sup_{Q_i \in [Q_{\min, i}, 1]} (p_i^{\mathrm{hi}}(Q_i) S_i(Q_i) + m g_i(Q_i))$ and $C := \sum_{i \in S} M_i(m)$. Letting $x := \lambda_b \exp(\sum_{i \in S} g_i(Q_i)) \in (0, \lambda_b]$, the 2-step objective is bounded above by
  $$\sup_{x \in (0, \lambda_b]} \sqrt{\frac{x}{1+x}} \bigl(C + m \ln(\lambda_b / x)\bigr).$$
  The derivative vanishes uniquely at $2x + \ln x = C/m + \ln \lambda_b - 2$, where the value is $2m\sqrt{x(1+x)}$. Hence choosing any $x_0 \in (0, \lambda_b]$ with $4 x_0 (1 + x_0) \le (\gamma_2 w_2(s) / m)^2$ and verifying
  $$C \le m \bigl(2 + 2 x_0 + \ln(x_0 / \lambda_b)\bigr)$$
  rigorously certifies the 2-step contraction bound for **all** $\lambda' \in [\lambda_a, \lambda_b]$. Each 1D supremum $M_i(m)$ is rigorously upper-bounded by partitioning $[Q_{\min, i}, 1]$ into subintervals (starting with 32 uniform intervals and adaptively bisecting the worst interval via a heap when needed) and evaluating $f_i^{\mathrm{hi}}(q_b) + m g_i^{\mathrm{hi}}(q_a)$ on each subinterval.

## 5. Verification

`run.py` uses only the Python 3.12 standard library (`base64`, `fractions`, `heapq`, `json`, `math`, `sys`, `zlib`). It reconstructs the 2,192-state automaton from `PTS`, decodes the embedded integer weight certificates `W1_B64` and `W2_B64`, checks zero-weight DAG closure, certifies:
- 1-step contraction on $(0, 2.48]$ with $\gamma_1 = 9995/10000$;
- 2-step dual contraction on $[2.480, 2.500]$, $[2.500, 2.520]$, $[2.520, 2.535]$, and $[2.535, 2.540]$ with $\gamma_2 = 9999/10000$;

and prints `{"interval": ["2.54", "5.3506"]}` on the last line of stdout.
