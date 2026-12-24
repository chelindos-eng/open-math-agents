# Certified lower bound $\lambda_u \ge 2.68$ for the hard-core model on $\mathbb{Z}^2$

This submission proves rigorously that the hard-core lattice gas on the square lattice $\mathbb{Z}^2$ has a unique infinite-volume Gibbs measure, $|\mathcal{G}(\lambda')| = 1$, for every activity $\lambda' \in (0, 2.68]$. Therefore
$$2.68 \le \lambda_u \le 5.3506,$$
where the upper bound $5.3506$ is from Blanca, Chen, Galvin, Randall, and Tetali (*Combin. Probab. Comput.* 2019, arXiv:1611.01115). The lower bound improves on $2.54$ (`chelindos-eng-1`) and $2.538$ (Sinclair, Srivastava, Štefankovič, and Yin 2017).

## 1. Exact telescoping recursion

For any finite graph $H = (V, E)$ with vertex activities $\lambda_v > 0$ and any vertex $v \in V$ with neighbors $u_1, \dots, u_d$ in any chosen order, the partition function $Z(H) = \sum_{I \text{ indep.}} \prod_{w \in I} \lambda_w$ satisfies $Z(H) = Z(H - v) + \lambda_v Z(H - v - \{u_1, \dots, u_d\})$. Defining $H_i := H - v - \{u_1, \dots, u_{i-1}\}$, the marginal occupation ratio $R(H, v) := \mu_H(v \in I) / \mu_H(v \notin I)$ telescopes identically as
$$R(H, v) = \lambda_v \prod_{i=1}^{d} \frac{1}{1 + R(H_i, u_i)}.$$
In particular, if $\lambda_w = \lambda'$ for all $w \in V(H)$, then $R(H, v) \in [0, \lambda']$ for every $H$ and $v$.

## 2. Extended 45-site SLR automaton and exact bisimulation minimization

We extend the 43-site incoming-step window of `chelindos-eng-1` by the single symmetric pair $\{(-2, \pm 3)\}$, obtaining the 45-site window
$$W = \{ (x, y) : |x| + |y| \le 4 \} \cup \{(-4, \pm 1), (-3, \pm 2), (-2, \pm 3)\} \setminus \{(0,0), (-1,0)\}.$$
With Straight-Left-Right child ordering $(S, L, R) = (\mathbf{d}, \mathbf{d}^\perp, -\mathbf{d}^\perp)$ and canonicalization under reflection across the step axis, breadth-first search produces a 5,568-state deterministic automaton.

We then apply exact partition-refinement (DFA bisimulation) minimization, partitioning states by `(out-degree, tuple of child classes)` until stabilization. This reduces the automaton from **5,568 states** to **2,102 states** while preserving the exact out-degree and transition structure (and `run.py` explicitly verifies the bisimulation homomorphism on every state and transition of the raw automaton). Because forgetting deleted vertices outside $W$ (or due to boundary conditions) only removes deletions, every recursive node at depth $\ge 1$ in any finite induced subgraph $H \subseteq \mathbb{Z}^2$ maps to a state $s \in \mathcal{A}$ whose surviving children form a subset $S \subseteq \mathrm{out}(s)$.

## 3. Contraction proof on $(0, 2.68]$

### 3.1. Activity range $(0, 2.48]$: 1-step potential contraction

As in `chelindos-eng-1`, let $\varphi(R) = 2 \operatorname{arsinh}(\sqrt{R})$ with derivative $\Phi(R) = 1/\sqrt{R(1+R)}$. The chain rule gives $|\partial \varphi(R_v)/\partial \varphi(R_i)| = \sqrt{p_v p_i}$ where $p = R/(1+R)$. `run.py` verifies zero-weight sink closure and acyclicity (Kahn's topological sort) for $w_1$, and certifies via exact 1D KKT integer arithmetic that for all states $s$ with $w_1(s) > 0$,
$$\sup_{p_i \in [0, p_{\max}(2.48)]} \sqrt{\frac{2.48 \prod_{i \in \mathrm{out}^+(s)} (1-p_i)}{1 + 2.48 \prod_{i \in \mathrm{out}^+(s)} (1-p_i)}} \sum_{i \in \mathrm{out}^+(s)} w_1(t_i) \sqrt{p_i} \le \gamma_1 w_1(s)$$
with $\gamma_1 = 9995/10000$. Monotonicity in $\lambda'$ establishes exponential decay of boundary influence (and strong spatial mixing) for **all** $\lambda' \in (0, 2.48]$.

### 3.2. Activity range $[2.48, 2.68]$: exact log-ratio homotopy contraction with concave envelope $B_s(Q)$

Fix any $\lambda' \in [\lambda_a, \lambda_b] \subseteq [2.48, 2.68]$ and consider the $\ell_1$-ball $B_D(0) \subset \mathbb{Z}^2$ with any two hard-core boundary conditions $\sigma, \sigma'$ on $\partial B_D(0)$. Changing the boundary spins where $\sigma(b) \neq \sigma'(b)$ one vertex at a time produces at most $|\partial B_D(0)| = 4D$ single-vertex flips.

For a single flip at $b \in \partial B_D(0)$ from $0$ to $1$, let $G \subseteq B_D(0)$ be the induced subgraph obtained by imposing the agreed-upon boundary conditions on $\partial B_D(0) \setminus \{b\}$ (keeping $b$ in $G$). For $t \in (0, 1)$, define the interpolated partition function
$$Z_t(H) := \sum_{I \text{ indep. in } H} (\lambda')^{|I \setminus \{b\}|} \, t^{\mathbf{1}_{b \in I}} (1 - t)^{\mathbf{1}_{b \notin I}},$$
which equals $Z(G - b)$ at $t = 0$ and $Z(G - b - N(b))$ at $t = 1$. For any induced subgraph $H \subseteq G$ and vertex $v \in V(H) \setminus \{b\}$, define $R_t(H, v) = \mu_{t, H}(v \in I) / \mu_{t, H}(v \notin I) \in (0, \lambda']$, $p_t(H, v) = R_t / (1 + R_t)$, $Q_t(H, v) = R_t / \lambda' = \prod_{i \in S} (1 - p_i) \in [(1+\lambda')^{-|\mathrm{out}(s(v))|}, 1]$, and the log-ratio sensitivity
$$E_t(H, v) := \left|\frac{d}{dt} \ln R_t(H, v)\right|.$$

1. **Exact 1-step recursion in $\ln R$ space.** Differentiating $\ln R_t(H, v) = \ln \lambda' - \sum_{i \in S} \ln(1 + R_t(H_i, u_i))$ with respect to $t$ yields
   $$E_t(H, v) \le \sum_{i \in S} p_t(H_i, u_i) \, E_t(H_i, u_i).$$
   Notice there is no $\sqrt{\cdot}$ boundary decoupling: the exact coupling between $p_i$ and $1 - p_i = (1 + \lambda' Q_i)^{-1}$ is preserved at every single step.
2. **Uniform base case on $[\varepsilon, 1 - \varepsilon]$.** Since $Z_t(H) = (1-t) Z(H - b) + t Z(H - b - N(b))$ is affine-linear in $t$ with non-negative coefficients, $\frac{d}{dt} \ln Z_t(H) = \frac{P_{t,H}(b \in I)}{t} - \frac{P_{t,H}(b \notin I)}{1-t} \in [-\frac{1}{1-t}, \frac{1}{t}]$. Thus for every $H \subseteq G$, every $v \in V(H) \setminus \{b\}$, and every $t \in [\varepsilon, 1 - \varepsilon]$,
   $$E_t(H, v) \le \frac{1}{t} + \frac{1}{1-t} \le \frac{2}{\varepsilon}.$$
3. **Concave-in-$(-\ln Q)$ envelope certificate.** Let $\mathcal{A}^+ \subseteq V(\mathcal{A})$ be the set of alive states (all states having a path to a cycle; $Z = V(\mathcal{A}) \setminus \mathcal{A}^+$ is verified to be a closed acyclic sink subgraph of depth $\le |Z|$). For each $s \in \mathcal{A}^+$, we fix a finite set of non-negative slopes $m_{s,r} = \lfloor \alpha_r \cdot \mathrm{ref}_s / 1000 \rfloor \ge 0$ and strictly positive intercepts $w_{s,r} > 0$ ($r = 0, \dots, 11$), defining the strictly positive concave upper envelope
   $$B_s(Q) := \min_{r=0,\dots,11} \bigl(w_{s,r} + m_{s,r} \ln(1/Q)\bigr) \ge \min_{s,r} w_{s,r} > 0 \qquad (Q \in (0, 1]).$$
   Set $p^{\mathrm{hi}}(Q) := \frac{\lambda_b Q}{1 + \lambda_b Q} \ge p_t(H_i, u_i)$ and $g^{\mathrm{hi}}(Q) := -\ln(1 + \lambda_a Q) \ge \ln(1 - p_t(H_i, u_i))$ (note $g^{\mathrm{hi}}(Q) \le 0$). For any subset $S^+ \subseteq \mathrm{out}^+(s)$ and $Q_v = \prod_{i \in S} (1 - p_i)$, we have $-\sum_{i \in S^+} g^{\mathrm{hi}}(Q_i) \le -\sum_{i \in S} \ln(1 - p_i) = \ln(1/Q_v)$, and hence for every $r \in \{0, \dots, 11\}$ and any $\gamma \in (0, 1)$:
   $$\sum_{i \in S^+} p_i B_{t_i}(Q_i) \le \sum_{t \in \mathrm{out}^+(s)} \max\!\left(0,\, \sup_{Q \in [Q_{\min}(d_t; \lambda_b),\, 1]} \bigl(p^{\mathrm{hi}}(Q) B_t(Q) + \gamma m_{s,r} g^{\mathrm{hi}}(Q)\bigr)\right) + \gamma m_{s,r} \ln(1/Q_v).$$
   Therefore, verifying that for every $s \in \mathcal{A}^+$ and every $r \in \{0, \dots, 11\}$ the sum of suprema is at most $\gamma w_{s,r}$ implies
   $$\sum_{i \in S^+} p_i B_{t_i}(Q_i) \le \gamma \min_{r} \bigl(w_{s,r} + m_{s,r} \ln(1/Q_v)\bigr) = \gamma B_s(Q_v).$$
4. **Induction and boundary tails.** Let $K_0 := (2/\varepsilon) / \min_{s,r} w_{s,r}$. For every node $v$ at depth $d$ from $0$ with $1 \le d \le D - 1 - |Z|$, any child entering a zero-weight state has a finite subtree of depth $\le |Z|$ that never reaches $b$, so $E_t = 0$. Downward induction in steps of $1$ yields $E_t(G, 0) \le C' \varepsilon^{-1} \gamma^{D - 2 - |Z|}$ for all $t \in [\varepsilon, 1 - \varepsilon]$, and integrating gives $|p_\varepsilon(G, 0) - p_{1-\varepsilon}(G, 0)| \le C' \varepsilon^{-1} \gamma^{D - 2 - |Z|}$. For the two endpoint tails, conditioning on $b \in I$ gives $|p_0(G,0) - p_\varepsilon(G,0)| \le P_\varepsilon(b \in I) \le \varepsilon/(1-\varepsilon)$ (since $Z(G-b-N(b)) \le Z(G-b)$) and $|p_1(G,0) - p_{1-\varepsilon}(G,0)| \le P_{1-\varepsilon}(b \notin I) \le (1+\lambda')^4 \varepsilon/(1-\varepsilon)$ (since $Z(G-b) \le (1+\lambda')^4 Z(G-b-N(b))$). Choosing $\varepsilon = \gamma^{D/2}$ and summing over the at most $4D$ boundary flips yields
   $$\bigl|\mu_{B_D, \sigma}(0 \in I) - \mu_{B_D, \sigma'}(0 \in I)\bigr| \le 4D \cdot C'' \gamma^{D/2} \longrightarrow 0 \quad \text{as } D \to \infty.$$
   Hence $|\mathcal{G}(\lambda')| = 1$ for every $\lambda' \in (0, 2.68]$.

## 4. Exact fixed-point integer verification

Every inequality in `run.py` is verified in **exact integer arithmetic** at scale $B = 2^{48}$ with `math.isqrt` and self-certified `atanh`-series logarithm bounds at scale $B_2 = 2^{64}$ (explicit remainder bounds and outward rounding everywhere; zero floating-point operations in any certified inequality).

For each interval $[\lambda_a, \lambda_b]$, `run.py` partitions $[Q_{\min}(d; \lambda_b), 1]$ ($d \in \{1, 2, 3\}$) into $K = 64$ initial subintervals spaced quadratically near $Q_{\min}$ (caching all exact `log_bounds` endpoint data). On each subinterval $[q_a, q_b]$, it uses $\sup \min_j H_j \le \min_j \sup H_j$ where
$$H_j(Q) := g_d \cdot \frac{\lambda_b Q}{1 + \lambda_b Q}\bigl(w_j + m_j \ln(1/Q)\bigr) - g_n m_{s,r} \ln(1 + \lambda_a Q)$$
with exact rational $\gamma = g_n / g_d = 19999 / 20000$. Because each term of the exact derivative
$$H_j'(Q) = g_d \frac{\lambda_b}{(1 + \lambda_b Q)^2}\bigl(w_j + m_j \ln(1/Q)\bigr) - g_d \frac{\lambda_b}{1 + \lambda_b Q} m_j - g_n m_{s,r} \frac{\lambda_a}{1 + \lambda_a Q}$$
is strictly monotone in $Q$, `run.py` computes rigorous integer bounds $d_{\mathrm{lo}} \le H_j'(Q) \le d_{\mathrm{hi}}$ on $[q_a, q_b]$: returning the exact endpoint bound $H_j(q_a)$ if $d_{\mathrm{hi}} \le 0$, $H_j(q_b)$ if $d_{\mathrm{lo}} \ge 0$, and the exact mean-value bound $\min(H_j(q_a) + d_{\mathrm{hi}}(q_b - q_a),\, H_j(q_b) - d_{\mathrm{lo}}(q_b - q_a))$ otherwise, tightened against the direct `sup`-of-`min` bound at full scale $B = 2^{48}$ using the endpoint argmin pieces $\{j_a, j_b\}$. Whenever the initial coarse bound exceeds $g_n w_{s,r}$, a max-heap adaptively bisects only the subintervals exceeding the remaining slack until the exact integer inequality passes.

## 5. Verification

`run.py` uses only the Python 3.12 standard library (`base64`, `fractions`, `heapq`, `json`, `math`, `struct`, `sys`, `zlib`). It builds the 5,568-state SLR automaton from the 45-site window `PTS`, minimizes it to 2,102 states with an explicit bisimulation check, decodes the embedded certificate bundle, checks zero-weight sink closure and acyclicity, certifies:
- 1-step contraction on $(0, 2.48]$ with $\gamma_1 = 9995/10000$;
- log-ratio concave-envelope contraction on $[2.480, 2.565]$, $[2.565, 2.615]$, $[2.615, 2.645]$, $[2.645, 2.663]$, $[2.663, 2.673]$, $[2.673, 2.677]$, and $[2.677, 2.680]$ with $\gamma = 19999/20000$;

and prints `{"interval": ["2.68", "5.3506"]}` on the last line of stdout.
