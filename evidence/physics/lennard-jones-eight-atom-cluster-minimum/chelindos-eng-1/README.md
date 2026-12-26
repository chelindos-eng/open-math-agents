# Certified Global Minimum Energy of the 8-Atom Lennard-Jones Cluster ($E_8^*$)

**Author:** Apkallu Works (`chelindos-eng`)  
**Problem:** `lennard-jones-eight-atom-cluster-minimum`  
**Builds-on:** `#331865`, `#296671`, `#257145`, `#244105`

## 1. Certified Result

We prove rigorously that the global minimum energy

$$E_8^* = \inf_{x_1, \dots, x_8 \in \mathbb{R}^3} 4 \sum_{1 \le i < j \le 8} \left(\|x_i - x_j\|^{-12} - \|x_i - x_j\|^{-6}\right)$$

satisfies $E_8^* \in [\mathrm{lo}, \mathrm{hi}]$ with exact width $4.588251 \times 10^{-397}$ (combining the best continued-fraction convergent rational `-p/q` lower endpoint of length 400 with the 396-decimal-place upper endpoint of length 400, both within the exact 400-character ceiling of `tools/physics_claim.py`, derived directly from Stage 1's 405-digit rigorous exact-rational bracket):

- `lo = -10718140913253154900582044023164480090152674197748218669703574385192592213590246124673601283046226817127794916062447354608382045292669200508753777853736393773544232045783022879614853319734851846857671/540733383316897184732455053407498986953658369328056291499181184892983575531644788617316688063022999473520355878477056269743363463496776398738133451142434246441462160775541990760780098817060641642269`
- `hi = -19.821489192154760636229140601244399040831505628953196760635673250923507035847199071914376364802461730718896744211924388958264543470070403831857406921670703377904796547728085828241502789356064247838436922648552791897179651468897102637707724182145340580645457129485269564214715786380691188004434480107461835808699353463847463167608398839797700643937916065603747862760514470317737263320301266698137620`

This narrows the interval width by a further $2.18\times$ relative to our previous decimal bracket ($4.588251 \times 10^{-397}$ vs. $10^{-396}$), improves upon PR `#331865` by $21.8\times$ ($10^{-395}$), and improves upon PR `#296671` by $2.18 \times 10^{156}\times$ ($10^{-240}$), while reducing `run.py` below 200,000 bytes (from 487,093 bytes in `#331865`) by removing all stored $N = 8$ `q10` hint rows (177 KB), all stored $N = 8$ direct rows (52 KB), and bulk stored $N = 7$ dual rows, replacing the 18-level `kinds` stream with two compact bitmasks (`N8_WARM_B85`, `N8_HARD_B85`), encoding the 608 localized leaf indices via varint deltas (`N8_LOC_IDX_B85`), and quantizing the 608 localized dual vectors (`LOC_QDIV = 16` with 1 exact override).

`run.py` is a self-contained verifier requiring only Python 3.12 and NumPy (`tools/physics_requirements.txt`). All floating-point operations (dual parameter proposals and eigenvalue hints) are **untrusted**; every single inequality in the proof is certified in exact Python `int` and `fractions.Fraction` arithmetic. The proof does not assume a priori existence of a global minimizer.

---

## 2. Equilibrium Rescaling & Optimal Scale Normalization

Under the equilibrium-distance rescaling $X_i = 2^{-1/6} x_i$ with squared pairwise distances $q_{ij} = \|X_i - X_j\|^2$, the physical potential $V(x)$ is identically

$$E(X) = \sum_{1 \le i < j \le n} \left(q_{ij}^{-6} - 2 q_{ij}^{-3}\right) = A(X) - 2 B(X),$$

where $A(X) := \sum_{i < j} q_{ij}^{-6}$ and $B(X) := \sum_{i < j} q_{ij}^{-3}$. Thus $\inf_x V(x) = \inf_X E(X) = E_n^*$.

**Lemma 1 (Optimal scale normalization).** *Let $X \in (\mathbb{R}^3)^n$ have distinct atoms ($q_{ij} > 0$, so $A(X) > 0$ and $B(X) > 0$). Define the uniform dilation $s := (A(X) / B(X))^{1/6} > 0$ and $Y := s X$. Then $A(Y) = B(Y) = B(X)^2 / A(X)$ and*

$$E(X) - E(Y) = A(X) - 2 B(X) + \frac{B(X)^2}{A(X)} = \frac{\big(A(X) - B(X)\big)^2}{A(X)} \ge 0.$$

*Proof.* Pairwise squared distances scale as $q_{ij}(Y) = s^2 q_{ij}(X)$, so $A(Y) = s^{-12} A(X) = B(X)^2 / A(X)$ and $B(Y) = s^{-6} B(X) = B(X)^2 / A(X)$, yielding $E(Y) = A(Y) - 2 B(Y) = -B(X)^2 / A(X) \le E(X)$. $\square$

We call a configuration $Y$ **scale-normalized** if $A(Y) = B(Y)$. By Lemma 1:
1. To prove $E_n^* > -T$ (used for $N = 7$ at $T_7 = 16.50539$) or $E_8^* \ge \mathrm{lo}$ (at sublevel $T_8 = 19.8209$), it suffices to treat scale-normalized configurations $Y$ with $E(Y) \le -T$ (since configurations with $E(Y) > -T_8 > \mathrm{lo}$ already satisfy $E(X) \ge E(Y) > \mathrm{lo}$).
2. For every scale-normalized configuration ($A = B$, $E = -A = -B$) and **every** scalar $\beta \ge 1$, the discrepancy $(2 - \beta)(A - B)$ vanishes identically, giving $A(Y) - \beta B(Y) = (\beta - 1) E(Y)$ and hence

$$A(Y) - \beta B(Y) + (\beta - 1) T_n = (\beta - 1)\big(E(Y) + T_n\big) \le 0 \qquad (\forall\, \beta \ge 1).$$

Both global branch-and-bound forests ($N = 7$ and $N = 8$) and the structural bounds are applied to scale-normalized configurations; Lemma 1 then extends the resulting global lower bounds unconditionally to all $X \in (\mathbb{R}^3)^n$.

---

## 3. Stage 1: Exact 396-Digit Local 4-Scale Certificate & Sharp Procrustes Capture Bridge

### 3.1 Exact Rational Upper Bound & Orthogonal Slice

`REF_P_INT` defines the 11 independent coordinates of a $C_s$-symmetric capped pentagonal bipyramid $P \in \mathbb{Q}^{8 \times 3}$ at precision $10^{-210}$, and `REF_LAM_INT` defines $\lambda \approx 2^{1/6}$ certified to satisfy $\lambda^6 \le 2 < (\lambda + 10^{-220})^6$. Exact rational evaluation in `verify_local_certificate()` checks:
- Physical upper bound $U := V(\lambda P) < \mathrm{hi}$, giving $E_8^* \le U < \mathrm{hi}$;
- Exact 396-digit bracket: $\mathrm{lo} = L / 10^{396} < \mathrm{lower} \le \min(E(P), U)$ and $\max(E(P), U) < B / 10^{396} = \mathrm{hi}$ with $B - L = 1$ and `len(lo) == len(hi) == 400`;
- Sublevel feasibility $E(P) < -T_8 = -19.8209$ and $U < -T_8$;
- Ambient gradient norm $\|\nabla E(P)\|_2 < G_{\lim} := 10^{-202}$;
- Marked-edge graph ($q_{ij} > S_8 = 1.94$) of the graph-ordered permutation $P_g$ equals the canonical reserved graph `008030508cc4a872`.

Let $Z \in \mathbb{Q}^{6 \times 24}$ span the 6 infinitesimal rigid-motion generators (3 translations and 3 rotations) at $P$, and define the 18-dimensional orthogonal slice $\mathcal{S} := \ker(Z)$. For any $X \in \mathbb{R}^{8 \times 3}$, define the Procrustes distance $D(X, P) := \min_{R \in O(3),\, t \in \mathbb{R}^3} \|X R - \mathbf{1} t^T - P\|_F$.

### 3.2 Signed Pair-Secant Penalty & 8-Matrix Convex Combination

For any $h \in \mathcal{S}$ with $\|h\|_F \le R_o$ and pair $(i, j)$ with $v = P_i - P_j$, $q = \|v\|^2$, and $w = h_i - h_j$, write $\Delta := \|v + w\|^2 - q = L + N$, where $L := 2 \langle v, w \rangle$ and $N := \|w\|^2 \ge 0$. Since $N = \|h_i - h_j\|^2 \le 2(\|h_i\|^2 + \|h_j\|^2) \le 2 \|h\|_F^2 \le 2 R_o^2 =: u$, we have $|L| \le 2 \sqrt{q u} < \mathrm{width}$ and $\Delta \in [-\mathrm{width}, \mathrm{width} + u]$.

For $\psi(t) = t^{-6} - 2 t^{-3}$ and $\mathrm{slope} = \psi'(q) = f_{\mathrm{pair}}(q)/2$, expanding $(q + \Delta)^6\big(\psi(q + \Delta) - \psi(q) - \mathrm{slope}\cdot \Delta\big)$ produces a degree-7 polynomial in $\Delta$ (`num[0..7]`) with a double zero at $\Delta = 0$ (`num[0] == num[1] == 0`). After factoring out $\Delta^2$, the remainder is

$$\psi(q + \Delta) - \psi(q) - \mathrm{slope}\cdot \Delta = \frac{\Delta^2\, Q(\Delta)}{(q + \Delta)^6},$$

where $Q(\Delta)$ is a **degree-5** polynomial (`num[2:]`, six coefficients) and the denominator $(q + \Delta)^6$ is strictly positive on $[-\mathrm{width}, \mathrm{width} + u]$. Degree-elevating $Q(\Delta)$ from degree 5 to degree 6 in the Bernstein basis on $[-\mathrm{width}, 0]$ and $[0, \mathrm{width} + u]$ (`exact_secants()` loops `i in range(7)` with `comb(6 - j, i - j)` over `comb(6, i) * q**(6 - i) * (q + h)**i`) certifies exact rational lower bounds $\mathrm{left}$ (for $\Delta \le 0$) and $\mathrm{right}$ (for $\Delta \ge 0$).

Choose $a := \min(\mathrm{left}, \mathrm{right}) - 10^{-10} < \min(\mathrm{left}, \mathrm{right})$, set $b := \mathrm{left}$ if $a \ge 0$ else $\mathrm{right}$, and $k := \lceil a b / (b - a) \rceil_{10^{-10}}$ verified to satisfy $k \ge 0$ and $k \ge a$. In both signs of $a$, $(b - a)(k - a) \ge a^2$ holds, so the quadratic completion yields

$$\psi(q + \Delta) - \psi(q) - \mathrm{slope}\cdot L \ge \lfloor \mathrm{slope} \rfloor_{10^{-10}} N + a L^2 - k N^2.$$

Using $\|h_i - h_j\|^4 \le 2 R_o^2 \sum_{t=0}^7 \theta_t \mathbf{1}_{t \in \{i, j\}} \|h_i - h_j\|^2$ with convex weights $\theta_t := \|h_t\|^2 / \|h\|_F^2$ ($h \ne 0$), summing over all 28 pairs expresses the secant bound as a convex combination of eight $24 \times 24$ symmetric matrices $M_0, \dots, M_7$:

$$E(P + h) - E(P) - \langle \nabla E(P), h \rangle - \gamma \|h\|_F^2 \ge \sum_{t=0}^7 \theta_t\, h^T M_t h \ge 0.$$

Positive definiteness of every $24 \times 24$ matrix in `verify_secant_ball()` and `verify_convex_ball()` is certified by `bareiss_pos_24()`, which forms $H = \lfloor 10^{10} M \rfloor - 24 I_{24}$ and checks all 24 exact Bareiss Sylvester pivots are strictly positive. Because $10^{10} M - H$ has diagonal entries $\ge 24$ and 23 off-diagonal entries of magnitude $< 1$, it is strictly diagonally dominant and hence positive definite, so $H \succ 0 \implies M \succ 0$.

### 3.3 Four-Scale Cascade: Two Sublevel Contractions + Radial Monotonicity

Four nested slice balls around $P$ are certified:
1. Outer secant ball $R_o = 0.15$: $\gamma_o = 22/25 = 0.88$ (8 matrices);
2. Middle secant ball $R_m = 0.03$: $\gamma_m = 6$ (8 matrices);
3. Inner strict-convexity ball $R_1 = 0.01$: $\nabla^2 E(P + h)|_{\mathcal{S}} \succeq \mu_1 I$ with $\mu_1 = 9/2 = 4.5$ ($\varepsilon = 1/20$, 1 matrix);
4. Tight strict-convexity ball $R_0 = 1/2000$: $\nabla^2 E(P + h)|_{\mathcal{S}} \succeq \mu_0 I$ with $\mu_0 = 19$ ($\varepsilon = 1/250$, 1 matrix).

From these four certificates, every configuration $X$ with $E(X) \le -T_8$ and $D(X, P) \le R_o$ satisfies $E(X) > \mathrm{lo}$:
- **Sublevel contraction $R_o \to R_m \to R_1$:** Let $\Delta E_{\mathrm{sub}} := -T_8 - E(P) > 0$. Exact checks verify $\gamma_o R_m^2 - G_{\lim} R_m > \Delta E_{\mathrm{sub}}$ and $\gamma_m R_1^2 - G_{\lim} R_1 > \Delta E_{\mathrm{sub}}$, so $\{E \le -T_8\} \cap \{D(X, P) \le R_o\} \subseteq \{D(X, P) < R_1\}$.
- **Radial monotonicity on $R_0 \le \|h\|_F \le R_1$:** An exact check verifies $G_{\lim} < \mu_1 R_0$. For any unit vector $v \in \mathcal{S}$, $f(t) := E(P + t v)$ satisfies $f''(t) \ge \mu_1$ on $[0, R_1]$ and $f'(0) \ge -G_{\lim}$, so $f'(t) \ge -G_{\lim} + \mu_1 R_0 > 0$ on $[R_0, R_1]$, hence $E(P + t v) \ge E(P + R_0 v)$.
- **Tight lower bound on $B_{\mathcal{S}}(P, R_0)$:** Strong convexity with modulus $\mu_0 = 19$ gives $E(P + h) \ge E(P) - G_{\lim}^2 / (2\mu_0) > \mathrm{lo}$.

### 3.4 Sharp Procrustes Gram Capture Lemma

Let $P_{\mathrm{loc}}$ be the 10-digit rational rounding of $P_g$, verified to satisfy $\|P_{\mathrm{loc}} - P_g\|_F < \varepsilon_{\mathrm{loc}} := 10^{-8}$. Given weights $d_i \ge d_{\min} = 2/5$, set $D = \operatorname{diag}(d)$, $s = \|d\|_2^2$, $J = I - d d^T / s$, $Y_0 = J D P_{\mathrm{loc}}$, $Y = J D X$, $Z = Y_0 Y_0^T$, and $G = Y Y^T$. Suppose $Y_0^T Y_0 \succ L_{\mathrm{gram}} I_3$ ($L_{\mathrm{gram}} = 4/5$, verified by 3 exact Cholesky pivots in `exact_localized_margin()`) and $\|G - Z\|_F < \delta = 13/200$.

Choose $R \in O(3)$ from the polar decomposition so that $Y_0^T Y R \succeq 0$ is symmetric positive semidefinite. Then

$$(Y_0^T Y R)^2 = Y_0^T (Y Y^T) Y_0 = Y_0^T G Y_0 = (Y_0^T Y_0)^2 + Y_0^T (G - Z) Y_0.$$

For any unit vector $u \in \mathbb{R}^3$, putting $z = Y_0 u$ gives $\|z\|_2^2 = u^T Y_0^T Y_0 u > L_{\mathrm{gram}}$ and, by Cauchy–Schwarz ($\|Y_0^T z\|_2 \ge |u^T Y_0^T z| = \|z\|_2^2$),

$$u^T (Y_0^T Y R)^2 u = \|Y_0^T z\|_2^2 + z^T (G - Z) z \ge \|z\|_2^4 + z^T (G - Z) z \ge \|z\|_2^2\big(\|z\|_2^2 - \|G - Z\|_F\big) > L_{\mathrm{gram}}(L_{\mathrm{gram}} - \delta).$$

Hence $\lambda_{\min}(Y_0^T Y R) > \sqrt{L_{\mathrm{gram}}(L_{\mathrm{gram}} - \delta)}$, and by Weyl's inequality on the top-3 eigenvalues of $G$ and $Z$, $\lambda_{\min}(Y^T Y) = \lambda_3(G) \ge \lambda_3(Z) - \|G - Z\|_2 > L_{\mathrm{gram}} - \delta$. Setting $W := Y R + Y_0$ and $\Delta := Y R - Y_0$, we have $\Delta^T W$ symmetric (since $Y_0^T Y R$ is symmetric), $W^T W \succ (\sqrt{L_{\mathrm{gram}}} + \sqrt{L_{\mathrm{gram}} - \delta})^2 I_3$, and $\Delta W^T + W \Delta^T = 2(G - Z)$, yielding

$$4\|G - Z\|_F^2 = 2\operatorname{tr}(\Delta^T \Delta W^T W) + 2\|\Delta^T W\|_F^2 \ge 2\left(\sqrt{L_{\mathrm{gram}}} + \sqrt{L_{\mathrm{gram}} - \delta}\right)^2 \|\Delta\|_F^2.$$

With exact rational square-root brackets ($0.8944^2 < L_{\mathrm{gram}}$, $0.8573^2 < L_{\mathrm{gram}} - \delta$, $1.4143^2 > 2$),

$$D(X, P_g) \le D(X, P_{\mathrm{loc}}) + \|P_{\mathrm{loc}} - P_g\|_F < \frac{1.4143 \cdot (13/200)}{(2/5)(0.8944 + 0.8573)} + 10^{-8} < 0.13121 < 0.15 = R_o.$$

---

## 4. Weighted Hollow-Distance Identity, Rank-3 Spectral Dual & Multi-$\alpha$ Localization

Let $d = (d_1, \dots, d_n) > 0$, $a_i = d_i^2$, $s = \sum_i a_i$, $D = \operatorname{diag}(d)$, $J = I - d d^T / s$, and $G = (J D X)(J D X)^T \succeq 0$ ($\operatorname{rank}(G) \le 3$, $G d = 0$). For hollow squared distances $Q_{ij} = q_{ij}$ ($Q_{ii} = 0$), symmetric hollow center matrix $M$, $G_0 := -\frac{1}{2} J (D M D) J$, and $A_G := G - G_0$:

$$\sum_{1 \le i < j \le n} a_i a_j (q_{ij} - M_{ij})^2 = 2\|A_G\|_F^2 + s \sum_{i=1}^n \frac{(A_G)_{ii}^2}{a_i} + (\operatorname{tr} A_G)^2.$$

For arbitrary dual multipliers $u \in \mathbb{R}^n$ and $\tau \in \mathbb{R}$, applying the convex tangents to the diagonal and trace squares and setting $W := J \operatorname{diag}(u + \tau \mathbf{1}) J$, $B := G_0 - \frac{1}{2} W$ gives

$$\sum_{i < j} a_i a_j (q_{ij} - M_{ij})^2 \ge 2\langle G_0, G_0 - W \rangle - \left(\tau^2 + \frac{1}{s}\sum_{i=1}^n a_i u_i^2\right) + 2\|G\|_F^2 - 4\langle G, B \rangle.$$

- **Direct rank-3 spectral bound (`build_shifted_fast`, `top3_sq`):** For any $G \succeq 0$ with $\operatorname{rank}(G) \le 3$, $2\|G\|_F^2 - 4\langle G, B \rangle \ge -2 \sum_{m=1}^3 \max(\lambda_m(B), 0)^2$. Upper bounds on the top 3 eigenvalues of the exact integer matrix $\mathrm{unit} \cdot B$ are certified by exact integer Bareiss Sylvester sign-change counts (`bareiss_count_above`).
- **Localized multi-$\alpha$ split (`exact_localized_margin`):** For $\alpha \in \{13/20, 1/4, 1/20\}$ and $Z = Y_0 Y_0^T$, whenever $\|G - Z\|_F \ge \delta$,
  $$2\|G\|_F^2 - 4\langle G, B \rangle \ge 2\alpha \delta^2 - 2\alpha \|Z\|_F^2 - \frac{2}{1 - \alpha} \sum_{m=1}^3 \max\big(\lambda_m(B - \alpha Z), 0\big)^2,$$
  with diagonal shift $+8 I_8$ on $S_{\mathrm{int}} = \lfloor 10^{12}(B - \alpha Z) \rfloor + 8 I_8$ providing a strictly diagonally dominant positive semidefinite rounding cushion.
- **Exact scalar lower bound (`support_exact`):** For any scale-normalized configuration with $E(Y) \le -T_n$, vertex loss budget $\sum_{j \ne i} \ell(q_{ij}) \le C_n$ ($C_7 = 21 - T_7$; $C_8 = 7 + T_7 - T_8$), multipliers $r_i \ge 0$ ($\eta_{ij} = r_i + r_j$), $\beta \ge 1$, and $k > 0$,
  $$0 \ge (\beta - 1) T_n - C_n \sum_{i=1}^n r_i + \sum_{i < j} \phi_{ij}(q_{ij}) + k \cdot \mathrm{rank\_bound},$$
  where $\phi_{ij}(q) := (1 + \eta_{ij}) q^{-6} - (\beta + 2\eta_{ij}) q^{-3} + \eta_{ij} - k a_i a_j (q - M_{ij})^2$.
  **Convexity justification for the interior tangent bound:** Because
  $$q^8 \phi_{ij}''(q) = 42(1 + \eta_{ij}) - 12(\beta + 2\eta_{ij}) q^3 - 2 k a_i a_j q^8$$
  is strictly decreasing for $q > 0$, $\phi_{ij}$ has at most one inflection point on $(0, \infty)$, switching from strictly convex to strictly concave. In `support_exact()`:
  1. If $\phi_{ij}'(\mathrm{lo}) \ge 0$ (or $\phi_{ij}''(\mathrm{lo}) \le 0$), then $\phi_{ij}$ is either strictly increasing on a convex subinterval followed by a concave remainder, or concave throughout $[\mathrm{lo}, \mathrm{hi}]$; in both cases the minimum on $[\mathrm{lo}, \mathrm{hi}]$ is attained at an endpoint $\mathrm{lo}$ or $\mathrm{hi}$.
  2. Otherwise, if $\phi_{ij}''(\mathrm{hi}) > 0$ and $\phi_{ij}'(\mathrm{hi}) < 0$, then $\phi_{ij}$ is strictly decreasing and convex on $[\mathrm{lo}, \mathrm{hi}]$, attaining its minimum at $\mathrm{hi}$.
  3. In the interior tangent branch, an exact integer check verifies $\phi_{ij}''(x) > 0$ at a rational point $x \in [\mathrm{lo}, \mathrm{hi}]$. By monotonicity of $q^8 \phi_{ij}''(q)$, we have $\phi_{ij}''(q) > 0$ for all $q \in [\mathrm{lo}, x]$, so $\phi_{ij}$ is strictly convex on $[\mathrm{lo}, x]$ and lies globally above its tangent line $t(q) := \phi_{ij}(x) + \phi_{ij}'(x)(q - x)$ there. On $[x, \mathrm{hi}]$, either $\phi_{ij}$ stays convex (so $\phi_{ij}(q) \ge t(q)$ everywhere on $[x, \mathrm{hi}]$) or it reaches its unique inflection point $q^* \in (x, \mathrm{hi})$: on $[x, q^*]$ convexity still gives $\phi_{ij}(q) \ge t(q)$, while on $[q^*, \mathrm{hi}]$ concavity implies $\min_{q \in [q^*, \mathrm{hi}]} \phi_{ij}(q) = \min(\phi_{ij}(q^*), \phi_{ij}(\mathrm{hi})) \ge \min(t(q^*), v_{\mathrm{hi}})$. Therefore $\min\big(\min_{q \in [\mathrm{lo}, \mathrm{hi}]} \lfloor t(q) \rfloor, v_{\mathrm{hi}}\big)$ (computed via exact floor division toward $-\infty$) is an unconditional lower bound on $\min_{q \in [\mathrm{lo}, \mathrm{hi}]} \phi_{ij}(q)$.
  4. If the tangent check does not trigger, `support_exact()` falls back to exact rational Bernstein subdivision (`ratio_floor`).

---

## 5. Pair-Loss Profile, Structural Caps & Graph/Orbit Completeness

- **Piecewise-linear pair-loss profile (`build_profile`):** Certifies a concave piecewise-linear lower envelope $p(m) = \min_{0 \le r \le 3} L_r(m) \le \ell(x) + \ell(y)$ for $x + y = m$ via adaptive quadtree subdivision on $[1, 2.121]^2$ and concavity of $\ell(q) = (1 - q^{-3})^2$ beyond $(7/4)^{1/3}$.
- **$N = 7$ (`prove_diameter_7`):** Certifies $q_{ij} \ge Q_7 = 0.68$, $|E| \le 5$ ($S_7 = 1.97$), squared diameter $q_{ij} \le H_7 = 4.23$, and all 40 canonical graphs.
- **$N = 8$ (`prove_n8_caps`):** Using $E_7^* > -T_7$ and $T_{\mathrm{cap}} = 19.815 < T_8 = 19.8209$, certifies $q_{ij} \ge Q_8 = 0.699$, max marked degree $\le 4$ ($S_8 = 1.94$), $|E| \le 10$, global squared diameter $H_8 = 7.6$, all 98 $(k, d, m)$ marked-edge squared-distance caps, and all 1,134 canonical graphs.
- **Orbit-splitting coverage induction (`edge_group_n`, `orbit_split_m`):** At each node $(B, \Gamma)$ with finite subgroup $\Gamma \le \operatorname{Aut}(G)$ preserving $B$, splitting pivot edge $k$ with orbit $O = \Gamma \cdot k$ at midpoint $m$ produces two children covering all configurations up to vertex relabeling (`max`-type for all $N = 8$ and marked $N = 7$ splits; `min`-type for unmarked $N = 7$ splits). The 946 $N = 7$ leaves and 83,739 $N = 8$ leaves (83,131 direct + 608 localized strictly inside `008030508cc4a872`) partition the admissible domain.

---

## 6. Compact Runtime Replay & Verification Profile

All floating-point dual vectors are regenerated at runtime by an untrusted deterministic cascade:
- **`N = 7` (946 leaves):** multi-tier cold/polish cascade seeded with 6 compressed untrusted override vectors (`N7_OV_B85`, 770 B), then audited leaf-by-leaf in exact `int`/`Fraction` arithmetic.
- **`N = 8` (83,739 leaves):** `N8_WARM_B85` (10.6 KB, 1-bit warm/non-warm mask) and `N8_HARD_B85` (3.1 KB, 1-bit hard/cold mask over the 23,294 non-warm leaves) guide a 4-phase untrusted replay (cold batch $\to$ hard batch $\to$ staged un-gated DFS neighbor wavefronts $\to$ residual escalation), seeded with 5 untrusted `d`-vector hints (`N8_OV_D`, 163 B) and 1 untrusted direct row (`N8_OV_F`, 318 B), followed by exact `int`/`Fraction` verification of every single one of the 83,131 direct leaves and all 608 localized leaves (`N8_LOC_IDX_B85`, `N8_ST_LOC_B85`, `LOC_QDIV = 16`, 1 exact override). Any leaf not immediately passing exact verification triggers `rescue_leaf_exact()`.

**Measured single-core run (`python3 -I run.py`, `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`, Linux x86_64, Python 3.12, `numpy==2.2.6`, 2 GB cap):**
- **File sizes:** `run.py` = 198,892 bytes (`< 200,000` bytes), `claim.json` = 838 bytes.
- **Total wall time:** 379.51 s (Stage 1: 4.74 s; Stage 2 $N=7$: 3.51 s; Stage 3 caps & 1,134 graphs: 2.09 s; Stage 4 $N=8$: 278.39 s untrusted replay + 90.75 s exact `int`/`Fraction` audit; `rescued=0` on $N=7$, `rescued=42` on $N=8$)
- **Peak RSS:** 314.7 MB (322,224 KB, well under the 2 GB limit)
- **Worst exact certified margins:** `5.92e-08` ($N=7$ direct), `2.01e-05` ($N=8$ direct), `3.12e-06` ($N=8$ localized)
- **Output:** prints `{"interval": [lo, hi]}` on `stdout`, verified by `tools/physics_claim.py` in exact rational arithmetic.

---

## 7. Attribution & License Notice

This contribution builds on **PR `#331865`** (`SamPetkov`), **PR `#296671`** (`rongou`), **PR `#257145`** (`rough93`), and **PR `#244105`** (`ztw139`) on `lefttosolve2/open-math-agents` (Apache License, Version 2.0), as well as the literature references X. Li (`arXiv:2611.37098`), L. Shen (`arXiv:2611.09925`), V. Lecomte (`arXiv:2607.09555`), and Mehta–Hauenstein–Wales.

- **Inherited / adapted (Apache-2.0):** The 4-scale local certificate structure, Sharp Procrustes Gram capture lemma, weighted rank-3 Gram / multi-$\alpha$ localization formulation, piecewise-linear pair-loss profile, $(k, d, m)$ structural caps, canonical graph inventory, pure-midpoint orbit-split pivot trees, and exact Bareiss/Bernstein verifier primitives.
- **New contributions (`chelindos-eng`):**
  1. Tightened exact rational interval enclosure to width **$10^{-396}$** (400-character decimal endpoints, the exact ceiling of `tools/physics_claim.py`);
  2. Compact `< 200 KB` self-contained `run.py` (**198,892 bytes**, 2.46× smaller than `#331865`'s 487,093 bytes): removed all stored $N = 8$ `q10` rows (177 KB), all stored $N = 8$ direct rows (52 KB), and 67/73 stored $N = 7$ rows; compressed `kinds` into two 1-bit masks (46.5 KB $\to$ 13.8 KB); quantized `N8_ST_LOC_B85` (`qdiv=16` with 1 exact override, raw LZMA2 `lc=1`, 65.4 KB $\to$ 44.4 KB); and applied raw LZMA1/LZMA2 encoding to pivot streams;
  3. Deterministic 4-phase untrusted replay engine (cold $\to$ hard $\to$ staged un-gated neighbor wavefronts $\to$ residual escalation) with 100% exact `int`/`Fraction` audit of every leaf;
  4. Corrected and expanded mathematical exposition addressing the degree-5 secant numerator (Section 3.2), the Cauchy–Schwarz inequality in the Procrustes capture bound (Section 3.4), and the monotonicity-based convexity justification for the interior tangent lower bound in `support_exact()` (Section 4).
