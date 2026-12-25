# Tightened certified two-sided enclosure for the 3D spin-unpolarised uniform electron gas at $r_s = 1$

**Claimed enclosure:**

$$\frac{10023}{20000} \le \varepsilon \le \frac{61588}{100000}, \qquad\text{i.e.}\qquad 0.50115 \le \varepsilon \le 0.61588 \text{ Hartree/electron}$$

(width **$0.11473$ Ha/e**), in the thermodynamic limit of the spin-unpolarised three-dimensional uniform electron gas (jellium) at $r_s = 1$ ($n = N/V = 3/(4\pi)$, $\nu = n/2$, $k_F = (9\pi/4)^{1/3}$).

This is **not** a complete solution (the catalogue target width is $10^{-4}$ Ha/e), and **not** a statistical estimate. It is a strictly tighter proved enclosure than all prior open submissions:

| Submission | Interval (Ha/e) | Width | Change vs `#352629` |
|---|---|---|---|
| Elementary bound (Lieb–Narnhofer / HF) | `[0.2049, 0.6468]` | `0.4419` | — |
| `@raidwaleed` `#348088` | `[0.2451790, 0.6467853]` | `0.401606` | — |
| `@detochenko` `#350635` | `[0.50095, 0.61619]` | `0.11524` | — |
| `@jjoshua2` `#352629` | `[0.50115, 0.61619]` | `0.11504` | — |
| **This submission (`chelindos-eng-1`)** | **`[0.50115, 0.61588]`** | **`0.11473`** | **`−0.00031` on upper end** |

## Attribution (Apache-2.0)

* **Lower bound (`10023/20000 = 0.50115` Ha/e).** Reproduced unchanged in `run.py` (through `assert floor>=Q(10023,20000)`) from `@jjoshua2` PR `#352629` (Apache-2.0), which refines Theorem A of `@detochenko` PR `#350635` (Apache-2.0) via the exact $q=0$ Parseval subtraction and a certified signed radial charge mixture. We claim no new lower theorem.
* **Upper bound (`61588/100000 = 0.61588` Ha/e).** Adapts Theorem B of `@detochenko` PR `#350635` (Apache-2.0) — the same trial state $\Psi(X,Y) = \Phi(Y)\cdot R^{\otimes M} e^{i\sum_i w_Y(x_i)}\Phi(X)$ and same Gaussian parameters $c = (0.0786, 0.1397, 0.0979, 0.0399)$, $b = (0.2491, 0.6114, 1.3486, 3.1915)$ — and replaces only the remainder bounds $R_3$ and $M_2$ by strictly sharper, self-contained inequalities proved below.

## Proof of the tightened upper-bound terms

We use the exact notation of Theorem B in `@detochenko` PR `#350635`: $P$ is the Fermi-ball orthogonal projection, $Q = 1-P$, $R = P - iQ$, $w(x) = -\sum_j U(x-y_j)$, $X(x,x') = w(x)-w(x')$, $K = e^{iw}Pe^{-iw} - P = K^{(1)} + K^{(2)} + K^{(3)}$ with
$$K^{(3)} = K_e^{(3)} + i K_o^{(3)}, \qquad K_e^{(3)}(x,x') = P(x-x')\bigl(\cos X - 1 + \tfrac{1}{2}X^2\bigr), \qquad K_o^{(3)}(x,x') = P(x-x')\bigl(\sin X - X\bigr),$$
and $K_{2j}(z) = \frac{1}{2}\iint P(y-y')^2\bigl(h_z(y)-h_z(y')\bigr)^{2j}\,dy\,dy'$, where $h_z(y) = U(y-z/2) - U(y+z/2)$.

### 1. Real/imaginary separation of the third-order remainder $R_3$

In the exact density identity (3.5) of Theorem B, for every real potential $\psi$,
$$\int \psi m = -2\,\mathrm{Re}\bigl[(1+i)\,\mathrm{Tr}(P\psi Q K P)\bigr].$$
The matrices $P, Q, \psi, K_e^{(3)}, K_o^{(3)}$ are all **real** (since $B = -B$ makes $P(x-x')$ real symmetric, and $\psi = \varphi*(\rho^Y + \ell)$ is real). Therefore both $\mathrm{Tr}(P\psi Q K_e^{(3)} P)$ and $\mathrm{Tr}(P\psi Q K_o^{(3)} P)$ are real, so
$$\mathrm{Re}\bigl[(1+i)\,\mathrm{Tr}(P\psi Q (K_e^{(3)} + i K_o^{(3)}) P)\bigr] = \mathrm{Tr}(P\psi Q K_e^{(3)} P) - \mathrm{Tr}(P\psi Q K_o^{(3)} P).$$
By the Cauchy–Schwarz inequality for the Hilbert–Schmidt norm and then for $\mathbb{E}$ (followed by Minkowski's inequality), the contribution of $K^{(3)}$ to $\mathbb{E}\int \psi m$ is at most
$$2\sqrt{\mathbb{E}\|P\psi Q\|_{\mathrm{HS}}^2}\left(\sqrt{\mathbb{E}\|Q K_o^{(3)} P\|_{\mathrm{HS}}^2} + \sqrt{\mathbb{E}\|Q K_e^{(3)} P\|_{\mathrm{HS}}^2}\right).$$
Because $K_e^{(3)}$ is real **symmetric** and $K_o^{(3)}$ is real **antisymmetric**, transposition gives $\|Q K_e^{(3)} P\|_{\mathrm{HS}}^2 = \|P K_e^{(3)} Q\|_{\mathrm{HS}}^2 \le \frac{1}{2}\|K_e^{(3)}\|_{\mathrm{HS}}^2$ and $\|Q K_o^{(3)} P\|_{\mathrm{HS}}^2 = \|P K_o^{(3)} Q\|_{\mathrm{HS}}^2 \le \frac{1}{2}\|K_o^{(3)}\|_{\mathrm{HS}}^2$.

Using the elementary pointwise inequalities $|\sin X - X| \le |X|^3/6$ and $|\cos X - 1 + X^2/2| \le X^4/24$ for all $X \in \mathbb{R}$, together with $\mathbb{E}\|P\psi Q\|_{\mathrm{HS}}^2 = V(\phi_2/2 + o(1))$ (from Theorem B, Section 3.7), we obtain
$$R_3 \le 2\sqrt{\frac{\phi_2}{2}}\left(\sqrt{\frac{1}{2}\cdot\frac{X_6}{36}} + \sqrt{\frac{1}{2}\cdot\frac{X_8}{576}}\right) = \sqrt{\phi_2}\left(\frac{\sqrt{X_6}}{6} + \frac{\sqrt{X_8}}{24}\right),$$
where $X_6 = \int P(z)^2\,\overline{\mathbb{E}[X^6]}\,dz$ and $X_8 = \int P(z)^2\,\overline{\mathbb{E}[X^8]}\,dz$ use proved upper bounds on $\mathbb{E}[X^6]$ and $\mathbb{E}[X^8]$. This eliminates the $\sqrt{2}$ factor from the dominant $K_o^{(3)}$ term ($\frac{1}{6}$ vs $\frac{\sqrt{2}}{6}$).

### 2. Lemma 1+ (certified upper bound on $\mathbb{E}[X^8]$)

**Proposition.** Let $X = \sum_j h(y_j)$ for a real bounded function $h$ and a finite-rank orthogonal projection process $\Pi$ with $\mathbb{E}X = \mathbb{E}X^3 = \mathbb{E}X^5 = 0$ (which holds for $h = h_z$ by oddness and reflection invariance of $P$, exactly as in Lemma 1). Let $K_{2j} = \frac{1}{2}\|\mathrm{ad}_h^j \Pi\|_{\mathrm{HS}}^2$ and set $\omega = \min\bigl(K_2, \tfrac{1}{2}\sqrt{K_4}\bigr)$. Then
$$\mathbb{E}[X^8] \le 105 K_2^4 + 525 K_2^2 K_4 + 251 K_4^2 + 97 K_2 K_6 + 242\,\omega K_6 + 965\,\omega^2 K_4 + 2 K_8.$$

*Proof.* Let $\kappa(\theta) = \log\mathbb{E}e^{\theta X}$, $P_\theta$ the projection onto $e^{\theta h/2}\mathrm{Ran}\,\Pi$, $Q_\theta = 1 - P_\theta$, $Y = Q_\theta h P_\theta$, $\mathcal{L}Z = (Q_\theta h Q_\theta)Z - Z(P_\theta h P_\theta)$, and define recursively $A = \mathcal{L}Y$, $B = \mathcal{L}A$, $D = \mathcal{L}B$, $E = \mathcal{L}D$. Denote adjoints by lowercase letters $y = Y^*$, $a = A^*$, $b = B^*$, $d = D^*$ (all matrices are real in the application; in general take real parts of traces). Let $T_r = \mathrm{Tr}\bigl((yY)^r\bigr)$.

In the moving frame generated by $\frac{1}{2}(Y - y)$, the block derivatives are $(PhP)' = yY$, $(QhQ)' = -Yy$, and
$$\begin{aligned}
Y' &= \tfrac{1}{2}A, \\
A' &= \tfrac{1}{2}B - 2YyY, \\
B' &= \tfrac{1}{2}D - 3(AyY + YyA) + 2YaY, \\
D' &= \tfrac{1}{2}E - 4(ByY + YyB) + 5(AaY + YaA) - 6AyA - 2YbY.
\end{aligned}$$
Using integration by parts $\mathrm{Tr}(L(Z)W) = \mathrm{Tr}(Z L^*(W))$ to eliminate $E$ and $e$ (starting from $\kappa'' = \mathrm{Tr}(Yy)$), successive differentiation yields
$$\begin{aligned}
\kappa^{(8)} &= \mathrm{Tr}(Dd) - \tfrac{121}{8}\bigl(\mathrm{Tr}(AdYy) + \mathrm{Tr}(AyYd)\bigr) - \tfrac{15}{8}\mathrm{Tr}(AyDy) \\
&\quad - \tfrac{23}{4}\mathrm{Tr}(AaAa) - \tfrac{23}{2}\bigl(\mathrm{Tr}(AaBy) + \mathrm{Tr}(AbYa)\bigr) - \tfrac{51}{2}\mathrm{Tr}(AbAy) \\
&\quad - \tfrac{87}{8}\bigl(\mathrm{Tr}(BbYy) + \mathrm{Tr}(ByYb)\bigr) - \tfrac{47}{8}\mathrm{Tr}(ByBy) \\
&\quad + 106\bigl(\mathrm{Tr}(AaYyYy) + \mathrm{Tr}(AyYyYa)\bigr) + 182\,\mathrm{Tr}(AyAyYy) + 135\,\mathrm{Tr}(AyYaYy) \\
&\quad + 191\,\mathrm{Tr}(ByYyYy) - 272\,T_4.
\end{aligned}$$
(In `run.py`, `verify_k8_identity()` numerically checks this identity and the final inequality on 10 deterministic test projection processes; it agrees to $\sim 3\times 10^{-18}$ against 50-digit Cauchy integrals of $\log\det(U^T e^{\theta h} U)$.)

Recall from Lemma 1 that at $\theta = 0$: $K_2 = \|Y\|^2$, $K_4 = 4T_2 + \|A\|^2$ (hence $T_2 \le K_4/4$, $\|A\|^2 T_2 \le K_4^2/16$), $W_3 = Q(\mathrm{ad}_h^3\Pi)P = B + 4YyY$ with $\|W_3\|^2 \le K_6$, and similarly
$$W_4 = Q(\mathrm{ad}_h^4\Pi)P = D + R, \qquad R = 7(AyY + YyA) - 10YaY, \qquad \|W_4\|^2 \le K_8.$$
Note also the operator norm bound $\|yY\|_{\mathrm{op}} = \|Yy\|_{\mathrm{op}} \le \min\bigl(\mathrm{Tr}(yY), \sqrt{\mathrm{Tr}((yY)^2)}\bigr) = \min(K_2, \sqrt{T_2}) \le \omega$, so $T_3 \le \omega T_2 \le \omega K_4/4$, $\|AyY\|_{\mathrm{HS}}^2 \le \|A\|^2 T_2$, $\|YaY\|_{\mathrm{HS}}^2 \le \|A\|^2 T_2$, $\|AyA\|_{\mathrm{HS}}^2 \le \omega \|Aa\|^2$, and $Z_1 := \|By\|^2 \le \omega \|B\|^2$, $Z_2 := \|bY\|^2 \le \omega \|B\|^2$.

For a symmetric variable with vanishing odd moments up to 5,
$$\mathbb{E}[X^8] = 105 K_2^4 + 210 K_2^2 \kappa^{(4)} + 35 (\kappa^{(4)})^2 + 28 K_2 \kappa^{(6)} + \kappa^{(8)}.$$
From Lemma 1, $\kappa^{(4)} = K_4 - 6T_2 \in [-K_4/2, K_4]$ (so $(\kappa^{(4)})^2 \le K_4^2$) and $\kappa^{(6)} \le \frac{45}{13} K_6 + 90 K_2 T_2$. Thus
$$210 K_2^2 \kappa^{(4)} + 35(\kappa^{(4)})^2 + 28 K_2 \kappa^{(6)} \le 210 K_2^2 K_4 + 1260 K_2^2 T_2 + 35 K_4^2 + \frac{1260}{13} K_2 K_6 \le 525 K_2^2 K_4 + 35 K_4^2 + 97 K_2 K_6.$$

We split $\kappa^{(8)} = \mathrm{I} + \mathrm{II} + \mathrm{III}$:

* **Term I** (the $D$ terms): Let $S = \frac{121}{16}(AyY + YyA) + \frac{15}{16}YaY$, so $\mathrm{I} = \|D\|^2 - 2\langle D, S\rangle = \|W_4 - (R+S)\|^2 - \|S\|^2 \le 2\|W_4\|^2 + 2\|R+S\|^2$. Since $R+S = \frac{233}{16}(AyY+YyA) - \frac{145}{16}YaY$, $\|R+S\| \le \frac{611}{16}\|A\|\sqrt{T_2}$, giving
  $$\mathrm{I} \le 2K_8 + 2\cdot\frac{611^2}{16^2}\|A\|^2 T_2 \le 2K_8 + \frac{373321}{2048}K_4^2.$$
* **Term II** (the $A^2 Y^4$ terms): Each of the four traces is bounded by $\|A\|^2 T_2$ (using $\|Yy\|_{\mathrm{op}}^2 \le T_2$), so
  $$\mathrm{II} \le (106 + 106 + 182 + 135)\|A\|^2 T_2 = 529\|A\|^2 T_2 \le \frac{529}{16}K_4^2.$$
  Combining the $K_4^2$ coefficients: $35 + \frac{373321}{2048} + \frac{529}{16} = \frac{512681}{2048} = 250.3325\ldots < 251$.
* **Term III** (the $A, B, Y^8$ terms): Let $U = \|Aa\|^2 = \|aA\|^2$. Because $|\mathrm{Tr}(ByBy)| \le \frac{1}{2}(Z_1 + Z_2)$, the quadratic $B$ terms satisfy $-\frac{87}{8}(Z_1+Z_2) - \frac{47}{8}\mathrm{Tr}(ByBy) \le -\frac{127}{16}(Z_1+Z_2)$. By AM–GM:
  1. $\frac{23}{2}(|\mathrm{Tr}(AaBy)| + |\mathrm{Tr}(AbYa)|) \le \frac{23}{2}\sqrt{U}(\sqrt{Z_1}+\sqrt{Z_2}) \le \frac{5}{2}U + \frac{529}{20}(Z_1+Z_2)$,
  2. $191|\mathrm{Tr}(ByYyYy)| \le 191\sqrt{Z_1 T_4} \le \frac{36481}{1088}Z_1 + 272 T_4$,
  3. $\frac{51}{2}|\mathrm{Tr}(AbAy)| \le \frac{51}{2}\|B\|\sqrt{\omega U} \le \frac{13}{4}U + \frac{2601}{52}\omega\|B\|^2$.

  The $U$ and $T_4$ terms cancel identically ($\frac{5}{2} + \frac{13}{4} = \frac{23}{4}$, $272 - 272 = 0$), leaving
  $$\mathrm{III} \le \Bigl(\frac{529}{20} + \frac{36481}{1088} - \frac{127}{16}\Bigr)Z_1 + \Bigl(\frac{529}{20} - \frac{127}{16}\Bigr)Z_2 + \frac{2601}{52}\omega\|B\|^2 \le b_{\mathrm{tot}}\,\omega\|B\|^2,$$
  where $b_{\mathrm{tot}} = 120.574\ldots$ (since both parentheses are positive and $Z_1, Z_2 \le \omega\|B\|^2$). Finally, $B = W_3 - 4YyY$ gives $\|B\|^2 \le 2\|W_3\|^2 + 32 T_3 \le 2K_6 + 8\omega K_4$, so
  $$\mathrm{III} \le 2b_{\mathrm{tot}}\,\omega K_6 + 8b_{\mathrm{tot}}\,\omega^2 K_4 \le 242\,\omega K_6 + 965\,\omega^2 K_4.$$

Adding all pieces completes the proof. $\square$

### 3. Pointwise bound on $K_8(z)$

For $h_z(y) = \sum_i c_i\bigl(e^{-a_i|y-z/2|^2} - e^{-a_i|y+z/2|^2}\bigr)$ with $c_i, a_i > 0$ and real $z \ge 0$, each Gaussian difference has magnitude at most $1$ and derivative in $z$ bounded by $\sup_{r\ge 0}(2a_i r e^{-a_i r^2}) = \sqrt{2a_i/e}$. Thus
$$|h_z(y)| \le H_z := \sum_i c_i \min\bigl(1,\, z\sqrt{2a_i/e}\bigr), \qquad |h_z(y)-h_z(y')|^2 \le 4H_z^2,$$
and therefore $K_8(z) \le 4H_z^2 K_6(z)$ for all $z \in [0, Z_1]$. On the tail $z > Z_1$, $H_z \le U(0) = \sum_i c_i$ gives $f_8 = 4U(0)^2 f_6$. On the complex ellipses around each interval $[2i, 2i+2]$, the same majorant as in Theorem B yields $b_8 = 2^7 \nu H^7 H_1$.

### 4. AM–GM tightening of $\|h_z\|_3^3$ in $M_2$

In Theorem B, the program bounds $\|h_z\|_3^3 \le \frac{1}{2}(\tau\|h_z\|_2^2 + \tau^{-1}\|h_z\|_4^4)$ with a fixed global $\tau = 0.2$. By AM–GM (equivalently Cauchy–Schwarz),
$$\|h_z\|_3^3 = \int |h_z|\cdot|h_z|^2\,dy \le \sqrt{\|h_z\|_2^2\,\|h_z\|_4^4}$$
holds pointwise for every $z$ without any fixed parameter $\tau$.

### 5. Exact grouping in `K_bound`

In `K_bound`, multiple rows of the Gaussian expansion share the exact same value of $\delta$ (rounded to 14 decimal places). Grouping rows by unique $\delta$ via `np.add.reduceat` before evaluating `np.sinc(de_u * x, q / pi)` computes the mathematically identical sum (observed max difference $8.6\times 10^{-19}$ on $K_6$) approximately $2.5\times$ faster.

## Computed breakdown

On a single-core replay with `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`:

* Lower bound (credited `@jjoshua2` `#352629`): `>= 0.5011524` (`10023/20000 = 0.50115`)
* Upper bound (Theorem B++, this work): **`0.615875571`** (`< 61588/100000 = 0.61588`)
  * `HF`: `+0.6467853`
  * `E2/n`: `−0.0374610`
  * `J/n`: `+0.0018277`
  * `E3/n`: `+0.0016761`
  * `R3/n`: `+0.0018127` (`Ko`: `0.0014935`, `Ke`: `0.0003192`; prior `#350635`: `0.0021121`)
  * `M2`: `+0.0012347` (prior `#350635`: `0.0012464`)

## Replay

```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I run.py
```

Uses only the Python 3.12 standard library, NumPy 2.2.6, and mpmath 1.3.0 (matching `tools/physics_requirements.txt`), with no network access and less than 2 GB RAM.
