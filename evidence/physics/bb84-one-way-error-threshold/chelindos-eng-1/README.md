# Certified Lower Bound on the One-Way BB84 Error Threshold

## Claim

$$p^* \in \left[\frac{1311510107}{10000000000},\; \frac{1}{2}\right] = [0.1311510107,\; 0.5].$$

The upper endpoint $p^* \le 1/2$ holds directly from the problem definition
$p^* = \sup\{p \in [0, 1/2] : r(p) > 0\}$. (The stronger refereed upper bound
$p^* \le (2 - \sqrt{2})/4 \approx 0.1464466$ of Moroder, Curty, and Lütkenhaus,
Phys. Rev. A 74, 052301 (2006), is not needed for this claim.)

The lower endpoint certifies $r(p) > 0$ at $p = 1311510107/10^{10}$ using an
explicit noisy $m$-bit repetition code (Smith, Renes, and Smolin, Phys. Rev.
Lett. 100, 170502 (2008)) with independent bit-flip preprocessing probability
$q = 499999/10^6$ and an explicit finite block length $m$ found by `run.py`
(a power of $2$, $m = 2^{79}$).

The entire certificate uses **only exact integer and `fractions.Fraction`
arithmetic** (plus `math.isqrt`), with zero floating-point operations and zero
external packages.

---

## Proof

Fix rational parameters $p, q \in (0, 1/2)$ and a positive integer $m$.

### 1. Protocol and Worst-Case Bell-Diagonal Reduction

Alice applies independent noisy preprocessing to each block of $m$ raw key bits
$X = (X_1, \dots, X_m)$ (measured in the $Z$ basis): she flips each bit
independently with probability $q$ to obtain $\tilde{X}_i = X_i \oplus N_i$,
publicly announces the $(m-1)$-bit repetition-code syndrome
$$U = (\tilde{X}_1 \oplus \tilde{X}_2, \dots, \tilde{X}_1 \oplus \tilde{X}_m),$$
and keeps the key bit $V = \tilde{X}_1$.

By Smith, Renes, and Smolin (PRL 100, 170502, 2008, Theorem 1), for every
admissible symmetric Bell-diagonal state $\sigma_{AB}$ with bit-error rate $p$
and phase-error rate $p$:
- Bob's mutual information $I(V; Y^m U) = 1 - H(V \mid Y^m U)$ depends only on
  $p, q, m$ (via the effective bit-error probability $\tilde{p} = p(1-q) + (1-p)q$).
- Eve's mutual information $I(V; E^m U)$ is maximized over all admissible
  Bell-diagonal states by the independent-error state
  ($q_I = (1-p)^2$, $q_X = q_Z = p(1-p)$, $q_Y = p^2$), because the isometry
  $U_{\mathrm{iso}} = \sum_{\mathbf{v}, \mathbf{u}} \sqrt{p_{\mathbf{u}|\mathbf{v}}}
  |\mathbf{u}\rangle_{E_3}|\mathbf{v}\rangle_{E_2}\langle\mathbf{v}|_{E_2}$
  commutes with $Z_{E_2}^{\otimes m}$ and, after dephasing $E_3$, maps the
  independent state to any correlated error distribution $p_{\mathbf{u},\mathbf{v}}$.

Hence the asymptotic one-way key rate satisfies
$$r(p) \ge \frac{1}{m}\bigl[H(V \mid E^m) - H(V \mid Y^m U)\bigr],$$
where Eve's state conditioned on $V = 0$ is $\rho_0^{\otimes m}$ and conditioned
on $V = 1$ is $\rho_1^{\otimes m} = (Z \rho_0 Z)^{\otimes m}$, with the qubit
density matrix
$$\rho_0 = \begin{pmatrix} 1-p & (1-2q)\sqrt{p(1-p)} \\ (1-2q)\sqrt{p(1-p)} & p \end{pmatrix}, \qquad \rho_1 = Z \rho_0 Z.$$

---

### 2. Upper Bound on Bob's Conditional Entropy

Let $\tilde{p} = p(1-q) + (1-p)q \in (0, 1/2)$. By Lemma 1 of Smith, Renes, and
Smolin (2008),
$$H(V \mid Y^m U) = \sum_{s=0}^{m} \binom{m}{s} \tilde{p}^s (1-\tilde{p})^{m-s}\, h(u_s), \qquad u_s = \frac{\tilde{p}^s(1-\tilde{p})^{m-s}}{\tilde{p}^s(1-\tilde{p})^{m-s} + \tilde{p}^{m-s}(1-\tilde{p})^s},$$
where $h(x) = -x \log_2 x - (1-x)\log_2(1-x)$.

**Elementary inequality:** $h(x) \le 2\sqrt{x(1-x)}$ for all $x \in [0, 1]$.
*Proof:* Set $x = (1 - t)/2$ for $t \in [0, 1]$ and $f(t) = \sqrt{1 - t^2} - h((1-t)/2)$.
Then $f(0) = f(1) = 0$. Substituting $t = \tanh u$ ($u \ge 0$) gives
$$f'(\tanh u) = \frac{u}{\ln 2} - \sinh u.$$
The function $g(u) = u/\ln 2 - \sinh u$ is strictly concave on $[0, \infty)$
($g''(u) = -\sinh u < 0$), with $g(0) = 0$, $g'(0) = 1/\ln 2 - 1 > 0$, and
$g(u) \to -\infty$ as $u \to \infty$. Hence $g$ has a unique positive zero $u_0$,
so $f$ increases on $[0, \tanh u_0]$ and decreases on $[\tanh u_0, 1]$. Since
$f(0) = f(1) = 0$, we obtain $f(t) \ge 0$ for all $t \in [0, 1]$.

Applying $h(u_s) \le 2\sqrt{u_s(1-u_s)}$ and pairing terms $s$ and $m-s$:
$$\tilde{p}^s(1-\tilde{p})^{m-s}\cdot 2\sqrt{u_s(1-u_s)} = \frac{2(\tilde{p}(1-\tilde{p}))^{m/2}\,\tilde{p}^s(1-\tilde{p})^{m-s}}{\tilde{p}^s(1-\tilde{p})^{m-s} + \tilde{p}^{m-s}(1-\tilde{p})^s},$$
whose symmetric average with $m-s$ equals $(\tilde{p}(1-\tilde{p}))^{m/2}$. Summing over $s$ yields
$$H(V \mid Y^m U) \le \bigl(2\sqrt{\tilde{p}(1-\tilde{p})}\bigr)^m =: B(p, q)^m, \qquad B(p, q)^2 = 4\tilde{p}(1-\tilde{p}).$$

---

### 3. Lower Bound on Eve's Conditional Entropy

#### Step 3a: Conditional entropy vs. minimum error probability

For any two density matrices $\sigma_0, \sigma_1$ on a finite-dimensional
Hilbert space, let $\bar{\sigma} = \frac{1}{2}(\sigma_0 + \sigma_1)$, let
$T = \frac{1}{2}\|\sigma_0 - \sigma_1\|_1$ be their trace distance, and let
$p_{\mathrm{err}}(\sigma_0, \sigma_1) = \frac{1}{2}(1 - T)$ be the Helstrom
minimum error probability for discriminating them with uniform prior.

Write the Jordan decomposition $\sigma_0 - \sigma_1 = \Delta_+ - \Delta_-$ with
$\Delta_\pm \ge 0$, orthogonal supports, and $\operatorname{Tr}\Delta_+ = \operatorname{Tr}\Delta_- = T$.
Define $\omega = \sigma_0 + \Delta_- = \sigma_1 + \Delta_+$. Then
$\omega \ge \sigma_0$, $\omega \ge \sigma_1$, $\operatorname{supp}(\sigma_i) \subseteq \operatorname{supp}(\omega)$,
and $\operatorname{Tr}\omega = 1 + T$.

By operator monotonicity of $\log$ (Löwner–Heinz theorem), for every
$\varepsilon > 0$, $\log_2(\sigma_i + \varepsilon I) \le \log_2(\omega + \varepsilon I)$, so
$\operatorname{Tr}(\sigma_i \log_2(\sigma_i + \varepsilon I)) \le \operatorname{Tr}(\sigma_i \log_2(\omega + \varepsilon I))$.
Letting $\varepsilon \downarrow 0$ yields $\operatorname{Tr}(\sigma_i \log_2 \sigma_i) \le \operatorname{Tr}(\sigma_i \log_2 \omega)$ for $i = 0, 1$.
Averaging and adding $S(\bar{\sigma}) = -\operatorname{Tr}(\bar{\sigma}\log_2\bar{\sigma})$ gives
$$\chi\!\left(\left\{\tfrac{1}{2}, \sigma_0; \tfrac{1}{2}, \sigma_1\right\}\right) \le \operatorname{Tr}\!\bigl(\bar{\sigma}(\log_2\omega - \log_2\bar{\sigma})\bigr) = \log_2(1 + T) - D\!\left(\bar{\sigma}\,\Big\|\,\frac{\omega}{1+T}\right) \le \log_2(1 + T),$$
by Klein's inequality $D(\cdot \| \cdot) \ge 0$. Since $1 + T = 2(1 - p_{\mathrm{err}})$,
$$H(V \mid E^m) = 1 - \chi \ge -\log_2(1 - p_{\mathrm{err}}) = \frac{-\ln(1 - p_{\mathrm{err}})}{\ln 2} \ge \frac{p_{\mathrm{err}}}{\ln 2} \ge p_{\mathrm{err}}(\rho_0^{\otimes m}, \rho_1^{\otimes m}),$$
using $-\ln(1 - x) \ge x$ for $x \in [0, 1)$ and $0 < \ln 2 < 1$.

#### Step 3b: Self-contained finite-$m$ Nussbaum–Szkoła lower bound

Let $\rho_0 = \sum_{a=0}^1 \lambda_a |u_a\rangle\langle u_a|$ and
$\rho_1 = \sum_{b=0}^1 \mu_b |v_b\rangle\langle v_b|$ be spectral decompositions.
Since $\rho_1 = Z \rho_0 Z$, the eigenvalues coincide:
$$\lambda_0 = \mu_0 = \frac{1+r}{2}, \qquad \lambda_1 = \mu_1 = \frac{1-r}{2}, \qquad r = \sqrt{1 - 16 w^2},$$
where $w = \sqrt{q(1-q)p(1-p)}$, so $\lambda_0\lambda_1 = 4 w^2 > 0$.
The eigenbasis overlaps are
$$c := |\langle u_0 | v_0 \rangle|^2 = |\langle u_1 | v_1 \rangle|^2 = \frac{(1-2p)^2}{r^2}, \qquad s := |\langle u_0 | v_1 \rangle|^2 = |\langle u_1 | v_0 \rangle|^2 = 1 - c = \frac{4(1-2q)^2 p(1-p)}{r^2}.$$

For any orthogonal projector $\Pi$ on $(\mathbb{C}^2)^{\otimes m}$ with
$\Pi^\perp = I - \Pi$, inserting the orthonormal product bases
$\{|\mathbf{u}_{\mathbf{a}}\rangle\}$ and $\{|\mathbf{v}_{\mathbf{b}}\rangle\}$ gives
$$\operatorname{Tr}(\rho_0^{\otimes m}\Pi^\perp) + \operatorname{Tr}(\rho_1^{\otimes m}\Pi) = \sum_{\mathbf{a}, \mathbf{b} \in \{0,1\}^m} \Bigl(\lambda_{\mathbf{a}}|\langle\mathbf{u}_{\mathbf{a}}|\Pi^\perp|\mathbf{v}_{\mathbf{b}}\rangle|^2 + \mu_{\mathbf{b}}|\langle\mathbf{u}_{\mathbf{a}}|\Pi|\mathbf{v}_{\mathbf{b}}\rangle|^2\Bigr).$$
For each $(\mathbf{a}, \mathbf{b})$, the triangle inequality gives
$|\langle\mathbf{u}_{\mathbf{a}}|\Pi^\perp|\mathbf{v}_{\mathbf{b}}\rangle| + |\langle\mathbf{u}_{\mathbf{a}}|\Pi|\mathbf{v}_{\mathbf{b}}\rangle| \ge |\langle\mathbf{u}_{\mathbf{a}}|\mathbf{v}_{\mathbf{b}}\rangle|$,
and Cauchy–Schwarz yields
$$\lambda_{\mathbf{a}} x^2 + \mu_{\mathbf{b}} y^2 \ge \frac{\lambda_{\mathbf{a}}\mu_{\mathbf{b}}}{\lambda_{\mathbf{a}} + \mu_{\mathbf{b}}}(x + y)^2 \ge \frac{\lambda_{\mathbf{a}}\mu_{\mathbf{b}}}{\lambda_{\mathbf{a}} + \mu_{\mathbf{b}}}|\langle\mathbf{u}_{\mathbf{a}}|\mathbf{v}_{\mathbf{b}}\rangle|^2.$$
Hence
$$p_{\mathrm{err}}(\rho_0^{\otimes m}, \rho_1^{\otimes m}) \ge \frac{1}{2} \sum_{\mathbf{a}, \mathbf{b}} \frac{\lambda_{\mathbf{a}}\mu_{\mathbf{b}}}{\lambda_{\mathbf{a}} + \mu_{\mathbf{b}}} |\langle\mathbf{u}_{\mathbf{a}}|\mathbf{v}_{\mathbf{b}}\rangle|^2.$$

Group pairs $(\mathbf{a}, \mathbf{b})$ by the Hamming distance $n = d_H(\mathbf{a}, \mathbf{b}) \in \{0, \dots, m\}$.
The $m - n$ matching coordinates contribute a common factor cancelling between
numerator and denominator and summing to $(\lambda_0 + \lambda_1)^{m-n} = 1$.
Let $j$ be the number of differing coordinates with $(a_i, b_i) = (0, 1)$, so:
$$p_{\mathrm{err}}(\rho_0^{\otimes m}, \rho_1^{\otimes m}) \ge \frac{1}{2} \sum_{n=0}^{m} \binom{m}{n} c^{m-n} s^n \sum_{j=0}^{n} \binom{n}{j} \frac{(\lambda_0\lambda_1)^n}{\lambda_0^j\lambda_1^{n-j} + \lambda_0^{n-j}\lambda_1^j}.$$

Keeping only the central term(s) of the inner sum (and using $\sqrt{\lambda_0\lambda_1} = 2w \le 1/2$):
- For $n = 0$: the inner sum is $\frac{1}{2} \ge \frac{2w}{\sqrt{2m}}$.
- For even $n = 2k \ge 2$: keeping $j = k$ gives
  $\binom{2k}{k} \cdot \frac{1}{2}(\lambda_0\lambda_1)^k = \left(\binom{2k}{k} 4^{-k}\right) \cdot \frac{1}{2} (2\sqrt{\lambda_0\lambda_1})^n$.
  By elementary induction ($\left(\frac{2k+1}{2k+2}\right)^2 \ge \frac{k}{k+1}$),
  $\binom{2k}{k} 4^{-k} \ge \frac{1}{2\sqrt{k}} = \frac{1}{\sqrt{2n}} \ge \frac{1}{\sqrt{2m}}$.
  Since $\sqrt{\lambda_0\lambda_1} = 2w \le 1/2$ (as $q(1-q) \le 1/4$ and
  $p(1-p) \le 1/4$ imply $w \le 1/4$), we obtain
  $\ge \frac{2w}{\sqrt{2m}} (4w)^n$.
- For odd $n = 2k + 1 \ge 1$: keeping $j = k$ and $j = k + 1$ gives
  $2\binom{2k+1}{k} \frac{(\lambda_0\lambda_1)^{2k+1}}{(\lambda_0\lambda_1)^k(\lambda_0 + \lambda_1)} = \left(\binom{2k+1}{k} 4^{-k}\right) (2w) (4w)^n$.
  For $k = 0$, $\binom{1}{0} = 1 \ge 1/\sqrt{2}$; for $k \ge 1$,
  $\binom{2k+1}{k} 4^{-k} = \frac{2k+1}{k+1}\binom{2k}{k}4^{-k} \ge \frac{2k+1}{2(k+1)\sqrt{k}} \ge \frac{1}{\sqrt{4k+2}} = \frac{1}{\sqrt{2n}} \ge \frac{1}{\sqrt{2m}}$
  (since $(2k+1)^3 \ge 2k(k+1)^2$).

In every case $n \in \{0, \dots, m\}$, the inner sum is at least $\frac{2w}{\sqrt{2m}}(4w)^n$.
Multiplying by the outer $\frac{1}{2}$ and summing by the binomial theorem gives
$$p_{\mathrm{err}}(\rho_0^{\otimes m}, \rho_1^{\otimes m}) \ge \frac{w}{\sqrt{2m}} \sum_{n=0}^{m} \binom{m}{n} c^{m-n} (4sw)^n = \frac{w}{\sqrt{2m}}\, Q(p, q)^m,$$
where
$$Q(p, q) = c + 4sw = \frac{(1-2p)^2 + 16(1-2q)^2 p(1-p) w}{1 - 16 w^2} = \operatorname{Tr}(\rho_0^{1/2}\rho_1^{1/2}).$$

---

### 4. Exact Rational Verification Criterion

Combining Sections 2 and 3, $H(V \mid E^m) > H(V \mid Y^m U)$ (and hence $r(p) > 0$
and $p^* \ge p$) holds whenever
$$\frac{w}{\sqrt{2m}}\, Q(p, q)^m > B(p, q)^m \iff \left(\frac{Q(p, q)^2}{B(p, q)^2}\right)^m > \frac{2m}{w^2}.$$

In `run.py`:
1. `sqrt_lower(w2, bits=280)` computes $w_{\mathrm{lo}} = k / 2^{280}$ using
   `math.isqrt` and asserts the exact integer inequalities
   $w_{\mathrm{lo}}^2 \le w^2 < ((k+1)/2^{280})^2$.
2. Since $16(1-2q)^2 p(1-p) > 0$ and $1 - 16 w^2 > 0$, substituting
   $w_{\mathrm{lo}} \le w$ produces a rational lower bound $Q_{\mathrm{lo}} \le Q(p, q)$.
3. Exact `Fraction` arithmetic asserts $Q_{\mathrm{lo}}^2 > B^2$.
4. `pow_lower(Q_lo^2 / B^2, m, scale_bits=280)` computes a strictly rounded-down
   fixed-point lower bound on $(Q_{\mathrm{lo}}^2 / B^2)^m$ (every division and
   right-shift floors toward zero for nonnegative integers) and asserts it
   strictly exceeds $2m / w_{\mathrm{lo}}^2 \ge 2m / w^2$.

### Error Analysis

There are **zero** floating-point operations and **zero** truncation errors
anywhere in `run.py`. Every approximation (`sqrt_lower` and `pow_lower`) is
explicitly one-sided in the conservative direction and verified with exact
arbitrary-precision integer arithmetic.

## References

- C. H. Bennett and G. Brassard, *Quantum cryptography: Public key distribution and coin tossing*, Proc. IEEE Int. Conf. Computers, Systems and Signal Processing (1984), pp. 175–179.
- R. Renner, N. Gisin, and B. Kraus, *Information-theoretic security proof for quantum-key-distribution protocols*, Phys. Rev. A **72**, 012332 (2005) [quant-ph/0502064].
- G. Smith, J. M. Renes, and J. A. Smolin, *Structured codes improve the Bennett–Brassard-84 quantum key rate*, Phys. Rev. Lett. **100**, 170502 (2008) [quant-ph/0607018].
- M. Nussbaum and A. Szkoła, *The Chernoff lower bound for symmetric quantum hypothesis testing*, Ann. Statist. **37**, 1040–1057 (2009).
- T. Moroder, M. Curty, and N. Lütkenhaus, *One-way quantum key distribution: Simple upper bound on the secret key rate*, Phys. Rev. A **74**, 052301 (2006) [quant-ph/0603270].
