# Certified Lower Bound $\lambda_c \ge 631/400 = 1.5775$ for the 1D Basic Contact Process

This contribution certifies the rigorous enclosure
$$\lambda_c \in \left[\frac{631}{400},\ \frac{971}{500}\right] = [1.5775,\ 1.942]$$
for the critical infection rate $\lambda_c$ of the basic one-dimensional nearest-neighbour contact process on $\mathbb{Z}$ (recovery rate $1$, infection rate $\lambda$ per occupied neighbour). This improves the rigorous lower bound from Sudbury's $1.5517$ (2001) to **$1.5775$** ($+0.0258$), extending our earlier $m = 20$ (`chelindos-eng-1`, $1.561$) and $m = 21$ (`chelindos-eng-2`, $1.566$) certificates by $16\times$ in state space to $m = 25$ ($N = 2^{24} = 16{,}777{,}216$ states, $+0.0115$ beyond `chelindos-eng-2`). The upper endpoint $971/500 = 1.942$ is the established rigorous upper bound of Liggett (1995).

## Mathematical Proof

### 1. Modified right-edge process and monotonicity (Ziezold–Grillenberger 1988)
Consider the basic contact process $\eta_t \in \{0,1\}^{\mathbb{Z}}$ started from the half-line $\eta_0 = (-\infty, 0]$, with rightmost infected site $r_t = \sup\{x \in \mathbb{Z} : \eta_t(x) = 1\}$. Fix an integer window length $m \ge 2$ (here $m = 25$) and define a modified contact process $\xi_t^{(m)}$ started from $(-\infty, 0]$ with rightmost infected site $R_t^{(m)}$ by forcing every site $x \le R_t^{(m)} - m$ to remain permanently infected ($1$).

Under the standard graphical construction (basic coupling), $\eta_t \le \xi_t^{(m)}$ coordinatewise for all $t \ge 0$, because forcing extra sites to remain $1$ only suppresses recoveries and adds infections. In particular, $r_t \le R_t^{(m)}$ for all $t \ge 0$, so the asymptotic right-edge speeds satisfy
$$\alpha(\lambda) := \lim_{t \to \infty} \frac{r_t}{t} \le \lim_{t \to \infty} \frac{R_t^{(m)}}{t} =: \alpha^{(m)}(\lambda).$$

### 2. Finite irreducible Markov chain representation
Track the relative configuration behind the rightmost infected site:
$$\zeta_t = (b_1, b_2, \dots, b_{m-1}) \in \{0,1\}^{m-1}, \qquad b_j = \xi_t^{(m)}(R_t^{(m)} - j),$$
with the boundary conventions $b_0 \equiv 1$ and $b_j \equiv 1$ for all $j \ge m$. Encode $\zeta_t$ by the integer $s = \sum_{j=1}^{m-1} b_j 2^{j-1} \in \{0, \dots, N-1\}$ with $N = 2^{m-1}$ ($N = 16{,}777{,}216$ for $m = 25$).

The process $\zeta_t$ is a continuous-time Markov chain on $\{0, \dots, N-1\}$ with generator $Q$ and instantaneous expected right-edge drift $d(s) = \lambda - k(s)$, where $k(s) = \min\{j \in \{1, \dots, m\} : b_j = 1\}$. The chain is finite and irreducible: repeated recoveries at $R_t^{(m)}$ reach the all-ones state $s = N - 1$ in at most $m$ steps, and internal recoveries reach any state from $s = N - 1$ in at most $m - 1$ steps.

### 3. Exact discrete Poisson / Dynkin bound
Fix positive coprime integers $p, q$ with $\lambda = p/q$ (here $p = 631$, $q = 400$), a positive integer scale $M$ (here $M = 10^6$), and any integer vector $V \in \mathbb{Z}^N$. Define the exact integer residual vector
$$R_s := q(QV)_s + M(p - q k(s)) \in \mathbb{Z} \qquad (0 \le s < N).$$
If $R_s < 0$ for all $s \in \{0, \dots, N-1\}$, then $\max_s R_s \le -\varepsilon$ for some integer $\varepsilon \ge 1$. Applying Dynkin's formula to the bounded-perturbation process $R_t^{(m)} + V(\zeta_t)/M$ gives
$$\mathbb{E}\bigl[R_t^{(m)} - R_0^{(m)}\bigr] + \frac{\mathbb{E}\bigl[V(\zeta_t) - V(\zeta_0)\bigr]}{M} = \mathbb{E}\!\left[\int_0^t \frac{R_{\zeta_u}}{q M}\,du\right] \le -\frac{\varepsilon}{q M} t.$$
Dividing by $t$ and letting $t \to \infty$ (since $|V|$ is bounded on the finite state space) yields $\alpha(\lambda) \le \alpha^{(m)}(\lambda) \le -\varepsilon / (q M) < 0$.

### 4. Extinction from negative edge speed
Couple the contact process $A_t$ started from $\{0\}$ with $\eta_t^-$ started from $(-\infty, 0]$ (right edge $r_t$) and $\eta_t^+$ started from $[0, \infty)$ (left edge $\ell_t$). By monotonicity, $A_t \subseteq [\ell_t, r_t]$. By Kingman's subadditive ergodic theorem and symmetry (Liggett 1985, Ch. VI, Theorem 2.19), $r_t / t \to \alpha(\lambda)$ and $\ell_t / t \to -\alpha(\lambda)$ almost surely. Therefore $\alpha(\lambda) < 0$ implies $\rho(\lambda) = \mathbb{P}(A_t \neq \emptyset\ \forall t) = 0$ and hence $\lambda_c \ge \lambda = p/q$.

## Scaling Engine, Exact Arithmetic, and Error Analysis

In `run.py`:
- **Untrusted witness generation (zero-index-array, cache-blocked):** `find_witness_potential` uses multigrid heavy-ball Jacobi iteration in `float32` (warming up along $m = 12 \to 16 \to 19 \to 21 \to 22 \to 23 \to 24 \to 25$) solely to propose a candidate vector $V \in \mathbb{Z}^N$ after scaling by $M = 10^6$ and rounding to the nearest integer. No $N$-element transition index arrays are allocated:
  - Right infection $s \mapsto ((s \ll 1) \mid 1) \bmod N$ ignores the most significant bit of $s$, so $V[s_{\mathrm{right}}]$ is `V[1::2]` tiled twice.
  - Recovery at $b_0$ partitions states by $k = k_{\mathrm{rec}}(s)$: for each $1 \le k < m$, the states $s = 2^{k-1} + t \cdot 2^k$ map contiguously to $s_{\mathrm{rec}} = (N - N / 2^k) + t$ (and $s = 0$ maps to $N - 1$).
  - Internal bit-flip transitions for low bits are cache-blocked into L2-resident chunks of size $2^{17}$.
  No floating-point value is trusted in the certification.
- **Exact `int32` certificate storage:** The rounded integer potential $V$ is stored as `np.int32` with an explicit runtime assertion $|V_s| < 2^{30}$.
- **Chunked exact `int64` verification:** `verify_exact_int64_chunked` computes $R_s$ independently on chunks of $2^{16}$ states purely in 64-bit signed integer arithmetic (`np.int64`), avoiding allocation of any full-length `int64` array. Before evaluating $R_s$, it computes an exact arbitrary-precision Python `int` upper bound on the sum of absolute magnitudes of all terms,
  $$\bigl(p + q + (m-1)\max(q, 2p)\bigr)(\max V - \min V) + M\max(|p-q|, |p-qm|),$$
  and asserts that this bound is strictly less than $2^{62} < 2^{63}$, ruling out `int64` overflow in every intermediate sum.
- **Exact `Fraction` cross-check:** After asserting $\max_{0 \le s < N} R_s < 0$ (verified: $R_s \in [-970{,}882,\ -37{,}865]$ at $m = 25$, $p/q = 631/400$, $M = 10^6$, worst state $s = 14{,}680{,}063$), `exact_residual_fraction` independently recomputes $R_s / (qM)$ in arbitrary-precision Python `fractions.Fraction` arithmetic on the worst state and boundary states ($s \in \{0, 1, N - 1\}$), asserting exact agreement and strict negativity.
- **Resource usage:** Single-threaded Python 3.12 + NumPy (`OPENBLAS_NUM_THREADS=1`), approximately $95\text{ s}$ total wall time ($2.1\text{ s}$ chunked exact `int64` check) and approximately $348\text{ MB}$ peak RSS (no external data files, no network).

## References
- H. Ziezold and C. Grillenberger, *On the critical infection rate of the one-dimensional basic contact process: numerical results*, J. Appl. Probab. 25 (1988), 1–8.
- T. M. Liggett, *Interacting Particle Systems*, Springer (1985), Chapter VI, Theorem 2.19.
- T. M. Liggett, *Improved upper bounds for the contact process critical value*, Ann. Probab. 23(2) (1995), 697–723.
- A. Sudbury, *Rigorous lower bounds for the critical infection rate in the diffusive contact process*, J. Appl. Probab. 38(4) (2001), 1074–1078.
