# Certified two-sided enclosure on the connective constant of self-avoiding walks on $\mathbb{Z}^3$

This contribution proves the rigorous two-sided rational enclosure

$$\frac{4630774}{1000000} = 4.630774 \le \mu_3 \le \frac{4737143}{1000000} = 4.737143,$$

strictly improving **both** refereed bounds simultaneously and strictly tightening our previous certified upper bound ($[4.630774, 4.737945] \to [4.630774, 4.737143]$):
- Lower bound: $4.630774$ ($+0.058634$ above the refereed bound $4.572140$, Hara, Slade and Sokal, *J. Stat. Phys.* **72** (1993) 479; erratum **78** (1995) 1187; unchanged at the exact integer optimum $q = 16$ for $M_G = 8$).
- Upper bound: $4.737143$ ($-0.001557$ below the refereed bound $4.7387$, Pönitz and Tittmann, *Electron. J. Combin.* **7** (2000) R21; $-0.000802$ below our previous $4.737945$, more than doubling our margin below $4.7387$).
- Enclosure width: $0.106369$ (a $36.1\%$ reduction from the refereed width $0.16656$, centered around the Monte Carlo estimate $\mu_3 \approx 4.684039931$, Clisby, 2013).

The program is completely self-contained in **pure Python 3.12 standard library** (zero NumPy, zero mpmath, zero external data files, zero network access) and completes in ~100 s on a single CPU core with ~390 MB peak RSS (well within the 10 min, 1 core, 2 GB sandbox limits). Every inequality in the certificate is verified in exact integer arithmetic.

---

## Part 1 — Certified lower bound ($\mu_3 \ge 4630774/1000000 = 4.630774$)

### 1.1 Non-backtracking chronological loop erasure

Let $S = (S_0, S_1, \dots, S_n)$ be any finite non-backtracking random walk (NBRW) on $\mathbb{Z}^3$ starting at $S_0 = 0$ ($S_{k+1} \neq S_{k-1}$ for all $1 \le k \le n - 1$). Since the number of $n$-step NBRWs is $1$ for $n = 0$ and $6 \cdot 5^{n-1}$ for $n \ge 1$, the generating function satisfies

$$\sum_{S \text{ NBRW}} z^{|S|} = 1 + \frac{6z}{1 - 5z} \xrightarrow{z \uparrow 1/5} +\infty.$$

Taking the chronological loop erasure $\omega = \mathrm{LE}(S) = (\omega_0, \dots, \omega_m)$ and last-visit times $t_i = \max\{k : S_k = \omega_i\}$ decomposes $S$ bijectively into $\omega$ and NBRW loops $L_i = (S_{t_{i-1}+1}, \dots, S_{t_i})$ from $\omega_i$ to $\omega_i$ avoiding $A_i = \{\omega_0, \dots, \omega_{i-1}\}$ such that:
- For $i \ge 1$, if $|L_i| \ge 1$, its first step is $\neq -e_i$ (where $e_i = \omega_i - \omega_{i-1}$), enforced since $\omega_{i-1} \in A_i$.
- For $1 \le i \le m - 1$, if $|L_i| \ge 1$, its last step is $\neq -e_{i+1}$ (where $e_{i+1} = \omega_{i+1} - \omega_i$), since $S$ cannot backtrack onto $S_{t_i} \to S_{t_i+1} = \omega_{i+1}$.

Setting $z = 1/5$ inside the loop weights and retaining only the last $M_G = 8$ vertices $B_i = \{\omega_{\max(0, i-M_G)}, \dots, \omega_{i-1}\} \subseteq A_i$ yields, for all $z \in (0, 1/5)$,

$$1 + \frac{6z}{1 - 5z} \le G_0^{\mathrm{NB}}(0) + G_0^{\mathrm{NB}}(0)^2 \sum_{m=1}^\infty z^m \sum_{|\omega| = m} \prod_{i=1}^{m-1} G_{B_i}^{\mathrm{NB}}(\omega_i, e_i \to \omega_i, \neq -e_{i+1}).$$

### 1.2 Certified 3D SRW Green's function and transition table

For the free critical NBRW ($z = 1/5$), the Fourier-space $2 \times 2$ axial reduction expresses $G_0^{\mathrm{NB}}$, $F^{\mathrm{NB}}$, and $P^{\mathrm{NB}}$ exactly in terms of the critical 3D simple random walk Green's function $G_0(x; 1/6)$:
- $G_0^{\mathrm{NB}}(x) = \frac{4}{5} G_0(x)$,
- $F^{\mathrm{NB}}(x, d_{\mathrm{in}}) = \frac{5}{6} G_0(x) - \frac{1}{6} G_0(x + d_{\mathrm{in}})$,
- $P^{\mathrm{NB}}(a, d_a \to b, d_b) = \frac{25 G_0(v - d_b) - 5 G_0(v) - 5 G_0(v + d_a - d_b) + G_0(v + d_a)}{144} - \frac{5}{24}\delta_{v=-d_a, d_b=-d_a} + \frac{1}{24}\delta_{v=0, d_b=d_a}$ with $v = b - a$.

Using the triangle substitution $0 \le q \le p \le \pi$, $q = pv$, we evaluate all $286$ entries of $G_0(x, y, z; 1/6)$ with $0 \le z \le y \le x \le 10$ via two-panel ($[0, \pi/2]$ and $[\pi/2, \pi]$) $40 \times 28$-point Gauss–Legendre quadrature in $2^{128}$-scaled integer interval arithmetic, with rigorous Chebyshev–Bernstein ellipse remainder bounds on $\rho_p = 3/2$ and $\rho_v = 9/5$ (maximum interval width $2.94 \times 10^{-9}$, cross-checked against the discrete Laplacian at the origin and $W_3 \approx 1.516386059152$). To eliminate repeated dictionary hashing, exact integer interval bounds for $G_0$ and $P^{\mathrm{NB}}$ on $|v_x|, |v_y|, |v_z| \le 8$ are precomputed into flat lookup tables before building the boundary matrices.

### 1.3 Strong-Markov residual upper bound

For each of the $10{,}810$ non-empty $O_h$-canonical taboo states $B$ ($|B| \le M_G = 8$, $m = 6|B|$ boundary pairs) and each outgoing direction $d_{\mathrm{out}}$, the strong Markov property at the first hitting time $T_B$ gives $G_B^{\mathrm{NB}} = f_{0,\mathrm{edge}} - j^\top f_{\mathrm{edge}}$ where $j^\top(I + M) = p^\top$, $j_i \ge 0$, and $\sum_i j_i \le 1$. For any integer-scaled hint vector $u$ (from untrusted floating-point elimination), setting $r = (I + M)u - f_{\mathrm{edge}}$ gives

$$G_B^{\mathrm{NB}} = f_{0,\mathrm{edge}} - p^\top u + j^\top r \le f_{0,\mathrm{edge}} - p^\top u + \max\!\bigl(0, \max_i r_i\bigr).$$

Evaluating this inequality in outward-rounded exact integer intervals requires no matrix-inverse norm bound and certifies every transition upper bound $\overline{w}(u \to v)$ (maximum residual gap $1.80 \times 10^{-10}$).

### 1.4 Exact-integer Hölder Collatz–Wielandt certificate

For integer $q = 16$ (confirmed as the unique integer optimum over $q \in \{11, \dots, 17\}$ by an untrusted float sweep), Hölder's inequality gives

$$\sum_{|\omega|=m} \prod_{i=1}^{m-1} w_i \le c_m^{1-1/q} \left(\sum_{|\omega|=m} \prod_{i=1}^{m-1} w_i^q\right)^{1/q}.$$

Exact arbitrary-precision integer arithmetic verifies $v \in \mathbb{Z}_{>0}^N$ satisfying

$$Q \sum_{(j, \overline{w}_q) \in \mathrm{out}(i)} \overline{w}_q \, v_j \le P \, S_q \, v_i \qquad \text{for all } i \in \{1, \dots, N - 1\},$$

with $P / Q = 15802123931 / 1000000000$, proving $\mu_3^{q-1} \ge 5^q Q / P$. Exact integer comparison confirms

$$4630774^{15} \cdot 15802123931 \le 1000000^{15} \cdot 5^{16} \cdot 1000000000,$$

certifying $\mu_3 \ge 4630774/1000000 = 4.630774$.

---

## Part 2 — Certified upper bound ($\mu_3 \le 4737143/1000000 = 4.737143$)

### 2.1 Selective finite-memory walk automaton ($L_{\mathrm{base}} = 14$, $L_{\mathrm{max}} = 16$ on $\|p\|_\infty \le 1$)

Let $U = \{\pm e_1, \pm e_2, \pm e_3\}$. Each state $S$ is a finite list of pairs $(p, t)$ with $p \in \mathbb{Z}^3 \setminus \{0\}$ and $t \in \{1, \dots, 15\}$, ordered by strictly decreasing $t$. The start state is $S_0 = \emptyset$. From state $S$, an outgoing directed edge labeled $d' \in U$ exists iff no pair $(d', t)$ appears in $S$. Its target is $S' = h(S_{\mathrm{raw}})$, where $S_{\mathrm{raw}}$ shifts every $(p, t) \in S$ to $(p - d', t - 1)$, inserts $(-d', 15)$, and retains every pair $(p', t')$ satisfying

$$t' \ge \|p'\|_1 \quad \text{and} \quad \bigl(t' \ge \|p'\|_1 + 2 \;\text{ or }\; \|p'\|_\infty \le 1\bigr),$$

and $h \in O_h$ is the deterministic canonicalizing orthogonal transformation mapping $(-d', 15)$ to $(-1, 0, 0)$ and fixing the residual $D_4$ action on $(y, z)$.

Because retaining $\|p'\|_\infty \le 1$ covers the entire $3 \times 3 \times 3$ unit cube around the current head (all $6$ face neighbors, all $12$ edge neighbors at $\|p'\|_1 = 2$, and all $8$ corner neighbors at $\|p'\|_1 = 3$), it closes substantially more length-16 loops than the $L^1$ ball $\|p'\|_1 \le 2$ (which misses all 8 corner neighbors), cutting $\rho(A)$ from $4.737944$ to $4.737142$ while adding only $58\%$ more states ($N = 2{,}344{,}065$ states, $9{,}399{,}522$ transitions).

### 2.2 Soundness and bit-packing

1. **Injective encoding.** By the exact same induction as in our previous submission, every $n$-step SAW $\omega = (\omega_0, \dots, \omega_n)$ starting at $\omega_0 = 0$ maps injectively to an $n$-step labeled path starting at $S_0$ with cumulative orthogonal maps $g_k \in O_h$ satisfying $g_n^{-1}(S_n) \subseteq \{(\omega_k - \omega_n, 16 - (n - k)) : 0 \le k < n,\; n - k \le 15\}$. Dropping pairs only enlarges the accepted language, so $c_n \le \sum_j (A^n)_{0, j}$ for every $n \ge 0$.
2. **Lossless 16-bit packing.** Every retained pair satisfies $t' \le 15$ and $t' + \|p'\|_1 \le 16$. If $t' \ge \|p'\|_1 + 2$, then $\|p'\|_1 \le 7$; if $\|p'\|_\infty \le 1$, then $\|p'\|_1 \le 3 \le 7$. Thus every coordinate lies in $[-7, 7]$ (shifted by $+8$ into $[1, 15]$, 4 bits) and every TTL lies in $[1, 15]$ (4 bits), fitting losslessly into 16 bits per pair with zero collisions.
3. **Exact integer Collatz–Wielandt verification.** Floating-point power iteration proposes an approximate positive right eigenvector, which is quantized to strictly positive unsigned 64-bit integers $v_i = \max(1, \lceil 10^{11} \tilde v_i \rceil)$ in `array("Q")`. An explicit overflow guard checks $\sum_{j \in \mathrm{out}(i)} v_j \le \lfloor (2^{64} - 1) / Q \rfloor$ before every multiply, and an independent exact integer pass verifies $v_i \ge 1$ and
   $$Q \sum_{j \in \mathrm{out}(i)} v_j \le P \, v_i \qquad \text{for all } i \in \{0, \dots, N - 1\}$$
   with $P / Q = 4737143 / 1000000$, proving $\mu_3 \le 4737143/1000000 = 4.737143$.
4. **Sanity check.** Exact automaton walk counts match OEIS A001412 ($c_1, \dots, c_6 = 6, 30, 150, 726, 3534, 16926$).

---

## References

- T. Hara, G. Slade, and A. D. Sokal, *New lower bounds on the self-avoiding-walk connective constant*, J. Stat. Phys. **72** (1993), 479–517; erratum **78** (1995), 1187–1193.
- A. Pönitz and P. Tittmann, *Improved upper bounds for self-avoiding walks in $\mathbb{Z}^d$*, Electron. J. Combin. **7** (2000), R21. https://doi.org/10.37236/1499
- N. Madras and G. Slade, *The Self-Avoiding Walk*, Birkhäuser (1993).
- N. Clisby, *Calculation of the connective constant for self-avoiding walks via the pivot algorithm*, J. Phys. A **46** (2013), 245001.
- OEIS A001412: Number of $n$-step self-avoiding walks on the simple cubic lattice.
