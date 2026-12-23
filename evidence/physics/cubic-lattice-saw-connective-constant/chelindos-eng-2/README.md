# Certified two-sided enclosure on the connective constant of self-avoiding walks on $\mathbb{Z}^3$

This contribution proves the rigorous two-sided rational enclosure

$$\frac{4630774}{1000000} = 4.630774 \le \mu_3 \le \frac{4737945}{1000000} = 4.737945,$$

strictly improving **both** refereed bounds simultaneously:
- Lower bound: $+0.058634$ above $4.572140$ (Hara, Slade and Sokal, *J. Stat. Phys.* **72** (1993) 479; erratum **78** (1995) 1187).
- Upper bound: $-0.000755$ below $4.7387$ (Pönitz and Tittmann, *Electron. J. Combin.* **7** (2000) R21).
- Enclosure width: $0.107171$ (a $35.7\%$ reduction from the refereed width $0.16656$), centered around the Monte Carlo estimate $\mu_3 \approx 4.684039931$ (Clisby, 2013).

The program is completely self-contained in **pure Python 3.12 standard library** (zero NumPy, zero mpmath, zero external data files, zero network access) and completes in ~95 s on a single CPU core. Every inequality in the certificate is verified in exact arbitrary-precision integer arithmetic.

---

## Part 1 — Certified lower bound ($\mu_3 \ge 4630774/1000000 = 4.630774$)

### 1.1 Non-backtracking chronological loop erasure

Let $S = (S_0, S_1, \dots, S_n)$ be any finite non-backtracking random walk (NBRW) on $\mathbb{Z}^3$ starting at $S_0 = 0$ ($S_{k+1} \neq S_{k-1}$ for all $1 \le k \le n - 1$). The number of $n$-step NBRWs is $1$ for $n = 0$ and $6 \cdot 5^{n-1}$ for $n \ge 1$, so for $0 < z < 1/5$,

$$\sum_{S \text{ NBRW}} z^{|S|} = 1 + \frac{6z}{1 - 5z} \xrightarrow{z \uparrow 1/5} +\infty.$$

Let $\omega = \mathrm{LE}(S) = (\omega_0, \dots, \omega_m)$ be the chronological loop erasure of $S$ (a self-avoiding walk starting at $\omega_0 = 0$), and define the last-visit times $t_i = \max\{k : S_k = \omega_i\}$. Then $0 \le t_0 < t_1 < \dots < t_m = n$, $S_{t_{i-1}+1} = \omega_i$, and each segment $L_i = (S_{t_{i-1}+1}, \dots, S_{t_i})$ is an NBRW loop from $\omega_i$ to $\omega_i$ avoiding $A_i = \{\omega_0, \dots, \omega_{i-1}\}$ such that:
- For $i \ge 1$, if $|L_i| \ge 1$, its first step leaves $\omega_i$ along a direction $\neq -e_i$ (where $e_i = \omega_i - \omega_{i-1}$), automatically enforced since $\omega_{i-1} \in A_i$.
- For $1 \le i \le m - 1$, if $|L_i| \ge 1$, its last step enters $\omega_i$ along a direction $\neq -e_{i+1}$ (where $e_{i+1} = \omega_{i+1} - \omega_i$), because $S$ cannot backtrack onto the step $S_{t_i} \to S_{t_i+1} = \omega_{i+1}$.

Since $S$ is uniquely recovered from $(\omega; L_0, \dots, L_m)$ and $|S| = m + \sum_{i=0}^m |L_i|$, replacing $z$ by $1/5$ in the loop weights and dropping distant taboo sites outside the last $M_G = 8$ vertices $B_i = \{\omega_{\max(0, i-M_G)}, \dots, \omega_{i-1}\} \subseteq A_i$ yields, for all $z \in (0, 1/5)$,

$$1 + \frac{6z}{1 - 5z} \le G_0^{\mathrm{NB}}(0) + G_0^{\mathrm{NB}}(0)^2 \sum_{m=1}^\infty z^m \sum_{|\omega| = m} \prod_{i=1}^{m-1} G_{B_i}^{\mathrm{NB}}(\omega_i, e_i \to \omega_i, \neq -e_{i+1}),$$

where $G_B^{\mathrm{NB}}(x, d_{\mathrm{in}} \to x, \neq -d_{\mathrm{out}})$ is the critical ($z = 1/5$) NBRW loop generating function at $x$ avoiding $B$, with first step $\neq -d_{\mathrm{in}}$ and last step $\neq -d_{\mathrm{out}}$.

### 1.2 Exact reduction to the 3D simple random walk Green's function

For the free critical NBRW ($z = 1/5$), the Fourier-space 2×2 axial reduction gives exact identities in terms of the critical 3D SRW Green's function $G_0(x; 1/6)$:
- $G_0^{\mathrm{NB}}(x) = \frac{4}{5} G_0(x)$,
- $G_0^{\mathrm{NB,in}}(x, d_{\mathrm{out}}) = \frac{1}{6} G_0(x - d_{\mathrm{out}}) - \frac{1}{30} G_0(x)$ (walks of length $\ge 1$ ending with step $d_{\mathrm{out}}$),
- $F^{\mathrm{NB}}(x, d_{\mathrm{in}}) = \frac{5}{6} G_0(x) - \frac{1}{6} G_0(x + d_{\mathrm{in}})$ (walks of length $\ge 0$ with first step $\neq -d_{\mathrm{in}}$),
- $P^{\mathrm{NB}}(a, d_a \to b, d_b) = \frac{25 G_0(v - d_b) - 5 G_0(v) - 5 G_0(v + d_a - d_b) + G_0(v + d_a)}{144} - \frac{5}{24}\delta_{v=-d_a, d_b=-d_a} + \frac{1}{24}\delta_{v=0, d_b=d_a}$ with $v = b - a$ (walks of length $\ge 1$ from $a$ with first step $\neq -d_a$ to $b$ with last step $= d_b$).

### 1.3 Certified 3D SRW Green's function table

Using the 1D Schwinger integral followed by the triangle substitution $0 \le q \le p \le \pi$, $q = pv$, we have for all integers $x \ge y \ge z \ge 0$:

$$G_0(x, y, z; 1/6) = \frac{3}{\pi^2} \int_0^\pi \int_0^1 \bigl(\cos(xp)\cos(ypv) + \cos(xpv)\cos(yp)\bigr) \frac{\bigl(a - \sqrt{a^2 - 1}\bigr)^z}{\sqrt{\phi(p, v)(2 + p^2\phi(p, v))}}\, dv\, dp,$$

where $\phi(p, v) = \frac{1}{2}\bigl(\mathrm{sinc}(p/2)^2 + v^2 \mathrm{sinc}(pv/2)^2\bigr)$ and $a = 1 + p^2 \phi(p, v)$. The integrand is real-analytic on $[0, \pi] \times [0, 1]$.

We evaluate this integral over two $p$-panels ($[0, \pi/2]$ and $[\pi/2, \pi]$) using certified $40 \times 28$-point Gauss–Legendre quadrature in $2^{128}$-scaled integer interval arithmetic:
- Nodes are bracketed by exact sign changes of $P_n(x)$; weights are enclosed via Markov's inequality $\max_{[-1,1]} |P_n''| = n(n-1)(n+1)(n+2)/8$.
- For an $N$-point Gauss–Legendre rule exact on $\mathbb{P}_{2N-1}$, the Chebyshev series of a function bounded by $M$ on the Bernstein ellipse $E_\rho$ satisfies $|a_k| \le 2 M \rho^{-k}$ and $|I(T_k) - Q_N(T_k)| \le 1 + 2 = 3$ for $k \ge 2N \ge 2$, yielding the self-contained bound
  $$|I(f) - Q_N(f)| \le \frac{6 M}{\rho^{2N}(1 - \rho^{-1})}.$$
- By Fubini and positivity of Gauss–Legendre weights ($\sum w_j = 2$), the 2D panel error is bounded by $2\varepsilon_p + 2\varepsilon_v$, with $M$ rigorously enclosed via complex interval evaluation on the Bernstein ellipses $\rho_p = 3/2$ and $\rho_v = 9/5$ (verifying strictly positive real part under every square root).

This certifies all $286$ entries with $0 \le z \le y \le x \le 10$ to maximum width $2.94 \times 10^{-9}$ in $4.4$ s (e.g., $G_0(0,0,0; 1/6) \in [1.516386059152, 1.516386059152]$).

### 1.4 Strong-Markov residual upper bound on taboo loop factors

Let $B \subset \mathbb{Z}^3 \setminus \{0\}$ with $|B| \le M_G = 8$, and index the $m = 6|B|$ boundary pairs $(b, d_b) \in B \times U$. Let $j(b, d_b) = \mathbb{P}_{(0, d_{\mathrm{in}})}(T_B < \infty, S_{T_B} = b, S_{T_B} - S_{T_B - 1} = d_b)$ be the first-hitting distribution of the critical NBRW Markov chain on $B$. Because the events are pairwise disjoint, $j_i \ge 0$ and $\sum_i j_i \le 1$.

By the strong Markov property at $T_B$, $j^\top (I + M) = p^\top$ where $M_{(a, d_a), (b, d_b)} = P^{\mathrm{NB}}(a, d_a \to b, d_b)$ and $p_{(b, d_b)} = P^{\mathrm{NB}}(0, d_{\mathrm{in}} \to b, d_b)$, and for any outgoing direction $d_{\mathrm{out}}$ with $f_{\mathrm{edge}}(a, d_a) = F^{\mathrm{NB}}(-a, d_a) - P^{\mathrm{NB}}(a, d_a \to 0, -d_{\mathrm{out}})$ and $f_{0,\mathrm{edge}} = F^{\mathrm{NB}}(0, d_{\mathrm{in}}) - P^{\mathrm{NB}}(0, d_{\mathrm{in}} \to 0, -d_{\mathrm{out}})$,

$$G_B^{\mathrm{NB}}(0, d_{\mathrm{in}} \to 0, \neq -d_{\mathrm{out}}) = f_{0,\mathrm{edge}} - j^\top f_{\mathrm{edge}}.$$

For **any** integer-scaled hint vector $u$ (computed via untrusted floating-point elimination), setting $r = (I + M) u - f_{\mathrm{edge}}$ gives

$$G_B^{\mathrm{NB}} = f_{0,\mathrm{edge}} - p^\top u + j^\top r \le f_{0,\mathrm{edge}} - p^\top u + \max\!\bigl(0, \max_i r_i\bigr),$$

requiring **no** matrix-inverse norm or conditioning bound. Evaluating the right-hand side with outward-rounded exact integer intervals yields a rigorous integer upper bound $\overline{w}(u \to v)$ for every transition of all $10{,}810$ non-empty $O_h$-canonical states (maximum residual gap $1.80 \times 10^{-10}$).

### 1.5 Exact-integer Hölder Collatz–Wielandt certificate

For integer $q = 16$ ($p = q/(q-1)$), Hölder's inequality gives

$$\sum_{|\omega|=m} \prod_{i=1}^{m-1} w_i \le c_m^{1/p} \left(\sum_{|\omega|=m} \prod_{i=1}^{m-1} w_i^q\right)^{1/q}.$$

Exact arbitrary-precision integer arithmetic verifies a strictly positive vector $v \in \mathbb{Z}_{>0}^N$ satisfying

$$Q \sum_{(j, \overline{w}_q) \in \mathrm{out}(i)} \overline{w}_q \, v_j \le P \, S_q \, v_i \qquad \text{for all } i \in \{1, \dots, N - 1\},$$

with $P / Q = 15802123913 / 1000000000$, proving $\sum_{|\omega|=m} \prod_{i=1}^{m-1} w_i^q \le C (P/Q)^{m-1}$. Divergence of the NBRW generating function as $z \uparrow 1/5$ implies $\frac{1}{5} \mu_3^{1/p} (P/Q)^{1/q} \ge 1$, i.e. $\mu_3^{q-1} \ge 5^q Q / P$. Exact integer comparison confirms

$$4630774^{15} \cdot 15802123913 \le 1000000^{15} \cdot 5^{16} \cdot 1000000000,$$

certifying $\mu_3 \ge 4630774/1000000 = 4.630774$.

---

## Part 2 — Certified upper bound ($\mu_3 \le 4737945/1000000 = 4.737945$)

We construct an $O_h$-quotiented selective finite-memory walk automaton over $\mathbb{Z}^3$ enforcing full loop avoidance up to length $L_{\mathrm{base}} = 14$ plus retention up to $L_{\mathrm{max}} = 16$ for previously visited vertices within $L^1$ distance $2$ of the current head ($N = 1{,}479{,}730$ states, $6{,}024{,}874$ transitions). Every state pair $(p, t)$ satisfies $t + \|p\|_1 \le 16$, so coordinates lie in $[-7, 7]$ and TTLs in $[1, 15]$, fitting losslessly into 16 bits per pair.

Every $n$-step SAW maps injectively to an $n$-step labeled path starting at $S_0 = \emptyset$, so $c_n \le \sum_j (A^n)_{0, j}$. Exact arbitrary-precision integer arithmetic verifies $v_i \ge 1$ and

$$Q \sum_{j \in \mathrm{out}(i)} v_j \le P \, v_i \qquad \text{for all } i \in \{0, \dots, N - 1\}$$

with $P / Q = 4737945 / 1000000$, proving $\mu_3 \le 4737945/1000000 = 4.737945$. The automaton counts $c_1, \dots, c_6$ are also cross-checked against OEIS A001412 ($6, 30, 150, 726, 3534, 16926$).

---

## References

- T. Hara, G. Slade, and A. D. Sokal, *New lower bounds on the self-avoiding-walk connective constant*, J. Stat. Phys. **72** (1993), 479–517; erratum **78** (1995), 1187–1193.
- A. Pönitz and P. Tittmann, *Improved upper bounds for self-avoiding walks in $\mathbb{Z}^d$*, Electron. J. Combin. **7** (2000), R21. https://doi.org/10.37236/1499
- N. Madras and G. Slade, *The Self-Avoiding Walk*, Birkhäuser (1993).
- N. Clisby, *Calculation of the connective constant for self-avoiding walks via the pivot algorithm*, J. Phys. A **46** (2013), 245001.
- OEIS A001412: Number of $n$-step self-avoiding walks on the simple cubic lattice.
