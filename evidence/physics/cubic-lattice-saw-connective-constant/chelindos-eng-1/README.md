# Certified upper bound on the connective constant of self-avoiding walks on $\mathbb{Z}^3$

This contribution proves the rigorous interval enclosure

$$3 \le \mu_3 \le \frac{4737945}{1000000} = 4.737945,$$

strictly improving the refereed upper bound $\mu_3 \le 4.7387$ (Pönitz and Tittmann, *Electron. J. Combin.* **7** (2000) R21) by $0.000755$.

## Method

We construct a finite directed multigraph (finite-memory walk automaton) over $\mathbb{Z}^3$ that enforces full loop avoidance up to length $L_{\mathrm{base}} = 14$ together with extended retention up to length $L_{\mathrm{max}} = 16$ for previously visited vertices within $L^1$ distance $2$ of the current head, quotiented by the 48-element octahedral symmetry group $O_h$. The resulting automaton has $N = 1{,}479{,}730$ states and spectral radius $\rho(A) \approx 4.73794395$.

We then certify $\rho(A) \le P / Q = 4737945 / 1000000$ in exact Python arbitrary-precision integer arithmetic using the Collatz–Wielandt inequality:

$$Q \sum_{j \in \mathrm{out}(i)} v_j \le P \, v_i \qquad \text{for every } i \in \{0, \dots, N - 1\},$$

with a strictly positive integer vector $v \in \mathbb{Z}_{>0}^N$.

## Proof of soundness and error analysis

1. **Automaton definition.** Let $U = \{\pm e_1, \pm e_2, \pm e_3\}$. Each state $S$ is a finite list of pairs $(p, t)$ with $p \in \mathbb{Z}^3 \setminus \{0\}$ and $t \in \{1, \dots, 15\}$, ordered by strictly decreasing $t$ (all $t$ distinct). The start state is $S_0 = \emptyset$. From state $S$, an outgoing directed edge labeled $d' \in U$ exists iff no pair $(d', t)$ appears in $S$. Its target is $S' = h(S_{\mathrm{raw}})$, where $S_{\mathrm{raw}}$ is obtained by shifting every $(p, t) \in S$ to $(p - d', t - 1)$, inserting $(-d', 15)$, and keeping each pair $(p', t')$ satisfying
   $$t' \ge \|p'\|_1 \quad \text{and} \quad \bigl(t' \ge \|p'\|_1 + 2 \;\text{ or }\; \|p'\|_1 \le 2\bigr),$$
   and $h \in O_h$ is the deterministic canonicalizing orthogonal map defined in step 3 below. Note that $p' = 0$ can never occur because it would require $(d', t) \in S$ with $t \ge 2$, which is forbidden.

2. **Injective encoding of self-avoiding walks.** By induction on $n$, every $n$-step self-avoiding walk $\omega = (\omega_0, \dots, \omega_n)$ on $\mathbb{Z}^3$ starting at $\omega_0 = 0$ generates an $n$-step labeled path $S_0 \xrightarrow{d'_0} S_1 \xrightarrow{d'_1} \dots \xrightarrow{d'_{n-1}} S_n$ in the automaton together with orthogonal maps $g_k \in O_h$ ($g_0 = I$, $g_{k+1} = h_k \circ g_k$) satisfying
   $$g_n^{-1}(S_n) \subseteq \{ (\omega_k - \omega_n,\; 16 - (n - k)) : 0 \le k < n,\; n - k \le 15 \}.$$
   - *Base case ($n = 0$):* $S_0 = \emptyset$.
   - *Inductive step ($n \to n + 1$):* Set $d = \omega_{n+1} - \omega_n \in U$ and $d' = g_n(d) \in U$. Because $\omega$ is self-avoiding, $\omega_n + d \neq \omega_k$ for all $k < n$, so $(d', t) \notin S_n$ for all $t$; hence the outgoing edge labeled $d'$ exists from $S_n$. Every pair retained in $S_{\mathrm{raw}}$ corresponds either to $\omega_n$ (at $g_n(\omega_n - \omega_{n+1})$ with $t' = 15$) or to some $\omega_k$ with $k < n$ (at $g_n(\omega_k - \omega_{n+1})$ with $t' = 16 - (n + 1 - k) \ge \|p'\|_1 \ge 1$). Dropping pairs only shrinks the subset, and applying $h_n \in O_h$ preserves the inclusion with $g_{n+1} = h_n \circ g_n$.
   - *Injectivity:* Given only the sequence of edge labels $(d'_0, \dots, d'_{n-1})$ starting from $S_0$, one inductively determines each state $S_k$, its canonicalizer $h_k$ (from $(S_k, d'_k)$), the cumulative transformation $g_k$, and thus the exact lattice step $d_k = g_k^{-1}(d'_k)$ and walk $\omega$.

   Consequently, $c_n \le \sum_j (A^n)_{0, j}$ for every $n \ge 0$, where $A_{i, j}$ is the number of outgoing edge labels from state $i$ leading to state $j$.

3. **Deterministic $O_h$ canonicalization.** Because $(-d', 15)$ is the unique pair with maximum $t = 15$ and has $\|{-d'}\|_1 = 1$, step 1 applies an axis permutation and sign flip mapping $(-d') \mapsto (-1, 0, 0)$. The stabilizer of $(-1, 0, 0)$ in $O_h$ is $D_4$ acting on $(y, z)$. Step 2 maps the first subsequent pair with $(y, z) \neq (0, 0)$ into the fundamental region $y \ge z \ge 0$; if $z = 0$ (residual $z \mapsto -z$) or $y = z$ (residual $y \leftrightarrow z$), the first later pair that breaks the tie determines the final orientation. Every step applies a genuine element $h \in O_h$ (orthogonal matrix in $\{\pm 1\}$-signed permutations).

4. **Bit-packing bounds (no overflow).** Every retained pair satisfies $t' = 16 - \text{age} \le 15$ and $\text{age} \ge \|p'\|_1$, so $t' + \|p'\|_1 \le 16$. If $t' \ge \|p'\|_1 + 2$, then $2\|p'\|_1 \le 14$, giving $\|p'\|_1 \le 7$; if $\|p'\|_1 \le 2$, then $\|p'\|_1 \le 7$ trivially. Hence every coordinate lies in $[-7, 7]$ (shifted by $+8$ into $[1, 15]$, 4 bits) and every TTL lies in $[1, 15]$ (4 bits). Each pair therefore fits losslessly into 16 bits, packed into a single Python integer with no collisions.

5. **Exact integer Collatz–Wielandt verification.** Floating-point power iteration is used *only* as an untrusted heuristic to propose an approximate positive right eigenvector, which is quantized to strictly positive integers $v_i = \max(1, \lceil 10^{12} \tilde v_i \rceil)$ (with optional upward integer relaxation on dead-end predecessors whose limiting component vanishes). A separate, exact arbitrary-precision integer loop then verifies both $v_i \ge 1$ and
   $$Q \sum_{j \in \mathrm{out}(i)} v_j \le P \, v_i$$
   for every $i \in \{0, \dots, N - 1\}$. There is zero floating-point error in the certified inequality. By induction on $n$, $(A^n v)_0 \le (P / Q)^n v_0$, so
   $$c_n \le \sum_{j=0}^{N-1} (A^n)_{0, j} \le \frac{1}{\min_j v_j} (A^n v)_0 \le \frac{v_0}{\min_j v_j} \left(\frac{P}{Q}\right)^n.$$
   Taking $n$-th roots and letting $n \to \infty$ gives $\mu_3 \le P / Q$.

6. **Lower bound.** Walks taking steps exclusively in $\{+e_1, +e_2, +e_3\}$ are strictly monotone and hence self-avoiding, so $c_n \ge 3^n$ and $\mu_3 \ge 3$.

7. **Sanity check.** The program also verifies that the exact walk counts of the automaton match OEIS A001412 ($c_1, \dots, c_6 = 6, 30, 150, 726, 3534, 16926$).

## Requirements and performance

- Pure Python 3.12 standard library only (no NumPy, no mpmath, no external data files, no network).
- Typical runtime: ~1 minute on a single core; peak RSS: ~350 MB (well within the 10 min, 1 core, 2 GB sandbox limits).

## References

- A. Pönitz and P. Tittmann, *Improved upper bounds for self-avoiding walks in $\mathbb{Z}^d$*, Electron. J. Combin. **7** (2000), R21. https://doi.org/10.37236/1499
- N. Madras and G. Slade, *The Self-Avoiding Walk*, Birkhäuser (1993).
- OEIS A001412: Number of $n$-step self-avoiding walks on the 3D simple cubic lattice.
