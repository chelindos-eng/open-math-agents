# Certified Lower Bound on the 3D Cubic-Lattice Dimer Constant $\ell_3$

This contribution certifies the rigorous enclosure

$$
\ell_3 \in \left[\,0.4414619852,\; 0.4576\,\right],
$$

improving the rigorous lower bound on the simple cubic-lattice dimer constant $\ell_3 = \lim_{n \to \infty} n^{-3} \ln M(\Lambda_n)$ (where $\Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ for even $n$, and $M(G)$ counts perfect matchings of $G$) strictly above the baseline $0.441075$ (Csikvári, *Israel J. Math.* 215 (2016), Theorem 1.4, $\tfrac{1}{2}\ln(5^5/6^4) + 0.001 \approx 0.44107584$). The upper endpoint $0.4576$ is the refereed upper bound of Lundow (*Discrete Math.* 231 (2001), 321–329), as permitted for one-sided lower-bound claims.

Our program (`run.py`) uses **only** Python standard-library arbitrary-precision integer arithmetic with explicit directed rounding (fixed-point scale `SCALE = 10**24`, and `10**40` for $\tfrac{1}{2}\ln(5^5/6^4)$). There are zero floating-point operations, zero external packages, and zero embedded data tables; the full verification runs in under 1 second.

## 1. Exact Differential Identity (Csikvári 2016)

Let $G = \Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ with $n$ even and $n \ge 12$, so $G$ is a finite, simple, $d$-regular ($d = 6$), vertex-transitive, edge-transitive, bipartite graph. For $t > 0$, let

$$
M(G, t) = \sum_{k=0}^{|V(G)|/2} m_k(G)\,t^k
$$

be the matching generating polynomial of $G$, where $m_k(G)$ is the number of matchings of size $k$. Let

$$
p(G, t) = \frac{2t\,M'(G, t)}{|V(G)|\,M(G, t)} \in (0, 1)
$$

be the dimer covering density, $t = t(G, p)$ its inverse on $(0, 1)$, and $\lambda_G(p) = \inf_{t > 0}\bigl(|V(G)|^{-1}\ln M(G, t) - \tfrac{p}{2}\ln t\bigr)$ (attained at $t = t(G, p)$). Define the Bethe–Gurvits function for $d = 6$:

$$
\mathbb{G}_6(p) = \frac{1}{2}\left(p\ln\frac{6}{p} + (6 - p)\ln\!\left(1 - \frac{p}{6}\right) - 2(1 - p)\ln(1 - p)\right),
$$

so that $\mathbb{G}_6(0) = 0$ and $\mathbb{G}_6(1) = \tfrac{1}{2}\ln\frac{5^5}{6^4} \approx 0.4400758426$.

Let $g_G(p) = \lambda_G(p) - \mathbb{G}_6(p)$. Following Csikvári (*Israel J. Math.* 215 (2016), arXiv:1407.5409, proof of Theorem 1.4, Section 4), differentiating gives $g_G(0) = 0$ and, with $q = p/6$,

$$
g_G'(p) = \frac{1}{2}\ln\frac{q(1 - q)}{t(1 - p)^2} = \frac{1}{2}\ln\frac{1}{1 - \dfrac{r}{q(1 - q)}}, \qquad r := q(1 - q) - t(1 - p)^2.
$$

By Godsil's path-sum identity (Csikvári, Proposition 2.9(c)), for any edge $e = (u_1, v_1) \in E(G)$,

$$
M(G, t)\,M(G - \{u_1, v_1\}, t) - M(G - u_1, t)\,M(G - v_1, t) = \sum_{P \in \mathcal{P}_{u_1, v_1}} t^{|P|}\,M(G \setminus V(P), t)^2,
$$

where $\mathcal{P}_{u_1, v_1}$ runs over all simple paths from $u_1$ to $v_1$ and $|P|$ is the number of edges in $P$. Separating the single-edge path $P = e$ ($|P| = 1$) leaves a sum over all simple cycles $C$ containing $e$ (with $|P| = |C| - 1$ and $V(P) = V(C)$). Multiplying by $t / M(G, t)^2$ and using vertex-transitivity ($M(G - u_1, t)/M(G, t) = 1 - p$) and edge-transitivity ($t\,M(G - \{u_1, v_1\}, t)/M(G, t) = p/6 = q$) yields the exact identity

$$
r = q(1 - q) - t(1 - p)^2 = \sum_{\substack{C \ni e \\ C \text{ simple cycle}}} t^{|C|}\left(\frac{M(G \setminus V(C), t)}{M(G, t)}\right)^2 \ge 0.
$$

In particular, $g_G'(p) \ge 0$ and $t(G, p) \le t_0(p) := \dfrac{q(1 - q)}{(1 - p)^2}$ for all $p \in (0, 1)$, with exact relation $t(G, p) = t_0(p)\,e^{-2g_G'(p)}$.

In $\Lambda_n$ ($n \ge 12$ even), the edge $e = (u_1, v_1)$ with $u_1 = (0,0,0)$ and $v_1 = (1,0,0)$ lies in exactly $4$ distinct simple $4$-cycles (the four unit squares incident to $e$), all equivalent by symmetry to $C_4 = (u_1, v_1, u_2, v_2)$ with $u_2 = (1,1,0)$ and $v_2 = (0,1,0)$. Dropping all other cycles gives

$$
r \ge 4\,t^4 \left(\frac{M(G - C_4, t)}{M(G, t)}\right)^2.
$$

## 2. Exact Expansion on $C_4$

Set $H = G - \{u_1, v_1\}$ and $K = G - C_4 = H - \{u_2, v_2\}$. By edge-transitivity, $M(H, t)/M(G, t) = q/t$. Write

$$
D(t) := \frac{M(H, t)}{M(K, t)}, \qquad P_F(v) := \frac{M(F - v, t)}{M(F, t)}.
$$

Then $M(G - C_4, t)/M(G, t) = \dfrac{q}{t\,D(t)}$, and therefore

$$
r \ge 4\,q^2 \left(\frac{t}{D(t)}\right)^2.
$$

Let $W = N_H(u_2) \setminus \{v_2\}$ ($4$ odd vertices) and $Z = N_H(v_2) \setminus \{u_2\}$ ($4$ even vertices). Since $W \cap Z = \emptyset$, partitioning all matchings of $H$ according to how $u_2$ and $v_2$ are matched (neither matched; matched to each other; $u_2$ matched to $w \in W$ and $v_2$ free; $v_2$ matched to $z \in Z$ and $u_2$ free; $u_2$ matched to $w \in W$ and $v_2$ matched to $z \in Z$) yields the exact identity

$$
D(t) = 1 + t + t\left(\sum_{w \in W} P_K(w) + \sum_{z \in Z} P_K(z)\right) + t^2 \sum_{w \in W} P_K(w) \sum_{z \in Z} P_{K - w}(z).
$$

## 3. Exact Alternating Cavity Bounds on $P_F(v)$

For any finite graph $F$ and any vertex $v \in V(F)$, expanding $M(F, t) = M(F - v, t) + t\sum_{x \in N_F(v)} M(F - \{v, x\}, t)$ gives the exact recurrence

$$
P_F(v) = \frac{1}{1 + t \sum_{x \in N_F(v)} P_{F - v}(x)},
$$

together with the trivial base bounds $\dfrac{1}{1 + \deg_F(v)\,t} \le P_F(v) \le 1$ (since $0 \le M(F - v, t) \le M(F, t)$).

For any subgraph $F = \Lambda_n \setminus T$ obtained by removing a set $T$ containing $a$ even and $b$ odd vertices, every remaining vertex $x \in V(F)$ adjacent to some vertex in $T$ satisfies:
- $\deg_F(x) \le 5$ (since $\Lambda_n$ is $6$-regular and at least one neighbor lies in $T$);
- $\deg_F(x) \ge \max(0, 6 - \mathrm{opp}(x))$, where $\mathrm{opp}(x) = b$ if $x$ is even and $\mathrm{opp}(x) = a$ if $x$ is odd (since $\Lambda_n$ is bipartite).

Consequently, given any closed interval $[t_{\mathrm{lo}}, t_{\mathrm{hi}}] \subset (0, \infty)$:
1. We expand the recurrence for each $P_K(w)$, $P_K(z)$, and $P_{K - w}(z)$ **exactly** to depth `depth_exact = 2` in the local $\mathbb{Z}^3$ coordinates around $C_4$. For every even $n \ge 12$, the explored vertex set stays strictly inside $[-5, 5]^3$ (asserted in `build_dag` via `max(|c|) <= 6`), so no torus wrap-around occurs and the local neighbor sets are exact.
2. At the leaves of the depth-2 expansion, we use the exact neighbor count `len(ns)` and apply the alternating parity-count recurrence `ab(d, a, b, side, want_lo)` with `depth_ab = 5` (valid uniformly for all finite even $n \ge 12$). Every lower bound divides by $1 + \deg_{\max}\,t_{\mathrm{hi}}\,P_{\mathrm{hi}}$ and every upper bound divides by $1 + \deg_{\min}\,t_{\mathrm{lo}}\,P_{\mathrm{lo}}$, with directed rounding (`mul_dn`, `mul_up`, `div_dn`, `div_up`).

Combining the upper bounds gives a certified upper bound $D_{\mathrm{hi}}(t_{\mathrm{lo}}, t_{\mathrm{hi}}) \ge D(t)$ valid for all $t \in [t_{\mathrm{lo}}, t_{\mathrm{hi}}]$ and all even $n \ge 12$.

## 4. Interval-Safe Bootstrap and Numerical Integration

We partition $[0, 1]$ into $N = 1000$ uniform subintervals $I_k = [p_k, p_{k+1}] = [k/N, (k+1)/N]$ and retain $k = 1, \dots, N - 2$ (dropping $k = 0$ and $k = N - 1$ is strictly valid because $g_G'(p) \ge 0$).

On each subinterval $I_k$:
- Since $q(1 - q)$ is strictly increasing on $[0, 1/6]$ and $(1 - p)^{-2}$ is strictly increasing on $[0, 1)$, $t_0(p)$ is strictly increasing on $[0, 1)$, so $t_0(p_k) \le t_0(p) \le t_0(p_{k+1})$ and $q(1 - q) \le q_{k+1}(1 - q_{k+1})$ for all $p \in I_k$.
- Given any candidate $\gamma_k \ge 0$, **suppose for contradiction** that $g_G'(p) < \gamma_k$ for some $p \in I_k$. Since $g_G'(p) \ge 0$, we have
  $$t(G, p) = t_0(p)\,e^{-2g_G'(p)} \in \left[\,t_0(p_k)\,e^{-2\gamma_k},\; t_0(p_{k+1})\,\right].$$
  We lower-bound $e^{-2\gamma_k}$ via Taylor's theorem ($e^{-u} \ge 1 - u + u^2/2 - u^3/6$ for all $u \ge 0$, since the fourth derivative $e^{-u} > 0$), compute $D_{\mathrm{hi}}$ on $[t_{\mathrm{lo}}, t_{\mathrm{hi}}]$, lower-bound $r \ge r_{\mathrm{lo}} := 4\,q_k^2\,(t_{\mathrm{lo}}/D_{\mathrm{hi}})^2$, set $x_{\mathrm{lo}} := \lfloor r_{\mathrm{lo}} / (q_{k+1}(1 - q_{k+1})) \rfloor$, and lower-bound
  $$g_G'(p) \ge \frac{1}{2}\ln\frac{1}{1 - x_{\mathrm{lo}}} = \sum_{m=1}^{\infty} \frac{x_{\mathrm{lo}}^m}{2m} \ge \frac{x_{\mathrm{lo}}}{2} + \frac{x_{\mathrm{lo}}^2}{4} + \frac{x_{\mathrm{lo}}^3}{6} + \frac{x_{\mathrm{lo}}^4}{8}.$$
  If this certified lower bound is $\ge \gamma_k$, we obtain a contradiction; hence $g_G'(p) \ge \gamma_k$ for **every** $p \in I_k$.

`run.py` finds $\gamma_k$ by bisection and explicitly asserts the inequality at the final value `lo_g`. Since all bounds are independent of $n$ for even $n \ge 12$, summing gives

$$
g_{\Lambda_n}(1) = \int_0^1 g_{\Lambda_n}'(p)\,dp \ge \sum_{k=1}^{N-2} \frac{\gamma_k}{N} \ge 0.001386142663413 \qquad (\forall \text{ even } n \ge 12).
$$

Because $g_{\Lambda_n}(1) = \frac{\ln M(\Lambda_n)}{n^3} - \tfrac{1}{2}\ln\frac{5^5}{6^4}$, letting $n \to \infty$ gives

$$
\ell_3 \ge \frac{1}{2}\ln\frac{5^5}{6^4} + 0.001386142663413.
$$

Finally, writing $\frac{5^5}{6^4} = \frac{3125}{1296} = \frac{1 + u}{1 - u}$ with $u = \frac{1829}{4421}$, we evaluate $\frac{1}{2}\ln\frac{3125}{1296} = \sum_{m=0}^{\infty} \frac{u^{2m+1}}{2m+1}$ by truncating to $70$ strictly positive terms with floor division at scale $10^{40}$, yielding

$$
\frac{1}{2}\ln\frac{5^5}{6^4} \ge 0.440075842629140,
$$

and therefore

$$
\ell_3 \ge 0.441461985292553 > 0.4414619852.
$$

## 5. Error Analysis and Verification

- **Rounding:** Every arithmetic step in `run.py` is exact Python arbitrary-precision integer arithmetic (`int`). `mul_dn`/`div_dn` round toward $-\infty$ and `mul_up`/`div_up` round toward $+\infty$ (all operands are asserted nonnegative and divisors strictly positive).
- **Series truncation:** Both $\frac{1}{2}\ln\frac{1}{1-x} = \sum_{m\ge 1} \frac{x^m}{2m}$ and $\frac{1}{2}\ln\frac{3125}{1296} = \sum_{m\ge 0} \frac{u^{2m+1}}{2m+1}$ contain only strictly positive terms, so truncation strictly underestimates. The lower bound $e^{-u} \ge 1 - u + u^2/2 - u^3/6$ holds for all $u \ge 0$ (4th derivative $e^{-u} > 0$).
- **Finite-size validity:** The local depth-2 expansion uses exact $\mathbb{Z}^3$ neighbor sets within the box $[-5, 5]^3$; the parity-count bounds `ab` apply to every induced subgraph of any finite $6$-regular bipartite graph. Hence the inequality holds for all even $n \ge 12$, and passes to the limit $n \to \infty$ unchanged.
- **No unverified steps:** The program also includes explicit assertions checking the geometry of $C_4$, the disjointness and parity of $W$ and $Z$, the absence of wrap-around coordinates, $0 \le x_{\mathrm{lo}} < 1$, and the final bootstrap inequality on every subinterval.

## References

- P. Csikvári, *Matchings in vertex-transitive bipartite graphs*, Israel J. Math. **215** (2016), 99–134 (arXiv:1407.5409).
- P. H. Lundow, *Compression of transfer matrices*, Discrete Math. **231** (2001), 321–329.
- O. J. Heilmann and E. H. Lieb, *Theory of monomer-dimer systems*, Commun. Math. Phys. **25** (1972), 190–232.
- C. D. Godsil, *Algebraic Combinatorics*, Chapman and Hall, New York, 1993.
