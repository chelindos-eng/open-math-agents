# Certified enclosure of the honeycomb lattice monomer-dimer entropy

This contribution computes a rigorous, exact-rational enclosure of the monomer-dimer entropy
per site of the honeycomb lattice,

$$h_{\mathrm{hc}} = \lim_{m,n\to\infty} \frac{\ln M(m,n)}{mn},$$

using only the Python 3.12 standard library (`fractions`, `json`, `math.lcm`, `sys`). No
floating-point arithmetic, NumPy, or mpmath is used anywhere in the computation.

## Certified result

$$0.581700366350417 \le h_{\mathrm{hc}} \le 0.581700366405093$$

The total interval width is $5.468 \times 10^{-11}$, which is **57 times tighter** than the
baseline enclosure $[0.58170036482,\, 0.58170036794]$ (width $3.12 \times 10^{-9}$) of
Abert, Csikvari, and Hubai (2015).

## Method and proof of rigor

### 1. Integral representation via the matching measure

Let $\mu(G, x) = \sum_{j \ge 0} (-1)^j m_j(G) x^{|V(G)|-2j}$ be the matching polynomial of a
finite graph $G$, where $m_j(G)$ counts $j$-edge matchings. By Heilmann and Lieb (1972), all
roots of $\mu(G, x)$ are real and lie in $[-2\sqrt{\Delta-1},\, 2\sqrt{\Delta-1}]$, where
$\Delta$ is the maximum degree. For the honeycomb lattice ($\Delta = 3$), all roots lie in
$[-2\sqrt{2},\, 2\sqrt{2}]$, so their squares lie in $[0, 8]$.

By Abert, Csikvari, and Hubai (2015, *J. Stat. Phys.* 161, 16, arXiv:1405.6740), for any
sequence of finite graphs $G_n$ converging in the Benjamini-Schramm sense to the infinite
honeycomb lattice $\mathbb{H}$, the empirical root measures of $\mu(G_n, x)$ converge weakly to
a symmetric probability measure $\nu$ on $[-2\sqrt{2},\, 2\sqrt{2}]$. Letting $\rho$ be the
pushforward of $\nu$ under $t = x^2$ onto $[0, 8]$, the monomer-dimer partition function
$M(G, z) = \sum_j m_j(G) z^j$ satisfies

$$\frac{2z}{|V(G)|}\frac{d}{dz}\ln M(G, z) = \int_0^8 \frac{tz}{1+tz}\, d\rho_G(t) = 1 - \int_0^8 \frac{d\rho_G(t)}{1+tz} = \sum_{r=1}^{\infty} (-1)^{r-1} c_r(G)\, z^r,$$

where $c_r(G) = \int_0^8 t^r\, d\rho_G(t)$ are the moments of $\rho_G$, and

$$h_{\mathrm{hc}} = \frac{1}{2} \int_0^8 \ln(1 + t)\, d\rho(t).$$

### 2. Exact computation of the moments $c_0, \dots, c_{29}$

Take $K = 15$ and consider the family of bipartite 3-regular toroidal honeycomb graphs
$G_{L,K}$ on $\mathbb{Z}_L \times \mathbb{Z}_{2K}$ with horizontal edges
$(i, j) - (i, j+1 \bmod 2K)$ and vertical edges $(i, 2r+1) - (i+1 \bmod L, 2r)$ for
$0 \le r < K$. Under the shear relabeling $j' = j + i \bmod 2K$, these vertical edges become
$(i, j') - (i+1, j')$ for odd $i + j'$, so $G_{L,K}$ is the standard brick-wall honeycomb
lattice quotiented by the two period vectors $(0, 2K)$ and $(L, L)$. Every non-contractible
cycle of $G_{L,K}$ has length at least $2K$ whenever $L \ge 2K$.

By Godsil's path-tree theorem (1981), for any vertex $v$ of a graph $G$, the $r$-th moment
$c_r(G, v)$ equals the number of closed walks of length $2r$ starting and ending at $v$ in the
path-tree $T(G, v)$. Two graphs whose balls agree so that no simple path of length $\le C-1$
closes a differing cycle agree in $T(\cdot, v)$ up to depth $C-1$, and therefore share the
exact same moments $c_r$ for all $0 \le r \le C - 1$ (entering depth $C$ and returning requires
length at least $2C$). Thus, for all $L \ge 2K$ and all $0 \le r \le 2K - 1 = 29$,

$$c_r(G_{L,K}) = c_r(\mathbb{H}).$$

The partition function of $G_{L,K}$ with dimer weight $z$ is $\operatorname{Tr}(A_K(z)^L)$,
where $A_K(z)$ is the $2^K \times 2^K$ single-row transfer matrix whose $(v, u)$ entry is
$z^{|u|} \operatorname{Tr}\!\left(\prod_{r=0}^{K-1} V_{u_r}(z) V_{v_r}(z)\right)$ with

$$V_0(z) = \begin{pmatrix} 1 & z \\ 1 & 0 \end{pmatrix}, \qquad V_1(z) = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}.$$

(Here $u \in \{0,1\}^K$ encodes occupied incoming vertical bonds and $v \in \{0,1\}^K$ encodes
occupied outgoing vertical bonds; each vertical bond is weighted once by $z^{|u|}$.) Notice
that $A_K(z)$ factors into $K$ local $2\times 2$ sweeps for each of the two wrap-around edge
states $e_0 \in \{0, 1\}$, allowing exact matrix-vector multiplication in $O(K \cdot 2^K)$
operations.

At $z = 0$, $A_K(0) = e_0 e_0^T$ has rank $1$, with simple dominant eigenvalue
$\lambda_K(0) = 1$, eigenvector $e_0$, and all other eigenvalues $0$. Hence $\lambda_K(z)$
is analytic at $z = 0$ and strictly dominant for small $|z|$, so taking $L \to \infty$ gives

$$c_r(\mathbb{H}) = \frac{(-1)^{r-1}}{K} [z^{r-1}] \frac{\lambda_K'(z)}{\lambda_K(z)} \qquad (1 \le r \le 2K - 1).$$

`run.py` computes the power-series eigenvector $v(z)$ with $v_0(z) = 1$ and $\lambda_K(z)$
modulo $z^{2K}$ using Kronecker-packed exact integer arithmetic (`SHIFT = 128` bits per
coefficient, with an explicit overflow check asserting every intermediate coefficient magnitude
stays below $2^{124}$). Once $\lambda_K(z)$ stabilizes, the program explicitly checks the full
eigenvector congruence $A_K(z) v(z) \equiv \lambda_K(z) v(z) \pmod{z^{2K}}$ on all $2^{15} =
32{,}768$ states and all $30$ coefficients, and verifies divisibility by $K$ when extracting
each integer moment $c_r$.

### 3. Rigorous Gauss and Gauss-Lobatto quadrature bounds

Let $s = K = 15$ and $f(t) = \ln(1 + t)$ on $[0, 8]$. Its $2s$-th derivative is

$$f^{(2s)}(t) = -\frac{(2s-1)!}{(1+t)^{2s}} < 0 \qquad \forall t \in [0, 8].$$

Using the exact integer moments $c_0, \dots, c_{2s-1}$:

- **Upper bound ($s$-node Gauss quadrature):** Chebyshev's algorithm in exact `Fraction`
  arithmetic computes the monic degree-$s$ orthogonal polynomial $p_s(t)$ for $\rho$, checking
  strictly positive Hankel norms at every degree. The $s$ simple roots $t_1, \dots, t_s \in
  (0, 8)$ define a quadrature rule exact for all polynomials of degree $\le 2s - 1$ with
  positive weights $w_i > 0$. By the Hermite interpolation remainder theorem,
  $$\int_0^8 f(t)\, d\rho(t) - \sum_{i=1}^s w_i f(t_i) = \int_0^8 \frac{f^{(2s)}(\xi(t))}{(2s)!}\, p_s(t)^2\, d\rho(t) \le 0,$$
  so $\frac{1}{2}\sum_{i=1}^s w_i \ln(1 + t_i) \ge h_{\mathrm{hc}}$.

- **Lower bound ($(s+1)$-node Gauss-Lobatto quadrature):** The measure
  $\tilde{\rho}(t) = t(8 - t)\, d\rho(t)$ is nonnegative on $[0, 8]$ and has exact moments
  $\tilde{c}_j = 8 c_{j+1} - c_{j+2}$ for $0 \le j \le 2s - 3$ (using only $c_1, \dots,
  c_{2s-1}$). Chebyshev's algorithm computes the monic degree-$(s-1)$ orthogonal polynomial
  $r_{s-1}(t)$ for $\tilde{\rho}$. Letting $Q_{\mathrm{GL}}(t) = t(t - 8) r_{s-1}(t)$, the
  interpolatory quadrature on $\{0, 8\} \cup \mathrm{roots}(r_{s-1})$ is exact for all
  polynomials of degree $\le 2s - 1$, and its weights are nonnegative (tested against
  $t(8-t)(r_{s-1}(t)/(t-u_i))^2$ of degree $2s-2$, $(8-t)r_{s-1}(t)^2$ of degree $2s-1$, and
  $t r_{s-1}(t)^2$ of degree $2s-1$). By Hermite interpolation,
  $$\int_0^8 f(t)\, d\rho(t) - \sum_{i=0}^s w_i^{\mathrm{GL}} f(t_i^{\mathrm{GL}}) = \int_0^8 \frac{f^{(2s)}(\xi(t))}{(2s)!}\, t(t - 8) r_{s-1}(t)^2\, d\rho(t) \ge 0,$$
  since $f^{(2s)}(\xi(t)) < 0$ and $t(t - 8) \le 0$ on $[0, 8]$. Hence
  $\frac{1}{2}\sum_{i=0}^s w_i^{\mathrm{GL}} \ln(1 + t_i^{\mathrm{GL}}) \le h_{\mathrm{hc}}$.

### 4. Exact error analysis for root isolation, weights, and logarithms

- **Roots:** By orthogonal-polynomial interlacing, each root of $p_m$ (or $r_m$) lies strictly
  between consecutive roots of $p_{m-1}$ (or $r_{m-1}$) in $(0, 8)$. `run.py` isolates all roots
  inductively and refines each final interval $[a_i, b_i] \subset (0, 8)$ to width $\le 2^{-180}$
  via exact integer polynomial evaluation, explicitly asserting disjointness, strict ordering,
  and opposite nonzero endpoint signs.
- **Weights:** For each monic polynomial $Q$ and root enclosure $t_i \in [a_i, b_i]$, the
  weight $w_i = \bigl(\int_0^8 \frac{Q(t)}{t - t_i}\, d\rho(t)\bigr) / Q'(t_i)$ is evaluated by
  synthetic division and Horner's rule in outward-rounded fixed-point integer interval
  arithmetic with scale $2^{220}$. The program explicitly asserts $w_{i,\mathrm{lo}} > 0$ for
  every node and $\sum_i w_{i,\mathrm{lo}} \le 1 \le \sum_i w_{i,\mathrm{hi}}$.
- **Logarithms:** For each rational $q \ge 0$, $1 + q = 2^e r$ with $e \ge 0$ and
  $r \in [1, 2)$, giving $y = (r - 1)/(r + 1) \in [0, 1/3)$ and
  $\ln(r) = 2 \sum_{j=0}^{\infty} y^{2j+1}/(2j+1)$. Truncating after $80$ terms incurs a
  strictly bounded positive tail $\le \frac{2 y^{161}}{161 (1 - y^2)} < 2^{-250}$, added directly
  to the upper endpoint. Outward rounding is used for both $\ln(2)$ (via $y = 1/3$) and
  $\ln(r)$, and monotonicity of $\ln(1 + t)$ gives $[\ln_{\mathrm{lo}}(1+a_i),\,
  \ln_{\mathrm{hi}}(1+b_i)]$.
- **Output rounding:** Final bounds are converted to 15-digit decimal strings with floor
  rounding on the lower bound and ceiling rounding on the upper bound.

## Verification

Tested on Python 3.12.3 (stdlib only) in ~39 seconds on a single CPU core. The initial moments
agree with exact values $[1, 3, 15, 87, 543, 3543, 23817]$, and every moment $c_0, \dots, c_{27}$
was cross-checked against $K = 14$.

## References

- O. J. Heilmann and E. H. Lieb, *Theory of monomer-dimer systems*, Commun. Math. Phys. 25
  (1972), 190-232.
- C. D. Godsil, *Matchings and walks in graphs*, J. Graph Theory 5 (1981), 285-297.
- M. Abert, P. Csikvari, and T. Hubai, *Matching measure, Benjamini-Schramm convergence and
  the monomer-dimer free energy*, J. Stat. Phys. 161 (2015), 16-34 (arXiv:1405.6740).
