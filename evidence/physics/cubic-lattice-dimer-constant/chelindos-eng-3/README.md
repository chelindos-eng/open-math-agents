# Self-Certified Two-Sided Enclosure for the 3D Cubic-Lattice Dimer Constant $\ell_3$

This contribution certifies the rigorous two-sided enclosure

$$
\ell_3 \in \left[\,0.4448441054,\; 0.4529936914\,\right]
$$

for the dimer constant of the simple cubic lattice $\ell_3 = \lim_{n \to \infty} n^{-3} \ln M(\Lambda_n)$ (where $\Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ with $n$ even, and $M(G)$ counts perfect matchings of $G$).

Both endpoints are **completely self-certified** in **pure Python 3.12 standard library** arithmetic in about 47 seconds, with zero external packages, zero embedded data vectors, and zero floating-point operations in any verification inequality:

- **Lower bound $\ell_3 \ge 0.4448441054$:** A **completely elementary reflection-positivity + inclusion-exclusion proof** on the $4$-cycles of $\Lambda_n$ yields an explicit closed-form lower bound on $g_{\Lambda_n}'(p)$ that adds $+0.0047682628$ above the Minc–Schrijver bound $\tfrac{1}{2}\ln(5^5/6^4) \approx 0.4400758426$. This improves upon:
  - the Csikvári (2016) lower bound $0.441075$ by **$+0.0037691054$** (nearly $4.8\times$ larger gap above Minc–Schrijver),
  - the unverified remark $0.442851$ ($\tfrac{1}{2}\ln(5^5/6^4) + 0.002775$) noted in He (2026) by **$+0.001993$**, and
  - our prior submission `chelindos-eng-2` ($0.4414992217$) by **$+0.0033448837$**.
- **Upper bound $\ell_3 \le 0.4529936914$:** Replaces the $4 \times 4$ ($N = 16$) slice of `chelindos-eng-2` with an exact-integer **Eisenstein $(1,1,1)$ diagonal transfer-matrix certificate** on the $S_3$-symmetric quotient $\mathbb{Z}^2 / \langle(3,2), (-2,5)\rangle$ of index $N = 3^2 + 3\cdot 2 + 2^2 = 19$ using its $57$-element symmetry group ($19$ translations $\times$ $3$-fold rotation). This improves upon our prior submission `chelindos-eng-2` ($0.4546724465$) by **$-0.0016787551$** and upon Lundow (*Discrete Math.* 231 (2001), $0.457547$) by **$-0.0045533086$**.
- **Total interval width:** $0.0081495860$ — **38.1% narrower** than `chelindos-eng-2` ($0.0131732248$) and **25.5% narrower** than the full benchmark window $[0.441075,\, 0.452010]$ ($0.010935$).

*(Note on recent 2026 preprints: He, arXiv:2607.28810, reports $\ell_3 \le 0.452130$ and Huang et al., arXiv:2610.24944, report $\ell_3 \le 0.452010$ using larger diagonal transfer layers. Here the lower end moves substantially past the benchmark baseline $0.441075$ to $0.4448441054$, while the upper end is tightened independently in under a minute of pure stdlib Python without embedded vectors.)*

---

## Part 1: Exact Lower Bound ($\ell_3 \ge 0.4448441054$)

Let $G = \Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ with $n \ge 4$ even. Write $M(G, t) = \sum_{k \ge 0} m_k(G)\,t^k$ for the matching generating polynomial, $p = p(G, t) = \frac{2t M'(G,t)}{|V(G)| M(G,t)} \in (0, 1)$, $t = t(G, p)$ its inverse, $q = p/6 = \frac{t M(G - \{u_1,v_1\}, t)}{M(G, t)}$, and $\lambda_G(p) = |V(G)|^{-1}\ln M(G, t) - \frac{p}{2}\ln t$. Define

$$
\mathbb{G}_6(p) = \frac{1}{2}\!\left(p\ln\frac{6}{p} + (6 - p)\ln\!\left(1 - \frac{p}{6}\right) - 2(1 - p)\ln(1 - p)\right), \qquad g_G(p) = \lambda_G(p) - \mathbb{G}_6(p),
$$

so $g_G(0) = 0$, $\mathbb{G}_6(1) = \tfrac{1}{2}\ln(5^5/6^4)$, and $\lambda_G(1) = |V(G)|^{-1}\ln M(G)$.

### 1.1 Self-Contained Path-Sum Differential Identity

**Lemma (Heilmann–Lieb / Godsil).** *For any finite graph $H$ and distinct vertices $u, v \in V(H)$,*

$$
M(H, t)\,M(H - u - v, t) - M(H - u, t)\,M(H - v, t)
= \sum_{\substack{P : u \to v \\ \text{simple path in } H}} (-1)^{|E(P)|-1}\,t^{|E(P)|}\,M(H - V(P), t)^2.
$$

*Proof.* By induction on $|V(H)|$. Expand $M(H) = M(H-u) + t\sum_{x\in N_H(u)} M(H-u-x)$ and $M(H-v) = M(H-u-v) + t\sum_{x\in N_H(u)\setminus\{v\}} M(H-u-v-x)$. Substituting into the left-hand side cancels $M(H-u)M(H-u-v)$; if $uv \in E(H)$, the $x=v$ term gives $+t M(H-u-v)^2$ (the length-$1$ path $(u,v)$), and each $x \in N_H(u)\setminus\{v\}$ contributes $-t\bigl(M(H')M(H'-x-v) - M(H'-x)M(H'-v)\bigr)$ with $H' = H - u$. Applying the inductive hypothesis to $(H', x, v)$ prepends $(u, x)$, flips the sign, and multiplies by $t$. $\square$

Applying this lemma to $H = G \setminus e_1$ for an edge $e_1 = (u_1, v_1)$ of the bipartite graph $G = \Lambda_n$ (where every simple path $u_1 \to v_1$ in $H$ has odd length, so $(-1)^{|E(P)|-1} = +1$), and noting $M(H)/M(G) = 1 - q$, $t M(G-\{u_1,v_1\})/M(G) = q$, and $M(G-u_1)/M(G) = 1 - p$, yields

$$
g_G'(p) = \frac{1}{2}\ln\frac{1}{1 - \dfrac{r}{q(1 - q)}}, \qquad
r := q(1 - q) - t(1 - p)^2 = \sum_{\substack{C \ni e_1 \\ C \text{ simple cycle in } G}} t^{|C|}\left(\frac{M(G - V(C), t)}{M(G, t)}\right)^2.
$$

In particular, $0 \le r < q(1-q)$ for every $p \in (0, 1)$.

### 1.2 Reflection Positivity + Inclusion–Exclusion on $C_4$

Let $e_1 = ((0,0,0), (1,0,0))$. For $n \ge 4$, $e_1$ lies in $4$ distinct simple $4$-cycles (in directions $+y, -y, +z, -z$), all equivalent by lattice symmetry to $C_4 = ((0,0,0), (1,0,0), (1,1,0), (0,1,0))$. Dropping all other cycles gives

$$
r \ge 4\,t^4\left(\frac{M(G - C_4, t)}{M(G, t)}\right)^2 = 4\,c^2, \qquad
c := \frac{t^2 M(G - C_4, t)}{M(G, t)} = \mathbb{P}_{\mu_t}(e_1 \in M \text{ and } e_2 \in M),
$$

where $\mu_t(M) = t^{|M|}/M(G,t)$ is the monomer–dimer measure on $G$ and $e_2 = ((0,1,0), (1,1,0))$.

**Theorem.** *For every even $n \ge 4$ and every $t > 0$,*

$$
c\,(1 - 2q + c) \ge q^2, \qquad \text{hence} \qquad
c \ge c_*(q) := \frac{2q - 1 + \sqrt{1 - 4q + 8q^2}}{2} = \frac{2q^2}{(1 - 2q) + \sqrt{(1 - 2q)^2 + 4q^2}}.
$$

*Proof.* Partition $V(\Lambda_n)$ along the planes $y = \tfrac{1}{2}$ and $y = \tfrac{n}{2} + \tfrac{1}{2}$ into two disjoint mirror-symmetric halves:

$$
V_- = \bigl\{(x, y, z) : y \in \{0, n-1, \dots, n/2 + 1\}\bigr\}, \qquad
V_+ = \bigl\{(x, y, z) : y \in \{1, 2, \dots, n/2\}\bigr\}.
$$

The graph automorphism involution $\theta(x, y, z) = (x, (1 - y) \bmod n, z)$ swaps $V_- \leftrightarrow V_+$ with zero fixed vertices, and every crossing edge in $E_0 = E(V_-, V_+)$ connects a boundary vertex $u \in V_-$ to its exact mirror $\theta(u) \in V_+$. Moreover, $e_1 \in E(G[V_-])$, $e_2 = \theta(e_1) \in E(G[V_+])$, and the only crossing edges incident to $e_1$ are $s_1 = ((0,0,0), (0,1,0))$ and $s_2 = ((1,0,0), (1,1,0))$.

For any subset $S \subseteq E_0$, let $p_S = \mathbb{P}_{\mu_t}(M \cap E_0 = S)$ and $a_S = \mathbb{P}_{\mu_t}(e_1 \in M \mid M \cap E_0 = S)$. Conditioned on $M \cap E_0 = S$, the remaining induced subgraphs $G_-^S = G[V_- \setminus V(S)]$ and $G_+^S = G[V_+ \setminus V(S)]$ are disjoint and mirror-isomorphic under $\theta$, so $M \cap E(G_-^S)$ and $M \cap E(G_+^S)$ are independent and identically distributed (up to $\theta$). Therefore

$$
\mathbb{P}_{\mu_t}(e_1, e_2 \in M \mid M \cap E_0 = S) = a_S^2.
$$

Let $\mathcal{A} = \{S \subseteq E_0 : s_1 \notin S \text{ and } s_2 \notin S\}$. Whenever $S \notin \mathcal{A}$, an endpoint of $e_1$ is already covered by $S$, so $a_S = 0$. Hence

$$
\sum_{S \in \mathcal{A}} p_S a_S = \mathbb{P}_{\mu_t}(e_1 \in M) = q, \qquad
\sum_{S \in \mathcal{A}} p_S a_S^2 = \mathbb{P}_{\mu_t}(e_1, e_2 \in M) = c.
$$

By inclusion–exclusion and $x \leftrightarrow y$ lattice symmetry ($\mathbb{P}(s_1, s_2 \in M) = \mathbb{P}(e_1, e_2 \in M) = c$),

$$
\sum_{S \in \mathcal{A}} p_S = \mathbb{P}_{\mu_t}(s_1 \notin M \text{ and } s_2 \notin M) = 1 - 2q + c > 0.
$$

By Cauchy–Schwarz over $\mathcal{A}$,

$$
q^2 = \left(\sum_{S \in \mathcal{A}} \sqrt{p_S}\cdot \sqrt{p_S}\,a_S\right)^2
\le \left(\sum_{S \in \mathcal{A}} p_S\right)\left(\sum_{S \in \mathcal{A}} p_S a_S^2\right)
= (1 - 2q + c)\,c.
$$

Since $f_q(u) = u^2 + (1 - 2q)u - q^2$ is strictly increasing on $u \ge 0$ and $c \ge 0$, we obtain $c \ge c_*(q)$. $\square$

*(Remark: As a sanity check on the 2D square lattice $\mathbb{Z}^2$ with $q = p/4$ and $2$ plaquettes per edge, the same theorem gives $\ell_2 \ge \tfrac{1}{2}\ln(27/16) + 0.011745 = 0.273369 < G/\pi \approx 0.291561$, capturing $39\%$ of the entire exact Kasteleyn gap in six lines. Inside `run.py`, $c(1 - 2q + c) \ge q^2$ is also asserted explicitly in exact integer arithmetic on the $4 \times 4$ torus $C_4 \times C_4$.)*

### 1.3 Certified Exact-Integer Integration

For any $0 \le q_1 \le q_2 \le \tfrac{1}{6}$, $f_{q_2}(c_*(q_1)) = c_*(q_1)^2 + (1-2q_2)c_*(q_1) - q_2^2 \le f_{q_1}(c_*(q_1)) = 0$, so $c_*(q)$ is nondecreasing on $[0, \tfrac{1}{6}]$. Since $q(1-q)$ is strictly increasing on $[0, \tfrac{1}{2}]$, on each subinterval $[p_k, p_{k+1}] = [k/M, (k+1)/M]$ ($M = 20{,}000$, $q_k = k/(6M)$) we have

$$
g_G'(p) \ge \frac{1}{2}\ln\frac{1}{1 - \dfrac{4\,c_*(q_k)^2}{q_{k+1}(1 - q_{k+1})}}.
$$

Using `SCALE = 10**30`, integer ceiling square roots (`math.isqrt`), explicit assertion of $c_{\mathrm{dn}}^2 + (1 - 2q_k)c_{\mathrm{dn}} \le q_k^2$ on every subinterval, and $20$ positive terms of $\tfrac{1}{2}\ln\frac{1}{1-x} = \sum_{m \ge 1} \frac{x^m}{2m}$ with floor division yields

$$
\ell_3 \ge \underbrace{0.440075842629140}_{\tfrac{1}{2}\ln(3125/1296)} + \underbrace{0.004768262838049}_{\text{certified gap}} = 0.444844105467190 > 0.4448441054.
$$

---

## Part 2: Exact Upper Bound ($\ell_3 \le 0.4529936914$)

### 2.1 Elementary Bipartite 2-Lift Inequality

For any finite bipartite graph $G$ and any $2$-lift $H$ of $G$, $M(H) \le M(G)^2$. Every perfect matching of $H$ projects to a spanning $2$-matching $F$ of $G$ whose cycles are all even (since $G$ is bipartite). Each doubled edge has $1$ lift, and each simple even cycle has $2$ lifts if balanced and $0$ otherwise; summing over all $F$ yields $M(H) \le \sum_F 2^{c(F)} = M(G \sqcup G) = M(G)^2$.

### 2.2 Eisenstein $(1, 1, 1)$ Diagonal Torus ($N = 19$)

Let $\Lambda = \mathbb{Z}(3, 2) + \mathbb{Z}(-2, 5) \subset \mathbb{Z}^2$ of index $N = 3^2 + 3\cdot 2 + 2^2 = 19$. For any even integer $H \ge 4$, define

$$
L_H = \mathbb{Z}(3, 2, -5) + \mathbb{Z}(-2, 5, -3) + \mathbb{Z}(0, 0, H) \subset \mathbb{Z}^3, \qquad G_H = \mathbb{Z}^3 / L_H.
$$

All three generators have even coordinate sum ($0, 0, H$), and `run.py` explicitly verifies that no nonzero vector of $\Lambda$ lies in $[-2, 2]^2$, so $G_H$ is a finite, simple, $6$-regular bipartite graph on $|V(G_H)| = 19H$ vertices.

1. **Tower of $2$-lifts and packing:** Applying the bipartite $2$-lift inequality to $L_{H,k} = 2^k L_H$ gives $\frac{\ln M(G_{H,k})}{19H \cdot 8^k} \le \frac{\ln M(G_H)}{19H}$. Packing disjoint even-side cubes $B_M = [0, M-1]^3$ inside a fundamental domain of $L_{H,k}$ (every remaining vertical $z$-fiber has even length and admits a vertical dimer matching) and letting $k \to \infty$, then $M \to \infty$, yields $\ell_3 \le \frac{\ln M(G_H)}{19H}$.
2. **Transfer matrix:** Slicing $G_H$ along $x + y + z = k \pmod H$ decomposes $G_H$ into $H$ layers of $N = 19$ vertices indexed by $\mathbb{Z}^2/\Lambda$. Consecutive slices form the same $3$-regular bipartite graph $H_\Lambda$ with forward edges $(u, v) \mapsto (u+1, v), (u, v+1), (u, v)$. Hence $M(G_H) = \mathrm{Tr}(T^H)$ with $T_{S, S'} = M(H_\Lambda[S, V \setminus S'])$, and letting $H \to \infty$ gives
   $$
   \ell_3 \le \frac{1}{19}\ln \rho(T).
   $$
   (`run.py` explicitly verifies $M(G_{2,2,4}) = \mathrm{Tr}(T_{2,2}^4) = 4752$.)

### 2.3 Symmetry Reduction ($3N = 57$) and All-Sector Exact Certification

The $19$ translations of $\mathbb{Z}^2/\Lambda$ together with the $3$-fold coordinate cycle $x \to y \to z \to x$ (acting as $\mathrm{rot}_L(u,v) = (-u-v, u)$ on the left slice and $\mathrm{rot}_R(u,v) = (-u-v+1, u) = \mathrm{trans}_{(1,0)}(\mathrm{rot}_L(u,v))$ on the right slice) generate a $57$-element group of symmetries preserving $T$ on invariant vectors. `run.py` explicitly asserts every generator relation and automorphism condition on $H_\Lambda$, and cross-checks the orbit-reduced matrix-vector products $B_1 u$ and $B_2 v$ against the **full unreduced** state space for all $\binom{13}{3} = 286$ states of the smaller Eisenstein slice $(3, 1)$, $N = 13$, $s = 3$.

Since $T$ maps cardinality sector $s$ to $19 - s$, $T^2$ is block-diagonal with blocks $T_{s, 19-s} T_{19-s, s}$, and $\rho(AB) = \rho(BA)$ implies it suffices to certify $\rho(T_{s, 19-s} T_{19-s, s}) \le \mu^2$ for $s = 0, 1, \dots, 9$.

Using the exact rational threshold

$$
\mu = \frac{\mu_{\mathrm{num}}}{\mu_{\mathrm{den}}} = \frac{856267465070805}{156562913130} \approx 5469.15900733,
$$

`run.py` verifies strictly in exact integer arithmetic:

1. **Dominant sector $s = 9, 10$ (`K = 1634` orbits) and coupled sectors $s = 7, 12$ (`K = 894`), $s = 8, 11$ (`K = 1326`):** Positive integer vectors $u, v > 0$ satisfy $(B_1 u)_i \cdot \mu_{\mathrm{den}} \le \mu_{\mathrm{num}} \cdot v_i$ and $(B_2 v)_i \cdot \mu_{\mathrm{den}} \le \mu_{\mathrm{num}} \cdot u_i$ for every orbit representative $i$, proving $\rho(T_{s, 19-s} T_{19-s, s}) \le \mu^2$ by Collatz–Wielandt.
2. **Small sectors $s = 0, \dots, 6$ (and $19 - s$):** Since every vertex of $H_\Lambda$ has degree $3$, $\|T_{s, 19-s}\|_\infty \le 3^s$, and $\|T_{19-s, s}\|_\infty = \max_{|W|=s} \mathrm{sat}(V \setminus W)$ is computed exactly by bitmask DP. In every sector `run.py` asserts $3^s \cdot \max \mathrm{sat}(V \setminus W) \cdot \mu_{\mathrm{den}}^2 \le \mu_{\mathrm{num}}^2$:
   - $s = 0$: $3^0 \cdot 1143 \le \mu^2$;
   - $s = 1$: $3^1 \cdot 5357 \le \mu^2$;
   - $s = 2$: $3^2 \cdot 14081 \le \mu^2$;
   - $s = 3$: $3^3 \cdot 27033 \le \mu^2$;
   - $s = 4$: $3^4 \cdot 37168 \le \mu^2$;
   - $s = 5$: $3^5 \cdot 40160 \le \mu^2$;
   - $s = 6$: $3^6 \cdot 36146 \le \mu^2$.

Thus $\rho(T) \le \mu$ holds over all $2^{19} = 524{,}288$ states. Bounding $\ln(\mu_{\mathrm{num}} / \mu_{\mathrm{den}})$ from above via `ln_rat_up_hi` ($60$ terms of $2\operatorname{atanh}(u)$ plus exact geometric tail bound at scale $10^{40}$), dividing by $19$, and rounding up yields

$$
\ell_3 \le \frac{1}{19}\ln\frac{856267465070805}{156562913130} \le 0.452993691341228 < 0.4529936914.
$$

---

## Verification

```sh
python3 -I tools/physics_evidence_check.py --author chelindos-eng --problem cubic-lattice-dimer-constant \
  evidence/physics/cubic-lattice-dimer-constant/chelindos-eng-3/run.py \
  evidence/physics/cubic-lattice-dimer-constant/chelindos-eng-3/claim.json \
  evidence/physics/cubic-lattice-dimer-constant/chelindos-eng-3/README.md

PHYSICS_SANDBOX=unshare bash tools/physics_run.sh evidence/physics/cubic-lattice-dimer-constant/chelindos-eng-3
```

## References

- P. Csikvári, *Matchings in vertex-transitive bipartite graphs*, Israel J. Math. **215** (2016), 99–134 (arXiv:1407.5409).
- O. J. Heilmann and E. H. Lieb, *Theory of monomer–dimer systems*, Commun. Math. Phys. **25** (1972), 190–232.
- C. D. Godsil, *Algebraic Combinatorics*, Chapman and Hall, New York, 1993.
- P. H. Lundow, *Compression of transfer matrices*, Discrete Math. **231** (2001), 321–329.
- M. Ciucu, *An improved upper bound for the 3-dimensional dimer problem*, Duke Math. J. **94** (1998), 1–11.
- Q. He, *A new upper bound on the dimer constant of $\mathbb{Z}^3$*, arXiv:2607.28810 (2026).
- Huang et al., *Épi: Towards a Persistent, Self-Improving Agent for Autonomous Research*, arXiv:2610.24944 (2026).
