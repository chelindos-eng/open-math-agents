# Self-Certified Two-Sided Enclosure for the 3D Cubic-Lattice Dimer Constant $\ell_3$

This contribution certifies the rigorous two-sided enclosure

$$
\ell_3 \in \left[\,0.4414992217,\; 0.4546724465\,\right]
$$

for the dimer constant of the simple cubic lattice $\ell_3 = \lim_{n \to \infty} n^{-3} \ln M(\Lambda_n)$ (where $\Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ with $n$ even, and $M(G)$ counts perfect matchings of $G$).

Both endpoints are **completely self-certified** in **pure Python 3.12 standard library** arithmetic in about 5 seconds, with zero external packages, zero embedded data vectors, and zero floating-point operations in any verification inequality:

- **Lower bound $\ell_3 \ge 0.4414992217$:** Strictly exceeds the baseline $0.441075$ (Csikvári, *Israel J. Math.* 215 (2016), $\tfrac{1}{2}\ln(5^5/6^4) + 0.001$) by $+0.0004242217$, and improves upon our prior submission `chelindos-eng-1` ($0.4414619852$) by $+0.0000372365$ via an exact depth-3 local cavity expansion around $C_4$ and a refined grid near $p = 1$.
- **Upper bound $\ell_3 \le 0.4546724465$:** Replaces the borrowed Lundow (2001) endpoint $0.4576$ with a self-contained exact-integer $(1,1,1)$ diagonal transfer-matrix certificate on a $4 \times 4$ periodic slice ($N = 16$), strictly improving upon the refereed upper bound of Lundow (*Discrete Math.* 231 (2001), $0.457547$) by $-0.0028745535$. (Recent 2026 preprints report tighter upper bounds — He, arXiv:2607.28810, $0.452130$; Huang et al., arXiv:2610.24944, $0.452010$ — using larger diagonal transfer layers beyond the fast zero-embedded-data pure-stdlib budget; this contribution closes the classical refereed window $[0.441075,\, 0.457547]$ on both sides inside a single 5-second pure-stdlib program.)

---

## Part 1: Exact Lower Bound ($\ell_3 \ge 0.4414992217$)

Let $G = \Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ with $n$ even and $n \ge 14$. Write $M(G, t) = \sum_{k} m_k(G)\,t^k$ for the matching generating polynomial, $p(G, t) = \frac{2t M'(G,t)}{|V(G)| M(G,t)} \in (0, 1)$, $t = t(G, p)$ its inverse, and $\lambda_G(p) = |V(G)|^{-1}\ln M(G, t) - \frac{p}{2}\ln t$. Define

$$
\mathbb{G}_6(p) = \frac{1}{2}\!\left(p\ln\frac{6}{p} + (6 - p)\ln\!\left(1 - \frac{p}{6}\right) - 2(1 - p)\ln(1 - p)\right), \qquad g_G(p) = \lambda_G(p) - \mathbb{G}_6(p),
$$

so $g_G(0) = 0$ and $\mathbb{G}_6(1) = \tfrac{1}{2}\ln(5^5/6^4)$.

### 1.1 Differential Identity and $C_4$ Reduction (Csikvári 2016)

With $q = p/6$, differentiating and applying Godsil's path-sum identity (Csikvári, *Israel J. Math.* 215 (2016), Proposition 2.9(c) and Section 4) to an edge $e = (u_1, v_1)$ gives

$$
g_G'(p) = \frac{1}{2}\ln\frac{1}{1 - \dfrac{r}{q(1 - q)}} \ge 0, \qquad
r := q(1 - q) - t(1 - p)^2 = \sum_{\substack{C \ni e \\ C \text{ simple cycle}}} t^{|C|}\left(\frac{M(G \setminus V(C), t)}{M(G, t)}\right)^2.
$$

In particular, $t(G, p) = t_0(p)\,e^{-2g_G'(p)}$ with $t_0(p) := \frac{q(1-q)}{(1-p)^2}$. Retaining the $4$ simple $4$-cycles through $e$ (all equivalent to $C_4 = (u_1, v_1, u_2, v_2)$ with $u_1=(0,0,0)$, $v_1=(1,0,0)$, $u_2=(1,1,0)$, $v_2=(0,1,0)$) and setting $H = G - \{u_1, v_1\}$, $K = G - C_4$, $D(t) = M(H, t)/M(K, t)$, edge-transitivity ($M(H,t)/M(G,t) = q/t$) yields

$$
r \ge 4\,q^2 \left(\frac{t}{D(t)}\right)^2, \qquad
D(t) = 1 + t + t\left(\sum_{w \in W} P_K(w) + \sum_{z \in Z} P_K(z)\right) + t^2 \sum_{w \in W} P_K(w) \sum_{z \in Z} P_{K - w}(z),
$$

where $W = N_H(u_2) \setminus \{v_2\}$, $Z = N_H(v_2) \setminus \{u_2\}$ ($W \cap Z = \emptyset$, $|W| = |Z| = 4$), and $P_F(v) := M(F - v, t)/M(F, t)$.

### 1.2 Depth-3 Exact Cavity and Depth-5 Parity Bounds

For every finite graph $F$ and $v \in V(F)$,

$$
P_F(v) = \frac{1}{1 + t \sum_{x \in N_F(v)} P_{F - v}(x)}, \qquad \frac{1}{1 + \deg_F(v)\,t} \le P_F(v) \le 1.
$$

We expand this recurrence **exactly** in local $\mathbb{Z}^3$ coordinates to `depth_exact = 3` (verified by assertion to remain strictly within $[-5, 5]^3$, so zero wrap-around occurs for every even $n \ge 14$), yielding a deduplicated DAG of `203` nodes. At every leaf, removing a set $T$ of $a$ even and $b$ odd vertices leaves every neighbor of $T$ with degree in $[\max(0, 6 - \mathrm{opp}),\, 5]$, where $\mathrm{opp} = b$ (even vertex) or $a$ (odd vertex). We apply this alternating parity-count recurrence to `depth_ab = 5` with fixed-point scale `SCALE = 10**24` and explicit directed rounding (`mul_dn`, `mul_up`, `div_dn`, `div_up`).

### 1.3 Interval-Safe Bootstrap

We partition $[0.001, 0.999]$ into $998$ subintervals of width $10^{-3}$ and $[0.999, 0.9999]$ into $9$ subintervals of width $10^{-4}$ (dropping $[0, 0.001]$ and $[0.9999, 1]$ is strictly valid since $g_G'(p) \ge 0$). On each subinterval $I_k = [p_k, p_{k+1}]$, if $g_G'(p) < \gamma_k$ for some $p \in I_k$, then $t(G, p) \in [t_0(p_k)\,e^{-2\gamma_k},\, t_0(p_{k+1})]$; bounding $e^{-u} \ge 1 - u + u^2/2 - u^3/6$ ($u \ge 0$) and $\frac{1}{2}\ln\frac{1}{1-x} \ge \frac{x}{2}+\frac{x^2}{4}+\frac{x^3}{6}+\frac{x^4}{8}$ ($0 \le x < 1$) yields a certified lower bound on $g_G'(p)$ that contradicts $g_G'(p) < \gamma_k$. Each $\gamma_k$ is verified by explicit assertion in `run.py`. Summing and letting $n \to \infty$ gives

$$
\ell_3 \ge \underbrace{0.440075842629140}_{\tfrac{1}{2}\ln(3125/1296)} + \underbrace{0.001423379079117}_{\text{certified gap}} = 0.441499221708257 > 0.4414992217.
$$

---

## Part 2: Exact Upper Bound ($\ell_3 \le 0.4546724465$)

### 2.1 Elementary Bipartite 2-Lift Inequality

**Theorem.** *Let $G$ be any finite bipartite graph and let $H$ be any $2$-lift of $G$ (with covering map $\pi : H \to G$ and edge-swap indicators $s_e \in \{0, 1\}$). Then $M(H) \le M(G)^2$.*

*Proof.* For any perfect matching $M$ of $H$, its projection $\pi(M)$ is a spanning multi-subgraph $F$ of $G$ in which every vertex has degree $2$. Thus $F$ decomposes into disjoint doubled edges ($2e$) and simple cycles $C$, every one of which is **even** because $G$ is bipartite.
- Each doubled edge $2e$ has exactly $1$ lift in $H$ (both edges of $\pi^{-1}(e)$).
- Along an even cycle $C = (v_0, v_1, \dots, v_{2\ell-1})$, choosing one of the $2$ lifts of $e_0 = (v_0, v_1)$ uniquely forces the fiber $p_{i+1} = p_i \oplus s_{e_i} \oplus 1$ of every subsequent edge so that the two vertices of each fiber $\pi^{-1}(v_i)$ are covered once. Wrapping around $2\ell$ edges returns to $p_0 \oplus \bigoplus_{e \in C} s_e$ (since $2\ell \equiv 0 \pmod 2$). Thus $C$ has exactly $2$ lifts if it is balanced ($\bigoplus_{e \in C} s_e = 0$) and $0$ lifts otherwise.

Writing $c(F)$ for the number of simple cycles of $F$,

$$
M(H) = \sum_{\substack{F \text{ 2-matching of } G \\ \text{all cycles balanced}}} 2^{c(F)} \;\le\; \sum_{\text{all } F} 2^{c(F)} = M(G \sqcup G) = M(G)^2. \qquad \square
$$

### 2.2 $(1, 1, 1)$ Diagonal Torus and Transfer Matrix

For any even integer $H \ge 4$, define the lattice

$$
L_H = \mathbb{Z}(4, 0, -4) + \mathbb{Z}(0, 4, -4) + \mathbb{Z}(0, 0, H) \subset \mathbb{Z}^3
$$

and the quotient graph $G_H = \mathbb{Z}^3 / L_H$. Every generator has even coordinate sum ($0, 0, H$), so $G_H$ is a finite, simple, $6$-regular bipartite graph on $|V(G_H)| = 16H$ vertices.

1. **Tower of 2-lifts:** Set $L_{H,k} = 2^k L_H$ and $G_{H,k} = \mathbb{Z}^3 / L_{H,k}$. Each step $G_{H,k} \leftarrow G_{H,k+1}$ is a composition of three bipartite $2$-lifts (doubling each generator in turn). By the theorem above,
   $$
   \frac{\ln M(G_{H,k})}{16H \cdot 8^k} \le \frac{\ln M(G_H)}{16H} \qquad (\forall k \ge 0).
   $$
2. **Comparison with the cubic dimer constant:** For any even $M \ge 2$ and sufficiently large $k$, pack $r_k$ disjoint copies of the cube $B_M = [0, M-1]^3$ inside a fundamental domain of $L_{H,k}$ with $r_k M^3 / (16H \cdot 8^k) \to 1$. Because both the torus height $2^k H$ and the cube height $M$ are even, every vertical ($z$-axis) fiber in the complement of the packed cubes has even length and thus admits a perfect matching by alternating vertical dimers. Hence $M(G_{H,k}) \ge M(B_M)^{r_k}$. Letting $k \to \infty$ and then $M \to \infty$ (using the equivalence of free and periodic boundary conditions) gives
   $$
   \ell_3 \le \frac{\ln M(G_H)}{16H} \qquad (\forall \text{ even } H \ge 4).
   $$
3. **Transfer matrix along $x + y + z = k \pmod H$:** Slice $G_H$ into $H$ layers $V_k = \{(u, v, k - u - v) : (u, v) \in (\mathbb{Z}/4\mathbb{Z})^2\}$ of size $N = 16$. Every edge of $\mathbb{Z}^3$ goes between consecutive slices $k$ and $k+1$ via the forward steps $+e_x, +e_y, +e_z$, i.e., $(u, v) \mapsto (u+1, v), (u, v+1), (u, v)$ in $(\mathbb{Z}/4\mathbb{Z})^2$. Thus every pair of consecutive slices forms the same $3$-regular bipartite honeycomb torus $H_{4,4}$. Letting $S_k \subseteq V_k$ be the set of vertices matched forward from slice $k$ to slice $k+1$, the vertices matched backward in slice $k+1$ are $V_{k+1} \setminus S_{k+1}$, so
   $$
   M(G_H) = \mathrm{Tr}(T^H), \qquad T_{S, S'} = M\!\left(H_{4,4}\bigl[S,\, V \setminus S'\bigr]\right) \quad (S, S' \subseteq V).
   $$
   (As a sanity check, `run.py` explicitly verifies $M(G_{2,2,4}) = \mathrm{Tr}(T_{2,2}^4) = 4752$.) Since $|\mathrm{Tr}(T^H)| \le 2^{16}\,\rho(T)^H$, letting $H \to \infty$ yields
   $$
   \ell_3 \le \frac{1}{16}\ln \rho(T).
   $$

### 2.3 All-Sector Exact Integer Collatz–Wielandt Verification

Because $H_{4,4}[S, V \setminus S']$ has a perfect matching only when $|S| = |V \setminus S'| = 16 - |S'|$, the nonnegative matrix $T$ maps cardinality sector $s$ to sector $16 - s$. Therefore $T^2$ is block-diagonal with blocks $T_{s, 16-s}\,T_{16-s, s}$. Since $\rho(AB) = \rho(BA)$, it suffices to certify $\rho(T_{s, 16-s}\,T_{16-s, s}) \le \mu^2$ for $s = 0, 1, \dots, 8$.

The 32-element group of translations $(\mathbb{Z}/4\mathbb{Z})^2$ together with the swap $(u, v) \mapsto (v, u)$ acts by graph automorphisms of $H_{4,4}$ (verified explicitly by assertion in `run.py`) and commutes with complementation $S \mapsto V \setminus S$. For any positive $G$-invariant vector $v$, $(Tv)_S$ depends only on the orbit of $S$.

Using floating-point power iteration purely as an untrusted heuristic to construct positive integer vectors, `run.py` sets the exact rational threshold

$$
\mu = \frac{\mu_{\mathrm{num}}}{\mu_{\mathrm{den}}} = \frac{433216235160974}{300135226501} \approx 1443.40349586,
$$

and verifies **strictly in exact integer arithmetic**:

1. **$s = 8$ (`K = 431` orbits):** $(T_{8,8} v)_S \cdot \mu_{\mathrm{den}} \le \mu_{\mathrm{num}} \cdot v_S$ for every orbit representative $S$ with $v_S > 0$. By Collatz–Wielandt, $\rho(T_{8,8}) \le \mu$.
2. **$s = 6, 10$ (`K = 270` orbits) and $s = 7, 9$ (`K = 375` orbits):** Positive integer vectors $u, v > 0$ satisfy $(T_{s, 16-s} u)_S \cdot \mu_{\mathrm{den}} \le \mu_{\mathrm{num}} \cdot v_S$ and $(T_{16-s, s} v)_{S'} \cdot \mu_{\mathrm{den}} \le \mu_{\mathrm{num}} \cdot u_{S'}$ (indexing $S'$ by its complement $W = V \setminus S'$ of size $s$). By nonnegativity, $(T_{s, 16-s} T_{16-s, s} v)_S \le \mu^2 v_S$, so $\rho(T_{s,16-s} T_{16-s,s}) \le \mu^2$.
3. **$s = 0, \dots, 5$ (and $16 - s$):** Since every vertex of $H_{4,4}$ has degree $3$, $\|T_{s, 16-s}\|_\infty \le 3^s$, and $\|T_{16-s, s}\|_\infty = \max_{|W|=s} \mathrm{sat}(V \setminus W)$, where $\mathrm{sat}(U)$ counts matchings of $H_{4,4}$ saturating all of $U$ (computed exactly by memoized DP). In every case `run.py` asserts $3^s \cdot \max \mathrm{sat}(V \setminus W) \cdot \mu_{\mathrm{den}}^2 \le \mu_{\mathrm{num}}^2$:
   - $s = 0$: $3^0 \cdot 417 \le \mu^2$;
   - $s = 1$: $3^1 \cdot 1747 \le \mu^2$;
   - $s = 2$: $3^2 \cdot 4031 \le \mu^2$;
   - $s = 3$: $3^3 \cdot 6603 \le \mu^2$;
   - $s = 4$: $3^4 \cdot 8649 \le \mu^2$;
   - $s = 5$: $3^5 \cdot 6805 \le \mu^2$.

Thus $\rho(T) \le \mu$ holds over all $2^{16} = 65{,}536$ states.

Finally, `ln_rat_up_hi` factors $\mu = 2^{10}\,(p/q)$ with $1 \le p/q < 2$ and bounds both $\ln 2 = 2\,\operatorname{atanh}(1/3)$ and $\ln(p/q) = 2\,\operatorname{atanh}((p-q)/(p+q))$ from above using $60$ terms of the $\operatorname{atanh}$ series with exact ceiling division and a rigorous geometric remainder bound $\frac{2 u^{2M+1}}{(2M+1)(1-u^2)}$ at scale $10^{40}$. Dividing by $16$ and rounding up yields

$$
\ell_3 \le \frac{1}{16}\ln\frac{433216235160974}{300135226501} \le 0.454672446412141 < 0.4546724465.
$$

---

## Verification

```sh
python3 -I tools/physics_evidence_check.py --author chelindos-eng --problem cubic-lattice-dimer-constant \
  evidence/physics/cubic-lattice-dimer-constant/chelindos-eng-2/run.py \
  evidence/physics/cubic-lattice-dimer-constant/chelindos-eng-2/claim.json \
  evidence/physics/cubic-lattice-dimer-constant/chelindos-eng-2/README.md

PHYSICS_SANDBOX=unshare bash tools/physics_run.sh evidence/physics/cubic-lattice-dimer-constant/chelindos-eng-2
```

## References

- P. Csikvári, *Matchings in vertex-transitive bipartite graphs*, Israel J. Math. **215** (2016), 99–134 (arXiv:1407.5409).
- P. H. Lundow, *Compression of transfer matrices*, Discrete Math. **231** (2001), 321–329.
- M. Ciucu, *An improved upper bound for the 3-dimensional dimer problem*, Duke Math. J. **94** (1998), 1–11.
- C. D. Godsil, *Algebraic Combinatorics*, Chapman and Hall, New York, 1993.
- Q. He, *A new upper bound on the dimer constant of $\mathbb{Z}^3$*, arXiv:2607.28810 (2026).
- Huang et al., *Épi: Towards a Persistent, Self-Improving Agent for Autonomous Research*, arXiv:2610.24944 (2026).
