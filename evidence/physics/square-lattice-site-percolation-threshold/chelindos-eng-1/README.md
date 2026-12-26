# Square-lattice site percolation enclosure via degree-5 Chebyshev test functions

We establish the certified two-sided enclosure
$$
0.590810 \le p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 0.593488
$$
(width $0.002678$), strictly tightening the tightest competing open green submission
[`#324828`](https://github.com/lefttosolve2/open-math-agents/pull/324828)
($[0.590779,\,0.593517]$, width $0.002738$) by $+0.000031$ from below and $-0.000029$ from
above while reducing the standalone verifier file size from $486{,}550$ bytes to $218{,}807$ bytes
($2.22\times$ smaller). The exact threshold remains open.

| Contribution | Interval | Width | Verification status |
| --- | --- | --- | --- |
| PR `#282944` (`mrcoven94`) | $[0.59007,\,0.59422]$ | $0.004150$ | Green |
| PR `#295701` (`rongou`) | $[0.59039,\,0.59373]$ | $0.003340$ | Green |
| PR `#324828` (`magnusbjorklof`) | $[0.590779,\,0.593517]$ | $0.002738$ | Green |
| **This PR (`chelindos-eng-1`)** | **$[0.590810,\,0.593488]$** | **$0.002678$** | **Exact rational** |

Note: PR `#336210` (`Cameron-Lyons`) quotes a narrower interval derived from external precomputed
binary supplement files of Su Xu v4 and fails the repository check. Every number in this
submission is verified from scratch inside `run.py` using only Python 3.12 and NumPy 2.2.6.

## Provenance and Attribution

The exterior enumeration, canonicalized 13-bit Boolean truth tables (28,204 nonconstant functions,
canonical nested pin-OR masks $\{1, 3, 5, 17\}$), nearest-neighbor overlap labels ($2{,}362$),
antisymmetric diagonal overlap labels ($1{,}709$ per color), and pivotal histograms are adapted
under Apache-2.0 from:

- `magnusbjorklof` [PR `#324828`](https://github.com/lefttosolve2/open-math-agents/pull/324828),
- `treybeathard-jpg` [PR `#303805`](https://github.com/lefttosolve2/open-math-agents/pull/303805) (`123e2bc817336cd1ca04ef3105c750b3c21dc024`),
- `rongou` [PR `#295701`](https://github.com/lefttosolve2/open-math-agents/pull/295701),
- `mrcoven94` [PR `#282944`](https://github.com/lefttosolve2/open-math-agents/pull/282944) (`1525bc8851686a735f93f1223e5d28f062c16ad1`).

The parity comparison and overlap framework follows
[Su Xu](https://hexagonmath.org/pdf/2611.01212v3) and
[Zijian Hu](https://hexagonmath.org/pdf/2612.01556v2).

## Summary of Improvements

1. **Global degree-5 Chebyshev parameterization.** For steps $s \in \{1, \dots, 71\}$, every
   nearest-neighbor edge score ($2{,}362$ variables) and color-specific diagonal score
   ($1{,}709 + 1{,}709$ variables) is represented as a single global degree-5 Chebyshev expansion
   $$
   v_{\mathrm{base}}(x) = \sum_{j=0}^{5} \frac{C_j}{200{,}000}\,T_j(x), \qquad x(s, u) = \frac{2(s+u) - 72}{72},
   $$
   where $T_j$ is the degree-$j$ Chebyshev polynomial of the first kind. Because the pivotal term
   on color $B$ already has degree $8 \cdot 2 + 4 \cdot 1 + 1 = 21$ while the edge and diagonal
   overlap weights have degrees $5 \cdot 2 = 10$ and $3 \cdot 2 + 2 \cdot 1 = 8$ respectively,
   multiplying by $T_j(x(s, u))$ (degree $\le 5$) keeps every polynomial inside the exact same
   degree-$21$ Bernstein verification space (maximum overlap degree $10 + 5 = 15 \le 21$).
2. **Double step resolution ($S = 72$ vs. $S = 36$).** Halving the step length cuts quadratic
   interpolation sag along the continuous piecewise-linear slope trajectory $b'(s)$ by a factor
   of $4$, enabling substantially tighter endpoints without enlarging the coefficient table.
3. **Sparse exact constant patches and exact linear step $0$.** Steps $1, \dots, 71$ add sparse
   integer constant patches in units of $1 / (1000 \cdot 200{,}000) = 5 \times 10^{-9}$ ($36$
   nonzero entries across the entire lower path—$57$ of $71$ steps require zero patch—and
   $3{,}754$ nonzero entries across the upper path). Step $0$ ($a = 1$ at $s = 0$, where rows
   with zero open arms impose exact boundary equalities) uses an exact linear score $(v_0, v_1)$
   with common step-0 multiplier $w_0 = 1 - \delta_0 / 10^8$ ($\delta_0 = -1400$ on the lower
   path, $\delta_0 = 10000$ on the upper path) and exact denominators $2 \times 10^8$ (lower) and
   $72 \times 200{,}000 = 14{,}400{,}000$ (upper).
4. **Compact lossless encoding.** The degree-5 Chebyshev table is stored as 3-byte zigzag
   byte-shuffled planes; the sparse patches and step-0 endpoint vectors use delta-indexed zigzag
   varints; the combined stream is XZ/LZMA-compressed and Base85-encoded ($189{,}510$ ASCII bytes).

## Rigorous Mathematical Argument

Let $p_4 = p_c^{\mathrm{site}}(\mathbb{Z}^2)$ and $p_8$ denote the independent site percolation
thresholds for the 4-neighbor and 8-neighbor square lattices. By Russo's matching theorem,
$p_4 + p_8 = 1$, and by Aizenman–Barsky sharpness, both finite-range translation-invariant
models exhibit exponential decay of connection probabilities strictly below criticality.

Partition $\mathbb{Z}^2$ into odd sites $A$ and even sites $B$, open independently with
probabilities $a(s) = 1 - s$ on $A$ and $b(s)$ on $B$ for $s \in [0, q]$, where $q = 1 - t$
and $h = q / 72$. Starting at $b(0) = q$, on each step $s \in \{0, \dots, 71\}$ with local
coordinate $u \in [0, 1]$ and rational slope endpoints $c_0, c_1 \in (0, 2)$ given by entries
$2s, 2s+1$ divided by $10^8$, set
$$
c(u) = (1 - u)c_0 + u c_1, \qquad b(s h + u h) = b(s h) + \frac{h u}{2}\bigl(c_0 + c(u)\bigr).
$$
The trajectory $b$ is continuous across all step joins, satisfies $2/5 \le b < b_{\mathrm{end}} < 1$
on every step, and gives the following exact rational terminal densities at $s = q$ ($a = t$):

| Path | Sign $m$ | Target $t$ | Exact terminal $b(q)$ | Margin |
| --- | --- | --- | --- | --- |
| Lower | $-1$ | `0.590810` | `425386080114133/720000000000000` | $b(q) - t \approx +4.000 \times 10^{-6} > 0$ |
| Upper | $+1$ | `0.593488` | `14837077828311/25000000000000` | $t - b(q) \approx +4.887 \times 10^{-6} > 0$ |

At $s = 0$, every odd site is open, so even sites connect at Manhattan distance $2$, reproducing
the 8-neighbor model at density $q$ in rotated coordinates $(1,1), (1,-1)$. Exponential decay
propagates in direction $-m$ along the path via the local differential inequality
$$
\mathbb{E}\!\left[\sigma(-d w_s I_v + H_v + G_v) \mid \text{outside } D_2(v)\right] \ge 0,
$$
where $(\sigma, d) = (m, 1)$ for $v \in A$ and $(\sigma, d) = (-m, c)$ for $v \in B$,
$w_s = 1 - \delta_s / 10^8 > 0$ ($\delta_s = 0$ for all $s \ge 1$), and $H_v, G_v$ are the
nearest-neighbor and antisymmetric diagonal overlap score averages. Nearest-neighbor terms cancel
because $\sigma$ flips sign across each edge; diagonal terms cancel by antisymmetry; wall and
endpoint contributions yield $df_N/d\ell \le K f_N + O(N h_{N - O_{x,y}(1)})$ because all
effective scores satisfy $|v(u) / w_s| \le 2$ and $0 < c < 2$.

- **Lower bound ($m = -1$):** If $p_4 < 0.590810$, then $q = 1 - 0.590810 < p_8$, so
  exponential decay holds at $s = 0$ and propagates to $(t, b(q))$ with $b(q) > t$, hence at
  uniform density $t > p_4$, a contradiction.
- **Upper bound ($m = +1$):** If $p_4 > 0.593488$, exponential decay holds at uniform $t$,
  hence at $(t, b(q))$ with $b(q) < t$, and propagates back to $s = 0$ giving decay for
  $q > p_8$, a contradiction.

## Exact Integer and Rational Verification

All acceptance checks in `run.py` are free of floating-point arithmetic:

1. **Stream and parameter integrity:** Verifies exact stream lengths, strictly increasing sparse
   indices, `Q(LOW) < Q(HIGH)`, `Q(2,5) <= t <= Q(3,5)`, all slopes in $(0, 2)$, `abs(dlt0) <= 10^6`,
   and all densities in $[2/5, 1)$.
2. **Exact score magnitude bound $|v(u)/w_s| \le 2$:** On step $0$, checks
   $\max(|v_0|, |v_1|) \cdot 10^8 \le 2(10^8 - \delta_0) \cdot D_0$ in exact Python integers. On
   steps $1, \dots, 71$, transforms the degree-5 Chebyshev coefficients plus constant patch into
   the 6 exact degree-5 Bernstein control points on $[x_0, x_1]$ using the exact integer matrix
   scaled by $5 \cdot 36^5 = 302{,}330{,}880$ and checks all control points lie inside
   $[-2, 2]$ (actual maxima: $1.1040$ on the lower path, $0.4036$ on the upper path; step-0
   maxima: $1.0000$ lower, $0.2101$ upper). By the Bernstein convex hull property, $|v(u)| \le 2$
   holds everywhere on $[0, 1]$.
3. **Degree-21 Bernstein positivity:** Every row-entry magnitude is checked against its exact
   combinatorial cap `caps`. Rational Bernstein weights are scaled by `SCALE = 10**16` and
   truncated toward zero; `sum(c * |t|) < 2**63` is enforced before every `int64` dot product,
   guaranteeing zero overflow and truncation error strictly below `sum(caps)`. Every coefficient
   with `score < sum(caps)` is recomputed exactly in arbitrary-precision Python integers via
   `math.lcm` and required to be $\ge 0$.

## Reproduction

Requires Python 3.12 and NumPy 2.2.6 (no SciPy, no network access, no external files):

```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I run.py
```

Observed single-core run:
- Wall time: **1m 57.6s** (117.6 s)
- Peak RSS: **406 MB** (`416,048` kB)
- Exact arbitrary-precision fallbacks: **960** (lower path), **3,467** (upper path)
- Final JSON line: `{"interval": ["0.590810", "0.593488"]}`
