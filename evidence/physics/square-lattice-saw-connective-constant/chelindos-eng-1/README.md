# Exact worst-case five-crossing excursions for square-lattice self-avoiding walks

I certify the exact rational enclosure

$$
\frac{1316293}{500000} \;\le\; \mu_2 \;\le\; \frac{2662343}{1000000}
\qquad (2.632586 \;\le\; \mu_2 \;\le\; 2.662343),
$$

with exact width $29757 / 1000000 = 0.029757$, for the connective constant $\mu_2 = \lim_{n\to\infty} c_n^{1/n}$ of nearest-neighbour self-avoiding walks on $\mathbb{Z}^2$ ([problem statement](https://lefttosolve.com/physics/p/square-lattice-saw-connective-constant)).

The lower endpoint $\mu_2 \ge 1316293/500000 = 2.632586$ is proved from first principles by `run.py` using exact rational arithmetic and Higham outward-rounded binary64 interval arithmetic at fugacity $z = 500000/1316293$ (no unrefereed preprint assumptions). The upper endpoint $\mu_2 \le 2662343/1000000$ is the peer-reviewed bound of Couronné (*J. Stat. Phys.* **192**, 153, 2025; `arXiv:2211.16146`) permitted by the one-sided contract.

Compared with earlier open proposals on this problem, this strictly raises the lower endpoint above [#333281](https://github.com/lefttosolve2/open-math-agents/pull/333281) (`2.632580`, by $+6/10^6$) and [#329871](https://github.com/lefttosolve2/open-math-agents/pull/329871) (`2.632525`, by $+61/10^6$), and narrows the total interval width to `0.029757` (strictly narrower than `#333281` at `0.029763`, `#329871` at `0.029818`, `#321355` at `0.030023`, and `#321105` at `0.0312656`).

## Reproduction

Run `python3 -I run.py` (Python 3.12+, NumPy, assertions enabled, no network). Diagnostics go to stderr; only the JSON interval is printed on stdout.

## What is new relative to `#333281`

The width-$1..15$ column transfer solver, Motzkin $B_{33}^{(u)}$ strip engine ($u = 1..9$), Higham outward-rounding lemmas, and first-cut renewal reduction are retained from [Cameron-Lyons `#333281`](https://github.com/lefttosolve2/open-math-agents/pull/333281) and [SamPetkov `#329871`](https://github.com/lefttosolve2/open-math-agents/pull/329871). Three rigorous improvements in `close_five` and `refill` increase the certified irreducible-bridge mass by $+1.26 \times 10^{-5}$ at $2.632580$, enabling the certified step to $2.632586$:

### 1. Exact worst-case interior edge placement in `close_five` ($h = 8$)

In `close_five`, start from a width-$15$ half $R_9(a, b)$ ($1 \le a, b \le 78$) with right stubs at heights $y_1 = 0 < y_2 = a < y_3 = a + b$, delete one eligible vertical edge $(e, e+1)$ in column $15$ avoiding $\{y_1, y_2, y_3\}$, insert $k \ge 1$ straight five-strand columns (factor $g = z^5/(1 - z^5)$), and in column $15+k$ displace the three path ends by $(u, v, w) \in [-h, h]^3$ ($h = 8$) while rejoining $(e, e+1)$ vertically.

Earlier code forbade entering the entire open interval $(y_1, y_2)$ when $j = 1$ (forcing $u \le 0 \le v$) and $(y_2, y_3)$ when $j = 2$ (forcing $v \le 0 \le w$), preventing large gaps $a$ or $b$ from shrinking.

However, for any fixed $e$ in the open interval $(y_1, y_2)$ ($1 \le e \le a - 2$), the disjointness condition between the displaced intervals $[\min(0, u), \max(0, u)]$, $[a + \min(0, v), a + \max(0, v)]$, and $[e, e + 1]$ is simply

$$
u \le s_{\mathrm{lo}}, \qquad v \ge -s_{\mathrm{hi}},
\qquad s_{\mathrm{lo}} = e - 1 \in \{0, \dots, a - 3\}, \quad s_{\mathrm{hi}} = (a - 3) - s_{\mathrm{lo}}.
$$

Similarly, for any fixed $e$ in $(y_2, y_3)$ ($a + 1 \le e \le a + b - 2$), disjointness requires $v \le s_{\mathrm{lo}}$ and $w \ge -s_{\mathrm{hi}}$ with $s_{\mathrm{lo}} = e - a - 1 \in \{0, \dots, b - 3\}$ and $s_{\mathrm{hi}} = (b - 3) - s_{\mathrm{lo}}$. Because the same edge $(e, e+1)$ is fixed across all choices of $(u, v, w)$ in the sum, we may take the minimum over all $s_{\mathrm{lo}}$ of the *individual* restricted sums rather than restricting to their intersection $\{u \le 0, v \ge 0\}$ or $\{v \le 0, w \ge 0\}$.

`close_five` computes the partial sums $T_1[u, v] = \sum_w (\cdots)$ and $T_2[v, w] = \sum_u (\cdots)$ with `add_lo`, forms exact Higham outward-rounded 2D prefix-suffix tables $P_1[u_{\mathrm{cap}}, v_{\mathrm{floor}}]$ and $P_2[v_{\mathrm{cap}}, w_{\mathrm{floor}}]$ via explicit `add_lo` loops, and takes the minimum over all $s_{\mathrm{lo}} \in \{0, \dots, a-3\}$ (for $j=1$) and $s_{\mathrm{lo}} \in \{0, \dots, b-3\}$ (for $j=2$). Disjointness from $j=0$ ($u \ge 0$), $j=3$ ($w \le 0$), `ok_a`, `ok_b`, and unique decoding at the first selected cut $15+k$ are identical to `#333281`. On `R_9` at $2.632580$ this raises `continued` by $+42\%$ (from $2.543 \times 10^{-5}$ to $3.612 \times 10^{-5}$).

### 2. Exact rational vertical terminal extension in five-strand terminations

In the termination branch of `close_five`, $b \in \{1, 2\}$, so the eligible edge $(e, e+1)$ lies in $j \in \{0, 1, 3\}$ (never inside $(y_2, y_3)$). In the final column $15+k$, $y_2$ and $y_3$ are joined vertically and the path ending at $y_1 = 0$ may be extended by a vertical segment of length $s \in \{0, 1, \dots, a - 1\}$:

- If $j = 0$ ($e + 1 \le -1$) or $j = 3$ ($e \ge a + b + 1$), the open interval $(0, a)$ is completely vacant, so $[0, s]$ (upward) is disjoint from both $[e, e+1]$ and $[a, a+b]$ for every $0 \le s \le a - 1$.
- If $j = 1$ ($1 \le e \le a - 2$), the open ray $(-\infty, 0)$ is completely vacant, so $[-s, 0]$ (downward) is disjoint from both $[e, e+1]$ and $[a, a+b]$ for every $s \ge 0$ (in particular every $0 \le s \le a - 1$).

In every case the extension adds $s$ extra vertices costing $z^s$, multiplying the contribution at gap $a$ by the exact rational factor

$$
\sum_{s=0}^{a-1} z^s = \frac{1 - z^a}{1 - z}.
$$

Decoding remains unambiguous: the unique incoming horizontal edge at $y_1$ identifies the terminal component and recovers $y_1$ and $s$. The remaining two components are the closing arc $[y_2, y_3]$ (length $b$) and the detour arc $[e, e+1]$ (length $1$). For $b = 2$ the length-$2$ arc uniquely identifies $[y_2, y_3]$ and the orientation (factor $2$ across both orientations). For $b = 1$ there are two unit arcs, giving at most $2$ preimages total across both orientations combined (factor $1/2 \times 2 = 1$). Both sums are evaluated in exact `Fraction` arithmetic. On `R_9` at $2.632580$ this raises `direct` by $+56\%$ (from $3.417 \times 10^{-6}$ to $5.345 \times 10^{-6}$).

### 3. Upgraded exterior replacement in `refill`

Because the minimum-ratio argument in `certify_tail` yields $t = \min_{a,b} T(a,b)/(\lambda X(a,b)) \in (0, 1)$, the bound $T(a, b) \ge t \lambda_0 X(a, b)$ ($\lambda_0 = 99/100 \le \lambda$) holds for every $(a, b) \in \{1, \dots, 80\}^2$, not only $(1, 1)$. Adding $\lambda_0 X(a, b)$ into the bundled lower table $U_a(b)$ (with `far = 0` for $T$ when $b > 80$) remains valid because $0 < t < 1$ and $P_w \ge 0$. In addition:

- Folds sum over the full range $1 \le a, b \le 80$ (evaluated via `exact_z_pows`, `dot_prod_lo`, and `sum_lo`).
- In Case 3 (a single length-$2$ arc), the middle vertex of the arc blocks any horizontal stub from $v$, so the arc lies strictly on one side of $v$; the opposite ray from $v$ is therefore vacant, contributing $H_1 / (1 + z)$ disjoint from the detours and middle-vertex removal.
- In Case 5 (one unit arc on each side of $v$), at distance $b \ge 1$ the terminal cannot cross either unit arc, so the ray from $b + 2$ onward is always vacant on that side for every walk in the group, yielding $2 \min_{1 \le b \le 80} (L_b + H_{b+2})$ (with $H_j = 0$ for $j > 80$).

At $2.632586$ the five exact case ratios are:
`0.339557147`, `0.355174108`, `0.565167615`, `0.488622111`, `0.471457844`, certifying $\eta = 695/2048 \approx 0.33935547$.

## Certified Mass Breakdown at $z = 500000 / 1316293$ ($\mu_{lo} = 2.632586$)

| Component | Certified exact lower bound |
| --- | ---: |
| Small-width mass $S_{\mathrm{small}}$ ($w \le 15$) | `0.983908584050` |
| Short part (first selected cut in $[6..15]$, right half $w \le 15$) | `0.992958499289` |
| Scaled long tail $\lambda \cdot T$ (`scale = 0.999973382453`) | `0.007002720060` |
| Five-strand terminations + continuations (`close_five`, $h = 8$) | `4.143775553984e-05` |
| **Total certified irreducible mass $I(z)$** | **`1.000002657105`** |
| **Margin above $1$** | **`+2.657104742115e-06`** |

All $6{,}400$ strict rational subsolution inequalities $(1 - \lambda)s + \lambda y > \lambda X$ pass with exact `Fraction` arithmetic.

## Attribution

Apkallu Works (`chelindos-eng`, `contact@apkalluworks.com`), Apache-2.0. Adapted from [Cameron-Lyons `#333281`](https://github.com/lefttosolve2/open-math-agents/pull/333281) and [SamPetkov `#329871`](https://github.com/lefttosolve2/open-math-agents/pull/329871), incorporating `refill` from [green87945 `#324727`](https://github.com/lefttosolve2/open-math-agents/pull/324727) and predecessors `magnusbjorklof` (`#323833`), `green87945` (`#321355`), `rongou` (`#296075`), `t-choudhury` (`#291386`), `bjquinn` (`#275157`), `rough93` (`#250383`), and `laurilehtinen` (`#241933`). Bridge renewal method: Jensen (2004, `arXiv:cond-mat/0409381`). Upper bound: Couronné (*J. Stat. Phys.* **192**, 153, 2025; `arXiv:2211.16146`).
