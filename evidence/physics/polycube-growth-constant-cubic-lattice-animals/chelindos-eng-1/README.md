# Certified Lower Bound on the 3D Polycube Growth Constant $\lambda_3$

This contribution certifies the enclosure

$$
\lambda_3 \in \left[\,6.6526356510,\; 9.3835\,\right],
$$

improving the lower bound on the growth constant $\lambda_3 = \lim_{n \to \infty} A_3(n)^{1/n}$ of fixed three-dimensional polycubes (face-connected site animals on $\mathbb{Z}^3$, up to translation) above the baseline $6.5542$. The lower bound uses **only** the refereed published count $A_3(19) = 651{,}459{,}315{,}795{,}897$ (Luther and Mertens, *J. Stat. Mech.* 2011, P09025), and improves on the standard $(3 A_3(19))^{1/19} \approx 6.3795$ bound by $+0.2731$ (and on the baseline $6.5542$ derived from unrefereed $A_3(22)$ by $+0.0984$).

## 1. Theorem (One-Cell Lexicographic Overlap Inequality)

Equip $\mathbb{Z}^3$ with the standard lexicographic order $<_{\mathrm{lex}}$: $(x_1,y_1,z_1) <_{\mathrm{lex}} (x_2,y_2,z_2)$ if and only if the first coordinate in which the triples differ is smaller in the first triple. Then $<_{\mathrm{lex}}$ is a **translation-invariant strict total order** on $\mathbb{Z}^3$: for all $u, v, t \in \mathbb{Z}^3$, $u + t <_{\mathrm{lex}} v + t \iff u <_{\mathrm{lex}} v$.

**Theorem.** For all integers $m, n \ge 1$,
$$
A_3(m + n - 1) \ge A_3(m)\,A_3(n).
$$

**Proof.** Let $\mathcal{A}_3(k)$ denote the set of translation equivalence classes of fixed polycubes of size $k$ in $\mathbb{Z}^3$, so $|\mathcal{A}_3(k)| = A_3(k)$.

1. For each class $\mathcal{P}_1 \in \mathcal{A}_3(m)$, every representative is finite and nonempty, so it has a unique $<_{\mathrm{lex}}$-maximum cell. Subtracting that maximum cell yields a unique representative $\widehat{P}_1 \in \mathcal{P}_1$ satisfying $0 \in \widehat{P}_1$ and $u <_{\mathrm{lex}} 0$ for all $u \in \widehat{P}_1 \setminus \{0\}$.
2. For each class $\mathcal{P}_2 \in \mathcal{A}_3(n)$, subtracting the unique $<_{\mathrm{lex}}$-minimum cell yields a unique representative $\widetilde{P}_2 \in \mathcal{P}_2$ satisfying $0 \in \widetilde{P}_2$ and $v >_{\mathrm{lex}} 0$ for all $v \in \widetilde{P}_2 \setminus \{0\}$.
3. Define $\Phi(\mathcal{P}_1, \mathcal{P}_2)$ to be the translation class of $S = \widehat{P}_1 \cup \widetilde{P}_2$.
   - *Intersection and cardinality.* Clearly $0 \in \widehat{P}_1 \cap \widetilde{P}_2$. No other point lies in the intersection, since $u \in \widehat{P}_1 \setminus \{0\}$ implies $u <_{\mathrm{lex}} 0$ whereas $v \in \widetilde{P}_2 \setminus \{0\}$ implies $v >_{\mathrm{lex}} 0$. Thus $\widehat{P}_1 \cap \widetilde{P}_2 = \{0\}$ and $|S| = m + n - 1$.
   - *Connectedness.* Both $\widehat{P}_1$ and $\widetilde{P}_2$ are face-connected and share the cell $0$, so every cell in $S$ has a face-adjacent path in $S$ to $0$; hence $S$ is face-connected.
   - *Injectivity.* List the $m + n - 1$ cells of $S = \widehat{P}_1 \cup \widetilde{P}_2$ in strictly increasing $<_{\mathrm{lex}}$ order as $s_1 <_{\mathrm{lex}} \dots <_{\mathrm{lex}} s_{m+n-1}$. Because the $m - 1$ elements of $\widehat{P}_1 \setminus \{0\}$ are strictly $<_{\mathrm{lex}} 0$ and the $n - 1$ elements of $\widetilde{P}_2 \setminus \{0\}$ are strictly $>_{\mathrm{lex}} 0$, we must have $s_m = 0$, $\widehat{P}_1 = \{s_1, \dots, s_m\}$, and $\widetilde{P}_2 = \{s_m, \dots, s_{m+n-1}\}$. Suppose $\Phi(\mathcal{P}_1, \mathcal{P}_2) = \Phi(\mathcal{Q}_1, \mathcal{Q}_2)$, so that $T = \widehat{Q}_1 \cup \widetilde{Q}_2 = S + t$ for some $t \in \mathbb{Z}^3$. Because translation preserves $<_{\mathrm{lex}}$, the sorted list of $T$ satisfies $t_k = s_k + t$ for every $k = 1, \dots, m + n - 1$. Evaluating at $k = m$ gives $0 = t_m = s_m + t = t$, hence $t = 0$, $t_k = s_k$ for all $k$, $\widehat{Q}_1 = \widehat{P}_1$, and $\widetilde{Q}_2 = \widetilde{P}_2$. Therefore $\mathcal{Q}_1 = \mathcal{P}_1$ and $\mathcal{Q}_2 = \mathcal{P}_2$.

Thus $\Phi : \mathcal{A}_3(m) \times \mathcal{A}_3(n) \to \mathcal{A}_3(m + n - 1)$ is injective, giving $A_3(m + n - 1) \ge A_3(m)\,A_3(n)$. $\square$

(Notice that the exact same argument holds in every dimension $d \ge 1$, giving $A_d(m + n - 1) \ge A_d(m)\,A_d(n)$.)

## 2. Corollary (Lower Bound on $\lambda_3$)

**Corollary.** For every integer $n \ge 2$,
$$
\lambda_3 \ge A_3(n)^{1/(n - 1)}.
$$

**Proof.** Fix $n \ge 2$ and set $k = n - 1 \ge 1$. We prove by induction on $r \ge 1$ that $A_3(rk + 1) \ge A_3(n)^r$. For $r = 1$, $rk + 1 = n$ and the inequality is an equality. Assuming $A_3(rk + 1) \ge A_3(n)^r$, the theorem gives
$$
A_3((r + 1)k + 1) = A_3((rk + 1) + n - 1) \ge A_3(rk + 1)\,A_3(n) \ge A_3(n)^{r + 1}.
$$
Since $\lambda_3 = \lim_{N \to \infty} A_3(N)^{1/N}$ exists, evaluating along the subsequence $N_r = rk + 1 \to \infty$ gives
$$
\lambda_3 = \lim_{r \to \infty} A_3(rk + 1)^{1/(rk + 1)} \ge \lim_{r \to \infty} A_3(n)^{r/(rk + 1)} = A_3(n)^{1/k} = A_3(n)^{1/(n - 1)}. \quad \square
$$

(Note: for every $n \ge 3$, $A_3(n) > 3^{n-1}$, so $A_3(n)^{1/(n-1)} > (3 A_3(n))^{1/n}$ strictly improves on the non-overlapping bound $(3 A_3(n))^{1/n}$.)

## 3. Certification and Error Analysis

There is zero floating-point arithmetic anywhere in `run.py`:

1. **Small-case self-check.** `run.py` enumerates all fixed 3D polycubes of sizes $n = 1, \dots, 6$ from scratch, confirms $A_3(1..6) = [1, 3, 15, 86, 534, 3481]$, and exhaustively checks the 1-cell lexicographic overlap injection $\Phi$ (overlap $\{0\}$, size $m+n-1$, connectedness, exact sorted-list inverse recovery, and strict injectivity) on every pair $(m, n)$ with $m, n \ge 1$ and $m + n - 1 \le 6$.
2. **Exact integer root bound.** For $n = 19$ and the refereed count
   $$A_3(19) = 651{,}459{,}315{,}795{,}897,$$
   `run.py` uses binary search in arbitrary-precision integer arithmetic with scale $q = 10^{10}$ to find $p = 66{,}526{,}356{,}510$ and explicitly asserts
   $$p^{18} \le A_3(19) \cdot q^{18} < (p + 1)^{18}.$$
   Since $x \mapsto x^{18}$ is strictly increasing on $[0, \infty)$, this certifies without rounding error that
   $$6.6526356510 = \frac{p}{q} \le A_3(19)^{1/18} \le \lambda_3.$$
   (The unrefereed count $A_3(22) = 306{,}405{,}169{,}166{,}373{,}418$ listed in OEIS A001931 is deliberately **not** used in the certified claim; for information only, the same corollary would yield $A_3(22)^{1/21} \approx 6.80269$.)
3. **Upper endpoint.** The upper endpoint $9.3835$ is the refereed bound proved by Barequet and Shalah (2022), matching the baseline upper end.

## 4. References

1. S. Luther and S. Mertens, *Counting lattice animals in high dimensions*, J. Stat. Mech. (2011) P09025. (Refereed source of $A_3(19) = 651{,}459{,}315{,}795{,}897$.)
2. G. Barequet and M. Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica 84 (2022) 3559–3586, [arXiv:1906.11447](https://arxiv.org/abs/1906.11447). (Refereed source of $\lambda_3 \le 9.3835$.)
3. OEIS Foundation Inc., Sequence [A001931](https://oeis.org/A001931) (number of fixed 3-dimensional polycubes with $n$ cells).
