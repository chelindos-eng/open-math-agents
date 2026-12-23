# Bond percolation threshold of the kagome lattice — certified two-sided bound

This contribution certifies the rigorous two-sided enclosure

$$\frac{2613}{5000} \le p_c^{\mathrm{bond}}(\mathcal{K}) \le \frac{329}{625}$$

(numerically $0.52260000\ldots \le p_c^{\mathrm{bond}}(\mathcal{K}) \le 0.52640000\ldots$), strictly tightening both endpoints of Wierman (2017) ($0.522551 < p_c < 0.526490$) and our previous `chelindos-eng-1` bound ($1483/2838 \le p_c \le 6688/12703$).

## Comparison theorem

1. **Edge-disjoint 4-hexagon rhombus tiling of $\mathcal{K}$.**
   In triangular basis coordinates $(e_1, e_2)$ with $e_1 = (1, 0)$ and $e_2 = (1/2, \sqrt{3}/2)$, the kagome triangles are
   - $u(i, j) = \{(2i, 2j), (2i+1, 2j), (2i, 2j+1)\}$ (up-triangles),
   - $d(i, j) = \{(2i+1, 2j), (2i+2, 2j), (2i+2, 2j-1)\}$ (down-triangles).

   The 16-triangle (4-hexagon rhombus) cluster $R = H(0,0) \cup H(1,0) \cup H(0,1) \cup H(1,1)$ comprises 8 up-triangles, 8 down-triangles, 19 interior vertices (each belonging to two triangles of $R$), and 10 outer boundary vertices (each belonging to one triangle of $R$) forming a strictly convex decagon in counter-clockwise order:
   `[(0,0), (2,-1), (4,-1), (5,0), (5,2), (4,4), (2,5), (0,5), (-1,4), (-1,2)]`.
   Translating $R$ by the determinant-8 sublattice $\Lambda = \mathbb{Z}(8,0) + \mathbb{Z}(5,1)$ partitions both up- and down-triangles of $\mathcal{K}$ into exact edge-disjoint copies of $R$ ($i - 5j$ runs over all 8 residues mod 8 for both sets).
   The reflection $(x, y) \mapsto (y, x)$ preserves both up- and down-triangles and induces the involution $\tau = (0,9,8,7,6,5,4,3,2,1)$ on the 10 boundary vertices.

2. **Exact critical reference lattice $M_1(t, s)$.**
   Replacing every up-triangle by a 3-star $Y(s)$ and leaving every down-triangle as $\Delta(t)$ produces the inhomogeneous Martini lattice $M_1(t, s)$, which is critical when
   $$F(t, s) = s^3(3t^2 - 2t^3) - \bigl[(1-s)^3 + 3s(1-s)^2 + 3s^2(1-s)(1-t)(1-t^2) + s^3(1-t)^3\bigr] = 0.$$
   For $t \in (0, 1)$, the Bernstein coefficients of $F(t, s)$ in $s$ on $[0, 1]$ satisfy $c_0 = c_1 = -1 < c_2 < c_3$, certifying that $F(t, \cdot)$ is strictly increasing on $(0, 1]$ with a unique critical root $s_c(t) \in (0, 1)$.

3. **Wierman substitution method via exact quotient Hasse-diagram flow inequality.**
   Every boundary connectivity partition of both $R^{\mathcal{K}}(p)$ and $R^{M_1}(t, s)$ lies in the lattice $\mathrm{NC}_{10}$ of 16,796 non-crossing partitions of $\{0,\ldots,9\}$, and both distributions are strictly invariant under the order automorphism $\tau$.
   Summing over the 8,524 orbits $\mathcal{O} = \mathrm{NC}_{10} / \langle \tau \rangle$ (with singleton bottom orbit $O_0 = \{\hat{0}\} = \{(0,1,\ldots,9)\}$), a non-negative integer flow $f \ge 0$ on the directed quotient cover edges $(O_1 \lessdot O_2)$ satisfying
   $$\sum_{O' : O \lessdot O'} f_{O, O'} - \sum_{O'' : O'' \lessdot O} f_{O'', O} \ge D \cdot \bigl(P_{\mathrm{lo}}(O) - P_{\mathrm{hi}}(O)\bigr) \qquad (\forall O \ne O_0)$$
   (where $P(O) = \sum_{\pi \in O} P(\pi)$ and $D = 100000000000$) lifts uniformly across each biregular orbit edge set $E(O_1, O_2)$ to a non-negative flow $\tilde{f}$ on the full $\mathrm{NC}_{10}$ Hasse diagram with $(B \tilde{f})(\pi) \ge P_{\mathrm{lo}}(\pi) - P_{\mathrm{hi}}(\pi)$ for all $\pi \ne \hat{0}$.
   For any up-set $U \subseteq \Pi_{10}$: if $\hat{0} \in U$ then $U = \Pi_{10}$ and $P_{\mathrm{lo}}(U) - P_{\mathrm{hi}}(U) = 0$; otherwise $U' = U \cap \mathrm{NC}_{10}$ is an up-set avoiding $\hat{0}$, and summing over $U'$ telescopes to $-(\text{entering cut flow}) \le 0$. Thus $P_{\mathrm{lo}} \preceq P_{\mathrm{hi}}$ in $\Pi_{10}$.

   - **Lower bound:** $p_{\mathrm{lo}} = 2613/5000$, $t_{\mathrm{lo}} = 2621/5000$, $s_{\mathrm{lo}} = 808057/1000000$ ($F(t_{\mathrm{lo}}, s_{\mathrm{lo}}) < 0$, 8892 non-zero flow edges).
   - **Upper bound:** $p_{\mathrm{hi}} = 329/625$, $t_{\mathrm{hi}} = 2621/5000$, $s_{\mathrm{hi}} = 40403/50000$ ($F(t_{\mathrm{hi}}, s_{\mathrm{hi}}) > 0$, 11746 non-zero flow edges).

## Verification

`run.py` uses only the Python 3.12 standard library and performs zero floating-point arithmetic during verification. It recomputes the exact integer-scaled boundary-partition distributions via sequential glued dynamic programming, checks exact reflection symmetry on all 16,796 partitions of $\mathrm{NC}_{10}$, verifies the exact integer flow-conservation inequality across all 8,523 non-bottom orbits, and outputs the exact rational interval JSON.
