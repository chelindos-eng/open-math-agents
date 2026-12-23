# Bond percolation threshold of the kagome lattice — certified two-sided bound

This contribution certifies the rigorous two-sided enclosure

$$\frac{26139}{50000} \le p_c^{\mathrm{bond}}(\mathcal{K}) \le \frac{52611}{100000}$$

(numerically $0.52278000\ldots \le p_c^{\mathrm{bond}}(\mathcal{K}) \le 0.52611000\ldots$), strictly tightening both endpoints of Wierman (2017) ($0.522551 < p_c < 0.526490$), `chelindos-eng-1` ($1483/2838 \le p_c \le 6688/12703$), and `chelindos-eng-2` ($2613/5000 \le p_c \le 329/625$).

## Comparison theorem

1. **Edge-disjoint 4-hexagon rhombus tiling of $\mathcal{K}$.**
   In triangular basis coordinates $(e_1, e_2)$ with $e_1 = (1, 0)$ and $e_2 = (1/2, \sqrt{3}/2)$, the kagome triangles are
   - $u(i, j) = \{(2i, 2j), (2i+1, 2j), (2i, 2j+1)\}$ (up-triangles),
   - $d(i, j) = \{(2i+1, 2j), (2i+2, 2j), (2i+2, 2j-1)\}$ (down-triangles).

   The 16-triangle (4-hexagon rhombus) cluster $R = H(0,0) \cup H(1,0) \cup H(0,1) \cup H(1,1)$ comprises 8 up-triangles, 8 down-triangles, 19 interior vertices (each belonging to two triangles of $R$), and 10 outer boundary vertices forming a strictly convex decagon in counter-clockwise order:
   `[(0,0), (2,-1), (4,-1), (5,0), (5,2), (4,4), (2,5), (0,5), (-1,4), (-1,2)]`.
   Translating $R$ by the determinant-8 sublattice $\Lambda = \mathbb{Z}(8,0) + \mathbb{Z}(5,1)$ partitions both up- and down-triangles of $\mathcal{K}$ into exact edge-disjoint copies of $R$.
   The reflection $(x, y) \mapsto (y, x)$ preserves both up- and down-triangles and induces the involution $\tau = (0,9,8,7,6,5,4,3,2,1)$ on the 10 boundary vertices.

2. **Exact critical wheeled Martini comparison lattice $\mathcal{M}_W(t, r, s)$.**
   Replacing every up-triangle by a 3-star $Y(s)$ and every down-triangle by the planar 4-vertex, 6-edge wheel graph $W_3(t, r)$ (an outer triangle $\Delta(t)$ together with a central vertex connected to all three corners by edges of probability $r$) yields an inhomogeneous planar independent bond-percolation lattice $\mathcal{M}_W(t, r, s)$ whose 3-terminal unit cell $C = W_3(t, r) + 3\text{ legs}(s)$ tiles the up-triangles of the triangular lattice.
   Let $(d_3, d_2, d_1)$ be the exact $S_3$-symmetric 3-terminal connectivity probabilities of $W_3(t, r)$ (for partitions $123$, $12|3$, and $1|2|3$, with $d_3 + 3d_2 + d_1 = 1$). By Ziff (2006), Scullard (2006), Chayes–Lei (2006), and Bollobás–Riordan (2010), $\mathcal{M}_W(t, r, s)$ is exactly critical when
   $$F(t, r, s) = P_C(123) - P_C(1|2|3) = s^3 d_3 - \bigl[(1-s)^3 + 3s(1-s)^2 + 3s^2(1-s)(d_1 + 2d_2) + s^3 d_1\bigr] = 0.$$
   For $t, r \in (0, 1)$, the Bernstein coefficients of $F(t, r, s)$ in $s$ on $[0, 1]$ satisfy $c_0 = c_1 = -1 < c_2 = -(d_1+2d_2) < c_3 = d_3 - d_1$, certifying strict monotonicity in $s$ on $(0, 1]$ and a unique critical root $s_c(t, r) \in (0, 1)$.
   (The special case $r = 0$ recovers the inhomogeneous Martini lattice $M_1(t, s)$ used in `chelindos-eng-2`; introducing $r > 0$ adds a second shape parameter to the down-triangle cell while remaining pure planar independent bond percolation, enabling a markedly tighter match to the kagome boundary distribution.)

3. **Wierman substitution method via exact quotient Hasse-diagram flow inequality.**
   Every boundary connectivity partition of both $R^{\mathcal{K}}(p)$ and $R^{\mathcal{M}_W}(t, r, s)$ lies in $\mathrm{NC}_{10}$ (16,796 non-crossing partitions), and both distributions are strictly invariant under the order automorphism $\tau$.
   Summing over the 8,524 orbits $\mathcal{O} = \mathrm{NC}_{10} / \langle \tau \rangle$ (with singleton bottom orbit $O_0 = \{\hat{0}\} = \{(0,1,\ldots,9)\}$), a non-negative integer flow $f \ge 0$ on the directed quotient cover edges $(O_1 \lessdot O_2)$ satisfying
   $$\sum_{O' : O \lessdot O'} f_{O, O'} - \sum_{O'' : O'' \lessdot O} f_{O'', O} \ge D \cdot \bigl(P_{\mathrm{lo}}(O) - P_{\mathrm{hi}}(O)\bigr) \qquad (\forall O \ne O_0)$$
   (with $D = 1000000000$) lifts uniformly across each biregular orbit edge set $E(O_1, O_2)$ to a non-negative flow on the full $\mathrm{NC}_{10}$ Hasse diagram, certifying $P_{\mathrm{lo}} \preceq P_{\mathrm{hi}}$ in $\Pi_{10}$.

   - **Lower bound:** $p_{\mathrm{lo}} = 26139/50000$, $t_{\mathrm{lo}} = 2/5$, $r_{\mathrm{lo}} = 62/125$, $s_{\mathrm{lo}} = 403919/500000$ ($F(t_{\mathrm{lo}}, r_{\mathrm{lo}}, s_{\mathrm{lo}}) < 0$, 8830 non-zero flow edges).
   - **Upper bound:** $p_{\mathrm{hi}} = 52611/100000$, $t_{\mathrm{hi}} = 2/5$, $r_{\mathrm{hi}} = 1/2$, $s_{\mathrm{hi}} = 806419/1000000$ ($F(t_{\mathrm{hi}}, r_{\mathrm{hi}}, s_{\mathrm{hi}}) > 0$, 9086 non-zero flow edges).

## Verification

`run.py` uses only the Python 3.12 standard library and performs zero floating-point arithmetic during verification. It verifies the determinant-8 tiling and reflection symmetry, cross-checks the exact $W_3(t, r)$ connectivity probabilities against brute-force enumeration of all $2^6 = 64$ edge states, certifies the Bernstein criticality brackets, recomputes the exact integer-scaled boundary-partition distributions via sequential glued dynamic programming, checks exact reflection symmetry on all 16,796 partitions of $\mathrm{NC}_{10}$, verifies the exact integer flow-conservation inequality across all 8,523 non-bottom orbits, and outputs the exact rational interval JSON.
