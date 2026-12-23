# Bond percolation threshold of the kagome lattice — certified two-sided bound

This contribution certifies the rigorous two-sided enclosure

$$\frac{1483}{2838} \le p_c^{\mathrm{bond}}(\mathcal{K}) \le \frac{6688}{12703}$$

(numerically $0.5225510923\ldots \le p_c^{\mathrm{bond}}(\mathcal{K}) \le 0.5264898055\ldots$), strictly tightening both endpoints of Wierman (2017) ($0.522551 < p_c < 0.526490$).

## Comparison theorem

1. **Edge-disjoint 2-hexagon tiling of $\mathcal{K}$.**
   In triangular basis coordinates $(e_1, e_2)$ with $e_1 = (1, 0)$ and $e_2 = (1/2, \sqrt{3}/2)$, the kagome triangles are
   - $u(i, j) = \{(2i, 2j), (2i+1, 2j), (2i, 2j+1)\}$ (up-triangles),
   - $d(i, j) = \{(2i+1, 2j), (2i+2, 2j), (2i+2, 2j-1)\}$ (down-triangles).

   The 10-triangle (2-hexagon) cluster $R = H(0,0) \cup H(1,0)$ comprises 5 up-triangles and 5 down-triangles, 11 interior vertices (each belonging to two triangles of $R$), and 8 outer boundary vertices (each belonging to one triangle of $R$) forming a strictly convex octagon in counter-clockwise order:
   `[(0,0), (2,-1), (4,-1), (5,0), (4,2), (2,3), (0,3), (-1,2)]`.
   Translating $R$ by the determinant-5 sublattice $\Lambda = \mathbb{Z}(2,1) + \mathbb{Z}(-3,1)$ partitions both the up-triangles and the down-triangles of $\mathcal{K}$ into exact edge-disjoint copies of $R$ (verified by checking that $i - 2j$ runs over all 5 residues mod 5 for both sets).

2. **Exact critical reference lattice $M_1(t, s)$.**
   Replacing every up-triangle by a 3-star $Y(s)$ (edge probability $s$) and leaving every down-triangle as $\Delta(t)$ (edge probability $t$) produces the inhomogeneous Martini lattice $M_1(t, s)$, equivalently a triangular lattice of 3-terminal cells $G_3 = \Delta(t) + 3\text{ legs }(s)$.
   By the exact star-triangle / self-duality criticality theorem (Scullard 2006; Ziff 2006; Bollobás–Riordan 2006; Wierman–Yu–Huang 2015), $M_1(t, s)$ is critical when
   $$F(t, s) = P_{G_3}(123) - P_{G_3}(1|2|3) = s^3(3t^2 - 2t^3) - \bigl[(1-s)^3 + 3s(1-s)^2 + 3s^2(1-s)(1-t)(1-t^2) + s^3(1-t)^3\bigr] = 0.$$
   For $t \in (0, 1)$, the Bernstein coefficients of $F(t, s)$ in $s$ on $[0, 1]$ satisfy $c_0 = c_1 = -1 < c_2 < c_3$ whenever $c_3 > c_2$, certifying that $F(t, \cdot)$ is strictly increasing on $(0, 1]$ with a unique critical root $s_c(t) \in (0, 1)$.
   (In particular, $t = s = 1/\sqrt{2}$ gives the exact isotropic Martini threshold, $t = 1$ recovers honeycomb $s_c = 1 - 2\sin(\pi/18)$, and $s = 1$ recovers triangular $t_c = 2\sin(\pi/18)$.)

3. **Wierman substitution method via exact Hasse-diagram flow.**
   Since $R$ is planar with all 8 boundary vertices on the outer face, every boundary connectivity partition of both $R^{\mathcal{K}}(p)$ and $R^{M_1}(t, s)$ belongs to the lattice $\mathrm{NC}_8$ of 1430 non-crossing partitions of $\{0,\ldots,7\}$.
   For two probability distributions $P_{\mathrm{lo}}, P_{\mathrm{hi}}$ supported on $\mathrm{NC}_8$, a non-negative flow $f \ge 0$ on the directed cover edges $(\pi \lessdot \sigma)$ of the Hasse diagram of $\mathrm{NC}_8$ satisfying flow conservation
   $$\sum_{\sigma : \pi \lessdot \sigma} f_{\pi,\sigma} - \sum_{\rho : \rho \lessdot \pi} f_{\rho,\pi} = P_{\mathrm{lo}}(\pi) - P_{\mathrm{hi}}(\pi) \qquad (\forall \pi \in \mathrm{NC}_8)$$
   certifies stochastic dominance $P_{\mathrm{lo}} \preceq P_{\mathrm{hi}}$ in $\Pi_8$ (all 4140 partitions): for any up-set $U \subseteq \Pi_8$, the intersection $U' = U \cap \mathrm{NC}_8$ is an up-set of $\mathrm{NC}_8$, so summing conservation over $\pi \in U'$ cancels internal edges and leaves only negative incoming cut terms, giving $\sum_{\pi \in U} P_{\mathrm{lo}}(\pi) \le \sum_{\pi \in U} P_{\mathrm{hi}}(\pi)$.

   Combined with monotonicity of $M_1(t, s)$ in $s$:
   - **Lower bound:** $p_{\mathrm{lo}} = 1483/2838$, $t_{\mathrm{lo}} = 65/124$, $s_{\mathrm{lo}} = 922/1141$. Checking $F(t_{\mathrm{lo}}, s_{\mathrm{lo}}) < 0$ proves $s_{\mathrm{lo}} < s_c(t_{\mathrm{lo}})$, and the exact integer flow certifies $P_{R^{\mathcal{K}}}(p_{\mathrm{lo}}) \preceq P_{R^{M_1}}(t_{\mathrm{lo}}, s_{\mathrm{lo}}) \preceq P_{R^{M_1}}(t_{\mathrm{lo}}, s_c(t_{\mathrm{lo}}))$, hence $p_c^{\mathrm{bond}}(\mathcal{K}) \ge 1483/2838$.
   - **Upper bound:** $p_{\mathrm{hi}} = 6688/12703$, $t_{\mathrm{hi}} = 211/400$, $s_{\mathrm{hi}} = 4027881/5000000$. Checking $F(t_{\mathrm{hi}}, s_{\mathrm{hi}}) > 0$ proves $s_c(t_{\mathrm{hi}}) < s_{\mathrm{hi}}$, and the exact integer flow certifies $P_{R^{M_1}}(t_{\mathrm{hi}}, s_c(t_{\mathrm{hi}})) \preceq P_{R^{M_1}}(t_{\mathrm{hi}}, s_{\mathrm{hi}}) \preceq P_{R^{\mathcal{K}}}(p_{\mathrm{hi}})$, hence $p_c^{\mathrm{bond}}(\mathcal{K}) \le 6688/12703$.

## Verification

`run.py` uses only the Python 3.12 standard library and performs zero floating-point arithmetic during verification. It recomputes the exact rational boundary-partition vectors via glued dynamic programming over `fractions.Fraction`, verifies exact integer flow conservation on the Hasse diagram of $\mathrm{NC}_8$ after multiplying by the exact common denominator $Q = \mathrm{lcm}(\mathrm{den}(P_{\mathrm{lo}}), \mathrm{den}(P_{\mathrm{hi}}))$, and outputs the exact rational interval JSON.
