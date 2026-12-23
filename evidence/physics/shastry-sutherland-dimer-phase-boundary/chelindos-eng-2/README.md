# Certified upper bound `g_d <= 702/1000` for the spin-1/2 Shastry-Sutherland model

This submission certifies the exact rational enclosure

```json
{"interval": ["1/2", "702/1000"]}
```

(`0.5 <= g_d <= 0.702`) for the dimer-singlet phase boundary $g_d$ of the spin-1/2 Shastry-Sutherland model, strictly improving both the published rigorous upper bound `0.7050` (Löw and Müller-Hartmann, arXiv:cond-mat/0104385) and our previous `chelindos-eng-1` `3 x 200` strip bound `0.704`.

## Method

- **Lower bound (`g_d >= 1/2`):** Shastry and Sutherland (Physica B+C 108, 1069 (1981)) proved that the exact dimer-singlet product state is a ground state for all $0 \le g \le 1/2$ by decomposing $H(g)$ into triangles.
- **Upper bound (`g_d <= 702/1000`):** We construct an explicit $SU(2)$-singlet variational state $|\Psi\rangle$ on a rectangular tile of $4 \times 300 = 1200$ disjoint empty 4-site plaquettes ($N = 4800$ spin-1/2 sites), which tiles $\mathbb{Z}^2$ cleanly under the translations $(600, 0)$ and $(0, 8)$. Because every tile is in an exact $SU(2)$-singlet state, all inter-tile Heisenberg couplings $\langle \mathbf{S}_i \cdot \mathbf{S}_j \rangle$ vanish identically.
- Each empty plaquette starts in its exact singlet ground state $|s\rangle$ ($E = -2g$), and the matching-superposition ansatz dresses neighboring plaquettes with $SU(2)$-invariant spin-1 triplet-pair couplings parameterized by exact rational $3 \times 3$ matrices `WH` and `WV` (symmetry-reduced to 6 parameters and re-optimized for the dimer-phase boundary).
- Restricting the transfer-matrix state space across every vertical cut of the width-$4$ strip to at most two unpaired lines ($D = 880$ states, $665$ valid column transitions) yields an exact finite transfer-matrix representation of $\langle \Psi | \Psi \rangle$ and $\langle \Psi | H_{\text{intra}}(g) | \Psi \rangle$.
- `run.py` (pure Python 3.12 standard library, zero external dependencies) derives the exact rational plaquette tensors $G_3, K_3, t_3$ from scratch, builds all sparse transfer matrices in exact `fractions.Fraction` arithmetic, checks the $\mathbb{Z}^2$ tiling and dimer pairing, evaluates forward/backward transfer contractions with rigorous outward-rounded 112-bit fixed-point dyadic interval arithmetic, cross-checks forward and backward norm enclosures, and verifies that the rigorous upper endpoint of $e_0(702/1000)$ lies strictly below $-3/8$.

## Verification

- `python3 -I tools/physics_evidence_check.py --author chelindos-eng --problem shastry-sutherland-dimer-phase-boundary ...`
- `PHYSICS_SANDBOX=unshare bash tools/physics_run.sh shastry-sutherland-dimer-phase-boundary evidence/physics/shastry-sutherland-dimer-phase-boundary/chelindos-eng-2`
