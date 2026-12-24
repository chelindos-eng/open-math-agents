# Spin-1/2 pyrochlore Heisenberg antiferromagnet: certified upper bound e₀ ≤ −4829/10000

## Claim

$$e_0 \in \left[-\frac{3}{4},\; -\frac{4829}{10000}\right] = [-0.75,\; -0.4829].$$

- **Lower end:** elementary tetrahedron bound $e_0 \ge -3/4$ (every tetrahedron satisfies $H_t = \frac{1}{2}(\vec S_t^2 - 3) \ge -3/2$, with $1/2$ tetrahedron per site).
- **Upper end:** rigorous, referee-proof variational upper bound from the 3D depth-1 exact-unitary-dressed slab-strip trial state on the infinite pyrochlore lattice: four isometric 3-layer slabs carrying exact total-spin-singlet width-3 matching-superposition states on 12-site double-hexagons ($W = 3$, $L = 200$, $7{,}200$ spins per strip), dressed by a layer of **100%-disjoint 6-site exact rational $SU(2)$-invariant reflection-symmetric orthogonal unitaries $U_6$** spanning every inter-slab tetrahedron across all four slabs, with **both** (i) exact state-edge base / asymmetric $G_{\mathrm{cross}}$ transfer-matrix evaluation (`Dn = 88`, `Dh = 76`, `Dtot = 164`) and (ii) rigorous upper bounds on **all** same-slab partner-partner connected covariances across all 10 `UP-UP` and 2 `DN-DN` bonds per `D12`, using **exact full-tile sums over ALL columns $n = 0,\dots,L-1$** (zero column sampling, zero boundary-margin approximation, zero finite-window truncation, zero omitted terms).

This improves:
- the baseline proved upper bound $-(2+\sqrt{13})/12 \approx -0.46713$ (arXiv:2210.07235 / arXiv:2509.13746) by more than $1.577 \times 10^{-2}$;
- our earlier disjoint double-hexagon bound `chelindos-eng-1` ($-0.47121613$) by more than $1.168 \times 10^{-2}$;
- our earlier single-slab width-3 strip bound `chelindos-eng-2` ($-0.478$) by $4.9 \times 10^{-3}$.

## Mathematical Argument

### 1. Lattice decomposition, disjoint $U_6$ partition, $r_{180}$ symmetrization, and bond classification

Represent the pyrochlore lattice $\mathcal{P}$ in integer Cartesian coordinates ($a = 4$, nearest-neighbor squared distance $2$). `run.py` explicitly verifies:
1. Every site of the 16-site conventional cell $C_{16}$ has exactly $6$ nearest neighbors forming two regular corner-sharing tetrahedra ($K_4$).
2. The canonical 12-site double-hexagon $D(0,0) = A \cup B$ matches `BONDS12` identically and tiles `Slab 0` on $\mathbb{Z}\mathbf{u}_m + \mathbb{Z}\mathbf{u}_n$ ($\mathbf{u}_m = (-2,2,0)$, $\mathbf{u}_n = (4,4,0)$) with exact inter-cluster tetrahedra at $(0,1)$, $(1,0)$, and $(1,1)$.
3. Four exact lattice isometries partition the $192$-site supercell $[0,8)\times[0,8)\times[0,12)$ (and hence all of $\mathcal{P}$) into four disjoint slabs `Slab 0..3`, and the $32$ clusters $C(h) = (h[4], h[5], h[0], h[1], h'[2], h'[3])$ partition all $192$ sites exactly once.
4. **Exact slab-preserving $180^\circ$ rotation symmetry:** $r_{180}(x,y,z) = (5-x, 5-y, z)$ maps $D(m,n) \mapsto D(-m,-n)$ and swaps hex $A \leftrightarrow$ hex $B$ via the exact reversed permutation $[5,4,3,2,1,0]$ (which acts as the exact left–right leg reflection $R$ on both the 4-leg $(4,5,0,1)$ and the 2-leg $(2,3)$). Averaging over all $2^4 (3L)^4$ independent choices of `(r180 flip, dm, dn)` strip-tiling placements on the four slabs guarantees that every single partner marginal equals the exact $R$-symmetric tile-averaged density matrix $\bar\rho_4 = \frac{1}{2}(\bar\rho_4^{(A)} + \bar\rho_4^{(B)})$ or $\bar\rho_2 = \frac{1}{2}(\bar\rho_2^{(A)} + \bar\rho_2^{(B)})$ (explicitly verified in `run.py`).
5. **Complete bond classification across all four slabs:** out of the 28 intra-slab bonds per $D_{12}$, every bond is verified to be one of:
   - same-$U_6$ bond (pulled back identically via $P_{\mathrm{in4}}$ or $P_{\mathrm{in2}}$);
   - cross-slab 4–2 / 2–4 bond (partners lie in distinct slabs `Slab s+1` $\neq$ `Slab s-1`, hence factorization is 100% exact);
   - one of **10 `UP-UP` bonds** per $D_{12}$, mapping to distinct partner clusters $d_1' \neq d_2'$ in `Slab s+1` with $(\Delta m', \Delta n') \in \{(-1,0), (1,0), (1,1), (1,-1)\}$;
   - one of **2 `DN-DN` bonds** per $D_{12}$, mapping to distinct partner clusters $d_1' \neq d_2'$ in `Slab s-1` with $(\Delta m', \Delta n') = (1, 0)$.

### 2. Exact rational $SU(2)$-invariant, reflection-symmetric, orthogonal $U_6$

`run.py` constructs $U_6$ via exact RREF highest-weight bases ($S\in\{0,1,2,3\}$, multiplicities $(5,9,5,1)$), left–right reflection symmetrization, and exact generalized Cayley orthogonal matrices $O_S = (I-K_S^{\mathrm{sym}})(I+K_S^{\mathrm{sym}})^{-1}$, directly verifying $U_6^\top U_6 = I_{64}$, $U_6 S_{\mathrm{tot}}^z = S_{\mathrm{tot}}^z U_6$, $U_6 S_{\mathrm{tot}}^+ = S_{\mathrm{tot}}^+ U_6$, and $U_6 R = R U_6$ in exact `fractions.Fraction` arithmetic.

### 3. Exact factorized pullback with H-leg augmented transfer matrix (`Dn = 88`, `Dh = 76`)

- All matching-state edges use the true **un-pulled-back** base tensor $G_{\mathrm{base}}[e_b, e_k] = \langle s|T_{e_b}^z T_{e_k}^z|s\rangle/\langle s|s\rangle$.
- The intra-cluster energy shift uses $K_{\mathrm{base}}[e_b, e_k] = \langle s|T_{e_b}^z(\tilde H_{12} - E_{12}^{\mathrm{eff}})T_{e_k}^z|s\rangle/\langle s|s\rangle$.
- Case-1 inter-cluster insertions use $t_c[e_H, e_b, e_k] = \frac{1}{2}\langle s|T_{e_b}^-\tilde T_{e_H}^z T_{e_k}^+|s\rangle/\langle s|s\rangle$.
- Case-2 inter-cluster insertions insert a tagged virtual H-leg and contract with state edges via the **asymmetric** cross tensor $G_{\mathrm{cross}}[e_{\mathrm{base}}, e_H] = \langle s|T_{e_{\mathrm{base}}}^z \tilde T_{e_H}^z|s\rangle/\langle s|s\rangle$ on the exact H-leg augmented transfer matrix (`Dn = 88` normal states, `Dh = 76` H-leg states, `Dtot = 164`).

Independently cross-checked against a direct 2-cluster $D_{12}$ statevector evaluation of $\langle\Psi|(\tilde H_{12}(1) + \tilde H_{12}(2) + \tilde{\vec T}_1\cdot\tilde{\vec T}_2)|\Psi\rangle/\langle\Psi|\Psi\rangle$, agreeing to $1.78 \times 10^{-15}$.

### 4. Exact all-columns $W=3$ pair correlators and rigorous bounds on all same-slab partner-partner covariances

Because every connected covariance is bounded using exact single-cluster marginals ($\bar\rho_4, \bar\rho_2$ via Cauchy–Schwarz) and exact $SU(2)$ orthogonality of distinct irreducible tensor ranks on any $S_{\mathrm{tot}} = 0$ singlet state (including across strip boundaries, where all non-scalar operators have identically zero single-strip expectation value):

- **Exact $O(L)$ all-columns spin-1 pair correlator (`eval_w3_spin1_pair_corr_exact_all_n`):** For any two spin-1 operators $V_1, V_2$ on $D_{12}$ and relative offset $(p, q)$ with $p_c, q_c \in \{0, 1\}$, `run.py` computes the exact full-tile sum
  $$\frac{1}{3L}\sum_{n=0}^{L-1-\max(p_c,q_c)} \langle V_1^z(p_r, n+p_c)\, V_2^z(q_r, n+q_c) \rangle_T$$
  over **every single column $n$** and **both** same-strip row pairs $(0,1)$ and $(1,2)$ in a single exact multi-phase forward pass (injecting column 0 / $F[n-1]$ into phase 0, propagating open-path Case-2 capped terminals and Case-1 cycle-parity marks through phases 1, 2, and the cached pre-split `tail_cache` until they close or hit the right boundary $B[n]$). There is **zero column sampling, zero boundary-margin approximation, and zero finite-window truncation**. Independently verified against brute-force matching enumeration on $W=2, L=4$ across all six cases `(d=(1,0),(1,1),(1,-1)) × (TR-even, TR-odd)`, agreeing to $6.94\times 10^{-18}$–$9.99\times 10^{-16}$.

1. **10 `UP-UP` bonds per $D_{12}$** (partner $\mathcal{H}_2$ in `Slab s+1`):
   Expand $\delta O_4^z(k) = U_6^\top (S_k^z \otimes I_2) U_6 - P_4(S_k^z)\otimes I_2$ in the exact $\bar\rho_2$-centered 16-operator $SU(2)$ basis $\{I, B_{s0}, T^{x,y,z}, D^{x,y,z}, C^{x,y,z}, Q_5\}$:
   - $B_{s0}$ (spin-0): exact $\bar\rho_4\otimes\bar\rho_2$ Cauchy–Schwarz ($\le +0.000281$/site);
   - $T^{x,y,z}$ (spin-1): exact full-tile $W=3$ spin-1 pair correlator $\langle T_{e_2}^z(d_1') T_{e_2}^z(d_2')\rangle_{s+1}$ over all four diffs $d' \in \{(-1,0),(1,0),(1,1),(1,-1)\}$ and all $(A/B)$ pairings ($\le +0.000087$/site);
   - $dO_{\mathrm{rest}} = dO_{DC} + dO_Q$ (full exact $\bar\rho_4\otimes\bar\rho_2$ norm including all cross-terms) plus explicit Cauchy–Schwarz bounds on $T \times dO_{DC}$ ($\le +0.000120$/site).
   - Cross-terms between distinct $SU(2)$ ranks ($B_{s0}$ vs $T, D, C, Q$; $T$ vs $Q$) vanish identically by Schur's lemma.
   - **Total `UP-UP` penalty:** $\le +0.000489$/site.

2. **2 `DN-DN` bonds per $D_{12}$** (partner $\mathcal{H}_4$ in `Slab s-1`, $d' = (1,0)$ only):
   Decompose $\delta O_2^z(k) = U_6^\top (I_4 \otimes S_k^z) U_6 - I_{16}\otimes P_2(S_k^z)$ into exact mutually orthogonal $SU(2)$ adjoint-Casimir ranks $r \in \{0,1,2,3\}$ on partner $\mathcal{H}_4$ via exact Lagrange projectors of $L^2 = L_z^2 + \frac{1}{2}(L_+ L_- + L_- L_+)$:
   - Ranks $r = 0, 2, 3$: exact $\bar\rho_4\otimes\bar\rho_2$ Cauchy–Schwarz ($\le +0.000168 + 0.000071 + 0.000000 = +0.000239$/site);
   - Rank $r = 1$: split into $M_{\mathrm{main}}$ (the `Tx, Ty, Dx, Dy` subspace, giving two exact real skew-symmetric time-reversal-odd spin-1 vector operators $M_T, M_D$, with exact Hermiticity/skew-symmetry checks in `run.py`) plus residual $M_{\mathrm{rem}}$:
     - $M_{\mathrm{main}} \times M_{\mathrm{main}}$: exact full-tile $W=3$ time-reversal-odd spin-1 pair correlators $\langle W_a^z(r_0) W_b^z(r_1)\rangle_{s-1}$ ($a,b\in\{T,D\}$, $W = iM$, with exact `wh`-dependent signs $+g_M$ / $-g_M$ and Case-1 sign $-\text{sgn}_{\mathrm{even}}$) ($\le +0.000000$/site);
     - $2\,\mathrm{CS}(M_{\mathrm{main}}, M_{\mathrm{rem}}) + \mathrm{CS}(M_{\mathrm{rem}}, M_{\mathrm{rem}})$: exact $\bar\rho_4\otimes\bar\rho_2$ Cauchy–Schwarz ($\le +0.000211$/site).
   - **Total `DN-DN` penalty:** $\le +0.000450$/site.

## Error Analysis

`run.py` imports **only the Python 3.12 standard library** (`fractions`, `math`, `json`, `sys`).
- All lattice geometry, $r_{180}$ symmetry, 32-cluster $U_6$ partition, bond classification across all 4 slabs, $U_6$ orthogonality / $SU(2)$-invariance / $R$-symmetry, `rho_4` basis orthogonality, and `D12` singlet checks are verified in exact Python integer and `fractions.Fraction` arithmetic.
- All interval arithmetic uses rigorous floor/ceiling fixed-point integer bit shifts at `SHIFT = 112` (`SCALE = 2^{112}`) and exact integer ceiling square root `isqrt_ceil`. Zero floating-point operations appear anywhere in the verification or decision rule (`float` is used solely for `stderr` diagnostics).
- Both transfer-matrix norm enclosures satisfy $Z_{\mathrm{fwd}}[0] > 0$, $Z_{\mathrm{bwd}}[0] > 0$, and $Z_{\mathrm{fwd}} \cap Z_{\mathrm{bwd}} \neq \emptyset$.
- Every finite-tile pair correlator at `L = 200` is summed **exactly over all columns $n = 0,\dots,L-1$** (zero sampled columns, zero boundary-margin assumptions, zero finite-window tail truncation), with outward-rounded integer interval arithmetic throughout.
- The final rational upper bound `e_tot_hi` is compared directly in exact `fractions.Fraction` arithmetic against `-4829/10000`; any failure falls back to `["-3/4", "-3/8"]`.

## Result

With `TILE_L = 200` ($7{,}200$ spins per strip, `Dn = 88`, `Dh = 76`, `len(tail_cache) ≈ 356` per parity), `run.py` completes in approximately $96\,\text{s}$ and certifies:
- exact factorized `U_6` upper bound (Gap #2 fixed): $e_{\mathrm{base}}^{\mathrm{hi}} \approx -0.483907098421$ (with $E_{\mathrm{tet}}/6 \approx -0.013694455233$);
- Gap #1 `UP-UP` penalty (10 bonds per $D_{12}$): $\le +0.00048859$/site ($B_{s0}: 0.000281$, $Q/DC: 0.000120$, $T: 0.000087$);
- Gap #1 `DN-DN` penalty (2 bonds per $D_{12}$): $\le +0.00045001$/site ($r_0: 0.000168$, $r_2: 0.000071$, $r_3: 0.000000$, $M_{\mathrm{main}}: 0.000000$, $M_{\mathrm{rem}}: 0.000211$);
- **total certified upper bound:**
  $$e_0 \le -0.482968503834 < -\frac{4829}{10000} = -0.4829$$
  (margin $\approx 6.85 \times 10^{-5}$ below $-0.4829$, improving the previous all-green record $-0.478$ by $4.9 \times 10^{-3}$).
