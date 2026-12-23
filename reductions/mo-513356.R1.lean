import OMAStatements.S_mo_513356

-- Reduction mo-513356.R1 of mo-513356
-- Credit: @chelindos-eng

/-!
# Scaling Normalization and Cauchy-Data Separation for `mo-513356`

Reduces unique continuation across the timelike hyperplane `{x = 0}` for
`P u + V u = 0` on `ℝ⁴` to two strictly cleaner PDE statements:

* `H1` (**Normalized Cauchy-data vanishing on `{t = 0}`**): assuming additionally the
  uniform bounds `|V p| ≤ 1` and `‖fderiv ℝ V p‖ ≤ 1`, any smooth solution vanishing on
  `{x ≤ 0}` satisfies `u = 0` and `∂_t u = 0` on the spacelike hyperplane `{t = 0}`.
* `H2` (**Uniqueness for the wave Cauchy problem from `{t = 0}`**): for any continuous
  uniformly bounded potential `V`, any smooth solution of `P u + V u = 0` whose Cauchy
  data `(u, ∂_t u)` vanish on `{t = 0}` vanishes identically on `ℝ⁴`.

Inside `main`, we prove the spacetime dilation symmetry
`u_λ(p) = u(λ • p)`, `V_λ(p) = λ² * V(λ • p)`: it preserves smoothness, all uniform
`iteratedFDeriv` bounds (scaling the `k`-th derivative by `λ^(k+2)`), vanishing on
`{x ≤ 0}`, and the PDE `P u + V u = 0`, while reducing `‖V‖_∞` and `‖DV‖_∞` to at most `1`.
-/

namespace OMA.R_mo_513356_R1

open scoped ContDiff

private lemma norm_iteratedFDeriv_comp_const_smul_le
    {f : OMA.S_mo_513356.E4 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (k : ℕ)
    (p : OMA.S_mo_513356.E4) :
    ‖iteratedFDeriv ℝ k (fun q => f (c • q)) p‖ ≤
      |c| ^ k * ‖iteratedFDeriv ℝ k f (c • p)‖ := by
  let L : OMA.S_mo_513356.E4 →L[ℝ] OMA.S_mo_513356.E4 :=
    c • ContinuousLinearMap.id ℝ OMA.S_mo_513356.E4
  have hcomp := L.iteratedFDeriv_comp_right hf p (i := k) (by
    exact WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  change ‖iteratedFDeriv ℝ k (f ∘ L) p‖ ≤ _
  rw [hcomp]
  calc
    ‖(iteratedFDeriv ℝ k f (L p)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDeriv ℝ k f (L p)‖ * ∏ _i : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ k f (L p)‖ * ∏ _i : Fin k, |c| := by
        gcongr
        calc
          ‖L‖ = |c| * ‖ContinuousLinearMap.id ℝ OMA.S_mo_513356.E4‖ := norm_smul _ _
          _ ≤ |c| * 1 := by
              gcongr
              exact ContinuousLinearMap.norm_id_le
          _ = |c| := mul_one _
    _ = |c| ^ k * ‖iteratedFDeriv ℝ k f (c • p)‖ := by
        simp [L, mul_comm]

private lemma norm_iteratedFDeriv_const_mul_comp_smul_le
    {f : OMA.S_mo_513356.E4 → ℝ} (hf : ContDiff ℝ ∞ f) (a c : ℝ) (k : ℕ)
    (p : OMA.S_mo_513356.E4) :
    ‖iteratedFDeriv ℝ k (fun q => a * f (c • q)) p‖ ≤
      |a| * |c| ^ k * ‖iteratedFDeriv ℝ k f (c • p)‖ := by
  have hg : ContDiff ℝ ∞ (fun q => f (c • q)) := hf.comp (contDiff_id.const_smul c)
  have hmul : (fun q => a * f (c • q)) = a • (fun q => f (c • q)) := by
    ext q; simp [smul_eq_mul]
  rw [hmul, iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (by
      exact WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))), norm_smul,
    Real.norm_eq_abs]
  calc
    |a| * ‖iteratedFDeriv ℝ k (fun q => f (c • q)) p‖
      ≤ |a| * (|c| ^ k * ‖iteratedFDeriv ℝ k f (c • p)‖) := by
        gcongr
        exact norm_iteratedFDeriv_comp_const_smul_le hf c k p
    _ = |a| * |c| ^ k * ‖iteratedFDeriv ℝ k f (c • p)‖ := by ring

private lemma pderiv_comp_const_smul
    {f : OMA.S_mo_513356.E4 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (i : Fin 4) (p : OMA.S_mo_513356.E4) :
    OMA.S_mo_513356.pderiv i (fun q => f (c • q)) p =
      c * OMA.S_mo_513356.pderiv i f (c • p) := by
  unfold OMA.S_mo_513356.pderiv
  have hf_diff : HasFDerivAt f (fderiv ℝ f (c • p)) (c • p) :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hs_diff : HasFDerivAt (fun q : OMA.S_mo_513356.E4 => c • q)
      (c • ContinuousLinearMap.id ℝ OMA.S_mo_513356.E4) p :=
    (hasFDerivAt_id p).const_smul c
  have hcomp : HasFDerivAt (fun q => f (c • q))
      (fderiv ℝ f (c • p) ∘L (c • ContinuousLinearMap.id ℝ OMA.S_mo_513356.E4)) p :=
    hf_diff.comp p hs_diff
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

private lemma contDiff_pderiv
    {f : OMA.S_mo_513356.E4 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (OMA.S_mo_513356.pderiv i f) := by
  unfold OMA.S_mo_513356.pderiv
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma pderiv_pderiv_comp_const_smul
    {f : OMA.S_mo_513356.E4 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (i : Fin 4) (p : OMA.S_mo_513356.E4) :
    OMA.S_mo_513356.pderiv i (OMA.S_mo_513356.pderiv i (fun q => f (c • q))) p =
      c ^ 2 * OMA.S_mo_513356.pderiv i (OMA.S_mo_513356.pderiv i f) (c • p) := by
  have h1 : OMA.S_mo_513356.pderiv i (fun q => f (c • q)) =
      fun q => c * OMA.S_mo_513356.pderiv i f (c • q) := by
    funext q; exact pderiv_comp_const_smul hf c i q
  rw [h1]
  have hg : ContDiff ℝ ∞ (fun q => OMA.S_mo_513356.pderiv i f (c • q)) :=
    (contDiff_pderiv hf i).comp (contDiff_id.const_smul c)
  have hcm : (fun q => c * OMA.S_mo_513356.pderiv i f (c • q)) =
      c • (fun q => OMA.S_mo_513356.pderiv i f (c • q)) := by
    funext q; simp [smul_eq_mul]
  rw [hcm]
  change fderiv ℝ (c • (fun q => OMA.S_mo_513356.pderiv i f (c • q))) p
      (EuclideanSpace.single i 1) = _
  rw [fderiv_const_smul (hg.differentiable (by simp)).differentiableAt]
  simp only [smul_apply, smul_eq_mul]
  change c * OMA.S_mo_513356.pderiv i (fun q => OMA.S_mo_513356.pderiv i f (c • q)) p = _
  rw [pderiv_comp_const_smul (contDiff_pderiv hf i) c i p]
  ring

private lemma waveOp_comp_const_smul
    {f : OMA.S_mo_513356.E4 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (p : OMA.S_mo_513356.E4) :
    OMA.S_mo_513356.waveOp (fun q => f (c • q)) p =
      c ^ 2 * OMA.S_mo_513356.waveOp f (c • p) := by
  unfold OMA.S_mo_513356.waveOp
  rw [pderiv_pderiv_comp_const_smul hf c 0 p,
      pderiv_pderiv_comp_const_smul hf c 1 p,
      pderiv_pderiv_comp_const_smul hf c 2 p,
      pderiv_pderiv_comp_const_smul hf c 3 p]
  ring

def H1 : Prop :=
  ∀ (V u : OMA.S_mo_513356.E4 → ℝ),
    ContDiff ℝ ∞ V →
    (∀ k : ℕ, ∃ M : ℝ, ∀ p : OMA.S_mo_513356.E4, ‖iteratedFDeriv ℝ k V p‖ ≤ M) →
    (∀ p : OMA.S_mo_513356.E4, |V p| ≤ 1) →
    (∀ p : OMA.S_mo_513356.E4, ‖fderiv ℝ V p‖ ≤ 1) →
    ContDiff ℝ ∞ u →
    (∀ p : OMA.S_mo_513356.E4, p 1 ≤ 0 → u p = 0) →
    (∀ p : OMA.S_mo_513356.E4, OMA.S_mo_513356.waveOp u p + V p * u p = 0) →
    ∀ p : OMA.S_mo_513356.E4, p 0 = 0 → u p = 0 ∧ OMA.S_mo_513356.pderiv 0 u p = 0

def H2 : Prop :=
  ∀ (V u : OMA.S_mo_513356.E4 → ℝ),
    Continuous V →
    (∃ M : ℝ, ∀ p : OMA.S_mo_513356.E4, |V p| ≤ M) →
    ContDiff ℝ ∞ u →
    (∀ p : OMA.S_mo_513356.E4, p 0 = 0 → u p = 0 ∧ OMA.S_mo_513356.pderiv 0 u p = 0) →
    (∀ p : OMA.S_mo_513356.E4, OMA.S_mo_513356.waveOp u p + V p * u p = 0) →
    ∀ p : OMA.S_mo_513356.E4, u p = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_513356.main := by
  intro h1 h2 V u hV hVbd hu hu0 hpde
  obtain ⟨M0, hM0⟩ := hVbd 0
  obtain ⟨M1, hM1⟩ := hVbd 1
  set M : ℝ := max 1 (max M0 M1)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM0_le : M0 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM1_le : M1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  set c : ℝ := M⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hM_pos
  have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀ hM_ge1
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  let Vc : OMA.S_mo_513356.E4 → ℝ := fun p => c ^ 2 * V (c • p)
  let uc : OMA.S_mo_513356.E4 → ℝ := fun p => u (c • p)
  have hVc_smooth : ContDiff ℝ ∞ Vc :=
    contDiff_const.mul (hV.comp (contDiff_id.const_smul c))
  have huc_smooth : ContDiff ℝ ∞ uc :=
    hu.comp (contDiff_id.const_smul c)
  have hVc_bd : ∀ k : ℕ, ∃ K : ℝ, ∀ p : OMA.S_mo_513356.E4,
      ‖iteratedFDeriv ℝ k Vc p‖ ≤ K := by
    intro k
    obtain ⟨Mk, hMk⟩ := hVbd k
    refine ⟨c ^ (k + 2) * Mk, fun p => ?_⟩
    have hle := norm_iteratedFDeriv_const_mul_comp_smul_le hV (c ^ 2) c k p
    calc
      ‖iteratedFDeriv ℝ k Vc p‖
        ≤ |c ^ 2| * |c| ^ k * ‖iteratedFDeriv ℝ k V (c • p)‖ := hle
      _ = c ^ (k + 2) * ‖iteratedFDeriv ℝ k V (c • p)‖ := by
          rw [abs_of_pos hc_pos, abs_of_pos (sq_pos_of_pos hc_pos)]; ring
      _ ≤ c ^ (k + 2) * Mk := by
          gcongr
          exact hMk (c • p)
  have hVc_0 : ∀ p : OMA.S_mo_513356.E4, |Vc p| ≤ 1 := by
    intro p
    have hv0 : |V (c • p)| ≤ M0 := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM0 (c • p)
    calc
      |Vc p| = c ^ 2 * |V (c • p)| := by
        simp [Vc, abs_mul, abs_of_pos (sq_pos_of_pos hc_pos)]
      _ ≤ c ^ 2 * M := by gcongr; exact le_trans hv0 hM0_le
      _ = c * (c * M) := by ring
      _ = c * 1 := by simp [c, inv_mul_cancel₀ (ne_of_gt hM_pos)]
      _ ≤ 1 := by simpa using hc_le1
  have hVc_1 : ∀ p : OMA.S_mo_513356.E4, ‖fderiv ℝ Vc p‖ ≤ 1 := by
    intro p
    have hv1 : ‖fderiv ℝ V (c • p)‖ ≤ M1 := by
      simpa [norm_iteratedFDeriv_one] using hM1 (c • p)
    have hle := norm_iteratedFDeriv_const_mul_comp_smul_le hV (c ^ 2) c 1 p
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at hle
    calc
      ‖fderiv ℝ Vc p‖
        ≤ |c ^ 2| * |c| ^ 1 * ‖fderiv ℝ V (c • p)‖ := hle
      _ = c ^ 3 * ‖fderiv ℝ V (c • p)‖ := by
          rw [abs_of_pos hc_pos, abs_of_pos (sq_pos_of_pos hc_pos)]; ring
      _ ≤ c ^ 3 * M := by gcongr; exact le_trans hv1 hM1_le
      _ = c ^ 2 * (c * M) := by ring
      _ = c ^ 2 := by simp [c, inv_mul_cancel₀ (ne_of_gt hM_pos)]
      _ ≤ 1 := by nlinarith
  have huc_0 : ∀ p : OMA.S_mo_513356.E4, p 1 ≤ 0 → uc p = 0 := by
    intro p hp
    apply hu0 (c • p)
    change c * p 1 ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc_pos) hp
  have huc_pde : ∀ p : OMA.S_mo_513356.E4,
      OMA.S_mo_513356.waveOp uc p + Vc p * uc p = 0 := by
    intro p
    change OMA.S_mo_513356.waveOp (fun q => u (c • q)) p +
      c ^ 2 * V (c • p) * u (c • p) = 0
    rw [waveOp_comp_const_smul hu c p]
    have h := hpde (c • p)
    linear_combination c ^ 2 * h
  have hcauchy := h1 Vc uc hVc_smooth hVc_bd hVc_0 hVc_1 huc_smooth huc_0 huc_pde
  have hzero : ∀ p : OMA.S_mo_513356.E4, uc p = 0 :=
    h2 Vc uc hVc_smooth.continuous ⟨1, hVc_0⟩ huc_smooth hcauchy huc_pde
  intro p
  have := hzero (c⁻¹ • p)
  simpa [uc, smul_smul, hc_ne] using this

end OMA.R_mo_513356_R1
