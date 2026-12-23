import OMAStatements.S_mo_510794

/-!
# Reflection symmetry reduction for the CMC Plateau multiplicity problem

For any affine plane `P = {x ∈ ℝ³ | ⟪x, n⟫ = c}` (with `‖n‖ = 1`), orthogonal reflection across `P`
is a smooth orientation-reversing Euclidean isometry. We prove inside `main`:

1. Orthogonal reflection `R` preserves smoothness, immersions, and the unsigned mean curvature
   `absMeanCurv` everywhere on `D²` (it preserves the first fundamental form and negates the
   second fundamental form).
2. No smooth immersed disk `u₁ : D² → ℝ³` with `absMeanCurv u₁ = H > 0` can lie entirely inside
   an affine plane `P` (since its normal at `0 ∈ D²` is collinear with `n`, forcing `L = M = N = 0`).
3. Consequently, whenever `γ` lies in an affine plane `P` and `u₁(D²)` is not globally invariant
   under reflection across `P`, the reflected disk `u₂ = R ∘ u₁` is a second geometrically distinct
   immersed CMC-`H` disk with the same boundary `Set.range γ`.

This reduces `OMA.S_mo_510794.main` to non-planar boundary curves (`H1`) and the remaining
degenerate case of a planar boundary spanned by a strictly non-planar, reflection-symmetric
immersed CMC-`H` disk (`H2`).
-/

namespace OMA.R_mo_510794_R1

open scoped ContDiff RealInnerProductSpace
open OMA.S_mo_510794

private noncomputable def reflCLM (n : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (2 : ℝ) • (innerSL ℝ n).smulRight n

private lemma reflCLM_apply (n v : E3) :
    reflCLM n v = v - (2 * ⟪v, n⟫) • n := by
  simp only [reflCLM, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_comm n v, smul_smul]

private lemma inner_eq_sum3 (a b : E3) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

private lemma norm_sq_eq_one_iff {n : E3} (hn : ‖n‖ = 1) :
    n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
  have h : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [inner_eq_sum3] at h
  linarith

private lemma reflCLM_invol {n : E3} (hn : ‖n‖ = 1) (v : E3) :
    reflCLM n (reflCLM n v) = v := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  simp only [reflCLM_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hnn]
  module

private lemma reflCLM_injective {n : E3} (hn : ‖n‖ = 1) :
    Function.Injective (reflCLM n) :=
  (Function.LeftInverse.injective (reflCLM_invol hn))

private lemma inner_reflCLM {n : E3} (hn : ‖n‖ = 1) (a b : E3) :
    ⟪reflCLM n a, reflCLM n b⟫ = ⟪a, b⟫ := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  simp only [reflCLM_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hnn]
  have hsym : ⟪n, b⟫ = ⟪b, n⟫ := real_inner_comm b n
  rw [hsym]
  ring

private lemma cross3_apply_0 (a b : E3) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
private lemma cross3_apply_1 (a b : E3) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
private lemma cross3_apply_2 (a b : E3) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

private lemma cross3_reflCLM {n : E3} (hn : ‖n‖ = 1) (a b : E3) :
    cross3 (reflCLM n a) (reflCLM n b) = - reflCLM n (cross3 a b) := by
  have hn1 := norm_sq_eq_one_iff hn
  ext i
  fin_cases i
  · change cross3 (reflCLM n a) (reflCLM n b) 0 = (- reflCLM n (cross3 a b)) 0
    simp only [cross3_apply_0, PiLp.neg_apply, reflCLM_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, inner_eq_sum3, cross3_apply_1, cross3_apply_2]
    linear_combination (-2 * (a 1 * b 2 - a 2 * b 1)) * hn1
  · change cross3 (reflCLM n a) (reflCLM n b) 1 = (- reflCLM n (cross3 a b)) 1
    simp only [cross3_apply_1, PiLp.neg_apply, reflCLM_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, inner_eq_sum3, cross3_apply_0, cross3_apply_2]
    linear_combination (-2 * (a 2 * b 0 - a 0 * b 2)) * hn1
  · change cross3 (reflCLM n a) (reflCLM n b) 2 = (- reflCLM n (cross3 a b)) 2
    simp only [cross3_apply_2, PiLp.neg_apply, reflCLM_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, inner_eq_sum3, cross3_apply_0, cross3_apply_1]
    linear_combination (-2 * (a 0 * b 1 - a 1 * b 0)) * hn1

private lemma cross3_eq_smul_of_ortho {n a b : E3} (hn : ‖n‖ = 1)
    (ha : ⟪a, n⟫ = 0) (hb : ⟪b, n⟫ = 0) :
    cross3 a b = ⟪cross3 a b, n⟫ • n := by
  have hn1 := norm_sq_eq_one_iff hn
  rw [inner_eq_sum3] at ha hb
  ext i
  fin_cases i
  · change cross3 a b 0 = (⟪cross3 a b, n⟫ • n) 0
    simp only [PiLp.smul_apply, smul_eq_mul, inner_eq_sum3,
      cross3_apply_0, cross3_apply_1, cross3_apply_2]
    linear_combination -(a 1 * b 2 - a 2 * b 1) * hn1 +
      (b 2 * n 1 - b 1 * n 2) * ha + (a 1 * n 2 - a 2 * n 1) * hb
  · change cross3 a b 1 = (⟪cross3 a b, n⟫ • n) 1
    simp only [PiLp.smul_apply, smul_eq_mul, inner_eq_sum3,
      cross3_apply_0, cross3_apply_1, cross3_apply_2]
    linear_combination -(a 2 * b 0 - a 0 * b 2) * hn1 +
      (b 0 * n 2 - b 2 * n 0) * ha + (a 2 * n 0 - a 0 * n 2) * hb
  · change cross3 a b 2 = (⟪cross3 a b, n⟫ • n) 2
    simp only [PiLp.smul_apply, smul_eq_mul, inner_eq_sum3,
      cross3_apply_0, cross3_apply_1, cross3_apply_2]
    linear_combination -(a 0 * b 1 - a 1 * b 0) * hn1 +
      (b 1 * n 0 - b 0 * n 1) * ha + (a 0 * n 1 - a 1 * n 0) * hb

private lemma pderiv2_refl {n : E3} {c : ℝ} {u : E2 → E3} {p : E2}
    (hu : DifferentiableAt ℝ u p) (j : Fin 2) :
    pderiv2 j (fun q => reflCLM n (u q) + (2 * c) • n) p = reflCLM n (pderiv2 j u p) := by
  unfold pderiv2
  have h1 : HasFDerivAt (fun q => reflCLM n (u q) + (2 * c) • n)
      ((reflCLM n).comp (fderiv ℝ u p)) p := by
    have hcomp := (reflCLM n).hasFDerivAt.comp p hu.hasFDerivAt
    simpa using hcomp.add_const ((2 * c) • n)
  rw [h1.fderiv]
  rfl

private lemma pderiv2_refl_second {n : E3} {c : ℝ} {U : Set E2} {u : E2 → E3} {p : E2}
    (hU : IsOpen U) (hp : p ∈ U) (hu : ContDiffOn ℝ ∞ u U) (i j : Fin 2) :
    pderiv2 i (pderiv2 j (fun q => reflCLM n (u q) + (2 * c) • n)) p =
      reflCLM n (pderiv2 i (pderiv2 j u) p) := by
  have hev : pderiv2 j (fun q => reflCLM n (u q) + (2 * c) • n) =ᶠ[nhds p]
      fun q => reflCLM n (pderiv2 j u q) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have hdiff : DifferentiableAt ℝ u q :=
      (hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    exact pderiv2_refl hdiff j
  have hdu : DifferentiableAt ℝ (pderiv2 j u) p := by
    have hcd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ u q (EuclideanSpace.single j 1)) p := by
      have hf : ContDiffAt ℝ ∞ (fderiv ℝ u) p :=
        (hu.contDiffAt (hU.mem_nhds hp)).fderiv_right (by simp)
      exact (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp p hf
    exact hcd.differentiableAt (by simp)
  change fderiv ℝ (pderiv2 j (fun q => reflCLM n (u q) + (2 * c) • n)) p
      (EuclideanSpace.single i 1) =
    reflCLM n (fderiv ℝ (pderiv2 j u) p (EuclideanSpace.single i 1))
  rw [hev.fderiv_eq]
  have hcomp : HasFDerivAt (fun q => reflCLM n (pderiv2 j u q))
      ((reflCLM n).comp (fderiv ℝ (pderiv2 j u) p)) p :=
    (reflCLM n).hasFDerivAt.comp p hdu.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

private lemma absMeanCurv_refl {n : E3} {c : ℝ} {U : Set E2} {u : E2 → E3} {p : E2}
    (hn : ‖n‖ = 1) (hU : IsOpen U) (hp : p ∈ U) (hu : ContDiffOn ℝ ∞ u U) :
    absMeanCurv (fun q => reflCLM n (u q) + (2 * c) • n) p = absMeanCurv u p := by
  have hdiff : DifferentiableAt ℝ u p :=
    (hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  unfold absMeanCurv
  simp only [pderiv2_refl hdiff, pderiv2_refl_second hU hp hu, inner_reflCLM hn,
    cross3_reflCLM hn, smul_neg, inner_neg_right]
  set u0 := pderiv2 0 u p
  set u1 := pderiv2 1 u p
  set u00 := pderiv2 0 (pderiv2 0 u) p
  set u01 := pderiv2 0 (pderiv2 1 u) p
  set u11 := pderiv2 1 (pderiv2 1 u) p
  set E := ⟪u0, u0⟫
  set F := ⟪u0, u1⟫
  set G := ⟪u1, u1⟫
  set det1 := E * G - F ^ 2
  set ν := (1 / Real.sqrt det1) • cross3 u0 u1
  rw [show (1 / Real.sqrt det1) • reflCLM n (cross3 u0 u1) = reflCLM n ν by
    simp [ν, map_smul]]
  simp only [inner_reflCLM hn]
  rw [show (E * -⟪u11, ν⟫ - 2 * F * -⟪u01, ν⟫ + G * -⟪u00, ν⟫) / (2 * det1) =
      -((E * ⟪u11, ν⟫ - 2 * F * ⟪u01, ν⟫ + G * ⟪u00, ν⟫) / (2 * det1)) by ring, abs_neg]

private lemma not_planar_of_isCMCDisk {H : ℝ} {γ : ℝ → E3} {u : E2 → E3} {n : E3} {c : ℝ}
    (hH : 0 < H) (hu : IsCMCDisk H γ u) (hn : ‖n‖ = 1) :
    ¬ ∀ p ∈ D2, ⟪u p, n⟫ = c := by
  intro hplan
  obtain ⟨⟨U, hU, hDU, hcd⟩, _, hcmc, _⟩ := hu
  have h0D : (0 : E2) ∈ D2 := by simp [D2]
  have hball : Metric.ball (0 : E2) 1 ⊆ D2 := Metric.ball_subset_closedBall
  have hnhds : D2 ∈ nhds (0 : E2) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E2) one_pos) hball
  have h_ortho_first : ∀ q ∈ Metric.ball (0 : E2) 1, ∀ j : Fin 2, ⟪pderiv2 j u q, n⟫ = 0 := by
    intro q hq j
    have hqD : q ∈ D2 := hball hq
    have hqU : q ∈ U := hDU hqD
    have hdiff : DifferentiableAt ℝ u q :=
      (hcd.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)
    have h1 := (innerSL ℝ n).hasFDerivAt.comp q hdiff.hasFDerivAt
    have hconst : (fun r => (innerSL ℝ n) (u r)) =ᶠ[nhds q] fun _ => c := by
      filter_upwards [Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hq) hball] with r hr
      simpa [real_inner_comm] using hplan r hr
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) (E := E2) c q).congr_of_eventuallyEq hconst
    have heq := h1.unique h0
    have happ := congrArg (fun f : E2 →L[ℝ] ℝ => f (EuclideanSpace.single j 1)) heq
    simpa [pderiv2, real_inner_comm] using happ
  have h_ortho_second : ∀ i j : Fin 2, ⟪pderiv2 i (pderiv2 j u) 0, n⟫ = 0 := by
    intro i j
    have hcdj : ContDiffAt ℝ ∞ (pderiv2 j u) 0 := by
      have hf : ContDiffAt ℝ ∞ (fderiv ℝ u) 0 :=
        (hcd.contDiffAt (hU.mem_nhds (hDU h0D))).fderiv_right (by simp)
      exact (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp 0 hf
    have hdiffj : DifferentiableAt ℝ (pderiv2 j u) 0 := hcdj.differentiableAt (by simp)
    have h1 := (innerSL ℝ n).hasFDerivAt.comp 0 hdiffj.hasFDerivAt
    have hconst : (fun r => (innerSL ℝ n) (pderiv2 j u r)) =ᶠ[nhds (0 : E2)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E2) one_pos] with r hr
      simpa [real_inner_comm] using h_ortho_first r hr j
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) (E := E2) (0 : ℝ) (0 : E2)).congr_of_eventuallyEq hconst
    have heq := h1.unique h0
    have happ := congrArg (fun f : E2 →L[ℝ] ℝ => f (EuclideanSpace.single i 1)) heq
    simpa [pderiv2, real_inner_comm] using happ
  have hcurv0 : absMeanCurv u 0 = 0 := by
    unfold absMeanCurv
    dsimp only
    have hcross := cross3_eq_smul_of_ortho hn
      (h_ortho_first 0 (Metric.mem_ball_self one_pos) 0)
      (h_ortho_first 0 (Metric.mem_ball_self one_pos) 1)
    rw [hcross]
    simp only [smul_smul, inner_smul_right, h_ortho_second, mul_zero, sub_zero, add_zero,
      zero_div, abs_zero]
  have := hcmc 0 h0D
  linarith

/-- Multiplicity for non-planar immersed curves on `S²`. -/
def H1 : Prop :=
  ∀ (H : ℝ) (γ : ℝ → E3) (u₁ : E2 → E3),
    0 < H →
    IsImmersedSphereCurve γ →
    IsCMCDisk H γ u₁ →
    (¬ ∃ (n : E3) (c : ℝ), ‖n‖ = 1 ∧ ∀ x ∈ Set.range γ, ⟪x, n⟫ = c) →
    ∃ u₂ : E2 → E3, IsCMCDisk H γ u₂ ∧ u₁ '' D2 ≠ u₂ '' D2

/-- Multiplicity for planar immersed curves on `S²` when `u₁(D²)` is already symmetric across
the plane containing `γ` (and is proved not to lie inside that plane). -/
def H2 : Prop :=
  ∀ (H : ℝ) (γ : ℝ → E3) (u₁ : E2 → E3) (n : E3) (c : ℝ),
    0 < H →
    IsImmersedSphereCurve γ →
    IsCMCDisk H γ u₁ →
    ‖n‖ = 1 →
    (∀ x ∈ Set.range γ, ⟪x, n⟫ = c) →
    (∀ x ∈ u₁ '' D2, x - (2 * (⟪x, n⟫ - c)) • n ∈ u₁ '' D2) →
    (¬ ∀ p ∈ D2, ⟪u₁ p, n⟫ = c) →
    ∃ u₂ : E2 → E3, IsCMCDisk H γ u₂ ∧ u₁ '' D2 ≠ u₂ '' D2

theorem main : H1 → H2 → type_of% @OMA.S_mo_510794.main := by
  intro h1 h2 H γ u₁ hH hγ hu₁
  by_cases hplan : ∃ (n : E3) (c : ℝ), ‖n‖ = 1 ∧ ∀ x ∈ Set.range γ, ⟪x, n⟫ = c
  · obtain ⟨n, c, hn, hγp⟩ := hplan
    by_cases hsym : ∀ x ∈ u₁ '' D2, x - (2 * (⟪x, n⟫ - c)) • n ∈ u₁ '' D2
    · exact h2 H γ u₁ n c hH hγ hu₁ hn hγp hsym (not_planar_of_isCMCDisk hH hu₁ hn)
    · push Not at hsym
      obtain ⟨x, hxD, hxnot⟩ := hsym
      let u₂ : E2 → E3 := fun q => reflCLM n (u₁ q) + (2 * c) • n
      have href_eq : ∀ y : E3, reflCLM n y + (2 * c) • n = y - (2 * (⟪y, n⟫ - c)) • n := by
        intro y
        rw [reflCLM_apply]
        module
      obtain ⟨⟨U, hU, hDU, hcd⟩, himm, hcmc, hbdy⟩ := hu₁
      refine ⟨u₂, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · refine ⟨U, hU, hDU, ?_⟩
        exact ((reflCLM n).contDiff.comp_contDiffOn hcd).add contDiffOn_const
      · intro p hp
        have hdiff : DifferentiableAt ℝ u₁ p :=
          (hcd.contDiffAt (hU.mem_nhds (hDU hp))).differentiableAt (by simp)
        have hcomp : HasFDerivAt u₂ ((reflCLM n).comp (fderiv ℝ u₁ p)) p := by
          have h := (reflCLM n).hasFDerivAt.comp p hdiff.hasFDerivAt
          simpa [u₂] using h.add_const ((2 * c) • n)
        rw [hcomp.fderiv]
        exact (reflCLM_injective hn).comp (himm p hp)
      · intro p hp
        rw [absMeanCurv_refl hn hU (hDU hp) hcd]
        exact hcmc p hp
      · rw [← hbdy]
        ext y
        simp only [Set.mem_image]
        constructor
        · rintro ⟨p, hp, rfl⟩
          refine ⟨p, hp, ?_⟩
          have hpγ : u₁ p ∈ Set.range γ := hbdy ▸ ⟨p, hp, rfl⟩
          dsimp only [u₂]
          rw [href_eq, hγp _ hpγ]
          simp
        · rintro ⟨p, hp, rfl⟩
          refine ⟨p, hp, ?_⟩
          have hpγ : u₁ p ∈ Set.range γ := hbdy ▸ ⟨p, hp, rfl⟩
          dsimp only [u₂]
          rw [href_eq, hγp _ hpγ]
          simp
      · intro heq
        obtain ⟨p, hp, rfl⟩ := hxD
        have hmem : u₂ p ∈ u₂ '' D2 := ⟨p, hp, rfl⟩
        rw [← heq] at hmem
        rw [show u₂ p = u₁ p - (2 * (⟪u₁ p, n⟫ - c)) • n from href_eq (u₁ p)] at hmem
        exact hxnot hmem
  · exact h1 H γ u₁ hH hγ hu₁ hplan

end OMA.R_mo_510794_R1
