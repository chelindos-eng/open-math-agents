import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R2
import Mathlib

/-!
Quantum unique ergodicity conjecture in quantum-limit form
(OMA.R_wp_quantum_unique_ergodicity_conjecture_R2.H1):
Chern–Kuiper / Otsuki codimension obstruction (e ≤ 2d - 1), chart-localized smooth
observable reduction, separated high-energy and uniform L¹-gap extraction, and
bounded-density (m ≤ C ν) split.

-- Credit: @chelindos-eng
-- Note: second_deriv_nonpos, arthest, and immersion_inj are adapted from
-- OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H1_R1 (generalized from d = 2 to arbitrary d ≥ 2).

Reduces OMA.R_wp_quantum_unique_ergodicity_conjecture_R2.H1 by proving unconditionally:
1. No compact connected smooth d-manifold (d ≥ 2) admits a smooth negatively curved
   embedding into ℝ^e for e ≤ 2d - 1 (Chern–Kuiper / Otsuki theorem).
2. L¹-equidistributed eigenfunction sequences have unique quantum limit ν.
3. Every remaining sequence admits a strictly increasing subsequence with unit energy
   spacing energy (n + 1) ≥ energy n + 1, linear lower bound energy n ≥ n + 1,
   and uniform L¹ gap ∫ |f_n^2 - 1| dν ≥ δ > 0.
4. Using a smooth partition of unity subordinate to chartAt sources and Stone–Weierstrass
   approximation by smooth functions, local bounds ∫ g dm ≤ C ∫ g dν on chart-supported
   smooth g ≥ 0 lift globally with the same constant C, and C = 1 forces m = ν.

Remaining hypotheses:
- H1: bounded local density (no singular scarring): m ≤ C ν on chart-supported
  smooth nonnegative observables for some C > 0.
- H2: equidistribution rigidity for bounded-density quantum limits: if 1 < C and
  ∫ a dm ≤ C ∫ a dν for all smooth nonnegative , then ∫ g dm ≤ ∫ g dν on
  chart-supported smooth nonnegative observables.
-/

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R3

open Filter Topology Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped BigOperators ContDiff Manifold RealInnerProductSpace

-- Adapted from OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H1_R1 (generalized to arbitrary d ≥ 2)
private theorem second_deriv_nonpos {g g' : ℝ → ℝ} {c : ℝ} (hmax : IsLocalMax g 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t) (h2 : HasDerivAt g' c 0) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have hg0 : g' 0 = 0 := hmax.hasDerivAt_eq_zero hd.self_of_nhds
  have hslope := h2.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g' t := by
    have := hslope.eventually (lt_mem_nhds hc)
    filter_upwards [this, self_mem_nhdsWithin] with t ht htpos
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    have htp : (0 : ℝ) < t := htpos
    exact (pos_iff_pos_of_mul_pos ht).mp (inv_pos.mpr htp)
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g' t ∧ HasDerivAt g (g' t) t ∧ g t ≤ g 0 :=
    hpos.and ((hd.filter_mono nhdsWithin_le_nhds).and
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds hmax))
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  have hε0 : (0 : ℝ) < ε := hε
  set t := ε / 2 with ht
  have ht0 : 0 < t := by positivity
  have htε : t < ε := by linarith
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hsub ⟨h, lt_of_le_of_lt hs.2 htε⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g g' ht0 hcont
    (fun s hs => (hsub ⟨hs.1, hs.2.trans htε⟩).2.1)
  have h1 := (hsub ⟨hξ.1, hξ.2.trans htε⟩).1
  have h3 := (hsub ⟨ht0, htε⟩).2.2
  rw [hξeq, sub_zero] at h1
  have : 0 < g t - g 0 := by
    have := mul_pos h1 ht0
    rwa [div_mul_cancel₀ _ ht0.ne'] at this
  linarith

private theorem second_deriv_nonneg {g g' : ℝ → ℝ} {c : ℝ} (hmin : IsLocalMin g 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t) (h2 : HasDerivAt g' c 0) : 0 ≤ c := by
  have hmax : IsLocalMax (fun t => -g t) 0 := hmin.neg
  have h := second_deriv_nonpos hmax (hd.mono fun t ht => ht.neg) h2.neg
  linarith

/-- Otsuki's lemma: if `B : ℝ^d × ℝ^d → W` is symmetric bilinear into a subspace `W ⊆ ℝ^e`
with `dim W ≤ d - 1` and `B(u,u) ≠ 0` for all `u ≠ 0`, then there exist linearly independent
`u, v` with `⟪B(u,u), B(v,v)⟫ - ‖B(u,v)‖^2 ≥ 0` (in fact `> 0`). -/
private theorem otsuki_lemma {d e : ℕ} (hd : 2 ≤ d)
    (W : Submodule ℝ (Ambient e)) (hW : Module.finrank ℝ W ≤ d - 1)
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] Ambient e)
    (hsym : ∀ u v, B u v = B v u)
    (hBmem : ∀ u v, B u v ∈ W)
    (hne : ∀ u, u ≠ 0 → B u u ≠ 0) :
    ∃ u v : EuclideanSpace ℝ (Fin d),
      u ≠ 0 ∧ v ∉ Submodule.span ℝ {u} ∧
      0 ≤ ⟪B u u, B v v⟫ - ‖B u v‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := Metric.sphere 0 1
  have hSne : S.Nonempty := by
    refine ⟨(EuclideanSpace.basisFun (Fin d) ℝ) ⟨0, by omega⟩, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, by omega⟩
  have hcont : Continuous (fun u : E => ⟪B u u, B u u⟫) := by
    have hBu : Continuous (fun u : E => B u u) :=
      B.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
    exact hBu.inner hBu
  obtain ⟨u₀, hu₀S, hu₀min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hSne hcont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hu₀S
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu₀_norm
    norm_num at hu₀_norm
  have hξ_ne : B u₀ u₀ ≠ 0 := hne u₀ hu₀_ne
  -- Variation along great circles c(t) = cos t • u₀ + sin t • v for unit v ⊥ u₀
  have hvar : ∀ v : E, ‖v‖ = 1 → ⟪u₀, v⟫ = 0 →
      ⟪B u₀ u₀, B u₀ v⟫ = 0 ∧
      0 ≤ 4 * ‖B u₀ v‖ ^ 2 - 2 * ‖B u₀ u₀‖ ^ 2 + 2 * ⟪B u₀ u₀, B v v⟫ := by
    intro v hv_norm horg
    let c : ℝ → E := fun t => Real.cos t • u₀ + Real.sin t • v
    let g : ℝ → Ambient e := fun t =>
      (Real.cos t ^ 2) • B u₀ u₀ + (2 * Real.sin t * Real.cos t) • B u₀ v +
        (Real.sin t ^ 2) • B v v
    let g' : ℝ → Ambient e := fun t =>
      (-2 * Real.sin t * Real.cos t) • B u₀ u₀ +
        (2 * (Real.cos t ^ 2 - Real.sin t ^ 2)) • B u₀ v +
        (2 * Real.sin t * Real.cos t) • B v v
    have hcg : ∀ t, B (c t) (c t) = g t := by
      intro t
      simp only [c, g, map_add, map_smul, add_apply,
        smul_apply, hsym v u₀, smul_add, smul_smul]
      module
    have hc_sphere : ∀ t, c t ∈ S := by
      intro t
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖c t‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [c, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₀_norm, hv_norm, horg,
          ]
        rw [← real_inner_comm v u₀, horg]
        nlinarith [Real.sin_sq_add_cos_sq t]
      nlinarith [norm_nonneg (c t)]
    have hmin : IsLocalMin (fun t => ⟪g t, g t⟫) 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      have h0 : g 0 = B u₀ u₀ := by simp [g]
      dsimp only
      rw [h0, ← hcg t]
      exact hu₀min (hc_sphere t)
    have hdg : ∀ t, HasDerivAt g (g' t) t := by
      intro t
      have h1 : HasDerivAt (fun s => Real.cos s ^ 2) (-2 * Real.sin t * Real.cos t) t := by
        have := (Real.hasDerivAt_cos t).pow 2
        refine this.congr_deriv ?_; ring
      have h2 : HasDerivAt (fun s => 2 * Real.sin s * Real.cos s)
          (2 * (Real.cos t ^ 2 - Real.sin t ^ 2)) t := by
        have := ((Real.hasDerivAt_sin t).const_mul 2).mul (Real.hasDerivAt_cos t)
        refine this.congr_deriv ?_; ring
      have h3 : HasDerivAt (fun s => Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t := by
        have := (Real.hasDerivAt_sin t).pow 2
        refine this.congr_deriv ?_; ring
      exact ((h1.smul_const (B u₀ u₀)).add (h2.smul_const (B u₀ v))).add (h3.smul_const (B v v))
    let h' : ℝ → ℝ := fun t => 2 * ⟪g t, g' t⟫
    have hdh : ∀ t, HasDerivAt (fun s => ⟪g s, g s⟫) (h' t) t := by
      intro t
      refine ((hdg t).inner ℝ (hdg t)).congr_deriv ?_
      simp only [h']
      rw [real_inner_comm (g' t) (g t)]
      ring
    have hfirst : ⟪B u₀ u₀, B u₀ v⟫ = 0 := by
      have h0 := hmin.hasDerivAt_eq_zero (hdh 0)
      simp only [h', g, g', Real.cos_zero, Real.sin_zero, one_pow, zero_pow two_ne_zero,
        mul_zero, mul_one, sub_zero, zero_smul, one_smul, add_zero, zero_add] at h0
      rw [inner_smul_right] at h0
      linarith
    have hg0 : g 0 = B u₀ u₀ := by simp [g]
    have hg'0 : g' 0 = (2 : ℝ) • B u₀ v := by simp [g']
    have hdg'0 : HasDerivAt g' ((-2 : ℝ) • B u₀ u₀ + (2 : ℝ) • B v v) 0 := by
      have h1 : HasDerivAt (fun s => -2 * Real.sin s * Real.cos s) (-2) 0 := by
        have := ((Real.hasDerivAt_sin 0).const_mul (-2)).mul (Real.hasDerivAt_cos 0)
        refine this.congr_deriv ?_; simp
      have h2 : HasDerivAt (fun s => 2 * (Real.cos s ^ 2 - Real.sin s ^ 2)) 0 0 := by
        have := (((Real.hasDerivAt_cos 0).pow 2).sub ((Real.hasDerivAt_sin 0).pow 2)).const_mul 2
        refine this.congr_deriv ?_; simp
      have h3 : HasDerivAt (fun s => 2 * Real.sin s * Real.cos s) 2 0 := by
        have := ((Real.hasDerivAt_sin 0).const_mul 2).mul (Real.hasDerivAt_cos 0)
        refine this.congr_deriv ?_; simp
      refine (((h1.smul_const (B u₀ u₀)).add (h2.smul_const (B u₀ v))).add
        (h3.smul_const (B v v))).congr_deriv ?_
      simp
    have hdh'0 : HasDerivAt h'
        (2 * (⟪g' 0, g' 0⟫ + ⟪g 0, (-2 : ℝ) • B u₀ u₀ + (2 : ℝ) • B v v⟫)) 0 := by
      refine (((hdg 0).inner ℝ hdg'0).const_mul 2).congr_deriv ?_
      ring
    have hsec := second_deriv_nonneg hmin (Filter.Eventually.of_forall hdh) hdh'0
    rw [hg0, hg'0] at hsec
    simp only [inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq] at hsec
    exact ⟨hfirst, by linarith⟩
  -- For all v ⊥ u₀, ⟪B u₀ u₀, B u₀ v⟫ = 0
  have hfirst_all : ∀ v : E, ⟪u₀, v⟫ = 0 → ⟪B u₀ u₀, B u₀ v⟫ = 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hv1 : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
      have horg1 : ⟪u₀, ‖v‖⁻¹ • v⟫ = 0 := by simp [inner_smul_right, hv]
      have h := (hvar (‖v‖⁻¹ • v) hv1 horg1).1
      simp only [map_smul, inner_smul_right, mul_eq_zero] at h
      exact h.resolve_left (inv_ne_zero hnv.ne')
  -- Dimension count: K = (ℝ ∙ u₀)ᗮ has dim d - 1, W' = W ⊓ (ℝ ∙ B u₀ u₀)ᗮ has dim < d - 1
  let K : Submodule ℝ E := (ℝ ∙ u₀)ᗮ
  let W' : Submodule ℝ (Ambient e) := W ⊓ (ℝ ∙ B u₀ u₀)ᗮ
  have hK_dim : Module.finrank ℝ K = d - 1 := by
    have hadd := (ℝ ∙ u₀).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hu₀_ne] at hadd
    change 1 + Module.finrank ℝ K = d at hadd
    omega
  have hW'_lt : Module.finrank ℝ W' < Module.finrank ℝ W := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hmem : B u₀ u₀ ∈ (ℝ ∙ B u₀ u₀)ᗮ := by
      have : B u₀ u₀ ∈ W' := heq.symm ▸ hBmem u₀ u₀
      exact this.2
    have h0 : ⟪B u₀ u₀, B u₀ u₀⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
    exact hξ_ne (inner_self_eq_zero.mp h0)
  have hdim_lt : Module.finrank ℝ W' < Module.finrank ℝ K := by omega
  let L : K →ₗ[ℝ] W' :=
    { toFun := fun v =>
        ⟨B u₀ v.1, hBmem u₀ v.1, by
          change B u₀ v.1 ∈ (ℝ ∙ B u₀ u₀)ᗮ
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          exact hfirst_all v.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2)⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun r a => by ext; simp }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  have hker : ∃ v : K, v ≠ 0 ∧ L v = 0 := by
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    obtain ⟨v, hv0, hvne⟩ := hnot_inj
    exact ⟨v, hvne, hv0⟩
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := hker
  have hv₀E_ne : (v₀ : E) ≠ 0 := fun h => hv₀_ne (Subtype.ext h)
  have hv₀B : B u₀ (v₀ : E) = 0 := congrArg Subtype.val hv₀_ker
  have hnv : 0 < ‖(v₀ : E)‖ := norm_pos_iff.mpr hv₀E_ne
  let v : E := ‖(v₀ : E)‖⁻¹ • (v₀ : E)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
  have hv_org : ⟪u₀, v⟫ = 0 := by
    simp only [v, inner_smul_right]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp v₀.2, mul_zero]
  have hv_B : B u₀ v = 0 := by simp [v, hv₀B]
  have hv_not_span : v ∉ Submodule.span ℝ {u₀} := by
    intro hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have : ⟪u₀, a • u₀⟫ = 0 := ha.symm ▸ hv_org
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one] at this
    rw [this, zero_smul] at ha
    rw [← ha, norm_zero] at hv_norm
    norm_num at hv_norm
  have hsec := (hvar v hv_norm hv_org).2
  rw [hv_B, norm_zero] at hsec
  refine ⟨u₀, v, hu₀_ne, hv_not_span, ?_⟩
  rw [hv_B, norm_zero]
  nlinarith [sq_nonneg ‖B u₀ u₀‖]

-- Adapted from OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H1_R1 (generalized to arbitrary d)
private theorem farthest {d e : ℕ} (F : Coordinates d → Ambient e) (z₀ : Coordinates d)
    (hF : ContDiffAt ℝ 3 F z₀) (hmax : IsLocalMax (fun z => ⟪F z, F z⟫) z₀) :
    (∀ w, ⟪F z₀, fderiv ℝ F z₀ w⟫ = 0) ∧
    (∀ u, ‖fderiv ℝ F z₀ u‖ ^ 2 + ⟪F z₀, fderiv ℝ (fderiv ℝ F) z₀ u u⟫ ≤ 0) ∧
    (∀ u v, fderiv ℝ (fderiv ℝ F) z₀ u v = fderiv ℝ (fderiv ℝ F) z₀ v u) ∧
    (∀ u v, fderiv ℝ (fun w => fderiv ℝ F w v) z₀ u = fderiv ℝ (fderiv ℝ F) z₀ u v) := by
  have hev : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 3 F z := hF.eventually (by simp)
  have hdiff : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (fderiv ℝ F z) z :=
    hev.mono fun z hz => (hz.differentiableAt (by norm_num)).hasFDerivAt
  have hF2 : ContDiffAt ℝ 2 (fderiv ℝ F) z₀ := hF.fderiv_right (by norm_num)
  have hDd : DifferentiableAt ℝ (fderiv ℝ F) z₀ := hF2.differentiableAt (by norm_num)
  have happ : ∀ u v, fderiv ℝ (fun w => fderiv ℝ F w v) z₀ u = fderiv ℝ (fderiv ℝ F) z₀ u v := by
    intro u v
    rw [fderiv_clm_apply hDd (differentiableAt_const v)]
    simp
  refine ⟨?_, ?_, ?_, happ⟩
  · intro w
    have h0 := hmax.fderiv_eq_zero
    have hd := (hdiff.self_of_nhds).inner ℝ (hdiff.self_of_nhds)
    rw [hd.fderiv] at h0
    have := congrArg (fun L => L w) h0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply] at this
    rw [real_inner_comm (F z₀)] at this
    change _ = (0 : ℝ) at this
    linarith
  · intro u
    let p : ℝ → Coordinates d := fun t => z₀ + t • u
    have hp : ∀ t, HasDerivAt p u t := fun t => by
      simpa only [id, one_smul] using ((hasDerivAt_id t).smul_const u).const_add z₀
    have hp0 : p 0 = z₀ := by simp [p]
    have hpt : Tendsto p (𝓝 0) (𝓝 z₀) := by
      have := (hp 0).continuousAt.tendsto; rwa [hp0] at this
    let g : ℝ → ℝ := fun t => ⟪F (p t), F (p t)⟫
    let g' : ℝ → ℝ := fun t => 2 * ⟪F (p t), fderiv ℝ F (p t) u⟫
    have hgmax : IsLocalMax g 0 := by
      have := hpt.eventually hmax
      filter_upwards [this] with t ht
      simpa [g, hp0] using ht
    have hgd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t := by
      filter_upwards [hpt.eventually hdiff] with t ht
      have hA : HasDerivAt (fun s => F (p s)) (fderiv ℝ F (p t) u) t :=
        ht.comp_hasDerivAt t (hp t)
      refine (hA.inner ℝ hA).congr_deriv ?_
      simp only [g']
      rw [real_inner_comm (fderiv ℝ F (p t) u)]; ring
    have hA0 : HasDerivAt (fun s => F (p s)) (fderiv ℝ F z₀ u) 0 := by
      have h' : HasFDerivAt F (fderiv ℝ F z₀) (p 0) := by rw [hp0]; exact hdiff.self_of_nhds
      exact h'.comp_hasDerivAt (0 : ℝ) (hp 0)
    have hB0 : HasDerivAt (fun s => fderiv ℝ F (p s) u)
        (fderiv ℝ (fun w => fderiv ℝ F w u) z₀ u) 0 := by
      have hdB : DifferentiableAt ℝ (fun w => fderiv ℝ F w u) z₀ :=
        hDd.clm_apply (differentiableAt_const u)
      have h' : HasFDerivAt (fun w => fderiv ℝ F w u)
          (fderiv ℝ (fun w => fderiv ℝ F w u) z₀) (p 0) := by rw [hp0]; exact hdB.hasFDerivAt
      exact h'.comp_hasDerivAt (0 : ℝ) (hp 0)
    have hg'0 := (hA0.inner ℝ hB0).const_mul 2
    simp only [hp0] at hg'0
    have hc := second_deriv_nonpos hgmax hgd hg'0
    rw [happ] at hc
    rw [← real_inner_self_eq_norm_sq]
    rw [real_inner_comm (fderiv ℝ F z₀ u) (fderiv ℝ F z₀ u)] at hc
    linarith
  · exact fun u v => (hF.isSymmSndFDerivAt (by norm_num [minSmoothness])) u v

-- Adapted from OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H1_R1 (generalized to arbitrary d)
private theorem immersion_inj {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    (embed : M → Ambient e)
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed) (x₀ : M) :
    ContDiffAt ℝ ∞ (embed ∘ (chartAt (Coordinates d) x₀).symm) (chartAt (Coordinates d) x₀ x₀) ∧
    Function.Injective
      (fderiv ℝ (embed ∘ (chartAt (Coordinates d) x₀).symm) (chartAt (Coordinates d) x₀ x₀)) := by
  set c := chartAt (Coordinates d) x₀
  set z₀ := c x₀
  have hx₀ : x₀ ∈ c.source := mem_chart_source _ x₀
  have hz₀t : z₀ ∈ c.target := c.map_source hx₀
  have hcz : c.symm z₀ = x₀ := c.left_inv hx₀
  have h := hemb.isImmersion.isImmersionAt x₀
  set φ := h.domChart
  set ψ := h.codChart
  have hφ := h.domChart_mem_maximalAtlas
  have hψ := h.codChart_mem_maximalAtlas
  have hxφ : x₀ ∈ φ.source := h.mem_domChart_source
  have hxψ : embed x₀ ∈ ψ.source := h.mem_codChart_source
  have hsymm : ContMDiffAt 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) ∞ c.symm z₀ :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz₀t)
  have hF : ContDiffAt ℝ ∞ (embed ∘ c.symm) z₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (hemb.isImmersion.contMDiff (c.symm z₀)).comp z₀ hsymm
  have hτ : ContDiffAt ℝ ∞ (φ ∘ c.symm) z₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp z₀ ?_ hsymm
    rw [hcz]
    exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hxφ)
  have hτ' : ContDiffAt ℝ ∞ (c ∘ φ.symm) (φ x₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp (φ x₀) ?_
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hxφ)))
    rw [φ.left_inv hxφ]
    exact contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx₀)
  have hψd : ContDiffAt ℝ ∞ ψ (embed x₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hxψ)
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hnb : ∀ᶠ z in 𝓝 z₀, z ∈ c.target ∧ c.symm z ∈ φ.source := by
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ c.target := c.open_target.mem_nhds hz₀t
    have hcont : ContinuousAt c.symm z₀ := c.continuousAt_symm hz₀t
    have h2 : ∀ᶠ z in 𝓝 z₀, c.symm z ∈ φ.source :=
      hcont.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [hcz]; exact hxφ))
    exact h1.and h2
  let L : Coordinates d →L[ℝ] Ambient e :=
    (h.equiv : _ →L[ℝ] Ambient e).comp (ContinuousLinearMap.inl ℝ (Coordinates d) h.complement)
  have hL : Function.Injective L := by
    intro a b hab
    have := h.equiv.injective hab
    exact (Prod.ext_iff.mp this).1
  have hE1 : (ψ ∘ (embed ∘ c.symm)) =ᶠ[𝓝 z₀] (L ∘ (φ ∘ c.symm)) := by
    filter_upwards [hnb] with z hz
    have hy : φ (c.symm z) ∈ (φ.extend 𝓘(ℝ, Coordinates d)).target := by
      rw [OpenPartialHomeomorph.extend_target]
      simp only [modelWithCornersSelf_coe_symm, Set.preimage_id_eq]
      exact ⟨φ.map_source hz.2, by simp⟩
    have := h.writtenInCharts hy
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq] at this
    have e : h.domChart.symm (φ (c.symm z)) = c.symm z := φ.left_inv hz.2
    rw [e] at this
    show h.codChart (embed (c.symm z)) = L (φ (c.symm z))
    rw [this]; rfl
  have hE2 : (c ∘ φ.symm) ∘ (φ ∘ c.symm) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hnb] with z hz
    simp [φ.left_inv hz.2, c.right_inv hz.1]
  refine ⟨hF, ?_⟩
  set DF := fderiv ℝ (embed ∘ c.symm) z₀
  have hDF : HasFDerivAt (embed ∘ c.symm) DF z₀ := (hF.differentiableAt hne).hasFDerivAt
  have hDτ := (hτ.differentiableAt hne).hasFDerivAt
  have hDτ' := (hτ'.differentiableAt hne).hasFDerivAt
  have hDψ := (hψd.differentiableAt hne).hasFDerivAt
  have hFz : (embed ∘ c.symm) z₀ = embed x₀ := by simp [hcz]
  have hτz : (φ ∘ c.symm) z₀ = φ x₀ := by simp [hcz]
  have hc1 : HasFDerivAt (ψ ∘ (embed ∘ c.symm))
      ((fderiv ℝ ψ (embed x₀)).comp DF) z₀ := by
    have hDψ' : HasFDerivAt ψ (fderiv ℝ ψ (embed x₀)) ((embed ∘ c.symm) z₀) := by
      rw [hFz]; exact hDψ
    exact hDψ'.comp z₀ hDF
  have hc2 : HasFDerivAt (ψ ∘ (embed ∘ c.symm))
      (L.comp (fderiv ℝ (φ ∘ c.symm) z₀)) z₀ :=
    (L.hasFDerivAt.comp z₀ hDτ).congr_of_eventuallyEq hE1
  have hc3 : HasFDerivAt ((c ∘ φ.symm) ∘ (φ ∘ c.symm))
      ((fderiv ℝ (c ∘ φ.symm) (φ x₀)).comp (fderiv ℝ (φ ∘ c.symm) z₀)) z₀ := by
    have hDτ'' : HasFDerivAt (c ∘ φ.symm) (fderiv ℝ (c ∘ φ.symm) (φ x₀)) ((φ ∘ c.symm) z₀) := by
      rw [hτz]; exact hDτ'
    exact hDτ''.comp z₀ hDτ
  have hc4 : HasFDerivAt ((c ∘ φ.symm) ∘ (φ ∘ c.symm)) (ContinuousLinearMap.id ℝ _) z₀ :=
    (hasFDerivAt_id z₀).congr_of_eventuallyEq hE2
  have e12 := hc1.unique hc2
  have e34 := hc3.unique hc4
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 : L (fderiv ℝ (φ ∘ c.symm) z₀ u) = 0 := by
    have := congrArg (fun T => T u) e12
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [← this]; simp [hu]
  have h2 : fderiv ℝ (φ ∘ c.symm) z₀ u = 0 := hL (by rw [h1, map_zero])
  have := congrArg (fun T => T u) e34
  simp only [ContinuousLinearMap.comp_apply, h2, map_zero] at this
  exact this.symm

/-- Chern–Kuiper / Otsuki obstruction: no nonempty compact `d`-manifold (`d ≥ 2`) smoothly
embedded in `ℝ^e` with `e ≤ 2d - 1` has strictly negative sectional curvature everywhere. -/
private theorem chern_kuiper_false {d e : ℕ} (hd : 2 ≤ d) (he : e ≤ 2 * d - 1)
    {M : Type} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    (embed : M → Ambient e)
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    (hneg : NegativelyCurved (d := d) embed) : False := by
  have hcont : Continuous embed := hemb.isEmbedding.continuous
  obtain ⟨x₀, -, hx₀max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((hcont.inner hcont).continuousOn : ContinuousOn (fun x => ⟪embed x, embed x⟫) Set.univ)
  set c := chartAt (Coordinates d) x₀ with hc
  have hcz : c.symm (c x₀) = x₀ := c.left_inv (mem_chart_source _ x₀)
  obtain ⟨hF, hinj⟩ := immersion_inj embed hemb x₀
  have hmax : IsLocalMax (fun z => ⟪(embed ∘ c.symm) z, (embed ∘ c.symm) z⟫) (c x₀) := by
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [Function.comp_apply, hcz]
    exact hx₀max (Set.mem_univ _)
  obtain ⟨hN, h2, hsym, happ⟩ := farthest (embed ∘ c.symm) (c x₀) (hF.of_le (by norm_cast)) hmax
  set D := fderiv ℝ (embed ∘ c.symm) (c x₀)
  set D2 := fderiv ℝ (fderiv ℝ (embed ∘ c.symm)) (c x₀)
  set N := (embed ∘ c.symm) (c x₀)
  set K : Submodule ℝ (Ambient e) := LinearMap.range D.toLinearMap
  have hK_dim : Module.finrank ℝ K = d := by
    have := LinearMap.finrank_range_of_inj (f := D.toLinearMap) hinj
    simpa [Coordinates] using this
  have hW_add := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin, hK_dim] at hW_add
  have hW_dim : Module.finrank ℝ Kᗮ ≤ d - 1 := by omega
  have hNW : N ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    rw [real_inner_comm]
    exact hN w
  let P : Ambient e →L[ℝ] Ambient e :=
    ContinuousLinearMap.id ℝ (Ambient e) - K.starProjection
  let Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] Coordinates d :=
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have hΦ_inj : Function.Injective Φ := (EuclideanSpace.equiv (Fin d) ℝ).injective
  let B0 : Coordinates d →L[ℝ] Coordinates d →L[ℝ] Ambient e :=
    { toFun := fun u => P.comp (D2 u)
      map_add' := fun u v => by ext w; simp
      map_smul' := fun r u => by ext w; simp
      cont := by
        exact (ContinuousLinearMap.compL ℝ (Coordinates d) (Ambient e) (Ambient e) P).continuous.comp
          D2.continuous }
  let B' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] Ambient e :=
    { toFun := fun u => (B0 (Φ u)).comp Φ
      map_add' := fun u v => by ext w; simp [B0]
      map_smul' := fun r u => by ext w; simp [B0]
      cont := by
        exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (Coordinates d) (Ambient e)).flip Φ
          |>.continuous.comp (B0.continuous.comp Φ.continuous) }
  have hB'_apply : ∀ u v, B' u v = D2 (Φ u) (Φ v) - K.starProjection (D2 (Φ u) (Φ v)) := by
    intro u v; rfl
  have hB'_sym : ∀ u v, B' u v = B' v u := by
    intro u v; simp only [hB'_apply, hsym (Φ u) (Φ v)]
  have hB'_mem : ∀ u v, B' u v ∈ Kᗮ := fun u v => by
    rw [hB'_apply]; exact K.sub_starProjection_mem_orthogonal _
  have hB'_ne : ∀ u, u ≠ 0 → B' u u ≠ 0 := by
    intro u hu
    have hΦu : Φ u ≠ 0 := fun h => hu (hΦ_inj (by rw [h, map_zero]))
    have hDpos : 0 < ‖D (Φ u)‖ ^ 2 := by
      have : D (Φ u) ≠ 0 := fun h => hΦu (hinj (by rw [h, map_zero]))
      positivity
    have hNB : ⟪N, B' u u⟫ = ⟪N, D2 (Φ u) (Φ u)⟫ := by
      rw [hB'_apply, inner_sub_right]
      rw [real_inner_comm (K.starProjection _) N,
        Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem _) hNW, sub_zero]
    have hnegN : ⟪N, B' u u⟫ < 0 := by linarith [h2 (Φ u), hDpos]
    intro h0
    rw [h0, inner_zero_right] at hnegN
    exact lt_irrefl 0 hnegN
  obtain ⟨u, v, hu, hv, hge⟩ := otsuki_lemma hd Kᗮ hW_dim B' hB'_sym hB'_mem hB'_ne
  have hΦu_ne : Φ u ≠ 0 := fun h => hu (hΦ_inj (by rw [h, map_zero]))
  have hΦv_not_span : Φ v ∉ Submodule.span ℝ {Φ u} := by
    intro hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have : a • u = v := hΦ_inj (by rw [map_smul, ha])
    exact hv (Submodule.mem_span_singleton.mpr ⟨a, this⟩)
  have hcurv := hneg x₀ (Φ u) (Φ v) hΦu_ne hΦv_not_span
  simp only [secondFundamentalForm] at hcurv
  rw [← hc] at hcurv
  rw [happ (Φ u) (Φ u), happ (Φ v) (Φ v), happ (Φ u) (Φ v)] at hcurv
  simp only [hB'_apply] at hge
  linarith

private lemma continuous_integrable_of_compact {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (ν : Measure M)
    [IsFiniteMeasure ν] {g : M → ℝ} (hg : Continuous g) :
    Integrable g ν :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma eq_of_l1_tendsto {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} (hpos : 0 < μ Set.univ) (hfin : μ Set.univ < ⊤)
    {f : ℕ → M → ℝ} (hf_cont : ∀ n, Continuous (f n))
    (m : Measure M) (hm : IsProbabilityMeasure m)
    (hlim : ∀ a : M → ℝ, Continuous a →
      Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds (∫ x, a x ∂m)))
    (hl1 : Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0)) :
    m = (μ Set.univ)⁻¹ • μ := by
  let ν : Measure M := (μ Set.univ)⁻¹ • μ
  have hν_univ : ν Set.univ = 1 := by
    dsimp only [ν]
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hint_eq : ∀ a : M → ℝ, Continuous a → ∫ x, a x ∂m = ∫ x, a x ∂ν := by
    intro a ha
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
    let B : ℝ := max C 0
    have hB_abs : ∀ x : M, |a x| ≤ B := by
      intro x
      have hxC : ‖a x‖ ≤ C := hC x (Set.mem_univ x)
      rw [Real.norm_eq_abs] at hxC
      exact hxC.trans (le_max_left C 0)
    have hbound : ∀ n : ℕ,
        ‖∫ x, a x * (f n x) ^ 2 ∂ν - ∫ x, a x ∂ν‖ ≤
          B * ∫ x, |(f n x) ^ 2 - 1| ∂ν := by
      intro n
      have hint_af : Integrable (fun x => a x * (f n x) ^ 2) ν :=
        continuous_integrable_of_compact ν (ha.mul ((hf_cont n).pow 2))
      have hint_a : Integrable a ν := continuous_integrable_of_compact ν ha
      have hsub_eq : ∫ x, a x * (f n x) ^ 2 ∂ν - ∫ x, a x ∂ν =
          ∫ x, a x * ((f n x) ^ 2 - 1) ∂ν := by
        rw [← integral_sub hint_af hint_a]
        congr 1; ext x; ring
      rw [hsub_eq]
      have h1 : ‖∫ x, a x * ((f n x) ^ 2 - 1) ∂ν‖ ≤
          ∫ x, ‖a x * ((f n x) ^ 2 - 1)‖ ∂ν :=
        norm_integral_le_integral_norm _
      have hint_lhs : Integrable (fun x => ‖a x * ((f n x) ^ 2 - 1)‖) ν :=
        continuous_integrable_of_compact ν
          ((ha.mul (((hf_cont n).pow 2).sub continuous_const)).norm)
      have hint_rhs : Integrable (fun x => B * |(f n x) ^ 2 - 1|) ν :=
        continuous_integrable_of_compact ν
          (continuous_const.mul (((hf_cont n).pow 2).sub continuous_const).abs)
      have h2 : ∫ x, ‖a x * ((f n x) ^ 2 - 1)‖ ∂ν ≤
          ∫ x, B * |(f n x) ^ 2 - 1| ∂ν := by
        refine integral_mono hint_lhs hint_rhs (fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hB_abs x) (abs_nonneg _)
      rw [integral_const_mul] at h2
      exact h1.trans h2
    have hB_zero : Tendsto (fun n => B * ∫ x, |(f n x) ^ 2 - 1| ∂ν) atTop (nhds 0) := by
      simpa only [mul_zero] using hl1.const_mul B
    have hnorm_zero :
        Tendsto (fun n => ‖∫ x, a x * (f n x) ^ 2 ∂ν - ∫ x, a x ∂ν‖) atTop (nhds 0) :=
      squeeze_zero (fun _ => norm_nonneg _) hbound hB_zero
    have hsub_zero :
        Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂ν - ∫ x, a x ∂ν) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
    have ht_ν : Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂ν) atTop (nhds (∫ x, a x ∂ν)) := by
      have hadd := hsub_zero.add_const (∫ x, a x ∂ν)
      simpa only [sub_add_cancel, zero_add] using hadd
    exact tendsto_nhds_unique (hlim a ha) ht_ν
  let m_p : ProbabilityMeasure M := ⟨m, hm⟩
  let ν_p : ProbabilityMeasure M := ⟨ν, hν_prob⟩
  have ht_m : Tendsto (fun _ : ℕ => m_p) atTop (nhds m_p) := tendsto_const_nhds
  have ht_ν : Tendsto (fun _ : ℕ => m_p) atTop (nhds ν_p) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (fun g => ?_)
    have hg_eq : ∫ x, g x ∂(m_p : Measure M) = ∫ x, g x ∂(ν_p : Measure M) :=
      hint_eq g g.continuous
    simp_rw [hg_eq]
    exact tendsto_const_nhds
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht_m ht_ν)

private lemma eq_of_smooth_nonneg_le {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (m ν : Measure M) [IsProbabilityMeasure m] [IsProbabilityMeasure ν]
    (h : ∀ a : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ a →
      (∀ x, 0 ≤ a x) → ∫ x, a x ∂m ≤ ∫ x, a x ∂ν) :
    m = ν := by
  have heq_smooth : ∀ a : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ a →
      ∫ x, a x ∂m = ∫ x, a x ∂ν := by
    intro a ha
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuous.continuousOn
    let B : ℝ := max C 0
    have hB : ∀ x, |a x| ≤ B := fun x => by
      have := hC x (Set.mem_univ x)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left C 0)
    have hint_a_ν : Integrable a ν := continuous_integrable_of_compact ν ha.continuous
    have hint_a_m : Integrable a m := continuous_integrable_of_compact m ha.continuous
    have h1 := h (fun x => a x + B) (ha.add contMDiff_const)
      (fun x => by linarith [(abs_le.mp (hB x)).1])
    have h2 := h (fun x => B - a x) (contMDiff_const.sub ha)
      (fun x => by linarith [(abs_le.mp (hB x)).2])
    simp only [integral_add hint_a_m (integrable_const B), integral_add hint_a_ν (integrable_const B),
      integral_const, probReal_univ, one_smul] at h1
    simp only [integral_sub (integrable_const B) hint_a_m, integral_sub (integrable_const B) hint_a_ν,
      integral_const, probReal_univ, one_smul] at h2
    linarith
  let A : Subalgebra ℝ C(M, ℝ) :=
    { carrier := {f : C(M, ℝ) | ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ f}
      mul_mem' := fun hf hg => hf.mul hg
      one_mem' := contMDiff_const
      add_mem' := fun hf hg => hf.add hg
      zero_mem' := contMDiff_const
      algebraMap_mem' := fun _ => contMDiff_const }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    let I := 𝓘(ℝ, Coordinates d)
    let c := chartAt (Coordinates d) x
    have hU_open : IsOpen (c.source ∩ {y}ᶜ) := c.open_source.inter isOpen_compl_singleton
    have hxU : x ∈ c.source ∩ {y}ᶜ := ⟨mem_chart_source _ x, hxy⟩
    have hnhds : c.source ∩ {y}ᶜ ∈ 𝓝 x := hU_open.mem_nhds hxU
    have htarget_nhds : c.symm ⁻¹' (c.source ∩ {y}ᶜ) ∩ c.target ∈ 𝓝 (c x) := by
      have ht : c.target ∈ 𝓝 (c x) := c.open_target.mem_nhds (c.map_source (mem_chart_source _ x))
      have hc : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source (mem_chart_source _ x))
      have hp : c.symm ⁻¹' (c.source ∩ {y}ᶜ) ∈ 𝓝 (c x) :=
        hc.preimage_mem_nhds (by simpa [c.left_inv (mem_chart_source _ x)] using hnhds)
      exact Filter.inter_mem hp ht
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp htarget_nhds
    let f : SmoothBumpFunction I x :=
      { rIn := r / 4
        rOut := r / 2
        rIn_pos := by positivity
        rIn_lt_rOut := by linarith
        closedBall_subset := fun z hz => by
          have hbz : z ∈ Metric.ball (c x) r := by
            have : dist z (c x) ≤ r / 2 := by simpa [I, extChartAt] using hz.1
            exact Metric.mem_ball.mpr (by linarith)
          simpa [I, extChartAt] using (hr_sub hbz).2 }
    have hsupp : Function.support (f : M → ℝ) ⊆ c.source ∩ {y}ᶜ := by
      intro z hz
      rw [f.support_eq_inter_preimage] at hz
      have h1 : z ∈ c.source := hz.1
      have h2 : dist (c z) (c x) < r / 2 := by
        simpa [I, extChartAt, Metric.mem_ball] using hz.2
      have hz_ball : c z ∈ Metric.ball (c x) r := Metric.mem_ball.mpr (by linarith)
      simpa [c.left_inv h1] using (hr_sub hz_ball).1
    refine ⟨f, ⟨⟨f, f.contMDiff.continuous⟩, f.contMDiff, rfl⟩, ?_⟩
    have hfx : f x = 1 :=
      f.one_of_dist_le (mem_chart_source _ x) (by simpa [f] using (by positivity : (0 : ℝ) ≤ r / 4))
    have hfy : f y = 0 := by
      by_contra hne
      exact (hsupp hne).2 rfl
    rw [hfx, hfy]
    exact one_ne_zero
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have heq_cont : ∀ a : M → ℝ, Continuous a → ∫ x, a x ∂m = ∫ x, a x ∂ν := by
    intro a ha
    have hdiff_le : ∀ ε : ℝ, 0 < ε → |∫ x, a x ∂m - ∫ x, a x ∂ν| ≤ 2 * ε := by
      intro ε hε
      let fa : C(M, ℝ) := ⟨a, ha⟩
      have hmem : fa ∈ closure (A : Set C(M, ℝ)) := by
        have : fa ∈ (⊤ : Subalgebra ℝ C(M, ℝ)) := trivial
        rwa [← htop] at this
      obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
      have hclose : ∀ x : M, |a x - g x| ≤ ε := fun x => by
        have hle : |fa x - g x| ≤ dist fa g := by
          simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := fa) (g := g) x
        exact hle.trans hdist.le
      have hint_sub : ∀ (μ : Measure M) [IsProbabilityMeasure μ],
          |∫ x, a x ∂μ - ∫ x, g x ∂μ| ≤ ε := by
        intro μ _
        rw [← integral_sub (continuous_integrable_of_compact μ ha)
          (continuous_integrable_of_compact μ g.continuous)]
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
          norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => a x - g x) (C := ε)
            (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hclose x)
      have hm_sub := hint_sub m
      have hν_sub := hint_sub ν
      have hgeq : ∫ x, g x ∂m = ∫ x, g x ∂ν := heq_smooth g hgA
      rw [abs_le] at hm_sub hν_sub ⊢
      constructor <;> linarith
    by_contra hne
    have hpos : 0 < |∫ x, a x ∂m - ∫ x, a x ∂ν| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [hdiff_le (|∫ x, a x ∂m - ∫ x, a x ∂ν| / 4) (by linarith)]
  let m_p : ProbabilityMeasure M := ⟨m, inferInstance⟩
  let ν_p : ProbabilityMeasure M := ⟨ν, inferInstance⟩
  have ht_m : Tendsto (fun _ : ℕ => m_p) atTop (𝓝 m_p) := tendsto_const_nhds
  have ht_ν : Tendsto (fun _ : ℕ => m_p) atTop (𝓝 ν_p) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => ?_
    have hg_eq : ∫ x, g x ∂(m_p : Measure M) = ∫ x, g x ∂(ν_p : Measure M) :=
      heq_cont g g.continuous
    simp_rw [hg_eq]
    exact tendsto_const_nhds
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht_m ht_ν)

private lemma lift_chart_nonneg_le {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (m ν : Measure M) [IsProbabilityMeasure m] [IsProbabilityMeasure ν] (C : ℝ)
    (h : ∀ x₀ : M, ∀ g : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ g →
      (∀ x, 0 ≤ g x) → tsupport g ⊆ (chartAt (Coordinates d) x₀).source →
      ∫ x, g x ∂m ≤ C * ∫ x, g x ∂ν) :
    ∀ a : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ a →
      (∀ x, 0 ≤ a x) → ∫ x, a x ∂m ≤ C * ∫ x, a x ∂ν := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source
    (I := 𝓘(ℝ, Coordinates d)) M
  obtain ⟨s, hs⟩ : ∃ s : Finset M, ∀ i : M, i ∉ s → ∀ x : M, ρ i x = 0 := by
    have hcomp_fin : {i : M | (Function.support (ρ i) ∩ Set.univ).Nonempty}.Finite :=
      ρ.locallyFinite.finite_nonempty_inter_compact isCompact_univ
    refine ⟨hcomp_fin.toFinset, fun i hi x => ?_⟩
    by_contra hne
    apply hi
    exact hcomp_fin.mem_toFinset.mpr ⟨x, hne, Set.mem_univ x⟩
  have hsum : ∀ x : M, ∑ i ∈ s, ρ i x = 1 := by
    intro x
    have h1 := ρ.sum_eq_one (Set.mem_univ x)
    rw [finsum_eq_sum_of_support_subset _ (fun i hi => by
      by_contra hni
      exact hi (hs i hni x))] at h1
    exact h1
  intro a ha ha_nn
  have ha_eq : a = fun x => ∑ i ∈ s, a x * ρ i x := by
    ext x
    rw [← Finset.mul_sum, hsum x, mul_one]
  have hint_m : ∀ i ∈ s, Integrable (fun x => a x * ρ i x) m :=
    fun i _ => continuous_integrable_of_compact m (ha.continuous.mul (ρ i).contMDiff.continuous)
  have hint_ν : ∀ i ∈ s, Integrable (fun x => a x * ρ i x) ν :=
    fun i _ => continuous_integrable_of_compact ν (ha.continuous.mul (ρ i).contMDiff.continuous)
  conv_lhs => rw [ha_eq]
  conv_rhs => rw [ha_eq]
  rw [integral_finsetSum s hint_m, integral_finsetSum s hint_ν, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  refine h i (fun x => a x * ρ i x) (ha.mul (ρ i).contMDiff)
    (fun x => mul_nonneg (ha_nn x) (ρ.nonneg i x)) ?_
  calc tsupport (fun x => a x * ρ i x)
      ⊆ tsupport (ρ i) := tsupport_mul_subset_right
    _ ⊆ (chartAt (Coordinates d) i).source := hρ i

private lemma extract_energy_gap_l1_gap {M : Type} [MeasurableSpace M] {ν : Measure M}
    {f : ℕ → M → ℝ} {energy : ℕ → ℝ}
    (hen : Tendsto energy atTop atTop)
    (hl1 : ¬ Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂ν) atTop (nhds 0)) :
    ∃ (φ : ℕ → ℕ) (δ : ℝ), StrictMono φ ∧ 0 < δ ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ energy (φ n)) ∧
      (∀ n : ℕ, energy (φ n) + 1 ≤ energy (φ (n + 1))) ∧
      (∀ n : ℕ, δ ≤ ∫ x, |(f (φ n) x) ^ 2 - 1| ∂ν) := by
  rw [Metric.tendsto_atTop] at hl1
  push Not at hl1
  obtain ⟨δ, hδ, hfreq⟩ := hl1
  have hfreq_int : ∀ N : ℕ, ∃ n ≥ N, δ ≤ ∫ x, |(f n x) ^ 2 - 1| ∂ν := by
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    have hnn : 0 ≤ ∫ x, |(f n x) ^ 2 - 1| ∂ν := integral_nonneg (fun _ => abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    exact ⟨n, hn, hdist⟩
  have hstep : ∀ (N : ℕ) (B : ℝ), ∃ k : ℕ, N ≤ k ∧ B ≤ energy k ∧
      δ ≤ ∫ x, |(f k x) ^ 2 - 1| ∂ν := by
    intro N B
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hen.eventually_ge_atTop B)
    obtain ⟨k, hk, hδk⟩ := hfreq_int (max N K)
    exact ⟨k, le_trans (le_max_left _ _) hk, hK k (le_trans (le_max_right _ _) hk), hδk⟩
  obtain ⟨k0, _, hk0_e, hk0_δ⟩ := hstep 0 1
  have hbuild : ∀ (n : ℕ) (prev : ℕ), ∃ k : ℕ, prev < k ∧
      (n : ℝ) + 2 ≤ energy k ∧ energy prev + 1 ≤ energy k ∧
      δ ≤ ∫ x, |(f k x) ^ 2 - 1| ∂ν := fun n prev => by
    obtain ⟨k, hk1, hk2, hδk⟩ := hstep (prev + 1) (max ((n : ℝ) + 2) (energy prev + 1))
    exact ⟨k, Nat.lt_of_succ_le hk1, le_trans (le_max_left _ _) hk2,
      le_trans (le_max_right _ _) hk2, hδk⟩
  choose next hnext_lt hnext_lb hnext_sp hnext_δ using hbuild
  let φ : ℕ → ℕ := Nat.rec k0 (fun n prev => next n prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ (fun n => hnext_lt n (φ n))
  refine ⟨φ, δ, hφ_mono, hδ, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => simpa [φ] using hk0_e
    | succ n =>
      change (↑(n + 1) : ℝ) + 1 ≤ energy (next n (φ n))
      have := hnext_lb n (φ n)
      push_cast; linarith
  · intro n
    exact hnext_sp n (φ n)
  · intro n
    cases n with
    | zero => exact hk0_δ
    | succ n => exact hnext_δ n (φ n)

/-- Bounded local density (no singular scarring) for quantum limits of compact connected
negatively curved manifolds smoothly embedded in ℝ^e (2 ≤ d, 2d ≤ e) along separated
high-energy eigenfunction sequences with uniform L¹ non-equidistribution. -/
def H1 : Prop :=
  ∀ (d e : ℕ), 2 ≤ d → 2 * d ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ embed : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
      NegativelyCurved (d := d) embed →
    ∀ μ : Measure M,
      IsInducedVolume (d := d) embed μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ) (δ : ℝ),
      (∀ n, IsLaplaceEigenfunction (d := d) embed (f n) (energy n)) →
      (∀ n : ℕ, (n : ℝ) + 1 ≤ energy n) →
      (∀ n, energy n + 1 ≤ energy (n + 1)) →
      (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
      0 < δ → (∀ n, δ ≤ ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) →
    ∀ m : Measure M, IsProbabilityMeasure m →
      (∀ a : M → ℝ, Continuous a →
        Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds (∫ x, a x ∂m))) →
      ∃ C : ℝ, 0 < C ∧ ∀ x₀ : M, ∀ g : M → ℝ,
        ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ g →
        (∀ x, 0 ≤ g x) → tsupport g ⊆ (chartAt (Coordinates d) x₀).source →
        ∫ x, g x ∂m ≤ C * ∫ x, g x ∂((μ Set.univ)⁻¹ • μ)

/-- Equidistribution rigidity for bounded-density quantum limits: if 1 < C and
∫ a dm ≤ C ∫ a dν holds for all smooth nonnegative observables , then
∫ g dm ≤ ∫ g dν holds for all chart-supported smooth nonnegative observables g. -/
def H2 : Prop :=
  ∀ (d e : ℕ), 2 ≤ d → 2 * d ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ embed : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
      NegativelyCurved (d := d) embed →
    ∀ μ : Measure M,
      IsInducedVolume (d := d) embed μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ) (δ : ℝ),
      (∀ n, IsLaplaceEigenfunction (d := d) embed (f n) (energy n)) →
      (∀ n : ℕ, (n : ℝ) + 1 ≤ energy n) →
      (∀ n, energy n + 1 ≤ energy (n + 1)) →
      (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
      0 < δ → (∀ n, δ ≤ ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) →
    ∀ m : Measure M, IsProbabilityMeasure m →
      (∀ a : M → ℝ, Continuous a →
        Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds (∫ x, a x ∂m))) →
    ∀ C : ℝ, 1 < C →
      (∀ a : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ a →
        (∀ x, 0 ≤ a x) → ∫ x, a x ∂m ≤ C * ∫ x, a x ∂((μ Set.univ)⁻¹ • μ)) →
      ∀ x₀ : M, ∀ g : M → ℝ,
        ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ g →
        (∀ x, 0 ≤ g x) → tsupport g ⊆ (chartAt (Coordinates d) x₀).source →
        ∫ x, g x ∂m ≤ ∫ x, g x ∂((μ Set.univ)⁻¹ • μ)

theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R2.H1 := by
  intro h1 h2 d e hd M _ _ _ _ _ _ _ _ _ embed hemb hneg μ hvol hpos hfin f energy heig hen hnorm m hm hlim
  by_cases he : 2 * d ≤ e
  · by_cases hl1 : Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0)
    · exact eq_of_l1_tendsto hpos hfin (fun n => (heig n).1.continuous) m hm hlim hl1
    · let ν : Measure M := (μ Set.univ)⁻¹ • μ
      have hν_univ : ν Set.univ = 1 := by
        dsimp only [ν]
        rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
      have : IsProbabilityMeasure ν := ⟨hν_univ⟩
      have : IsProbabilityMeasure m := hm
      obtain ⟨φ, δ, hφ_mono, hδ, hlb, hsp, hgap⟩ := extract_energy_gap_l1_gap hen hl1
      have hlim_φ : ∀ a : M → ℝ, Continuous a →
          Tendsto (fun n => ∫ x, a x * (f (φ n) x) ^ 2 ∂ν) atTop (nhds (∫ x, a x ∂m)) :=
        fun a ha => (hlim a ha).comp hφ_mono.tendsto_atTop
      obtain ⟨C, _, hC⟩ := h1 d e hd he M embed hemb hneg μ hvol hpos hfin
        (fun n => f (φ n)) (fun n => energy (φ n)) δ (fun n => heig (φ n)) hlb hsp
        (fun n => hnorm (φ n)) hδ hgap m hm hlim_φ
      have hglobal : ∀ a : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ a →
          (∀ x, 0 ≤ a x) → ∫ x, a x ∂m ≤ ∫ x, a x ∂ν := by
        by_cases hC1 : 1 < C
        · have hglobC := lift_chart_nonneg_le m ν C hC
          have hloc1 := h2 d e hd he M embed hemb hneg μ hvol hpos hfin
            (fun n => f (φ n)) (fun n => energy (φ n)) δ (fun n => heig (φ n)) hlb hsp
            (fun n => hnorm (φ n)) hδ hgap m hm hlim_φ C hC1 hglobC
          have hlift := lift_chart_nonneg_le m ν 1
            (fun x₀ g hg hgnn hsub => by simpa only [one_mul] using hloc1 x₀ g hg hgnn hsub)
          intro a ha hann
          simpa only [one_mul] using hlift a ha hann
        · push Not at hC1
          have hglobC := lift_chart_nonneg_le m ν C hC
          intro a ha hann
          have hint_nn : 0 ≤ ∫ x, a x ∂ν := integral_nonneg hann
          exact (hglobC a ha hann).trans (by nlinarith)
      exact eq_of_smooth_nonneg_le m ν hglobal
  · exact (chern_kuiper_false hd (by omega) embed hemb hneg).elim

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R3
