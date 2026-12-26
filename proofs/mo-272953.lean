import OMAStatements.S_mo_272953

/-!
# Deterministic forms of a linear chance constraint (mo-272953)

Direct proof of all five conjuncts of `OMA.S_mo_272953.main`:
1. Uniqueness and existence of standard normal upper-tail quantiles via strict antitonicity,
   continuity, and asymptotic limits of `tail`.
2. Second-order cone equivalence when `root S x ≠ 0` by projecting the multivariate Gaussian
   onto `innerSL ℝ x` and standardizing.
3. Strict mean inequality when `root S x = 0` (degenerate Dirac law).
4. Convexity of all Gaussian chance-constraint feasible sets for `ε < 1` if and only if
   `ε < 1 / 2`, with explicit counterexamples at `ε = 1 / 2` (singular covariance) and
   `1 / 2 < ε < 1` (negative quantile).
5. Exponential moment (Chernoff) upper bound via monotonicity of the integral.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace MatrixOrder

section

open OMA.S_mo_272953

private lemma tail_eq_integral (q : ℝ) :
    tail q = ∫ t in Set.Ici q, gaussianPDFReal 0 1 t := by
  rw [tail, Measure.real, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Ici]
  have hnn : ∀ t, 0 ≤ gaussianPDFReal 0 1 t := gaussianPDFReal_nonneg 0 1
  simp_rw [gaussianPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).restrict
    (Eventually.of_forall hnn)]
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici (fun t _ => hnn t))]

private lemma tail_eq_integral_indicator (q : ℝ) :
    tail q = ∫ t : ℝ, (Set.Ici q).indicator (gaussianPDFReal 0 1) t := by
  rw [tail_eq_integral, integral_indicator measurableSet_Ici]

private lemma strictAnti_tail : StrictAnti tail := by
  intro q₁ q₂ hq
  rw [tail_eq_integral q₁, tail_eq_integral q₂]
  have hint : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hsplit : Set.Ici q₁ = Set.Ico q₁ q₂ ∪ Set.Ici q₂ := by
    ext t; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]; constructor
    · intro h; by_cases h2 : t < q₂
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr (le_of_not_gt h2)
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact le_trans hq.le h2
  have hdisj : Disjoint (Set.Ico q₁ q₂) (Set.Ici q₂) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact not_lt_of_ge h2 h1.2
  rw [hsplit, setIntegral_union hdisj measurableSet_Ici hint.restrict hint.restrict]
  have hpos : 0 < ∫ t in Set.Ico q₁ q₂, gaussianPDFReal 0 1 t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall (gaussianPDFReal_nonneg 0 1)) hint.restrict]
    have hsupp : Function.support (gaussianPDFReal 0 1) = Set.univ := by
      ext t; simp [Function.mem_support, (gaussianPDFReal_pos 0 1 t one_ne_zero).ne']
    rw [hsupp, Set.univ_inter, Real.volume_Ico]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hq)
  linarith

private lemma continuous_tail : Continuous tail := by
  rw [continuous_iff_seqContinuous]
  intro u q hu
  change Tendsto (fun n => tail (u n)) atTop (𝓝 (tail q))
  simp_rw [tail_eq_integral_indicator]
  refine tendsto_integral_of_dominated_convergence (gaussianPDFReal 0 1) ?_
    (integrable_gaussianPDFReal 0 1) ?_ ?_
  · intro n
    exact ((stronglyMeasurable_gaussianPDFReal 0 1).indicator
      (measurableSet_Ici (a := u n))).aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact Set.indicator_le_self' (fun _ _ => gaussianPDFReal_nonneg 0 1 _) t
      · exact Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) t
  · have hne : ∀ᵐ t : ℝ ∂volume, t ≠ q := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hev : ∀ᶠ n in atTop, t ∉ Set.Ici (u n) := by
        have := hu.eventually (Ioi_mem_nhds hlt)
        filter_upwards [this] with n hn
        exact not_le_of_gt hn
      have hq' : (Set.Ici q).indicator (gaussianPDFReal 0 1) t = 0 :=
        Set.indicator_of_notMem (not_le_of_gt hlt) _
      rw [hq']
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_notMem hn _).symm)
    · have hev : ∀ᶠ n in atTop, t ∈ Set.Ici (u n) := by
        have := hu.eventually (Iio_mem_nhds hgt)
        filter_upwards [this] with n hn
        exact hn.le
      have hq' : (Set.Ici q).indicator (gaussianPDFReal 0 1) t = gaussianPDFReal 0 1 t :=
        Set.indicator_of_mem hgt.le _
      rw [hq']
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_mem hn _).symm)

private lemma tendsto_tail_atTop : Tendsto tail atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun q => ?_, fun b hb => ?_⟩
  · exact lt_of_lt_of_le ha measureReal_nonneg
  · suffices hseq : Tendsto (fun n : ℕ => tail (n : ℝ)) atTop (𝓝 0) by
      obtain ⟨N, hN⟩ := (hseq.eventually (Iio_mem_nhds hb)).exists
      filter_upwards [eventually_ge_atTop (N : ℝ)] with q hq
      exact lt_of_le_of_lt (strictAnti_tail.antitone hq) hN
    have h0 : (0 : ℝ) = ∫ _t : ℝ, (0 : ℝ) := by simp
    rw [h0]
    simp_rw [tail_eq_integral_indicator]
    refine tendsto_integral_of_dominated_convergence (gaussianPDFReal 0 1) ?_
      (integrable_gaussianPDFReal 0 1) ?_ ?_
    · intro n
      exact ((stronglyMeasurable_gaussianPDFReal 0 1).indicator
        (measurableSet_Ici (a := (n : ℝ)))).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact Set.indicator_le_self' (fun _ _ => gaussianPDFReal_nonneg 0 1 _) t
        · exact Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) t
    · exact Eventually.of_forall fun t => by
        obtain ⟨N, hN⟩ := exists_nat_gt t
        exact tendsto_const_nhds.congr' <| (eventually_ge_atTop N).mono fun n hn => by
          have : t < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
          simp [not_le_of_gt this]

private lemma tendsto_tail_atBot : Tendsto tail atBot (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun q => ?_⟩
  · suffices hseq : Tendsto (fun n : ℕ => tail (-(n : ℝ))) atTop (𝓝 1) by
      obtain ⟨N, hN⟩ := (hseq.eventually (Ioi_mem_nhds ha)).exists
      filter_upwards [eventually_le_atBot (-(N : ℝ))] with q hq
      exact lt_of_lt_of_le hN (strictAnti_tail.antitone hq)
    rw [← integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    simp_rw [tail_eq_integral_indicator]
    refine tendsto_integral_of_dominated_convergence (gaussianPDFReal 0 1) ?_
      (integrable_gaussianPDFReal 0 1) ?_ ?_
    · intro n
      exact ((stronglyMeasurable_gaussianPDFReal 0 1).indicator
        (measurableSet_Ici (a := -(n : ℝ)))).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact Set.indicator_le_self' (fun _ _ => gaussianPDFReal_nonneg 0 1 _) t
        · exact Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) t
    · exact Eventually.of_forall fun t => by
        obtain ⟨N, hN⟩ := exists_nat_gt (-t)
        exact tendsto_const_nhds.congr' <| (eventually_ge_atTop N).mono fun n hn => by
          have : -(n : ℝ) ≤ t := by
            have : -t < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
            linarith
          simp [this]
  · have hle : tail q ≤ 1 := by
      calc tail q ≤ (gaussianReal 0 1).real Set.univ :=
            measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [Measure.real]
    exact lt_of_le_of_lt hle hb

private lemma tail_pos (q : ℝ) : 0 < tail q := by
  obtain ⟨r, hr1, _⟩ :=
    ((eventually_gt_atTop q).and
      (tendsto_tail_atTop.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1)))).exists
  exact lt_of_le_of_lt measureReal_nonneg (strictAnti_tail hr1)

private lemma tail_zero : tail 0 = 1 / 2 := by
  have heven : ∀ t : ℝ, gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t := by
    intro t; simp [gaussianPDFReal_def]
  have h1 : ∫ t in Set.Iio (0 : ℝ), gaussianPDFReal 0 1 t =
      ∫ t in Set.Ici (0 : ℝ), gaussianPDFReal 0 1 t := by
    have hcomp := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := gaussianPDFReal 0 1)
    simp_rw [heven, neg_zero] at hcomp
    rw [setIntegral_congr_set Iio_ae_eq_Iic, ← hcomp, setIntegral_congr_set Ioi_ae_eq_Ici]
  have hsum : (∫ t in Set.Iio (0 : ℝ), gaussianPDFReal 0 1 t) +
      (∫ t in Set.Ici (0 : ℝ), gaussianPDFReal 0 1 t) = 1 := by
    have hunion : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ := Set.Iio_union_Ici
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) := Set.Iio_disjoint_Ici le_rfl
    rw [← setIntegral_union hdisj measurableSet_Ici
      (integrable_gaussianPDFReal 0 1).restrict (integrable_gaussianPDFReal 0 1).restrict,
      hunion, setIntegral_univ, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  rw [tail_eq_integral 0]
  linarith

private lemma tail_unique {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ∃! q : ℝ, tail q = ε := by
  obtain ⟨b, hb⟩ := (tendsto_tail_atTop.eventually (Iio_mem_nhds h0)).exists
  obtain ⟨a, ha⟩ := (tendsto_tail_atBot.eventually (Ioi_mem_nhds h1)).exists
  have hlt : a ≤ b := by
    by_contra h
    push Not at h
    linarith [strictAnti_tail h]
  have hmem : ε ∈ Set.Icc (tail b) (tail a) := ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn tail (Set.Icc a b) := continuous_tail.continuousOn
  obtain ⟨q, _, hq⟩ := intermediate_value_Icc' hlt hcont hmem
  exact ⟨q, hq, fun q' hq' => strictAnti_tail.injective (hq'.trans hq.symm)⟩

private lemma norm_root_sq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖root S x‖ ^ 2 = dotProduct x.ofLp (S.mulVec x.ofLp) := by
  have hsa : IsSelfAdjoint (root S) := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  calc ‖root S x‖ ^ 2
      = ⟪root S x, root S x⟫ := by rw [real_inner_self_eq_norm_sq]
    _ = ⟪x, (ContinuousLinearMap.adjoint (root S)) (root S x)⟫ :=
        (ContinuousLinearMap.adjoint_inner_right (root S) x (root S x)).symm
    _ = ⟪x, (root S) (root S x)⟫ := by rw [hsa.adjoint_eq]
    _ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S * CFC.sqrt S) x⟫ := by
        simp [root, map_mul, ContinuousLinearMap.mul_def]
    _ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) S x⟫ := by
        rw [CFC.sqrt_mul_sqrt_self S hS.nonneg]
    _ = dotProduct x.ofLp (S.mulVec x.ofLp) := by
        exact Matrix.inner_toEuclideanCLM S x x

private lemma map_inner_multivariateGaussian {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian m S).map (fun ξ => ⟪ξ, x⟫) =
      gaussianReal ⟪m, x⟫ (‖root S x‖ ^ 2).toNNReal := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) => ⟪ξ, x⟫) = innerSL ℝ x := by
    ext ξ; simp [real_inner_comm]
  rw [heq, IsGaussian.map_eq_gaussianReal]
  congr 1
  · rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian]
    simp [real_inner_comm]
  · congr 1
    rw [show Var[innerSL ℝ x; multivariateGaussian m S] =
        covarianceBilin (multivariateGaussian m S) x x by
      rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_self (Measurable.aemeasurable <| by fun_prop)]
      rfl]
    rw [covarianceBilin_multivariateGaussian hS, norm_root_sq hS]

private lemma prob_inner_eq_tail {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : root S x ≠ 0) :
    (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} =
      tail ((b - ⟪m, x⟫) / ‖root S x‖) := by
  set σ : ℝ := ‖root S x‖
  have hσ_pos : 0 < σ := norm_pos_iff.mpr hx
  have h1 : (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} =
      ((multivariateGaussian m S).map (fun ξ => ⟪ξ, x⟫)).real (Set.Ici b) := by
    rw [Measure.real, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [h1, map_inner_multivariateGaussian m hS x]
  have h2 : gaussianReal ⟪m, x⟫ (σ ^ 2).toNNReal =
      (gaussianReal 0 1).map (fun z => ⟪m, x⟫ + σ * z) := by
    have hmul : (gaussianReal 0 1).map (fun z => σ * z) =
        gaussianReal 0 (σ ^ 2).toNNReal := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext; simp [Real.toNNReal_of_nonneg (sq_nonneg σ)]
    rw [show (fun z => ⟪m, x⟫ + σ * z) = (fun w => ⟪m, x⟫ + w) ∘ (fun z => σ * z) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hmul, gaussianReal_map_const_add]
    simp
  rw [h2, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
  have hset : (fun z => ⟪m, x⟫ + σ * z) ⁻¹' Set.Ici b = Set.Ici ((b - ⟪m, x⟫) / σ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ici, div_le_iff₀ hσ_pos]
    constructor <;> intro h <;> linarith
  rw [hset]; rfl

private lemma feasible_mem_iff_of_ne_zero {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (b q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : root S x ≠ 0) :
    x ∈ feasible m S b (tail q) ↔ q * ‖root S x‖ ≤ b - ⟪m, x⟫ := by
  have hσ_pos : 0 < ‖root S x‖ := norm_pos_iff.mpr hx
  simp only [feasible, Set.mem_ofPred_eq, prob_inner_eq_tail m hS b x hx]
  rw [strictAnti_tail.le_iff_ge, le_div_iff₀ hσ_pos]

private lemma feasible_mem_iff_of_eq_zero {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (b ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hx : root S x = 0) :
    x ∈ feasible m S b ε ↔ ⟪m, x⟫ < b := by
  have hmeas_eq : (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} =
      (Measure.dirac ⟪m, x⟫).real (Set.Ici b) := by
    have h1 : (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} =
        ((multivariateGaussian m S).map (fun ξ => ⟪ξ, x⟫)).real (Set.Ici b) := by
      rw [Measure.real, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
      rfl
    rw [h1, map_inner_multivariateGaussian m hS x, hx, norm_zero]
    simp [gaussianReal_zero_var]
  change (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} ≤ ε ↔ ⟪m, x⟫ < b
  rw [hmeas_eq, Measure.real, Measure.dirac_apply' _ measurableSet_Ici, Set.indicator_apply]
  simp only [Set.mem_Ici, Pi.one_apply]
  by_cases h : b ≤ ⟪m, x⟫
  · rw [if_pos h, ENNReal.toReal_one]
    constructor <;> intro hc <;> linarith
  · push Not at h
    rw [if_neg (not_le_of_gt h), ENNReal.toReal_zero]
    exact ⟨fun _ => h, fun _ => hε0⟩

theorem OMA.solution : type_of% @OMA.S_mo_272953.main := by
  refine ⟨fun ε h0 h1 => tail_unique h0 h1,
    fun n m S hS b q x hx => feasible_mem_iff_of_ne_zero m hS b q x hx,
    fun n m S hS b ε x hε0 hε1 hx => feasible_mem_iff_of_eq_zero m hS b ε x hε0 hε1 hx,
    ?_, ?_⟩
  · intro ε hε1
    constructor
    · intro hconv
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · -- ε = 1/2: singular covariance counterexample
        let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
        have hS : S.PosSemidef := Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> norm_num
        let m : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
        let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
        let x₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 1]
        have hx₁_ne : root S x₁ ≠ 0 := by
          intro h0
          have := norm_root_sq hS x₁
          rw [h0, norm_zero] at this
          simp [S, x₁, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal] at this
        have hx₂_ne : root S x₂ ≠ 0 := by
          intro h0
          have := norm_root_sq hS x₂
          rw [h0, norm_zero] at this
          simp [S, x₂, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal] at this
        have hx₁ : x₁ ∈ feasible m S 1 (1 / 2) := by
          rw [← tail_zero, feasible_mem_iff_of_ne_zero m hS 1 0 x₁ hx₁_ne]
          simp [m, x₁, PiLp.inner_apply, Fin.sum_univ_two]
        have hx₂ : x₂ ∈ feasible m S 1 (1 / 2) := by
          rw [← tail_zero, feasible_mem_iff_of_ne_zero m hS 1 0 x₂ hx₂_ne]
          simp [m, x₂, PiLp.inner_apply, Fin.sum_univ_two]
        have hz : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ∈ feasible m S 1 (1 / 2) :=
          hconv 2 m S hS 1 hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
        set z := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
        have hz0 : root S z = 0 := by
          have := norm_root_sq hS z
          have hdot : dotProduct z.ofLp (S.mulVec z.ofLp) = 0 := by
            simp [z, S, x₁, x₂, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
          rw [hdot] at this
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        rw [feasible_mem_iff_of_eq_zero m hS 1 (1 / 2) z (by norm_num) (by norm_num) hz0] at hz
        simp [z, m, x₁, x₂, PiLp.inner_apply, Fin.sum_univ_two] at hz
        norm_num at hz
      · -- 1/2 < ε < 1: q < 0, non-convex exterior of a ball
        obtain ⟨q, hq, _⟩ := tail_unique (by linarith) hε1
        have hq_neg : q < 0 := by
          by_contra hnn
          push Not at hnn
          linarith [tail_zero, strictAnti_tail.antitone hnn]
        let S : Matrix (Fin 1) (Fin 1) ℝ := 1
        have hS : S.PosSemidef := Matrix.PosSemidef.one
        let m : EuclideanSpace ℝ (Fin 1) := 0
        let t : ℝ := 1 / (-q)
        have ht_pos : 0 < t := div_pos one_pos (neg_pos.mpr hq_neg)
        let x₁ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t]
        let x₂ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-t]
        have hx₁_norm : ‖root S x₁‖ = t := by
          have hsq := norm_root_sq hS x₁
          have hdot : dotProduct x₁.ofLp (S.mulVec x₁.ofLp) = t * t := by
            simp [S, x₁, dotProduct]
          rw [hdot] at hsq
          nlinarith [norm_nonneg (root S x₁)]
        have hx₂_norm : ‖root S x₂‖ = t := by
          have hsq := norm_root_sq hS x₂
          have hdot : dotProduct x₂.ofLp (S.mulVec x₂.ofLp) = t * t := by
            simp [S, x₂, dotProduct]
          rw [hdot] at hsq
          nlinarith [norm_nonneg (root S x₂)]
        have hx₁_ne : root S x₁ ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hx₁_norm; linarith
        have hx₂_ne : root S x₂ ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hx₂_norm; linarith
        have hqt : q * t = -1 := by
          dsimp [t]; field_simp [hq_neg.ne]
        have hx₁ : x₁ ∈ feasible m S (-1) ε := by
          rw [← hq, feasible_mem_iff_of_ne_zero m hS (-1) q x₁ hx₁_ne, hx₁_norm, hqt]
          simp [m]
        have hx₂ : x₂ ∈ feasible m S (-1) ε := by
          rw [← hq, feasible_mem_iff_of_ne_zero m hS (-1) q x₂ hx₂_ne, hx₂_norm, hqt]
          simp [m]
        have hz : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ∈ feasible m S (-1) ε :=
          hconv 1 m S hS (-1) hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
        have hz_eq : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = 0 := by
          ext i; fin_cases i; simp [x₁, x₂]
        rw [hz_eq, feasible_mem_iff_of_eq_zero m hS (-1) ε 0 (by linarith) hε1 (map_zero _)] at hz
        simp [m] at hz
        linarith
    · intro hlt n m S hS b
      by_cases hε_neg : ε < 0
      · have hempty : feasible m S b ε = ∅ := by
          ext x; simp only [feasible, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_lt_of_le hε_neg measureReal_nonneg
        rw [hempty]; exact convex_empty
      push Not at hε_neg
      rcases eq_or_lt_of_le hε_neg with rfl | hε_pos
      · have heq : feasible m S b 0 = {x | root S x = 0 ∧ ⟪m, x⟫ < b} := by
          ext x; by_cases hx : root S x = 0
          · simp [hx, feasible_mem_iff_of_eq_zero m hS b 0 x le_rfl (by norm_num) hx]
          · simp only [feasible, Set.mem_ofPred_eq, hx, false_and, iff_false, not_le,
              prob_inner_eq_tail m hS b x hx]
            exact tail_pos _
        rw [heq]
        intro x hx y hy a c ha hc hac
        refine ⟨?_, ?_⟩
        · rw [map_add, map_smul, map_smul, hx.1, hy.1, smul_zero, smul_zero, add_zero]
        · rw [inner_add_right, inner_smul_right, inner_smul_right]
          rcases eq_or_lt_of_le ha with rfl | hap
          · have hc1 : c = 1 := by linarith
            subst hc1; simpa using hy.2
          · have h1 := mul_lt_mul_of_pos_left hx.2 hap
            have h2 := mul_le_mul_of_nonneg_left hy.2.le hc
            linarith [show a * b + c * b = b by linear_combination b * hac]
      · -- 0 < ε < 1/2
        obtain ⟨q, hq, _⟩ := tail_unique hε_pos hε1
        have hq_pos : 0 < q := by
          by_contra hle
          push Not at hle
          linarith [tail_zero, strictAnti_tail.antitone hle]
        have hbound : ∀ w ∈ feasible m S b ε, q * ‖root S w‖ ≤ b - ⟪m, w⟫ := by
          intro w hw
          by_cases h0 : root S w = 0
          · rw [feasible_mem_iff_of_eq_zero m hS b ε w hε_pos.le hε1 h0] at hw
            rw [h0, norm_zero, mul_zero]; linarith
          · rw [← hq, feasible_mem_iff_of_ne_zero m hS b q w h0] at hw
            exact hw
        have hstrict : ∀ w ∈ feasible m S b ε, ⟪m, w⟫ < b := by
          intro w hw
          by_cases h0 : root S w = 0
          · exact (feasible_mem_iff_of_eq_zero m hS b ε w hε_pos.le hε1 h0).mp hw
          · have := hbound w hw
            have hpos : 0 < q * ‖root S w‖ := mul_pos hq_pos (norm_pos_iff.mpr h0)
            linarith
        intro x hx y hy a c ha hc hac
        by_cases hz0 : root S (a • x + c • y) = 0
        · rw [feasible_mem_iff_of_eq_zero m hS b ε _ hε_pos.le hε1 hz0]
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          rcases eq_or_lt_of_le ha with rfl | hap
          · have hc1 : c = 1 := by linarith
            subst hc1; simpa using hstrict y hy
          · have h1 := mul_lt_mul_of_pos_left (hstrict x hx) hap
            have h2 := mul_le_mul_of_nonneg_left (hstrict y hy).le hc
            linarith [show a * b + c * b = b by linear_combination b * hac]
        · rw [← hq, feasible_mem_iff_of_ne_zero m hS b q _ hz0]
          have hnorm : ‖root S (a • x + c • y)‖ ≤ a * ‖root S x‖ + c * ‖root S y‖ := by
            rw [map_add, map_smul, map_smul]
            calc ‖a • root S x + c • root S y‖
                ≤ ‖a • root S x‖ + ‖c • root S y‖ := norm_add_le _ _
              _ = a * ‖root S x‖ + c * ‖root S y‖ := by
                  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hc]
          have hlin : b - ⟪m, a • x + c • y⟫ = a * (b - ⟪m, x⟫) + c * (b - ⟪m, y⟫) := by
            rw [inner_add_right, inner_smul_right, inner_smul_right]
            linear_combination b * hac.symm
          rw [hlin]
          nlinarith [hbound x hx, hbound y hy]
  · intro n P _ b ε t x ht hint hbound
    set s : Set (EuclideanSpace ℝ (Fin n)) := {ξ | b ≤ ⟪ξ, x⟫}
    have hs : MeasurableSet s :=
      isClosed_le continuous_const (continuous_id.inner continuous_const) |>.measurableSet
    have hprob : P.real s = ∫ ξ, s.indicator (fun _ => (1 : ℝ)) ξ ∂P := by
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
    have hle : ∫ ξ, s.indicator (fun _ => (1 : ℝ)) ξ ∂P ≤
        ∫ ξ, Real.exp (t * (⟪ξ, x⟫ - b)) ∂P := by
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hs) hint fun ξ => ?_
      by_cases hξ : ξ ∈ s
      · rw [Set.indicator_of_mem hξ]
        exact Real.one_le_exp (mul_nonneg ht.le (sub_nonneg.mpr hξ))
      · rw [Set.indicator_of_notMem hξ]
        exact (Real.exp_pos _).le
    exact (hprob.le.trans hle).trans hbound


end
