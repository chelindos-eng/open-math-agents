import OMAReductions.R_wp_spectral_gap_conjecture_R1

-- Reduction wp-spectral-gap-conjecture.R1.H1.R2 of step wp-spectral-gap-conjecture.R1.H1
-- Credit: @chelindos-eng

namespace OMA.R_wp_spectral_gap_conjecture_R1_H1_R2

open Filter MeasureTheory OMA.S_wp_spectral_gap_conjecture
open scoped Matrix BigOperators

noncomputable section

local instance : MeasurableSpace SU2 := borel SU2

local instance : BorelSpace SU2 := ⟨rfl⟩

local instance : IsTopologicalGroup SU2 where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

private lemma abs_entry_le_one {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ SU2) (i j : Fin 2) :
    ‖A i j‖ ≤ 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B i i) hu
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Fin.sum_univ_two] at h
  have h' : Complex.normSq (A i 0) + Complex.normSq (A i 1) = 1 := by
    apply Complex.ofReal_inj.mp
    simpa only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj, starRingEnd_apply] using h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h'
  fin_cases j
  · change ‖A i 0‖ ≤ 1
    nlinarith [sq_nonneg ‖A i 1‖, norm_nonneg (A i 0)]
  · change ‖A i 1‖ ≤ 1
    nlinarith [sq_nonneg ‖A i 0‖, norm_nonneg (A i 1)]

private theorem compact_su2 : CompactSpace SU2 := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsClosed (SU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    change IsClosed ((Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∩
      (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det) ⁻¹' {1})
    exact isClosed_unitary.inter (isClosed_singleton.preimage (by fun_prop))
  apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset hc
  intro A hA i j
  simpa [Metric.mem_closedBall, dist_zero_right] using abs_entry_le_one hA i j

local instance : CompactSpace SU2 := compact_su2

private lemma cInt (μ : Measure SU2) [IsFiniteMeasure μ] {f : SU2 → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private def step (U : Fin 2 → SU2) : Fin 4 → SU2
  | 0 => U 0
  | 1 => (U 0)⁻¹
  | 2 => U 1
  | 3 => (U 1)⁻¹

private def wordProd (U : Fin 2 → SU2) {k : ℕ} (w : Fin k → Fin 4) : SU2 :=
  ((List.finRange k).map (fun i => step U (w i))).prod

private lemma wordProd_zero (U : Fin 2 → SU2) (w : Fin 0 → Fin 4) :
    wordProd U w = 1 := by
  simp [wordProd]

private lemma wordProd_cons (U : Fin 2 → SU2) {k : ℕ} (a : Fin 4) (w : Fin k → Fin 4) :
    wordProd U (Fin.cons a w) = step U a * wordProd U w := by
  simp [wordProd, List.finRange_succ, List.map_map, Function.comp_def]

private def avgOp (U : Fin 2 → SU2) (f : ContinuousMap SU2 ℝ) : ContinuousMap SU2 ℝ :=
  ⟨fun x => (4 : ℝ)⁻¹ * ∑ a : Fin 4, f (step U a * x), by fun_prop⟩


private lemma avgOp_sub (U : Fin 2 → SU2) (f g : ContinuousMap SU2 ℝ) :
    avgOp U (f - g) = avgOp U f - avgOp U g := by
  ext x
  simp only [avgOp, ContinuousMap.coe_mk, ContinuousMap.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib]

private lemma avgOp_iter_sub (U : Fin 2 → SU2) (k : ℕ) (f g : ContinuousMap SU2 ℝ) :
    (avgOp U)^[k] (f - g) = (avgOp U)^[k] f - (avgOp U)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, avgOp_sub]

private lemma avgOp_iter_apply (U : Fin 2 → SU2) (k : ℕ) (f : ContinuousMap SU2 ℝ) (x : SU2) :
    (avgOp U)^[k] f x = (4 : ℝ)⁻¹ ^ k * ∑ w : Fin k → Fin 4, f (wordProd U w * x) := by
  induction k generalizing f x with
  | zero =>
    simp [wordProd_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [avgOp, ContinuousMap.coe_mk]
    calc
      (4 : ℝ)⁻¹ ^ k * ∑ w : Fin k → Fin 4,
            (4 : ℝ)⁻¹ * ∑ a : Fin 4, f (step U a * (wordProd U w * x))
          = (4 : ℝ)⁻¹ ^ (k + 1) *
              ∑ p : Fin 4 × (Fin k → Fin 4), f (wordProd U (Fin.cons p.1 p.2) * x) := by
            rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ, Fintype.sum_prod_type]
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro w _
            apply Finset.sum_congr rfl
            intro a _
            rw [wordProd_cons, mul_assoc]
      _ = (4 : ℝ)⁻¹ ^ (k + 1) * ∑ v : Fin (k + 1) → Fin 4, f (wordProd U v * x) := by
            congr 1
            exact Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 4))
              (fun v => f (wordProd U v * x))

private lemma sq_sum_fin4_le (g : Fin 4 → ℝ) :
    (∑ a : Fin 4, g a) ^ 2 ≤ 4 * ∑ a : Fin 4, (g a) ^ 2 := by
  simp only [Fin.sum_univ_four]
  nlinarith [sq_nonneg (g 0 - g 1), sq_nonneg (g 0 - g 2), sq_nonneg (g 0 - g 3),
    sq_nonneg (g 1 - g 2), sq_nonneg (g 1 - g 3), sq_nonneg (g 2 - g 3)]

private lemma integral_sq_avgOp_le (μ : Measure SU2) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ]
    (U : Fin 2 → SU2) (f : ContinuousMap SU2 ℝ) :
    ∫ x, (avgOp U f x) ^ 2 ∂μ ≤ ∫ x, (f x) ^ 2 ∂μ := by
  have hpt : ∀ x, (avgOp U f x) ^ 2 ≤ (4 : ℝ)⁻¹ * ∑ a : Fin 4, (f (step U a * x)) ^ 2 := by
    intro x
    simp only [avgOp, ContinuousMap.coe_mk, mul_pow]
    have h := sq_sum_fin4_le (fun a => f (step U a * x))
    nlinarith
  calc
    ∫ x, (avgOp U f x) ^ 2 ∂μ
        ≤ ∫ x, (4 : ℝ)⁻¹ * ∑ a : Fin 4, (f (step U a * x)) ^ 2 ∂μ :=
          integral_mono (cInt μ (by fun_prop)) (cInt μ (by fun_prop)) hpt
    _ = (4 : ℝ)⁻¹ * ∑ a : Fin 4, ∫ x, (f (step U a * x)) ^ 2 ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun a _ => cInt μ (by fun_prop)]
    _ = (4 : ℝ)⁻¹ * ∑ _a : Fin 4, ∫ x, (f x) ^ 2 ∂μ := by
          congr 1
          exact Finset.sum_congr rfl fun a _ =>
            integral_mul_left_eq_self (μ := μ) (fun x => (f x) ^ 2) (step U a)
    _ = ∫ x, (f x) ^ 2 ∂μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

private lemma integral_sq_avgOp_iter_le (μ : Measure SU2) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ]
    (U : Fin 2 → SU2) (k : ℕ) (f : ContinuousMap SU2 ℝ) :
    ∫ x, ((avgOp U)^[k] f x) ^ 2 ∂μ ≤ ∫ x, (f x) ^ 2 ∂μ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (integral_sq_avgOp_le μ U _).trans ih

private lemma integral_sq_sub_avgOp_le (μ : Measure SU2) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ]
    (U : Fin 2 → SU2) (f : ContinuousMap SU2 ℝ) :
    ∫ x, (f x - avgOp U f x) ^ 2 ∂μ ≤
      (2 : ℝ)⁻¹ * ∑ j : Fin 2, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ := by
  have hpt : ∀ x, (f x - avgOp U f x) ^ 2 ≤
      (4 : ℝ)⁻¹ * ∑ a : Fin 4, (f (step U a * x) - f x) ^ 2 := by
    intro x
    have hrewrite : f x - avgOp U f x = (4 : ℝ)⁻¹ * ∑ a : Fin 4, (f x - f (step U a * x)) := by
      simp only [avgOp, ContinuousMap.coe_mk, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hrewrite, mul_pow]
    have h := sq_sum_fin4_le (fun a => f x - f (step U a * x))
    have hsq : ∑ a : Fin 4, (f x - f (step U a * x)) ^ 2 =
        ∑ a : Fin 4, (f (step U a * x) - f x) ^ 2 :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [hsq] at h
    nlinarith
  have hinv (g : SU2) : ∫ x, (f (g⁻¹ * x) - f x) ^ 2 ∂μ = ∫ x, (f (g * x) - f x) ^ 2 ∂μ := by
    have h := integral_mul_left_eq_self (μ := μ) (fun x => (f (g⁻¹ * x) - f x) ^ 2) g
    have heq : ∀ x, (f (g⁻¹ * (g * x)) - f (g * x)) ^ 2 = (f (g * x) - f x) ^ 2 := fun x => by
      rw [← mul_assoc, inv_mul_cancel, one_mul]; ring
    simp_rw [heq] at h
    exact h.symm
  calc
    ∫ x, (f x - avgOp U f x) ^ 2 ∂μ
        ≤ ∫ x, (4 : ℝ)⁻¹ * ∑ a : Fin 4, (f (step U a * x) - f x) ^ 2 ∂μ :=
          integral_mono (cInt μ (by fun_prop)) (cInt μ (by fun_prop)) hpt
    _ = (4 : ℝ)⁻¹ * ∑ a : Fin 4, ∫ x, (f (step U a * x) - f x) ^ 2 ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun a _ => cInt μ (by fun_prop)]
    _ = (2 : ℝ)⁻¹ * ∑ j : Fin 2, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ := by
          simp only [Fin.sum_univ_four, Fin.sum_univ_two, step, hinv]
          ring

private lemma inner_sq_le_mul_l2 (μ : Measure SU2) [IsFiniteMeasure μ]
    (f g : ContinuousMap SU2 ℝ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  have hquad (t : ℝ) :
      0 ≤ (∫ x, (f x) ^ 2 ∂μ) - 2 * t * (∫ x, f x * g x ∂μ) + t ^ 2 * (∫ x, (g x) ^ 2 ∂μ) := by
    have h : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : ∀ x, (f x - t * g x) ^ 2 =
        ((f x) ^ 2 - 2 * t * (f x * g x)) + t ^ 2 * (g x) ^ 2 := fun _ => by ring
    simp_rw [hexp] at h
    rwa [integral_add (cInt μ (by fun_prop)) (cInt μ (by fun_prop)),
      integral_sub (cInt μ (by fun_prop)) (cInt μ (by fun_prop)),
      integral_const_mul, integral_const_mul] at h
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, (g x) ^ 2 ∂μ
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  by_cases hC0 : C = 0
  · have hlin : ∀ t : ℝ, 0 ≤ A - 2 * t * B := fun t => by simpa [hC0] using hquad t
    by_cases hB0 : B = 0
    · simp [hB0, hC0]
    · exfalso
      have h := hlin ((A + 1) / (2 * B))
      have heq : A - 2 * ((A + 1) / (2 * B)) * B = -1 := by field_simp; ring
      linarith
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have h := hquad (B / C)
    have heq : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp; ring
    nlinarith [mul_nonneg hCpos.le h]

private lemma l2_add_le (μ : Measure SU2) [IsFiniteMeasure μ]
    (f g : ContinuousMap SU2 ℝ) :
    Real.sqrt (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) + Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, (g x) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hprod : ∫ x, f x * g x ∂μ ≤ Real.sqrt A * Real.sqrt B := by
    have hsq : (∫ x, f x * g x ∂μ) ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
      exact inner_sq_le_mul_l2 μ f g
    by_cases hp : 0 ≤ ∫ x, f x * g x ∂μ
    · exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · exact (le_of_lt (lt_of_not_ge hp)).trans
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsq : ∫ x, (f x + g x) ^ 2 ∂μ ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have hexp : ∀ x, (f x + g x) ^ 2 = (f x) ^ 2 + 2 * (f x * g x) + (g x) ^ 2 := fun _ => by ring
    simp_rw [hexp]
    rw [integral_add (cInt μ (by fun_prop)) (cInt μ (by fun_prop)),
      integral_add (cInt μ (by fun_prop)) (cInt μ (by fun_prop)),
      integral_const_mul, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at this

private lemma l2_sub_avgOp_iter_le (μ : Measure SU2) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ]
    (U : Fin 2 → SU2) (k : ℕ) (f : ContinuousMap SU2 ℝ) :
    Real.sqrt (∫ x, (f x - (avgOp U)^[k] f x) ^ 2 ∂μ) ≤
      (k : ℝ) * Real.sqrt (∫ x, (f x - avgOp U f x) ^ 2 ∂μ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    push_cast
    have hsplit : ∀ x, f x - (avgOp U)^[k + 1] f x =
        (f x - (avgOp U)^[k] f x) + ((avgOp U)^[k] (f - avgOp U f) x) := by
      intro x
      rw [Function.iterate_succ_apply, avgOp_iter_sub]
      simp only [ContinuousMap.sub_apply]
      ring
    simp_rw [hsplit]
    have htri := l2_add_le μ (f - (avgOp U)^[k] f) ((avgOp U)^[k] (f - avgOp U f))
    have hcon := Real.sqrt_le_sqrt (integral_sq_avgOp_iter_le μ U k (f - avgOp U f))
    simp only [ContinuousMap.sub_apply] at htri hcon
    linarith

private theorem hasSpectralGap_of_iter_contraction
    (μ : Measure SU2) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ]
    (U : Fin 2 → SU2) (k : ℕ) (hk : 1 ≤ k)
    (hcontract : ∀ f : ContinuousMap SU2 ℝ, (∫ x, f x ∂μ) = 0 →
      ∫ x, ((4 : ℝ)⁻¹ ^ k * ∑ w : Fin k → Fin 4, f (wordProd U w * x)) ^ 2 ∂μ ≤
        (1 / 4 : ℝ) * ∫ x, (f x) ^ 2 ∂μ) :
    HasSpectralGap μ U := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  refine ⟨1 / (2 * (k : ℝ) ^ 2), by positivity, ?_⟩
  intro f hf
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, (f x - avgOp U f x) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hTk : ∫ x, ((avgOp U)^[k] f x) ^ 2 ∂μ ≤ (1 / 4 : ℝ) * A := by
    have heq : (fun x => ((avgOp U)^[k] f x) ^ 2) =
        fun x => ((4 : ℝ)⁻¹ ^ k * ∑ w : Fin k → Fin 4, f (wordProd U w * x)) ^ 2 := by
      funext x; rw [avgOp_iter_apply]
    rw [heq]
    exact hcontract f hf
  have hsqrt_Tk : Real.sqrt (∫ x, ((avgOp U)^[k] f x) ^ 2 ∂μ) ≤ (1 / 2 : ℝ) * Real.sqrt A := by
    have h := Real.sqrt_le_sqrt hTk
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num] at h
  have htri : Real.sqrt A ≤
      Real.sqrt (∫ x, (f x - (avgOp U)^[k] f x) ^ 2 ∂μ) +
        Real.sqrt (∫ x, ((avgOp U)^[k] f x) ^ 2 ∂μ) := by
    have h := l2_add_le μ (f - (avgOp U)^[k] f) ((avgOp U)^[k] f)
    simpa only [ContinuousMap.sub_apply, sub_add_cancel] using h
  have hiter : Real.sqrt (∫ x, (f x - (avgOp U)^[k] f x) ^ 2 ∂μ) ≤ (k : ℝ) * Real.sqrt B :=
    l2_sub_avgOp_iter_le μ U k f
  have hhalf : (1 / 2 : ℝ) * Real.sqrt A ≤ (k : ℝ) * Real.sqrt B := by linarith
  have hsq : (1 / 4 : ℝ) * A ≤ (k : ℝ) ^ 2 * B := by
    have h := mul_self_le_mul_self (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hhalf
    have h1 : (1 / 2 * Real.sqrt A) * (1 / 2 * Real.sqrt A) = (1 / 4) * A := by
      nlinarith [Real.mul_self_sqrt hA]
    have h2 : ((k : ℝ) * Real.sqrt B) * ((k : ℝ) * Real.sqrt B) = (k : ℝ) ^ 2 * B := by
      nlinarith [Real.mul_self_sqrt hB]
    linarith
  have hstep := integral_sq_sub_avgOp_le μ U f
  have hk2pos : (0 : ℝ) < 2 * (k : ℝ) ^ 2 := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hk2pos]
  nlinarith [mul_le_mul_of_nonneg_left hstep (sq_nonneg (k : ℝ))]

/-- Positive normalized Haar measure of almost-Diophantine pairs in SU(2)
(Benoist-de Saxce, Invent. Math. 205 (2016)): pairs whose n-step symmetric
simple random walk avoids exponentially small neighborhoods of every proper
closed subgroup of SU(2). -/
def H1 : Prop :=
  open scoped Classical in
  ∀ μ : Measure SU2, μ.IsHaarMeasure → IsProbabilityMeasure μ →
    0 < (Measure.pi (fun _ : Fin 2 => μ))
      {U : Fin 2 → SU2 |
        ∃ C₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ ∃ N : ℕ,
          ∀ n : ℕ, N ≤ n →
            ∀ H : Subgroup SU2, IsClosed (H : Set SU2) → (H : Set SU2) ≠ Set.univ →
              ((Finset.univ.filter (fun w : Fin n → Fin 4 =>
                ∃ h ∈ H, ∀ i j : Fin 2,
                  ‖((((List.finRange n).map (fun r =>
                    match w r with
                    | 0 => U 0
                    | 1 => (U 0)⁻¹
                    | 2 => U 1
                    | 3 => (U 1)⁻¹)).prod : SU2) :
                    Matrix (Fin 2) (Fin 2) ℂ) i j -
                    (h : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤
                    Real.exp (-C₁ * (n : ℝ)))).card : ℝ) ≤
                (4 : ℝ) ^ n * Real.exp (-c₂ * (n : ℝ))}

/-- Benoist-de Saxce (2016) spectral-gap theorem specialized to SU(2):
every almost-Diophantine pair has some step count k ≥ 1 for which the
k-step symmetric random-walk operator contracts mean-zero continuous
functions in L² by a factor of at most 1/2. -/
def H2 : Prop :=
  open scoped Classical in
  ∀ μ : Measure SU2, μ.IsHaarMeasure → IsProbabilityMeasure μ →
    ∀ U : Fin 2 → SU2,
      (∃ C₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ ∃ N : ℕ,
        ∀ n : ℕ, N ≤ n →
          ∀ H : Subgroup SU2, IsClosed (H : Set SU2) → (H : Set SU2) ≠ Set.univ →
            ((Finset.univ.filter (fun w : Fin n → Fin 4 =>
              ∃ h ∈ H, ∀ i j : Fin 2,
                ‖((((List.finRange n).map (fun r =>
                  match w r with
                  | 0 => U 0
                  | 1 => (U 0)⁻¹
                  | 2 => U 1
                  | 3 => (U 1)⁻¹)).prod : SU2) :
                  Matrix (Fin 2) (Fin 2) ℂ) i j -
                  (h : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤
                  Real.exp (-C₁ * (n : ℝ)))).card : ℝ) ≤
              (4 : ℝ) ^ n * Real.exp (-c₂ * (n : ℝ))) →
      ∃ k : ℕ, 1 ≤ k ∧
        ∀ f : ContinuousMap SU2 ℝ, (∫ x, f x ∂μ) = 0 →
          (∫ x, ((4 : ℝ)⁻¹ ^ k * ∑ w : Fin k → Fin 4,
            f (((List.finRange k).map (fun r =>
              match w r with
              | 0 => U 0
              | 1 => (U 0)⁻¹
              | 2 => U 1
              | 3 => (U 1)⁻¹)).prod * x)) ^ 2 ∂μ) ≤
            (1 / 4 : ℝ) * ∫ x, (f x) ^ 2 ∂μ

theorem main : H1 → H2 → OMA.R_wp_spectral_gap_conjecture_R1.H1 := by
  intro hpos hgap μ hHaar hProb
  letI : μ.IsHaarMeasure := hHaar
  letI : IsProbabilityMeasure μ := hProb
  refine lt_of_lt_of_le (hpos μ hHaar hProb) (measure_mono ?_)
  intro U hU
  obtain ⟨k, hk, hcontract⟩ := hgap μ hHaar hProb U hU
  exact hasSpectralGap_of_iter_contraction μ U k hk hcontract

end

end OMA.R_wp_spectral_gap_conjecture_R1_H1_R2
