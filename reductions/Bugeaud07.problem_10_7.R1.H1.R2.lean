import OMAReductions.R_Bugeaud07_problem_10_7_R1

-- Reduction Bugeaud07.problem_10_7.R1.H1.R2 of step Bugeaud07.problem_10_7.R1.H1
-- Credit: @chelindos-eng

/-!
# Eliminating the non-Pisot condition via boundary exclusion and Pisot convergence

We reduce `Bugeaud07.problem_10_7.R1.H1` to two independent statements:

* `H1` asks only for a non-integer real number `α > M` (for `0 < ε < 1/2`, `2 ≤ M`)
  whose power fractional parts `{α^n}` (`n ≥ 1`) lie in an interval `[c, c + ε/(2α)]`,
  with no mention of `IsPisot`, minimal polynomials, or algebraic integers.
* `H2` is the classical Pisot property that powers of any Pisot number approach
  integers arbitrarily closely modulo `1`.

In `main`, we prove two elementary boundary exclusion lemmas: if `α > 2` is not an
integer and `{α^n} ∈ [c, c + δ]` for all `n ≥ 1`, then neither `c + δ < 1/(2α)` nor
`1 - c < 1/(2α + 1)` can occur. Combining these bounds with `H2` at `η = 1/(8α)` rules
out every Pisot number automatically.
-/

namespace OMA.R_Bugeaud07_problem_10_7_R1_H1_R2

private lemma lower_boundary_exclusion {α c δ : ℝ}
    (hα : 2 < α) (hc : ∀ n : ℕ, 1 ≤ n → Int.fract (α ^ n) ∈ Set.Icc c (c + δ))
    (hupper : c + δ < 1 / (2 * α)) (hnonint : ∀ m : ℤ, α ≠ m) : False := by
  let m : ℤ := ⌊α⌋
  let r : ℝ := α - m
  have hm_le : (m : ℝ) ≤ α := Int.floor_le α
  have hlt_m1 : α < (m : ℝ) + 1 := Int.lt_floor_add_one α
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm_ge_one : (1 : ℝ) ≤ m := by linarith
  have hr_pos : 0 < r := lt_of_le_of_ne (sub_nonneg.mpr hm_le) (fun h => hnonint m (by linarith))
  have hr_lt_one : r < 1 := by linarith
  have hkey : ∀ n : ℕ, 1 ≤ n →
      0 < α ^ n - (m : ℝ) ^ n ∧ α ^ n - (m : ℝ) ^ n ≤ c + δ ∧
      (n : ℝ) * r * (m : ℝ) ^ (n - 1) ≤ α ^ n - (m : ℝ) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp only [Nat.reduceAdd, pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
        have hf : Int.fract (α ^ 1) = r := by rw [pow_one, Int.fract]
        exact ⟨hr_pos, by linarith [(hc 1 (by omega)).2], le_rfl⟩
      | succ j =>
        have hk : 1 ≤ j + 1 := by omega
        obtain ⟨hd_pos, hd_le, hd_lb⟩ := ih hk
        have hrec : α ^ (j + 2) - (m : ℝ) ^ (j + 2) =
            α * (α ^ (j + 1) - (m : ℝ) ^ (j + 1)) + r * (m : ℝ) ^ (j + 1) := by
          simp only [r]; ring
        have hrm_le : r * (m : ℝ) ^ (j + 1) ≤ (m : ℝ) * (α ^ (j + 1) - (m : ℝ) ^ (j + 1)) := by
          have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hk
          have hm_pow_nonneg : 0 ≤ (m : ℝ) ^ j := pow_nonneg hm_pos.le j
          have h1 : r * (m : ℝ) ^ j ≤ ((j + 1 : ℕ) : ℝ) * r * (m : ℝ) ^ j := by
            have := mul_le_mul_of_nonneg_right hj1 (mul_nonneg hr_pos.le hm_pow_nonneg)
            linarith
          have h2 : r * (m : ℝ) ^ j ≤ α ^ (j + 1) - (m : ℝ) ^ (j + 1) := by
            simpa [Nat.add_sub_cancel] using h1.trans hd_lb
          have h3 : (m : ℝ) * (r * (m : ℝ) ^ j) ≤ (m : ℝ) * (α ^ (j + 1) - (m : ℝ) ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left h2 hm_pos.le
          have heq : (m : ℝ) * (r * (m : ℝ) ^ j) = r * (m : ℝ) ^ (j + 1) := by ring
          linarith
        have hlt_one : α ^ (j + 2) - (m : ℝ) ^ (j + 2) < 1 := by
          have h1 : α ^ (j + 2) - (m : ℝ) ^ (j + 2) ≤ (α + m) * (α ^ (j + 1) - (m : ℝ) ^ (j + 1)) := by
            linarith
          have h2 : (α + m) * (α ^ (j + 1) - (m : ℝ) ^ (j + 1)) < (2 * α) * (1 / (2 * α)) :=
            calc (α + m) * (α ^ (j + 1) - (m : ℝ) ^ (j + 1))
                ≤ (2 * α) * (α ^ (j + 1) - (m : ℝ) ^ (j + 1)) := by nlinarith
              _ < (2 * α) * (1 / (2 * α)) :=
                  mul_lt_mul_of_pos_left (hd_le.trans_lt hupper) (by linarith)
          have h3 : (2 * α) * (1 / (2 * α)) = 1 := by field_simp
          linarith
        have hpos' : 0 < α ^ (j + 2) - (m : ℝ) ^ (j + 2) := by
          rw [hrec]; positivity
        have hfract : Int.fract (α ^ (j + 2)) = α ^ (j + 2) - (m : ℝ) ^ (j + 2) := by
          have hz : ((m ^ (j + 2) : ℤ) : ℝ) = (m : ℝ) ^ (j + 2) := by push_cast; rfl
          have hαeq : α ^ (j + 2) = (α ^ (j + 2) - (m : ℝ) ^ (j + 2)) + ((m ^ (j + 2) : ℤ) : ℝ) := by
            rw [hz]; ring
          conv_lhs => rw [hαeq]
          rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hpos'.le, hlt_one⟩]
        have hle' : α ^ (j + 2) - (m : ℝ) ^ (j + 2) ≤ c + δ := by
          rw [← hfract]; exact (hc (j + 2) (by omega)).2
        have hlb' : ((j + 2 : ℕ) : ℝ) * r * (m : ℝ) ^ (j + 1) ≤ α ^ (j + 2) - (m : ℝ) ^ (j + 2) := by
          rw [hrec]
          have hmul : α * (((j + 1 : ℕ) : ℝ) * r * (m : ℝ) ^ j) ≤
              α * (α ^ (j + 1) - (m : ℝ) ^ (j + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            simpa [Nat.add_sub_cancel] using hd_lb
          have hstep : ((j + 1 : ℕ) : ℝ) * r * (m : ℝ) ^ (j + 1) ≤
              α * (((j + 1 : ℕ) : ℝ) * r * (m : ℝ) ^ j) := by
            have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * r * (m : ℝ) ^ j := by positivity
            have heq : ((j + 1 : ℕ) : ℝ) * r * (m : ℝ) ^ (j + 1) =
                (m : ℝ) * (((j + 1 : ℕ) : ℝ) * r * (m : ℝ) ^ j) := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_right hm_le hnn
          push_cast at hmul hstep ⊢
          linarith
        exact ⟨hpos', hle', hlb'⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  have hN1 : 1 ≤ N := by
    have h1r : (1 : ℝ) < 1 / r := by rw [one_lt_div hr_pos]; exact hr_lt_one
    have : (1 : ℝ) < N := h1r.trans hN
    exact_mod_cast this.le
  obtain ⟨_, hle, hlb⟩ := hkey N hN1
  have h1 : (1 : ℝ) < (N : ℝ) * r := (div_lt_iff₀ hr_pos).mp hN
  have h2 : (1 : ℝ) ≤ (m : ℝ) ^ (N - 1) := one_le_pow₀ hm_ge_one
  have h3 : (N : ℝ) * r ≤ (N : ℝ) * r * (m : ℝ) ^ (N - 1) := by nlinarith
  have h4 : c + δ < 1 := by
    have : 1 / (2 * α) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  linarith

private lemma upper_boundary_exclusion {α c δ : ℝ}
    (hα : 2 < α) (hc : ∀ n : ℕ, 1 ≤ n → Int.fract (α ^ n) ∈ Set.Icc c (c + δ))
    (hlower : 1 - c < 1 / (2 * α + 1)) (hnonint : ∀ m : ℤ, α ≠ m) : False := by
  let m : ℤ := ⌈α⌉
  let t : ℝ := (m : ℝ) - α
  have hα_le : α ≤ (m : ℝ) := Int.le_ceil α
  have hm_lt : (m : ℝ) < α + 1 := Int.ceil_lt_add_one α
  have ht_pos : 0 < t := lt_of_le_of_ne (sub_nonneg.mpr hα_le) (fun h => hnonint m (by linarith))
  have ht_lt_one : t < 1 := by linarith
  have hkey : ∀ n : ℕ, 1 ≤ n →
      0 < (m : ℝ) ^ n - α ^ n ∧ (m : ℝ) ^ n - α ^ n ≤ 1 - c ∧
      (n : ℝ) * t * α ^ (n - 1) ≤ (m : ℝ) ^ n - α ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp only [Nat.reduceAdd, pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
        have hf : Int.fract α = 1 - t := by
          have hz : ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 := by push_cast; rfl
          rw [show α = (1 - t) + ((m - 1 : ℤ) : ℝ) by rw [hz]; simp only [t]; ring]
          rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        exact ⟨ht_pos, by
          have h1 := (hc 1 (by omega)).1
          rw [pow_one, hf] at h1
          linarith, le_rfl⟩
      | succ j =>
        have hk : 1 ≤ j + 1 := by omega
        obtain ⟨he_pos, he_le, he_lb⟩ := ih hk
        have hrec : (m : ℝ) ^ (j + 2) - α ^ (j + 2) =
            (m : ℝ) * ((m : ℝ) ^ (j + 1) - α ^ (j + 1)) + t * α ^ (j + 1) := by
          simp only [t]; ring
        have htα_le : t * α ^ (j + 1) ≤ α * ((m : ℝ) ^ (j + 1) - α ^ (j + 1)) := by
          have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hk
          have hα_pow_nonneg : 0 ≤ α ^ j := pow_nonneg (by linarith) j
          have h1 : t * α ^ j ≤ ((j + 1 : ℕ) : ℝ) * t * α ^ j := by
            have := mul_le_mul_of_nonneg_right hj1 (mul_nonneg ht_pos.le hα_pow_nonneg)
            linarith
          have h2 : t * α ^ j ≤ (m : ℝ) ^ (j + 1) - α ^ (j + 1) := by
            simpa [Nat.add_sub_cancel] using h1.trans he_lb
          have h3 : α * (t * α ^ j) ≤ α * ((m : ℝ) ^ (j + 1) - α ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
          have heq : α * (t * α ^ j) = t * α ^ (j + 1) := by ring
          linarith
        have hlt_one : (m : ℝ) ^ (j + 2) - α ^ (j + 2) < 1 := by
          have h1 : (m : ℝ) ^ (j + 2) - α ^ (j + 2) ≤
              ((m : ℝ) + α) * ((m : ℝ) ^ (j + 1) - α ^ (j + 1)) := by
            linarith
          have h2 : ((m : ℝ) + α) * ((m : ℝ) ^ (j + 1) - α ^ (j + 1)) <
              (2 * α + 1) * (1 / (2 * α + 1)) :=
            calc ((m : ℝ) + α) * ((m : ℝ) ^ (j + 1) - α ^ (j + 1))
                ≤ (2 * α + 1) * ((m : ℝ) ^ (j + 1) - α ^ (j + 1)) := by nlinarith
              _ < (2 * α + 1) * (1 / (2 * α + 1)) :=
                  mul_lt_mul_of_pos_left (he_le.trans_lt hlower) (by linarith)
          have h3 : (2 * α + 1) * (1 / (2 * α + 1)) = 1 := by field_simp
          linarith
        have hpos' : 0 < (m : ℝ) ^ (j + 2) - α ^ (j + 2) := by
          rw [hrec]; positivity
        have hfract : Int.fract (α ^ (j + 2)) = 1 - ((m : ℝ) ^ (j + 2) - α ^ (j + 2)) := by
          have hz : ((m ^ (j + 2) - 1 : ℤ) : ℝ) = (m : ℝ) ^ (j + 2) - 1 := by push_cast; rfl
          have hαeq : α ^ (j + 2) = (1 - ((m : ℝ) ^ (j + 2) - α ^ (j + 2))) +
              ((m ^ (j + 2) - 1 : ℤ) : ℝ) := by rw [hz]; ring
          conv_lhs => rw [hαeq]
          rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        have hle' : (m : ℝ) ^ (j + 2) - α ^ (j + 2) ≤ 1 - c := by
          have := (hc (j + 2) (by omega)).1
          linarith
        have hlb' : ((j + 2 : ℕ) : ℝ) * t * α ^ (j + 1) ≤ (m : ℝ) ^ (j + 2) - α ^ (j + 2) := by
          rw [hrec]
          have hmul : (m : ℝ) * (((j + 1 : ℕ) : ℝ) * t * α ^ j) ≤
              (m : ℝ) * ((m : ℝ) ^ (j + 1) - α ^ (j + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            simpa [Nat.add_sub_cancel] using he_lb
          have hstep : ((j + 1 : ℕ) : ℝ) * t * α ^ (j + 1) ≤
              (m : ℝ) * (((j + 1 : ℕ) : ℝ) * t * α ^ j) := by
            have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * t * α ^ j := by positivity
            have heq : ((j + 1 : ℕ) : ℝ) * t * α ^ (j + 1) =
                α * (((j + 1 : ℕ) : ℝ) * t * α ^ j) := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_right hα_le hnn
          push_cast at hmul hstep ⊢
          linarith
        exact ⟨hpos', hle', hlb'⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
  have hN1 : 1 ≤ N := by
    have h1t : (1 : ℝ) < 1 / t := by rw [one_lt_div ht_pos]; exact ht_lt_one
    have : (1 : ℝ) < N := h1t.trans hN
    exact_mod_cast this.le
  obtain ⟨_, hle, hlb⟩ := hkey N hN1
  have h1 : (1 : ℝ) < (N : ℝ) * t := (div_lt_iff₀ ht_pos).mp hN
  have h2 : (1 : ℝ) ≤ α ^ (N - 1) := one_le_pow₀ (by linarith)
  have h3 : (N : ℝ) * t ≤ (N : ℝ) * t * α ^ (N - 1) := by nlinarith
  have h4 : 1 - c < 1 := by
    have : 1 / (2 * α + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  linarith

/-- Non-integer confinement for small tolerance and large threshold, without `IsPisot`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ M : ℝ, 2 ≤ M →
    ∃ α : ℝ, M < α ∧ (∀ m : ℤ, α ≠ m) ∧
      ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → Int.fract (α ^ n) ∈ Set.Icc c (c + ε / (2 * α))

/-- Powers of any Pisot number come arbitrarily close to integers modulo `1`. -/
def H2 : Prop :=
  ∀ α : ℝ, IsPisot α → ∀ η : ℝ, 0 < η →
    ∃ N : ℕ, 1 ≤ N ∧ (Int.fract (α ^ N) < η ∨ 1 - η < Int.fract (α ^ N))

theorem main : H1 → H2 → OMA.R_Bugeaud07_problem_10_7_R1.H1 := by
  intro h1 h2 ε hε M
  let ε' : ℝ := min ε (1 / 4)
  let M' : ℝ := max M 2
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'lt : ε' < 1 / 2 := (min_le_right ε (1 / 4)).trans_lt (by norm_num)
  have hM'ge : 2 ≤ M' := le_max_right M 2
  obtain ⟨α, hM'α, hnonint, c, hc⟩ := h1 ε' hε'pos hε'lt M' hM'ge
  have hα2 : 2 < α := hM'ge.trans_lt hM'α
  have hαpos : 0 < α := by linarith
  have hMα : M < α := (le_max_left M 2).trans_lt hM'α
  have hnp : ¬ IsPisot α := by
    intro hp
    obtain ⟨N, hN, hnear⟩ := h2 α hp (1 / (8 * α)) (by positivity)
    have hδ : ε' / (2 * α) ≤ 1 / (8 * α) := by
      have : ε' ≤ 1 / 4 := min_le_right ε (1 / 4)
      rw [show (1 : ℝ) / (8 * α) = (1 / 4) / (2 * α) by ring]
      exact div_le_div_of_nonneg_right this (by linarith)
    rcases hnear with hlo | hhi
    · have hcN := (hc N hN).1
      have hcd : c + ε' / (2 * α) < 1 / (2 * α) := by
        have h1 : c + ε' / (2 * α) < 1 / (4 * α) := by
          calc c + ε' / (2 * α) < 1 / (8 * α) + 1 / (8 * α) := by linarith
            _ = 1 / (4 * α) := by ring
        have h2 : 1 / (4 * α) < 1 / (2 * α) := by
          apply div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
        exact h1.trans h2
      exact lower_boundary_exclusion hα2 hc hcd hnonint
    · have hcN := (hc N hN).2
      have h1c : 1 - c < 1 / (2 * α + 1) := by
        have h1 : 1 - c < 1 / (4 * α) := by
          calc 1 - c < 1 / (8 * α) + 1 / (8 * α) := by linarith
            _ = 1 / (4 * α) := by ring
        have h2 : 1 / (4 * α) < 1 / (2 * α + 1) := by
          apply div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
        exact h1.trans h2
      exact upper_boundary_exclusion hα2 hc h1c hnonint
  refine ⟨α, hMα, hnp, c, fun n hn => ?_⟩
  obtain ⟨hlo, hhi⟩ := hc n hn
  refine ⟨hlo, ?_⟩
  have hle : ε' / (2 * α) ≤ ε / (2 * α) :=
    div_le_div_of_nonneg_right (min_le_left ε (1 / 4)) (by linarith)
  linarith

end OMA.R_Bugeaud07_problem_10_7_R1_H1_R2
