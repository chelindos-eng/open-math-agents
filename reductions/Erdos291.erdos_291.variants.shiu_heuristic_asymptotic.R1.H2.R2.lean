import OMAReductions.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1

-- Reduction Erdos291.erdos_291.variants.shiu_heuristic_asymptotic.R1.H2.R2 of step Erdos291.erdos_291.variants.shiu_heuristic_asymptotic.R1.H2
-- Credit: @chelindos-eng

/-
# Lossless reduction of H2 (Shiu's `x / log x` heuristic asymptotic for Erdős Problem 291)

This reduction eliminates three pieces of structure unconditionally inside `main`:
1. Replaces the factorial-quotient divisibility `p ∣ ∑_{i=1}^m m!/i` with the pure
   `ZMod p` harmonic sum condition `(∑_{i=1}^m (i : ZMod p)⁻¹) ≠ 0`.
2. Eliminates `p = 2` (leading base-2 digit is always `1`) and all primes `p > n / 5`
   for `n ≥ 44` (since the leading base-`p` digits `1, 2, 3, 4` have factorial harmonic
   numerators `1, 3, 11, 50`, none of which yield obstructions for `n ≥ 44`).
3. Splits the two-sided asymptotic into independent lower-bound (`H1`) and upper-bound
   (`H2`) hypotheses on `Finset.Icc 44 x`, absorbing `[1, 43]` into the upper constant.
-/

namespace OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1_H2_R2

private theorem digit_lt (n p : ℕ) (hp : p.Prime) : n / p ^ Nat.log p n < p := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_succ']
  exact Nat.lt_pow_succ_log_self hp.one_lt n

private theorem digit_pos (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) : 1 ≤ n / p ^ Nat.log p n := by
  refine (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).2 ?_
  simpa using Nat.pow_log_le_self p (Nat.ne_of_gt (lt_of_lt_of_le hp.pos hpn))

private theorem harmonic_dvd_iff_zmod_inv_sum_eq_zero (p m : ℕ) (hp : p.Prime) (hm : m < p) :
    p ∣ ∑ i ∈ Finset.Icc 1 m, m.factorial / i ↔
      (∑ i ∈ Finset.Icc 1 m, (i : ZMod p)⁻¹) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  have hcast :
      ((∑ i ∈ Finset.Icc 1 m, m.factorial / i : ℕ) : ZMod p) =
        (m.factorial : ZMod p) * ∑ i ∈ Finset.Icc 1 m, (i : ZMod p)⁻¹ := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.1 hi
    have hi_ne : (i : ZMod p) ≠ 0 := by
      intro hzero
      have hdvd : p ∣ i := (ZMod.natCast_eq_zero_iff i p).1 hzero
      exact absurd (Nat.le_of_dvd hi1 hdvd) (by omega)
    have hmul : (i : ZMod p) * ((m.factorial / i : ℕ) : ZMod p) = (m.factorial : ZMod p) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_factorial hi1 him)]
    calc
      ((m.factorial / i : ℕ) : ZMod p)
          = (i : ZMod p)⁻¹ * ((i : ZMod p) * ((m.factorial / i : ℕ) : ZMod p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hi_ne, one_mul]
      _ = (m.factorial : ZMod p) * (i : ZMod p)⁻¹ := by rw [hmul, mul_comm]
  rw [hcast]
  have hfact_ne : (m.factorial : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ m.factorial := (ZMod.natCast_eq_zero_iff m.factorial p).1 hzero
    rw [hp.dvd_factorial] at hdvd
    omega
  simp [hfact_ne]

private theorem not_dvd_two (n : ℕ) (hn : 2 ≤ n) :
    ¬ 2 ∣ ∑ i ∈ Finset.Icc 1 (n / 2 ^ Nat.log 2 n),
      (n / 2 ^ Nat.log 2 n).factorial / i := by
  have h1 : 1 ≤ n / 2 ^ Nat.log 2 n := digit_pos n 2 Nat.prime_two hn
  have h2 : n / 2 ^ Nat.log 2 n < 2 := digit_lt n 2 Nat.prime_two
  have hm : n / 2 ^ Nat.log 2 n = 1 := by omega
  rw [hm]
  decide

private theorem not_dvd_large_prime (n p : ℕ) (hn : 44 ≤ n) (hp : p.Prime)
    (hpn : p ≤ n) (hlt : n < 5 * p) :
    ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
      (n / p ^ Nat.log p n).factorial / i := by
  have hp11 : 11 ≤ p := by
    by_contra h
    push Not at h
    have hp9 : 9 ≤ p := by omega
    interval_cases p <;> norm_num at hp
  have hnp2 : n < p ^ 2 := by nlinarith
  have hlog : Nat.log p n = 1 := by
    refine le_antisymm ?_ ?_
    · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega : n ≠ 0) hnp2)
    · exact Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
  rw [hlog, pow_one]
  have hm1 : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa using hpn)
  have hm4 : n / p ≤ 4 := by
    have : n / p < 5 := (Nat.div_lt_iff_lt_mul hp.pos).2 hlt
    omega
  set m := n / p with hm_def
  interval_cases m
  · have hsum : ∑ i ∈ Finset.Icc 1 1, (1 : ℕ).factorial / i = 1 := by decide
    rw [hsum]
    exact hp.not_dvd_one
  · have hsum : ∑ i ∈ Finset.Icc 1 2, (2 : ℕ).factorial / i = 3 := by decide
    rw [hsum]
    intro hdvd
    have : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  · have hsum : ∑ i ∈ Finset.Icc 1 3, (3 : ℕ).factorial / i = 11 := by decide
    rw [hsum]
    intro hdvd
    have hp_eq : p = 11 := by
      have : p ≤ 11 := Nat.le_of_dvd (by decide) hdvd
      omega
    subst hp_eq
    omega
  · have hsum : ∑ i ∈ Finset.Icc 1 4, (4 : ℕ).factorial / i = 50 := by decide
    rw [hsum]
    intro hdvd
    have h50 : 50 = 2 * 5 ^ 2 := by norm_num
    rw [h50, hp.dvd_mul] at hdvd
    rcases hdvd with h2 | h5
    · have : p ≤ 2 := Nat.le_of_dvd (by decide) h2
      omega
    · have : p ≤ 5 := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5)
      omega

private theorem good_iff_reduced (n : ℕ) (hn : 44 ≤ n) :
    (∀ p ∈ Finset.Icc 1 n, p.Prime →
      ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
        (n / p ^ Nat.log p n).factorial / i) ↔
    (∀ p ∈ Finset.Icc 3 n, p.Prime → 5 * p ≤ n →
      (∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (i : ZMod p)⁻¹) ≠ 0) := by
  constructor
  · intro h p hpI hp _ hzero
    obtain ⟨hp3, hpn⟩ := Finset.mem_Icc.1 hpI
    have hne := h p (Finset.mem_Icc.2 ⟨by omega, hpn⟩) hp
    exact hne ((harmonic_dvd_iff_zmod_inv_sum_eq_zero p _ hp (digit_lt n p hp)).2 hzero)
  · intro h p hpI hp
    obtain ⟨_, hpn⟩ := Finset.mem_Icc.1 hpI
    by_cases hp2 : p = 2
    · subst hp2
      exact not_dvd_two n (by omega)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases h5 : 5 * p ≤ n
    · intro hdvd
      have hzero := (harmonic_dvd_iff_zmod_inv_sum_eq_zero p _ hp (digit_lt n p hp)).1 hdvd
      exact h p (Finset.mem_Icc.2 ⟨hp3, hpn⟩) hp h5 hzero
    · push Not at h5
      exact not_dvd_large_prime n p hn hp hpn h5

/-- Lower bound of Shiu's heuristic asymptotic (quantitative form of Erdős Problem 291(i)),
reduced to odd primes `3 ≤ p ≤ n / 5` and `ZMod p` harmonic sums. -/
def H1 : Prop :=
  ∃ C₁ X₀ : ℕ, 1 ≤ C₁ ∧ ∀ x ≥ X₀,
    x ≤ C₁ * Nat.log 2 x * ((Finset.Icc 44 x).filter (fun n =>
      ∀ p ∈ Finset.Icc 3 n, p.Prime → 5 * p ≤ n →
        (∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (i : ZMod p)⁻¹) ≠ 0)).card

/-- Upper bound of Shiu's heuristic asymptotic (quantitative density zero),
reduced to odd primes `3 ≤ p ≤ n / 5` and `ZMod p` harmonic sums. -/
def H2 : Prop :=
  ∃ C₂ X₀ : ℕ, 1 ≤ C₂ ∧ ∀ x ≥ X₀,
    Nat.log 2 x * ((Finset.Icc 44 x).filter (fun n =>
      ∀ p ∈ Finset.Icc 3 n, p.Prime → 5 * p ≤ n →
        (∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (i : ZMod p)⁻¹) ≠ 0)).card ≤ C₂ * x

theorem main : H1 → H2 → OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1.H2 := by
  rintro ⟨C₁, X₁, hC₁, hlo⟩ ⟨C₂, X₂, hC₂, hhi⟩
  refine ⟨C₁, C₂ + 43, max (max X₁ X₂) 44, hC₁, by omega, ?_⟩
  intro x hx
  have hx1 : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx44 : 44 ≤ x := le_trans (le_max_right _ _) hx
  let P : ℕ → Prop := fun n =>
    ∀ p ∈ Finset.Icc 1 n, p.Prime →
      ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
        (n / p ^ Nat.log p n).factorial / i
  let Q : ℕ → Prop := fun n =>
    ∀ p ∈ Finset.Icc 3 n, p.Prime → 5 * p ≤ n →
      (∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (i : ZMod p)⁻¹) ≠ 0
  have heq : (Finset.Icc 44 x).filter Q = (Finset.Icc 44 x).filter P := by
    refine Finset.filter_congr fun n hn => ?_
    exact (good_iff_reduced n (Finset.mem_Icc.1 hn).1).symm
  have hsub : ((Finset.Icc 44 x).filter Q).card ≤ ((Finset.Icc 1 x).filter P).card := by
    rw [heq]
    exact Finset.card_le_card (Finset.filter_subset_filter P (Finset.Icc_subset_Icc (by omega) le_rfl))
  have hsup : ((Finset.Icc 1 x).filter P).card ≤ ((Finset.Icc 44 x).filter Q).card + 43 := by
    rw [heq]
    have hsplit : (Finset.Icc 1 x).filter P ⊆
        ((Finset.Icc 44 x).filter P) ∪ Finset.Icc 1 43 := by
      intro n hn
      obtain ⟨hnI, hnP⟩ := Finset.mem_filter.1 hn
      obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.1 hnI
      by_cases h44 : 44 ≤ n
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h44, hnx⟩, hnP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨hn1, by omega⟩)
    calc
      ((Finset.Icc 1 x).filter P).card
          ≤ (((Finset.Icc 44 x).filter P) ∪ Finset.Icc 1 43).card := Finset.card_le_card hsplit
      _ ≤ ((Finset.Icc 44 x).filter P).card + (Finset.Icc 1 43).card := Finset.card_union_le _ _
      _ = ((Finset.Icc 44 x).filter P).card + 43 := by simp
  change x ≤ C₁ * Nat.log 2 x * ((Finset.Icc 1 x).filter P).card ∧
    Nat.log 2 x * ((Finset.Icc 1 x).filter P).card ≤ (C₂ + 43) * x
  constructor
  · calc
      x ≤ C₁ * Nat.log 2 x * ((Finset.Icc 44 x).filter Q).card := hlo x hx1
      _ ≤ C₁ * Nat.log 2 x * ((Finset.Icc 1 x).filter P).card :=
          Nat.mul_le_mul_left _ hsub
  · have hlog_le : Nat.log 2 x ≤ x := Nat.log_le_self 2 x
    calc
      Nat.log 2 x * ((Finset.Icc 1 x).filter P).card
          ≤ Nat.log 2 x * (((Finset.Icc 44 x).filter Q).card + 43) :=
            Nat.mul_le_mul_left _ hsup
      _ = Nat.log 2 x * ((Finset.Icc 44 x).filter Q).card + Nat.log 2 x * 43 := by ring
      _ ≤ C₂ * x + x * 43 := Nat.add_le_add (hhi x hx2) (Nat.mul_le_mul_right 43 hlog_le)
      _ = (C₂ + 43) * x := by ring

end OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1_H2_R2
