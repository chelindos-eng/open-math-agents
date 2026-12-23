import OMAReductions.R_mo_211283_R1_H1_R1
import Mathlib

/-!
# Normalized mod-9 increment reduction for base-10 digit sums of twelfth powers

For bases `b = a ^ 12` congruent to `1` modulo `90`, every consecutive digit-sum
increment `S(b^(k+1)) - S(b^k)` is divisible by `9`, so the normalized increment
`d(k) = (S(b^(k+1)) - S(b^k)) / 9` is an exact integer.

If `S(b^k)` were eventually non-decreasing, then `d(k) ≥ 0` eventually, and the
linear digit-count bound `S(b^(2n)) ≤ 18 * (Nat.log 10 b + 1) * n` implies that
`∑_{i<n} d(n+i) ≤ 2 * (Nat.log 10 b + 1) * n`. On the other hand, if `d(k)` has
quadratic second-moment mass on arbitrarily late blocks `[n, 2n)` (H1) while the
pointwise upper tail of `d(k)` on `[n, 2n)` is `o(n)` (H2), then
`∑_{i<n} d(n+i)^2 ≤ (max_{i<n} d(n+i)) * ∑_{i<n} d(n+i) = o(n^2)`, contradiction.
-/

namespace OMA.R_mo_211283_R1_H1_R1_H1_R1

private lemma digit_sum_le_of_lt_pow {n l : ℕ} (h : n < 10 ^ l) :
    (Nat.digits 10 n).sum ≤ 9 * l := by
  induction l generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using h
    simp [hz]
  | succ l ih =>
    by_cases hz : n = 0
    · simp [hz]
    · have hq : n / 10 < 10 ^ l :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
      have bound := ih hq
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz, List.sum_cons]
      omega

private lemma nine_dvd_step {b : ℕ} (h9 : b % 9 = 1) (k : ℕ) :
    (9 : ℤ) ∣ (((Nat.digits 10 (b ^ (k + 1))).sum : ℤ) - (Nat.digits 10 (b ^ k)).sum) := by
  have hb : b ≡ 1 [MOD 9] := by
    rw [Nat.ModEq, h9]
  have hpow : b ^ (k + 1) ≡ b ^ k [MOD 9] := by
    rw [pow_succ]
    simpa using (Nat.ModEq.refl (b ^ k)).mul hb
  have hd1 : (Nat.digits 10 (b ^ (k + 1))).sum ≡ b ^ (k + 1) [MOD 9] :=
    (Nat.modEq_nine_digits_sum (b ^ (k + 1))).symm
  have hd0 : (Nat.digits 10 (b ^ k)).sum ≡ b ^ k [MOD 9] :=
    (Nat.modEq_nine_digits_sum (b ^ k)).symm
  have hmod : (Nat.digits 10 (b ^ (k + 1))).sum ≡ (Nat.digits 10 (b ^ k)).sum [MOD 9] :=
    hd1.trans (hpow.trans hd0.symm)
  have hmodZ : ((Nat.digits 10 (b ^ (k + 1))).sum : ℤ) ≡ (Nat.digits 10 (b ^ k)).sum [ZMOD 9] :=
    Int.natCast_modEq_iff.mpr hmod
  exact Int.modEq_iff_dvd.mp hmodZ.symm

private lemma sum_norm_inc_eq (b n : ℕ) (h9 : b % 9 = 1) :
    (9 : ℤ) * (∑ i ∈ Finset.range n,
      ((((Nat.digits 10 (b ^ (n + i + 1))).sum : ℤ) -
        (Nat.digits 10 (b ^ (n + i))).sum) / 9)) =
    ((Nat.digits 10 (b ^ (2 * n))).sum : ℤ) - (Nat.digits 10 (b ^ n)).sum := by
  rw [Finset.mul_sum]
  have hrew : ∀ i ∈ Finset.range n,
      (9 : ℤ) * ((((Nat.digits 10 (b ^ (n + i + 1))).sum : ℤ) -
        (Nat.digits 10 (b ^ (n + i))).sum) / 9) =
      ((Nat.digits 10 (b ^ (n + (i + 1)))).sum : ℤ) -
        (Nat.digits 10 (b ^ (n + i))).sum := by
    intro i _
    have hd := nine_dvd_step h9 (n + i)
    rw [Int.mul_ediv_cancel' hd, Nat.add_assoc]
  rw [Finset.sum_congr rfl hrew]
  have htel := Finset.sum_range_sub (fun i : ℕ => ((Nat.digits 10 (b ^ (n + i))).sum : ℤ)) n
  have h2n : n + n = 2 * n := by omega
  simpa [h2n] using htel

/-- Arbitrarily late blocks `[n, 2n)` carry quadratic mass in the normalized
mod-9 digit-sum increments. -/
def H1 : Prop :=
  ∀ b : ℕ, (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 1 →
    ∃ c : ℤ, 0 < c ∧ ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
      (n : ℤ) ^ 2 ≤ c * ∑ i ∈ Finset.range n,
        ((((Nat.digits 10 (b ^ (n + i + 1))).«sum» : ℤ) -
          (Nat.digits 10 (b ^ (n + i))).«sum») / 9) ^ 2

/-- Positive normalized mod-9 digit-sum increments on `[n, 2n)` are `o(n)`. -/
def H2 : Prop :=
  ∀ b : ℕ, (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 1 →
    ∀ t : ℤ, 0 < t → ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ i ∈ Finset.range n,
      t * ((((Nat.digits 10 (b ^ (n + i + 1))).«sum» : ℤ) -
        (Nat.digits 10 (b ^ (n + i))).«sum») / 9) ≤ (n : ℤ)

theorem main : H1 → H2 → OMA.R_mo_211283_R1_H1_R1.H1 := by
  intro h1 h2 b ha hmod
  have h9 : b % 9 = 1 := by omega
  by_contra hnot
  have hfin : Set.Finite {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).sum < (Nat.digits 10 (b ^ k)).sum} :=
    Set.not_infinite.mp hnot
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (Nat.digits 10 (b ^ k)).sum ≤ (Nat.digits 10 (b ^ (k + 1))).sum := by
    by_cases hne : {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).sum < (Nat.digits 10 (b ^ k)).sum}.Nonempty
    · refine ⟨hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1, ?_⟩
      intro k hk
      by_contra hlt
      push Not at hlt
      have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hlt
      have hle := Finset.le_max' hfin.toFinset k hmem
      omega
    · refine ⟨0, ?_⟩
      intro k _
      by_contra hlt
      push Not at hlt
      exact hne ⟨k, hlt⟩
  let d : ℕ → ℤ := fun k =>
    (((Nat.digits 10 (b ^ (k + 1))).sum : ℤ) - (Nat.digits 10 (b ^ k)).sum) / 9
  have hd_nonneg : ∀ k : ℕ, K ≤ k → 0 ≤ d k := by
    intro k hk
    have hstep : (Nat.digits 10 (b ^ k)).sum ≤ (Nat.digits 10 (b ^ (k + 1))).sum := hK k hk
    have hsub : (0 : ℤ) ≤ ((Nat.digits 10 (b ^ (k + 1))).sum : ℤ) - (Nat.digits 10 (b ^ k)).sum := by
      omega
    exact Int.ediv_nonneg hsub (by norm_num)
  let L : ℕ := Nat.log 10 b + 1
  have hL_pos : 0 < (L : ℤ) := by
    dsimp [L]; omega
  have hb_lt : b < 10 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 10) b
  have hsum_le : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range n, d (n + i) ≤ 2 * (L : ℤ) * (n : ℤ) := by
    intro n hn1
    have hpow_lt : b ^ (2 * n) < 10 ^ (2 * L * n) := by
      have h1 := Nat.pow_lt_pow_left hb_lt (by omega : 2 * n ≠ 0)
      simpa [← pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h1
    have hdig : (Nat.digits 10 (b ^ (2 * n))).sum ≤ 9 * (2 * L * n) :=
      digit_sum_le_of_lt_pow hpow_lt
    have htel : (9 : ℤ) * ∑ i ∈ Finset.range n, d (n + i) =
        ((Nat.digits 10 (b ^ (2 * n))).sum : ℤ) - (Nat.digits 10 (b ^ n)).sum :=
      sum_norm_inc_eq b n h9
    have hbound : (9 : ℤ) * ∑ i ∈ Finset.range n, d (n + i) ≤ 9 * (2 * (L : ℤ) * (n : ℤ)) := by
      have hdigZ : ((Nat.digits 10 (b ^ (2 * n))).sum : ℤ) ≤ 9 * (2 * (L : ℤ) * (n : ℤ)) := by
        exact_mod_cast hdig
      omega
    omega
  obtain ⟨c, hc, h1'⟩ := h1 b ha hmod
  let t : ℤ := 2 * (L : ℤ) * c + 1
  have ht : 0 < t := by
    dsimp [t]
    nlinarith
  obtain ⟨m, h2'⟩ := h2 b ha hmod t ht
  obtain ⟨n, hn, h1n⟩ := h1' (max K (max m 1))
  have hnK : K ≤ n := le_trans (le_max_left _ _) hn
  have hnm : m ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hquad_le : t * ∑ i ∈ Finset.range n, d (n + i) ^ 2 ≤
      (n : ℤ) * ∑ i ∈ Finset.range n, d (n + i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hdn : 0 ≤ d (n + i) := hd_nonneg (n + i) (by omega)
    have hup : t * d (n + i) ≤ (n : ℤ) := h2' n hnm i hi
    calc
      t * d (n + i) ^ 2 = (t * d (n + i)) * d (n + i) := by ring
      _ ≤ (n : ℤ) * d (n + i) := mul_le_mul_of_nonneg_right hup hdn
  have hsum_n : ∑ i ∈ Finset.range n, d (n + i) ≤ 2 * (L : ℤ) * (n : ℤ) := hsum_le n hn1
  have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) := by omega
  have hupper : t * ∑ i ∈ Finset.range n, d (n + i) ^ 2 ≤ 2 * (L : ℤ) * (n : ℤ) ^ 2 := by
    calc
      t * ∑ i ∈ Finset.range n, d (n + i) ^ 2
        ≤ (n : ℤ) * ∑ i ∈ Finset.range n, d (n + i) := hquad_le
      _ ≤ (n : ℤ) * (2 * (L : ℤ) * (n : ℤ)) := mul_le_mul_of_nonneg_left hsum_n hn_nonneg
      _ = 2 * (L : ℤ) * (n : ℤ) ^ 2 := by ring
  have hlower : t * (n : ℤ) ^ 2 ≤ c * (t * ∑ i ∈ Finset.range n, d (n + i) ^ 2) := by
    calc
      t * (n : ℤ) ^ 2 ≤ t * (c * ∑ i ∈ Finset.range n, d (n + i) ^ 2) :=
        mul_le_mul_of_nonneg_left h1n ht.le
      _ = c * (t * ∑ i ∈ Finset.range n, d (n + i) ^ 2) := by ring
  have hcomb : t * (n : ℤ) ^ 2 ≤ 2 * (L : ℤ) * c * (n : ℤ) ^ 2 := by
    calc
      t * (n : ℤ) ^ 2 ≤ c * (t * ∑ i ∈ Finset.range n, d (n + i) ^ 2) := hlower
      _ ≤ c * (2 * (L : ℤ) * (n : ℤ) ^ 2) := mul_le_mul_of_nonneg_left hupper hc.le
      _ = 2 * (L : ℤ) * c * (n : ℤ) ^ 2 := by ring
  have hn2_pos : (0 : ℤ) < (n : ℤ) ^ 2 := by
    have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    positivity
  dsimp [t] at hcomb
  nlinarith

end OMA.R_mo_211283_R1_H1_R1_H1_R1
