import OMAReductions.R_erdos_475_R1_H2_R1

-- Reduction erdos-475.R1.H2.R1.H2.R2 of step erdos-475.R1.H2.R1.H2
-- Credit: @chelindos-eng

/-!
# Rectification and dilation bounds for opposite-free sets

Starting from an opposite-free zero-sum subset `A ⊆ ZMod p \ {0}` whose sum
of least nonnegative representatives `k * p` is minimal over all nonzero
dilations, we deduce several structural constraints and split according to
whether `A` is entirely contained in the lower half `(0, p / 2)`:

* Disjointness of `A` and `-A` inside `ZMod p \ {0}` yields `2 * |A| + 1 ≤ p`.
* Because `A` contains no zero or opposite pairs, every nonempty zero-sum
  subset has size at least `3`, strengthening the zero-sum block witnesses.
* For every integer multiplier `1 ≤ m < p`, dilation minimality gives the
  two-sided quotient bound `m * k < |A| + ∑ a ∈ A, (m * a.val) / p` and
  `∑ a ∈ A, (m * a.val) / p ≤ (m - 1) * k`.
* Taking `m = 2` shows that at most `k` elements of `A` lie in `(p / 2, p)`.
* Splitting on whether the upper half is empty isolates:
  - `H1`: `A` lies strictly in `(0, p / 2)`, so every pairwise sum adds
    without wrap-around (`(a + b).val = a.val + b.val < p`) and `2 * k < |A|`.
  - `H2`: between `1` and `k` elements of `A` lie in `(p / 2, p)`, with the
    sharpened prime, block-size, and general dilation-quotient bounds.
-/

namespace OMA.R_erdos_475_R1_H2_R1_H2_R2

open Finset OMA.S_erdos_475

private lemma prime_bound_of_opp_free {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (h0 : (0 : ZMod p) ∉ A) (hopp : ∀ a ∈ A, -a ∉ A) :
    2 * A.card + 1 ≤ p := by
  have hdisj : Disjoint A (A.image (fun x => -x)) := by
    refine disjoint_left.mpr ?_
    intro x hx hnx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hnx
    exact hopp y hy hx
  have hsub : A ∪ A.image (fun x => -x) ⊆ univ.erase (0 : ZMod p) := by
    intro x hx
    refine mem_erase.mpr ⟨?_, mem_univ x⟩
    rcases mem_union.mp hx with h | h
    · exact fun e => h0 (e ▸ h)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      intro e
      exact h0 (by simpa [neg_eq_zero.mp e] using hy)
  have hcard_neg : (A.image (fun x => -x)).card = A.card :=
    card_image_of_injective A neg_injective
  have h1 : (A ∪ A.image (fun x => -x)).card ≤ (univ.erase (0 : ZMod p)).card :=
    card_le_card hsub
  rw [card_union_of_disjoint hdisj, hcard_neg, card_erase_of_mem (mem_univ _),
    card_univ, ZMod.card] at h1
  have hp : 0 < p := (Fact.out : p.Prime).pos
  omega

private lemma card_ge_three_of_opp_free {p : ℕ} {A E : Finset (ZMod p)}
    (h0 : (0 : ZMod p) ∉ A) (hopp : ∀ a ∈ A, -a ∉ A)
    (hEA : E ⊆ A) (hE : E.Nonempty) (hsum : (∑ x ∈ E, x) = 0) :
    3 ≤ E.card := by
  by_contra hlt
  have hpos : 0 < E.card := hE.card_pos
  have h12 : E.card = 1 ∨ E.card = 2 := by omega
  rcases h12 with h1 | h2
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
    rw [sum_singleton] at hsum
    exact h0 (hsum ▸ hEA (mem_singleton_self x))
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h2
    rw [sum_pair hxy] at hsum
    have hy : y = -x := eq_neg_of_add_eq_zero_right hsum
    exact hopp x (hEA (by simp)) (hy ▸ hEA (by simp))

private lemma val_mul_add_div {p : ℕ} [Fact p.Prime] (m : ℕ) (a : ZMod p) :
    ((m : ZMod p) * a).val + p * ((m * a.val) / p) = m * a.val := by
  have hcast : ((m : ZMod p) * a).val = (m * a.val) % p := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rw [hcast]
  exact Nat.mod_add_div (m * a.val) p

private lemma dilation_floor_sum_le {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {k m : ℕ}
    (htotal : (∑ a ∈ A, a.val) = k * p)
    (hmin : ∀ d : ZMod p, d ≠ 0 → k * p ≤ ∑ a ∈ A, (d * a).val)
    (hm1 : 1 ≤ m) (hmp : m < p) :
    ∑ a ∈ A, (m * a.val) / p ≤ (m - 1) * k := by
  have hm0 : (m : ZMod p) ≠ 0 :=
    fun e => Nat.not_dvd_of_pos_of_lt (by omega) hmp ((ZMod.natCast_eq_zero_iff m p).mp e)
  have hsum : (∑ a ∈ A, ((m : ZMod p) * a).val) + p * (∑ a ∈ A, (m * a.val) / p) =
      m * (k * p) := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    calc
      ∑ a ∈ A, (((m : ZMod p) * a).val + p * ((m * a.val) / p))
          = ∑ a ∈ A, m * a.val := by
              refine sum_congr rfl fun a _ => val_mul_add_div m a
      _ = m * ∑ a ∈ A, a.val := (Finset.mul_sum A _ m).symm
      _ = m * (k * p) := by rw [htotal]
  have hlow : k * p ≤ ∑ a ∈ A, ((m : ZMod p) * a).val := hmin (m : ZMod p) hm0
  have hmul : p * (∑ a ∈ A, (m * a.val) / p) ≤ p * ((m - 1) * k) := by
    have hsplit : m * (k * p) = k * p + p * ((m - 1) * k) := by
      cases m with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  exact Nat.le_of_mul_le_mul_left hmul (Fact.out : p.Prime).pos

private lemma dilation_floor_sum_gt {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {k m : ℕ}
    (hA : A.Nonempty) (htotal : (∑ a ∈ A, a.val) = k * p) :
    m * k < A.card + ∑ a ∈ A, (m * a.val) / p := by
  have hsum : (∑ a ∈ A, ((m : ZMod p) * a).val) + p * (∑ a ∈ A, (m * a.val) / p) =
      m * (k * p) := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    calc
      ∑ a ∈ A, (((m : ZMod p) * a).val + p * ((m * a.val) / p))
          = ∑ a ∈ A, m * a.val := by
              refine sum_congr rfl fun a _ => val_mul_add_div m a
      _ = m * ∑ a ∈ A, a.val := (Finset.mul_sum A _ m).symm
      _ = m * (k * p) := by rw [htotal]
  have hlt : ∑ a ∈ A, ((m : ZMod p) * a).val < A.card * p := by
    have := sum_lt_sum_of_nonempty hA (fun a _ => (((m : ZMod p) * a).val_lt : ((m : ZMod p) * a).val < p))
    simpa [sum_const, smul_eq_mul] using this
  have hmul : (m * k) * p < (A.card + ∑ a ∈ A, (m * a.val) / p) * p := by
    have h1 : m * (k * p) = (m * k) * p := by ring
    have h2 : A.card * p + p * ∑ a ∈ A, (m * a.val) / p =
        (A.card + ∑ a ∈ A, (m * a.val) / p) * p := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma upper_half_card_le {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {k : ℕ}
    (htotal : (∑ a ∈ A, a.val) = k * p)
    (hmin : ∀ d : ZMod p, d ≠ 0 → k * p ≤ ∑ a ∈ A, (d * a).val)
    (hp2 : 2 < p) :
    (A.filter (fun a => p < 2 * a.val)).card ≤ k := by
  have hd := dilation_floor_sum_le htotal hmin (m := 2) (by omega) hp2
  have hcard : (A.filter (fun a => p < 2 * a.val)).card ≤ ∑ a ∈ A, (2 * a.val) / p := by
    rw [card_eq_sum_ones, sum_filter]
    refine sum_le_sum fun a _ => ?_
    split_ifs with h
    · exact Nat.div_pos h.le (Fact.out : p.Prime).pos
    · exact Nat.zero_le _
  simpa using hcard.trans hd

private lemma no_wrap_of_lower_half {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hlow : ∀ a ∈ A, 2 * a.val < p) :
    ∀ a ∈ A, ∀ b ∈ A, (a + b).val = a.val + b.val ∧ a.val + b.val < p := by
  intro a ha b hb
  have hsum_lt : a.val + b.val < p := by
    have := hlow a ha
    have := hlow b hb
    omega
  refine ⟨?_, hsum_lt⟩
  rw [ZMod.val_add, Nat.mod_eq_of_lt hsum_lt]

private lemma strict_two_k_lt_of_lower_half {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {k : ℕ}
    (hA : A.Nonempty) (htotal : (∑ a ∈ A, a.val) = k * p)
    (hlow : ∀ a ∈ A, 2 * a.val < p) :
    2 * k < A.card := by
  have hlt : ∑ a ∈ A, 2 * a.val < A.card * p := by
    have := sum_lt_sum_of_nonempty hA (fun a ha => hlow a ha)
    simpa [sum_const, smul_eq_mul] using this
  rw [← Finset.mul_sum, htotal] at hlt
  have hmul : (2 * k) * p < A.card * p := by
    calc (2 * k) * p = 2 * (k * p) := by ring
    _ < A.card * p := hlt
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- Lower-half (rectified, non-wrapping) case: every element satisfies
`2 * a.val < p`, so all pairwise sums add in `ℕ` without modular reduction. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (k : ℕ),
    14 ≤ A.card → 2 * A.card + 1 ≤ p → 0 ∉ A → (∑ a ∈ A, a) = 0 →
    4 ^ (A.card - 1) * p ^ 2 ≤ A.card ^ A.card →
    4 ≤ k → 2 * k < A.card → (∑ a ∈ A, a.val) = k * p →
    (∀ d : ZMod p, d ≠ 0 → k * p ≤ ∑ a ∈ A, (d * a).val) →
    (∀ m : ℕ, 1 ≤ m → m < p →
      m * k < A.card + ∑ a ∈ A, (m * a.val) / p ∧
      ∑ a ∈ A, (m * a.val) / p ≤ (m - 1) * k) →
    (∀ a ∈ A, 2 * a.val < p) →
    (∀ a ∈ A, ∀ b ∈ A, (a + b).val = a.val + b.val ∧ a.val + b.val < p) →
    (∃ B ⊆ A, ∃ C ⊆ A, (∑ b ∈ B, b) = 0 ∧ (∑ c ∈ C, c) = 0 ∧
        3 ≤ B.card ∧ B.card < C.card ∧ 2 * C.card ≤ A.card) →
    (∃ B ⊆ A, ∃ D ⊆ A \ B, (∑ x ∈ B, x) = 0 ∧ (∑ x ∈ D, x) = 0 ∧
        3 ≤ B.card ∧ B.card ≤ D.card ∧ 2 * D.card ≤ A.card - B.card ∧
        ∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card) →
    (∀ a ∈ A, -a ∉ A) →
    (∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧ a + b ≠ 0 ∧ a + b ∉ A) →
    (∀ a ∈ A, ∀ b ∈ A, b ≠ a → a + b ≠ 0 → a + b ∉ A →
      let path := fun l : List (ZMod p) =>
        l.Nodup ∧ l.toFinset = (A.erase a).erase b ∧
        ∀ i j : ℕ, i ≤ l.length → j ≤ l.length →
          (l.take i).sum = (l.take j).sum → i = j
      (∃ l, path l) ∧ ∀ l, path l →
        (∃ i ≤ l.length, (l.take i).sum = -a) ∧
        (∃ i ≤ l.length, (l.take i).sum = -b)) →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

/-- Upper-half-occupied case: between `1` and `k` elements exceed `p / 2`,
with the sharpened prime bound, minimum zero-sum block size `≥ 3`, and
general dilation-quotient inequalities. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (k : ℕ),
    14 ≤ A.card → 2 * A.card + 1 ≤ p → 0 ∉ A → (∑ a ∈ A, a) = 0 →
    4 ^ (A.card - 1) * p ^ 2 ≤ A.card ^ A.card →
    4 ≤ k → 2 * k ≤ A.card → (∑ a ∈ A, a.val) = k * p →
    (∀ d : ZMod p, d ≠ 0 → k * p ≤ ∑ a ∈ A, (d * a).val) →
    (∀ m : ℕ, 1 ≤ m → m < p →
      m * k < A.card + ∑ a ∈ A, (m * a.val) / p ∧
      ∑ a ∈ A, (m * a.val) / p ≤ (m - 1) * k) →
    1 ≤ (A.filter (fun a => p < 2 * a.val)).card →
    (A.filter (fun a => p < 2 * a.val)).card ≤ k →
    (∃ B ⊆ A, ∃ C ⊆ A, (∑ b ∈ B, b) = 0 ∧ (∑ c ∈ C, c) = 0 ∧
        3 ≤ B.card ∧ B.card < C.card ∧ 2 * C.card ≤ A.card) →
    (∃ B ⊆ A, ∃ D ⊆ A \ B, (∑ x ∈ B, x) = 0 ∧ (∑ x ∈ D, x) = 0 ∧
        3 ≤ B.card ∧ B.card ≤ D.card ∧ 2 * D.card ≤ A.card - B.card ∧
        ∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card) →
    (∀ a ∈ A, -a ∉ A) →
    (∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧ a + b ≠ 0 ∧ a + b ∉ A) →
    (∀ a ∈ A, ∀ b ∈ A, b ≠ a → a + b ≠ 0 → a + b ∉ A →
      let path := fun l : List (ZMod p) =>
        l.Nodup ∧ l.toFinset = (A.erase a).erase b ∧
        ∀ i j : ℕ, i ≤ l.length → j ≤ l.length →
          (l.take i).sum = (l.take j).sum → i = j
      (∃ l, path l) ∧ ∀ l, path l →
        (∃ i ≤ l.length, (l.take i).sum = -a) ∧
        (∃ i ≤ l.length, (l.take i).sum = -b)) →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

theorem main : H1 → H2 → OMA.R_erdos_475_R1_H2_R1.H2 := by
  intro h1 h2 p hp A k hcard hcp h0 hsum hrank hk h2k htotal hmin hsizes hsplit hopp hpart hpaths
  have hprime : 2 * A.card + 1 ≤ p := prime_bound_of_opp_free h0 hopp
  have hne : A.Nonempty := card_pos.mp (by omega)
  have hdil : ∀ m : ℕ, 1 ≤ m → m < p →
      m * k < A.card + ∑ a ∈ A, (m * a.val) / p ∧
      ∑ a ∈ A, (m * a.val) / p ≤ (m - 1) * k :=
    fun m hm1 hmp =>
      ⟨dilation_floor_sum_gt hne htotal, dilation_floor_sum_le htotal hmin hm1 hmp⟩
  have hsizes3 : ∃ B ⊆ A, ∃ C ⊆ A, (∑ b ∈ B, b) = 0 ∧ (∑ c ∈ C, c) = 0 ∧
      3 ≤ B.card ∧ B.card < C.card ∧ 2 * C.card ≤ A.card := by
    obtain ⟨B, hBA, C, hCA, hBs, hCs, hB2, hBC, hC⟩ := hsizes
    have hBne : B.Nonempty := card_pos.mp (by omega)
    exact ⟨B, hBA, C, hCA, hBs, hCs,
      card_ge_three_of_opp_free h0 hopp hBA hBne hBs, hBC, hC⟩
  have hsplit3 : ∃ B ⊆ A, ∃ D ⊆ A \ B, (∑ x ∈ B, x) = 0 ∧ (∑ x ∈ D, x) = 0 ∧
      3 ≤ B.card ∧ B.card ≤ D.card ∧ 2 * D.card ≤ A.card - B.card ∧
      ∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card := by
    obtain ⟨B, hBA, D, hDA, hBs, hDs, hB2, hBD, hD, hminE⟩ := hsplit
    have hBne : B.Nonempty := card_pos.mp (by omega)
    exact ⟨B, hBA, D, hDA, hBs, hDs,
      card_ge_three_of_opp_free h0 hopp hBA hBne hBs, hBD, hD, hminE⟩
  by_cases hlow : ∀ a ∈ A, 2 * a.val < p
  · exact h1 p A k hcard hprime h0 hsum hrank hk
      (strict_two_k_lt_of_lower_half hne htotal hlow)
      htotal hmin hdil hlow (no_wrap_of_lower_half hlow)
      hsizes3 hsplit3 hopp hpart hpaths
  · push Not at hlow
    obtain ⟨a, ha, hge⟩ := hlow
    have hgt : p < 2 * a.val := by
      have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
      omega
    have hUpos : 1 ≤ (A.filter (fun x => p < 2 * x.val)).card :=
      card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hgt⟩⟩
    have hUle : (A.filter (fun x => p < 2 * x.val)).card ≤ k :=
      upper_half_card_le htotal hmin (by omega)
    exact h2 p A k hcard hprime h0 hsum hrank hk h2k htotal hmin hdil
      hUpos hUle hsizes3 hsplit3 hopp hpart hpaths

end OMA.R_erdos_475_R1_H2_R1_H2_R2
