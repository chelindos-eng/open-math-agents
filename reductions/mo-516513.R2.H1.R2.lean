import OMAReductions.R_mo_516513_R2
import Mathlib

open OMA.S_mo_516513

/-! Strengthened divisor-sum band reduction for odd primitive abundant integers
divisible by 3 with at least 6 distinct prime factors. Extends mo-516513.R2.H1.R1
in four ways:
  1. 29 certified starting seeds (adding 1155, 1365, 1785 at their maximal
     bands, plus 3675 and 15 additional non-105 seeds).
  2. Two-prime-power band-jump closure (bypassing the single-prime width barrier
     p <= (B-A)*C + 1 using pairs p^e < q^f with small gap q^f - p^e).
  3. Missing-set residue-avoidance and pigeonhole clearing for seeds 315 and 1155
     (|G| = 9), covering all 315*p*r (p <= 625, 19*r <= 302*p+1) and 1155*p*r
     (p <= 2305, 19*r <= 1142*p+1) with a single kernel certificate per seed.
  4. Doubled-range final prime-power closure: whenever a base satisfies 3*A <= B
     and is not perfect or almost-perfect (sigma(m)+2 <= 2m), any odd primitive
     abundant m * p^e is closed unconditionally for every prime p not dividing m.
Note: proving OMA.R_mo_516513_R2.H1 unconditionally implies that no odd perfect
number divisible by 3 with at least 5 distinct prime factors exists. -/
namespace OMA.R_mo_516513_R2_H1_R2
open Finset ArithmeticFunction

private def Band (m A B : ℕ) : Prop :=
  ∀ x : ℕ, A ≤ x → x ≤ B → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = x

private def AvoidBand (m A B p : ℕ) (F : Finset ℕ) : Prop :=
  ∀ x : ℕ, A ≤ x → x ≤ B → x % p ∉ F → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = x

private def MissBand (m : ℕ) (G : Finset ℕ) : Prop :=
  ∀ x : ℕ, x ≤ sigma 1 m → x ∉ G → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = x

private def reachable : List ℕ → ℕ
  | [] => 1
  | x :: xs => let z := reachable xs; z ||| (z <<< x)

private theorem reachable_sound {l : List ℕ} (hd : l.Nodup) {x : ℕ}
    (hx : (reachable l).testBit x = true) :
    ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = x := by
  induction l generalizing x with
  | nil =>
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ x => simp [reachable, Nat.testBit_succ] at hx
    subst x
    exact ⟨∅, empty_subset _, by simp⟩
  | cons a l ih =>
    rw [reachable, Nat.testBit_lor, Bool.or_eq_true] at hx
    have htail := (List.nodup_cons.mp hd).2
    rcases hx with hx | hx
    · obtain ⟨s, hs, hv⟩ := ih htail hx
      exact ⟨s, hs.trans (by simp), hv⟩
    · rw [Nat.testBit_shiftLeft] at hx
      have hax : a ≤ x := by
        by_contra! h
        simp [h.not_ge] at hx
      simp [hax] at hx
      obtain ⟨s, hs, hv⟩ := ih htail hx
      have ha : a ∉ s := fun hm => (List.nodup_cons.mp hd).1 (List.mem_toFinset.mp (hs hm))
      refine ⟨insert a s, ?_, ?_⟩
      · simpa using (insert_subset_insert a hs)
      · rw [sum_insert ha, hv]; omega

private theorem band_from_bits (m A B : ℕ) (l : List ℕ) (hn : 0 < m)
    (hd : l.Nodup) (hm : ∀ x ∈ l, x ∣ m)
    (test : (reachable l / 2^A) % 2^(B-A+1) = 2^(B-A+1)-1) :
    Band m A B := by
  intro x hlo hhi
  have hbit := congrArg (fun s : ℕ => s.testBit (x - A)) test
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.sub_add_cancel hlo] at hbit
  simp [show x - A < B - A + 1 by omega] at hbit
  obtain ⟨s, hs, hv⟩ := reachable_sound hd hbit
  exact ⟨s, fun d h => Nat.mem_divisors.mpr ⟨hm d (List.mem_toFinset.mp (hs h)), hn.ne'⟩, hv⟩

private theorem missBand_from_bad (m S : ℕ) (l : List ℕ) (G : Finset ℕ) (bad : ℕ)
    (hm : 0 < m) (hS : sigma 1 m = S) (hd : l.Nodup) (hdvd : ∀ x ∈ l, x ∣ m)
    (hG : ∀ g ∈ range (S + 1), g ∉ G → bad.testBit g = false)
    (hsub : reachable l ||| bad = 2 ^ (S + 1) - 1) :
    MissBand m G := by
  intro x hx hnot
  rw [hS] at hx
  have hbf : bad.testBit x = false := hG x (mem_range.mpr (by omega)) hnot
  have hbit : (reachable l).testBit x = true := by
    have h1 := congrArg (fun t : ℕ => t.testBit x) hsub
    rw [Nat.testBit_lor, hbf, Bool.or_false, Nat.testBit_two_pow_sub_one] at h1
    simpa [show x < S + 1 by omega] using h1
  obtain ⟨s, hs, hv⟩ := reachable_sound hd hbit
  exact ⟨s, fun d h => Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hs h)), hm.ne'⟩, hv⟩

private theorem seed0 : Band 105 18 69 :=
  band_from_bits 105 18 69 [1, 3, 5, 7, 15, 21, 35, 105] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed1 : Band 315 3 306 :=
  band_from_bits 315 3 306 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed2 : Band 525 18 449 :=
  band_from_bits 525 18 449 [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175, 525] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed3 : Band 735 123 510 :=
  band_from_bits 735 123 510 [1, 3, 5, 7, 15, 21, 35, 49, 105, 147, 245, 735] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed4 : Band 495 23 418 :=
  band_from_bits 495 23 418 [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 165, 495] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed5 : Band 585 36 471 :=
  band_from_bits 585 36 471 [1, 3, 5, 9, 13, 15, 39, 45, 65, 117, 195, 585] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed6 : Band 693 60 495 :=
  band_from_bits 693 60 495 [1, 3, 7, 9, 11, 21, 33, 63, 77, 99, 231, 693] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed7 : Band 819 79 558 :=
  band_from_bits 819 79 558 [1, 3, 7, 9, 13, 21, 39, 63, 91, 117, 273, 819] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed8 : Band 825 23 640 :=
  band_from_bits 825 23 640 [1, 3, 5, 11, 15, 25, 33, 55, 75, 165, 275, 825] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed9 : Band 855 57 648 :=
  band_from_bits 855 57 648 [1, 3, 5, 9, 15, 19, 45, 57, 95, 171, 285, 855] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed10 : Band 2145 11 1876 :=
  band_from_bits 2145 11 1876 [1, 3, 5, 11, 13, 15, 33, 39, 55, 65, 143, 165, 195, 429, 715, 2145] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed11 : Band 675 23 542 :=
  band_from_bits 675 23 542 [1, 3, 5, 9, 15, 25, 27, 45, 75, 135, 225, 675] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed12 : Band 1155 3 1146 :=
  band_from_bits 1155 3 1146 [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed13 : Band 1365 3 1320 :=
  band_from_bits 1365 3 1320 [1, 3, 5, 7, 13, 15, 21, 35, 39, 65, 91, 105, 195, 273, 455, 1365] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed14 : Band 1485 23 1372 :=
  band_from_bits 1485 23 1372 [1, 3, 5, 9, 11, 15, 27, 33, 45, 55, 99, 135, 165, 297, 495, 1485] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed15 : Band 1785 15 1656 :=
  band_from_bits 1785 15 1656 [1, 3, 5, 7, 15, 17, 21, 35, 51, 85, 105, 119, 255, 357, 595, 1785] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed16 : Band 2079 27 1734 :=
  band_from_bits 2079 27 1734 [1, 3, 7, 9, 11, 21, 27, 33, 63, 77, 99, 189, 231, 297, 693, 2079] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed17 : Band 2295 12 2013 :=
  band_from_bits 2295 12 2013 [1, 3, 5, 9, 15, 17, 27, 45, 51, 85, 135, 153, 255, 459, 765, 2295] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed18 : Band 2475 23 2338 :=
  band_from_bits 2475 23 2338 [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 165, 225, 275, 495, 825, 2475] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed19 : Band 2625 18 2349 :=
  band_from_bits 2625 18 2349 [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 125, 175, 375, 525, 875, 2625] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed20 : Band 2805 14 2365 :=
  band_from_bits 2805 14 2365 [1, 3, 5, 11, 15, 17, 33, 51, 55, 85, 165, 187, 255, 561, 935, 2805] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed21 : Band 3003 31 2342 :=
  band_from_bits 3003 31 2342 [1, 3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed22 : Band 3135 14 2611 :=
  band_from_bits 3135 14 2611 [1, 3, 5, 11, 15, 19, 33, 55, 57, 95, 165, 209, 285, 627, 1045, 3135] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed23 : Band 3315 28 2705 :=
  band_from_bits 3315 28 2705 [1, 3, 5, 13, 15, 17, 39, 51, 65, 85, 195, 221, 255, 663, 1105, 3315] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed24 : Band 3675 18 3375 :=
  band_from_bits 3675 18 3375 [1, 3, 5, 7, 15, 21, 25, 35, 49, 75, 105, 147, 175, 245, 525, 735, 1225, 3675] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed25 : Band 3705 50 2965 :=
  band_from_bits 3705 50 2965 [1, 3, 5, 13, 15, 19, 39, 57, 65, 95, 195, 247, 285, 741, 1235, 3705] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed26 : Band 3795 26 3091 :=
  band_from_bits 3795 26 3091 [1, 3, 5, 11, 15, 23, 33, 55, 69, 115, 165, 253, 345, 759, 1265, 3795] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed27 : Band 3927 68 2917 :=
  band_from_bits 3927 68 2917 [1, 3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309, 3927] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem seed28 : Band 4389 50 3241 :=
  band_from_bits 4389 50 3241 [1, 3, 7, 11, 19, 21, 33, 57, 77, 133, 209, 231, 399, 627, 1463, 4389] (by decide) (by decide) (by decide) (by decide +kernel)

private def seedChoices : List (ℕ × ℕ × ℕ) := [(105, 18, 69), (315, 3, 306), (525, 18, 449), (735, 123, 510), (495, 23, 418), (585, 36, 471), (693, 60, 495), (819, 79, 558), (825, 23, 640), (855, 57, 648), (2145, 11, 1876), (675, 23, 542), (1155, 3, 1146), (1365, 3, 1320), (1485, 23, 1372), (1785, 15, 1656), (2079, 27, 1734), (2295, 12, 2013), (2475, 23, 2338), (2625, 18, 2349), (2805, 14, 2365), (3003, 31, 2342), (3135, 14, 2611), (3315, 28, 2705), (3675, 18, 3375), (3705, 50, 2965), (3795, 26, 3091), (3927, 68, 2917), (4389, 50, 3241)]

private theorem seed_valid {b A B : ℕ} (h : (b, A, B) ∈ seedChoices) :
    0 < b ∧ A ≤ B ∧ 4 * A ≤ b ∧ b + 1 ≤ 2 * B ∧ 3 * A ≤ B ∧ Band b A B := by
  simp only [seedChoices, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8 | e9 | e10 | e11 | e12 | e13 | e14 | e15 | e16 | e17 | e18 | e19 | e20 | e21 | e22 | e23 | e24 | e25 | e26 | e27 | e28
  · cases e0; exact ⟨by decide, by decide, by decide, by decide, by decide, seed0⟩
  · cases e1; exact ⟨by decide, by decide, by decide, by decide, by decide, seed1⟩
  · cases e2; exact ⟨by decide, by decide, by decide, by decide, by decide, seed2⟩
  · cases e3; exact ⟨by decide, by decide, by decide, by decide, by decide, seed3⟩
  · cases e4; exact ⟨by decide, by decide, by decide, by decide, by decide, seed4⟩
  · cases e5; exact ⟨by decide, by decide, by decide, by decide, by decide, seed5⟩
  · cases e6; exact ⟨by decide, by decide, by decide, by decide, by decide, seed6⟩
  · cases e7; exact ⟨by decide, by decide, by decide, by decide, by decide, seed7⟩
  · cases e8; exact ⟨by decide, by decide, by decide, by decide, by decide, seed8⟩
  · cases e9; exact ⟨by decide, by decide, by decide, by decide, by decide, seed9⟩
  · cases e10; exact ⟨by decide, by decide, by decide, by decide, by decide, seed10⟩
  · cases e11; exact ⟨by decide, by decide, by decide, by decide, by decide, seed11⟩
  · cases e12; exact ⟨by decide, by decide, by decide, by decide, by decide, seed12⟩
  · cases e13; exact ⟨by decide, by decide, by decide, by decide, by decide, seed13⟩
  · cases e14; exact ⟨by decide, by decide, by decide, by decide, by decide, seed14⟩
  · cases e15; exact ⟨by decide, by decide, by decide, by decide, by decide, seed15⟩
  · cases e16; exact ⟨by decide, by decide, by decide, by decide, by decide, seed16⟩
  · cases e17; exact ⟨by decide, by decide, by decide, by decide, by decide, seed17⟩
  · cases e18; exact ⟨by decide, by decide, by decide, by decide, by decide, seed18⟩
  · cases e19; exact ⟨by decide, by decide, by decide, by decide, by decide, seed19⟩
  · cases e20; exact ⟨by decide, by decide, by decide, by decide, by decide, seed20⟩
  · cases e21; exact ⟨by decide, by decide, by decide, by decide, by decide, seed21⟩
  · cases e22; exact ⟨by decide, by decide, by decide, by decide, by decide, seed22⟩
  · cases e23; exact ⟨by decide, by decide, by decide, by decide, by decide, seed23⟩
  · cases e24; exact ⟨by decide, by decide, by decide, by decide, by decide, seed24⟩
  · cases e25; exact ⟨by decide, by decide, by decide, by decide, by decide, seed25⟩
  · cases e26; exact ⟨by decide, by decide, by decide, by decide, by decide, seed26⟩
  · cases e27; exact ⟨by decide, by decide, by decide, by decide, by decide, seed27⟩
  · cases e28; exact ⟨by decide, by decide, by decide, by decide, by decide, seed28⟩

private theorem missSeed0 : MissBand 315 ({2, 307, 310, 311, 312, 313, 314, 317, 622} : Finset ℕ) := by
  refine missBand_from_bad 315 624 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315] ({2, 307, 310, 311, 312, 313, 314, 317, 622} : Finset ℕ) (2 ^ 2 ||| 2 ^ 307 ||| 2 ^ 310 ||| 2 ^ 311 ||| 2 ^ 312 ||| 2 ^ 313 ||| 2 ^ 314 ||| 2 ^ 317 ||| 2 ^ 622)
    (by decide) (by decide +kernel) (by decide) (by decide) ?_ (by decide +kernel)
  intro g _ hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  simp only [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩

private theorem missSeed1 : MissBand 1155 ({2, 1147, 1150, 1151, 1152, 1153, 1154, 1157, 2302} : Finset ℕ) := by
  refine missBand_from_bad 1155 2304 [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155] ({2, 1147, 1150, 1151, 1152, 1153, 1154, 1157, 2302} : Finset ℕ) (2 ^ 2 ||| 2 ^ 1147 ||| 2 ^ 1150 ||| 2 ^ 1151 ||| 2 ^ 1152 ||| 2 ^ 1153 ||| 2 ^ 1154 ||| 2 ^ 1157 ||| 2 ^ 2302)
    (by decide) (by decide +kernel) (by decide) (by decide) ?_ (by decide +kernel)
  intro g _ hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  simp only [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩

private def missChoices : List (ℕ × ℕ × ℕ × Finset ℕ) := [(315, 3, 306, ({2, 307, 310, 311, 312, 313, 314, 317, 622} : Finset ℕ)), (1155, 3, 1146, ({2, 1147, 1150, 1151, 1152, 1153, 1154, 1157, 2302} : Finset ℕ))]

private theorem miss_valid {b A B : ℕ} {G : Finset ℕ} (h : (b, A, B, G) ∈ missChoices) :
    0 < b ∧ A ≤ B ∧ Band b A B ∧ MissBand b G := by
  simp only [missChoices, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with e0 | e1
  · cases e0; exact ⟨by decide, by decide, seed1, missSeed0⟩
  · cases e1; exact ⟨by decide, by decide, seed12, missSeed1⟩


private abbrev geo (p e : ℕ) : ℕ := ∑ i ∈ range (e + 1), p ^ i

private theorem geo_telescopes (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * geo p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [geo]; omega
  | succ e ih =>
    have he : geo p (e + 1) = geo p e + p ^ (e + 1) := by simp [geo, sum_range_succ]
    rw [he, Nat.mul_add, pow_succ p (e + 1)]
    calc
      (p - 1) * geo p e + (p - 1) * p ^ (e + 1) + 1
          = (p - 1) * p ^ (e + 1) + p ^ (e + 1) := by omega
      _ = ((p - 1) + 1) * p ^ (e + 1) := by ring
      _ = p ^ (e + 1) * p := by rw [show p - 1 + 1 = p by omega, Nat.mul_comm]

private theorem overlap {A B a b v x : ℕ} (hAB : A ≤ B) (hab : a ≤ b) (hv : 0 < v)
    (hwidth : A + v ≤ B + 1) (hlo : A + v * a ≤ x) (hhi : x ≤ B + v * b) :
    ∃ y z, A ≤ y ∧ y ≤ B ∧ a ≤ z ∧ z ≤ b ∧ x = y + v * z := by
  let z := min b ((x - A) / v)
  have hzd : z ≤ (x - A) / v := min_le_right _ _
  have hzB : z ≤ b := min_le_left _ _
  have hza : a ≤ z := le_min hab ((Nat.le_div_iff_mul_le hv).mpr (by
    rw [Nat.mul_comm a v]
    omega))
  have hzx : v * z ≤ x - A := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hv).mp hzd
  let y := x - v * z
  have hylo : A ≤ y := by dsimp [y]; omega
  have hyhi : y ≤ B := by
    by_cases hz : z = b
    · dsimp [y]; rw [hz]; omega
    · have he : z = (x - A) / v := by dsimp [z] at *; omega
      have hmm := Nat.mod_lt (x - A) hv
      have hd := Nat.mod_add_div (x - A) v
      rw [← he] at hd
      dsimp [y]; omega
  exact ⟨y, z, hylo, hyhi, hza, hzB, by dsimp [y]; omega⟩

private theorem prime_power_band {m p A B : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hnp : ¬ (p ∣ m)) (hAB : A ≤ B)
    (hwidth : p ≤ B - A + 1) (hband : Band m A B) (e : ℕ) :
    Band (m * p ^ e) (A * geo p e) (B * geo p e) := by
  induction e with
  | zero => simpa [geo] using hband
  | succ e ih =>
    intro x hL hU
    let v := p ^ (e + 1)
    have hv : 0 < v := pow_pos hp.pos _
    have he : geo p (e + 1) = geo p e + v := by simp [geo, v, sum_range_succ]
    rw [he, Nat.mul_add, mul_comm A v] at hL
    rw [he, Nat.mul_add, mul_comm B v] at hU
    have hwidth' : A * geo p e + v ≤ B * geo p e + 1 := by
      have he' := geo_telescopes p e hp.one_lt.le
      change (p - 1) * geo p e + 1 = v at he'
      have hmono := Nat.mul_le_mul_right (geo p e) (show A + (p - 1) ≤ B by omega)
      rw [Nat.add_mul] at hmono
      omega
    obtain ⟨y, z, yl, yu, zl, zu, hxz⟩ := overlap (Nat.mul_le_mul_right _ hAB) hAB hv hwidth' hL hU
    obtain ⟨s, hs, hy⟩ := ih y yl yu
    obtain ⟨t, ht, hz⟩ := hband z zl zu
    have hdis : Disjoint s (t.image (v * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd he
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
      have hdvd := (Nat.mem_divisors.mp (hs hd)).1
      have hcanc : p ^ e * p ∣ p ^ e * m := by
        rw [← pow_succ, mul_comm (p ^ e) m]
        exact (dvd_mul_right v c).trans hdvd
      exact hnp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hcanc)
    refine ⟨s ∪ t.image (v * ·), union_subset ?_ ?_, ?_⟩
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans
        (Nat.mul_dvd_mul_left m (pow_dvd_pow p (by omega))), (Nat.mul_pos hm hv).ne'⟩
    · intro d hd
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      have hdvd : v * c ∣ m * v := by
        rw [mul_comm m v]
        exact Nat.mul_dvd_mul_left v (Nat.mem_divisors.mp (ht hc)).1
      exact Nat.mem_divisors.mpr ⟨hdvd, (Nat.mul_pos hm hv).ne'⟩
    · rw [sum_union hdis, sum_image, ← mul_sum, hy, hz, ← hxz]
      intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hv h

private theorem avoidBand_mul_prime {m A B p : ℕ} {G : Finset ℕ}
    (hm : 0 < m) (hp : p.Prime) (hnp : ¬ p ∣ m)
    (hp_le : p ≤ sigma 1 m + 1)
    (hband : Band m A B) (hmiss : MissBand m G) :
    AvoidBand (m * p) ((A + 1) * p) (B * p) p (G.image (· % p)) := by
  intro x hlo hhi hnot
  set r := x % p
  have hr_lt : r < p := Nat.mod_lt x hp.pos
  have hr_le : r ≤ sigma 1 m := by omega
  have hr_notG : r ∉ G := fun hg =>
    hnot (Finset.mem_image.mpr ⟨r, hg, Nat.mod_eq_of_lt hr_lt⟩)
  obtain ⟨s, hs, hsum_s⟩ := hmiss r hr_le hr_notG
  set z := x / p
  have hdiv : p * z + r = x := Nat.div_add_mod x p
  have hz_lo : A ≤ z := by
    have : (A + 1) * p ≤ p * z + r := by omega
    nlinarith
  have hz_hi : z ≤ B := by
    have : p * z ≤ p * B := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hp.pos
  obtain ⟨t, ht, hsum_t⟩ := hband z hz_lo hz_hi
  have hdis : Disjoint s (t.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd he
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
    exact hnp ((dvd_mul_right p c).trans (Nat.mem_divisors.mp (hs hd)).1)
  refine ⟨s ∪ t.image (p * ·), union_subset ?_ ?_, ?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans (dvd_mul_right m p),
      (Nat.mul_pos hm hp.pos).ne'⟩
  · intro d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    have hdvd : p * c ∣ m * p := by
      rw [mul_comm m p]
      exact Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp (ht hc)).1
    exact Nat.mem_divisors.mpr ⟨hdvd, (Nat.mul_pos hm hp.pos).ne'⟩
  · rw [sum_union hdis, sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      ← mul_sum, hsum_s, hsum_t]
    omega

private theorem avoidBand_clear_prime {m A B p r : ℕ} {F : Finset ℕ}
    (hm : 0 < m) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hnr : ¬ r ∣ m)
    (hAB : A ≤ B) (hcard : 2 * F.card < p)
    (hwidth : (2 * F.card + 1) * r ≤ B - A + 1)
    (havoid : AvoidBand m A B p F) :
    Band (m * r) (A * (r + 1) + 2 * F.card * r) (B * (r + 1) - 2 * F.card * r) := by
  intro x hlo hhi
  set k := F.card
  set z0 := min B ((x - A) / r)
  have hz0_hi : z0 ≤ B := min_le_left _ _
  have hz0_div : z0 ≤ (x - A) / r := min_le_right _ _
  have hr_pos : 0 < r := hr.pos
  have h2k_le : A + 2 * k ≤ B := by
    have h1 : (2 * k + 1) * 1 ≤ (2 * k + 1) * r := Nat.mul_le_mul_left _ hr.pos
    omega
  have hz0_lo : A + 2 * k ≤ z0 := by
    apply le_min h2k_le
    apply (Nat.le_div_iff_mul_le hr_pos).mpr
    have hA1 : A * (r + 1) = A * r + A := by ring
    have hA2 : (A + 2 * k) * r = A * r + 2 * k * r := by ring
    omega
  have hrz0_le : r * z0 ≤ x - A := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hr_pos).mp hz0_div
  set y0 := x - r * z0
  have hy0_lo : A ≤ y0 := by
    have hA1 : A * (r + 1) = A * r + A := by ring
    have hAx : A ≤ x := by omega
    dsimp [y0]; omega
  have hy0_add_le : y0 + 2 * k * r ≤ B := by
    have hB1 : B * (r + 1) = r * B + B := by ring
    have h2kB : 2 * k * r ≤ B * (r + 1) := by
      have h1 : 2 * k * r ≤ B * r := Nat.mul_le_mul_right r (by omega)
      have h2 : B * r ≤ B * (r + 1) := Nat.mul_le_mul_left B (by omega)
      exact h1.trans h2
    by_cases hcz : z0 = B
    · have hx_hi_B : x ≤ r * B + B - 2 * k * r := by rwa [← hB1]
      have hrB_le : r * B ≤ x - A := by rwa [hcz] at hrz0_le
      dsimp [y0]; rw [hcz]; omega
    · have hdiv_eq : z0 = (x - A) / r := by dsimp [z0] at *; omega
      have hmod := Nat.mod_lt (x - A) hr_pos
      have hd := Nat.mod_add_div (x - A) r
      rw [← hdiv_eq] at hd
      have hy0_lt : y0 < A + r := by
        have hAx : A ≤ x := by
          have : A * (r + 1) = A * r + A := by ring
          omega
        dsimp [y0]; omega
      have hmul : (2 * k + 1) * r = 2 * k * r + r := by ring
      omega
  let S : Finset ℕ := range (2 * k + 1)
  let φy : ℕ → ℕ := fun t => (y0 + t * r) % p
  let φz : ℕ → ℕ := fun t => (z0 - t) % p
  have hcop : r.Coprime p := hr.coprime_iff_not_dvd.mpr (fun hd =>
    hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm)
  have hinjy : Set.InjOn φy S := by
    intro t1 ht1 t2 ht2 heq
    have h1 : t1 < p := lt_of_lt_of_le (mem_range.mp ht1) (by omega)
    have h2 : t2 < p := lt_of_lt_of_le (mem_range.mp ht2) (by omega)
    have hmod : y0 + t1 * r ≡ y0 + t2 * r [MOD p] := heq
    have hmul : t1 * r ≡ t2 * r [MOD p] := Nat.ModEq.add_left_cancel' y0 hmod
    have htmod : t1 ≡ t2 [MOD p] := hmul.cancel_right_of_coprime hcop.symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at htmod
    exact htmod
  have hinjz : Set.InjOn φz S := by
    intro t1 ht1 t2 ht2 heq
    have h1r : t1 ≤ 2 * k := Nat.lt_succ_iff.mp (mem_range.mp ht1)
    have h2r : t2 ≤ 2 * k := Nat.lt_succ_iff.mp (mem_range.mp ht2)
    have h1 : t1 < p := by omega
    have h2 : t2 < p := by omega
    have hmod : z0 - t1 ≡ z0 - t2 [MOD p] := heq
    have hadd : (z0 - t1) + (t1 + t2) ≡ (z0 - t2) + (t1 + t2) [MOD p] := hmod.add_right _
    have hl : (z0 - t1) + (t1 + t2) = z0 + t2 := by omega
    have hr' : (z0 - t2) + (t1 + t2) = z0 + t1 := by omega
    rw [hl, hr'] at hadd
    have htmod : t2 ≡ t1 [MOD p] := Nat.ModEq.add_left_cancel' z0 hadd
    rw [Nat.ModEq, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1] at htmod
    exact htmod.symm
  let badY : Finset ℕ := S.filter (fun t => φy t ∈ F)
  let badZ : Finset ℕ := S.filter (fun t => φz t ∈ F)
  have hcardY : badY.card ≤ k := by
    have h1 : (badY.image φy).card ≤ F.card := card_le_card (by
      intro a ha; obtain ⟨t, ht, rfl⟩ := mem_image.mp ha; exact (mem_filter.mp ht).2)
    rwa [card_image_of_injOn (hinjy.mono (fun _ ht => (mem_filter.mp ht).1))] at h1
  have hcardZ : badZ.card ≤ k := by
    have h1 : (badZ.image φz).card ≤ F.card := card_le_card (by
      intro a ha; obtain ⟨t, ht, rfl⟩ := mem_image.mp ha; exact (mem_filter.mp ht).2)
    rwa [card_image_of_injOn (hinjz.mono (fun _ ht => (mem_filter.mp ht).1))] at h1
  have hcardU : (badY ∪ badZ).card < S.card := by
    have hu := card_union_le badY badZ
    have hS : S.card = 2 * k + 1 := card_range _
    omega
  obtain ⟨t, htS, htNotU⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardU
  have ht_le : t ≤ 2 * k := Nat.lt_succ_iff.mp (mem_range.mp htS)
  have hy_good : (y0 + t * r) % p ∉ F := fun hmem =>
    htNotU (mem_union_left _ (mem_filter.mpr ⟨htS, hmem⟩))
  have hz_good : (z0 - t) % p ∉ F := fun hmem =>
    htNotU (mem_union_right _ (mem_filter.mpr ⟨htS, hmem⟩))
  have htr_le : t * r ≤ 2 * k * r := Nat.mul_le_mul_right r ht_le
  obtain ⟨s, hs, hsum_s⟩ := havoid (y0 + t * r) (by omega) (by omega) hy_good
  obtain ⟨u, hu, hsum_u⟩ := havoid (z0 - t) (by omega) (by omega) hz_good
  have hdis : Disjoint s (u.image (r * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd he
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
    exact hnr ((dvd_mul_right r c).trans (Nat.mem_divisors.mp (hs hd)).1)
  refine ⟨s ∪ u.image (r * ·), union_subset ?_ ?_, ?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans (dvd_mul_right m r),
      (Nat.mul_pos hm hr.pos).ne'⟩
  · intro d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    have hdvd : r * c ∣ m * r := by
      rw [mul_comm m r]
      exact Nat.mul_dvd_mul_left r (Nat.mem_divisors.mp (hu hc)).1
    exact Nat.mem_divisors.mpr ⟨hdvd, (Nat.mul_pos hm hr.pos).ne'⟩
  · rw [sum_union hdis, sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hr.pos h),
      ← mul_sum, hsum_s, hsum_u]
    have hmul_sub : r * (z0 - t) = r * z0 - r * t := Nat.mul_sub r z0 t
    have hrt_le : r * t ≤ r * z0 := Nat.mul_le_mul_left r (by omega)
    have htr_eq : t * r = r * t := Nat.mul_comm t r
    have hAx : A ≤ x := by
      have : A * (r + 1) = A * r + A := by ring
      omega
    have hrz0_x : r * z0 ≤ x := by omega
    dsimp [y0]; omega

private theorem linear_cover {w d L z : ℕ} (hd : 0 < d) (hgap : d ≤ w + 1)
    (hz : z ≤ w + L * d) :
    ∃ a ≤ w, ∃ c ≤ L, z = a + c * d := by
  by_cases h : z ≤ L * d
  · refine ⟨z % d, ?_, z / d, ?_, (Nat.mod_add_div' z d).symm⟩
    · have := Nat.mod_lt z hd; omega
    · exact (Nat.div_le_div_right h).trans (by simp [hd.ne'])
  · exact ⟨z - L * d, by omega, L, le_rfl, by omega⟩

private theorem pair_layer_cover {w p q k0 z : ℕ} (hpq : p < q) (hgap : q - p ≤ w + 1)
    (hk0 : k0 ≤ w) (hstep : p ≤ w + 1 + k0 * (q - p))
    (hlo : k0 * p ≤ z) (hhi : z ≤ w * (p + q + 1) - k0 * p) :
    ∃ a ≤ w, ∃ b ≤ w, ∃ c ≤ w, z = a + b * p + c * q := by
  by_cases hp0 : p = 0
  · subst hp0
    have hq : q ≤ w + 1 := by omega
    have hz : z ≤ w + w * q := by
      have : w * (0 + q + 1) = w + w * q := by ring
      omega
    obtain ⟨a, ha, c, hc, he⟩ := linear_cover (by omega : 0 < q) hq hz
    exact ⟨a, ha, 0, Nat.zero_le w, c, hc, by simpa using he⟩
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
  suffices half : ∀ z : ℕ, k0 * p ≤ z → z ≤ w * q + w →
      ∃ a ≤ w, ∃ b ≤ w, ∃ c ≤ w, z = a + b * p + c * q by
    by_cases hmid : z ≤ w * q + w
    · exact half z hlo hmid
    · have hle_tot : z ≤ w * (p + q + 1) := by omega
      have hz'_lo : k0 * p ≤ w * (p + q + 1) - z := by omega
      have hz'_hi : w * (p + q + 1) - z ≤ w * q + w := by
        have h1 : w * (p + q + 1) = w + w * p + w * q := by ring
        have h2 : w * p ≤ w * q := Nat.mul_le_mul_left w hpq.le
        omega
      obtain ⟨a, ha, b, hb, c, hc, he⟩ := half (w * (p + q + 1) - z) hz'_lo hz'_hi
      refine ⟨w - a, by omega, w - b, by omega, w - c, by omega, ?_⟩
      have h1 : (w - a) + (w - b) * p + (w - c) * q + (a + b * p + c * q) = w * (p + q + 1) := by
        have hbp : (w - b) * p + b * p = w * p := by rw [← Nat.add_mul, Nat.sub_add_cancel hb]
        have hcq : (w - c) * q + c * q = w * q := by rw [← Nat.add_mul, Nat.sub_add_cancel hc]
        have hw1 : w * (p + q + 1) = w + w * p + w * q := by ring
        omega
      omega
  intro z hz_lo hz_hi
  let s := min w (z / p)
  have hs_lo : k0 ≤ s := le_min hk0 ((Nat.le_div_iff_mul_le hp_pos).mpr hz_lo)
  have hs_hi : s ≤ w := min_le_left _ _
  have hsp_le : s * p ≤ z := by
    have : s ≤ z / p := min_le_right _ _
    exact (Nat.mul_le_mul_right p this).trans (Nat.div_mul_le_self z p)
  have hz_le_sqw : z ≤ s * q + w := by
    by_cases hsw : s = w
    · rwa [hsw]
    · have hs_eq : s = z / p := by dsimp [s] at hsw ⊢; omega
      have hr : z < (s + 1) * p := by
        rw [hs_eq]
        have := Nat.lt_mul_div_succ z hp_pos
        rw [Nat.mul_comm] at this
        simpa [Nat.add_mul, Nat.mul_comm] using this
      have hmul : k0 * (q - p) ≤ s * (q - p) := Nat.mul_le_mul_right (q - p) hs_lo
      have hsq : s * p + s * (q - p) = s * q := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hpq.le]
      have hsp_succ : (s + 1) * p = s * p + p := by ring
      omega
  have ht_hi : z - s * p ≤ w + s * (q - p) := by
    have hsq : s * p + s * (q - p) = s * q := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hpq.le]
    omega
  obtain ⟨a, ha, c, hc, he⟩ := linear_cover (by omega : 0 < q - p) hgap ht_hi
  refine ⟨a, ha, s - c, by omega, c, hc.trans hs_hi, ?_⟩
  have hsub : (s - c) * p + c * p = s * p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hc]
  have hq' : c * p + c * (q - p) = c * q := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hpq.le]
  omega

private theorem sum_disjoint_union_layers {α : Type*} [DecidableEq α] {f : α → ℕ}
    {s₁ s₂ s₃ : Finset α} (h12 : Disjoint s₁ s₂) (h13 : Disjoint s₁ s₃)
    (h23 : Disjoint s₂ s₃) :
    ∑ x ∈ (s₁ ∪ s₂) ∪ s₃, f x = ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x + ∑ x ∈ s₃, f x := by
  rw [sum_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩), sum_union h12]

private theorem two_prime_pow_band_simple {m p q e f A B k0 : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hnp : ¬ p ∣ m) (hnq : ¬ q ∣ m) (he : 0 < e) (hf : 0 < f)
    (huv : p ^ e < q ^ f) (hAB : A ≤ B) (hk0 : k0 ≤ B - A)
    (hgap : q ^ f - p ^ e ≤ B - A + 1)
    (hstep : p ^ e ≤ B - A + 1 + k0 * (q ^ f - p ^ e))
    (hlayer : p ^ e * q ^ f ≤ (B - A) * (p ^ e + q ^ f + 1) - 2 * k0 * p ^ e + 1)
    (hband : Band m A B) :
    Band (m * (p ^ e * q ^ f))
      (A * (p ^ e + 1) * (q ^ f + 1) + k0 * p ^ e)
      (B * (p ^ e + 1) * (q ^ f + 1) - k0 * p ^ e) := by
  set u := p ^ e
  set v := q ^ f
  set w := B - A
  set L := A * (u + v + 1) + k0 * u
  set R := B * (u + v + 1) - k0 * u
  have hu_pos : 0 < u := pow_pos hp.pos e
  have hv_pos : 0 < v := pow_pos hq.pos f
  have hndvd_pq : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hndvd_qp : ¬ q ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hndvd_pv : ¬ p ∣ v := fun h => hndvd_pq (hp.dvd_of_dvd_pow h)
  have hndvd_qu : ¬ q ∣ u := fun h => hndvd_qp (hq.dvd_of_dvd_pow h)
  have hm_ne : m * (u * v) ≠ 0 := (Nat.mul_pos hm (Nat.mul_pos hu_pos hv_pos)).ne'
  have hABu : k0 * u ≤ w * (u + v + 1) := by
    calc k0 * u ≤ w * u := Nat.mul_le_mul_right u hk0
      _ ≤ w * (u + v + 1) := Nat.mul_le_mul_left w (by omega)
  have h2k : 2 * k0 * u ≤ w * (u + v + 1) := by
    by_contra! hlt
    have h0 : w * (u + v + 1) - 2 * k0 * u = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [h0] at hlayer
    have : 2 ≤ u * v := by nlinarith
    omega
  have hkk : k0 * u + k0 * u = 2 * k0 * u := by ring
  have hLR : L ≤ R := by
    have h1 : A * (u + v + 1) + w * (u + v + 1) = B * (u + v + 1) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hAB]
    omega
  have base3 : ∀ y : ℕ, L ≤ y → y ≤ R →
      ∃ s ⊆ (m * (u * v)).divisors, (∀ d ∈ s, ¬ u * v ∣ d) ∧ ∑ d ∈ s, d = y := by
    intro y hy_lo hy_hi
    set z := y - A * (u + v + 1)
    have hz_lo : k0 * u ≤ z := by omega
    have hz_hi : z ≤ w * (u + v + 1) - k0 * u := by
      have h1 : A * (u + v + 1) + w * (u + v + 1) = B * (u + v + 1) := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hAB]
      omega
    obtain ⟨a, ha, b, hb, c, hc, hz_eq⟩ := pair_layer_cover huv hgap hk0 hstep hz_lo hz_hi
    obtain ⟨s₁, hs₁, hsum₁⟩ := hband (A + a) (by omega) (by omega)
    obtain ⟨s₂, hs₂, hsum₂⟩ := hband (A + b) (by omega) (by omega)
    obtain ⟨s₃, hs₃, hsum₃⟩ := hband (A + c) (by omega) (by omega)
    have h12 : Disjoint s₁ (s₂.image (u * ·)) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx1 hx2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx2
      have hpu : p ∣ u := dvd_pow_self p he.ne'
      exact hnp (hpu.trans ((dvd_mul_right u d).trans (Nat.mem_divisors.mp (hs₁ hx1)).1))
    have h13 : Disjoint s₁ (s₃.image (v * ·)) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx1 hx3
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx3
      have hqv : q ∣ v := dvd_pow_self q hf.ne'
      exact hnq (hqv.trans ((dvd_mul_right v d).trans (Nat.mem_divisors.mp (hs₁ hx1)).1))
    have h23 : Disjoint (s₂.image (u * ·)) (s₃.image (v * ·)) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx2 hx3
      obtain ⟨d2, hd2, rfl⟩ := Finset.mem_image.mp hx2
      obtain ⟨d3, _, heq⟩ := Finset.mem_image.mp hx3
      have hqv : q ∣ v := dvd_pow_self q hf.ne'
      have : q ∣ u * d2 := hqv.trans (heq.symm ▸ dvd_mul_right v d3)
      exact hnq ((hq.dvd_mul.mp this).resolve_left hndvd_qu |>.trans (Nat.mem_divisors.mp (hs₂ hd2)).1)
    refine ⟨(s₁ ∪ s₂.image (u * ·)) ∪ s₃.image (v * ·), ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs₁ hx)).1.trans (dvd_mul_right m _), hm_ne⟩
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        exact Nat.mem_divisors.mpr ⟨by
          have : u * d ∣ u * (m * v) := Nat.mul_dvd_mul_left u ((Nat.mem_divisors.mp (hs₂ hd)).1.trans (dvd_mul_right m v))
          rwa [show u * (m * v) = m * (u * v) by ring] at this, hm_ne⟩
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        exact Nat.mem_divisors.mpr ⟨by
          have : v * d ∣ v * (m * u) := Nat.mul_dvd_mul_left v ((Nat.mem_divisors.mp (hs₃ hd)).1.trans (dvd_mul_right m u))
          rwa [show v * (m * u) = m * (u * v) by ring] at this, hm_ne⟩
    · intro x hx hdiv
      simp only [Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · have hpu : p ∣ u := dvd_pow_self p he.ne'
        exact hnp ((hpu.trans (dvd_mul_right u v)).trans (hdiv.trans (Nat.mem_divisors.mp (hs₁ hx)).1))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        have hqv : q ∣ v := dvd_pow_self q hf.ne'
        have : q ∣ u * d := hqv.trans ((dvd_mul_left v u).trans hdiv)
        exact hnq ((hq.dvd_mul.mp this).resolve_left hndvd_qu |>.trans (Nat.mem_divisors.mp (hs₂ hd)).1)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        have hpu : p ∣ u := dvd_pow_self p he.ne'
        have : p ∣ v * d := hpu.trans ((dvd_mul_right u v).trans hdiv)
        exact hnp ((hp.dvd_mul.mp this).resolve_left hndvd_pv |>.trans (Nat.mem_divisors.mp (hs₃ hd)).1)
    · rw [sum_disjoint_union_layers h12 h13 h23,
          Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hu_pos h),
          Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hv_pos h),
          ← Finset.mul_sum, ← Finset.mul_sum, hsum₁, hsum₂, hsum₃]
      have hA : A * (u + v + 1) + z = y := by
        dsimp [z]
        have : A * (u + v + 1) ≤ y := by dsimp [L] at hy_lo; omega
        omega
      have : (A + a) + u * (A + b) + v * (A + c) = A * (u + v + 1) + (a + b * u + c * v) := by ring
      rw [this, ← hz_eq, hA]
  intro x hx_lo hx_hi
  have hB1_add : A * (u + v + 1) + w * (u + v + 1) = B * (u + v + 1) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hAB]
  have h2k : 2 * k0 * u ≤ w * (u + v + 1) := by
    by_contra! hlt
    have h0 : w * (u + v + 1) - 2 * k0 * u = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [h0] at hlayer
    have : 2 ≤ u * v := by nlinarith
    omega
  have hwidth : u * v ≤ R - L + 1 := by
    have hkk : k0 * u + k0 * u = 2 * k0 * u := by ring
    have hRL : R - L = w * (u + v + 1) - 2 * k0 * u := by dsimp [L, R]; omega
    omega
  have hx_lo' : L + u * v * A ≤ x := by
    have : L + u * v * A = A * (u + 1) * (v + 1) + k0 * u := by dsimp [L]; ring
    omega
  have hx_hi' : x ≤ R + u * v * B := by
    have hB1 : B * (u + 1) * (v + 1) = B * (u + v + 1) + u * v * B := by ring
    have hB2 : k0 * u ≤ B * (u + v + 1) := by omega
    dsimp [R] at hx_hi ⊢
    have hx_hi2 : x ≤ B * (u + v + 1) + u * v * B - k0 * u := by rwa [← hB1]
    omega
  let z := min B ((x - L) / (u * v))
  have huv_pos : 0 < u * v := Nat.mul_pos hu_pos hv_pos
  have hzB : z ≤ B := min_le_left _ _
  have hzA : A ≤ z := le_min hAB ((Nat.le_div_iff_mul_le huv_pos).mpr (by
    have : A * (u * v) = u * v * A := by ring
    omega))
  have hmul_le : u * v * z ≤ x - L := by
    have hzd : z ≤ (x - L) / (u * v) := min_le_right _ _
    have := Nat.mul_le_mul_right (u * v) hzd
    rw [Nat.mul_comm] at this
    exact this.trans (Nat.div_mul_le_self (x - L) (u * v))
  have hzy_lo : L ≤ x - u * v * z := by omega
  have hzy_hi : x - u * v * z ≤ R := by
    by_cases hzb : z = B
    · rw [hzb]; omega
    · have hzeq : z = (x - L) / (u * v) := by dsimp [z] at hzb ⊢; omega
      have hlt : x - L < (z + 1) * (u * v) := by
        rw [hzeq]
        have := Nat.lt_mul_div_succ (x - L) huv_pos
        rw [Nat.mul_comm] at this
        simpa [Nat.add_mul, Nat.mul_comm] using this
      have : (z + 1) * (u * v) = u * v * z + u * v := by ring
      omega
  obtain ⟨s, hs_sub, hs_nodiv, hs_sum⟩ := base3 (x - u * v * z) hzy_lo hzy_hi
  obtain ⟨t, ht_sub, ht_sum⟩ := hband z hzA hzB
  have hdisj : Disjoint s (t.image (u * v * ·)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd1 hd2
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd2
    exact hs_nodiv (u * v * c) hd1 (dvd_mul_right _ _)
  refine ⟨s ∪ t.image (u * v * ·), Finset.union_subset hs_sub ?_, ?_⟩
  · intro d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨by
      have : u * v * c ∣ u * v * m := Nat.mul_dvd_mul_left (u * v) (Nat.mem_divisors.mp (ht_sub hc)).1
      rwa [show u * v * m = m * (u * v) by ring] at this, by positivity⟩
  · rw [Finset.sum_union hdisj,
        Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left huv_pos h),
        ← Finset.mul_sum, hs_sum, ht_sum]
    omega

private theorem layer_sum {m p e a b : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnp : ¬ p ∣ m)
    (ha : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = a)
    (hb : ∃ t ⊆ (m * p ^ e).divisors, ∑ d ∈ t, d = b) :
    ∃ u ⊆ (m * p ^ (e + 1)).divisors, ∑ d ∈ u, d = a + p * b := by
  obtain ⟨s, hs, hsumS⟩ := ha
  obtain ⟨t, ht, hsumT⟩ := hb
  have hpos : m * p ^ (e + 1) ≠ 0 := (Nat.mul_pos hm (pow_pos hp.pos _)).ne'
  have hform : m * p ^ (e + 1) = p * (m * p ^ e) := by rw [pow_succ']; ring
  have hdis : Disjoint s (t.image (p * ·)) := by
    apply Finset.disjoint_left.mpr
    intro d hd ht'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht'
    exact hnp ((dvd_mul_right p x).trans (Nat.mem_divisors.mp (hs hd)).1)
  refine ⟨s ∪ t.image (p * ·), union_subset ?_ ?_, ?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans (dvd_mul_right m _), hpos⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨hform ▸ Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp (ht hx)).1, hpos⟩
  · rw [sum_union hdis, sum_image, ← mul_sum, hsumS, hsumT]
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h

private theorem minus_one_pow {m p e : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnp : ¬ p ∣ m)
    (hbase : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = (m - 1) / 2)
    (hdig : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = (p - 1) / 2)
    (hmOdd : Odd m) (hpOdd : Odd p) :
    ∃ s ⊆ (m * p ^ e).divisors, ∑ d ∈ s, d = (m * p ^ e - 1) / 2 := by
  have hmR := Nat.odd_iff.mp hmOdd
  have hpR := Nat.odd_iff.mp hpOdd
  induction e with
  | zero => simpa using hbase
  | succ e ih =>
    have hmpOdd : Odd (m * p ^ (e + 1)) := hmOdd.mul hpOdd.pow
    have hmpeOdd : Odd (m * p ^ e) := hmOdd.mul hpOdd.pow
    have hmpR := Nat.odd_iff.mp hmpOdd
    have hmpeR := Nat.odd_iff.mp hmpeOdd
    obtain ⟨s, hs, hsum⟩ := layer_sum hm hp hnp hdig ih
    refine ⟨s, hs, ?_⟩
    rw [hsum]
    have hpow : m * p ^ (e + 1) = p * (m * p ^ e) := by rw [pow_succ']; ring
    rw [hpow]
    have h1 : 2 * ((p - 1) / 2) = p - 1 := by omega
    have h2 : 2 * ((m * p ^ e - 1) / 2) = m * p ^ e - 1 := by omega
    have h3 : 2 * ((p - 1) / 2 + p * ((m * p ^ e - 1) / 2)) = p * (m * p ^ e) - 1 := by
      have hmp1 : 1 ≤ m * p ^ e := Nat.mul_pos hm (pow_pos hp.pos _)
      rw [Nat.mul_add, ← mul_assoc, mul_comm 2 p, mul_assoc, h1, h2]
      calc (p - 1) + p * (m * p ^ e - 1)
          = (p - 1) + (p * (m * p ^ e) - p) := by rw [Nat.mul_sub_left_distrib, mul_one]
        _ = p * (m * p ^ e) - 1 := by
            have : p ≤ p * (m * p ^ e) := Nat.le_mul_of_pos_right p hmp1
            omega
    omega

private theorem final_prime_power_high {m p e A B : ℕ}
    (hmOdd : Odd m) (hp : p.Prime) (hp3 : 3 ≤ p) (hnp : ¬ p ∣ m) (he : 0 < e)
    (hband : Band m A B)
    (hlo : 2 * A ≤ m) (hhi : m + 1 ≤ 2 * B)
    (hpLo : 2 * A + 1 ≤ p) (hpHi : p ≤ 2 * B - 1) :
    ∃ s ⊆ (m * p ^ e).divisors, ∑ d ∈ s, d = (m * p ^ e + 1) / 2 := by
  have hm : 0 < m := hmOdd.pos
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hmR := Nat.odd_iff.mp hmOdd
  have hpR := Nat.odd_iff.mp hpOdd
  have hbase : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = (m - 1) / 2 :=
    hband ((m - 1) / 2) (by omega) (by omega)
  have hdig : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = (p - 1) / 2 :=
    hband ((p - 1) / 2) (by omega) (by omega)
  have hfirst : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = (p + 1) / 2 :=
    hband ((p + 1) / 2) (by omega) (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hprev := minus_one_pow (e := j) hm hp hnp hbase hdig hmOdd hpOdd
  obtain ⟨s, hs, hsum⟩ := layer_sum hm hp hnp hfirst hprev
  refine ⟨s, hs, ?_⟩
  rw [hsum]
  have hpow : m * p ^ (j + 1) = p * (m * p ^ j) := by rw [pow_succ']; ring
  have hmpjOdd : Odd (m * p ^ j) := hmOdd.mul hpOdd.pow
  have hmpjR := Nat.odd_iff.mp hmpjOdd
  rw [hpow]
  have h1 : 2 * ((p + 1) / 2) = p + 1 := by omega
  have h2 : 2 * ((m * p ^ j - 1) / 2) = m * p ^ j - 1 := by omega
  have h3' : 2 * ((p + 1) / 2 + p * ((m * p ^ j - 1) / 2)) = p * (m * p ^ j) + 1 := by
    have hmp1 : 1 ≤ m * p ^ j := Nat.mul_pos hm (pow_pos hp.pos _)
    rw [Nat.mul_add, ← mul_assoc, mul_comm 2 p, mul_assoc, h1, h2]
    calc (p + 1) + p * (m * p ^ j - 1)
        = (p + 1) + (p * (m * p ^ j) - p) := by rw [Nat.mul_sub_left_distrib, mul_one]
      _ = p * (m * p ^ j) + 1 := by
          have : p ≤ p * (m * p ^ j) := Nat.le_mul_of_pos_right p hmp1
          omega
  omega

private theorem prime_lt_of_def2 {m p e : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hnp : ¬ p ∣ m)
    (hdef2 : sigma 1 m + 2 ≤ 2 * m) (habund : IsAbundant (m * p ^ e)) :
    p < m := by
  have hco : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.mpr hnp).pow_left e
  have hsig : 2 * m * p ^ e < sigma 1 m * geo p e := by
    unfold IsAbundant at habund
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m * p ^ e)
    have hmul : sigma 1 (m * p ^ e) = sigma 1 m * geo p e := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hco.symm, sigma_one_apply_prime_pow hp]
    rw [← hmul, sigma_one_apply, htot]
    linarith
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp2 : 2 ≤ p := hp.two_le
  have ht := geo_telescopes p e hp1
  rw [pow_succ] at ht
  have hmul_lt : 2 * m * (p - 1) < sigma 1 m * p := by
    have h1 : (p - 1) * (2 * m * p ^ e) < (p - 1) * (sigma 1 m * geo p e) :=
      Nat.mul_lt_mul_of_pos_left hsig (by omega)
    have h2 : (p - 1) * (sigma 1 m * geo p e) = sigma 1 m * ((p - 1) * geo p e) := by ring
    have h3 : sigma 1 m * ((p - 1) * geo p e) < sigma 1 m * (p ^ e * p) := by
      have hspos : 0 < sigma 1 m := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm)
          ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩⟩
      exact Nat.mul_lt_mul_of_pos_left (by omega) hspos
    have h4 : 2 * m * (p - 1) * p ^ e < sigma 1 m * p * p ^ e := by
      have : 2 * m * (p - 1) * p ^ e = (p - 1) * (2 * m * p ^ e) := by ring
      have : sigma 1 m * p * p ^ e = sigma 1 m * (p ^ e * p) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h4
  have hsub : (2 * m - sigma 1 m) * p < 2 * m := by
    have : sigma 1 m ≤ 2 * m := by omega
    have h1 : 2 * m * (p - 1) + 2 * m = 2 * m * p := by
      have : (p - 1) + 1 = p := by omega
      calc 2 * m * (p - 1) + 2 * m = 2 * m * ((p - 1) + 1) := by ring
        _ = 2 * m * p := by rw [this]
    have h2 : (2 * m - sigma 1 m) * p + sigma 1 m * p = 2 * m * p := by
      rw [← Nat.add_mul, Nat.sub_add_cancel this]
    omega
  have h2p : 2 * p ≤ (2 * m - sigma 1 m) * p := Nat.mul_le_mul_right p (by omega)
  omega

private inductive Trail2 : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | seed {b A B : ℕ} : (b, A, B) ∈ seedChoices → Trail2 b 1 A B 1
  | avoid {b A B : ℕ} {G : Finset ℕ} {p r : ℕ} :
      (b, A, B, G) ∈ missChoices →
      p.Prime → ¬ p ∣ b → p ≤ sigma 1 b + 1 →
      r.Prime → p ≠ r → ¬ r ∣ b →
      2 * G.card < p →
      (2 * G.card + 1) * r ≤ (B - A - 1) * p + 1 →
      4 * ((A + 1) * p * (r + 1) + 2 * G.card * r) ≤ b * p * r →
      b * p * r + 1 ≤ 2 * (B * p * (r + 1) - 2 * G.card * r) →
      Trail2 (b * p * r) 1 ((A + 1) * p * (r + 1) + 2 * G.card * r) (B * p * (r + 1) - 2 * G.card * r) 1
  | step1 {b q A B C p e : ℕ} :
      Trail2 b q A B C → p.Prime → ¬ p ∣ b * q → p ≤ (B - A) * C + 1 → 0 < e →
      Trail2 b (q * p ^ e) A B (C * geo p e)
  | step2 {b q A B C p q' e f k0 : ℕ} :
      Trail2 b q A B C → p.Prime → q'.Prime → p ≠ q' →
      ¬ p ∣ b * q → ¬ q' ∣ b * q → 0 < e → 0 < f →
      p ^ e < q' ^ f → k0 ≤ (B - A) * C →
      q' ^ f - p ^ e ≤ (B - A) * C + 1 →
      p ^ e ≤ (B - A) * C + 1 + k0 * (q' ^ f - p ^ e) →
      p ^ e * q' ^ f ≤ ((B - A) * C) * (p ^ e + q' ^ f + 1) - 2 * k0 * p ^ e + 1 →
      4 * (A * C * (p ^ e + 1) * (q' ^ f + 1) + k0 * p ^ e) ≤ b * q * (p ^ e * q' ^ f) →
      b * q * (p ^ e * q' ^ f) + 1 ≤ 2 * (B * C * (p ^ e + 1) * (q' ^ f + 1) - k0 * p ^ e) →
      Trail2 (b * q * (p ^ e * q' ^ f)) 1
        (A * C * (p ^ e + 1) * (q' ^ f + 1) + k0 * p ^ e)
        (B * C * (p ^ e + 1) * (q' ^ f + 1) - k0 * p ^ e) 1

private theorem trail2_sound {b q A B C : ℕ} (h : Trail2 b q A B C) :
    2 ≤ b ∧ 0 < q ∧ sigma 1 q = C ∧ A ≤ B ∧ 4 * A ≤ b ∧ b + 1 ≤ 2 * B ∧
      Band (b * q) (A * C) (B * C) := by
  induction h with
  | @seed b A B hs =>
    obtain ⟨hb, hAB, h4, h2, _, hband⟩ := seed_valid hs
    have h2b : 2 ≤ b := by
      simp only [seedChoices, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> decide
    exact ⟨h2b, by decide, by simp, hAB, h4, h2, by simpa using hband⟩
  | @avoid b A B G p r hm hp hnp hp_le hr hpr hnr hcard hw h4 h2 =>
    obtain ⟨hb, hAB, hband, hmiss⟩ := miss_valid hm
    have hAB1 : A + 1 ≤ B := by
      have hpr_pos : 0 < p * (r + 1) := Nat.mul_pos hp.pos (by omega)
      have hsub_le : B * p * (r + 1) - 2 * G.card * r ≤ B * p * (r + 1) := Nat.sub_le _ _
      have hmul_le : (2 * (A + 1)) * (p * (r + 1)) ≤ B * (p * (r + 1)) := by nlinarith
      have hle := Nat.le_of_mul_le_mul_right hmul_le hpr_pos
      omega
    have hFcard : (G.image (· % p)).card ≤ G.card := Finset.card_image_le
    have hav := avoidBand_mul_prime hb hp hnp hp_le hband hmiss
    have hclr := avoidBand_clear_prime (Nat.mul_pos hb hp.pos) hp hr hpr
      (fun hd => by
        rcases hr.dvd_mul.mp hd with h1 | h2
        · exact hnr h1
        · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h2).symm)
      (Nat.mul_le_mul_right p hAB1)
      (by omega)
      (by
        have hsub : B * p - (A + 1) * p = (B - A - 1) * p := by
          rw [show B - A - 1 = B - (A + 1) by omega, Nat.sub_mul]
        have hm1 : (2 * (G.image (· % p)).card + 1) * r ≤ (2 * G.card + 1) * r :=
          Nat.mul_le_mul_right r (by omega)
        omega)
      hav
    have hlo_rel : (A + 1) * p * (r + 1) + 2 * (G.image (· % p)).card * r ≤
        (A + 1) * p * (r + 1) + 2 * G.card * r := by
      have : 2 * (G.image (· % p)).card * r ≤ 2 * G.card * r :=
        Nat.mul_le_mul_right r (by omega)
      omega
    have hhi_rel : B * p * (r + 1) - 2 * G.card * r ≤
        B * p * (r + 1) - 2 * (G.image (· % p)).card * r := by
      have : 2 * (G.image (· % p)).card * r ≤ 2 * G.card * r :=
        Nat.mul_le_mul_right r (by omega)
      omega
    have hband' : Band (b * p * r) ((A + 1) * p * (r + 1) + 2 * G.card * r)
        (B * p * (r + 1) - 2 * G.card * r) :=
      fun x hx1 hx2 => hclr x (le_trans hlo_rel hx1) (le_trans hx2 hhi_rel)
    refine ⟨by
      have h2le : 2 ≤ b * p * r := by
        calc 2 ≤ 1 * 2 * 2 := by decide
          _ ≤ b * p * r := Nat.mul_le_mul (Nat.mul_le_mul hb hp.two_le) hr.two_le
      exact h2le, by decide, by simp, ?_, h4, h2, by simpa using hband'⟩
    omega
  | @step1 b q A B C p e _ hp hnot hw _ ih =>
    obtain ⟨hb, hq, hC, hAB, h4, h2, hband⟩ := ih
    have coP : p.Coprime q :=
      hp.coprime_iff_not_dvd.mpr (fun hd => hnot (dvd_mul_of_dvd_right hd _))
    have hsig : sigma 1 (q * p ^ e) = C * geo p e := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (coP.symm.pow_right _),
        hC, sigma_one_apply_prime_pow hp]
    have hw' : p ≤ B * C - A * C + 1 := by rwa [← Nat.sub_mul]
    have hband' := prime_power_band (Nat.mul_pos (by omega) hq) hp hnot
      (Nat.mul_le_mul_right C hAB) hw' hband e
    refine ⟨hb, Nat.mul_pos hq (pow_pos hp.pos _), hsig, hAB, h4, h2, ?_⟩
    simpa only [mul_assoc] using hband'
  | @step2 b q A B C p q' e f k0 _ hp hq' hne hnp hnq he hf huv hk0 hgap hstep hlayer h4 h2 ih =>
    obtain ⟨hb, hq, _, hAB, _, _, hband⟩ := ih
    have hsub : B * C - A * C = (B - A) * C := (Nat.sub_mul B A C).symm
    have hband' := two_prime_pow_band_simple (Nat.mul_pos (by omega) hq) hp hq' hne hnp hnq he hf huv
      (Nat.mul_le_mul_right C hAB) (hsub ▸ hk0) (hsub ▸ hgap) (hsub ▸ hstep) (hsub ▸ hlayer) hband
    refine ⟨by
        have h1 : 1 ≤ q * (p ^ e * q' ^ f) :=
          Nat.mul_pos hq (Nat.mul_pos (pow_pos hp.pos e) (pow_pos hq'.pos f))
        nlinarith,
      by decide, by simp, ?_, h4, h2, by simpa using hband'⟩
    omega

private def Certified (n : ℕ) : Prop :=
  (∃ b q A B C, Trail2 b q A B C ∧ n = b * q) ∨
  (∃ b q A B C p e, Trail2 b q A B C ∧ 3 * A ≤ B ∧ p.Prime ∧ ¬ p ∣ b * q ∧ 0 < e ∧
    (p ≤ 2 * (B * C) - 1 ∨ sigma 1 (b * q) + 2 ≤ 2 * (b * q)) ∧ n = (b * q) * p ^ e)

private theorem half_from_trail2 {b q A B C : ℕ} (ht : Trail2 b q A B C)
    (primitive : ∀ d ∈ (b * q).properDivisors, ¬ IsAbundant d) :
    ∃ s ⊆ (b * q).divisors, ∑ d ∈ s, d = (b * q + 1) / 2 := by
  obtain ⟨hb, hq, hC, _, h4, h2, hband⟩ := trail2_sound ht
  have hC_lo : q ≤ C := by
    rw [← hC, sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl q, hq.ne'⟩)
  have hC_hi : C ≤ 2 * q := by
    have hprop := Nat.mem_properDivisors.mpr ⟨dvd_mul_left q b, by nlinarith⟩
    have hp := primitive q hprop
    unfold IsAbundant at hp
    rw [← hC, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  refine hband ((b * q + 1) / 2) ?_ ?_
  · have : 2 * (A * C) ≤ b * q + 1 := by nlinarith
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa [Nat.mul_comm] using this)
  · have : b * q + 1 ≤ 2 * (B * C) := by nlinarith
    omega

private theorem half_certified {n : ℕ} (ho : Odd n) (ha : IsAbundant n)
    (hp : ∀ d ∈ n.properDivisors, ¬ IsAbundant d) (hc : Certified n) :
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2 := by
  rcases hc with ⟨b, q, A, B, C, ht, rfl⟩ | ⟨b, q, A, B, C, p, e, ht, h3AB, hpr, hnp, he, hcond, rfl⟩
  · exact half_from_trail2 ht hp
  · obtain ⟨hb, hq, hC, hAB, h4, h2, hband⟩ := trail2_sound ht
    have hm_pos : 0 < b * q := Nat.mul_pos (by omega) hq
    have hm_odd : Odd (b * q) := by
      rcases ho with ⟨k, hk⟩
      exact Nat.odd_iff.mpr (by
        have : b * q % 2 ≠ 0 := fun h0 => by
          have : 2 ∣ b * q := Nat.dvd_of_mod_eq_zero h0
          have : 2 ∣ b * q * p ^ e := dvd_mul_of_dvd_left this _
          omega
        omega)
    have hp_odd : Odd p := by
      rcases ho with ⟨k, hk⟩
      exact Nat.odd_iff.mpr (by
        have : p % 2 ≠ 0 := fun h0 => by
          have : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have : 2 ∣ b * q * p ^ e := dvd_mul_of_dvd_right (this.trans (dvd_pow_self p he.ne')) _
          omega
        omega)
    have hp3 : 3 ≤ p := by
      have hne2 : p ≠ 2 := by intro h; subst h; have := Nat.odd_iff.mp hp_odd; omega
      have := hpr.two_le; omega
    have hC_lo : q ≤ C := by
      rw [← hC, sigma_one_apply]
      exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl q, hq.ne'⟩)
    have hC_hi : C ≤ 2 * q := by
      have hprop := Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_left q b) (p ^ e),
        by
          have : 1 < p ^ e := one_lt_pow₀ hpr.one_lt he.ne'
          nlinarith⟩
      have hnpq := hp q hprop
      unfold IsAbundant at hnpq
      rw [← hC, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    have hlo : 2 * (A * C) ≤ b * q := by nlinarith
    have hhi : b * q + 1 ≤ 2 * (B * C) := by nlinarith
    have hpHi : p ≤ 2 * (B * C) - 1 := by
      rcases hcond with h1 | h2d
      · exact h1
      · have := prime_lt_of_def2 hm_pos hpr hnp h2d ha
        omega
    by_cases hsmall : p ≤ B * C - A * C + 1
    · have ht' : Trail2 b (q * p ^ e) A B (C * geo p e) :=
        Trail2.step1 ht hpr hnp (by rwa [← Nat.sub_mul] at hsmall) he
      have hres := half_from_trail2 ht' (by simpa [mul_assoc] using hp)
      simpa [mul_assoc] using hres
    · have h3C : 3 * (A * C) ≤ B * C := by nlinarith
      exact final_prime_power_high hm_odd hpr hp3 hnp he hband hlo hhi (by omega) hpHi

/-- Remaining multiples of 105 not covered by `Certified`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    6 ≤ n.primeFactors.card → 105 ∣ n → ¬ Certified n →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

/-- Remaining multiples of 15 not divisible by 105 and not covered by `Certified`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    6 ≤ n.primeFactors.card → 15 ∣ n → ¬ (105 ∣ n) → ¬ Certified n →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

/-- Remaining multiples of 3 not divisible by 15 and not covered by `Certified`. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    6 ≤ n.primeFactors.card → 3 ∣ n → ¬ (15 ∣ n) → ¬ Certified n →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

theorem main : H1 → H2 → H3 → OMA.R_mo_516513_R2.H1 := by
  intro h1 h2 h3 n ho ha hp hc h3d
  by_cases h : Certified n
  · exact half_certified ho ha hp h
  · by_cases h15 : 15 ∣ n
    · by_cases h105 : 105 ∣ n
      · exact h1 n ho ha hp hc h105 h
      · exact h2 n ho ha hp hc h15 h105 h
    · exact h3 n ho ha hp hc h3d h15 h

end OMA.R_mo_516513_R2_H1_R2

