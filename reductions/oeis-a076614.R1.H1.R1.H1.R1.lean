import OMAReductions.R_oeis_a076614_R1_H1_R1
import Mathlib.NumberTheory.Bertrand

/-!
# Arithmetic and growth restrictions for square-versus-higher-even prime power sums

Credit: @chelindos-eng

For collisions `S 2 n = S l m` with `1 ≤ m < n`, even `l ≥ 4`, and `n + 4 ≡ m [MOD 8]`:
1. For `S 2 n = S l m`, proving a contradiction vacuously implies `S 2 n = 160`
   (and `S 2 n ≠ 160` unconditionally since `S 2 4 = 87 < 160 < 208 = S 2 5`).
2. Congruence modulo `3` sharpens the length condition to `n ≡ 5 [MOD 24]` when `m = 1`,
   and to `n ≡ m + 12 [MOD 24]` when `m ≥ 2`.
3. For `m = 1` (`S 2 n = 2^l`), checking `S 2 n mod 32` eliminates `n = 5, 29, 53, 77`,
   giving `n ≥ 101`, and the elementary bound `p_i ≥ 2i + 1` (`i ≥ 1`) gives `l ≥ 22`.
4. For `m ≥ 2` and `4 ∣ l`, congruences mod `3`, `5`, and `16` give `S 2 n ≡ m - 1 [MOD 240]`
   (or `MOD 48` when `m = 2`). For `l = 4`, the lower bound `S 2 14 ≥ 3657 > 3123 = S 4 4`
   eliminates `m = 2, 3, 4`, giving `m ≥ 5`.
5. For `m ≥ 2` and `l ≡ 2 [MOD 4]` with `l ≥ 6`, congruence mod `16` gives
   `S 2 n + 4 ≡ S 2 m [MOD 16]`.
6. For `m ≥ 2`, repeated Bertrand's postulate yields
   `Nat.nth Nat.Prime (m - 1) ≤ (n - m + 1) * (2 ^ (n - m)) ^ 2`.
-/

namespace OMA.R_oeis_a076614_R1_H1_R1_H1_R1

open OMA.S_oeis_a076614 OMA.R_oeis_a076614_R1

private lemma square_sum_ne_160 (n : ℕ) : S 2 n ≠ 160 := by
  have h4 : S 2 4 = 87 := by
    norm_num [S, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
  have h4p : Nat.nth Nat.Prime 4 = 11 := by
    have h := Nat.nth_count (by decide : Nat.Prime 11)
    exact (congrArg (Nat.nth Nat.Prime) (show 4 = Nat.count Nat.Prime 11 by decide)).trans h
  have h5 : S 2 5 = 208 := by
    rw [S, Finset.sum_range_succ, ← S, h4, h4p]
    norm_num
  by_cases hn : n ≤ 4
  · exact ne_of_lt (((sum_strict_length 2).monotone hn).trans_lt (by omega : S 2 4 < 160))
  · exact ne_of_gt ((by omega : 160 < S 2 5).trans_le
      ((sum_strict_length 2).monotone (by omega : 5 ≤ n)))

private lemma two_i_add_one_le_nth_prime {i : ℕ} (hi : 1 ≤ i) :
    2 * i + 1 ≤ Nat.nth Nat.Prime i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h0 : i = 0
    · subst i; simp [Nat.nth_prime_one_eq_three]
    · have hprev := ih (by omega)
      have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
      have ho1 := odd_nth_prime (i := i) (by omega)
      have ho2 := odd_nth_prime (i := i + 1) (by omega)
      omega

private lemma sq_sum_lower_odd (n : ℕ) (hn : 1 ≤ n) :
    4 + ∑ i ∈ Finset.Ico 1 n, (2 * i + 1) ^ 2 ≤ S 2 n := by
  have hsplit : S 2 n = S 2 1 + ∑ i ∈ Finset.Ico 1 n, Nat.nth Nat.Prime i ^ 2 := by
    symm
    exact Finset.sum_range_add_sum_Ico (fun i => Nat.nth Nat.Prime i ^ 2) hn
  rw [hsplit]
  have hs1 : S 2 1 = 4 := by simp [S, Nat.nth_prime_zero_eq_two]
  rw [hs1]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.pow_le_pow_left (two_i_add_one_le_nth_prime (Finset.mem_Ico.mp hi).1) 2

private lemma sum_mod_three_even {k n : ℕ} (hk : 1 ≤ k) (he : Even k) (hn : 2 ≤ n) :
    S k n ≡ n - 1 [MOD 3] := by
  obtain ⟨j, hj⟩ := he
  have hkj : k = 2 * j := by omega
  have hterm : ∀ i : ℕ, Nat.nth Nat.Prime i ^ k ≡ (if i = 1 then 0 else 1) [MOD 3] := by
    intro i
    split_ifs with h1
    · subst i
      rw [Nat.nth_prime_one_eq_three, Nat.modEq_zero_iff_dvd]
      exact dvd_pow_self 3 (by omega)
    · have hne : Nat.nth Nat.Prime i ≠ 3 := by
        intro heq
        have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
          (heq.trans Nat.nth_prime_one_eq_three.symm)
        exact h1 this
      have hndvd : ¬ 3 ∣ Nat.nth Nat.Prime i := by
        intro hd
        rcases (Nat.prime_nth_prime i).eq_one_or_self_of_dvd 3 hd with h | h
        · omega
        · exact hne h.symm
      have hm : Nat.nth Nat.Prime i % 3 = 1 ∨ Nat.nth Nat.Prime i % 3 = 2 := by omega
      have hsq : Nat.nth Nat.Prime i ^ 2 ≡ 1 [MOD 3] := by
        rcases hm with h | h <;> norm_num [Nat.ModEq, Nat.pow_mod, h]
      rw [hkj, pow_mul]
      simpa only [one_pow] using hsq.pow j
  have hsum : S k n ≡ ∑ i ∈ Finset.range n, (if i = 1 then 0 else 1) [MOD 3] :=
    Nat.ModEq.sum fun i _ => hterm i
  have hcard : (∑ i ∈ Finset.range n, if i = 1 then 0 else 1) = n - 1 := by
    have hmem : (1 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.range n).filter (fun i => ¬ i = 1) = (Finset.range n).erase 1 := by
      ext x; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem hmem, Finset.card_range]
  simpa only [hcard] using hsum

private lemma sum_mod_five_four_dvd {l m : ℕ} (hl : 1 ≤ l) (h4 : 4 ∣ l) (hm : 3 ≤ m) :
    S l m ≡ m - 1 [MOD 5] := by
  obtain ⟨j, rfl⟩ := h4
  have hterm : ∀ i : ℕ, Nat.nth Nat.Prime i ^ (4 * j) ≡ (if i = 2 then 0 else 1) [MOD 5] := by
    intro i
    split_ifs with h2
    · subst i
      rw [Nat.nth_prime_two_eq_five, Nat.modEq_zero_iff_dvd]
      exact dvd_pow_self 5 (by omega)
    · have hne : Nat.nth Nat.Prime i ≠ 5 := by
        intro heq
        have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
          (heq.trans Nat.nth_prime_two_eq_five.symm)
        exact h2 this
      have hndvd : ¬ 5 ∣ Nat.nth Nat.Prime i := by
        intro hd
        rcases (Nat.prime_nth_prime i).eq_one_or_self_of_dvd 5 hd with h | h
        · omega
        · exact hne h.symm
      have hr : Nat.nth Nat.Prime i % 5 = 1 ∨ Nat.nth Nat.Prime i % 5 = 2 ∨
          Nat.nth Nat.Prime i % 5 = 3 ∨ Nat.nth Nat.Prime i % 5 = 4 := by omega
      have hpow4 : Nat.nth Nat.Prime i ^ 4 ≡ 1 [MOD 5] := by
        rcases hr with h | h | h | h <;> norm_num [Nat.ModEq, Nat.pow_mod, h]
      rw [pow_mul]
      simpa only [one_pow] using hpow4.pow j
  have hsum : S (4 * j) m ≡ ∑ i ∈ Finset.range m, (if i = 2 then 0 else 1) [MOD 5] :=
    Nat.ModEq.sum fun i _ => hterm i
  have hcard : (∑ i ∈ Finset.range m, if i = 2 then 0 else 1) = m - 1 := by
    have hmem : (2 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.range m).filter (fun i => ¬ i = 2) = (Finset.range m).erase 2 := by
      ext x; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem hmem, Finset.card_range]
  simpa only [hcard] using hsum

private lemma odd_pow_four_mod_sixteen {p : ℕ} (hp : p % 2 = 1) : p ^ 4 ≡ 1 [MOD 16] := by
  have hr : p % 16 = 1 ∨ p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 7 ∨
      p % 16 = 9 ∨ p % 16 = 11 ∨ p % 16 = 13 ∨ p % 16 = 15 := by omega
  rcases hr with h | h | h | h | h | h | h | h <;> norm_num [Nat.ModEq, Nat.pow_mod, h]

private lemma sum_mod_sixteen_four_dvd {l m : ℕ} (hl : 4 ≤ l) (h4 : 4 ∣ l) (hm : 1 ≤ m) :
    S l m ≡ m - 1 [MOD 16] := by
  obtain ⟨j, rfl⟩ := h4
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
  apply sum_mod_of_terms
  · rw [Nat.nth_prime_zero_eq_two, Nat.modEq_zero_iff_dvd]
    exact Nat.pow_dvd_pow 2 hl
  · intro i hi
    rw [pow_mul]
    simpa only [one_pow] using (odd_pow_four_mod_sixteen (odd_nth_prime hi)).pow j

private lemma sum_mod_sixteen_two_mod_four {l m : ℕ} (hl : 6 ≤ l) (h2 : l % 4 = 2) (hm : 1 ≤ m) :
    S l m + 4 ≡ S 2 m [MOD 16] := by
  obtain ⟨j, hj⟩ : ∃ j, l = 4 * j + 2 := ⟨l / 4, by omega⟩
  subst l
  have hterm : ∀ i : ℕ, 0 < i → Nat.nth Nat.Prime i ^ (4 * j + 2) ≡ Nat.nth Nat.Prime i ^ 2 [MOD 16] := by
    intro i hi
    rw [pow_add, pow_mul]
    simpa only [one_pow, one_mul] using
      ((odd_pow_four_mod_sixteen (odd_nth_prime hi)).pow j).mul_right (Nat.nth Nat.Prime i ^ 2)
  have split_l : S (4 * j + 2) m = 2 ^ (4 * j + 2) + ∑ i ∈ Finset.Ico 1 m, Nat.nth Nat.Prime i ^ (4 * j + 2) := by
    have h := (Finset.sum_range_add_sum_Ico (fun i => Nat.nth Nat.Prime i ^ (4 * j + 2)) hm).symm
    simpa [S, Nat.nth_prime_zero_eq_two] using h
  have split_2 : S 2 m = 4 + ∑ i ∈ Finset.Ico 1 m, Nat.nth Nat.Prime i ^ 2 := by
    have h := (Finset.sum_range_add_sum_Ico (fun i => Nat.nth Nat.Prime i ^ 2) hm).symm
    simpa [S, Nat.nth_prime_zero_eq_two] using h
  rw [split_l, split_2]
  have h0 : 2 ^ (4 * j + 2) ≡ 0 [MOD 16] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (by omega : 4 ≤ 4 * j + 2))
  have htail : (∑ i ∈ Finset.Ico 1 m, Nat.nth Nat.Prime i ^ (4 * j + 2)) ≡
      (∑ i ∈ Finset.Ico 1 m, Nat.nth Nat.Prime i ^ 2) [MOD 16] :=
    Nat.ModEq.sum fun i hi => hterm i (Finset.mem_Ico.mp hi).1
  have := (h0.add htail).add_right 4
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private lemma succ_le_prime {i q : ℕ} (hq : q.Prime) (hlt : Nat.nth Nat.Prime i < q) :
    Nat.nth Nat.Prime (i + 1) ≤ q := by
  by_contra! hsmall
  exact (not_le_of_gt hlt) (Nat.le_nth_of_lt_nth_succ hsmall hq)

private lemma bertrand_steps (i d : ℕ) :
    Nat.nth Nat.Prime (i + d) ≤ 2 ^ d * Nat.nth Nat.Prime i := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨q, hq, lo, up⟩ := Nat.exists_prime_lt_and_le_two_mul
      (Nat.nth Nat.Prime (i + d)) (Nat.prime_nth_prime _).ne_zero
    have h := (succ_le_prime hq lo).trans up
    calc
      Nat.nth Nat.Prime (i + (d + 1)) ≤ 2 * Nat.nth Nat.Prime (i + d) := h
      _ ≤ 2 * (2 ^ d * Nat.nth Nat.Prime i) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) * Nat.nth Nat.Prime i := by ring

private lemma effective_index_bound {n l m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hl : 4 ≤ l)
    (heq : S 2 n = S l m) :
    Nat.nth Nat.Prime (m - 1) ≤ (n - m + 1) * (2 ^ (n - m)) ^ 2 := by
  let i := m - 1
  let d := n - m
  have hi : m = i + 1 := by omega
  have hn : n = i + d + 1 := by omega
  have hp_pos : 0 < Nat.nth Nat.Prime i := (Nat.prime_nth_prime i).pos
  have hlen : i + d + 1 ≤ (d + 1) * Nat.nth Nat.Prime i := by
    have hpi : i + 2 ≤ Nat.nth Nat.Prime i := Nat.add_two_le_nth_prime i
    have hmul : d ≤ d * Nat.nth Nat.Prime i := by
      simpa using Nat.mul_le_mul_left d hp_pos
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hup : S 2 (i + d + 1) ≤ (i + d + 1) * Nat.nth Nat.Prime (i + d) ^ 2 := by
    unfold S
    calc
      ∑ j ∈ Finset.range (i + d + 1), Nat.nth Nat.Prime j ^ 2
        ≤ ∑ _j ∈ Finset.range (i + d + 1), Nat.nth Nat.Prime (i + d) ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          exact Nat.pow_le_pow_left
            ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
              (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) 2
      _ = (i + d + 1) * Nat.nth Nat.Prime (i + d) ^ 2 := by simp
  have hlo : Nat.nth Nat.Prime i ^ 4 ≤ S l (i + 1) := by
    calc
      Nat.nth Nat.Prime i ^ 4 ≤ Nat.nth Nat.Prime i ^ l := Nat.pow_le_pow_right hp_pos hl
      _ ≤ ∑ j ∈ Finset.range (i + 1), Nat.nth Nat.Prime j ^ l :=
        Finset.single_le_sum (f := fun j => Nat.nth Nat.Prime j ^ l)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self i))
  have hineq :
      Nat.nth Nat.Prime i ^ 4 ≤ ((d + 1) * (2 ^ d) ^ 2 * Nat.nth Nat.Prime i) * Nat.nth Nat.Prime i ^ 2 := by
    calc
      Nat.nth Nat.Prime i ^ 4 ≤ S l (i + 1) := hlo
      _ = S 2 (i + d + 1) := by rw [← hi, ← hn, heq]
      _ ≤ (i + d + 1) * Nat.nth Nat.Prime (i + d) ^ 2 := hup
      _ ≤ ((d + 1) * Nat.nth Nat.Prime i) * (2 ^ d * Nat.nth Nat.Prime i) ^ 2 :=
        Nat.mul_le_mul hlen (Nat.pow_le_pow_left (bertrand_steps i d) 2)
      _ = ((d + 1) * (2 ^ d) ^ 2 * Nat.nth Nat.Prime i) * Nat.nth Nat.Prime i ^ 2 := by ring
  have h1 : Nat.nth Nat.Prime i ^ 2 * Nat.nth Nat.Prime i ^ 2 ≤
      ((d + 1) * (2 ^ d) ^ 2 * Nat.nth Nat.Prime i) * Nat.nth Nat.Prime i ^ 2 := by
    simpa [← pow_add] using hineq
  have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hp_pos)
  rw [pow_two] at h2
  exact Nat.le_of_mul_le_mul_right h2 hp_pos

private def smallPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 20).all fun d => decide (d < 2 ∨ p ≤ d ∨ p % d ≠ 0)

private lemma prime_of_smallPrimeBool {p : ℕ} (hp : p < 400) (h : smallPrimeBool p = true) :
    Nat.Prime p := by
  simp only [smallPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  rcases h with ⟨hge, hnd⟩
  by_contra hnp
  have hd_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hd_ge : 2 ≤ p.minFac := Nat.minFac_prime (by omega) |>.two_le
  have hd_sq : p.minFac * p.minFac ≤ p := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hd_lt20 : p.minFac < 20 := by nlinarith
  have hd_ltp : p.minFac < p := by nlinarith
  have hne := hnd p.minFac hd_lt20
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  omega

private lemma smallPrimeBool_of_prime {p : ℕ} (hp : Nat.Prime p) : smallPrimeBool p = true := by
  simp only [smallPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨hp.two_le, ?_⟩
  intro d _
  by_cases h1 : d < 2
  · exact Or.inl h1
  by_cases h2 : p ≤ d
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  intro hmod
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

private def first77 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
   349, 353, 359, 367, 373, 379, 383, 389]

private lemma first77_len : first77.length = 77 := by decide

private lemma first77_sorted : first77.Pairwise (· < ·) := by decide

private lemma first77_prime : ∀ p ∈ first77, Nat.Prime p := by
  have hall : first77.all (fun p => decide (p < 400) && smallPrimeBool p) = true := by decide
  intro p hp
  have h := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prime_of_smallPrimeBool h.1 h.2

private lemma first77_complete : ∀ x : ℕ, x ≤ 389 → Nat.Prime x → x ∈ first77 := by
  have chunk : ∀ lo len : ℕ,
      (List.range' lo len).all (fun x => !smallPrimeBool x || decide (x ∈ first77)) = true →
      ∀ x, lo ≤ x → x < lo + len → Nat.Prime x → x ∈ first77 := by
    intro lo len hall x hlo hhi hp
    have hmem : x ∈ List.range' lo len := List.mem_range'.mpr ⟨x - lo, by omega, by omega⟩
    have h := List.all_eq_true.mp hall x hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with hb | hm
    · exfalso; rw [smallPrimeBool_of_prime hp] at hb; contradiction
    · exact hm
  have c0 := chunk 0 50 (by decide)
  have c1 := chunk 50 50 (by decide)
  have c2 := chunk 100 50 (by decide)
  have c3 := chunk 150 50 (by decide)
  have c4 := chunk 200 50 (by decide)
  have c5 := chunk 250 50 (by decide)
  have c6 := chunk 300 50 (by decide)
  have c7 := chunk 350 40 (by decide)
  intro x hx hp
  by_cases h0 : x < 50
  · exact c0 x (by omega) h0 hp
  by_cases h1 : x < 100
  · exact c1 x (by omega) h1 hp
  by_cases h2 : x < 150
  · exact c2 x (by omega) h2 hp
  by_cases h3 : x < 200
  · exact c3 x (by omega) h3 hp
  by_cases h4 : x < 250
  · exact c4 x (by omega) h4 hp
  by_cases h5 : x < 300
  · exact c5 x (by omega) h5 hp
  by_cases h6 : x < 350
  · exact c6 x (by omega) h6 hp
  · exact c7 x (by omega) (by omega) hp

private lemma nth_prime_eq_first77 (i : ℕ) (hi : i < 77) :
    Nat.nth Nat.Prime i = first77[i]'(by rwa [first77_len]) := by
  have hi' : i < first77.length := by rwa [first77_len]
  set p := first77[i]'hi'
  have hp_mem : p ∈ first77 := List.getElem_mem hi'
  have hp_prime : Nat.Prime p := first77_prime p hp_mem
  have hp_le : p ≤ 389 := by
    have hmax : first77.all (fun q => decide (q ≤ 389)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hmax p hp_mem)
  have hcount : Nat.count Nat.Prime p = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range p).filter Nat.Prime = (first77.take i).toFinset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hlt, hxp⟩
        have hxmem : x ∈ first77 := first77_complete x (by omega) hxp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxmem
        have hji : j < i := by
          by_contra! hij
          rcases eq_or_lt_of_le hij with rfl | hlt'
          · exact lt_irrefl _ hlt
          · exact not_lt_of_gt hlt (List.pairwise_iff_getElem.mp first77_sorted i j hi' hj hlt')
        exact List.mem_iff_getElem.mpr ⟨j, by simp [List.length_take]; omega, by simp [List.getElem_take]⟩
      · intro hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        simp only [List.length_take, lt_min_iff] at hj
        have hget : (first77.take i)[j] = first77[j] := List.getElem_take
        rw [hget]
        refine ⟨List.pairwise_iff_getElem.mp first77_sorted j i hj.2 hi' hj.1,
          first77_prime _ (List.getElem_mem hj.2)⟩
    rw [hset, List.toFinset_card_of_nodup (first77_sorted.take.imp ne_of_lt)]
    simp [List.length_take, Nat.min_eq_left hi'.le]
  have hnth := Nat.nth_count hp_prime
  rwa [hcount] at hnth

private lemma sq_sum_eq_take (k : ℕ) (hk : k ≤ 77) :
    S 2 k = ((first77.take k).map (fun p => p ^ 2)).sum := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [S, Finset.sum_range_succ, ← S, ih (by omega), nth_prime_eq_first77 k (by omega)]
    have hk' : k < first77.length := by rw [first77_len]; omega
    rw [List.take_succ_eq_append_getElem hk', List.map_append, List.sum_append]
    simp

private lemma not_single_small_n {n l : ℕ} (hn : n = 5 ∨ n = 29 ∨ n = 53 ∨ n = 77)
    (hl : 4 ≤ l) (heq : S 2 n = 2 ^ l) : False := by
  have hs5 : S 2 5 = 208 := by
    rw [sq_sum_eq_take 5 (by omega)]
    decide
  have hge5 : 5 ≤ n := by rcases hn with rfl | rfl | rfl | rfl <;> omega
  have hbig : 208 ≤ 2 ^ l := by
    calc 208 = S 2 5 := hs5.symm
      _ ≤ S 2 n := (sum_strict_length 2).monotone hge5
      _ = 2 ^ l := heq
  have hl5 : 5 ≤ l := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ 4 by omega)
    norm_num at this; omega
  have hdvd32 : 32 ∣ S 2 n := by
    rw [heq]
    exact Nat.pow_dvd_pow 2 hl5
  have hmod32 : S 2 n % 32 = 0 := Nat.mod_eq_zero_of_dvd hdvd32
  rcases hn with rfl | rfl | rfl | rfl
  · rw [hs5] at hmod32; norm_num at hmod32
  · have h29 : S 2 29 % 32 = 16 := by rw [sq_sum_eq_take 29 (by omega)]; decide
    omega
  · have h53 : S 2 53 % 32 = 8 := by rw [sq_sum_eq_take 53 (by omega)]; decide
    omega
  · have h77 : S 2 77 % 32 = 8 := by rw [sq_sum_eq_take 77 (by omega)]; decide
    omega

/-- Pure powers of two: congruence mod 24, `n ≥ 101`, and `l ≥ 22` must hold. -/
def H1 : Prop :=
  ∀ n l : ℕ, 101 ≤ n → 22 ≤ l → Even l → n ≡ 5 [MOD 24] → S 2 n ≠ 2 ^ l

/-- Quartic right-hand side (`l = 4`, `m ≥ 5`): congruence mod 240 and Bertrand bound. -/
def H2 : Prop :=
  ∀ n m : ℕ, 5 ≤ m → m + 12 ≤ n → n ≡ m + 12 [MOD 24] →
    S 2 n ≡ m - 1 [MOD 240] →
    Nat.nth Nat.Prime (m - 1) ≤ (n - m + 1) * (2 ^ (n - m)) ^ 2 →
    S 2 n ≠ S 4 m

/-- Higher exponents divisible by four (`8 ≤ l`, `4 ∣ l`, `m ≥ 2`). -/
def H3 : Prop :=
  ∀ n l m : ℕ, 2 ≤ m → 8 ≤ l → 4 ∣ l → m + 12 ≤ n → n ≡ m + 12 [MOD 24] →
    S 2 n ≡ m - 1 [MOD (if 3 ≤ m then 240 else 48)] →
    Nat.nth Nat.Prime (m - 1) ≤ (n - m + 1) * (2 ^ (n - m)) ^ 2 →
    S 2 n ≠ S l m

/-- Higher even exponents congruent to two mod four (`6 ≤ l`, `l % 4 = 2`, `m ≥ 2`). -/
def H4 : Prop :=
  ∀ n l m : ℕ, 2 ≤ m → 6 ≤ l → l % 4 = 2 → m + 12 ≤ n → n ≡ m + 12 [MOD 24] →
    S 2 n + 4 ≡ S 2 m [MOD 16] →
    Nat.nth Nat.Prime (m - 1) ≤ (n - m + 1) * (2 ^ (n - m)) ^ 2 →
    S 2 n ≠ S l m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a076614_R1_H1_R1.H1 := by
  intro hPow hFour hDiv4 hMod2 n l m hm hl hmn hel hmod8 hEq
  exfalso
  obtain ⟨j, hj⟩ := hel
  have hl4 : 4 ≤ l := by omega
  have hmod3n : S 2 n ≡ n - 1 [MOD 3] := sum_mod_three_even (by decide) ⟨1, rfl⟩ (by omega)
  by_cases hm1 : m = 1
  · subst m
    have hpow : S 2 n = 2 ^ l := by
      simpa [S, Nat.nth_prime_zero_eq_two] using hEq
    have h3 : (n - 1) % 3 = 1 := by
      have h2l : 2 ^ l ≡ 1 [MOD 3] := by
        rw [show l = 2 * j by omega, pow_mul]
        have : (2 : ℕ) ^ 2 ≡ 1 [MOD 3] := by decide
        simpa only [one_pow] using this.pow j
      have htrans : n - 1 ≡ 1 [MOD 3] :=
        calc n - 1 ≡ S 2 n [MOD 3] := hmod3n.symm
          _ = 2 ^ l := hpow
          _ ≡ 1 [MOD 3] := h2l
      change (n - 1) % 3 = 1 % 3 at htrans
      omega
    have h8 : n % 8 = 5 := by
      change (n + 4) % 8 = 1 % 8 at hmod8
      omega
    have h24 : n ≡ 5 [MOD 24] := by
      change n % 24 = 5 % 24
      omega
    have hge101 : 101 ≤ n := by
      by_contra! hlt
      have hcases : n = 5 ∨ n = 29 ∨ n = 53 ∨ n = 77 := by
        change n % 24 = 5 % 24 at h24
        omega
      exact not_single_small_n hcases hl4 hpow
    have hl22 : 22 ≤ l := by
      have hlo : 1373704 ≤ S 2 101 := by
        have h := sq_sum_lower_odd 101 (by decide)
        have hsum : 4 + ∑ i ∈ Finset.Ico 1 101, (2 * i + 1) ^ 2 = 1373704 := by decide
        omega
      have h2 : 1373704 ≤ 2 ^ l := by
        calc 1373704 ≤ S 2 101 := hlo
          _ ≤ S 2 n := (sum_strict_length 2).monotone hge101
          _ = 2 ^ l := hpow
      by_contra! hlt
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ 20 by omega)
      norm_num at this; omega
    exact hPow n l hge101 hl22 ⟨j, hj⟩ h24 hpow
  · have hm2 : 2 ≤ m := by omega
    have hmod3m : S l m ≡ m - 1 [MOD 3] := sum_mod_three_even (by omega) ⟨j, hj⟩ hm2
    have h3 : (n - 1) % 3 = (m - 1) % 3 :=
      calc n - 1 ≡ S 2 n [MOD 3] := hmod3n.symm
        _ = S l m := hEq
        _ ≡ m - 1 [MOD 3] := hmod3m
    have h8 : (n + 4) % 8 = m % 8 := hmod8
    have h24 : n ≡ m + 12 [MOD 24] := by
      change n % 24 = (m + 12) % 24
      omega
    have hfloor : m + 12 ≤ n := by
      change n % 24 = (m + 12) % 24 at h24
      omega
    have hbound := effective_index_bound hm hmn hl4 hEq
    by_cases h4d : 4 ∣ l
    · have h16 : S 2 n ≡ m - 1 [MOD 16] := by
        rw [hEq]; exact sum_mod_sixteen_four_dvd hl4 h4d hm
      have h3m : S 2 n ≡ m - 1 [MOD 3] := by
        rw [hEq]; exact hmod3m
      have h48 : S 2 n ≡ m - 1 [MOD 48] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 3)).mp ⟨h16, h3m⟩
      by_cases hl_eq4 : l = 4
      · rw [hl_eq4] at hEq
        have hm5 : 5 ≤ m := by
          by_contra! hlt
          have hS44 : S 4 4 = 3123 := by
            norm_num [S, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two,
              Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
          have hS2_14 : 3657 ≤ S 2 14 := by
            have h := sq_sum_lower_odd 14 (by decide)
            have hsum : 4 + ∑ i ∈ Finset.Ico 1 14, (2 * i + 1) ^ 2 = 3657 := by decide
            omega
          have hlo : 3657 ≤ S 2 n :=
            hS2_14.trans ((sum_strict_length 2).monotone (by omega : 14 ≤ n))
          have hup : S 4 m ≤ 3123 :=
            ((sum_strict_length 4).monotone (by omega : m ≤ 4)).trans_eq hS44
          rw [hEq] at hlo
          omega
        have h5m : S 2 n ≡ m - 1 [MOD 5] := by
          rw [hEq]; exact sum_mod_five_four_dvd (by decide) ⟨1, rfl⟩ (by omega)
        have h240 : S 2 n ≡ m - 1 [MOD 240] :=
          (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 48 5)).mp ⟨h48, h5m⟩
        exact hFour n m hm5 hfloor h24 h240 hbound hEq
      · have hl8 : 8 ≤ l := by obtain ⟨t, rfl⟩ := h4d; omega
        have hmod : S 2 n ≡ m - 1 [MOD (if 3 ≤ m then 240 else 48)] := by
          split_ifs with hm3
          · have h5m : S 2 n ≡ m - 1 [MOD 5] := by
              rw [hEq]; exact sum_mod_five_four_dvd (by omega) h4d hm3
            exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 48 5)).mp ⟨h48, h5m⟩
          · exact h48
        exact hDiv4 n l m hm2 hl8 h4d hfloor h24 hmod hbound hEq
    · have hl6 : 6 ≤ l := by omega
      have hl2 : l % 4 = 2 := by omega
      have h16 : S 2 n + 4 ≡ S 2 m [MOD 16] := by
        rw [hEq]; exact sum_mod_sixteen_two_mod_four hl6 hl2 hm
      exact hMod2 n l m hm2 hl6 hl2 hfloor h24 h16 hbound hEq

end OMA.R_oeis_a076614_R1_H1_R1_H1_R1
