import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
# Erdős 470 odd weird < 10^21: slots [(3,2,=),(7,3,≥),(11,1,=),(19,1,=),(31,1,≥),(919,1,≥)], next=921, rem=3

Elementary divisor-sum, size-bound, and divisor subset-sum interval proof:
- `e919 ≥ 2` or `e7 ≥ 6` immediately exceeds `10^21` since `q ≥ 921, r ≥ 923, s ≥ 925`.
- `e31 ≥ 2` makes the proper divisor `3^2 * 7^3 * 11 * 19 * 31^2 * 919` non-deficient (`σ(d) ≥ 2d`).
- `e7 ∈ {4, 5}`: deficiency of `A_k * q` forces `q ≥ 5255` (resp. `q ≥ 7179`), exceeding `10^21`.
- `e7 = 3, e31 = 1, e919 = 1`:
  - `A * 921^4 > 10^21` forces all three tail exponents to be `1`.
  - Deficiency of `A * q * r` gives `1826 * (q + r) < q * r`, hence `4 * 1826^2 ≤ q * r` by AM-GM,
    so `r < s ≤ 4100` and `q ≤ 3800`, forcing excess `e = σ(n) - 2n ≥ 7`.
  - The proper divisors of `M = 3^2 * 7^3 * 11 * 19 * 31 = 20000673` cover `[7, 19935320]`
    by subset sums; scaling four times by the coprime primes `919, q, r, s` covers
    `[7, 19935320 * 920 * (q+1) * (r+1) * (s+1)]`, which contains `e`, yielding a
    proper-divisor subset summing to `n` (contradicting `n.Weird`).

-- Source: reused baseDivs interval-coverage and covered_scale_step helpers from sibling proof
-- proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R3.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.lean
-- and base-exponent elimination pattern from sibling proof
-- proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R3.H2.R1.H1.R1.H4_R1_H2_R1_H3_R1_H2.lean
-/

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a * b) = sig a * sig b := h.sum_divisors_mul

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1 + p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private lemma sig_def {n d z : ℕ} (hn : 0 < n) (hz : 1 < z)
    (hd : d * z ∣ n) (h : ∀ k ∈ n.properDivisors, k.Deficient) : sig d < 2 * d := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d z) hd) hn
  have hlt : d < n := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hz hp)
    (Nat.le_of_dvd hn hd)
  have hh := h d (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right d z) hd, hlt⟩)
  unfold Nat.Deficient at hh
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma coprime_base_prime {e7 e31 p : ℕ} (hp : p.Prime) (hge : 921 ≤ p) :
    Nat.Coprime (3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 919) p := by
  simp only [Nat.coprime_mul_iff_left]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hp).mpr (by omega)).pow_left 2
  · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hp).mpr (by omega)).pow_left e7
  · exact (Nat.coprime_primes (by norm_num : Nat.Prime 11) hp).mpr (by omega)
  · exact (Nat.coprime_primes (by norm_num : Nat.Prime 19) hp).mpr (by omega)
  · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 31) hp).mpr (by omega)).pow_left e31
  · exact (Nat.coprime_primes (by norm_num : Nat.Prime 919) hp).mpr (by omega)

private lemma sig_base (e7 e31 : ℕ) :
    sig (3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * 919) =
      (∑ i ∈ Finset.range 3, 3 ^ i) *
      (∑ i ∈ Finset.range (e7 + 1), 7 ^ i) *
      (1 + 11) * (1 + 19) *
      (∑ i ∈ Finset.range (e31 + 1), 31 ^ i) *
      (1 + 919) := by
  have c1 : Nat.Coprime (3 ^ 2) (7 ^ e7) :=
    ((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow 2 e7
  have c2 : Nat.Coprime (3 ^ 2 * 7 ^ e7) 11 := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow_left 2,
           ((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow_left e7⟩
  have c3 : Nat.Coprime (3 ^ 2 * 7 ^ e7 * 11) 19 := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow_left 2,
            ((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow_left e7⟩,
           (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)⟩
  have c4 : Nat.Coprime (3 ^ 2 * 7 ^ e7 * 11 * 19) (31 ^ e31) := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow 2 e31,
             ((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow e7 e31⟩,
            ((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow_right e31⟩,
           ((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow_right e31⟩
  have c5 : Nat.Coprime (3 ^ 2 * 7 ^ e7 * 11 * 19 * 31 ^ e31) 919 := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow_left 2,
              ((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow_left e7⟩,
             (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)⟩,
            (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)⟩,
           ((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow_left e31⟩
  rw [sig_mul c5, sig_mul c4, sig_mul c3, sig_mul c2, sig_mul c1,
      sig_prime (by norm_num : Nat.Prime 11),
      sig_prime (by norm_num : Nat.Prime 19),
      sig_prime (by norm_num : Nat.Prime 919)]
  unfold sig
  rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 7),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 31)]

private def baseDivs : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 19437, 19551, 21483, 28861, 30723, 31899, 33957, 37107, 45353, 50127, 58311, 58653, 71687, 86583, 92169, 95697, 116963, 136059, 150381, 202027, 215061, 259749, 317471, 350889, 408177, 606081, 645183, 952413, 1052667, 1818243, 2222297, 2857239, 6666891]
private def prefix7 : List ℕ := [1, 3, 7, 9, 11, 19, 21]
private def tail88 : List ℕ := [31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 19437, 19551, 21483, 28861, 30723, 31899, 33957, 37107, 45353, 50127, 58311, 58653, 71687, 86583, 92169, 95697, 116963, 136059, 150381, 202027, 215061, 259749, 317471, 350889, 408177, 606081, 645183, 952413, 1052667, 1818243, 2222297, 2857239, 6666891]

private def checkListSum : List ℕ → ℕ → Bool
  | [], s => s == 0
  | d :: ds, s => checkListSum ds s || (d ≤ s && checkListSum ds (s - d))

private def checkRange (L : List ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all fun i => checkListSum L (lo + i)

private def tailHi (hi : ℕ) : List ℕ → ℕ
  | [] => hi
  | d :: ds => tailHi (hi + d) ds

private def checkTail (hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (7 + d ≤ hi + 1) && checkTail (hi + d) ds

private theorem ok_split : prefix7 ++ tail88 = baseDivs := by decide +kernel
private theorem ok_nodup : baseDivs.Nodup := by decide +kernel
private theorem ok_dvd : baseDivs.all (fun d => 20000673 % d == 0 && decide (d < 20000673)) = true := by
  decide +kernel
private theorem ok_p7 : checkRange prefix7 7 64 = true := by decide +kernel
private theorem ok_tail : checkTail 64 tail88 = true := by decide +kernel
private theorem ok_tailHi : tailHi 64 tail88 = 19935320 := by decide +kernel

private def IntervalCovered (S : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ hi → ∃ t ⊆ S, ∑ x ∈ t, x = s

private lemma subsetSum_of_checkListSum :
    ∀ (L : List ℕ) (_ : L.Nodup) (s : ℕ), checkListSum L s = true →
      ∃ t ⊆ L.toFinset, ∑ x ∈ t, x = s
  | [], _, s, h => by
    simp [checkListSum] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | d :: ds, hnd, s, h => by
    simp only [checkListSum, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons] at hnd
    rcases h with h | ⟨hd_le, hs⟩
    · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum ds hnd.2 s h
      exact ⟨t, ht.trans (fun x hx => by simp only [List.toFinset_cons, Finset.mem_insert] at hx ⊢; exact Or.inr hx), hsum⟩
    · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum ds hnd.2 (s - d) hs
      have hd_not : d ∉ t := fun hm => hnd.1 (by simpa using ht hm)
      refine ⟨insert d t, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.toFinset_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (ht hx)
      · rw [Finset.sum_insert hd_not, hsum]
        omega

private lemma intervalCovered_of_checkRange (L : List ℕ) (hnd : L.Nodup) (lo hi : ℕ)
    (h : checkRange L lo hi = true) : IntervalCovered L.toFinset lo hi := by
  intro s hs1 hs2
  simp only [checkRange, List.all_eq_true, List.mem_range] at h
  have hmem := h (s - lo) (by omega)
  rw [show lo + (s - lo) = s by omega] at hmem
  exact subsetSum_of_checkListSum L hnd s hmem

private lemma intervalCovered_tail :
    ∀ (L2 L1 : List ℕ) (hi : ℕ), (L1 ++ L2).Nodup →
      IntervalCovered L1.toFinset 7 hi →
      checkTail hi L2 = true →
      IntervalCovered (L1 ++ L2).toFinset 7 (tailHi hi L2)
  | [], L1, hi, _, hcov, _ => by simpa [tailHi] using hcov
  | d :: ds, L1, hi, hnd, hcov, hchk => by
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ L1 := by
      have h1 := hnd
      rw [List.nodup_append] at h1
      exact fun hm => h1.2.2 d hm d (by simp) rfl
    have hnd' : ((L1 ++ [d]) ++ ds).Nodup := by simpa [List.append_assoc] using hnd
    have hcov' : IntervalCovered (L1 ++ [d]).toFinset 7 (hi + d) := by
      intro s hs7 hshi
      by_cases hs : s ≤ hi
      · obtain ⟨t, ht, hsum⟩ := hcov s hs7 hs
        exact ⟨t, ht.trans (fun x hx => by simp only [List.toFinset_append, Finset.mem_union]; exact Or.inl hx), hsum⟩
      · have hlo : 7 ≤ s - d := by omega
        have hhi : s - d ≤ hi := by omega
        obtain ⟨t, ht, hsum⟩ := hcov (s - d) hlo hhi
        have hd_not_t : d ∉ t := fun hm => hd_not (by simpa using ht hm)
        refine ⟨insert d t, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, List.toFinset_append, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_union] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (ht hx)
        · rw [Finset.sum_insert hd_not_t, hsum]
          omega
    have hfin := intervalCovered_tail ds (L1 ++ [d]) (hi + d) hnd' hcov' hchk.2
    simpa [List.append_assoc, tailHi] using hfin

private lemma baseDivs_covered :
    (∀ x ∈ baseDivs.toFinset, x ∣ 20000673 ∧ x < 20000673) ∧
    IntervalCovered baseDivs.toFinset 7 19935320 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_toFinset] at hx
    have h := ok_dvd
    rw [List.all_eq_true] at h
    have hx' := h x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
    exact ⟨Nat.dvd_of_mod_eq_zero hx'.1, hx'.2⟩
  · have hnd_p7 : prefix7.Nodup := by
      have h := ok_nodup
      rw [← ok_split, List.nodup_append] at h
      exact h.1
    have hcov0 : IntervalCovered prefix7.toFinset 7 64 :=
      intervalCovered_of_checkRange prefix7 hnd_p7 7 64 ok_p7
    have hnd_sp : (prefix7 ++ tail88).Nodup := ok_split ▸ ok_nodup
    have hcov1 := intervalCovered_tail tail88 prefix7 64 hnd_sp hcov0 ok_tail
    rw [ok_split, ok_tailHi] at hcov1
    exact hcov1

private lemma covered_scale_step {S : Finset ℕ} {M q hi : ℕ}
    (hS : ∀ x ∈ S, x ∣ M ∧ x < M)
    (hcov : IntervalCovered S 7 hi)
    (hq1 : 1 < q)
    (hcop : q.Coprime M)
    (hstep : 7 * q + 7 ≤ hi + 1) :
    (∀ x ∈ S ∪ S.image (q * ·), x ∣ M * q ∧ x < M * q) ∧
    IntervalCovered (S ∪ S.image (q * ·)) 7 (hi * (q + 1)) := by
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    simp at hcop
    omega
  have hdisj : Disjoint S (S.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxS hxIm
    rw [Finset.mem_image] at hxIm
    rcases hxIm with ⟨y, _, rfl⟩
    have hdvdM : q ∣ M := dvd_trans (dvd_mul_right q y) (hS (q * y) hxS).1
    have hq_dvd_one : q ∣ 1 := (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hdvdM
    have hq_eq_one := Nat.dvd_one.mp hq_dvd_one
    omega
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxS | ⟨y, hyS, rfl⟩
    · refine ⟨dvd_mul_of_dvd_left (hS x hxS).1 q, ?_⟩
      exact lt_of_lt_of_le (hS x hxS).2 (Nat.le_mul_of_pos_right M (by omega))
    · refine ⟨mul_dvd_mul_left q (hS y hyS).1 |>.trans (by rw [mul_comm]), ?_⟩
      calc q * y < q * M := Nat.mul_lt_mul_of_pos_left (hS y hyS).2 (by omega)
        _ = M * q := mul_comm q M
  · intro s hs7 hshi
    by_cases hs : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov s hs7 hs
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · have hq0 : 0 < q := by omega
      let k := min hi ((s - 7) / q)
      let r := s - q * k
      have hk_lo : 7 ≤ k := by
        dsimp [k]
        apply le_min
        · omega
        · rw [Nat.le_div_iff_mul_le hq0]
          omega
      have hk_hi : k ≤ hi := min_le_left _ _
      have hdiv_mod := Nat.div_add_mod (s - 7) q
      have hmod_lt := Nat.mod_lt (s - 7) hq0
      have hqr_eq : q * k + r = s := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 7 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_lo : 7 ≤ r := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 7 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hmul : hi * (q + 1) = q * hi + hi := by ring
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          have hq_hi : q + 6 ≤ hi := by nlinarith
          omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov r hr_lo hr_hi
      obtain ⟨t2, ht2, hsum2⟩ := hcov k hk_lo hk_hi
      have hdt : Disjoint t1 (t2.image (q * ·)) :=
        hdisj.mono ht1 (Finset.image_subset_image ht2)
      refine ⟨t1 ∪ t2.image (q * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
      rw [Finset.sum_union hdt, hsum1, Finset.sum_image]
      · have hqsum : ∑ x ∈ t2, q * x = q * ∑ x ∈ t2, x := (Finset.mul_sum t2 id q).symm
        rw [hqsum, hsum2]
        omega
      · intro a _ b _ hab
        exact mul_left_cancel₀ (by omega) hab

private lemma coprime_prime_of_lt {p q : ℕ} (hq : q.Prime) (hp : 0 < p) (hlt : p < q) :
    q.Coprime p :=
  hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hlt)

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro xs ys h _hpair
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0, e0⟩, _, ⟨_hp0, rfl, h0, he0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1, e1⟩, _, ⟨_hp1, rfl, h1, _he1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2, e2⟩, _, ⟨_hp2, rfl, h2, he2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3, e3⟩, _, ⟨_hp3, rfl, h3, he3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4, e4⟩, _, ⟨_hp4, rfl, h4, _he4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5, e5⟩, _, ⟨_hp5, rfl, h5, _he5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨q, fq⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨r, fr⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨s, fs⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hq, _, hpq, _, hfq, hr, _, hpr, _, hfr, hs, _, hps, _, hfs, _⟩
  change 2 ≤ e0 at h0
  change 3 ≤ e1 at h1
  change 1 ≤ e2 at h2
  change 1 ≤ e3 at h3
  change 1 ≤ e4 at h4
  change 1 ≤ e5 at h5
  have he0' : e0 = 2 := (he0 rfl).symm
  have he2' : e2 = 1 := (he2 rfl).symm
  have he3' : e3 = 1 := (he3 rfl).symm
  subst e0 e2 e3
  intro n hn hw hd
  have hnpos : 0 < n := hw.pos
  have hn_eq : n = 3 ^ 2 * 7 ^ e1 * 11 * 19 * 31 ^ e4 * 919 ^ e5 * q ^ fq * r ^ fr * s ^ fs := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
               List.prod_cons, List.prod_nil, pow_one, mul_one, mul_assoc]
  have hq_pow : q ≤ q ^ fq := Nat.le_self_pow hfq.ne' q
  have hr_pow : r ≤ r ^ fr := Nat.le_self_pow hfr.ne' r
  have hs_pow : s ≤ s ^ fs := Nat.le_self_pow hfs.ne' s
  have h7p : 7 ^ 3 ≤ 7 ^ e1 := Nat.pow_le_pow_right (by norm_num) h1
  have h31p : 31 ≤ 31 ^ e4 := Nat.le_self_pow (by omega) 31
  have h919p : 919 ≤ 919 ^ e5 := Nat.le_self_pow (by omega) 919
  -- Case 1: e5 ≥ 2 exceeds 10^21
  by_cases h5_2 : 2 ≤ e5
  · have h919_2 : 919 ^ 2 ≤ 919 ^ e5 := Nat.pow_le_pow_right (by norm_num) h5_2
    have hlow : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 919 ^ 2 * 921 * 923 * 925 ≤ n := by
      rw [hn_eq]
      have hq' : 921 ≤ q ^ fq := le_trans hq hq_pow
      have hr' : 923 ≤ r ^ fr := le_trans (show 923 ≤ r by omega) hr_pow
      have hs' : 925 ≤ s ^ fs := le_trans (show 925 ≤ s by omega) hs_pow
      gcongr
    norm_num at hlow hn
    omega
  have he5' : e5 = 1 := by omega
  subst e5
  -- Case 2: e4 ≥ 2 makes 3^2 * 7^3 * 11 * 19 * 31^2 * 919 non-deficient
  by_cases h4_2 : 2 ≤ e4
  · have hdvd : (3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 * 919) * q ∣ n := by
      rw [hn_eq, pow_one]
      have : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 * 919 * q ∣
             3 ^ 2 * 7 ^ e1 * 11 * 19 * 31 ^ e4 * 919 * q ^ fq :=
        Nat.mul_dvd_mul
          (Nat.mul_dvd_mul_right
            (Nat.mul_dvd_mul
              (Nat.mul_dvd_mul_right
                (Nat.mul_dvd_mul_right
                  (Nat.mul_dvd_mul_left (3 ^ 2) (Nat.pow_dvd_pow 7 h1)) 11) 19)
              (Nat.pow_dvd_pow 31 h4_2))
            919)
          (dvd_pow_self q hfq.ne')
      exact dvd_trans this (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
    have hdef := sig_def hnpos hpq.one_lt hdvd hd
    rw [sig_base 3 2] at hdef
    norm_num [Finset.sum_range_succ] at hdef
  have he4' : e4 = 1 := by omega
  subst e4
  -- Case 3: e1 ≥ 6 exceeds 10^21
  by_cases h1_6 : 6 ≤ e1
  · have h7_6 : 7 ^ 6 ≤ 7 ^ e1 := Nat.pow_le_pow_right (by norm_num) h1_6
    have hlow : 3 ^ 2 * 7 ^ 6 * 11 * 19 * 31 * 919 * 921 * 923 * 925 ≤ n := by
      rw [hn_eq, pow_one, pow_one]
      have hq' : 921 ≤ q ^ fq := le_trans hq hq_pow
      have hr' : 923 ≤ r ^ fr := le_trans (show 923 ≤ r by omega) hr_pow
      have hs' : 925 ≤ s ^ fs := le_trans (show 925 ≤ s by omega) hs_pow
      gcongr
    norm_num at hlow hn
    omega
  -- Remaining cases: e1 ∈ {3, 4, 5}
  have hcases : e1 = 3 ∨ e1 = 4 ∨ e1 = 5 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- Subcase e1 = 3: tail exponents are all 1, excess lies in [7, coverHi], so n is pseudoperfect
    let A := 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 919
    have hvalA : A = 18380618487 := by norm_num [A]
    have hsigA_eq : sig A = 36741120000 := by
      rw [sig_base 3 1]
      norm_num [Finset.sum_range_succ]
    -- All tail exponents equal 1 since A * 921^4 > 10^21
    have hf_all : fq = 1 ∧ fr = 1 ∧ fs = 1 := by
      by_contra hne
      have hsum4 : 4 ≤ fq + fr + fs := by omega
      have hq' : 921 ^ fq ≤ q ^ fq := Nat.pow_le_pow_left hq fq
      have hr' : 921 ^ fr ≤ r ^ fr := Nat.pow_le_pow_left (by omega) fr
      have hs' : 921 ^ fs ≤ s ^ fs := Nat.pow_le_pow_left (by omega) fs
      have hlow : A * 921 ^ 4 ≤ n := by
        rw [hn_eq, pow_one, pow_one]
        calc A * 921 ^ 4
            ≤ A * 921 ^ (fq + fr + fs) := Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega) hsum4)
          _ = A * (921 ^ fq * 921 ^ fr * 921 ^ fs) := by simp only [pow_add, mul_assoc]
          _ ≤ A * (q ^ fq * r ^ fr * s ^ fs) :=
              Nat.mul_le_mul_left A (Nat.mul_le_mul (Nat.mul_le_mul hq' hr') hs')
          _ = A * q ^ fq * r ^ fr * s ^ fs := by ring
      rw [hvalA] at hlow
      norm_num at hlow hn
      omega
    rcases hf_all with ⟨rfl, rfl, rfl⟩
    have hn_val : n = A * q * r * s := by
      rw [hn_eq]
      dsimp only [A]
      ring
    have hm_dvd : (A * q * r) * s ∣ n := by
      rw [hn_val]
    have hm_def : sig (A * q * r) < 2 * (A * q * r) :=
      sig_def hnpos hps.one_lt hm_dvd hd
    have hcqA : Nat.Coprime A q := coprime_base_prime hpq hq
    have hcrAq : Nat.Coprime (A * q) r :=
      Nat.Coprime.mul_left
        (coprime_base_prime hpr (by omega))
        ((Nat.coprime_primes hpq hpr).mpr (by omega))
    have hcsAqr : Nat.Coprime (A * q * r) s :=
      Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (coprime_base_prime hps (by omega))
          ((Nat.coprime_primes hpq hps).mpr (by omega)))
        ((Nat.coprime_primes hpr hps).mpr (by omega))
    have hsig_m : sig (A * q * r) = 36741120000 * (1 + q) * (1 + r) := by
      rw [sig_mul hcrAq, sig_mul hcqA, sig_prime hpq, sig_prime hpr, hsigA_eq]
    have hsig_n : sig n = 36741120000 * (1 + q) * (1 + r) * (1 + s) := by
      rw [hn_val, sig_mul hcsAqr, hsig_m, sig_prime hps]
    have hineq : 1826 * (q + r) < q * r := by
      have hm_def' := hm_def
      rw [hsig_m, hvalA] at hm_def'
      have hexp : 36741120000 * (1 + q) * (1 + r) =
          36741120000 * (q * r) + 36741120000 * (q + r) + 36741120000 := by ring
      have h2exp : 2 * (18380618487 * q * r) =
          36741120000 * (q * r) + 20116974 * (q * r) := by ring
      rw [hexp, h2exp] at hm_def'
      have hlin : 36741120000 * (q + r) < 20116974 * (q * r) := by omega
      have hconst : 1826 * 20116974 ≤ 36741120000 := by norm_num
      have hlt' : 20116974 * (1826 * (q + r)) < 20116974 * (q * r) := by
        calc 20116974 * (1826 * (q + r))
            = (1826 * 20116974) * (q + r) := by ring
          _ ≤ 36741120000 * (q + r) := Nat.mul_le_mul_right _ hconst
          _ < 20116974 * (q * r) := hlin
      exact Nat.lt_of_mul_lt_mul_left hlt'
    have hqr_lo : 4 * (1826 * 1826) ≤ q * r := by
      have ham : 4 * (q * r) ≤ (q + r) ^ 2 := by
        have hsq_eq : (q + r) ^ 2 = (r - q) ^ 2 + 4 * (q * r) := by
          zify [show q ≤ r by omega]; ring
        rw [hsq_eq]
        exact Nat.le_add_left _ _
      have hsq : 1826 * 1826 * (q + r) ^ 2 < (q * r) * (q * r) := by
        have hlt := Nat.pow_lt_pow_left hineq (by norm_num : 2 ≠ 0)
        calc 1826 * 1826 * (q + r) ^ 2
            = (1826 * (q + r)) ^ 2 := by ring
          _ < (q * r) ^ 2 := hlt
          _ = (q * r) * (q * r) := by ring
      have hmul : (4 * (1826 * 1826)) * (q * r) < (q * r) * (q * r) := by
        calc (4 * (1826 * 1826)) * (q * r)
            = 1826 * 1826 * (4 * (q * r)) := by ring
          _ ≤ 1826 * 1826 * (q + r) ^ 2 := Nat.mul_le_mul_left _ ham
          _ < (q * r) * (q * r) := hsq
      exact (Nat.lt_of_mul_lt_mul_right hmul).le
    have hn_lt_val : 18380618487 * q * r * s < 10 ^ 21 := by
      rw [hn_val, hvalA] at hn; exact hn
    have hs_hi : s ≤ 4100 := by
      by_contra hgt
      have hs' : 4101 ≤ s := by omega
      have hlow : 18380618487 * (4 * (1826 * 1826)) * 4101 ≤ 18380618487 * q * r * s := by
        have : 18380618487 * (4 * (1826 * 1826)) * 4101 =
            18380618487 * ((4 * (1826 * 1826)) * 4101) := by ring
        rw [this, show 18380618487 * q * r * s = 18380618487 * ((q * r) * s) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hqr_lo hs')
      norm_num at hlow hn_lt_val
      omega
    have hr_hi : r ≤ 4100 := by omega
    have hq_hi : q ≤ 3800 := by
      by_contra hgt
      have hq' : 3801 ≤ q := by omega
      have hr' : 3801 ≤ r := by omega
      have hs' : 3801 ≤ s := by omega
      have hlow : 18380618487 * 3801 * 3801 * 3801 ≤ 18380618487 * q * r * s := by gcongr
      norm_num at hlow hn_lt_val
      omega
    -- Excess e = sig n - 2 * n satisfies 7 ≤ e ≤ 19935320 * 920 * (q+1) * (r+1) * (s+1)
    let e := sig n - 2 * n
    have hsig_ge : 2 * n + 7 ≤ sig n := by
      have hq_r : 3801 * q ≤ 3800 * (1 + q) := by omega
      have hr_r : 4101 * r ≤ 4100 * (1 + r) := by omega
      have hs_r : 4101 * s ≤ 4100 * (1 + s) := by omega
      have hrat : (3801 * 4101 * 4101) * (q * r * s) ≤
          (3800 * 4100 * 4100) * ((1 + q) * (1 + r) * (1 + s)) := by
        calc (3801 * 4101 * 4101) * (q * r * s)
            = (3801 * q) * (4101 * r) * (4101 * s) := by ring
          _ ≤ (3800 * (1 + q)) * (4100 * (1 + r)) * (4100 * (1 + s)) :=
              Nat.mul_le_mul (Nat.mul_le_mul hq_r hr_r) hs_r
          _ = (3800 * 4100 * 4100) * ((1 + q) * (1 + r) * (1 + s)) := by ring
      have hconst : (2 * 18380618487 + 7) * (3800 * 4100 * 4100) ≤
          36741120000 * (3801 * 4101 * 4101) := by norm_num
      have hqrs_pos : 1 ≤ q * r * s := by
        exact Nat.mul_pos (Nat.mul_pos hpq.pos hpr.pos) hps.pos
      have hscaled : (3800 * 4100 * 4100) * (2 * n + 7) ≤
          (3800 * 4100 * 4100) * sig n := by
        have hstep1 : 2 * n + 7 ≤ (2 * 18380618487 + 7) * (q * r * s) := by
          rw [hn_val, hvalA, show 18380618487 * q * r * s = 18380618487 * (q * r * s) by ring]
          have h7 : 7 ≤ 7 * (q * r * s) := by
            have := Nat.mul_le_mul_left 7 hqrs_pos
            simpa using this
          calc 2 * (18380618487 * (q * r * s)) + 7
              = 2 * 18380618487 * (q * r * s) + 7 := by ring
            _ ≤ 2 * 18380618487 * (q * r * s) + 7 * (q * r * s) := Nat.add_le_add_left h7 _
            _ = (2 * 18380618487 + 7) * (q * r * s) := by ring
        calc (3800 * 4100 * 4100) * (2 * n + 7)
            ≤ (3800 * 4100 * 4100) * ((2 * 18380618487 + 7) * (q * r * s)) :=
              Nat.mul_le_mul_left _ hstep1
          _ = ((2 * 18380618487 + 7) * (3800 * 4100 * 4100)) * (q * r * s) := by ring
          _ ≤ (36741120000 * (3801 * 4101 * 4101)) * (q * r * s) :=
              Nat.mul_le_mul_right _ hconst
          _ = 36741120000 * ((3801 * 4101 * 4101) * (q * r * s)) := by ring
          _ ≤ 36741120000 * ((3800 * 4100 * 4100) * ((1 + q) * (1 + r) * (1 + s))) :=
              Nat.mul_le_mul_left _ hrat
          _ = (3800 * 4100 * 4100) * sig n := by rw [hsig_n]; ring
      exact Nat.le_of_mul_le_mul_left hscaled (by norm_num)
    have he7 : 7 ≤ e := by dsimp [e]; omega
    have he_lt : e < 2 * (A * q * r) := by
      have hm_le : sig (A * q * r) ≤ 2 * (A * q * r) - 1 := by omega
      have hsig_le : sig n ≤ (2 * (A * q * r) - 1) * (s + 1) := by
        rw [hn_val, sig_mul hcsAqr, sig_prime hps, add_comm 1 s]
        exact Nat.mul_le_mul_right _ hm_le
      have h2m_pos : 0 < 2 * (A * q * r) := by
        rw [hvalA]
        exact Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos (by norm_num) hpq.pos) hpr.pos)
      have hmul_sub : (2 * (A * q * r) - 1) * (s + 1) + (s + 1) = 2 * (A * q * r) * (s + 1) := by
        rw [← Nat.add_one_mul]
        congr 1
        omega
      have h2n_eq : 2 * n = 2 * (A * q * r) * s := by rw [hn_val]; ring
      have hsum_le : sig n + (s + 1) ≤ 2 * (A * q * r) * (s + 1) := by
        calc sig n + (s + 1)
            ≤ (2 * (A * q * r) - 1) * (s + 1) + (s + 1) := Nat.add_le_add_right hsig_le _
          _ = 2 * (A * q * r) * (s + 1) := hmul_sub
      have h2m_expand : 2 * (A * q * r) * (s + 1) = 2 * n + 2 * (A * q * r) := by
        rw [h2n_eq]; ring
      dsimp [e]
      omega
    have he_le : e ≤ 19935320 * (919 + 1) * (q + 1) * (r + 1) * (s + 1) := by
      have hbase_le : 2 * A ≤ 19935320 * (919 + 1) * 4 := by rw [hvalA]; norm_num
      have hs4 : 4 ≤ s + 1 := by omega
      calc e ≤ 2 * (A * q * r) := he_lt.le
        _ = (2 * A) * q * r := by ring
        _ ≤ (19935320 * (919 + 1) * 4) * (q + 1) * (r + 1) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul hbase_le (by omega)) (by omega)
        _ = 19935320 * (919 + 1) * (q + 1) * (r + 1) * 4 := by ring
        _ ≤ 19935320 * (919 + 1) * (q + 1) * (r + 1) * (s + 1) :=
            Nat.mul_le_mul_left _ hs4
    -- Scale base divisor interval coverage by 919, q, r, s
    have hM_val : A = 20000673 * 919 := by rw [hvalA]
    have c1 : (919 : ℕ).Coprime 20000673 := by decide +kernel
    have c2 : q.Coprime (20000673 * 919) := by rw [← hM_val]; exact hcqA.symm
    have c3 : r.Coprime (20000673 * 919 * q) := by rw [← hM_val]; exact hcrAq.symm
    have c4 : s.Coprime (20000673 * 919 * q * r) := by rw [← hM_val]; exact hcsAqr.symm
    have ⟨hS0, hcov0⟩ := baseDivs_covered
    have ⟨hS1, hcov1⟩ := covered_scale_step hS0 hcov0 (by norm_num) c1 (by norm_num)
    have hstep2 : 7 * q + 7 ≤ 19935320 * (919 + 1) + 1 := by omega
    have ⟨hS2, hcov2⟩ := covered_scale_step hS1 hcov1 hpq.one_lt c2 hstep2
    have hstep3 : 7 * r + 7 ≤ 19935320 * (919 + 1) * (q + 1) + 1 := by
      have : 19935320 * (919 + 1) ≤ 19935320 * (919 + 1) * (q + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have ⟨hS3, hcov3⟩ := covered_scale_step hS2 hcov2 hpr.one_lt c3 hstep3
    have hstep4 : 7 * s + 7 ≤ 19935320 * (919 + 1) * (q + 1) * (r + 1) + 1 := by
      have : 19935320 * (919 + 1) ≤ 19935320 * (919 + 1) * (q + 1) * (r + 1) :=
        le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      omega
    have ⟨hS4, hcov4⟩ := covered_scale_step hS3 hcov3 hps.one_lt c4 hstep4
    obtain ⟨t, ht_sub, hsum_t⟩ := hcov4 e he7 he_le
    have hn_fac : n = 20000673 * 919 * q * r * s := by rw [hn_val, hM_val]
    have ht_prop : t ⊆ n.properDivisors := by
      intro x hx
      have hxn := hS4 x (ht_sub hx)
      rw [Nat.mem_properDivisors, hn_fac]
      exact ⟨hxn.1, hxn.2⟩
    have hprop_eq : ∑ x ∈ n.properDivisors, x = sig n - n := by
      have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
      dsimp [sig]
      omega
    have hcomp : ∑ x ∈ n.properDivisors \ t, x = n := by
      have hs_eq := Finset.sum_sdiff (f := fun x : ℕ => x) ht_prop
      rw [hsum_t, hprop_eq] at hs_eq
      dsimp [e] at hs_eq
      omega
    exact hw.2 ⟨hw.pos, n.properDivisors \ t, Finset.sdiff_subset, hcomp⟩
  · -- Subcase e1 = 4: deficiency of A4 * q forces q ≥ 5255
    let A := 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 1 * 919
    have hdvd : (A * q) * r ∣ n := by
      rw [hn_eq, pow_one, pow_one]
      have : A * q * r ∣ A * q ^ fq * r ^ fr :=
        Nat.mul_dvd_mul
          (Nat.mul_dvd_mul_left A (dvd_pow_self q hfq.ne'))
          (dvd_pow_self r hfr.ne')
      exact dvd_trans this (dvd_mul_right _ _)
    have hdef := sig_def hnpos hpr.one_lt hdvd hd
    rw [sig_mul (coprime_base_prime hpq hq), sig_prime hpq, sig_base 4 1] at hdef
    have hsigA : (∑ i ∈ Finset.range 3, 3 ^ i) * (∑ i ∈ Finset.range (4 + 1), 7 ^ i) *
        (1 + 11) * (1 + 19) * (∑ i ∈ Finset.range (1 + 1), 31 ^ i) * (1 + 919) =
        257279692800 := by norm_num [Finset.sum_range_succ]
    have hvalA : A = 128664329409 := by norm_num [A]
    rw [hsigA, hvalA] at hdef
    have hq_lo : 5255 ≤ q := by omega
    have hr_lo : 5257 ≤ r := by omega
    have hs_lo : 5259 ≤ s := by omega
    have hlow : 128664329409 * 5255 * 5257 * 5259 ≤ n := by
      rw [hn_eq, pow_one, pow_one]
      have hq' : 5255 ≤ q ^ fq := le_trans hq_lo hq_pow
      have hr' : 5257 ≤ r ^ fr := le_trans hr_lo hr_pow
      have hs' : 5259 ≤ s ^ fs := le_trans hs_lo hs_pow
      calc 128664329409 * 5255 * 5257 * 5259
          = A * 5255 * 5257 * 5259 := by rw [hvalA]
        _ ≤ A * q ^ fq * r ^ fr * s ^ fs := by gcongr
    norm_num at hlow hn
    omega
  · -- Subcase e1 = 5: deficiency of A5 * q forces q ≥ 7179
    let A := 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 1 * 919
    have hdvd : (A * q) * r ∣ n := by
      rw [hn_eq, pow_one, pow_one]
      have : A * q * r ∣ A * q ^ fq * r ^ fr :=
        Nat.mul_dvd_mul
          (Nat.mul_dvd_mul_left A (dvd_pow_self q hfq.ne'))
          (dvd_pow_self r hfr.ne')
      exact dvd_trans this (dvd_mul_right _ _)
    have hdef := sig_def hnpos hpr.one_lt hdvd hd
    rw [sig_mul (coprime_base_prime hpq hq), sig_prime hpq, sig_base 5 1] at hdef
    have hsigA : (∑ i ∈ Finset.range 3, 3 ^ i) * (∑ i ∈ Finset.range (5 + 1), 7 ^ i) *
        (1 + 11) * (1 + 19) * (∑ i ∈ Finset.range (1 + 1), 31 ^ i) * (1 + 919) =
        1801049702400 := by norm_num [Finset.sum_range_succ]
    have hvalA : A = 900650305863 := by norm_num [A]
    rw [hsigA, hvalA] at hdef
    have hq_lo : 7179 ≤ q := by omega
    have hr_lo : 7181 ≤ r := by omega
    have hs_lo : 7183 ≤ s := by omega
    have hlow : 900650305863 * 7179 * 7181 * 7183 ≤ n := by
      rw [hn_eq, pow_one, pow_one]
      have hq' : 7179 ≤ q ^ fq := le_trans hq_lo hq_pow
      have hr' : 7181 ≤ r ^ fr := le_trans hr_lo hr_pow
      have hs' : 7183 ≤ s ^ fs := le_trans hs_lo hs_pow
      calc 900650305863 * 7179 * 7181 * 7183
          = A * 7179 * 7181 * 7183 := by rw [hvalA]
        _ ≤ A * q ^ fq * r ^ fr * s ^ fs := by gcongr
    norm_num at hlow hn
    omega
