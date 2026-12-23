import OMAStatements.S_oeis_a370789
import Mathlib.NumberTheory.Multiplicity

-- Reduction oeis-a370789.R2 of A370789: Ore numbers whose nontrivial divisors are not Ore numbers.
-- Credit: @chelindos-eng
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here:
-- * Every even perfect number belongs to A370789 (via Euclid-Euler and prime-power/divisor checks).
--   -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b5654ffa7c5b5730d05f60e1df8ebec876c6edf0/reductions/oeis-a370789.R1.lean (via LTS Wiki)
-- * Every odd perfect number is Ore and has Euler form n = q^e * m^2 with q prime,
--   q ≡ e ≡ 1 (mod 4), Odd m, and q ∤ m.
-- * No prime power p^(b+1) is Ore (R1 above).
-- * Every odd Ore number d satisfies ∀ p, p % 4 = 3 → Even (d.factorization p) (both square and
--   non-square cases).
--   -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b5654ffa7c5b5730d05f60e1df8ebec876c6edf0/reductions/oeis-a370789.R1.H2.R1.lean (via LTS Wiki)
-- * No odd number of the form p^2 * q^2 (primes p < q) is Ore.
--   -- Source: https://github.com/lefttosolve2/open-math-agents/blob/b5654ffa7c5b5730d05f60e1df8ebec876c6edf0/reductions/oeis-a370789.R1.H1.R1.lean (via LTS Wiki)
-- * No odd number of the form p * q (distinct odd primes) is Ore.
-- * No odd number of the form p * q^2 (distinct odd primes, p ≡ 1 (mod 4)) is Ore.

namespace OMA.R_oeis_a370789_R2

open ArithmeticFunction Finset
open scoped sigma

/-! Euclid-Euler (from R1 / Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean) -/

private theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

private theorem perfect_two_pow_mul_mersenne_of_prime (k : ℕ) (pr : (mersenne (k + 1)).Prime) :
    Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ', ← sigma_one_apply,
    mul_comm,
    isMultiplicative_sigma.map_mul_of_coprime ((Odd.coprime_two_right (by simp)).pow_right _),
    sigma_two_pow_eq_mersenne_succ]
  · simp [pr, sigma_one_apply]
  · positivity

private theorem ne_zero_of_prime_mersenne (k : ℕ) (pr : (mersenne (k + 1)).Prime) : k ≠ 0 := by
  intro H
  simp [H, mersenne, Nat.not_prime_one] at pr

private theorem eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) :
    ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

private theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n)
    (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]

/-! Basic Ore and divisor-sum lemmas -/

private lemma ore_iff (n : ℕ) : OMA.S_oeis_a370789.IsOre n ↔ 0 < n ∧ σ 1 n ∣ n * σ 0 n := by
  rw [sigma_one_apply, sigma_zero_apply]
  exact Iff.rfl

private lemma ore_of_perfect (n : ℕ) (hp : n.Perfect) (h2 : 2 ∣ n.divisors.card) :
    OMA.S_oeis_a370789.IsOre n := by
  have hpos : 0 < n := hp.2
  refine ⟨hpos, ?_⟩
  rw [(Nat.perfect_iff_sum_divisors_eq_two_mul hpos).1 hp]
  obtain ⟨c, hc⟩ := h2
  rw [hc]
  exact ⟨c, by ring⟩

private lemma sum_eq_odd (n : ℕ) (hn : Odd n) :
    ∑ d ∈ n.divisors, d = 2 * ∑ d ∈ n.divisors, d / 2 + n.divisors.card := by
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨k, rfl⟩ : Odd d := hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
  omega

private lemma two_dvd_card_of_odd_perfect (n : ℕ) (hn : Odd n) (hp : n.Perfect) :
    2 ∣ n.divisors.card := by
  have hs : ∑ d ∈ n.divisors, d = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).1 hp
  have h := sum_eq_odd n hn
  omega

private lemma sigma_one_prime (q : ℕ) (pr : q.Prime) : σ 1 q = q + 1 := by
  rw [sigma_one_apply, Nat.Prime.sum_divisors pr]

private lemma sigma_zero_prime (q : ℕ) (pr : q.Prime) : σ 0 q = 1 + 1 := by
  have h := sigma_zero_apply_prime_pow (i := 1) pr
  rwa [pow_one] at h

private lemma sigma_one_sq (r : ℕ) (hr : r.Prime) : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_prime_pow hr]
  norm_num [Finset.sum_range_succ]
  ring

private lemma pp_not_ore (p b : ℕ) (hp : p.Prime) : ¬ OMA.S_oeis_a370789.IsOre (p ^ (b + 1)) := by
  rintro ⟨-, h⟩
  have hs : ∑ d ∈ (p ^ (b + 1)).divisors, d = ∑ i ∈ Finset.range (b + 1 + 1), p ^ i := by
    rw [Nat.sum_divisors_prime_pow hp]
  have hc : (p ^ (b + 1)).divisors.card = b + 1 + 1 := by
    rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]
  rw [hs, hc] at h
  have h1 : ∑ i ∈ Finset.range (b + 1 + 1), p ^ i
      = (∑ i ∈ Finset.range (b + 1), p ^ (i + 1)) + 1 := by
    rw [Finset.sum_range_succ', pow_zero]
  have h2 : ∑ i ∈ Finset.range (b + 1), p ^ (i + 1)
      = (∑ i ∈ Finset.range b, p ^ (i + 1)) + p ^ (b + 1) := Finset.sum_range_succ _ _
  have hdvd : p ∣ ∑ i ∈ Finset.range (b + 1), p ^ (i + 1) :=
    Finset.dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
  have hcop : Nat.Coprime (∑ i ∈ Finset.range (b + 1 + 1), p ^ i) (p ^ (b + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, h1]
    intro h3
    have h4 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  have h4 : ∑ i ∈ Finset.range (b + 1 + 1), p ^ i ∣ b + 1 + 1 :=
    hcop.dvd_of_dvd_mul_left h
  have h5 := Nat.le_of_dvd (by omega) h4
  have h6 : b + 1 < 2 ^ (b + 1) := Nat.lt_two_pow_self
  have h7 : 2 ^ (b + 1) ≤ p ^ (b + 1) := Nat.pow_le_pow_left hp.two_le _
  omega

private lemma even_case (k : ℕ) (pr : (mersenne (k + 1)).Prime) :
    OMA.S_oeis_a370789.InSeq (2 ^ k * mersenne (k + 1)) := by
  have hk : k ≠ 0 := ne_zero_of_prime_mersenne k pr
  have hq1 : mersenne (k + 1) + 1 = 2 ^ (k + 1) := succ_mersenne (k + 1)
  have hpk : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  have hqodd : Odd (mersenne (k + 1)) := Nat.odd_iff.2 (by omega)
  have hq2 := pr.two_le
  have h2k : 0 < 2 ^ k := by positivity
  have hperf := perfect_two_pow_mul_mersenne_of_prime k pr
  refine ⟨by nlinarith, ore_of_perfect _ hperf ?_, ?_⟩
  · have hcop : Nat.Coprime (2 ^ k) (mersenne (k + 1)) :=
      ((Odd.coprime_two_right hqodd).pow_right k).symm
    rw [← sigma_zero_apply, isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_zero_apply_prime_pow Nat.prime_two, sigma_zero_prime _ pr]
    exact ⟨k + 1, by ring⟩
  · intro d hd hd1 hdn hore
    obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
    obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hy
    rcases (Nat.dvd_prime pr).1 hz with rfl | rfl
    · rw [mul_one] at hore hd1
      rcases a with _ | b
      · simp at hd1
      · exact pp_not_ore 2 b Nat.prime_two hore
    · have hak : a < k := by
        by_contra hcon
        have h3 : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 := Nat.mul_le_mul_right (mersenne (k + 1)) h3
        omega
      rw [ore_iff] at hore
      obtain ⟨-, hore⟩ := hore
      have hcopa : Nat.Coprime (2 ^ a) (mersenne (k + 1)) :=
        ((Odd.coprime_two_right hqodd).pow_right a).symm
      rw [isMultiplicative_sigma.map_mul_of_coprime hcopa,
        isMultiplicative_sigma.map_mul_of_coprime hcopa, sigma_two_pow_eq_mersenne_succ,
        sigma_zero_apply_prime_pow Nat.prime_two, sigma_zero_prime _ pr, sigma_one_prime _ pr,
        hq1] at hore
      have hre : 2 ^ a * mersenne (k + 1) * ((a + 1) * (1 + 1))
          = 2 ^ (a + 1) * (mersenne (k + 1) * (a + 1)) := by ring
      rw [hre] at hore
      have hA : 2 ^ (k + 1) ∣ 2 ^ (a + 1) * (mersenne (k + 1) * (a + 1)) :=
        dvd_trans (dvd_mul_left _ _) hore
      have hB : mersenne (a + 1) ∣ 2 ^ (a + 1) * (mersenne (k + 1) * (a + 1)) :=
        dvd_trans (dvd_mul_right _ _) hore
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · rw [show (2 : ℕ) ^ (0 + 1) * (mersenne (k + 1) * (0 + 1)) = 2 * mersenne (k + 1) by ring,
          show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by ring] at hA
        have h5 : 2 ^ k ∣ mersenne (k + 1) := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hA
        have h6 : 2 ∣ mersenne (k + 1) := dvd_trans (dvd_pow_self 2 hk) h5
        have h7 := Nat.odd_iff.1 hqodd
        omega
      · have hM : mersenne (a + 1) + 1 = 2 ^ (a + 1) := succ_mersenne (a + 1)
        have hpa : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
        have h2a : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hapos
        rw [pow_one] at h2a
        have hMo : Odd (mersenne (a + 1)) := Nat.odd_iff.2 (by omega)
        have hcM : Nat.Coprime (mersenne (a + 1)) (2 ^ (a + 1)) :=
          (Odd.coprime_two_right hMo).pow_right _
        have hC : mersenne (a + 1) ∣ mersenne (k + 1) * (a + 1) :=
          hcM.dvd_of_dvd_mul_left hB
        have hlt : 2 ^ (a + 1) < 2 ^ (k + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
        have hcq : Nat.Coprime (mersenne (a + 1)) (mersenne (k + 1)) := by
          apply Nat.Coprime.symm
          rw [Nat.Prime.coprime_iff_not_dvd pr]
          intro h8
          have h9 := Nat.le_of_dvd (by omega) h8
          omega
        have hD : mersenne (a + 1) ∣ a + 1 :=
          hcq.dvd_of_dvd_mul_left hC
        have h10 := Nat.le_of_dvd (by omega) hD
        have h11 : a < 2 ^ a := Nat.lt_two_pow_self
        omega

/-! 2-adic valuation of sigma(d) and Euler form of odd perfect numbers -/

private theorem notTwoDvd {n : ℕ} (h : Odd n) : ¬ 2 ∣ n :=
  fun h' => (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr h')

private theorem vDvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) :
    padicValNat 2 a ≤ padicValNat 2 b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le hb).mp (pow_padicValNat_dvd.trans h)

private theorem sigma_prime_pow_geom {p k : ℕ} (hp : p.Prime) :
    σ 1 (p ^ k) * (p - 1) = p ^ (k + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  have he := geom_sum_mul_add (p - 1) (k + 1)
  have hpp : p - 1 + 1 = p := by have := hp.two_le; omega
  rw [hpp] at he
  omega

private theorem prime_two_val_sigma_odd_exp {p k : ℕ} (hp : p.Prime) (hpOdd : Odd p)
    (hkOdd : ¬ Even k) :
    padicValNat 2 (σ 1 (p ^ k)) + 1 = padicValNat 2 (p + 1) + padicValNat 2 (k + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht : Even (k + 1) := by
    obtain ⟨z, hz⟩ := Nat.not_even_iff_odd.mp hkOdd
    exact ⟨z + 1, by omega⟩
  have hpos : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hne : σ 1 (p ^ k) ≠ 0 := sigma_eq_zero.not.mpr (pow_ne_zero _ hp.ne_zero)
  have hgeom := sigma_prime_pow_geom (k := k) hp
  have hv := padicValNat.pow_two_sub_one hp.one_lt (notTwoDvd hpOdd) (by omega : k + 1 ≠ 0) ht
  rw [← hgeom, padicValNat.mul hne hpos] at hv
  omega

private theorem primeBound {p k : ℕ} (hp : p.Prime) (hpOdd : Odd p) :
    padicValNat 2 (k + 1) ≤ padicValNat 2 (σ 1 (p ^ k)) ∧
      (p % 4 = 3 → ¬ Even k → padicValNat 2 (k + 1) < padicValNat 2 (σ 1 (p ^ k))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases ht : Even (k + 1)
  · have hkOdd : ¬ Even k := by
      intro ⟨z, hz⟩
      obtain ⟨w, hw⟩ := ht
      omega
    have hv := prime_two_val_sigma_odd_exp hp hpOdd hkOdd
    have hone : 1 ≤ padicValNat 2 (p + 1) := by
      apply (padicValNat_dvd_iff_le (by omega : p + 1 ≠ 0)).mp
      obtain ⟨z, hz⟩ := hpOdd
      exact ⟨z + 1, by rw [pow_one]; omega⟩
    refine ⟨by omega, ?_⟩
    intro hmod _
    have htwo : 2 ≤ padicValNat 2 (p + 1) := by
      apply (padicValNat_dvd_iff_le (by omega : p + 1 ≠ 0)).mp
      exact ⟨(p + 1) / 4, by norm_num; omega⟩
    omega
  · have hv : padicValNat 2 (k + 1) = 0 :=
      padicValNat.eq_zero_of_not_dvd (notTwoDvd (Nat.not_even_iff_odd.mp ht))
    refine ⟨by simp [hv], ?_⟩
    intro _ hk
    obtain ⟨z, hz⟩ := Nat.not_even_iff_odd.mp hk
    exact (ht ⟨z + 1, by omega⟩).elim

private theorem valBounds (d : ℕ) (hd : Odd d) :
    padicValNat 2 (σ 0 d) ≤ padicValNat 2 (σ 1 d) ∧
      (¬ (∀ p : ℕ, p % 4 = 3 → Even (d.factorization p)) →
        padicValNat 2 (σ 0 d) < padicValNat 2 (σ 1 d)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    have hop : Odd p := (Nat.odd_pow_iff hk.ne').mp hd
    obtain ⟨hw, hs⟩ := primeBound (k := k) hp hop
    rw [sigma_zero_apply_prime_pow hp]
    refine ⟨hw, ?_⟩
    intro hbad
    have bad : p % 4 = 3 ∧ ¬ Even k := by
      by_contra! h
      apply hbad
      intro q hq
      by_cases e : p = q
      · subst q
        simpa [hp.factorization_pow] using h hq
      · simp [hp.factorization_pow, Ne.symm e]
    exact hs bad.1 bad.2
  | zero => simp at hd
  | one => simp
  | coprime a b ha hb hc iha ihb =>
    obtain ⟨hoa, hob⟩ := Nat.odd_mul.mp hd
    obtain ⟨haweak, hastrong⟩ := iha hoa
    obtain ⟨hbweak, hbstrong⟩ := ihb hob
    have nz (k n : ℕ) (h : n ≠ 0) : σ k n ≠ 0 := sigma_eq_zero.not.mpr h
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, isMultiplicative_sigma.map_mul_of_coprime hc,
      padicValNat.mul (nz 0 a (by omega)) (nz 0 b (by omega)),
      padicValNat.mul (nz 1 a (by omega)) (nz 1 b (by omega))]
    refine ⟨by omega, ?_⟩
    intro hbad
    by_cases hca : ∀ p : ℕ, p % 4 = 3 → Even (a.factorization p)
    · have hcb : ¬ (∀ p : ℕ, p % 4 = 3 → Even (b.factorization p)) := by
        intro hh
        apply hbad
        intro p hp
        rw [Nat.factorization_mul (by omega : a ≠ 0) (by omega : b ≠ 0)]
        exact (hca p hp).add (hh p hp)
      have := hbstrong hcb
      omega
    · have := hastrong hca
      omega

private theorem oreClean {d : ℕ} (ho : Odd d) (hd : OMA.S_oeis_a370789.IsOre d) :
    ∀ p : ℕ, p % 4 = 3 → Even (d.factorization p) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdiv : σ 1 d ∣ d * σ 0 d := (ore_iff d).mp hd |>.2
  have ht : σ 0 d ≠ 0 := sigma_eq_zero.not.mpr (ne_of_gt hd.1)
  have hineq := vDvd hdiv (mul_ne_zero (ne_of_gt hd.1) ht)
  rw [padicValNat.mul (ne_of_gt hd.1) ht, padicValNat.eq_zero_of_not_dvd (notTwoDvd ho),
    zero_add] at hineq
  exact not_not.mp (fun hn => (not_lt_of_ge hineq) ((valBounds d ho).2 hn))

private theorem euler_val_trichotomy (m : ℕ) (hm : Odd m) :
    (padicValNat 2 (σ 1 m) = 0 ∧ IsSquare m) ∨
    (padicValNat 2 (σ 1 m) = 1 ∧
      ∃ q e r : ℕ, q.Prime ∧ q % 4 = 1 ∧ e % 4 = 1 ∧ Odd r ∧ ¬ q ∣ r ∧ m = q ^ e * r ^ 2) ∨
    2 ≤ padicValNat 2 (σ 1 m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hm
  | one =>
    left
    refine ⟨?_, ⟨1, by ring⟩⟩
    simp
  | prime_pow p k hp hk =>
    have hop : Odd p := (Nat.odd_pow_iff hk.ne').mp hm
    by_cases hke : Even k
    · left
      obtain ⟨j, rfl⟩ := hke
      refine ⟨?_, ⟨p ^ j, by ring⟩⟩
      apply padicValNat.eq_zero_of_not_dvd
      apply notTwoDvd
      rw [sigma_one_apply_prime_pow hp]
      have hsum : ∀ t : ℕ, Odd (∑ i ∈ Finset.range (2 * t + 1), p ^ i) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          have hstep : 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 := by omega
          rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
          obtain ⟨a, ha⟩ := ih
          obtain ⟨b, hb⟩ : Odd (p ^ (2 * t + 1)) := hop.pow
          obtain ⟨c, hc⟩ : Odd (p ^ (2 * t + 1 + 1)) := hop.pow
          exact ⟨a + b + c + 1, by linarith⟩
      have h2j : j + j = 2 * j := by omega
      rw [h2j]
      exact hsum j
    · right
      have hv := prime_two_val_sigma_odd_exp hp hop hke
      have hvp1 : 1 ≤ padicValNat 2 (p + 1) := by
        apply (padicValNat_dvd_iff_le (by omega : p + 1 ≠ 0)).mp
        obtain ⟨z, hz⟩ := hop
        exact ⟨z + 1, by rw [pow_one]; omega⟩
      have hvk1 : 1 ≤ padicValNat 2 (k + 1) := by
        apply (padicValNat_dvd_iff_le (by omega : k + 1 ≠ 0)).mp
        obtain ⟨z, hz⟩ := Nat.not_even_iff_odd.mp hke
        exact ⟨z + 1, by rw [pow_one]; omega⟩
      by_cases h1 : padicValNat 2 (p + 1) = 1 ∧ padicValNat 2 (k + 1) = 1
      · left
        refine ⟨by omega, p, k, 1, hp, ?_, ?_, by decide, hp.not_dvd_one, by simp⟩
        · have hnot4 : ¬ 4 ∣ p + 1 := by
            intro h4
            have h2 : 2 ≤ padicValNat 2 (p + 1) :=
              (padicValNat_dvd_iff_le (by omega : p + 1 ≠ 0)).mp (by simpa using h4)
            omega
          obtain ⟨z, hz⟩ := hop
          omega
        · have hnot4 : ¬ 4 ∣ k + 1 := by
            intro h4
            have h2 : 2 ≤ padicValNat 2 (k + 1) :=
              (padicValNat_dvd_iff_le (by omega : k + 1 ≠ 0)).mp (by simpa using h4)
            omega
          obtain ⟨z, hz⟩ := Nat.not_even_iff_odd.mp hke
          omega
      · right
        omega
  | coprime a b ha hb hc iha ihb =>
    obtain ⟨hoa, hob⟩ := Nat.odd_mul.mp hm
    have nza : σ 1 a ≠ 0 := sigma_eq_zero.not.mpr (by omega)
    have nzb : σ 1 b ≠ 0 := sigma_eq_zero.not.mpr (by omega)
    have hmul : padicValNat 2 (σ 1 (a * b)) = padicValNat 2 (σ 1 a) + padicValNat 2 (σ 1 b) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hc, padicValNat.mul nza nzb]
    rcases iha hoa with ⟨va0, ⟨ra, rfl⟩⟩ | ⟨va1, q, e, ra, hq, hq4, he4, hra, hqra, rfl⟩ | va2
    · rcases ihb hob with ⟨vb0, ⟨rb, rfl⟩⟩ | ⟨vb1, q, e, rb, hq, hq4, he4, hrb, hqrb, rfl⟩ | vb2
      · left
        exact ⟨by omega, ⟨ra * rb, by ring⟩⟩
      · right; left
        have hqra : ¬ q ∣ ra := by
          intro hqr
          have hqa : q ∣ ra * ra := dvd_mul_of_dvd_left hqr ra
          have hqb : q ∣ q ^ e * rb ^ 2 :=
            dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
          have hqg : q ∣ Nat.gcd (ra * ra) (q ^ e * rb ^ 2) := Nat.dvd_gcd hqa hqb
          rw [hc] at hqg
          exact hq.one_lt.ne' (Nat.dvd_one.mp hqg)
        have hrodd : Odd (ra * rb) := ((Nat.odd_mul.mp hoa).1).mul hrb
        have hqnot : ¬ q ∣ ra * rb := by
          intro hdvd
          exact (hq.dvd_mul.mp hdvd).elim hqra hqrb
        exact ⟨by omega, q, e, ra * rb, hq, hq4, he4, hrodd, hqnot, by ring⟩
      · right; right; omega
    · rcases ihb hob with ⟨vb0, ⟨rb, rfl⟩⟩ | ⟨vb1, _⟩ | vb2
      · right; left
        have hqrb : ¬ q ∣ rb := by
          intro hqr
          have hqa : q ∣ q ^ e * ra ^ 2 :=
            dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
          have hqb : q ∣ rb * rb := dvd_mul_of_dvd_left hqr rb
          have hqg : q ∣ Nat.gcd (q ^ e * ra ^ 2) (rb * rb) := Nat.dvd_gcd hqa hqb
          rw [hc] at hqg
          exact hq.one_lt.ne' (Nat.dvd_one.mp hqg)
        have hrodd : Odd (ra * rb) := hra.mul ((Nat.odd_mul.mp hob).1)
        have hqnot : ¬ q ∣ ra * rb := by
          intro hdvd
          exact (hq.dvd_mul.mp hdvd).elim hqra hqrb
        exact ⟨by omega, q, e, ra * rb, hq, hq4, he4, hrodd, hqnot, by ring⟩
      · right; right; omega
      · right; right; omega
    · right; right; omega

private theorem odd_perfect_euler_form {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    ∃ q e m : ℕ, q.Prime ∧ q % 4 = 1 ∧ e % 4 = 1 ∧ Odd m ∧ ¬ q ∣ m ∧ n = q ^ e * m ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsig : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp
  have hv : padicValNat 2 (σ 1 n) = 1 := by
    rw [hsig, padicValNat.mul (by decide : (2 : ℕ) ≠ 0) (ne_of_gt hp.2),
      padicValNat.self (by decide : 1 < 2), padicValNat.eq_zero_of_not_dvd (notTwoDvd ho)]
  rcases euler_val_trichotomy n ho with ⟨h0, _⟩ | ⟨_, hform⟩ | h2
  · omega
  · exact hform
  · omega

/-! Exclusion of small two-prime odd Ore numbers -/

private theorem square_pair_not_ore {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hop : Odd p) (hoq : Odd q) :
    ¬ OMA.S_oeis_a370789.IsOre (p ^ 2 * q ^ 2) := by
  intro hore
  have hcop := ((hp.coprime_iff_not_dvd.mpr
    (fun hd => (ne_of_lt hpq) ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one))).pow_left
      2).pow_right 2
  rw [ore_iff] at hore
  obtain ⟨_, hdiv⟩ := hore
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hq,
      sigma_one_sq p hp, sigma_one_sq q hq] at hdiv
  let P := p ^ 2 + p + 1
  let Q := q ^ 2 + q + 1
  obtain ⟨k, hk⟩ := hdiv
  change p ^ 2 * q ^ 2 * 9 = P * Q * k at hk
  have hkodd : Odd k := by
    have hh : Odd (p ^ 2 * q ^ 2 * 9) := ((hop.pow).mul (hoq.pow)).mul (by decide)
    rw [hk, Nat.odd_mul] at hh
    exact hh.2
  have hq5 : 5 ≤ q := by
    have a := Nat.odd_iff.mp hop
    have b := Nat.odd_iff.mp hoq
    omega
  have hP : p ^ 2 < P := by dsimp [P]; omega
  have hQ : q ^ 2 < Q := by dsimp [Q]; omega
  have hstrict : p ^ 2 * q ^ 2 < P * Q :=
    lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hP (by positivity))
      (Nat.mul_le_mul_left P hQ.le)
  have hk9 : k < 9 := by
    by_contra h
    have h1 := Nat.mul_le_mul_left (P * Q) (show 9 ≤ k by omega)
    have h2 := Nat.mul_lt_mul_of_pos_right hstrict (show 0 < 9 by decide)
    omega
  have hPbound : 9 * P ≤ 13 * p ^ 2 := by
    have h1 := Nat.mul_le_mul_right p hp3
    have h2 : 9 ≤ p * p := le_trans (by omega : 9 ≤ 3 * p) h1
    dsimp [P]
    nlinarith only [h1, h2]
  have hQbound : 25 * Q ≤ 31 * q ^ 2 := by
    have h1 := Nat.mul_le_mul_right q hq5
    have h2 : 25 ≤ q * q := le_trans (by omega : 25 ≤ 5 * q) h1
    dsimp [Q]
    nlinarith only [h1, h2]
  have hPQbound : 225 * (P * Q) ≤ 403 * (p ^ 2 * q ^ 2) := by
    calc
      _ = (9 * P) * (25 * Q) := by ring
      _ ≤ (13 * p ^ 2) * (31 * q ^ 2) := Nat.mul_le_mul hPbound hQbound
      _ = _ := by ring
  have hk5 : 5 < k := by
    by_contra h
    have h1 := Nat.mul_le_mul_left (P * Q) (show k ≤ 5 by omega)
    omega
  have hk7 : k = 7 := by
    have := Nat.odd_iff.mp hkodd
    omega
  rw [hk7] at hk
  by_cases h3 : p = 3
  · subst p
    have h1 := Nat.mul_lt_mul_of_pos_left hQ (show 0 < 91 by decide)
    dsimp [P] at hk
    nlinarith only [hk, h1]
  by_cases h5 : p = 5
  · subst p
    have h31 : 31 ∣ 225 * q ^ 2 := by
      refine ⟨7 * Q, ?_⟩
      dsimp [P] at hk
      nlinarith only [hk]
    have h31p : Nat.Prime 31 := by decide
    have h31q : 31 ∣ q := by
      have h2 := (h31p.dvd_mul.mp h31).resolve_left (by decide : ¬ 31 ∣ 225)
      rw [pow_two] at h2
      simpa using h31p.dvd_mul.mp h2
    have heq : q = 31 :=
      ((Nat.dvd_prime hq).mp h31q |>.resolve_left (by decide : (31 : ℕ) ≠ 1)).symm
    subst q
    norm_num [P, Q] at hk
  have hp7 : 7 ≤ p := by
    have := Nat.odd_iff.mp hop
    omega
  have hq11 : 11 ≤ q := by
    have hs : q ≠ 9 := fun he => (by decide : ¬ (9 : ℕ).Prime) (he ▸ hq)
    have a := Nat.odd_iff.mp hop
    have b := Nat.odd_iff.mp hoq
    omega
  have hP' : 49 * P ≤ 57 * p ^ 2 := by
    have h1 := Nat.mul_le_mul_right p hp7
    have h2 : 49 ≤ p * p := le_trans (by omega : 49 ≤ 7 * p) h1
    dsimp [P]
    nlinarith only [h1, h2]
  have hQ' : 121 * Q ≤ 133 * q ^ 2 := by
    have h1 := Nat.mul_le_mul_right q hq11
    have h2 : 121 ≤ q * q := le_trans (by omega : 121 ≤ 11 * q) h1
    dsimp [Q]
    nlinarith only [h1, h2]
  have hj : 5929 * (P * Q) ≤ 7581 * (p ^ 2 * q ^ 2) := by
    calc
      _ = (49 * P) * (121 * Q) := by ring
      _ ≤ (57 * p ^ 2) * (133 * q ^ 2) := Nat.mul_le_mul hP' hQ'
      _ = _ := by ring
  omega

private theorem pq_not_ore {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hop : Odd p) (hoq : Odd q) :
    ¬ OMA.S_oeis_a370789.IsOre (p * q) := by
  intro hore
  have hcop : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr (fun hd =>
      (ne_of_lt hpq) ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one))
  rw [ore_iff] at hore
  obtain ⟨_, hdiv⟩ := hore
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime p hp, sigma_one_prime q hq,
      sigma_zero_prime p hp, sigma_zero_prime q hq] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  change p * q * 4 = (p + 1) * (q + 1) * k at hk
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hop; omega
  have hq5 : 5 ≤ q := by have := Nat.odd_iff.mp hop; have := Nat.odd_iff.mp hoq; omega
  have hk4 : k < 4 := by
    by_contra h
    have h1 : p * q < (p + 1) * (q + 1) := by nlinarith
    have h2 : (p + 1) * (q + 1) * 4 ≤ (p + 1) * (q + 1) * k :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hlow : 15 * ((p + 1) * (q + 1)) ≤ 24 * (p * q) := by
    have h1 : 3 * (p + 1) ≤ 4 * p := by omega
    have h2 : 5 * (q + 1) ≤ 6 * q := by omega
    calc
      15 * ((p + 1) * (q + 1)) = (3 * (p + 1)) * (5 * (q + 1)) := by ring
      _ ≤ (4 * p) * (6 * q) := Nat.mul_le_mul h1 h2
      _ = 24 * (p * q) := by ring
  have hk3 : k = 3 := by
    have hpos : 0 < (p + 1) * (q + 1) := by positivity
    have h15 : 15 * ((p + 1) * (q + 1)) ≤ 6 * k * ((p + 1) * (q + 1)) := by
      linarith
    have : 15 ≤ 6 * k := Nat.le_of_mul_le_mul_right h15 hpos
    omega
  rw [hk3] at hk
  have heq : p * q = 3 * p + 3 * q + 3 := by nlinarith
  have hp_lt : p < 7 := by nlinarith
  have hp_cases : p = 3 ∨ p = 5 := by
    have := Nat.odd_iff.mp hop
    omega
  rcases hp_cases with rfl | rfl
  · omega
  · have hq9 : q = 9 := by omega
    subst q
    exact (by decide : ¬ (9 : ℕ).Prime) hq

private theorem p_qsq_not_ore {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hop : Odd p) (hoq : Odd q)
    (hp1 : p % 4 = 1) :
    ¬ OMA.S_oeis_a370789.IsOre (p * q ^ 2) := by
  intro hore
  have hcop : Nat.Coprime p (q ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr (fun hd =>
      hne ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one))).pow_right 2
  rw [ore_iff] at hore
  obtain ⟨_, hdiv⟩ := hore
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime p hp, sigma_one_sq q hq,
      sigma_zero_prime p hp, sigma_zero_apply_prime_pow hq] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  change p * q ^ 2 * 6 = (p + 1) * (q ^ 2 + q + 1) * k at hk
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hoq; omega
  have hstrict : p * q ^ 2 < (p + 1) * (q ^ 2 + q + 1) := by nlinarith
  have hk6 : k < 6 := by
    by_contra h
    have h1 : (p + 1) * (q ^ 2 + q + 1) * 6 ≤ (p + 1) * (q ^ 2 + q + 1) * k :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hqodd : Odd (q ^ 2 + q + 1) := by
    obtain ⟨z, hz⟩ := hoq
    exact ⟨2 * z ^ 2 + 3 * z + 1, by subst q; ring⟩
  have hkodd : Odd k := by
    by_contra hke
    have h2k : 2 ∣ k := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hke)
    have h2p : 2 ∣ p + 1 := by omega
    have h4 : 4 ∣ (p + 1) * (q ^ 2 + q + 1) * k := by
      have : 4 ∣ (p + 1) * k := by
        obtain ⟨a, ha⟩ := h2p
        obtain ⟨b, hb⟩ := h2k
        exact ⟨a * b, by rw [ha, hb]; ring⟩
      obtain ⟨c, hc⟩ := this
      exact ⟨c * (q ^ 2 + q + 1), by rw [show (p + 1) * (q ^ 2 + q + 1) * k =
        (p + 1) * k * (q ^ 2 + q + 1) by ring, hc]; ring⟩
    rw [← hk] at h4
    have hodd_pq : Odd (p * q ^ 2) := hop.mul hoq.pow
    obtain ⟨z, hz⟩ := hodd_pq
    omega
  have hlow : 45 * ((p + 1) * (q ^ 2 + q + 1)) ≤ 78 * (p * q ^ 2) := by
    have h1 : 5 * (p + 1) ≤ 6 * p := by omega
    have h2 : 9 * (q ^ 2 + q + 1) ≤ 13 * q ^ 2 := by
      have h3 := Nat.mul_le_mul_right q hq3
      have h4 : 9 ≤ q * q := le_trans (by omega : 9 ≤ 3 * q) h3
      nlinarith only [h3, h4]
    calc
      45 * ((p + 1) * (q ^ 2 + q + 1)) = (5 * (p + 1)) * (9 * (q ^ 2 + q + 1)) := by ring
      _ ≤ (6 * p) * (13 * q ^ 2) := Nat.mul_le_mul h1 h2
      _ = 78 * (p * q ^ 2) := by ring
  have hk5 : k = 5 := by
    have hpos : 0 < (p + 1) * (q ^ 2 + q + 1) := by positivity
    have h45 : 45 * ((p + 1) * (q ^ 2 + q + 1)) ≤ 13 * k * ((p + 1) * (q ^ 2 + q + 1)) := by
      linarith
    have hge : 45 ≤ 13 * k := Nat.le_of_mul_le_mul_right h45 hpos
    have := Nat.odd_iff.mp hkodd
    omega
  rw [hk5] at hk
  have hq7 : 7 ≤ q := by
    have h5 : 5 * p * (q ^ 2 + q + 1) < 6 * p * q ^ 2 := by nlinarith
    have hqgt : 5 * (q ^ 2 + q + 1) < 6 * q ^ 2 := by
      have : p * (5 * (q ^ 2 + q + 1)) < p * (6 * q ^ 2) := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    by_contra hlt
    have hle : q ≤ 6 := by omega
    have hodd : q % 2 = 1 := Nat.odd_iff.mp hoq
    have hcases : q = 3 ∨ q = 5 := by omega
    rcases hcases with rfl | rfl <;> norm_num at hqgt
  have hdvd_all : q ^ 2 ∣ 5 * (p + 1) * (q ^ 2 + q + 1) :=
    ⟨p * 6, by linarith⟩
  have hcop5 : Nat.Coprime (q ^ 2) 5 := by
    apply Nat.Coprime.pow_left
    rw [hq.coprime_iff_not_dvd]
    intro h5
    have := Nat.le_of_dvd (by decide : 0 < 5) h5
    omega
  have hcopQ : Nat.Coprime (q ^ 2) (q ^ 2 + q + 1) := by
    apply Nat.Coprime.pow_left
    rw [hq.coprime_iff_not_dvd]
    intro hq1
    have hqd : q ∣ q ^ 2 + q := by
      exact dvd_add (dvd_pow_self q (by decide)) (dvd_refl q)
    have h1 : q ∣ 1 := (Nat.dvd_add_right hqd).mp (by rwa [add_assoc] at hq1)
    exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
  have hq2p : q ^ 2 ∣ p + 1 := by
    have h1 : q ^ 2 ∣ 5 * (p + 1) :=
      (hcopQ.dvd_of_dvd_mul_right hdvd_all)
    exact hcop5.dvd_of_dvd_mul_left h1
  obtain ⟨c, hc⟩ := hq2p
  have hc' : p + 1 = c * q ^ 2 := by linarith [hc]
  have hc1 : 1 ≤ c := by
    rcases c with _ | c
    · simp at hc'
    · omega
  have hcq2 : 1 ≤ c * q ^ 2 := by nlinarith
  have hp_eq : p = c * q ^ 2 - 1 := by omega
  have hcancel : 6 * p = 5 * c * (q ^ 2 + q + 1) := by
    have hlhs : p * q ^ 2 * 6 = q ^ 2 * (6 * p) := by ring
    have hrhs : (p + 1) * (q ^ 2 + q + 1) * 5 = q ^ 2 * (5 * c * (q ^ 2 + q + 1)) := by
      rw [hc']; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < q ^ 2) (hlhs.symm.trans (hk.trans hrhs))
  nlinarith

/-- No nontrivial square divisor of an odd perfect number (in Euler form) that is not a prime
power, has even exponents at all primes ≡ 3 (mod 4), and is not of the form `p^2 * q^2` is Ore. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → n.Perfect →
    (∃ q e m : ℕ, q.Prime ∧ q % 4 = 1 ∧ e % 4 = 1 ∧ Odd m ∧ ¬ q ∣ m ∧ n = q ^ e * m ^ 2) →
    ∀ d ∈ n.divisors, 1 < d → d < n →
      ¬ IsPrimePow d →
      IsSquare d →
      (∀ p : ℕ, p % 4 = 3 → Even (d.factorization p)) →
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ d = p ^ 2 * q ^ 2) →
      ¬ OMA.S_oeis_a370789.IsOre d

/-- No nontrivial non-square divisor of an odd perfect number (in Euler form) that is not a prime
power, has even exponents at all primes ≡ 3 (mod 4), and is not of the form `p * q` or `p * q^2`
is Ore. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → n.Perfect →
    (∃ q e m : ℕ, q.Prime ∧ q % 4 = 1 ∧ e % 4 = 1 ∧ Odd m ∧ ¬ q ∣ m ∧ n = q ^ e * m ^ 2) →
    ∀ d ∈ n.divisors, 1 < d → d < n →
      ¬ IsPrimePow d →
      ¬ IsSquare d →
      (∀ p : ℕ, p % 4 = 3 → Even (d.factorization p)) →
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ d = p * q) →
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ d = p * q ^ 2) →
      ¬ OMA.S_oeis_a370789.IsOre d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370789.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, pr, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect he hn
    exact even_case k pr
  · have hpos : 0 < n := hn.2
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp [Nat.Perfect] at hn
    have heuler := odd_perfect_euler_form ho hn
    refine ⟨by omega, ore_of_perfect n hn (two_dvd_card_of_odd_perfect n ho hn), ?_⟩
    intro d hd hd1 hdn hore
    have hdodd : Odd d := ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    have hclean := oreClean hdodd hore
    by_cases hpp : IsPrimePow d
    · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff d).1 hpp
      obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
      exact pp_not_ore p b hp hore
    · by_cases hsq : IsSquare d
      · by_cases hpair : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ d = p ^ 2 * q ^ 2
        · obtain ⟨p, q, hp', hq', hpq, rfl⟩ := hpair
          have hop : Odd p := hdodd.of_dvd_nat
            (dvd_trans (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) (dvd_mul_right _ _))
          have hoq : Odd q := hdodd.of_dvd_nat
            (dvd_trans (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)) (dvd_mul_left _ _))
          have hp3 : 3 ≤ p := by have := hp'.two_le; have := Nat.odd_iff.mp hop; omega
          exact square_pair_not_ore hp' hq' hp3 hpq hop hoq hore
        · exact h1 n ho hn heuler d hd hd1 hdn hpp hsq hclean hpair hore
      · by_cases hpq : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ d = p * q
        · obtain ⟨p, q, hp', hq', hlt, rfl⟩ := hpq
          have hop : Odd p := hdodd.of_dvd_nat (dvd_mul_right _ _)
          have hoq : Odd q := hdodd.of_dvd_nat (dvd_mul_left _ _)
          exact pq_not_ore hp' hq' hlt hop hoq hore
        · by_cases hpq2 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ d = p * q ^ 2
          · obtain ⟨p, q, hp', hq', hne, rfl⟩ := hpq2
            have hop : Odd p := hdodd.of_dvd_nat (dvd_mul_right _ _)
            have hoq : Odd q := hdodd.of_dvd_nat
              (dvd_trans (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)) (dvd_mul_left _ _))
            have hp1 : p % 4 = 1 := by
              have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
                have := Nat.odd_iff.mp hop
                omega
              rcases hmod with h1m | h3m
              · exact h1m
              · exfalso
                have hev := hclean p h3m
                have hcop : Nat.Coprime p (q ^ 2) :=
                  (hp'.coprime_iff_not_dvd.mpr (fun hdvd =>
                    hne ((Nat.dvd_prime hq').mp hdvd |>.resolve_left hp'.ne_one))).pow_right 2
                have hfac : (p * q ^ 2).factorization p = 1 := by
                  rw [Nat.factorization_mul hp'.ne_zero (pow_ne_zero 2 hq'.ne_zero),
                    Finsupp.add_apply, hp'.factorization_self,
                    hq'.factorization_pow, Finsupp.single_eq_of_ne hne]
                  simp
                rw [hfac] at hev
                norm_num at hev
            exact p_qsq_not_ore hp' hq' hne hop hoq hp1 hore
          · exact h2 n ho hn heuler d hd hd1 hdn hpp hsq hclean hpq hpq2 hore

end OMA.R_oeis_a370789_R2
