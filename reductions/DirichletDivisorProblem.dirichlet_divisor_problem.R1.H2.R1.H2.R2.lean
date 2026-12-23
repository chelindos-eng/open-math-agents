import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1
import Mathlib

/-!
Reduce the full discrete moment bound `H2` (for all `k ≥ 1`) to:
- `H1`: a discrete mean-square (`L²`) bound with growth `N^(9/4)` (the true mean square is `O(N²)`).
- `H2`: the higher discrete moments `k ≥ 3`.

Inside `main`, the `k = 1` case follows immediately from `H1`, and the `k = 2` case
is proved by `L²`–`L^∞` interpolation: combining the divisor bound `d(n) ≤ C · n^(1/16)`
with a mean-value-theorem telescoping bound for `∑ n^(-11/16)` gives the pointwise bound
`|S_N(y)| ≤ (16/5) · C · N^(5/16)`, whence
`∑ |S_N(y_j)|⁴ ≤ ((16/5) · C)² · N^(5/8) · N^(9/4) = ((16/5) · C)² · N^(23/8) ≤ N³`
for all sufficiently large `N`.
-/

namespace OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1_H2_R2

open Finset Filter Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f08375248bc516d48ac65ab0622820cb107592b1/proofs/DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1.H1.lean#L318-L401 (via LTS Wiki)
private lemma card_divisors_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let A : ℝ := 1 + 2 / (δ * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    have : 0 < 2 / (δ * Real.log 2) := by positivity
    linarith
  let M : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1
  refine ⟨A ^ M, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn0
  have hnprod : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      (Nat.prod_factorization_pow_eq_self hn0).symm
    conv_lhs => rw [hfac]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hfactor : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ δ) ^ (n.factorization p) ≤
        if p < M then A else 1 := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set k := n.factorization p
    split_ifs with hlt
    · have hpow1 : (2 : ℝ) ^ (δ * k) ≤ ((p : ℝ) ^ δ) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      have hexp : 1 + (k : ℝ) * (δ * Real.log 2) ≤ (2 : ℝ) ^ (δ * k) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := Real.add_one_le_exp (Real.log 2 * (δ * k))
        linarith
      have hden_pos : 0 < ((p : ℝ) ^ δ) ^ k := by positivity
      rw [div_le_iff₀ hden_pos]
      have hlin : ((k + 1 : ℕ) : ℝ) ≤ A * (1 + (k : ℝ) * (δ * Real.log 2)) := by
        push_cast
        dsimp only [A]
        have hmul : (2 / (δ * Real.log 2)) * ((k : ℝ) * (δ * Real.log 2)) = 2 * (k : ℝ) := by
          field_simp [hδ.ne', hlog2.ne']
        have h1 : 0 ≤ 2 / (δ * Real.log 2) := by positivity
        have h2 : 0 ≤ (k : ℝ) * (δ * Real.log 2) := by positivity
        nlinarith
      calc ((k + 1 : ℕ) : ℝ)
          ≤ A * (1 + (k : ℝ) * (δ * Real.log 2)) := hlin
        _ ≤ A * (2 : ℝ) ^ (δ * k) := by gcongr
        _ ≤ A * ((p : ℝ) ^ δ) ^ k := by gcongr
    · push Not at hlt
      have h2le : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have hceil : (2 : ℝ) ^ (1 / δ) ≤ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
        have hMp : (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (show ⌈(2 : ℝ) ^ (1 / δ)⌉₊ ≤ p by omega)
        linarith
      have hbase : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have := Real.rpow_le_rpow (by positivity) h2le hδ.le
        rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at this
      have hpow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
      have hden_pos : 0 < ((p : ℝ) ^ δ) ^ k := by positivity
      rw [div_le_one hden_pos]
      exact hpow.trans (pow_le_pow_left₀ (by norm_num) hbase k)
  have hprod_le :
      (n.divisors.card : ℝ) / (n : ℝ) ^ δ ≤
        ∏ p ∈ n.primeFactors, (if p < M then A else 1) := by
    rw [hcard, hnprod, ← Finset.prod_div_distrib]
    exact Finset.prod_le_prod (fun p _ => by positivity) hfactor
  have hprod_bound : ∏ p ∈ n.primeFactors, (if p < M then A else 1) ≤ A ^ M := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hsub : (n.primeFactors.filter (· < M)) ⊆ Finset.range M := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact hp.2
    have hcard_le : (n.primeFactors.filter (· < M)).card ≤ M := by
      simpa using Finset.card_le_card hsub
    exact pow_le_pow_right₀ hA1 hcard_le
  have hnpos : 0 < (n : ℝ) ^ δ := by positivity
  rw [← div_le_iff₀ hnpos]
  exact hprod_le.trans hprod_bound

private lemma step_rpow_neg_eleven_sixteenths {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-(11 : ℝ) / 16) ≤
      ((16 : ℝ) / 5) * (((m + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 16) - (m : ℝ) ^ ((5 : ℝ) / 16)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  let f : ℝ → ℝ := fun t => ((16 : ℝ) / 5) * t ^ ((5 : ℝ) / 16)
  have hcont : ContinuousOn f (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hmpos ht.1
    exact ((Real.continuousAt_rpow_const t ((5 : ℝ) / 16) (Or.inl htpos.ne')).const_mul
      ((16 : ℝ) / 5)).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt f (t ^ (-(11 : ℝ) / 16)) t := by
    intro t ht
    have htpos : 0 < t := lt_trans hmpos ht.1
    have hd := (Real.hasDerivAt_rpow_const (Or.inl htpos.ne') (p := (5 : ℝ) / 16)).const_mul
      ((16 : ℝ) / 5)
    refine hd.congr_deriv ?_
    rw [show (5 : ℝ) / 16 - 1 = -(11 : ℝ) / 16 by norm_num]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (-(11 : ℝ) / 16)) hm1 hcont hderiv
  have hcpos : 0 < c := lt_trans hmpos hc.1
  have hdiff : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
  rw [hdiff, div_one] at hslope
  have hmono : ((m + 1 : ℕ) : ℝ) ^ (-(11 : ℝ) / 16) ≤ c ^ (-(11 : ℝ) / 16) :=
    Real.rpow_le_rpow_of_nonpos hcpos hc.2.le (by norm_num)
  dsimp only [f] at hslope
  linarith

private lemma sum_rpow_neg_eleven_sixteenths_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-(11 : ℝ) / 16) ≤ ((16 : ℝ) / 5) * (N : ℝ) ^ ((5 : ℝ) / 16) := by
  induction N with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp only [Icc_self, sum_singleton, Nat.cast_one, one_rpow]
      norm_num
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      rw [hsplit, sum_insert (by simp)]
      have hstep := step_rpow_neg_eleven_sixteenths hm1
      linarith

private lemma abs_voronoi_sin_le {C : ℝ} (hC : 0 < C)
    (hdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 16))
    (N : ℕ) (y : ℝ) :
    |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
      sin (4 * π * √(n : ℝ) * y)| ≤
      ((16 : ℝ) / 5) * C * (N : ℝ) ^ ((5 : ℝ) / 16) := by
  calc |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
          sin (4 * π * √(n : ℝ) * y)|
      ≤ ∑ n ∈ Icc 1 N, |((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
          sin (4 * π * √(n : ℝ) * y)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N, C * (n : ℝ) ^ (-(11 : ℝ) / 16) := by
        refine sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
        have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
        have hcoef_nonneg : 0 ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4) := by positivity
        rw [abs_mul, abs_of_nonneg hcoef_nonneg]
        refine (mul_le_of_le_one_right hcoef_nonneg (abs_sin_le_one _)).trans ?_
        calc (n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)
            ≤ (C * (n : ℝ) ^ ((1 : ℝ) / 16)) / (n : ℝ) ^ ((3 : ℝ) / 4) := by
              gcongr; exact hdiv n hn1
          _ = C * ((n : ℝ) ^ ((1 : ℝ) / 16) / (n : ℝ) ^ ((3 : ℝ) / 4)) := mul_div_assoc _ _ _
          _ = C * (n : ℝ) ^ (-(11 : ℝ) / 16) := by
              rw [← Real.rpow_sub hnpos]
              norm_num
    _ = C * ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-(11 : ℝ) / 16) := by rw [← mul_sum]
    _ ≤ C * (((16 : ℝ) / 5) * (N : ℝ) ^ ((5 : ℝ) / 16)) := by
        gcongr; exact sum_rpow_neg_eleven_sixteenths_le N
    _ = ((16 : ℝ) / 5) * C * (N : ℝ) ^ ((5 : ℝ) / 16) := by ring

private lemma const_mul_rpow_eventually_le (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K * (N : ℝ) ^ ((23 : ℝ) / 8) ≤ (N : ℝ) ^ 3 := by
  let B : ℕ := max 1 ⌈(max K 0) ^ (8 : ℕ)⌉₊
  filter_upwards [eventually_ge_atTop B] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := (le_max_left _ _).trans hN
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hKpow : (max K 0) ^ (8 : ℕ) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hKle : K ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
    calc K ≤ max K 0 := le_max_left _ _
      _ = ((max K 0) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_max_right _ _)]
          norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hKpow (by norm_num)
  calc K * (N : ℝ) ^ ((23 : ℝ) / 8)
      ≤ (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((23 : ℝ) / 8) := by
        gcongr
    _ = (N : ℝ) ^ ((1 : ℝ) / 8 + (23 : ℝ) / 8) := (Real.rpow_add hNpos _ _).symm
    _ = (N : ℝ) ^ (3 : ℝ) := by norm_num
    _ = (N : ℝ) ^ 3 := by norm_cast

def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    (∑ j ∈ range (N^2),
      |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
        sin (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ 2) ≤ (N : ℝ) ^ ((9 : ℝ) / 4)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    (∑ j ∈ range (N^2),
      |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
        sin (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ (2*k)) ≤ (N : ℝ)^3

theorem main : H1 → H2 → OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    filter_upwards [h1, eventually_ge_atTop 1] with N hN hN1
    have h1le : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    calc (∑ j ∈ range (N^2),
            |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
              sin (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ (2 * 1))
        = (∑ j ∈ range (N^2),
            |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
              sin (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ 2) := by
            simp only [mul_one]
      _ ≤ (N : ℝ) ^ ((9 : ℝ) / 4) := hN
      _ ≤ (N : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1le (by norm_num)
      _ = (N : ℝ) ^ 3 := by norm_cast
  · by_cases hk2 : k = 2
    · subst hk2
      obtain ⟨C, hCpos, hdiv⟩ := card_divisors_le_rpow (δ := (1 : ℝ) / 16) (by norm_num)
      let K : ℝ := (((16 : ℝ) / 5) * C) ^ 2
      filter_upwards [h1, const_mul_rpow_eventually_le K, eventually_ge_atTop 1] with N hN hKN hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      let M : ℝ := ((16 : ℝ) / 5) * C * (N : ℝ) ^ ((5 : ℝ) / 16)
      have hMsq : M ^ 2 = K * (N : ℝ) ^ ((5 : ℝ) / 8) := by
        dsimp only [M, K]
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((5 : ℝ) / 16)) 2,
          ← Real.rpow_mul hNpos.le]
        norm_num
      have hpoint : ∀ j ∈ range (N^2),
          |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
            sin (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ (2 * 2) ≤
          M ^ 2 *
          |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
            sin (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ 2 := by
        intro j _
        set s := |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
          sin (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))|
        have hs : s ≤ M := abs_voronoi_sin_le hCpos hdiv N _
        have hsq : s ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
        calc s ^ (2 * 2) = s ^ 2 * s ^ 2 := by rw [show 2 * 2 = 2 + 2 by rfl, pow_add]
          _ ≤ M ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg s)
      calc (∑ j ∈ range (N^2),
              |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
                sin (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ (2 * 2))
          ≤ ∑ j ∈ range (N^2), M ^ 2 *
              |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
                sin (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ 2 := sum_le_sum hpoint
        _ = M ^ 2 * ∑ j ∈ range (N^2),
              |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
                sin (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ 2 := by rw [← mul_sum]
        _ ≤ M ^ 2 * (N : ℝ) ^ ((9 : ℝ) / 4) := mul_le_mul_of_nonneg_left hN (sq_nonneg M)
        _ = K * ((N : ℝ) ^ ((5 : ℝ) / 8) * (N : ℝ) ^ ((9 : ℝ) / 4)) := by rw [hMsq]; ring
        _ = K * (N : ℝ) ^ ((23 : ℝ) / 8) := by
            rw [← Real.rpow_add hNpos]; norm_num
        _ ≤ (N : ℝ) ^ 3 := hKN
    · exact h2 k (by omega)

end OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1_H2_R2
