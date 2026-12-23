import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R2
import Mathlib

-- Reduction Gilbreath.gilbreath_conjecture.R1.H2.R2.H1.R1 of step Gilbreath.gilbreath_conjecture.R1.H2.R2.H1
-- Credit: @chelindos-eng

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H1_R1

/-
We reduce the uniform cubic-range prime gap bound
  ∀ m ≥ 1, ∀ 1 ≤ i ≤ (m + 1) * ((m + 1)^2 + 2), p_{i+1} - p_i ≤ 2 * (m^2 + 3)
to two classic explicit theorems in analytic number theory:
  H1: p_{i+1} - p_i ≤ p_i^{21/40} for all i ≥ 30 (p_i ≥ 127), an explicit
      Baker-Harman-Pintz (2001) prime gap bound (written purely in ℕ).
  H2: p_i ≤ (i + 1) * (log (i + 1) + log (log (i + 1))) for all i ≥ 5,
      Rosser-Schoenfeld (1962), Theorem 3 (0-indexed: i = n - 1).

All indices i ≤ 33 (covering m = 1, 2 completely and i < 30 for all m) are
verified directly here. For m ≥ 3 and 30 ≤ i ≤ N - 1 where
N = (m + 1) * ((m + 1)^2 + 2) + 1 ≥ 73, we prove rigorously that
  (N * (log N + log (log N))) ^ 21 ≤ (2 * (m^2 + 3)) ^ 40,
via the elementary estimate log x + log (log x) ≤ (144/25) * (x/73)^(1/4)
and monotonicity of (m^2 + 3)^160 / N^105 for m ≥ 3.
-/

private lemma exp_ge_of_taylor (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

private lemma log_73_le : Real.log 73 ≤ (43 : ℝ) / 10 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h4 : (2.71828 : ℝ) ^ 4 ≤ Real.exp 4 := by
    calc (2.71828 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
      _ = Real.exp (4 * 1) := (Real.exp_nat_mul 1 4).symm
      _ = Real.exp 4 := by norm_num
  have h03 : (1 + (3 / 10 : ℝ) + (3 / 10 : ℝ) ^ 2 / 2 + (3 / 10 : ℝ) ^ 3 / 6) ≤
      Real.exp ((3 : ℝ) / 10) := by
    have := exp_ge_of_taylor ((3 : ℝ) / 10) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hexp : (73 : ℝ) ≤ Real.exp ((43 : ℝ) / 10) := by
    rw [show (43 : ℝ) / 10 = 4 + (3 : ℝ) / 10 by norm_num, Real.exp_add]
    have hmul := mul_le_mul h4 h03 (by norm_num) (Real.exp_nonneg 4)
    linarith [show (73 : ℝ) ≤ (2.71828 : ℝ) ^ 4 *
      (1 + 3 / 10 + (3 / 10) ^ 2 / 2 + (3 / 10) ^ 3 / 6) by norm_num]
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp

private lemma log_43_div_10_le : Real.log ((43 : ℝ) / 10) ≤ (146 : ℝ) / 100 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h046 : (1 + (46 / 100 : ℝ) + (46 / 100 : ℝ) ^ 2 / 2 +
      (46 / 100 : ℝ) ^ 3 / 6 + (46 / 100 : ℝ) ^ 4 / 24) ≤ Real.exp ((46 : ℝ) / 100) := by
    have := exp_ge_of_taylor ((46 : ℝ) / 100) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hexp : (43 : ℝ) / 10 ≤ Real.exp ((146 : ℝ) / 100) := by
    rw [show (146 : ℝ) / 100 = 1 + (46 : ℝ) / 100 by norm_num, Real.exp_add]
    have hmul := mul_le_mul he.le h046 (by norm_num) (Real.exp_nonneg 1)
    linarith [show (43 : ℝ) / 10 ≤ (2.71828 : ℝ) *
      (1 + 46 / 100 + (46 / 100) ^ 2 / 2 + (46 / 100) ^ 3 / 6 + (46 / 100) ^ 4 / 24) by
        norm_num]
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp

private lemma log_add_log_log_le {x : ℝ} (hx : (73 : ℝ) ≤ x) :
    Real.log x + Real.log (Real.log x) ≤ ((144 : ℝ) / 25) * (x / 73) ^ ((1 : ℝ) / 4) := by
  set u : ℝ := (x / 73) ^ ((1 : ℝ) / 4) with hu_def
  have hxpos : 0 < x := by linarith
  have hq : (1 : ℝ) ≤ x / 73 := by linarith
  have hu1 : (1 : ℝ) ≤ u := Real.one_le_rpow hq (by norm_num)
  have hupos : 0 < u := by linarith
  have hlog_eq : Real.log x = Real.log 73 + 4 * Real.log u := by
    have hx_eq : x = 73 * u ^ 4 := by
      rw [hu_def, ← Real.rpow_natCast ((x / 73) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by linarith)]
      norm_num
      ring
    rw [hx_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hupos
  have hlog73 : Real.log 73 ≤ (43 : ℝ) / 10 := log_73_le
  have hlogx_le : Real.log x ≤ ((43 : ℝ) / 10) * u := by
    rw [hlog_eq]
    nlinarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hloglog_le : Real.log (Real.log x) ≤ ((146 : ℝ) / 100) * u := by
    calc Real.log (Real.log x)
        ≤ Real.log (((43 : ℝ) / 10) * u) := Real.log_le_log hlogx_pos hlogx_le
      _ = Real.log ((43 : ℝ) / 10) + Real.log u := Real.log_mul (by norm_num) hupos.ne'
      _ ≤ (146 : ℝ) / 100 + (u - 1) := by linarith [log_43_div_10_le, hlogu]
      _ ≤ ((146 : ℝ) / 100) * u := by nlinarith
  linarith

private lemma poly_ratio_mono {m : ℕ} (hm : 3 ≤ m) :
    (73 : ℝ) ^ 105 * (2 * ((m : ℝ) ^ 2 + 3)) ^ 160 ≥
      (24 : ℝ) ^ 160 * ((m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + 5 * (m : ℝ) + 4) ^ 105 := by
  let f : ℝ → ℝ := fun x =>
    160 * Real.log (2 * (x ^ 2 + 3)) - 105 * Real.log (x ^ 3 + 3 * x ^ 2 + 5 * x + 4)
  have hmono : MonotoneOn f (Set.Ici (3 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 3)
    · apply ContinuousOn.sub
      · apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.log (by fun_prop)
        intro x _; positivity
      · apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.log (by fun_prop)
        intro x hx
        have hx3 : (3 : ℝ) ≤ x := hx
        nlinarith [sq_nonneg x]
    · intro x hx
      rw [interior_Ici] at hx
      have hx3 : (3 : ℝ) < x := hx
      have h1 : HasDerivAt (fun x : ℝ => 2 * (x ^ 2 + 3)) (4 * x) x :=
        (((hasDerivAt_pow 2 x).add_const 3).const_mul 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3 + 3 * x ^ 2 + 5 * x + 4)
          (3 * x ^ 2 + 6 * x + 5) x :=
        ((((hasDerivAt_pow 3 x).add ((hasDerivAt_pow 2 x).const_mul 3)).add
          ((hasDerivAt_id x).const_mul 5)).add_const 4).congr_deriv (by ring)
      have hd1 : DifferentiableAt ℝ (fun x : ℝ => 160 * Real.log (2 * (x ^ 2 + 3))) x :=
        ((h1.log (by positivity)).const_mul 160).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun x : ℝ => 105 * Real.log (x ^ 3 + 3 * x ^ 2 + 5 * x + 4)) x :=
        ((h2.log (by nlinarith [sq_nonneg x])).const_mul 105).differentiableAt
      exact (hd1.sub hd2).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx3 : (3 : ℝ) < x := hx
      have hp1 : 0 < 2 * (x ^ 2 + 3) := by positivity
      have hp2 : 0 < x ^ 3 + 3 * x ^ 2 + 5 * x + 4 := by nlinarith [sq_nonneg x]
      have h1 : HasDerivAt (fun x : ℝ => 2 * (x ^ 2 + 3)) (4 * x) x :=
        (((hasDerivAt_pow 2 x).add_const 3).const_mul 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3 + 3 * x ^ 2 + 5 * x + 4)
          (3 * x ^ 2 + 6 * x + 5) x :=
        ((((hasDerivAt_pow 3 x).add ((hasDerivAt_pow 2 x).const_mul 3)).add
          ((hasDerivAt_id x).const_mul 5)).add_const 4).congr_deriv (by ring)
      have hdf : HasDerivAt f
          (160 * (4 * x / (2 * (x ^ 2 + 3))) -
            105 * ((3 * x ^ 2 + 6 * x + 5) / (x ^ 3 + 3 * x ^ 2 + 5 * x + 4))) x :=
        ((h1.log hp1.ne').const_mul 160).sub ((h2.log hp2.ne').const_mul 105)
      rw [hdf.deriv]
      have hnum : 0 ≤ 320 * x * (x ^ 3 + 3 * x ^ 2 + 5 * x + 4) -
          105 * (x ^ 2 + 3) * (3 * x ^ 2 + 6 * x + 5) := by
        have hpoly : 320 * x * (x ^ 3 + 3 * x ^ 2 + 5 * x + 4) -
            105 * (x ^ 2 + 3) * (3 * x ^ 2 + 6 * x + 5) =
            5 * x ^ 4 + 330 * x ^ 3 + 130 * x ^ 2 - 610 * x - 1575 := by ring
        rw [hpoly]
        nlinarith [sq_nonneg (x - 3)]
      have hden : 0 < (x ^ 2 + 3) * (x ^ 3 + 3 * x ^ 2 + 5 * x + 4) := by positivity
      have heq : 160 * (4 * x / (2 * (x ^ 2 + 3))) -
            105 * ((3 * x ^ 2 + 6 * x + 5) / (x ^ 3 + 3 * x ^ 2 + 5 * x + 4)) =
          (320 * x * (x ^ 3 + 3 * x ^ 2 + 5 * x + 4) -
            105 * (x ^ 2 + 3) * (3 * x ^ 2 + 6 * x + 5)) /
          ((x ^ 2 + 3) * (x ^ 3 + 3 * x ^ 2 + 5 * x + 4)) := by
        field_simp
        ring
      rw [heq]
      exact div_nonneg hnum hden.le
  have hle : f 3 ≤ f m :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by exact_mod_cast hm)) (by exact_mod_cast hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + 5 * (m : ℝ) + 4 := by positivity
  have hlog : Real.log ((24 : ℝ) ^ 160 * ((m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + 5 * (m : ℝ) + 4) ^ 105) ≤
      Real.log ((73 : ℝ) ^ 105 * (2 * ((m : ℝ) ^ 2 + 3)) ^ 160) := by
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    dsimp [f] at hle
    norm_num at hle ⊢
    linarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog

private lemma rosser_le_gap_bound {m : ℕ} (hm : 3 ≤ m) :
    let N : ℝ := ((m + 1) * ((m + 1) ^ 2 + 2) + 1 : ℕ)
    (N * (Real.log N + Real.log (Real.log N))) ^ 21 ≤ (2 * (m ^ 2 + 3) : ℝ) ^ 40 := by
  intro N
  have hN_eq : N = (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + 5 * (m : ℝ) + 4 := by
    dsimp [N]
    push_cast
    ring
  have hm_r : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hN73 : (73 : ℝ) ≤ N := by
    rw [hN_eq]
    nlinarith [sq_nonneg ((m : ℝ) - 3)]
  have hNpos : 0 < N := by linarith
  have hlog_pos : 0 < Real.log N + Real.log (Real.log N) := by
    have h1 : (1 : ℝ) < Real.log N := by
      rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
    have h2 : 0 < Real.log (Real.log N) := Real.log_pos h1
    linarith
  have hstep1 : N * (Real.log N + Real.log (Real.log N)) ≤
      N * (((144 : ℝ) / 25) * (N / 73) ^ ((1 : ℝ) / 4)) :=
    mul_le_mul_of_nonneg_left (log_add_log_log_le hN73) hNpos.le
  have hstep2 : (N * (Real.log N + Real.log (Real.log N))) ^ 84 ≤
      ((144 : ℝ) / 25) ^ 84 * (N ^ 105 / 73 ^ 21) := by
    calc (N * (Real.log N + Real.log (Real.log N))) ^ 84
        ≤ (N * (((144 : ℝ) / 25) * (N / 73) ^ ((1 : ℝ) / 4))) ^ 84 :=
          pow_le_pow_left₀ (by positivity) hstep1 84
      _ = ((144 : ℝ) / 25) ^ 84 * N ^ 84 * ((N / 73) ^ ((1 : ℝ) / 4)) ^ 84 := by
          rw [mul_pow, mul_pow, mul_left_comm, mul_assoc]
      _ = ((144 : ℝ) / 25) ^ 84 * N ^ 84 * (N / 73) ^ 21 := by
          rw [← Real.rpow_natCast ((N / 73) ^ ((1 : ℝ) / 4)) 84,
              ← Real.rpow_mul (by positivity),
              show (1 : ℝ) / 4 * (84 : ℕ) = (21 : ℕ) by norm_num,
              Real.rpow_natCast]
      _ = ((144 : ℝ) / 25) ^ 84 * (N ^ 105 / 73 ^ 21) := by
          rw [mul_assoc, div_pow N 73 21, ← mul_div_assoc (N ^ 84), ← pow_add]
  have hconst : ((144 : ℝ) / 25) ^ 21 * (73 : ℝ) ^ 21 ≤ (24 : ℝ) ^ 40 := by
    have hnat_small : 9 * 73 ^ 21 ≤ 2 ^ 36 * 5 ^ 42 := by norm_num
    have hnat : 144 ^ 21 * 73 ^ 21 ≤ 24 ^ 40 * 25 ^ 21 := by
      have h1 : 144 ^ 21 * 73 ^ 21 = 2 ^ 84 * 3 ^ 40 * (9 * 73 ^ 21) := by norm_num
      have h2 : 24 ^ 40 * 25 ^ 21 = 2 ^ 84 * 3 ^ 40 * (2 ^ 36 * 5 ^ 42) := by norm_num
      rw [h1, h2]
      exact Nat.mul_le_mul_left _ hnat_small
    have hreal : (144 : ℝ) ^ 21 * (73 : ℝ) ^ 21 ≤ (24 : ℝ) ^ 40 * (25 : ℝ) ^ 21 := by
      exact_mod_cast hnat
    rw [div_pow, div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (25 : ℝ) ^ 21)).mpr hreal
  have hconst4 : ((144 : ℝ) / 25) ^ 84 * (73 : ℝ) ^ 84 ≤ (24 : ℝ) ^ 160 := by
    have hmul_eq : ((144 : ℝ) / 25) ^ 84 * (73 : ℝ) ^ 84 =
        (((144 : ℝ) / 25) ^ 21 * (73 : ℝ) ^ 21) ^ 4 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [hmul_eq]
    calc (((144 : ℝ) / 25) ^ 21 * (73 : ℝ) ^ 21) ^ 4
        ≤ ((24 : ℝ) ^ 40) ^ 4 := pow_le_pow_left₀ (by positivity) hconst 4
      _ = (24 : ℝ) ^ 160 := by rw [← pow_mul]
  have hratio := poly_ratio_mono hm
  rw [← hN_eq] at hratio
  have hstep3 : ((144 : ℝ) / 25) ^ 84 * (N ^ 105 / 73 ^ 21) ≤ (2 * ((m : ℝ) ^ 2 + 3)) ^ 160 := by
    have hmul : ((144 : ℝ) / 25) ^ 84 * N ^ 105 * (73 : ℝ) ^ 84 ≤
        (2 * ((m : ℝ) ^ 2 + 3)) ^ 160 * (73 : ℝ) ^ 105 := by
      calc ((144 : ℝ) / 25) ^ 84 * N ^ 105 * (73 : ℝ) ^ 84
          = (((144 : ℝ) / 25) ^ 84 * (73 : ℝ) ^ 84) * N ^ 105 := by ac_rfl
        _ ≤ (24 : ℝ) ^ 160 * N ^ 105 := mul_le_mul_of_nonneg_right hconst4 (by positivity)
        _ ≤ (73 : ℝ) ^ 105 * (2 * ((m : ℝ) ^ 2 + 3)) ^ 160 := hratio
        _ = (2 * ((m : ℝ) ^ 2 + 3)) ^ 160 * (73 : ℝ) ^ 105 := mul_comm _ _
    have hdiv : ((144 : ℝ) / 25) ^ 84 * N ^ 105 ≤ (2 * ((m : ℝ) ^ 2 + 3)) ^ 160 * (73 : ℝ) ^ 21 := by
      have hmul' : (((144 : ℝ) / 25) ^ 84 * N ^ 105) * (73 : ℝ) ^ 84 ≤
          ((2 * ((m : ℝ) ^ 2 + 3)) ^ 160 * (73 : ℝ) ^ 21) * (73 : ℝ) ^ 84 := by
        rw [mul_assoc ((2 * ((m : ℝ) ^ 2 + 3)) ^ 160), ← pow_add]
        exact hmul
      exact le_of_mul_le_mul_right hmul' (by positivity : (0 : ℝ) < (73 : ℝ) ^ 84)
    rw [mul_div_assoc']
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (73 : ℝ) ^ 21)).mpr hdiv
  have h84 : ((N * (Real.log N + Real.log (Real.log N))) ^ 21) ^ 4 ≤
      ((2 * ((m : ℝ) ^ 2 + 3)) ^ 40) ^ 4 := by
    rw [← pow_mul, ← pow_mul]
    exact hstep2.trans hstep3
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h84

private lemma rosser_mono {a b : ℝ} (ha : (6 : ℝ) ≤ a) (hab : a ≤ b) :
    a * (Real.log a + Real.log (Real.log a)) ≤
      b * (Real.log b + Real.log (Real.log b)) := by
  have hloga_gt1 : (1 : ℝ) < Real.log a := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hloga_pos : 0 < Real.log a := by linarith
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hloglog_le : Real.log (Real.log a) ≤ Real.log (Real.log b) :=
    Real.log_le_log hloga_pos hlog_le
  have hlogloga_pos : 0 < Real.log (Real.log a) := Real.log_pos hloga_gt1
  exact mul_le_mul hab (by linarith) (by linarith) (by linarith)

private lemma nth_prime_succ_eq {i p : ℕ} (hp : Nat.Prime p)
    (hlt : Nat.nth Nat.Prime i < p)
    (hnone : ∀ k : ℕ, Nat.nth Nat.Prime i < k → k < p → ¬ Nat.Prime k) :
    Nat.nth Nat.Prime (i + 1) = p := by
  have h1 : Nat.nth Nat.Prime (i + 1) ≤ p := by
    by_contra h
    push Not at h
    have : p ≤ Nat.nth Nat.Prime i := Nat.le_nth_of_lt_nth_succ h hp
    omega
  have h2 : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  by_contra hne
  have hlt' : Nat.nth Nat.Prime (i + 1) < p := lt_of_le_of_ne h1 hne
  exact hnone (Nat.nth Nat.Prime (i + 1)) h2 hlt' (Nat.prime_nth_prime (i + 1))

private lemma prime_check_of_no_small_dvd {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ d : ℕ, d < 13 → 2 ≤ d → d < n → ¬ (d ∣ n)) (hbound : n < 169) : Nat.Prime n := by
  rw [Nat.prime_def_lt]
  refine ⟨hn, fun m hm hd => ?_⟩
  by_cases h13 : m < 13
  · rcases m with _ | _ | m
    · simp at hd; omega
    · rfl
    · exact (h (m + 2) h13 (by omega) hm hd).elim
  · have hm13 : 13 ≤ m := by omega
    have hq : n / m < 13 := Nat.div_lt_of_lt_mul (by nlinarith)
    have hmul : m * (n / m) = n := Nat.mul_div_cancel' hd
    have hqdvd : n / m ∣ n := ⟨m, (Nat.div_mul_cancel hd).symm⟩
    have hq2 : 2 ≤ n / m := by
      by_contra hlt2
      have h01 : n / m = 0 ∨ n / m = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt2))
      rcases h01 with h0 | h1
      · rw [h0, mul_zero] at hmul; omega
      · rw [h1, mul_one] at hmul; exact absurd (by linarith : n = m) (by omega)
    have hqlt : n / m < n := Nat.div_lt_self (by omega) (by omega)
    exact (h (n / m) hq hq2 hqlt hqdvd).elim

private lemma small_primes_eq :
    ∀ i : ℕ, i < 35 →
      Nat.nth Nat.Prime i =
        [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
         71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149].getD i 0 := by
  have step (i a b : ℕ) (ha : Nat.nth Nat.Prime i = a) (ha2 : 2 ≤ a) (hab : a < b) (hb169 : b < 169)
      (hpb : ∀ d < 13, 2 ≤ d → d < b → ¬ d ∣ b)
      (hno : ∀ k < b, a < k → ∃ d < 13, 2 ≤ d ∧ d < k ∧ d ∣ k) :
      Nat.nth Nat.Prime (i + 1) = b := by
    apply nth_prime_succ_eq (prime_check_of_no_small_dvd (by omega) hpb hb169)
    · rw [ha]; exact hab
    · intro k hk1 hk2 hpk
      rw [ha] at hk1
      obtain ⟨d, _, hd2, hdlt, hdvd⟩ := hno k hk2 hk1
      have hd1 : d = 1 := ((Nat.prime_def_lt.mp hpk).2 d hdlt hdvd)
      omega
  have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have h1 : Nat.nth Nat.Prime 1 = 3 := step 0 2 3 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Nat.nth Nat.Prime 2 = 5 := step 1 3 5 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Nat.nth Nat.Prime 3 = 7 := step 2 5 7 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Nat.nth Nat.Prime 4 = 11 := step 3 7 11 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Nat.nth Nat.Prime 5 = 13 := step 4 11 13 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : Nat.nth Nat.Prime 6 = 17 := step 5 13 17 h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 : Nat.nth Nat.Prime 7 = 19 := step 6 17 19 h6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 : Nat.nth Nat.Prime 8 = 23 := step 7 19 23 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9 : Nat.nth Nat.Prime 9 = 29 := step 8 23 29 h8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 : Nat.nth Nat.Prime 10 = 31 := step 9 29 31 h9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 : Nat.nth Nat.Prime 11 = 37 := step 10 31 37 h10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 : Nat.nth Nat.Prime 12 = 41 := step 11 37 41 h11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 : Nat.nth Nat.Prime 13 = 43 := step 12 41 43 h12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14 : Nat.nth Nat.Prime 14 = 47 := step 13 43 47 h13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 : Nat.nth Nat.Prime 15 = 53 := step 14 47 53 h14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16 : Nat.nth Nat.Prime 16 = 59 := step 15 53 59 h15 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h17 : Nat.nth Nat.Prime 17 = 61 := step 16 59 61 h16 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h18 : Nat.nth Nat.Prime 18 = 67 := step 17 61 67 h17 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h19 : Nat.nth Nat.Prime 19 = 71 := step 18 67 71 h18 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 : Nat.nth Nat.Prime 20 = 73 := step 19 71 73 h19 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 : Nat.nth Nat.Prime 21 = 79 := step 20 73 79 h20 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h22 : Nat.nth Nat.Prime 22 = 83 := step 21 79 83 h21 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 : Nat.nth Nat.Prime 23 = 89 := step 22 83 89 h22 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 : Nat.nth Nat.Prime 24 = 97 := step 23 89 97 h23 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h25 : Nat.nth Nat.Prime 25 = 101 := step 24 97 101 h24 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 : Nat.nth Nat.Prime 26 = 103 := step 25 101 103 h25 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h27 : Nat.nth Nat.Prime 27 = 107 := step 26 103 107 h26 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h28 : Nat.nth Nat.Prime 28 = 109 := step 27 107 109 h27 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h29 : Nat.nth Nat.Prime 29 = 113 := step 28 109 113 h28 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h30 : Nat.nth Nat.Prime 30 = 127 := step 29 113 127 h29 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h31 : Nat.nth Nat.Prime 31 = 131 := step 30 127 131 h30 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h32 : Nat.nth Nat.Prime 32 = 137 := step 31 131 137 h31 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h33 : Nat.nth Nat.Prime 33 = 139 := step 32 137 139 h32 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h34 : Nat.nth Nat.Prime 34 = 149 := step 33 139 149 h33 (by decide) (by decide) (by decide) (by decide) (by decide)
  intro i hi
  interval_cases i <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]

private lemma small_nth_prime_gap {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 33) :
    Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime i + (if i ≤ 12 then 8 else 14) := by
  rw [small_primes_eq i (by omega), small_primes_eq (i + 1) (by omega)]
  interval_cases i <;> decide

/-- Explicit Baker-Harman-Pintz prime gap bound (valid for all i ≥ 30, i.e. p_i ≥ 127). -/
def H1 : Prop :=
  ∀ i : ℕ, 30 ≤ i →
    (Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i) ^ 40 ≤ (Nat.nth Nat.Prime i) ^ 21

/-- Rosser-Schoenfeld (1962), Theorem 3: explicit n-th prime upper bound (0-indexed: i ≥ 5). -/
def H2 : Prop :=
  ∀ i : ℕ, 5 ≤ i →
    (Nat.nth Nat.Prime i : ℝ) ≤
      (i + 1 : ℝ) * (Real.log (i + 1) + Real.log (Real.log (i + 1)))

theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 m hm i hi him
  by_cases hsmall : i ≤ 33
  · have hg := small_nth_prime_gap hi hsmall
    by_cases hm1 : m = 1
    · subst hm1
      have hi12 : i ≤ 12 := by omega
      simp only [hi12, ↓reduceIte] at hg
      omega
    · have hm2 : 2 ≤ m := by omega
      have hbd : 14 ≤ 2 * (m ^ 2 + 3) := by nlinarith
      split_ifs at hg <;> omega
  · have hi34 : 34 ≤ i := by omega
    have hm3 : 3 ≤ m := by
      by_contra hlt
      have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with rfl | rfl <;> omega
    let N : ℕ := (m + 1) * ((m + 1) ^ 2 + 2) + 1
    have hi_le_N : (i + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show i + 1 ≤ N by omega)
    have hp_le_rosser : (Nat.nth Nat.Prime i : ℝ) ≤
        (N : ℝ) * (Real.log N + Real.log (Real.log N)) := by
      calc (Nat.nth Nat.Prime i : ℝ)
          ≤ (i + 1 : ℝ) * (Real.log (i + 1) + Real.log (Real.log (i + 1))) :=
            h2 i (by omega)
        _ ≤ (N : ℝ) * (Real.log N + Real.log (Real.log N)) :=
            rosser_mono (by exact_mod_cast (show 6 ≤ i + 1 by omega)) hi_le_N
    have hp21_real : ((Nat.nth Nat.Prime i : ℝ)) ^ 21 ≤ (2 * (m ^ 2 + 3) : ℝ) ^ 40 := by
      calc ((Nat.nth Nat.Prime i : ℝ)) ^ 21
          ≤ ((N : ℝ) * (Real.log N + Real.log (Real.log N))) ^ 21 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le_rosser 21
        _ ≤ (2 * (m ^ 2 + 3) : ℝ) ^ 40 := rosser_le_gap_bound hm3
    have hp21 : (Nat.nth Nat.Prime i) ^ 21 ≤ (2 * (m ^ 2 + 3)) ^ 40 := by
      exact_mod_cast hp21_real
    have hgap40 : (Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i) ^ 40 ≤
        (2 * (m ^ 2 + 3)) ^ 40 :=
      (h1 i (by omega)).trans hp21
    have hgap : Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i ≤ 2 * (m ^ 2 + 3) :=
      le_of_pow_le_pow_left₀ (by norm_num : 40 ≠ 0) (Nat.zero_le _) hgap40
    omega

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H1_R1
