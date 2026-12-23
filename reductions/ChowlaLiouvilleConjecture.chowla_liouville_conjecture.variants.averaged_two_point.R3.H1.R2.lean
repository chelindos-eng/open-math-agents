import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point.R3.H1.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point.R3.H1
-- Credit: @chelindos-eng

/-!
Reduce the fixed-frequency short-interval bound for non-pretentious completely
multiplicative functions (`R3.H1`) to two phase-free (`α = 0`), fixed-length
short-interval bounds with conductor threshold `(log X)^(1/126)`:

* `H1` (first interval `[0, X)`): averaged short-interval cancellation of `f`
  inside `[1, X]` with zero exponential twist (`α = 0`).
* `H2` (second interval `[X, 2X)`): averaged short-interval cancellation of `f`
  on `[X + 1, 2X + h]` with zero exponential twist (`α = 0`).

The proof of `main` eliminates:
1. All minor-arc frequencies `α` (using an elementary Turán–Kubilius + Ramaré +
   finite Parseval + Vinogradov kernel + Dirichlet approximation bound, adapted
   from the merged `averaged_two_point_uniform.R1.H1.R1.H2` proof by @chunter18
   and generalized from `liouville` to arbitrary 1-bounded completely multiplicative
   `f : ℕ → ℂ`).
2. All arbitrary window lengths `M ≤ L ≤ X` (by averaged block splitting).
3. All major-arc drifts `β = α - a/q` (by phase replacement at a smaller fixed
   scale `h` relative to the minor-arc scale `m`).
4. All rational additive twists `e(a n / q)` with `q ≤ Q₀` (by splitting on
   `d = gcd(n, q)` and expanding `e(a m / (q/d))` in Dirichlet characters mod `q/d`,
   where terms with `d ≥ 2` fall inside `[1, X]` and land in `H1`, while `d = 1`
   falls in `H1` on `[0, X)` and `H2` on `[X, 2X)`).
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R2

open Finset Filter Complex
open scoped Topology ComplexConjugate BigOperators


open Finset Complex





private noncomputable def ee (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

private lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma ee_int (n : ℤ) : ee n = 1 := by
  unfold ee; rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩

private lemma ee_zero : ee 0 = 1 := by simpa using ee_int 0

private lemma ee_eq_one_iff (t : ℝ) : ee t = 1 ↔ ∃ n : ℤ, t = n := by
  constructor
  · intro h
    unfold ee at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨n, ?_⟩
    have h2 : ((2 * Real.pi * t : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have := hn
      push_cast at this ⊢
      have h3 : (2 * Real.pi * t : ℂ) * I = (n * (2 * Real.pi) : ℂ) * I := by rw [this]; ring
      exact mul_right_cancel₀ hI h3
    have h4 := Complex.ofReal_injective h2
    have hpi : (0:ℝ) < 2 * Real.pi := by positivity
    nlinarith [h4]
  · rintro ⟨n, rfl⟩; exact ee_int n

private lemma ee_pow (t : ℝ) (k : ℕ) : ee t ^ k = ee (k * t) := by
  induction k with
  | zero => simp [ee_zero]
  | succ k ih => rw [pow_succ, ih, ← ee_add]; congr 1; push_cast; ring

private lemma conj_ee (t : ℝ) : (starRingEnd ℂ) (ee t) = ee (-t) := by
  unfold ee; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

private lemma ee_mul_conj (s t : ℝ) : ee s * (starRingEnd ℂ) (ee t) = ee (s - t) := by
  rw [conj_ee, ← ee_add]; ring_nf

/-- orthogonality -/
private lemma sum_ee_range (T : ℕ) (hT : 0 < T) (d : ℤ) :
    ∑ ξ ∈ range T, ee (d * ξ / T) = if (T : ℤ) ∣ d then (T : ℂ) else 0 := by
  have hTr : (T : ℝ) ≠ 0 := by positivity
  have hpow : ∀ ξ : ℕ, ee (d * ξ / T) = ee (d / T) ^ ξ := by
    intro ξ; rw [ee_pow]; congr 1; field_simp
  simp_rw [hpow]
  split_ifs with h
  · obtain ⟨c, hc⟩ := h
    have : ee (d / T) = 1 := by
      rw [show (d : ℝ) / T = (c : ℤ) by rw [hc]; push_cast; field_simp]; exact ee_int c
    simp [this]
  · have hne : ee (d / T) ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := (ee_eq_one_iff _).mp h1
      apply h
      refine ⟨n, ?_⟩
      have : (d : ℝ) = T * n := by field_simp at hn; linarith
      exact_mod_cast this
    rw [geom_sum_eq hne, ee_pow]
    have : ee (T * (d / T)) = 1 := by
      rw [show (T : ℝ) * (d / T) = (d : ℤ) by field_simp]; exact ee_int d
    rw [this]; simp

private lemma normsq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.sq_norm]

/-- Parseval on an integer interval of length `T`. -/
private lemma parseval (T : ℕ) (hT : 0 < T) (s : ℤ) (f : ℤ → ℂ) :
    ∑ ξ ∈ range T, ‖∑ u ∈ Ico s (s + T), f u * ee (u * ξ / T)‖ ^ 2 =
      T * ∑ u ∈ Ico s (s + T), ‖f u‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [normsq_eq, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  have key : ∀ u ∈ Ico s (s + T), ∀ u' ∈ Ico s (s + T),
      ∑ ξ ∈ range T, f u * ee (u * ξ / T) * ((starRingEnd ℂ) (f u') *
        (starRingEnd ℂ) (ee (u' * ξ / T))) =
      if u = u' then (T : ℂ) * (f u * (starRingEnd ℂ) (f u)) else 0 := by
    intro u hu u' hu'
    have : ∀ ξ ∈ range T, f u * ee (u * ξ / T) * ((starRingEnd ℂ) (f u') *
        (starRingEnd ℂ) (ee (u' * ξ / T))) =
        f u * (starRingEnd ℂ) (f u') * ee (((u - u' : ℤ) : ℝ) * ξ / T) := by
      intro ξ _
      rw [show ((u - u' : ℤ) : ℝ) * ξ / T = u * ξ / T - u' * ξ / T by push_cast; ring,
        ← ee_mul_conj]; ring
    rw [sum_congr rfl this, ← mul_sum, sum_ee_range T hT]
    rw [mem_Ico] at hu hu'
    by_cases h : u = u'
    · subst h; simp; ring
    · rw [if_neg h, if_neg]; · simp
      rintro ⟨c, hc⟩
      apply h
      have h1 : u - u' < T := by omega
      have h2 : -(T : ℤ) < u - u' := by omega
      have hc0 : c = 0 := by
        rcases lt_trichotomy c 0 with hc' | hc' | hc'
        · have : (T : ℤ) * c ≤ -T := by nlinarith
          omega
        · exact hc'
        · have : (T : ℤ) ≤ T * c := by nlinarith
          omega
      subst hc0; omega
  rw [sum_congr rfl fun u hu => (sum_comm.trans (sum_congr rfl fun u' hu' => key u hu u' hu'))]
  simp only [sum_ite_eq, mem_Ico]
  apply sum_congr rfl
  intro u hu
  rw [if_pos (mem_Ico.mp hu)]

/-- distance to the nearest integer -/
private noncomputable def dn (x : ℝ) : ℝ := |x - round x|

private lemma dn_nonneg (x : ℝ) : 0 ≤ dn x := abs_nonneg _

private lemma dn_le_half (x : ℝ) : dn x ≤ 1 / 2 := abs_sub_round x

private lemma dn_le (x : ℝ) (z : ℤ) : dn x ≤ |x - z| := round_le x z

private lemma abs_sin_pi_ge (δ : ℝ) (hδ : |δ| ≤ 1 / 2) : 2 * |δ| ≤ |Real.sin (Real.pi * δ)| := by
  have hpi := Real.pi_pos
  rcases le_or_gt 0 δ with h | h
  · rw [abs_of_nonneg h] at hδ ⊢
    have := Real.mul_le_sin (x := Real.pi * δ) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * δ) = 2 * δ := by field_simp
    rw [e] at this
    exact this.trans (le_abs_self _)
  · rw [abs_of_neg h] at hδ ⊢
    have := Real.mul_le_sin (x := Real.pi * (-δ)) (by nlinarith) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * (-δ)) = 2 * (-δ) := by field_simp
    rw [e, show Real.pi * -δ = -(Real.pi * δ) by ring, Real.sin_neg] at this
    rw [abs_of_neg (by nlinarith)]
    linarith

private lemma norm_ee_sub_one (γ : ℝ) : 4 * dn γ ≤ ‖ee γ - 1‖ := by
  have e1 : ee γ = Complex.exp (Complex.I * ((2 * Real.pi * γ : ℝ) : ℂ)) := by
    unfold ee; rw [mul_comm]
  rw [e1, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  set n := round γ
  have hs : Real.sin (2 * Real.pi * γ / 2) = (-1) ^ n * Real.sin (Real.pi * (γ - n)) := by
    rw [← Real.sin_add_int_mul_pi]; congr 1; ring
  have hz : |((-1 : ℝ) ^ n)| = 1 := by rw [abs_zpow]; simp
  rw [hs, abs_mul, hz, one_mul]
  have := abs_sin_pi_ge (γ - n) (abs_sub_round γ)
  unfold dn
  norm_num
  linarith

private lemma geom_le (γ : ℝ) (h : ℕ) : ‖∑ s ∈ range h, ee (s * γ)‖ ≤ h := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ee]

private lemma geom_le2 (γ : ℝ) (h : ℕ) : 2 * dn γ * ‖∑ s ∈ range h, ee (s * γ)‖ ≤ 1 := by
  by_cases hω : ee γ = 1
  · obtain ⟨n, hn⟩ := (ee_eq_one_iff γ).mp hω
    have : dn γ = 0 := by unfold dn; rw [hn, round_intCast]; simp
    rw [this]; simp
  · have hsum : ∑ s ∈ range h, ee (s * γ) = (ee γ ^ h - 1) / (ee γ - 1) := by
      rw [← geom_sum_eq hω]; simp_rw [ee_pow]
    rw [hsum, norm_div]
    have h1 : ‖ee γ ^ h - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_ee]; norm_num
    have h2 := norm_ee_sub_one γ
    have hpos : 0 < ‖ee γ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω)
    rw [mul_div_assoc', div_le_one hpos]
    nlinarith [dn_nonneg γ, norm_nonneg (ee γ ^ h - 1)]




private lemma card_Icc_ceil_floor_le (A B : ℝ) (h : A ≤ B) :
    ((Icc ⌈A⌉ ⌊B⌋).card : ℝ) ≤ B - A + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le B
  have h2 := Int.le_ceil A
  rcases le_or_gt (⌊B⌋ + 1 - ⌈A⌉) 0 with hx | hx
  · rw [Int.toNat_of_nonpos hx]; push_cast; linarith
  · have h3 : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - ⌈A⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hx.le]
    rw [h3]; push_cast
    linarith

/-- At most `2 q δ + 3` integers `0 ≤ p < q` have `p α` within `δ` of `u` modulo 1, when `α` is
within `1/q²` of a reduced fraction `a/q`. -/
private lemma count_le (α u δ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : IsCoprime a (q : ℤ))
    (hβ : (q : ℝ) * |q * α - a| ≤ 1) (hδ : 0 ≤ δ) (S : Finset ℕ) (hS : S ⊆ range q) :
    ((S.filter (fun p : ℕ => dn ((p : ℝ) * α - u) ≤ δ)).card : ℝ) ≤ 2 * q * δ + 3 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set A : ℝ := q * u - q * δ - 1
  set B : ℝ := q * u + q * δ + 1
  let z : ℕ → ℤ := fun i => i * a - q * round (i * α - u)
  have hmaps : ∀ i ∈ S.filter (fun p : ℕ => dn ((p : ℝ) * α - u) ≤ δ), z i ∈ Icc ⌈A⌉ ⌊B⌋ := by
    intro i hi
    rw [mem_filter] at hi
    have hi' : i < q := mem_range.mp (hS hi.1)
    have hir : (i : ℝ) < q := by exact_mod_cast hi'
    have hd := hi.2
    unfold dn at hd
    have key : ((z i : ℤ) : ℝ) - q * u =
        q * (i * α - u - round (i * α - u)) - i * (q * α - a) := by
      simp only [z]; push_cast; ring
    have h1 : |(i : ℝ) * (q * α - a)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ i)]
      calc (i : ℝ) * |q * α - a| ≤ q * |q * α - a| :=
            mul_le_mul_of_nonneg_right hir.le (abs_nonneg _)
        _ ≤ 1 := hβ
    have h2 : |(q : ℝ) * (i * α - u - round (i * α - u))| ≤ q * δ := by
      rw [abs_mul, abs_of_pos hqr]; exact mul_le_mul_of_nonneg_left hd hqr.le
    have h3 := abs_le.mp h1
    have h4 := abs_le.mp h2
    rw [mem_Icc, Int.ceil_le, Int.le_floor]
    constructor <;> linarith
  have hinj : Set.InjOn z (S.filter (fun p : ℕ => dn ((p : ℝ) * α - u) ≤ δ) : Set ℕ) := by
    intro i hi j hj hij
    simp only [coe_filter, Set.mem_ofPred_eq] at hi hj
    have hi' : i < q := mem_range.mp (hS hi.1)
    have hj' : j < q := mem_range.mp (hS hj.1)
    simp only [z] at hij
    have hdvd : (q : ℤ) ∣ ((i : ℤ) - j) * a := by
      refine ⟨round (i * α - u) - round (j * α - u), ?_⟩
      linarith
    have := hcop.symm.dvd_of_dvd_mul_right hdvd
    obtain ⟨c, hc⟩ := this
    have hlt1 : (i : ℤ) - j < q := by omega
    have hlt2 : -(q : ℤ) < (i : ℤ) - j := by omega
    have hc0 : c = 0 := by
      rcases lt_trichotomy c 0 with h | h | h
      · have : (q : ℤ) * c ≤ -q := by nlinarith
        omega
      · exact h
      · have : (q : ℤ) ≤ q * c := by nlinarith
        omega
    subst hc0
    omega
  have hcard := card_le_card_of_injOn z hmaps hinj
  have hAB : A ≤ B := by simp only [A, B]; nlinarith
  calc ((S.filter (fun p : ℕ => dn ((p : ℝ) * α - u) ≤ δ)).card : ℝ) ≤ (Icc ⌈A⌉ ⌊B⌋).card := by
        exact_mod_cast hcard
    _ ≤ B - A + 1 := card_Icc_ceil_floor_le A B hAB
    _ = 2 * q * δ + 3 := by simp only [A, B]; ring



private lemma shell_pt (X C δ δ₀ : ℝ) (hX0 : 0 ≤ X) (hXC : X ≤ C) (hXδ : X * δ ^ 2 ≤ C * δ₀ ^ 2)
    (hδ₀ : 0 < δ₀) (S : ℕ) (hS : δ ≤ 2 ^ S * δ₀) :
    X ≤ C * ∑ s ∈ range (S + 1), 4 * (1 / 4 : ℝ) ^ s * (if δ ≤ 2 ^ s * δ₀ then 1 else 0) := by
  have hC : 0 ≤ C := hX0.trans hXC
  have hnn : ∀ s ∈ range (S + 1), (0 : ℝ) ≤ 4 * (1 / 4 : ℝ) ^ s * (if δ ≤ 2 ^ s * δ₀ then 1 else 0) :=
    fun s _ => by positivity
  induction S with
  | zero => simp at hS; simp [hS]; linarith
  | succ S ih =>
    rw [sum_range_succ, mul_add]
    by_cases h : δ ≤ 2 ^ S * δ₀
    · have := ih h (fun s hs => hnn s (by simp at hs ⊢; omega))
      have : 0 ≤ C * (4 * (1 / 4 : ℝ) ^ (S + 1) * (if δ ≤ 2 ^ (S + 1) * δ₀ then 1 else 0)) := by
        positivity
      linarith
    · push Not at h
      rw [if_pos hS]
      have h0 : 0 ≤ C * ∑ s ∈ range (S + 1), 4 * (1 / 4 : ℝ) ^ s *
          (if δ ≤ 2 ^ s * δ₀ then 1 else 0) :=
        mul_nonneg hC (sum_nonneg fun s hs => hnn s (by simp at hs ⊢; omega))
      have hp : (0 : ℝ) < 2 ^ S * δ₀ := by positivity
      have h2 : (2 ^ S * δ₀) ^ 2 < δ ^ 2 := by nlinarith
      have h3 : X * (2 ^ S * δ₀) ^ 2 ≤ C * δ₀ ^ 2 := by nlinarith
      have h4 : X * (4 : ℝ) ^ S ≤ C := by
        have e : (2 ^ S * δ₀) ^ 2 = (4 : ℝ) ^ S * δ₀ ^ 2 := by
          rw [mul_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 S]
        rw [e] at h3
        have hδ2 : 0 < δ₀ ^ 2 := by positivity
        nlinarith
      have h5 : X ≤ C * (4 * (1 / 4 : ℝ) ^ (S + 1) * 1) := by
        have e : 4 * (1 / 4 : ℝ) ^ (S + 1) * 1 = 1 / 4 ^ S := by
          rw [pow_succ]; field_simp; rw [← mul_pow]; norm_num
        rw [e, mul_one_div, le_div_iff₀ (by positivity)]
        exact h4
      linarith

private lemma geom4 (n : ℕ) : ∑ s ∈ range n, (1 / 4 : ℝ) ^ s ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

/-- Dyadic-shell summation. -/
private lemma shell_sum (S : Finset ℕ) (X δ : ℕ → ℝ) (C δ₀ A B : ℝ) (hδ₀ : 0 < δ₀)
    (hX0 : ∀ p ∈ S, 0 ≤ X p) (hXC : ∀ p ∈ S, X p ≤ C)
    (hXδ : ∀ p ∈ S, X p * δ p ^ 2 ≤ C * δ₀ ^ 2) (hδ : ∀ p ∈ S, δ p ≤ 1 / 2)
    (hcount : ∀ s : ℕ, ((S.filter (fun p => δ p ≤ 2 ^ s * δ₀)).card : ℝ) ≤ A + B * 2 ^ s)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∑ p ∈ S, X p ≤ C * (6 * A + 8 * B) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (2 * δ₀)) (by norm_num : (1 : ℝ) < 2)
  have hn' : ∀ p ∈ S, δ p ≤ 2 ^ n * δ₀ := by
    intro p hp
    have : 1 / 2 ≤ 2 ^ n * δ₀ := by
      rw [div_lt_iff₀ (by positivity)] at hn; nlinarith
    linarith [hδ p hp]
  set w : ℕ → ℝ := fun s => 4 * (1 / 4 : ℝ) ^ s
  calc ∑ p ∈ S, X p ≤ ∑ p ∈ S, C * ∑ s ∈ range (n + 1), w s *
        (if δ p ≤ 2 ^ s * δ₀ then 1 else 0) :=
        sum_le_sum fun p hp => shell_pt _ _ _ _ (hX0 p hp) (hXC p hp) (hXδ p hp) hδ₀ n (hn' p hp)
    _ = C * ∑ s ∈ range (n + 1), w s * ((S.filter (fun p => δ p ≤ 2 ^ s * δ₀)).card : ℝ) := by
        rw [← mul_sum, sum_comm]
        congr 1
        apply sum_congr rfl; intro s _
        rw [← mul_sum, sum_boole]
    _ ≤ C * ∑ s ∈ range (n + 1), w s * (A + B * 2 ^ s) := by
        gcongr with s
        exact hcount s
    _ ≤ C * (6 * A + 8 * B) := by
        gcongr
        have e : ∑ s ∈ range (n + 1), w s * (A + B * 2 ^ s) =
            4 * A * ∑ s ∈ range (n + 1), (1 / 4 : ℝ) ^ s +
              4 * B * ∑ s ∈ range (n + 1), (1 / 2 : ℝ) ^ s := by
          simp only [w, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl; intro s _
          have : (1 / 4 : ℝ) ^ s * 2 ^ s = (1 / 2) ^ s := by
            rw [← mul_pow]; norm_num
          rw [← this]; ring
        rw [e]
        have h1 := geom4 (n + 1)
        have h2 := sum_geometric_two_le (n + 1)
        nlinarith



/-- number of prime divisors of `n` in `PS`, as a real number -/
private noncomputable def om (PS : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ PS, if p ∣ n then (1 : ℝ) else 0

private lemma nat_div_ge (X p : ℕ) (hp : 0 < p) : (X : ℝ) / p - 1 ≤ ((X / p : ℕ) : ℝ) := by
  have h := Nat.div_add_mod X p
  have h2 := Nat.mod_lt X hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_sub_one hpr.ne', div_le_iff₀ hpr]
  have h3 : (X : ℝ) = p * (X / p : ℕ) + (X % p : ℕ) := by exact_mod_cast h.symm
  have h4 : ((X % p : ℕ) : ℝ) < p := by exact_mod_cast h2
  nlinarith

private lemma sum_om (PS : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ PS, 0 < p) :
    (X : ℝ) * (∑ p ∈ PS, (1 : ℝ) / p) - PS.card ≤ ∑ n ∈ Ioc 0 X, om PS n := by
  unfold om
  rw [sum_comm]
  simp_rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div]
  rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
  apply sum_le_sum; intro p hp
  have := nat_div_ge X p (hP p hp)
  push_cast
  rw [mul_one_div]; linarith

private lemma sum_om_sq (PS : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ PS, p.Prime) :
    ∑ n ∈ Ioc 0 X, om PS n ^ 2 ≤
      X * (∑ p ∈ PS, (1 : ℝ) / p) + X * (∑ p ∈ PS, (1 : ℝ) / p) ^ 2 := by
  unfold om
  simp_rw [sq, sum_mul_sum]
  have hcount : ∀ p ∈ PS, ∀ p' ∈ PS, ∑ n ∈ Ioc 0 X,
      (if p ∣ n then (1 : ℝ) else 0) * (if p' ∣ n then (1 : ℝ) else 0) ≤
      (if p = p' then (X : ℝ) / p else 0) + X * ((1 : ℝ) / p * (1 / p')) := by
    intro p hp p' hp'
    have hpp : 0 < p := (hP p hp).pos
    have hpp' : 0 < p' := (hP p' hp').pos
    simp_rw [ite_zero_mul_ite_zero, mul_one, Finset.sum_boole]
    by_cases h : p = p'
    · subst h
      simp only [and_self, if_true, Nat.Ioc_filter_dvd_card_eq_div]
      have := Nat.cast_div_le (α := ℝ) (m := X) (n := p)
      have : (0 : ℝ) ≤ X * ((1 : ℝ) / p * (1 / p)) := by positivity
      linarith
    · rw [if_neg h, zero_add]
      have hfil : (Ioc 0 X).filter (fun n => p ∣ n ∧ p' ∣ n) = (Ioc 0 X).filter (fun n => p * p' ∣ n) := by
        apply filter_congr; intro n _
        constructor
        · rintro ⟨h1, h2⟩
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes (hP p hp) (hP p' hp')).mpr h) h1 h2
        · intro h3
          exact ⟨dvd_trans (dvd_mul_right p p') h3, dvd_trans (dvd_mul_left p' p) h3⟩
      rw [hfil, Nat.Ioc_filter_dvd_card_eq_div]
      have := Nat.cast_div_le (α := ℝ) (m := X) (n := p * p')
      push_cast at this
      calc _ ≤ (X : ℝ) / (p * p') := this
        _ = _ := by field_simp
  calc _ ≤ ∑ p ∈ PS, ∑ p' ∈ PS, ((if p = p' then (X : ℝ) / p else 0) + X * ((1 : ℝ) / p * (1 / p'))) := by
        rw [sum_comm]
        apply sum_le_sum; intro p hp
        rw [sum_comm]
        apply sum_le_sum; intro p' hp'
        exact hcount p hp p' hp'
    _ = _ := by
        simp only [sum_add_distrib]
        congr 1
        · rw [mul_sum]
          apply sum_congr rfl; intro p hp
          rw [sum_ite_eq, if_pos hp, mul_one_div]
        · rw [mul_sum]
          apply sum_congr rfl; intro p _
          rw [mul_sum]

/-- Turán–Kubilius over a finite set of primes, with `L = ∑ 1/p`. -/
private lemma turan_kubilius (PS : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ PS, p.Prime)
    (hL : 0 < ∑ p ∈ PS, (1 : ℝ) / p) :
    ∑ n ∈ Ioc 0 X, (1 - om PS n / ∑ p ∈ PS, (1 : ℝ) / p) ^ 2 ≤
      (X + 2 * PS.card) / ∑ p ∈ PS, (1 : ℝ) / p := by
  set L := ∑ p ∈ PS, (1 : ℝ) / p
  have h1 := sum_om PS X (fun p hp => (hP p hp).pos)
  have h2 := sum_om_sq PS X hP
  have e : ∑ n ∈ Ioc 0 X, (1 - om PS n / L) ^ 2 =
      X - 2 / L * ∑ n ∈ Ioc 0 X, om PS n + 1 / L ^ 2 * ∑ n ∈ Ioc 0 X, om PS n ^ 2 := by
    rw [mul_sum, mul_sum]
    have : (X : ℝ) = ∑ n ∈ Ioc 0 X, (1 : ℝ) := by simp
    rw [this, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro n _
    field_simp; ring
  rw [e, le_div_iff₀ hL]
  have h3 : 2 / L * (X * L - PS.card) ≤ 2 / L * ∑ n ∈ Ioc 0 X, om PS n :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : 1 / L ^ 2 * ∑ n ∈ Ioc 0 X, om PS n ^ 2 ≤ 1 / L ^ 2 * (X * L + X * L ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e3 : 2 / L * (X * L - PS.card) = 2 * X - 2 * PS.card / L := by field_simp
  have e4 : 1 / L ^ 2 * (X * L + X * L ^ 2) = X / L + X := by field_simp
  rw [e3] at h3; rw [e4] at h4
  have e5 : (X - 2 / L * ∑ n ∈ Ioc 0 X, om PS n + 1 / L ^ 2 * ∑ n ∈ Ioc 0 X, om PS n ^ 2) * L
      ≤ (X - (2 * X - 2 * PS.card / L) + (X / L + X)) * L :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  calc _ ≤ (X - (2 * X - 2 * PS.card / L) + (X / L + X)) * L := e5
    _ = _ := by field_simp; ring


-- PART E
/-- Parseval for short window sums: the window sums of `B` with twist `γ` have energy at most
the `ℓ²`-mass of `B` against the twisted Dirichlet kernel. -/
private lemma window_parseval (B : ℤ → ℂ) (K' : ℕ) (hB : ∀ k : ℤ, k ∉ Ico (1 : ℤ) K' → B k = 0)
    (h T Kt : ℕ) (hT0 : 0 < T) (hT : K' + h ≤ T) (hKt : Kt + h ≤ T) (γ : ℝ) :
    ∑ t ∈ range Kt, ‖∑ s ∈ range h, B (t + 1 + s) * ee (s * γ)‖ ^ 2 ≤
      (1 / T) * ∑ ξ ∈ range T, ‖∑ k ∈ Ico (1 : ℤ) K', B k * ee (k * ξ / T)‖ ^ 2 *
        ‖∑ s ∈ range h, ee (s * (γ - ξ / T))‖ ^ 2 := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT0
  set f : ℤ → ℂ := fun t => ∑ s ∈ range h, B (t + 1 + s) * ee (s * γ) with hf
  -- step 1: extend to an integer interval of length T
  have step1 : ∑ t ∈ range Kt, ‖∑ s ∈ range h, B (t + 1 + s) * ee (s * γ)‖ ^ 2 ≤
      ∑ t ∈ Ico (-(h : ℤ)) (-(h : ℤ) + T), ‖f t‖ ^ 2 := by
    have e : ∑ t ∈ range Kt, ‖∑ s ∈ range h, B (t + 1 + s) * ee (s * γ)‖ ^ 2 =
        ∑ t ∈ (range Kt).image (fun n : ℕ => (n : ℤ)), ‖f t‖ ^ 2 := by
      rw [sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)]
    rw [e]
    apply sum_le_sum_of_subset_of_nonneg
    · intro t ht
      simp only [mem_image, mem_range] at ht
      obtain ⟨n, hn, rfl⟩ := ht
      simp only [mem_Ico]; omega
    · intros; positivity
  -- step 2: the transform of `f`
  have step2 : ∀ ξ : ℕ, ∑ t ∈ Ico (-(h : ℤ)) (-(h : ℤ) + T), f t * ee (t * ξ / T) =
      (∑ k ∈ Ico (1 : ℤ) K', B k * ee (k * ξ / T)) * ee (-(ξ / T)) *
        ∑ s ∈ range h, ee (s * (γ - ξ / T)) := by
    intro ξ
    simp only [hf]
    conv_lhs => simp only [sum_mul]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro s hs
    have hs' : s < h := mem_range.mp hs
    have inner : ∑ t ∈ Ico (-(h : ℤ)) (-(h : ℤ) + T), B (t + 1 + s) * ee (s * γ) * ee (t * ξ / T) =
        ee (s * γ) * ee (-((1 + s) * ξ / T)) * ∑ k ∈ Ico (1 : ℤ) K', B k * ee (k * ξ / T) := by
      have e1 := sum_Ico_add' (fun k : ℤ => B k * ee (s * γ) * ee ((k - (1 + s)) * ξ / T))
        (-(h : ℤ)) (-(h : ℤ) + T) (1 + s)
      have e2 : ∀ t : ℤ, B (t + 1 + s) * ee (s * γ) * ee (t * ξ / T) =
          B (t + (1 + s)) * ee (s * γ) * ee ((((t + (1 + s) : ℤ) : ℝ) - (1 + s)) * ξ / T) := by
        intro t; rw [add_assoc]; congr 2; push_cast; ring
      simp_rw [e2]
      rw [e1]
      rw [← sum_subset (s₁ := Ico (1 : ℤ) K')]
      · rw [mul_sum]
        apply sum_congr rfl; intro k _
        rw [show (((k : ℤ) : ℝ) - (1 + s)) * ξ / T = -((1 + s) * ξ / T) + k * ξ / T by ring,
          ee_add]
        ring
      · intro k hk
        simp only [mem_Ico] at hk ⊢
        omega
      · intro k _ hk
        rw [hB k hk]; simp
    rw [inner]
    have hh : ee (-(ξ / T)) * ee (s * (γ - ξ / T)) = ee (s * γ) * ee (-((1 + s) * ξ / T)) := by
      rw [← ee_add, ← ee_add]; congr 1; ring
    rw [mul_assoc (∑ k ∈ Ico (1 : ℤ) K', B k * ee (k * ξ / T)), hh]; ring
  calc _ ≤ ∑ t ∈ Ico (-(h : ℤ)) (-(h : ℤ) + T), ‖f t‖ ^ 2 := step1
    _ = (1 / T) * ∑ ξ ∈ range T, ‖∑ t ∈ Ico (-(h : ℤ)) (-(h : ℤ) + T), f t * ee (t * ξ / T)‖ ^ 2 := by
        rw [parseval T hT0]; field_simp
    _ = _ := by
        congr 1; apply sum_congr rfl; intro ξ _
        rw [step2, norm_mul, norm_mul, norm_ee, mul_one, mul_pow]

-- PART E2
private lemma regroup (p K : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ range (p * K), f y = ∑ c ∈ range p, ∑ t ∈ range K, f (p * t + c) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [mul_add, mul_one, sum_range_add, ih, ← sum_add_distrib]
    apply sum_congr rfl; intro c _; rw [sum_range_succ]

/-- the `p`-part of a window: `∑_{r<H, p ∣ y+r+1} λ((y+r+1)/p) e(α r)` -/
private noncomputable def zp (f : ℕ → ℂ) (α : ℝ) (H p y : ℕ) : ℂ :=
  ∑ r ∈ range H, (if p ∣ y + r + 1 then f ((y + r + 1) / p) else 0) * ee (α * r)

private lemma filter_eq_image (p t c H : ℕ) (hp : 0 < p) (hc : c < p) :
    (range H).filter (fun r => p ∣ p * t + c + r + 1) =
      (range ((c + H) / p)).image (fun s => p * s + (p - 1 - c)) := by
  ext r
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hr, hd⟩
    have hd' : p ∣ c + r + 1 := by
      have : p * t + c + r + 1 = p * t + (c + r + 1) := by ring
      rw [this] at hd
      exact (Nat.dvd_add_right (dvd_mul_right p t)).mp hd
    obtain ⟨j, hj⟩ := hd'
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at hj
      · exact h
    refine ⟨j - 1, ?_, ?_⟩
    · rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp, Nat.sub_add_cancel hj1, mul_comm]
      omega
    · have : p * (j - 1) = p * j - p := Nat.mul_sub_one p j
      have : p ≤ p * j := Nat.le_mul_of_pos_right p hj1
      omega
  · rintro ⟨s, hs, rfl⟩
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp] at hs
    have e : (s + 1) * p = p * s + p := by ring
    refine ⟨by omega, ⟨t + s + 1, ?_⟩⟩
    have e2 : p * (t + s + 1) = p * t + p * s + p := by ring
    omega

private lemma zp_eq (f : ℕ → ℂ) (α : ℝ) (H p t c : ℕ) (hp : 0 < p) (hc : c < p) :
    zp f α H p (p * t + c) = ee (α * (p - 1 - c : ℕ)) *
      ∑ s ∈ range ((c + H) / p),
        f (t + 1 + s) * ee (s * (p * α)) := by
  unfold zp
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter, filter_eq_image p t c H hp hc, sum_image]
  · rw [mul_sum]
    apply sum_congr rfl; intro s _
    have e : p * t + c + (p * s + (p - 1 - c)) + 1 = p * (t + 1 + s) := by
      have e2 : p * (t + 1 + s) = p * t + p + p * s := by ring
      omega
    rw [e, Nat.mul_div_cancel_left _ hp]
    rw [mul_left_comm, ← ee_add]
    congr 2
    push_cast; ring
  · intro x _ y _ hxy
    simp only at hxy
    exact Nat.eq_of_mul_eq_mul_left hp (by omega)

-- PART E3
private lemma zp_energy (f : ℕ → ℂ) (α : ℝ) (H p K N b : ℕ) (hp : 0 < p) (hK : b + N ≤ p * K) :
    ∑ x ∈ range N, ‖zp f α H p (b + x)‖ ^ 2 ≤
      ∑ c ∈ range p, ∑ t ∈ range K, ‖∑ s ∈ range ((c + H) / p),
        f (t + 1 + s) * ee (s * (p * α))‖ ^ 2 := by
  calc ∑ x ∈ range N, ‖zp f α H p (b + x)‖ ^ 2
      = ∑ y ∈ (range N).image (fun x => b + x), ‖zp f α H p y‖ ^ 2 := by
        rw [sum_image (fun x _ y _ h => by omega)]
    _ ≤ ∑ y ∈ range (p * K), ‖zp f α H p y‖ ^ 2 := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro y hy; simp only [mem_image, mem_range] at hy ⊢; omega
        · intros; positivity
    _ = _ := by
        rw [regroup]
        apply sum_congr rfl; intro c hc
        apply sum_congr rfl; intro t _
        rw [zp_eq f α H p t c hp (mem_range.mp hc), norm_mul, norm_ee, one_mul]

/-- all primes together, by Parseval in the variable `k` -/
private lemma V_bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (PS : Finset ℕ) (P : ℕ) (hPS : ∀ p ∈ PS, 0 < p ∧ p ≤ P) (α : ℝ) (H K N b : ℕ)
    (hK : ∀ p ∈ PS, b + N ≤ p * K) (S : ℝ) (hS0 : 0 ≤ S)
    (hS : ∀ u : ℝ, ∑ p ∈ PS, (p : ℝ) * ∑ c ∈ range p,
      ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2 ≤ S) :
    ∑ p ∈ PS, (p : ℝ) * ∑ x ∈ range N, ‖zp f α H p (b + x)‖ ^ 2 ≤ S * (K + H + P + 1) := by
  set K' : ℕ := K + H + P + 1 with hK'
  set T : ℕ := K' + H + K + P + 1 with hT
  have hT0 : 0 < T := by omega
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT0
  set B : ℤ → ℂ := fun k => if 1 ≤ k ∧ k < K' then
    f k.toNat else 0 with hB
  have hBsupp : ∀ k : ℤ, k ∉ Ico (1 : ℤ) K' → B k = 0 := by
    intro k hk; simp only [mem_Ico] at hk; simp only [hB]; rw [if_neg hk]
  set Bh : ℕ → ℂ := fun ξ => ∑ k ∈ Ico (1 : ℤ) K', B k * ee (k * ξ / T) with hBh
  -- each residue class
  have hpc : ∀ p ∈ PS, ∀ c ∈ range p,
      ∑ t ∈ range K, ‖∑ s ∈ range ((c + H) / p),
        f (t + 1 + s) * ee (s * (p * α))‖ ^ 2 ≤
      (1 / T) * ∑ ξ ∈ range T, ‖Bh ξ‖ ^ 2 *
        ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - ξ / T))‖ ^ 2 := by
    intro p hp c hc
    have hpP := hPS p hp
    have hc' := mem_range.mp hc
    have hh : (c + H) / p ≤ c + H := Nat.div_le_self _ _
    have e : ∀ t ∈ range K, ∑ s ∈ range ((c + H) / p),
        f (t + 1 + s) * ee (s * (p * α)) =
        ∑ s ∈ range ((c + H) / p), B ((t : ℤ) + 1 + s) * ee (s * (p * α)) := by
      intro t ht
      apply sum_congr rfl; intro s hs
      have ht' := mem_range.mp ht
      have hs' := mem_range.mp hs
      simp only [hB]
      rw [if_pos (by constructor <;> omega)]
      congr 3
    rw [sum_congr rfl fun t ht => by rw [e t ht]]
    exact window_parseval B K' hBsupp _ T K hT0 (by omega) (by omega) (p * α)
  -- Parseval for B
  have hB2 : ∑ ξ ∈ range T, ‖Bh ξ‖ ^ 2 ≤ T * K' := by
    have e : ∀ ξ ∈ range T, Bh ξ = ∑ k ∈ Ico (1 : ℤ) (1 + T), B k * ee (k * ξ / T) := by
      intro ξ _
      simp only [hBh]
      apply sum_subset
      · intro k hk; simp only [mem_Ico] at hk ⊢; omega
      · intro k _ hk; rw [hBsupp k hk, zero_mul]
    rw [sum_congr rfl fun ξ hξ => by rw [e ξ hξ], parseval T hT0]
    apply mul_le_mul_of_nonneg_left _ hTr.le
    calc ∑ k ∈ Ico (1 : ℤ) (1 + T), ‖B k‖ ^ 2 ≤ ∑ k ∈ Ico (1 : ℤ) (1 + T),
          (if k ∈ Ico (1 : ℤ) K' then (1 : ℝ) else 0) := by
          apply sum_le_sum; intro k _
          by_cases hk : k ∈ Ico (1 : ℤ) K'
          · rw [if_pos hk]
            simp only [hB]
            split_ifs
            · have := hf k.toNat
              nlinarith [norm_nonneg (f k.toNat)]
            · simp
          · rw [if_neg hk, hBsupp k hk]; simp
      _ = K' - 1 := by
          rw [sum_boole]
          have : (Ico (1 : ℤ) (1 + T)).filter (fun k => k ∈ Ico (1 : ℤ) K') = Ico (1 : ℤ) K' := by
            ext k; simp only [mem_filter, mem_Ico]; omega
          rw [this, Int.card_Ico]
          have : ((K' : ℤ) - 1).toNat = K' - 1 := by omega
          rw [this]; push_cast [show 1 ≤ K' by omega]; ring
      _ ≤ K' := by linarith
  calc ∑ p ∈ PS, (p : ℝ) * ∑ x ∈ range N, ‖zp f α H p (b + x)‖ ^ 2
      ≤ ∑ p ∈ PS, (p : ℝ) * ∑ c ∈ range p, (1 / T) * ∑ ξ ∈ range T, ‖Bh ξ‖ ^ 2 *
          ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - ξ / T))‖ ^ 2 := by
        apply sum_le_sum; intro p hp
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (zp_energy f α H p K N b (hPS p hp).1 (hK p hp)).trans ?_
        exact sum_le_sum fun c hc => hpc p hp c hc
    _ = (1 / T) * ∑ ξ ∈ range T, ‖Bh ξ‖ ^ 2 * ∑ p ∈ PS, (p : ℝ) * ∑ c ∈ range p,
          ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - ξ / T))‖ ^ 2 := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl; intro p _
        rw [sum_comm]
        apply sum_congr rfl; intro c _
        apply sum_congr rfl; intro ξ _
        ring
    _ ≤ (1 / T) * ∑ ξ ∈ range T, ‖Bh ξ‖ ^ 2 * S := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum; intro ξ _
        exact mul_le_mul_of_nonneg_left (hS _) (by positivity)
    _ ≤ (1 / T) * ((T * K') * S) := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hB2 hS0
    _ = S * (K + H + P + 1) := by
        rw [hK']; push_cast; field_simp

-- PART E4
/-- the kernel bound on the minor arcs, uniformly in the frequency `u` -/
private lemma kernel_bound (PS : Finset ℕ) (P H q : ℕ) (a : ℤ) (α : ℝ)
    (hPS : ∀ p ∈ PS, 0 < p ∧ p ≤ P) (hPq : P < q) (hP1 : 1 ≤ P) (hPH : P ≤ H)
    (hqPH : 2 * q * P ≤ H) (hcop : IsCoprime a (q : ℤ)) (hβ : (q : ℝ) * |q * α - a| ≤ 1)
    (u : ℝ) :
    ∑ p ∈ PS, (p : ℝ) * ∑ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2
      ≤ 80 * (H : ℝ) ^ 2 := by
  have hq : 0 < q := by omega
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP1
  set δ₀ : ℝ := P / (4 * H) with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  have key := shell_sum PS (fun p => (p : ℝ) * ∑ c ∈ range p,
      ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2)
    (fun p => dn (p * α - u)) (4 * (H : ℝ) ^ 2) δ₀ 3 (1 / 4) hδ₀0
    (fun p _ => by positivity)
    (by
      intro p hp
      obtain ⟨hp0, hpP⟩ := hPS p hp
      have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
      have hD : ∀ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2 ≤
          (2 * H / p) ^ 2 := by
        intro c hc
        have hc' := mem_range.mp hc
        have h1 := geom_le (p * α - u) ((c + H) / p)
        have h2 : ((c + H) / p) * p ≤ c + H := Nat.div_mul_le_self _ _
        have h3 : (((c + H) / p : ℕ) : ℝ) * p ≤ 2 * H := by
          have : ((c + H) / p) * p ≤ 2 * H := by omega
          exact_mod_cast this
        have h4 : (((c + H) / p : ℕ) : ℝ) ≤ 2 * H / p := by rw [le_div_iff₀ hpr]; exact h3
        have h5 := norm_nonneg (∑ s ∈ range ((c + H) / p), ee (s * (p * α - u)))
        nlinarith
      calc (p : ℝ) * ∑ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2
          ≤ (p : ℝ) * ∑ c ∈ range p, (2 * (H : ℝ) / (p : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum hD) hpr.le
        _ = 4 * (H : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp; ring)
    (by
      intro p hp
      obtain ⟨hp0, hpP⟩ := hPS p hp
      have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
      have hpP' : (p : ℝ) ≤ P := by exact_mod_cast hpP
      have hD : ∀ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2 *
          dn (p * α - u) ^ 2 ≤ 1 / 4 := by
        intro c _
        have h1 := geom_le2 (p * α - u) ((c + H) / p)
        have h2 := norm_nonneg (∑ s ∈ range ((c + H) / p), ee (s * (p * α - u)))
        have h3 := dn_nonneg (p * α - u)
        have hy : 0 ≤ dn (p * α - u) * ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ :=
          mul_nonneg h3 h2
        have hy2 : dn (p * α - u) * ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ≤ 1 / 2 := by
          linarith
        calc ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2 * dn (p * α - u) ^ 2
            = (dn (p * α - u) * ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖) ^ 2 := by ring
          _ ≤ (1 / 2) ^ 2 := by gcongr
          _ = 1 / 4 := by norm_num
      calc (p : ℝ) * (∑ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2) *
            dn (p * α - u) ^ 2
          = p * ∑ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2 *
            dn (p * α - u) ^ 2 := by rw [mul_assoc, sum_mul]
        _ ≤ p * ∑ c ∈ range p, (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left (sum_le_sum hD) hpr.le
        _ = p ^ 2 / 4 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ P ^ 2 / 4 := by gcongr
        _ = 4 * (H : ℝ) ^ 2 * δ₀ ^ 2 := by rw [hδ₀]; field_simp)
    (fun p _ => dn_le_half _)
    (by
      intro s
      have hsub : PS ⊆ range q := fun p hp => mem_range.mpr (by have := (hPS p hp).2; omega)
      have h := count_le α u (2 ^ s * δ₀) a q hq hcop hβ (by positivity) PS hsub
      have h2 : 2 * (q : ℝ) * (2 ^ s * δ₀) ≤ 1 / 4 * 2 ^ s := by
        have : (2 * q * P : ℕ) ≤ (H : ℝ) := by exact_mod_cast hqPH
        push_cast at this
        rw [hδ₀]
        have e : 2 * (q : ℝ) * (2 ^ s * (P / (4 * H))) = 2 ^ s * (2 * q * P) / (4 * H) := by
          field_simp
        rw [e, div_le_iff₀ (by positivity)]
        have : (0 : ℝ) < 2 ^ s := by positivity
        nlinarith
      linarith)
    (by positivity) (by norm_num) (by norm_num)
  calc _ ≤ 4 * (H : ℝ) ^ 2 * (6 * 3 + 8 * (1 / 4)) := key
    _ = 80 * (H : ℝ) ^ 2 := by ring



/-- Dirichlet approximation with a reduced fraction. -/
private lemma dirichlet_reduced (α : ℝ) {D : ℕ} (hD : 0 < D) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ D ∧ IsCoprime a (q : ℤ) ∧ |(q : ℝ) * α - a| ≤ 1 / ((D : ℝ) + 1) := by
  obtain ⟨j, k, hk0, hkD, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hD
  set g : ℤ := (Int.gcd j k : ℤ) with hg
  have hg0 : 0 < g := by
    have := Int.gcd_pos_of_ne_zero_right j hk0.ne'
    rw [hg]; exact_mod_cast this
  obtain ⟨a, ha⟩ : g ∣ j := by rw [hg]; exact Int.gcd_dvd_left j k
  obtain ⟨q', hq'⟩ : g ∣ k := by rw [hg]; exact Int.gcd_dvd_right j k
  have hq'pos : 0 < q' := by
    rcases lt_trichotomy q' 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at hq'; omega
    · exact h
  have hcop : IsCoprime a q' := by
    have := isCoprime_div_gcd_div_gcd (p := j) (q := k) hk0.ne'
    rw [← Int.coe_gcd, ← hg] at this
    have e1 : j / g = a := by rw [ha]; exact Int.mul_ediv_cancel_left _ hg0.ne'
    have e2 : k / g = q' := by rw [hq']; exact Int.mul_ediv_cancel_left _ hg0.ne'
    rwa [e1, e2] at this
  refine ⟨a, q'.toNat, ?_, ?_, ?_, ?_⟩
  · omega
  · have : q' ≤ k := by nlinarith
    omega
  · rwa [Int.toNat_of_nonneg hq'pos.le]
  · have hcast : ((q'.toNat : ℕ) : ℝ) = (q' : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hq'pos.le]
    rw [hcast]
    have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg0
    have hkR : (k : ℝ) * α - j = g * ((q' : ℝ) * α - a) := by
      rw [ha, hq']; push_cast; ring
    rw [hkR, abs_mul, abs_of_pos (by exact_mod_cast hg0 : (0:ℝ) < g)] at hjk
    have h0 : 0 ≤ |(q' : ℝ) * α - a| := abs_nonneg _
    nlinarith

/-- On the minor arcs the Dirichlet denominator exceeds `Q`. -/
private lemma minor_denominator (α : ℝ) {m Q : ℕ} (hQ : 1 ≤ Q) (hQm : Q ≤ m)
    (hmin : ∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ Q → (Q : ℝ) < (q : ℝ) * m * |α - (a : ℝ) / q|) :
    ∃ (a : ℤ) (q : ℕ), Q < q ∧ q ≤ m / Q ∧ IsCoprime a (q : ℤ) ∧
      |(q : ℝ) * α - a| ≤ 1 / (((m / Q : ℕ) : ℝ) + 1) := by
  have hD : 0 < m / Q := Nat.div_pos hQm (by omega)
  obtain ⟨a, q, hq1, hqD, hcop, happ⟩ := dirichlet_reduced α hD
  refine ⟨a, q, ?_, hqD, hcop, happ⟩
  by_contra hle
  rw [not_lt] at hle
  have h := hmin a q hq1 hle
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hrw : (q : ℝ) * m * |α - (a : ℝ) / q| = m * |(q : ℝ) * α - a| := by
    have : (q : ℝ) * α - a = q * (α - a / q) := by field_simp
    rw [this, abs_mul, abs_of_pos hqR]; ring
  rw [hrw] at h
  -- m < (m/Q + 1) Q
  have hlt : (m : ℝ) < (((m / Q : ℕ) : ℝ) + 1) * Q := by
    have : m < (m / Q + 1) * Q := by
      have := Nat.lt_div_mul_add (a := m) (b := Q) (by omega)
      linarith [Nat.div_add_mod m Q, Nat.mod_lt m (show 0 < Q by omega)]
    exact_mod_cast this
  have hD1 : (0 : ℝ) < ((m / Q : ℕ) : ℝ) + 1 := by positivity
  have h2 : (m : ℝ) * |(q : ℝ) * α - a| ≤ m * (1 / (((m / Q : ℕ) : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left happ (by positivity)
  have h3 : (m : ℝ) * (1 / (((m / Q : ℕ) : ℝ) + 1)) < Q := by
    rw [mul_one_div, div_lt_iff₀ hD1]; linarith
  linarith


-- PART E5
private lemma v_eq_complex (f : ℕ → ℂ) (hmul : ∀ a b, f (a * b) = f a * f b)
    (PS : Finset ℕ) (hPS : ∀ p ∈ PS, p.Prime) (L : ℝ) (n : ℕ) :
    f n * ((om PS n / L : ℝ) : ℂ) = ((1 / L : ℝ) : ℂ) * ∑ p ∈ PS,
      f p * (if p ∣ n then f (n / p) else 0) := by
  have h1 : f n * ((om PS n : ℝ) : ℂ) = ∑ p ∈ PS, (if p ∣ n then f n else 0) := by
    unfold om; push_cast; rw [mul_sum]; apply sum_congr rfl; intro p _; split_ifs <;> simp
  have h2 : ∀ p ∈ PS, (if p ∣ n then f n else 0) = f p * (if p ∣ n then f (n / p) else 0) := by
    intro p hp
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ (hPS p hp).pos, hmul]
    · simp
  rw [← sum_congr rfl h2, ← h1]
  push_cast
  ring

private lemma Ev_bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    (PS : Finset ℕ) (hPS : ∀ p ∈ PS, p.Prime) (hL : 0 < ∑ p ∈ PS, (1 : ℝ) / p)
    (α : ℝ) (H N b : ℕ) :
    ∑ x ∈ range N, ‖∑ r ∈ range H, f (b + x + r + 1) *
      ((om PS (b + x + r + 1) / ∑ p ∈ PS, (1 : ℝ) / p : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤
    (1 / ∑ p ∈ PS, (1 : ℝ) / p) * ∑ p ∈ PS, (p : ℝ) * ∑ x ∈ range N, ‖zp f α H p (b + x)‖ ^ 2 := by
  set L := ∑ p ∈ PS, (1 : ℝ) / p with hLdef
  have hx : ∀ x ∈ range N, ‖∑ r ∈ range H, f (b + x + r + 1) *
      ((om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤
      (1 / L) * ∑ p ∈ PS, (p : ℝ) * ‖zp f α H p (b + x)‖ ^ 2 := by
    intro x _
    have e : ∑ r ∈ range H, f (b + x + r + 1) * ((om PS (b + x + r + 1) / L : ℝ) : ℂ) *
        ee (α * r) = ((1 / L : ℝ) : ℂ) * ∑ p ∈ PS, f p * zp f α H p (b + x) := by
      simp_rw [v_eq_complex f hmul PS hPS L]
      unfold zp
      simp_rw [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl; intro p _
      apply sum_congr rfl; intro r _
      split_ifs <;> ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    have cs := sq_sum_div_le_sum_sq_div PS (fun p => ‖zp f α H p (b + x)‖)
      (g := fun p => (1 : ℝ) / p) (fun p hp => by have := (hPS p hp).pos; positivity)
    have hn : ‖∑ p ∈ PS, f p * zp f α H p (b + x)‖ ≤ ∑ p ∈ PS, ‖zp f α H p (b + x)‖ := by
      calc ‖∑ p ∈ PS, f p * zp f α H p (b + x)‖
          ≤ ∑ p ∈ PS, ‖f p * zp f α H p (b + x)‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ PS, ‖zp f α H p (b + x)‖ := by
            apply sum_le_sum; intro p _
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hf p)
    have hn2 : ‖∑ p ∈ PS, f p * zp f α H p (b + x)‖ ^ 2 ≤ (∑ p ∈ PS, ‖zp f α H p (b + x)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [div_le_iff₀ hL] at cs
    have e2 : ∑ p ∈ PS, ‖zp f α H p (b + x)‖ ^ 2 / (1 / (p : ℝ)) =
        ∑ p ∈ PS, (p : ℝ) * ‖zp f α H p (b + x)‖ ^ 2 := by
      apply sum_congr rfl; intro p _; field_simp
    rw [e2] at cs
    have : (1 / L) ^ 2 * ‖∑ p ∈ PS, f p * zp f α H p (b + x)‖ ^ 2 ≤
        (1 / L) ^ 2 * ((∑ p ∈ PS, (p : ℝ) * ‖zp f α H p (b + x)‖ ^ 2) * L) :=
      mul_le_mul_of_nonneg_left (hn2.trans cs) (by positivity)
    calc _ ≤ (1 / L) ^ 2 * ((∑ p ∈ PS, (p : ℝ) * ‖zp f α H p (b + x)‖ ^ 2) * L) := this
      _ = _ := by field_simp
  calc _ ≤ ∑ x ∈ range N, (1 / L) * ∑ p ∈ PS, (p : ℝ) * ‖zp f α H p (b + x)‖ ^ 2 := sum_le_sum hx
    _ = _ := by
        rw [← mul_sum, sum_comm]
        congr 1
        apply sum_congr rfl; intro p _
        rw [mul_sum]

private lemma Eu_bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (PS : Finset ℕ) (L α : ℝ) (H N b X : ℕ) (hX : b + N + H ≤ X) :
    ∑ x ∈ range N, ‖∑ r ∈ range H, f (b + x + r + 1) *
      ((1 - om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤
    (H : ℝ) ^ 2 * ∑ n ∈ Ioc 0 X, (1 - om PS n / L) ^ 2 := by
  set g : ℕ → ℝ := fun n => (1 - om PS n / L) ^ 2 with hg
  have hx : ∀ x ∈ range N, ‖∑ r ∈ range H, f (b + x + r + 1) *
      ((1 - om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤
      H * ∑ r ∈ range H, g (b + x + r + 1) := by
    intro x _
    have h1 := norm_sum_le (range H) (fun r => f (b + x + r + 1) *
      ((1 - om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r))
    have h2 := sq_sum_le_card_mul_sum_sq (s := range H) (f := fun r => ‖f (b + x + r + 1) *
      ((1 - om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)‖)
    simp only [card_range] at h2
    have h3 : ∀ r ∈ range H, ‖f (b + x + r + 1) *
        ((1 - om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤ g (b + x + r + 1) := by
      intro r _
      rw [norm_mul, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have h4 : ‖f (b + x + r + 1)‖ ^ 2 ≤ 1 := by
        nlinarith [hf (b + x + r + 1), norm_nonneg (f (b + x + r + 1))]
      simp only [hg]
      nlinarith [sq_nonneg (1 - om PS (b + x + r + 1) / L)]
    calc _ ≤ (∑ r ∈ range H, ‖f (b + x + r + 1) *
          ((1 - om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)‖) ^ 2 := by
          gcongr
      _ ≤ _ := h2
      _ ≤ H * ∑ r ∈ range H, g (b + x + r + 1) := by
          gcongr with r hr; exact h3 r hr
  have hr : ∀ r ∈ range H, ∑ x ∈ range N, g (b + x + r + 1) ≤ ∑ n ∈ Ioc 0 X, g n := by
    intro r hr
    have hr' := mem_range.mp hr
    calc ∑ x ∈ range N, g (b + x + r + 1) = ∑ n ∈ (range N).image (fun x => b + x + r + 1), g n := by
          rw [sum_image (fun x _ y _ h => by omega)]
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn; simp only [mem_image, mem_range, mem_Ioc] at hn ⊢; omega
          · intros; simp only [hg]; positivity
  calc _ ≤ ∑ x ∈ range N, H * ∑ r ∈ range H, g (b + x + r + 1) := sum_le_sum hx
    _ = H * ∑ r ∈ range H, ∑ x ∈ range N, g (b + x + r + 1) := by rw [← mul_sum, sum_comm]
    _ ≤ H * ∑ r ∈ range H, ∑ n ∈ Ioc 0 X, g n := by gcongr with r hr'; exact hr r hr'
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

private lemma E_split (f : ℕ → ℂ) (PS : Finset ℕ) (L α : ℝ) (H N b : ℕ) :
    ∑ x ∈ range N, ‖∑ r ∈ range H, f (b + x + r + 1) * ee (α * r)‖ ^ 2 ≤
    2 * ∑ x ∈ range N, ‖∑ r ∈ range H, f (b + x + r + 1) *
      ((1 - om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)‖ ^ 2 +
    2 * ∑ x ∈ range N, ‖∑ r ∈ range H, f (b + x + r + 1) *
      ((om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)‖ ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum; intro x _
  have e : ∑ r ∈ range H, f (b + x + r + 1) * ee (α * r) =
      ∑ r ∈ range H, f (b + x + r + 1) * ((1 - om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r) +
      ∑ r ∈ range H, f (b + x + r + 1) * ((om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro r _
    push_cast; ring
  rw [e]
  set A := ∑ r ∈ range H, f (b + x + r + 1) * ((1 - om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)
  set B := ∑ r ∈ range H, f (b + x + r + 1) * ((om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)
  have := norm_add_le A B
  have h0 : 0 ≤ ‖A + B‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖A‖ - ‖B‖), norm_nonneg A, norm_nonneg B]

-- PART E6
private lemma exists_primes (Pmin : ℕ) (B : ℝ) :
    ∃ PS : Finset ℕ, (∀ p ∈ PS, p.Prime ∧ Pmin ≤ p) ∧ B ≤ ∑ p ∈ PS, (1 : ℝ) / p := by
  set f : ℕ → ℝ := Set.indicator {p | p.Prime ∧ Pmin ≤ p} (fun n => (1 : ℝ) / n) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => Set.indicator_nonneg (fun _ _ => by positivity) _
  have hns : ¬ Summable f := by
    intro hs
    apply not_summable_one_div_on_primes
    set g : ℕ → ℝ := Set.indicator {p | p.Prime ∧ p < Pmin} (fun n => (1 : ℝ) / n)
    have hg : Summable g := by
      apply summable_of_ne_finset_zero (s := range Pmin)
      intro n hn
      simp only [mem_range, not_lt] at hn
      simp only [g, Set.indicator, Set.mem_ofPred_eq]
      rw [if_neg (by omega)]
    have e : Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) = f + g := by
      ext n
      simp only [f, g, Pi.add_apply, Set.indicator, Set.mem_ofPred_eq]
      by_cases hp : n.Prime
      · by_cases h : Pmin ≤ n
        · rw [if_pos hp, if_pos ⟨hp, h⟩, if_neg (by omega)]; ring
        · rw [if_pos hp, if_neg (by omega), if_pos ⟨hp, by omega⟩]; ring
      · rw [if_neg hp, if_neg (by tauto), if_neg (by tauto)]; ring
    rw [e]; exact hs.add hg
  have : ∃ n, B < ∑ i ∈ range n, f i := by
    by_contra h
    push Not at h
    exact hns (summable_of_sum_range_le hf0 h)
  obtain ⟨n, hn⟩ := this
  refine ⟨(range n).filter (fun p => p.Prime ∧ Pmin ≤ p), fun p hp => (mem_filter.mp hp).2, ?_⟩
  rw [sum_filter]
  refine hn.le.trans (le_of_eq ?_)
  apply sum_congr rfl; intro i _
  simp only [f, Set.indicator, Set.mem_ofPred_eq]
  split_ifs <;> simp_all

private lemma cm_le (m N : ℕ) (c : ℝ) (hc : 0 ≤ c) (hmN : m * m ≤ N) (hcN : c ^ 2 ≤ N) :
    c * m ≤ N := by
  have h1 : ((m * m : ℕ) : ℝ) ≤ N := by exact_mod_cast hmN
  push_cast at h1
  rcases le_or_gt (m : ℝ) c with h | h
  · nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · nlinarith

set_option maxHeartbeats 2000000 in
/-- The minor-arc hypothesis `H2`. -/
private theorem minor_arc_general :
  ∀ e : ℝ, 0 < e → ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∃ M : ℕ, ∀ᶠ N : ℕ in Filter.atTop,
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a * b) = f a * f b) →
    ∀ m : ℕ, M ≤ m → 0 < m → m*m ≤ N → ∀ b : ℕ, b ≤ N → ∀ α : ℝ,
      (∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ Q → (Q : ℝ) < (q : ℝ) * m * |α - (a : ℝ) / q|) →
      (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        f (b+x+r+1) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖^2) ≤
        e * (m : ℝ)^2 * (N : ℝ) := by
  intro e he
  set c : ℝ := 10240 / e with hc
  have hc0 : 0 < c := by positivity
  set Pmin : ℕ := ⌈c⌉₊ + 2 with hPmin
  have hPminr : c ≤ Pmin := by
    have := Nat.le_ceil c; rw [hPmin]; push_cast; linarith
  have hPmin0 : 0 < Pmin := by omega
  obtain ⟨PS, hPS, hLB⟩ := exists_primes Pmin (max (64 / e) 1)
  set L : ℝ := ∑ p ∈ PS, (1 : ℝ) / p with hL
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hLB
  have hL64 : 64 / e ≤ L := (le_max_left _ _).trans hLB
  have hL0 : 0 < L := by linarith
  have hPSp : ∀ p ∈ PS, p.Prime := fun p hp => (hPS p hp).1
  set P : ℕ := PS.sup id + 1 with hP
  have hpP : ∀ p ∈ PS, 0 < p ∧ p ≤ P := fun p hp =>
    ⟨(hPSp p hp).pos, by have := le_sup (f := id) hp; simp only [id] at this; omega⟩
  refine ⟨P, fun Q hQ => ⟨Q, ?_⟩⟩
  have hQ1 : 1 ≤ Q := by omega
  filter_upwards [Filter.eventually_ge_atTop (⌈c ^ 2⌉₊ + ⌈c / 2 * (P + 2)⌉₊ + 2 * PS.card + 4)]
    with N hN
  intro f hf hmul m hm hm0 hmN b hb α hmin
  -- reals
  have hNr : (⌈c ^ 2⌉₊ + ⌈c / 2 * (P + 2)⌉₊ + 2 * PS.card + 4 : ℝ) ≤ N := by exact_mod_cast hN
  have hc2 : c ^ 2 ≤ N := by have := Nat.le_ceil (c ^ 2); linarith [Nat.cast_nonneg (α := ℝ) ⌈c / 2 * (P + 2)⌉₊]
  have hcP : c / 2 * (P + 2) ≤ N := by have := Nat.le_ceil (c / 2 * (P + 2)); linarith [Nat.cast_nonneg (α := ℝ) ⌈c ^ 2⌉₊]
  have hcard : (2 * PS.card : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) ⌈c ^ 2⌉₊, Nat.cast_nonneg (α := ℝ) ⌈c / 2 * (P + 2)⌉₊]
  have hcm : c * m ≤ N := cm_le m N c hc0.le hmN hc2
  have hm2 : 2 * m ≤ N := by
    rcases Nat.lt_or_ge m 2 with h | h
    · have : (4 : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) ⌈c ^ 2⌉₊, Nat.cast_nonneg (α := ℝ) ⌈c / 2 * (P + 2)⌉₊, Nat.cast_nonneg (α := ℝ) PS.card]
      have : 4 ≤ N := by exact_mod_cast this
      omega
    · calc 2 * m ≤ m * m := Nat.mul_le_mul_right m h
        _ ≤ N := hmN
  set H : ℕ := 2 * m with hH
  set X : ℕ := 2 * N + H with hX
  -- the Dirichlet denominator
  obtain ⟨a, q, hQq, hqD, hcop, happ⟩ := minor_denominator α hQ1 (by omega) hmin
  have hqQ : q * Q ≤ m := by
    have := Nat.mul_le_mul_right Q hqD
    exact this.trans (Nat.div_mul_le_self m Q)
  have hβ : (q : ℝ) * |q * α - a| ≤ 1 := by
    have hD : (q : ℝ) ≤ ((m / Q : ℕ) : ℝ) := by exact_mod_cast hqD
    have hD1 : (0 : ℝ) < ((m / Q : ℕ) : ℝ) + 1 := by positivity
    calc (q : ℝ) * |q * α - a| ≤ q * (1 / (((m / Q : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left happ (by positivity)
      _ ≤ 1 := by rw [mul_one_div, div_le_one hD1]; linarith
  have hqP : q * P ≤ q * Q := Nat.mul_le_mul_left q (by omega)
  have e2qP : 2 * q * P = 2 * (q * P) := by ring
  have hker := kernel_bound PS P H q a α hpP (by omega) (by omega) (by omega)
    (by omega) hcop hβ
  -- the block length
  set K : ℕ := X / Pmin + 1 with hK
  have hKp : ∀ p ∈ PS, b + N ≤ p * K := by
    intro p hp
    have h1 : X < Pmin * K := Nat.lt_mul_div_succ X hPmin0
    have h2 : Pmin * K ≤ p * K := Nat.mul_le_mul_right K (hPS p hp).2
    omega
  have hV := V_bound f hf PS P hpP α H K N b hKp (80 * (H : ℝ) ^ 2) (by positivity) hker
  have hEv := Ev_bound f hf hmul PS hPSp hL0 α H N b
  have hEu := Eu_bound f hf PS L α H N b X (by omega)
  have hTK := turan_kubilius PS X hPSp hL0
  have hsplit := E_split f PS L α H N b
  -- rewrite the target
  have etarget : ∀ x r : ℕ, f (b+x+r+1) *
      Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I) =
      f (b + x + r + 1) * ee (α * r) := by
    intro x r; unfold ee; congr 3; ring
  simp_rw [etarget]
  -- numerics
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hNpos : (0 : ℝ) < N := by linarith [hcm, mul_pos hc0 hmr]
  have hXr : (X : ℝ) = 2 * N + 2 * m := by simp only [hX, hH]; push_cast; ring
  have hHr : (H : ℝ) = 2 * m := by simp only [hH]; push_cast; ring
  have hm2r : (2 * m : ℝ) ≤ N := by exact_mod_cast hm2
  have hKr : (K : ℝ) ≤ X / Pmin + 1 := by
    simp only [hK]; push_cast
    have := Nat.cast_div_le (α := ℝ) (m := X) (n := Pmin)
    linarith
  have hPmr : (0 : ℝ) < Pmin := by exact_mod_cast hPmin0
  have hXP : (X : ℝ) / Pmin ≤ e * N / 2560 := by
    rw [div_le_iff₀ hPmr]
    have : (X : ℝ) ≤ 3 * N := by rw [hXr]; linarith
    have h1 : 10240 ≤ e * Pmin := by
      have := mul_le_mul_of_nonneg_left hPminr he.le
      rw [hc, mul_div_cancel₀ _ he.ne'] at this; exact this
    have h2 := mul_le_mul_of_nonneg_right h1 hNpos.le
    linarith
  have hm_small : (2 * m : ℝ) ≤ e * N / 5120 := by
    have : c * m = 10240 / e * m := by rw [hc]
    have h2 : (10240 / e) * m ≤ N := by rw [← this]; exact hcm
    rw [div_mul_eq_mul_div, div_le_iff₀ he] at h2
    linarith
  have hP_small : (P : ℝ) + 2 ≤ e * N / 5120 := by
    have : c / 2 * (P + 2) = 5120 / e * (P + 2) := by rw [hc]; ring
    rw [this, div_mul_eq_mul_div, div_le_iff₀ he] at hcP
    linarith
  have hEu' : ∑ x ∈ range N, ‖∑ r ∈ range H, (f (b + x + r + 1) *
      (1 - om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤ e / 4 * m ^ 2 * N := by
    refine hEu.trans ?_
    have h1 : (H : ℝ) ^ 2 * ∑ n ∈ Ioc 0 X, (1 - om PS n / L) ^ 2 ≤ (H : ℝ) ^ 2 * ((X + 2 * PS.card) / L) :=
      mul_le_mul_of_nonneg_left hTK (by positivity)
    refine h1.trans ?_
    rw [hHr]
    have h2 : (X : ℝ) + 2 * PS.card ≤ 4 * N := by rw [hXr]; linarith
    have h3 : 1 / L ≤ e / 64 := by
      have h4 := (div_le_iff₀ he).mp hL64
      rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    calc (2 * (m : ℝ)) ^ 2 * ((X + 2 * PS.card) / L) = 4 * m ^ 2 * (X + 2 * PS.card) * (1 / L) := by ring
      _ ≤ 4 * m ^ 2 * (4 * N) * (e / 64) := by gcongr
      _ = e / 4 * m ^ 2 * N := by ring
  have hEv' : ∑ x ∈ range N, ‖∑ r ∈ range H, (f (b + x + r + 1) *
      (om PS (b + x + r + 1) / L : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤ e / 4 * m ^ 2 * N := by
    refine hEv.trans ?_
    have h1 : (1 / L) * ∑ p ∈ PS, (p : ℝ) * ∑ x ∈ range N, ‖zp f α H p (b + x)‖ ^ 2 ≤
        (1 / L) * (80 * (H : ℝ) ^ 2 * (K + H + P + 1)) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    refine h1.trans ?_
    have hL' : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
    have hsum : (K : ℝ) + H + P + 1 ≤ e * N / 1280 := by
      rw [hHr]; linarith
    calc (1 / L) * (80 * (H : ℝ) ^ 2 * (K + H + P + 1)) ≤ 1 * (80 * (H : ℝ) ^ 2 * (K + H + P + 1)) := by
          gcongr
      _ ≤ 1 * (80 * (H : ℝ) ^ 2 * (e * N / 1280)) := by gcongr
      _ = e / 4 * m ^ 2 * N := by rw [hHr]; ring
  calc _ ≤ _ := hsplit
    _ ≤ 2 * (e / 4 * m ^ 2 * N) + 2 * (e / 4 * m ^ 2 * N) := by gcongr
    _ = e * m ^ 2 * N := by ring



private lemma ee_div_eq_of_modEq {q : ℕ} (hq : 0 < q) (a : ℤ) {m n : ℕ}
    (h : m ≡ n [MOD q]) :
    ee ((a : ℝ) * m / q) = ee ((a : ℝ) * n / q) := by
  have hmod : (q : ℤ) ∣ ((m : ℤ) - n) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h.symm)
  obtain ⟨k, hk⟩ := hmod
  have hqr : (q : ℝ) ≠ 0 := by positivity
  have heq : (a : ℝ) * m / q = (a : ℝ) * n / q + ((a * k : ℤ) : ℝ) := by
    have hk' : (m : ℝ) - n = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
    have hm' : (m : ℝ) = (n : ℝ) + (q : ℝ) * (k : ℝ) := by linarith
    push_cast
    rw [hm']
    field_simp
  rw [heq, ee_add, ee_int, mul_one]

private lemma norm_ee_sub_one_le (t : ℝ) : ‖ee t - 1‖ ≤ 2 * Real.pi * |t| := by
  have h1 : ee t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold ee; rw [mul_comm]
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one]
  have h2 : |Real.sin (2 * Real.pi * t / 2)| ≤ |2 * Real.pi * t / 2| := Real.abs_sin_le_abs
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  calc |(2 : ℝ)| * |Real.sin (2 * Real.pi * t / 2)|
      ≤ 2 * |2 * Real.pi * t / 2| := by norm_num; linarith
    _ = 2 * Real.pi * |t| := by
        rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring, abs_mul, abs_of_nonneg hpi]
        ring

private lemma norm_ee_sub_ee_le (s t : ℝ) : ‖ee s - ee t‖ ≤ 2 * Real.pi * |s - t| := by
  have h : ee s - ee t = ee t * (ee (s - t) - 1) := by
    rw [mul_sub, mul_one, ← ee_add]; ring_nf
  rw [h, norm_mul, norm_ee, one_mul]
  exact norm_ee_sub_one_le (s - t)

/- ### 1. Dirichlet character expansion of `ee (a * m / q')` -/

/-- Expand `ee (a * m / q')` for `gcd(m, q') = 1` as a linear combination of Dirichlet
    characters modulo `q'` with coefficients of norm at most `1`. -/
private lemma fourier_exp_dirichlet_char (q' : ℕ) (hq' : 0 < q') (a : ℤ) :
    ∃ c : DirichletCharacter ℂ q' → ℂ,
      (∀ χ, ‖c χ‖ ≤ 1) ∧
      ∀ m : ℕ, Nat.Coprime m q' →
        ee ((a : ℝ) * m / q') = ∑ χ : DirichletCharacter ℂ q', c χ * χ (m : ZMod q') := by
  have : NeZero q' := ⟨hq'.ne'⟩
  have hphi_pos : 0 < Nat.totient q' := Nat.totient_pos.mpr hq'
  have hphiR : (0 : ℝ) < Nat.totient q' := by exact_mod_cast hphi_pos
  have hphi_ne : (Nat.totient q' : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  refine ⟨fun χ => (1 / (Nat.totient q' : ℂ)) *
      ∑ u : (ZMod q')ˣ, χ (u : ZMod q')⁻¹ *
        ee ((a : ℝ) * (u : ZMod q').val / q'), ?_, ?_⟩
  · intro χ
    rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
    calc (Nat.totient q' : ℝ)⁻¹ *
          ‖∑ u : (ZMod q')ˣ, χ (u : ZMod q')⁻¹ *
            ee ((a : ℝ) * (u : ZMod q').val / q')‖
        ≤ (Nat.totient q' : ℝ)⁻¹ *
          ∑ u : (ZMod q')ˣ, ‖χ (u : ZMod q')⁻¹ *
            ee ((a : ℝ) * (u : ZMod q').val / q')‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (Nat.totient q' : ℝ)⁻¹ * ∑ _u : (ZMod q')ˣ, (1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum; intro u _
          rw [norm_mul, norm_ee, mul_one]
          have hinv_u : ((u : ZMod q')⁻¹) = ((u⁻¹ : (ZMod q')ˣ) : ZMod q') := by
            simp [ZMod.inv_coe_unit]
          have hpow : ‖χ (u : ZMod q')⁻¹‖ ^ (Fintype.card (ZMod q')ˣ) = 1 := by
            rw [hinv_u, ← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
              Units.val_one, map_one, norm_one]
          exact (pow_le_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hpow.le
      _ = 1 := by
          rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ hphiR.ne'
  · intro m hm
    let v : (ZMod q')ˣ := ZMod.unitOfCoprime m hm
    have hv : (v : ZMod q') = (m : ZMod q') := ZMod.coe_unitOfCoprime m hm
    rw [← hv]
    have hsimp : ∑ χ : DirichletCharacter ℂ q',
        ((1 / (Nat.totient q' : ℂ)) *
          ∑ u : (ZMod q')ˣ, χ (u : ZMod q')⁻¹ *
            ee ((a : ℝ) * (u : ZMod q').val / q')) * χ (v : ZMod q') =
        (1 / (Nat.totient q' : ℂ)) *
          ∑ u : (ZMod q')ˣ,
            ee ((a : ℝ) * (u : ZMod q').val / q') *
              ∑ χ : DirichletCharacter ℂ q', χ (u : ZMod q')⁻¹ * χ (v : ZMod q') := by
      calc ∑ χ : DirichletCharacter ℂ q',
            (1 / (Nat.totient q' : ℂ)) *
              (∑ u : (ZMod q')ˣ, χ (u : ZMod q')⁻¹ *
                ee ((a : ℝ) * (u : ZMod q').val / q')) * χ (v : ZMod q')
          = (1 / (Nat.totient q' : ℂ)) *
              ∑ χ : DirichletCharacter ℂ q',
                ∑ u : (ZMod q')ˣ,
                  ee ((a : ℝ) * (u : ZMod q').val / q') *
                    (χ (u : ZMod q')⁻¹ * χ (v : ZMod q')) := by
              rw [mul_sum]; apply sum_congr rfl; intro χ _
              rw [mul_assoc, sum_mul, mul_sum, mul_sum]
              apply sum_congr rfl; intro u _; ring
        _ = _ := by
              congr 1; rw [sum_comm]
              apply sum_congr rfl; intro u _; rw [mul_sum]
    rw [hsimp]
    have hinner : ∀ u : (ZMod q')ˣ,
        ∑ χ : DirichletCharacter ℂ q', χ (u : ZMod q')⁻¹ * χ (v : ZMod q') =
          if u = v then (Nat.totient q' : ℂ) else 0 := by
      intro u
      have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod q')
      simpa only [Units.val_inj] using this
    rw [sum_congr rfl fun u _ => by rw [hinner u]]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    have hmod : (v : ZMod q').val ≡ m [MOD q'] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, hv]
    rw [ee_div_eq_of_modEq hq' a hmod]
    field_simp

/- ### 2. Non-pretentiousness preserved under twisting by a fixed Dirichlet character -/

private lemma nonpret_mul_char (K : ℝ) (q' : ℕ) (hq' : 0 < q')
    (χ : DirichletCharacter ℂ q') :
    ∀ᶠ X : ℕ in atTop,
      ∀ f : ℕ → ℂ,
      (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
        ∀ η : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
        K ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \
          ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)),
          (1 - (f p * conj (η (p : ZMod q) *
            Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
      (∀ q₁ : ℕ, 0 < q₁ → (q₁ : ℝ) ≤ (Real.log X) ^ (1 / 126 : ℝ) →
        ∀ ψ : DirichletCharacter ℂ q₁, ∀ t : ℝ, |t| ≤ X →
        K ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \
          ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)),
          (1 - ((f p * χ (p : ZMod q')) * conj (ψ (p : ZMod q₁) *
            Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) := by
  have : NeZero q' := ⟨hq'.ne'⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgap_pos : (0 : ℝ) < (1 / 125 : ℝ) - (1 / 126 : ℝ) := by norm_num
  have hq_ev : ∀ᶠ X : ℕ in atTop,
      (q' : ℝ) * (Real.log (X : ℝ)) ^ (1 / 126 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) := by
    have hpow : Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ ((1 / 125 : ℝ) - (1 / 126 : ℝ)))
        atTop atTop :=
      (tendsto_rpow_atTop hgap_pos).comp hlog
    filter_upwards [hlog.eventually_ge_atTop 1, hpow.eventually_ge_atTop (q' : ℝ)] with X hL hP
    have hpos : 0 < Real.log (X : ℝ) := by linarith
    calc (q' : ℝ) * (Real.log (X : ℝ)) ^ (1 / 126 : ℝ)
        ≤ (Real.log (X : ℝ)) ^ ((1 / 125 : ℝ) - (1 / 126 : ℝ)) *
            (Real.log (X : ℝ)) ^ (1 / 126 : ℝ) :=
          mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hpos.le _)
      _ = (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) := by
          rw [← Real.rpow_add hpos]; ring_nf
  have hY_ev : ∀ᶠ X : ℕ in atTop,
      (q' : ℝ) ≤ Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) := by
    have hexp : Tendsto (fun X : ℕ => Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hlog)
    exact hexp.eventually_ge_atTop (q' : ℝ)
  filter_upwards [hq_ev, hY_ev] with X hqX hYX
  intro f hf q₁ hq₁ hq₁X ψ t htX
  have : NeZero q₁ := ⟨hq₁.ne'⟩
  have hprod_pos : 0 < q₁ * q' := Nat.mul_pos hq₁ hq'
  have hprod_le : ((q₁ * q' : ℕ) : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) := by
    rw [Nat.cast_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left hq₁X (Nat.cast_nonneg q')).trans hqX
  let η : DirichletCharacter ℂ (q₁ * q') :=
    DirichletCharacter.changeLevel (Nat.dvd_mul_right q₁ q') ψ *
    DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q₁) (χ⁻¹)
  refine (hf (q₁ * q') hprod_pos hprod_le η t htX).trans_eq ?_
  apply sum_congr rfl
  intro p hp
  have hmem1 := (mem_sdiff.mp hp).1
  have hmem2 := (mem_sdiff.mp hp).2
  have hprime : p.Prime := (mem_filter.mp hmem1).2
  have hp_gt : ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊ < p := by
    by_contra hle; push Not at hle
    exact hmem2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, hle⟩, hprime⟩)
  have hq'lt : q' < p := by
    have : (q' : ℝ) < (p : ℝ) := by
      calc (q' : ℝ) ≤ Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) := hYX
        _ < (⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        _ ≤ (p : ℝ) := by exact_mod_cast hp_gt
    exact_mod_cast this
  have hcop : Nat.Coprime p q' := hprime.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd hq' hd; omega
  have hu' : IsUnit (p : ZMod q') := (ZMod.isUnit_iff_coprime p q').mpr hcop
  have hconjχ : χ (p : ZMod q') = conj ((χ⁻¹ : DirichletCharacter ℂ q') (p : ZMod q')) := by
    obtain ⟨u, hu⟩ := hu'
    have hpow : ‖(χ⁻¹ : DirichletCharacter ℂ q') (u : ZMod q')‖ ^ (Fintype.card (ZMod q')ˣ) = 1 := by
      rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
        Units.val_one, map_one, norm_one]
    have hnorm : ‖(χ⁻¹ : DirichletCharacter ℂ q') (p : ZMod q')‖ = 1 := by
      rw [← hu]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hpow
    have hmul1 : χ (p : ZMod q') * (χ⁻¹ : DirichletCharacter ℂ q') (p : ZMod q') = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (hu ▸ u.isUnit)]
    have hmul2 : conj ((χ⁻¹ : DirichletCharacter ℂ q') (p : ZMod q')) *
        (χ⁻¹ : DirichletCharacter ℂ q') (p : ZMod q') = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hmul2) (hmul1.trans hmul2.symm)
  have hη : η (p : ZMod (q₁ * q')) =
      ψ (p : ZMod q₁) * (χ⁻¹ : DirichletCharacter ℂ q') (p : ZMod q') := by
    by_cases hp1 : Nat.Coprime p q₁
    · have hpprod : Nat.Coprime p (q₁ * q') := hp1.mul_right hcop
      change (DirichletCharacter.changeLevel (Nat.dvd_mul_right q₁ q') ψ *
        DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q₁) (χ⁻¹)) (p : ZMod (q₁ * q')) = _
      rw [MulChar.mul_apply]
      have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ (Nat.dvd_mul_right q₁ q')
        (ZMod.unitOfCoprime p hpprod)
      have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd (χ⁻¹) (Nat.dvd_mul_left q' q₁)
        (ZMod.unitOfCoprime p hpprod)
      simp only [ZMod.coe_unitOfCoprime] at h1 h2
      rw [h1, h2, ZMod.cast_natCast (Nat.dvd_mul_right q₁ q'),
        ZMod.cast_natCast (Nat.dvd_mul_left q' q₁)]
    · have hnu1 : ¬ IsUnit (p : ZMod q₁) := by rwa [ZMod.isUnit_iff_coprime]
      have hnuprod : ¬ IsUnit (p : ZMod (q₁ * q')) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc; exact hp1 (hc.coprime_dvd_right (Nat.dvd_mul_right q₁ q'))
      rw [MulChar.map_nonunit _ hnuprod, MulChar.map_nonunit _ hnu1, zero_mul]
  congr 3
  rw [hη, hconjχ, map_mul, map_mul, map_mul]
  ring

/- ### 3. Major-arc phase replacement -/

private lemma major_arc_phase_replace (α : ℝ) (a : ℤ) (q m Q h r : ℕ)
    (hq : 0 < q) (hm : 0 < m)
    (hβ : |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * m))
    (hr : r < h) :
    ‖ee (α * r) - ee (((a : ℝ) / q) * r)‖ ≤ 2 * Real.pi * (Q : ℝ) * (h : ℝ) / (m : ℝ) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  calc ‖ee (α * r) - ee (((a : ℝ) / q) * r)‖
      ≤ 2 * Real.pi * |α * r - ((a : ℝ) / q) * r| := norm_ee_sub_ee_le _ _
    _ = 2 * Real.pi * |α - (a : ℝ) / q| * (r : ℝ) := by
        rw [show α * r - (a : ℝ) / q * r = (α - a / q) * r by ring,
          abs_mul, abs_of_nonneg (a := (r : ℝ)) (Nat.cast_nonneg r)]
        ring
    _ ≤ 2 * Real.pi * ((Q : ℝ) / ((q : ℝ) * m)) * (h : ℝ) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hβ (by positivity)
        · exact_mod_cast hr.le
        · exact Nat.cast_nonneg r
        · positivity
    _ ≤ 2 * Real.pi * (Q : ℝ) * (h : ℝ) / (m : ℝ) := by
        have h1 : (Q : ℝ) / ((q : ℝ) * m) ≤ (Q : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg Q) hmR (by nlinarith)
        calc 2 * Real.pi * ((Q : ℝ) / ((q : ℝ) * m)) * (h : ℝ)
            ≤ 2 * Real.pi * ((Q : ℝ) / (m : ℝ)) * (h : ℝ) := by
              gcongr
          _ = 2 * Real.pi * (Q : ℝ) * (h : ℝ) / (m : ℝ) := by ring

private lemma sum_major_arc_phase_replace (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (α : ℝ) (a : ℤ) (q m Q h v : ℕ) (hq : 0 < q) (hm : 0 < m)
    (hβ : |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * m)) :
    ‖∑ r ∈ range h, f (v + r + 1) * ee (α * r)‖ ≤
      ‖∑ r ∈ range h, f (v + r + 1) * ee (((a : ℝ) / q) * r)‖ +
        2 * Real.pi * (Q : ℝ) * (h : ℝ) ^ 2 / (m : ℝ) := by
  have hdiff : ∑ r ∈ range h, f (v + r + 1) * ee (α * r) =
      (∑ r ∈ range h, f (v + r + 1) * ee (((a : ℝ) / q) * r)) +
        ∑ r ∈ range h, f (v + r + 1) * (ee (α * r) - ee (((a : ℝ) / q) * r)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro r _; ring
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  gcongr
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r ∈ range h, ‖f (v + r + 1) * (ee (α * r) - ee (((a : ℝ) / q) * r))‖
      ≤ ∑ _r ∈ range h, 2 * Real.pi * (Q : ℝ) * (h : ℝ) / (m : ℝ) := by
        apply sum_le_sum; intro r hr
        rw [norm_mul]
        calc ‖f (v + r + 1)‖ * ‖ee (α * r) - ee (((a : ℝ) / q) * r)‖
            ≤ 1 * (2 * Real.pi * (Q : ℝ) * (h : ℝ) / (m : ℝ)) :=
              mul_le_mul (hf _)
                (major_arc_phase_replace α a q m Q h r hq hm hβ (mem_range.mp hr))
                (norm_nonneg _) (by norm_num)
          _ = _ := one_mul _
    _ = 2 * Real.pi * (Q : ℝ) * (h : ℝ) ^ 2 / (m : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
private noncomputable def ePhase (α : ℝ) (r : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)

private lemma norm_ePhase (α : ℝ) (r : ℕ) : ‖ePhase α r‖ = 1 := by
  unfold ePhase
  exact Complex.norm_exp_ofReal_mul_I _

private lemma ePhase_add (α : ℝ) (r s : ℕ) : ePhase α (r + s) = ePhase α r * ePhase α s := by
  simp only [ePhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `‖exp(i t) - 1‖ ≤ |t|` for all real `t`. -/
private lemma norm_exp_I_mul_ofReal_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have h : Complex.exp ((t : ℂ) * Complex.I) - 1 =
      ∫ u in (0 : ℝ)..t, (Complex.I * Complex.exp ((u : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I))
      (f' := fun u : ℝ => Complex.I * Complex.exp ((u : ℂ) * Complex.I))]
    · simp
    · intro u _
      have hd : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
      simpa [mul_comm] using hd.cexp
    · exact (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
  rw [h]
  calc
    ‖∫ u in (0 : ℝ)..t, Complex.I * Complex.exp ((u : ℂ) * Complex.I)‖
      ≤ 1 * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => by
        simp [Complex.norm_exp_ofReal_mul_I])
    _ = |t| := by simp

/-- Lipschitz bound for `e(α r)` in the frequency `α`. -/
private lemma norm_ePhase_sub_le (α β : ℝ) (r : ℕ) :
    ‖ePhase α r - ePhase β r‖ ≤ 2 * Real.pi * |α - β| * (r : ℝ) := by
  have hfac : ePhase α r - ePhase β r =
      ePhase β r * (Complex.exp ((2 * Real.pi * (α - β) * (r : ℝ) : ℝ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one]
    congr 1
    simp only [ePhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfac, norm_mul, norm_ePhase, one_mul]
  calc
    ‖Complex.exp ((2 * Real.pi * (α - β) * (r : ℝ) : ℝ) * Complex.I) - 1‖
      ≤ |2 * Real.pi * (α - β) * (r : ℝ)| := norm_exp_I_mul_ofReal_sub_one_le _
    _ = 2 * Real.pi * |α - β| * (r : ℝ) := by
        simp [abs_mul, abs_of_pos Real.pi_pos]

/-- Perturbing the frequency `α` to `β` in a length-`L` sum costs at most `2π |α - β| L²`. -/
private lemma norm_sum_ePhase_sub_le (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (α β : ℝ) (L : ℕ) :
    ‖∑ r ∈ range L, g r * ePhase α r‖ ≤
      ‖∑ r ∈ range L, g r * ePhase β r‖ + 2 * Real.pi * |α - β| * (L : ℝ) ^ 2 := by
  have hdiff : (∑ r ∈ range L, g r * ePhase α r) =
      (∑ r ∈ range L, g r * ePhase β r) +
      ∑ r ∈ range L, g r * (ePhase α r - ePhase β r) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  calc
    ‖∑ r ∈ range L, g r * (ePhase α r - ePhase β r)‖
      ≤ ∑ r ∈ range L, ‖g r‖ * ‖ePhase α r - ePhase β r‖ := by
        simpa only [norm_mul] using norm_sum_le (range L) (fun r => g r * (ePhase α r - ePhase β r))
    _ ≤ ∑ r ∈ range L, 2 * Real.pi * |α - β| * (L : ℝ) := by
        refine sum_le_sum fun r hr => ?_
        have hrL : (r : ℝ) ≤ (L : ℝ) := by exact_mod_cast (mem_range.mp hr).le
        have h1 : ‖g r‖ * ‖ePhase α r - ePhase β r‖ ≤ 1 * ‖ePhase α r - ePhase β r‖ :=
          mul_le_mul_of_nonneg_right (hg r) (norm_nonneg _)
        rw [one_mul] at h1
        exact h1.trans ((norm_ePhase_sub_le α β r).trans
          (mul_le_mul_of_nonneg_left hrL (by positivity)))
    _ = 2 * Real.pi * |α - β| * (L : ℝ) ^ 2 := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring

/-- Task 1: Averaged block splitting reducing length-`L` sums to length-`h` sums on `range (2*X)`. -/
private lemma block_split_l1 (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (X L h : ℕ) (hh : 0 < h) (hLX : L ≤ X) :
    (∑ v ∈ range X, ‖∑ r ∈ range L, g (v + r)‖) ≤
      ((L : ℝ) / (h : ℝ)) * (∑ v ∈ range (2 * X), ‖∑ r ∈ range h, g (v + r)‖) +
        (h : ℝ) * (X : ℝ) := by
  have hpt (v : ℕ) :
      ‖∑ r ∈ range L, g (v + r)‖ ≤
        (∑ j ∈ range (L / h), ‖∑ r ∈ range h, g (v + j * h + r)‖) + (h : ℝ) := by
    set q := L / h
    set rem := L % h
    have hL : L = q * h + rem := by
      simpa only [q, rem, Nat.mul_comm h (L / h)] using (Nat.div_add_mod L h).symm
    have hfull : ∀ m : ℕ,
        ‖∑ r ∈ range (m * h), g (v + r)‖ ≤
          ∑ j ∈ range m, ‖∑ r ∈ range h, g (v + j * h + r)‖ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, sum_range_add, sum_range_succ]
        refine (norm_add_le _ _).trans (add_le_add ih ?_)
        have heq : (∑ r ∈ range h, g (v + (m * h + r))) = ∑ r ∈ range h, g (v + m * h + r) := by
          refine sum_congr rfl fun r _ => ?_
          rw [Nat.add_assoc]
        rw [heq]
    have hrem : ‖∑ r ∈ range rem, g (v + (q * h + r))‖ ≤ (h : ℝ) := by
      calc
        ‖∑ r ∈ range rem, g (v + (q * h + r))‖
          ≤ ∑ r ∈ range rem, ‖g (v + (q * h + r))‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ range rem, (1 : ℝ) := sum_le_sum fun r _ => hg _
        _ = (rem : ℝ) := by simp
        _ ≤ (h : ℝ) := by exact_mod_cast (Nat.mod_lt L hh).le
    rw [hL, sum_range_add]
    exact (norm_add_le _ _).trans (add_le_add (hfull q) hrem)
  have h1 : (∑ v ∈ range X, ‖∑ r ∈ range L, g (v + r)‖) ≤
      (∑ j ∈ range (L / h), ∑ v ∈ range X, ‖∑ r ∈ range h, g (v + j * h + r)‖) +
        (h : ℝ) * (X : ℝ) := by
    calc
      (∑ v ∈ range X, ‖∑ r ∈ range L, g (v + r)‖)
        ≤ ∑ v ∈ range X, ((∑ j ∈ range (L / h), ‖∑ r ∈ range h, g (v + j * h + r)‖) + (h : ℝ)) :=
          sum_le_sum fun v _ => hpt v
      _ = (∑ v ∈ range X, ∑ j ∈ range (L / h), ‖∑ r ∈ range h, g (v + j * h + r)‖) +
            (h : ℝ) * (X : ℝ) := by simp [sum_add_distrib, mul_comm]
      _ = _ := by rw [sum_comm]
  have hshift (j : ℕ) (hj : j ∈ range (L / h)) :
      (∑ v ∈ range X, ‖∑ r ∈ range h, g (v + j * h + r)‖) ≤
        ∑ v ∈ range (2 * X), ‖∑ r ∈ range h, g (v + r)‖ := by
    have hjh : j * h ≤ X := by
      have hj' : j < L / h := mem_range.mp hj
      have hmul : j * h ≤ (L / h) * h := Nat.mul_le_mul_right h hj'.le
      have hLh : (L / h) * h ≤ L := by simpa only [Nat.mul_comm] using Nat.mul_div_le L h
      omega
    have hre : (∑ v ∈ range X, ‖∑ r ∈ range h, g (v + j * h + r)‖) =
        ∑ v ∈ range X, ‖∑ r ∈ range h, g ((j * h + v) + r)‖ := by
      refine sum_congr rfl fun v _ => congrArg norm (sum_congr rfl fun r _ => ?_)
      congr 1
      omega
    rw [hre]
    calc
      (∑ v ∈ range X, ‖∑ r ∈ range h, g ((j * h + v) + r)‖)
        ≤ ∑ w ∈ range (j * h + X), ‖∑ r ∈ range h, g (w + r)‖ := by
          rw [sum_range_add]
          exact le_add_of_nonneg_left (sum_nonneg fun _ _ => norm_nonneg _)
      _ ≤ ∑ w ∈ range (2 * X), ‖∑ r ∈ range h, g (w + r)‖ :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => norm_nonneg _)
  have hsumj : (∑ j ∈ range (L / h), ∑ v ∈ range X, ‖∑ r ∈ range h, g (v + j * h + r)‖) ≤
      ((L : ℝ) / (h : ℝ)) * (∑ v ∈ range (2 * X), ‖∑ r ∈ range h, g (v + r)‖) := by
    have hqle : ((L / h : ℕ) : ℝ) ≤ (L : ℝ) / (h : ℝ) := by
      have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
      apply (le_div_iff₀ hhR).mpr
      exact_mod_cast (show (L / h) * h ≤ L by simpa only [Nat.mul_comm] using Nat.mul_div_le L h)
    calc
      (∑ j ∈ range (L / h), ∑ v ∈ range X, ‖∑ r ∈ range h, g (v + j * h + r)‖)
        ≤ ∑ _j ∈ range (L / h), (∑ v ∈ range (2 * X), ‖∑ r ∈ range h, g (v + r)‖) :=
          sum_le_sum hshift
      _ = ((L / h : ℕ) : ℝ) * (∑ v ∈ range (2 * X), ‖∑ r ∈ range h, g (v + r)‖) := by
          simp [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ((L : ℝ) / (h : ℝ)) * (∑ v ∈ range (2 * X), ‖∑ r ∈ range h, g (v + r)‖) :=
          mul_le_mul_of_nonneg_right hqle (sum_nonneg fun _ _ => norm_nonneg _)
  linarith

/-- Task 4: Splitting `range (2*X)` into truncated `[0, X)` and shifted `[X, 2X)` with boundary error `≤ h^2`. -/
private lemma range_2X_split_l1 (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (X h : ℕ) :
    (∑ v ∈ range (2 * X), ‖∑ r ∈ range h, g (v + r)‖) ≤
      (∑ v ∈ range X, ‖∑ r ∈ range h, if v + r < X then g (v + r) else 0‖) +
        (∑ v ∈ range X, ‖∑ r ∈ range h, g (X + v + r)‖) + (h : ℝ) ^ 2 := by
  have hsplit : (∑ v ∈ range (2 * X), ‖∑ r ∈ range h, g (v + r)‖) =
      (∑ v ∈ range X, ‖∑ r ∈ range h, g (v + r)‖) +
        (∑ v ∈ range X, ‖∑ r ∈ range h, g (X + v + r)‖) := by
    rw [show 2 * X = X + X by omega, sum_range_add]
  have htrunc (v : ℕ) :
      ‖∑ r ∈ range h, g (v + r)‖ ≤
        ‖∑ r ∈ range h, if v + r < X then g (v + r) else 0‖ +
          if X ≤ v + h then (h : ℝ) else 0 := by
    by_cases hv : v + h ≤ X
    · have heq : (∑ r ∈ range h, g (v + r)) =
          ∑ r ∈ range h, if v + r < X then g (v + r) else 0 := by
        refine sum_congr rfl fun r hr => ?_
        have hr' : r < h := mem_range.mp hr
        simp [show v + r < X by omega]
      rw [heq]
      split_ifs <;> linarith [show (0 : ℝ) ≤ h by positivity]
    · have hv' : X ≤ v + h := by omega
      simp only [hv', if_true]
      have hdecomp : (∑ r ∈ range h, g (v + r)) =
          (∑ r ∈ range h, if v + r < X then g (v + r) else 0) +
            ∑ r ∈ range h, if v + r < X then 0 else g (v + r) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun r _ => by split_ifs <;> simp
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      calc
        ‖∑ r ∈ range h, if v + r < X then 0 else g (v + r)‖
          ≤ ∑ r ∈ range h, ‖if v + r < X then (0 : ℂ) else g (v + r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ range h, (1 : ℝ) := by
            refine sum_le_sum fun r _ => ?_
            split_ifs
            · simp
            · exact hg _
        _ = (h : ℝ) := by simp
  have hcard_bd : ((range X).filter (fun v => X ≤ v + h)).card ≤ h := by
    have hsub : (range X).filter (fun v => X ≤ v + h) ⊆ Ico (X - h) X := by
      intro v hv
      obtain ⟨hvr, hvh⟩ := mem_filter.mp hv
      exact mem_Ico.mpr ⟨by omega, mem_range.mp hvr⟩
    exact (card_le_card hsub).trans (by simp; omega)
  have hbd_sum : (∑ v ∈ range X, if X ≤ v + h then (h : ℝ) else 0) ≤ (h : ℝ) ^ 2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (((range X).filter (fun v => X ≤ v + h)).card : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast hcard_bd
    nlinarith [show (0 : ℝ) ≤ h by positivity]
  have hfirst : (∑ v ∈ range X, ‖∑ r ∈ range h, g (v + r)‖) ≤
      (∑ v ∈ range X, ‖∑ r ∈ range h, if v + r < X then g (v + r) else 0‖) + (h : ℝ) ^ 2 := by
    calc
      (∑ v ∈ range X, ‖∑ r ∈ range h, g (v + r)‖)
        ≤ ∑ v ∈ range X, (‖∑ r ∈ range h, if v + r < X then g (v + r) else 0‖ +
            if X ≤ v + h then (h : ℝ) else 0) := sum_le_sum fun v _ => htrunc v
      _ = (∑ v ∈ range X, ‖∑ r ∈ range h, if v + r < X then g (v + r) else 0‖) +
            ∑ v ∈ range X, if X ≤ v + h then (h : ℝ) else 0 := sum_add_distrib
      _ ≤ _ := add_le_add le_rfl hbd_sum
  linarith

/-- Task 2: Cauchy–Schwarz `L¹` bound from `L²` bound on `range N`. -/
private lemma cs_l1_of_l2 (S : ℕ → ℂ) (N : ℕ) (e L : ℝ) (he : 0 ≤ e) (hL : 0 ≤ L)
    (hL2 : (∑ x ∈ range N, ‖S x‖ ^ 2) ≤ e ^ 2 * L ^ 2 * (N : ℝ)) :
    (∑ x ∈ range N, ‖S x‖) ≤ e * L * (N : ℝ) := by
  have hCS : (∑ x ∈ range N, ‖S x‖) ^ 2 ≤
      (∑ _x ∈ range N, (1 : ℝ) ^ 2) * (∑ x ∈ range N, ‖S x‖ ^ 2) := by
    simpa only [one_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) (fun x => ‖S x‖)
  have hones : (∑ _x ∈ range N, (1 : ℝ) ^ 2) = (N : ℝ) := by simp
  rw [hones] at hCS
  have hsq : (∑ x ∈ range N, ‖S x‖) ^ 2 ≤ (e * L * (N : ℝ)) ^ 2 := by
    calc
      (∑ x ∈ range N, ‖S x‖) ^ 2 ≤ (N : ℝ) * (e ^ 2 * L ^ 2 * (N : ℝ)) :=
        hCS.trans (mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg N))
      _ = (e * L * (N : ℝ)) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Task 3: Split an `e(a n / q)`-weighted multiplicative short sum by `d = gcd(n, q)` with error `≤ τ(q)`. -/
private lemma gcd_split_sum (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hmul : ∀ x y, f (x * y) = f x * f y)
    (q h v : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    ‖(∑ r ∈ range h, f (v + r + 1) *
        Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * ((v + r + 1 : ℕ) : ℝ) : ℝ) * Complex.I)) -
      (∑ d ∈ q.divisors, f d *
        ∑ r' ∈ range (h / d),
          if Nat.Coprime (v / d + r' + 1) (q / d) then
            f (v / d + r' + 1) *
              Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                ((v / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
          else 0)‖ ≤ (q.divisors.card : ℝ) := by
  let term (n : ℕ) : ℂ :=
    f n * Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * (n : ℝ) : ℝ) * Complex.I)
  have hpart : (∑ r ∈ range h, term (v + r + 1)) =
      ∑ d ∈ q.divisors, ∑ r ∈ (range h).filter (fun r => Nat.gcd (v + r + 1) q = d),
        term (v + r + 1) := by
    symm
    refine sum_fiberwise_of_maps_to ?_ _
    intro r _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right (v + r + 1) q, by omega⟩
  have hfib (d : ℕ) (hd : d ∈ q.divisors) :
      (∑ r ∈ (range h).filter (fun r => Nat.gcd (v + r + 1) q = d), term (v + r + 1)) =
        f d * ∑ r' ∈ range ((v + h) / d - v / d),
          if Nat.Coprime (v / d + r' + 1) (q / d) then
            f (v / d + r' + 1) *
              Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                ((v / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
          else 0 := by
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    let S := (range ((v + h) / d - v / d)).filter (fun r' => Nat.Coprime (v / d + r' + 1) (q / d))
    have hbij : (∑ r ∈ (range h).filter (fun r => Nat.gcd (v + r + 1) q = d), term (v + r + 1)) =
        ∑ r' ∈ S, term (d * (v / d + r' + 1)) := by
      refine Finset.sum_bij'
        (fun r _ => (v + r + 1) / d - (v / d + 1))
        (fun r' _ => d * (v / d + r' + 1) - (v + 1))
        ?_ ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hrh, hgcd⟩ := mem_filter.mp hr
        have hrh' : r < h := mem_range.mp hrh
        have hdr : d ∣ v + r + 1 := hgcd ▸ Nat.gcd_dvd_left (v + r + 1) q
        obtain ⟨m, hm⟩ := hdr
        have hm_gt : v / d < m := by
          by_contra hle
          push Not at hle
          have : d * m ≤ d * (v / d) := Nat.mul_le_mul_left d hle
          have : d * (v / d) ≤ v := Nat.mul_div_le v d
          omega
        have hm_le : m ≤ (v + h) / d :=
          (Nat.le_div_iff_mul_le hdpos).mpr (by rw [Nat.mul_comm]; omega)
        have hdiv_eq : (v + r + 1) / d = m := by rw [hm, Nat.mul_div_right m hdpos]
        have hcop : Nat.Coprime m (q / d) := by
          obtain ⟨q', hq'⟩ := hdvd
          have hqdiv : q / d = q' := by rw [hq', Nat.mul_div_right q' hdpos]
          rw [hqdiv]
          rw [hm, hq', Nat.gcd_mul_left] at hgcd
          exact Nat.eq_of_mul_eq_mul_left hdpos (by simpa using hgcd)
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        rw [show v / d + ((v + r + 1) / d - (v / d + 1)) + 1 = m by omega]
        exact hcop
      · intro r' hr'
        obtain ⟨hr'l, hcop⟩ := mem_filter.mp hr'
        have hr'lt : r' < (v + h) / d - v / d := mem_range.mp hr'l
        set m := v / d + r' + 1
        have hm_gt : v < d * m := by
          have := Nat.mod_lt v hdpos
          have := Nat.div_add_mod v d
          have : d * (v / d + 1) ≤ d * m := Nat.mul_le_mul_left d (by omega)
          nlinarith
        have hm_le : d * m ≤ v + h := by
          have : m ≤ (v + h) / d := by omega
          calc d * m ≤ d * ((v + h) / d) := Nat.mul_le_mul_left d this
            _ ≤ v + h := Nat.mul_div_le (v + h) d
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        have hvadd : v + (d * m - (v + 1)) + 1 = d * m := by omega
        rw [hvadd]
        obtain ⟨q', hq'⟩ := hdvd
        have hqdiv : q / d = q' := by rw [hq', Nat.mul_div_right q' hdpos]
        rw [hqdiv] at hcop
        rw [hq', Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      · intro r hr
        obtain ⟨_, hgcd⟩ := mem_filter.mp hr
        have hdr : d ∣ v + r + 1 := hgcd ▸ Nat.gcd_dvd_left (v + r + 1) q
        obtain ⟨m, hm⟩ := hdr
        have hm_gt : v / d < m := by
          by_contra hle
          push Not at hle
          have := Nat.mul_le_mul_left d hle
          have := Nat.mul_div_le v d
          omega
        have hdiv_eq : (v + r + 1) / d = m := by rw [hm, Nat.mul_div_right m hdpos]
        rw [hdiv_eq]
        have : d * (v / d + (m - (v / d + 1)) + 1) = d * m := by congr 1; omega
        omega
      · intro r' _
        set m := v / d + r' + 1
        have hm_gt : v < d * m := by
          have := Nat.mod_lt v hdpos
          have := Nat.div_add_mod v d
          have : d * (v / d + 1) ≤ d * m := Nat.mul_le_mul_left d (by omega)
          nlinarith
        have hvadd : v + (d * m - (v + 1)) + 1 = d * m := by omega
        rw [hvadd, Nat.mul_div_right m hdpos]
        omega
      · intro r hr
        obtain ⟨_, hgcd⟩ := mem_filter.mp hr
        have hdr : d ∣ v + r + 1 := hgcd ▸ Nat.gcd_dvd_left (v + r + 1) q
        obtain ⟨m, hm⟩ := hdr
        have hm_gt : v / d < m := by
          by_contra hle
          push Not at hle
          have := Nat.mul_le_mul_left d hle
          have := Nat.mul_div_le v d
          omega
        have hdiv_eq : (v + r + 1) / d = m := by rw [hm, Nat.mul_div_right m hdpos]
        rw [hdiv_eq]
        congr 1
        have : d * (v / d + (m - (v / d + 1)) + 1) = d * m := by congr 1; omega
        omega
    rw [hbij, sum_filter, mul_sum]
    refine sum_congr rfl fun r' _ => ?_
    split_ifs with hcop
    · dsimp only [term]
      rw [hmul, mul_assoc]
      congr 2
      obtain ⟨q', hq'⟩ := hdvd
      have hqdiv : q / d = q' := by rw [hq', Nat.mul_div_right q' hdpos]
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hq'C : (q' : ℂ) ≠ 0 := by
        have : q' ≠ 0 := by intro h0; subst h0; simp at hq'; omega
        exact_mod_cast this
      rw [hqdiv, hq']
      congr 1
      push_cast
      field_simp [hdC, hq'C]
    · simp
  have hlen (d : ℕ) (hd : 0 < d) : h / d ≤ (v + h) / d - v / d ∧ (v + h) / d - v / d ≤ h / d + 1 := by
    have hv := Nat.div_add_mod v d
    have hh := Nat.div_add_mod h d
    have hmv := Nat.mod_lt v hd
    have hmh := Nat.mod_lt h hd
    have hsum : v + h = d * (v / d + h / d) + (v % d + h % d) := by nlinarith
    have h1 : v / d + h / d ≤ (v + h) / d :=
      (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
    have h2 : (v + h) / d < v / d + h / d + 2 :=
      (Nat.div_lt_iff_lt_mul hd).mpr (by nlinarith)
    exact ⟨Nat.le_sub_of_add_le' h1, Nat.sub_le_of_le_add (by omega)⟩
  rw [hpart]
  have hsub_eq :
      (∑ d ∈ q.divisors, ∑ r ∈ (range h).filter (fun r => Nat.gcd (v + r + 1) q = d), term (v + r + 1)) -
        (∑ d ∈ q.divisors, f d * ∑ r' ∈ range (h / d),
          if Nat.Coprime (v / d + r' + 1) (q / d) then
            f (v / d + r' + 1) *
              Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                ((v / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
          else 0) =
      ∑ d ∈ q.divisors, f d *
        ((∑ r' ∈ range ((v + h) / d - v / d),
            if Nat.Coprime (v / d + r' + 1) (q / d) then
              f (v / d + r' + 1) *
                Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                  ((v / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
            else 0) -
          (∑ r' ∈ range (h / d),
            if Nat.Coprime (v / d + r' + 1) (q / d) then
              f (v / d + r' + 1) *
                Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                  ((v / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
            else 0)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [hfib d hd, ← mul_sub]
  change ‖(∑ d ∈ q.divisors, ∑ r ∈ (range h).filter (fun r => Nat.gcd (v + r + 1) q = d), term (v + r + 1)) - _‖ ≤ _
  rw [hsub_eq]
  calc
    ‖∑ d ∈ q.divisors, f d * _‖
      ≤ ∑ d ∈ q.divisors, ‖f d * _‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ q.divisors, (1 : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        have ⟨hlo, hhi⟩ := hlen d hdpos
        rw [norm_mul]
        have hf_d : ‖f d‖ ≤ 1 := hf d
        have htail : ‖(∑ r' ∈ range ((v + h) / d - v / d),
              if Nat.Coprime (v / d + r' + 1) (q / d) then
                f (v / d + r' + 1) *
                  Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                    ((v / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
              else 0) -
            (∑ r' ∈ range (h / d),
              if Nat.Coprime (v / d + r' + 1) (q / d) then
                f (v / d + r' + 1) *
                  Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                    ((v / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
              else 0)‖ ≤ 1 := by
          have hcase : (v + h) / d - v / d = h / d ∨ (v + h) / d - v / d = h / d + 1 := by omega
          rcases hcase with heq | hsucc
          · simp [heq]
          · rw [hsucc, sum_range_succ, add_sub_cancel_left]
            split_ifs
            · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hf _
            · simp
        exact mul_le_one₀ hf_d (norm_nonneg _) htail
    _ = (q.divisors.card : ℝ) := by simp


-- Helper: norm of Dirichlet character value is at most 1
private lemma norm_dirichlet_char_le (q' : ℕ) [NeZero q'] (χ : DirichletCharacter ℂ q') (n : ℕ) :
    ‖χ (n : ZMod q')‖ ≤ 1 := by
  by_cases hu : IsUnit (n : ZMod q')
  · obtain ⟨u, hu'⟩ := hu
    rw [← hu']
    have hpow : ‖χ (u : ZMod q')‖ ^ Fintype.card (ZMod q')ˣ = 1 := by
      rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
        Units.val_one, map_one, norm_one]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hpow.le
  · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num

-- Helper: number of Dirichlet characters mod q' equals φ(q')
private lemma card_dirichlet_char_eq_totient (q' : ℕ) (hq' : 0 < q') :
    Fintype.card (DirichletCharacter ℂ q') = Nat.totient q' := by
  have : NeZero q' := ⟨hq'.ne'⟩
  have h1 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod q')) (1 : ZMod q')
  have h2 : (Fintype.card (DirichletCharacter ℂ q') : ℂ) = (Nat.totient q' : ℂ) := by
    simpa [sum_const, card_univ, nsmul_eq_mul] using h1
  exact_mod_cast h2

-- Helper: phase-shift invariance for rational frequency
private lemma norm_sum_shift_phase (f : ℕ → ℂ) (α : ℝ) (h v : ℕ) :
    ‖∑ r ∈ range h, f (v + r + 1) * ee (α * r)‖ =
    ‖∑ r ∈ range h, f (v + r + 1) * ee (α * ((v + r + 1 : ℕ) : ℝ))‖ := by
  rw [← one_mul ‖∑ r ∈ range h, f (v + r + 1) * ee (α * r)‖,
      ← norm_ee (α * ((v + 1 : ℕ) : ℝ)), ← norm_mul, Finset.mul_sum]
  congr 1; apply sum_congr rfl; intro r _
  rw [mul_left_comm, ← ee_add]
  congr 2; push_cast; ring

-- Helper: shift phase for g(n) = f(n+1) * ePhase α n
private lemma norm_sum_ePhase_shift (f : ℕ → ℂ) (α : ℝ) (L v : ℕ) :
    ‖∑ r ∈ range L, f (v + r + 1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ =
    ‖∑ r ∈ range L, (f (v + r + 1) * ePhase α (v + r))‖ := by
  rw [← one_mul ‖∑ r ∈ range L, f (v + r + 1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖,
      ← norm_ePhase α v, ← norm_mul, Finset.mul_sum]
  congr 1; apply sum_congr rfl; intro r _
  rw [mul_left_comm, ePhase_add]
  congr 2

-- Helper: truncate window at X with error ≤ h^2
private lemma sum_untrunc_le_trunc (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (X h : ℕ) :
    (∑ v ∈ range X, ‖∑ r ∈ range h, g (v + r + 1)‖) ≤
    (∑ v ∈ range X, ‖∑ r ∈ range h, if v + r < X then g (v + r + 1) else 0‖) + (h : ℝ) ^ 2 := by
  have hpt : ∀ v ∈ range X,
      ‖∑ r ∈ range h, g (v + r + 1)‖ ≤
      ‖∑ r ∈ range h, if v + r < X then g (v + r + 1) else 0‖ +
      if X - h ≤ v then (h : ℝ) else 0 := by
    intro v _
    by_cases hlt : v + h ≤ X
    · have heq : (∑ r ∈ range h, if v + r < X then g (v + r + 1) else 0) =
          ∑ r ∈ range h, g (v + r + 1) :=
        sum_congr rfl fun r hr => if_pos (by have := mem_range.mp hr; omega)
      rw [heq]
      have h0 : (0 : ℝ) ≤ if X - h ≤ v then (h : ℝ) else 0 := by split_ifs <;> positivity
      linarith
    · rw [if_pos (by omega)]
      calc ‖∑ r ∈ range h, g (v + r + 1)‖
          ≤ ∑ r ∈ range h, ‖g (v + r + 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ range h, (1 : ℝ) := sum_le_sum fun _ _ => hg _
        _ = (h : ℝ) := by simp
        _ ≤ _ := le_add_of_nonneg_left (norm_nonneg _)
  calc _ ≤ ∑ v ∈ range X,
          (‖∑ r ∈ range h, if v + r < X then g (v + r + 1) else 0‖ +
           if X - h ≤ v then (h : ℝ) else 0) := sum_le_sum hpt
    _ = (∑ v ∈ range X, ‖∑ r ∈ range h, if v + r < X then g (v + r + 1) else 0‖) +
          ∑ v ∈ (range X).filter (fun v => X - h ≤ v), (h : ℝ) := by
        rw [sum_add_distrib, ← sum_filter]
    _ ≤ _ := by
        have hcard : ((range X).filter (fun v => X - h ≤ v)).card ≤ h := by
          calc _ ≤ (Ico (X - h) X).card := card_le_card fun v hv => by
                simp only [mem_filter, mem_range, mem_Ico] at hv ⊢; omega
            _ = X - (X - h) := by simp
            _ ≤ h := by omega
        rw [sum_const, nsmul_eq_mul]
        have hcr : (((range X).filter (fun v => X - h ≤ v)).card : ℝ) ≤ (h : ℝ) := by
          exact_mod_cast hcard
        nlinarith [Nat.cast_nonneg (α := ℝ) h]




/-- Phase-free (`α = 0`) short-interval bound on the first interval `[0, X)`, with conductor cutoff `(log X)^(1/126)`. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℝ, ∃ M : ℕ, ∀ h : ℕ, M ≤ h → ∀ᶠ X : ℕ in atTop,
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a*b) = f a * f b) →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/126 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
      K ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (f p * conj (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
    (∑ v ∈ range X, ‖∑ r ∈ range h, if v + r < X then f (v + r + 1) else 0‖) ≤
      e * (h : ℝ) * (X : ℝ)

/-- Phase-free (`α = 0`) short-interval bound on the second interval `[X, 2X)`, with conductor cutoff `(log X)^(1/126)`. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℝ, ∃ M : ℕ, ∀ h : ℕ, M ≤ h → ∀ᶠ X : ℕ in atTop,
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a*b) = f a * f b) →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/126 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
      K ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (f p * conj (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
    (∑ v ∈ range X, ‖∑ r ∈ range h, f (X + v + r + 1)‖) ≤
      e * (h : ℝ) * (X : ℝ)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3.H1 := by
  intro hH1 hH2 e he
  -- Step 1: minor arcs with L^2 tolerance (e/16)^2
  obtain ⟨Q₀, hQmin⟩ := minor_arc_general ((e / 16) ^ 2) (by positivity)
  set Q : ℕ := max Q₀ 1 with hQdef
  have hQ1 : 1 ≤ Q := le_max_right _ _
  have hQR : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  obtain ⟨Mmin, hNmin⟩ := hQmin Q (le_max_left _ _)
  -- Step 2: major-arc tolerance for H1 and H2
  have he' : 0 < e / (128 * (Q : ℝ) ^ 3) := by positivity
  obtain ⟨K1, M1, h1⟩ := hH1 (e / (128 * (Q : ℝ) ^ 3)) he'
  obtain ⟨K2, M2, h2⟩ := hH2 (e / (128 * (Q : ℝ) ^ 3)) he'
  set hbase : ℕ := max (max M1 M2) ⌈16 / e⌉₊
  set h : ℕ := Q * hbase with hhdef
  have hbase_pos : 0 < hbase := lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity)) (le_max_right _ _)
  have hh_pos : 0 < h := Nat.mul_pos hQ1 hbase_pos
  have hh_ge_M1 : ∀ d ∈ Icc 1 Q, M1 ≤ h / d := by
    intro d hd
    have hdQ : d ≤ Q := (mem_Icc.mp hd).2
    have hd_pos : 0 < d := (mem_Icc.mp hd).1
    calc M1 ≤ hbase := le_trans (le_max_left _ _) (le_max_left _ _)
      _ = (Q * hbase) / Q := (Nat.mul_div_cancel_left _ hQ1).symm
      _ ≤ h / d := Nat.div_le_div_left hdQ hd_pos
  have hh_ge_M2 : M2 ≤ h := by
    calc M2 ≤ hbase := le_trans (le_max_right _ _) (le_max_left _ _)
      _ = 1 * hbase := (one_mul _).symm
      _ ≤ Q * hbase := Nat.mul_le_mul_right _ hQ1
  -- Step 3: pick minor-arc scale m so major-arc phase error 2π Q h / m ≤ e/16
  set m : ℕ := max Mmin (max 1 ⌈32 * Real.pi * (Q : ℝ) * (h : ℝ) / e⌉₊) with hmdef
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
  -- Eventually-in-X conditions
  have hE1 : ∀ᶠ X : ℕ in atTop, ∀ d ∈ Icc 1 Q,
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → (∀ a b, g (a*b) = g a * g b) →
      (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/126 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
        K1 ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (g p * conj (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
      (∑ v ∈ range X, ‖∑ r ∈ range (h / d), if v + r < X then g (v + r + 1) else 0‖) ≤
        (e / (128 * (Q : ℝ) ^ 3)) * ((h / d : ℕ) : ℝ) * (X : ℝ) := by
    rw [eventually_all_finset]
    intro d hd
    exact h1 (h / d) (hh_ge_M1 d hd)
  have hE2 : ∀ᶠ X : ℕ in atTop,
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → (∀ a b, g (a*b) = g a * g b) →
      (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/126 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
        K2 ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (g p * conj (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
      (∑ v ∈ range X, ‖∑ r ∈ range h, g (X + v + r + 1)‖) ≤
        (e / (128 * (Q : ℝ) ^ 3)) * (h : ℝ) * (X : ℝ) :=
    h2 h hh_ge_M2
  have hEnp : ∀ᶠ X : ℕ in atTop, ∀ q' ∈ Icc 1 Q,
      ∀ χ : DirichletCharacter ℂ q',
      ∀ f : ℕ → ℂ,
      (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/125 : ℝ) →
        ∀ η : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
        max K1 K2 ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (f p * conj (η (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
      ∀ q₁ : ℕ, 0 < q₁ → (q₁ : ℝ) ≤ (Real.log X) ^ (1/126 : ℝ) →
        ∀ ψ : DirichletCharacter ℂ q₁, ∀ t : ℝ, |t| ≤ X →
        max K1 K2 ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - ((f p * χ (p : ZMod q')) * conj (ψ (p : ZMod q₁) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ) := by
    rw [eventually_all_finset]
    intro q' hq'
    have hq'pos : 0 < q' := (mem_Icc.mp hq').1
    have : ∀ χ : DirichletCharacter ℂ q', _ := fun χ => nonpret_mul_char (max K1 K2) q' hq'pos χ
    simpa only [eventually_all] using this
  refine ⟨max K1 K2, max ⌈8 * (2 * m : ℝ) / e⌉₊ ⌈8 * (h : ℝ) / e⌉₊, ?_⟩
  filter_upwards [hNmin, hE1, hE2, hEnp,
    eventually_ge_atTop (max (m * m) ⌈128 * (h : ℝ) * (Q : ℝ) ^ 3 / e⌉₊)]
    with X hminX h1X h2X hnpX hXge
  intro L hML hLX f hf hmul hdist α
  have hm_sq : m * m ≤ X := le_trans (le_max_left _ _) hXge
  have hXbig : 128 * (h : ℝ) * (Q : ℝ) ^ 3 / e ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hXge)
  by_cases hmaj : ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ (q : ℝ) * m * |α - (a : ℝ) / q| ≤ Q
  · -- MAJOR ARC CASE
    obtain ⟨a, q, hq1, hqQ, hclose⟩ := hmaj
    have hq_pos : 0 < q := hq1
    have hβ : |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * m) := by
      have hqm : (0 : ℝ) < (q : ℝ) * m := by positivity
      rw [le_div_iff₀ hqm]; linarith
    have hphase_err : 2 * Real.pi * (Q : ℝ) * (h : ℝ) / (m : ℝ) ≤ e / 16 := by
      have hm_ge : 32 * Real.pi * (Q : ℝ) * (h : ℝ) / e ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
      have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      rw [div_le_iff₀ he] at hm_ge
      rw [div_le_div_iff₀ hmr (by norm_num)]
      linarith
    -- Block split L → h
    let g (n : ℕ) := f (n + 1) * ePhase α n
    have hg : ∀ n, ‖g n‖ ≤ 1 := fun n => by dsimp [g]; rw [norm_mul, norm_ePhase, mul_one]; exact hf _
    have hrewL : ∀ v : ℕ,
        ‖∑ r ∈ range L, f (v + r + 1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ =
        ‖∑ r ∈ range L, g (v + r)‖ := fun v => norm_sum_ePhase_shift f α L v
    simp_rw [hrewL]
    have hbs := block_split_l1 g hg X L h hh_pos hLX
    have hrewh : ∀ u : ℕ,
        ‖∑ r ∈ range h, g (u + r)‖ = ‖∑ r ∈ range h, f (u + r + 1) * ee (α * r)‖ := fun u => by
      have := (norm_sum_ePhase_shift f α h u).symm
      rw [this]
      refine congrArg norm (sum_congr rfl fun r _ => ?_)
      unfold ee; congr 2; push_cast; ring
    simp_rw [hrewh] at hbs
    -- Replace phase α by a/q on each window u ∈ range (2*X)
    have hrep_all : ∑ u ∈ range (2 * X), ‖∑ r ∈ range h, f (u + r + 1) * ee (α * r)‖ ≤
        (∑ u ∈ range (2 * X), ‖∑ r ∈ range h, f (u + r + 1) *
          Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * ((u + r + 1 : ℕ) : ℝ) : ℝ) * Complex.I)‖) +
        (e / 16) * (h : ℝ) * (2 * (X : ℝ)) := by
      have hpt : ∀ u ∈ range (2 * X),
          ‖∑ r ∈ range h, f (u + r + 1) * ee (α * r)‖ ≤
          ‖∑ r ∈ range h, f (u + r + 1) *
            Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * ((u + r + 1 : ℕ) : ℝ) : ℝ) * Complex.I)‖ +
          (e / 16) * (h : ℝ) := by
        intro u _
        have hr := sum_major_arc_phase_replace f hf α a q m Q h u hq_pos hm_pos hβ
        have hs := norm_sum_shift_phase f ((a : ℝ) / q) h u
        rw [hs] at hr
        have herr : 2 * Real.pi * (Q : ℝ) * (h : ℝ) ^ 2 / (m : ℝ) ≤ (e / 16) * (h : ℝ) := by
          rw [show 2 * Real.pi * (Q : ℝ) * (h : ℝ) ^ 2 / (m : ℝ) =
              (2 * Real.pi * (Q : ℝ) * (h : ℝ) / (m : ℝ)) * (h : ℝ) by ring]
          gcongr
        refine hr.trans (add_le_add ?_ herr)
        apply le_of_eq; congr 1; apply sum_congr rfl; intro r _
        unfold ee; congr 2; ring
      calc _ ≤ ∑ u ∈ range (2 * X),
              (‖∑ r ∈ range h, f (u + r + 1) *
                Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * ((u + r + 1 : ℕ) : ℝ) : ℝ) * Complex.I)‖ +
               (e / 16) * (h : ℝ)) := sum_le_sum hpt
        _ = _ := by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    -- Apply gcd_split_sum on range (2*X)
    have hq_card : (q.divisors.card : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (show q.divisors.card ≤ Q by
        calc q.divisors.card ≤ (Icc 1 q).card := card_le_card fun d hd =>
              mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hq_pos (Nat.dvd_of_mem_divisors hd)⟩
          _ = q := by simp
          _ ≤ Q := hqQ)
    have hgcd_all : ∑ u ∈ range (2 * X), ‖∑ r ∈ range h, f (u + r + 1) *
          Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * ((u + r + 1 : ℕ) : ℝ) : ℝ) * Complex.I)‖ ≤
        (∑ d ∈ q.divisors, ∑ u ∈ range (2 * X),
          ‖∑ r' ∈ range (h / d),
            if Nat.Coprime (u / d + r' + 1) (q / d) then
              f (u / d + r' + 1) *
                Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                  ((u / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
            else 0‖) + (Q : ℝ) * (2 * (X : ℝ)) := by
      have hpt : ∀ u ∈ range (2 * X),
          ‖∑ r ∈ range h, f (u + r + 1) *
            Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * ((u + r + 1 : ℕ) : ℝ) : ℝ) * Complex.I)‖ ≤
          (∑ d ∈ q.divisors,
            ‖∑ r' ∈ range (h / d),
              if Nat.Coprime (u / d + r' + 1) (q / d) then
                f (u / d + r' + 1) *
                  Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                    ((u / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
              else 0‖) + (Q : ℝ) := by
        intro u _
        have hgs := gcd_split_sum f hf hmul q h u hq_pos a
        have hsub : ‖∑ r ∈ range h, f (u + r + 1) *
              Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * ((u + r + 1 : ℕ) : ℝ) : ℝ) * Complex.I)‖ ≤
            ‖∑ d ∈ q.divisors, f d *
              ∑ r' ∈ range (h / d),
                if Nat.Coprime (u / d + r' + 1) (q / d) then
                  f (u / d + r' + 1) *
                    Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                      ((u / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
                else 0‖ + (q.divisors.card : ℝ) := by
          have := norm_add_le
            ((∑ r ∈ range h, f (u + r + 1) *
              Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * ((u + r + 1 : ℕ) : ℝ) : ℝ) * Complex.I)) -
             (∑ d ∈ q.divisors, f d *
              ∑ r' ∈ range (h / d),
                if Nat.Coprime (u / d + r' + 1) (q / d) then
                  f (u / d + r' + 1) *
                    Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                      ((u / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
                else 0))
            (∑ d ∈ q.divisors, f d *
              ∑ r' ∈ range (h / d),
                if Nat.Coprime (u / d + r' + 1) (q / d) then
                  f (u / d + r' + 1) *
                    Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                      ((u / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
                else 0)
          rw [sub_add_cancel] at this
          linarith
        have htri : ‖∑ d ∈ q.divisors, f d *
              ∑ r' ∈ range (h / d),
                if Nat.Coprime (u / d + r' + 1) (q / d) then
                  f (u / d + r' + 1) *
                    Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                      ((u / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
                else 0‖ ≤
            ∑ d ∈ q.divisors,
              ‖∑ r' ∈ range (h / d),
                if Nat.Coprime (u / d + r' + 1) (q / d) then
                  f (u / d + r' + 1) *
                    Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                      ((u / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
                else 0‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hf d)
        linarith
      calc _ ≤ ∑ u ∈ range (2 * X), ((∑ d ∈ q.divisors,
              ‖∑ r' ∈ range (h / d),
                if Nat.Coprime (u / d + r' + 1) (q / d) then
                  f (u / d + r' + 1) *
                    Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                      ((u / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
                else 0‖) + (Q : ℝ)) := sum_le_sum hpt
        _ = _ := by rw [sum_add_distrib, sum_comm, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    -- Bound each divisor d ∈ q.divisors via Dirichlet characters + H1/H2
    have hdiv_bound : ∀ d ∈ q.divisors,
        ∑ u ∈ range (2 * X),
          ‖∑ r' ∈ range (h / d),
            if Nat.Coprime (u / d + r' + 1) (q / d) then
              f (u / d + r' + 1) *
                Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                  ((u / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
            else 0‖ ≤
        (e / (32 * (Q : ℝ))) * (h : ℝ) * (X : ℝ) := by
      intro d hd
      have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq_pos
      have hd_le : d ≤ Q := (Nat.le_of_dvd hq_pos hd_dvd).trans hqQ
      set q' := q / d with hq'_def
      have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq_pos hd_dvd) hd_pos
      have hq'_le : q' ≤ Q := (Nat.div_le_self q d).trans hqQ
      have : NeZero q' := ⟨hq'_pos.ne'⟩
      obtain ⟨c, hc_le, hc_eq⟩ := fourier_exp_dirichlet_char q' hq'_pos a
      have hexp : ∀ w : ℕ, ‖∑ r' ∈ range (h / d),
            if Nat.Coprime (w + r' + 1) q' then
              f (w + r' + 1) *
                Complex.exp ((2 * Real.pi * ((a : ℝ) / (q' : ℝ)) *
                  ((w + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
            else 0‖ ≤
          ∑ χ : DirichletCharacter ℂ q',
            ‖∑ r' ∈ range (h / d), f (w + r' + 1) * χ ((w + r' + 1 : ℕ) : ZMod q')‖ := by
        intro w
        have hterm : ∀ r' : ℕ,
            (if Nat.Coprime (w + r' + 1) q' then
              f (w + r' + 1) *
                Complex.exp ((2 * Real.pi * ((a : ℝ) / (q' : ℝ)) *
                  ((w + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
            else 0) =
            ∑ χ : DirichletCharacter ℂ q', c χ * (f (w + r' + 1) * χ ((w + r' + 1 : ℕ) : ZMod q')) := by
          intro r'
          by_cases hcp : Nat.Coprime (w + r' + 1) q'
          · rw [if_pos hcp]
            have h1 := hc_eq (w + r' + 1) hcp
            have he_eq : Complex.exp ((2 * Real.pi * ((a : ℝ) / (q' : ℝ)) *
                ((w + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I) = ee ((a : ℝ) * (w + r' + 1 : ℕ) / q') := by
              unfold ee; congr 2; ring
            rw [he_eq, h1, Finset.mul_sum]
            apply sum_congr rfl; intro χ _; ring
          · rw [if_neg hcp]; symm
            apply sum_eq_zero; intro χ _
            have hnu : ¬ IsUnit ((w + r' + 1 : ℕ) : ZMod q') := fun hu =>
              hcp ((ZMod.isUnit_iff_coprime _ q').mp hu)
            rw [MulChar.map_nonunit χ hnu, mul_zero, mul_zero]
        simp_rw [hterm]
        rw [sum_comm]
        refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
        rw [← Finset.mul_sum, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc_le χ)
      have hcard_char : (Fintype.card (DirichletCharacter ℂ q') : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (by
          rw [card_dirichlet_char_eq_totient q' hq'_pos]
          exact (Nat.totient_le q').trans hq'_le : Fintype.card (DirichletCharacter ℂ q') ≤ Q)
      have hper_char : ∀ χ : DirichletCharacter ℂ q',
          ∑ u ∈ range (2 * X), ‖∑ r' ∈ range (h / d), f (u / d + r' + 1) * χ ((u / d + r' + 1 : ℕ) : ZMod q')‖ ≤
          (e / (32 * (Q : ℝ) ^ 2)) * (h : ℝ) * (X : ℝ) := by
        intro χ
        let gχ (n : ℕ) : ℂ := f n * χ (n : ZMod q')
        have hgχ : ∀ n, ‖gχ n‖ ≤ 1 := fun n => by
          dsimp [gχ]; rw [norm_mul]
          exact (mul_le_mul (hf n) (norm_dirichlet_char_le q' χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
        have hgχ_mul : ∀ x y, gχ (x * y) = gχ x * gχ y := fun x y => by
          dsimp [gχ]; rw [hmul, Nat.cast_mul, map_mul]; ring
        have hgχ_np := hnpX q' (mem_Icc.mpr ⟨hq'_pos, hq'_le⟩) χ f hdist
        have hgχ_np1 : ∀ q₁ : ℕ, 0 < q₁ → (q₁ : ℝ) ≤ (Real.log X) ^ (1/126 : ℝ) →
            ∀ ψ : DirichletCharacter ℂ q₁, ∀ t : ℝ, |t| ≤ X →
            K1 ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (gχ p * conj (ψ (p : ZMod q₁) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ) :=
          fun q₁ hq₁ hq₁le ψ t ht => (le_max_left K1 K2).trans (hgχ_np q₁ hq₁ hq₁le ψ t ht)
        have hgχ_np2 : ∀ q₁ : ℕ, 0 < q₁ → (q₁ : ℝ) ≤ (Real.log X) ^ (1/126 : ℝ) →
            ∀ ψ : DirichletCharacter ℂ q₁, ∀ t : ℝ, |t| ≤ X →
            K2 ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (gχ p * conj (ψ (p : ZMod q₁) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ) :=
          fun q₁ hq₁ hq₁le ψ t ht => (le_max_right K1 K2).trans (hgχ_np q₁ hq₁ hq₁le ψ t ht)
        have hhh_le : (h : ℝ) * (h : ℝ) ≤ (e / (128 * (Q : ℝ) ^ 3)) * (h : ℝ) * (X : ℝ) := by
          have : 128 * (h : ℝ) * (Q : ℝ) ^ 3 ≤ e * (X : ℝ) := by
            rwa [div_le_iff₀ he, mul_comm (X : ℝ) e] at hXbig
          have h1 : (h : ℝ) ≤ (e / (128 * (Q : ℝ) ^ 3)) * (X : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
          calc (h : ℝ) * (h : ℝ)
              ≤ (h : ℝ) * ((e / (128 * (Q : ℝ) ^ 3)) * (X : ℝ)) := by gcongr
            _ = (e / (128 * (Q : ℝ) ^ 3)) * (h : ℝ) * (X : ℝ) := by ring
        by_cases hd1 : d = 1
        · subst hd1
          simp only [Nat.div_one]
          rw [show 2 * X = X + X by ring, sum_range_add]
          have hb1 := h1X 1 (mem_Icc.mpr ⟨le_rfl, hQ1⟩) gχ hgχ hgχ_mul hgχ_np1
          simp only [Nat.div_one] at hb1
          have ht1 := sum_untrunc_le_trunc gχ hgχ X h
          have hb2 := h2X gχ hgχ hgχ_mul hgχ_np2
          have hQ23 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 3 := by nlinarith
          have hstep : (e / (128 * (Q : ℝ) ^ 3)) ≤ (e / (128 * (Q : ℝ) ^ 2)) := by
            apply div_le_div_of_nonneg_left he.le (by positivity) (by nlinarith)
          have htot : 3 * ((e / (128 * (Q : ℝ) ^ 3)) * (h : ℝ) * (X : ℝ)) ≤
              (e / (32 * (Q : ℝ) ^ 2)) * (h : ℝ) * (X : ℝ) := by
            have : 3 * (e / (128 * (Q : ℝ) ^ 3)) ≤ e / (32 * (Q : ℝ) ^ 2) := by
              have h1 : 3 * (e / (128 * (Q : ℝ) ^ 3)) ≤ 3 * (e / (128 * (Q : ℝ) ^ 2)) := by linarith
              have h2 : 3 * (e / (128 * (Q : ℝ) ^ 2)) ≤ e / (32 * (Q : ℝ) ^ 2) := by
                rw [show e / (32 * (Q : ℝ) ^ 2) = 4 * (e / (128 * (Q : ℝ) ^ 2)) by ring]
                linarith [show (0 : ℝ) ≤ e / (128 * (Q : ℝ) ^ 2) by positivity]
              linarith
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (Nat.cast_nonneg (α := ℝ) X)]
          linarith
        · have hd2 : 2 ≤ d := by omega
          have hfiber : ∑ u ∈ range (2 * X), ‖∑ r' ∈ range (h / d), gχ (u / d + r' + 1)‖ ≤
              (d : ℝ) * ∑ w ∈ range X, ‖∑ r' ∈ range (h / d), gχ (w + r' + 1)‖ := by
            calc ∑ u ∈ range (2 * X), ‖∑ r' ∈ range (h / d), gχ (u / d + r' + 1)‖
                ≤ ∑ u ∈ range (d * X), ‖∑ r' ∈ range (h / d), gχ (u / d + r' + 1)‖ :=
                  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mul_le_mul_right X hd2)) (fun _ _ _ => norm_nonneg _)
              _ = ∑ w ∈ range X, ∑ _c ∈ range d, ‖∑ r' ∈ range (h / d), gχ (w + r' + 1)‖ := by
                  rw [regroup, sum_comm]
                  apply sum_congr rfl; intro w _
                  apply sum_congr rfl; intro c hc
                  refine congrArg norm (sum_congr rfl fun r' _ => ?_)
                  rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (mem_range.mp hc), add_zero]
              _ = (d : ℝ) * ∑ w ∈ range X, ‖∑ r' ∈ range (h / d), gχ (w + r' + 1)‖ := by
                  simp_rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
          have hb1 := h1X d (mem_Icc.mpr ⟨hd_pos, hd_le⟩) gχ hgχ hgχ_mul hgχ_np1
          have ht1 := sum_untrunc_le_trunc gχ hgχ X (h / d)
          have hdh_le : (d : ℝ) * ((h / d : ℕ) : ℝ) ≤ (h : ℝ) := by
            exact_mod_cast Nat.mul_div_le h d
          have hhd_le : ((h / d : ℕ) : ℝ) ≤ (h : ℝ) := by
            exact_mod_cast Nat.div_le_self h d
          have hdh2 : (d : ℝ) * (((h / d : ℕ) : ℝ) ^ 2) ≤ (h : ℝ) * (h : ℝ) := by
            calc (d : ℝ) * (((h / d : ℕ) : ℝ) ^ 2)
                = ((d : ℝ) * ((h / d : ℕ) : ℝ)) * ((h / d : ℕ) : ℝ) := by ring
              _ ≤ (h : ℝ) * (h : ℝ) := by gcongr
          have hdhX : (d : ℝ) * ((e / (128 * (Q : ℝ) ^ 3)) * ((h / d : ℕ) : ℝ) * (X : ℝ)) ≤
              (e / (128 * (Q : ℝ) ^ 3)) * (h : ℝ) * (X : ℝ) := by
            calc _ = (e / (128 * (Q : ℝ) ^ 3)) * ((d : ℝ) * ((h / d : ℕ) : ℝ)) * (X : ℝ) := by ring
              _ ≤ (e / (128 * (Q : ℝ) ^ 3)) * (h : ℝ) * (X : ℝ) := by gcongr
          have hQ23 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 3 := by nlinarith
          have hstep : 2 * (e / (128 * (Q : ℝ) ^ 3)) ≤ e / (32 * (Q : ℝ) ^ 2) := by
            have : e / (128 * (Q : ℝ) ^ 3) ≤ e / (128 * (Q : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left he.le (by positivity) (by nlinarith)
            rw [show e / (32 * (Q : ℝ) ^ 2) = 4 * (e / (128 * (Q : ℝ) ^ 2)) by ring]
            linarith [show (0 : ℝ) ≤ e / (128 * (Q : ℝ) ^ 2) by positivity]
          have hcomb : (d : ℝ) * ∑ w ∈ range X, ‖∑ r' ∈ range (h / d), gχ (w + r' + 1)‖ ≤
              (d : ℝ) * ((e / (128 * (Q : ℝ) ^ 3)) * ((h / d : ℕ) : ℝ) * (X : ℝ)) +
              (d : ℝ) * (((h / d : ℕ) : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_left (ht1.trans (add_le_add hb1 le_rfl)) (Nat.cast_nonneg (α := ℝ) d)
            linarith
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (Nat.cast_nonneg (α := ℝ) X)]
      calc ∑ u ∈ range (2 * X),
              ‖∑ r' ∈ range (h / d),
                if Nat.Coprime (u / d + r' + 1) q' then
                  f (u / d + r' + 1) *
                    Complex.exp ((2 * Real.pi * ((a : ℝ) / (q' : ℝ)) *
                      ((u / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
                else 0‖
          ≤ ∑ u ∈ range (2 * X), ∑ χ : DirichletCharacter ℂ q',
              ‖∑ r' ∈ range (h / d), f (u / d + r' + 1) * χ ((u / d + r' + 1 : ℕ) : ZMod q')‖ :=
            sum_le_sum fun u _ => hexp (u / d)
        _ = ∑ χ : DirichletCharacter ℂ q', ∑ u ∈ range (2 * X),
              ‖∑ r' ∈ range (h / d), f (u / d + r' + 1) * χ ((u / d + r' + 1 : ℕ) : ZMod q')‖ :=
            sum_comm
        _ ≤ ∑ _χ : DirichletCharacter ℂ q', (e / (32 * (Q : ℝ) ^ 2)) * (h : ℝ) * (X : ℝ) :=
            sum_le_sum fun χ _ => hper_char χ
        _ = (Fintype.card (DirichletCharacter ℂ q') : ℝ) * ((e / (32 * (Q : ℝ) ^ 2)) * (h : ℝ) * (X : ℝ)) := by
            simp
        _ ≤ (Q : ℝ) * ((e / (32 * (Q : ℝ) ^ 2)) * (h : ℝ) * (X : ℝ)) := by gcongr
        _ = (e / (32 * (Q : ℝ))) * (h : ℝ) * (X : ℝ) := by field_simp
    -- Combine major-arc bounds
    have hsum_d : ∑ d ∈ q.divisors, ∑ u ∈ range (2 * X),
          ‖∑ r' ∈ range (h / d),
            if Nat.Coprime (u / d + r' + 1) (q / d) then
              f (u / d + r' + 1) *
                Complex.exp ((2 * Real.pi * ((a : ℝ) / ((q / d : ℕ) : ℝ)) *
                  ((u / d + r' + 1 : ℕ) : ℝ) : ℝ) * Complex.I)
            else 0‖ ≤
        (e / 32) * (h : ℝ) * (X : ℝ) := by
      calc _ ≤ ∑ _d ∈ q.divisors, (e / (32 * (Q : ℝ))) * (h : ℝ) * (X : ℝ) :=
            sum_le_sum hdiv_bound
        _ = (q.divisors.card : ℝ) * ((e / (32 * (Q : ℝ))) * (h : ℝ) * (X : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (Q : ℝ) * ((e / (32 * (Q : ℝ))) * (h : ℝ) * (X : ℝ)) := by gcongr
        _ = (e / 32) * (h : ℝ) * (X : ℝ) := by field_simp
    have hQerr : (Q : ℝ) * (2 * (X : ℝ)) ≤ (e / 8) * (h : ℝ) * (X : ℝ) := by
      have hh_ge : Q * ⌈16 / e⌉₊ ≤ h := Nat.mul_le_mul_left Q (le_max_right _ _)
      have h1 : (Q : ℝ) * (16 / e) ≤ (h : ℝ) :=
        (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)).trans (by exact_mod_cast hh_ge)
      have h2 : 16 * (Q : ℝ) ≤ e * (h : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 he.le
        field_simp at this; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) X]
    have hh_L : (h : ℝ) * (X : ℝ) ≤ (e / 8) * (L : ℝ) * (X : ℝ) := by
      have : 8 * (h : ℝ) / e ≤ (L : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hML)
      rw [div_le_iff₀ he] at this
      nlinarith [Nat.cast_nonneg (α := ℝ) X]
    have hhr : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
    have htotal_u : ∑ u ∈ range (2 * X), ‖∑ r ∈ range h, f (u + r + 1) * ee (α * r)‖ ≤
        (e / 2) * (h : ℝ) * (X : ℝ) := by
      nlinarith [mul_nonneg he.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (Nat.cast_nonneg (α := ℝ) X))]
    calc _ ≤ ((L : ℝ) / h) * (∑ u ∈ range (2 * X), ‖∑ r ∈ range h, f (u + r + 1) * ee (α * r)‖) +
            (h : ℝ) * (X : ℝ) := hbs
      _ ≤ ((L : ℝ) / h) * ((e / 2) * (h : ℝ) * (X : ℝ)) + (h : ℝ) * (X : ℝ) := by gcongr
      _ = (e / 2) * (L : ℝ) * (X : ℝ) + (h : ℝ) * (X : ℝ) := by field_simp
      _ ≤ e * (L : ℝ) * (X : ℝ) := by
          nlinarith [mul_nonneg he.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) X))]
  · -- MINOR ARC CASE
    push Not at hmaj
    let g (n : ℕ) := f (n + 1) * ePhase α n
    have hg : ∀ n, ‖g n‖ ≤ 1 := fun n => by dsimp [g]; rw [norm_mul, norm_ePhase, mul_one]; exact hf _
    have hrewL : ∀ v : ℕ,
        ‖∑ r ∈ range L, f (v + r + 1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ =
        ‖∑ r ∈ range L, g (v + r)‖ := fun v => norm_sum_ePhase_shift f α L v
    simp_rw [hrewL]
    have hbs := block_split_l1 g hg X L (2 * m) (by omega) hLX
    have hrewm : ∀ u : ℕ,
        ‖∑ r ∈ range (2 * m), g (u + r)‖ =
        ‖∑ r ∈ range (2 * m), f (u + r + 1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ :=
      fun u => (norm_sum_ePhase_shift f α (2 * m) u).symm
    simp_rw [hrewm] at hbs
    have hm1 := hminX f hf hmul m (le_max_left _ _) hm_pos hm_sq 0 (Nat.zero_le X) α hmaj
    have hm2 := hminX f hf hmul m (le_max_left _ _) hm_pos hm_sq X le_rfl α hmaj
    have hl1_0 : ∑ x ∈ range X, ‖∑ r ∈ range (2 * m), f (0 + x + r + 1) *
        Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ ≤ (e / 16) * (m : ℝ) * (X : ℝ) := by
      apply cs_l1_of_l2 _ X (e / 16) (m : ℝ) (by positivity) (by positivity)
      simpa only [mul_pow] using hm1
    have hl1_X : ∑ x ∈ range X, ‖∑ r ∈ range (2 * m), f (X + x + r + 1) *
        Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ ≤ (e / 16) * (m : ℝ) * (X : ℝ) := by
      apply cs_l1_of_l2 _ X (e / 16) (m : ℝ) (by positivity) (by positivity)
      simpa only [mul_pow] using hm2
    have hsum_2X : ∑ u ∈ range (2 * X), ‖∑ r ∈ range (2 * m), f (u + r + 1) *
        Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ ≤ (e / 16) * (2 * m : ℝ) * (X : ℝ) := by
      rw [show 2 * X = X + X by ring, sum_range_add]
      simp only [zero_add] at hl1_0
      linarith
    have hm_L : ((2 * m : ℕ) : ℝ) * (X : ℝ) ≤ (e / 8) * (L : ℝ) * (X : ℝ) := by
      have : 8 * (2 * m : ℝ) / e ≤ (L : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hML)
      rw [div_le_iff₀ he] at this
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) X]
    have hmr : (0 : ℝ) < (2 * m : ℕ) := by positivity
    calc _ ≤ ((L : ℝ) / (2 * m : ℕ)) * (∑ u ∈ range (2 * X), ‖∑ r ∈ range (2 * m), f (u + r + 1) *
            Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖) + ((2 * m : ℕ) : ℝ) * (X : ℝ) := hbs
      _ ≤ ((L : ℝ) / (2 * m : ℕ)) * ((e / 16) * (2 * m : ℝ) * (X : ℝ)) + ((2 * m : ℕ) : ℝ) * (X : ℝ) := by gcongr
      _ = (e / 16) * (L : ℝ) * (X : ℝ) + ((2 * m : ℕ) : ℝ) * (X : ℝ) := by push_cast; field_simp
      _ ≤ e * (L : ℝ) * (X : ℝ) := by
          nlinarith [mul_nonneg he.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) X))]

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R2
