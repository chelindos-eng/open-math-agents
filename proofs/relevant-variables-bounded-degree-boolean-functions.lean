import OMAStatements.S_relevant_variables_bounded_degree_boolean_functions
import Mathlib

/-!
Proof of `relevant-variables-bounded-degree-boolean-functions` (`R_d = 3 * 2^(d-1) - 2`, `C_44 = 3/2`).

This proof adapts the Lean 4 formalization of Theorem 1 of [BIMX2026]
("The maximal number of relevant variables of a Boolean function",
F. Barthe, P. Ivanisvili, A. Malliaris, X. Xie) from
https://github.com/paatai/MaximalRelevantVariables (Apache License 2.0),
flattened into a single file with Lean 4.33.1 / Mathlib compatibility fixes
(`ite_eq_left`/`ite_eq_right`/`dite_eq_left`/`dite_eq_right` -> `if_pos`/`if_neg`/`dif_pos`/`dif_neg`,
`SetLike.not_le_iff_exists` -> `SetLike.not_le_iff_exists`,
`set_option maxHeartbeats 800000 in` on `NumericCore.large_common`,
and two `omega` closers in `negBound_even`/`negBound_odd`),
plus a bridge equivalence between `{±1}^n → {±1}` Walsh degree and `{0,1}^n → {0,1}`
multilinear polynomial degree (`OMA_MRV_Bridge`), deriving both `R_d = 3 * 2^(d-1) - 2`
and `C_44 = 3/2`.
-/

-- === FILE: Basic.lean ===
section MRV_File_Basic



/-!
# The notions of Theorem 1

Boolean functions on the cube `{-1, 1}ⁿ`, their Walsh expansion and degree, their relevant
variables, and `R_d`. These definitions coincide with those of `Challenge.lean`.
-/

namespace MaximalRelevantVariables

/-- The cube `{-1, 1}ⁿ`. Signs are the units of `ℤ`, since `ℤˣ = {1, -1}`. -/
abbrev Cube (n : ℕ) : Type := Fin n → ℤˣ

/-- A Boolean function `f : {-1, 1}ⁿ → {-1, 1}`. -/
abbrev BooleanFunction (n : ℕ) : Type := Cube n → ℤˣ

/-- The Walsh function `w_T(x) = ∏_{j ∈ T} x_j`. -/
def walsh {n : ℕ} (T : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ j ∈ T, ((x j : ℤ) : ℝ)

/-- The Walsh coefficient `f̂(T) = 𝔼[f w_T] = 2⁻ⁿ ∑_x f(x) w_T(x)`, for the uniform measure on
the cube. -/
noncomputable def walshCoeff {n : ℕ} (f : BooleanFunction n) (T : Finset (Fin n)) : ℝ :=
  (2 ^ n : ℝ)⁻¹ * ∑ x : Cube n, ((f x : ℤ) : ℝ) * walsh T x

/-- The support of the spectrum `S(f) = {T : f̂(T) ≠ 0}`. -/
noncomputable def spectrumSupport {n : ℕ} (f : BooleanFunction n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun T => walshCoeff f T ≠ 0

/-- The degree `deg(f) = max {|T| : T ∈ S(f)}` of the Walsh expansion of `f`. -/
noncomputable def degree {n : ℕ} (f : BooleanFunction n) : ℕ :=
  (spectrumSupport f).sup Finset.card

/-- The variable `x_i` is relevant for `f` if changing the sign of `x_i` changes the value of `f`
at some point of the cube. -/
def IsRelevant {n : ℕ} (f : BooleanFunction n) (i : Fin n) : Prop :=
  ∃ x : Cube n, f (Function.update x i (-x i)) ≠ f x

open Classical in
/-- The set `R(f)` of indices of the relevant variables of `f`; its cardinality is `R(f)`. -/
noncomputable def relevantSet {n : ℕ} (f : BooleanFunction n) : Finset (Fin n) :=
  Finset.univ.filter fun i => IsRelevant f i

/-- The values of `R(f)` over all Boolean functions `f : {-1, 1}ⁿ → {-1, 1}` with `deg(f) ≤ d`
and `n ≥ 1`. -/
def relevantCounts (d : ℕ) : Set ℕ :=
  {N | ∃ n : ℕ, 1 ≤ n ∧ ∃ f : BooleanFunction n, degree f ≤ d ∧ (relevantSet f).card = N}

/-- `R_d = max {R(f) : f : {-1, 1}ⁿ → {-1, 1}, deg(f) ≤ d, n ≥ 1}`. -/
noncomputable def maxRelevant (d : ℕ) : ℕ :=
  sSup (relevantCounts d)

end MaximalRelevantVariables
end MRV_File_Basic

-- === FILE: Fourier.lean ===
section MRV_File_Fourier




/-!
# Fourier analysis on a finite sign cube

Functions `(ι → ℤˣ) → ℝ` on the sign cube indexed by a finite type `ι`, their expansion in the
characters `χ_S(x) = ∏_{i ∈ S} xᵢ`, Parseval's identity, and degree bounds.
-/

open Finset

namespace MaximalRelevantVariables

/-- The real number `±1` represented by a sign. -/
def sgn (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

@[simp] lemma sgn_one : sgn 1 = 1 := by simp [sgn]

@[simp] lemma sgn_neg (u : ℤˣ) : sgn (-u) = -sgn u := by simp [sgn]

lemma sgn_mul (u v : ℤˣ) : sgn (u * v) = sgn u * sgn v := by simp [sgn]

lemma sgn_eq_one_or (u : ℤˣ) : sgn u = 1 ∨ sgn u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn]

@[simp] lemma sgn_mul_self (u : ℤˣ) : sgn u * sgn u = 1 := by
  rcases sgn_eq_one_or u with h | h <;> rw [h] <;> norm_num

@[simp] lemma sgn_sq (u : ℤˣ) : sgn u ^ 2 = 1 := by rw [sq, sgn_mul_self]

lemma sgn_ne_zero (u : ℤˣ) : sgn u ≠ 0 := by
  rcases sgn_eq_one_or u with h | h <;> rw [h] <;> norm_num

lemma sgn_injective : Function.Injective sgn := by
  intro u v h
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  all_goals first | rfl | (exfalso; norm_num [sgn] at h)

lemma sum_sgn : ∑ u : ℤˣ, sgn u = 0 := by
  have h := Equiv.sum_comp (Equiv.neg ℤˣ) sgn
  simp only [Equiv.neg_apply, sgn_neg, Finset.sum_neg_distrib] at h
  linarith

lemma units_ne_neg_self (u : ℤˣ) : u ≠ -u := by
  intro h
  have := congrArg sgn h
  rw [sgn_neg] at this
  exact sgn_ne_zero u (by linarith)

lemma neg_units_ne_self (u : ℤˣ) : -u ≠ u := fun h => units_ne_neg_self u h.symm

lemma sgn_eq_neg_of_ne {u v : ℤˣ} (h : u ≠ v) : sgn v = -sgn u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  all_goals first | exact absurd rfl h | simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The character `χ_S(x) = ∏_{i ∈ S} xᵢ`. -/
def chi (S : Finset ι) (x : ι → ℤˣ) : ℝ := ∏ i ∈ S, sgn (x i)

@[simp] lemma chi_empty (x : ι → ℤˣ) : chi ∅ x = 1 := by simp [chi]

lemma chi_singleton (i : ι) (x : ι → ℤˣ) : chi {i} x = sgn (x i) := by simp [chi]

lemma chi_eq_prod_ite (S : Finset ι) (x : ι → ℤˣ) :
    chi S x = ∏ i, if i ∈ S then sgn (x i) else 1 := by
  rw [chi, Finset.prod_ite_mem univ S]
  simp

lemma chi_mul (S T : Finset ι) (x : ι → ℤˣ) : chi S x * chi T x = chi (symmDiff S T) x := by
  rw [chi_eq_prod_ite, chi_eq_prod_ite, chi_eq_prod_ite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, Finset.mem_symmDiff]

lemma chi_mul_self (S : Finset ι) (x : ι → ℤˣ) : chi S x * chi S x = 1 := by
  rw [chi_mul, symmDiff_self, Finset.bot_eq_empty, chi_empty]

lemma chi_eq_one_or (S : Finset ι) (x : ι → ℤˣ) : chi S x = 1 ∨ chi S x = -1 := by
  have h := chi_mul_self S x
  have : (chi S x - 1) * (chi S x + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

lemma chi_ne_zero (S : Finset ι) (x : ι → ℤˣ) : chi S x ≠ 0 := by
  rcases chi_eq_one_or S x with h | h <;> rw [h] <;> norm_num

lemma chi_update_of_mem {S : Finset ι} {i : ι} (hi : i ∈ S) (x : ι → ℤˣ) (v : ℤˣ) :
    chi S (Function.update x i v) = sgn v * chi (S.erase i) x := by
  rw [chi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma chi_update_of_notMem {S : Finset ι} {i : ι} (hi : i ∉ S) (x : ι → ℤˣ) (v : ℤˣ) :
    chi S (Function.update x i v) = chi S x := by
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]

lemma chi_eq_mul_erase {S : Finset ι} {i : ι} (hi : i ∈ S) (x : ι → ℤˣ) :
    chi S x = sgn (x i) * chi (S.erase i) x := by
  rw [chi, ← Finset.mul_prod_erase S _ hi]
  rfl

/-- Flip the `i`-th sign. -/
def flip (i : ι) (x : ι → ℤˣ) : ι → ℤˣ := Function.update x i (-x i)

lemma flip_flip (i : ι) (x : ι → ℤˣ) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

/-- Flipping a sign is an involution of the cube. -/
def flipEquiv (i : ι) : (ι → ℤˣ) ≃ (ι → ℤˣ) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

lemma chi_flip_of_mem {S : Finset ι} {i : ι} (hi : i ∈ S) (x : ι → ℤˣ) :
    chi S (flip i x) = -chi S x := by
  rw [flip, chi_update_of_mem hi, chi_eq_mul_erase hi x, sgn_neg]
  ring

lemma chi_flip_of_notMem {S : Finset ι} {i : ι} (hi : i ∉ S) (x : ι → ℤˣ) :
    chi S (flip i x) = chi S x := chi_update_of_notMem hi x _

/-- Sum of a function that changes sign under a flip vanishes. -/
lemma sum_eq_zero_of_flip_neg (i : ι) (g : (ι → ℤˣ) → ℝ) (hg : ∀ x, g (flip i x) = -g x) :
    ∑ x, g x = 0 := by
  have h := (flipEquiv i).sum_comp g
  simp only [flipEquiv, Equiv.coe_fn_mk, hg, Finset.sum_neg_distrib] at h
  linarith

lemma card_cube : Fintype.card (ι → ℤˣ) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_units_int]

lemma sum_chi (S : Finset ι) :
    ∑ x : ι → ℤˣ, chi S x = if S = ∅ then (2 : ℝ) ^ Fintype.card ι else 0 := by
  split_ifs with h
  · subst h
    simp only [chi_empty, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact sum_eq_zero_of_flip_neg i _ (chi_flip_of_mem hi)

/-- Orthogonality of characters. -/
lemma sum_chi_mul_chi (S T : Finset ι) :
    ∑ x : ι → ℤˣ, chi S x * chi T x = if S = T then (2 : ℝ) ^ Fintype.card ι else 0 := by
  simp_rw [chi_mul, sum_chi, Finset.symmDiff_eq_empty]

/-- Dual orthogonality of characters. -/
lemma sum_chi_mul_chi_dual (x y : ι → ℤˣ) :
    ∑ S : Finset ι, chi S x * chi S y = if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have h : ∀ S : Finset ι, chi S x * chi S y = ∏ i ∈ S, (sgn (x i) * sgn (y i)) := by
    intro S
    simp [chi, Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with hxy
  · subst hxy
    simp only [sgn_mul_self, Finset.prod_const, Finset.card_univ]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      push Not at hc
      exact hxy (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases Int.units_eq_one_or (x i) with hx | hx <;>
      rcases Int.units_eq_one_or (y i) with hy | hy <;>
      simp_all [sgn]

/-- The Fourier coefficient `f̂(S) = 𝔼[f χ_S]`. -/
noncomputable def fourier (φ : (ι → ℤˣ) → ℝ) (S : Finset ι) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x, φ x * chi S x

lemma two_pow_card_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity

lemma two_pow_card_ne_zero : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := two_pow_card_pos.ne'

lemma sum_mul_chi_eq (φ : (ι → ℤˣ) → ℝ) (S : Finset ι) :
    ∑ x, φ x * chi S x = (2 : ℝ) ^ Fintype.card ι * fourier φ S := by
  rw [fourier, ← mul_assoc, mul_inv_cancel₀ two_pow_card_ne_zero, one_mul]

/-- Fourier expansion: every function is a combination of characters. -/
theorem fourier_expansion (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    φ x = ∑ S : Finset ι, fourier φ S * chi S x := by
  have h : ∀ S : Finset ι, fourier φ S * chi S x =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ y, φ y * (chi S y * chi S x) := by
    intro S
    rw [fourier, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_chi_mul_chi_dual, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  field_simp

/-- Uniqueness of the Fourier expansion. -/
theorem fourier_of_eq_sum {φ : (ι → ℤˣ) → ℝ} {c : Finset ι → ℝ}
    (h : ∀ x, φ x = ∑ S, c S * chi S x) (T : Finset ι) : fourier φ T = c T := by
  have h1 : ∑ x, φ x * chi T x = ∑ S, c S * ∑ x, chi S x * chi T x := by
    simp_rw [h, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [fourier, h1]
  simp_rw [sum_chi_mul_chi, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

lemma eq_zero_of_fourier_eq_zero {φ : (ι → ℤˣ) → ℝ} (h : ∀ S, fourier φ S = 0) (x : ι → ℤˣ) :
    φ x = 0 := by
  rw [fourier_expansion φ x]
  simp [h]

lemma exists_fourier_ne_zero {φ : (ι → ℤˣ) → ℝ} {x : ι → ℤˣ} (hx : φ x ≠ 0) :
    ∃ S, fourier φ S ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (eq_zero_of_fourier_eq_zero h x)

lemma exists_ne_zero_of_fourier_ne_zero {φ : (ι → ℤˣ) → ℝ} {S : Finset ι}
    (h : fourier φ S ≠ 0) : ∃ x, φ x ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  simp [fourier, hc]

/-- Parseval's identity. -/
theorem sum_mul_eq (φ ψ : (ι → ℤˣ) → ℝ) :
    ∑ x, φ x * ψ x = (2 : ℝ) ^ Fintype.card ι * ∑ S, fourier φ S * fourier ψ S := by
  have h1 : ∑ x, φ x * ψ x = ∑ S, fourier φ S * ∑ x, chi S x * ψ x := by
    conv_lhs => arg 2; ext x; rw [fourier_expansion φ x]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have : ∑ x, chi S x * ψ x = (2 : ℝ) ^ Fintype.card ι * fourier ψ S := by
    rw [← sum_mul_chi_eq]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [this]
  ring

theorem sum_sq_eq (φ : (ι → ℤˣ) → ℝ) :
    ∑ x, φ x ^ 2 = (2 : ℝ) ^ Fintype.card ι * ∑ S, fourier φ S ^ 2 := by
  simp_rw [sq]
  exact sum_mul_eq φ φ

/-! ### Linearity of the Fourier transform -/

lemma fourier_add (φ ψ : (ι → ℤˣ) → ℝ) (S : Finset ι) :
    fourier (fun x => φ x + ψ x) S = fourier φ S + fourier ψ S := by
  simp only [fourier, add_mul, Finset.sum_add_distrib, mul_add]

lemma fourier_const_mul (a : ℝ) (φ : (ι → ℤˣ) → ℝ) (S : Finset ι) :
    fourier (fun x => a * φ x) S = a * fourier φ S := by
  simp only [fourier, mul_assoc, ← Finset.mul_sum]
  ring

lemma fourier_sum {α : Type*} (s : Finset α) (φ : α → (ι → ℤˣ) → ℝ) (S : Finset ι) :
    fourier (fun x => ∑ j ∈ s, φ j x) S = ∑ j ∈ s, fourier (φ j) S := by
  simp only [fourier, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]

lemma fourier_zero (S : Finset ι) : fourier (fun _ => (0 : ℝ)) S = 0 := by simp [fourier]

lemma fourier_chi (S T : Finset ι) : fourier (chi S) T = if S = T then 1 else 0 := by
  rw [fourier, sum_chi_mul_chi]
  split_ifs
  · field_simp
  · simp

/-! ### Degree -/

/-- `φ` has real multilinear degree at most `k`. -/
def DegLE (φ : (ι → ℤˣ) → ℝ) (k : ℕ) : Prop := ∀ S : Finset ι, k < S.card → fourier φ S = 0

lemma DegLE.mono {φ : (ι → ℤˣ) → ℝ} {k k' : ℕ} (h : DegLE φ k) (hk : k ≤ k') : DegLE φ k' :=
  fun S hS => h S (lt_of_le_of_lt hk hS)

lemma DegLE.congr {φ ψ : (ι → ℤˣ) → ℝ} {k : ℕ} (h : DegLE φ k) (hφψ : ∀ x, φ x = ψ x) :
    DegLE ψ k := by
  have : φ = ψ := funext hφψ
  exact this ▸ h

lemma DegLE.add {φ ψ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) (hψ : DegLE ψ k) :
    DegLE (fun x => φ x + ψ x) k := fun S hS => by rw [fourier_add, hφ S hS, hψ S hS, add_zero]

lemma DegLE.const_mul {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) (a : ℝ) :
    DegLE (fun x => a * φ x) k := fun S hS => by rw [fourier_const_mul, hφ S hS, mul_zero]

lemma DegLE.sum {α : Type*} {s : Finset α} {φ : α → (ι → ℤˣ) → ℝ} {k : ℕ}
    (h : ∀ j ∈ s, DegLE (φ j) k) : DegLE (fun x => ∑ j ∈ s, φ j x) k := fun S hS => by
  rw [fourier_sum]
  exact Finset.sum_eq_zero fun j hj => h j hj S hS

lemma degLE_zero_fun (k : ℕ) : DegLE (fun _ : ι → ℤˣ => (0 : ℝ)) k := fun S _ => fourier_zero S

lemma degLE_chi (S : Finset ι) : DegLE (chi S) S.card := fun T hT => by
  have hST : S ≠ T := by
    rintro rfl
    exact lt_irrefl _ hT
  simp [fourier_chi, hST]

lemma degLE_const (c : ℝ) (k : ℕ) : DegLE (fun _ : ι → ℤˣ => c) k := by
  have h := (degLE_chi (∅ : Finset ι)).const_mul c
  refine (h.congr fun x => by simp).mono (by simp)

lemma degLE_iff_exists (φ : (ι → ℤˣ) → ℝ) (k : ℕ) :
    DegLE φ k ↔ ∃ c : Finset ι → ℝ, (∀ S, k < S.card → c S = 0) ∧
      ∀ x, φ x = ∑ S, c S * chi S x := by
  constructor
  · intro h
    exact ⟨fourier φ, h, fourier_expansion φ⟩
  · rintro ⟨c, hc, hφ⟩ S hS
    rw [fourier_of_eq_sum hφ S]
    exact hc S hS

lemma card_symmDiff_le (S T : Finset ι) : (symmDiff S T).card ≤ S.card + T.card := by
  calc (symmDiff S T).card ≤ (S ∪ T).card := Finset.card_le_card (by
        intro i hi
        rw [Finset.mem_symmDiff] at hi
        rw [Finset.mem_union]
        tauto)
    _ ≤ S.card + T.card := Finset.card_union_le S T

/-- The degree of a product is at most the sum of the degrees. -/
lemma DegLE.mul {φ ψ : (ι → ℤˣ) → ℝ} {a b : ℕ} (hφ : DegLE φ a) (hψ : DegLE ψ b) :
    DegLE (fun x => φ x * ψ x) (a + b) := by
  have hexp : ∀ x, φ x * ψ x =
      ∑ S : Finset ι, ∑ T : Finset ι, fourier φ S * fourier ψ T * chi (symmDiff S T) x := by
    intro x
    rw [fourier_expansion φ x, fourier_expansion ψ x, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    rw [← chi_mul]
    ring
  refine DegLE.congr ?_ (fun x => (hexp x).symm)
  refine DegLE.sum fun S _ => DegLE.sum fun T _ => ?_
  by_cases hS : fourier φ S = 0
  · exact (degLE_zero_fun _).congr fun x => by rw [hS]; ring
  by_cases hT : fourier ψ T = 0
  · exact (degLE_zero_fun _).congr fun x => by rw [hT]; ring
  have hSa : S.card ≤ a := by
    by_contra h
    exact hS (hφ S (not_le.mp h))
  have hTb : T.card ≤ b := by
    by_contra h
    exact hT (hψ T (not_le.mp h))
  exact ((degLE_chi _).mono ((card_symmDiff_le S T).trans (Nat.add_le_add hSa hTb))).const_mul _

/-- A function depending only on the coordinates in `J` has degree at most `|J|`. -/
lemma degLE_of_dependsOn (J : Finset ι) (φ : (ι → ℤˣ) → ℝ)
    (hφ : ∀ x y, (∀ i ∈ J, x i = y i) → φ x = φ y) : DegLE φ J.card := by
  intro S hS
  obtain ⟨i, hiS, hiJ⟩ : ∃ i ∈ S, i ∉ J := by
    by_contra h
    push Not at h
    exact absurd (Finset.card_le_card h) (not_le.mpr hS)
  have hzero : ∑ x, φ x * chi S x = 0 := by
    refine sum_eq_zero_of_flip_neg i _ fun x => ?_
    rw [chi_flip_of_mem hiS]
    have : φ (flip i x) = φ x := by
      refine hφ _ _ fun j hj => ?_
      have hji : j ≠ i := fun h => hiJ (h ▸ hj)
      simp [flip, Function.update_of_ne hji]
    rw [this]
    ring
  rw [fourier, hzero, mul_zero]

/-! ### Pulling back along an injection of index types -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma chi_comp_embedding (e : ι ↪ κ) (S : Finset ι) (w : κ → ℤˣ) :
    chi S (fun i => w (e i)) = chi (S.map e) w := by
  rw [chi, chi, Finset.prod_map]

/-- Degree bounds are preserved when the variables are renamed injectively. -/
lemma DegLE.comp_embedding {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) (e : ι ↪ κ) :
    DegLE (fun w : κ → ℤˣ => φ (fun i => w (e i))) k := by
  have hexp : ∀ w : κ → ℤˣ,
      φ (fun i => w (e i)) = ∑ S : Finset ι, fourier φ S * chi (S.map e) w := by
    intro w
    rw [fourier_expansion φ]
    simp_rw [chi_comp_embedding]
  refine DegLE.congr ?_ (fun w => (hexp w).symm)
  refine DegLE.sum fun S _ => ?_
  by_cases hS : fourier φ S = 0
  · exact (degLE_zero_fun _).congr fun x => by rw [hS]; ring
  have hSk : S.card ≤ k := by
    by_contra h
    exact hS (hφ S (not_le.mp h))
  exact ((degLE_chi _).mono (by rw [Finset.card_map]; exact hSk)).const_mul _

end MaximalRelevantVariables
end MRV_File_Fourier

-- === FILE: Derivative.lean ===
section MRV_File_Derivative




/-!
# Restrictions, derivatives and the minimum-support bound

`glue A a y` keeps the coordinates of `a` on `A` and those of `y` elsewhere. The sign derivative
is `∂ᵢφ(x) = (φ(x|xᵢ=1) - φ(x|xᵢ=-1))/2`. A nonzero function of degree at most `k` is nonzero on
at least a `2⁻ᵏ` fraction of the cube (page 1 of the paper: fix everything outside a highest
monomial).
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Restrictions -/

/-- The point equal to `a` on `A` and to `y` off `A`. -/
def glue (A : Finset ι) (a y : ι → ℤˣ) : ι → ℤˣ := fun j => if j ∈ A then a j else y j

lemma chi_glue (S A : Finset ι) (a y : ι → ℤˣ) :
    chi S (glue A a y) = chi (S ∩ A) a * chi (S \ A) y := by
  rw [chi_eq_prod_ite, chi_eq_prod_ite, chi_eq_prod_ite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hA : i ∈ A <;> simp [glue, hS, hA]

/-- Fourier coefficients of a restriction. -/
theorem fourier_comp_glue (φ : (ι → ℤˣ) → ℝ) (A : Finset ι) (a : ι → ℤˣ) (U : Finset ι) :
    fourier (fun y => φ (glue A a y)) U =
      ∑ S ∈ univ.filter (fun S => S \ A = U), fourier φ S * chi (S ∩ A) a := by
  have hexp : (fun y => φ (glue A a y)) =
      fun y => ∑ S : Finset ι, (fourier φ S * chi (S ∩ A) a) * chi (S \ A) y := by
    funext y
    rw [fourier_expansion φ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_glue]
    ring
  rw [hexp, fourier_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourier_const_mul, fourier_chi]
  split_ifs <;> ring

lemma sdiff_compl_eq_inter (S T : Finset ι) : S \ Tᶜ = S ∩ T := by
  ext i
  simp

/-! ### Derivatives -/

/-- The sign derivative `∂ᵢφ`. -/
noncomputable def deriv (i : ι) (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) : ℝ :=
  (φ (Function.update x i 1) - φ (Function.update x i (-1))) / 2

/-- Sums over sets containing `i` can be reindexed by sets avoiding `i`. -/
lemma sum_ite_mem_eq (i : ι) (g : Finset ι → ℝ) :
    ∑ T : Finset ι, (if i ∈ T then g T else 0) =
      ∑ S : Finset ι, (if i ∈ S then 0 else g (insert i S)) := by
  rw [← Finset.sum_filter, Finset.sum_ite, Finset.sum_const_zero, zero_add]
  symm
  refine Finset.sum_nbij' (fun S => insert i S) (fun T => T.erase i) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp
  · intro T hT
    simp
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.erase_insert hS
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.insert_erase hT
  · intro S _
    rfl

theorem deriv_eq_sum (i : ι) (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    deriv i φ x = ∑ S : Finset ι, (if i ∈ S then 0 else fourier φ (insert i S)) * chi S x := by
  have h1 : deriv i φ x =
      ∑ T : Finset ι, (if i ∈ T then fourier φ T * chi (T.erase i) x else 0) := by
    rw [deriv, fourier_expansion φ (Function.update x i 1),
      fourier_expansion φ (Function.update x i (-1)), ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with hT
    · rw [chi_update_of_mem hT, chi_update_of_mem hT]
      simp only [sgn_one, sgn_neg]
      ring
    · rw [chi_update_of_notMem hT, chi_update_of_notMem hT]
      ring
  rw [h1, sum_ite_mem_eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · ring
  · rw [Finset.erase_insert hS]

theorem fourier_deriv (i : ι) (φ : (ι → ℤˣ) → ℝ) (S : Finset ι) :
    fourier (deriv i φ) S = if i ∈ S then 0 else fourier φ (insert i S) :=
  fourier_of_eq_sum (deriv_eq_sum i φ) S

lemma DegLE.deriv {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (h : DegLE φ k) (i : ι) :
    DegLE (deriv i φ) (k - 1) := by
  intro S hS
  rw [fourier_deriv]
  split_ifs with hi
  · rfl
  · apply h
    rw [Finset.card_insert_of_notMem hi]
    omega

/-- Parseval for a derivative: `‖∂ᵢφ‖² = ∑_{T ∋ i} φ̂(T)²`. -/
theorem sum_sq_deriv (i : ι) (φ : (ι → ℤˣ) → ℝ) :
    ∑ x, deriv i φ x ^ 2 =
      (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (if i ∈ T then fourier φ T ^ 2 else 0) := by
  rw [sum_sq_eq, sum_ite_mem_eq]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourier_deriv]
  split_ifs <;> ring

lemma exists_deriv_ne_zero_iff (i : ι) (φ : (ι → ℤˣ) → ℝ) :
    (∃ x, deriv i φ x ≠ 0) ↔ ∃ T, i ∈ T ∧ fourier φ T ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨S, hS⟩ := exists_fourier_ne_zero hx
    rw [fourier_deriv] at hS
    split_ifs at hS with hi
    · exact absurd rfl hS
    · exact ⟨insert i S, Finset.mem_insert_self i S, hS⟩
  · rintro ⟨T, hiT, hT⟩
    apply exists_ne_zero_of_fourier_ne_zero (S := T.erase i)
    simp [fourier_deriv, Finset.insert_erase hiT, hT]

/-! ### The minimum-support bound -/

/-- A nonzero function of degree at most `k` on `n` signs is nonzero at `2ⁿ⁻ᵏ` or more points. -/
theorem card_support_ge {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) {x₀ : ι → ℤˣ}
    (hx₀ : φ x₀ ≠ 0) :
    2 ^ Fintype.card ι ≤ 2 ^ k * (univ.filter fun x => φ x ≠ 0).card := by
  obtain ⟨S₀, hS₀⟩ := exists_fourier_ne_zero hx₀
  have hne : (univ.filter fun S : Finset ι => fourier φ S ≠ 0).Nonempty :=
    ⟨S₀, by simp [hS₀]⟩
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hTmax
  have hTk : T.card ≤ k := by
    by_contra h
    exact hT (hφ T (not_le.mp h))
  have key : ∀ z : ι → ℤˣ, ∃ y, φ (glue Tᶜ z y) ≠ 0 := by
    intro z
    have hcoef : fourier (fun y => φ (glue Tᶜ z y)) T = fourier φ T := by
      rw [fourier_comp_glue, Finset.sum_eq_single T]
      · rw [Finset.inter_compl, chi_empty, mul_one]
      · intro S hS hST
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rw [sdiff_compl_eq_inter] at hS
        have hsub : T ⊆ S := by
          rw [← hS]
          exact Finset.inter_subset_left
        have hlt : T.card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hST h.symm⟩)
        by_cases hS0 : fourier φ S = 0
        · simp [hS0]
        · exact absurd (hTmax S hS0) (not_le.mpr hlt)
      · intro h
        simp at h
    exact exists_ne_zero_of_fourier_ne_zero (hcoef ▸ hT)
  choose y hy using key
  let ext : ({i // i ∉ T} → ℤˣ) → (ι → ℤˣ) := fun w i => if h : i ∈ T then 1 else w ⟨i, h⟩
  let emb : ({i // i ∉ T} → ℤˣ) → (ι → ℤˣ) := fun w => glue Tᶜ (ext w) (y (ext w))
  have hcard : (univ : Finset ({i // i ∉ T} → ℤˣ)).card ≤
      (univ.filter fun x => φ x ≠ 0).card := by
    apply Finset.card_le_card_of_injOn emb
    · intro w _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy _
    · intro w _ w' _ h
      funext ⟨i, hi⟩
      have := congrFun h i
      simpa [emb, glue, ext, hi] using this
  have hc : (univ : Finset ({i // i ∉ T} → ℤˣ)).card = 2 ^ (Fintype.card ι - T.card) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_subtype_compl,
      Fintype.card_coe]
  have hTn : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  calc 2 ^ Fintype.card ι = 2 ^ T.card * 2 ^ (Fintype.card ι - T.card) := by
        rw [← pow_add]
        congr 1
        omega
    _ ≤ 2 ^ k * (univ.filter fun x => φ x ≠ 0).card :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hTk) (hc ▸ hcard)

end MaximalRelevantVariables
end MRV_File_Derivative

-- === FILE: Boolean.lean ===
section MRV_File_Boolean




/-!
# Boolean functions and the maximal number of relevant variables

Sign-valued functions on a finite sign cube, their relevant variables, the influence bound
`r(f) ≤ d 2^{d-1}` from page 1 of the paper, and `R d`, the largest number of relevant variables of
a Boolean function of real degree at most `d` on any finite sign cube.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Boolean function as a real-valued function. -/
def toReal (f : (ι → ℤˣ) → ℤˣ) : (ι → ℤˣ) → ℝ := fun x => sgn (f x)

/-- The variable `i` is relevant to `f`. -/
def IsRel (f : (ι → ℤˣ) → ℤˣ) (i : ι) : Prop := ∃ x, f (Function.update x i (-x i)) ≠ f x

open Classical in
/-- The relevant variables of `f`. -/
noncomputable def relSet (f : (ι → ℤˣ) → ℤˣ) : Finset ι := univ.filter fun i => IsRel f i

lemma mem_relSet {f : (ι → ℤˣ) → ℤˣ} {i : ι} : i ∈ relSet f ↔ IsRel f i := by
  simp [relSet]

lemma toReal_sq (f : (ι → ℤˣ) → ℤˣ) (x : ι → ℤˣ) : toReal f x ^ 2 = 1 := sgn_sq _

lemma sum_sq_fourier_toReal (f : (ι → ℤˣ) → ℤˣ) : ∑ S, fourier (toReal f) S ^ 2 = 1 := by
  have h := sum_sq_eq (toReal f)
  simp only [toReal_sq, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul,
    mul_one] at h
  push_cast at h
  have hpos := two_pow_card_pos (ι := ι)
  field_simp at h
  linarith

lemma deriv_toReal (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ) :
    deriv i (toReal f) x =
      (sgn (f (Function.update x i 1)) - sgn (f (Function.update x i (-1)))) / 2 :=
  rfl

lemma deriv_toReal_cases (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ) :
    deriv i (toReal f) x = 0 ∨ deriv i (toReal f) x = 1 ∨ deriv i (toReal f) x = -1 := by
  rw [deriv_toReal]
  rcases sgn_eq_one_or (f (Function.update x i 1)) with h1 | h1 <;>
    rcases sgn_eq_one_or (f (Function.update x i (-1))) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

lemma deriv_toReal_ne_zero_iff (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ) :
    deriv i (toReal f) x ≠ 0 ↔ f (Function.update x i 1) ≠ f (Function.update x i (-1)) := by
  rw [deriv_toReal, Ne, div_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h h'
    exact h (Or.inl (by rw [h']))
  · rintro h (h' | h')
    · exact h (sgn_injective h')
    · norm_num at h'

lemma sq_deriv_toReal (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ) :
    deriv i (toReal f) x ^ 2 = if deriv i (toReal f) x = 0 then 0 else 1 := by
  rcases deriv_toReal_cases f i x with h | h | h <;> rw [h] <;> norm_num

lemma isRel_iff_exists_deriv (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    IsRel f i ↔ ∃ x, deriv i (toReal f) x ≠ 0 := by
  simp only [deriv_toReal_ne_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rcases Int.units_eq_one_or (x i) with h | h
    · have hx' : Function.update x i 1 = x := by rw [← h, Function.update_eq_self]
      rw [h] at hx
      rw [hx']
      exact hx.symm
    · have hx' : Function.update x i (-1) = x := by rw [← h, Function.update_eq_self]
      rw [h, neg_neg] at hx
      rw [hx']
      exact hx
  · rintro ⟨x, hx⟩
    refine ⟨Function.update x i 1, ?_⟩
    rw [Function.update_self, Function.update_idem]
    exact fun h => hx h.symm

lemma isRel_iff_fourier (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    IsRel f i ↔ ∃ T, i ∈ T ∧ fourier (toReal f) T ≠ 0 := by
  rw [isRel_iff_exists_deriv, exists_deriv_ne_zero_iff]

lemma mem_relSet_of_fourier {f : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (hT : fourier (toReal f) T ≠ 0)
    {i : ι} (hi : i ∈ T) : i ∈ relSet f :=
  mem_relSet.mpr ((isRel_iff_fourier f i).mpr ⟨T, hi, hT⟩)

lemma fourier_toReal_eq_zero_of_card {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    {S : Finset ι} (hS : fourier (toReal f) S ≠ 0) : S.card ≤ d := by
  by_contra h
  exact hS (hf S (not_le.mp h))

/-- The number of points where a nonzero derivative is nonzero is `‖∂ᵢf‖²` times `2ⁿ`. -/
lemma sum_sq_deriv_toReal_eq_card (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    ∑ x, deriv i (toReal f) x ^ 2 = ((univ.filter fun x => deriv i (toReal f) x ≠ 0).card : ℝ) := by
  simp_rw [sq_deriv_toReal]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all

/-- Each relevant variable has influence at least `2^{1-d}`. -/
lemma influence_ge (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) {i : ι}
    (hi : IsRel f i) :
    1 ≤ (2 : ℝ) ^ (d - 1) * ∑ T : Finset ι, (if i ∈ T then fourier (toReal f) T ^ 2 else 0) := by
  obtain ⟨x₀, hx₀⟩ := (isRel_iff_exists_deriv f i).mp hi
  have hsupp := card_support_ge (hf.deriv i) hx₀
  have hsum := sum_sq_deriv i (toReal f)
  rw [sum_sq_deriv_toReal_eq_card] at hsum
  have hsupp' : ((2 : ℝ) ^ Fintype.card ι) ≤
      (2 : ℝ) ^ (d - 1) * ((univ.filter fun x => deriv i (toReal f) x ≠ 0).card : ℝ) := by
    exact_mod_cast hsupp
  rw [hsum] at hsupp'
  have hpos := two_pow_card_pos (ι := ι)
  nlinarith

lemma sum_card_mul (g : Finset ι → ℝ) :
    ∑ i, ∑ T : Finset ι, (if i ∈ T then g T else 0) = ∑ T : Finset ι, (T.card : ℝ) * g T := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- The total influence of a Boolean function of degree at most `d` is at most `d`. -/
lemma total_influence_le (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) :
    ∑ i, ∑ T : Finset ι, (if i ∈ T then fourier (toReal f) T ^ 2 else 0) ≤ d := by
  rw [sum_card_mul]
  calc ∑ T : Finset ι, (T.card : ℝ) * fourier (toReal f) T ^ 2
      ≤ ∑ T : Finset ι, (d : ℝ) * fourier (toReal f) T ^ 2 := by
        refine Finset.sum_le_sum fun T _ => ?_
        by_cases hT : fourier (toReal f) T = 0
        · simp [hT]
        · have := fourier_toReal_eq_zero_of_card hf hT
          have : (T.card : ℝ) ≤ d := by exact_mod_cast this
          nlinarith [sq_nonneg (fourier (toReal f) T)]
    _ = d := by rw [← Finset.mul_sum, sum_sq_fourier_toReal, mul_one]

/-- A Boolean function of degree at most `d` has at most `d 2^{d-1}` relevant variables. -/
theorem card_relSet_le (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) :
    (relSet f).card ≤ d * 2 ^ (d - 1) := by
  have h1 : ((relSet f).card : ℝ) ≤
      (2 : ℝ) ^ (d - 1) * ∑ i ∈ relSet f, ∑ T : Finset ι,
        (if i ∈ T then fourier (toReal f) T ^ 2 else 0) := by
    rw [Finset.mul_sum]
    calc ((relSet f).card : ℝ) = ∑ i ∈ relSet f, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => influence_ge f hf (mem_relSet.mp hi)
  have h2 : ∑ i ∈ relSet f, ∑ T : Finset ι, (if i ∈ T then fourier (toReal f) T ^ 2 else 0) ≤
      ∑ i, ∑ T : Finset ι, (if i ∈ T then fourier (toReal f) T ^ 2 else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _
    exact Finset.sum_nonneg fun T _ => by split_ifs <;> positivity
  have h3 := total_influence_le f hf
  have : ((relSet f).card : ℝ) ≤ (d : ℝ) * 2 ^ (d - 1) := by
    have hpow : (0 : ℝ) ≤ 2 ^ (d - 1) := by positivity
    nlinarith
  exact_mod_cast this

/-! ### Renaming variables -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Transport a Boolean function along a bijection of index types. -/
def comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) : (κ → ℤˣ) → ℤˣ := fun w => f (fun i => w (e i))

lemma DegLE.comap {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d) (e : ι ≃ κ) :
    DegLE (toReal (comap e f)) d :=
  hf.comp_embedding e.toEmbedding

lemma isRel_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    IsRel (comap e f) (e i) ↔ IsRel f i := by
  have hupd : ∀ (w : κ → ℤˣ) (v : ℤˣ),
      (fun j => Function.update w (e i) v (e j)) = Function.update (fun j => w (e j)) i v := by
    intro w v
    exact Function.update_comp_eq_of_injective w e.injective i v
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun j => w (e j), ?_⟩
    simpa [comap, hupd] using hw
  · rintro ⟨x, hx⟩
    refine ⟨fun k => x (e.symm k), ?_⟩
    simp only [comap]
    convert hx using 2
    · funext j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.update_of_ne (e.injective.ne hj), Function.update_of_ne hj]
        simp
    · funext j
      simp

lemma relSet_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) :
    relSet (comap e f) = (relSet f).map e.toEmbedding := by
  ext k
  rw [Finset.mem_map_equiv, mem_relSet, mem_relSet, ← isRel_comap e f, Equiv.apply_symm_apply]

lemma card_relSet_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) :
    (relSet (comap e f)).card = (relSet f).card := by
  rw [relSet_comap, Finset.card_map]

/-! ### The definitions of `Basic` -/

lemma walshCoeff_eq_fourier {n : ℕ} (f : BooleanFunction n) (T : Finset (Fin n)) :
    walshCoeff f T = fourier (toReal f) T := by
  simp [walshCoeff, fourier, walsh, chi, toReal, sgn, Fintype.card_fin]

lemma degree_le_iff {n : ℕ} (f : BooleanFunction n) (d : ℕ) :
    degree f ≤ d ↔ DegLE (toReal f) d := by
  constructor
  · intro h S hS
    by_contra hne
    have hmem : S ∈ spectrumSupport f := by
      simp [spectrumSupport, walshCoeff_eq_fourier, hne]
    have := Finset.le_sup (f := Finset.card) hmem
    unfold degree at h
    omega
  · intro h
    apply Finset.sup_le
    intro S hS
    simp only [spectrumSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      walshCoeff_eq_fourier] at hS
    by_contra hlt
    exact hS (h S (not_le.mp hlt))

lemma relevantSet_eq_relSet {n : ℕ} (f : BooleanFunction n) : relevantSet f = relSet f := by
  ext i
  rw [mem_relSet]
  simp only [relevantSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-! ### The maximal number of relevant variables -/

lemma relevantCounts_bddAbove (d : ℕ) : BddAbove (relevantCounts d) := by
  refine ⟨d * 2 ^ (d - 1), ?_⟩
  rintro N ⟨n, -, f, hf, rfl⟩
  rw [relevantSet_eq_relSet]
  exact card_relSet_le f ((degree_le_iff f d).mp hf)

lemma relevantCounts_nonempty (d : ℕ) : (relevantCounts d).Nonempty := by
  refine ⟨_, 1, le_rfl, fun _ => 1, ?_, rfl⟩
  rw [degree_le_iff]
  exact (degLE_const 1 d).congr fun x => by simp [toReal, sgn]

lemma maxRelevant_mem (d : ℕ) : maxRelevant d ∈ relevantCounts d :=
  Nat.sSup_mem (relevantCounts_nonempty d) (relevantCounts_bddAbove d)

lemma le_maxRelevant {d N : ℕ} (h : N ∈ relevantCounts d) : N ≤ maxRelevant d :=
  le_csSup (relevantCounts_bddAbove d) h

/-- `R d` is `R_d`, the largest number of relevant variables of a Boolean function of degree at
most `d`. -/
noncomputable def R (d : ℕ) : ℕ := maxRelevant d

lemma R_eq_maxRelevant (d : ℕ) : R d = maxRelevant d := rfl

/-- On any finite index type, a Boolean function of degree at most `d` has at most `R d` relevant
variables. -/
theorem card_relSet_le_R (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) :
    (relSet f).card ≤ R d := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have : relSet f = ∅ := Finset.eq_empty_of_forall_notMem fun i => isEmptyElim i
    simp [this]
  · let e := Fintype.equivFin ι
    have hmem : (relSet (comap e f)).card ∈ relevantCounts d :=
      ⟨Fintype.card ι, hpos, comap e f, (degree_le_iff _ d).mpr (hf.comap e), by
        rw [relevantSet_eq_relSet]⟩
    rw [card_relSet_comap] at hmem
    exact le_maxRelevant hmem

/-- An extremizer, on a cube `{-1, 1}ⁿ`. -/
lemma exists_extremizer (d : ℕ) : ∃ (n : ℕ) (f : BooleanFunction n), DegLE (toReal f) d ∧
    (relSet f).card = R d := by
  obtain ⟨n, -, f, hf, hcard⟩ := maxRelevant_mem d
  exact ⟨n, f, (degree_le_iff f d).mp hf, by rw [← relevantSet_eq_relSet]; exact hcard⟩

lemma R_le_of_forall {d M : ℕ}
    (h : ∀ (n : ℕ) (f : BooleanFunction n), DegLE (toReal f) d → (relSet f).card ≤ M) :
    R d ≤ M := by
  obtain ⟨n, f, hf, hcard⟩ := exists_extremizer d
  rw [← hcard]
  exact h n f hf

/-- A dictator shows `R d ≥ 1` for `d ≥ 1`. -/
lemma one_le_R {d : ℕ} (hd : 1 ≤ d) : 1 ≤ R d := by
  let f : BooleanFunction 1 := fun x => x 0
  have hdeg : DegLE (toReal f) d := by
    have h := degLE_chi ({0} : Finset (Fin 1))
    rw [Finset.card_singleton] at h
    exact (h.congr fun x => by simp [toReal, f, chi_singleton]).mono hd
  have hrel : (0 : Fin 1) ∈ relSet f := by
    rw [mem_relSet]
    refine ⟨fun _ => 1, ?_⟩
    simp only [f, Function.update_self]
    exact neg_units_ne_self 1
  have h1 : 1 ≤ (relSet f).card := Finset.card_pos.mpr ⟨0, hrel⟩
  exact h1.trans (card_relSet_le_R f hdeg)

end MaximalRelevantVariables
end MRV_File_Boolean

-- === FILE: Potential.lean ===
section MRV_File_Potential




/-!
# Local degrees, the potential and restriction monotonicity

The local degree `d_y` of `y` is the largest size of a nonzero Fourier mask containing `y`; its
weight is `2^{-d_y}`, and zero when `y` is absent. Restricting other coordinates uniformly can only
increase a coordinate's expected weight (Part II, page 6): if `y` survives both branches of a
single restriction its local degree does not rise, and if it survives just one branch its local
degree drops by one there.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The local degree of `y`: the largest size of a nonzero Fourier mask containing `y`. -/
noncomputable def localDeg (φ : (ι → ℤˣ) → ℝ) (y : ι) : ℕ :=
  (univ.filter fun S : Finset ι => y ∈ S ∧ fourier φ S ≠ 0).sup Finset.card

/-- `y` occurs in a nonzero Fourier mask. -/
def Occurs (φ : (ι → ℤˣ) → ℝ) (y : ι) : Prop := ∃ S, y ∈ S ∧ fourier φ S ≠ 0

open Classical in
/-- The weight `2^{-d_y}` of an occurring coordinate, and `0` otherwise. -/
noncomputable def weight (φ : (ι → ℤˣ) → ℝ) (y : ι) : ℝ :=
  if Occurs φ y then (1 / 2 : ℝ) ^ localDeg φ y else 0

lemma le_localDeg {φ : (ι → ℤˣ) → ℝ} {y : ι} {S : Finset ι} (hy : y ∈ S)
    (hS : fourier φ S ≠ 0) : S.card ≤ localDeg φ y := by
  classical
  unfold localDeg
  exact Finset.le_sup (f := Finset.card) (by simp [hy, hS])

lemma localDeg_le {φ : (ι → ℤˣ) → ℝ} {y : ι} {m : ℕ}
    (h : ∀ S, y ∈ S → fourier φ S ≠ 0 → S.card ≤ m) : localDeg φ y ≤ m := by
  classical
  unfold localDeg
  refine Finset.sup_le fun S hS => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  exact h S hS.1 hS.2

lemma exists_localDeg_eq {φ : (ι → ℤˣ) → ℝ} {y : ι} (hy : Occurs φ y) :
    ∃ S, y ∈ S ∧ fourier φ S ≠ 0 ∧ S.card = localDeg φ y := by
  classical
  obtain ⟨T, hyT, hT⟩ := hy
  have hne : (univ.filter fun S : Finset ι => y ∈ S ∧ fourier φ S ≠ 0).Nonempty :=
    ⟨T, by simp [hyT, hT]⟩
  obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  exact ⟨S, hS.1, hS.2, by unfold localDeg; rw [hSeq]⟩

lemma localDeg_le_of_degLE {φ : (ι → ℤˣ) → ℝ} {d : ℕ} (hφ : DegLE φ d) (y : ι) :
    localDeg φ y ≤ d :=
  localDeg_le fun S _ hS => by
    by_contra h
    exact hS (hφ S (not_le.mp h))

lemma weight_nonneg (φ : (ι → ℤˣ) → ℝ) (y : ι) : 0 ≤ weight φ y := by
  unfold weight
  split_ifs <;> positivity

lemma weight_of_occurs {φ : (ι → ℤˣ) → ℝ} {y : ι} (hy : Occurs φ y) :
    weight φ y = (1 / 2 : ℝ) ^ localDeg φ y := by
  simp [weight, hy]

lemma weight_of_not_occurs {φ : (ι → ℤˣ) → ℝ} {y : ι} (hy : ¬ Occurs φ y) : weight φ y = 0 := by
  simp [weight, hy]

lemma occurs_toReal_iff (f : (ι → ℤˣ) → ℤˣ) (y : ι) : Occurs (toReal f) y ↔ y ∈ relSet f := by
  rw [mem_relSet, isRel_iff_fourier]
  rfl

/-! ### Restricting one coordinate -/

/-- Fix the coordinate `j` to the sign `v`. -/
def fix1 (φ : (ι → ℤˣ) → ℝ) (j : ι) (v : ℤˣ) : (ι → ℤˣ) → ℝ := fun x => φ (Function.update x j v)

lemma fix1_eq_glue (φ : (ι → ℤˣ) → ℝ) (j : ι) (v : ℤˣ) :
    fix1 φ j v = fun x => φ (glue {j} (fun _ => v) x) := by
  funext x
  simp only [fix1]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp [glue]
  · simp [glue, h]

lemma fourier_fix1 (φ : (ι → ℤˣ) → ℝ) (j : ι) (v : ℤˣ) (S : Finset ι) :
    fourier (fix1 φ j v) S =
      if j ∈ S then 0 else fourier φ S + sgn v * fourier φ (insert j S) := by
  rw [fix1_eq_glue, fourier_comp_glue]
  by_cases hjS : j ∈ S
  · rw [if_pos hjS]
    refine Finset.sum_eq_zero fun T hT => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exfalso
    rw [← hT] at hjS
    simp at hjS
  · rw [if_neg hjS]
    have hfilt : univ.filter (fun T : Finset ι => T \ {j} = S) = {S, insert j S} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        by_cases hjT : j ∈ T
        · right
          rw [← h, Finset.sdiff_singleton_eq_erase, Finset.insert_erase hjT]
        · left
          rw [← h, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hjT]
      · rintro (rfl | rfl)
        · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hjS]
        · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hjS]
    rw [hfilt, Finset.sum_pair (Finset.ne_insert_of_notMem S S hjS)]
    have h1 : S ∩ {j} = ∅ := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro hi rfl
      exact hjS hi
    have h2 : insert j S ∩ {j} = {j} := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨Or.inl h, h⟩
    rw [h1, h2, chi_empty, chi_singleton]
    ring

lemma occurs_fix1_imp {φ : (ι → ℤˣ) → ℝ} {j y : ι} {v : ℤˣ} (hy : Occurs (fix1 φ j v) y) :
    Occurs φ y := by
  obtain ⟨S, hyS, hS⟩ := hy
  rw [fourier_fix1] at hS
  split_ifs at hS with hjS
  · exact absurd rfl hS
  · by_cases h0 : fourier φ S = 0
    · rw [h0, zero_add] at hS
      exact ⟨insert j S, Finset.mem_insert_of_mem hyS, fun h => hS (by rw [h, mul_zero])⟩
    · exact ⟨S, hyS, h0⟩

lemma localDeg_fix1_le (φ : (ι → ℤˣ) → ℝ) (j y : ι) (v : ℤˣ) :
    localDeg (fix1 φ j v) y ≤ localDeg φ y := by
  refine localDeg_le fun S hyS hS => ?_
  rw [fourier_fix1] at hS
  split_ifs at hS with hjS
  · exact absurd rfl hS
  · by_cases h0 : fourier φ S = 0
    · rw [h0, zero_add] at hS
      have h1 : fourier φ (insert j S) ≠ 0 := fun h => hS (by rw [h, mul_zero])
      have := le_localDeg (Finset.mem_insert_of_mem hyS) h1
      rw [Finset.card_insert_of_notMem hjS] at this
      omega
    · exact le_localDeg hyS h0

/-- **Single restriction.** The weight of `y ≠ j` is at most its average over the two
restrictions of `j`. -/
theorem weight_le_avg_fix1 (φ : (ι → ℤˣ) → ℝ) {j y : ι} (hjy : j ≠ y) :
    weight φ y ≤ (weight (fix1 φ j 1) y + weight (fix1 φ j (-1)) y) / 2 := by
  by_cases hy : Occurs φ y
  swap
  · rw [weight_of_not_occurs hy]
    have := weight_nonneg (fix1 φ j 1) y
    have := weight_nonneg (fix1 φ j (-1)) y
    linarith
  rw [weight_of_occurs hy]
  have hhalf : ∀ m n : ℕ, m ≤ n → (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m := fun m n h =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  by_cases hp : Occurs (fix1 φ j 1) y <;> by_cases hm : Occurs (fix1 φ j (-1)) y
  · rw [weight_of_occurs hp, weight_of_occurs hm]
    have h1 := hhalf _ _ (localDeg_fix1_le φ j y 1)
    have h2 := hhalf _ _ (localDeg_fix1_le φ j y (-1))
    linarith
  · -- `y` survives only on `xⱼ = 1`: there its local degree drops by one
    rw [weight_of_occurs hp, weight_of_not_occurs hm]
    have hdrop : localDeg (fix1 φ j 1) y + 1 ≤ localDeg φ y := by
      obtain ⟨S, hyS, hS, hcard⟩ := exists_localDeg_eq hp
      rw [fourier_fix1] at hS
      split_ifs at hS with hjS
      · exact absurd rfl hS
      · have hmS : fourier (fix1 φ j (-1)) S = 0 := by
          by_contra h
          exact hm ⟨S, hyS, h⟩
        rw [fourier_fix1, if_neg hjS, sgn_neg, sgn_one] at hmS
        have hins : fourier φ (insert j S) ≠ 0 := by
          intro h
          rw [h] at hS hmS
          simp at hS hmS
          exact hS hmS
        have := le_localDeg (Finset.mem_insert_of_mem hyS) hins
        rw [Finset.card_insert_of_notMem hjS] at this
        omega
    have h1 := hhalf _ _ hdrop
    rw [pow_succ] at h1
    linarith
  · rw [weight_of_not_occurs hp, weight_of_occurs hm]
    have hdrop : localDeg (fix1 φ j (-1)) y + 1 ≤ localDeg φ y := by
      obtain ⟨S, hyS, hS, hcard⟩ := exists_localDeg_eq hm
      rw [fourier_fix1] at hS
      split_ifs at hS with hjS
      · exact absurd rfl hS
      · have hpS : fourier (fix1 φ j 1) S = 0 := by
          by_contra h
          exact hp ⟨S, hyS, h⟩
        rw [fourier_fix1, if_neg hjS, sgn_one] at hpS
        rw [sgn_neg, sgn_one] at hS
        have hins : fourier φ (insert j S) ≠ 0 := by
          intro h
          rw [h] at hS hpS
          simp at hS hpS
          exact hS hpS
        have := le_localDeg (Finset.mem_insert_of_mem hyS) hins
        rw [Finset.card_insert_of_notMem hjS] at this
        omega
    have h1 := hhalf _ _ hdrop
    rw [pow_succ] at h1
    linarith
  · exfalso
    -- `y` cannot disappear on both restrictions
    obtain ⟨S, hyS, hS⟩ := hy
    by_cases hjS : j ∈ S
    · have hS' : fourier (fix1 φ j 1) (S.erase j) ≠ 0 ∨
          fourier (fix1 φ j (-1)) (S.erase j) ≠ 0 := by
        by_contra hc
        push Not at hc
        rw [fourier_fix1, if_neg (Finset.notMem_erase j S), Finset.insert_erase hjS,
          sgn_one] at hc
        rw [fourier_fix1, if_neg (Finset.notMem_erase j S), Finset.insert_erase hjS, sgn_neg,
          sgn_one] at hc
        apply hS
        linarith [hc.1, hc.2]
      rcases hS' with h | h
      · exact hp ⟨S.erase j, Finset.mem_erase.mpr ⟨hjy.symm, hyS⟩, h⟩
      · exact hm ⟨S.erase j, Finset.mem_erase.mpr ⟨hjy.symm, hyS⟩, h⟩
    · have hS' : fourier (fix1 φ j 1) S ≠ 0 ∨ fourier (fix1 φ j (-1)) S ≠ 0 := by
        by_contra hc
        push Not at hc
        rw [fourier_fix1, if_neg hjS, sgn_one] at hc
        rw [fourier_fix1, if_neg hjS, sgn_neg, sgn_one] at hc
        apply hS
        linarith [hc.1, hc.2]
      rcases hS' with h | h
      · exact hp ⟨S, hyS, h⟩
      · exact hm ⟨S, hyS, h⟩

/-! ### Restricting a set of coordinates -/

lemma glue_insert (A : Finset ι) (j : ι) (a x : ι → ℤˣ) :
    glue (insert j A) a x = Function.update (glue A a x) j (a j) := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [glue]
  · rw [Function.update_of_ne hij]
    simp [glue, hij]

lemma glue_insert_eq (A : Finset ι) (j : ι) (a x : ι → ℤˣ) (hj : j ∉ A) :
    glue A a (Function.update x j (a j)) = glue (insert j A) a x := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [glue, hj]
  · simp [glue, hij]

lemma glue_flip_of_notMem (A : Finset ι) {j : ι} (hj : j ∉ A) (a x : ι → ℤˣ) :
    glue A (flip j a) x = glue A a x := by
  funext i
  by_cases hi : i ∈ A
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [glue, hi, flip, Function.update_of_ne hij]
  · simp [glue, hi]

/-- **Restriction monotonicity.** For `y ∉ A`, the weight of `y` is at most its average weight over
the uniformly random restrictions of the coordinates in `A`. -/
theorem weight_le_avg_restrict (φ : (ι → ℤˣ) → ℝ) (A : Finset ι) {y : ι} (hy : y ∉ A) :
    weight φ y * 2 ^ Fintype.card ι ≤ ∑ a : ι → ℤˣ, weight (fun x => φ (glue A a x)) y := by
  induction A using Finset.induction_on with
  | empty =>
    have hg : ∀ a x : ι → ℤˣ, glue ∅ a x = x := fun a x => by
      funext i
      simp [glue]
    simp only [hg, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    push_cast
    rw [mul_comm]
  | insert j A hjA ih =>
    have hyA : y ∉ A := fun h => hy (Finset.mem_insert_of_mem h)
    have hjy : j ≠ y := fun h => hy (h ▸ Finset.mem_insert_self j A)
    refine (ih hyA).trans ?_
    -- each restriction of `A` splits into the two restrictions of `j`
    have hstep : ∀ a : ι → ℤˣ, weight (fun x => φ (glue A a x)) y ≤
        (weight (fun x => φ (glue (insert j A) a x)) y +
          weight (fun x => φ (glue (insert j A) (flip j a) x)) y) / 2 := by
      intro a
      have h := weight_le_avg_fix1 (fun x => φ (glue A a x)) hjy
      have e1 : fix1 (fun x => φ (glue A a x)) j (a j) =
          fun x => φ (glue (insert j A) a x) := by
        funext x
        simp only [fix1]
        rw [glue_insert_eq A j a x hjA]
      have e2 : fix1 (fun x => φ (glue A a x)) j (-a j) =
          fun x => φ (glue (insert j A) (flip j a) x) := by
        funext x
        simp only [fix1]
        rw [← glue_flip_of_notMem A hjA a, show -a j = flip j a j by simp [flip],
          glue_insert_eq A j (flip j a) x hjA]
      rcases Int.units_eq_one_or (a j) with haj | haj
      · rw [haj] at e1 e2
        rw [e1, e2] at h
        exact h
      · rw [haj] at e1 e2
        rw [neg_neg] at e2
        rw [e1, e2] at h
        linarith
    calc ∑ a : ι → ℤˣ, weight (fun x => φ (glue A a x)) y
        ≤ ∑ a : ι → ℤˣ, (weight (fun x => φ (glue (insert j A) a x)) y +
            weight (fun x => φ (glue (insert j A) (flip j a) x)) y) / 2 :=
          Finset.sum_le_sum fun a _ => hstep a
      _ = ∑ a : ι → ℤˣ, weight (fun x => φ (glue (insert j A) a x)) y := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          have := (flipEquiv j).sum_comp (fun a => weight (fun x => φ (glue (insert j A) a x)) y)
          simp only [flipEquiv, Equiv.coe_fn_mk] at this
          rw [this]
          ring

end MaximalRelevantVariables
end MRV_File_Potential

-- === FILE: Selector.lean ===
section MRV_File_Selector




/-!
# The potential bound `D(f) ≤ R_d / 2^d`

Part II, page 6 (the Chiarelli–Hatami–Saks identity): in a potential maximizer of degree at most
`d`, duplicate the variables of local degree below `d`, sharing the others, and switch between
the two copies with a fresh selector. Each duplicated variable gains at most one degree on both
copies, shared top variables keep their weight and the selector adds weight; this contradicts
maximality. So a potential maximizer has every local degree equal to `d`, and its potential is
`r / 2^d ≤ R_d / 2^d`.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fourier coefficients of explicit expansions -/

lemma fourier_eq_sum_of_eq {α : Type*} (s : Finset α) (c : α → ℝ) (m : α → Finset ι)
    {φ : (ι → ℤˣ) → ℝ} (hφ : ∀ x, φ x = ∑ t ∈ s, c t * chi (m t) x) (T : Finset ι) :
    fourier φ T = ∑ t ∈ s.filter (fun t => m t = T), c t := by
  have : φ = fun x => ∑ t ∈ s, c t * chi (m t) x := funext hφ
  rw [this, fourier_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [fourier_const_mul, fourier_chi]
  split_ifs <;> ring

lemma exists_term_of_fourier_ne_zero {α : Type*} (s : Finset α) (c : α → ℝ) (m : α → Finset ι)
    {φ : (ι → ℤˣ) → ℝ} (hφ : ∀ x, φ x = ∑ t ∈ s, c t * chi (m t) x) {T : Finset ι}
    (hT : fourier φ T ≠ 0) : ∃ t ∈ s, m t = T ∧ c t ≠ 0 := by
  rw [fourier_eq_sum_of_eq s c m hφ] at hT
  obtain ⟨t, ht, hct⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  rw [Finset.mem_filter] at ht
  exact ⟨t, ht.1, ht.2, hct⟩

/-! ### The scaled potential -/

open Classical in
/-- `2^d` times the potential: `∑_y 2^{d - d_y}` over the occurring coordinates. -/
noncomputable def spot (d : ℕ) (φ : (ι → ℤˣ) → ℝ) : ℕ :=
  ∑ y, if Occurs φ y then 2 ^ (d - localDeg φ y) else 0

/-- The potential `D(φ) = ∑_y 2^{-d_y}`. -/
noncomputable def potential (φ : (ι → ℤˣ) → ℝ) : ℝ := ∑ y, weight φ y

lemma spot_eq_mul_potential {φ : (ι → ℤˣ) → ℝ} {d : ℕ} (hφ : DegLE φ d) :
    (spot d φ : ℝ) = 2 ^ d * potential φ := by
  classical
  unfold spot potential
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold weight
  split_ifs with hy
  · have hle := localDeg_le_of_degLE hφ y
    rw [show (2 : ℝ) ^ d = 2 ^ (d - localDeg φ y) * 2 ^ localDeg φ y by
      rw [← pow_add]; congr 1; omega]
    rw [mul_assoc, ← mul_pow]
    norm_num
  · ring

lemma spot_le (φ : (ι → ℤˣ) → ℝ) (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (hφ : φ = toReal f) :
    spot d φ ≤ 2 ^ d * (relSet f).card := by
  classical
  unfold spot
  calc ∑ y, (if Occurs φ y then 2 ^ (d - localDeg φ y) else 0)
      ≤ ∑ y, (if y ∈ relSet f then 2 ^ d else 0) := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hy : Occurs φ y
        · have : y ∈ relSet f := by rw [← occurs_toReal_iff, ← hφ]; exact hy
          rw [if_pos hy, if_pos this]
          exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
        · rw [if_neg hy]
          exact Nat.zero_le _
    _ = 2 ^ d * (relSet f).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        congr 2
        ext y
        simp

/-! ### Renaming preserves the potential -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma fourier_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (T : Finset κ) :
    fourier (toReal (comap e f)) T = fourier (toReal f) (T.map e.symm.toEmbedding) := by
  have hexp : ∀ w : κ → ℤˣ, toReal (comap e f) w =
      ∑ S : Finset ι, fourier (toReal f) S * chi (S.map e.toEmbedding) w := by
    intro w
    rw [show toReal (comap e f) w = toReal f (fun i => w (e.toEmbedding i)) from rfl,
      fourier_expansion (toReal f)]
    simp_rw [chi_comp_embedding]
  have hfilt : (univ.filter fun S : Finset ι => S.map e.toEmbedding = T) =
      {T.map e.symm.toEmbedding} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro rfl
      rw [Finset.map_map]
      ext i
      simp
    · rintro rfl
      rw [Finset.map_map]
      ext k
      simp
  rw [fourier_eq_sum_of_eq univ _ _ hexp T, hfilt, Finset.sum_singleton]

lemma occurs_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    Occurs (toReal (comap e f)) (e i) ↔ Occurs (toReal f) i := by
  rw [occurs_toReal_iff, occurs_toReal_iff, mem_relSet, mem_relSet, isRel_comap]

lemma localDeg_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    localDeg (toReal (comap e f)) (e i) = localDeg (toReal f) i := by
  apply le_antisymm
  · refine localDeg_le fun T hT h => ?_
    rw [fourier_comap] at h
    have hiT : i ∈ T.map e.symm.toEmbedding := Finset.mem_map.mpr ⟨e i, hT, by simp⟩
    have := le_localDeg hiT h
    rwa [Finset.card_map] at this
  · refine localDeg_le fun S hS h => ?_
    have h' : fourier (toReal (comap e f)) (S.map e.toEmbedding) ≠ 0 := by
      rw [fourier_comap, Finset.map_map]
      convert h using 2
      ext i
      simp
    have hiS : e i ∈ S.map e.toEmbedding := Finset.mem_map_of_mem _ hS
    have := le_localDeg hiS h'
    rwa [Finset.card_map] at this

lemma spot_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (d : ℕ) :
    spot d (toReal (comap e f)) = spot d (toReal f) := by
  classical
  unfold spot
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [occurs_comap, localDeg_comap]

/-! ### The selector duplication -/

section Duplicate

variable (L : Finset ι)

/-- Coordinates of the duplication: the originals, copies of `L`, and a selector. -/
abbrev DupIdx := ι ⊕ ({y // y ∈ L} ⊕ Unit)

/-- The selector coordinate. -/
def zDup : DupIdx L := Sum.inr (Sum.inr ())

/-- The original coordinates. -/
def eOrig : ι ↪ DupIdx L := Function.Embedding.inl

/-- The second copy of a coordinate: coordinates of `L` go to their copies. -/
def copyMap (i : ι) : DupIdx L := if h : i ∈ L then Sum.inr (Sum.inl ⟨i, h⟩) else Sum.inl i

lemma copyMap_injective : Function.Injective (copyMap L) := by
  intro i j hij
  unfold copyMap at hij
  by_cases hi : i ∈ L <;> by_cases hj : j ∈ L
  · rw [dif_pos hi, dif_pos hj] at hij
    simpa using hij
  · rw [dif_pos hi, dif_neg hj] at hij
    simp at hij
  · rw [dif_neg hi, dif_pos hj] at hij
    simp at hij
  · rw [dif_neg hi, dif_neg hj] at hij
    simpa using hij

/-- The second copy: coordinates of `L` are replaced by their copies. -/
def eCopy : ι ↪ DupIdx L := ⟨copyMap L, copyMap_injective L⟩

/-- The duplicated function `(1 + z) g(x) / 2 + (1 - z) g(x') / 2`. -/
def dup (g : (ι → ℤˣ) → ℤˣ) (w : DupIdx L → ℤˣ) : ℤˣ :=
  if w (zDup L) = 1 then g (fun i => w (eOrig L i)) else g (fun i => w (eCopy L i))

end Duplicate

lemma eOrig_ne_zDup (L : Finset ι) (x : ι) : eOrig L x ≠ zDup L := by
  simp [eOrig, zDup]

lemma eCopy_ne_zDup (L : Finset ι) (x : ι) : eCopy L x ≠ zDup L := by
  simp only [eCopy, Function.Embedding.coeFn_mk, copyMap, zDup]
  split_ifs <;> simp

lemma zDup_notMem_map_eOrig (L : Finset ι) (S : Finset ι) : zDup L ∉ S.map (eOrig L) := by
  simp [zDup, eOrig]

lemma zDup_notMem_map_eCopy (L : Finset ι) (S : Finset ι) : zDup L ∉ S.map (eCopy L) := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro i _ h
  simp only [eCopy, Function.Embedding.coeFn_mk, copyMap, zDup] at h
  split_ifs at h
  simp at h

/-- Coefficients of the cancellation-free expansion of the duplication. -/
noncomputable def dupCoef (L : Finset ι) (G : (ι → ℤˣ) → ℝ) (t : Finset ι × Fin 4) : ℝ :=
  if Disjoint t.1 L then (if t.2 = 0 then fourier G t.1 else 0)
  else (if t.2 = 3 then -1 else 1) * (fourier G t.1 / 2)

/-- Masks of the cancellation-free expansion of the duplication. -/
def dupMask (L : Finset ι) (t : Finset ι × Fin 4) : Finset (DupIdx L) :=
  match t.2 with
  | 0 => t.1.map (eOrig L)
  | 1 => insert (zDup L) (t.1.map (eOrig L))
  | 2 => t.1.map (eCopy L)
  | 3 => insert (zDup L) (t.1.map (eCopy L))

@[simp] lemma dupMask_zero (L S : Finset ι) : dupMask L (S, 0) = S.map (eOrig L) := rfl
@[simp] lemma dupMask_one (L S : Finset ι) :
    dupMask L (S, 1) = insert (zDup L) (S.map (eOrig L)) := rfl
@[simp] lemma dupMask_two (L S : Finset ι) : dupMask L (S, 2) = S.map (eCopy L) := rfl
@[simp] lemma dupMask_three (L S : Finset ι) :
    dupMask L (S, 3) = insert (zDup L) (S.map (eCopy L)) := rfl

lemma dupMask_cases (L : Finset ι) (t : Finset ι × Fin 4) :
    dupMask L t = t.1.map (eOrig L) ∨ dupMask L t = insert (zDup L) (t.1.map (eOrig L)) ∨
      dupMask L t = t.1.map (eCopy L) ∨ dupMask L t = insert (zDup L) (t.1.map (eCopy L)) := by
  obtain ⟨S, j⟩ := t
  fin_cases j <;> simp

/-- The expansion of the duplication, without cancelling terms. -/
lemma toReal_dup_eq (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) (w : DupIdx L → ℤˣ) :
    toReal (dup L g) w = ∑ t ∈ (univ : Finset (Finset ι × Fin 4)),
      dupCoef L (toReal g) t * chi (dupMask L t) w := by
  have hsel : toReal (dup L g) w =
      (1 + chi {zDup L} w) / 2 * toReal g (fun i => w (eOrig L i)) +
      (1 - chi {zDup L} w) / 2 * toReal g (fun i => w (eCopy L i)) := by
    simp only [toReal, dup, chi_singleton]
    split_ifs with h
    · rw [h, sgn_one]
      ring
    · have : w (zDup L) = -1 := (Int.units_eq_one_or _).resolve_left h
      rw [this, sgn_neg, sgn_one]
      ring
  rw [hsel, fourier_expansion (toReal g) (fun i => w (eOrig L i)),
    fourier_expansion (toReal g) (fun i => w (eCopy L i))]
  simp_rw [chi_comp_embedding]
  rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Fin.sum_univ_four]
  have hz1 : chi {zDup L} w * chi (S.map (eOrig L)) w =
      chi (insert (zDup L) (S.map (eOrig L))) w := by
    rw [chi_mul]
    congr 1
    ext v
    by_cases hv : v = zDup L
    · subst hv
      simp [Finset.mem_symmDiff, eOrig_ne_zDup]
    · simp [Finset.mem_symmDiff, hv]
  have hz2 : chi {zDup L} w * chi (S.map (eCopy L)) w =
      chi (insert (zDup L) (S.map (eCopy L))) w := by
    rw [chi_mul]
    congr 1
    ext v
    by_cases hv : v = zDup L
    · subst hv
      simp [Finset.mem_symmDiff, eCopy_ne_zDup]
    · simp [Finset.mem_symmDiff, hv]
  simp only [dupCoef, dupMask_zero, dupMask_one, dupMask_two, dupMask_three]
  by_cases hS : Disjoint S L
  · have hmap : S.map (eCopy L) = S.map (eOrig L) := by
      ext v
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have : i ∉ L := Finset.disjoint_left.mp hS hi
        refine ⟨i, hi, ?_⟩
        simp [eOrig, eCopy, copyMap, this]
      · rintro ⟨i, hi, rfl⟩
        have : i ∉ L := Finset.disjoint_left.mp hS hi
        refine ⟨i, hi, ?_⟩
        simp [eOrig, eCopy, copyMap, this]
    simp only [hS, ite_true, Fin.isValue]
    rw [← hz1, ← hz2, hmap]
    simp
    ring
  · simp only [hS, ite_false, Fin.isValue]
    rw [← hz1, ← hz2]
    simp
    ring

lemma image_eCopy_inl {L : Finset ι} {S : Finset ι} {i : ι} (hi : i ∈ L) :
    (Sum.inl i : DupIdx L) ∉ S.map (eCopy L) := by
  rw [Finset.mem_map]
  rintro ⟨j, _, h⟩
  simp only [eCopy, Function.Embedding.coeFn_mk, copyMap] at h
  by_cases hj : j ∈ L
  · rw [dif_pos hj] at h
    simp at h
  · rw [dif_neg hj] at h
    simp only [Sum.inl.injEq] at h
    exact hj (h ▸ hi)

lemma mem_map_eOrig {L S : Finset ι} {i : ι} :
    (Sum.inl i : DupIdx L) ∈ S.map (eOrig L) ↔ i ∈ S := by
  simp [eOrig]

lemma mem_map_eCopy_copy {L S : Finset ι} {i : ι} (hi : i ∈ L) :
    (Sum.inr (Sum.inl ⟨i, hi⟩) : DupIdx L) ∈ S.map (eCopy L) ↔ i ∈ S := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, h⟩
    simp only [eCopy, Function.Embedding.coeFn_mk, copyMap] at h
    by_cases hjL : j ∈ L
    · rw [dif_pos hjL] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at h
      exact h ▸ hj
    · rw [dif_neg hjL] at h
      simp at h
  · intro h
    refine ⟨i, h, ?_⟩
    simp only [eCopy, Function.Embedding.coeFn_mk, copyMap]
    rw [dif_pos hi]

lemma copy_notMem_map_eOrig {L S : Finset ι} {i : ι} (hi : i ∈ L) :
    (Sum.inr (Sum.inl ⟨i, hi⟩) : DupIdx L) ∉ S.map (eOrig L) := by
  simp [eOrig]

lemma insert_zDup_cancel {L : Finset ι} {A B : Finset (DupIdx L)} (hA : zDup L ∉ A)
    (hB : zDup L ∉ B) (h : insert (zDup L) A = insert (zDup L) B) : A = B := by
  rw [← Finset.erase_insert hA, h, Finset.erase_insert hB]

lemma map_eOrig_ne_map_eCopy {L S S' : Finset ι} (hS' : ¬ Disjoint S' L) :
    S.map (eOrig L) ≠ S'.map (eCopy L) := by
  intro h
  rw [Finset.not_disjoint_iff] at hS'
  obtain ⟨x, hxS', hxL⟩ := hS'
  have hx : (Sum.inr (Sum.inl ⟨x, hxL⟩) : DupIdx L) ∈ S'.map (eCopy L) :=
    (mem_map_eCopy_copy hxL).mpr hxS'
  rw [← h] at hx
  exact copy_notMem_map_eOrig hxL hx

lemma dupCoef_eq_zero_of_fourier {L : Finset ι} {G : (ι → ℤˣ) → ℝ} {t : Finset ι × Fin 4}
    (h : fourier G t.1 = 0) : dupCoef L G t = 0 := by
  simp only [dupCoef, h]
  split_ifs <;> ring

/-- The coefficient of the original copy of a mask avoiding `L`. -/
lemma fourier_dup_orig (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) {S : Finset ι} (hS : Disjoint S L) :
    fourier (toReal (dup L g)) (S.map (eOrig L)) = fourier (toReal g) S := by
  rw [fourier_eq_sum_of_eq univ _ _ (toReal_dup_eq L g), Finset.sum_eq_single (S, 0)]
  · simp [dupCoef, hS]
  · rintro ⟨S', j⟩ hS' hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
    fin_cases j
    · simp only [Fin.zero_eta, dupMask_zero] at hS'
      exact absurd (by rw [Finset.map_injective (eOrig L) hS']; rfl) hne
    · exfalso
      simp only [Fin.mk_one, dupMask_one] at hS'
      exact zDup_notMem_map_eOrig L S (hS' ▸ Finset.mem_insert_self _ _)
    · by_cases hd : Disjoint S' L
      · simp [dupCoef, hd]
      · exfalso
        simp only [Fin.reduceFinMk, dupMask_two] at hS'
        exact map_eOrig_ne_map_eCopy hd hS'.symm
    · exfalso
      simp only [Fin.reduceFinMk, dupMask_three] at hS'
      exact zDup_notMem_map_eOrig L S (hS' ▸ Finset.mem_insert_self _ _)
  · simp

/-- The coefficients of the two selected copies of a mask meeting `L`. -/
lemma fourier_dup_sel (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) {S : Finset ι} (hS : ¬ Disjoint S L) :
    fourier (toReal (dup L g)) (insert (zDup L) (S.map (eOrig L))) = fourier (toReal g) S / 2 ∧
    fourier (toReal (dup L g)) (insert (zDup L) (S.map (eCopy L))) =
      -(fourier (toReal g) S / 2) := by
  constructor
  · rw [fourier_eq_sum_of_eq univ _ _ (toReal_dup_eq L g), Finset.sum_eq_single (S, 1)]
    · simp [dupCoef, hS]
    · rintro ⟨S', j⟩ hS' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
      fin_cases j
      · exfalso
        simp only [Fin.zero_eta, dupMask_zero] at hS'
        exact zDup_notMem_map_eOrig L S' (hS' ▸ Finset.mem_insert_self _ _)
      · simp only [Fin.mk_one, dupMask_one] at hS'
        have h := insert_zDup_cancel (zDup_notMem_map_eOrig L S') (zDup_notMem_map_eOrig L S) hS'
        exact absurd (by rw [Finset.map_injective (eOrig L) h]; rfl) hne
      · exfalso
        simp only [Fin.reduceFinMk, dupMask_two] at hS'
        exact zDup_notMem_map_eCopy L S' (hS' ▸ Finset.mem_insert_self _ _)
      · by_cases hd : Disjoint S' L
        · simp [dupCoef, hd]
        · exfalso
          simp only [Fin.reduceFinMk, dupMask_three] at hS'
          have h := insert_zDup_cancel (zDup_notMem_map_eCopy L S') (zDup_notMem_map_eOrig L S) hS'
          exact map_eOrig_ne_map_eCopy hd h.symm
    · simp
  · rw [fourier_eq_sum_of_eq univ _ _ (toReal_dup_eq L g), Finset.sum_eq_single (S, 3)]
    · simp [dupCoef, hS]
    · rintro ⟨S', j⟩ hS' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
      fin_cases j
      · exfalso
        simp only [Fin.zero_eta, dupMask_zero] at hS'
        exact zDup_notMem_map_eOrig L S' (hS' ▸ Finset.mem_insert_self _ _)
      · exfalso
        simp only [Fin.mk_one, dupMask_one] at hS'
        have h := insert_zDup_cancel (zDup_notMem_map_eOrig L S') (zDup_notMem_map_eCopy L S) hS'
        exact map_eOrig_ne_map_eCopy hS h
      · exfalso
        simp only [Fin.reduceFinMk, dupMask_two] at hS'
        exact zDup_notMem_map_eCopy L S' (hS' ▸ Finset.mem_insert_self _ _)
      · simp only [Fin.reduceFinMk, dupMask_three] at hS'
        have h := insert_zDup_cancel (zDup_notMem_map_eCopy L S') (zDup_notMem_map_eCopy L S) hS'
        exact absurd (by rw [Finset.map_injective (eCopy L) h]; rfl) hne
    · simp

/-- The duplication of the low-degree variables of `g` raises the scaled potential. -/
theorem spot_dup_gt (g : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hg : DegLE (toReal g) d)
    (L : Finset ι) (hmemL : ∀ y, y ∈ L ↔ Occurs (toReal g) y ∧ localDeg (toReal g) y < d)
    (hne : L.Nonempty) :
    DegLE (toReal (dup L g)) d ∧ spot d (toReal g) < spot d (toReal (dup L g)) := by
  classical
  set G := toReal g with hG
  have hexp := toReal_dup_eq L g
  have hsmall : ∀ S : Finset ι, ¬ Disjoint S L → fourier G S ≠ 0 → S.card + 1 ≤ d := by
    intro S hS hSne
    rw [Finset.not_disjoint_iff] at hS
    obtain ⟨y, hyS, hyL⟩ := hS
    have h1 := le_localDeg hyS hSne
    have h2 := ((hmemL y).mp hyL).2
    omega
  have hcne : ∀ t, dupCoef L G t ≠ 0 → fourier G t.1 ≠ 0 := fun t ht h =>
    ht (dupCoef_eq_zero_of_fourier h)
  have hmask : ∀ T, fourier (toReal (dup L g)) T ≠ 0 →
      ∃ t : Finset ι × Fin 4, dupMask L t = T ∧ dupCoef L G t ≠ 0 := by
    intro T hT
    obtain ⟨t, _, h1, h2⟩ := exists_term_of_fourier_ne_zero univ _ _ hexp hT
    exact ⟨t, h1, h2⟩
  have hdisj_of : ∀ S (j : Fin 4), j ≠ 0 → dupCoef L G (S, j) ≠ 0 → ¬ Disjoint S L := by
    intro S j hj ht hd
    simp [dupCoef, hd, hj] at ht
  have hcard : ∀ t : Finset ι × Fin 4, dupCoef L G t ≠ 0 → (dupMask L t).card ≤ d := by
    rintro ⟨S, j⟩ ht
    have hS := hcne _ ht
    have hSd : S.card ≤ d := by
      by_contra h
      exact hS (hg S (not_le.mp h))
    fin_cases j
    · simpa using hSd
    · have := hsmall S (hdisj_of S 1 (by decide) ht) hS
      simp only [Fin.mk_one, dupMask_one]
      rw [Finset.card_insert_of_notMem (zDup_notMem_map_eOrig L S), Finset.card_map]
      omega
    · simpa using hSd
    · have := hsmall S (hdisj_of S 3 (by decide) ht) hS
      simp only [Fin.reduceFinMk, dupMask_three]
      rw [Finset.card_insert_of_notMem (zDup_notMem_map_eCopy L S), Finset.card_map]
      omega
  have hdeg : DegLE (toReal (dup L g)) d := by
    intro T hT
    by_contra hne
    obtain ⟨t, rfl, ht⟩ := hmask T hne
    exact absurd (hcard t ht) (not_le.mpr hT)
  refine ⟨hdeg, ?_⟩
  set G' := toReal (dup L g)
  have hloc : ∀ y (hy : y ∈ L),
      localDeg G' (Sum.inl y) ≤ localDeg G y + 1 ∧
      localDeg G' (Sum.inr (Sum.inl ⟨y, hy⟩)) ≤ localDeg G y + 1 := by
    intro y hy
    constructor
    · refine localDeg_le fun T hyT hT => ?_
      obtain ⟨⟨S, j⟩, rfl, ht⟩ := hmask T hT
      have hS := hcne _ ht
      fin_cases j
      · simp only [Fin.zero_eta, dupMask_zero] at hyT ⊢
        rw [mem_map_eOrig] at hyT
        have := le_localDeg hyT hS
        rw [Finset.card_map]
        omega
      · simp only [Fin.mk_one, dupMask_one, Finset.mem_insert] at hyT ⊢
        rcases hyT with h | h
        · simp [zDup] at h
        rw [mem_map_eOrig] at h
        have := le_localDeg h hS
        rw [Finset.card_insert_of_notMem (zDup_notMem_map_eOrig L S), Finset.card_map]
        omega
      · simp only [Fin.reduceFinMk, dupMask_two] at hyT
        exact absurd hyT (image_eCopy_inl hy)
      · simp only [Fin.reduceFinMk, dupMask_three, Finset.mem_insert] at hyT
        rcases hyT with h | h
        · simp [zDup] at h
        · exact absurd h (image_eCopy_inl hy)
    · refine localDeg_le fun T hyT hT => ?_
      obtain ⟨⟨S, j⟩, rfl, ht⟩ := hmask T hT
      have hS := hcne _ ht
      fin_cases j
      · simp only [Fin.zero_eta, dupMask_zero] at hyT
        exact absurd hyT (copy_notMem_map_eOrig hy)
      · simp only [Fin.mk_one, dupMask_one, Finset.mem_insert] at hyT
        rcases hyT with h | h
        · simp [zDup] at h
        · exact absurd h (copy_notMem_map_eOrig hy)
      · simp only [Fin.reduceFinMk, dupMask_two] at hyT ⊢
        rw [mem_map_eCopy_copy hy] at hyT
        have := le_localDeg hyT hS
        rw [Finset.card_map]
        omega
      · simp only [Fin.reduceFinMk, dupMask_three, Finset.mem_insert] at hyT ⊢
        rcases hyT with h | h
        · simp [zDup] at h
        rw [mem_map_eCopy_copy hy] at h
        have := le_localDeg h hS
        rw [Finset.card_insert_of_notMem (zDup_notMem_map_eCopy L S), Finset.card_map]
        omega
  have hocc_top : ∀ y, Occurs G y → y ∉ L → Occurs G' (Sum.inl y) := by
    intro y hy hyL
    obtain ⟨S, hyS, hS, hSc⟩ := exists_localDeg_eq hy
    have hyd : localDeg G y = d := by
      have := localDeg_le_of_degLE hg y
      by_contra hne
      exact hyL ((hmemL y).mpr ⟨hy, by omega⟩)
    have hSL : Disjoint S L := by
      rw [Finset.disjoint_left]
      intro x hxS hxL
      have h1 := le_localDeg hxS hS
      have h2 := ((hmemL x).mp hxL).2
      omega
    refine ⟨S.map (eOrig L), mem_map_eOrig.mpr hyS, ?_⟩
    rw [fourier_dup_orig L g hSL]
    exact hS
  have hocc_low : ∀ y (hy : y ∈ L),
      Occurs G' (Sum.inl y) ∧ Occurs G' (Sum.inr (Sum.inl ⟨y, hy⟩)) ∧ Occurs G' (zDup L) := by
    intro y hy
    obtain ⟨S, hyS, hS⟩ := ((hmemL y).mp hy).1
    have hSL : ¬ Disjoint S L := Finset.not_disjoint_iff.mpr ⟨y, hyS, hy⟩
    obtain ⟨hc1, hc3⟩ := fourier_dup_sel L g hSL
    have hne1 : fourier G' (insert (zDup L) (S.map (eOrig L))) ≠ 0 := by
      rw [hc1]; exact div_ne_zero hS two_ne_zero
    have hne3 : fourier G' (insert (zDup L) (S.map (eCopy L))) ≠ 0 := by
      rw [hc3]; exact neg_ne_zero.mpr (div_ne_zero hS two_ne_zero)
    refine ⟨⟨_, Finset.mem_insert_of_mem (mem_map_eOrig.mpr hyS), hne1⟩,
      ⟨_, Finset.mem_insert_of_mem ((mem_map_eCopy_copy hy).mpr hyS), hne3⟩,
      ⟨_, Finset.mem_insert_self _ _, hne1⟩⟩
  let cOld : ι → ℕ := fun y => if Occurs G y then 2 ^ (d - localDeg G y) else 0
  let cNew : DupIdx L → ℕ := fun v => if Occurs G' v then 2 ^ (d - localDeg G' v) else 0
  have hsplit : spot d G' = ∑ y, cNew (Sum.inl y) +
      (∑ y : {y // y ∈ L}, cNew (Sum.inr (Sum.inl y)) + cNew (zDup L)) := by
    unfold spot
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [cNew, zDup]
  have hz : 1 ≤ cNew (zDup L) := by
    obtain ⟨y, hy⟩ := hne
    simp only [cNew, if_pos (hocc_low y hy).2.2]
    exact Nat.one_le_two_pow
  let cc : ι → ℕ := fun y => if h : y ∈ L then cNew (Sum.inr (Sum.inl ⟨y, h⟩)) else 0
  have hcopies : ∑ y : {y // y ∈ L}, cNew (Sum.inr (Sum.inl y)) = ∑ y ∈ L, cc y := by
    rw [← Finset.sum_coe_sort L]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [cc, y.2]
  have hper : ∀ y, cOld y ≤ cNew (Sum.inl y) + cc y := by
    intro y
    by_cases hyo : Occurs G y
    · by_cases hyL : y ∈ L
      · obtain ⟨h1, h2, _⟩ := hocc_low y hyL
        obtain ⟨b1, b2⟩ := hloc y hyL
        have hlt := ((hmemL y).mp hyL).2
        simp only [cOld, cNew, cc, if_pos hyo, if_pos h1, dif_pos hyL,
          if_pos h2]
        have e1 : 2 ^ (d - localDeg G y) =
            2 ^ (d - localDeg G y - 1) + 2 ^ (d - localDeg G y - 1) := by
          rw [← two_mul, ← pow_succ']
          congr 1
          omega
        have p1 : 2 ^ (d - localDeg G y - 1) ≤ 2 ^ (d - localDeg G' (Sum.inl y)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have p2 : 2 ^ (d - localDeg G y - 1) ≤
            2 ^ (d - localDeg G' (Sum.inr (Sum.inl ⟨y, hyL⟩))) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have h1 := hocc_top y hyo hyL
        have hd : localDeg G y = d := by
          have := localDeg_le_of_degLE hg y
          by_contra hne
          exact hyL ((hmemL y).mpr ⟨hyo, by omega⟩)
        simp only [cOld, cNew, cc, if_pos hyo, if_pos h1, dif_neg hyL, hd,
          Nat.sub_self, pow_zero, add_zero]
        exact Nat.one_le_two_pow
    · simp [cOld, hyo]
  have hold : spot d G = ∑ y, cOld y := rfl
  have hcc : ∑ y ∈ L, cc y = ∑ y, cc y := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    simp [cc, hy]
  calc spot d G = ∑ y, cOld y := hold
    _ ≤ ∑ y, (cNew (Sum.inl y) + cc y) := Finset.sum_le_sum fun y _ => hper y
    _ = ∑ y, cNew (Sum.inl y) + ∑ y, cc y := Finset.sum_add_distrib
    _ < ∑ y, cNew (Sum.inl y) + (∑ y, cc y + cNew (zDup L)) := by omega
    _ = spot d G' := by rw [hsplit, hcopies, hcc]

/-- **The potential bound, scaled.** A Boolean function of degree at most `d` has
`∑_y 2^{d - d_y} ≤ R_d`. -/
theorem spot_le_R (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) :
    spot d (toReal f) ≤ R d := by
  classical
  set Sset : Set ℕ := {m | ∃ (n : ℕ) (g : BooleanFunction n), DegLE (toReal g) d ∧
    spot d (toReal g) = m} with hSset
  have hbdd : BddAbove Sset := ⟨2 ^ d * (d * 2 ^ (d - 1)), by
    rintro m ⟨n, g, hg, rfl⟩
    exact (spot_le _ d g rfl).trans (Nat.mul_le_mul_left _ (card_relSet_le g hg))⟩
  have hne : Sset.Nonempty :=
    ⟨_, 0, fun _ => 1, (degLE_const 1 d).congr (fun x => by simp [toReal]), rfl⟩
  obtain ⟨n, g, hg, hgspot⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ (n' : ℕ) (g' : BooleanFunction n'), DegLE (toReal g') d →
      spot d (toReal g') ≤ sSup Sset :=
    fun n' g' hg' => le_csSup hbdd ⟨n', g', hg', rfl⟩
  have hall : ∀ y, Occurs (toReal g) y → localDeg (toReal g) y = d := by
    intro y hy
    by_contra hne'
    have hlt : localDeg (toReal g) y < d := lt_of_le_of_ne (localDeg_le_of_degLE hg y) hne'
    set L := univ.filter fun y => Occurs (toReal g) y ∧ localDeg (toReal g) y < d with hL
    have hmemL : ∀ y, y ∈ L ↔ Occurs (toReal g) y ∧ localDeg (toReal g) y < d := fun y => by
      simp [L]
    have hLne : L.Nonempty := ⟨y, by simp [L, hy, hlt]⟩
    obtain ⟨hdeg', hgt⟩ := spot_dup_gt g hg L hmemL hLne
    let e := Fintype.equivFin (DupIdx L)
    have h1 := hmax _ (comap e (dup L g)) (hdeg'.comap e)
    rw [spot_comap] at h1
    omega
  have hspot_g : spot d (toReal g) = (relSet g).card := by
    unfold spot
    rw [← Finset.sum_filter]
    have hsum : ∑ y ∈ univ.filter (fun y => Occurs (toReal g) y),
        2 ^ (d - localDeg (toReal g) y) = ∑ y ∈ univ.filter (fun y => Occurs (toReal g) y), 1 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hall y (Finset.mem_filter.mp hy).2, Nat.sub_self, pow_zero]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext y
    simp [occurs_toReal_iff]
  have hgR : spot d (toReal g) ≤ R d := hspot_g ▸ card_relSet_le_R g hg
  let e := Fintype.equivFin ι
  have h := hmax _ (comap e f) (hf.comap e)
  rw [spot_comap] at h
  omega

/-- **The potential bound.** `D(f) ≤ R_d / 2^d` in degree at most `d`. -/
theorem potential_le_R (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) :
    potential (toReal f) ≤ R d / 2 ^ d := by
  have h1 := spot_eq_mul_potential hf
  have h2 : (spot d (toReal f) : ℝ) ≤ R d := by exact_mod_cast spot_le_R f hf
  rw [le_div_iff₀ (by positivity)]
  linarith

end MaximalRelevantVariables
end MRV_File_Selector

-- === FILE: Maximizer.lean ===
section MRV_File_Maximizer




/-!
# Count maximizers

A Boolean function of degree at most `d` with `R_d` relevant variables (a count maximizer) has
every local degree equal to `d`, and all its nonzero Fourier masks have the parity of `d`
(Part II, page 6, and Part III, page 14):

* substituting the product `u v` of two fresh signs for a variable of smaller local degree keeps
  the degree at most `d` and adds a relevant variable;
* `u^d f(u x)` keeps the degree at most `d`, keeps every old variable, and makes the fresh sign `u`
  relevant unless `f(-x) = (-1)^d f(x)`.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Substituting a product of two fresh signs -/

/-- Replace the coordinate `y` by the product of two fresh signs. -/
def prodSub (y : ι) (w : ι ⊕ Fin 2 → ℤˣ) : ι → ℤˣ :=
  fun i => if i = y then w (Sum.inr 0) * w (Sum.inr 1) else w (Sum.inl i)

/-- The mask of a character after the substitution. -/
def prodMask (y : ι) (S : Finset ι) : Finset (ι ⊕ Fin 2) :=
  if y ∈ S then insert (Sum.inr 0) (insert (Sum.inr 1) ((S.erase y).map Function.Embedding.inl))
  else S.map Function.Embedding.inl

lemma chi_prodSub (y : ι) (S : Finset ι) (w : ι ⊕ Fin 2 → ℤˣ) :
    chi S (prodSub y w) = chi (prodMask y S) w := by
  unfold prodMask
  split_ifs with hy
  · rw [chi_eq_mul_erase hy]
    have h1 : (Sum.inr 0 : ι ⊕ Fin 2) ∉
        insert (Sum.inr 1) ((S.erase y).map Function.Embedding.inl) := by
      simp
    have h2 : (Sum.inr 1 : ι ⊕ Fin 2) ∉ (S.erase y).map Function.Embedding.inl := by simp
    rw [show chi (insert (Sum.inr 0)
          (insert (Sum.inr 1) ((S.erase y).map Function.Embedding.inl))) w =
        sgn (w (Sum.inr 0)) * (sgn (w (Sum.inr 1)) *
          chi ((S.erase y).map Function.Embedding.inl) w) by
      rw [chi, Finset.prod_insert h1, Finset.prod_insert h2]
      rfl]
    rw [← chi_comp_embedding]
    have hrest : chi (S.erase y) (prodSub y w) =
        chi (S.erase y) (fun i => w (Function.Embedding.inl i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [prodSub, Finset.ne_of_mem_erase hi]
    rw [hrest]
    simp only [prodSub, ite_true, sgn_mul]
    ring
  · rw [chi, chi, Finset.prod_map]
    refine Finset.prod_congr rfl fun i hi => ?_
    have : i ≠ y := fun h => hy (h ▸ hi)
    simp [prodSub, this]

lemma card_prodMask (y : ι) (S : Finset ι) :
    (prodMask y S).card = if y ∈ S then S.card + 1 else S.card := by
  unfold prodMask
  split_ifs with hy
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_map, Finset.card_erase_of_mem hy]
    have : 1 ≤ S.card := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  · rw [Finset.card_map]

/-- Substituting `u v` for a variable of local degree below `d` keeps degree at most `d`. -/
lemma degLE_prodSub {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d) {y : ι}
    (hy : localDeg (toReal f) y < d) :
    DegLE (toReal (fun w => f (prodSub y w))) d := by
  have hexp : ∀ w, toReal (fun w => f (prodSub y w)) w =
      ∑ S : Finset ι, fourier (toReal f) S * chi (prodMask y S) w := by
    intro w
    rw [show toReal (fun w => f (prodSub y w)) w = toReal f (prodSub y w) from rfl,
      fourier_expansion (toReal f)]
    simp_rw [chi_prodSub]
  refine DegLE.congr ?_ (fun w => (hexp w).symm)
  refine DegLE.sum fun S _ => ?_
  by_cases hS : fourier (toReal f) S = 0
  · exact (degLE_zero_fun _).congr fun w => by rw [hS, zero_mul]
  · have hcard : (prodMask y S).card ≤ d := by
      rw [card_prodMask]
      split_ifs with hyS
      · have := le_localDeg hyS hS
        omega
      · by_contra h
        exact hS (hf S (by omega))
    exact ((degLE_chi _).mono hcard).const_mul _

/-- The point carrying `x` on the old coordinates and `(a, b)` on the fresh ones. -/
def prodPoint (x : ι → ℤˣ) (a b : ℤˣ) : ι ⊕ Fin 2 → ℤˣ :=
  Sum.elim x (fun j => if j = 0 then a else b)

lemma prodSub_prodPoint (y : ι) (x : ι → ℤˣ) :
    prodSub y (prodPoint x (x y) 1) = x := by
  funext i
  by_cases h : i = y
  · subst h
    simp [prodSub, prodPoint]
  · simp [prodSub, prodPoint, h]

lemma isRel_prodSub_old {f : (ι → ℤˣ) → ℤˣ} {y i : ι} (hiy : i ≠ y) (hi : IsRel f i) :
    IsRel (fun w => f (prodSub y w)) (Sum.inl i) := by
  obtain ⟨x, hx⟩ := hi
  refine ⟨prodPoint x (x y) 1, ?_⟩
  have h1 : prodSub y (Function.update (prodPoint x (x y) 1) (Sum.inl i)
      (-prodPoint x (x y) 1 (Sum.inl i))) = Function.update x i (-x i) := by
    funext j
    by_cases hj : j = y
    · subst hj
      simp [prodSub, prodPoint, Function.update_of_ne hiy.symm]
    · by_cases hji : j = i
      · subst hji
        simp [prodSub, prodPoint, hj]
      · simp [prodSub, prodPoint, hj, hji]
  simp only
  rw [h1, prodSub_prodPoint]
  exact hx

lemma isRel_prodSub_fresh {f : (ι → ℤˣ) → ℤˣ} {y : ι} (hy : IsRel f y) (j : Fin 2) :
    IsRel (fun w => f (prodSub y w)) (Sum.inr j) := by
  obtain ⟨x, hx⟩ := hy
  fin_cases j
  · refine ⟨prodPoint x (x y) 1, ?_⟩
    have h1 : prodSub y (Function.update (prodPoint x (x y) 1) (Sum.inr 0)
        (-prodPoint x (x y) 1 (Sum.inr 0))) = Function.update x y (-x y) := by
      funext i
      by_cases hi : i = y
      · subst hi
        simp [prodSub, prodPoint]
      · simp [prodSub, prodPoint, hi]
    simp only [Fin.zero_eta]
    rw [h1, prodSub_prodPoint]
    exact hx
  · refine ⟨prodPoint x 1 (x y), ?_⟩
    have h0 : prodSub y (prodPoint x 1 (x y)) = x := by
      funext i
      by_cases hi : i = y
      · subst hi
        simp [prodSub, prodPoint]
      · simp [prodSub, prodPoint, hi]
    have h1 : prodSub y (Function.update (prodPoint x 1 (x y)) (Sum.inr 1)
        (-prodPoint x 1 (x y) (Sum.inr 1))) = Function.update x y (-x y) := by
      funext i
      by_cases hi : i = y
      · subst hi
        simp [prodSub, prodPoint]
      · simp [prodSub, prodPoint, hi]
    simp only [Fin.mk_one]
    rw [h1, h0]
    exact hx

/-- **Count maximizers have every local degree `d`.** -/
theorem localDeg_eq_of_maximizer {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hmax : (relSet f).card = R d) {y : ι} (hy : y ∈ relSet f) :
    localDeg (toReal f) y = d := by
  by_contra hne
  have hlt : localDeg (toReal f) y < d := lt_of_le_of_ne (localDeg_le_of_degLE hf y) hne
  set g := fun w => f (prodSub y w)
  have hdeg := degLE_prodSub hf hlt
  have hsub : ((relSet f).erase y).map Function.Embedding.inl ∪
      {Sum.inr 0, Sum.inr 1} ⊆ relSet g := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_erase, Function.Embedding.inl_apply,
      Finset.mem_insert, Finset.mem_singleton] at hv
    rw [mem_relSet]
    rcases hv with ⟨i, ⟨hiy, hi⟩, rfl⟩ | rfl | rfl
    · exact isRel_prodSub_old hiy (mem_relSet.mp hi)
    · exact isRel_prodSub_fresh (mem_relSet.mp hy) 0
    · exact isRel_prodSub_fresh (mem_relSet.mp hy) 1
  have hdisj : Disjoint (((relSet f).erase y).map Function.Embedding.inl)
      ({Sum.inr 0, Sum.inr 1} : Finset (ι ⊕ Fin 2)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hv
    obtain ⟨i, _, rfl⟩ := hv
    simp at hv'
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_erase_of_mem hy] at hcard
  have h2 : ({Sum.inr 0, Sum.inr 1} : Finset (ι ⊕ Fin 2)).card = 2 := by simp
  rw [h2] at hcard
  have hR := card_relSet_le_R g hdeg
  have hpos : 1 ≤ (relSet f).card := Finset.card_pos.mpr ⟨y, hy⟩
  omega

/-! ### Parity -/

/-- `u^d f(u x)` on the old coordinates and a fresh sign `u`. -/
def parityFun (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (w : ι ⊕ Unit → ℤˣ) : ℤˣ :=
  w (Sum.inr ()) ^ d * f (fun i => w (Sum.inr ()) * w (Sum.inl i))

/-- The mask of a character in `u^d f(u x)`. -/
def parityMask (d : ℕ) (S : Finset ι) : Finset (ι ⊕ Unit) :=
  if (d + S.card) % 2 = 1 then insert (Sum.inr ()) (S.map Function.Embedding.inl)
  else S.map Function.Embedding.inl

lemma sgn_pow (u : ℤˣ) (m : ℕ) : sgn u ^ m = if m % 2 = 1 then sgn u else 1 := by
  rcases sgn_eq_one_or u with h | h <;> rw [h]
  · simp
  · rcases Nat.even_or_odd m with he | ho
    · rw [he.neg_one_pow, if_neg (by rw [Nat.even_iff.mp he]; norm_num)]
    · rw [ho.neg_one_pow, if_pos (Nat.odd_iff.mp ho)]

lemma toReal_parityFun (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (w : ι ⊕ Unit → ℤˣ) :
    toReal (parityFun d f) w =
      ∑ S : Finset ι, fourier (toReal f) S * chi (parityMask d S) w := by
  have hu : ∀ S : Finset ι, chi S (fun i => w (Sum.inr ()) * w (Sum.inl i)) =
      sgn (w (Sum.inr ())) ^ S.card * chi (S.map Function.Embedding.inl) w := by
    intro S
    rw [chi, chi, Finset.prod_map]
    simp only [sgn_mul, Finset.prod_mul_distrib, Finset.prod_const, Function.Embedding.inl_apply]
  simp only [toReal, parityFun, sgn_mul]
  rw [show sgn (f fun i => w (Sum.inr ()) * w (Sum.inl i)) =
      toReal f (fun i => w (Sum.inr ()) * w (Sum.inl i)) from rfl, fourier_expansion (toReal f)]
  rw [show (sgn (w (Sum.inr ()) ^ d)) = sgn (w (Sum.inr ())) ^ d by
    simp [sgn]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hu, parityMask]
  have hz : (Sum.inr () : ι ⊕ Unit) ∉ S.map Function.Embedding.inl := by simp
  split_ifs with h
  · rw [show chi (insert (Sum.inr ()) (S.map Function.Embedding.inl)) w =
        sgn (w (Sum.inr ())) * chi (S.map Function.Embedding.inl) w by
      rw [chi, Finset.prod_insert hz]
      rfl]
    have := sgn_pow (w (Sum.inr ())) (d + S.card)
    rw [if_pos h] at this
    calc sgn (w (Sum.inr ())) ^ d * (fourier (toReal f) S *
          (sgn (w (Sum.inr ())) ^ S.card * chi (S.map Function.Embedding.inl) w))
        = fourier (toReal f) S * (sgn (w (Sum.inr ())) ^ (d + S.card) *
            chi (S.map Function.Embedding.inl) w) := by rw [pow_add]; ring
      _ = fourier (toReal f) S * (sgn (w (Sum.inr ())) * chi (S.map Function.Embedding.inl) w) := by
          rw [this]
  · have := sgn_pow (w (Sum.inr ())) (d + S.card)
    rw [if_neg h] at this
    rw [show sgn (w (Sum.inr ())) ^ d * (fourier (toReal f) S *
        (sgn (w (Sum.inr ())) ^ S.card * chi (S.map Function.Embedding.inl) w)) =
        fourier (toReal f) S * (sgn (w (Sum.inr ())) ^ (d + S.card) *
          chi (S.map Function.Embedding.inl) w) by rw [pow_add]; ring, this, one_mul]

lemma mem_parityMask_inl (d : ℕ) (S : Finset ι) (i : ι) :
    (Sum.inl i : ι ⊕ Unit) ∈ parityMask d S ↔ i ∈ S := by
  unfold parityMask
  split_ifs <;> simp

lemma parityMask_injective (d : ℕ) {S S' : Finset ι} (h : parityMask d S = parityMask d S') :
    S = S' := by
  ext i
  rw [← mem_parityMask_inl d S i, ← mem_parityMask_inl d S' i, h]

lemma degLE_parityFun {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d) :
    DegLE (toReal (parityFun d f)) d := by
  refine DegLE.congr ?_ (fun w => (toReal_parityFun d f w).symm)
  refine DegLE.sum fun S _ => ?_
  by_cases hS : fourier (toReal f) S = 0
  · exact (degLE_zero_fun _).congr fun w => by rw [hS, zero_mul]
  · have hSd : S.card ≤ d := by
      by_contra h
      exact hS (hf S (by omega))
    have hcard : (parityMask d S).card ≤ d := by
      unfold parityMask
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
        have : S.card ≠ d := by
          intro he
          rw [he] at h
          omega
        omega
      · rw [Finset.card_map]
        exact hSd
    exact ((degLE_chi _).mono hcard).const_mul _

/-- The point with old coordinates `x` and fresh sign `1`. -/
def parityPoint (x : ι → ℤˣ) : ι ⊕ Unit → ℤˣ := Sum.elim x (fun _ => 1)

lemma isRel_parityFun_old {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} {i : ι} (hi : IsRel f i) :
    IsRel (parityFun d f) (Sum.inl i) := by
  obtain ⟨x, hx⟩ := hi
  refine ⟨parityPoint x, ?_⟩
  have h0 : (fun j => parityPoint x (Sum.inr ()) * parityPoint x (Sum.inl j)) = x := by
    funext j
    simp [parityPoint]
  have h1 : (fun j => Function.update (parityPoint x) (Sum.inl i) (-parityPoint x (Sum.inl i))
      (Sum.inr ()) * Function.update (parityPoint x) (Sum.inl i) (-parityPoint x (Sum.inl i))
        (Sum.inl j)) = Function.update x i (-x i) := by
    funext j
    rw [Function.update_of_ne (show (Sum.inr () : ι ⊕ Unit) ≠ Sum.inl i by simp)]
    by_cases hj : j = i
    · subst hj
      simp [parityPoint]
    · rw [Function.update_of_ne (show (Sum.inl j : ι ⊕ Unit) ≠ Sum.inl i by simpa using hj),
        Function.update_of_ne hj]
      simp [parityPoint]
  have hu1 : Function.update (parityPoint x) (Sum.inl i) (-parityPoint x (Sum.inl i))
      (Sum.inr ()) = 1 := by
    rw [Function.update_of_ne (show (Sum.inr () : ι ⊕ Unit) ≠ Sum.inl i by simp)]
    simp [parityPoint]
  simp only [parityFun]
  rw [h1, h0, hu1]
  simp only [parityPoint, Sum.elim_inr, one_pow, one_mul]
  exact hx

/-- **Count maximizers have parity.** Every nonzero Fourier mask has the parity of `d`. -/
theorem parity_of_maximizer {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hmax : (relSet f).card = R d) {S : Finset ι} (hS : fourier (toReal f) S ≠ 0) :
    S.card % 2 = d % 2 := by
  by_contra hpar
  have hodd : (d + S.card) % 2 = 1 := by omega
  set g := parityFun d f
  have hdeg := degLE_parityFun (d := d) hf
  -- the fresh sign is relevant
  have hu : Sum.inr () ∈ relSet g := by
    apply mem_relSet_of_fourier (T := parityMask d S)
    · rw [fourier_eq_sum_of_eq univ _ _ (toReal_parityFun d f), Finset.sum_eq_single S]
      · exact hS
      · intro S' hS' hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
        exfalso
        exact hne (parityMask_injective d hS')
      · simp
    · simp [parityMask, hodd]
  have hsub : (relSet f).map Function.Embedding.inl ∪ {Sum.inr ()} ⊆ relSet g := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
      Finset.mem_singleton] at hv
    rcases hv with ⟨i, hi, rfl⟩ | rfl
    · exact mem_relSet.mpr (isRel_parityFun_old (mem_relSet.mp hi))
    · exact hu
  have hdisj : Disjoint ((relSet f).map Function.Embedding.inl)
      ({Sum.inr ()} : Finset (ι ⊕ Unit)) := by
    simp
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton] at hcard
  have hR := card_relSet_le_R g hdeg
  omega

end MaximalRelevantVariables
end MRV_File_Maximizer

-- === FILE: TwoUnitGap.lean ===
section MRV_File_TwoUnitGap




/-!
# The two-unit gap

Part III, page 14: the scaled potential `2^k D(g)` is an integer, a potential maximizer has every
local degree equal to `k`, and a Boolean function of degree at most `k ≥ 2` with a relevant
variable of smaller local degree has `2^k D(g) ≤ R_k - 2`. Duplicating the low variables with a
fresh selector raises `2^k D` by at least one; at `R_k` the duplicate would be a count maximizer,
but it has nonzero masks `S` and `S ∪ {z}` of both parities.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficient of the original copy of a mask meeting `L`. -/
lemma fourier_dup_orig_of_not_disjoint (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) {S : Finset ι}
    (hS : ¬ Disjoint S L) :
    fourier (toReal (dup L g)) (S.map (eOrig L)) = fourier (toReal g) S / 2 := by
  obtain ⟨x, hxS, hxL⟩ := Finset.not_disjoint_iff.mp hS
  rw [fourier_eq_sum_of_eq univ _ _ (toReal_dup_eq L g), Finset.sum_eq_single (S, 0)]
  · simp [dupCoef, hS]
  · rintro ⟨S', j⟩ hS' hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
    exfalso
    fin_cases j
    · simp only [Fin.zero_eta, dupMask_zero] at hS'
      exact hne (by rw [Finset.map_injective (eOrig L) hS']; rfl)
    · simp only [Fin.mk_one, dupMask_one] at hS'
      exact zDup_notMem_map_eOrig L S (hS' ▸ Finset.mem_insert_self _ _)
    · simp only [Fin.reduceFinMk, dupMask_two] at hS'
      exact image_eCopy_inl hxL (hS' ▸ mem_map_eOrig.mpr hxS)
    · simp only [Fin.reduceFinMk, dupMask_three] at hS'
      exact zDup_notMem_map_eOrig L S (hS' ▸ Finset.mem_insert_self _ _)
  · simp

/-- With every local degree equal to `d`, the scaled potential counts the relevant variables. -/
lemma spot_eq_card_relSet (f : (ι → ℤˣ) → ℤˣ) {d : ℕ}
    (hall : ∀ y ∈ relSet f, localDeg (toReal f) y = d) :
    spot d (toReal f) = (relSet f).card := by
  classical
  unfold spot
  rw [← Finset.sum_filter]
  have hfilt : univ.filter (fun y => Occurs (toReal f) y) = relSet f := by
    ext y
    simp [occurs_toReal_iff]
  rw [hfilt, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hall y hy, Nat.sub_self, pow_zero]

/-- The scaled potential `2^k D(g)` is an integer. -/
theorem potential_mul_pow_int (g : (ι → ℤˣ) → ℤˣ) {k : ℕ} (hg : DegLE (toReal g) k) :
    ∃ m : ℕ, (2 : ℝ) ^ k * potential (toReal g) = m :=
  ⟨spot k (toReal g), (spot_eq_mul_potential hg).symm⟩

/-- A potential maximizer has every local degree equal to the degree. -/
theorem localDeg_eq_of_potential_max (g : (ι → ℤˣ) → ℤˣ) {k : ℕ} (_hk : 1 ≤ k)
    (hg : DegLE (toReal g) k) (hmax : (2 : ℝ) ^ k * potential (toReal g) = R k)
    {y : ι} (hy : y ∈ relSet g) : localDeg (toReal g) y = k := by
  classical
  by_contra hne
  have hlt : localDeg (toReal g) y < k := lt_of_le_of_ne (localDeg_le_of_degLE hg y) hne
  set L := univ.filter fun y => Occurs (toReal g) y ∧ localDeg (toReal g) y < k
  have hmemL : ∀ y, y ∈ L ↔ Occurs (toReal g) y ∧ localDeg (toReal g) y < k := fun y => by
    simp [L]
  have hLne : L.Nonempty := ⟨y, (hmemL y).mpr ⟨(occurs_toReal_iff g y).mpr hy, hlt⟩⟩
  obtain ⟨hdeg', hgt⟩ := spot_dup_gt g hg L hmemL hLne
  have h1 := spot_le_R (dup L g) hdeg'
  have h2 : spot k (toReal g) = R k := by
    have : (spot k (toReal g) : ℝ) = R k := by rw [spot_eq_mul_potential hg, hmax]
    exact_mod_cast this
  omega

/-- **The two-unit gap.** A Boolean function of degree at most `k ≥ 2` with a relevant variable
of local degree below `k` has `2^k D(g) ≤ R_k - 2`. -/
theorem two_unit_gap (g : (ι → ℤˣ) → ℤˣ) {k : ℕ} (hk : 2 ≤ k) (hg : DegLE (toReal g) k)
    {y : ι} (hy : y ∈ relSet g) (hlow : localDeg (toReal g) y < k) :
    (2 : ℝ) ^ k * potential (toReal g) ≤ R k - 2 := by
  classical
  set L := univ.filter fun y => Occurs (toReal g) y ∧ localDeg (toReal g) y < k
  have hmemL : ∀ y, y ∈ L ↔ Occurs (toReal g) y ∧ localDeg (toReal g) y < k := fun y => by
    simp [L]
  have hyL : y ∈ L := (hmemL y).mpr ⟨(occurs_toReal_iff g y).mpr hy, hlow⟩
  obtain ⟨hdeg', hgt⟩ := spot_dup_gt g hg L hmemL ⟨y, hyL⟩
  have h1 := spot_le_R (dup L g) hdeg'
  -- at `R_k` the duplicate is a count maximizer with masks of both parities
  have hne : spot k (toReal (dup L g)) ≠ R k := by
    intro heq
    have hmax' : (2 : ℝ) ^ k * potential (toReal (dup L g)) = R k := by
      rw [← spot_eq_mul_potential hdeg', heq]
    have hcount : (relSet (dup L g)).card = R k := by
      rw [← heq, spot_eq_card_relSet]
      exact fun v hv => localDeg_eq_of_potential_max _ (by omega) hdeg' hmax' hv
    obtain ⟨S, hyS, hS⟩ := (occurs_toReal_iff g y).mpr hy
    have hSL : ¬ Disjoint S L := Finset.not_disjoint_iff.mpr ⟨y, hyS, hyL⟩
    have hS2 : fourier (toReal g) S / 2 ≠ 0 := div_ne_zero hS two_ne_zero
    have p1 := parity_of_maximizer hdeg' hcount
      (by rw [fourier_dup_orig_of_not_disjoint L g hSL]; exact hS2)
    have p2 := parity_of_maximizer hdeg' hcount
      (by rw [(fourier_dup_sel L g hSL).1]; exact hS2)
    rw [Finset.card_map] at p1
    rw [Finset.card_insert_of_notMem (zDup_notMem_map_eOrig L S), Finset.card_map] at p2
    omega
  have h4 : spot k (toReal g) + 2 ≤ R k := by omega
  have h5 : ((spot k (toReal g) + 2 : ℕ) : ℝ) ≤ R k := by exact_mod_cast h4
  push_cast at h5
  rw [← spot_eq_mul_potential hg]
  linarith

end MaximalRelevantVariables
end MRV_File_TwoUnitGap

-- === FILE: Neighborhood.lean ===
section MRV_File_Neighborhood




/-!
# Claim 2: a small set meeting the top monomials

Join `i, j` if they occur together in a monomial. Every neighborhood of a relevant variable meets
every degree-`d` monomial, and since `∂ᵢ∂ⱼf` is half-integral, nonzero and of degree at most `d - 2`
for an edge `ij`, the degrees satisfy `2^{-d} ∑ᵢ deg(i) ≤ d(d - 1)`.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The neighbors of `i`: the variables sharing a monomial of `f` with `i`. -/
noncomputable def nbr (f : (ι → ℤˣ) → ℤˣ) (i : ι) : Finset ι :=
  univ.filter fun j => j ≠ i ∧ ∃ S, i ∈ S ∧ j ∈ S ∧ fourier (toReal f) S ≠ 0

lemma mem_nbr {f : (ι → ℤˣ) → ℤˣ} {i j : ι} :
    j ∈ nbr f i ↔ j ≠ i ∧ ∃ S, i ∈ S ∧ j ∈ S ∧ fourier (toReal f) S ≠ 0 := by
  simp [nbr]

lemma nbr_subset_relSet (f : (ι → ℤˣ) → ℤˣ) (i : ι) : nbr f i ⊆ relSet f := by
  intro j hj
  obtain ⟨_, S, _, hjS, hS⟩ := mem_nbr.mp hj
  exact mem_relSet_of_fourier hS hjS

/-- `∂ᵢf` depends only on the neighbors of `i`. -/
lemma deriv_eq_of_eqOn_nbr (f : (ι → ℤˣ) → ℤˣ) (i : ι) {x y : ι → ℤˣ}
    (hxy : ∀ j ∈ nbr f i, x j = y j) : deriv i (toReal f) x = deriv i (toReal f) y := by
  rw [deriv_eq_sum, deriv_eq_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hiS
  · ring
  · by_cases hc : fourier (toReal f) (insert i S) = 0
    · rw [hc]
      ring
    · congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjN : j ∈ nbr f i := mem_nbr.mpr
        ⟨fun h => hiS (h ▸ hj), insert i S, Finset.mem_insert_self i S,
          Finset.mem_insert_of_mem hj, hc⟩
      rw [hxy j hjN]

/-- On a point where `∂ᵢf = a = ±1`, Booleanity forces `f = a xᵢ`. -/
lemma toReal_eq_of_deriv (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ)
    (h : deriv i (toReal f) x ≠ 0) :
    toReal f x = deriv i (toReal f) x * sgn (x i) := by
  have hne := (deriv_toReal_ne_zero_iff f i x).mp h
  have hopp : sgn (f (Function.update x i (-1))) = -sgn (f (Function.update x i 1)) :=
    sgn_eq_neg_of_ne hne
  rw [deriv_toReal, hopp]
  rcases Int.units_eq_one_or (x i) with hxi | hxi
  · have hx : Function.update x i 1 = x := by rw [← hxi, Function.update_eq_self]
    have hfx : toReal f x = sgn (f (Function.update x i 1)) := by rw [hx]; rfl
    rw [hfx, hxi, sgn_one]
    ring
  · have hx : Function.update x i (-1) = x := by rw [← hxi, Function.update_eq_self]
    have hfx : toReal f x = sgn (f (Function.update x i (-1))) := by rw [hx]; rfl
    rw [hfx, hopp, hxi, sgn_neg, sgn_one]
    ring

/-- **Claim 2, first part.** For `d ≥ 2`, the neighborhood of a relevant variable meets every
degree-`d` monomial. -/
theorem nbr_inter_nonempty (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hd : 2 ≤ d)
    (hf : DegLE (toReal f) d) {i : ι} (hi : IsRel f i) {T : Finset ι}
    (hT : fourier (toReal f) T ≠ 0) (hTd : T.card = d) : (T ∩ nbr f i).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  by_cases hiT : i ∈ T
  · obtain ⟨j, hjT, hji⟩ : ∃ j ∈ T, j ≠ i := by
      by_contra h
      push Not at h
      have : T ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (h j hj)
      have := Finset.card_le_card this
      rw [Finset.card_singleton] at this
      omega
    have hjN : j ∈ nbr f i := mem_nbr.mpr ⟨hji, T, hiT, hjT, hT⟩
    have : j ∈ T ∩ nbr f i := Finset.mem_inter.mpr ⟨hjT, hjN⟩
    rw [hempty] at this
    simp at this
  · obtain ⟨x₀, hx₀⟩ := (isRel_iff_exists_deriv f i).mp hi
    have hiN : i ∉ nbr f i := fun h => (mem_nbr.mp h).1 rfl
    have hglue : ∀ y, toReal f (glue (nbr f i) x₀ y) =
        deriv i (toReal f) x₀ * chi {i} y := by
      intro y
      have hagree : ∀ j ∈ nbr f i, glue (nbr f i) x₀ y j = x₀ j := by
        intro j hj
        simp [glue, hj]
      have hder : deriv i (toReal f) (glue (nbr f i) x₀ y) = deriv i (toReal f) x₀ :=
        deriv_eq_of_eqOn_nbr f i hagree
      have hne : deriv i (toReal f) (glue (nbr f i) x₀ y) ≠ 0 := by rw [hder]; exact hx₀
      rw [toReal_eq_of_deriv f i _ hne, hder, chi_singleton]
      have hgi : glue (nbr f i) x₀ y i = y i := by simp [glue, hiN]
      rw [hgi]
    have h1 : fourier (fun y => toReal f (glue (nbr f i) x₀ y)) T = 0 := by
      have : (fun y => toReal f (glue (nbr f i) x₀ y)) =
          fun y => deriv i (toReal f) x₀ * chi {i} y := funext hglue
      rw [this, fourier_const_mul, fourier_chi, if_neg, mul_zero]
      rintro rfl
      rw [Finset.card_singleton] at hTd
      omega
    have h2 : fourier (fun y => toReal f (glue (nbr f i) x₀ y)) T = fourier (toReal f) T := by
      rw [fourier_comp_glue, Finset.sum_eq_single T]
      · rw [hempty, chi_empty, mul_one]
      · intro S hS hST
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hsub : T ⊆ S := by
          rw [← hS]
          exact Finset.sdiff_subset
        have hlt : T.card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hST h.symm⟩)
        rw [hf S (by omega), zero_mul]
      · intro h
        exfalso
        apply h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
        exact hempty
    exact hT (h2 ▸ h1)

/-! ### Second derivatives -/

lemma fourier_deriv_deriv (i j : ι) (φ : (ι → ℤˣ) → ℝ) (S : Finset ι) :
    fourier (deriv j (deriv i φ)) S =
      if j ∈ S then 0 else if i ∈ insert j S then 0 else fourier φ (insert i (insert j S)) := by
  rw [fourier_deriv, fourier_deriv]

lemma sum_sq_deriv_deriv (f : (ι → ℤˣ) → ℤˣ) {i j : ι} (hij : i ≠ j) :
    ∑ x, deriv j (deriv i (toReal f)) x ^ 2 =
      (2 : ℝ) ^ Fintype.card ι * ∑ U : Finset ι,
        (if i ∈ U then (if j ∈ U then fourier (toReal f) U ^ 2 else 0) else 0) := by
  rw [sum_sq_deriv]
  congr 1
  rw [sum_ite_mem_eq i]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fourier_deriv]
  by_cases hiT : i ∈ T
  · simp [hiT]
  · have hjiT : j ∈ insert i T ↔ j ∈ T := by
      rw [Finset.mem_insert]
      exact ⟨fun h => h.resolve_left (Ne.symm hij), Or.inr⟩
    by_cases hjT : j ∈ T
    · simp [hiT, hjT]
    · simp [hiT, hjT, hjiT]

lemma sq_deriv_deriv_ge (f : (ι → ℤˣ) → ℤˣ) (i j : ι) (x : ι → ℤˣ)
    (h : deriv j (deriv i (toReal f)) x ≠ 0) : 1 / 4 ≤ deriv j (deriv i (toReal f)) x ^ 2 := by
  have hdef : deriv j (deriv i (toReal f)) x =
      (deriv i (toReal f) (Function.update x j 1) -
        deriv i (toReal f) (Function.update x j (-1))) / 2 := rfl
  rw [hdef] at h ⊢
  rcases deriv_toReal_cases f i (Function.update x j 1) with ha | ha | ha <;>
    rcases deriv_toReal_cases f i (Function.update x j (-1)) with hb | hb | hb <;>
    rw [ha, hb] at h ⊢ <;> (try norm_num at h) <;> (try norm_num)

/-- For an edge `ij`, `‖∂ⱼ∂ᵢf‖² ≥ 2^{-d}`. -/
lemma edge_weight_ge (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hd : 2 ≤ d) (hf : DegLE (toReal f) d)
    {i j : ι} (hj : j ∈ nbr f i) :
    1 ≤ (2 : ℝ) ^ d * ∑ U : Finset ι,
      (if i ∈ U then (if j ∈ U then fourier (toReal f) U ^ 2 else 0) else 0) := by
  obtain ⟨hji, S, hiS, hjS, hS⟩ := mem_nbr.mp hj
  set D := deriv j (deriv i (toReal f)) with hD
  have hdeg : DegLE D (d - 2) := ((hf.deriv i).deriv j).mono (by omega)
  have hne : ∃ x, D x ≠ 0 := by
    apply exists_ne_zero_of_fourier_ne_zero (S := (S.erase i).erase j)
    rw [hD, fourier_deriv_deriv]
    have h1 : j ∉ (S.erase i).erase j := Finset.notMem_erase j _
    have h2 : i ∉ insert j ((S.erase i).erase j) := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hji h.symm
      · exact Finset.notMem_erase i S (Finset.mem_of_mem_erase h)
    have h3 : insert i (insert j ((S.erase i).erase j)) = S := by
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hji, hjS⟩), Finset.insert_erase hiS]
    rw [if_neg h1, if_neg h2, h3]
    exact hS
  obtain ⟨x₀, hx₀⟩ := hne
  have hsupp := card_support_ge hdeg hx₀
  have hsum := sum_sq_deriv_deriv f (Ne.symm hji)
  have hlow : ((univ.filter fun x => D x ≠ 0).card : ℝ) / 4 ≤ ∑ x, D x ^ 2 := by
    calc ((univ.filter fun x => D x ≠ 0).card : ℝ) / 4
        = ∑ x ∈ univ.filter (fun x => D x ≠ 0), (1 / 4 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ x ∈ univ.filter (fun x => D x ≠ 0), D x ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact sq_deriv_deriv_ge f i j x (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x, D x ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun x _ _ => sq_nonneg _)
  have hsupp' : ((2 : ℝ) ^ Fintype.card ι) ≤
      (2 : ℝ) ^ (d - 2) * ((univ.filter fun x => D x ≠ 0).card : ℝ) := by
    exact_mod_cast hsupp
  rw [hsum] at hlow
  have hpow : (2 : ℝ) ^ d = 4 * 2 ^ (d - 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  have hpos := two_pow_card_pos (ι := ι)
  have hpos2 : (0 : ℝ) < 2 ^ (d - 2) := by positivity
  rw [hpow]
  nlinarith

lemma sum_offDiag_card (g : Finset ι → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, ∑ U : Finset ι, (if i ∈ U then (if j ∈ U then g U else 0) else 0) =
      ∑ U : Finset ι, ((U.card : ℝ) * (U.card - 1)) * g U := by
  have hin : ∀ (U : Finset ι) (i : ι), ∑ j ∈ univ.erase i,
      (if i ∈ U then (if j ∈ U then g U else 0) else 0) =
        if i ∈ U then ((U.card : ℝ) - 1) * g U else 0 := by
    intro U i
    split_ifs with hi
    · rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      have hinter : univ.erase i ∩ U = U.erase i := by
        ext j
        simp
      rw [hinter, Finset.card_erase_of_mem hi]
      have : 1 ≤ U.card := Finset.card_pos.mpr ⟨i, hi⟩
      push_cast [this]
      ring
    · simp
  calc ∑ i, ∑ j ∈ univ.erase i, ∑ U : Finset ι, (if i ∈ U then (if j ∈ U then g U else 0) else 0)
      = ∑ i, ∑ U : Finset ι, ∑ j ∈ univ.erase i,
          (if i ∈ U then (if j ∈ U then g U else 0) else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ U : Finset ι, ∑ i, ∑ j ∈ univ.erase i,
          (if i ∈ U then (if j ∈ U then g U else 0) else 0) := Finset.sum_comm
    _ = ∑ U : Finset ι, ∑ i, (if i ∈ U then ((U.card : ℝ) - 1) * g U else 0) :=
        Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun i _ => hin U i
    _ = ∑ U : Finset ι, ((U.card : ℝ) * (U.card - 1)) * g U := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Claim 2, second part.** `2^{-d} ∑ᵢ deg(i) ≤ d(d - 1)`. -/
theorem sum_card_nbr_le (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hd : 2 ≤ d) (hf : DegLE (toReal f) d) :
    ((∑ i, (nbr f i).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ d * (d * (d - 1)) := by
  set g : Finset ι → ℝ := fun U => fourier (toReal f) U ^ 2 with hg
  set w : ι → ι → ℝ := fun i j =>
    ∑ U : Finset ι, (if i ∈ U then (if j ∈ U then g U else 0) else 0) with hw
  have hw_nonneg : ∀ i j, 0 ≤ w i j := fun i j =>
    Finset.sum_nonneg fun U _ => by
      simp only [hg]
      split_ifs <;> positivity
  have hstep : ∀ i, ((nbr f i).card : ℝ) ≤ (2 : ℝ) ^ d * ∑ j ∈ univ.erase i, w i j := by
    intro i
    calc ((nbr f i).card : ℝ) = ∑ j ∈ nbr f i, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ nbr f i, (2 : ℝ) ^ d * w i j :=
          Finset.sum_le_sum fun j hj => edge_weight_ge f hd hf hj
      _ = (2 : ℝ) ^ d * ∑ j ∈ nbr f i, w i j := by rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ d * ∑ j ∈ univ.erase i, w i j := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact Finset.mem_erase.mpr ⟨(mem_nbr.mp hj).1, Finset.mem_univ j⟩
          · intro j _ _
            exact hw_nonneg i j
  have htotal : ∑ i, ∑ j ∈ univ.erase i, w i j ≤ d * (d - 1) := by
    simp only [hw]
    rw [sum_offDiag_card]
    calc ∑ U : Finset ι, ((U.card : ℝ) * (U.card - 1)) * g U
        ≤ ∑ U : Finset ι, ((d : ℝ) * (d - 1)) * g U := by
          refine Finset.sum_le_sum fun U _ => ?_
          by_cases hU : fourier (toReal f) U = 0
          · simp [hg, hU]
          · have hUd : U.card ≤ d := fourier_toReal_eq_zero_of_card hf hU
            have hgU : 0 ≤ g U := by simp only [hg]; positivity
            have h1 : (U.card : ℝ) ≤ d := by exact_mod_cast hUd
            have h0 : (0 : ℝ) ≤ U.card := by positivity
            have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
            have : (U.card : ℝ) * (U.card - 1) ≤ d * (d - 1) := by nlinarith
            exact mul_le_mul_of_nonneg_right this hgU
      _ = (d : ℝ) * (d - 1) := by
          rw [← Finset.mul_sum]
          simp only [hg]
          rw [sum_sq_fourier_toReal, mul_one]
  push_cast
  calc ∑ i, ((nbr f i).card : ℝ) ≤ ∑ i, (2 : ℝ) ^ d * ∑ j ∈ univ.erase i, w i j :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = (2 : ℝ) ^ d * ∑ i, ∑ j ∈ univ.erase i, w i j := by rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ d * (d * (d - 1)) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)

end MaximalRelevantVariables
end MRV_File_Neighborhood

-- === FILE: Sections.lean ===
section MRV_File_Sections




/-!
# Sections of a coordinate and the ordinary budget

Write `f = xᵢ A(H) + B(H, Y)` with `A = ∂ᵢf` and `H` the coordinates of `A`. Fixing the controls
`H` to `a`, the section is `A(a) xᵢ` when `A(a) ≠ 0` (an active point), and otherwise a Boolean
function of the other coordinates of degree at most `k = d - 1`, because a pure degree-`d`
exterior coefficient would persist on the active points (Part III, page 14). Restriction
monotonicity and the potential bound then give the ordinary budget (page 15)

  `n ≤ 2 R_k (1 - p₀) + 4 R_{k-1} (p₀ - p)`,

where `n` counts the exterior variables, `p` is the active fraction and `p₀ ≥ p` the fraction of
sections without degree-`k` coefficients.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The section of `f` with the coordinates in `H` fixed to `a`. -/
def sect (f : (ι → ℤˣ) → ℤˣ) (H : Finset ι) (a : ι → ℤˣ) : (ι → ℤˣ) → ℤˣ :=
  fun x => f (glue H a x)

lemma toReal_sect (f : (ι → ℤˣ) → ℤˣ) (H : Finset ι) (a : ι → ℤˣ) :
    toReal (sect f H a) = fun x => toReal f (glue H a x) := rfl

lemma glue_eqOn (H : Finset ι) (a x : ι → ℤˣ) : ∀ j ∈ H, glue H a x j = a j := by
  intro j hj
  simp [glue, hj]

lemma glue_of_notMem {H : Finset ι} {j : ι} (hj : j ∉ H) (a x : ι → ℤˣ) : glue H a x j = x j := by
  simp [glue, hj]

/-- On an active point the section is `A(a) xᵢ`. -/
lemma toReal_sect_active (f : (ι → ℤˣ) → ℤˣ) (i : ι) {a : ι → ℤˣ}
    (ha : deriv i (toReal f) a ≠ 0) (x : ι → ℤˣ) :
    toReal (sect f (nbr f i) a) x = deriv i (toReal f) a * chi {i} x := by
  have hiN : i ∉ nbr f i := fun h => (mem_nbr.mp h).1 rfl
  have hder : deriv i (toReal f) (glue (nbr f i) a x) = deriv i (toReal f) a :=
    deriv_eq_of_eqOn_nbr f i (fun j hj => glue_eqOn _ a x j hj)
  have hne : deriv i (toReal f) (glue (nbr f i) a x) ≠ 0 := by rw [hder]; exact ha
  rw [toReal_sect]
  simp only
  rw [toReal_eq_of_deriv f i _ hne, hder, chi_singleton, glue_of_notMem hiN]

lemma fourier_sect_active (f : (ι → ℤˣ) → ℤˣ) (i : ι) {a : ι → ℤˣ}
    (ha : deriv i (toReal f) a ≠ 0) (U : Finset ι) :
    fourier (toReal (sect f (nbr f i) a)) U = if U = {i} then deriv i (toReal f) a else 0 := by
  have : toReal (sect f (nbr f i) a) = fun x => deriv i (toReal f) a * chi {i} x :=
    funext (toReal_sect_active f i ha)
  rw [this, fourier_const_mul, fourier_chi]
  by_cases h : U = {i}
  · subst h
    simp
  · rw [if_neg (Ne.symm h), if_neg h, mul_zero]

/-- A Fourier coefficient of a section on `|U| = d` exterior signs is constant in the controls. -/
lemma fourier_sect_top (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) (H : Finset ι)
    (a : ι → ℤˣ) {U : Finset ι} (hU : U.card = d) (hUH : Disjoint U H) :
    fourier (toReal (sect f H a)) U = fourier (toReal f) U := by
  rw [toReal_sect, fourier_comp_glue, Finset.sum_eq_single U]
  · rw [Finset.disjoint_iff_inter_eq_empty.mp hUH, chi_empty, mul_one]
  · intro S hS hSU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hsub : U ⊆ S := by
      rw [← hS]
      exact Finset.sdiff_subset
    have hlt : U.card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hSU h.symm⟩)
    rw [hf S (by omega), zero_mul]
  · intro h
    exfalso
    apply h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sdiff_eq_self_iff_disjoint]
    exact hUH

/-- Every section has degree at most `k = d - 1` once some point is active. -/
lemma degLE_sect (f : (ι → ℤˣ) → ℤˣ) {k : ℕ} (hk : 1 ≤ k) (hf : DegLE (toReal f) (k + 1))
    (i : ι) {a₀ : ι → ℤˣ} (ha₀ : deriv i (toReal f) a₀ ≠ 0) (a : ι → ℤˣ) :
    DegLE (toReal (sect f (nbr f i) a)) k := by
  intro U hU
  by_cases hU' : k + 1 < U.card
  · rw [toReal_sect, fourier_comp_glue]
    refine Finset.sum_eq_zero fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have : U.card ≤ S.card := by
      rw [← hS]
      exact Finset.card_le_card Finset.sdiff_subset
    rw [hf S (by omega), zero_mul]
  · have hUd : U.card = k + 1 := by omega
    by_cases hUH : Disjoint U (nbr f i)
    · rw [fourier_sect_top f hf _ a hUd hUH]
      have h0 := fourier_sect_active f i ha₀ U
      rw [fourier_sect_top f hf _ a₀ hUd hUH] at h0
      rw [h0, if_neg]
      rintro rfl
      rw [Finset.card_singleton] at hUd
      omega
    · rw [toReal_sect, fourier_comp_glue]
      refine Finset.sum_eq_zero fun S hS => ?_
      exfalso
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      apply hUH
      rw [← hS]
      exact Finset.sdiff_disjoint

/-- On an active point an exterior coordinate does not occur in the section. -/
lemma weight_sect_active (f : (ι → ℤˣ) → ℤˣ) (i : ι) {a : ι → ℤˣ}
    (ha : deriv i (toReal f) a ≠ 0) {y : ι} (hyi : y ≠ i) :
    weight (toReal (sect f (nbr f i) a)) y = 0 := by
  apply weight_of_not_occurs
  rintro ⟨U, hyU, hU⟩
  rw [fourier_sect_active f i ha U] at hU
  split_ifs at hU with h
  · subst h
    exact hyi (Finset.mem_singleton.mp hyU)
  · exact hU rfl

/-- The sections without degree-`k` coefficients. -/
def ZeroTop (f : (ι → ℤˣ) → ℤˣ) (H : Finset ι) (k : ℕ) (a : ι → ℤˣ) : Prop :=
  ∀ U : Finset ι, U.card = k → fourier (toReal (sect f H a)) U = 0

lemma degLE_of_zeroTop {f : (ι → ℤˣ) → ℤˣ} {H : Finset ι} {k : ℕ} {a : ι → ℤˣ}
    (hdeg : DegLE (toReal (sect f H a)) k) (hz : ZeroTop f H k a) :
    DegLE (toReal (sect f H a)) (k - 1) := by
  intro U hU
  by_cases h : U.card = k
  · exact hz U h
  · exact hdeg U (by omega)

lemma zeroTop_of_active (f : (ι → ℤˣ) → ℤˣ) (i : ι) {k : ℕ} (hk : 2 ≤ k) {a : ι → ℤˣ}
    (ha : deriv i (toReal f) a ≠ 0) : ZeroTop f (nbr f i) k a := by
  intro U hU
  rw [fourier_sect_active f i ha U, if_neg]
  rintro rfl
  rw [Finset.card_singleton] at hU
  omega

/-- The exterior variables: relevant variables other than `i` and its neighbors. -/
noncomputable def exterior (f : (ι → ℤˣ) → ℤˣ) (i : ι) : Finset ι := relSet f \ insert i (nbr f i)

lemma card_exterior (f : (ι → ℤˣ) → ℤˣ) {i : ι} (hi : i ∈ relSet f) :
    (exterior f i).card + (nbr f i).card + 1 = (relSet f).card := by
  have hiN : i ∉ nbr f i := fun h => (mem_nbr.mp h).1 rfl
  have hsub : insert i (nbr f i) ⊆ relSet f :=
    Finset.insert_subset hi (nbr_subset_relSet f i)
  have := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_insert_of_notMem hiN] at this
  unfold exterior
  omega

open Classical in
/-- **The ordinary budget** `n ≤ 2 R_k (1 - p₀) + 4 R_{k-1} (p₀ - p)`, in counts of control
points: `act` active points and `ztop ≥ act` zero-top points out of `2^{|ι|}`. -/
theorem ordinary_budget (f : (ι → ℤˣ) → ℤˣ) {k : ℕ} (hk : 2 ≤ k)
    (hf : DegLE (toReal f) (k + 1)) (hmax : (relSet f).card = R (k + 1)) {i : ι}
    (hi : i ∈ relSet f) :
    ((exterior f i).card : ℝ) * 2 ^ Fintype.card ι ≤
      2 * R k * ((2 : ℝ) ^ Fintype.card ι - (univ.filter (ZeroTop f (nbr f i) k)).card) +
      4 * R (k - 1) * (((univ.filter (ZeroTop f (nbr f i) k)).card : ℝ) -
        (univ.filter fun a => deriv i (toReal f) a ≠ 0).card) := by
  set H := nbr f i
  set F := toReal f
  obtain ⟨a₀, ha₀⟩ := (isRel_iff_exists_deriv f i).mp (mem_relSet.mp hi)
  set Y := exterior f i
  have hYH : ∀ y ∈ Y, y ∉ H ∧ y ≠ i ∧ y ∈ relSet f := by
    intro y hy
    simp only [Y, exterior, Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
    exact ⟨hy.2.2, hy.2.1, hy.1⟩
  -- each exterior variable has weight `2^{-d}`
  have hw : ∀ y ∈ Y, weight F y = (1 / 2 : ℝ) ^ (k + 1) := by
    intro y hy
    obtain ⟨_, _, hyrel⟩ := hYH y hy
    rw [weight_of_occurs ((occurs_toReal_iff f y).mpr hyrel),
      localDeg_eq_of_maximizer hf hmax hyrel]
  -- restriction monotonicity summed over the exterior variables
  have hmono : ((Y.card : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) * 2 ^ Fintype.card ι ≤
      ∑ a : ι → ℤˣ, ∑ y ∈ Y, weight (toReal (sect f H a)) y := by
    rw [Finset.sum_comm]
    calc ((Y.card : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) * 2 ^ Fintype.card ι
        = ∑ y ∈ Y, weight F y * 2 ^ Fintype.card ι := by
          rw [Finset.sum_congr rfl fun y hy => by rw [hw y hy], Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ y ∈ Y, ∑ a : ι → ℤˣ, weight (toReal (sect f H a)) y :=
          Finset.sum_le_sum fun y hy => weight_le_avg_restrict F H (hYH y hy).1
  -- the section bounds
  have hsec : ∀ a : ι → ℤˣ, ∑ y ∈ Y, weight (toReal (sect f H a)) y ≤
      (if deriv i F a ≠ 0 then 0 else
        if ZeroTop f H k a then (R (k - 1) : ℝ) / 2 ^ (k - 1) else (R k : ℝ) / 2 ^ k) := by
    intro a
    have hdeg : DegLE (toReal (sect f H a)) k := degLE_sect f (by omega) hf i ha₀ a
    have hpot : ∑ y ∈ Y, weight (toReal (sect f H a)) y ≤ potential (toReal (sect f H a)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => weight_nonneg _ y)
    split_ifs with hact hz
    · rw [Finset.sum_eq_zero fun y hy => weight_sect_active f i hact (hYH y hy).2.1]
    · exact hpot.trans (potential_le_R _ (degLE_of_zeroTop hdeg hz))
    · exact hpot.trans (potential_le_R _ hdeg)
  have hsum := hmono.trans (Finset.sum_le_sum fun a _ => hsec a)
  -- count the three kinds of control points
  set act := (univ.filter fun a => deriv i F a ≠ 0)
  set zt := univ.filter (ZeroTop f H k)
  have hact_zt : act ⊆ zt := by
    intro a ha
    simp only [act, zt, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact zeroTop_of_active f i hk ha
  have hcount : ∑ a : ι → ℤˣ, (if deriv i F a ≠ 0 then (0 : ℝ) else
      if ZeroTop f H k a then (R (k - 1) : ℝ) / 2 ^ (k - 1) else (R k : ℝ) / 2 ^ k) =
      ((zt.card : ℝ) - act.card) * ((R (k - 1) : ℝ) / 2 ^ (k - 1)) +
        ((2 : ℝ) ^ Fintype.card ι - zt.card) * ((R k : ℝ) / 2 ^ k) := by
    have h1 : ∀ a : ι → ℤˣ, (if deriv i F a ≠ 0 then (0 : ℝ) else
        if ZeroTop f H k a then (R (k - 1) : ℝ) / 2 ^ (k - 1) else (R k : ℝ) / 2 ^ k) =
        (if a ∈ zt \ act then (R (k - 1) : ℝ) / 2 ^ (k - 1) else 0) +
        (if a ∈ ztᶜ then (R k : ℝ) / 2 ^ k else 0) := by
      intro a
      by_cases ha : deriv i F a ≠ 0
      · have hz : a ∈ zt := hact_zt (by simp [act, ha])
        simp [ha, act, Finset.mem_sdiff, hz]
      · by_cases hz : ZeroTop f H k a
        · simp [ha, hz, act, zt, Finset.mem_sdiff]
        · simp [ha, hz, act, zt, Finset.mem_sdiff]
    simp_rw [h1]
    have hztle : zt.card ≤ 2 ^ Fintype.card ι := by
      have := Finset.card_le_univ zt
      rwa [card_cube] at this
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hact_zt, Finset.card_compl, card_cube,
      Nat.cast_sub (Finset.card_le_card hact_zt), Nat.cast_sub hztle]
    push_cast
    ring
  rw [hcount] at hsum
  have hk1 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hk2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hpk1 : (0 : ℝ) < 2 ^ (k - 1) := by positivity
  have hhalf : (1 / 2 : ℝ) ^ (k + 1) = 1 / 2 ^ (k + 1) := by rw [one_div_pow]
  rw [hhalf] at hsum
  have hP : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have := mul_le_mul_of_nonneg_left hsum hP.le
  rw [hk1] at this
  field_simp at this
  rw [hk2] at this
  field_simp at this
  nlinarith [this]

end MaximalRelevantVariables
end MRV_File_Sections

-- === FILE: Ternary.lean ===
section MRV_File_Ternary




/-!
# Ternary derivatives and the least-influential coordinate

For a Boolean function `f` of degree at most `d = k + 1` and a coordinate `i`, the derivative
`A = ∂ᵢf` takes values in `{-1, 0, 1}` and has degree at most `k`. This file proves the integer
structure of such functions (Part I, page 4): `2ᵏ Â(S) ∈ ℤ` and `∑_S (2ᵏ Â(S))²` is even, so the
normalized weight `λ = 2ᵏ Pr(A ≠ 0)` lies in `2^{1-k} ℤ`; also `λ ≥ 1`, the least-influence
estimate `N λ ≤ d 2ᵏ`, and the count `h ≤ 2kλ` of controls (Part III, pages 14–15).
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `φ` takes integer values. -/
def IsIntValued (φ : (ι → ℤˣ) → ℝ) : Prop := ∀ x, ∃ z : ℤ, φ x = z

/-- `φ` takes values in `{-1, 0, 1}`. -/
def IsTernary (φ : (ι → ℤˣ) → ℝ) : Prop := ∀ x, φ x = 0 ∨ φ x = 1 ∨ φ x = -1

lemma IsTernary.isIntValued {φ : (ι → ℤˣ) → ℝ} (h : IsTernary φ) : IsIntValued φ := by
  intro x
  rcases h x with h | h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  · exact ⟨-1, by simp [h]⟩

lemma IsTernary.sq {φ : (ι → ℤˣ) → ℝ} (h : IsTernary φ) (x : ι → ℤˣ) :
    φ x ^ 2 = if φ x = 0 then 0 else 1 := by
  rcases h x with h | h | h <;> rw [h] <;> norm_num

lemma isTernary_deriv_toReal (f : (ι → ℤˣ) → ℤˣ) (i : ι) : IsTernary (deriv i (toReal f)) :=
  deriv_toReal_cases f i

/-- Parseval for a ternary function: `2ⁿ ∑ φ̂² = #supp φ`. -/
lemma sum_sq_fourier_ternary {φ : (ι → ℤˣ) → ℝ} (h : IsTernary φ) :
    (2 : ℝ) ^ Fintype.card ι * ∑ S, fourier φ S ^ 2 = (univ.filter fun x => φ x ≠ 0).card := by
  rw [← sum_sq_eq]
  simp_rw [h.sq]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all

lemma IsIntValued.two_mul_deriv {φ : (ι → ℤˣ) → ℝ} (h : IsIntValued φ) (i : ι) :
    IsIntValued (fun x => 2 * deriv i φ x) := by
  intro x
  obtain ⟨a, ha⟩ := h (Function.update x i 1)
  obtain ⟨b, hb⟩ := h (Function.update x i (-1))
  refine ⟨a - b, ?_⟩
  show (2 : ℝ) * ((φ (Function.update x i 1) - φ (Function.update x i (-1))) / 2) = _
  rw [ha, hb]
  push_cast
  ring

/-- The value at the all-ones point is the sum of the Fourier coefficients. -/
lemma sum_fourier_eq_one (φ : (ι → ℤˣ) → ℝ) : ∑ S, fourier φ S = φ (fun _ => 1) := by
  rw [fourier_expansion φ (fun _ => 1)]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [chi]

/-- **Integrality.** An integer-valued function of degree at most `k` has `2ᵏ φ̂(S) ∈ ℤ`. -/
theorem fourier_int {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsIntValued φ) (hk : DegLE φ k)
    (S : Finset ι) : ∃ z : ℤ, (2 : ℝ) ^ k * fourier φ S = z := by
  induction k generalizing φ S with
  | zero =>
    by_cases hS : S = ∅
    · subst hS
      obtain ⟨z, hz⟩ := hφ (fun _ => 1)
      refine ⟨z, ?_⟩
      rw [← hz, ← sum_fourier_eq_one φ, Finset.sum_eq_single ∅]
      · simp
      · intro T _ hT
        exact hk T (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT))
      · simp
    · exact ⟨0, by rw [hk S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]; simp⟩
  | succ k ih =>
    have hS' : ∀ T : Finset ι, T ≠ ∅ → ∃ z : ℤ, (2 : ℝ) ^ (k + 1) * fourier φ T = z := by
      intro T hT
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hψ : DegLE (fun x => 2 * deriv j φ x) k := by
        have := (hk.deriv j).const_mul 2
        simpa using this
      obtain ⟨z, hz⟩ := ih (hφ.two_mul_deriv j) hψ (T.erase j)
      refine ⟨z, ?_⟩
      rw [← hz, fourier_const_mul, fourier_deriv, if_neg (Finset.notMem_erase j T),
        Finset.insert_erase hj, pow_succ]
      ring
    by_cases hS : S = ∅
    · subst hS
      obtain ⟨z₀, hz₀⟩ := hφ (fun _ => 1)
      have hrest :
          ∃ w : ℤ, ∑ T ∈ univ.erase (∅ : Finset ι), (2 : ℝ) ^ (k + 1) * fourier φ T = w := by
        choose! g hg using hS'
        refine ⟨∑ T ∈ univ.erase (∅ : Finset ι), g T, ?_⟩
        push_cast
        refine Finset.sum_congr rfl fun T hT => hg T (Finset.ne_of_mem_erase hT)
      obtain ⟨w, hw⟩ := hrest
      refine ⟨2 ^ (k + 1) * z₀ - w, ?_⟩
      have hsum := sum_fourier_eq_one φ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at hsum
      have : (2 : ℝ) ^ (k + 1) * fourier φ ∅ =
          (2 : ℝ) ^ (k + 1) * φ (fun _ => 1) -
            ∑ T ∈ univ.erase (∅ : Finset ι), (2 : ℝ) ^ (k + 1) * fourier φ T := by
        rw [← Finset.mul_sum, ← hsum]
        ring
      rw [this, hw, hz₀]
      push_cast
      ring
    · exact hS' S hS

/-- **Parity.** For `k ≥ 1` the integers `2ᵏ φ̂(S)` have an even sum of squares. -/
theorem sum_sq_fourier_int_even {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsIntValued φ)
    (hk : DegLE φ k) (hk1 : 1 ≤ k) :
    ∃ z : ℤ, ∑ S, ((2 : ℝ) ^ k * fourier φ S) ^ 2 = 2 * z := by
  choose a ha using fourier_int hφ hk
  obtain ⟨c, hc⟩ := hφ (fun _ => 1)
  have hsum : ∑ S, (a S : ℝ) = 2 ^ k * c := by
    simp_rw [← ha]
    rw [← Finset.mul_sum, sum_fourier_eq_one, hc]
  have hsumZ : ∑ S, a S = 2 ^ k * c := by exact_mod_cast hsum
  have heven : Even (∑ S, a S) := by
    rw [hsumZ]
    exact (Int.even_pow.mpr ⟨even_two, by omega⟩).mul_right c
  have hsq : Even (∑ S, a S ^ 2) := by
    have : ∑ S, a S ^ 2 = ∑ S, a S + ∑ S, (a S ^ 2 - a S) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [this]
    refine heven.add (Finset.even_sum _ fun S _ => ?_)
    have : a S ^ 2 - a S = a S * (a S - 1) := by ring
    rw [this]
    exact Int.even_mul_pred_self (a S)
  obtain ⟨z, hz⟩ := hsq
  refine ⟨z, ?_⟩
  simp_rw [ha]
  have : ∑ S, (a S : ℝ) ^ 2 = ((∑ S, a S ^ 2 : ℤ) : ℝ) := by push_cast; rfl
  rw [this, hz]
  push_cast
  ring

/-- **The weight grid.** A ternary function of degree at most `k ≥ 1` on `n` signs has
`#supp · 2^{2k-1} ∈ 2ⁿ ℤ`, i.e. `λ = 2ᵏ Pr(φ ≠ 0) ∈ 2^{1-k} ℤ`. -/
theorem weight_grid {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsTernary φ) (hk : DegLE φ k)
    (hk1 : 1 ≤ k) :
    ∃ z : ℕ, (univ.filter fun x => φ x ≠ 0).card * 2 ^ (2 * k - 1) = z * 2 ^ Fintype.card ι := by
  obtain ⟨z, hz⟩ := sum_sq_fourier_int_even hφ.isIntValued hk hk1
  have hP := sum_sq_fourier_ternary hφ
  have hz0 : 0 ≤ z := by
    have : (0 : ℝ) ≤ 2 * z := hz ▸ Finset.sum_nonneg fun S _ => sq_nonneg _
    exact_mod_cast (by linarith : (0 : ℝ) ≤ z)
  refine ⟨z.toNat, ?_⟩
  have h2k : (2 : ℝ) ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ((univ.filter fun x => φ x ≠ 0).card : ℝ) * 2 ^ (2 * k) =
      2 * z * 2 ^ Fintype.card ι := by
    rw [← hP, ← hz]
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [← pow_mul]
    ring_nf
  rw [h2k] at key
  have : ((univ.filter fun x => φ x ≠ 0).card : ℝ) * 2 ^ (2 * k - 1) =
      (z.toNat : ℝ) * 2 ^ Fintype.card ι := by
    rw [show ((z.toNat : ℕ) : ℝ) = (z : ℝ) by exact_mod_cast Int.toNat_of_nonneg hz0]
    linarith
  exact_mod_cast this

/-- The minimum-support bound for a ternary function: `λ ≥ 1`. -/
lemma two_pow_le_card_supp {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hk : DegLE φ k) {x₀ : ι → ℤˣ}
    (hx₀ : φ x₀ ≠ 0) :
    2 ^ Fintype.card ι ≤ 2 ^ k * (univ.filter fun x => φ x ≠ 0).card :=
  card_support_ge hk hx₀

/-- The active points of the coordinate `i`. -/
noncomputable def act (f : (ι → ℤˣ) → ℤˣ) (i : ι) : Finset (ι → ℤˣ) :=
  univ.filter fun x => deriv i (toReal f) x ≠ 0

/-- The influence of `i` counts active points: `2ⁿ ∑_{T ∋ i} f̂(T)² = #act`. -/
lemma influence_eq_card_act (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (if i ∈ T then fourier (toReal f) T ^ 2 else 0) =
      (act f i).card := by
  rw [← sum_sq_deriv, sum_sq_deriv_toReal_eq_card]
  rfl

/-- **Least influence.** Some relevant coordinate has `N · #act ≤ d 2ⁿ`, i.e. `N p ≤ d`. -/
theorem exists_least_influence (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d)
    (hne : (relSet f).Nonempty) :
    ∃ i ∈ relSet f, (∀ j ∈ relSet f, (act f i).card ≤ (act f j).card) ∧
      (relSet f).card * (act f i).card ≤ d * 2 ^ Fintype.card ι := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (relSet f) (fun j => (act f j).card) hne
  refine ⟨i, hi, hmin, ?_⟩
  have htot := total_influence_le f hf
  have hsub : ∑ j ∈ relSet f, ∑ T : Finset ι,
      (if j ∈ T then fourier (toReal f) T ^ 2 else 0) ≤
      ∑ j, ∑ T : Finset ι, (if j ∈ T then fourier (toReal f) T ^ 2 else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro j _ _
    exact Finset.sum_nonneg fun T _ => by split_ifs <;> positivity
  have hpos := two_pow_card_pos (ι := ι)
  have hsum : ∑ j ∈ relSet f, ((act f j).card : ℝ) ≤ d * 2 ^ Fintype.card ι := by
    simp_rw [← influence_eq_card_act, ← Finset.mul_sum]
    nlinarith
  have hlow : ((relSet f).card : ℝ) * (act f i).card ≤ ∑ j ∈ relSet f, ((act f j).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj => by exact_mod_cast hmin j hj
  exact_mod_cast hlow.trans hsum

lemma fourier_deriv_erase (i : ι) (φ : (ι → ℤˣ) → ℝ) {S : Finset ι} (hi : i ∈ S) :
    fourier (deriv i φ) (S.erase i) = fourier φ S := by
  rw [fourier_deriv, if_neg (Finset.notMem_erase i S), Finset.insert_erase hi]

/-- A neighbor of `i` occurs in a Fourier mask of `∂ᵢf`. -/
lemma exists_mask_deriv_of_mem_nbr {f : (ι → ℤˣ) → ℤˣ} {i j : ι} (hj : j ∈ nbr f i) :
    ∃ T, j ∈ T ∧ fourier (deriv i (toReal f)) T ≠ 0 := by
  obtain ⟨hji, S, hiS, hjS, hS⟩ := mem_nbr.mp hj
  exact ⟨S.erase i, Finset.mem_erase.mpr ⟨hji, hjS⟩, by rw [fourier_deriv_erase i _ hiS]; exact hS⟩

lemma abs_deriv_ternary_ge {φ : (ι → ℤˣ) → ℝ} (hφ : IsTernary φ) (j : ι) (x : ι → ℤˣ)
    (hx : deriv j φ x ≠ 0) : 1 / 4 ≤ deriv j φ x ^ 2 := by
  have e : deriv j φ x = (φ (Function.update x j 1) - φ (Function.update x j (-1))) / 2 := rfl
  rw [e] at hx ⊢
  rcases hφ (Function.update x j 1) with h1 | h1 | h1 <;>
    rcases hφ (Function.update x j (-1)) with h2 | h2 | h2 <;>
    rw [h1, h2] at hx ⊢ <;> revert hx <;> norm_num

/-- **Counting controls.** A ternary function of degree at most `k` with `h` relevant inputs
satisfies `h · 2ⁿ ≤ 2^{k+1} k · #supp`, i.e. `h ≤ 2kλ`. -/
theorem card_rel_ternary_le {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsTernary φ) (hk : DegLE φ k)
    (J : Finset ι) (hJ : ∀ j ∈ J, ∃ T, j ∈ T ∧ fourier φ T ≠ 0) :
    (J.card : ℝ) * 2 ^ Fintype.card ι ≤
      2 ^ (k + 1) * k * (univ.filter fun x => φ x ≠ 0).card := by
  have hpos := two_pow_card_pos (ι := ι)
  -- each relevant input has derivative energy at least `2ⁿ⁻ᵏ⁻¹`
  have hone : ∀ j ∈ J, (2 : ℝ) ^ Fintype.card ι ≤
      2 ^ (k + 1) * ∑ x, deriv j φ x ^ 2 := by
    intro j hj
    obtain ⟨T, hjT, hT⟩ := hJ j hj
    obtain ⟨x₀, hx₀⟩ := (exists_deriv_ne_zero_iff j φ).mpr ⟨T, hjT, hT⟩
    have hsupp := card_support_ge (hk.deriv j) hx₀
    have hsupp' : ((2 : ℝ) ^ Fintype.card ι) ≤
        2 ^ (k - 1) * ((univ.filter fun x => deriv j φ x ≠ 0).card : ℝ) := by
      exact_mod_cast hsupp
    have hen : ((univ.filter fun x => deriv j φ x ≠ 0).card : ℝ) / 4 ≤ ∑ x, deriv j φ x ^ 2 := by
      rw [Finset.card_filter]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hx
      · linarith [abs_deriv_ternary_ge hφ j x hx]
      · rw [zero_div]
        exact sq_nonneg _
    have hk2 : (2 : ℝ) ^ (k + 1) = 4 * 2 ^ (k - 1) ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · right; exact h
      · left
        rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
        ring
    rcases hk2 with hk2 | hk0
    · rw [hk2]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (k - 1)]
    · subst hk0
      exfalso
      exact hT (hk T (Finset.card_pos.mpr ⟨j, hjT⟩))
  have hsum : (J.card : ℝ) * 2 ^ Fintype.card ι ≤
      2 ^ (k + 1) * ∑ j ∈ J, ∑ x, deriv j φ x ^ 2 := by
    rw [Finset.mul_sum]
    calc (J.card : ℝ) * 2 ^ Fintype.card ι = ∑ j ∈ J, (2 : ℝ) ^ Fintype.card ι := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hone
  have htot : ∑ j ∈ J, ∑ x, deriv j φ x ^ 2 ≤ k * (univ.filter fun x => φ x ≠ 0).card := by
    calc ∑ j ∈ J, ∑ x, deriv j φ x ^ 2
        ≤ ∑ j, ∑ x, deriv j φ x ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => Finset.sum_nonneg fun x _ => sq_nonneg _)
      _ = (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (T.card : ℝ) * fourier φ T ^ 2 := by
          simp_rw [sum_sq_deriv]
          rw [← Finset.mul_sum, sum_card_mul]
      _ ≤ (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (k : ℝ) * fourier φ T ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => ?_) hpos.le
          by_cases hT : fourier φ T = 0
          · simp [hT]
          · have : T.card ≤ k := by
              by_contra h
              exact hT (hk T (not_le.mp h))
            have : (T.card : ℝ) ≤ k := by exact_mod_cast this
            nlinarith [sq_nonneg (fourier φ T)]
      _ = k * (univ.filter fun x => φ x ≠ 0).card := by
          rw [← Finset.mul_sum, ← sum_sq_fourier_ternary hφ]
          ring
  have hp : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
  nlinarith

/-- The controls of `i` satisfy `h ≤ 2kλ`: `h · 2ⁿ ≤ 2^{k+1} k · #act`. -/
theorem card_nbr_le (f : (ι → ℤˣ) → ℤˣ) {k : ℕ} (hf : DegLE (toReal f) (k + 1)) (i : ι) :
    ((nbr f i).card : ℝ) * 2 ^ Fintype.card ι ≤ 2 ^ (k + 1) * k * (act f i).card := by
  have := card_rel_ternary_le (isTernary_deriv_toReal f i) (by simpa using hf.deriv i) (nbr f i)
    (fun j hj => exists_mask_deriv_of_mem_nbr hj)
  exact this

end MaximalRelevantVariables
end MRV_File_Ternary

-- === FILE: MinSupport.lean ===
section MRV_File_MinSupport




open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
# Functions of minimum support on the sign cube

A function of degree at most `k` on `n` signs with exactly `2^{n-k}` support points is, up to a
nonzero constant, a signed indicator of a block flat (Part I, pages 4–5 of the paper). The
Fourier coefficients of such block-flat functions are computed explicitly.
-/

/-! ### Signs and constants -/

/-- A sign has absolute value one. -/
lemma abs_sgn (u : ℤˣ) : |sgn u| = 1 := by
  rcases sgn_eq_one_or u with h | h <;> simp [h]

/-- Fourier coefficients of the constant function `1`. -/
lemma fourier_one (S : Finset ι) :
    fourier (fun _ : ι → ℤˣ => (1 : ℝ)) S = if S = ∅ then 1 else 0 := by
  have h := fourier_chi (∅ : Finset ι) S
  have hf : chi (∅ : Finset ι) = fun _ => (1 : ℝ) := funext chi_empty
  rw [hf] at h
  rw [h]
  by_cases hS : S = ∅
  · simp [hS]
  · simp [hS, Ne.symm hS]

/-! ### Functions depending on a set of coordinates -/

/-- A function depending only on the coordinates in `A` has no Fourier mass outside `A`. -/
lemma fourier_eq_zero_of_dependsOn {A : Finset ι} {φ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x y, (∀ i ∈ A, x i = y i) → φ x = φ y) {S : Finset ι} (hS : ¬ S ⊆ A) :
    fourier φ S = 0 := by
  obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hS
  have hzero : ∑ x, φ x * chi S x = 0 := by
    refine sum_eq_zero_of_flip_neg i _ fun x => ?_
    rw [chi_flip_of_mem hiS]
    have : φ (flip i x) = φ x := by
      refine hφ _ _ fun j hj => ?_
      have hji : j ≠ i := fun h => hiA (h ▸ hj)
      simp [flip, Function.update_of_ne hji]
    rw [this]
    ring
  rw [fourier, hzero, mul_zero]

/-- Multiplying by `χ_U` moves the coefficient of `T` to `T ∆ U`. -/
lemma fourier_mul_chi (φ : (ι → ℤˣ) → ℝ) (U T : Finset ι) :
    fourier (fun x => φ x * chi U x) T = fourier φ (symmDiff T U) := by
  unfold fourier
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc, chi_mul, symmDiff_comm]

/-- Independence: functions of complementary sets of coordinates are uncorrelated. -/
lemma sum_mul_of_dependsOn {A : Finset ι} {φ ψ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x y, (∀ i ∈ A, x i = y i) → φ x = φ y)
    (hψ : ∀ x y, (∀ i ∉ A, x i = y i) → ψ x = ψ y) :
    ∑ x, φ x * ψ x = (2 : ℝ) ^ Fintype.card ι * (fourier φ ∅ * fourier ψ ∅) := by
  rw [sum_mul_eq, Finset.sum_eq_single ∅]
  · intro S _ hS
    by_cases hSA : S ⊆ A
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hψ' : ∀ x y, (∀ i ∈ Aᶜ, x i = y i) → ψ x = ψ y :=
        fun x y h => hψ x y fun i hi => h i (Finset.mem_compl.mpr hi)
      have hSA' : ¬ S ⊆ Aᶜ := fun h => Finset.mem_compl.mp (h hi) (hSA hi)
      rw [fourier_eq_zero_of_dependsOn hψ' hSA', mul_zero]
    · rw [fourier_eq_zero_of_dependsOn hφ hSA, zero_mul]
  · simp

/-- Fourier coefficients of a product of functions of complementary sets of coordinates. -/
lemma fourier_mul_of_dependsOn {A : Finset ι} {φ ψ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x y, (∀ i ∈ A, x i = y i) → φ x = φ y)
    (hψ : ∀ x y, (∀ i ∉ A, x i = y i) → ψ x = ψ y) (S : Finset ι) :
    fourier (fun x => φ x * ψ x) S = fourier φ (S ∩ A) * fourier ψ (S \ A) := by
  have hsplit : ∀ x, chi S x = chi (S ∩ A) x * chi (S \ A) x := by
    intro x
    have h := chi_glue S A x x
    have hg : glue A x x = x := funext fun i => by simp [glue]
    rwa [hg] at h
  have h1 := sum_mul_of_dependsOn (A := A) (φ := fun x => φ x * chi (S ∩ A) x)
    (ψ := fun x => ψ x * chi (S \ A) x)
    (fun x y h => by
      show φ x * chi (S ∩ A) x = φ y * chi (S ∩ A) y
      rw [hφ x y h]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [h i (Finset.mem_inter.mp hi).2])
    (fun x y h => by
      show ψ x * chi (S \ A) x = ψ y * chi (S \ A) y
      rw [hψ x y h]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [h i (Finset.mem_sdiff.mp hi).2])
  have e1 : ∀ (g : (ι → ℤˣ) → ℝ) (U : Finset ι),
      fourier (fun x => g x * chi U x) ∅ = fourier g U := by
    intro g U
    rw [fourier_mul_chi]
    congr 1
    simp
  rw [e1, e1] at h1
  have h2 : ∑ x, φ x * ψ x * chi S x = ∑ x, φ x * chi (S ∩ A) x * (ψ x * chi (S \ A) x) :=
    Finset.sum_congr rfl fun x _ => by rw [hsplit x]; ring
  rw [fourier, h2, h1, ← mul_assoc, inv_mul_cancel₀ two_pow_card_ne_zero, one_mul]

/-- Fourier coefficients of a product of functions of pairwise disjoint sets of coordinates. -/
lemma fourier_prod_of_dependsOn {α : Type*} [DecidableEq α] (s : Finset α) (D : α → Finset ι)
    (hD : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (D a) (D b))
    (g : α → (ι → ℤˣ) → ℝ) (hg : ∀ a ∈ s, ∀ x y, (∀ i ∈ D a, x i = y i) → g a x = g a y)
    (S : Finset ι) :
    fourier (fun x => ∏ a ∈ s, g a x) S =
      if S ⊆ s.biUnion D then ∏ a ∈ s, fourier (g a) (S ∩ D a) else 0 := by
  induction s using Finset.induction_on generalizing S with
  | empty =>
    simp only [Finset.prod_empty, Finset.biUnion_empty, Finset.subset_empty, fourier_one]
  | insert a s ha ih =>
    have hD' : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (D a) (D b) := fun a' ha' b hb hab =>
      hD a' (mem_insert_of_mem ha') b (mem_insert_of_mem hb) hab
    have hg' : ∀ a ∈ s, ∀ x y, (∀ i ∈ D a, x i = y i) → g a x = g a y := fun a' ha' =>
      hg a' (mem_insert_of_mem ha')
    have hdisj : ∀ b ∈ s, Disjoint (D a) (D b) := fun b hb =>
      hD a (mem_insert_self a s) b (mem_insert_of_mem hb) (by rintro rfl; exact ha hb)
    simp_rw [Finset.prod_insert ha]
    rw [fourier_mul_of_dependsOn (A := D a) (hg a (mem_insert_self a s)) ?_ S, ih hD' hg']
    · have hinter : ∀ b ∈ s, (S \ D a) ∩ D b = S ∩ D b := by
        intro b hb
        ext i
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, Finset.disjoint_right.mp (hdisj b hb) h3⟩, h3⟩
      have hsub : S \ D a ⊆ s.biUnion D ↔ S ⊆ (insert a s).biUnion D := by
        rw [Finset.biUnion_insert]
        simp
      by_cases hS : S ⊆ (insert a s).biUnion D
      · rw [if_pos (hsub.mpr hS), if_pos hS]
        congr 1
        exact Finset.prod_congr rfl fun b hb => by rw [hinter b hb]
      · rw [if_neg (fun h => hS (hsub.mp h)), if_neg hS, mul_zero]
    · intro x y hxy
      refine Finset.prod_congr rfl fun b hb => hg' b hb x y fun i hi => hxy i ?_
      exact Finset.disjoint_right.mp (hdisj b hb) hi

/-! ### Pins and blocks -/

/-- Fourier coefficients of the pin `[x_j = u] = (1 + u x_j)/2`. -/
lemma fourier_pin (j : ι) (u : ℤˣ) (S : Finset ι) :
    fourier (fun x => if x j = u then (1 : ℝ) else 0) S =
      (if S = ∅ then 1 / 2 else 0) + (if S = {j} then sgn u / 2 else 0) := by
  have hfun : (fun x : ι → ℤˣ => if x j = u then (1 : ℝ) else 0) =
      fun x => (fun x => 1 / 2 * chi ∅ x) x + (fun x => sgn u / 2 * chi {j} x) x := by
    funext x
    simp only [chi_empty, chi_singleton]
    by_cases h : x j = u
    · rw [if_pos h, h]
      have := sgn_mul_self u
      linarith
    · rw [if_neg h, sgn_eq_neg_of_ne (Ne.symm h)]
      have := sgn_mul_self u
      linarith
  rw [hfun, fourier_add, fourier_const_mul, fourier_const_mul, fourier_chi, fourier_chi]
  by_cases h1 : S = ∅
  · subst h1
    have : ({j} : Finset ι) ≠ ∅ := Finset.singleton_ne_empty j
    simp [this]
  · by_cases h2 : S = {j}
    · subst h2
      simp
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- The coefficients of a pin on `∅` and on `{j}` have absolute value `1/2`. -/
lemma abs_fourier_pin_of_subset (j : ι) (u : ℤˣ) {S : Finset ι} (hS : S ⊆ {j}) :
    |fourier (fun x => if x j = u then (1 : ℝ) else 0) S| = 1 / 2 := by
  rw [fourier_pin]
  rcases Finset.subset_singleton_iff.mp hS with h | h
  · subst h
    have : (∅ : Finset ι) ≠ {j} := (Finset.singleton_ne_empty j).symm
    simp [this]
  · subst h
    have : ({j} : Finset ι) ≠ ∅ := Finset.singleton_ne_empty j
    simp [this, abs_div, abs_sgn]

/-- Toggling a member of `T` removes it. -/
lemma symmDiff_singleton_of_mem {T : Finset ι} {a : ι} (h : a ∈ T) :
    symmDiff T {a} = T.erase a := by
  ext i
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h2, h1⟩
    · exact absurd (h1 ▸ h) h2
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h2, h1⟩

/-- Toggling a non-member of `T` inserts it. -/
lemma symmDiff_singleton_of_notMem {T : Finset ι} {a : ι} (h : a ∉ T) :
    symmDiff T {a} = insert a T := by
  ext i
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact Or.inr h1
    · exact Or.inl h1
  · rintro (h1 | h1)
    · exact Or.inr ⟨h1, h1 ▸ h⟩
    · exact Or.inl ⟨h1, fun h' => h (h' ▸ h1)⟩

/-- The halving step in the coefficient count of a block factor. -/
lemma half_mul_ite_parity (u : ℤˣ) (a b : ℕ) (hab : (a + b) % 2 = 1) (d : ℕ) :
    |sgn u| / |(2 : ℝ)| * (if a % 2 = d % 2 then (1 / 2 : ℝ) ^ d else 0) =
      if b % 2 = (d + 1) % 2 then (1 / 2 : ℝ) ^ (d + 1) else 0 := by
  rw [abs_sgn, abs_two]
  by_cases hpar : a % 2 = d % 2
  · rw [if_pos hpar, if_pos (by omega)]
    ring
  · rw [if_neg hpar, if_neg (by omega)]
    ring

/-- The block factor `∏_{j ∈ D} (w_r + w_j)/2` has Fourier mass `2^{-|D|}` on each mask
inside `{r} ∪ D` of parity `|D|`. -/
lemma abs_fourier_prod_pair (ε : ι → ℤˣ) (r : ι) (D : Finset ι) (hr : r ∉ D) (T : Finset ι)
    (hT : T ⊆ insert r D) :
    |fourier (fun x => ∏ j ∈ D, (sgn (ε r * x r) + sgn (ε j * x j)) / 2) T| =
      if T.card % 2 = D.card % 2 then (1 / 2 : ℝ) ^ D.card else 0 := by
  induction D using Finset.induction_on generalizing T with
  | empty =>
    simp only [Finset.prod_empty, fourier_one, Finset.card_empty, Nat.zero_mod, pow_zero]
    rcases Finset.subset_singleton_iff.mp (by simpa using hT) with h' | h'
    · subst h'
      simp
    · subst h'
      have : ({r} : Finset ι) ≠ ∅ := Finset.singleton_ne_empty r
      simp [this]
  | insert j D hj ih =>
    have hrj : r ≠ j := fun h => hr (h ▸ Finset.mem_insert_self j D)
    have hrD : r ∉ D := fun h => hr (Finset.mem_insert_of_mem h)
    set F : (ι → ℤˣ) → ℝ := fun x => ∏ i ∈ D, (sgn (ε r * x r) + sgn (ε i * x i)) / 2 with hF
    have hdep : ∀ x y, (∀ i ∈ insert r D, x i = y i) → F x = F y := by
      intro x y h
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [h r (Finset.mem_insert_self r D), h i (Finset.mem_insert_of_mem hi)]
    have hfun : (fun x => ∏ i ∈ insert j D, (sgn (ε r * x r) + sgn (ε i * x i)) / 2) =
        fun x => (fun x => sgn (ε r) / 2 * (fun x => F x * chi {r} x) x) x +
          (fun x => sgn (ε j) / 2 * (fun x => F x * chi {j} x) x) x := by
      funext x
      simp only [Finset.prod_insert hj, chi_singleton, sgn_mul, hF]
      ring
    rw [hfun, fourier_add, fourier_const_mul, fourier_const_mul, fourier_mul_chi, fourier_mul_chi]
    have hjrD : j ∉ insert r D := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hrj h.symm, hj⟩
    rw [Finset.card_insert_of_notMem hj]
    by_cases hjT : j ∈ T
    · have h1 : fourier F (symmDiff T {r}) = 0 := by
        refine fourier_eq_zero_of_dependsOn hdep fun h => hjrD (h ?_)
        rw [Finset.mem_symmDiff]
        exact Or.inl ⟨hjT, by simpa using (fun h => hrj h.symm)⟩
      rw [h1, mul_zero, zero_add, symmDiff_singleton_of_mem hjT, abs_mul, abs_div,
        ih hrD (T.erase j) ?_]
      · have hcard := Finset.card_erase_of_mem hjT
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨j, hjT⟩
        exact half_mul_ite_parity _ _ _ (by omega) _
      · intro i hi
        obtain ⟨hij, hiT⟩ := Finset.mem_erase.mp hi
        have := hT hiT
        simp only [Finset.mem_insert] at this ⊢
        rcases this with h | h | h
        · exact Or.inl h
        · exact absurd h hij
        · exact Or.inr h
    · have h2 : fourier F (symmDiff T {j}) = 0 := by
        refine fourier_eq_zero_of_dependsOn hdep fun h => hjrD (h ?_)
        rw [symmDiff_singleton_of_notMem hjT]
        exact Finset.mem_insert_self j T
      have hT' : T ⊆ insert r D := by
        intro i hi
        have := hT hi
        simp only [Finset.mem_insert] at this ⊢
        rcases this with h | h | h
        · exact Or.inl h
        · exact absurd (h ▸ hi) hjT
        · exact Or.inr h
      rw [h2, mul_zero, add_zero, abs_mul, abs_div]
      by_cases hrT : r ∈ T
      · rw [symmDiff_singleton_of_mem hrT, ih hrD (T.erase r) ((Finset.erase_subset r T).trans hT')]
        have hcard := Finset.card_erase_of_mem hrT
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨r, hrT⟩
        exact half_mul_ite_parity _ _ _ (by omega) _
      · rw [symmDiff_singleton_of_notMem hrT,
          ih hrD (insert r T) (Finset.insert_subset (Finset.mem_insert_self r D) hT')]
        have hcard := Finset.card_insert_of_notMem hrT
        exact half_mul_ite_parity _ _ _ (by omega) _

/-! ### Block flats -/

/-- The support condition of a block flat: pinned coordinates `P` take the values `c`, and on
each block `B` the oriented signs `ε j * x j` coincide. -/
def InBlockFlat (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ)
    (x : ι → ℤˣ) : Prop :=
  (∀ j ∈ P, x j = c j) ∧ ∀ B ∈ Bs, ∀ j ∈ B, ∀ j' ∈ B, ε j * x j = ε j' * x j'

/-- Membership in a block flat is decidable. -/
instance (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ) (x : ι → ℤˣ) :
    Decidable (InBlockFlat P c Bs ε x) :=
  inferInstanceAs (Decidable ((∀ j ∈ P, x j = c j) ∧
    ∀ B ∈ Bs, ∀ j ∈ B, ∀ j' ∈ B, ε j * x j = ε j' * x j'))

/-- A block system: blocks of size at least two, pairwise disjoint, disjoint from `P`. -/
def IsBlockSystem (P : Finset ι) (Bs : Finset (Finset ι)) : Prop :=
  (∀ B ∈ Bs, 2 ≤ B.card) ∧ (∀ B ∈ Bs, ∀ B' ∈ Bs, B ≠ B' → Disjoint B B') ∧
    ∀ B ∈ Bs, Disjoint B P

/-- A block-flat function as a product of pins and block factors. -/
lemma blockFlat_eq_prod (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ)
    (rep : Finset ι → ι) (C : ℝ) (hrep : ∀ B ∈ Bs, rep B ∈ B) (x : ι → ℤˣ) :
    (if InBlockFlat P c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0) =
      C * ((∏ j ∈ P, if x j = c j then (1 : ℝ) else 0) *
        ∏ B ∈ Bs, ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) := by
  by_cases h : InBlockFlat P c Bs ε x
  · rw [if_pos h]
    obtain ⟨hP, hBs⟩ := h
    rw [Finset.prod_eq_one (fun j hj => if_pos (hP j hj)), one_mul]
    congr 1
    refine Finset.prod_congr rfl fun B hB => ?_
    rw [← Finset.card_erase_of_mem (hrep B hB), ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hBs B hB j (Finset.mem_of_mem_erase hj) (rep B) (hrep B hB)]
    ring
  · rw [if_neg h]
    simp only [InBlockFlat, not_and_or, not_forall] at h
    rcases h with ⟨j, hj, hne⟩ | ⟨B, hB, j, hj, j', hj', hne⟩
    · rw [Finset.prod_eq_zero hj (if_neg hne), zero_mul, mul_zero]
    · have key : ∃ i ∈ B.erase (rep B), ε i * x i ≠ ε (rep B) * x (rep B) := by
        by_cases h1 : ε j * x j = ε (rep B) * x (rep B)
        · refine ⟨j', Finset.mem_erase.mpr ⟨fun h => hne ?_, hj'⟩, fun h => hne ?_⟩
          · rw [h1, h]
          · rw [h1, h]
        · exact ⟨j, Finset.mem_erase.mpr ⟨fun h => h1 (by rw [h]), hj⟩, h1⟩
      obtain ⟨i, hi, hne'⟩ := key
      have h0 : (sgn (ε (rep B) * x (rep B)) + sgn (ε i * x i)) / 2 = 0 := by
        rw [sgn_eq_neg_of_ne (Ne.symm hne')]
        ring
      rw [Finset.prod_eq_zero hB (Finset.prod_eq_zero hi h0), mul_zero, mul_zero]

/-- Fourier coefficients of a block-flat function: every mask inside `P ∪ ⋃ Bs` meeting each
block `B` in a set of parity `|B| - 1` has coefficient of absolute value `|C| / 2^k`, all other
masks vanish. -/
theorem fourier_blockFlat (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ)
    (rep : Finset ι → ι) (C : ℝ) (hB : IsBlockSystem P Bs) (hrep : ∀ B ∈ Bs, rep B ∈ B)
    (S : Finset ι) :
    |fourier (fun x => if InBlockFlat P c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0) S| =
      if S ⊆ P ∪ Bs.biUnion id ∧ ∀ B ∈ Bs, (S ∩ B).card % 2 = (B.card - 1) % 2 then
        |C| / 2 ^ (P.card + ∑ B ∈ Bs, (B.card - 1)) else 0 := by
  obtain ⟨-, hdisj, hdisjP⟩ := hB
  have hfun : (fun x => if InBlockFlat P c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0) =
      fun x => C * ((∏ j ∈ P, if x j = c j then (1 : ℝ) else 0) *
        ∏ B ∈ Bs, ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) :=
    funext fun x => blockFlat_eq_prod P c Bs ε rep C hrep x
  have hpin_dep : ∀ j ∈ P, ∀ x y : ι → ℤˣ, (∀ i ∈ ({j} : Finset ι), x i = y i) →
      (if x j = c j then (1 : ℝ) else 0) = (if y j = c j then (1 : ℝ) else 0) := by
    intro j _ x y h
    rw [h j (Finset.mem_singleton_self j)]
  have hG_dep : ∀ B ∈ Bs, ∀ x y : ι → ℤˣ, (∀ i ∈ id B, x i = y i) →
      ∏ j ∈ B.erase (rep B), (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2 =
      ∏ j ∈ B.erase (rep B), (sgn (ε (rep B) * y (rep B)) + sgn (ε j * y j)) / 2 := by
    intro B hB x y h
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [h (rep B) (hrep B hB), h j (Finset.mem_of_mem_erase hj)]
  have hsplit : fourier (fun x => (∏ j ∈ P, if x j = c j then (1 : ℝ) else 0) *
        ∏ B ∈ Bs, ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) S =
      fourier (fun x => ∏ j ∈ P, if x j = c j then (1 : ℝ) else 0) (S ∩ P) *
        fourier (fun x => ∏ B ∈ Bs, ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) (S \ P) :=
    fourier_mul_of_dependsOn (A := P)
      (fun x y h => Finset.prod_congr rfl fun j hj => hpin_dep j hj x y fun i hi => by
        rw [Finset.mem_singleton.mp hi]; exact h j hj)
      (fun x y h => Finset.prod_congr rfl fun B hB => hG_dep B hB x y fun i hi =>
        h i (Finset.disjoint_left.mp (hdisjP B hB) hi)) S
  have hPsub : S ∩ P ⊆ P.biUnion (fun j => ({j} : Finset ι)) := by
    intro i hi
    simp only [Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨i, (Finset.mem_inter.mp hi).2, rfl⟩
  have hPprod : fourier (fun x => ∏ j ∈ P, if x j = c j then (1 : ℝ) else 0) (S ∩ P) =
      ∏ j ∈ P, fourier (fun x => if x j = c j then (1 : ℝ) else 0) (S ∩ P ∩ {j}) := by
    have h := fourier_prod_of_dependsOn P (fun j => ({j} : Finset ι))
      (fun a _ b _ hab => Finset.disjoint_singleton.mpr hab)
      (fun j x => if x j = c j then (1 : ℝ) else 0) hpin_dep (S ∩ P)
    rw [if_pos hPsub] at h
    exact h
  have hBprod : fourier (fun x => ∏ B ∈ Bs, ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) (S \ P) =
      if S \ P ⊆ Bs.biUnion id then ∏ B ∈ Bs, fourier (fun x => ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) (S \ P ∩ id B) else 0 :=
    fourier_prod_of_dependsOn Bs id hdisj
      (fun B x => ∏ j ∈ B.erase (rep B), (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2)
      hG_dep (S \ P)
  have hGB : ∀ B ∈ Bs, |fourier (fun x => ∏ j ∈ B.erase (rep B),
          (sgn (ε (rep B) * x (rep B)) + sgn (ε j * x j)) / 2) (S \ P ∩ id B)| =
        if (S ∩ B).card % 2 = (B.card - 1) % 2 then (1 / 2 : ℝ) ^ (B.card - 1) else 0 := by
    intro B hB
    have hsd : S \ P ∩ id B = S ∩ B := by
      ext i
      simp only [id, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, Finset.disjoint_left.mp (hdisjP B hB) h3⟩, h3⟩
    rw [hsd]
    have h := abs_fourier_prod_pair ε (rep B) (B.erase (rep B)) (Finset.notMem_erase _ _) (S ∩ B)
      (by rw [Finset.insert_erase (hrep B hB)]; exact Finset.inter_subset_right)
    rw [Finset.card_erase_of_mem (hrep B hB)] at h
    exact h
  rw [hfun, fourier_const_mul, hsplit, hPprod, hBprod, abs_mul, abs_mul, Finset.abs_prod,
    Finset.prod_congr rfl (fun j _ => abs_fourier_pin_of_subset j (c j) Finset.inter_subset_right),
    Finset.prod_const]
  by_cases hsub : S ⊆ P ∪ Bs.biUnion id
  · have hsub' : S \ P ⊆ Bs.biUnion id := by simpa using hsub
    rw [if_pos hsub', Finset.abs_prod, Finset.prod_congr rfl hGB, Finset.prod_ite_zero]
    by_cases hpar : ∀ B ∈ Bs, (S ∩ B).card % 2 = (B.card - 1) % 2
    · rw [if_pos hpar, if_pos ⟨hsub, hpar⟩, Finset.prod_pow_eq_pow_sum, pow_add,
        one_div_pow, one_div_pow, div_mul_div_comm, one_mul, mul_one_div]
    · rw [if_neg hpar, if_neg (fun h => hpar h.2)]
      simp
  · have hsub' : ¬ S \ P ⊆ Bs.biUnion id := by simpa using hsub
    rw [if_neg hsub', if_neg (fun h => hsub h.1)]
    simp

/-! ### Fibers over the coordinates outside a top mask -/

/-- On every fiber over the coordinates outside a mask `T` of maximal size, the coefficient of
`χ_T` is that of `φ`. -/
lemma fourier_glue_top {φ : (ι → ℤˣ) → ℝ} {T : Finset ι}
    (hTmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) (z : ι → ℤˣ) :
    fourier (fun y => φ (glue Tᶜ z y)) T = fourier φ T := by
  rw [fourier_comp_glue, Finset.sum_eq_single T]
  · rw [Finset.inter_compl, chi_empty, mul_one]
  · intro S hS hST
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [sdiff_compl_eq_inter] at hS
    have hsub : T ⊆ S := by
      rw [← hS]
      exact Finset.inter_subset_left
    have hlt : T.card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hST h.symm⟩)
    by_cases hS0 : fourier φ S = 0
    · simp [hS0]
    · exact absurd (hTmax S hS0) (not_le.mpr hlt)
  · intro h
    simp at h

/-- If every fiber over the coordinates outside `T` meets `s` and `s` has at most `2^{n-|T|}`
points, then each fiber meets `s` exactly once. -/
lemma eq_of_fiber {T : Finset ι} {s : Finset (ι → ℤˣ)}
    (hsurj : ∀ z : ι → ℤˣ, ∃ x ∈ s, ∀ i ∉ T, x i = z i)
    (hcard : 2 ^ T.card * s.card ≤ 2 ^ Fintype.card ι)
    {x x' : ι → ℤˣ} (hx : x ∈ s) (hx' : x' ∈ s) (h : ∀ i ∉ T, x i = x' i) : x = x' := by
  have hc : (univ : Finset ({i // i ∉ T} → ℤˣ)).card = 2 ^ (Fintype.card ι - T.card) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_subtype_compl,
      Fintype.card_coe]
  have hle : s.card ≤ (univ : Finset ({i // i ∉ T} → ℤˣ)).card := by
    rw [hc]
    have hTn : T.card ≤ Fintype.card ι := Finset.card_le_univ T
    have h2 : 2 ^ Fintype.card ι = 2 ^ T.card * 2 ^ (Fintype.card ι - T.card) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2] at hcard
    exact Nat.le_of_mul_le_mul_left hcard (by positivity)
  refine Finset.inj_on_of_surj_on_of_card_le (s := s) (t := univ)
    (fun x _ => fun i : {i // i ∉ T} => x i) (fun _ _ => mem_univ _) ?_ hle hx hx' ?_
  · intro w _
    obtain ⟨y, hy, hyz⟩ := hsurj (fun i => if hi : i ∈ T then 1 else w ⟨i, hi⟩)
    refine ⟨y, hy, funext fun i => ?_⟩
    rw [hyz i i.2]
    simp [i.2]
  · funext i
    exact h i i.2

/-- A sign-valued function of degree at most one is constant or a signed coordinate. -/
lemma degLE_one_units {w : (ι → ℤˣ) → ℤˣ} (hw : DegLE (fun x => sgn (w x)) 1) :
    (∃ s, ∀ x, w x = s) ∨ ∃ m s, ∀ x, w x = s * x m := by
  by_cases h : ∃ m, fourier (fun x => sgn (w x)) {m} ≠ 0
  · right
    obtain ⟨m, hm⟩ := h
    have hder : ∀ x, deriv m (fun x => sgn (w x)) x = fourier (fun x => sgn (w x)) {m} := by
      intro x
      rw [deriv_eq_sum, Finset.sum_eq_single ∅]
      · simp
      · intro S _ hS
        by_cases hmS : m ∈ S
        · simp [hmS]
        · rw [if_neg hmS, hw (insert m S) ?_, zero_mul]
          rw [Finset.card_insert_of_notMem hmS]
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
          omega
      · simp
    have key : ∀ x, sgn (w (Function.update x m 1)) = fourier (fun x => sgn (w x)) {m} ∧
        sgn (w (Function.update x m (-1))) = -fourier (fun x => sgn (w x)) {m} := by
      intro x
      have h1 := hder x
      simp only [deriv] at h1
      rcases sgn_eq_one_or (w (Function.update x m 1)) with h2 | h2 <;>
        rcases sgn_eq_one_or (w (Function.update x m (-1))) with h3 | h3 <;>
        rw [h2, h3] at h1 ⊢
      · exact absurd (by linarith) hm
      · constructor <;> linarith
      · constructor <;> linarith
      · exact absurd (by linarith) hm
    refine ⟨m, w (Function.update (fun _ => 1) m 1), fun x => sgn_injective ?_⟩
    rw [sgn_mul, (key _).1]
    rcases Int.units_eq_one_or (x m) with hx | hx
    · have hu : Function.update x m 1 = x := by
        rw [← hx]
        exact Function.update_eq_self m x
      rw [← (key x).1, hu, hx, sgn_one, mul_one]
    · have hu : Function.update x m (-1) = x := by
        rw [← hx]
        exact Function.update_eq_self m x
      have h1 := (key x).2
      rw [hu] at h1
      rw [h1, hx, sgn_neg, sgn_one]
      ring
  · left
    push Not at h
    have hconst : ∀ x, sgn (w x) = fourier (fun x => sgn (w x)) ∅ := by
      intro x
      rw [show sgn (w x) = ∑ S, fourier (fun x => sgn (w x)) S * chi S x from
        fourier_expansion (fun x => sgn (w x)) x, Finset.sum_eq_single ∅]
      · simp
      · intro S _ hS
        rw [show fourier (fun x => sgn (w x)) S = 0 from ?_, zero_mul]
        rcases Nat.lt_or_ge 1 S.card with h1 | h1
        · exact hw S h1
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp
            (le_antisymm h1 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)))
          rw [hi]
          exact h i
      · simp
    exact ⟨w (fun _ => 1), fun x => sgn_injective ((hconst x).trans (hconst _).symm)⟩

/-- On the fiber of a support point that is alone in its fiber, the restricted function is a
point mass. -/
lemma fourier_fiber {φ : (ι → ℤˣ) → ℝ} {T : Finset ι}
    (huniq : ∀ x x', φ x ≠ 0 → φ x' ≠ 0 → (∀ i ∉ T, x i = x' i) → x = x')
    {x : ι → ℤˣ} (hx : φ x ≠ 0) {U : Finset ι} (hU : U ⊆ T) :
    fourier (fun y => φ (glue Tᶜ x y)) U = φ x * chi U x / 2 ^ T.card := by
  have hfun : (fun y => φ (glue Tᶜ x y)) =
      fun y => φ x * ∏ i ∈ T, (if y i = x i then (1 : ℝ) else 0) := by
    funext y
    by_cases hy : ∀ i ∈ T, y i = x i
    · have hg : glue Tᶜ x y = x := funext fun i => by
        by_cases hi : i ∈ T
        · simp [glue, hi, hy i hi]
        · simp [glue, hi]
      rw [hg, Finset.prod_eq_one (fun i hi => if_pos (hy i hi)), mul_one]
    · push Not at hy
      obtain ⟨i, hi, hne⟩ := hy
      rw [Finset.prod_eq_zero hi (if_neg hne), mul_zero]
      by_contra h0
      have h1 := huniq _ _ h0 hx (fun i' hi' => by simp [glue, hi'])
      apply hne
      have h2 := congrFun h1 i
      simpa [glue, hi] using h2
  have hUsub : U ⊆ T.biUnion (fun i => ({i} : Finset ι)) := by
    intro i hi
    simp only [Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨i, hU hi, rfl⟩
  have hprod : fourier (fun y => ∏ i ∈ T, if y i = x i then (1 : ℝ) else 0) U =
      ∏ i ∈ T, fourier (fun y => if y i = x i then (1 : ℝ) else 0) (U ∩ {i}) := by
    have h := fourier_prod_of_dependsOn T (fun i => ({i} : Finset ι))
      (fun a _ b _ hab => Finset.disjoint_singleton.mpr hab)
      (fun i y => if y i = x i then (1 : ℝ) else 0)
      (fun i _ y y' h => by rw [h i (Finset.mem_singleton_self i)]) U
    rw [if_pos hUsub] at h
    exact h
  have hpin : ∀ i ∈ T, fourier (fun y => if y i = x i then (1 : ℝ) else 0) (U ∩ {i}) =
      (if i ∈ U then sgn (x i) else 1) / 2 := by
    intro i _
    rw [fourier_pin]
    by_cases hiU : i ∈ U
    · have h1 : U ∩ {i} = {i} := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl
          exact ⟨hiU, rfl⟩
      rw [h1, if_neg (Finset.singleton_ne_empty i), if_pos rfl, if_pos hiU,
        zero_add]
    · have h1 : U ∩ {i} = ∅ := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro ha rfl
        exact hiU ha
      rw [h1, if_pos rfl, if_neg (Finset.singleton_ne_empty i).symm,
        if_neg hiU, add_zero]
  rw [hfun, fourier_const_mul, hprod, Finset.prod_congr rfl hpin, Finset.prod_div_distrib,
    Finset.prod_ite_mem, Finset.inter_eq_right.mpr hU, Finset.prod_const]
  simp only [chi]
  ring

/-! ### Assembling the block flat -/

/-- Each pivot `j ∈ T` is pinned to `sg j` (when `tgt j ∈ T`) or tied to the coordinate
`tgt j ∉ T` with orientation `sg j`; the pivots tied to `m` form a block with `m`. -/
lemma blockFlat_of_pivots [Nonempty ι] {φ : (ι → ℤˣ) → ℝ} (T : Finset ι) (tgt : ι → ι)
    (sg : ι → ℤˣ) (C₀ : ℝ) (hC₀ : C₀ ≠ 0)
    (hsupp : ∀ x, φ x ≠ 0 ↔ ∀ j ∈ T, x j = if tgt j ∈ T then sg j else sg j * x (tgt j))
    (hval : ∀ x, φ x ≠ 0 → φ x = C₀ * chi T x) :
    ∃ (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ) (rep : Finset ι → ι)
      (C : ℝ), C ≠ 0 ∧ IsBlockSystem P Bs ∧ (∀ B ∈ Bs, rep B ∈ B) ∧
      P.card + ∑ B ∈ Bs, (B.card - 1) = T.card ∧
      ∀ x, φ x = if InBlockFlat P c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0 := by
  obtain ⟨P, hP⟩ : ∃ P : Finset ι, P = T.filter (fun j => tgt j ∈ T) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ι, Q = T.filter (fun j => tgt j ∉ T) := ⟨_, rfl⟩
  have memP : ∀ j, j ∈ P ↔ j ∈ T ∧ tgt j ∈ T := fun j => by rw [hP, Finset.mem_filter]
  have memQ : ∀ j, j ∈ Q ↔ j ∈ T ∧ tgt j ∉ T := fun j => by rw [hQ, Finset.mem_filter]
  obtain ⟨blk, hblk⟩ : ∃ blk : ι → Finset ι,
      ∀ m, blk m = insert m (Q.filter (fun j => tgt j = m)) := ⟨_, fun m => rfl⟩
  have mem_blk : ∀ m i, i ∈ blk m ↔ i = m ∨ (i ∈ Q ∧ tgt i = m) := fun m i => by
    rw [hblk, Finset.mem_insert, Finset.mem_filter]
  have self_mem_blk : ∀ m, m ∈ blk m := fun m => (mem_blk m m).mpr (Or.inl rfl)
  have blk_notT : ∀ m, ∀ i ∈ blk m, i ∉ T → i = m := by
    intro m i hi hiT
    rcases (mem_blk m i).mp hi with h | ⟨h, _⟩
    · exact h
    · exact absurd ((memQ i).mp h).1 hiT
  have hMT : ∀ m ∈ Q.image tgt, m ∉ T := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact ((memQ j).mp hj).2
  have blk_inj : Set.InjOn blk (Q.image tgt : Finset ι) := by
    intro m hm m' hm' h
    have h1 : m ∈ blk m' := by
      rw [← h]
      exact self_mem_blk m
    exact blk_notT m' m h1 (hMT m hm)
  have hcardblk : ∀ m ∈ Q.image tgt,
      (blk m).card - 1 = (Q.filter (fun j => tgt j = m)).card := by
    intro m hm
    have hnot : m ∉ Q.filter (fun j => tgt j = m) := fun h =>
      hMT m hm ((memQ m).mp (Finset.mem_filter.mp h).1).1
    rw [hblk, Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]
  have hmaps : ∀ j ∈ Q, tgt j ∈ Q.image tgt := fun j hj => Finset.mem_image_of_mem tgt hj
  obtain ⟨ε, εT, εnT⟩ : ∃ ε : ι → ℤˣ, (∀ j ∈ T, ε j = sg j) ∧ ∀ j, j ∉ T → ε j = 1 :=
    ⟨fun j => if j ∈ T then sg j else 1, fun j hj => if_pos hj, fun j hj => if_neg hj⟩
  obtain ⟨rep, rep_blk⟩ : ∃ rep : Finset ι → ι, ∀ m, m ∉ T → rep (blk m) = m := by
    refine ⟨fun B => Classical.epsilon (fun m => m ∈ B ∧ m ∉ T), fun m hm => ?_⟩
    have hspec := Classical.epsilon_spec (p := fun m' => m' ∈ blk m ∧ m' ∉ T)
      ⟨m, self_mem_blk m, hm⟩
    exact blk_notT m _ hspec.1 hspec.2
  refine ⟨P, sg, (Q.image tgt).image blk, ε, rep,
    C₀ * ((∏ j ∈ P, sgn (sg j)) * ∏ j ∈ Q, sgn (sg j)), ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact mul_ne_zero hC₀ (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => sgn_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun j _ => sgn_ne_zero _))
  · intro B hB
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp hm
    have h2 : j ∈ blk m := (mem_blk m j).mpr (Or.inr ⟨hj, hjm⟩)
    have hne : j ≠ m := fun h => hMT m hm (h ▸ ((memQ j).mp hj).1)
    exact Finset.one_lt_card.mpr ⟨j, h2, m, self_mem_blk m, hne⟩
  · intro B hB B' hB' hne
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hB'
    have hmm : m ≠ m' := fun h => hne (by rw [h])
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    rcases (mem_blk m i).mp hi with h1 | ⟨h1, h2⟩ <;>
      rcases (mem_blk m' i).mp hi' with h3 | ⟨h3, h4⟩
    · exact hmm (h1.symm.trans h3)
    · exact hMT m hm (h1 ▸ ((memQ i).mp h3).1)
    · exact hMT m' hm' (h3 ▸ ((memQ i).mp h1).1)
    · exact hmm (h2.symm.trans h4)
  · intro B hB
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
    refine Finset.disjoint_left.mpr fun i hi hiP => ?_
    rcases (mem_blk m i).mp hi with h1 | ⟨h1, _⟩
    · exact hMT m hm (h1 ▸ ((memP i).mp hiP).1)
    · exact ((memQ i).mp h1).2 ((memP i).mp hiP).2
  · intro B hB
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
    rw [rep_blk m (hMT m hm)]
    exact self_mem_blk m
  · have hfib : ∑ m ∈ Q.image tgt, (Q.filter (fun j => tgt j = m)).card = Q.card :=
      (Finset.card_eq_sum_card_fiberwise (fun j hj => hmaps j hj)).symm
    rw [Finset.sum_image blk_inj, Finset.sum_congr rfl hcardblk, hfib, hP, hQ]
    exact Finset.card_filter_add_card_filter_not _
  · intro x
    have hflat : InBlockFlat P sg ((Q.image tgt).image blk) ε x ↔ φ x ≠ 0 := by
      rw [hsupp x]
      constructor
      · rintro ⟨hPx, hBx⟩ j hj
        by_cases ht : tgt j ∈ T
        · rw [if_pos ht]
          exact hPx j ((memP j).mpr ⟨hj, ht⟩)
        · rw [if_neg ht]
          have hjQ : j ∈ Q := (memQ j).mpr ⟨hj, ht⟩
          have h1 := hBx (blk (tgt j)) (Finset.mem_image_of_mem blk (hmaps j hjQ)) j
            ((mem_blk _ j).mpr (Or.inr ⟨hjQ, rfl⟩)) (tgt j) (self_mem_blk _)
          rw [εT j hj, εnT _ ht, one_mul] at h1
          rw [← h1, ← mul_assoc, Int.units_mul_self, one_mul]
      · intro h
        refine ⟨fun j hj => ?_, fun B hB i hi i' hi' => ?_⟩
        · obtain ⟨hjT, ht⟩ := (memP j).mp hj
          have h1 := h j hjT
          rwa [if_pos ht] at h1
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
          have key : ∀ i ∈ blk m, ε i * x i = x m := by
            intro i hi
            rcases (mem_blk m i).mp hi with h1 | ⟨h1, h2⟩
            · rw [h1, εnT m (hMT m hm), one_mul]
            · obtain ⟨hiT, hti⟩ := (memQ i).mp h1
              have h3 := h i hiT
              rw [if_neg hti, h2] at h3
              rw [εT i hiT, h3, ← mul_assoc, Int.units_mul_self, one_mul]
          rw [key i hi, key i' hi']
    by_cases hx : φ x ≠ 0
    · rw [if_pos (hflat.mpr hx), hval x hx]
      have hsx := (hsupp x).mp hx
      have hchi : chi T x = (∏ j ∈ P, sgn (sg j)) *
          ((∏ j ∈ Q, sgn (sg j)) * ∏ j ∈ Q, sgn (x (tgt j))) := by
        rw [chi, ← Finset.prod_filter_mul_prod_filter_not T (fun j => tgt j ∈ T), ← hP, ← hQ]
        congr 1
        · refine Finset.prod_congr rfl fun j hj => ?_
          obtain ⟨hjT, ht⟩ := (memP j).mp hj
          rw [hsx j hjT, if_pos ht]
        · rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j hj => ?_
          obtain ⟨hjT, ht⟩ := (memQ j).mp hj
          rw [hsx j hjT, if_neg ht, sgn_mul]
      have hfib : ∏ m ∈ Q.image tgt, ∏ j ∈ Q.filter (fun j => tgt j = m), sgn (x (tgt j)) =
          ∏ j ∈ Q, sgn (x (tgt j)) :=
        Finset.prod_fiberwise_of_maps_to hmaps _
      have hblkprod : ∏ B ∈ (Q.image tgt).image blk,
          sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) = ∏ j ∈ Q, sgn (x (tgt j)) := by
        rw [Finset.prod_image blk_inj, ← hfib]
        refine Finset.prod_congr rfl fun m hm => ?_
        rw [rep_blk m (hMT m hm), hcardblk m hm, εnT m (hMT m hm), one_mul, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hj).2]
      rw [hblkprod, hchi]
      ring
    · rw [not_not] at hx
      rw [if_neg (fun h => hflat.mp h hx), hx]

/-! ### Minimum support -/

/-- The minimum-support identity forces a support point. -/
lemma exists_ne_zero_of_minSupport {φ : (ι → ℤˣ) → ℝ} {k : ℕ}
    (hmin : 2 ^ k * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι) :
    ∃ x, φ x ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : (univ.filter fun x => φ x ≠ 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun x _ => not_not.mpr (h x)
  rw [h0, Finset.card_empty, mul_zero] at hmin
  exact absurd hmin.symm (pow_ne_zero _ two_ne_zero)

/-- **Minimum support.** A function of degree at most `k` with exactly `2^{n-k}` support points
is, up to a nonzero constant, the indicator of a block flat of codimension `k` times the
product of the block values raised to `|B| - 1`. -/
theorem minSupport_structure [Nonempty ι] {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hk : DegLE φ k)
    (hmin : 2 ^ k * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι) :
    ∃ (P : Finset ι) (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ) (rep : Finset ι → ι)
      (C : ℝ), C ≠ 0 ∧ IsBlockSystem P Bs ∧ (∀ B ∈ Bs, rep B ∈ B) ∧
      P.card + ∑ B ∈ Bs, (B.card - 1) = k ∧
      ∀ x, φ x = if InBlockFlat P c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_minSupport hmin
  -- a top mask
  obtain ⟨S₀, hS₀⟩ := exists_fourier_ne_zero hx₀
  have hne : (univ.filter fun S : Finset ι => fourier φ S ≠ 0).Nonempty := ⟨S₀, by simp [hS₀]⟩
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hTmax
  have hTk : T.card ≤ k := by
    by_contra h
    exact hT (hk T (not_le.mp h))
  have hdegT : DegLE φ T.card := fun S hS => by
    by_contra h
    exact absurd (hTmax S h) (not_le.mpr hS)
  have hkT : k ≤ T.card := by
    have h1 := card_support_ge hdegT hx₀
    rw [← hmin] at h1
    have hpos : 0 < (univ.filter fun x => φ x ≠ 0).card :=
      Finset.card_pos.mpr ⟨x₀, by simp [hx₀]⟩
    have h2 : 2 ^ k ≤ 2 ^ T.card := Nat.le_of_mul_le_mul_right h1 hpos
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  have hTk' : T.card = k := le_antisymm hTk hkT
  -- every fiber has exactly one support point
  have hfib : ∀ z, fourier (fun y => φ (glue Tᶜ z y)) T = fourier φ T := fourier_glue_top hTmax
  have hsurj : ∀ z : ι → ℤˣ, ∃ x ∈ (univ.filter fun x => φ x ≠ 0), ∀ i ∉ T, x i = z i := by
    intro z
    have hz : fourier (fun y => φ (glue Tᶜ z y)) T ≠ 0 := by
      rw [hfib z]
      exact hT
    obtain ⟨y, hy⟩ := exists_ne_zero_of_fourier_ne_zero hz
    exact ⟨glue Tᶜ z y, by simpa using hy, fun i hi => by simp [glue, hi]⟩
  have huniq : ∀ x x', φ x ≠ 0 → φ x' ≠ 0 → (∀ i ∉ T, x i = x' i) → x = x' := by
    intro x x' hx hx' h
    exact eq_of_fiber hsurj (by rw [hTk', hmin]) (by simpa using hx) (by simpa using hx') h
  -- the value on the support
  have hval : ∀ x, φ x ≠ 0 → φ x = fourier φ T * 2 ^ k * chi T x := by
    intro x hx
    have h1 := fourier_fiber huniq hx (subset_refl T)
    rw [hfib x, hTk'] at h1
    rw [h1, div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero), mul_assoc, chi_mul_self, mul_one]
  -- the pivot values as functions of the fiber
  choose p hp_mem hp_eq using hsurj
  have hp : ∀ z, φ (p z) ≠ 0 := fun z => (Finset.mem_filter.mp (hp_mem z)).2
  have hcoef : ∀ z, ∀ j ∈ T, sgn (p z j) = (fourier φ T)⁻¹ *
      ∑ S ∈ univ.filter (fun S => S \ Tᶜ = T.erase j), fourier φ S * chi (S ∩ Tᶜ) z := by
    intro z j hj
    have h1 := fourier_fiber huniq (hp z) (Finset.erase_subset j T)
    rw [fourier_comp_glue] at h1
    have h2 : ∀ S, chi (S ∩ Tᶜ) (p z) = chi (S ∩ Tᶜ) z := fun S =>
      Finset.prod_congr rfl fun i hi => by
        rw [hp_eq z i (Finset.mem_compl.mp (Finset.mem_inter.mp hi).2)]
    simp_rw [h2] at h1
    rw [h1, hval (p z) (hp z), chi_eq_mul_erase hj (p z), hTk']
    have hchi := chi_mul_self (T.erase j) (p z)
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    calc sgn (p z j) = (fourier φ T)⁻¹ * fourier φ T * (2 ^ k / 2 ^ k) * sgn (p z j) *
          (chi (T.erase j) (p z) * chi (T.erase j) (p z)) := by
          rw [inv_mul_cancel₀ hT, div_self h2k, hchi]
          ring
      _ = _ := by ring
  have hdeg : ∀ j ∈ T, DegLE (fun z => sgn (p z j)) 1 := by
    intro j hj
    refine DegLE.congr ?_ (fun z => (hcoef z j hj).symm)
    refine DegLE.const_mul (DegLE.sum fun S hS => ?_) _
    by_cases hS0 : fourier φ S = 0
    · exact (degLE_zero_fun _).congr fun x => by rw [hS0, zero_mul]
    · have hSk : S.card ≤ k := by
        by_contra h
        exact hS0 (hk S (not_le.mp h))
      have hS' : S ∩ T = T.erase j := by
        have := (Finset.mem_filter.mp hS).2
        rwa [sdiff_compl_eq_inter] at this
      have hcard : (S ∩ Tᶜ).card ≤ 1 := by
        have h1 := Finset.card_inter_add_card_sdiff S T
        have h2 : S ∩ Tᶜ = S \ T := by
          ext i
          simp
        rw [hS', Finset.card_erase_of_mem hj, hTk'] at h1
        rw [h2]
        omega
      exact ((degLE_chi _).mono hcard).const_mul _
  -- each pivot is pinned or tied to a coordinate outside `T`
  have hcases : ∀ j ∈ T, ∃ t s, (t ∈ T ∧ ∀ z, p z j = s) ∨ (t ∉ T ∧ ∀ z, p z j = s * z t) := by
    intro j hj
    rcases degLE_one_units (hdeg j hj) with ⟨s, hs⟩ | ⟨m, s, hs⟩
    · exact ⟨j, s, Or.inl ⟨hj, hs⟩⟩
    · refine ⟨m, s, Or.inr ⟨fun hm => ?_, hs⟩⟩
      have hpe : p (fun _ => 1) = p (Function.update (fun _ => 1) m (-1)) := by
        refine huniq _ _ (hp _) (hp _) fun i hi => ?_
        rw [hp_eq _ i hi, hp_eq _ i hi]
        have him : i ≠ m := fun h => hi (h ▸ hm)
        simp [Function.update_of_ne him]
      have h1 := hs (fun _ => 1)
      have h2 := hs (Function.update (fun _ => 1) m (-1))
      rw [hpe, h2, Function.update_self] at h1
      exact units_ne_neg_self 1 (mul_left_cancel h1).symm
  choose! tgt sg htgt using hcases
  have hsupp : ∀ x, φ x ≠ 0 ↔ ∀ j ∈ T, x j = if tgt j ∈ T then sg j else sg j * x (tgt j) := by
    intro x
    have key : ∀ j ∈ T, p x j = if tgt j ∈ T then sg j else sg j * x (tgt j) := by
      intro j hj
      rcases htgt j hj with ⟨ht, hs⟩ | ⟨ht, hs⟩
      · rw [if_pos ht, hs]
      · rw [if_neg ht, hs]
    constructor
    · intro hx j hj
      rw [← key j hj, huniq _ _ (hp x) hx (hp_eq x)]
    · intro h
      have hpx : p x = x := funext fun i => by
        by_cases hi : i ∈ T
        · rw [key i hi, h i hi]
        · exact hp_eq x i hi
      rw [← hpx]
      exact hp x
  obtain ⟨P, c, Bs, ε, rep, C, hC, hB, hrep, hcount, hφ⟩ :=
    blockFlat_of_pivots T tgt sg (fourier φ T * 2 ^ k)
      (mul_ne_zero hT (pow_ne_zero _ two_ne_zero)) hsupp hval
  exact ⟨P, c, Bs, ε, rep, C, hC, hB, hrep, hcount.trans hTk', hφ⟩

/-- With antipodal symmetry of the support there are no pinned coordinates. -/
theorem minSupport_structure_of_parity [Nonempty ι] {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hk : DegLE φ k)
    (hmin : 2 ^ k * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι)
    (hpar : ∀ x, φ (fun j => -x j) ≠ 0 ↔ φ x ≠ 0) :
    ∃ (c : ι → ℤˣ) (Bs : Finset (Finset ι)) (ε : ι → ℤˣ) (rep : Finset ι → ι)
      (C : ℝ), C ≠ 0 ∧ IsBlockSystem ∅ Bs ∧ (∀ B ∈ Bs, rep B ∈ B) ∧
      ∑ B ∈ Bs, (B.card - 1) = k ∧
      ∀ x, φ x = if InBlockFlat ∅ c Bs ε x then
        C * ∏ B ∈ Bs, sgn (ε (rep B) * x (rep B)) ^ (B.card - 1) else 0 := by
  obtain ⟨P, c, Bs, ε, rep, C, hC, hB, hrep, hcount, hφ⟩ := minSupport_structure hk hmin
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_minSupport hmin
  have hflat : ∀ x, φ x ≠ 0 → InBlockFlat P c Bs ε x := by
    intro x hx
    by_contra h
    rw [hφ x, if_neg h] at hx
    exact hx rfl
  have hP : P = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have h1 := (hflat x₀ hx₀).1 j hj
    have h2 := (hflat _ ((hpar x₀).mpr hx₀)).1 j hj
    exact units_ne_neg_self (x₀ j) (h1.trans h2.symm)
  subst hP
  exact ⟨c, Bs, ε, rep, C, hC, hB, hrep, by simpa using hcount, hφ⟩

end MaximalRelevantVariables
end MRV_File_MinSupport

-- === FILE: SupportGap.lean ===
section MRV_File_SupportGap




open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
# The real support gap and cube sections

A nonzero real polynomial of degree at most `s` has support density `2^{-s}` or at least
`(5/4) 2^{-s}` (Part III, page 31 and Part IV, page 39 of the paper): fix a top mask `T`; when
fewer than a quarter of the fibers over the coordinates outside `T` carry two or more support
points, the normalized next-to-top coefficients are affine signs, and the model
`φ₀ = φ̂(T) ∏_{j ∈ T} (x_j + L_j)` agrees with `φ` by the minimum-support bound applied to
`φ - φ₀`. Odlyzko's bound: a linear system of rank `a` has at most `2^{m-a}` sign solutions.
-/

namespace SupportGap

/-! ### Fibers over the coordinates outside a mask -/

/-- The points that agree with `z` outside `T`. -/
def fib (T : Finset ι) (z : ι → ℤˣ) : Finset (ι → ℤˣ) :=
  Fintype.piFinset fun i => if i ∈ T then univ else {z i}

lemma mem_fib {T : Finset ι} {z x : ι → ℤˣ} : x ∈ fib T z ↔ ∀ i, i ∉ T → x i = z i := by
  simp only [fib, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ T
  · simp only [hi, ite_true, Finset.mem_univ, not_true_eq_false, false_implies]
  · simp only [hi, ite_false, Finset.mem_singleton, not_false_eq_true, true_implies]

lemma mem_fib_comm {T : Finset ι} {z x : ι → ℤˣ} : x ∈ fib T z ↔ z ∈ fib T x := by
  simp only [mem_fib]
  exact forall_congr' fun i => imp_congr_right fun _ => eq_comm

lemma fib_eq_of_mem {T : Finset ι} {z x : ι → ℤˣ} (h : x ∈ fib T z) : fib T x = fib T z := by
  ext y
  simp only [mem_fib] at h ⊢
  exact forall_congr' fun i => imp_congr_right fun hi => by rw [h i hi]

lemma card_fib (T : Finset ι) (z : ι → ℤˣ) : (fib T z).card = 2 ^ T.card := by
  rw [fib, Fintype.card_piFinset]
  have h : ∀ i, (if i ∈ T then (univ : Finset ℤˣ) else {z i}).card =
      if i ∈ T then 2 else 1 := by
    intro i
    split_ifs
    · rw [Finset.card_univ, Fintype.card_units_int]
    · rw [Finset.card_singleton]
  simp_rw [h]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Double counting over fibers: every point lies in `2^{|T|}` fibers. -/
lemma sum_sum_fib {M : Type*} [AddCommMonoid M] (T : Finset ι) (F : (ι → ℤˣ) → M) :
    ∑ z, ∑ x ∈ fib T z, F x = 2 ^ T.card • ∑ x, F x := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun x => fib T x)
    (fun z x => by simp only [Finset.mem_univ, true_and, and_true]; exact mem_fib_comm)]
  simp only [Finset.sum_const, card_fib, Finset.smul_sum]

/-- Counting version of `sum_sum_fib`. -/
lemma sum_card_fib (T : Finset ι) (p : (ι → ℤˣ) → Prop) [DecidablePred p] :
    ∑ z, ((fib T z).filter p).card = 2 ^ T.card * (univ.filter p).card := by
  have h := sum_sum_fib T (fun x => if p x then 1 else 0)
  simp only [← Finset.card_filter, smul_eq_mul] at h
  exact h

/-- A set meeting every fiber over the coordinates outside `T` at most once has at most
`2^{n-|T|}` points. -/
lemma card_mul_le_of_fib {T : Finset ι} {s : Finset (ι → ℤˣ)}
    (h : ∀ x ∈ s, ∀ y ∈ s, (∀ i, i ∉ T → x i = y i) → x = y) :
    s.card * 2 ^ T.card ≤ 2 ^ Fintype.card ι := by
  have hfib : ∀ z, ((fib T z).filter (· ∈ s)).card ≤ 1 := by
    intro z
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [mem_filter] at hx hy
    exact h x hx.2 y hy.2 fun i hi => (mem_fib.mp hx.1 i hi).trans (mem_fib.mp hy.1 i hi).symm
  have hsum := sum_card_fib T (· ∈ s)
  rw [Finset.filter_univ_mem] at hsum
  calc s.card * 2 ^ T.card = ∑ z, ((fib T z).filter (· ∈ s)).card := by rw [hsum, mul_comm]
    _ ≤ ∑ _z : ι → ℤˣ, 1 := Finset.sum_le_sum fun z _ => hfib z
    _ = 2 ^ Fintype.card ι := by simp

lemma flip_mem_fib {T : Finset ι} {z x : ι → ℤˣ} {i : ι} (hi : i ∈ T)
    (hx : x ∈ fib T z) : flip i x ∈ fib T z := by
  rw [mem_fib] at hx ⊢
  intro k hk
  have hki : k ≠ i := fun h => hk (h ▸ hi)
  rw [flip, Function.update_of_ne hki]
  exact hx k hk

lemma chi_of_mem_fib {T : Finset ι} {z x : ι → ℤˣ} (h : x ∈ fib T z) (S : Finset ι) :
    chi S x = chi (S ∩ T) x * chi (S \ T) z := by
  rw [chi, chi, chi, ← Finset.prod_inter_mul_prod_sdiff S T]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [mem_fib.mp h i (Finset.mem_sdiff.mp hi).2]

lemma sum_fib_chi {T V : Finset ι} (hV : V ⊆ T) (z : ι → ℤˣ) :
    ∑ x ∈ fib T z, chi V x = if V = ∅ then 2 ^ T.card else 0 := by
  split_ifs with h
  · subst h
    simp [card_fib]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hmem : ∀ x ∈ fib T z, flip i x ∈ fib T z := fun x hx => flip_mem_fib (hV hi) hx
    have h1 : ∑ x ∈ fib T z, chi V (flip i x) = ∑ x ∈ fib T z, chi V x :=
      Finset.sum_nbij' (flip i) (flip i) hmem hmem (fun x _ => flip_flip i x)
        (fun x _ => flip_flip i x) (fun x _ => rfl)
    simp only [chi_flip_of_mem hi, Finset.sum_neg_distrib] at h1
    linarith

/-- Fiber sums of a function against a character supported on `T`. -/
lemma sum_fib_chi_mul {T U : Finset ι} (hU : U ⊆ T) (φ : (ι → ℤˣ) → ℝ) (z : ι → ℤˣ) :
    ∑ x ∈ fib T z, chi U x * φ x =
      2 ^ T.card * ∑ S, if S ∩ T = U then fourier φ S * chi (S \ T) z else 0 := by
  have h1 : ∀ x ∈ fib T z, chi U x * φ x =
      ∑ S, fourier φ S * chi (S \ T) z * chi (symmDiff U (S ∩ T)) x := by
    intro x hx
    rw [fourier_expansion φ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_of_mem_fib hx S, ← chi_mul]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, sum_fib_chi (symmDiff_le_sup.trans (Finset.union_subset hU
    Finset.inter_subset_right))]
  simp only [Finset.symmDiff_eq_empty]
  by_cases h : S ∩ T = U
  · simp only [h, ite_true]
    ring
  · simp only [Ne.symm h, h, ite_false]
    ring

/-! ### Elementary facts -/

lemma eq_one_or_eq_neg_one_of_sq {y : ℝ} (h : y ^ 2 = 1) : y = 1 ∨ y = -1 := by
  have : (y - 1) * (y + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

lemma sgn_eq_of_add_ne_zero {u : ℤˣ} {l : ℝ} (hl : l ^ 2 = 1) (h : sgn u + l ≠ 0) :
    sgn u = l := by
  rcases eq_one_or_eq_neg_one_of_sq hl with rfl | rfl <;>
    rcases sgn_eq_one_or u with hu | hu <;> rw [hu] at h ⊢ <;> norm_num at h

/-- An affine function equal to `±1` off fewer than a quarter of the points is `±1` everywhere. -/
lemma sq_eq_one_of_degLE_one {L : (ι → ℤˣ) → ℝ} (hL : DegLE L 1)
    (hcard : 4 * (univ.filter fun x => L x ^ 2 ≠ 1).card < 2 ^ Fintype.card ι)
    (x : ι → ℤˣ) : L x ^ 2 = 1 := by
  by_contra hx
  have hdeg : DegLE (fun y => L y * L y + -1) 2 :=
    ((hL.mul hL).mono (by norm_num)).add (degLE_const _ _)
  have hx' : L x * L x + -1 ≠ 0 := fun h => hx (by linear_combination h)
  have h1 := card_support_ge hdeg hx'
  have heq : (univ.filter fun y => L y * L y + -1 ≠ 0) = univ.filter fun y => L y ^ 2 ≠ 1 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h h' => h (by linear_combination h')
    · exact fun h h' => h (by linear_combination h')
  rw [heq, show (2 : ℕ) ^ 2 = 4 by norm_num] at h1
  omega

/-- A product of `|s|` functions of degree at most one has degree at most `|s|`. -/
lemma degLE_prod_card {α : Type*} [DecidableEq α] (s : Finset α) {f : α → (ι → ℤˣ) → ℝ}
    (h : ∀ j ∈ s, DegLE (f j) 1) : DegLE (fun x => ∏ j ∈ s, f j x) s.card := by
  induction s using Finset.induction_on with
  | empty => exact (degLE_const 1 0).congr fun x => by simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    have h1 := (h a (Finset.mem_insert_self a s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (h1.congr fun x => ?_).mono (by omega)
    rw [Finset.prod_insert ha]

/-! ### Fibers over a maximal mask -/

section MaxMask

variable {φ : (ι → ℤˣ) → ℝ} {T : Finset ι}

lemma degLE_of_max (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) : DegLE φ T.card :=
  fun S hS => by
    by_contra h
    exact absurd (hmax S h) (not_le.mpr hS)

/-- On every fiber the top coefficient is `2^{|T|} φ̂(T)`. -/
lemma sum_fib_chi_top (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) (z : ι → ℤˣ) :
    ∑ x ∈ fib T z, chi T x * φ x = 2 ^ T.card * fourier φ T := by
  rw [sum_fib_chi_mul subset_rfl, Finset.sum_eq_single T]
  · simp
  · intro S _ hST
    by_cases h : S ∩ T = T
    · have hsub : T ⊆ S := h ▸ Finset.inter_subset_left
      have h0 : fourier φ S = 0 := by
        by_contra hne
        exact hST (Finset.eq_of_subset_of_card_le hsub (hmax S hne)).symm
      simp [h0]
    · simp [h]
  · simp

/-- Every fiber contains a support point. -/
lemma exists_mem_fib_ne_zero (hT : fourier φ T ≠ 0)
    (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) (z : ι → ℤˣ) :
    ∃ x ∈ fib T z, φ x ≠ 0 := by
  by_contra hc
  push Not at hc
  have h := sum_fib_chi_top hmax z
  rw [Finset.sum_eq_zero fun x hx => by rw [hc x hx, mul_zero]] at h
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hT h.symm

/-- The coefficients one level below the top are affine in the fiber. -/
lemma degLE_sum_fib_erase (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) {j : ι}
    (hj : j ∈ T) : DegLE (fun z => ∑ x ∈ fib T z, chi (T.erase j) x * φ x) 1 := by
  refine DegLE.congr ?_ (fun z => (sum_fib_chi_mul (Finset.erase_subset j T) φ z).symm)
  refine DegLE.const_mul (DegLE.sum fun S _ => ?_) _
  by_cases h : S ∩ T = T.erase j
  · by_cases h0 : fourier φ S = 0
    · exact (degLE_zero_fun 1).congr fun z => by simp [h0]
    · have hcard : (S \ T).card ≤ 1 := by
        have h1 := Finset.card_sdiff_add_card_inter S T
        have h2 := hmax S h0
        have h3 : 1 ≤ T.card := Finset.card_pos.mpr ⟨j, hj⟩
        rw [h, Finset.card_erase_of_mem hj] at h1
        omega
      exact (((degLE_chi (S \ T)).mono hcard).const_mul (fourier φ S)).congr fun z => by
        simp [h]
  · exact (degLE_zero_fun 1).congr fun z => by simp [h]

/-- The normalized coefficient `L_j(z) = (2^{|T|} φ̂(T))⁻¹ ∑_{x ∈ fiber z} χ_{T∖j}(x) φ(x)`. -/
noncomputable def fibLin (φ : (ι → ℤˣ) → ℝ) (T : Finset ι) (j : ι) (z : ι → ℤˣ) : ℝ :=
  (2 ^ T.card * fourier φ T)⁻¹ * ∑ x ∈ fib T z, chi (T.erase j) x * φ x

/-- The model `φ₀ = φ̂(T) ∏_{j ∈ T} (x_j + L_j)`. -/
noncomputable def fibModel (φ : (ι → ℤˣ) → ℝ) (T : Finset ι) (x : ι → ℤˣ) : ℝ :=
  fourier φ T * ∏ j ∈ T, (sgn (x j) + fibLin φ T j x)

lemma fibLin_of_mem {z x : ι → ℤˣ} (h : x ∈ fib T z) (j : ι) :
    fibLin φ T j x = fibLin φ T j z := by
  rw [fibLin, fibLin, fib_eq_of_mem h]

lemma degLE_fibLin (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) {j : ι} (hj : j ∈ T) :
    DegLE (fibLin φ T j) 1 :=
  (degLE_sum_fib_erase hmax hj).const_mul _

lemma degLE_fibModel (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) :
    DegLE (fibModel φ T) T.card := by
  refine (degLE_prod_card T fun j hj => ?_).const_mul (fourier φ T)
  have h1 : DegLE (chi {j}) 1 := by simpa using degLE_chi ({j} : Finset ι)
  exact (h1.add (degLE_fibLin hmax hj)).congr fun x => by rw [chi_singleton]

/-- A fiber on which `φ` vanishes off one point `v`. -/
lemma sum_fib_single {z v : ι → ℤˣ} (hv : v ∈ fib T z)
    (h0 : ∀ x ∈ fib T z, x ≠ v → φ x = 0) (g : (ι → ℤˣ) → ℝ → ℝ) (hg : ∀ x, g x 0 = 0) :
    ∑ x ∈ fib T z, g x (φ x) = g v (φ v) := by
  refine Finset.sum_eq_single v (fun x hx hxv => ?_) (fun h => absurd hv h)
  rw [h0 x hx hxv, hg]

lemma fibLin_of_single (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) (hT : fourier φ T ≠ 0)
    {z v : ι → ℤˣ} (hv : v ∈ fib T z) (h0 : ∀ x ∈ fib T z, x ≠ v → φ x = 0)
    {j : ι} (hj : j ∈ T) : fibLin φ T j z = sgn (v j) := by
  have ha := sum_fib_chi_top hmax z
  rw [sum_fib_single hv h0 (fun x q => chi T x * q) (fun x => mul_zero _)] at ha
  have hb := sum_fib_single hv h0 (fun x q => chi (T.erase j) x * q) (fun x => mul_zero _)
  rw [fibLin, hb, ← ha, chi_eq_mul_erase hj v]
  have hne : sgn (v j) * chi (T.erase j) v * φ v ≠ 0 := by
    rw [← chi_eq_mul_erase hj v, ha]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hT
  rw [inv_mul_eq_iff_eq_mul₀ hne]
  linear_combination (-(chi (T.erase j) v * φ v)) * sgn_mul_self (v j)

/-- On a fiber where `φ` vanishes off one point, `φ₀ = φ`. -/
lemma fibModel_of_single (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card)
    (hT : fourier φ T ≠ 0) {z v : ι → ℤˣ} (hv : v ∈ fib T z)
    (h0 : ∀ x ∈ fib T z, x ≠ v → φ x = 0) {x : ι → ℤˣ} (hx : x ∈ fib T z) :
    fibModel φ T x = φ x := by
  have hL : ∀ j ∈ T, fibLin φ T j x = sgn (v j) := fun j hj => by
    rw [fibLin_of_mem hx, fibLin_of_single hmax hT hv h0 hj]
  rw [fibModel, Finset.prod_congr rfl fun j hj => by rw [hL j hj]]
  by_cases hxv : x = v
  · subst hxv
    have ha := sum_fib_chi_top hmax z
    rw [sum_fib_single hv h0 (fun x q => chi T x * q) (fun x => mul_zero _)] at ha
    have hp : ∏ j ∈ T, (sgn (x j) + sgn (x j)) = 2 ^ T.card * chi T x := by
      rw [chi, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by ring
    rw [hp, ← mul_assoc, mul_comm (fourier φ T), ← ha]
    linear_combination (φ x) * chi_mul_self T x
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ v i := by
      by_contra hc
      push Not at hc
      exact hxv (funext hc)
    have hiT : i ∈ T := by
      by_contra hiT
      exact hi ((mem_fib.mp hx i hiT).trans (mem_fib.mp hv i hiT).symm)
    rw [Finset.prod_eq_zero hiT (by rw [sgn_eq_neg_of_ne hi]; ring), mul_zero,
      h0 x hx hxv]

/-- If every `L_j` is a sign on the fiber of `z`, then `φ₀` has at most one support point there. -/
lemma eq_of_fibModel_ne_zero {z x y : ι → ℤˣ} (hL : ∀ j ∈ T, fibLin φ T j z ^ 2 = 1)
    (hx : x ∈ fib T z) (hy : y ∈ fib T z) (hx0 : fibModel φ T x ≠ 0)
    (hy0 : fibModel φ T y ≠ 0) : x = y := by
  have key : ∀ w ∈ fib T z, fibModel φ T w ≠ 0 → ∀ j ∈ T, sgn (w j) = fibLin φ T j z := by
    intro w hw hw0 j hj
    have hprod := right_ne_zero_of_mul hw0
    rw [Finset.prod_ne_zero_iff] at hprod
    have := hprod j hj
    rw [fibLin_of_mem hw] at this
    exact sgn_eq_of_add_ne_zero (hL j hj) this
  funext i
  by_cases hi : i ∈ T
  · exact sgn_injective ((key x hx hx0 i hi).trans (key y hy hy0 i hi).symm)
  · exact (mem_fib.mp hx i hi).trans (mem_fib.mp hy i hi).symm

/-- A fiber with exactly one support point. -/
lemma exists_single_of_card_eq_one {z : ι → ℤˣ}
    (h : ((fib T z).filter fun x => φ x ≠ 0).card = 1) :
    ∃ v ∈ fib T z, ∀ x ∈ fib T z, x ≠ v → φ x = 0 := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
  have hvmem : v ∈ (fib T z).filter fun x => φ x ≠ 0 := by
    rw [hv]
    exact Finset.mem_singleton_self v
  refine ⟨v, (Finset.mem_filter.mp hvmem).1, fun x hx hxv => ?_⟩
  by_contra hx0
  have : x ∈ (fib T z).filter fun x => φ x ≠ 0 := Finset.mem_filter.mpr ⟨hx, hx0⟩
  rw [hv, Finset.mem_singleton] at this
  exact hxv this

/-- The support gap when `T` is a nonzero mask of maximal size. Fibers with a single support
point are good; the bad fibers number `B`, and `φ - φ₀` is supported on the bad fibers. -/
theorem gap_of_max (hT : fourier φ T ≠ 0) (hmax : ∀ S, fourier φ S ≠ 0 → S.card ≤ T.card) :
    2 ^ T.card * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι ∨
      5 * 2 ^ Fintype.card ι ≤ 4 * (2 ^ T.card * (univ.filter fun x => φ x ≠ 0).card) := by
  set N := (univ.filter fun x => φ x ≠ 0).card with hN
  set c : (ι → ℤˣ) → ℕ := fun z => ((fib T z).filter fun x => φ x ≠ 0).card with hc
  have hsumc : ∑ z, c z = 2 ^ T.card * N := sum_card_fib T _
  have hc1 : ∀ z, 1 ≤ c z := by
    intro z
    obtain ⟨x, hx, hx0⟩ := exists_mem_fib_ne_zero hT hmax z
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hx0⟩⟩
  have hcube : ∑ _z : ι → ℤˣ, (1 : ℕ) = 2 ^ Fintype.card ι := by simp
  set B := univ.filter fun z => c z ≠ 1 with hB
  have hBsum : 2 ^ Fintype.card ι + B.card ≤ 2 ^ T.card * N := by
    rw [← hsumc, ← hcube, hB, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have := hc1 z
    split_ifs <;> omega
  by_cases hlt : 5 * 2 ^ Fintype.card ι ≤ 4 * (2 ^ T.card * N)
  · exact Or.inr hlt
  left
  push Not at hlt
  have hB4 : 4 * B.card < 2 ^ Fintype.card ι := by omega
  have hsingle : ∀ z, z ∉ B → ∃ v ∈ fib T z, ∀ x ∈ fib T z, x ≠ v → φ x = 0 := by
    intro z hz
    refine exists_single_of_card_eq_one ?_
    simpa [hB] using hz
  have hL : ∀ j ∈ T, ∀ z, fibLin φ T j z ^ 2 = 1 := by
    intro j hj
    refine sq_eq_one_of_degLE_one (degLE_fibLin hmax hj) (lt_of_le_of_lt ?_ hB4)
    refine Nat.mul_le_mul_left _ (Finset.card_le_card fun z hz => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    by_contra hzB
    obtain ⟨v, hv, h0⟩ := hsingle z hzB
    exact hz (by rw [fibLin_of_single hmax hT hv h0 hj, sgn_sq])
  have hD : ∀ x, φ x = fibModel φ T x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀⟩ := hcon
    have hDdeg : DegLE (fun x => φ x + (-1) * fibModel φ T x) T.card :=
      (degLE_of_max hmax).add ((degLE_fibModel hmax).const_mul (-1))
    have hx₀' : φ x₀ + (-1) * fibModel φ T x₀ ≠ 0 := fun h => hx₀ (by linarith)
    have hsupp := card_support_ge hDdeg hx₀'
    set M := (univ.filter fun x => φ x + (-1) * fibModel φ T x ≠ 0).card with hM
    set d : (ι → ℤˣ) → ℕ :=
      fun z => ((fib T z).filter fun x => φ x + (-1) * fibModel φ T x ≠ 0).card with hd
    have hsumd : ∑ z, d z = 2 ^ T.card * M := sum_card_fib T _
    have hdz : ∀ z, d z + 1 ≤ c z + 2 * (if c z ≠ 1 then 1 else 0) := by
      intro z
      by_cases hz : c z = 1
      · obtain ⟨v, hv, h0⟩ := exists_single_of_card_eq_one hz
        have hdz0 : d z = 0 := by
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx => ?_)
          rw [fibModel_of_single hmax hT hv h0 hx]
          simp
        rw [hdz0, hz]
        simp
      · have hsub : ((fib T z).filter fun x => φ x + (-1) * fibModel φ T x ≠ 0) ⊆
            ((fib T z).filter fun x => φ x ≠ 0) ∪
              ((fib T z).filter fun x => fibModel φ T x ≠ 0) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
          by_cases h1 : φ x = 0
          · right
            refine ⟨hx.1, fun h2 => hx.2 ?_⟩
            rw [h1, h2]
            ring
          · left
            exact ⟨hx.1, h1⟩
        have hle1 : ((fib T z).filter fun x => fibModel φ T x ≠ 0).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          simp only [Finset.mem_filter] at hx hy
          exact eq_of_fibModel_ne_zero (fun j hj => hL j hj z) hx.1 hy.1 hx.2 hy.2
        have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [if_pos hz]
        simp only [hd, hc] at h2 ⊢
        omega
    have h2 := Finset.sum_le_sum fun z (_ : z ∈ (univ : Finset (ι → ℤˣ))) => hdz z
    have e1 : ∑ z, (d z + 1) = 2 ^ T.card * M + 2 ^ Fintype.card ι := by
      rw [Finset.sum_add_distrib, hsumd, hcube]
    have e2 : ∑ z, (c z + 2 * (if c z ≠ 1 then 1 else 0)) = 2 ^ T.card * N + 2 * B.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, hsumc]
    rw [e1, e2] at h2
    linarith
  have hc_le : ∀ z, c z ≤ 1 := by
    intro z
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    exact eq_of_fibModel_ne_zero (fun j hj => hL j hj z) hx.1 hy.1 (by rw [← hD]; exact hx.2)
      (by rw [← hD]; exact hy.2)
  rw [← hsumc, ← hcube]
  exact Finset.sum_congr rfl fun z _ => le_antisymm (hc_le z) (hc1 z)

end MaxMask

end SupportGap

open SupportGap

/-- **Real support gap.** A nonzero real polynomial of degree at most `s` has support density
exactly `2^{-s}` or at least `(5/4) 2^{-s}`. -/
theorem support_gap {φ : (ι → ℤˣ) → ℝ} {s : ℕ} (hs : DegLE φ s) {x₀ : ι → ℤˣ} (hx₀ : φ x₀ ≠ 0) :
    2 ^ s * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι ∨
      5 * 2 ^ Fintype.card ι ≤ 4 * (2 ^ s * (univ.filter fun x => φ x ≠ 0).card) := by
  obtain ⟨S₀, hS₀⟩ := exists_fourier_ne_zero hx₀
  have hne : (univ.filter fun S : Finset ι => fourier φ S ≠ 0).Nonempty := ⟨S₀, by simp [hS₀]⟩
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hTmax
  have hTs : T.card ≤ s := by
    by_contra h
    exact hT (hs T (not_le.mp h))
  rcases Nat.lt_or_ge T.card s with hlt | hge
  · right
    have h1 := card_support_ge (degLE_of_max hTmax) hx₀
    have h2 : 2 * 2 ^ T.card ≤ 2 ^ s := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) hlt
    have h3 := Nat.mul_le_mul_right (univ.filter fun x => φ x ≠ 0).card h2
    rw [mul_assoc] at h3
    omega
  · rw [← le_antisymm hTs hge]
    exact gap_of_max hT hTmax

/-- **Cube sections** (Odlyzko): a linear system of rank `a` on `m` signs has at most `2^{m-a}`
sign solutions. Here the system is `∑ⱼ xⱼ • v j = w` with `v : ι → κ → ℝ`, and the rank is the
dimension of the span of the `v j`. -/
theorem card_cube_section_le {κ : Type*} [Fintype κ] (v : ι → κ → ℝ) (w : κ → ℝ) :
    (univ.filter fun x : ι → ℤˣ => ∑ j, ((x j : ℤ) : ℝ) • v j = w).card *
        2 ^ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ 2 ^ Fintype.card ι := by
  obtain ⟨κ', a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ v
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  have hIcard : (univ.image a).card = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
    rw [← hspan, finrank_span_eq_card hli, Finset.card_image_of_injective _ ha, Finset.card_univ]
  rw [← hIcard]
  refine card_mul_le_of_fib fun x hx y hy hxy => ?_
  simp only [mem_filter, mem_univ, true_and] at hx hy
  have h1 : ∑ j, (((x j : ℤ) : ℝ) - ((y j : ℤ) : ℝ)) • v j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hx, hy, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ (univ.image a))
    (fun j _ hj => by rw [hxy j hj, sub_self, zero_smul]),
    Finset.sum_image (fun k _ k' _ h => ha h)] at h1
  have h2 := Fintype.linearIndependent_iff.mp hli _ h1
  funext i
  by_cases hi : i ∈ univ.image a
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
    exact Units.ext (Int.cast_injective (sub_eq_zero.mp (h2 k)))
  · exact hxy i hi

end MaximalRelevantVariables
end MRV_File_SupportGap

-- === FILE: EnergyGap.lean ===
section MRV_File_EnergyGap




/-!
# The integer-energy gap

Part II, page 11: a nonzero integer-valued function `Q` of degree at most `r` has
`2^r 𝔼 Q² = 1` or `2^r 𝔼 Q² ≥ 3/2`. Fix a nonzero mask `T` of maximal size and split the cube
into the fibers over the coordinates outside `T`. Every fiber has the same nonzero top
coefficient `a`, and its energy is an integer congruent to `a` modulo two. When fewer than a
quarter of the fibers have energy different from one, the coefficients one level below the top
are affine signs, and comparing `Q` with the model `Q₀ = 2^{-|T|} a ∏_{j ∈ T} (x_j + L_j)` through
the minimum-support bound gives the gap.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fibers over the coordinates outside a mask -/

/-- The points that agree with `z` outside `T`. -/
def maskFiber (T : Finset ι) (z : ι → ℤˣ) : Finset (ι → ℤˣ) :=
  Fintype.piFinset fun i => if i ∈ T then univ else {z i}

lemma mem_maskFiber {T : Finset ι} {z x : ι → ℤˣ} : x ∈ maskFiber T z ↔ ∀ i, i ∉ T → x i = z i := by
  simp only [maskFiber, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ T
  · simp only [hi, ite_true, Finset.mem_univ, not_true_eq_false, false_implies]
  · simp only [hi, ite_false, Finset.mem_singleton, not_false_eq_true, true_implies]

lemma mem_maskFiber_comm {T : Finset ι} {z x : ι → ℤˣ} : x ∈ maskFiber T z ↔ z ∈ maskFiber T x := by
  simp only [mem_maskFiber]
  exact forall_congr' fun i => imp_congr_right fun _ => eq_comm

lemma maskFiber_eq_of_mem {T : Finset ι} {z x : ι → ℤˣ} (h : x ∈ maskFiber T z) :
    maskFiber T x = maskFiber T z := by
  ext y
  simp only [mem_maskFiber] at h ⊢
  exact forall_congr' fun i => imp_congr_right fun hi => by rw [h i hi]

lemma card_maskFiber (T : Finset ι) (z : ι → ℤˣ) : (maskFiber T z).card = 2 ^ T.card := by
  rw [maskFiber, Fintype.card_piFinset]
  have h : ∀ i, (if i ∈ T then (univ : Finset ℤˣ) else {z i}).card =
      if i ∈ T then 2 else 1 := by
    intro i
    split_ifs
    · rw [Finset.card_univ, Fintype.card_units_int]
    · rw [Finset.card_singleton]
  simp_rw [h]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Double counting over fibers. -/
lemma sum_sum_maskFiber (T : Finset ι) (F : (ι → ℤˣ) → ℝ) :
    ∑ z, ∑ x ∈ maskFiber T z, F x = 2 ^ T.card * ∑ x, F x := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun x => maskFiber T x)
    (fun z x => by simp only [Finset.mem_univ, true_and, and_true]; exact mem_maskFiber_comm)]
  simp only [Finset.sum_const, card_maskFiber, nsmul_eq_mul, Finset.mul_sum]
  push_cast
  rfl

lemma flip_mem_maskFiber {T : Finset ι} {z x : ι → ℤˣ} {i : ι} (hi : i ∈ T)
    (hx : x ∈ maskFiber T z) : flip i x ∈ maskFiber T z := by
  rw [mem_maskFiber] at hx ⊢
  intro k hk
  have hki : k ≠ i := fun h => hk (h ▸ hi)
  rw [flip, Function.update_of_ne hki]
  exact hx k hk

lemma chi_of_mem_maskFiber {T : Finset ι} {z x : ι → ℤˣ} (h : x ∈ maskFiber T z) (S : Finset ι) :
    chi S x = chi (S ∩ T) x * chi (S \ T) z := by
  rw [chi, chi, chi, ← Finset.prod_inter_mul_prod_sdiff S T]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [mem_maskFiber.mp h i (Finset.mem_sdiff.mp hi).2]

lemma sum_maskFiber_chi {T V : Finset ι} (hV : V ⊆ T) (z : ι → ℤˣ) :
    ∑ x ∈ maskFiber T z, chi V x = if V = ∅ then 2 ^ T.card else 0 := by
  split_ifs with h
  · subst h
    simp [card_maskFiber]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hmem : ∀ x ∈ maskFiber T z, flip i x ∈ maskFiber T z := fun x hx =>
      flip_mem_maskFiber (hV hi) hx
    have h1 : ∑ x ∈ maskFiber T z, chi V (flip i x) = ∑ x ∈ maskFiber T z, chi V x :=
      Finset.sum_nbij' (flip i) (flip i) hmem hmem (fun x _ => flip_flip i x)
        (fun x _ => flip_flip i x) (fun x _ => rfl)
    simp only [chi_flip_of_mem hi, Finset.sum_neg_distrib] at h1
    linarith

/-- Fiber sums of a function against a character supported on `T`. -/
lemma sum_maskFiber_chi_mul {T U : Finset ι} (hU : U ⊆ T) (φ : (ι → ℤˣ) → ℝ) (z : ι → ℤˣ) :
    ∑ x ∈ maskFiber T z, chi U x * φ x =
      2 ^ T.card * ∑ S, if S ∩ T = U then fourier φ S * chi (S \ T) z else 0 := by
  have h1 : ∀ x ∈ maskFiber T z, chi U x * φ x =
      ∑ S, fourier φ S * chi (S \ T) z * chi (symmDiff U (S ∩ T)) x := by
    intro x hx
    rw [fourier_expansion φ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_of_mem_maskFiber hx S, ← chi_mul]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, sum_maskFiber_chi (symmDiff_le_sup.trans (Finset.union_subset hU
    Finset.inter_subset_right))]
  simp only [Finset.symmDiff_eq_empty]
  by_cases h : S ∩ T = U
  · simp only [h, ite_true]
    ring
  · simp only [Ne.symm h, h, ite_false]
    ring

/-! ### Elementary facts -/

lemma one_le_sq_of_eq_intCast {y : ℝ} (hy : ∃ z : ℤ, y = z) (h : y ≠ 0) : 1 ≤ y ^ 2 := by
  obtain ⟨z, rfl⟩ := hy
  have hz : z ≠ 0 := by exact_mod_cast h
  have : (1 : ℤ) ≤ z ^ 2 := by
    rcases lt_or_gt_of_ne hz with h1 | h1 <;> nlinarith
  exact_mod_cast this

lemma eq_one_or_eq_neg_one_of_sq_eq_one {y : ℝ} (h : y ^ 2 = 1) : y = 1 ∨ y = -1 := by
  have : (y - 1) * (y + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

lemma sgn_eq_of_add_ne_zero {u : ℤˣ} {l : ℝ} (hl : l ^ 2 = 1) (h : sgn u + l ≠ 0) : sgn u = l := by
  rcases eq_one_or_eq_neg_one_of_sq_eq_one hl with rfl | rfl <;>
    rcases sgn_eq_one_or u with hu | hu <;> rw [hu] at h ⊢ <;> norm_num at h

lemma exists_sq_sub_eq_two_mul (q : ℤ) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ∃ m : ℤ, (q : ℝ) ^ 2 - c * q = 2 * m := by
  rcases hc with rfl | rfl
  · obtain ⟨m, hm⟩ := Int.even_mul_pred_self q
    refine ⟨m, ?_⟩
    have : ((q * (q - 1) : ℤ) : ℝ) = ((m + m : ℤ) : ℝ) := by rw [hm]
    push_cast at this
    linear_combination this
  · obtain ⟨m, hm⟩ := Int.even_mul_succ_self q
    refine ⟨m, ?_⟩
    have : ((q * (q + 1) : ℤ) : ℝ) = ((m + m : ℤ) : ℝ) := by rw [hm]
    push_cast at this
    linear_combination this

/-- An affine function equal to `±1` off a set of density below `1/4` is `±1` everywhere. -/
lemma sq_eq_one_of_degLE_one {L : (ι → ℤˣ) → ℝ} (hL : DegLE L 1)
    (hcard : 4 * ((univ.filter fun x => L x ^ 2 ≠ 1).card : ℝ) < 2 ^ Fintype.card ι)
    (x : ι → ℤˣ) : L x ^ 2 = 1 := by
  by_contra hx
  have hdeg : DegLE (fun y => L y * L y + -1) 2 :=
    ((hL.mul hL).mono (by norm_num)).add (degLE_const _ _)
  have hx' : L x * L x + -1 ≠ 0 := fun h => hx (by linear_combination h)
  have h1 := card_support_ge hdeg hx'
  have heq : (univ.filter fun y => L y * L y + -1 ≠ 0) = univ.filter fun y => L y ^ 2 ≠ 1 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h h' => h (by linear_combination h')
    · exact fun h h' => h (by linear_combination h')
  rw [heq] at h1
  have h2 : ((2 ^ Fintype.card ι : ℕ) : ℝ) ≤
      ((2 ^ 2 * (univ.filter fun y => L y ^ 2 ≠ 1).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h2
  linarith

/-- A product of `|s|` functions of degree at most one has degree at most `|s|`. -/
lemma DegLE.prod_card {α : Type*} [DecidableEq α] (s : Finset α) {f : α → (ι → ℤˣ) → ℝ}
    (h : ∀ j ∈ s, DegLE (f j) 1) : DegLE (fun x => ∏ j ∈ s, f j x) s.card := by
  induction s using Finset.induction_on with
  | empty => exact (degLE_const 1 0).congr fun x => by simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    have h1 := (h a (Finset.mem_insert_self a s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (h1.congr fun x => ?_).mono (by omega)
    rw [Finset.prod_insert ha]

/-! ### Fibers over a maximal mask -/

section MaxMask

variable {Q : (ι → ℤˣ) → ℝ} {T : Finset ι}

lemma degLE_card_of_max (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) : DegLE Q T.card :=
  fun S hS => by
    by_contra h
    exact absurd (hmax S h) (not_le.mpr hS)

/-- On every fiber the top coefficient is `a = 2^|T| Q̂(T)`. -/
lemma sum_maskFiber_chi_top (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) (z : ι → ℤˣ) :
    ∑ x ∈ maskFiber T z, chi T x * Q x = 2 ^ T.card * fourier Q T := by
  rw [sum_maskFiber_chi_mul subset_rfl, Finset.sum_eq_single T]
  · simp
  · intro S _ hST
    by_cases h : S ∩ T = T
    · have hsub : T ⊆ S := h ▸ Finset.inter_subset_left
      have h0 : fourier Q S = 0 := by
        by_contra hne
        exact hST (Finset.eq_of_subset_of_card_le hsub (hmax S hne)).symm
      simp [h0]
    · simp [h]
  · simp

/-- The coefficients one level below the top are affine in the fiber. -/
lemma degLE_sum_maskFiber_erase (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) {j : ι}
    (hj : j ∈ T) : DegLE (fun z => ∑ x ∈ maskFiber T z, chi (T.erase j) x * Q x) 1 := by
  refine DegLE.congr ?_ (fun z => (sum_maskFiber_chi_mul (Finset.erase_subset j T) Q z).symm)
  refine DegLE.const_mul (DegLE.sum fun S _ => ?_) _
  by_cases h : S ∩ T = T.erase j
  · by_cases h0 : fourier Q S = 0
    · exact (degLE_zero_fun 1).congr fun z => by simp [h0]
    · have hcard : (S \ T).card ≤ 1 := by
        have h1 := Finset.card_sdiff_add_card_inter S T
        have h2 := hmax S h0
        have h3 : 1 ≤ T.card := Finset.card_pos.mpr ⟨j, hj⟩
        rw [h, Finset.card_erase_of_mem hj] at h1
        omega
      exact (((degLE_chi (S \ T)).mono hcard).const_mul (fourier Q S)).congr fun z => by
        simp [h]
  · exact (degLE_zero_fun 1).congr fun z => by simp [h]

/-- The normalized coefficient `L_j(z) = a⁻¹ ∑_{x ∈ fiber z} χ_{T∖j}(x) Q(x)`. -/
noncomputable def fiberLin (Q : (ι → ℤˣ) → ℝ) (T : Finset ι) (j : ι) (z : ι → ℤˣ) : ℝ :=
  (2 ^ T.card * fourier Q T)⁻¹ * ∑ x ∈ maskFiber T z, chi (T.erase j) x * Q x

/-- The model `Q₀ = 2^{-|T|} a ∏_{j ∈ T} (x_j + L_j)`. -/
noncomputable def fiberModel (Q : (ι → ℤˣ) → ℝ) (T : Finset ι) (x : ι → ℤˣ) : ℝ :=
  fourier Q T * ∏ j ∈ T, (sgn (x j) + fiberLin Q T j x)

lemma fiberLin_of_mem {z x : ι → ℤˣ} (h : x ∈ maskFiber T z) (j : ι) :
    fiberLin Q T j x = fiberLin Q T j z := by
  rw [fiberLin, fiberLin, maskFiber_eq_of_mem h]

lemma degLE_fiberLin (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) {j : ι} (hj : j ∈ T) :
    DegLE (fiberLin Q T j) 1 :=
  (degLE_sum_maskFiber_erase hmax hj).const_mul _

lemma degLE_fiberModel (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) :
    DegLE (fiberModel Q T) T.card := by
  refine (DegLE.prod_card T fun j hj => ?_).const_mul (fourier Q T)
  have h1 : DegLE (chi {j}) 1 := by simpa using degLE_chi ({j} : Finset ι)
  exact (h1.add (degLE_fiberLin hmax hj)).congr fun x => by rw [chi_singleton]

/-- A fiber on which `Q` vanishes off one point `v`. -/
lemma sum_maskFiber_single {z v : ι → ℤˣ} (hv : v ∈ maskFiber T z)
    (h0 : ∀ x ∈ maskFiber T z, x ≠ v → Q x = 0) (g : (ι → ℤˣ) → ℝ → ℝ) (hg : ∀ x, g x 0 = 0) :
    ∑ x ∈ maskFiber T z, g x (Q x) = g v (Q v) := by
  refine Finset.sum_eq_single v (fun x hx hxv => ?_) (fun h => absurd hv h)
  rw [h0 x hx hxv, hg]

lemma fiberLin_of_single (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) (hT : fourier Q T ≠ 0)
    {z v : ι → ℤˣ} (hv : v ∈ maskFiber T z) (h0 : ∀ x ∈ maskFiber T z, x ≠ v → Q x = 0)
    {j : ι} (hj : j ∈ T) : fiberLin Q T j z = sgn (v j) := by
  have ha := sum_maskFiber_chi_top hmax z
  rw [sum_maskFiber_single hv h0 (fun x q => chi T x * q) (fun x => mul_zero _)] at ha
  have hb := sum_maskFiber_single hv h0 (fun x q => chi (T.erase j) x * q) (fun x => mul_zero _)
  rw [fiberLin, hb, ← ha, chi_eq_mul_erase hj v]
  have hne : sgn (v j) * chi (T.erase j) v * Q v ≠ 0 := by
    rw [← chi_eq_mul_erase hj v, ha]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hT
  rw [inv_mul_eq_iff_eq_mul₀ hne]
  linear_combination (-(chi (T.erase j) v * Q v)) * sgn_mul_self (v j)

/-- On a fiber where `Q` vanishes off one point, `Q₀ = Q`. -/
lemma fiberModel_of_single (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card)
    (hT : fourier Q T ≠ 0) {z v : ι → ℤˣ} (hv : v ∈ maskFiber T z)
    (h0 : ∀ x ∈ maskFiber T z, x ≠ v → Q x = 0) {x : ι → ℤˣ} (hx : x ∈ maskFiber T z) :
    fiberModel Q T x = Q x := by
  have hL : ∀ j ∈ T, fiberLin Q T j x = sgn (v j) := fun j hj => by
    rw [fiberLin_of_mem hx, fiberLin_of_single hmax hT hv h0 hj]
  rw [fiberModel, Finset.prod_congr rfl fun j hj => by rw [hL j hj]]
  by_cases hxv : x = v
  · subst hxv
    have ha := sum_maskFiber_chi_top hmax z
    rw [sum_maskFiber_single hv h0 (fun x q => chi T x * q) (fun x => mul_zero _)] at ha
    have hp : ∏ j ∈ T, (sgn (x j) + sgn (x j)) = 2 ^ T.card * chi T x := by
      rw [chi, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by ring
    rw [hp, ← mul_assoc, mul_comm (fourier Q T), ← ha]
    linear_combination (Q x) * chi_mul_self T x
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ v i := by
      by_contra hc
      push Not at hc
      exact hxv (funext hc)
    have hiT : i ∈ T := by
      by_contra hiT
      exact hi ((mem_maskFiber.mp hx i hiT).trans (mem_maskFiber.mp hv i hiT).symm)
    rw [Finset.prod_eq_zero hiT (by rw [sgn_eq_neg_of_ne hi]; ring), mul_zero,
      h0 x hx hxv]

/-- If every `L_j` is a sign on the fiber of `z`, then `Q₀` has at most one support point there. -/
lemma eq_of_fiberModel_ne_zero {z x y : ι → ℤˣ} (hL : ∀ j ∈ T, fiberLin Q T j z ^ 2 = 1)
    (hx : x ∈ maskFiber T z) (hy : y ∈ maskFiber T z) (hx0 : fiberModel Q T x ≠ 0)
    (hy0 : fiberModel Q T y ≠ 0) : x = y := by
  have key : ∀ w ∈ maskFiber T z, fiberModel Q T w ≠ 0 → ∀ j ∈ T, sgn (w j) = fiberLin Q T j z := by
    intro w hw hw0 j hj
    have hprod := right_ne_zero_of_mul hw0
    rw [Finset.prod_ne_zero_iff] at hprod
    have := hprod j hj
    rw [fiberLin_of_mem hw] at this
    exact sgn_eq_of_add_ne_zero (hL j hj) this
  funext i
  by_cases hi : i ∈ T
  · exact sgn_injective ((key x hx hx0 i hi).trans (key y hy hy0 i hi).symm)
  · exact (mem_maskFiber.mp hx i hi).trans (mem_maskFiber.mp hy i hi).symm

/-- A fiber of energy one carries a single support point. -/
lemma exists_single_of_energy_eq_one (hQ : IsIntValued Q) {z : ι → ℤˣ}
    (h : ∑ x ∈ maskFiber T z, Q x ^ 2 = 1) :
    ∃ v ∈ maskFiber T z, ∀ x ∈ maskFiber T z, x ≠ v → Q x = 0 := by
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ maskFiber T z, Q v ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero fun x hx => by rw [hc x hx]; ring] at h
    exact zero_ne_one h
  refine ⟨v, hv, fun x hx hxv => ?_⟩
  have h1 : Q x ^ 2 + Q v ^ 2 ≤ 1 := by
    rw [← h, ← Finset.sum_pair (f := fun y => Q y ^ 2) hxv]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hv)) fun y _ _ => sq_nonneg _
  have h2 := one_le_sq_of_eq_intCast (hQ v) hv0
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by linarith) (sq_nonneg _))

lemma maskFiber_energy_parity (hQ : IsIntValued Q) (T : Finset ι) (z : ι → ℤˣ) :
    ∃ m : ℤ, ∑ x ∈ maskFiber T z, Q x ^ 2 - ∑ x ∈ maskFiber T z, chi T x * Q x = 2 * m := by
  have h : ∀ x ∈ maskFiber T z, ∃ m : ℤ, Q x ^ 2 - chi T x * Q x = 2 * m := by
    intro x _
    obtain ⟨q, hq⟩ := hQ x
    rw [hq]
    exact exists_sq_sub_eq_two_mul q (chi_eq_one_or T x)
  choose! m hm using h
  refine ⟨∑ x ∈ maskFiber T z, m x, ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hm]
  push_cast
  rw [Finset.mul_sum]

/-- The core step: when fewer than a quarter of the fibers have energy different from one,
either the bad fibers are compensated by the support of `Q - Q₀`, or `Q = Q₀` and every fiber
has energy `a²`. -/
theorem maskFiber_energy_dichotomy (hQ : IsIntValued Q) (hT : fourier Q T ≠ 0)
    (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card)
    (hbad : 4 * ((univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1).card : ℝ) <
      2 ^ Fintype.card ι) :
    2 * 2 ^ Fintype.card ι ≤ ∑ z, ∑ x ∈ maskFiber T z, Q x ^ 2 +
        2 * ((univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1).card : ℝ) ∨
      ∀ z, ∑ x ∈ maskFiber T z, Q x ^ 2 = (2 ^ T.card * fourier Q T) ^ 2 := by
  have ha : (2 : ℝ) ^ T.card * fourier Q T ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hT
  have hLgood : ∀ j ∈ T, ∀ z, ∑ x ∈ maskFiber T z, Q x ^ 2 = 1 → fiberLin Q T j z ^ 2 = 1 := by
    intro j hj z hz
    obtain ⟨v, hv, h0⟩ := exists_single_of_energy_eq_one hQ hz
    rw [fiberLin_of_single hmax hT hv h0 hj, sgn_sq]
  have hL : ∀ j ∈ T, ∀ z, fiberLin Q T j z ^ 2 = 1 := by
    intro j hj
    refine sq_eq_one_of_degLE_one (degLE_fiberLin hmax hj) (lt_of_le_of_lt ?_ hbad)
    have hsub : (univ.filter fun z => fiberLin Q T j z ^ 2 ≠ 1) ⊆
        univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1 := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact fun h => hz (hLgood j hj z h)
    have h1 : ((univ.filter fun z => fiberLin Q T j z ^ 2 ≠ 1).card : ℝ) ≤
        ((univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hD : DegLE (fun x => Q x + (-1) * fiberModel Q T x) T.card :=
    (degLE_card_of_max hmax).add ((degLE_fiberModel hmax).const_mul (-1))
  by_cases hD0 : ∃ x₀, Q x₀ + (-1) * fiberModel Q T x₀ ≠ 0
  · left
    obtain ⟨x₀, hx₀⟩ := hD0
    have hsupp := card_support_ge hD hx₀
    have hfib : ∀ z, 1 + ∑ x ∈ maskFiber T z,
        (if Q x + (-1) * fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) ≤
        ∑ x ∈ maskFiber T z, Q x ^ 2 +
          2 * (if ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1 then (1 : ℝ) else 0) := by
      intro z
      by_cases hz : ∑ x ∈ maskFiber T z, Q x ^ 2 = 1
      · obtain ⟨v, hv, h0⟩ := exists_single_of_energy_eq_one hQ hz
        have hzero : ∀ x ∈ maskFiber T z,
            (if Q x + (-1) * fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) = 0 := by
          intro x hx
          rw [fiberModel_of_single hmax hT hv h0 hx]
          simp
        rw [Finset.sum_eq_zero hzero, hz]
        simp
      · rw [if_pos hz]
        have h1 : ∀ x ∈ maskFiber T z, (if Q x + (-1) * fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) -
            (if fiberModel Q T x ≠ 0 then 1 else 0) ≤ Q x ^ 2 := by
          intro x _
          by_cases hm : fiberModel Q T x = 0
          · have e : Q x + (-1) * fiberModel Q T x = Q x := by rw [hm]; ring
            rw [e]
            by_cases hq : Q x = 0
            · simp [hm, hq]
            · rw [if_pos hq, if_neg (not_not.mpr hm), sub_zero]
              exact one_le_sq_of_eq_intCast (hQ x) hq
          · have h' : (if Q x + (-1) * fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) ≤ 1 := by
              split_ifs <;> norm_num
            rw [if_pos hm]
            linarith [sq_nonneg (Q x)]
        have h2 : ∑ x ∈ maskFiber T z, (if fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) ≤ 1 := by
          rw [Finset.sum_boole]
          have : ((maskFiber T z).filter fun x => fiberModel Q T x ≠ 0).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro x hx y hy
            simp only [Finset.mem_filter] at hx hy
            exact eq_of_fiberModel_ne_zero (fun j hj => hL j hj z) hx.1 hy.1 hx.2 hy.2
          exact_mod_cast this
        have h3 := Finset.sum_le_sum h1
        rw [Finset.sum_sub_distrib] at h3
        linarith
    have hsum := Finset.sum_le_sum fun z (_ : z ∈ (univ : Finset (ι → ℤˣ))) => hfib z
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have e1 : ∑ _z : ι → ℤˣ, (1 : ℝ) = 2 ^ Fintype.card ι := by
      rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, mul_one]
      push_cast
      ring
    have e2 : ∑ z, ∑ x ∈ maskFiber T z,
        (if Q x + (-1) * fiberModel Q T x ≠ 0 then (1 : ℝ) else 0) =
        2 ^ T.card * ((univ.filter fun x => Q x + (-1) * fiberModel Q T x ≠ 0).card : ℝ) := by
      rw [sum_sum_maskFiber, Finset.sum_boole]
    have e3 : ∑ z : ι → ℤˣ, 2 * (if ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1 then (1 : ℝ) else 0) =
        2 * ((univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1).card : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_boole]
    have hsupp' : ((2 ^ Fintype.card ι : ℕ) : ℝ) ≤
        ((2 ^ T.card * (univ.filter fun x => Q x + (-1) * fiberModel Q T x ≠ 0).card : ℕ) : ℝ) := by
      exact_mod_cast hsupp
    push_cast at hsupp'
    linarith
  · right
    push Not at hD0
    intro z
    by_cases hex : ∃ v ∈ maskFiber T z, Q v ≠ 0
    · obtain ⟨v, hv, hv0⟩ := hex
      have hQ0 : ∀ x, fiberModel Q T x = Q x := fun x => by linarith [hD0 x]
      have h0 : ∀ x ∈ maskFiber T z, x ≠ v → Q x = 0 := by
        intro x hx hxv
        by_contra hx0
        exact hxv (eq_of_fiberModel_ne_zero (fun j hj => hL j hj z) hx hv
          (by rw [hQ0]; exact hx0) (by rw [hQ0]; exact hv0))
      have ha' := sum_maskFiber_chi_top hmax z
      rw [sum_maskFiber_single hv h0 (fun x q => chi T x * q) (fun x => mul_zero _)] at ha'
      rw [sum_maskFiber_single hv h0 (fun x q => q ^ 2) (fun x => by ring), ← ha']
      linear_combination (-(Q v ^ 2)) * chi_mul_self T v
    · push Not at hex
      exfalso
      apply ha
      rw [← sum_maskFiber_chi_top hmax z]
      exact Finset.sum_eq_zero fun x hx => by rw [hex x hx, mul_zero]

lemma two_le_intCast_of_even {M : ℤ} (hM : Even M) (h0 : (0 : ℝ) ≤ M) (hne : (M : ℝ) ≠ 0) :
    (2 : ℝ) ≤ M := by
  have h0' : 0 ≤ M := by exact_mod_cast h0
  have hne' : M ≠ 0 := by exact_mod_cast hne
  obtain ⟨k, rfl⟩ := hM
  have : (2 : ℤ) ≤ k + k := by omega
  exact_mod_cast this

lemma one_add_le_intCast_of_odd {M : ℤ} (hM : Odd M) (h0 : (0 : ℝ) ≤ M) :
    1 + 2 * (if (M : ℝ) ≠ 1 then (1 : ℝ) else 0) ≤ M := by
  have h0' : 0 ≤ M := by exact_mod_cast h0
  by_cases h : (M : ℝ) = 1
  · simp [h]
  · have h' : M ≠ 1 := fun h'' => h (by rw [h'']; simp)
    obtain ⟨k, rfl⟩ := hM
    have : (3 : ℤ) ≤ 2 * k + 1 := by omega
    have h3 : (3 : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) := by exact_mod_cast this
    rw [if_pos h]
    linarith

/-- The energy gap when `T` is a nonzero mask of maximal size. -/
theorem energy_gap_of_max (hQ : IsIntValued Q) (hT : fourier Q T ≠ 0)
    (hmax : ∀ S, fourier Q S ≠ 0 → S.card ≤ T.card) :
    2 ^ T.card * ∑ x, Q x ^ 2 = 2 ^ Fintype.card ι ∨
      3 * 2 ^ Fintype.card ι ≤ 2 * (2 ^ T.card * ∑ x, Q x ^ 2) := by
  rw [← sum_sum_maskFiber]
  obtain ⟨A, hA⟩ := fourier_int hQ (degLE_card_of_max hmax) T
  have hA0 : (A : ℝ) ≠ 0 := by
    rw [← hA]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hT
  have hpar : ∀ z, ∃ m : ℤ, ∑ x ∈ maskFiber T z, Q x ^ 2 = ((A + 2 * m : ℤ) : ℝ) := by
    intro z
    obtain ⟨m, hm⟩ := maskFiber_energy_parity hQ T z
    rw [sum_maskFiber_chi_top hmax z, hA] at hm
    exact ⟨m, by push_cast; linarith⟩
  have hnn : ∀ z, 0 ≤ ∑ x ∈ maskFiber T z, Q x ^ 2 := fun z =>
    Finset.sum_nonneg fun x _ => sq_nonneg _
  have hne : ∀ z, ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 0 := by
    intro z h
    apply hA0
    rw [← hA, ← sum_maskFiber_chi_top hmax z]
    refine Finset.sum_eq_zero fun x hx => ?_
    have : Q x ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (Q y)).mp h x hx
    rw [(pow_eq_zero_iff two_ne_zero).mp this, mul_zero]
  have hN : ∀ c : ℝ, ∑ _z : ι → ℤˣ, c = 2 ^ Fintype.card ι * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    push_cast
    ring
  have hpos := two_pow_card_pos (ι := ι)
  rcases Int.even_or_odd A with hAe | hAo
  · right
    have h2 : ∀ z, (2 : ℝ) ≤ ∑ x ∈ maskFiber T z, Q x ^ 2 := by
      intro z
      obtain ⟨m, hm⟩ := hpar z
      rw [hm]
      exact two_le_intCast_of_even (hAe.add (even_two_mul m)) (hm ▸ hnn z) (hm ▸ hne z)
    have hs := Finset.sum_le_sum fun z (_ : z ∈ (univ : Finset (ι → ℤˣ))) => h2 z
    rw [hN] at hs
    linarith
  · have hodd : ∀ z, 1 + 2 * (if ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1 then (1 : ℝ) else 0) ≤
        ∑ x ∈ maskFiber T z, Q x ^ 2 := by
      intro z
      obtain ⟨m, hm⟩ := hpar z
      rw [hm]
      exact one_add_le_intCast_of_odd (hAo.add_even (even_two_mul m)) (hm ▸ hnn z)
    have hs := Finset.sum_le_sum fun z (_ : z ∈ (univ : Finset (ι → ℤˣ))) => hodd z
    rw [Finset.sum_add_distrib, hN, ← Finset.mul_sum, Finset.sum_boole] at hs
    by_cases hbad : 4 * ((univ.filter fun z => ∑ x ∈ maskFiber T z, Q x ^ 2 ≠ 1).card : ℝ) <
        2 ^ Fintype.card ι
    · rcases maskFiber_energy_dichotomy hQ hT hmax hbad with h | h
      · right
        linarith
      · have hsq : ∑ z, ∑ x ∈ maskFiber T z, Q x ^ 2 = 2 ^ Fintype.card ι * (A : ℝ) ^ 2 := by
          rw [Finset.sum_congr rfl fun z _ => h z, hA, hN]
        obtain ⟨k, hk⟩ := hAo
        rcases (by omega : A = 1 ∨ A = -1 ∨ 3 ≤ A ∨ A ≤ -3) with h1 | h1 | h1 | h1
        · left
          rw [hsq, h1]
          push_cast
          ring
        · left
          rw [hsq, h1]
          push_cast
          ring
        · right
          have h3 : (3 : ℝ) ≤ A := by exact_mod_cast h1
          have h9 : (9 : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_left h9 hpos.le
          rw [hsq]
          linarith
        · right
          have h3 : (A : ℝ) ≤ -3 := by exact_mod_cast h1
          have h9 : (9 : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_left h9 hpos.le
          rw [hsq]
          linarith
    · right
      push Not at hbad
      linarith

end MaxMask

/-- **Integer-energy gap.** A nonzero integer-valued function of degree at most `r` has
`2^r 𝔼 Q² = 1` or `2^r 𝔼 Q² ≥ 3/2`; here `𝔼 Q² = 2^{-n} ∑ Q²`. -/
theorem energy_gap {Q : (ι → ℤˣ) → ℝ} {r : ℕ} (hQ : IsIntValued Q) (hr : DegLE Q r)
    {x₀ : ι → ℤˣ} (hx₀ : Q x₀ ≠ 0) :
    2 ^ r * ∑ x, Q x ^ 2 = 2 ^ Fintype.card ι ∨
      3 * 2 ^ Fintype.card ι ≤ 2 * (2 ^ r * ∑ x, Q x ^ 2) := by
  obtain ⟨S₀, hS₀⟩ := exists_fourier_ne_zero hx₀
  have hne : (univ.filter fun S : Finset ι => fourier Q S ≠ 0).Nonempty := ⟨S₀, by simp [hS₀]⟩
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hTmax
  have hTr : T.card ≤ r := by
    by_contra h
    exact hT (hr T (not_le.mp h))
  have key := energy_gap_of_max hQ hT hTmax
  rcases Nat.lt_or_ge T.card r with hlt | hge
  · right
    have hpos := two_pow_card_pos (ι := ι)
    have hge1 : 2 ^ Fintype.card ι ≤ 2 ^ T.card * ∑ x, Q x ^ 2 := by
      rcases key with h | h <;> linarith
    have hpow : (2 : ℝ) * 2 ^ T.card ≤ 2 ^ r := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) hlt
    have hsum : 0 ≤ ∑ x, Q x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_right hpow hsum
    linarith
  · rw [← le_antisymm hTr hge]
    exact key

/-- Consequence for derivatives of a ternary function of degree at most `k`: each nonzero
derivative energy equals `e₀ = 2^{-k-1}` or is at least `3e₀/2`. -/
theorem deriv_energy_gap {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsTernary φ) (hk : DegLE φ k)
    (j : ι) {x₀ : ι → ℤˣ} (hx₀ : deriv j φ x₀ ≠ 0) :
    2 ^ (k + 1) * ∑ x, deriv j φ x ^ 2 = 2 ^ Fintype.card ι ∨
      3 * 2 ^ Fintype.card ι ≤ 2 * (2 ^ (k + 1) * ∑ x, deriv j φ x ^ 2) := by
  have hk1 : 1 ≤ k := by
    by_contra h
    obtain ⟨T, hjT, hT⟩ := (exists_deriv_ne_zero_iff j φ).mp ⟨x₀, hx₀⟩
    exact hT (hk T (by have := Finset.card_pos.mpr ⟨j, hjT⟩; omega))
  have hψ : DegLE (fun x => 2 * deriv j φ x) (k - 1) := (hk.deriv j).const_mul 2
  have h := energy_gap (hφ.isIntValued.two_mul_deriv j) hψ (x₀ := x₀)
    (mul_ne_zero two_ne_zero hx₀)
  have hpow : (2 : ℝ) ^ (k + 1) = 2 ^ (k - 1) * 4 := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
    norm_num
  have hsum : ∑ x, (2 * deriv j φ x) ^ 2 = 4 * ∑ x, deriv j φ x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum] at h
  rw [hpow]
  rcases h with h | h
  · left
    linear_combination h
  · right
    linear_combination h

end MaximalRelevantVariables
end MRV_File_EnergyGap

-- === FILE: Square.lean ===
section MRV_File_Square




/-!
# The square of a Boolean function

A Boolean function satisfies `g² = 1`, so its Fourier coefficients satisfy
`∑_U ĝ(U) ĝ(U △ M) = [M = ∅]`. When only the two masks `S` and `T` with `S △ T = M` can pair up
to `M`, this forces `ĝ(S) ĝ(T) = 0`. This is the argument behind the disjointness and vanishing
statements of Parts III–V ("the coefficient of `S ∪ T` in the square of the Boolean section").
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma fourier_mul_chi_eq (φ : (ι → ℤˣ) → ℝ) (U T : Finset ι) :
    fourier (fun x => φ x * chi U x) T = fourier φ (symmDiff T U) := by
  have : (fun x => φ x * chi U x) =
      fun x => ∑ S : Finset ι, fourier φ S * chi (symmDiff S U) x := by
    funext x
    rw [fourier_expansion φ x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_assoc, chi_mul]
  rw [this, fourier_sum]
  simp_rw [fourier_const_mul, fourier_chi]
  rw [Finset.sum_eq_single (symmDiff T U)]
  · rw [symmDiff_symmDiff_cancel_right, if_pos rfl, mul_one]
  · intro S _ hS
    rw [if_neg, mul_zero]
    intro h
    apply hS
    rw [← h, symmDiff_symmDiff_cancel_right]
  · simp

/-- **Convolution.** `(φψ)^(M) = ∑_U φ̂(U) ψ̂(U △ M)`. -/
theorem fourier_mul (φ ψ : (ι → ℤˣ) → ℝ) (M : Finset ι) :
    fourier (fun x => φ x * ψ x) M = ∑ U, fourier φ U * fourier ψ (symmDiff U M) := by
  have : (fun x => φ x * ψ x) = fun x => ∑ U : Finset ι, fourier φ U * (chi U x * ψ x) := by
    funext x
    rw [fourier_expansion φ x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ => by ring
  rw [this, fourier_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [fourier_const_mul]
  congr 1
  have e : (fun x => chi U x * ψ x) = fun x => ψ x * chi U x := funext fun x => by ring
  rw [e, fourier_mul_chi_eq, symmDiff_comm]

/-- **The Boolean square identity.** -/
theorem sum_fourier_mul_symmDiff (g : (ι → ℤˣ) → ℤˣ) (M : Finset ι) :
    ∑ U, fourier (toReal g) U * fourier (toReal g) (symmDiff U M) = if M = ∅ then 1 else 0 := by
  rw [← fourier_mul]
  have : (fun x => toReal g x * toReal g x) = fun _ => (1 : ℝ) := by
    funext x
    rw [← sq, toReal_sq]
  rw [this]
  have h1 : (fun _ : ι → ℤˣ => (1 : ℝ)) = chi ∅ := by funext x; simp
  rw [h1, fourier_chi]
  by_cases hM : M = ∅
  · subst hM; simp
  · rw [if_neg (Ne.symm hM), if_neg hM]

/-- **Unique pairing.** If `M ≠ ∅` and the only masks `U` with `ĝ(U) ĝ(U △ M) ≠ 0` are `S` and
`T = S △ M`, then `ĝ(S) ĝ(T) = 0`. -/
theorem fourier_mul_eq_zero_of_unique (g : (ι → ℤˣ) → ℤˣ) {S T : Finset ι}
    (hST : S ≠ T) (hM : symmDiff S T ≠ ∅)
    (huniq : ∀ U, fourier (toReal g) U ≠ 0 → fourier (toReal g) (symmDiff U (symmDiff S T)) ≠ 0 →
      U = S ∨ U = T) :
    fourier (toReal g) S * fourier (toReal g) T = 0 := by
  have hsum := sum_fourier_mul_symmDiff g (symmDiff S T)
  rw [if_neg hM] at hsum
  have hS' : symmDiff S (symmDiff S T) = T := by rw [symmDiff_symmDiff_cancel_left]
  have hT' : symmDiff T (symmDiff S T) = S := by
    rw [symmDiff_comm S T, symmDiff_symmDiff_cancel_left]
  have hsplit : ∑ U, fourier (toReal g) U * fourier (toReal g) (symmDiff U (symmDiff S T)) =
      ∑ U ∈ ({S, T} : Finset (Finset ι)),
        fourier (toReal g) U * fourier (toReal g) (symmDiff U (symmDiff S T)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro U _ hU
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
    by_contra hne
    rcases huniq U (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne) with h | h
    · exact hU.1 h
    · exact hU.2 h
  rw [hsplit, Finset.sum_pair hST, hS', hT'] at hsum
  linarith

end MaximalRelevantVariables
end MRV_File_Square

-- === FILE: Doubling.lean ===
section MRV_File_Doubling




/-!
# Claim 1: doubling

For two disjoint copies `g, h` of a nonconstant extremizer, `(s + t)g/2 + (s - t)h/2` has degree
`d + 1` and uses `2 R_d + 2` variables; both fresh signs are relevant because the branches can take
equal or opposite values. Hence `R_{d+1} ≥ 2 R_d + 2`.
-/

open Finset

namespace MaximalRelevantVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates of the switch: two disjoint copies of the variables and two fresh signs. -/
abbrev SwitchIdx (ι : Type*) := (ι ⊕ ι) ⊕ Fin 2

/-- The switch `(s + t) g(x)/2 + (s - t) g(y)/2`, where `s, t` are the fresh signs. -/
def switch (g : (ι → ℤˣ) → ℤˣ) (w : SwitchIdx ι → ℤˣ) : ℤˣ :=
  if w (Sum.inr 0) = w (Sum.inr 1) then w (Sum.inr 0) * g (fun i => w (Sum.inl (Sum.inl i)))
  else w (Sum.inr 0) * g (fun i => w (Sum.inl (Sum.inr i)))

lemma toReal_switch (g : (ι → ℤˣ) → ℤˣ) (w : SwitchIdx ι → ℤˣ) :
    toReal (switch g) w =
      (chi {Sum.inr 0} w + chi {Sum.inr 1} w) / 2 * toReal g (fun i => w (Sum.inl (Sum.inl i))) +
      (chi {Sum.inr 0} w - chi {Sum.inr 1} w) / 2 *
        toReal g (fun i => w (Sum.inl (Sum.inr i))) := by
  simp only [toReal, switch, chi_singleton]
  split_ifs with h
  · rw [h, sgn_mul]
    ring
  · rw [sgn_mul, sgn_eq_neg_of_ne h]
    ring

lemma degLE_switch {g : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hg : DegLE (toReal g) d) :
    DegLE (toReal (switch g)) (d + 1) := by
  have hs : ∀ a : SwitchIdx ι, DegLE (chi {a}) 1 := fun a => by
    simpa using degLE_chi ({a} : Finset (SwitchIdx ι))
  have hplus : DegLE (fun w : SwitchIdx ι → ℤˣ => (chi {Sum.inr 0} w + chi {Sum.inr 1} w) / 2) 1 :=
    (((hs (Sum.inr 0)).add (hs (Sum.inr 1))).const_mul (1 / 2)).congr fun w => by ring
  have hminus : DegLE (fun w : SwitchIdx ι → ℤˣ => (chi {Sum.inr 0} w - chi {Sum.inr 1} w) / 2) 1 :=
    (((hs (Sum.inr 0)).add ((hs (Sum.inr 1)).const_mul (-1))).const_mul (1 / 2)).congr
      fun w => by ring
  have hx : DegLE (fun w : SwitchIdx ι → ℤˣ => toReal g (fun i => w (Sum.inl (Sum.inl i)))) d :=
    (hg.comp_embedding (Function.Embedding.inl.trans Function.Embedding.inl)).congr fun w => rfl
  have hy : DegLE (fun w : SwitchIdx ι → ℤˣ => toReal g (fun i => w (Sum.inl (Sum.inr i)))) d :=
    (hg.comp_embedding (Function.Embedding.inr.trans Function.Embedding.inl)).congr fun w => rfl
  have h := (hplus.mul hx).add (hminus.mul hy)
  exact (h.congr fun w => (toReal_switch g w).symm).mono (by omega)

/-- The point with copies `x`, `y` and fresh signs `s`, `t`. -/
def switchPoint (x y : ι → ℤˣ) (s t : ℤˣ) : SwitchIdx ι → ℤˣ
  | Sum.inl (Sum.inl i) => x i
  | Sum.inl (Sum.inr i) => y i
  | Sum.inr j => if j = 0 then s else t

@[simp] lemma switchPoint_xl (x y : ι → ℤˣ) (s t : ℤˣ) (i : ι) :
    switchPoint x y s t (Sum.inl (Sum.inl i)) = x i := rfl

@[simp] lemma switchPoint_yr (x y : ι → ℤˣ) (s t : ℤˣ) (i : ι) :
    switchPoint x y s t (Sum.inl (Sum.inr i)) = y i := rfl

@[simp] lemma switchPoint_s (x y : ι → ℤˣ) (s t : ℤˣ) :
    switchPoint x y s t (Sum.inr 0) = s := rfl

@[simp] lemma switchPoint_t (x y : ι → ℤˣ) (s t : ℤˣ) :
    switchPoint x y s t (Sum.inr 1) = t := rfl

lemma switch_switchPoint (g : (ι → ℤˣ) → ℤˣ) (x y : ι → ℤˣ) (s t : ℤˣ) :
    switch g (switchPoint x y s t) = if s = t then s * g x else s * g y := rfl

lemma update_switchPoint_xl (x y : ι → ℤˣ) (s t : ℤˣ) (i : ι) (v : ℤˣ) :
    Function.update (switchPoint x y s t) (Sum.inl (Sum.inl i)) v =
      switchPoint (Function.update x i v) y s t := by
  funext p
  rcases p with (j | j) | j
  · by_cases h : j = i
    · subst h
      rw [Function.update_self, switchPoint_xl, Function.update_self]
    · rw [Function.update_of_ne (fun e => h (by simpa using e)), switchPoint_xl,
        switchPoint_xl, Function.update_of_ne h]
  · rw [Function.update_of_ne (fun e => by simp at e)]
    rfl
  · rw [Function.update_of_ne (fun e => by simp at e)]
    rfl

lemma update_switchPoint_yr (x y : ι → ℤˣ) (s t : ℤˣ) (i : ι) (v : ℤˣ) :
    Function.update (switchPoint x y s t) (Sum.inl (Sum.inr i)) v =
      switchPoint x (Function.update y i v) s t := by
  funext p
  rcases p with (j | j) | j
  · rw [Function.update_of_ne (fun e => by simp at e)]
    rfl
  · by_cases h : j = i
    · subst h
      rw [Function.update_self, switchPoint_yr, Function.update_self]
    · rw [Function.update_of_ne (fun e => h (by simpa using e)), switchPoint_yr,
        switchPoint_yr, Function.update_of_ne h]
  · rw [Function.update_of_ne (fun e => by simp at e)]
    rfl

lemma update_switchPoint_s (x y : ι → ℤˣ) (s t : ℤˣ) (v : ℤˣ) :
    Function.update (switchPoint x y s t) (Sum.inr 0) v = switchPoint x y v t := by
  funext p
  rw [Function.update_apply]
  split_ifs with h
  · rw [h]
    rfl
  · rcases p with (j | j) | j
    · rfl
    · rfl
    · have hj : j ≠ 0 := fun hj => h (by rw [hj])
      show (if j = 0 then s else t) = (if j = 0 then v else t)
      rw [if_neg hj, if_neg hj]

lemma update_switchPoint_t (x y : ι → ℤˣ) (s t : ℤˣ) (v : ℤˣ) :
    Function.update (switchPoint x y s t) (Sum.inr 1) v = switchPoint x y s v := by
  funext p
  rw [Function.update_apply]
  split_ifs with h
  · rw [h]
    rfl
  · rcases p with (j | j) | j
    · rfl
    · rfl
    · have hj : j ≠ 1 := fun hj => h (by rw [hj])
      show (if j = 0 then s else t) = (if j = 0 then s else v)
      by_cases hj0 : j = 0
      · rw [if_pos hj0, if_pos hj0]
      · exfalso
        fin_cases j <;> simp_all

lemma isRel_switch_xl {g : (ι → ℤˣ) → ℤˣ} {i : ι} (hi : IsRel g i) :
    IsRel (switch g) (Sum.inl (Sum.inl i)) := by
  obtain ⟨x, hx⟩ := hi
  refine ⟨switchPoint x x 1 1, ?_⟩
  rw [switchPoint_xl, update_switchPoint_xl, switch_switchPoint, switch_switchPoint,
    if_pos rfl, if_pos rfl, one_mul, one_mul]
  exact hx

lemma isRel_switch_yr {g : (ι → ℤˣ) → ℤˣ} {i : ι} (hi : IsRel g i) :
    IsRel (switch g) (Sum.inl (Sum.inr i)) := by
  obtain ⟨y, hy⟩ := hi
  refine ⟨switchPoint y y 1 (-1), ?_⟩
  rw [switchPoint_yr, update_switchPoint_yr, switch_switchPoint, switch_switchPoint,
    if_neg (units_ne_neg_self 1), if_neg (units_ne_neg_self 1), one_mul, one_mul]
  exact hy

lemma isRel_switch_s (g : (ι → ℤˣ) → ℤˣ) : IsRel (switch g) (Sum.inr 0) := by
  let x : ι → ℤˣ := fun _ => 1
  refine ⟨switchPoint x x 1 1, ?_⟩
  rw [switchPoint_s, update_switchPoint_s, switch_switchPoint, switch_switchPoint,
    if_neg (neg_units_ne_self 1), if_pos rfl]
  simp only [neg_mul, one_mul]
  exact neg_units_ne_self (g x)

lemma isRel_switch_t {g : (ι → ℤˣ) → ℤˣ} {x y : ι → ℤˣ} (hxy : g x ≠ g y) :
    IsRel (switch g) (Sum.inr 1) := by
  refine ⟨switchPoint x y 1 1, ?_⟩
  rw [switchPoint_t, update_switchPoint_t, switch_switchPoint, switch_switchPoint,
    if_neg (units_ne_neg_self 1), if_pos rfl, one_mul, one_mul]
  exact fun h => hxy h.symm

/-- The switch of a nonconstant `g` has `2 r(g) + 2` relevant variables. -/
theorem card_relSet_switch (g : (ι → ℤˣ) → ℤˣ) {x y : ι → ℤˣ} (hxy : g x ≠ g y) :
    2 * (relSet g).card + 2 ≤ (relSet (switch g)).card := by
  let eL : ι ↪ SwitchIdx ι := Function.Embedding.inl.trans Function.Embedding.inl
  let eR : ι ↪ SwitchIdx ι := Function.Embedding.inr.trans Function.Embedding.inl
  let A := (relSet g).map eL
  let B := (relSet g).map eR
  let C : Finset (SwitchIdx ι) := {Sum.inr 0, Sum.inr 1}
  have hsub : A ∪ B ∪ C ⊆ relSet (switch g) := by
    intro p hp
    simp only [A, B, C, Finset.mem_union, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rw [mem_relSet]
    rcases hp with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | rfl | rfl
    · exact isRel_switch_xl (mem_relSet.mp hi)
    · exact isRel_switch_yr (mem_relSet.mp hi)
    · exact isRel_switch_s g
    · exact isRel_switch_t hxy
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_map] at hpA hpB
    obtain ⟨i, _, rfl⟩ := hpA
    obtain ⟨j, _, h⟩ := hpB
    simp [eL, eR] at h
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p hp hpC
    simp only [A, B, C, Finset.mem_union, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton] at hp hpC
    rcases hp with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> rcases hpC with h | h <;> simp [eL, eR] at h
  have hC : C.card = 2 := by
    simp [C]
  calc 2 * (relSet g).card + 2 = A.card + B.card + C.card := by
        simp only [A, B, Finset.card_map, hC]
        ring
    _ = (A ∪ B ∪ C).card := by
        rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
    _ ≤ (relSet (switch g)).card := Finset.card_le_card hsub

/-- **Claim 1.** `R_{d+1} ≥ 2 R_d + 2` for `d ≥ 1`. -/
theorem R_succ_ge {d : ℕ} (hd : 1 ≤ d) : 2 * R d + 2 ≤ R (d + 1) := by
  obtain ⟨n, g, hg, hcard⟩ := exists_extremizer d
  have hpos : 0 < (relSet g).card := by
    rw [hcard]
    exact one_le_R hd
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨x, hx⟩ := mem_relSet.mp hi
  have h1 := card_relSet_switch g hx
  have h2 := card_relSet_le_R (switch g) (degLE_switch hg)
  rw [hcard] at h1
  exact h1.trans h2

end MaximalRelevantVariables
end MRV_File_Doubling

-- === FILE: Cube.lean ===
section MRV_File_Cube


/-!
# Vocabulary for the upper bound

Supports, relevant variables of real functions, influences, the sets given by equations
`x_a x_b = ±1`, and maximizers.
-/



namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Supports, relevant variables, influences -/

/-- The support `{φ ≠ 0}` of a real function on the cube. -/
noncomputable def supp (φ : (ι → ℤˣ) → ℝ) : Finset (ι → ℤˣ) :=
  univ.filter fun x => φ x ≠ 0

lemma mem_supp {φ : (ι → ℤˣ) → ℝ} {x : ι → ℤˣ} : x ∈ supp φ ↔ φ x ≠ 0 := by
  simp [supp]

open Classical in
/-- The relevant variables of a real function on the cube. -/
noncomputable def rel (φ : (ι → ℤˣ) → ℝ) : Finset ι :=
  univ.filter fun j => ∃ x, φ (flip j x) ≠ φ x

lemma mem_rel {φ : (ι → ℤˣ) → ℝ} {j : ι} : j ∈ rel φ ↔ ∃ x, φ (flip j x) ≠ φ x := by
  simp [rel]

lemma mem_rel_iff_occurs {φ : (ι → ℤˣ) → ℝ} {j : ι} : j ∈ rel φ ↔ Occurs φ j := by
  rw [mem_rel, Occurs, ← exists_deriv_ne_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun h0 => hx ?_⟩
    have e : φ (Function.update x j 1) = φ (Function.update x j (-1)) := by
      rw [deriv] at h0
      linarith
    rcases Int.units_eq_one_or (x j) with h | h
    · rw [show Function.update x j 1 = x by rw [← h, Function.update_eq_self],
        show Function.update x j (-1) = flip j x by rw [flip, h]] at e
      exact e.symm
    · rw [show Function.update x j 1 = flip j x by rw [flip, h, neg_neg],
        show Function.update x j (-1) = x by rw [← h, Function.update_eq_self]] at e
      exact e
  · rintro ⟨x, hx⟩
    refine ⟨Function.update x j 1, fun h0 => hx ?_⟩
    rw [flip, Function.update_self, Function.update_idem] at h0
    rw [deriv, h0, sub_self, zero_div]

lemma rel_toReal (f : (ι → ℤˣ) → ℤˣ) : rel (toReal f) = relSet f := by
  ext j
  rw [mem_rel_iff_occurs, occurs_toReal_iff]

/-- The influence `Inf_i(f) = 𝔼 (D_i f)² = P(D_i f ≠ 0)`. -/
noncomputable def infl (f : (ι → ℤˣ) → ℤˣ) (i : ι) : ℝ :=
  ((supp (deriv i (toReal f))).card : ℝ) / 2 ^ Fintype.card ι

lemma infl_eq_sum (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    infl f i = (∑ x, deriv i (toReal f) x ^ 2) / 2 ^ Fintype.card ι := by
  rw [sum_sq_deriv_toReal_eq_card]
  rfl

lemma infl_eq_sum_fourier (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    infl f i = ∑ S ∈ univ.filter (fun S : Finset ι => i ∈ S), fourier (toReal f) S ^ 2 := by
  rw [infl_eq_sum, sum_sq_deriv, mul_div_cancel_left₀ _ two_pow_card_ne_zero, Finset.sum_filter]

lemma infl_pos_iff (f : (ι → ℤˣ) → ℤˣ) (i : ι) : 0 < infl f i ↔ i ∈ relSet f := by
  rw [infl, div_pos_iff_of_pos_right two_pow_card_pos, Nat.cast_pos, Finset.card_pos, mem_relSet,
    isRel_iff_exists_deriv]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, mem_supp.mp hx⟩, fun ⟨x, hx⟩ => ⟨x, mem_supp.mpr hx⟩⟩

/-- `φ` depends only on the coordinates in `J`. -/
def DependsOn (φ : (ι → ℤˣ) → ℝ) (J : Finset ι) : Prop :=
  ∀ x y : ι → ℤˣ, (∀ j ∈ J, x j = y j) → φ x = φ y

lemma rel_subset_of_dependsOn {φ : (ι → ℤˣ) → ℝ} {J : Finset ι} (h : DependsOn φ J) :
    rel φ ⊆ J := by
  intro j hj
  obtain ⟨x, hx⟩ := mem_rel.mp hj
  by_contra hjJ
  refine hx (h _ _ fun i hi => ?_)
  have hij : i ≠ j := fun h => hjJ (h ▸ hi)
  simp [flip, Function.update_of_ne hij]

lemma dependsOn_rel (φ : (ι → ℤˣ) → ℝ) : DependsOn φ (rel φ) := by
  intro x y hxy
  rw [fourier_expansion φ x, fourier_expansion φ y]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : fourier φ S = 0
  · rw [hS, zero_mul, zero_mul]
  · congr 1
    unfold chi
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hxy j (mem_rel_iff_occurs.mpr ⟨S, hj, hS⟩)]

/-! ### Sets given by equations `x_a x_b = ±1` -/

/-- The product `x_a x_b` is constant on `S`. -/
def Linked (S : Finset (ι → ℤˣ)) (a b : ι) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x a * x b = y a * y b

open Classical in
/-- The set given by all equations `x_a x_b = ±1` valid on `S`. -/
noncomputable def hull (S : Finset (ι → ℤˣ)) : Finset (ι → ℤˣ) :=
  univ.filter fun z => ∀ a b, Linked S a b → ∀ x ∈ S, z a * z b = x a * x b

open Classical in
/-- The blocks of `S`: the classes of linked indices. -/
noncomputable def blocks (S : Finset (ι → ℤˣ)) : Finset (Finset ι) :=
  univ.image fun a => univ.filter fun b => Linked S a b

/-- The number of independent equations `x_a x_b = ±1` valid on `S`. -/
noncomputable def eqCount (S : Finset (ι → ℤˣ)) : ℕ :=
  Fintype.card ι - (blocks S).card

open Classical in
/-- The indices used in the equations valid on `S`, i.e. the indices of nontrivial blocks. -/
noncomputable def eqIdx (S : Finset (ι → ℤˣ)) : Finset ι :=
  univ.filter fun a => ∃ b, b ≠ a ∧ Linked S a b

/-- `A` is a nonempty set given by equations `x_a x_b = ±1`. -/
def IsFlat (A : Finset (ι → ℤˣ)) : Prop := A.Nonempty ∧ hull A = A

/-- Change the signs of the coordinates in `B`. -/
def flipSet (B : Finset ι) (x : ι → ℤˣ) : ι → ℤˣ := fun j => if j ∈ B then -x j else x j

lemma units_mul_eq_mul_iff (p q r s : ℤˣ) : p * q = r * s ↔ p * r = q * s := by
  have key : ∀ p q r s : ℤˣ, p * q = r * s → p * r = q * s := by
    intro p q r s h
    calc p * r = p * q * (q * r) := by
          rw [mul_assoc, ← mul_assoc q, Int.units_mul_self, one_mul]
      _ = r * s * (q * r) := by rw [h]
      _ = q * s * (r * r) := by ac_rfl
      _ = q * s := by rw [Int.units_mul_self, mul_one]
  exact ⟨key p q r s, key p r q s⟩

lemma linked_refl (S : Finset (ι → ℤˣ)) (a : ι) : Linked S a a := fun x _ y _ => by
  rw [Int.units_mul_self, Int.units_mul_self]

lemma Linked.symm {S : Finset (ι → ℤˣ)} {a b : ι} (h : Linked S a b) : Linked S b a :=
  fun x hx y hy => by rw [mul_comm (x b), mul_comm (y b)]; exact h x hx y hy

lemma Linked.trans {S : Finset (ι → ℤˣ)} {a b c : ι} (h : Linked S a b) (h' : Linked S b c) :
    Linked S a c := fun x hx y hy =>
  (units_mul_eq_mul_iff _ _ _ _).mpr <|
    ((units_mul_eq_mul_iff _ _ _ _).mp (h x hx y hy)).trans
      ((units_mul_eq_mul_iff _ _ _ _).mp (h' x hx y hy))

lemma Linked.mono {S T : Finset (ι → ℤˣ)} {a b : ι} (h : Linked T a b) (hST : S ⊆ T) :
    Linked S a b := fun x hx y hy => h x (hST hx) y (hST hy)

lemma mem_hull {S : Finset (ι → ℤˣ)} {z : ι → ℤˣ} :
    z ∈ hull S ↔ ∀ a b, Linked S a b → ∀ x ∈ S, z a * z b = x a * x b := by
  unfold hull
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_hull_iff_of_mem {S : Finset (ι → ℤˣ)} {x₀ : ι → ℤˣ} (hx₀ : x₀ ∈ S) {z : ι → ℤˣ} :
    z ∈ hull S ↔ ∀ a b, Linked S a b → z a * x₀ a = z b * x₀ b := by
  rw [mem_hull]
  constructor
  · exact fun h a b hab => (units_mul_eq_mul_iff _ _ _ _).mp (h a b hab x₀ hx₀)
  · intro h a b hab x hx
    rw [← hab x₀ hx₀ x hx]
    exact (units_mul_eq_mul_iff _ _ _ _).mpr (h a b hab)

lemma subset_hull (S : Finset (ι → ℤˣ)) : S ⊆ hull S := fun z hz =>
  mem_hull.mpr fun _ _ hab x hx => hab z hz x hx

lemma linked_hull_iff {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) {a b : ι} :
    Linked (hull S) a b ↔ Linked S a b := by
  refine ⟨fun h => h.mono (subset_hull S), fun h z hz w hw => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hS
  rw [mem_hull.mp hz a b h x₀ hx₀, mem_hull.mp hw a b h x₀ hx₀]

lemma hull_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : hull (hull S) = hull S := by
  refine Finset.Subset.antisymm (fun z hz => mem_hull.mpr fun a b hab x hx => ?_) (subset_hull _)
  exact mem_hull.mp hz a b ((linked_hull_iff hS).mpr hab) x (subset_hull S hx)

lemma isFlat_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : IsFlat (hull S) :=
  ⟨hS.mono (subset_hull S), hull_hull hS⟩

lemma hull_mono {S T : Finset (ι → ℤˣ)} (hS : S.Nonempty) (hST : S ⊆ T) : hull S ⊆ hull T := by
  intro z hz
  refine mem_hull.mpr fun a b hab x hx => ?_
  obtain ⟨x₀, hx₀⟩ := hS
  rw [mem_hull.mp hz a b (hab.mono hST) x₀ hx₀]
  exact hab x₀ (hST hx₀) x hx

lemma hull_subset_of_isFlat {S A : Finset (ι → ℤˣ)} (hS : S.Nonempty) (hA : IsFlat A)
    (hSA : S ⊆ A) : hull S ⊆ A := fun _ hz => hA.2 ▸ hull_mono hS hSA hz

open Classical in
lemma mem_blocks {S : Finset (ι → ℤˣ)} {B : Finset ι} :
    B ∈ blocks S ↔ ∃ a, B = univ.filter fun b => Linked S a b := by
  unfold blocks
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

lemma mem_block_iff {S : Finset (ι → ℤˣ)} {B : Finset ι} (hB : B ∈ blocks S) {a b : ι}
    (ha : a ∈ B) : b ∈ B ↔ Linked S a b := by
  obtain ⟨c, rfl⟩ := mem_blocks.mp hB
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ⟨fun h => ha.symm.trans h, fun h => ha.trans h⟩

lemma exists_mem_blocks (S : Finset (ι → ℤˣ)) (a : ι) : ∃ B ∈ blocks S, a ∈ B := by
  classical
  exact ⟨_, mem_blocks.mpr ⟨a, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ a, linked_refl S a⟩⟩

lemma eq_of_mem_blocks {S : Finset (ι → ℤˣ)} {B B' : Finset ι} (hB : B ∈ blocks S)
    (hB' : B' ∈ blocks S) {a : ι} (ha : a ∈ B) (ha' : a ∈ B') : B = B' := by
  ext b
  rw [mem_block_iff hB ha, mem_block_iff hB' ha']

lemma nonempty_of_mem_blocks {S : Finset (ι → ℤˣ)} {B : Finset ι} (hB : B ∈ blocks S) :
    B.Nonempty := by
  classical
  obtain ⟨a, rfl⟩ := mem_blocks.mp hB
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, linked_refl S a⟩⟩

open Classical in
lemma filter_linked_eq_of_mem_blocks {S : Finset (ι → ℤˣ)} {B : Finset ι} (hB : B ∈ blocks S)
    {a : ι} (ha : a ∈ B) : (univ.filter fun b => Linked S a b) = B := by
  ext b
  rw [Finset.mem_filter, mem_block_iff hB ha]
  exact and_iff_right (Finset.mem_univ b)

lemma blocks_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : blocks (hull S) = blocks S := by
  unfold blocks
  refine Finset.image_congr fun a _ => ?_
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, linked_hull_iff hS]

lemma eqCount_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : eqCount (hull S) = eqCount S := by
  rw [eqCount, eqCount, blocks_hull hS]

lemma eqIdx_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : eqIdx (hull S) = eqIdx S := by
  ext a
  simp only [eqIdx, Finset.mem_filter, Finset.mem_univ, true_and, linked_hull_iff hS]

lemma eqCount_add_card_blocks (S : Finset (ι → ℤˣ)) :
    eqCount S + (blocks S).card = Fintype.card ι := by
  have h : (blocks S).card ≤ Fintype.card ι := by
    unfold blocks
    exact Finset.card_image_le.trans_eq Finset.card_univ
  unfold eqCount
  omega

lemma sum_card_blocks (S : Finset (ι → ℤˣ)) : ∑ B ∈ blocks S, B.card = Fintype.card ι := by
  classical
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_image (fun a => univ.filter fun b => Linked S a b)]
  refine Finset.sum_congr rfl fun B hB => ?_
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ha => filter_linked_eq_of_mem_blocks hB ha, fun h => ?_⟩
  rw [← h]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, linked_refl S a⟩

lemma eqCount_eq_sum (S : Finset (ι → ℤˣ)) :
    eqCount S = ∑ B ∈ blocks S, (B.card - 1) := by
  rw [Finset.sum_tsub_distrib _ fun B hB => Finset.card_pos.mpr (nonempty_of_mem_blocks hB),
    sum_card_blocks, ← Finset.card_eq_sum_ones]
  rfl

lemma mem_eqIdx {S : Finset (ι → ℤˣ)} {a : ι} : a ∈ eqIdx S ↔ ∃ b, b ≠ a ∧ Linked S a b := by
  unfold eqIdx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma card_hull {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) : (hull S).card = 2 ^ (blocks S).card := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  have hblk : ∀ a, (univ.filter fun b => Linked S a b) ∈ blocks S := fun a =>
    mem_blocks.mpr ⟨a, rfl⟩
  have hc : ∀ B : {B // B ∈ blocks S}, ∃ c, c ∈ B.1 := fun B => nonempty_of_mem_blocks B.2
  choose c hc using hc
  have hcb : ∀ a, Linked S a (c ⟨_, hblk a⟩) := fun a => (Finset.mem_filter.mp (hc ⟨_, hblk a⟩)).2
  have hbc : ∀ B : {B // B ∈ blocks S}, (⟨_, hblk (c B)⟩ : {B // B ∈ blocks S}) = B := fun B =>
    Subtype.ext (filter_linked_eq_of_mem_blocks B.2 (hc B))
  have hlink : ∀ a b, Linked S a b →
      (⟨_, hblk a⟩ : {B // B ∈ blocks S}) = ⟨_, hblk b⟩ := fun a b hab => by
    refine Subtype.ext (Finset.ext fun d => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hab.symm.trans, hab.trans⟩
  let e : {z // z ∈ hull S} ≃ ({B // B ∈ blocks S} → ℤˣ) :=
    { toFun := fun z B => z.1 (c B) * x₀ (c B)
      invFun := fun g => ⟨fun a => g ⟨_, hblk a⟩ * x₀ a,
        (mem_hull_iff_of_mem hx₀).mpr fun a b hab => by
          simp only [hlink a b hab, mul_assoc, Int.units_mul_self, mul_one]⟩
      left_inv := fun z => Subtype.ext <| funext fun a => by
        have h := (mem_hull_iff_of_mem hx₀).mp z.2 _ _ (hcb a)
        dsimp only
        rw [← h, mul_assoc, Int.units_mul_self, mul_one]
      right_inv := fun g => funext fun B => by
        simp only [hbc B, mul_assoc, Int.units_mul_self, mul_one] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_units_int,
    Fintype.card_coe]

lemma card_hull_mul {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) :
    (hull S).card * 2 ^ eqCount S = 2 ^ Fintype.card ι := by
  rw [card_hull hS, ← pow_add, add_comm, eqCount_add_card_blocks]

lemma flipSet_mem_hull {S : Finset (ι → ℤˣ)} {B : Finset ι} (hB : B ∈ blocks S)
    {x : ι → ℤˣ} (hx : x ∈ hull S) : flipSet B x ∈ hull S := by
  rw [mem_hull] at hx ⊢
  intro a b hab y hy
  have hiff : a ∈ B ↔ b ∈ B :=
    ⟨fun ha => (mem_block_iff hB ha).mpr hab, fun hb => (mem_block_iff hB hb).mpr hab.symm⟩
  unfold flipSet
  by_cases ha : a ∈ B
  · rw [if_pos ha, if_pos (hiff.mp ha), neg_mul_neg]
    exact hx a b hab y hy
  · rw [if_neg ha, if_neg (mt hiff.mpr ha)]
    exact hx a b hab y hy

lemma flip_mem_hull_iff {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) {j : ι} (hj : j ∉ eqIdx S)
    {x : ι → ℤˣ} : flip j x ∈ hull S ↔ x ∈ hull S := by
  obtain ⟨x₀, hx₀⟩ := hS
  rw [mem_hull_iff_of_mem hx₀, mem_hull_iff_of_mem hx₀]
  refine forall₂_congr fun a b => imp_congr_right fun hab => ?_
  rcases eq_or_ne a b with rfl | hne
  · exact iff_of_true rfl rfl
  have ha : a ≠ j := by
    rintro rfl
    exact hj (mem_eqIdx.mpr ⟨b, hne.symm, hab⟩)
  have hb : b ≠ j := by
    rintro rfl
    exact hj (mem_eqIdx.mpr ⟨a, hne, hab.symm⟩)
  rw [flip, Function.update_of_ne ha, Function.update_of_ne hb]

/-! ### Maximizers -/

/-- `f` has degree at most `d` and the maximal number `R_d` of relevant variables. -/
def IsMax (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) : Prop :=
  DegLE (toReal f) d ∧ (relSet f).card = R d

/-- The situation at the first degree `d = k + 1` where the formula fails:
`R_j + 2 = 3 · 2^{j-1}` for `1 ≤ j ≤ k` and `R_d ≥ 3 · 2^k - 1`. -/
structure Setting (k : ℕ) : Prop where
  one_le : 1 ≤ k
  formula : ∀ j, 1 ≤ j → j ≤ k → R j + 2 = 3 * 2 ^ (j - 1)
  bad : 3 * 2 ^ k ≤ R (k + 1) + 1

end MaximalRelevantVariables
end MRV_File_Cube

-- === FILE: NumericCore.lean ===
section MRV_File_NumericCore


/-!
# The arithmetic of Sections 6 and 7

The inequalities collected in Sections 4–6 are incompatible. Here `k = d - 1`, `c` is the number
of independent equations, `s = k - c`, `m = 2^c`, `r = 2^k Inf_i(f)`, `h = R(P)`, `N = R_d`,
`Rk = R_k`, and `g` is the least size of a set of indices meeting every term of degree `d`.
For the columns `y ∈ C = [N] \ Z` we use `dd y = d_y`, `t y = t_y` and `inf y = Inf_y(f)`, and
`D ⊆ C` is the union of the sets `R(D_{i_j} f) \ Z`.
-/


namespace MaximalRelevantVariables

open Finset

namespace NumericCore

lemma two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

lemma one_add_le_two_rpow {t : ℝ} (ht : 0 ≤ t) : 1 + 2 * t / 3 ≤ (2 : ℝ) ^ t := by
  rw [Real.rpow_def_of_pos two_pos]
  nlinarith [Real.add_one_le_exp (Real.log 2 * t), two_thirds_lt_log_two,
    mul_le_mul_of_nonneg_right two_thirds_lt_log_two.le ht]

lemma two_rpow_tangent (A x : ℝ) :
    (2 : ℝ) ^ A * (1 + (x - A) * Real.log 2) ≤ (2 : ℝ) ^ x := by
  have h1 : (2 : ℝ) ^ x = 2 ^ A * 2 ^ (x - A) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [h1]
  gcongr
  rw [Real.rpow_def_of_pos two_pos]
  linarith [Real.add_one_le_exp (Real.log 2 * (x - A))]

lemma card_mul_two_rpow_le {ι : Type*} (J : Finset ι) (x : ι → ℝ) {A : ℝ}
    (hA : J.card * A ≤ ∑ y ∈ J, x y) : J.card * (2 : ℝ) ^ A ≤ ∑ y ∈ J, (2 : ℝ) ^ x y := by
  have h := Finset.sum_le_sum fun y (_ : y ∈ J) => two_rpow_tangent A (x y)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < (2 : ℝ) ^ A := Real.rpow_pos_of_pos two_pos A
  nlinarith [mul_nonneg hpos.le (mul_nonneg (sub_nonneg.mpr hA) hlog.le)]

lemma two_rpow_ge_shift {t₀ t : ℝ} (h : t₀ ≤ t) :
    (2 : ℝ) ^ t₀ * (1 + 2 * (t - t₀) / 3) ≤ 2 ^ t := by
  have h1 : (2 : ℝ) ^ t = 2 ^ t₀ * 2 ^ (t - t₀) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [h1]
  gcongr
  exact one_add_le_two_rpow (by linarith)

lemma lt_two_rpow (x : ℝ) : x < (2 : ℝ) ^ x := by
  rcases le_or_gt x 0 with hx | hx
  · linarith [Real.rpow_pos_of_pos two_pos x]
  · have h1 : (2 : ℝ) ^ x = 2 ^ (x / 2) * 2 ^ (x / 2) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have h2 := one_add_le_two_rpow (t := x / 2) (by linarith)
    rw [h1]
    nlinarith [sq_nonneg (x / 3 - 1 / 2), mul_le_mul h2 h2 (by positivity) (by positivity)]

lemma two_mul_le_two_rpow {r : ℝ} (hr : 2 ≤ r) : 2 * r ≤ (2 : ℝ) ^ r := by
  have h := two_rpow_ge_shift hr
  rw [Real.rpow_two] at h
  nlinarith

lemma le_two_rpow_of_pow {c x : ℝ} {n : ℕ} (hn : n ≠ 0) (hc : 0 ≤ c)
    (h : c ^ n ≤ 2 ^ (x * n)) : c ≤ 2 ^ x := by
  rw [Real.rpow_mul_natCast (by norm_num)] at h
  exact (pow_le_pow_iff_left₀ hc (by positivity) hn).mp h

lemma mul_two_rpow_mono {x y r : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hr : 0 ≤ r) :
    x * (2 : ℝ) ^ (r * x) ≤ y * (2 : ℝ) ^ (r * y) := by
  apply mul_le_mul hxy _ (by positivity) (by linarith)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hxy hr)

lemma lt_of_lt_two_pow {x : ℝ} {G n : ℕ} (h : x < 2 ^ G) (hx : (2 : ℝ) ^ n ≤ x) : n < G := by
  by_contra! hGn
  have : (2 : ℝ) ^ G ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hGn
  linarith

lemma final_contra {k G j : ℕ} {x : ℝ} (h13 : ((k : ℝ) + 3) ^ 2 < 2 ^ G)
    (h1 : (2 : ℝ) ^ x < 2 ^ j * (k + 1)) (h2 : (G : ℝ) + 2 * j < 2 * x) : False := by
  have e1 : ((2 : ℝ) ^ x) ^ 2 = 2 ^ (2 * x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have h3 : (2 : ℝ) ^ (((G + 2 * j : ℕ) : ℝ)) < 2 ^ (2 * x) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
  rw [Real.rpow_natCast, pow_add, pow_mul'] at h3
  have h4 : ((2 : ℝ) ^ x) ^ 2 < (2 ^ j * (k + 1)) ^ 2 := by gcongr
  have hj : (0 : ℝ) < (2 ^ j) ^ 2 := by positivity
  have hk : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 3) ^ 2 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h5 : (2 : ℝ) ^ G * (2 ^ j) ^ 2 < (2 ^ j) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
    calc (2 : ℝ) ^ G * (2 ^ j) ^ 2 < 2 ^ (2 * x) := h3
      _ = ((2 : ℝ) ^ x) ^ 2 := e1.symm
      _ < (2 ^ j * (k + 1)) ^ 2 := h4
      _ = (2 ^ j) ^ 2 * ((k : ℝ) + 1) ^ 2 := by ring
  linarith [h5, mul_lt_mul_of_pos_right h13 hj, mul_le_mul_of_nonneg_right hk hj.le]

lemma sum_ge_of_inv {ι : Type*} (J : Finset ι) (d : ι → ℝ) (hd : ∀ y ∈ J, 0 < d y) (μ : ℝ) :
    2 * μ * J.card - μ ^ 2 * ∑ y ∈ J, 1 / d y ≤ ∑ y ∈ J, d y := by
  have key : ∀ y ∈ J, 2 * μ - μ ^ 2 * (1 / d y) ≤ d y := by
    intro y hy
    have hdy := hd y hy
    have e : 2 * μ - μ ^ 2 * (1 / d y) = d y - (d y - μ) ^ 2 / d y := by
      field_simp; ring
    rw [e]
    linarith [div_nonneg (sq_nonneg (d y - μ)) hdy.le]
  calc 2 * μ * J.card - μ ^ 2 * ∑ y ∈ J, 1 / d y
      = ∑ y ∈ J, (2 * μ - μ ^ 2 * (1 / d y)) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ y ∈ J, d y := Finset.sum_le_sum key

lemma inv_sum_ge {ι : Type*} (J : Finset ι) (d : ι → ℝ) (hd : ∀ y ∈ J, 0 < d y) (ν : ℝ) :
    2 * ν * J.card - ν ^ 2 * ∑ y ∈ J, d y ≤ ∑ y ∈ J, 1 / d y := by
  have key : ∀ y ∈ J, 2 * ν - ν ^ 2 * d y ≤ 1 / d y := by
    intro y hy
    have hdy := hd y hy
    have e : 2 * ν - ν ^ 2 * d y = 1 / d y - (1 - ν * d y) ^ 2 / d y := by
      field_simp; ring
    rw [e]
    linarith [div_nonneg (sq_nonneg (1 - ν * d y)) hdy.le]
  calc 2 * ν * J.card - ν ^ 2 * ∑ y ∈ J, d y
      = ∑ y ∈ J, (2 * ν - ν ^ 2 * d y) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ y ∈ J, 1 / d y := Finset.sum_le_sum key

lemma column_bound {α : Type*} (k c : ℕ) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (J : Finset α) (dd t : α → ℕ) (inf : α → ℝ)
    (hinfy : ∀ y ∈ J, r ≤ 2 ^ k * inf y) (hdd : ∀ y ∈ J, 1 ≤ dd y)
    (hdt : ∀ y ∈ J, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y)
    (hJ : ∑ y ∈ J, inf y / dd y ≤ σ) :
    J.card * (2 : ℝ) ^ (r * J.card / (2 ^ k * σ)) * 2 ^ c ≤
      2 ^ (k + 1) * ∑ y ∈ J, (t y : ℝ) := by
  have hK : (0 : ℝ) < 2 ^ k := by positivity
  have hdpos : ∀ y ∈ J, (0 : ℝ) < dd y := fun y hy => Nat.cast_pos.mpr (hdd y hy)
  have h1 : r / 2 ^ k * ∑ y ∈ J, 1 / (dd y : ℝ) ≤ σ := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun y hy => ?_) hJ
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ (hdpos y hy).le
    rw [div_le_iff₀ hK]
    linarith [hinfy y hy]
  have h2 := sum_ge_of_inv J (fun y => (dd y : ℝ)) hdpos (r * J.card / (2 ^ k * σ))
  have h3 : (r * J.card / (2 ^ k * σ)) ^ 2 * ∑ y ∈ J, 1 / (dd y : ℝ) ≤
      J.card * (r * J.card / (2 ^ k * σ)) := by
    have e : (r * J.card / (2 ^ k * σ)) ^ 2 * ∑ y ∈ J, 1 / (dd y : ℝ) =
        (J.card * (r * J.card / (2 ^ k * σ)) / σ) * (r / 2 ^ k * ∑ y ∈ J, 1 / (dd y : ℝ)) := by
      field_simp
    rw [e]
    have hnn : 0 ≤ J.card * (r * J.card / (2 ^ k * σ)) / σ := by positivity
    calc (J.card * (r * J.card / (2 ^ k * σ)) / σ) * (r / 2 ^ k * ∑ y ∈ J, 1 / (dd y : ℝ))
        ≤ (J.card * (r * J.card / (2 ^ k * σ)) / σ) * σ := mul_le_mul_of_nonneg_left h1 hnn
      _ = J.card * (r * J.card / (2 ^ k * σ)) := by field_simp
  have h4 : J.card * (r * J.card / (2 ^ k * σ)) ≤ ∑ y ∈ J, (dd y : ℝ) := by
    linarith
  have h5 := card_mul_two_rpow_le J (fun y => (dd y : ℝ)) h4
  simp only [Real.rpow_natCast] at h5
  have h6 : (∑ y ∈ J, (2 : ℝ) ^ dd y) * 2 ^ c ≤ 2 ^ (k + 1) * ∑ y ∈ J, (t y : ℝ) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum hdt
  calc J.card * (2 : ℝ) ^ (r * J.card / (2 ^ k * σ)) * 2 ^ c
      ≤ (∑ y ∈ J, (2 : ℝ) ^ dd y) * 2 ^ c := by gcongr
    _ ≤ _ := h6

lemma aux_pow_one (k : ℕ) (hk : 4 ≤ k) : 20 * k + 9 ≤ 9 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma aux_pow_two (k : ℕ) (hk : 4 ≤ k) : 10 * k ^ 2 ≤ 9 * 2 ^ k + k + 12 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_pow_one n hn
    rw [pow_succ 2 n]; nlinarith

lemma le_two_pow_of_le {m : ℝ} {c n : ℕ} (hm : m = 2 ^ c) (hc : n ≤ c) : (2 : ℝ) ^ n ≤ m :=
  hm ▸ pow_le_pow_right₀ (by norm_num) hc

lemma case_two (k c G : ℕ) (r h m : ℝ) (hck : c + 2 = k) (hk : 4 ≤ k)
    (hm : m = 2 ^ c) (hh : h ≤ 4 * r)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ G)
    (h19 : 5 / 4 * (2 : ℝ) ^ (5 / 2 * r) ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 21 - 3 * m + 5 * (m - 1) * G ≤ r * (8 * m + 4)) : False := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hG6 : (6 : ℝ) ≤ G := by
    exact_mod_cast lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hm4 : 4 ≤ m := by
    have := le_two_pow_of_le hm (show 2 ≤ c by omega); norm_num at this; linarith
  have hr1 : 12 / 5 < r := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 6)]
  have hE := two_rpow_ge_shift (t₀ := 5) (t := 5 / 2 * r) (by linarith)
  norm_num at hE
  have hck' : (c : ℝ) + 2 = k := by exact_mod_cast hck
  have hE8 : (2 : ℝ) ^ (5 / 2 * r) < 2 ^ 3 * (k + 1) := by
    norm_num; nlinarith
  have hGr : (G : ℝ) + 2 * (3 : ℕ) < 2 * (5 / 2 * r) := by
    by_contra! hcon
    push_cast at hcon
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G + 6 - 5 * r),
      mul_pos (by linarith : (0 : ℝ) < r - 12 / 5) (by linarith : (0 : ℝ) < 17 * m - 29)]
  exact final_contra hG hE8 hGr

lemma case_three (k c G : ℕ) (r h m : ℝ) (hck : c + 3 = k) (hk : 4 ≤ k)
    (hm : m = 2 ^ c) (hh : h ≤ 6 * r)
    (hinf : ((3 : ℝ) * 2 ^ k - 1) * r ≤ (k + 1) * 2 ^ k)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ G)
    (h19 : 11 / 8 * (2 : ℝ) ^ (11 / 4 * r) ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 9 * m + 21 + 5 * (m - 1) * G ≤ r * (18 * m + 2)) : False := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hG6 : (6 : ℝ) ≤ G := by
    exact_mod_cast lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hm2 : 2 ≤ m := by
    have := le_two_pow_of_le hm (show 1 ≤ c by omega); norm_num at this; linarith
  have hr1 : 9 / 5 < r := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 6)]
  have hk5 : 5 ≤ k := by
    by_contra! hk5
    obtain rfl : k = 4 := by omega
    norm_num at hinf
    linarith
  have hk5' : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hG7 : (7 : ℝ) ≤ G := by
    exact_mod_cast lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hm4 : 4 ≤ m := by
    have := le_two_pow_of_le hm (show 2 ≤ c by omega); norm_num at this; linarith
  have hr2 : 24 / 11 < r := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 7)]
  have h45 : (45 : ℝ) ≤ 2 ^ ((11 : ℝ) / 2) :=
    le_two_rpow_of_pow (n := 2) two_ne_zero (by norm_num) (by norm_num)
  have hE : 2 ^ ((11 : ℝ) / 2) * (1 + 2 * (11 / 4 * r - 11 / 2) / 3) ≤ (2 : ℝ) ^ (11 / 4 * r) :=
    two_rpow_ge_shift (by linarith)
  have hck' : (c : ℝ) + 3 = k := by exact_mod_cast hck
  have hE9 : (2 : ℝ) ^ (11 / 4 * r) + 9 ≤ 8 * (k + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right h45
      (by linarith : (0 : ℝ) ≤ 1 + 2 * (11 / 4 * r - 11 / 2) / 3)]
  have hE64 : (2 : ℝ) ^ (6 : ℝ) < 2 ^ (11 / 4 * r) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  norm_num at hE64
  have hk9 : 9 ≤ k := by
    by_contra! hk9
    have : (k : ℝ) ≤ 8 := by exact_mod_cast (by omega : k ≤ 8)
    linarith
  have hm64 : 64 ≤ m := by
    have := le_two_pow_of_le hm (show 6 ≤ c by omega); norm_num at this; linarith
  have hr3 : 7 / 3 ≤ r := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 7)]
  have hGr : (G : ℝ) + 2 * (3 : ℕ) < 2 * (11 / 4 * r) := by
    by_contra! hcon
    push_cast at hcon
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1)
        (by linarith : (0 : ℝ) ≤ G + 6 - 11 / 2 * r),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r - 7 / 3) (by linarith : (0 : ℝ) ≤ 19 / 2 * m - 59 / 2)]
  exact final_contra hG (by norm_num; linarith) hGr

lemma case_four (k c G : ℕ) (r h m : ℝ) (hck : c + 4 = k) (hc : 1 ≤ c)
    (hm : m = 2 ^ c) (hr : 3 / 2 ≤ r) (hr2 : r ≤ 16) (hh : h ≤ 8 * r)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ G)
    (h19 : 23 / 16 * (2 : ℝ) ^ (23 / 8 * r) ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 33 * m + 21 + 5 * (m - 1) * G ≤ r * (28 * m + 1)) : False := by
  have hk5' : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
  have hG7 : (7 : ℝ) ≤ G := by
    exact_mod_cast lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hm2 : 2 ≤ m := by
    have := le_two_pow_of_le hm hc; norm_num at this; linarith
  have hr1 : 48 / 23 < r := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 7)]
  have h48 : (48 : ℝ) ≤ 2 ^ ((23 : ℝ) / 4) :=
    le_two_rpow_of_pow (n := 4) (by norm_num) (by norm_num) (by norm_num)
  have hE : 2 ^ ((23 : ℝ) / 4) * (1 + 2 * (23 / 8 * r - 23 / 4) / 3) ≤ (2 : ℝ) ^ (23 / 8 * r) :=
    two_rpow_ge_shift (by linarith)
  have hck' : (c : ℝ) + 4 = k := by exact_mod_cast hck
  have hE9 : (2 : ℝ) ^ (23 / 8 * r) + 9 ≤ 8 * (k + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right h48
      (by linarith : (0 : ℝ) ≤ 1 + 2 * (23 / 8 * r - 23 / 4) / 3)]
  have hE64 : (2 : ℝ) ^ (6 : ℝ) < 2 ^ (23 / 8 * r) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  norm_num at hE64
  have hk9 : 9 ≤ k := by
    by_contra! hk9
    have : (k : ℝ) ≤ 8 := by exact_mod_cast (by omega : k ≤ 8)
    linarith
  have hm32 : 32 ≤ m := by
    have := le_two_pow_of_le hm (show 5 ≤ c by omega); norm_num at this; linarith
  have hGr : (G : ℝ) + 2 * (3 : ℕ) < 2 * (23 / 8 * r) := by
    by_contra! hcon
    push_cast at hcon
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1)
        (by linarith : (0 : ℝ) ≤ G + 6 - 23 / 4 * r),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by linarith : (0 : ℝ) ≤ m - 32)]
  exact final_contra hG (by norm_num; linarith) hGr

lemma aux_pow_three (s : ℕ) (hs : 5 ≤ s) : 80 * s ≤ 12 * 2 ^ s + 125 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma aux_pow_four (s : ℕ) (hs : 5 ≤ s) : 5 * s ^ 2 < 3 * 2 ^ s + 10 + 5 * s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_pow_three n hn
    rw [pow_succ 2 n]; nlinarith

lemma aux_pow_five (s : ℕ) (hs : 5 ≤ s) : 40 * s ^ 2 + 205 < 12 * 2 ^ s + 165 * s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_pow_three n hn
    rw [pow_succ 2 n]; nlinarith

lemma aux_pow_six (s : ℕ) (hs : 6 ≤ s) : 40 * s ≤ 3 * 2 ^ s + 80 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma aux_pow_seven' (s : ℕ) (hs : 6 ≤ s) : 20 * s ^ 2 + 70 < 3 * 2 ^ s + 100 * s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_pow_six n hn
    rw [pow_succ 2 n]; nlinarith

lemma aux_pow_seven (s : ℕ) (hs : 5 ≤ s) : 20 * s ^ 2 + 70 < 3 * 2 ^ s + 100 * s := by
  rcases Nat.eq_or_lt_of_le hs with rfl | hs6
  · norm_num
  · exact aux_pow_seven' s hs6

set_option maxHeartbeats 800000 in
lemma large_common (k c s : ℕ) (r h m P G : ℝ) (hcs : c + s = k) (hs : 5 ≤ s)
    (hm2 : 2 ≤ m) (hm : m = 2 ^ c) (hP : P = 2 ^ s) (hr : 3 / 2 ≤ r) (hh : h ≤ 2 * s * r)
    (hG6 : 6 ≤ G)
    (h19 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * G) :
    (2 : ℝ) ^ ((3 - 2 / P) * r) < 2 ^ 3 * (k + 1) ∧ 4 * h < m := by
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP32 : 32 ≤ P := by
    have := le_two_pow_of_le hP hs; norm_num at this; linarith
  have hr0 : 0 < r := by linarith
  have hrP0 : 0 ≤ r / P := by positivity
  have hrP : r / P ≤ r / 32 := div_le_div_of_nonneg_left hr0.le (by norm_num) hP32
  have hB2 : 3 * P + 10 + 12 * r - 8 * (r / P) ≤ 5 * h := by
    have h1 : m * (3 * P + 10 + 12 * r - 8 * (r / P)) ≤ m * (5 * h) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 6),
        mul_nonneg hrP0 (by linarith : (0 : ℝ) ≤ m - 2)]
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hpoly : 5 * (s : ℝ) ^ 2 < 3 * P + 10 + 5 * s := by
    rw [hP]; exact_mod_cast aux_pow_four s hs
  have h2r : (s : ℝ) < 2 * r := by
    by_contra! hcon
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 2 * r) (by linarith : (0 : ℝ) ≤ s - 1)]
  have ha : 47 / 16 ≤ 3 - 2 / P := by
    have : 2 / P ≤ 2 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP32
    linarith
  have hsq : (2 : ℝ) ^ (2 * r + 2) = 2 ^ r * 2 ^ r * 2 ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; ring_nf
  have hE1 : (2 : ℝ) ^ (2 * r + 2) ≤ 2 ^ ((3 - 2 / P) * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hE2 : 512 / 9 * (r - 1) ^ 2 ≤ (2 : ℝ) ^ (2 * r + 2) := by
    have h1 := two_rpow_ge_shift (t₀ := 5 / 2) (t := r) (by linarith)
    have h2 : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = 32 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h4 : 0 ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + 2 * (r - 5 / 2) / 3) := by
      have : 0 ≤ 1 + 2 * (r - 5 / 2) / 3 := by linarith
      positivity
    have h5 := mul_le_mul h1 h1 h4 (by positivity)
    have h6 : (2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + 2 * (r - 5 / 2) / 3) *
        ((2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + 2 * (r - 5 / 2) / 3)) =
        32 * (1 + 2 * (r - 5 / 2) / 3) ^ 2 := by
      rw [← h2]; ring
    rw [h6] at h5
    rw [hsq]
    nlinarith
  have hck : (c : ℝ) + s = k := by exact_mod_cast hcs
  have hE8 : (2 : ℝ) ^ ((3 - 2 / P) * r) < 2 ^ 3 * (k + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ 2 ^ ((3 - 2 / P) * r)),
      mul_lt_mul_of_pos_right h2r (by linarith : (0 : ℝ) < 10 * r - 8), sq_nonneg (r - 79 / 40)]
  have hk : 4 * r + 2 < (k : ℝ) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r - 5 / 2)
      (by linarith : (0 : ℝ) ≤ 512 * r - 32)]
  have hc' : 2 * r + 2 < (c : ℝ) := by linarith
  have h2rr : 2 * r ≤ (2 : ℝ) ^ r := two_mul_le_two_rpow (by linarith)
  have hm' : (2 : ℝ) ^ (2 * r + 2) < m := by
    rw [hm, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc'
  have hrr : 16 * r ^ 2 ≤ (2 : ℝ) ^ (2 * r + 2) := by
    rw [hsq]
    nlinarith [mul_le_mul h2rr h2rr (by linarith) (by positivity)]
  refine ⟨hE8, ?_⟩
  nlinarith [mul_lt_mul_of_pos_right h2r hr0]

lemma g_bound (r h m P G : ℝ) (hr2 : r ≤ P) (hP : 0 < P) (hGh : G ≤ h)
    (hm : 0 < m) (hhm : 4 * h < m)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * G) :
    G < h - 3 * P / 5 - 12 * r / 5 + 13 / 4 := by
  have hrP : r / P ≤ 1 := (div_le_one hP).mpr hr2
  by_contra! hcon
  nlinarith [mul_le_mul_of_nonneg_left hcon hm.le]

lemma large_le (k s g : ℕ) (r h m P : ℝ) (hs : 5 ≤ s)
    (hP : P = 2 ^ s) (hrs : r ≤ s) (hr2 : r ≤ P) (hh : h ≤ 2 * s * r)
    (hgh : (g : ℝ) - 2 ≤ h) (hg : 2 ≤ g) (hm : 0 < m)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1))
    (hE : (2 : ℝ) ^ ((3 - 2 / P) * r) < 2 ^ 3 * (k + 1)) (hhm : 4 * h < m)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * (g - 2)) : False := by
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP32 : 32 ≤ P := by
    have := le_two_pow_of_le hP hs; norm_num at this; linarith
  have hP0 : 0 < P := by linarith
  have hgb := g_bound r h m P (g - 2) hr2 hP0 hgh hm hhm h20
  have hpoly : 40 * (s : ℝ) ^ 2 + 205 < 12 * P + 165 * s := by
    rw [hP]; exact_mod_cast aux_pow_five s hs
  have hrP : r / P ≤ s / 32 :=
    (div_le_div_of_nonneg_right hrs hP0.le).trans
      (div_le_div_of_nonneg_left (by linarith) (by norm_num) hP32)
  have e : (3 - 2 / P) * r = 3 * r - 2 * (r / P) := by ring
  have hg1 : ((g - 1 : ℕ) : ℝ) = g - 1 := by rw [Nat.cast_sub (by omega)]; simp
  refine final_contra (j := 3) hG hE ?_
  rw [hg1, e]
  push_cast
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - r) (by linarith : (0 : ℝ) ≤ 2 * s - 42 / 5)]

lemma r_lt_two_s (s : ℕ) (r h P b : ℝ) (hs : 5 ≤ s) (hP : P = 2 ^ s) (hh : h ≤ 2 * s * r)
    (hb : b * 2 ^ (r * b) ≤ 2 * h) (hbP : 3 / 5 + (12 * r / 5 - 3) / P < b) : r < 2 * s := by
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP0 : 0 < P := by rw [hP]; positivity
  by_contra! h2s
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < (12 * r / 5 - 3) / P := div_pos (by linarith) hP0
  have hPu : P * ((12 * r / 5 - 3) / P) = 12 * r / 5 - 3 := by field_simp
  have h1 := mul_two_rpow_mono (x := 3 / 5 + (12 * r / 5 - 3) / P) (by positivity) hbP.le hr0.le
  have h2 : (2 : ℝ) ^ (r * (3 / 5 + (12 * r / 5 - 3) / P)) =
      2 ^ (3 * r / 5) * 2 ^ (r * ((12 * r / 5 - 3) / P)) := by
    rw [← Real.rpow_add two_pos]; ring_nf
  have h3 := lt_two_rpow (r * ((12 * r / 5 - 3) / P))
  have h4 : 2 * P ≤ (2 : ℝ) ^ (3 * r / 5) := by
    have : (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ)) ≤ 2 ^ (3 * r / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast, pow_succ, ← hP] at this; linarith
  have h5 : 3 / 5 * (2 * P) * (r * ((12 * r / 5 - 3) / P)) ≤
      (3 / 5 + (12 * r / 5 - 3) / P) * 2 ^ (3 * r / 5) *
        2 ^ (r * ((12 * r / 5 - 3) / P)) :=
    mul_le_mul (mul_le_mul (by linarith) h4 (by positivity) (by positivity)) h3.le
      (by positivity) (by positivity)
  have h6 : 6 / 5 * r * (12 * r / 5 - 3) ≤ 4 * s * r := by
    rw [mul_assoc _ (2 ^ (3 * r / 5) : ℝ), ← h2] at h5
    have e : 3 / 5 * (2 * P) * (r * ((12 * r / 5 - 3) / P)) =
        6 / 5 * r * (P * ((12 * r / 5 - 3) / P)) := by ring
    rw [e, hPu] at h5
    linarith
  nlinarith [mul_pos hr0 (show (0 : ℝ) < 72 / 25 * r - 18 / 5 - 4 * s by linarith)]

lemma large_gt_final (k c s g : ℕ) (r h m P : ℝ) (hcs : c + s = k) (hs : 5 ≤ s)
    (hP : P = 2 ^ s) (hrs : (s : ℝ) < r) (hr2s : r < 2 * s) (hr2 : r ≤ P)
    (hh : h ≤ 2 * s * r) (hgh : (g : ℝ) - 2 ≤ h) (hg : 2 ≤ g) (hm : 0 < m) (hhm : 4 * h < m)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1))
    (hX : 19 / 16 * (2 : ℝ) ^ (19 / 5 * r) ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * (g - 2)) : False := by
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP0 : 0 < P := by rw [hP]; positivity
  have hr0 : 0 < r := by linarith
  have hgb := g_bound r h m P (g - 2) hr2 hP0 hgh hm hhm h20
  have hpoly : 20 * (s : ℝ) ^ 2 + 70 < 3 * P + 100 * s := by
    rw [hP]; exact_mod_cast aux_pow_seven s hs
  have h2r : 2 * r ≤ (2 : ℝ) ^ r := two_mul_le_two_rpow (by linarith)
  have hX1 : (2 : ℝ) ^ (3 * r) ≤ 2 ^ (19 / 5 * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hX2 : (2 : ℝ) ^ (3 * r) = (2 ^ r) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have hX3 : 20 * r ^ 2 < (2 : ℝ) ^ (19 / 5 * r) := by
    have : (2 * r) ^ 3 ≤ ((2 : ℝ) ^ r) ^ 3 := pow_le_pow_left₀ (by linarith) h2r 3
    nlinarith [mul_pos (pow_pos hr0 2) (by linarith : (0 : ℝ) < 2 * r - 5)]
  have hck : (c : ℝ) + s = k := by exact_mod_cast hcs
  have hX4 : (2 : ℝ) ^ (19 / 5 * r) < 2 ^ 4 * (k + 1) := by
    norm_num
    nlinarith [mul_lt_mul_of_pos_right hrs hr0, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hg1 : ((g - 1 : ℕ) : ℝ) = g - 1 := by rw [Nat.cast_sub (by omega)]; simp
  refine final_contra (j := 4) hG hX4 ?_
  rw [hg1]
  push_cast
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 5) (by linarith : (0 : ℝ) ≤ 2 * s - r)]

lemma subset_columns {α : Type*} (k c : ℕ) (r h : ℝ) (hk : 4 ≤ k) (hr5 : 5 < r)
    (hh2 : h < 2 * r ^ 2) (C D : Finset α) (hDC : D ⊆ C) (dd t : α → ℕ) (inf : α → ℝ)
    (hCcard : 47 / 16 * (2 : ℝ) ^ k ≤ C.card) (hDcard : 9 / 16 * (2 : ℝ) ^ k ≤ D.card)
    (hsum : ∑ y ∈ C, inf y / dd y ≤ 1)
    (hinfy : ∀ y ∈ C, r ≤ 2 ^ k * inf y)
    (hdd : ∀ y ∈ C, 1 ≤ dd y)
    (hdt : ∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y)
    (hDt : ∑ y ∈ D, (t y : ℝ) ≤ 2 ^ c * h) :
    19 / 16 * (2 : ℝ) ^ (19 / 5 * r) * 2 ^ c ≤ ∑ y ∈ C, (t y : ℝ) := by
  classical
  have hr0 : 0 < r := by linarith
  have hk16 : (2 : ℝ) ^ k = 16 * 2 ^ (k - 4) := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hJn : 9 * 2 ^ (k - 4) ≤ D.card := by
    have : ((9 * 2 ^ (k - 4) : ℕ) : ℝ) ≤ D.card := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨J, hJD, hJcard⟩ := Finset.exists_subset_card_eq hJn
  have hJC : J ⊆ C := hJD.trans hDC
  have hJcard' : (J.card : ℝ) = 9 / 16 * 2 ^ k := by
    rw [hJcard, hk16]; push_cast; ring
  have htn : ∀ y, (0 : ℝ) ≤ t y := fun y => Nat.cast_nonneg _
  have hJt : ∑ y ∈ J, (t y : ℝ) ≤ 2 ^ c * h :=
    (Finset.sum_le_sum_of_subset_of_nonneg hJD (fun y _ _ => htn y)).trans hDt
  have hbig : 64 / 9 * r ^ 2 ≤ (2 : ℝ) ^ (3 / 2 * r) := by
    have h1 : (40 / 3 : ℝ) ≤ 2 ^ ((15 : ℝ) / 4) :=
      le_two_rpow_of_pow (n := 4) (by norm_num) (by norm_num) (by norm_num)
    have h2 := two_rpow_ge_shift (t₀ := 15 / 4) (t := 3 / 4 * r) (by linarith)
    have h3 : 8 / 3 * r ≤ (2 : ℝ) ^ (3 / 4 * r) := by
      nlinarith [mul_le_mul_of_nonneg_right h1
        (by linarith : (0 : ℝ) ≤ 1 + 2 * (3 / 4 * r - 15 / 4) / 3)]
    have h4 : (2 : ℝ) ^ (3 / 2 * r) = (2 ^ (3 / 4 * r)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    rw [h4]
    nlinarith [mul_le_mul h3 h3 (by positivity) (by positivity)]
  have hJ38 : 3 / 8 ≤ ∑ y ∈ J, inf y / dd y := by
    by_contra! hlt
    have hcb := column_bound k c hr0 (by norm_num : (0 : ℝ) < 3 / 8) J dd t inf
      (fun y hy => hinfy y (hJC hy)) (fun y hy => hdd y (hJC hy))
      (fun y hy => hdt y (hJC hy)) hlt.le
    rw [hJcard'] at hcb
    have e : r * (9 / 16 * 2 ^ k) / (2 ^ k * (3 / 8)) = 3 / 2 * r := by
      field_simp; ring
    rw [e] at hcb
    have h1 : 9 / 16 * 2 ^ k * (2 : ℝ) ^ (3 / 2 * r) * 2 ^ c ≤ 2 * 2 ^ k * 2 ^ c * h := by
      calc 9 / 16 * 2 ^ k * (2 : ℝ) ^ (3 / 2 * r) * 2 ^ c
          ≤ 2 ^ (k + 1) * ∑ y ∈ J, (t y : ℝ) := hcb
        _ ≤ 2 ^ (k + 1) * (2 ^ c * h) := by gcongr
        _ = 2 * 2 ^ k * 2 ^ c * h := by ring
    have hKc : (0 : ℝ) < 2 ^ k * 2 ^ c := by positivity
    nlinarith [mul_pos hKc (show (0 : ℝ) < 9 / 16 * 2 ^ (3 / 2 * r) - 2 * h by nlinarith)]
  have hCJ : ∑ y ∈ C \ J, inf y / dd y ≤ 5 / 8 := by
    have := Finset.sum_sdiff hJC (f := fun y => inf y / dd y)
    linarith
  have hCJcard : 19 / 8 * (2 : ℝ) ^ k ≤ (C \ J).card := by
    rw [Finset.card_sdiff_of_subset hJC, Nat.cast_sub (Finset.card_le_card hJC), hJcard']
    linarith
  have hsd : ∀ y ∈ C \ J, y ∈ C := fun y hy => Finset.sdiff_subset hy
  have hcb := column_bound k c hr0 (by norm_num : (0 : ℝ) < 5 / 8) (C \ J) dd t inf
    (fun y hy => hinfy y (hsd y hy)) (fun y hy => hdd y (hsd y hy))
    (fun y hy => hdt y (hsd y hy)) hCJ
  have hmono : 19 / 8 * 2 ^ k * (2 : ℝ) ^ (19 / 5 * r) ≤
      (C \ J).card * 2 ^ (r * (C \ J).card / (2 ^ k * (5 / 8))) := by
    apply mul_le_mul hCJcard _ (by positivity) (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hCJcard hr0.le]
  have hsub : ∑ y ∈ C \ J, (t y : ℝ) ≤ ∑ y ∈ C, (t y : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun y _ _ => htn y)
  have key : (2 * 2 ^ k) * (19 / 16 * (2 : ℝ) ^ (19 / 5 * r) * 2 ^ c) ≤
      (2 * 2 ^ k) * ∑ y ∈ C, (t y : ℝ) := by
    calc (2 * 2 ^ k) * (19 / 16 * (2 : ℝ) ^ (19 / 5 * r) * 2 ^ c)
        = 19 / 8 * 2 ^ k * (2 : ℝ) ^ (19 / 5 * r) * 2 ^ c := by ring
      _ ≤ (C \ J).card * 2 ^ (r * (C \ J).card / (2 ^ k * (5 / 8))) * 2 ^ c := by gcongr
      _ ≤ 2 ^ (k + 1) * ∑ y ∈ C \ J, (t y : ℝ) := hcb
      _ ≤ 2 ^ (k + 1) * ∑ y ∈ C, (t y : ℝ) := by gcongr
      _ = (2 * 2 ^ k) * ∑ y ∈ C, (t y : ℝ) := by ring
  exact le_of_mul_le_mul_left key (by positivity)

lemma small_case (k c s g : ℕ) (r h m P : ℝ) (hcs : c + s = k) (hs : 2 ≤ s) (hs5 : s < 5)
    (hc : 1 ≤ c) (hk : 4 ≤ k) (hm : m = 2 ^ c) (hP : P = 2 ^ s) (hr : 3 / 2 ≤ r) (hr2 : r ≤ P)
    (hh : h ≤ 2 * s * r) (hinf : ((3 : ℝ) * 2 ^ k - 1) * r ≤ (k + 1) * 2 ^ k)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1))
    (h19 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 ≤ 5 * h - 7 + 8 * c - 11 * r)
    (hstar : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      10 * s * r * m - 5 * (m - 1) * ((g - 1 : ℕ) : ℝ)) : False := by
  obtain rfl | rfl | rfl : s = 2 ∨ s = 3 ∨ s = 4 := by omega
  · norm_num at hP hh hstar
    subst hP
    have e : (3 : ℝ) - 2 / 4 = 5 / 2 := by norm_num
    rw [e] at h19
    exact case_two k c (g - 1) r h m hcs hk hm (by linarith) hG (by linarith) (by linarith)
  · norm_num at hP hh hstar
    subst hP
    have e : (3 : ℝ) - 2 / 8 = 11 / 4 := by norm_num
    rw [e] at h19
    exact case_three k c (g - 1) r h m hcs hk hm (by linarith) hinf hG (by linarith)
      (by linarith)
  · norm_num at hP hh hstar
    subst hP
    have e : (3 : ℝ) - 2 / 16 = 23 / 8 := by norm_num
    rw [e] at h19
    exact case_four k c (g - 1) r h m hcs hc hm hr hr2 (by linarith) hG (by linarith)
      (by linarith)

lemma large_gt {α : Type*} (k s c g : ℕ) (r h m P M N : ℝ) (hcs : c + s = k) (hs5 : 5 ≤ s)
    (hk : 4 ≤ k) (hM : M = 2 ^ k) (hm : m = 2 ^ c) (hP : P = 2 ^ s) (hMmP : M = m * P)
    (hm0 : 0 < m) (hrs : (s : ℝ) < r) (hr2 : r ≤ P) (hh : h ≤ 2 * s * r)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1)) (hgh : (g : ℝ) - 2 ≤ h) (hg : 2 ≤ g)
    (hhm : 4 * h < m) (hN : 3 * M - 1 ≤ N)
    (C D : Finset α) (hDC : D ⊆ C) (dd t : α → ℕ) (inf : α → ℝ)
    (hC : N - 2 * (m - 1) ≤ C.card)
    (hsum : ∑ y ∈ C, inf y / dd y ≤ 1)
    (hnn : ∀ y ∈ C, 0 ≤ inf y / dd y)
    (hinfy : ∀ y ∈ C, r ≤ 2 ^ k * inf y)
    (hdd : ∀ y ∈ C, 1 ≤ dd y)
    (hdt : ∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y)
    (hDt : ∑ y ∈ D, (t y : ℝ) ≤ m * h)
    (hT : ∑ y ∈ C, (t y : ℝ) ≤ m * (5 * h - 7 + 8 * c - 11 * r))
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤ 5 * (D.card : ℝ))
    (h20m : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * (g - 2)) : False := by
  have hs5' : (5 : ℝ) ≤ s := by exact_mod_cast hs5
  have hr0 : 0 < r := by linarith
  have hP0 : 0 < P := by rw [hP]; positivity
  have hM0 : 0 < M := by rw [hM]; positivity
  have hPne : P ≠ 0 := hP0.ne'
  have hMne : M ≠ 0 := hM0.ne'
  have hsumD : ∑ y ∈ D, inf y / dd y ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hDC (fun y hy _ => hnn y hy)).trans hsum
  have hb : (D.card / M) * (2 : ℝ) ^ (r * (D.card / M)) ≤ 2 * h := by
    have hcb := column_bound k c hr0 one_pos D dd t inf (fun y hy => hinfy y (hDC hy))
      (fun y hy => hdd y (hDC hy)) (fun y hy => hdt y (hDC hy)) hsumD
    rw [mul_one, pow_succ, ← hM, ← hm] at hcb
    have e : r * (D.card : ℝ) / M = r * (D.card / M) := by ring
    rw [e] at hcb
    have key : (D.card / M) * (2 : ℝ) ^ (r * (D.card / M)) * (M * m) ≤ 2 * h * (M * m) := by
      calc (D.card / M) * (2 : ℝ) ^ (r * (D.card / M)) * (M * m)
          = D.card * 2 ^ (r * (D.card / M)) * m := by field_simp
        _ ≤ M * 2 * ∑ y ∈ D, (t y : ℝ) := hcb
        _ ≤ M * 2 * (m * h) := by gcongr
        _ = 2 * h * (M * m) := by ring
    exact le_of_mul_le_mul_right key (mul_pos hM0 hm0)
  have hrP : r / P ≤ 1 := (div_le_one hP0).mpr hr2
  have hbP : 3 / 5 + (12 * r / 5 - 3) / P < D.card / M := by
    rw [lt_div_iff₀ hM0]
    have e : (3 / 5 + (12 * r / 5 - 3) / P) * M = 3 / 5 * M + (12 * r / 5 - 3) * m := by
      rw [hMmP]; field_simp
    rw [e]
    linarith
  have hr2s := r_lt_two_s s r h P (D.card / M) hs5 hP hh hb hbP
  have hP32 : 32 ≤ P := by
    have := le_two_pow_of_le hP hs5; norm_num at this; linarith
  have hCcard : 47 / 16 * (2 : ℝ) ^ k ≤ C.card := by
    rw [← hM]
    have : 32 * m ≤ M := by
      rw [hMmP]; nlinarith [mul_le_mul_of_nonneg_left hP32 hm0.le]
    linarith
  have hDcard : 9 / 16 * (2 : ℝ) ^ k ≤ D.card := by
    rw [← hM]
    have hu : 0 ≤ (12 * r / 5 - 3) / P := div_nonneg (by linarith) hP0.le
    have := (lt_div_iff₀ hM0).mp hbP
    nlinarith [mul_nonneg hu hM0.le]
  have hX := subset_columns k c r h hk (by linarith)
    (by nlinarith [mul_lt_mul_of_pos_right hrs hr0]) C D hDC dd t inf hCcard hDcard hsum hinfy
    hdd hdt (by rw [← hm]; exact hDt)
  rw [← hm] at hX
  have hX' : 19 / 16 * (2 : ℝ) ^ (19 / 5 * r) ≤ 5 * h - 7 + 8 * c - 11 * r := by
    have : 19 / 16 * (2 : ℝ) ^ (19 / 5 * r) * m ≤ (5 * h - 7 + 8 * c - 11 * r) * m := by
      linarith
    exact le_of_mul_le_mul_right this hm0
  exact large_gt_final k c s g r h m P hcs hs5 hP hrs hr2s hr2 hh hgh hg hm0 hhm hG hX' h20m

lemma large_case {α : Type*} (k s c g : ℕ) (r h m P M N : ℝ) (hcs : c + s = k)
    (hs5 : 5 ≤ s) (hc : 1 ≤ c) (hM : M = 2 ^ k) (hm : m = 2 ^ c) (hP : P = 2 ^ s)
    (hMmP : M = m * P) (hm2 : 2 ≤ m) (hr : 3 / 2 ≤ r) (hr2 : r ≤ P) (hh : h ≤ 2 * s * r)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1)) (hgh : (g : ℝ) - 2 ≤ h) (hN : 3 * M - 1 ≤ N)
    (C D : Finset α) (hDC : D ⊆ C) (dd t : α → ℕ) (inf : α → ℝ)
    (hC : N - 2 * (m - 1) ≤ C.card)
    (hsum : ∑ y ∈ C, inf y / dd y ≤ 1)
    (hnn : ∀ y ∈ C, 0 ≤ inf y / dd y)
    (hinfy : ∀ y ∈ C, r ≤ 2 ^ k * inf y)
    (hdd : ∀ y ∈ C, 1 ≤ dd y)
    (hdt : ∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y)
    (hDt : ∑ y ∈ D, (t y : ℝ) ≤ m * h)
    (hT : ∑ y ∈ C, (t y : ℝ) ≤ m * (5 * h - 7 + 8 * c - 11 * r))
    (h19 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 ≤ 5 * h - 7 + 8 * c - 11 * r)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤ 5 * (D.card : ℝ))
    (hD : (D.card : ℝ) ≤ m * h - (m - 1) * (g - 2)) : False := by
  have hk6' : (6 : ℝ) ≤ k := by exact_mod_cast (show 6 ≤ k by omega)
  have hg8 : 6 < g - 1 := lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hG6 : (6 : ℝ) ≤ g - 2 := by
    have : (8 : ℝ) ≤ g := by exact_mod_cast (show 8 ≤ g by omega)
    linarith
  have hm0 : 0 < m := by linarith
  have h20m : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * (g - 2) := by linarith
  obtain ⟨hE8, hhm⟩ := large_common k c s r h m P (g - 2) hcs hs5 hm2 hm hP hr hh hG6 h19 h20m
  rcases le_or_gt r (s : ℝ) with hrs | hrs
  · exact large_le k s g r h m P hs5 hP hrs hr2 hh hgh (by omega) hm0 hG hE8 hhm h20m
  · exact large_gt k s c g r h m P M N hcs hs5 (by omega) hM hm hP hMmP hm0 hrs hr2 hh hG hgh
      (by omega) hhm hN C D hDC dd t inf hC hsum hnn hinfy hdd hdt hDt hT h20 h20m

end NumericCore

open NumericCore

/-- The influence bound (10) forces `k ≥ 4`. -/
theorem four_le_of_influence (k N : ℕ) (r : ℝ) (hN : (3 : ℝ) * 2 ^ k - 1 ≤ N) (hr : 3 / 2 ≤ r)
    (hinf : (N : ℝ) * r ≤ (k + 1) * 2 ^ k) : 4 ≤ k := by
  by_contra! hk
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : ((3 : ℝ) * 2 ^ k - 1) * (3 / 2) ≤ (k + 1) * 2 ^ k := by
    nlinarith [mul_le_mul_of_nonneg_left hr hN0]
  interval_cases k <;> norm_num at h1

/-- Section 6, the case `c = 0`. -/
theorem numeric_c_zero (k h N Rk : ℕ) (r : ℝ) (hk : 1 ≤ k)
    (hRk : (Rk : ℝ) + 2 = 3 * 2 ^ (k - 1))
    (hN : (3 : ℝ) * 2 ^ k - 1 ≤ N)
    (hr : 3 / 2 ≤ r)
    (hh : (h : ℝ) ≤ 2 * k * r)
    (hinf : (N : ℝ) * r ≤ (k + 1) * 2 ^ k)
    (hc0 : 5 * ((N : ℝ) - h - 1) ≤ 8 * Rk * (1 - r / 2 ^ k)) : False := by
  have hk4 := four_le_of_influence k N r hN hr hinf
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 ^ k := ⟨_, rfl⟩
  rw [← hX] at hN hinf hc0
  have hX16 : 16 ≤ X := by
    have : (2 : ℝ) ^ 4 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk4
    rw [hX]; norm_num at this ⊢; linarith
  have hXpos : 0 < X := by linarith
  have hRk2 : 2 * (Rk : ℝ) = 3 * X - 4 := by
    have : X = 2 * 2 ^ (k - 1) := by
      rw [hX, ← pow_succ']; congr 1; exact (Nat.sub_add_cancel hk).symm
    linarith
  have hpoly : (10 * (k : ℝ) - 11) * (k + 1) ≤ 9 * X + 1 := by
    have h1 : (10 * (k : ℝ) ^ 2 ≤ 9 * 2 ^ k + k + 12) := by exact_mod_cast aux_pow_two k hk4
    rw [← hX] at h1
    nlinarith
  have hc0' : 5 * ((N : ℝ) - h - 1) * X ≤ 4 * (3 * X - 4) * (X - r) := by
    have h1 := mul_le_mul_of_nonneg_right hc0 hXpos.le
    have h2 : 8 * (Rk : ℝ) * (1 - r / X) * X = 4 * (2 * Rk) * (X - r) := by
      field_simp; ring
    rw [h2, hRk2] at h1
    linarith
  have hk4' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hr0 : 0 < r := by linarith
  have s1 : 3 * X ^ 2 + 6 * X + 12 * X * r - 16 * r ≤ 5 * h * X := by
    nlinarith [mul_le_mul_of_nonneg_right hN hXpos.le]
  have s2 : 3 * X + 6 ≤ (10 * k - 11) * r := by
    have h1 : 5 * (h : ℝ) * X ≤ 10 * k * r * X := by nlinarith
    have h2 : 16 * r ≤ X * r := by nlinarith
    have h3 : X * (3 * X + 6) ≤ X * ((10 * k - 11) * r) := by nlinarith
    exact le_of_mul_le_mul_left h3 hXpos
  have s3 : (3 * X - 1) * r ≤ (k + 1) * X := by
    nlinarith [mul_le_mul_of_nonneg_right hN hr0.le]
  have s4 : (3 * X + 6) * (3 * X - 1) ≤ (9 * X + 1) * X := by
    have h1 : (3 * X + 6) * (3 * X - 1) ≤ (10 * k - 11) * r * (3 * X - 1) :=
      mul_le_mul_of_nonneg_right s2 (by linarith)
    have h2 : (10 * k - 11) * r * (3 * X - 1) ≤ (10 * k - 11) * ((k + 1) * X) := by
      rw [mul_assoc, mul_comm r]; exact mul_le_mul_of_nonneg_left s3 (by linarith)
    have h3 : (10 * (k : ℝ) - 11) * ((k + 1) * X) ≤ (9 * X + 1) * X := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpoly hXpos.le
    linarith
  nlinarith

/-- Section 7: the inequalities of Sections 4–6 for `c > 0` are incompatible. -/
theorem numeric_core {α : Type*} (k s c h g N Rk : ℕ) (r : ℝ)
    (hcs : c + s = k) (hs : 2 ≤ s) (hc : 1 ≤ c)
    (hRk : (Rk : ℝ) + 2 = 3 * 2 ^ (k - 1))
    (hN : (3 : ℝ) * 2 ^ k - 1 ≤ N)
    (hr : 3 / 2 ≤ r) (hr2 : r ≤ 2 ^ s)
    (hh : (h : ℝ) ≤ 2 * s * r)
    (hinf : (N : ℝ) * r ≤ (k + 1) * 2 ^ k)
    (h13 : 5 ≤ k + 1 → ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1))
    (hgh : (g : ℝ) - 2 ≤ h)
    (C D : Finset α) (hDC : D ⊆ C) (dd t : α → ℕ) (inf : α → ℝ)
    (hC : (N : ℝ) - 2 * (2 ^ c - 1) ≤ C.card)
    (hsum : ∑ y ∈ C, inf y / dd y ≤ 1)
    (hinfy : ∀ y ∈ C, r ≤ 2 ^ k * inf y)
    (hdd : ∀ y ∈ C, 1 ≤ dd y)
    (hdt : ∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y)
    (hDt : ∑ y ∈ D, (t y : ℝ) ≤ 2 ^ c * h)
    (hCt : ∑ y ∈ C, (t y : ℝ) ≤
      2 ^ c * (h + 1 + 4 * (2 * Rk * (1 - r / 2 ^ k) - (N - 1 - 2 * c - h))))
    (hrem : 5 * ((N : ℝ) + 2 - D.card - 3 * 2 ^ c) ≤ 8 * Rk * (1 - r / 2 ^ s))
    (hD : (D.card : ℝ) ≤ 2 ^ c * h - (2 ^ c - 1) * (g - 2))
    (hD' : s ≤ 4 → (D.card : ℝ) ≤ 2 ^ c * h - (2 ^ c - 1) * (g - 1)) : False := by
  have hk4 := four_le_of_influence k N r hN hr hinf
  have hk4' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hG := h13 (by omega)
  have hg6 : 5 < g - 1 := lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hg1 : ((g - 1 : ℕ) : ℝ) = g - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hr0 : 0 < r := by linarith
  have hinf0 : ((3 : ℝ) * 2 ^ k - 1) * r ≤ (k + 1) * 2 ^ k := by
    nlinarith [mul_le_mul_of_nonneg_right hN hr0.le]
  have hnn : ∀ y ∈ C, 0 ≤ inf y / dd y := fun y hy => by
    have h1 := hinfy y hy
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have h3 : 0 ≤ inf y := by
      by_contra! h4
      nlinarith [mul_neg_of_pos_of_neg h2 h4]
    exact div_nonneg h3 (Nat.cast_nonneg _)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ k := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 ^ c := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ s := ⟨_, rfl⟩
  have hMmP : M = m * P := by rw [hM, hm, hP, ← pow_add, hcs]
  have hM16 : 16 ≤ M := by
    have := le_two_pow_of_le hM hk4; norm_num at this; linarith
  have hm2 : 2 ≤ m := by
    have := le_two_pow_of_le hm hc; norm_num at this; linarith
  have hP4 : 4 ≤ P := by
    have := le_two_pow_of_le hP hs; norm_num at this; linarith
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := by linarith
  have hP0 : 0 < P := by linarith
  have hMne : M ≠ 0 := hM0.ne'
  have hPne : P ≠ 0 := hP0.ne'
  have hRk2 : 2 * (Rk : ℝ) = 3 * M - 4 := by
    have : M = 2 * 2 ^ (k - 1) := by rw [hM, ← pow_succ']; congr 1; omega
    linarith
  rw [← hM] at hN hinf
  rw [← hP] at hr2
  rw [← hm] at hC hDt hD hD'
  rw [← hm, ← hM] at hCt
  rw [← hm, ← hP] at hrem
  have hT : ∑ y ∈ C, (t y : ℝ) ≤ m * (5 * h - 7 + 8 * c - 11 * r) := by
    have e1 : 2 * (Rk : ℝ) * (1 - r / M) = 3 * M - 4 - 3 * r + 4 * (r / M) := by
      rw [hRk2]; field_simp; ring
    have e2 : r / M ≤ r / 16 := div_le_div_of_nonneg_left hr0.le (by norm_num) hM16
    refine hCt.trans (mul_le_mul_of_nonneg_left ?_ hm0.le)
    rw [e1]
    linarith
  have ha0 : 0 ≤ 3 - 2 / P := by
    have : 2 / P ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP4
    linarith
  have hCa : 3 - 2 / P ≤ C.card / M := by
    rw [le_div_iff₀ hM0]
    have : 2 / P * M = 2 * m := by rw [hMmP]; field_simp
    nlinarith
  have h18 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) * m ≤ 2 * ∑ y ∈ C, (t y : ℝ) := by
    have hcb := column_bound k c hr0 one_pos C dd t inf hinfy hdd hdt hsum
    rw [mul_one, pow_succ, ← hM, ← hm] at hcb
    have hmono := mul_two_rpow_mono ha0 hCa hr0.le
    rw [mul_comm r (3 - 2 / P)] at hmono
    have e : r * (C.card : ℝ) / M = r * (C.card / M) := by ring
    rw [e] at hcb
    have key : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) * m * M ≤
        2 * (∑ y ∈ C, (t y : ℝ)) * M := by
      calc (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) * m * M
          ≤ (C.card / M) * 2 ^ (r * (C.card / M)) * m * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hm0.le) hM0.le
        _ = C.card * 2 ^ (r * (C.card / M)) * m := by field_simp
        _ ≤ M * 2 * ∑ y ∈ C, (t y : ℝ) := hcb
        _ = 2 * (∑ y ∈ C, (t y : ℝ)) * M := by ring
    exact le_of_mul_le_mul_right key hM0
  have h19 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 ≤ 5 * h - 7 + 8 * c - 11 * r := by
    have : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 * m ≤ (5 * h - 7 + 8 * c - 11 * r) * m := by
      linarith
    exact le_of_mul_le_mul_right this hm0
  have h20 : 3 * m * P + 12 * r * m - 15 * m + 21 - 16 * (r / P) ≤ 5 * (D.card : ℝ) := by
    have e : 8 * (Rk : ℝ) * (1 - r / P) = 12 * m * P - 16 - 12 * r * m + 16 * (r / P) := by
      have h8 : 8 * (Rk : ℝ) = 12 * (m * P) - 16 := by rw [← hMmP]; linarith
      rw [h8]; field_simp; ring
    rw [e] at hrem
    linarith
  rcases Nat.lt_or_ge s 5 with hs5 | hs5
  · exact small_case k c s g r h m P hcs hs hs5 hc hk4 hm hP hr hr2 hh hinf0 hG h19
      (by rw [hg1]; linarith [mul_le_mul_of_nonneg_left hh hm0.le, hD' (by omega)])
  · exact large_case k s c g r h m P M N hcs hs5 hc hM hm hP hMmP hm2 hr hr2 hh hG hgh hN
      C D hDC dd t inf hC hsum hnn hinfy hdd hdt hDt hT h19 h20 hD

end MaximalRelevantVariables
end MRV_File_NumericCore

-- === FILE: BlockFlat.lean ===
section MRV_File_BlockFlat


/-!
# Functions supported on a set given by equations: (2) and (3)

Let `A` be a nonempty set given by equations `x_a x_b = ±1`. In each block of `A` we choose one
index. On `A` every index `a` satisfies `x_a = σ_a x_{rep a}`. The function
`u_A = ∏ (x_b + σ_b x_{rep b}) / 2`, over the indices `b` which are not chosen, satisfies
`u_A² = 1_A`. A function `φ` vanishing off `A` is `u_A` times its parameter function, a function
of the chosen variables, and `deg φ = c + deg(param φ)` where `c` is the number of independent
equations of `A`.
-/



namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block of `a` in `A`. -/
noncomputable def blockOf (A : Finset (ι → ℤˣ)) (a : ι) : Finset ι := by
  classical exact univ.filter fun b => Linked A a b

lemma mem_blockOf {A : Finset (ι → ℤˣ)} {a b : ι} : b ∈ blockOf A a ↔ Linked A a b := by
  simp [blockOf]

lemma mem_blockOf_self (A : Finset (ι → ℤˣ)) (a : ι) : a ∈ blockOf A a :=
  mem_blockOf.mpr (linked_refl A a)

/-- The chosen index of the block of `a`. -/
noncomputable def rep (A : Finset (ι → ℤˣ)) (a : ι) : ι :=
  Classical.choose (⟨a, mem_blockOf_self A a⟩ : ∃ b, b ∈ blockOf A a)

/-- The chosen indices, one in each block. -/
noncomputable def reps (A : Finset (ι → ℤˣ)) : Finset ι := univ.image (rep A)

open Classical in
/-- The sign `σ_a` with `x_a = σ_a x_{rep a}` on `A`. -/
noncomputable def relSign (A : Finset (ι → ℤˣ)) (a : ι) : ℤˣ :=
  if h : A.Nonempty then h.choose a * h.choose (rep A a) else 1

/-- The point of `A` with the chosen coordinates of `x`. -/
noncomputable def lift (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) : ι → ℤˣ := fun a => relSign A a * x (rep A a)

/-- `u_A = ∏ (x_b + σ_b x_{rep b}) / 2` over the indices which are not chosen. -/
noncomputable def uFlat (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) : ℝ :=
  ∏ b ∈ univ.filter (fun b => rep A b ≠ b), (sgn (x b) + sgn (relSign A b * x (rep A b))) / 2

/-- The parameter function: `φ = u_A · param A φ` when `φ` vanishes off `A`. -/
noncomputable def param (A : Finset (ι → ℤˣ)) (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) : ℝ :=
  φ (lift A x) * uFlat A (lift A x)

lemma rep_mem_blockOf (A : Finset (ι → ℤˣ)) (a : ι) : rep A a ∈ blockOf A a :=
  Classical.choose_spec _

lemma linked_rep (A : Finset (ι → ℤˣ)) (a : ι) : Linked A a (rep A a) :=
  mem_blockOf.mp (rep_mem_blockOf A a)

lemma rep_eq_rep_iff {A : Finset (ι → ℤˣ)} {a b : ι} : rep A a = rep A b ↔ Linked A a b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := linked_rep A a
    rw [h] at h1
    exact h1.trans (linked_rep A b).symm
  · have hab : blockOf A a = blockOf A b := by
      ext c
      rw [mem_blockOf, mem_blockOf]
      exact ⟨h.symm.trans, h.trans⟩
    have key : ∀ (s t : Finset ι) (hs : ∃ c, c ∈ s) (ht : ∃ c, c ∈ t), s = t →
        Classical.choose hs = Classical.choose ht := by
      rintro s t hs ht rfl
      rfl
    unfold rep
    exact key _ _ _ _ hab

lemma rep_rep (A : Finset (ι → ℤˣ)) (a : ι) : rep A (rep A a) = rep A a :=
  rep_eq_rep_iff.mpr (linked_rep A a).symm

lemma mem_reps {A : Finset (ι → ℤˣ)} {a : ι} : a ∈ reps A ↔ rep A a = a := by
  refine ⟨fun h => ?_, fun h => mem_image.mpr ⟨a, mem_univ a, h⟩⟩
  obtain ⟨b, -, rfl⟩ := mem_image.mp h
  exact rep_rep A b

lemma card_reps (A : Finset (ι → ℤˣ)) : (reps A).card = (blocks A).card := by
  refine card_bij (fun r _ => blockOf A r) (fun r _ => mem_blocks.mpr ⟨r, ?_⟩)
    (fun r hr r' hr' h => ?_) (fun B hB => ?_)
  · ext b
    simp only [mem_blockOf, mem_filter, mem_univ, true_and]
  · have h' : blockOf A r = blockOf A r' := h
    have h1 : r' ∈ blockOf A r := by
      rw [h']
      exact mem_blockOf_self A r'
    rw [← mem_reps.mp hr, ← mem_reps.mp hr']
    exact rep_eq_rep_iff.mpr (mem_blockOf.mp h1)
  · obtain ⟨a, rfl⟩ := mem_blocks.mp hB
    refine ⟨rep A a, mem_reps.mpr (rep_rep A a), ?_⟩
    show blockOf A (rep A a) = _
    ext b
    simp only [mem_blockOf, mem_filter, mem_univ, true_and]
    exact ⟨(linked_rep A a).trans, (linked_rep A a).symm.trans⟩

lemma eqCount_eq_card_compl_reps (A : Finset (ι → ℤˣ)) :
    eqCount A = (univ.filter fun b => rep A b ≠ b).card := by
  have h : (univ.filter fun b => rep A b ≠ b) = (reps A)ᶜ := by
    ext a
    simp [mem_reps]
  rw [h, card_compl, card_reps]
  rfl

lemma rep_eq_self_of_notMem_eqIdx {A : Finset (ι → ℤˣ)} {a : ι} (ha : a ∉ eqIdx A) :
    rep A a = a := by
  by_contra h
  exact ha (mem_eqIdx.mpr ⟨rep A a, h, linked_rep A a⟩)

lemma relSign_rep (A : Finset (ι → ℤˣ)) (a : ι) : relSign A (rep A a) = 1 := by
  unfold relSign
  split_ifs with h
  · rw [rep_rep, Int.units_mul_self]
  · rfl

lemma eq_relSign_mul {A : Finset (ι → ℤˣ)} {x : ι → ℤˣ} (hx : x ∈ A) (a : ι) :
    x a = relSign A a * x (rep A a) := by
  have hA : A.Nonempty := ⟨x, hx⟩
  rw [relSign, dif_pos hA, linked_rep A a _ hA.choose_spec x hx, mul_assoc,
    Int.units_mul_self, mul_one]

lemma lift_mem {A : Finset (ι → ℤˣ)} (hA : IsFlat A) (x : ι → ℤˣ) : lift A x ∈ A := by
  have key : ∀ (a b : ι) (z : ι → ℤˣ),
      relSign A a * z (rep A b) * (relSign A b * z (rep A b)) = relSign A a * relSign A b :=
    fun a b z => by rw [mul_mul_mul_comm, Int.units_mul_self, mul_one]
  have h : lift A x ∈ hull A := by
    refine mem_hull.mpr fun a b hab y hy => ?_
    have hr : rep A a = rep A b := rep_eq_rep_iff.mpr hab
    show relSign A a * x (rep A a) * (relSign A b * x (rep A b)) = y a * y b
    rw [eq_relSign_mul hy a, eq_relSign_mul hy b, hr, key a b x, key a b y]
  rwa [hA.2] at h

lemma lift_of_mem {A : Finset (ι → ℤˣ)} {x : ι → ℤˣ} (hx : x ∈ A) : lift A x = x :=
  funext fun a => (eq_relSign_mul hx a).symm

lemma lift_apply_rep (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) (a : ι) :
    lift A x (rep A a) = x (rep A a) := by
  show relSign A (rep A a) * x (rep A (rep A a)) = x (rep A a)
  rw [relSign_rep, rep_rep, one_mul]

lemma uFlat_of_mem {A : Finset (ι → ℤˣ)} {x : ι → ℤˣ} (hx : x ∈ A) :
    uFlat A x = ∏ b ∈ univ.filter (fun b => rep A b ≠ b), sgn (x b) :=
  prod_congr rfl fun b _ => by rw [← eq_relSign_mul hx b]; ring

lemma uFlat_of_notMem {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {x : ι → ℤˣ} (hx : x ∉ A) :
    uFlat A x = 0 := by
  by_contra h
  have hlift : lift A x = x := by
    funext a
    show relSign A a * x (rep A a) = x a
    by_cases ha : rep A a = a
    · have h1 := relSign_rep A a
      rw [ha] at h1 ⊢
      rw [h1, one_mul]
    · by_contra hne
      refine prod_ne_zero_iff.mp h a (mem_filter.mpr ⟨mem_univ a, ha⟩) ?_
      rw [sgn_eq_neg_of_ne hne]
      ring
  exact hx (hlift ▸ lift_mem hA x)

lemma uFlat_sq {A : Finset (ι → ℤˣ)} (hA : IsFlat A) (x : ι → ℤˣ) :
    uFlat A x ^ 2 = if x ∈ A then 1 else 0 := by
  split_ifs with hx
  · rw [uFlat_of_mem hx, ← prod_pow]
    exact prod_eq_one fun b _ => sgn_sq _
  · rw [uFlat_of_notMem hA hx]
    ring

lemma dependsOn_uFlat (A : Finset (ι → ℤˣ)) : DependsOn (uFlat A) (eqIdx A) := by
  intro x y hxy
  refine prod_congr rfl fun b hb => ?_
  have hb' : rep A b ≠ b := (mem_filter.mp hb).2
  rw [hxy b (mem_eqIdx.mpr ⟨rep A b, hb', linked_rep A b⟩),
    hxy (rep A b) (mem_eqIdx.mpr ⟨b, hb'.symm, (linked_rep A b).symm⟩)]

lemma degLE_uFlat (A : Finset (ι → ℤˣ)) : DegLE (uFlat A) (eqCount A) := by
  rw [eqCount_eq_card_compl_reps]
  refine DegLE.prod_card _ fun b _ => ?_
  have h1 := degLE_chi {b}
  have h2 := degLE_chi {rep A b}
  rw [card_singleton] at h1 h2
  refine ((h1.const_mul (1 / 2)).add (h2.const_mul (sgn (relSign A b) / 2))).congr fun x => ?_
  simp only [chi_singleton, sgn_mul]
  ring

lemma dependsOn_param (A : Finset (ι → ℤˣ)) (φ : (ι → ℤˣ) → ℝ) :
    DependsOn (param A φ) (reps A) := by
  intro x y hxy
  have h : lift A x = lift A y := funext fun a => by
    show relSign A a * x (rep A a) = relSign A a * y (rep A a)
    rw [hxy (rep A a) (mem_reps.mpr (rep_rep A a))]
  simp only [param, h]

lemma eq_uFlat_mul_param {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {φ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x, x ∉ A → φ x = 0) (x : ι → ℤˣ) : φ x = uFlat A x * param A φ x := by
  by_cases hx : x ∈ A
  · have h := uFlat_sq hA x
    rw [if_pos hx] at h
    rw [param, lift_of_mem hx]
    linear_combination (-φ x) * h
  · rw [hφ x hx, uFlat_of_notMem hA hx, zero_mul]

lemma lift_apply_of_mem_reps (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) {r : ι} (hr : r ∈ reps A) :
    lift A x r = x r := by
  have h := lift_apply_rep A x r
  rwa [mem_reps.mp hr] at h

lemma param_uFlat_mul {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {ψ : (ι → ℤˣ) → ℝ}
    (hψ : DependsOn ψ (reps A)) : param A (fun x => uFlat A x * ψ x) = ψ := by
  funext x
  have h := uFlat_sq hA (lift A x)
  rw [if_pos (lift_mem hA x)] at h
  have h2 : ψ (lift A x) = ψ x := hψ _ _ fun r hr => lift_apply_of_mem_reps A x hr
  show uFlat A (lift A x) * ψ (lift A x) * uFlat A (lift A x) = ψ x
  rw [h2]
  linear_combination ψ x * h

private lemma flip_apply_self (i : ι) (x : ι → ℤˣ) : flip i x i = -x i := by
  simp [flip]

private lemma flip_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → ℤˣ) : flip i x j = x j := by
  simp [flip, Function.update_of_ne h]

private lemma chi_union_of_disjoint {S T : Finset ι} (h : Disjoint S T) (x : ι → ℤˣ) :
    chi (S ∪ T) x = chi S x * chi T x :=
  prod_union h

lemma uFlat_mul_chi (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) :
    uFlat A x * chi (univ.filter fun b => rep A b ≠ b) x =
      ∏ b ∈ univ.filter (fun b => rep A b ≠ b),
        (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 := by
  rw [uFlat, chi, ← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  linear_combination (1 / 2 : ℝ) * sgn_mul_self (x b)

lemma sum_prod_mul_of_flip (A : Finset (ι → ℤˣ)) {N : Finset ι} (hN : ∀ b ∈ N, rep A b ≠ b)
    {g : (ι → ℤˣ) → ℝ} (hg : ∀ b ∈ N, ∀ x, g (flip b x) = g x) :
    ∑ x, (∏ b ∈ N, (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2) * g x =
      (1 / 2) ^ N.card * ∑ x, g x := by
  induction N using Finset.induction_on generalizing g with
  | empty => simp
  | insert b N hb ih =>
    have hrb : rep A b ≠ b := hN b (mem_insert_self b N)
    have h0 : ∑ x, sgn (x b) * sgn (relSign A b * x (rep A b)) * g x = 0 := by
      refine sum_eq_zero_of_flip_neg b _ fun x => ?_
      show sgn (flip b x b) * sgn (relSign A b * flip b x (rep A b)) * g (flip b x) =
        -(sgn (x b) * sgn (relSign A b * x (rep A b)) * g x)
      rw [hg b (mem_insert_self b N) x, flip_apply_self, flip_apply_of_ne hrb, sgn_neg]
      ring
    have hih := ih (fun b' hb' => hN b' (mem_insert_of_mem hb'))
      (g := fun x => (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 * g x)
      fun b' hb' x => by
        have h1 : b ≠ b' := fun h => hb (by rw [h]; exact hb')
        have h2 : rep A b ≠ b' := fun h => hN b' (mem_insert_of_mem hb') (by rw [← h, rep_rep])
        show (1 + sgn (flip b' x b) * sgn (relSign A b * flip b' x (rep A b))) / 2 *
            g (flip b' x) = (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 * g x
        rw [flip_apply_of_ne h1, flip_apply_of_ne h2, hg b' (mem_insert_of_mem hb') x]
    have hsplit : ∀ x, (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 * g x =
        1 / 2 * g x + 1 / 2 * (sgn (x b) * sgn (relSign A b * x (rep A b)) * g x) :=
      fun x => by ring
    calc ∑ x, (∏ b' ∈ insert b N, (1 + sgn (x b') * sgn (relSign A b' * x (rep A b'))) / 2) *
          g x
        = ∑ x, (∏ b' ∈ N, (1 + sgn (x b') * sgn (relSign A b' * x (rep A b'))) / 2) *
            ((1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 * g x) :=
          sum_congr rfl fun x _ => by rw [prod_insert hb]; ring
      _ = (1 / 2) ^ N.card *
            ∑ x, (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 * g x := hih
      _ = (1 / 2) ^ (insert b N).card * ∑ x, g x := by
          rw [card_insert_of_notMem hb, pow_succ, sum_congr rfl fun x _ => hsplit x,
            sum_add_distrib, ← mul_sum, ← mul_sum, h0]
          ring

lemma fourier_uFlat_mul_union (A : Finset (ι → ℤˣ)) {ψ : (ι → ℤˣ) → ℝ}
    (hψ : DependsOn ψ (reps A)) {T : Finset ι} (hT : T ⊆ reps A) :
    fourier (fun x => uFlat A x * ψ x) (T ∪ univ.filter fun b => rep A b ≠ b) =
      (1 / 2) ^ eqCount A * fourier ψ T := by
  have hN : ∀ b ∈ univ.filter (fun b => rep A b ≠ b), b ∉ reps A :=
    fun b hb hb' => (mem_filter.mp hb).2 (mem_reps.mp hb')
  have hTN : Disjoint T (univ.filter fun b => rep A b ≠ b) :=
    disjoint_right.mpr fun b hb hbT => hN b hb (hT hbT)
  have key := sum_prod_mul_of_flip A (N := univ.filter fun b => rep A b ≠ b)
    (fun b hb => (mem_filter.mp hb).2) (g := fun x => ψ x * chi T x) fun b hb x => by
      show ψ (flip b x) * chi T (flip b x) = ψ x * chi T x
      rw [chi_flip_of_notMem fun h => hN b hb (hT h),
        hψ (flip b x) x fun j hj => flip_apply_of_ne (fun h : j = b => hN b hb (h ▸ hj)) x]
  have hsum : ∑ x, uFlat A x * ψ x * chi (T ∪ univ.filter fun b => rep A b ≠ b) x =
      ∑ x, (∏ b ∈ univ.filter (fun b => rep A b ≠ b),
        (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2) * (ψ x * chi T x) :=
    sum_congr rfl fun x _ => by rw [← uFlat_mul_chi, chi_union_of_disjoint hTN]; ring
  simp only [fourier]
  rw [hsum, key, eqCount_eq_card_compl_reps]
  ring

/-- **(2)**: `deg(u_A u) = c + deg(u)` for a function `u` of the chosen variables. -/
theorem degLE_uFlat_mul_iff {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {ψ : (ι → ℤˣ) → ℝ}
    (hψ : DependsOn ψ (reps A)) (e : ℕ) :
    DegLE (fun x => uFlat A x * ψ x) (eqCount A + e) ↔ DegLE ψ e := by
  refine ⟨fun h T hT => ?_, fun h => (degLE_uFlat A).mul h⟩
  by_cases hTr : T ⊆ reps A
  · have hTN : Disjoint T (univ.filter fun b => rep A b ≠ b) :=
      disjoint_right.mpr fun b hb hbT => (mem_filter.mp hb).2 (mem_reps.mp (hTr hbT))
    have h1 := fourier_uFlat_mul_union A hψ hTr
    rw [h _ (by rw [card_union_of_disjoint hTN, ← eqCount_eq_card_compl_reps]; omega)] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (by positivity)
  · exact fourier_eq_zero_of_dependsOn hψ hTr

/-- **(2)** for a function vanishing off `A`. -/
theorem degLE_iff_param {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {φ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x, x ∉ A → φ x = 0) (e : ℕ) :
    DegLE φ (eqCount A + e) ↔ DegLE (param A φ) e := by
  rw [← degLE_uFlat_mul_iff hA (dependsOn_param A φ) e]
  exact ⟨fun h => h.congr (eq_uFlat_mul_param hA hφ),
    fun h => h.congr fun x => (eq_uFlat_mul_param hA hφ x).symm⟩

/-- The only functions of degree at most `c` with square `1_A` are `± u_A`. -/
theorem eq_uFlat_of_sq {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {φ : (ι → ℤˣ) → ℝ}
    (hφ : DegLE φ (eqCount A)) (hsq : ∀ x, φ x ^ 2 = if x ∈ A then 1 else 0) :
    (∀ x, φ x = uFlat A x) ∨ (∀ x, φ x = -uFlat A x) := by
  have hφ0 : ∀ x, x ∉ A → φ x = 0 := fun x hx => by
    have h := hsq x
    rw [if_neg hx] at h
    exact (pow_eq_zero_iff two_ne_zero).mp h
  have h0 : DegLE (param A φ) 0 := (degLE_iff_param hA hφ0 0).mp hφ
  have hconst : ∀ x, param A φ x = fourier (param A φ) ∅ := fun x => by
    rw [fourier_expansion (param A φ) x, sum_eq_single ∅ (fun S _ hS => by
      rw [h0 S (card_pos.mpr (nonempty_iff_ne_empty.mpr hS)), zero_mul]) (by simp), chi_empty,
      mul_one]
  obtain ⟨x₀, hx₀⟩ := hA.1
  have hκ : fourier (param A φ) ∅ ^ 2 = 1 := by
    have h1 := hsq x₀
    have h2 := uFlat_sq hA x₀
    rw [if_pos hx₀] at h1 h2
    rw [eq_uFlat_mul_param hA hφ0, hconst, mul_pow, h2, one_mul] at h1
    exact h1
  rcases eq_one_or_eq_neg_one_of_sq_eq_one hκ with h | h
  · exact Or.inl fun x => by rw [eq_uFlat_mul_param hA hφ0 x, hconst, h, mul_one]
  · exact Or.inr fun x => by rw [eq_uFlat_mul_param hA hφ0 x, hconst, h, mul_neg_one]

/-! ### Expansion in the variables of a set -/

/-- The coefficient of `χ_V` in the expansion of `h` in the variables of `S`, a function of the
other variables. -/
noncomputable def coefIn (S V : Finset ι) (h : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) : ℝ :=
  ∑ W ∈ univ.filter (fun W : Finset ι => Disjoint W S), fourier h (V ∪ W) * chi W x

private lemma eq_of_fourier_eq {φ ψ : (ι → ℤˣ) → ℝ} (h : ∀ S, fourier φ S = fourier ψ S)
    (x : ι → ℤˣ) : φ x = ψ x := by
  rw [fourier_expansion φ x, fourier_expansion ψ x]
  exact sum_congr rfl fun S _ => by rw [h S]

private lemma DependsOn.mul {φ ψ : (ι → ℤˣ) → ℝ} {J : Finset ι} (hφ : DependsOn φ J)
    (hψ : DependsOn ψ J) : DependsOn (fun x => φ x * ψ x) J :=
  fun x y hxy => by simp only [hφ x y hxy, hψ x y hxy]

lemma fourier_coefIn (S V : Finset ι) (h : (ι → ℤˣ) → ℝ) (W : Finset ι) :
    fourier (coefIn S V h) W = if Disjoint W S then fourier h (V ∪ W) else 0 := by
  have e : coefIn S V h = fun x => ∑ W' ∈ univ.filter (fun W' : Finset ι => Disjoint W' S),
      fourier h (V ∪ W') * chi W' x := rfl
  rw [e, fourier_sum]
  simp_rw [fourier_const_mul, fourier_chi]
  simp [sum_ite_eq']

lemma dependsOn_coefIn (S V : Finset ι) (h : (ι → ℤˣ) → ℝ) : DependsOn (coefIn S V h) Sᶜ := by
  intro x y hxy
  refine sum_congr rfl fun W hW => ?_
  congr 1
  exact prod_congr rfl fun i hi => by
    rw [hxy i (mem_compl.mpr fun hiS => disjoint_left.mp (mem_filter.mp hW).2 hi hiS)]

lemma DependsOn.coefIn {h : (ι → ℤˣ) → ℝ} {R : Finset ι} (hh : DependsOn h R) (S V : Finset ι) :
    DependsOn (coefIn S V h) R := by
  intro x y hxy
  refine sum_congr rfl fun W _ => ?_
  by_cases hWR : W ⊆ R
  · congr 1
    exact prod_congr rfl fun i hi => by rw [hxy i (hWR hi)]
  · rw [fourier_eq_zero_of_dependsOn hh fun hsub => hWR (subset_union_right.trans hsub),
      zero_mul, zero_mul]

lemma DegLE.coefIn {h : (ι → ℤˣ) → ℝ} {k : ℕ} (hh : DegLE h k) (S : Finset ι) {V : Finset ι}
    (hV : V ⊆ S) : DegLE (coefIn S V h) (k - V.card) := by
  intro W hW
  rw [fourier_coefIn]
  split_ifs with hWS
  · refine hh _ ?_
    rw [card_union_of_disjoint (disjoint_of_subset_left hV hWS.symm)]
    omega
  · rfl

lemma coefIn_congr {S V : Finset ι} {h h' : (ι → ℤˣ) → ℝ}
    (hh : ∀ W, Disjoint W S → fourier h (V ∪ W) = fourier h' (V ∪ W)) (x : ι → ℤˣ) :
    coefIn S V h x = coefIn S V h' x :=
  sum_congr rfl fun W hW => by rw [hh W (mem_filter.mp hW).2]

lemma coefIn_congr_fun {S V : Finset ι} {h h' : (ι → ℤˣ) → ℝ} (hh : ∀ x, h x = h' x)
    (x : ι → ℤˣ) : coefIn S V h x = coefIn S V h' x := by
  rw [funext hh]

lemma coefIn_add (S V : Finset ι) (h h' : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    coefIn S V (fun y => h y + h' y) x = coefIn S V h x + coefIn S V h' x := by
  simp only [coefIn, fourier_add, add_mul, sum_add_distrib]

lemma coefIn_const_mul (S V : Finset ι) (a : ℝ) (h : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    coefIn S V (fun y => a * h y) x = a * coefIn S V h x := by
  simp only [coefIn, fourier_const_mul, mul_sum, mul_assoc]

lemma coefIn_eq_zero_of_dependsOn {S V : Finset ι} {h : (ι → ℤˣ) → ℝ} (hh : DependsOn h Sᶜ)
    (hV : V ⊆ S) (hV0 : V.Nonempty) (x : ι → ℤˣ) : coefIn S V h x = 0 := by
  obtain ⟨i, hi⟩ := hV0
  refine sum_eq_zero fun W _ => ?_
  rw [fourier_eq_zero_of_dependsOn hh fun hsub =>
    mem_compl.mp (hsub (mem_union_left W hi)) (hV hi), zero_mul]

lemma coefIn_expansion (S : Finset ι) (h : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    h x = ∑ V ∈ S.powerset, chi V x * coefIn S V h x := by
  have hdisj : ∀ V ∈ S.powerset, ∀ W ∈ univ.filter (fun W : Finset ι => Disjoint W S),
      Disjoint V W := fun V hV W hW =>
    disjoint_of_subset_left (mem_powerset.mp hV) (mem_filter.mp hW).2.symm
  rw [fourier_expansion h x]
  calc ∑ U, fourier h U * chi U x
      = ∑ p ∈ S.powerset ×ˢ univ.filter (fun W : Finset ι => Disjoint W S),
          fourier h (p.1 ∪ p.2) * chi (p.1 ∪ p.2) x := by
        refine (sum_nbij' (fun p => p.1 ∪ p.2) (fun U => (U ∩ S, U \ S)) ?_ ?_ ?_ ?_ ?_).symm
        · exact fun _ _ => mem_univ _
        · intro U _
          simp only [mem_product, mem_powerset, mem_filter, mem_univ, true_and]
          exact ⟨inter_subset_right, Finset.sdiff_disjoint⟩
        · rintro ⟨V, W⟩ hp
          obtain ⟨hV, hW⟩ := mem_product.mp hp
          have hV' : ∀ i, i ∈ V → i ∈ S := fun i hi => mem_powerset.mp hV hi
          have hW' : ∀ i, i ∈ W → i ∉ S := fun i hi => disjoint_left.mp (mem_filter.mp hW).2 hi
          show ((V ∪ W) ∩ S, (V ∪ W) \ S) = (V, W)
          rw [Prod.mk.injEq]
          constructor <;> ext i <;> simp only [mem_inter, mem_union, mem_sdiff] <;>
            have := hV' i <;> have := hW' i <;> tauto
        · intro U _
          show U ∩ S ∪ U \ S = U
          ext i
          simp only [mem_union, mem_inter, mem_sdiff]
          tauto
        · exact fun _ _ => rfl
    _ = ∑ V ∈ S.powerset, ∑ W ∈ univ.filter (fun W : Finset ι => Disjoint W S),
          fourier h (V ∪ W) * chi (V ∪ W) x := sum_product _ _ _
    _ = ∑ V ∈ S.powerset, chi V x * coefIn S V h x := by
        refine sum_congr rfl fun V hV => ?_
        rw [coefIn, mul_sum]
        refine sum_congr rfl fun W hW => ?_
        rw [chi_union_of_disjoint (hdisj V hV W hW)]
        ring

lemma coefIn_eq_of_eq_sum {S M : Finset ι} (hM : M ⊆ S) {h : (ι → ℤˣ) → ℝ}
    {G : Finset ι → (ι → ℤˣ) → ℝ} (hG : ∀ V ∈ S.powerset, DependsOn (G V) Sᶜ)
    (hh : ∀ x, h x = ∑ V ∈ S.powerset, chi V x * G V x) (x : ι → ℤˣ) :
    coefIn S M h x = G M x := by
  have hMS : M ∈ S.powerset := mem_powerset.mpr hM
  have hchi : ∀ (V : Finset ι) (φ : (ι → ℤˣ) → ℝ) (U : Finset ι),
      fourier (fun y => chi V y * φ y) U = fourier φ (symmDiff U V) := fun V φ U => by
    rw [← fourier_mul_chi]
    congr 1
    funext y
    ring
  refine eq_of_fourier_eq (fun W => ?_) x
  rw [fourier_coefIn]
  split_ifs with hW
  · rw [funext hh, fourier_sum, sum_eq_single_of_mem M hMS, hchi]
    · congr 1
      ext i
      simp only [mem_symmDiff, mem_union]
      have := fun hiW : i ∈ W => fun hiM : i ∈ M => disjoint_left.mp hW hiW (hM hiM)
      tauto
    · intro V hV hVM
      rw [hchi]
      refine fourier_eq_zero_of_dependsOn (hG V hV) fun hsub => ?_
      obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ V ↔ i ∈ M) := by
        by_contra hc
        push Not at hc
        exact hVM (Finset.ext hc)
      have hiS : i ∈ S := by
        by_cases hiV : i ∈ V
        · exact mem_powerset.mp hV hiV
        · exact hM (by tauto)
      have hiW : i ∉ W := fun h => disjoint_left.mp hW h hiS
      refine mem_compl.mp (hsub ?_) hiS
      rw [mem_symmDiff, mem_union]
      tauto
  · exact (fourier_eq_zero_of_dependsOn (hG M hMS) fun hsub =>
      hW (disjoint_left.mpr fun i hiW hiS => mem_compl.mp (hsub hiW) hiS)).symm

lemma coefIn_empty_of_dependsOn {S : Finset ι} {h : (ι → ℤˣ) → ℝ} (hh : DependsOn h Sᶜ)
    (x : ι → ℤˣ) : coefIn S ∅ h x = h x := by
  rw [coefIn_expansion S h x, sum_eq_single_of_mem ∅ (empty_mem_powerset S) fun V hV hV0 => by
    rw [coefIn_eq_zero_of_dependsOn hh (mem_powerset.mp hV) (nonempty_iff_ne_empty.mpr hV0),
      mul_zero], chi_empty, one_mul]

private lemma fourier_eq_zero_of_flip_eq {φ : (ι → ℤˣ) → ℝ} {j : ι}
    (hφ : ∀ x, φ (flip j x) = φ x) {U : Finset ι} (hj : j ∈ U) : fourier φ U = 0 := by
  have h : ∑ x, φ x * chi U x = 0 := by
    refine sum_eq_zero_of_flip_neg j _ fun x => ?_
    show φ (flip j x) * chi U (flip j x) = -(φ x * chi U x)
    rw [hφ, chi_flip_of_mem hj]
    ring
  simp only [fourier, h, mul_zero]

lemma coefIn_mul_left {S M : Finset ι} (hM : M ⊆ S) {u : (ι → ℤˣ) → ℝ} (hu : DependsOn u Sᶜ)
    (h : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    coefIn S M (fun y => u y * h y) x = u x * coefIn S M h x :=
  coefIn_eq_of_eq_sum (G := fun V y => u y * coefIn S V h y) hM
    (fun V _ => hu.mul (dependsOn_coefIn S V h))
    (fun y => by
      show u y * h y = ∑ V ∈ S.powerset, chi V y * (u y * coefIn S V h y)
      rw [coefIn_expansion S h y, mul_sum]
      exact sum_congr rfl fun V _ => by ring) x

/-- **(3)**: if the coefficient of `x^S` in `f` is a non-zero multiple of `u_F`, where `S` is a
set of `d - t > 0` indices disjoint from the equations of `F` and from `R(f (1 - 1_F))`, then
`f 1_F` has degree at most `d`. -/
theorem degLE_indicator_mul (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d)
    {F : Finset (ι → ℤˣ)} (hF : IsFlat F) {S : Finset ι} (hS : S.card + eqCount F = d)
    (hS0 : 0 < S.card) (hSF : Disjoint S (eqIdx F))
    (hSrel : ∀ j ∈ S, ∀ x, x ∉ F → f (flip j x) = f x)
    {lam : ℝ} (hlam : lam ≠ 0)
    (htop : ∀ U : Finset ι, Disjoint U S → fourier (toReal f) (S ∪ U) = lam * fourier (uFlat F) U) :
    DegLE (fun x => if x ∈ F then toReal f x else 0) d := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (ι → ℤˣ) → ℝ, φ = fun x => if x ∈ F then toReal f x else 0 :=
    ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (ι → ℤˣ) → ℝ, ρ = fun x => if x ∈ F then 0 else toReal f x :=
    ⟨_, rfl⟩
  rw [← hφ, show d = eqCount F + S.card by omega]
  have hφ0 : ∀ x, x ∉ F → φ x = 0 := fun x hx => by simp [hφ, hx]
  have hSne : S.Nonempty := card_pos.mp hS0
  have hSc : ∀ j ∈ S, j ∉ eqIdx F := fun j hj => disjoint_left.mp hSF hj
  have huS : DependsOn (uFlat F) Sᶜ := fun x y hxy =>
    dependsOn_uFlat F x y fun j hj => hxy j (mem_compl.mpr fun hjS => hSc j hjS hj)
  have hρ0 : ∀ U : Finset ι, ¬ Disjoint U S → fourier ρ U = 0 := fun U hU => by
    obtain ⟨j, hjU, hjS⟩ := not_disjoint_iff.mp hU
    have hmem : ∀ x, flip j x ∈ F ↔ x ∈ F := fun x => by
      have h := flip_mem_hull_iff hF.1 (hSc j hjS) (x := x)
      rwa [hF.2] at h
    refine fourier_eq_zero_of_flip_eq (fun x => ?_) hjU
    by_cases hx : x ∈ F
    · simp [hρ, hx, (hmem x).mpr hx]
    · simp [hρ, hx, (hmem x).not.mpr hx, toReal, hSrel j hjS x hx]
  have hsplit : ∀ U, fourier (toReal f) U = fourier φ U + fourier ρ U := fun U => by
    rw [← fourier_add]
    congr 1
    funext x
    by_cases hx : x ∈ F <;> simp [hφ, hρ, hx]
  have hcoefφ : ∀ V, V ⊆ S → V.Nonempty → ∀ x, coefIn S V φ x = coefIn S V (toReal f) x :=
    fun V hV hV0 => coefIn_congr fun W _ => by
      obtain ⟨i, hi⟩ := hV0
      rw [hsplit, hρ0 _ (not_disjoint_iff.mpr ⟨i, mem_union_left W hi, hV hi⟩), add_zero]
  have hPdep : DependsOn (param F φ) (reps F) := dependsOn_param F φ
  have hφP : ∀ V, V ⊆ S → ∀ x, coefIn S V φ x = uFlat F x * coefIn S V (param F φ) x :=
    fun V hV x => by rw [coefIn_congr_fun (eq_uFlat_mul_param hF hφ0), coefIn_mul_left hV huS]
  have hdegV : ∀ V, V ⊆ S → V.Nonempty →
      DegLE (coefIn S V (param F φ)) (S.card - V.card) := fun V hV hV0 => by
    have hVS := card_le_card hV
    refine (degLE_uFlat_mul_iff hF (hPdep.coefIn S V) _).mp ?_
    exact ((hf.coefIn S hV).congr fun x => by rw [← hcoefφ V hV hV0, hφP V hV]).mono
      (by omega)
  have hPS : ∀ x, coefIn S S (param F φ) x = lam := fun x => by
    have h1 : coefIn S S (toReal f) (lift F x) = lam * uFlat F (lift F x) := by
      rw [← coefIn_empty_of_dependsOn huS, coefIn, coefIn, mul_sum]
      exact sum_congr rfl fun W hW => by rw [htop W (mem_filter.mp hW).2, empty_union]; ring
    have hu : uFlat F (lift F x) ≠ 0 := fun h => by
      have h2 := uFlat_sq hF (lift F x)
      rw [if_pos (lift_mem hF x), h] at h2
      norm_num at h2
    rw [← hcoefφ S subset_rfl hSne, hφP S subset_rfl] at h1
    rw [← (hPdep.coefIn S S) _ _ fun r hr => lift_apply_of_mem_reps F x hr]
    exact mul_left_cancel₀ hu (h1.trans (mul_comm _ _))
  have hP2 : ∀ x, param F φ x * param F φ x = 1 := fun x => by
    have h1 := toReal_sq f (lift F x)
    have h2 := uFlat_sq hF (lift F x)
    rw [if_pos (lift_mem hF x)] at h2
    have h3 : param F φ x = toReal f (lift F x) * uFlat F (lift F x) := by
      simp [param, hφ, lift_mem hF x]
    rw [h3]
    linear_combination uFlat F (lift F x) ^ 2 * h1 + h2
  obtain ⟨Q, hQ⟩ : ∃ Q : (ι → ℤˣ) → ℝ,
      ∀ x, Q x = ∑ V ∈ S.powerset.erase ∅, chi V x * coefIn S V (param F φ) x :=
    ⟨_, fun _ => rfl⟩
  have hPQ : ∀ x, param F φ x = coefIn S ∅ (param F φ) x + Q x := fun x => by
    rw [hQ, coefIn_expansion S (param F φ) x, ← add_sum_erase _ _ (empty_mem_powerset S),
      chi_empty, one_mul]
  have hQdeg : DegLE Q S.card := by
    have h : ∀ V ∈ S.powerset.erase ∅,
        DegLE (fun x => chi V x * coefIn S V (param F φ) x) S.card := fun V hV => by
      obtain ⟨hV0, hV⟩ := mem_erase.mp hV
      have hVS := mem_powerset.mp hV
      have := card_le_card hVS
      exact ((degLE_chi V).mul (hdegV V hVS (nonempty_iff_ne_empty.mpr hV0))).mono (by omega)
    exact (DegLE.sum h).congr fun x => (hQ x).symm
  have hP₀dep : DependsOn (coefIn S ∅ (param F φ)) Sᶜ := dependsOn_coefIn S ∅ _
  have hQS : ∀ x, coefIn S S Q x = lam := fun x => by
    have h := coefIn_congr_fun (S := S) (V := S) hPQ x
    rw [coefIn_add, coefIn_eq_zero_of_dependsOn hP₀dep subset_rfl hSne, zero_add, hPS] at h
    exact h.symm
  have hkey : ∀ x, coefIn S ∅ (param F φ) x * (2 * lam) +
      coefIn S S (fun y => Q y * Q y) x = 0 := fun x => by
    have h1 : ∀ y, (1 : ℝ) = coefIn S ∅ (param F φ) y * coefIn S ∅ (param F φ) y +
        coefIn S ∅ (param F φ) y * (2 * Q y) + Q y * Q y := fun y => by
      have h := hP2 y
      rw [hPQ y] at h
      linear_combination -h
    have h2 := coefIn_congr_fun (S := S) (V := S) h1 x
    rw [coefIn_add, coefIn_add, coefIn_mul_left subset_rfl hP₀dep,
      coefIn_mul_left subset_rfl hP₀dep, coefIn_const_mul, hQS,
      coefIn_eq_zero_of_dependsOn hP₀dep subset_rfl hSne,
      coefIn_eq_zero_of_dependsOn (h := fun _ => (1 : ℝ)) (fun _ _ _ => rfl) subset_rfl hSne]
      at h2
    linear_combination -h2
  have hP₀deg : DegLE (coefIn S ∅ (param F φ)) S.card := by
    have h := ((hQdeg.mul hQdeg).coefIn S subset_rfl).const_mul (-(2 * lam)⁻¹)
    rw [show S.card + S.card - S.card = S.card by omega] at h
    have h2 : (2 * lam)⁻¹ * (2 * lam) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero hlam)
    exact h.congr fun x => by
      linear_combination (-(2 * lam)⁻¹) * hkey x + coefIn S ∅ (param F φ) x * h2
  exact (degLE_iff_param hF hφ0 S.card).mpr
    ((hP₀deg.add hQdeg).congr fun x => (hPQ x).symm)

end MaximalRelevantVariables
end MRV_File_BlockFlat

-- === FILE: Config.lean ===
section MRV_File_Config


/-!
# The optimal configuration of Section 4

At the first degree `d = k + 1` where the formula fails, the paper fixes a Boolean function `f` of
degree at most `d` with `R(f) = N` relevant variables and an index `i ∈ R(f)` chosen so that
`Inf_i(f)` is least, then `R(D_i f)` least, then the number `c` of independent equations
`x_a x_b = ±1` on `{D_i f ≠ 0}` is greatest. This file packages that choice and its parameters.
-/



namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Rename

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private def cubeEmb (e : ι ≃ κ) : (ι → ℤˣ) ↪ (κ → ℤˣ) :=
  ⟨fun x k => x (e.symm k), fun x y h => funext fun i => by simpa using congrFun h (e i)⟩

private lemma cubeEmb_apply (e : ι ≃ κ) (x : ι → ℤˣ) (k : κ) : cubeEmb e x k = x (e.symm k) :=
  rfl

private lemma supp_comp (e : ι ≃ κ) (φ : (ι → ℤˣ) → ℝ) :
    supp (fun w : κ → ℤˣ => φ (fun j => w (e j))) = (supp φ).map (cubeEmb e) := by
  ext w
  simp only [mem_supp, Finset.mem_map]
  constructor
  · exact fun hw => ⟨fun j => w (e j), hw, funext fun k => by simp [cubeEmb_apply]⟩
  · rintro ⟨x, hx, rfl⟩
    simpa [cubeEmb_apply] using hx

private lemma rel_comp (e : ι ≃ κ) (φ : (ι → ℤˣ) → ℝ) :
    rel (fun w : κ → ℤˣ => φ (fun j => w (e j))) = (rel φ).map e.toEmbedding := by
  ext k
  have hflip : ∀ w : κ → ℤˣ,
      (fun j => flip k w (e j)) = flip (e.symm k) (fun j => w (e j)) := fun w => by
    funext j
    by_cases hj : j = e.symm k
    · subst hj
      simp [flip]
    · have hk : e j ≠ k := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
      simp [flip, Function.update_of_ne hj, Function.update_of_ne hk]
  rw [Finset.mem_map_equiv, mem_rel, mem_rel]
  simp only [hflip]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, hw⟩
  · rintro ⟨x, hx⟩
    refine ⟨cubeEmb e x, ?_⟩
    simpa [cubeEmb_apply] using hx

private lemma linked_map_cubeEmb (e : ι ≃ κ) (S : Finset (ι → ℤˣ)) (a b : κ) :
    Linked (S.map (cubeEmb e)) a b ↔ Linked S (e.symm a) (e.symm b) := by
  simp only [Linked, Finset.forall_mem_map, cubeEmb_apply]

private lemma card_blocks_map_cubeEmb (e : ι ≃ κ) (S : Finset (ι → ℤˣ)) :
    (blocks (S.map (cubeEmb e))).card = (blocks S).card := by
  classical
  refine Finset.card_nbij' (fun B => B.map e.symm.toEmbedding) (fun B => B.map e.toEmbedding)
    (fun B hB => ?_) (fun B hB => ?_) (fun B _ => ?_) (fun B _ => ?_)
  · obtain ⟨a, rfl⟩ := mem_blocks.mp (Finset.mem_coe.mp hB)
    refine Finset.mem_coe.mpr (mem_blocks.mpr ⟨e.symm a, ?_⟩)
    ext b
    simp [Finset.mem_map_equiv, linked_map_cubeEmb]
  · obtain ⟨a, rfl⟩ := mem_blocks.mp (Finset.mem_coe.mp hB)
    refine Finset.mem_coe.mpr (mem_blocks.mpr ⟨e a, ?_⟩)
    ext b
    simp [Finset.mem_map_equiv, linked_map_cubeEmb]
  · ext b
    simp [Finset.mem_map_equiv]
  · ext b
    simp [Finset.mem_map_equiv]

private lemma eqCount_map_cubeEmb (e : ι ≃ κ) (S : Finset (ι → ℤˣ)) :
    eqCount (S.map (cubeEmb e)) = eqCount S := by
  unfold eqCount
  rw [card_blocks_map_cubeEmb, Fintype.card_congr e]

lemma deriv_toReal_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    deriv (e i) (toReal (comap e f)) = fun w => deriv i (toReal f) (fun j => w (e j)) := by
  funext w
  have hupd : ∀ v : ℤˣ, (fun j => Function.update w (e i) v (e j)) =
      Function.update (fun j => w (e j)) i v := fun v =>
    Function.update_comp_eq_of_injective w e.injective i v
  simp only [deriv, toReal, comap, hupd]

end Rename

/-- The influence is invariant under a renaming of the variables. -/
lemma infl_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι)
    [Fintype κ] [DecidableEq κ] : infl (comap e f) (e i) = infl f i := by
  unfold infl
  rw [deriv_toReal_comap, supp_comp, Finset.card_map, Fintype.card_congr e]

/-- The number of relevant variables of the derivative is invariant under renaming. -/
lemma card_rel_deriv_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι)
    [Fintype κ] [DecidableEq κ] :
    (rel (deriv (e i) (toReal (comap e f)))).card = (rel (deriv i (toReal f))).card := by
  rw [deriv_toReal_comap, rel_comp, Finset.card_map]

/-- The number of independent equations on the support of the derivative is invariant under
renaming. -/
lemma eqCount_supp_deriv_comap (e : ι ≃ κ) (f : (ι → ℤˣ) → ℤˣ) (i : ι)
    [Fintype κ] [DecidableEq κ] :
    eqCount (supp (deriv (e i) (toReal (comap e f)))) =
      eqCount (supp (deriv i (toReal f))) := by
  rw [deriv_toReal_comap, supp_comp, eqCount_map_cubeEmb]

section Extremal

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma exists_infl_mul_two_pow_eq (g : (κ → ℤˣ) → ℤˣ) {d : ℕ} (hg : DegLE (toReal g) d)
    (j : κ) : ∃ z : ℕ, infl g j * 2 ^ (2 * d + 1) = z := by
  obtain ⟨z, hz⟩ := weight_grid (isTernary_deriv_toReal g j)
    ((hg.deriv j).mono (by omega : d - 1 ≤ d + 1)) (Nat.le_add_left 1 d)
  rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega] at hz
  have hz' : ((supp (deriv j (toReal g))).card : ℝ) * 2 ^ (2 * d + 1) =
      z * 2 ^ Fintype.card κ := by
    exact_mod_cast hz
  refine ⟨z, ?_⟩
  rw [infl, div_mul_eq_mul_div, hz', mul_div_cancel_right₀ _ two_pow_card_ne_zero]

lemma eqCount_supp_deriv_le (g : (κ → ℤˣ) → ℤˣ) {k : ℕ} (hg : DegLE (toReal g) (k + 1))
    {j : κ} (hj : j ∈ relSet g) : eqCount (supp (deriv j (toReal g))) ≤ k := by
  obtain ⟨x₀, hx₀⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hj)
  have hne : (supp (deriv j (toReal g))).Nonempty := ⟨x₀, mem_supp.mpr hx₀⟩
  have hd : DegLE (deriv j (toReal g)) k := by simpa using hg.deriv j
  have h1 : 2 ^ Fintype.card κ ≤ 2 ^ k * (supp (deriv j (toReal g))).card :=
    card_support_ge hd hx₀
  have h2 := card_hull_mul hne
  have h3 := Finset.card_le_card (subset_hull (supp (deriv j (toReal g))))
  have hpos : 0 < (hull (supp (deriv j (toReal g)))).card :=
    Finset.card_pos.mpr (hne.mono (subset_hull _))
  have h4 : (hull (supp (deriv j (toReal g)))).card * 2 ^ eqCount (supp (deriv j (toReal g))) ≤
      (hull (supp (deriv j (toReal g)))).card * 2 ^ k := by
    rw [h2, mul_comm]
    exact h1.trans (Nat.mul_le_mul_left _ h3)
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (Nat.le_of_mul_le_mul_left h4 hpos)

end Extremal

/-- The optimal configuration at degree `k + 1`: a Boolean function `f` with the maximal number of
relevant variables and a relevant index `i` that is lexicographically optimal for
`(Inf_i(f), R(D_i f), -c)`. -/
structure Config (k : ℕ) where
  /-- The number of variables. -/
  n : ℕ
  /-- The Boolean function. -/
  f : (Fin n → ℤˣ) → ℤˣ
  /-- The chosen relevant index. -/
  i : Fin n
  /-- The degree is at most `k + 1`. -/
  deg : DegLE (toReal f) (k + 1)
  /-- `f` has `R_{k+1}` relevant variables. -/
  card_rel : (relSet f).card = R (k + 1)
  /-- `i` is relevant. -/
  irel : i ∈ relSet f
  /-- The influence of `i` is least over all Boolean functions with `R_{k+1}` relevant variables. -/
  min_infl : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ),
    DegLE (toReal g) (k + 1) → (relSet g).card = R (k + 1) → j ∈ relSet g →
    infl f i ≤ infl g j
  /-- `R(D_i f)` is least among those of least influence. -/
  min_relDeriv : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ),
    DegLE (toReal g) (k + 1) → (relSet g).card = R (k + 1) → j ∈ relSet g →
    infl g j ≤ infl f i →
    (rel (deriv i (toReal f))).card ≤ (rel (deriv j (toReal g))).card
  /-- `c` is greatest among those of least influence and least `R(D_i f)`. -/
  max_c : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ),
    DegLE (toReal g) (k + 1) → (relSet g).card = R (k + 1) → j ∈ relSet g →
    infl g j ≤ infl f i → (rel (deriv j (toReal g))).card ≤ (rel (deriv i (toReal f))).card →
    eqCount (supp (deriv j (toReal g))) ≤ eqCount (supp (deriv i (toReal f)))

/-- The optimal configuration exists. -/
theorem nonempty_config (k : ℕ) : Nonempty (Config k) := by
  classical
  let P₁ : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), DegLE (toReal g) (k + 1) ∧ (relSet g).card = R (k + 1) ∧
      j ∈ relSet g ∧ infl g j * 2 ^ (2 * (k + 1) + 1) = m
  have h₁ : ∃ m, P₁ m := by
    obtain ⟨n, f, hf, hcard⟩ := exists_extremizer (k + 1)
    obtain ⟨j, hj⟩ : (relSet f).Nonempty := by
      rw [← Finset.card_pos, hcard]
      exact one_le_R (Nat.le_add_left 1 k)
    obtain ⟨z, hz⟩ := exists_infl_mul_two_pow_eq f hf j
    exact ⟨z, Fin n, inferInstance, inferInstance, f, j, hf, hcard, hj, hz⟩
  let P₂ : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), DegLE (toReal g) (k + 1) ∧ (relSet g).card = R (k + 1) ∧
      j ∈ relSet g ∧ infl g j * 2 ^ (2 * (k + 1) + 1) = Nat.find h₁ ∧
      (rel (deriv j (toReal g))).card = m
  have h₂ : ∃ m, P₂ m := by
    obtain ⟨κ, _, _, g, j, hg, hcard, hj, hz⟩ := Nat.find_spec h₁
    exact ⟨_, κ, inferInstance, inferInstance, g, j, hg, hcard, hj, hz, rfl⟩
  let P₃ : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), DegLE (toReal g) (k + 1) ∧ (relSet g).card = R (k + 1) ∧
      j ∈ relSet g ∧ infl g j * 2 ^ (2 * (k + 1) + 1) = Nat.find h₁ ∧
      (rel (deriv j (toReal g))).card = Nat.find h₂ ∧ eqCount (supp (deriv j (toReal g))) = m
  obtain ⟨m, hm⟩ : ∃ m, P₃ m := by
    obtain ⟨κ, _, _, g, j, hg, hcard, hj, hz, hr⟩ := Nat.find_spec h₂
    exact ⟨_, κ, inferInstance, inferInstance, g, j, hg, hcard, hj, hz, hr, rfl⟩
  have hmk : m ≤ k := by
    obtain ⟨κ, _, _, g, j, hg, -, hj, -, -, rfl⟩ := hm
    exact eqCount_supp_deriv_le g hg hj
  obtain ⟨κ, _, _, g, j, hg, hcard, hj, hz, hr, hc⟩ := Nat.findGreatest_spec hmk hm
  have hmin : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (g' : (κ' → ℤˣ) → ℤˣ) (j' : κ'),
      DegLE (toReal g') (k + 1) → (relSet g').card = R (k + 1) → j' ∈ relSet g' →
      infl g j ≤ infl g' j' := by
    intro κ' _ _ g' j' hg' hcard' hj'
    obtain ⟨z', hz'⟩ := exists_infl_mul_two_pow_eq g' hg' j'
    have hle : Nat.find h₁ ≤ z' :=
      Nat.find_min' h₁ ⟨κ', inferInstance, inferInstance, g', j', hg', hcard', hj', hz'⟩
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ (2 * (k + 1) + 1))
    rw [hz, hz']
    exact_mod_cast hle
  have hinfl : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (g' : (κ' → ℤˣ) → ℤˣ) (j' : κ'),
      DegLE (toReal g') (k + 1) → (relSet g').card = R (k + 1) → j' ∈ relSet g' →
      infl g' j' ≤ infl g j → infl g' j' * 2 ^ (2 * (k + 1) + 1) = Nat.find h₁ := by
    intro κ' _ _ g' j' hg' hcard' hj' hle
    rw [le_antisymm hle (hmin g' j' hg' hcard' hj'), hz]
  have hrel : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (g' : (κ' → ℤˣ) → ℤˣ) (j' : κ'),
      DegLE (toReal g') (k + 1) → (relSet g').card = R (k + 1) → j' ∈ relSet g' →
      infl g' j' ≤ infl g j → Nat.find h₂ ≤ (rel (deriv j' (toReal g'))).card := by
    intro κ' _ _ g' j' hg' hcard' hj' hle
    exact Nat.find_min' h₂ ⟨κ', inferInstance, inferInstance, g', j', hg', hcard', hj',
      hinfl g' j' hg' hcard' hj' hle, rfl⟩
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  refine ⟨{
    n := Fintype.card κ
    f := comap e g
    i := e j
    deg := hg.comap e
    card_rel := (card_relSet_comap e g).trans hcard
    irel := mem_relSet.mpr ((isRel_comap e g j).mpr (mem_relSet.mp hj))
    min_infl := ?_
    min_relDeriv := ?_
    max_c := ?_ }⟩
  · intro κ' _ _ g' j' hg' hcard' hj'
    rw [infl_comap]
    exact hmin g' j' hg' hcard' hj'
  · intro κ' _ _ g' j' hg' hcard' hj' hle
    rw [infl_comap] at hle
    rw [card_rel_deriv_comap, hr]
    exact hrel g' j' hg' hcard' hj' hle
  · intro κ' _ _ g' j' hg' hcard' hj' hle hle'
    rw [infl_comap] at hle
    rw [card_rel_deriv_comap, hr] at hle'
    rw [eqCount_supp_deriv_comap, hc]
    exact Nat.le_findGreatest (eqCount_supp_deriv_le g' hg' hj')
      ⟨κ', inferInstance, inferInstance, g', j', hg', hcard', hj', hinfl g' j' hg' hcard' hj' hle,
        le_antisymm hle' (hrel g' j' hg' hcard' hj' hle), rfl⟩

namespace Config

variable {k : ℕ} (cfg : Config k)

/-- The support `{D_i f ≠ 0}` of the derivative. -/
noncomputable def derivSupp : Finset (Fin cfg.n → ℤˣ) := supp (deriv cfg.i (toReal cfg.f))

/-- The derivative `D_i f`. -/
noncomputable def deriv1 : (Fin cfg.n → ℤˣ) → ℝ := deriv cfg.i (toReal cfg.f)

/-- The set `A` given by the equations `x_a x_b = ±1` on `{D_i f ≠ 0}`. -/
noncomputable def Aset : Finset (Fin cfg.n → ℤˣ) := hull cfg.derivSupp

/-- The number `c` of independent equations. -/
noncomputable def cval : ℕ := eqCount cfg.derivSupp

/-- `s = k - c`. -/
noncomputable def sval : ℕ := k - cfg.cval

/-- The parameter function `P = D_i f / u_A`. -/
noncomputable def Pfun : (Fin cfg.n → ℤˣ) → ℝ := param cfg.Aset cfg.deriv1

/-- `h = R(P)`. -/
noncomputable def hval : ℕ := (rel cfg.Pfun).card

/-- `r = 2^k Inf_i(f) = 2^s 𝔼_A P²`. -/
noncomputable def rval : ℝ := 2 ^ k * infl cfg.f cfg.i

lemma derivSupp_nonempty : cfg.derivSupp.Nonempty := by
  obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv cfg.f cfg.i).mp (mem_relSet.mp cfg.irel)
  exact ⟨x, mem_supp.mpr hx⟩

lemma isFlat_Aset : IsFlat cfg.Aset :=
  isFlat_hull cfg.derivSupp_nonempty

/-- `{D_i f ≠ 0} ⊆ A` and `A` is given by the equations valid on it. -/
lemma derivSupp_subset_Aset : cfg.derivSupp ⊆ cfg.Aset :=
  subset_hull _

lemma cval_le : cfg.cval ≤ k :=
  eqCount_supp_deriv_le cfg.f cfg.deg cfg.irel

lemma cval_add_sval : cfg.cval + cfg.sval = k := by
  have h := cfg.cval_le
  show cfg.cval + (k - cfg.cval) = k
  omega

end Config

end MaximalRelevantVariables
end MRV_File_Config

-- === FILE: SideDoubling.lean ===
section MRV_File_SideDoubling


/-!
# Restrictions to `x_a = ε x_b` used twice: (7) and (8)

For distinct indices `a, b`, the function `f_ε` is `f` on `x_a = ε x_b`, written with `x_b`.
The construction of (7) uses the side `x_a x_b = ε` on both sides, with new indices in place of a
set `V` of indices on the other side, and with `x_a` replaced by `-x_a` there.
-/



namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}

/-- `f_ε`: the function `f` on `x_a = ε x_b`, written with `x_b`. -/
def onSide (a b : ι) (ε : ℤˣ) (φ : (ι → ℤˣ) → α) : (ι → ℤˣ) → α :=
  fun x => φ (Function.update x a (ε * x b))

/-- `V_ε`: the indices different from `a, b` which are relevant on `x_a x_b = ε` only. -/
noncomputable def onlyOn (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (ε : ℤˣ) : Finset ι :=
  (relSet (onSide a b ε f) \ relSet (onSide a b (-ε) f)) \ {a, b}

/-- The indices different from `a, b` which are relevant on both sides. -/
noncomputable def onBoth (f : (ι → ℤˣ) → ℤˣ) (a b : ι) : Finset ι :=
  (relSet (onSide a b 1 f) ∩ relSet (onSide a b (-1) f)) \ {a, b}

/-- The point read on the side `x_a x_b = -ε`: new indices in place of `V`, and `-x_a`. -/
def otherPt (a : ι) (V : Finset ι) (w : ι ⊕ V → ℤˣ) : ι → ℤˣ :=
  fun j => if h : j ∈ V then w (Sum.inr ⟨j, h⟩) else if j = a then -w (Sum.inl a) else w (Sum.inl j)

/-- The construction of (7): the side `x_a x_b = ε` is used on both sides, with new indices in
place of `V` on the other side. -/
def dbl (a b : ι) (ε : ℤˣ) (V : Finset ι) (φ : (ι → ℤˣ) → α) (w : ι ⊕ V → ℤˣ) : α :=
  if w (Sum.inl a) * w (Sum.inl b) = ε then φ (fun j => w (Sum.inl j)) else φ (otherPt a V w)

/-! ### Signs, sides and relevant variables -/

lemma units_mul_eq_iff_eq_mul {u v e : ℤˣ} : u * v = e ↔ u = e * v := by
  constructor <;> rintro rfl <;> rw [mul_assoc, Int.units_mul_self, mul_one]

lemma units_mul_ne_iff_eq_neg_mul {u v e : ℤˣ} : u * v ≠ e ↔ u = -e * v := by
  rw [Int.units_ne_iff_eq_neg, units_mul_eq_iff_eq_mul]

lemma onSide_of_mul_eq (φ : (ι → ℤˣ) → α) {a b : ι} {ε : ℤˣ} {x : ι → ℤˣ}
    (hx : x a * x b = ε) : onSide a b ε φ x = φ x := by
  rw [onSide, ← units_mul_eq_iff_eq_mul.mp hx, Function.update_eq_self]

lemma isRel_onSide_iff (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) {j : ι}
    (hja : j ≠ a) (hjb : j ≠ b) :
    IsRel (onSide a b ε f) j ↔ ∃ x : ι → ℤˣ, x a * x b = ε ∧ f (flip j x) ≠ f x := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨Function.update z a (ε * z b), ?_, ?_⟩
    · rw [Function.update_self, Function.update_of_ne hab.symm, mul_assoc, Int.units_mul_self,
        mul_one]
    · have h : Function.update (Function.update z j (-z j)) a
          (ε * Function.update z j (-z j) b) = flip j (Function.update z a (ε * z b)) := by
        rw [Function.update_of_ne hjb.symm, flip, Function.update_of_ne hja,
          Function.update_comm hja]
      simp only [onSide] at hz
      rwa [h] at hz
  · rintro ⟨x, hx, hne⟩
    refine ⟨x, ?_⟩
    have hfx : flip j x a * flip j x b = ε := by
      rwa [flip, Function.update_of_ne hja.symm, Function.update_of_ne hjb.symm]
    rw [onSide_of_mul_eq f hx]
    exact (onSide_of_mul_eq f hfx).trans_ne hne

lemma apply_eq_of_disjoint_relSet {g : (ι → ℤˣ) → ℤˣ} {D : Finset ι}
    (hD : Disjoint D (relSet g)) {x y : ι → ℤˣ} (hxy : ∀ k ∉ D, x k = y k) : g x = g y := by
  induction D using Finset.induction_on generalizing x with
  | empty => exact congrArg g (funext fun k => hxy k (notMem_empty k))
  | insert j D hjD ih =>
    obtain ⟨hj, hD⟩ := disjoint_insert_left.mp hD
    rw [mem_relSet, IsRel, not_exists] at hj
    have h1 : g (Function.update x j (y j)) = g y := by
      refine ih hD fun k hk => ?_
      by_cases hkj : k = j
      · rw [hkj, Function.update_self]
      · rw [Function.update_of_ne hkj]
        exact hxy k (by simp [hkj, hk])
    rw [← h1]
    rcases eq_or_ne (y j) (x j) with h | h
    · rw [h, Function.update_eq_self]
    · rw [Int.units_ne_iff_eq_neg.mp h]
      exact (not_not.mp (hj x)).symm

/-! ### Evaluating the construction -/

lemma dbl_of_mul_eq (φ : (ι → ℤˣ) → α) {a b : ι} {ε : ℤˣ} {V : Finset ι} {w : ι ⊕ V → ℤˣ}
    (h : w (Sum.inl a) * w (Sum.inl b) = ε) : dbl a b ε V φ w = φ (fun j => w (Sum.inl j)) :=
  if_pos h

lemma dbl_of_mul_ne (φ : (ι → ℤˣ) → α) {a b : ι} {ε : ℤˣ} {V : Finset ι} {w : ι ⊕ V → ℤˣ}
    (h : w (Sum.inl a) * w (Sum.inl b) ≠ ε) : dbl a b ε V φ w = φ (otherPt a V w) :=
  if_neg h

lemma otherPt_of_mem (a : ι) {V : Finset ι} (w : ι ⊕ V → ℤˣ) {j : ι} (hj : j ∈ V) :
    otherPt a V w j = w (Sum.inr ⟨j, hj⟩) :=
  dif_pos hj

lemma otherPt_self {a : ι} {V : Finset ι} (haV : a ∉ V) (w : ι ⊕ V → ℤˣ) :
    otherPt a V w a = -w (Sum.inl a) := by
  simp [otherPt, haV]

lemma otherPt_of_notMem {a : ι} {V : Finset ι} (w : ι ⊕ V → ℤˣ) {j : ι} (hj : j ∉ V)
    (hja : j ≠ a) : otherPt a V w j = w (Sum.inl j) := by
  simp only [otherPt, dif_neg hj, if_neg hja]

lemma otherPt_mul_otherPt {a b : ι} (hab : a ≠ b) {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V)
    (w : ι ⊕ V → ℤˣ) :
    otherPt a V w a * otherPt a V w b = -(w (Sum.inl a) * w (Sum.inl b)) := by
  rw [otherPt_self haV, otherPt_of_notMem w hbV hab.symm, neg_mul]

lemma inl_update_inl {V : Finset ι} (w : ι ⊕ V → ℤˣ) (j : ι) (v : ℤˣ) :
    (fun k => Function.update w (Sum.inl j) v (Sum.inl k)) =
      Function.update (fun k => w (Sum.inl k)) j v :=
  Function.update_comp_eq_of_injective w Sum.inl_injective j v

lemma inl_update_inr {V : Finset ι} (w : ι ⊕ V → ℤˣ) (j : V) (v : ℤˣ) :
    (fun k => Function.update w (Sum.inr j) v (Sum.inl k)) = fun k => w (Sum.inl k) :=
  funext fun _ => Function.update_of_ne Sum.inl_ne_inr _ _

lemma side_update_inl {a b : ι} {V : Finset ι} (w : ι ⊕ V → ℤˣ) {j : ι} (hja : j ≠ a)
    (hjb : j ≠ b) (v : ℤˣ) :
    Function.update w (Sum.inl j) v (Sum.inl a) * Function.update w (Sum.inl j) v (Sum.inl b) =
      w (Sum.inl a) * w (Sum.inl b) := by
  rw [Function.update_of_ne (by simpa using hja.symm),
    Function.update_of_ne (by simpa using hjb.symm)]

lemma side_update_inr {a b : ι} {V : Finset ι} (w : ι ⊕ V → ℤˣ) (j : V) (v : ℤˣ) :
    Function.update w (Sum.inr j) v (Sum.inl a) * Function.update w (Sum.inr j) v (Sum.inl b) =
      w (Sum.inl a) * w (Sum.inl b) := by
  rw [Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr]

lemma otherPt_update_inl_of_mem (a : ι) {V : Finset ι} (w : ι ⊕ V → ℤˣ) {j : ι} (hj : j ∈ V)
    (v : ℤˣ) : otherPt a V (Function.update w (Sum.inl j) v) = otherPt a V w := by
  funext k
  by_cases hk : k ∈ V
  · rw [otherPt_of_mem a _ hk, otherPt_of_mem a _ hk, Function.update_of_ne Sum.inr_ne_inl]
  · have hne : ∀ l, l ∉ V → (Sum.inl l : ι ⊕ V) ≠ Sum.inl j :=
      fun l hl h => hl (Sum.inl_injective h ▸ hj)
    simp only [otherPt, dif_neg hk]
    split_ifs with hka
    · rw [Function.update_of_ne (hne a (hka ▸ hk))]
    · rw [Function.update_of_ne (hne k hk)]

lemma otherPt_update_inl_of_notMem {a : ι} {V : Finset ι} (w : ι ⊕ V → ℤˣ) {j : ι}
    (hj : j ∉ V) (hja : j ≠ a) (v : ℤˣ) :
    otherPt a V (Function.update w (Sum.inl j) v) = Function.update (otherPt a V w) j v := by
  funext k
  by_cases hkj : k = j
  · rw [hkj, Function.update_self, otherPt_of_notMem _ hj hja, Function.update_self]
  · have hkj' : (Sum.inl k : ι ⊕ V) ≠ Sum.inl j := by simpa using hkj
    rw [Function.update_of_ne hkj]
    by_cases hk : k ∈ V
    · rw [otherPt_of_mem a _ hk, otherPt_of_mem a _ hk, Function.update_of_ne Sum.inr_ne_inl]
    · by_cases hka : k = a
      · rw [hka] at hk hkj' ⊢
        rw [otherPt_self hk, otherPt_self hk, Function.update_of_ne hkj']
      · rw [otherPt_of_notMem _ hk hka, otherPt_of_notMem _ hk hka, Function.update_of_ne hkj']

lemma otherPt_update_inr (a : ι) {V : Finset ι} (w : ι ⊕ V → ℤˣ) (j : V) (v : ℤˣ) :
    otherPt a V (Function.update w (Sum.inr j) v) = Function.update (otherPt a V w) j v := by
  funext k
  by_cases hkj : k = j
  · rw [hkj, Function.update_self, otherPt_of_mem a _ j.2, Function.update_self]
  · rw [Function.update_of_ne hkj]
    by_cases hk : k ∈ V
    · have hne : (Sum.inr ⟨k, hk⟩ : ι ⊕ V) ≠ Sum.inr j :=
        fun h => hkj (congrArg Subtype.val (Sum.inr_injective h))
      rw [otherPt_of_mem a _ hk, otherPt_of_mem a _ hk, Function.update_of_ne hne]
    · by_cases hka : k = a
      · rw [hka] at hk ⊢
        rw [otherPt_self hk, otherPt_self hk, Function.update_of_ne Sum.inl_ne_inr]
      · rw [otherPt_of_notMem _ hk hka, otherPt_of_notMem _ hk hka,
          Function.update_of_ne Sum.inl_ne_inr]

lemma dbl_update_inl_of_notMem (φ : (ι → ℤˣ) → α) {a b : ι} (ε : ℤˣ) {V : Finset ι} {j : ι}
    (hja : j ≠ a) (hjb : j ≠ b) (hjV : j ∉ V) (w : ι ⊕ V → ℤˣ) (v : ℤˣ) :
    dbl a b ε V φ (Function.update w (Sum.inl j) v) =
      dbl a b ε V (fun y => φ (Function.update y j v)) w := by
  simp only [dbl, side_update_inl w hja hjb, inl_update_inl,
    otherPt_update_inl_of_notMem w hjV hja]

lemma dbl_update_inl_of_mem (φ : (ι → ℤˣ) → α) {a b : ι} (ε : ℤˣ) {V : Finset ι}
    (haV : a ∉ V) (hbV : b ∉ V) {j : ι} (hjV : j ∈ V) (w : ι ⊕ V → ℤˣ) (v : ℤˣ) :
    dbl a b ε V φ (Function.update w (Sum.inl j) v) =
      if w (Sum.inl a) * w (Sum.inl b) = ε then φ (Function.update (fun k => w (Sum.inl k)) j v)
      else φ (otherPt a V w) := by
  have hja : j ≠ a := fun h => haV (h ▸ hjV)
  have hjb : j ≠ b := fun h => hbV (h ▸ hjV)
  simp only [dbl, side_update_inl w hja hjb, inl_update_inl, otherPt_update_inl_of_mem a w hjV]

lemma dbl_update_inr (φ : (ι → ℤˣ) → α) (a b : ι) (ε : ℤˣ) {V : Finset ι} (w : ι ⊕ V → ℤˣ)
    (j : V) (v : ℤˣ) :
    dbl a b ε V φ (Function.update w (Sum.inr j) v) =
      if w (Sum.inl a) * w (Sum.inl b) = ε then φ (fun k => w (Sum.inl k))
      else φ (Function.update (otherPt a V w) j v) := by
  simp only [dbl, side_update_inr, inl_update_inr, otherPt_update_inr]

lemma otherPt_elim {a : ι} {V : Finset ι} (haV : a ∉ V) (x : ι → ℤˣ) :
    otherPt a V (Sum.elim (Function.update x a (-x a)) fun k => x k) = x := by
  funext k
  by_cases hk : k ∈ V
  · rw [otherPt_of_mem a _ hk]
    rfl
  · by_cases hka : k = a
    · rw [hka, otherPt_self haV, Sum.elim_inl, Function.update_self, neg_neg]
    · rw [otherPt_of_notMem _ hk hka, Sum.elim_inl, Function.update_of_ne hka]

/-! ### Degree of the construction -/

lemma DegLE.comp_of_degLE_chi {κ : Type*} [Fintype κ] [DecidableEq κ] {ψ : (κ → ℤˣ) → ℝ}
    {k : ℕ} (hψ : DegLE ψ k) (g : (ι → ℤˣ) → κ → ℤˣ)
    (hg : ∀ S : Finset κ, DegLE (fun x => chi S (g x)) S.card) :
    DegLE (fun x => ψ (g x)) k := by
  refine DegLE.congr ?_ (fun x => (fourier_expansion ψ (g x)).symm)
  refine DegLE.sum fun S _ => ?_
  by_cases hS : fourier ψ S = 0
  · exact (degLE_zero_fun _).congr fun x => by rw [hS, zero_mul]
  · exact ((hg S).mono (not_lt.mp fun h => hS (hψ S h))).const_mul _

lemma degLE_chi_flip (i : ι) (S : Finset ι) : DegLE (fun x => chi S (flip i x)) S.card := by
  by_cases hi : i ∈ S
  · exact ((degLE_chi S).const_mul (-1)).congr fun x => by rw [chi_flip_of_mem hi]; ring
  · exact (degLE_chi S).congr fun x => (chi_flip_of_notMem hi x).symm

lemma degLE_chi_glue (V : Finset ι) (z : ι → ℤˣ) (S : Finset ι) :
    DegLE (fun x => chi S (glue V z x)) S.card :=
  (((degLE_chi (S \ V)).const_mul (chi (S ∩ V) z)).congr fun x => (chi_glue S V z x).symm).mono
    (card_le_card sdiff_subset)

lemma degLE_chi_update (a b : ι) (ε : ℤˣ) (S : Finset ι) :
    DegLE (fun x => chi S (Function.update x a (ε * x b))) S.card := by
  by_cases ha : a ∈ S
  · have h := ((degLE_chi {b}).mul (degLE_chi (S.erase a))).const_mul (sgn ε)
    refine (h.congr fun x => ?_).mono ?_
    · rw [chi_update_of_mem ha, sgn_mul, chi_singleton]
      ring
    · rw [card_singleton, card_erase_of_mem ha]
      have := card_pos.mpr ⟨a, ha⟩
      omega
  · exact (degLE_chi S).congr fun x => (chi_update_of_notMem ha x _).symm

noncomputable def avgOff (V : Finset ι) (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ z, φ (glue V z x)

lemma degLE_avgOff {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) (V : Finset ι) :
    DegLE (avgOff V φ) k :=
  (DegLE.sum fun z _ => hφ.comp_of_degLE_chi (glue V z) (degLE_chi_glue V z)).const_mul _

lemma avgOff_congr (V : Finset ι) (φ : (ι → ℤˣ) → ℝ) {x y : ι → ℤˣ}
    (hxy : ∀ k ∉ V, x k = y k) : avgOff V φ x = avgOff V φ y := by
  unfold avgOff
  congr 1
  refine sum_congr rfl fun z _ => congrArg φ (funext fun k => ?_)
  unfold glue
  split_ifs with hk
  · rfl
  · exact hxy k hk

lemma avgOff_eq_self (V : Finset ι) (φ : (ι → ℤˣ) → ℝ) {x : ι → ℤˣ}
    (hx : ∀ z, φ (glue V z x) = φ x) : avgOff V φ x = φ x := by
  rw [avgOff, sum_congr rfl fun z _ => hx z, sum_const, card_univ, card_cube, nsmul_eq_mul]
  push_cast
  field_simp

def dblIdx (V : Finset ι) : ι ↪ ι ⊕ V where
  toFun j := if h : j ∈ V then Sum.inr ⟨j, h⟩ else Sum.inl j
  inj' j k hjk := by
    by_cases hj : j ∈ V <;> by_cases hk : k ∈ V <;> simp_all

lemma dblIdx_apply (V : Finset ι) (j : ι) :
    dblIdx V j = if h : j ∈ V then Sum.inr ⟨j, h⟩ else Sum.inl j :=
  rfl

lemma otherPt_eq_flip_dblIdx {a : ι} {V : Finset ι} (haV : a ∉ V) (w : ι ⊕ V → ℤˣ) :
    otherPt a V w = flip a (fun j => w (dblIdx V j)) := by
  funext k
  by_cases hka : k = a
  · rw [hka, otherPt_self haV, flip, Function.update_self, dblIdx_apply, dif_neg haV]
  · rw [flip, Function.update_of_ne hka, dblIdx_apply]
    by_cases hk : k ∈ V
    · rw [otherPt_of_mem a w hk, dif_pos hk]
    · rw [otherPt_of_notMem w hk hka, dif_neg hk]

lemma toReal_dbl (a b : ι) (ε : ℤˣ) (V : Finset ι) (f : (ι → ℤˣ) → ℤˣ) :
    toReal (dbl a b ε V f) = dbl a b ε V (toReal f) := by
  funext w
  simp only [toReal, dbl]
  split_ifs <;> rfl

/-- The construction of (7) keeps the degree. -/
theorem degLE_dbl (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d) {a b : ι} (hab : a ≠ b)
    (ε : ℤˣ) {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V)
    (hV : Disjoint V (relSet (onSide a b (-ε) f))) :
    DegLE (toReal (dbl a b ε V f)) d := by
  have hE := degLE_avgOff hf V
  have hu : DegLE (fun x => toReal f x - avgOff V (toReal f) x) d :=
    (hf.add (hE.const_mul (-1))).congr fun x => by ring
  have hEside : ∀ x : ι → ℤˣ, x a * x b ≠ ε → avgOff V (toReal f) x = toReal f x := by
    intro x hx
    have hx' : x a * x b = -ε := Int.units_ne_iff_eq_neg.mp hx
    refine avgOff_eq_self V _ fun z => ?_
    have hg : glue V z x a * glue V z x b = -ε := by
      simpa only [glue, if_neg haV, if_neg hbV] using hx'
    simp only [toReal]
    rw [← onSide_of_mul_eq f hg, ← onSide_of_mul_eq f hx']
    exact congrArg sgn (apply_eq_of_disjoint_relSet hV fun k hk => if_neg hk)
  have h1 : DegLE (fun w : ι ⊕ V → ℤˣ =>
      avgOff V (toReal f) (Function.update (fun j => w (Sum.inl j)) a (ε * w (Sum.inl b)))) d :=
    (hE.comp_of_degLE_chi (fun x => Function.update x a (ε * x b))
      (degLE_chi_update a b ε)).comp_embedding Function.Embedding.inl
  have h2 : DegLE (fun w : ι ⊕ V → ℤˣ => toReal f (fun j => w (Sum.inl j)) -
      avgOff V (toReal f) (fun j => w (Sum.inl j))) d :=
    hu.comp_embedding Function.Embedding.inl
  have h3 : DegLE (fun w : ι ⊕ V → ℤˣ =>
      toReal f (otherPt a V w) - avgOff V (toReal f) (otherPt a V w)) d :=
    ((hu.comp_of_degLE_chi (flip a) (degLE_chi_flip a)).comp_embedding (dblIdx V)).congr
      fun w => by simp only [otherPt_eq_flip_dblIdx haV]
  refine ((h1.add h2).add h3).congr fun w => ?_
  rw [toReal_dbl]
  by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
  · have hx : Function.update (fun j => w (Sum.inl j)) a (ε * w (Sum.inl b)) =
        fun j => w (Sum.inl j) := by
      rw [← units_mul_eq_iff_eq_mul.mp h]
      exact Function.update_eq_self _ _
    have hy : otherPt a V w a * otherPt a V w b ≠ ε := by
      rw [otherPt_mul_otherPt hab haV hbV, h]
      exact neg_units_ne_self ε
    rw [dbl_of_mul_eq _ h, hx, hEside (otherPt a V w) hy]
    ring
  · have hxy : ∀ k ∉ V, Function.update (fun j => w (Sum.inl j)) a (ε * w (Sum.inl b)) k =
        otherPt a V w k := by
      intro k hk
      by_cases hka : k = a
      · rw [hka, Function.update_self, otherPt_self haV, units_mul_ne_iff_eq_neg_mul.mp h,
          neg_mul, neg_neg]
      · rw [Function.update_of_ne hka, otherPt_of_notMem w hk hka]
    rw [dbl_of_mul_ne _ h, hEside (fun j => w (Sum.inl j)) h, avgOff_congr V _ hxy]
    ring

/-! ### Relevant variables of the construction -/

lemma inl_mem_relSet_dbl_of_ne (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) {j : ι} (hja : j ≠ a) (hjb : j ≠ b) :
    Sum.inl j ∈ relSet (dbl a b ε V f) ↔ j ∈ relSet (onSide a b ε f) := by
  rw [mem_relSet, mem_relSet, isRel_onSide_iff f hab ε hja hjb]
  constructor
  · rintro ⟨w, hw⟩
    by_cases hjV : j ∈ V
    · rw [dbl_update_inl_of_mem f ε haV hbV hjV] at hw
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [if_pos h, dbl_of_mul_eq f h] at hw
        exact ⟨_, h, hw⟩
      · rw [if_neg h, dbl_of_mul_ne f h] at hw
        exact absurd rfl hw
    · rw [dbl_update_inl_of_notMem f ε hja hjb hjV] at hw
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [dbl_of_mul_eq _ h, dbl_of_mul_eq _ h] at hw
        exact ⟨_, h, hw⟩
      · rw [dbl_of_mul_ne _ h, dbl_of_mul_ne _ h] at hw
        refine ⟨otherPt a V w, ?_, ?_⟩
        · rw [otherPt_mul_otherPt hab haV hbV, Int.units_ne_iff_eq_neg.mp h, neg_neg]
        · rwa [flip, otherPt_of_notMem w hjV hja]
  · rintro ⟨x, hx, hne⟩
    refine ⟨Sum.elim x fun _ => 1, ?_⟩
    have hw : (Sum.elim x fun _ => 1 : ι ⊕ V → ℤˣ) (Sum.inl a) *
        (Sum.elim x fun _ => 1 : ι ⊕ V → ℤˣ) (Sum.inl b) = ε := hx
    rw [dbl_of_mul_eq f ((side_update_inl _ hja hjb _).trans hw), dbl_of_mul_eq f hw,
      inl_update_inl]
    exact hne

lemma inr_mem_relSet_dbl_of_ne (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) (j : V) :
    Sum.inr j ∈ relSet (dbl a b ε V f) ↔ (j : ι) ∈ relSet (onSide a b ε f) := by
  have hja : (j : ι) ≠ a := fun h => haV (h ▸ j.2)
  have hjb : (j : ι) ≠ b := fun h => hbV (h ▸ j.2)
  rw [mem_relSet, mem_relSet, isRel_onSide_iff f hab ε hja hjb]
  constructor
  · rintro ⟨w, hw⟩
    rw [dbl_update_inr] at hw
    by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [if_pos h, dbl_of_mul_eq f h] at hw
      exact absurd rfl hw
    · rw [if_neg h, dbl_of_mul_ne f h] at hw
      refine ⟨otherPt a V w, ?_, ?_⟩
      · rw [otherPt_mul_otherPt hab haV hbV, Int.units_ne_iff_eq_neg.mp h, neg_neg]
      · rwa [flip, otherPt_of_mem a w j.2]
  · rintro ⟨x, hx, hne⟩
    refine ⟨Sum.elim (Function.update x a (-x a)) fun k => x k, ?_⟩
    have hw : (Sum.elim (Function.update x a (-x a)) fun k => x k : ι ⊕ V → ℤˣ) (Sum.inl a) *
        (Sum.elim (Function.update x a (-x a)) fun k => x k : ι ⊕ V → ℤˣ) (Sum.inl b) ≠ ε := by
      rw [Sum.elim_inl, Sum.elim_inl, Function.update_self, Function.update_of_ne hab.symm,
        neg_mul, hx]
      exact neg_units_ne_self ε
    rw [dbl_update_inr, if_neg hw, dbl_of_mul_ne f hw, otherPt_elim haV]
    exact hne

lemma inl_a_mem_relSet_dbl (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) {V : Finset ι}
    (haV : a ∉ V) (hbV : b ∉ V) (hV : (V ∩ relSet (onSide a b ε f)).Nonempty) :
    Sum.inl a ∈ relSet (dbl a b ε V f) ∧ Sum.inl b ∈ relSet (dbl a b ε V f) := by
  obtain ⟨j, hj⟩ := hV
  rw [mem_inter] at hj
  have hja : j ≠ a := fun h => haV (h ▸ hj.1)
  have hjb : j ≠ b := fun h => hbV (h ▸ hj.1)
  obtain ⟨x, hx, hne⟩ := (isRel_onSide_iff f hab ε hja hjb).mp (mem_relSet.mp hj.2)
  obtain ⟨w, rfl⟩ : ∃ w : ι ⊕ V → ℤˣ, (fun k => w (Sum.inl k)) = x :=
    ⟨Sum.elim x fun _ => 1, rfl⟩
  have key : ∀ c, (c = a ∨ c = b) → Sum.inl c ∈ relSet (dbl a b ε V f) := by
    intro c hc
    have hcj : (Sum.inl c : ι ⊕ V) ≠ Sum.inl j := by
      rcases hc with rfl | rfl
      · simpa using hja.symm
      · simpa using hjb.symm
    have hflip : ∀ u : ι ⊕ V → ℤˣ,
        Function.update u (Sum.inl c) (-u (Sum.inl c)) (Sum.inl a) *
          Function.update u (Sum.inl c) (-u (Sum.inl c)) (Sum.inl b) =
          -(u (Sum.inl a) * u (Sum.inl b)) := by
      intro u
      rcases hc with rfl | rfl
      · rw [Function.update_self, Function.update_of_ne (by simpa using hab.symm), neg_mul]
      · rw [Function.update_self, Function.update_of_ne (by simpa using hab), mul_neg]
    rw [mem_relSet]
    by_contra hcon
    simp only [IsRel, not_exists, not_not] at hcon
    have hs₁ : Function.update w (Sum.inl c) (-w (Sum.inl c)) (Sum.inl a) *
        Function.update w (Sum.inl c) (-w (Sum.inl c)) (Sum.inl b) ≠ ε := by
      rw [hflip, hx]
      exact neg_units_ne_self ε
    have e1 := hcon w
    rw [dbl_of_mul_ne f hs₁, dbl_of_mul_eq f hx] at e1
    have e2 := hcon (Function.update w (Sum.inl j) (-w (Sum.inl j)))
    rw [dbl_update_inl_of_mem f ε haV hbV hj.1, if_pos hx,
      Function.update_of_ne hcj, Function.update_comm hcj.symm,
      dbl_update_inl_of_mem f ε haV hbV hj.1, if_neg hs₁, e1] at e2
    exact hne e2.symm
  exact ⟨key a (Or.inl rfl), key b (Or.inr rfl)⟩

/-- The relevant variables of `f` other than `a, b` are relevant on one of the two sides. -/
lemma card_relSet_le_sides (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) :
    (relSet f).card ≤
      2 + (onBoth f a b).card + (onlyOn f a b 1).card + (onlyOn f a b (-1)).card := by
  have hsub : relSet f ⊆ ({a, b} ∪ onBoth f a b) ∪ onlyOn f a b 1 ∪ onlyOn f a b (-1) := by
    intro j hj
    by_cases hjab : j = a ∨ j = b
    · simp only [mem_union, mem_insert, mem_singleton]
      tauto
    push Not at hjab
    obtain ⟨x, hx⟩ := mem_relSet.mp hj
    have hside : ∀ ε : ℤˣ, x a * x b = ε → j ∈ relSet (onSide a b ε f) := fun ε hε =>
      mem_relSet.mpr ((isRel_onSide_iff f hab ε hjab.1 hjab.2).mpr ⟨x, hε, hx⟩)
    have h1 : j ∈ relSet (onSide a b 1 f) ∨ j ∈ relSet (onSide a b (-1) f) := by
      rcases Int.units_eq_one_or (x a * x b) with h | h
      · exact Or.inl (hside 1 h)
      · exact Or.inr (hside (-1) h)
    simp only [onBoth, onlyOn, neg_neg, mem_union, mem_sdiff, mem_inter, mem_insert,
      mem_singleton]
    tauto
  calc (relSet f).card
      ≤ (({a, b} ∪ onBoth f a b) ∪ onlyOn f a b 1 ∪ onlyOn f a b (-1)).card := card_le_card hsub
    _ ≤ ({a, b} ∪ onBoth f a b ∪ onlyOn f a b 1).card + (onlyOn f a b (-1)).card :=
        card_union_le _ _
    _ ≤ ({a, b} ∪ onBoth f a b).card + (onlyOn f a b 1).card + (onlyOn f a b (-1)).card := by
        gcongr
        exact card_union_le _ _
    _ ≤ ({a, b} : Finset ι).card + (onBoth f a b).card + (onlyOn f a b 1).card +
          (onlyOn f a b (-1)).card := by
        gcongr
        exact card_union_le _ _
    _ ≤ 2 + (onBoth f a b).card + (onlyOn f a b 1).card + (onlyOn f a b (-1)).card := by
        gcongr
        exact card_le_two

lemma notMem_onlyOn_left (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (ε : ℤˣ) : a ∉ onlyOn f a b ε := by
  simp [onlyOn]

lemma notMem_onlyOn_right (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (ε : ℤˣ) : b ∉ onlyOn f a b ε := by
  simp [onlyOn]

lemma onlyOn_subset (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (ε : ℤˣ) :
    onlyOn f a b ε ⊆ relSet (onSide a b ε f) := fun j hj => by
  simp only [onlyOn, mem_sdiff] at hj
  exact hj.1.1

lemma disjoint_onlyOn (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (ε : ℤˣ) :
    Disjoint (onlyOn f a b ε) (relSet (onSide a b (-ε) f)) := by
  rw [disjoint_left]
  intro j hj
  simp only [onlyOn, mem_sdiff] at hj
  exact hj.1.2

/-- The count of (7): `2 + n' + 2 |V_ε|` relevant variables. -/
theorem card_relSet_dbl (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    (hne : (onlyOn f a b ε).Nonempty) :
    (relSet (dbl a b ε (onlyOn f a b ε) f)).card =
      2 + (onBoth f a b).card + 2 * (onlyOn f a b ε).card := by
  have haV := notMem_onlyOn_left f a b ε
  have hbV := notMem_onlyOn_right f a b ε
  have hsub := onlyOn_subset f a b ε
  have hab' := inl_a_mem_relSet_dbl f hab ε haV hbV (by rwa [inter_eq_left.mpr hsub])
  have hrel : relSet (dbl a b ε (onlyOn f a b ε) f) =
      (insert a (insert b (relSet (onSide a b ε f) \ {a, b}))).disjSum univ := by
    ext i
    rcases i with k | k
    · rw [inl_mem_disjSum]
      by_cases hka : k = a
      · rw [hka]
        simp [hab'.1]
      by_cases hkb : k = b
      · rw [hkb]
        simp [hab'.2]
      rw [inl_mem_relSet_dbl_of_ne f hab ε haV hbV hka hkb]
      simp [hka, hkb]
    · rw [inr_mem_disjSum, inr_mem_relSet_dbl_of_ne f hab ε haV hbV]
      simp [hsub k.2]
  have hsplit : (relSet (onSide a b ε f) \ {a, b}).card =
      (onBoth f a b).card + (onlyOn f a b ε).card := by
    rw [← card_inter_add_card_sdiff (relSet (onSide a b ε f) \ {a, b})
      (relSet (onSide a b (-ε) f))]
    congr 2
    · ext k
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        simp only [onBoth, neg_neg, mem_inter, mem_sdiff] <;> tauto
    · ext k
      simp only [onlyOn, mem_sdiff]
      tauto
  rw [hrel, card_disjSum, card_univ, Fintype.card_coe, card_insert_of_notMem,
    card_insert_of_notMem, hsplit]
  · ring
  · simp
  · simp [hab]

lemma card_onlyOn_le (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : IsMax d f) {a b : ι} (hab : a ≠ b)
    (ε : ℤˣ) : (onlyOn f a b ε).card ≤ (onlyOn f a b (-ε)).card := by
  rcases (onlyOn f a b ε).eq_empty_or_nonempty with h | hne
  · simp [h]
  have h1 := card_relSet_le_R _ (degLE_dbl f hf.1 hab ε (notMem_onlyOn_left f a b ε)
    (notMem_onlyOn_right f a b ε) (disjoint_onlyOn f a b ε))
  rw [card_relSet_dbl f hab ε hne] at h1
  have h2 := card_relSet_le_sides f hab
  rw [hf.2] at h2
  rcases Int.units_eq_one_or ε with rfl | rfl
  · omega
  · rw [neg_neg]
    omega

/-- (7): `|V_1| = |V_{-1}|` for a maximizer. -/
theorem card_onlyOn_eq (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : IsMax d f) {a b : ι} (hab : a ≠ b) :
    (onlyOn f a b 1).card = (onlyOn f a b (-1)).card :=
  le_antisymm (card_onlyOn_le f hf hab 1) (by simpa using card_onlyOn_le f hf hab (-1))

/-- (7): if `V_ε ≠ ∅`, the side `x_a x_b = ε` used twice gives a maximizer. -/
theorem isMax_dbl (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : IsMax d f) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    (hne : (onlyOn f a b ε).Nonempty) :
    IsMax d (dbl a b ε (onlyOn f a b ε) f) := by
  have hdeg := degLE_dbl f hf.1 hab ε (notMem_onlyOn_left f a b ε)
    (notMem_onlyOn_right f a b ε) (disjoint_onlyOn f a b ε)
  refine ⟨hdeg, le_antisymm (card_relSet_le_R _ hdeg) ?_⟩
  rw [card_relSet_dbl f hab ε hne, ← hf.2]
  have h2 := card_relSet_le_sides f hab
  have h3 := card_onlyOn_eq f hf hab
  rcases Int.units_eq_one_or ε with rfl | rfl <;> omega

/-! ### Fourier coefficients of the construction -/

/-- (8): `E(φ w_T | w_e = ε) = φ̂(T) + ε φ̂(T ∪ e)`. -/
theorem sum_side_mul_chi (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) {T : Finset ι}
    (hTa : a ∉ T) (hTb : b ∉ T) :
    (2 : ℝ) / 2 ^ Fintype.card ι * ∑ x ∈ univ.filter (fun x : ι → ℤˣ => x a * x b = ε),
      φ x * chi T x = fourier φ T + sgn ε * fourier φ (insert a (insert b T)) := by
  have hchi : ∀ x : ι → ℤˣ, chi (insert a (insert b T)) x = sgn (x a) * sgn (x b) * chi T x := by
    intro x
    rw [chi, prod_insert (by simp [hab, hTa]), prod_insert hTb, ← mul_assoc]
    rfl
  have key : ∀ x : ι → ℤˣ, (if x a * x b = ε then φ x * chi T x else 0) =
      (φ x * chi T x + sgn ε * (φ x * chi (insert a (insert b T)) x)) / 2 := by
    intro x
    have ha := sgn_mul_self (x a)
    have hb := sgn_mul_self (x b)
    rw [hchi]
    split_ifs with h
    · rw [← h, sgn_mul]
      linear_combination (-(φ x * chi T x) / 2 * sgn (x b) ^ 2) * ha +
        (-(φ x * chi T x) / 2) * hb
    · rw [sgn_eq_neg_of_ne h, sgn_mul]
      linear_combination (φ x * chi T x / 2 * sgn (x b) ^ 2) * ha + (φ x * chi T x / 2) * hb
  rw [sum_filter, sum_congr rfl fun x _ => key x, ← sum_div, sum_add_distrib, ← mul_sum,
    sum_mul_chi_eq, sum_mul_chi_eq]
  field_simp

lemma sum_comp_inl_eq (V : Finset ι) (G : (ι → ℤˣ) → ℝ) :
    ∑ w : ι ⊕ V → ℤˣ, G (fun j => w (Sum.inl j)) = 2 ^ V.card * ∑ x, G x := by
  rw [← (Equiv.sumArrowEquivProdArrow ι V ℤˣ).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_units_int, Fintype.card_coe, nsmul_eq_mul, ← mul_sum]
  push_cast
  ring

def dblSwap (a : ι) (V : Finset ι) (w : ι ⊕ V → ℤˣ) : ι ⊕ V → ℤˣ :=
  Sum.elim (otherPt a V w) fun j : V => w (Sum.inl (j : ι))

lemma dblSwap_involutive {a : ι} {V : Finset ι} (haV : a ∉ V) :
    Function.Involutive (dblSwap a V) := by
  intro w
  funext i
  rcases i with k | k
  · simp only [dblSwap, Sum.elim_inl]
    by_cases hk : k ∈ V
    · rw [otherPt_of_mem a _ hk]
      rfl
    · by_cases hka : k = a
      · rw [hka, otherPt_self haV, Sum.elim_inl, otherPt_self haV, neg_neg]
      · rw [otherPt_of_notMem _ hk hka, Sum.elim_inl, otherPt_of_notMem _ hk hka]
  · simp only [dblSwap, Sum.elim_inr]
    exact otherPt_of_mem a w k.2

lemma sum_otherPt_eq {a b : ι} (hab : a ≠ b) {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V)
    (H : ℤˣ → (ι → ℤˣ) → ℝ) :
    ∑ w : ι ⊕ V → ℤˣ, H (w (Sum.inl a) * w (Sum.inl b)) (otherPt a V w) =
      ∑ w : ι ⊕ V → ℤˣ, H (-(w (Sum.inl a) * w (Sum.inl b))) (fun j => w (Sum.inl j)) := by
  refine Fintype.sum_equiv ((dblSwap_involutive haV).toPerm _) _ _ fun w => ?_
  show _ = H (-(otherPt a V w a * otherPt a V w b)) (otherPt a V w)
  rw [otherPt_mul_otherPt hab haV hbV, neg_neg]

lemma sum_dbl_mul_chi (φ : (ι → ℤˣ) → ℝ) (a b : ι) (ε : ℤˣ) (V : Finset ι) (T : Finset ι) :
    ∑ w, dbl a b ε V φ w * chi (T.map Function.Embedding.inl) w =
      2 ^ V.card * ∑ x : ι → ℤˣ, (if x a * x b = ε then φ x * chi T x else 0) +
      ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl a) * w (Sum.inl b) = ε then 0
        else φ (otherPt a V w) * chi T (fun j => w (Sum.inl j))) := by
  have hsplit : ∀ w : ι ⊕ V → ℤˣ, dbl a b ε V φ w * chi (T.map Function.Embedding.inl) w =
      (if w (Sum.inl a) * w (Sum.inl b) = ε then
        φ (fun j => w (Sum.inl j)) * chi T (fun j => w (Sum.inl j)) else 0) +
      (if w (Sum.inl a) * w (Sum.inl b) = ε then 0
        else φ (otherPt a V w) * chi T (fun j => w (Sum.inl j))) := by
    intro w
    have h1 : chi (T.map Function.Embedding.inl) w = chi T (fun j => w (Sum.inl j)) :=
      (chi_comp_embedding _ T w).symm
    rw [h1]
    by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [dbl_of_mul_eq φ h, if_pos h, if_pos h, add_zero]
    · rw [dbl_of_mul_ne φ h, if_neg h, if_neg h, zero_add]
  rw [sum_congr rfl fun w _ => hsplit w, sum_add_distrib,
    ← sum_comp_inl_eq V fun x => if x a * x b = ε then φ x * chi T x else 0]

/-- (8) for a set `T` with the same indices on both sides. -/
theorem fourier_dbl_of_disjoint (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) {T : Finset ι} (hTa : a ∉ T) (hTb : b ∉ T)
    (hTV : Disjoint T V) :
    fourier (dbl a b ε V φ) (T.map Function.Embedding.inl) =
      fourier φ T + sgn ε * fourier φ (insert a (insert b T)) := by
  have hchi : ∀ w : ι ⊕ V → ℤˣ, chi T (fun j => w (Sum.inl j)) = chi T (otherPt a V w) := by
    intro w
    refine prod_congr rfl fun k hk => ?_
    have hka : k ≠ a := fun h => hTa (h ▸ hk)
    rw [otherPt_of_notMem w (disjoint_left.mp hTV hk) hka]
  have hswap : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl a) * w (Sum.inl b) = ε then 0
        else φ (otherPt a V w) * chi T (fun j => w (Sum.inl j))) =
      2 ^ V.card * ∑ x : ι → ℤˣ, (if x a * x b = ε then φ x * chi T x else 0) := by
    calc ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl a) * w (Sum.inl b) = ε then 0
          else φ (otherPt a V w) * chi T (fun j => w (Sum.inl j)))
        = ∑ w : ι ⊕ V → ℤˣ, (fun s y => if s = ε then (0 : ℝ) else φ y * chi T y)
            (w (Sum.inl a) * w (Sum.inl b)) (otherPt a V w) :=
          sum_congr rfl fun w _ => by rw [hchi]
      _ = ∑ w : ι ⊕ V → ℤˣ, (fun s y => if s = ε then (0 : ℝ) else φ y * chi T y)
            (-(w (Sum.inl a) * w (Sum.inl b))) (fun j => w (Sum.inl j)) :=
          sum_otherPt_eq hab haV hbV fun s y => if s = ε then (0 : ℝ) else φ y * chi T y
      _ = ∑ w : ι ⊕ V → ℤˣ, (fun x => if x a * x b = ε then φ x * chi T x else 0)
            (fun j => w (Sum.inl j)) := by
          refine sum_congr rfl fun w _ => ?_
          by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
          · simp [h]
          · simp [Int.units_ne_iff_eq_neg.mp h]
      _ = 2 ^ V.card * ∑ x : ι → ℤˣ, (if x a * x b = ε then φ x * chi T x else 0) :=
          sum_comp_inl_eq V fun x => if x a * x b = ε then φ x * chi T x else 0
  rw [← sum_side_mul_chi φ hab ε hTa hTb, fourier, sum_dbl_mul_chi, hswap, sum_filter,
    Fintype.card_sum, Fintype.card_coe]
  field_simp
  ring

/-- (8) for a set `T` using an index of `V`: the value is halved. -/
theorem fourier_dbl_of_not_disjoint (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) {T : Finset ι} (hTa : a ∉ T) (hTb : b ∉ T)
    (hTV : ¬ Disjoint T V) :
    fourier (dbl a b ε V φ) (T.map Function.Embedding.inl) =
      (fourier φ T + sgn ε * fourier φ (insert a (insert b T))) / 2 := by
  obtain ⟨j, hjT, hjV⟩ := not_disjoint_iff.mp hTV
  have hja : j ≠ a := fun h => haV (h ▸ hjV)
  have hjb : j ≠ b := fun h => hbV (h ▸ hjV)
  have hzero : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl a) * w (Sum.inl b) = ε then 0
      else φ (otherPt a V w) * chi T (fun k => w (Sum.inl k))) = 0 := by
    refine sum_eq_zero_of_flip_neg (Sum.inl j) _ fun w => ?_
    have hs : flip (Sum.inl j) w (Sum.inl a) * flip (Sum.inl j) w (Sum.inl b) =
        w (Sum.inl a) * w (Sum.inl b) := side_update_inl w hja hjb _
    have ho : otherPt a V (flip (Sum.inl j) w) = otherPt a V w :=
      otherPt_update_inl_of_mem a w hjV _
    have hc : chi T (fun k => flip (Sum.inl j) w (Sum.inl k)) =
        -chi T (fun k => w (Sum.inl k)) := by
      rw [show (fun k => flip (Sum.inl j) w (Sum.inl k)) = flip j (fun k => w (Sum.inl k)) from
        inl_update_inl w j _, chi_flip_of_mem hjT]
    simp only [hs, ho, hc]
    split_ifs <;> ring
  rw [← sum_side_mul_chi φ hab ε hTa hTb, fourier, sum_dbl_mul_chi, hzero, add_zero, sum_filter,
    Fintype.card_sum, Fintype.card_coe]
  field_simp
  ring

/-! ### Derivatives of the construction -/

/-- The derivative at an index outside `V ∪ {a, b}` is the construction applied to the
derivative. -/
lemma deriv_dbl_inl (φ : (ι → ℤˣ) → ℝ) {a b : ι} (ε : ℤˣ) (V : Finset ι) {j : ι} (hja : j ≠ a)
    (hjb : j ≠ b) (hjV : j ∉ V) :
    deriv (Sum.inl j) (dbl a b ε V φ) = dbl a b ε V (deriv j φ) := by
  funext w
  rw [deriv, dbl_update_inl_of_notMem φ ε hja hjb hjV, dbl_update_inl_of_notMem φ ε hja hjb hjV]
  unfold dbl deriv
  split_ifs <;> rfl

/-- The derivative at an old index of `V` lives on the side `x_a x_b = ε`. -/
lemma deriv_dbl_inl_mem (φ : (ι → ℤˣ) → ℝ) {a b : ι} (ε : ℤˣ) {V : Finset ι} (haV : a ∉ V)
    (hbV : b ∉ V) {j : ι} (hjV : j ∈ V) (w : ι ⊕ V → ℤˣ) :
    deriv (Sum.inl j) (dbl a b ε V φ) w =
      if w (Sum.inl a) * w (Sum.inl b) = ε then deriv j φ (fun l => w (Sum.inl l)) else 0 := by
  rw [deriv, dbl_update_inl_of_mem φ ε haV hbV hjV, dbl_update_inl_of_mem φ ε haV hbV hjV]
  split_ifs
  · rfl
  · ring

/-- The derivative at a new index lives on the side `x_a x_b = -ε`. -/
lemma deriv_dbl_inr (φ : (ι → ℤˣ) → ℝ) {a b : ι} (ε : ℤˣ) {V : Finset ι} (haV : a ∉ V)
    (hbV : b ∉ V) (j : V) (w : ι ⊕ V → ℤˣ) :
    deriv (Sum.inr j) (dbl a b ε V φ) w =
      if w (Sum.inl a) * w (Sum.inl b) = ε then 0 else deriv (j : ι) φ (otherPt a V w) := by
  rw [deriv, dbl_update_inr, dbl_update_inr]
  split_ifs
  · ring
  · rfl

end MaximalRelevantVariables
end MRV_File_SideDoubling

-- === FILE: PartitionBound.lean ===
section MRV_File_PartitionBound


/-!
# The partition bound

If the cube is partitioned into `m` nonempty sets, each given by equations `x_a x_b = ±1`, then
the equations use at most `2(m - 1)` indices.
-/



namespace MaximalRelevantVariables

open Finset

namespace PartitionBound

open Module Submodule

section Field

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

def constDual (A : Set V) : Submodule K (Dual K V) where
  carrier := {ℓ | ∀ x ∈ A, ∀ y ∈ A, ℓ x = ℓ y}
  add_mem' {ℓ ℓ'} h h' x hx y hy := by simp [h x hx y hy, h' x hx y hy]
  zero_mem' := by simp
  smul_mem' c ℓ h x hx y hy := by simp [h x hx y hy]

def IsCutOut (A : Set V) : Prop :=
  ∀ a ∈ A, ∀ v, (∀ ℓ ∈ constDual K A, ℓ v = ℓ a) → v ∈ A

variable {K}

def IsSaturated (L : Submodule K (Dual K V)) (S : Set V) : Prop :=
  ∀ v w, (∀ ℓ ∈ L, ℓ v = ℓ w) → v ∈ S → w ∈ S

lemma constDual_anti {A B : Set V} (h : A ⊆ B) : constDual K B ≤ constDual K A :=
  fun _ hℓ x hx y hy => hℓ x (h hx) y (h hy)

lemma IsCutOut.mem_of_apply_eq {A : Set V} (hA : IsCutOut K A) {L : Submodule K (Dual K V)}
    (hL : constDual K A ≤ L) {v w : V} (hvw : ∀ ℓ ∈ L, ℓ v = ℓ w) (hw : w ∈ A) : v ∈ A :=
  hA w hw v fun ℓ hℓ => hvw ℓ (hL hℓ)

lemma exists_apply_eq_of_notMem [FiniteDimensional K V] {L : Submodule K (Dual K V)}
    {β : Dual K V} (hβ : β ∉ L) {S : Set V} (hS : S.Nonempty) (hL : IsSaturated L S) (c : K) :
    ∃ v ∈ S, β v = c := by
  obtain ⟨u, hu, hβu⟩ : ∃ u, (∀ ℓ ∈ L, ℓ u = 0) ∧ β u ≠ 0 := by
    by_contra! h
    apply hβ
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := L)]
    exact (mem_dualAnnihilator _).2 fun w hw => h w ((mem_dualCoannihilator _).1 hw)
  obtain ⟨s, hs⟩ := hS
  refine ⟨s + ((c - β s) / β u) • u, hL s _ (fun ℓ hℓ => ?_) hs, ?_⟩
  · simp [hu ℓ hℓ]
  · simp [hβu]

theorem finrank_sup_add_one_le [FiniteDimensional K V] {κ : Type*} (J : Finset κ)
    (A : κ → Set V) (L : Submodule K (Dual K V)) (S : Set V) (hS : S.Nonempty)
    (hL : IsSaturated L S) (hA : ∀ j ∈ J, (A j).Nonempty ∧ IsCutOut K (A j))
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A i) (A j))
    (hcov : ∀ v, v ∈ S ↔ ∃ j ∈ J, v ∈ A j) :
    finrank K ↥(L ⊔ J.sup fun j => constDual K (A j)) + 1 ≤ finrank K L + #J := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, #J = n := ⟨_, rfl⟩
  rw [hn]
  induction n using Nat.strong_induction_on generalizing J A L S with
  | _ n ih =>
    by_cases hle : ∀ j ∈ J, constDual K (A j) ≤ L
    · rw [sup_eq_left.2 (Finset.sup_le hle)]
      obtain ⟨s, hs⟩ := hS
      obtain ⟨j, hj, -⟩ := (hcov s).1 hs
      have := Finset.card_pos.2 ⟨j, hj⟩
      omega
    push Not at hle
    obtain ⟨j₀, hj₀, hj₀L⟩ := hle
    obtain ⟨β, hβ, hβL⟩ := SetLike.not_le_iff_exists.1 hj₀L
    obtain ⟨a₀, ha₀⟩ := (hA j₀ hj₀).1
    set c := β a₀ + 1 with hc
    set L' := L ⊔ K ∙ β
    set A' : κ → Set V := fun j => {v | v ∈ A j ∧ β v = c}
    set J' := J.filter fun j => (A' j).Nonempty with hJ'
    set X := L' ⊔ J'.sup fun j => constDual K (A' j)
    set J'' := J.filter fun j => ¬ (A' j).Nonempty
    have hβL' : β ∈ L' := mem_sup_right (mem_span_singleton_self β)
    have hLL' : L ≤ L' := le_sup_left
    have hL'X : L' ≤ X := le_sup_left
    have hAA' : ∀ j, A' j ⊆ A j := fun j v hv => hv.1
    have hJ'X : ∀ j ∈ J', constDual K (A j) ≤ X := fun j hj =>
      (constDual_anti (hAA' j)).trans
        ((Finset.le_sup (f := fun j => constDual K (A' j)) hj).trans le_sup_right)
    have hj₀J' : ¬ (A' j₀).Nonempty := by
      rintro ⟨v, hv, hβv⟩
      have h := (hβ v hv a₀ ha₀).symm.trans hβv
      simp [hc] at h
    have hS' : {v | v ∈ S ∧ β v = c}.Nonempty := exists_apply_eq_of_notMem hβL hS hL c
    have hsat' : IsSaturated L' {v | v ∈ S ∧ β v = c} := fun v w hvw hv =>
      ⟨hL v w (fun ℓ hℓ => hvw ℓ (hLL' hℓ)) hv.1, (hvw β hβL').symm.trans hv.2⟩
    have hA'cut : ∀ j ∈ J', (A' j).Nonempty ∧ IsCutOut K (A' j) := by
      intro j hj
      rw [hJ', mem_filter] at hj
      refine ⟨hj.2, fun a ha v hv =>
        ⟨(hA j hj.1).2 a ha.1 v fun ℓ hℓ => hv ℓ (constDual_anti (hAA' j) hℓ), ?_⟩⟩
      have hβj : β ∈ constDual K (A' j) := fun x hx y hy => hx.2.trans hy.2.symm
      exact (hv β hβj).trans ha.2
    have hdisj' : ∀ i ∈ J', ∀ j ∈ J', i ≠ j → Disjoint (A' i) (A' j) := fun i hi j hj hij =>
      (hdisj i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij).mono (hAA' i) (hAA' j)
    have hcov' : ∀ v, v ∈ {v | v ∈ S ∧ β v = c} ↔ ∃ j ∈ J', v ∈ A' j := by
      intro v
      constructor
      · rintro ⟨hv, hβv⟩
        obtain ⟨j, hj, hvj⟩ := (hcov v).1 hv
        exact ⟨j, mem_filter.2 ⟨hj, v, hvj, hβv⟩, hvj, hβv⟩
      · rintro ⟨j, hj, hvj, hβv⟩
        exact ⟨(hcov v).2 ⟨j, (mem_filter.1 hj).1, hvj⟩, hβv⟩
    have hcard : #J' + #J'' = n := hn ▸ card_filter_add_card_filter_not _
    have hJ'pos : 0 < #J' := by
      obtain ⟨v, hv, hβv⟩ := hS'
      obtain ⟨j, hj, hvj⟩ := (hcov v).1 hv
      exact card_pos.2 ⟨j, mem_filter.2 ⟨hj, v, hvj, hβv⟩⟩
    have hJ'lt : #J' < n := hn ▸ card_lt_card (filter_ssubset.2 ⟨j₀, hj₀, hj₀J'⟩)
    have h1 : finrank K X + 1 ≤ finrank K L' + #J' :=
      ih #J' hJ'lt J' A' L' _ hS' hsat' hA'cut hdisj' hcov' rfl
    have h2 : finrank K L' ≤ finrank K L + 1 := by
      have hβ0 : β ≠ 0 := fun h => hβL (h ▸ L.zero_mem)
      calc finrank K L' ≤ finrank K L + finrank K (K ∙ β) :=
            finrank_add_le_finrank_add_finrank _ _
        _ = finrank K L + 1 := by rw [finrank_span_singleton hβ0]
    have hS'' : {v | v ∈ S ∧ ∀ j ∈ J', v ∉ A j}.Nonempty := by
      refine ⟨a₀, (hcov a₀).2 ⟨j₀, hj₀, ha₀⟩, fun j hj ha => ?_⟩
      have hne : j₀ ≠ j := by
        rintro rfl
        exact hj₀J' (mem_filter.1 hj).2
      exact Set.disjoint_left.1 (hdisj j₀ hj₀ j (mem_filter.1 hj).1 hne) ha₀ ha
    have hsat'' : IsSaturated X {v | v ∈ S ∧ ∀ j ∈ J', v ∉ A j} := by
      rintro v w hvw ⟨hv, hvA⟩
      refine ⟨hL v w (fun ℓ hℓ => hvw ℓ (hL'X (hLL' hℓ))) hv, fun j hj hw => hvA j hj ?_⟩
      exact (hA j (mem_filter.1 hj).1).2.mem_of_apply_eq (hJ'X j hj) hvw hw
    have hA'' : ∀ j ∈ J'', (A j).Nonempty ∧ IsCutOut K (A j) := fun j hj =>
      hA j (mem_filter.1 hj).1
    have hdisj'' : ∀ i ∈ J'', ∀ j ∈ J'', i ≠ j → Disjoint (A i) (A j) := fun i hi j hj =>
      hdisj i (mem_filter.1 hi).1 j (mem_filter.1 hj).1
    have hcov'' : ∀ v, v ∈ {v | v ∈ S ∧ ∀ j ∈ J', v ∉ A j} ↔ ∃ j ∈ J'', v ∈ A j := by
      intro v
      constructor
      · rintro ⟨hv, hvA⟩
        obtain ⟨j, hj, hvj⟩ := (hcov v).1 hv
        exact ⟨j, mem_filter.2 ⟨hj, fun hne => hvA j (mem_filter.2 ⟨hj, hne⟩) hvj⟩, hvj⟩
      · rintro ⟨j, hj, hvj⟩
        refine ⟨(hcov v).2 ⟨j, (mem_filter.1 hj).1, hvj⟩, fun i hi hvi => ?_⟩
        have hne : i ≠ j := by
          rintro rfl
          exact (mem_filter.1 hj).2 (mem_filter.1 hi).2
        exact Set.disjoint_left.1 (hdisj i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hne) hvi hvj
    have h3 := ih #J'' (by omega) J'' A X _ hS'' hsat'' hA'' hdisj'' hcov'' rfl
    have h4 : finrank K ↥(L ⊔ J.sup fun j => constDual K (A j)) ≤
        finrank K ↥(X ⊔ J''.sup fun j => constDual K (A j)) := by
      apply Submodule.finrank_mono
      refine sup_le (hLL'.trans (hL'X.trans le_sup_left)) (Finset.sup_le fun j hj => ?_)
      by_cases hj' : (A' j).Nonempty
      · exact (hJ'X j (mem_filter.2 ⟨hj, hj'⟩)).trans le_sup_left
      · exact (Finset.le_sup (f := fun j => constDual K (A j)) (mem_filter.2 ⟨hj, hj'⟩)).trans
          le_sup_right
    omega

lemma card_le_two_mul_finrank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule K (Dual K (ι → K))) (Z : Finset ι)
    (hZ : ∀ a ∈ Z, ∃ b, b ≠ a ∧ ((LinearMap.proj a : Dual K (ι → K)) - LinearMap.proj b) ∈ W) :
    #Z ≤ 2 * finrank K W := by
  classical
  let s : Setoid ι :=
    { r := fun a b => ((LinearMap.proj a : Dual K (ι → K)) - LinearMap.proj b) ∈ W
      iseqv := ⟨fun a => by simp, fun h => by simpa using W.neg_mem h,
        fun h h' => by simpa using W.add_mem h h'⟩ }
  let r : ι → ι := fun a => (Quotient.mk s a).out
  have hr (a : ι) : s (r a) a := Quotient.mk_out a
  have hr' {a b : ι} (h : s a b) : r a = r b := congrArg Quotient.out (Quotient.sound h)
  set N := univ.filter fun a => r a ≠ a
  have hli : LinearIndependent K
      fun a : N => ((LinearMap.proj a.1 : Dual K (ι → K)) - LinearMap.proj (r a.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have hne : ∀ b : N, r b.1 ≠ a.1 := by
      intro b hb
      have := (mem_filter.1 a.2).2
      rw [← hb, hr' (hr b.1)] at this
      exact this rfl
    have h := LinearMap.congr_fun hg (Pi.single a.1 1)
    simpa [Pi.single_apply, hne] using h
  have h1 : #N ≤ finrank K W := by
    rw [← Fintype.card_coe N, ← finrank_span_eq_card hli]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simpa using W.neg_mem (hr a.1)
  have h2 : Z ⊆ N ∪ N.image r := by
    intro a ha
    by_cases h : r a = a
    · obtain ⟨b, hba, hab⟩ := hZ a ha
      have hrb : r b = a := (hr' hab).symm.trans h
      refine mem_union_right _ (mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, ?_⟩, hrb⟩)
      rw [hrb]
      exact hba.symm
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  calc #Z ≤ #(N ∪ N.image r) := card_le_card h2
    _ ≤ #N + #(N.image r) := card_union_le _ _
    _ ≤ #N + #N := Nat.add_le_add_left (card_image_le (s := N) (f := r)) _
    _ ≤ 2 * finrank K W := by omega

end Field

def ofZMod (z : ZMod 2) : ℤˣ := if z = 0 then 1 else -1

lemma ofZMod_mul_ofZMod_eq_iff : ∀ p q p' q' : ZMod 2,
    ofZMod p * ofZMod q = ofZMod p' * ofZMod q' ↔ p - q = p' - q' := by
  decide

lemma exists_ofZMod_eq (u : ℤˣ) : ∃ z, ofZMod z = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

end PartitionBound

open Module PartitionBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The partition bound.** -/
theorem card_biUnion_eqIdx_le {m : ℕ} (A : Fin m → Finset (ι → ℤˣ)) (hA : ∀ j, IsFlat (A j))
    (hdisj : ∀ j l, j ≠ l → Disjoint (A j) (A l)) (hcov : ∀ x, ∃ j, x ∈ A j) :
    (univ.biUnion fun j => eqIdx (A j)).card ≤ 2 * (m - 1) := by
  classical
  let ψ : (ι → ZMod 2) → ι → ℤˣ := fun v i => ofZMod (v i)
  let B : Fin m → Set (ι → ZMod 2) := fun j => {v | ψ v ∈ A j}
  have hlink : ∀ j a b, Linked (A j) a b →
      ((LinearMap.proj a : Dual (ZMod 2) (ι → ZMod 2)) - LinearMap.proj b) ∈
        constDual (ZMod 2) (B j) := by
    intro j a b h x hx y hy
    exact (ofZMod_mul_ofZMod_eq_iff _ _ _ _).1 (h _ hx _ hy)
  have hrank := finrank_sup_add_one_le (K := ZMod 2) univ B ⊥ Set.univ Set.univ_nonempty
    (fun _ w _ _ => Set.mem_univ w) ?_ ?_ ?_
  · have hZ := card_le_two_mul_finrank (univ.sup fun j => constDual (ZMod 2) (B j))
      (univ.biUnion fun j => eqIdx (A j)) fun a ha => ?_
    · rw [bot_sup_eq, finrank_bot, card_univ, Fintype.card_fin, zero_add] at hrank
      omega
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 ha
    obtain ⟨b, hba, hab⟩ := mem_eqIdx.1 hj
    exact ⟨b, hba, Finset.le_sup (f := fun j => constDual (ZMod 2) (B j)) (mem_univ j)
      (hlink j a b hab)⟩
  · intro j _
    refine ⟨?_, fun a ha v hv => ?_⟩
    · obtain ⟨x, hx⟩ := (hA j).1
      choose z hz using exists_ofZMod_eq
      refine ⟨fun i => z (x i), ?_⟩
      have : ψ (fun i => z (x i)) = x := funext fun i => hz (x i)
      simpa [B, this] using hx
    · have hv' : ψ v ∈ hull (A j) := by
        refine mem_hull.2 fun c d hcd x hx => ?_
        have h := hv _ (hlink j c d hcd)
        simp only [LinearMap.sub_apply, LinearMap.proj_apply] at h
        exact ((ofZMod_mul_ofZMod_eq_iff _ _ _ _).2 h).trans (hcd _ ha x hx)
      simpa [B, (hA j).2] using hv'
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun v hi hj => Finset.disjoint_left.1 (hdisj i j hij) hi hj
  · intro v
    simpa [B] using hcov (ψ v)

end MaximalRelevantVariables
end MRV_File_PartitionBound

-- === FILE: Lemma4.lean ===
section MRV_File_Lemma4


/-!
# Lemma 4: a partition of the cube

From a maximizer `f₀` and a relevant index `i₀`, with `c` independent equations on the support of
`D_{i₀} f₀`, some maximizer `f` admits a partition of the cube into `m = 2^c` flats `A_j`, each
given by the equations valid on the support of a derivative `D_{i_j} f` that is a copy of
`D_{i₀} f₀`.
-/



namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A partition of the cube into `m` flats coming from derivatives of `f`. -/
structure Partition (f : (ι → ℤˣ) → ℤˣ) (c m : ℕ) where
  /-- The index `i_j` whose derivative gives the `j`-th set. -/
  idx : Fin m → ι
  /-- The `j`-th set `A_j`. -/
  A : Fin m → Finset (ι → ℤˣ)
  flat : ∀ j, IsFlat (A j)
  eq_hull : ∀ j, A j = hull (supp (deriv (idx j) (toReal f)))
  idx_rel : ∀ j, idx j ∈ relSet f
  idx_notMem_eqIdx : ∀ j, idx j ∉ eqIdx (A j)
  pairwiseDisjoint : ∀ j l, j ≠ l → Disjoint (A j) (A l)
  cover : ∀ x, ∃ j, x ∈ A j
  eqCount_eq : ∀ j, eqCount (A j) = c

/-- The indices used in the equations of all the sets of a partition. -/
noncomputable def Partition.Z {f : (ι → ℤˣ) → ℤˣ} {c m : ℕ} (P : Partition f c m) : Finset ι :=
  univ.biUnion fun j => eqIdx (P.A j)

/-- The partition bound: the equations use at most `2(m-1)` indices. -/
theorem Partition.card_Z_le {f : (ι → ℤˣ) → ℤˣ} {c m : ℕ} (P : Partition f c m) :
    P.Z.card ≤ 2 * (m - 1) :=
  card_biUnion_eqIdx_le P.A P.flat P.pairwiseDisjoint P.cover

/-- On the support of `D_i f`, the function is `x_i D_i f`. -/
lemma toReal_eq_mul_deriv (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ)
    (hx : deriv i (toReal f) x ≠ 0) :
    toReal f x = sgn (x i) * deriv i (toReal f) x := by
  have hne : f (Function.update x i 1) ≠ f (Function.update x i (-1)) :=
    (deriv_toReal_ne_zero_iff f i x).mp hx
  have hsgn : sgn (f (Function.update x i 1)) = -sgn (f (Function.update x i (-1))) := by
    rcases sgn_eq_one_or (f (Function.update x i 1)) with h1 | h1 <;>
      rcases sgn_eq_one_or (f (Function.update x i (-1))) with h2 | h2
    · exact absurd (sgn_injective (h1.trans h2.symm)) hne
    · rw [h1, h2]; norm_num
    · rw [h1, h2]
    · exact absurd (sgn_injective (h1.trans h2.symm)) hne
  show sgn (f x) = sgn (x i) * deriv i (toReal f) x
  rw [deriv_toReal]
  rcases Int.units_eq_one_or (x i) with hxi | hxi
  · have hupd : Function.update x i 1 = x := by
      funext j; rw [Function.update_apply]; split_ifs with hj
      · subst hj; exact hxi.symm
      · rfl
    have hfx : f x = f (Function.update x i 1) := by rw [hupd]
    rw [hfx, hxi, hsgn]; simp only [sgn_one]; ring
  · have hupd : Function.update x i (-1) = x := by
      funext j; rw [Function.update_apply]; split_ifs with hj
      · subst hj; exact hxi.symm
      · rfl
    have hfx : f x = f (Function.update x i (-1)) := by rw [hupd]
    rw [hfx, hxi, hsgn]; simp only [sgn_one, sgn_neg]; ring

/-! ### Signed renamings of the variables -/

section Transport

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- A signed renaming of the variables: `(sEmb ρ s w)_k = s_k w_{ρ k}`. -/
def sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (w : κ' → ℤˣ) : κ → ℤˣ := fun k => s k * w (ρ k)

lemma sEmb_surj (ρ : κ ↪ κ') (s : κ → ℤˣ) (x : κ → ℤˣ) : ∃ w, sEmb ρ s w = x := by
  refine ⟨Function.extend ρ (fun k => s k * x k) 1, funext fun k => ?_⟩
  simp only [sEmb]
  rw [ρ.injective.extend_apply, ← mul_assoc, Int.units_mul_self, one_mul]

lemma sEmb_flip_self (ρ : κ ↪ κ') (s : κ → ℤˣ) (w : κ' → ℤˣ) (k : κ) :
    sEmb ρ s (flip (ρ k) w) = flip k (sEmb ρ s w) := by
  funext j
  simp only [sEmb, flip]
  by_cases hj : j = k
  · subst hj
    simp
  · rw [Function.update_of_ne (ρ.injective.ne hj), Function.update_of_ne hj]
    rfl

lemma sEmb_flip_of_notMem (ρ : κ ↪ κ') (s : κ → ℤˣ) (w : κ' → ℤˣ) {α : κ'}
    (hα : ∀ k, ρ k ≠ α) : sEmb ρ s (flip α w) = sEmb ρ s w := by
  funext j
  simp only [sEmb, flip, Function.update_of_ne (hα j)]

lemma sEmb_mul (ρ : κ ↪ κ') (s : κ → ℤˣ) (w : κ' → ℤˣ) (a b : κ) :
    sEmb ρ s w a * sEmb ρ s w b = s a * s b * (w (ρ a) * w (ρ b)) := by
  simp only [sEmb]
  exact mul_mul_mul_comm _ _ _ _

lemma mem_supp_comp {φ : (κ → ℤˣ) → ℝ} {τ : (κ' → ℤˣ) → κ → ℤˣ} {w : κ' → ℤˣ} :
    w ∈ supp (fun w => φ (τ w)) ↔ τ w ∈ supp φ := by
  rw [mem_supp, mem_supp]

lemma rel_comp_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (φ : (κ → ℤˣ) → ℝ) :
    rel (fun w => φ (sEmb ρ s w)) = (rel φ).map ρ := by
  ext α
  rw [mem_rel, Finset.mem_map]
  constructor
  · rintro ⟨w, hw⟩
    by_cases hα : ∃ k, ρ k = α
    · obtain ⟨k, rfl⟩ := hα
      refine ⟨k, mem_rel.mpr ⟨sEmb ρ s w, ?_⟩, rfl⟩
      rwa [sEmb_flip_self] at hw
    · push Not at hα
      exact absurd (by rw [sEmb_flip_of_notMem ρ s w hα]) hw
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨x, hx⟩ := mem_rel.mp hk
    obtain ⟨w, rfl⟩ := sEmb_surj ρ s x
    exact ⟨w, by rwa [sEmb_flip_self]⟩

/-- Two distinct linked indices of a nonempty support are relevant. -/
lemma mem_rel_of_linked {φ : (κ → ℤˣ) → ℝ} {α β : κ} (hne : α ≠ β)
    (h : Linked (supp φ) α β) (hS : (supp φ).Nonempty) : α ∈ rel φ := by
  by_contra hα
  obtain ⟨x, hx⟩ := hS
  have hfl : φ (flip α x) = φ x := by
    by_contra hc
    exact hα (mem_rel.mpr ⟨x, hc⟩)
  have hx' : flip α x ∈ supp φ := mem_supp.mpr (by rw [hfl]; exact mem_supp.mp hx)
  have := h _ hx' x hx
  rw [flip, Function.update_self, Function.update_of_ne hne.symm, neg_mul] at this
  exact neg_units_ne_self _ this

lemma linked_sEmb_iff (ρ : κ ↪ κ') (s : κ → ℤˣ) (φ : (κ → ℤˣ) → ℝ) (a b : κ) :
    Linked (supp fun w => φ (sEmb ρ s w)) (ρ a) (ρ b) ↔ Linked (supp φ) a b := by
  constructor
  · intro h x hx y hy
    obtain ⟨w, rfl⟩ := sEmb_surj ρ s x
    obtain ⟨w', rfl⟩ := sEmb_surj ρ s y
    rw [sEmb_mul, sEmb_mul, h w (mem_supp_comp.mpr hx) w' (mem_supp_comp.mpr hy)]
  · intro h w hw w' hw'
    have := h _ (mem_supp_comp.mp hw) _ (mem_supp_comp.mp hw')
    rw [sEmb_mul, sEmb_mul] at this
    exact mul_left_cancel this

lemma chi_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (S : Finset κ) (w : κ' → ℤˣ) :
    chi S (sEmb ρ s w) = chi S s * chi (S.map ρ) w := by
  rw [← chi_comp_embedding, chi, chi, chi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [sEmb, sgn_mul]

/-- A signed renaming preserves expectations. -/
lemma sum_comp_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (G : (κ → ℤˣ) → ℝ) :
    (∑ w, G (sEmb ρ s w)) * 2 ^ Fintype.card κ = (∑ x, G x) * 2 ^ Fintype.card κ' := by
  have h1 : ∀ w, G (sEmb ρ s w) = ∑ S, fourier G S * chi S s * chi (S.map ρ) w := by
    intro w
    rw [fourier_expansion G (sEmb ρ s w)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_sEmb]
    ring
  have h2 : ∑ w, G (sEmb ρ s w) = fourier G ∅ * 2 ^ Fintype.card κ' := by
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_chi, Finset.map_eq_empty]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      simp [hS]
    · simp
  have h3 : ∑ x, G x = fourier G ∅ * 2 ^ Fintype.card κ := by
    have := sum_mul_chi_eq G ∅
    simp only [chi_empty, mul_one] at this
    rw [this]
    ring
  rw [h2, h3]
  ring

lemma card_preimage_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (X : Finset (κ → ℤˣ)) :
    (univ.filter fun w => sEmb ρ s w ∈ X).card * 2 ^ Fintype.card κ =
      X.card * 2 ^ Fintype.card κ' := by
  have h := sum_comp_sEmb ρ s (fun x => if x ∈ X then (1 : ℝ) else 0)
  rw [Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at h
  exact_mod_cast h

lemma supp_comp_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (φ : (κ → ℤˣ) → ℝ) :
    supp (fun w => φ (sEmb ρ s w)) = univ.filter fun w => sEmb ρ s w ∈ supp φ := by
  ext w
  rw [mem_supp_comp, Finset.mem_filter]
  simp

lemma hull_supp_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) (φ : (κ → ℤˣ) → ℝ) :
    hull (supp fun w => φ (sEmb ρ s w)) = univ.filter fun w => sEmb ρ s w ∈ hull (supp φ) := by
  ext z
  rw [Finset.mem_filter, mem_hull, mem_hull]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h a b hab x hx
    obtain ⟨w, rfl⟩ := sEmb_surj ρ s x
    rw [sEmb_mul, sEmb_mul,
      h _ _ ((linked_sEmb_iff ρ s φ a b).mpr hab) w (mem_supp_comp.mpr hx)]
  · intro h α β hαβ w hw
    by_cases he : α = β
    · subst he
      rw [Int.units_mul_self, Int.units_mul_self]
    have hne : (supp fun w => φ (sEmb ρ s w)).Nonempty := ⟨w, hw⟩
    have hα := mem_rel_of_linked he hαβ hne
    have hβ := mem_rel_of_linked (Ne.symm he) hαβ.symm hne
    rw [rel_comp_sEmb, Finset.mem_map] at hα hβ
    obtain ⟨a, -, rfl⟩ := hα
    obtain ⟨b, -, rfl⟩ := hβ
    have := h a b ((linked_sEmb_iff ρ s φ a b).mp hαβ) _ (mem_supp_comp.mp hw)
    rw [sEmb_mul, sEmb_mul] at this
    exact mul_left_cancel this

lemma supp_sEmb_nonempty (ρ : κ ↪ κ') (s : κ → ℤˣ) {φ : (κ → ℤˣ) → ℝ}
    (hne : (supp φ).Nonempty) : (supp fun w => φ (sEmb ρ s w)).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨w, rfl⟩ := sEmb_surj ρ s x
  exact ⟨w, mem_supp_comp.mpr hx⟩

lemma eqCount_supp_sEmb (ρ : κ ↪ κ') (s : κ → ℤˣ) {φ : (κ → ℤˣ) → ℝ}
    (hne : (supp φ).Nonempty) :
    eqCount (supp fun w => φ (sEmb ρ s w)) = eqCount (supp φ) := by
  have h1 := card_hull_mul hne
  have h2 := card_hull_mul (supp_sEmb_nonempty ρ s hne)
  have h3 := card_preimage_sEmb ρ s (hull (supp φ))
  rw [← hull_supp_sEmb] at h3
  have hpos : 0 < (hull (supp φ)).card * 2 ^ Fintype.card κ' :=
    Nat.mul_pos (Finset.card_pos.mpr (hne.mono (subset_hull _))) (by positivity)
  apply Nat.pow_right_injective (le_refl 2)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc (hull (supp φ)).card * 2 ^ Fintype.card κ' *
        2 ^ eqCount (supp fun w => φ (sEmb ρ s w))
      = (hull (supp fun w => φ (sEmb ρ s w))).card *
          2 ^ eqCount (supp fun w => φ (sEmb ρ s w)) * 2 ^ Fintype.card κ := by
        rw [← h3]
        ring
    _ = 2 ^ Fintype.card κ' * ((hull (supp φ)).card * 2 ^ eqCount (supp φ)) := by
        rw [h2, h1, mul_comm]
    _ = (hull (supp φ)).card * 2 ^ Fintype.card κ' * 2 ^ eqCount (supp φ) := by ring

/-- What a signed renaming of a derivative keeps. -/
lemma transfer_sEmb {L : Type*} (ρ : κ ↪ κ') (s : κ → ℤˣ) {φ : (κ → ℤˣ) → ℝ}
    (hne : (supp φ).Nonempty) (lab : κ → L) (lab' : κ' → L)
    (hlab : ∀ k ∈ rel φ, lab' (ρ k) = lab k) :
    ((supp fun w => φ (sEmb ρ s w)).card : ℝ) / 2 ^ Fintype.card κ' =
        (supp φ).card / 2 ^ Fintype.card κ ∧
      (rel fun w => φ (sEmb ρ s w)).card = (rel φ).card ∧
      eqCount (supp fun w => φ (sEmb ρ s w)) = eqCount (supp φ) ∧
      ((∀ α β, α ≠ β → Linked (supp φ) α β → lab α = lab β) →
        ∀ α β, α ≠ β → Linked (supp fun w => φ (sEmb ρ s w)) α β → lab' α = lab' β) ∧
      ((∀ α ∈ rel φ, ∀ β ∈ rel φ, lab α = lab β → Linked (supp φ) α β) →
        ∀ α ∈ rel (fun w => φ (sEmb ρ s w)), ∀ β ∈ rel (fun w => φ (sEmb ρ s w)),
          lab' α = lab' β → Linked (supp fun w => φ (sEmb ρ s w)) α β) := by
  refine ⟨?_, by rw [rel_comp_sEmb, Finset.card_map], eqCount_supp_sEmb ρ s hne, ?_, ?_⟩
  · have h := card_preimage_sEmb ρ s (supp φ)
    rw [← supp_comp_sEmb] at h
    rw [div_eq_div_iff two_pow_card_ne_zero two_pow_card_ne_zero]
    exact_mod_cast h
  · intro h α β hαβ hl
    have hne' := supp_sEmb_nonempty ρ s hne
    have hα := mem_rel_of_linked hαβ hl hne'
    have hβ := mem_rel_of_linked (Ne.symm hαβ) hl.symm hne'
    rw [rel_comp_sEmb, Finset.mem_map] at hα hβ
    obtain ⟨a, ha, rfl⟩ := hα
    obtain ⟨b, hb, rfl⟩ := hβ
    rw [hlab a ha, hlab b hb]
    exact h a b (fun h' => hαβ (congrArg ρ h')) ((linked_sEmb_iff ρ s φ a b).mp hl)
  · intro h α hα β hβ hl
    rw [rel_comp_sEmb, Finset.mem_map] at hα hβ
    obtain ⟨a, ha, rfl⟩ := hα
    obtain ⟨b, hb, rfl⟩ := hβ
    rw [hlab a ha, hlab b hb] at hl
    exact (linked_sEmb_iff ρ s φ a b).mpr (h a ha b hb hl)

lemma mem_hull_supp_of_eq {ψ : (κ' → ℤˣ) → ℝ} {φ : (κ → ℤˣ) → ℝ} {ρ : κ ↪ κ'}
    {s : κ → ℤˣ} (h : ψ = fun w => φ (sEmb ρ s w)) (w : κ' → ℤˣ) :
    w ∈ hull (supp ψ) ↔ sEmb ρ s w ∈ hull (supp φ) := by
  rw [h, hull_supp_sEmb, Finset.mem_filter]
  simp

end Transport

/-! ### The two sides of an equation `x_a x_b = ±1` -/

section Sides

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma deriv_ne_zero_iff_flip (f : (κ → ℤˣ) → ℤˣ) (l : κ) (y : κ → ℤˣ) :
    deriv l (toReal f) y ≠ 0 ↔ f (flip l y) ≠ f y := by
  rw [deriv_toReal_ne_zero_iff]
  rcases Int.units_eq_one_or (y l) with h | h
  · have h1 : Function.update y l 1 = y := by rw [← h, Function.update_eq_self]
    have h2 : Function.update y l (-1) = flip l y := by rw [flip, h]
    rw [h1, h2, ne_comm]
  · have h1 : Function.update y l (-1) = y := by rw [← h, Function.update_eq_self]
    have h2 : Function.update y l 1 = flip l y := by rw [flip, h, neg_neg]
    rw [h1, h2]

lemma notMem_rel_deriv (l : κ) (φ : (κ → ℤˣ) → ℝ) : l ∉ rel (deriv l φ) := by
  rw [mem_rel]
  push Not
  intro x
  simp only [deriv, flip, Function.update_idem]

lemma side_of_mem_onlyOn {f : (κ → ℤˣ) → ℤˣ} {a b : κ} (hab : a ≠ b) {ε : ℤˣ} {l : κ}
    (hl : l ∈ onlyOn f a b ε) {x : κ → ℤˣ} (hx : x ∈ supp (deriv l (toReal f))) :
    x a * x b = ε := by
  simp only [onlyOn, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  obtain ⟨⟨-, hl2⟩, hla, hlb⟩ := hl
  by_contra hxe
  apply hl2
  rw [mem_relSet, isRel_onSide_iff f hab (-ε) hla hlb]
  exact ⟨x, Int.units_ne_iff_eq_neg.mp hxe, (deriv_ne_zero_iff_flip f l x).mp (mem_supp.mp hx)⟩

lemma mem_onlyOn_of_side {f : (κ → ℤˣ) → ℤˣ} {a b : κ} (hab : a ≠ b) (ε : ℤˣ) {l : κ}
    (hla : l ≠ a) (hlb : l ≠ b) (hne : (supp (deriv l (toReal f))).Nonempty)
    (hside : ∀ x ∈ supp (deriv l (toReal f)), x a * x b = ε) : l ∈ onlyOn f a b ε := by
  obtain ⟨x₀, hx₀⟩ := hne
  simp only [onlyOn, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨⟨?_, ?_⟩, hla, hlb⟩
  · rw [mem_relSet, isRel_onSide_iff f hab ε hla hlb]
    exact ⟨x₀, hside x₀ hx₀, (deriv_ne_zero_iff_flip f l x₀).mp (mem_supp.mp hx₀)⟩
  · rw [mem_relSet, isRel_onSide_iff f hab (-ε) hla hlb]
    rintro ⟨y, hy, hfy⟩
    have := hside y (mem_supp.mpr ((deriv_ne_zero_iff_flip f l y).mpr hfy))
    rw [hy] at this
    exact neg_units_ne_self ε this

lemma hull_side {S : Finset (κ → ℤˣ)} (hS : S.Nonempty) {a b : κ} {ε : ℤˣ}
    (h : ∀ x ∈ S, x a * x b = ε) : ∀ z ∈ hull S, z a * z b = ε := by
  obtain ⟨x₀, hx₀⟩ := hS
  intro z hz
  rw [mem_hull.mp hz a b (fun x hx y hy => (h x hx).trans (h y hy).symm) x₀ hx₀, h x₀ hx₀]

lemma mem_hull_congr {φ : (κ → ℤˣ) → ℝ} (hne : (supp φ).Nonempty) {x y : κ → ℤˣ}
    (hxy : ∀ k ∈ rel φ, x k = y k) : x ∈ hull (supp φ) ↔ y ∈ hull (supp φ) := by
  have key : ∀ x y : κ → ℤˣ, (∀ k ∈ rel φ, x k = y k) →
      x ∈ hull (supp φ) → y ∈ hull (supp φ) := by
    intro x y hxy hx
    rw [mem_hull] at hx ⊢
    intro α β hαβ z hz
    by_cases he : α = β
    · subst he
      rw [Int.units_mul_self, Int.units_mul_self]
    rw [← hxy α (mem_rel_of_linked he hαβ hne),
      ← hxy β (mem_rel_of_linked (Ne.symm he) hαβ.symm hne)]
    exact hx α β hαβ z hz
  exact ⟨key x y hxy, key y x fun k hk => (hxy k hk).symm⟩

/-- A variable relevant for `D_l f` at a point of the side `x_a x_b = ε` is relevant for `f_ε`. -/
lemma mem_relSet_onSide_of_deriv {f : (κ → ℤˣ) → ℤˣ} {a b : κ} (hab : a ≠ b) {ε : ℤˣ}
    {l k : κ} (hla : l ≠ a) (hlb : l ≠ b) (hka : k ≠ a) (hkb : k ≠ b) (hkl : k ≠ l)
    {y : κ → ℤˣ} (hy : y a * y b = ε)
    (hne : deriv l (toReal f) (flip k y) ≠ deriv l (toReal f) y) :
    k ∈ relSet (onSide a b ε f) := by
  rw [mem_relSet, isRel_onSide_iff f hab ε hka hkb]
  by_contra hcon
  push Not at hcon
  apply hne
  have hupd : ∀ v, Function.update (flip k y) l v = flip k (Function.update y l v) := by
    intro v
    simp only [flip]
    rw [Function.update_of_ne hkl, Function.update_comm hkl]
  have hside : ∀ v, Function.update y l v a * Function.update y l v b = ε := by
    intro v
    rw [Function.update_of_ne hla.symm, Function.update_of_ne hlb.symm]
    exact hy
  simp only [deriv, hupd]
  simp only [toReal]
  rw [hcon _ (hside 1), hcon _ (hside (-1))]

lemma apply_update_of_notMem_rel {φ : (κ → ℤˣ) → ℝ} {a : κ} (ha : a ∉ rel φ)
    (z : κ → ℤˣ) (v : ℤˣ) : φ (Function.update z a v) = φ z := by
  rcases eq_or_ne v (z a) with h | h
  · rw [h, Function.update_eq_self]
  · rw [Int.units_ne_iff_eq_neg.mp h]
    by_contra hc
    exact ha (mem_rel.mpr ⟨z, hc⟩)

/-- If `D_l f` does not depend on `x_a` or on `x_b`, a variable relevant for `D_l f` is relevant
for `f` on both sides of `x_a x_b`. -/
lemma mem_relSet_onSide_of_rel {f : (κ → ℤˣ) → ℤˣ} {a b : κ} (hab : a ≠ b) {l k : κ}
    (hla : l ≠ a) (hlb : l ≠ b) (hka : k ≠ a) (hkb : k ≠ b) (hkl : k ≠ l)
    (hk : k ∈ rel (deriv l (toReal f)))
    (h : a ∉ rel (deriv l (toReal f)) ∨ b ∉ rel (deriv l (toReal f))) (ε : ℤˣ) :
    k ∈ relSet (onSide a b ε f) := by
  obtain ⟨y, hy⟩ := mem_rel.mp hk
  rcases h with ha | hb
  · refine mem_relSet_onSide_of_deriv hab hla hlb hka hkb hkl
      (y := Function.update y a (ε * y b)) ?_ ?_
    · rw [Function.update_self, Function.update_of_ne hab.symm, mul_assoc, Int.units_mul_self,
        mul_one]
    · have h1 : flip k (Function.update y a (ε * y b)) =
          Function.update (flip k y) a (ε * y b) := by
        simp only [flip]
        rw [Function.update_of_ne hka, Function.update_comm hka]
      rw [h1, apply_update_of_notMem_rel ha, apply_update_of_notMem_rel ha]
      exact hy
  · refine mem_relSet_onSide_of_deriv hab hla hlb hka hkb hkl
      (y := Function.update y b (ε * y a)) ?_ ?_
    · rw [Function.update_self, Function.update_of_ne hab, mul_comm ε, ← mul_assoc,
        Int.units_mul_self, one_mul]
    · have h1 : flip k (Function.update y b (ε * y a)) =
          Function.update (flip k y) b (ε * y a) := by
        simp only [flip]
        rw [Function.update_of_ne hkb, Function.update_comm hkb]
      rw [h1, apply_update_of_notMem_rel hb, apply_update_of_notMem_rel hb]
      exact hy

end Sides

/-! ### Families of disjoint flats of derivatives -/

section Families

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `F = ∑_{j ∈ J} 1_{A_j}` for the flats `A_j` given by the equations valid on `{D_j f ≠ 0}`. -/
noncomputable def indF (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (x : κ → ℤˣ) : ℝ :=
  ∑ j ∈ J, if x ∈ hull (supp (deriv j (toReal f))) then 1 else 0

/-- A family of disjoint flats `A_j`, `j ∈ J`, whose derivatives `D_j f` have influence `I₀`,
`r₀` relevant variables and `c` independent equations, with a labelling of the indices that
gives the blocks of every `A_j`, and with no index `j` appearing in any of the derivatives. -/
structure Good {L : Type*} (I₀ : ℝ) (r₀ c : ℕ) (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ)
    (lab : κ → L) : Prop where
  infl_eq : ∀ j ∈ J, infl f j = I₀
  card_rel : ∀ j ∈ J, (rel (deriv j (toReal f))).card = r₀
  eqCount_eq : ∀ j ∈ J, eqCount (supp (deriv j (toReal f))) = c
  le_one : ∀ x, indF f J x ≤ 1
  lab_of_linked : ∀ j ∈ J, ∀ α β, α ≠ β → Linked (supp (deriv j (toReal f))) α β →
    lab α = lab β
  linked_of_lab : ∀ j ∈ J, ∀ α ∈ rel (deriv j (toReal f)), ∀ β ∈ rel (deriv j (toReal f)),
    lab α = lab β → Linked (supp (deriv j (toReal f))) α β
  notMem_rel : ∀ j ∈ J, ∀ l ∈ J, j ∉ rel (deriv l (toReal f))

variable {L : Type*} {I₀ : ℝ} {r₀ c : ℕ} {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L}

lemma Good.supp_nonempty (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) {j : κ}
    (hj : j ∈ J) : (supp (deriv j (toReal f))).Nonempty := by
  have h := hJ.infl_eq j hj
  rw [← h, infl] at hI
  rw [← Finset.card_pos]
  exact_mod_cast (div_pos_iff_of_pos_right two_pow_card_pos).mp hI

lemma sum_indF_mul (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (G : (κ → ℤˣ) → ℝ) :
    ∑ x, indF f J x * G x = ∑ j ∈ J, ∑ x ∈ hull (supp (deriv j (toReal f))), G x := by
  unfold indF
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma Good.fourier_empty (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) :
    fourier (indF f J) ∅ * 2 ^ c = J.card := by
  have hA : ∀ j ∈ J, (∑ _x ∈ hull (supp (deriv j (toReal f))), (1 : ℝ)) * 2 ^ c =
      2 ^ Fintype.card κ := by
    intro j hj
    have := card_hull_mul (hJ.supp_nonempty hI hj)
    rw [hJ.eqCount_eq j hj] at this
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  have h1 := sum_indF_mul f J (fun _ => 1)
  simp only [mul_one] at h1
  rw [fourier]
  simp only [chi_empty, mul_one]
  rw [h1, mul_assoc, Finset.sum_mul, Finset.sum_congr rfl hA, Finset.sum_const, nsmul_eq_mul]
  field_simp

lemma Good.card_le (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) : J.card ≤ 2 ^ c := by
  have h := hJ.fourier_empty hI
  have h2 : fourier (indF f J) ∅ ≤ 1 := by
    rw [fourier]
    simp only [chi_empty, mul_one]
    have : ∑ x, indF f J x ≤ ∑ _x : κ → ℤˣ, (1 : ℝ) := Finset.sum_le_sum fun x _ => hJ.le_one x
    rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, mul_one] at this
    push_cast at this
    rw [inv_mul_le_iff₀ two_pow_card_pos]
    linarith
  have : (J.card : ℝ) ≤ 2 ^ c := by
    rw [← h]
    have : (0 : ℝ) < 2 ^ c := by positivity
    nlinarith
  exact_mod_cast this

lemma Good.one_of_fourier (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) (hJne : J.Nonempty)
    (h : ∀ S : Finset κ, S.Nonempty → fourier (indF f J) S = 0) : ∀ x, indF f J x = 1 := by
  have hconst : ∀ x, indF f J x = fourier (indF f J) ∅ := by
    intro x
    rw [fourier_expansion (indF f J) x, Finset.sum_eq_single ∅]
    · rw [chi_empty, mul_one]
    · intro S _ hS
      rw [h S (Finset.nonempty_iff_ne_empty.mpr hS), zero_mul]
    · simp
  obtain ⟨j, hj⟩ := hJne
  obtain ⟨x₀, hx₀⟩ := hJ.supp_nonempty hI hj
  have hx₀' : x₀ ∈ hull (supp (deriv j (toReal f))) := subset_hull _ hx₀
  have h1 : 1 ≤ indF f J x₀ := by
    unfold indF
    calc (1 : ℝ) = if x₀ ∈ hull (supp (deriv j (toReal f))) then 1 else 0 := by simp [hx₀']
      _ ≤ _ := Finset.single_le_sum
          (f := fun j => if x₀ ∈ hull (supp (deriv j (toReal f))) then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) hj
  have h2 : indF f J x₀ = 1 := le_antisymm (hJ.le_one x₀) h1
  intro x
  rw [hconst x, ← hconst x₀, h2]

/-- The family `{i₀}`, labelled by the blocks of `{D_{i₀} f₀ ≠ 0}`. -/
lemma good_base (f₀ : (κ → ℤˣ) → ℤˣ) (i₀ : κ) :
    Good (infl f₀ i₀) (rel (deriv i₀ (toReal f₀))).card (eqCount (supp (deriv i₀ (toReal f₀))))
      f₀ {i₀} (blockOf (supp (deriv i₀ (toReal f₀)))) where
  infl_eq j hj := by rw [Finset.mem_singleton.mp hj]
  card_rel j hj := by rw [Finset.mem_singleton.mp hj]
  eqCount_eq j hj := by rw [Finset.mem_singleton.mp hj]
  le_one x := by
    unfold indF
    rw [Finset.sum_singleton]
    split_ifs <;> norm_num
  lab_of_linked j hj α β _ h := by
    rw [Finset.mem_singleton.mp hj] at h
    ext γ
    rw [mem_blockOf, mem_blockOf]
    exact ⟨h.symm.trans, h.trans⟩
  linked_of_lab j hj α _ β _ h := by
    rw [Finset.mem_singleton.mp hj]
    have : β ∈ blockOf (supp (deriv i₀ (toReal f₀))) α := by
      rw [h]
      exact mem_blockOf_self _ β
    exact mem_blockOf.mp this
  notMem_rel j hj l hl := by
    rw [Finset.mem_singleton.mp hj, Finset.mem_singleton.mp hl]
    exact notMem_rel_deriv _ _

/-- A character with a nonzero sum over the flat of `A` uses two distinct indices linked in `A`:
otherwise the signs of the block of an index of `S` change the sign of the character. -/
lemma exists_linked_of_sum_chi {A : Finset (κ → ℤˣ)} {S : Finset κ} (hS : S.Nonempty)
    (h : ∑ x ∈ hull A, chi S x ≠ 0) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Linked A a b := by
  obtain ⟨a, ha⟩ := hS
  by_contra hcon
  push Not at hcon
  apply h
  have hBmem : blockOf A a ∈ blocks A := by
    refine mem_blocks.mpr ⟨a, ?_⟩
    ext b
    simp only [mem_blockOf, Finset.mem_filter, Finset.mem_univ, true_and]
  have hSB : ∀ k ∈ S, k ∈ blockOf A a ↔ k = a := by
    intro k hk
    rw [mem_blockOf]
    constructor
    · intro hl
      by_contra hka
      exact hcon a ha k hk (Ne.symm hka) hl
    · rintro rfl
      exact linked_refl A k
  have hinv : ∀ x, flipSet (blockOf A a) (flipSet (blockOf A a) x) = x := by
    intro x
    funext k
    by_cases hk : k ∈ blockOf A a <;> simp [flipSet, hk]
  have hchi : ∀ x, chi S (flipSet (blockOf A a) x) = -chi S x := by
    intro x
    rw [chi, chi, ← Finset.mul_prod_erase S _ ha, ← Finset.mul_prod_erase S _ ha]
    have h1 : flipSet (blockOf A a) x a = -x a := by
      simp [flipSet, (hSB a ha).mpr rfl]
    have h2 : ∏ k ∈ S.erase a, sgn (flipSet (blockOf A a) x k) = ∏ k ∈ S.erase a, sgn (x k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkB : k ∉ blockOf A a := fun h' =>
        Finset.ne_of_mem_erase hk ((hSB k (Finset.mem_of_mem_erase hk)).mp h')
      simp [flipSet, hkB]
    rw [h1, h2, sgn_neg, neg_mul]
  have hsum : ∑ x ∈ hull A, chi S x = ∑ x ∈ hull A, -chi S x :=
    Finset.sum_nbij' (flipSet (blockOf A a)) (flipSet (blockOf A a))
      (fun x hx => flipSet_mem_hull hBmem hx) (fun x hx => flipSet_mem_hull hBmem hx)
      (fun x _ => hinv x) (fun x _ => hinv x) (fun x _ => by rw [hchi, neg_neg])
  rw [Finset.sum_neg_distrib] at hsum
  linarith

end Families

/-! ### The construction of (7) applied to a family -/

section Doubling

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L}

/-- Derivatives which are signed renamings of the derivatives of a good family, with compatible
labels and indices, form a good family as soon as their flats are disjoint. -/
lemma good_of_rep {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) {g : (κ' → ℤˣ) → ℤˣ} {J' : Finset κ'}
    {lab' : κ' → L}
    (hrep : ∀ l' ∈ J', ∃ l ∈ J, ∃ (ρ : κ ↪ κ') (s : κ → ℤˣ),
      deriv l' (toReal g) = (fun w => deriv l (toReal f) (sEmb ρ s w)) ∧
      (∀ k ∈ rel (deriv l (toReal f)), lab' (ρ k) = lab k) ∧ (∀ k, ρ k ∈ J' → k ∈ J))
    (hle : ∀ w, indF g J' w ≤ 1) : Good I₀ r₀ c g J' lab' where
  infl_eq l' hl' := by
    obtain ⟨l, hl, ρ, s, hD, hlab, -⟩ := hrep l' hl'
    have h := (transfer_sEmb ρ s (hJ.supp_nonempty hI hl) lab lab' hlab).1
    rw [← hJ.infl_eq l hl, infl, infl, hD, h]
  card_rel l' hl' := by
    obtain ⟨l, hl, ρ, s, hD, hlab, -⟩ := hrep l' hl'
    rw [hD, (transfer_sEmb ρ s (hJ.supp_nonempty hI hl) lab lab' hlab).2.1, hJ.card_rel l hl]
  eqCount_eq l' hl' := by
    obtain ⟨l, hl, ρ, s, hD, hlab, -⟩ := hrep l' hl'
    rw [hD, (transfer_sEmb ρ s (hJ.supp_nonempty hI hl) lab lab' hlab).2.2.1,
      hJ.eqCount_eq l hl]
  le_one := hle
  lab_of_linked l' hl' α β hαβ hlink := by
    obtain ⟨l, hl, ρ, s, hD, hlab, -⟩ := hrep l' hl'
    rw [hD] at hlink
    exact (transfer_sEmb ρ s (hJ.supp_nonempty hI hl) lab lab' hlab).2.2.2.1
      (hJ.lab_of_linked l hl) α β hαβ hlink
  linked_of_lab l' hl' α hα β hβ hαβ := by
    obtain ⟨l, hl, ρ, s, hD, hlab, -⟩ := hrep l' hl'
    rw [hD] at hα hβ ⊢
    exact (transfer_sEmb ρ s (hJ.supp_nonempty hI hl) lab lab' hlab).2.2.2.2
      (hJ.linked_of_lab l hl) α hα β hβ hαβ
  notMem_rel j' hj' l' hl' := by
    obtain ⟨l, hl, ρ, s, hD, -, hρJ⟩ := hrep l' hl'
    rw [hD, rel_comp_sEmb, Finset.mem_map]
    rintro ⟨k, hk, rfl⟩
    exact hJ.notMem_rel k (hρJ k hj') l hl hk

/-- The point of the side `x_a x_b = ε` read by the construction of (7). -/
def dblPt (a b : κ) (ε : ℤˣ) (V : Finset κ) (w : κ ⊕ V → ℤˣ) : κ → ℤˣ :=
  if w (Sum.inl a) * w (Sum.inl b) = ε then fun k => w (Sum.inl k) else otherPt a V w

lemma dbl_eq_dblPt {α : Type*} (a b : κ) (ε : ℤˣ) (V : Finset κ)
    (φ : (κ → ℤˣ) → α) (w : κ ⊕ V → ℤˣ) : dbl a b ε V φ w = φ (dblPt a b ε V w) := by
  unfold dbl dblPt
  split_ifs <;> rfl

lemma dblPt_of_eq {a b : κ} {ε : ℤˣ} {V : Finset κ} {w : κ ⊕ V → ℤˣ}
    (h : w (Sum.inl a) * w (Sum.inl b) = ε) : dblPt a b ε V w = fun k => w (Sum.inl k) :=
  if_pos h

lemma dblPt_of_ne {a b : κ} {ε : ℤˣ} {V : Finset κ} {w : κ ⊕ V → ℤˣ}
    (h : w (Sum.inl a) * w (Sum.inl b) ≠ ε) : dblPt a b ε V w = otherPt a V w :=
  if_neg h

lemma dblPt_side {a b : κ} (hab : a ≠ b) (ε : ℤˣ) {V : Finset κ} (haV : a ∉ V)
    (hbV : b ∉ V) (w : κ ⊕ V → ℤˣ) : dblPt a b ε V w a * dblPt a b ε V w b = ε := by
  by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [dblPt_of_eq h]
    exact h
  · rw [dblPt_of_ne h, otherPt_mul_otherPt hab haV hbV, Int.units_ne_iff_eq_neg.mp h, neg_neg]

lemma sEmb_inl_one {V : Finset κ} (w : κ ⊕ V → ℤˣ) :
    sEmb Function.Embedding.inl 1 w = fun k => w (Sum.inl k) := by
  funext k
  simp [sEmb]

lemma sEmb_dblIdx {a : κ} {V : Finset κ} (haV : a ∉ V) (w : κ ⊕ V → ℤˣ) :
    sEmb (dblIdx V) (Function.update 1 a (-1)) w = otherPt a V w := by
  rw [otherPt_eq_flip_dblIdx haV]
  funext k
  by_cases hk : k = a
  · rw [hk]
    simp [sEmb, flip]
  · simp [sEmb, flip, Function.update_of_ne hk]

/-- `k ↦ inl (swap a b k)`. -/
def swapInl (a b : κ) (V : Finset κ) : κ ↪ κ ⊕ V :=
  (Equiv.swap a b).toEmbedding.trans Function.Embedding.inl

lemma swapInl_apply (a b : κ) (V : Finset κ) (k : κ) :
    swapInl a b V k = Sum.inl (Equiv.swap a b k) :=
  rfl

/-- The construction of (7) at two indices linked in a flat of a good family of a maximizer: a
maximizer with a good family, whose sum of indicators is the construction applied to the old
sum. -/
lemma good_dbl {d : ℕ} (hf : IsMax d f) (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀)
    {j₀ : κ} (hj₀ : j₀ ∈ J) {a b : κ} (hab : a ≠ b)
    (hlink : Linked (supp (deriv j₀ (toReal f))) a b) (ε : ℤˣ) {V : Finset κ}
    (hV : V = onlyOn f a b ε) :
    ∃ J' : Finset (κ ⊕ V), IsMax d (dbl a b ε V f) ∧
      Good I₀ r₀ c (dbl a b ε V f) J' (Sum.elim lab fun v => lab v.1) ∧
      ∀ w, indF (dbl a b ε V f) J' w = dbl a b ε V (indF f J) w := by
  obtain ⟨V', hV'⟩ : ∃ V', V' = onlyOn f a b (-ε) := ⟨_, rfl⟩
  have hne : ∀ l ∈ J, (supp (deriv l (toReal f))).Nonempty := fun l hl => hJ.supp_nonempty hI hl
  have haJ : a ∉ J := fun h =>
    hJ.notMem_rel a h j₀ hj₀ (mem_rel_of_linked hab hlink (hne j₀ hj₀))
  have hbJ : b ∉ J := fun h =>
    hJ.notMem_rel b h j₀ hj₀ (mem_rel_of_linked hab.symm hlink.symm (hne j₀ hj₀))
  have hla : ∀ l ∈ J, l ≠ a := fun l hl h => haJ (h ▸ hl)
  have hlb : ∀ l ∈ J, l ≠ b := fun l hl h => hbJ (h ▸ hl)
  have hlabab : lab a = lab b := hJ.lab_of_linked j₀ hj₀ a b hab hlink
  have haV : a ∉ V := by
    rw [hV]
    exact notMem_onlyOn_left f a b ε
  have hbV : b ∉ V := by
    rw [hV]
    exact notMem_onlyOn_right f a b ε
  have hVV' : ∀ l ∈ V, l ∉ V' := by
    intro l hlV hlV'
    rw [hV] at hlV
    rw [hV'] at hlV'
    exact Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) hlV (onlyOn_subset f a b (-ε) hlV')
  have hsideV : ∀ l ∈ V, ∀ x ∈ supp (deriv l (toReal f)), x a * x b = ε := by
    intro l hl x hx
    rw [hV] at hl
    exact side_of_mem_onlyOn hab hl hx
  have hsideV' : ∀ l ∈ V', ∀ x ∈ supp (deriv l (toReal f)), x a * x b = -ε := by
    intro l hl x hx
    rw [hV'] at hl
    exact side_of_mem_onlyOn hab hl hx
  have hVne : V.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne j₀ hj₀
    have hmem : j₀ ∈ onlyOn f a b (x₀ a * x₀ b) :=
      mem_onlyOn_of_side hab _ (hla j₀ hj₀) (hlb j₀ hj₀) (hne j₀ hj₀)
        fun x hx => hlink x hx x₀ hx₀
    have hc := card_onlyOn_eq f hf hab
    have hpos : 0 < (onlyOn f a b (x₀ a * x₀ b)).card := Finset.card_pos.mpr ⟨j₀, hmem⟩
    rw [← Finset.card_pos, hV]
    rcases Int.units_eq_one_or ε with h | h <;>
      rcases Int.units_eq_one_or (x₀ a * x₀ b) with h' | h' <;>
      rw [h] <;> rw [h'] at hpos <;> omega
  -- an index of `J` on neither side does not see both `a` and `b`, nor the indices of `V`
  have hother : ∀ l ∈ J, l ∉ V → l ∉ V' →
      a ∉ rel (deriv l (toReal f)) ∨ b ∉ rel (deriv l (toReal f)) := by
    intro l hl hlV hlV'
    by_contra hcon
    push Not at hcon
    have hlk := hJ.linked_of_lab l hl a hcon.1 b hcon.2 hlabab
    obtain ⟨x₀, hx₀⟩ := hne l hl
    have hmem := mem_onlyOn_of_side hab (x₀ a * x₀ b) (hla l hl) (hlb l hl) (hne l hl)
      fun x hx => hlk x hx x₀ hx₀
    rcases eq_or_ne (x₀ a * x₀ b) ε with h | h
    · rw [h, ← hV] at hmem
      exact hlV hmem
    · rw [Int.units_ne_iff_eq_neg.mp h, ← hV'] at hmem
      exact hlV' hmem
  have hotherV : ∀ l ∈ J, l ∉ V → l ∉ V' → ∀ k ∈ rel (deriv l (toReal f)), k ∉ V := by
    intro l hl hlV hlV' k hk hkV
    have hkl : k ≠ l := fun h => notMem_rel_deriv l _ (h ▸ hk)
    have hka : k ≠ a := fun h => haV (h ▸ hkV)
    have hkb : k ≠ b := fun h => hbV (h ▸ hkV)
    have h := mem_relSet_onSide_of_rel hab (hla l hl) (hlb l hl) hka hkb hkl hk
      (hother l hl hlV hlV') (-ε)
    rw [hV] at hkV
    exact Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) hkV h
  have hR1 : ∀ l ∈ V, deriv (Sum.inl l) (toReal (dbl a b ε V f)) =
      fun w => deriv l (toReal f) (sEmb Function.Embedding.inl 1 w) := by
    intro l hlV
    funext w
    rw [toReal_dbl, deriv_dbl_inl_mem (toReal f) ε haV hbV hlV w, sEmb_inl_one]
    split_ifs with h
    · rfl
    · by_contra hne'
      exact h (hsideV l hlV _ (mem_supp.mpr (Ne.symm hne')))
  have hR4 : ∀ v : V, deriv (Sum.inr v) (toReal (dbl a b ε V f)) =
      fun w => deriv (v : κ) (toReal f) (sEmb (dblIdx V) (Function.update 1 a (-1)) w) := by
    intro v
    funext w
    rw [toReal_dbl, deriv_dbl_inr (toReal f) ε haV hbV v w, sEmb_dblIdx haV]
    split_ifs with h
    · by_contra hne'
      have h' := hsideV v.1 v.2 _ (mem_supp.mpr (Ne.symm hne'))
      rw [otherPt_mul_otherPt hab haV hbV, h] at h'
      exact neg_units_ne_self ε h'
    · rfl
  have hR23 : ∀ l ∈ J, l ∉ V → ∀ (ρ : κ ↪ κ ⊕ V) (s : κ → ℤˣ),
      (∀ w, ∀ k ∈ rel (deriv l (toReal f)), sEmb ρ s w k = dblPt a b ε V w k) →
      deriv (Sum.inl l) (toReal (dbl a b ε V f)) = fun w => deriv l (toReal f) (sEmb ρ s w) := by
    intro l hl hlV ρ s hag
    funext w
    rw [toReal_dbl, deriv_dbl_inl (toReal f) ε V (hla l hl) (hlb l hl) hlV, dbl_eq_dblPt]
    exact dependsOn_rel _ _ _ fun k hk => (hag w k hk).symm
  have hA2 : ∀ l ∈ J, l ∉ V → l ∉ V' → a ∉ rel (deriv l (toReal f)) → ∀ w : κ ⊕ V → ℤˣ,
      ∀ k ∈ rel (deriv l (toReal f)), sEmb Function.Embedding.inl 1 w k = dblPt a b ε V w k := by
    intro l hl hlV hlV' ha w k hk
    have hkV : k ∉ V := hotherV l hl hlV hlV' k hk
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    rw [sEmb_inl_one]
    by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [dblPt_of_eq h]
    · rw [dblPt_of_ne h, otherPt_of_notMem w hkV hka]
  have hA3 : ∀ l ∈ J, l ∉ V → l ∉ V' → b ∉ rel (deriv l (toReal f)) → ∀ w : κ ⊕ V → ℤˣ,
      ∀ k ∈ rel (deriv l (toReal f)),
        sEmb (swapInl a b V) (Function.update 1 a ε) w k = dblPt a b ε V w k := by
    intro l hl hlV hlV' hb w k hk
    have hkV : k ∉ V := hotherV l hl hlV hlV' k hk
    have hkb : k ≠ b := fun h => hb (h ▸ hk)
    simp only [sEmb, swapInl_apply]
    by_cases hka : k = a
    · rw [hka, Equiv.swap_apply_left, Function.update_self]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [dblPt_of_eq h]
        exact (units_mul_eq_iff_eq_mul.mp h).symm
      · rw [dblPt_of_ne h, otherPt_self haV, units_mul_ne_iff_eq_neg_mul.mp h, neg_mul, neg_neg]
    · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Function.update_of_ne hka, Pi.one_apply, one_mul]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [dblPt_of_eq h]
      · rw [dblPt_of_ne h, otherPt_of_notMem w hkV hka]
  obtain ⟨J', hJ'⟩ : ∃ J' : Finset (κ ⊕ V),
      J' = (J.filter (· ∉ V')).disjSum (J.subtype (· ∈ V)) := ⟨_, rfl⟩
  have hinl : ∀ k, (Sum.inl k : κ ⊕ V) ∈ J' → k ∈ J := fun k hk => by
    rw [hJ', Finset.inl_mem_disjSum, Finset.mem_filter] at hk
    exact hk.1
  have hF : ∀ w, indF (dbl a b ε V f) J' w = dbl a b ε V (indF f J) w := by
    intro w
    rw [dbl_eq_dblPt]
    unfold indF
    rw [hJ', Finset.sum_disjSum]
    have h2 : ∑ v ∈ J.subtype (· ∈ V),
        (if w ∈ hull (supp (deriv (Sum.inr v) (toReal (dbl a b ε V f)))) then (1 : ℝ) else 0) =
        ∑ l ∈ J.filter (· ∈ V),
          if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0 := by
      rw [← Finset.sum_subtype_eq_sum_filter
        (fun l => if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun v _ => if_congr ?_ rfl rfl
      rw [mem_hull_supp_of_eq (hR4 v) w, sEmb_dblIdx haV]
    rw [h2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    by_cases hlV : l ∈ V
    · have hlV' := hVV' l hlV
      have hA := hull_side (hne l hl) (hsideV l hlV)
      have e1 : w ∈ hull (supp (deriv (Sum.inl l) (toReal (dbl a b ε V f)))) ↔
          (fun k => w (Sum.inl k)) ∈ hull (supp (deriv l (toReal f))) := by
        rw [mem_hull_supp_of_eq (hR1 l hlV) w, sEmb_inl_one]
      rw [if_pos hlV', if_pos hlV]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · have hout : otherPt a V w ∉ hull (supp (deriv l (toReal f))) := fun hmem => by
          have h' := hA _ hmem
          rw [otherPt_mul_otherPt hab haV hbV, h] at h'
          exact neg_units_ne_self ε h'
        rw [if_neg hout, add_zero, dblPt_of_eq h]
        exact if_congr e1 rfl rfl
      · have hout : (fun k => w (Sum.inl k)) ∉ hull (supp (deriv l (toReal f))) :=
          fun hmem => h (hA _ hmem)
        rw [if_neg (mt e1.mp hout), zero_add, dblPt_of_ne h]
    · rw [if_neg hlV, add_zero]
      by_cases hlV' : l ∈ V'
      · have hout : dblPt a b ε V w ∉ hull (supp (deriv l (toReal f))) := fun hmem => by
          have h' := hull_side (hne l hl) (hsideV' l hlV') _ hmem
          rw [dblPt_side hab ε haV hbV] at h'
          exact neg_units_ne_self ε h'.symm
        rw [if_neg (not_not.mpr hlV'), if_neg hout]
      · rw [if_pos hlV']
        rcases hother l hl hlV hlV' with ha | hb
        · exact if_congr ((mem_hull_supp_of_eq (hR23 l hl hlV _ _ (hA2 l hl hlV hlV' ha)) w).trans
            (mem_hull_congr (hne l hl) (hA2 l hl hlV hlV' ha w))) rfl rfl
        · exact if_congr ((mem_hull_supp_of_eq (hR23 l hl hlV _ _ (hA3 l hl hlV hlV' hb)) w).trans
            (mem_hull_congr (hne l hl) (hA3 l hl hlV hlV' hb w))) rfl rfl
  refine ⟨J', by subst hV; exact isMax_dbl f hf hab ε hVne, good_of_rep hJ hI ?_ ?_, hF⟩
  · intro l' hl'
    rcases l' with l | v
    · have hl'' := hl'
      rw [hJ', Finset.inl_mem_disjSum, Finset.mem_filter] at hl''
      obtain ⟨hl, hlV'⟩ := hl''
      by_cases hlV : l ∈ V
      · exact ⟨l, hl, Function.Embedding.inl, 1, hR1 l hlV, fun k _ => rfl, hinl⟩
      · rcases hother l hl hlV hlV' with ha | hb
        · exact ⟨l, hl, Function.Embedding.inl, 1, hR23 l hl hlV _ _ (hA2 l hl hlV hlV' ha),
            fun k _ => rfl, hinl⟩
        · refine ⟨l, hl, swapInl a b V, Function.update 1 a ε,
            hR23 l hl hlV _ _ (hA3 l hl hlV hlV' hb), fun k hk => ?_, fun k hk => ?_⟩
          · have hkb : k ≠ b := fun h => hb (h ▸ hk)
            rw [swapInl_apply, Sum.elim_inl]
            by_cases hka : k = a
            · rw [hka, Equiv.swap_apply_left, hlabab]
            · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
          · rw [swapInl_apply] at hk
            have hk' := hinl _ hk
            have h1 : Equiv.swap a b k ≠ a := fun h => haJ (h ▸ hk')
            have h2 : Equiv.swap a b k ≠ b := fun h => hbJ (h ▸ hk')
            have hka : k ≠ a := fun h => h2 (by rw [h, Equiv.swap_apply_left])
            have hkb : k ≠ b := fun h => h1 (by rw [h, Equiv.swap_apply_right])
            rwa [Equiv.swap_apply_of_ne_of_ne hka hkb] at hk'
    · have hl'' := hl'
      rw [hJ', Finset.inr_mem_disjSum, Finset.mem_subtype] at hl''
      refine ⟨v.1, hl'', dblIdx V, Function.update 1 a (-1), hR4 v, fun k _ => ?_, fun k hk => ?_⟩
      · rw [dblIdx_apply]
        split_ifs <;> rfl
      · rw [dblIdx_apply] at hk
        split_ifs at hk with hkV
        · rw [hJ', Finset.inr_mem_disjSum, Finset.mem_subtype] at hk
          exact hk
        · exact hinl k hk
  · intro w
    rw [hF w, dbl_eq_dblPt]
    exact hJ.le_one _

end Doubling

/-! ### The descent on the size of a nonzero coefficient -/

section Descent

variable {κ : Type} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L}

/-- For a family of the largest size `M`, a nonzero coefficient `F̂(S)`, `S ≠ ∅`, gives a nonzero
coefficient on a smaller nonempty set, for a family of size `M` of some maximizer: by (8) with
`T = ∅`, `F̂(e) = 0` for two linked indices `e = {a, b} ⊆ S`, and then `S \ e` works either for
`F` or, by (8) again, for the construction of (7). -/
lemma descent {d M : ℕ} (hf : IsMax d f) (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀)
    (hJM : J.card = M)
    (hmax : ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (g : (κ' → ℤˣ) → ℤˣ) (J' : Finset κ'),
      IsMax d g → ∀ lab' : κ' → L, Good I₀ r₀ c g J' lab' → J'.card ≤ M)
    {S : Finset κ} (hSne : S.Nonempty) (hS : fourier (indF f J) S ≠ 0) :
    ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (g : (κ' → ℤˣ) → ℤˣ) (J' : Finset κ')
      (lab' : κ' → L), IsMax d g ∧ Good I₀ r₀ c g J' lab' ∧ J'.card = M ∧
      ∃ T : Finset κ', T.Nonempty ∧ T.card < S.card ∧ fourier (indF g J') T ≠ 0 := by
  have hsum : ∑ j ∈ J, ∑ x ∈ hull (supp (deriv j (toReal f))), chi S x ≠ 0 := by
    rw [← sum_indF_mul]
    intro h0
    apply hS
    rw [fourier, h0, mul_zero]
  obtain ⟨j, hj, hjS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨a, ha, b, hb, hab, hlink⟩ := exists_linked_of_sum_chi hSne hjS
  have haV := notMem_onlyOn_left f a b
  have hbV := notMem_onlyOn_right f a b
  have hsize : ∀ (ε : ℤˣ) (J' : Finset (κ ⊕ onlyOn f a b ε)) (lab' : κ ⊕ onlyOn f a b ε → L),
      Good I₀ r₀ c (dbl a b ε (onlyOn f a b ε) f) J' lab' →
      (∀ w, indF (dbl a b ε (onlyOn f a b ε) f) J' w =
        dbl a b ε (onlyOn f a b ε) (indF f J) w) →
      (fourier (indF f J) ∅ + sgn ε * fourier (indF f J) {a, b}) * 2 ^ c = J'.card := by
    intro ε J' lab' hJ' hF
    have hFe : indF (dbl a b ε (onlyOn f a b ε) f) J' = dbl a b ε (onlyOn f a b ε) (indF f J) :=
      funext hF
    have h := fourier_dbl_of_disjoint (indF f J) hab ε (haV ε) (hbV ε) (T := ∅)
      (Finset.notMem_empty a) (Finset.notMem_empty b) (Finset.disjoint_empty_left _)
    rw [Finset.map_empty, ← hFe, Finset.insert_empty] at h
    rw [← h]
    exact hJ'.fourier_empty hI
  obtain ⟨J₁, hg₁, hJ₁, hF₁⟩ := good_dbl hf hJ hI hj hab hlink 1 rfl
  obtain ⟨J₂, hg₂, hJ₂, hF₂⟩ := good_dbl hf hJ hI hj hab hlink (-1) rfl
  have h₀ := hJ.fourier_empty hI
  rw [hJM] at h₀
  have h₁ := hsize 1 J₁ _ hJ₁ hF₁
  have h₂ := hsize (-1) J₂ _ hJ₂ hF₂
  have hle₁ : (J₁.card : ℝ) ≤ M := by exact_mod_cast hmax _ _ J₁ hg₁ _ hJ₁
  have hle₂ : (J₂.card : ℝ) ≤ M := by exact_mod_cast hmax _ _ J₂ hg₂ _ hJ₂
  have hpow : (0 : ℝ) < 2 ^ c := by positivity
  rw [sgn_one, one_mul, add_mul] at h₁
  rw [sgn_neg, sgn_one, neg_one_mul, add_mul, neg_mul] at h₂
  have hab0 : fourier (indF f J) {a, b} = 0 := by
    have e : fourier (indF f J) {a, b} * 2 ^ c = 0 := le_antisymm (by linarith) (by linarith)
    exact (mul_eq_zero.mp e).resolve_right hpow.ne'
  have hJ₁M : J₁.card = M := by
    rw [hab0, zero_mul, add_zero, h₀] at h₁
    exact_mod_cast h₁.symm
  have hab' : ({a, b} : Finset κ) ≠ S := fun h => hS (h ▸ hab0)
  have hbS : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (S.erase a).erase b := ⟨_, rfl⟩
  have haT : a ∉ T := fun h =>
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hT ▸ h)) rfl
  have hbT : b ∉ T := fun h => Finset.ne_of_mem_erase (hT ▸ h) rfl
  have hins : insert a (insert b T) = S := by
    rw [hT, Finset.insert_erase hbS, Finset.insert_erase ha]
  have hTlt : T.card < S.card := by
    rw [hT]
    exact (Finset.card_erase_lt_of_mem hbS).trans (Finset.card_erase_lt_of_mem ha)
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hT0
    apply hab'
    rw [← hins, hT0, Finset.insert_empty]
  by_cases hT0 : fourier (indF f J) T = 0
  · refine ⟨κ ⊕ onlyOn f a b 1, inferInstance, inferInstance, _, J₁, _, hg₁, hJ₁, hJ₁M,
      T.map Function.Embedding.inl, hTne.map, by rw [Finset.card_map]; exact hTlt, ?_⟩
    have hFe : indF (dbl a b 1 (onlyOn f a b 1) f) J₁ = dbl a b 1 (onlyOn f a b 1) (indF f J) :=
      funext hF₁
    rw [hFe]
    by_cases hTV : Disjoint T (onlyOn f a b 1)
    · rw [fourier_dbl_of_disjoint (indF f J) hab 1 (haV 1) (hbV 1) haT hbT hTV, hins, hT0,
        sgn_one, zero_add, one_mul]
      exact hS
    · rw [fourier_dbl_of_not_disjoint (indF f J) hab 1 (haV 1) (hbV 1) haT hbT hTV, hins, hT0,
        sgn_one, zero_add, one_mul]
      exact div_ne_zero hS two_ne_zero
  · exact ⟨κ, inferInstance, inferInstance, f, J, lab, hf, hJ, hJM, T, hTne, hTlt, hT0⟩

end Descent

/-- **Lemma 4.** Applied to a maximizer `f₀` and a relevant index `i₀`, some maximizer `f`
(possibly on a larger set of variables) admits a partition into `m = 2^c` flats whose derivatives
are copies of `D_{i₀} f₀`, so they share its influence, its number of relevant variables, and its
number of equations. -/
theorem lemma4 {d : ℕ} {f₀ : (ι → ℤˣ) → ℤˣ} (hf₀ : DegLE (toReal f₀) d)
    (hN₀ : (relSet f₀).card = R d) {i₀ : ι} (hi₀ : i₀ ∈ relSet f₀) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : (κ → ℤˣ) → ℤˣ)
      (P : Partition f (eqCount (supp (deriv i₀ (toReal f₀))))
        (2 ^ eqCount (supp (deriv i₀ (toReal f₀))))),
      DegLE (toReal f) d ∧ (relSet f).card = R d ∧
      (∀ j, infl f (P.idx j) = infl f₀ i₀) ∧
      (∀ j, (rel (deriv (P.idx j) (toReal f))).card = (rel (deriv i₀ (toReal f₀))).card) := by
  classical
  set c := eqCount (supp (deriv i₀ (toReal f₀))) with hc
  set I₀ := infl f₀ i₀ with hI₀
  set r₀ := (rel (deriv i₀ (toReal f₀))).card with hr₀
  have hI : 0 < I₀ := (infl_pos_iff f₀ i₀).mpr hi₀
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  -- `P m`: some maximizer carries a good family of `m` flats
  let P : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → Finset (Fin (Fintype.card ι))),
    IsMax d f ∧ Good I₀ r₀ c f J lab ∧ J.card = m
  have hP1 : P 1 := by
    have h := good_base (comap e f₀) (e i₀)
    rw [infl_comap, card_rel_deriv_comap, eqCount_supp_deriv_comap] at h
    exact ⟨Fin (Fintype.card ι), inferInstance, inferInstance, comap e f₀, {e i₀}, _,
      ⟨hf₀.comap e, (card_relSet_comap e f₀).trans hN₀⟩, h, Finset.card_singleton _⟩
  have hPle : ∀ m, P m → m ≤ 2 ^ c := by
    rintro m ⟨κ, _, _, f, J, lab, -, hJ, rfl⟩
    exact hJ.card_le hI
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.findGreatest P (2 ^ c) := ⟨_, rfl⟩
  have hMmax : ∀ m, P m → m ≤ M := fun m hm => by
    rw [hM]
    exact Nat.le_findGreatest (hPle m hm) hm
  have hPM : P M := by
    rw [hM]
    exact Nat.findGreatest_spec (hPle 1 hP1) hP1
  have hmax : ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (g : (κ' → ℤˣ) → ℤˣ)
      (J' : Finset κ'), IsMax d g → ∀ lab' : κ' → Finset (Fin (Fintype.card ι)),
      Good I₀ r₀ c g J' lab' → J'.card ≤ M :=
    fun κ' _ _ g J' hg lab' hJ' =>
      hMmax _ ⟨κ', inferInstance, inferInstance, g, J', lab', hg, hJ', rfl⟩
  have hQ : ∀ s : ℕ, ¬ ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → Finset (Fin (Fintype.card ι))),
      IsMax d f ∧ Good I₀ r₀ c f J lab ∧ J.card = M ∧
      ∃ S : Finset κ, S.Nonempty ∧ S.card = s ∧ fourier (indF f J) S ≠ 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      rintro ⟨κ, _, _, f, J, lab, hf, hJ, hJM, S, hSne, rfl, hS⟩
      obtain ⟨κ', _, _, g, J', lab', hg, hJ', hJ'M, T, hTne, hTlt, hT⟩ :=
        descent hf hJ hI hJM hmax hSne hS
      exact ih T.card hTlt ⟨κ', _, _, g, J', lab', hg, hJ', hJ'M, T, hTne, rfl, hT⟩
  obtain ⟨κ, _, _, f, J, lab, hf, hJ, hJM⟩ := hPM
  have hJne : J.Nonempty := by
    rw [← Finset.card_pos, hJM]
    exact lt_of_lt_of_le Nat.one_pos (hMmax 1 hP1)
  have hcov : ∀ x, indF f J x = 1 := by
    refine hJ.one_of_fourier hI hJne fun S hS => ?_
    by_contra hS0
    exact hQ S.card ⟨κ, _, _, f, J, lab, hf, hJ, hJM, S, hS, rfl, hS0⟩
  have hJcard : J.card = 2 ^ c := by
    have h1 := hJ.fourier_empty hI
    have h2 : fourier (indF f J) ∅ = 1 := by
      rw [fourier]
      simp only [chi_empty, mul_one, hcov, Finset.sum_const, Finset.card_univ, card_cube,
        nsmul_eq_mul]
      push_cast
      field_simp
    rw [h2, one_mul] at h1
    exact_mod_cast h1.symm
  let eJ : J ≃ Fin (2 ^ c) := Finset.equivFinOfCardEq hJcard
  have hmemJ : ∀ j, (eJ.symm j).1 ∈ J := fun j => (eJ.symm j).2
  have hneJ : ∀ j, (supp (deriv (eJ.symm j).1 (toReal f))).Nonempty := fun j =>
    hJ.supp_nonempty hI (hmemJ j)
  refine ⟨κ, inferInstance, inferInstance, f,
    { idx := fun j => (eJ.symm j).1
      A := fun j => hull (supp (deriv (eJ.symm j).1 (toReal f)))
      flat := fun j => isFlat_hull (hneJ j)
      eq_hull := fun j => rfl
      idx_rel := fun j =>
        (infl_pos_iff f _).mp (lt_of_lt_of_eq hI (hJ.infl_eq _ (hmemJ j)).symm)
      idx_notMem_eqIdx := fun j => by
        rw [eqIdx_hull (hneJ j), mem_eqIdx]
        rintro ⟨β, hβ, hl⟩
        exact notMem_rel_deriv _ _ (mem_rel_of_linked (Ne.symm hβ) hl (hneJ j))
      pairwiseDisjoint := fun j l hjl => by
        rw [Finset.disjoint_left]
        intro x hxj hxl
        have hne : (eJ.symm j).1 ≠ (eJ.symm l).1 := fun h =>
          hjl (eJ.symm.injective (Subtype.ext h))
        have h2 : (2 : ℝ) ≤ indF f J x := by
          unfold indF
          calc (2 : ℝ) = ∑ k ∈ {(eJ.symm j).1, (eJ.symm l).1},
                if x ∈ hull (supp (deriv k (toReal f))) then (1 : ℝ) else 0 := by
                rw [Finset.sum_pair hne, if_pos hxj, if_pos hxl]
                norm_num
            _ ≤ _ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by
                  split_ifs <;> norm_num
                intro k hk
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact hmemJ j
                · rw [Finset.mem_singleton.mp hk]
                  exact hmemJ l
        linarith [hJ.le_one x]
      cover := fun x => by
        have h : (∑ k ∈ J, if x ∈ hull (supp (deriv k (toReal f))) then (1 : ℝ) else 0) ≠ 0 := by
          have h' := hcov x
          unfold indF at h'
          rw [h']
          exact one_ne_zero
        obtain ⟨k, hk, hxk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        refine ⟨eJ ⟨k, hk⟩, ?_⟩
        show x ∈ hull (supp (deriv (eJ.symm (eJ ⟨k, hk⟩)).1 (toReal f)))
        rw [Equiv.symm_apply_apply]
        by_contra hx
        exact hxk (if_neg hx)
      eqCount_eq := fun j => by
        rw [eqCount_hull (hneJ j)]
        exact hJ.eqCount_eq _ (hmemJ j) },
    hf.1, hf.2, fun j => hJ.infl_eq _ (hmemJ j), fun j => hJ.card_rel _ (hmemJ j)⟩

end MaximalRelevantVariables
end MRV_File_Lemma4

-- === FILE: Lemma5.lean ===
section MRV_File_Lemma5


/-!
# Lemma 5: the doubling identity on a flat

If a maximizer `f` of degree `d = k+1` restricts to a function of the same degree on a flat `F`
with `t` independent equations (`0 < t ≤ k`), then `R_d + 2 = 2^t (R_{d-t} + 2)`.
-/



namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Lemma5

/-! ### Lower bounds for the number of equations -/

private lemma eqCount_le_of_subset {S T : Finset (ι → ℤˣ)} (hS : S.Nonempty) (hST : S ⊆ T) :
    eqCount T ≤ eqCount S := by
  have h1 := card_hull_mul hS
  have h2 := card_hull_mul (hS.mono hST)
  have h3 : (hull S).card ≤ (hull T).card := card_le_card (hull_mono hS hST)
  have hpos : 0 < (hull S).card := card_pos.mpr (hS.mono (subset_hull S))
  have h4 : (hull S).card * 2 ^ eqCount T ≤ (hull S).card * 2 ^ eqCount S :=
    calc (hull S).card * 2 ^ eqCount T ≤ (hull T).card * 2 ^ eqCount T :=
          Nat.mul_le_mul_right _ h3
      _ = (hull S).card * 2 ^ eqCount S := by rw [h1, h2]
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (Nat.le_of_mul_le_mul_left h4 hpos)

private lemma one_le_eqCount {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) (h : hull S ≠ univ) :
    1 ≤ eqCount S := by
  by_contra h0
  have h1 := card_hull_mul hS
  rw [show eqCount S = 0 by omega, pow_zero, mul_one] at h1
  exact h (eq_univ_of_card _ (h1.trans card_cube.symm))

section Prod

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The points of the cube on `ι ⊕ κ` whose two parts lie in `A` and in `B`. -/
private def prodSet (A : Finset (ι → ℤˣ)) (B : Finset (κ → ℤˣ)) : Finset (ι ⊕ κ → ℤˣ) :=
  (A ×ˢ B).map (Equiv.sumArrowEquivProdArrow ι κ ℤˣ).symm.toEmbedding

private lemma mem_prodSet {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} {w : ι ⊕ κ → ℤˣ} :
    w ∈ prodSet A B ↔ (fun a => w (Sum.inl a)) ∈ A ∧ (fun b => w (Sum.inr b)) ∈ B := by
  rw [prodSet, mem_map_equiv, Equiv.symm_symm, mem_product]
  rfl

private lemma card_prodSet (A : Finset (ι → ℤˣ)) (B : Finset (κ → ℤˣ)) :
    (prodSet A B).card = A.card * B.card := by
  rw [prodSet, card_map, card_product]

private lemma prodSet_nonempty {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} (hA : A.Nonempty)
    (hB : B.Nonempty) : (prodSet A B).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  exact ⟨Sum.elim x y, mem_prodSet.mpr ⟨hx, hy⟩⟩

private lemma hull_prodSet_subset {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} (hA : A.Nonempty)
    (hB : B.Nonempty) : hull (prodSet A B) ⊆ prodSet (hull A) (hull B) := by
  intro z hz
  rw [mem_hull] at hz
  obtain ⟨x₀, hx₀⟩ := hA
  obtain ⟨y₀, hy₀⟩ := hB
  rw [mem_prodSet, mem_hull, mem_hull]
  constructor
  · intro a b hab x hx
    have hlink : Linked (prodSet A B) (Sum.inl a) (Sum.inl b) := fun w hw w' hw' =>
      hab _ (mem_prodSet.mp hw).1 _ (mem_prodSet.mp hw').1
    exact hz _ _ hlink (Sum.elim x y₀) (mem_prodSet.mpr ⟨hx, hy₀⟩)
  · intro a b hab y hy
    have hlink : Linked (prodSet A B) (Sum.inr a) (Sum.inr b) := fun w hw w' hw' =>
      hab _ (mem_prodSet.mp hw).2 _ (mem_prodSet.mp hw').2
    exact hz _ _ hlink (Sum.elim x₀ y) (mem_prodSet.mpr ⟨hx₀, hy⟩)

/-- The equations of the two factors stay independent in a product. -/
private lemma eqCount_prodSet {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} (hA : A.Nonempty)
    (hB : B.Nonempty) : eqCount A + eqCount B ≤ eqCount (prodSet A B) := by
  have h1 := card_hull_mul hA
  have h2 := card_hull_mul hB
  have h3 := card_hull_mul (prodSet_nonempty hA hB)
  rw [Fintype.card_sum, pow_add] at h3
  have h4 : (hull (prodSet A B)).card ≤ (hull A).card * (hull B).card :=
    (card_le_card (hull_prodSet_subset hA hB)).trans_eq (card_prodSet _ _)
  have hpos : 0 < (hull A).card * (hull B).card :=
    Nat.mul_pos (card_pos.mpr (hA.mono (subset_hull A))) (card_pos.mpr (hB.mono (subset_hull B)))
  have h5 : (hull A).card * (hull B).card * 2 ^ (eqCount A + eqCount B) ≤
      (hull A).card * (hull B).card * 2 ^ eqCount (prodSet A B) :=
    calc (hull A).card * (hull B).card * 2 ^ (eqCount A + eqCount B)
        = ((hull A).card * 2 ^ eqCount A) * ((hull B).card * 2 ^ eqCount B) := by ring
      _ = (hull (prodSet A B)).card * 2 ^ eqCount (prodSet A B) := by rw [h1, h2, h3]
      _ ≤ (hull A).card * (hull B).card * 2 ^ eqCount (prodSet A B) :=
          Nat.mul_le_mul_right _ h4
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (Nat.le_of_mul_le_mul_left h5 hpos)

end Prod

/-! ### The functions `G_e` -/

/-- The points of the cube on two indices whose two signs are equal. -/
private def pairEq : Finset (Fin 2 → ℤˣ) := univ.filter fun v => v 0 = v 1

private lemma pairEq_nonempty : pairEq.Nonempty := ⟨fun _ => 1, by simp [pairEq]⟩

private lemma one_le_eqCount_pairEq : 1 ≤ eqCount pairEq := by
  refine one_le_eqCount pairEq_nonempty fun h => ?_
  have hlink : Linked pairEq 0 1 := by
    intro x hx y hy
    simp only [pairEq, mem_filter, mem_univ, true_and] at hx hy
    rw [hx, hy, Int.units_mul_self, Int.units_mul_self]
  have hz : (fun j : Fin 2 => if j = 0 then (1 : ℤˣ) else -1) ∈ hull pairEq := by
    rw [h]
    exact mem_univ _
  have h1 := mem_hull.mp hz 0 1 hlink (fun _ => 1) (by simp [pairEq])
  simp at h1

section Switch

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma switch_update_xl (G : (κ → ℤˣ) → ℤˣ) (w : SwitchIdx κ → ℤˣ) (i : κ) (v : ℤˣ) :
    switch G (Function.update w (Sum.inl (Sum.inl i)) v) =
      if w (Sum.inr 0) = w (Sum.inr 1) then
        w (Sum.inr 0) * G (Function.update (fun a => w (Sum.inl (Sum.inl a))) i v)
      else w (Sum.inr 0) * G (fun a => w (Sum.inl (Sum.inr a))) := by
  have h0 : Function.update w (Sum.inl (Sum.inl i)) v (Sum.inr 0) = w (Sum.inr 0) :=
    Function.update_of_ne Sum.inr_ne_inl _ _
  have h1 : Function.update w (Sum.inl (Sum.inl i)) v (Sum.inr 1) = w (Sum.inr 1) :=
    Function.update_of_ne Sum.inr_ne_inl _ _
  have hx : (fun a => Function.update w (Sum.inl (Sum.inl i)) v (Sum.inl (Sum.inl a))) =
      Function.update (fun a => w (Sum.inl (Sum.inl a))) i v := by
    funext a
    by_cases ha : a = i
    · subst ha
      simp
    · rw [Function.update_of_ne ha, Function.update_of_ne (by simpa using ha)]
  have hy : (fun a => Function.update w (Sum.inl (Sum.inl i)) v (Sum.inl (Sum.inr a))) =
      fun a => w (Sum.inl (Sum.inr a)) := by
    funext a
    exact Function.update_of_ne (by simp) _ _
  unfold switch
  rw [h0, h1, hx, hy]

private lemma supp_deriv_switch_subset (G : (κ → ℤˣ) → ℤˣ) (i : κ) :
    supp (deriv (Sum.inl (Sum.inl i)) (toReal (switch G))) ⊆
      prodSet (prodSet (supp (deriv i (toReal G))) univ) pairEq := by
  intro w hw
  rw [mem_supp, deriv_toReal, switch_update_xl, switch_update_xl] at hw
  rw [mem_prodSet, mem_prodSet, mem_supp, deriv_toReal]
  split_ifs at hw with hst
  · rw [sgn_mul, sgn_mul] at hw
    refine ⟨⟨fun h => hw ?_, mem_univ _⟩, by simp [pairEq, hst]⟩
    linear_combination sgn (w (Sum.inr 0)) * h
  · rw [sub_self, zero_div] at hw
    exact absurd rfl hw

end Switch

/-- The functions `G_e` obtained from `G_1(x) = x_1` by the doubling construction: degree `e`,
at least `3·2^{e-1} - 2` relevant variables, and a relevant index whose derivative is supported
on a set with at least `e - 1` independent equations. -/
private lemma exists_tree (e : ℕ) (he : 1 ≤ e) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (G : (κ → ℤˣ) → ℤˣ) (i : κ),
      DegLE (toReal G) e ∧ 3 * 2 ^ (e - 1) ≤ (relSet G).card + 2 ∧ i ∈ relSet G ∧
      e - 1 ≤ eqCount (supp (deriv i (toReal G))) := by
  induction e, he using Nat.le_induction with
  | base =>
    have hrel : () ∈ relSet (fun w : Unit → ℤˣ => w ()) := by
      refine mem_relSet.mpr ⟨fun _ => 1, ?_⟩
      simp only [Function.update_self]
      exact neg_units_ne_self 1
    refine ⟨Unit, inferInstance, inferInstance, fun w => w (), (), ?_, ?_, hrel, by simp⟩
    · have h := degLE_chi ({()} : Finset Unit)
      rw [card_singleton] at h
      exact h.congr fun x => by simp [toReal, chi_singleton]
    · have := card_pos.mpr ⟨_, hrel⟩
      rw [show (1 : ℕ) - 1 = 0 from rfl, pow_zero]
      omega
  | succ e he ih =>
    obtain ⟨κ, _, _, G, i, hG, hcard, hi, hc⟩ := ih
    obtain ⟨x, hx⟩ := mem_relSet.mp hi
    have hrel : Sum.inl (Sum.inl i) ∈ relSet (switch G) :=
      mem_relSet.mpr (isRel_switch_xl (mem_relSet.mp hi))
    refine ⟨SwitchIdx κ, inferInstance, inferInstance, switch G, Sum.inl (Sum.inl i),
      degLE_switch hG, ?_, hrel, ?_⟩
    · have h := card_relSet_switch G hx
      have hp : 2 ^ (e + 1 - 1) = 2 * 2 ^ (e - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      omega
    · have hne : (supp (deriv (Sum.inl (Sum.inl i)) (toReal (switch G)))).Nonempty := by
        obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv _ _).mp (mem_relSet.mp hrel)
        exact ⟨w, mem_supp.mpr hw⟩
      have hneG : (supp (deriv i (toReal G))).Nonempty := by
        obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv G i).mp (mem_relSet.mp hi)
        exact ⟨w, mem_supp.mpr hw⟩
      have hU : (univ : Finset (κ → ℤˣ)).Nonempty := univ_nonempty
      have h1 := eqCount_le_of_subset hne (supp_deriv_switch_subset G i)
      have h2 := eqCount_prodSet (prodSet_nonempty hneG hU) pairEq_nonempty
      have h3 := eqCount_prodSet hneG hU
      have h4 := one_le_eqCount_pairEq
      omega

/-! ### Replacing the parameter function of `f 1_F` by `G_e` -/

section NewFun

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The sign `∏ x_b` over the indices which are not chosen; on `F` its value is `u_F`. -/
private noncomputable def flatSign (F : Finset (ι → ℤˣ)) (x : ι → ℤˣ) : ℤˣ :=
  ∏ b ∈ univ.filter (fun b => rep F b ≠ b), x b

private lemma sgn_flatSign {F : Finset (ι → ℤˣ)} {x : ι → ℤˣ} (hx : x ∈ F) :
    sgn (flatSign F x) = uFlat F x := by
  rw [uFlat_of_mem hx, flatSign]
  simp only [sgn, Units.coe_prod, Int.cast_prod]

/-- The function `f 1_F`. -/
private noncomputable def restr (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ)) (x : ι → ℤˣ) : ℝ :=
  if x ∈ F then toReal f x else 0

/-- The function `f (1 - 1_F) + u_F G`, with `G` on new variables. -/
private noncomputable def newFun (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ))
    (G : (κ → ℤˣ) → ℤˣ) (w : ι ⊕ κ → ℤˣ) : ℤˣ :=
  if (fun a => w (Sum.inl a)) ∈ F then
    flatSign F (fun a => w (Sum.inl a)) * G (fun b => w (Sum.inr b))
  else f (fun a => w (Sum.inl a))

private lemma newFun_elim (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ)) (G : (κ → ℤˣ) → ℤˣ)
    (x : ι → ℤˣ) (y : κ → ℤˣ) :
    newFun f F G (Sum.elim x y) = if x ∈ F then flatSign F x * G y else f x := rfl

private lemma toReal_newFun {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    (G : (κ → ℤˣ) → ℤˣ) (w : ι ⊕ κ → ℤˣ) :
    toReal (newFun f F G) w =
      (toReal f (fun a => w (Sum.inl a)) - restr f F (fun a => w (Sum.inl a))) +
        uFlat F (fun a => w (Sum.inl a)) * toReal G (fun b => w (Sum.inr b)) := by
  by_cases hx : (fun a => w (Sum.inl a)) ∈ F
  · simp only [toReal, newFun, restr, if_pos hx, sgn_mul, sgn_flatSign hx]
    ring
  · simp only [toReal, newFun, restr, if_neg hx, uFlat_of_notMem hF hx]
    ring

private lemma degLE_newFun {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    {G : (κ → ℤˣ) → ℤˣ} {d e : ℕ} (hf : DegLE (toReal f) d) (hdeg : DegLE (restr f F) d)
    (hG : DegLE (toReal G) e) (hd : eqCount F + e ≤ d) : DegLE (toReal (newFun f F G)) d := by
  have h1 : DegLE (fun x => toReal f x - restr f F x) d :=
    (hf.add (hdeg.const_mul (-1))).congr fun x => by ring
  have h2 := (h1.comp_embedding (Function.Embedding.inl : ι ↪ ι ⊕ κ)).add
    ((((degLE_uFlat F).comp_embedding (Function.Embedding.inl : ι ↪ ι ⊕ κ)).mul
      (hG.comp_embedding (Function.Embedding.inr : κ ↪ ι ⊕ κ))).mono hd)
  exact h2.congr fun w => (toReal_newFun hF G w).symm

private lemma rel_newFun_inr {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    {G : (κ → ℤˣ) → ℤˣ} {b : κ} (hb : b ∈ relSet G) : Sum.inr b ∈ relSet (newFun f F G) := by
  obtain ⟨y, hy⟩ := mem_relSet.mp hb
  obtain ⟨x₀, hx₀⟩ := hF.1
  refine mem_relSet.mpr ⟨Sum.elim x₀ y, ?_⟩
  rw [Sum.elim_inr, Sum.update_elim_inr, newFun_elim, newFun_elim, if_pos hx₀,
    if_pos hx₀]
  exact fun h => hy (mul_left_cancel h)

private lemma rel_newFun_of_mem_eqIdx {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    {G : (κ → ℤˣ) → ℤˣ} {y₁ y₂ : κ → ℤˣ} (hG : G y₁ ≠ G y₂) {j : ι} (hj : j ∈ eqIdx F) :
    Sum.inl j ∈ relSet (newFun f F G) := by
  obtain ⟨b, hbj, hlink⟩ := mem_eqIdx.mp hj
  obtain ⟨x₀, hx₀⟩ := hF.1
  have hflip : Function.update x₀ j (-x₀ j) ∉ F := by
    intro h
    have h1 := hlink _ h x₀ hx₀
    rw [Function.update_self, Function.update_of_ne hbj, neg_mul] at h1
    exact neg_units_ne_self _ h1
  obtain ⟨y, hy⟩ : ∃ y, flatSign F x₀ * G y ≠ f (Function.update x₀ j (-x₀ j)) := by
    by_contra h
    push Not at h
    exact hG (mul_left_cancel ((h y₁).trans (h y₂).symm))
  refine mem_relSet.mpr ⟨Sum.elim x₀ y, ?_⟩
  rw [Sum.elim_inl, Sum.update_elim_inl, newFun_elim, newFun_elim, if_neg hflip,
    if_pos hx₀]
  exact fun h => hy h.symm

private lemma rel_newFun_of_notMem {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    (G : (κ → ℤˣ) → ℤˣ) {j : ι} (hjF : j ∉ eqIdx F) (hjf : j ∈ relSet f)
    (hju : j ∉ rel (param F (restr f F))) : Sum.inl j ∈ relSet (newFun f F G) := by
  obtain ⟨x, hx⟩ := mem_relSet.mp hjf
  have hmem : ∀ z, flip j z ∈ F ↔ z ∈ F := fun z => by
    have h := flip_mem_hull_iff hF.1 hjF (x := z)
    rwa [hF.2] at h
  have hφ0 : ∀ z, z ∉ F → restr f F z = 0 := fun z hz => if_neg hz
  have hxF : x ∉ F := by
    intro hxF
    have hfx : flip j x ∈ F := (hmem x).mpr hxF
    have h1 : uFlat F (flip j x) = uFlat F x := dependsOn_uFlat F _ _ fun a ha => by
      have haj : a ≠ j := fun h => hjF (h ▸ ha)
      exact Function.update_of_ne haj _ _
    have h2 : param F (restr f F) (flip j x) = param F (restr f F) x :=
      dependsOn_rel _ _ _ fun a ha => by
        have haj : a ≠ j := fun h => hju (h ▸ ha)
        exact Function.update_of_ne haj _ _
    have h3 := eq_uFlat_mul_param hF hφ0 (flip j x)
    rw [h1, h2, ← eq_uFlat_mul_param hF hφ0 x] at h3
    simp only [restr, toReal, hfx, hxF, ite_true] at h3
    exact hx (sgn_injective h3)
  have hfx : Function.update x j (-x j) ∉ F := (hmem x).not.mpr hxF
  obtain ⟨y⟩ : Nonempty (κ → ℤˣ) := ⟨fun _ => 1⟩
  refine mem_relSet.mpr ⟨Sum.elim x y, ?_⟩
  rw [Sum.elim_inl, Sum.update_elim_inl, newFun_elim, newFun_elim, if_neg hfx,
    if_neg hxF]
  exact hx

private lemma deriv_newFun_elim (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ)) (G : (κ → ℤˣ) → ℤˣ)
    (b : κ) (x : ι → ℤˣ) (y : κ → ℤˣ) :
    deriv (Sum.inr b) (toReal (newFun f F G)) (Sum.elim x y) =
      if x ∈ F then sgn (flatSign F x) * deriv b (toReal G) y else 0 := by
  rw [deriv_toReal, deriv_toReal, Sum.update_elim_inr, Sum.update_elim_inr, newFun_elim,
    newFun_elim]
  split_ifs
  · rw [sgn_mul, sgn_mul]
    ring
  · ring

private lemma supp_deriv_newFun_subset (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ))
    (G : (κ → ℤˣ) → ℤˣ) (b : κ) :
    supp (deriv (Sum.inr b) (toReal (newFun f F G))) ⊆ prodSet F (supp (deriv b (toReal G))) := by
  intro w hw
  have hw' : Sum.elim (fun a => w (Sum.inl a)) (fun c => w (Sum.inr c)) = w :=
    Sum.elim_comp_inl_inr w
  rw [mem_supp, ← hw', deriv_newFun_elim] at hw
  rw [mem_prodSet, mem_supp]
  by_cases hx : (fun a => w (Sum.inl a)) ∈ F
  · rw [if_pos hx] at hw
    exact ⟨hx, right_ne_zero_of_mul hw⟩
  · rw [if_neg hx] at hw
    exact absurd rfl hw

end NewFun

/-! ### The partition of Lemma 4 and the count of relevant variables -/

/-- On each set of the partition the derivative is a nonzero multiple of `u_{A_j}`: it depends
only on the indices of the equations and does not vanish on the set. -/
private lemma partition_deriv {k c m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {f : (α → ℤˣ) → ℤˣ} (hf : DegLE (toReal f) (k + 1)) (P : Partition f c m) (hkc : k ≤ c)
    (j : Fin m) :
    DependsOn (deriv (P.idx j) (toReal f)) (eqIdx (P.A j)) ∧
      ∀ x ∈ P.A j, deriv (P.idx j) (toReal f) x ≠ 0 := by
  have hA := P.flat j
  have hD0 : ∀ x, x ∉ P.A j → deriv (P.idx j) (toReal f) x = 0 := by
    intro x hx
    by_contra h
    apply hx
    rw [P.eq_hull j]
    exact subset_hull _ (mem_supp.mpr h)
  have hdeg : DegLE (deriv (P.idx j) (toReal f)) (eqCount (P.A j) + 0) := by
    rw [P.eqCount_eq j, add_zero]
    exact (hf.deriv (P.idx j)).mono (by omega)
  have h0 := (degLE_iff_param hA hD0 0).mp hdeg
  have hconst : ∀ x, param (P.A j) (deriv (P.idx j) (toReal f)) x =
      fourier (param (P.A j) (deriv (P.idx j) (toReal f))) ∅ := fun x => by
    rw [fourier_expansion (param (P.A j) (deriv (P.idx j) (toReal f))) x,
      sum_eq_single ∅ (fun S _ hS => by
        rw [h0 S (card_pos.mpr (nonempty_iff_ne_empty.mpr hS)), zero_mul]) (by simp),
      chi_empty, mul_one]
  have hDeq : ∀ x, deriv (P.idx j) (toReal f) x =
      uFlat (P.A j) x * fourier (param (P.A j) (deriv (P.idx j) (toReal f))) ∅ := fun x => by
    rw [eq_uFlat_mul_param hA hD0 x, hconst x]
  refine ⟨fun x y hxy => by rw [hDeq x, hDeq y, dependsOn_uFlat (P.A j) x y hxy],
    fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
  rw [hDeq] at hy
  rw [hDeq]
  have hu : uFlat (P.A j) x ≠ 0 := by
    intro h
    have h2 := uFlat_sq hA x
    rw [if_pos hx, h] at h2
    norm_num at h2
  exact mul_ne_zero hu (right_ne_zero_of_mul hy)

/-- The relevant variables of `f` are the indices `i_j` and the indices of the equations. -/
private lemma card_relSet_le_of_partition {k c m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {f : (α → ℤˣ) → ℤˣ} (hf : DegLE (toReal f) (k + 1)) (P : Partition f c m) (hkc : k ≤ c) :
    (relSet f).card ≤ m + 2 * (m - 1) := by
  have hsub : relSet f ⊆ univ.image P.idx ∪ P.Z := by
    intro v hv
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨hvi, hvZ⟩ := hcon
    obtain ⟨x, hx⟩ := mem_relSet.mp hv
    obtain ⟨j, hxj⟩ := P.cover x
    have hvj : v ∉ eqIdx (P.A j) := fun h => hvZ (mem_biUnion.mpr ⟨j, mem_univ j, h⟩)
    have hne : P.idx j ≠ v := fun h => hvi (mem_image.mpr ⟨j, mem_univ j, h⟩)
    obtain ⟨hdep, hnz⟩ := partition_deriv hf P hkc j
    have hflip : flip v x ∈ P.A j := by
      have h := flip_mem_hull_iff (P.flat j).1 hvj (x := x)
      rw [(P.flat j).2] at h
      exact h.mpr hxj
    have hD : deriv (P.idx j) (toReal f) (flip v x) = deriv (P.idx j) (toReal f) x :=
      hdep _ _ fun a ha => by
        have hav : a ≠ v := fun h => hvj (h ▸ ha)
        exact Function.update_of_ne hav _ _
    have h1 := toReal_eq_mul_deriv f (P.idx j) x (hnz x hxj)
    have h2 := toReal_eq_mul_deriv f (P.idx j) (flip v x) (hnz _ hflip)
    have h3 : flip v x (P.idx j) = x (P.idx j) := Function.update_of_ne hne _ _
    rw [hD, h3, ← h1] at h2
    exact hx (sgn_injective h2)
  calc (relSet f).card ≤ (univ.image P.idx ∪ P.Z).card := card_le_card hsub
    _ ≤ (univ.image P.idx).card + P.Z.card := card_union_le _ _
    _ ≤ m + 2 * (m - 1) := by
      have h1 : (univ.image P.idx).card ≤ m := card_image_le.trans (by simp)
      have h2 := P.card_Z_le
      omega

/-- A maximizer with a relevant index whose derivative is supported on a set with at least `k`
independent equations forces `R_{k+1} + 2 ≤ 3 · 2^k`. -/
private lemma upper_of_witness {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (g : (α → ℤˣ) → ℤˣ) (hg : DegLE (toReal g) (k + 1)) (hN : (relSet g).card = R (k + 1))
    {i₀ : α} (hi₀ : i₀ ∈ relSet g) (hc : k ≤ eqCount (supp (deriv i₀ (toReal g)))) :
    R (k + 1) + 2 ≤ 3 * 2 ^ k := by
  have hck : eqCount (supp (deriv i₀ (toReal g))) = k :=
    le_antisymm (eqCount_supp_deriv_le g hg hi₀) hc
  obtain ⟨κ, _, _, f, P, hf, hNf, -, -⟩ := lemma4 hg hN hi₀
  have h := card_relSet_le_of_partition hf P hc
  rw [hNf, hck] at h
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

end Lemma5

/-- **Lemma 5.** The doubling identity for a maximizer restricted to a flat. The hypothesis
`hform` is the inductive formula `R_j + 2 = 3·2^{j-1}` for `1 ≤ j ≤ k = d - 1`. -/
theorem lemma5 {k : ℕ} (hform : ∀ j, 1 ≤ j → j ≤ k → R j + 2 = 3 * 2 ^ (j - 1))
    (f : (ι → ℤˣ) → ℤˣ)
    (hf : DegLE (toReal f) (k + 1)) (hN : (relSet f).card = R (k + 1))
    {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    (ht0 : 0 < eqCount F) (htk : eqCount F ≤ k)
    (hdeg : DegLE (fun x => if x ∈ F then toReal f x else 0) (k + 1)) :
    R (k + 1) + 2 = 2 ^ eqCount F * (R (k + 1 - eqCount F) + 2) := by
  have hk1 : 1 ≤ k := le_trans ht0 htk
  have he1 : 1 ≤ k + 1 - eqCount F := by omega
  have hRe := hform (k + 1 - eqCount F) he1 (by omega)
  obtain ⟨κ, _, _, G, i, hG, hGcard, hi, hGc⟩ := Lemma5.exists_tree (k + 1 - eqCount F) he1
  have hdeg' : DegLE (Lemma5.restr f F) (k + 1) := hdeg
  have hφ0 : ∀ x, x ∉ F → Lemma5.restr f F x = 0 := fun x hx => if_neg hx
  have hu : DegLE (param F (Lemma5.restr f F)) (k + 1 - eqCount F) :=
    (degLE_iff_param hF hφ0 _).mp (hdeg'.mono (by omega))
  have hgu : ∀ x, toReal (fun z => f (lift F z) * Lemma5.flatSign F (lift F z)) x =
      param F (Lemma5.restr f F) x := fun x => by
    simp only [toReal, param, Lemma5.restr, if_pos (lift_mem hF x), sgn_mul,
      Lemma5.sgn_flatSign (lift_mem hF x)]
  have hcardu : (rel (param F (Lemma5.restr f F))).card ≤ R (k + 1 - eqCount F) := by
    have h1 := card_relSet_le_R _ (hu.congr fun x => (hgu x).symm)
    rwa [← rel_toReal, funext hgu] at h1
  obtain ⟨y, hy⟩ := mem_relSet.mp hi
  have hdegN : DegLE (toReal (Lemma5.newFun f F G)) (k + 1) :=
    Lemma5.degLE_newFun hF hf hdeg' hG (by omega)
  have hsub : ((relSet f) \ rel (param F (Lemma5.restr f F))).disjSum (relSet G) ⊆
      relSet (Lemma5.newFun f F G) := by
    intro v hv
    rcases v with j | b
    · rw [inl_mem_disjSum, mem_sdiff] at hv
      by_cases hjF : j ∈ eqIdx F
      · exact Lemma5.rel_newFun_of_mem_eqIdx hF hy hjF
      · exact Lemma5.rel_newFun_of_notMem hF G hjF hv.1 hv.2
    · rw [inr_mem_disjSum] at hv
      exact Lemma5.rel_newFun_inr hF hv
  have hNN : (relSet (Lemma5.newFun f F G)).card = R (k + 1) := by
    refine le_antisymm (card_relSet_le_R _ hdegN) ?_
    have h1 := card_le_card hsub
    rw [card_disjSum] at h1
    have h2 := le_card_sdiff (rel (param F (Lemma5.restr f F))) (relSet f)
    omega
  have hi₀ : Sum.inr i ∈ relSet (Lemma5.newFun f F G) := Lemma5.rel_newFun_inr hF hi
  have hc : k ≤ eqCount (supp (deriv (Sum.inr i) (toReal (Lemma5.newFun f F G)))) := by
    have hne : (supp (deriv (Sum.inr i) (toReal (Lemma5.newFun f F G)))).Nonempty := by
      obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv _ _).mp (mem_relSet.mp hi₀)
      exact ⟨w, mem_supp.mpr hw⟩
    have hneG : (supp (deriv i (toReal G))).Nonempty := by
      obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv G i).mp (mem_relSet.mp hi)
      exact ⟨w, mem_supp.mpr hw⟩
    have h1 := Lemma5.eqCount_le_of_subset hne (Lemma5.supp_deriv_newFun_subset f F G i)
    have h2 := Lemma5.eqCount_prodSet hF.1 hneG
    omega
  have hup := Lemma5.upper_of_witness _ hdegN hNN hi₀ hc
  have hlow := R_succ_ge hk1
  have hRk := hform k hk1 le_rfl
  have hp : 2 ^ eqCount F * 2 ^ (k + 1 - eqCount F - 1) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hpk : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hRe]
  calc R (k + 1) + 2 = 3 * 2 ^ k := by omega
    _ = 2 ^ eqCount F * (3 * 2 ^ (k + 1 - eqCount F - 1)) := by rw [← hp]; ring

end MaximalRelevantVariables
end MRV_File_Lemma5

-- === FILE: OddLinear.lean ===
section MRV_File_OddLinear


/-!
# Odd linear forms (Lemma 6 of the companion paper)

A ternary odd function of degree at most one is an odd linear form `P = ∑_j c_j x_j`. Each non-zero
coefficient has absolute value at least `1/2`, and the absolute values sum to at most one.
-/



namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace OddLinear

lemma eq_sum_fourier_singleton_mul_sgn {P : (ι → ℤˣ) → ℝ} (hdeg : DegLE P 1)
    (hodd : fourier P ∅ = 0) (x : ι → ℤˣ) : P x = ∑ j, fourier P {j} * sgn (x j) := by
  have hsub : univ.map ⟨singleton, singleton_injective⟩ ⊆ (univ : Finset (Finset ι)) :=
    subset_univ _
  rw [fourier_expansion P x, ← sum_subset hsub, sum_map]
  · simp [chi_singleton]
  · intro S _ hS
    rcases Nat.lt_or_ge 1 S.card with h | h
    · rw [hdeg S h, zero_mul]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
      · rw [card_eq_zero.mp h, hodd, zero_mul]
      · obtain ⟨a, rfl⟩ := card_eq_one.mp h
        exact absurd (mem_map_of_mem _ (mem_univ a)) hS

end OddLinear

open OddLinear

/-- **Lemma 6 of [1].** For a ternary odd form `P` of degree at most one, every non-zero
coefficient has absolute value at least `1/2`, and the absolute values sum to at most one. -/
theorem odd_linear_coeffs {P : (ι → ℤˣ) → ℝ} (hP : IsTernary P) (hdeg : DegLE P 1)
    (hodd : fourier P ∅ = 0) :
    (∀ j : ι, fourier P {j} ≠ 0 → 1 / 2 ≤ |fourier P {j}|) ∧
    (∑ j : ι, |fourier P {j}|) ≤ 1 := by
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := fourier_int hP.isIntValued hdeg {j}
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hj (by simpa using hz)
    have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hz0
    rw [← hz, abs_mul, pow_one, abs_two] at h1
    linarith
  · set x : ι → ℤˣ := fun j => if 0 ≤ fourier P {j} then 1 else -1
    have hx : P x = ∑ j, |fourier P {j}| := by
      rw [eq_sum_fourier_singleton_mul_sgn hdeg hodd x]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : 0 ≤ fourier P {j}
      · simp [x, h, abs_of_nonneg h]
      · simp [x, h, abs_of_neg (not_le.mp h)]
    rw [← hx]
    rcases hP x with h | h | h <;> rw [h] <;> norm_num

end MaximalRelevantVariables
end MRV_File_OddLinear

-- === FILE: Section4.lean ===
section MRV_File_Section4


/-!
# Section 4: parameters of the optimal configuration

The basic numeric inequalities `(10)` satisfied by the optimal configuration:
`2 ≤ s`, `3/2 ≤ r ≤ 2^s`, `h ≤ 2 s r`, and `N r ≤ (k+1) 2^k`.

On `A` we write `D_i f = u_A P`. Since `u_A² = 1_A` and `P` depends only on the chosen
variables, `𝔼 (D_i f)² = 2^{-c} 𝔼 P²`, so `r = 2^k Inf_i(f) = 2^s 𝔼 P²`. The function `P` is
ternary of degree at most `s` and has the parity of `s`. The case `P² = 1` is excluded by
Lemma 5 (for `c > 0`) and by `R(f) ≤ 1 + R_k` (for `c = 0`), which gives `s ≥ 1`. The integer
energy gap gives `r = 1` or `r ≥ 3/2`, and `r = 1` would give an equation `x_a = ± x_b` on the
support of `P`, impossible since `A` is the hull of `{D_i f ≠ 0}`. For `s = 1` the odd linear
form `P` has one coefficient (`P² = 1`) or coefficients `± 1/2` (`r ≤ 1`), so `s ≥ 2`.
-/



namespace MaximalRelevantVariables

open Finset

section Aux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma flip_apply_self' (i : ι) (x : ι → ℤˣ) : flip i x i = -x i := by
  simp [flip]

private lemma flip_apply_of_ne' {i j : ι} (h : j ≠ i) (x : ι → ℤˣ) : flip i x j = x j :=
  Function.update_of_ne h _ _

private lemma chi_neg (S : Finset ι) (x : ι → ℤˣ) :
    chi S (fun j => -x j) = (-1) ^ S.card * chi S x := by
  simp only [chi, sgn_neg]
  exact Finset.prod_neg _

/-- A function whose nonzero Fourier masks all have the parity of `m` satisfies
`φ(-x) = (-1)^m φ(x)`. -/
private lemma eq_neg_one_pow_mul_of_parity {φ : (ι → ℤˣ) → ℝ} {m : ℕ}
    (h : ∀ S, fourier φ S ≠ 0 → S.card % 2 = m % 2) (x : ι → ℤˣ) :
    φ (fun j => -x j) = (-1) ^ m * φ x := by
  rw [fourier_expansion φ (fun j => -x j), fourier_expansion φ x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : fourier φ S = 0
  · simp [hS]
  · rw [chi_neg, neg_one_pow_eq_pow_mod_two (R := ℝ) S.card, h S hS,
      ← neg_one_pow_eq_pow_mod_two]
    ring

/-- `u_A² = ∏ (1 + x_b σ_b x_{rep b}) / 2`. -/
private lemma uFlat_sq_eq_prod (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) :
    uFlat A x ^ 2 = ∏ b ∈ univ.filter (fun b => rep A b ≠ b),
      (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 := by
  rw [uFlat, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  linear_combination (1 / 4 : ℝ) * sgn_sq (x b) +
    (1 / 4 : ℝ) * sgn_sq (relSign A b * x (rep A b))

/-- For a function vanishing off a flat `A`, `∑ φ² = 2^{-c} ∑ P²`, where `P` is its parameter
function and `c` the number of independent equations of `A`. -/
private lemma sum_sq_eq_of_flat {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {φ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x, x ∉ A → φ x = 0) :
    ∑ x, φ x ^ 2 = (1 / 2) ^ eqCount A * ∑ x, param A φ x ^ 2 := by
  have key := sum_prod_mul_of_flip A (N := univ.filter fun b => rep A b ≠ b)
    (fun b hb => (mem_filter.mp hb).2) (g := fun x => param A φ x ^ 2) fun b hb x => by
      have hb' : b ∉ reps A := fun h => (mem_filter.mp hb).2 (mem_reps.mp h)
      have h : param A φ (flip b x) = param A φ x := dependsOn_param A φ _ _ fun j hj =>
        flip_apply_of_ne' (fun hjb : j = b => hb' (hjb ▸ hj)) x
      show param A φ (flip b x) ^ 2 = param A φ x ^ 2
      rw [h]
  rw [← eqCount_eq_card_compl_reps] at key
  rw [← key]
  refine sum_congr rfl fun x _ => ?_
  show φ x ^ 2 = _ * param A φ x ^ 2
  rw [← uFlat_sq_eq_prod A x, ← mul_pow, ← eq_uFlat_mul_param hA hφ x]

end Aux

namespace Config

variable {k : ℕ}

section Params

variable (cfg : Config k)

private lemma deriv1_eq_zero_of_notMem {x : Fin cfg.n → ℤˣ} (hx : x ∉ cfg.Aset) :
    cfg.deriv1 x = 0 := by
  by_contra h
  exact hx (cfg.derivSupp_subset_Aset (mem_supp.mpr h))

private lemma eqCount_Aset : eqCount cfg.Aset = cfg.cval :=
  eqCount_hull cfg.derivSupp_nonempty

private lemma degLE_deriv1 : DegLE cfg.deriv1 k := by
  have h := cfg.deg.deriv cfg.i
  rw [Nat.add_sub_cancel] at h
  exact h

private lemma deriv1_eq_uFlat_mul (x : Fin cfg.n → ℤˣ) :
    cfg.deriv1 x = uFlat cfg.Aset x * cfg.Pfun x :=
  eq_uFlat_mul_param cfg.isFlat_Aset (fun _ hx => cfg.deriv1_eq_zero_of_notMem hx) x

private lemma degLE_Pfun : DegLE cfg.Pfun cfg.sval := by
  refine (degLE_iff_param cfg.isFlat_Aset (fun _ hx => cfg.deriv1_eq_zero_of_notMem hx)
    cfg.sval).mp ?_
  rw [cfg.eqCount_Aset, cfg.cval_add_sval]
  exact cfg.degLE_deriv1

private lemma deriv1_cases (x : Fin cfg.n → ℤˣ) :
    cfg.deriv1 x = 0 ∨ cfg.deriv1 x = 1 ∨ cfg.deriv1 x = -1 :=
  deriv_toReal_cases cfg.f cfg.i x

private lemma uFlat_lift_sq (x : Fin cfg.n → ℤˣ) :
    uFlat cfg.Aset (lift cfg.Aset x) ^ 2 = 1 := by
  have h := uFlat_sq cfg.isFlat_Aset (lift cfg.Aset x)
  rw [if_pos (lift_mem cfg.isFlat_Aset x)] at h
  exact h

private lemma isTernary_Pfun : IsTernary cfg.Pfun := by
  intro x
  show cfg.deriv1 (lift cfg.Aset x) * uFlat cfg.Aset (lift cfg.Aset x) = 0 ∨
    cfg.deriv1 (lift cfg.Aset x) * uFlat cfg.Aset (lift cfg.Aset x) = 1 ∨
    cfg.deriv1 (lift cfg.Aset x) * uFlat cfg.Aset (lift cfg.Aset x) = -1
  rcases eq_one_or_eq_neg_one_of_sq_eq_one (cfg.uFlat_lift_sq x) with h | h <;>
    rcases cfg.deriv1_cases (lift cfg.Aset x) with h' | h' | h' <;>
    simp [h, h']

/-- `𝔼 (D_i f)² = 2^{-c} 𝔼 P²`. -/
private lemma sum_sq_deriv1 :
    ∑ x, cfg.deriv1 x ^ 2 = (1 / 2) ^ cfg.cval * ∑ x, cfg.Pfun x ^ 2 := by
  rw [← cfg.eqCount_Aset]
  exact sum_sq_eq_of_flat cfg.isFlat_Aset fun _ hx => cfg.deriv1_eq_zero_of_notMem hx

/-- `r = 2^s 𝔼 P²`. -/
private lemma rval_mul :
    cfg.rval * 2 ^ Fintype.card (Fin cfg.n) = 2 ^ cfg.sval * ∑ x, cfg.Pfun x ^ 2 := by
  have h1 : infl cfg.f cfg.i = (∑ x, cfg.deriv1 x ^ 2) / 2 ^ Fintype.card (Fin cfg.n) :=
    infl_eq_sum cfg.f cfg.i
  have hk : (2 : ℝ) ^ k = 2 ^ cfg.cval * 2 ^ cfg.sval := by
    rw [← pow_add, cfg.cval_add_sval]
  have hc : (2 : ℝ) ^ cfg.cval * (1 / 2) ^ cfg.cval = 1 := by
    rw [← mul_pow]
    norm_num
  show 2 ^ k * infl cfg.f cfg.i * 2 ^ Fintype.card (Fin cfg.n) = _
  rw [h1, mul_assoc, div_mul_cancel₀ _ two_pow_card_ne_zero, cfg.sum_sq_deriv1, hk]
  linear_combination (2 ^ cfg.sval * ∑ x, cfg.Pfun x ^ 2) * hc

private lemma sum_sq_Pfun :
    ∑ x, cfg.Pfun x ^ 2 = ((univ.filter fun x => cfg.Pfun x ≠ 0).card : ℝ) := by
  rw [sum_sq_eq, sum_sq_fourier_ternary cfg.isTernary_Pfun]

private lemma Pfun_ne_zero_of_mem {x : Fin cfg.n → ℤˣ} (hx : x ∈ cfg.derivSupp) :
    cfg.Pfun x ≠ 0 := by
  have hx' : cfg.deriv1 x ≠ 0 := mem_supp.mp hx
  intro h
  apply hx'
  rw [cfg.deriv1_eq_uFlat_mul x, h, mul_zero]

private lemma exists_Pfun_ne_zero : ∃ x, cfg.Pfun x ≠ 0 := by
  obtain ⟨x, hx⟩ := cfg.derivSupp_nonempty
  exact ⟨x, cfg.Pfun_ne_zero_of_mem hx⟩

private lemma uFlat_ne_zero_of_mem {x : Fin cfg.n → ℤˣ} (hx : x ∈ cfg.Aset) :
    uFlat cfg.Aset x ≠ 0 := by
  intro h
  have h2 := uFlat_sq cfg.isFlat_Aset x
  rw [if_pos hx, h] at h2
  norm_num at h2

private lemma toReal_eq_deriv1 {x : Fin cfg.n → ℤˣ} (h : cfg.deriv1 x ≠ 0) :
    toReal cfg.f x = cfg.deriv1 x * sgn (x cfg.i) :=
  toReal_eq_of_deriv cfg.f cfg.i x h

/-- The case `P² = 1` is impossible: `D_i f` is not nonzero on all of `A`. For `c > 0` this
contradicts Lemma 5, and for `c = 0` it gives `R(f) ≤ 1 + R_k < N`. -/
private lemma not_forall_mem_Aset (hS : Setting k) : ¬ ∀ x ∈ cfg.Aset, cfg.deriv1 x ≠ 0 := by
  intro hall
  have hc := cfg.cval_le
  rcases Nat.eq_zero_or_pos cfg.cval with hc0 | hc0
  · have hAuniv : cfg.Aset = univ := by
      apply Finset.eq_univ_of_card
      have h2 : cfg.Aset.card * 2 ^ cfg.cval = 2 ^ Fintype.card (Fin cfg.n) :=
        card_hull_mul cfg.derivSupp_nonempty
      rw [hc0, pow_zero, mul_one] at h2
      rw [h2, card_cube]
    have hne : ∀ x, cfg.deriv1 x ≠ 0 := fun x => hall x (by rw [hAuniv]; exact mem_univ x)
    obtain ⟨g, hg⟩ : ∃ g : (Fin cfg.n → ℤˣ) → ℤˣ, ∀ x, toReal g x = cfg.deriv1 x :=
      ⟨fun x => cfg.f (Function.update x cfg.i 1), fun x => by
        have hopp := sgn_eq_neg_of_ne ((deriv_toReal_ne_zero_iff cfg.f cfg.i x).mp (hne x))
        show sgn (cfg.f (Function.update x cfg.i 1)) = deriv cfg.i (toReal cfg.f) x
        rw [deriv_toReal, hopp]
        ring⟩
    have hgR := card_relSet_le_R g (cfg.degLE_deriv1.congr fun x => (hg x).symm)
    have hsub : relSet cfg.f ⊆ insert cfg.i (relSet g) := by
      intro j hj
      by_cases hji : j = cfg.i
      · rw [hji]
        exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_relSet.mpr ?_)
        obtain ⟨x, hx⟩ := mem_relSet.mp hj
        refine ⟨x, fun hgx => hx (sgn_injective ?_)⟩
        have e1 := cfg.toReal_eq_deriv1 (hne (Function.update x j (-x j)))
        have e2 := cfg.toReal_eq_deriv1 (hne x)
        have e3 : toReal g (Function.update x j (-x j)) = toReal g x := congrArg sgn hgx
        rw [hg, hg] at e3
        have hi : Function.update x j (-x j) cfg.i = x cfg.i :=
          Function.update_of_ne (fun h => hji h.symm) _ _
        show toReal cfg.f (Function.update x j (-x j)) = toReal cfg.f x
        rw [e1, e2, e3, hi]
    have h1 := card_le_card hsub
    have h2 := card_insert_le cfg.i (relSet g)
    rw [cfg.card_rel] at h1
    have hf := hS.formula k hS.one_le le_rfl
    have hb := hS.bad
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by have := hS.one_le; omega]
    omega
  · have hind : ∀ x, (if x ∈ cfg.Aset then toReal cfg.f x else 0) =
        chi {cfg.i} x * cfg.deriv1 x := by
      intro x
      rw [chi_singleton]
      split_ifs with hx
      · rw [cfg.toReal_eq_deriv1 (hall x hx)]
        ring
      · rw [cfg.deriv1_eq_zero_of_notMem hx, mul_zero]
    have hdeg : DegLE (fun x => if x ∈ cfg.Aset then toReal cfg.f x else 0) (k + 1) := by
      have h := (degLE_chi {cfg.i}).mul cfg.degLE_deriv1
      rw [card_singleton, add_comm] at h
      exact h.congr fun x => (hind x).symm
    have h5 := lemma5 hS.formula cfg.f cfg.deg cfg.card_rel cfg.isFlat_Aset
      (by rw [cfg.eqCount_Aset]; exact hc0) (by rw [cfg.eqCount_Aset]; exact hc) hdeg
    rw [cfg.eqCount_Aset] at h5
    have hf := hS.formula (k + 1 - cfg.cval) (by omega) (by omega)
    rw [hf] at h5
    have hpow : 2 ^ cfg.cval * 2 ^ (k + 1 - cfg.cval - 1) = 2 ^ k := by
      rw [← pow_add, show cfg.cval + (k + 1 - cfg.cval - 1) = k by omega]
    have hb := hS.bad
    have h3 : R (k + 1) + 2 = 3 * 2 ^ k := by
      rw [h5, ← hpow]
      ring
    omega

private lemma not_forall_Pfun_ne_zero (hS : Setting k) : ¬ ∀ x, cfg.Pfun x ≠ 0 := fun h =>
  cfg.not_forall_mem_Aset hS fun x hx => by
    rw [cfg.deriv1_eq_uFlat_mul x]
    exact mul_ne_zero (cfg.uFlat_ne_zero_of_mem hx) (h x)

/-- `s ≥ 1`: for `s = 0` the function `P` is a nonzero constant, so `P² = 1`. -/
private lemma one_le_sval (hS : Setting k) : 1 ≤ cfg.sval := by
  by_contra hs
  have h0 : DegLE cfg.Pfun 0 := by
    have h := cfg.degLE_Pfun
    rw [show cfg.sval = 0 by omega] at h
    exact h
  have hconst : ∀ x, cfg.Pfun x = fourier cfg.Pfun ∅ := fun x => by
    rw [fourier_expansion cfg.Pfun x, sum_eq_single ∅ (fun S _ hS => by
      rw [h0 S (card_pos.mpr (nonempty_iff_ne_empty.mpr hS)), zero_mul]) (by simp), chi_empty,
      mul_one]
  obtain ⟨x₀, hx₀⟩ := cfg.exists_Pfun_ne_zero
  rw [hconst x₀] at hx₀
  exact cfg.not_forall_Pfun_ne_zero hS fun x => by rw [hconst x]; exact hx₀

private lemma parity_deriv1 {S : Finset (Fin cfg.n)} (hS : fourier cfg.deriv1 S ≠ 0) :
    S.card % 2 = k % 2 := by
  have h : fourier (deriv cfg.i (toReal cfg.f)) S ≠ 0 := hS
  rw [fourier_deriv] at h
  split_ifs at h with hi
  · exact absurd rfl h
  · have := parity_of_maximizer cfg.deg cfg.card_rel h
    rw [card_insert_of_notMem hi] at this
    omega

/-- `P` has the parity of `s`. -/
private lemma parity_Pfun {T : Finset (Fin cfg.n)} (hT : fourier cfg.Pfun T ≠ 0) :
    T.card % 2 = cfg.sval % 2 := by
  have hTr : T ⊆ reps cfg.Aset := by
    by_contra h
    exact hT (fourier_eq_zero_of_dependsOn (dependsOn_param cfg.Aset cfg.deriv1) h)
  have hdisj : Disjoint T (univ.filter fun b => rep cfg.Aset b ≠ b) :=
    disjoint_right.mpr fun b hb hbT => (mem_filter.mp hb).2 (mem_reps.mp (hTr hbT))
  have hne : fourier cfg.deriv1 (T ∪ univ.filter fun b => rep cfg.Aset b ≠ b) ≠ 0 := by
    have h1 := fourier_uFlat_mul_union cfg.Aset (dependsOn_param cfg.Aset cfg.deriv1) hTr
    have h2 : fourier cfg.deriv1 (T ∪ univ.filter fun b => rep cfg.Aset b ≠ b) =
        fourier (fun x => uFlat cfg.Aset x * param cfg.Aset cfg.deriv1 x)
          (T ∪ univ.filter fun b => rep cfg.Aset b ≠ b) := by
      congr 1
      funext x
      exact cfg.deriv1_eq_uFlat_mul x
    rw [h2, h1]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hT
  have h := cfg.parity_deriv1 hne
  rw [card_union_of_disjoint hdisj, ← eqCount_eq_card_compl_reps, cfg.eqCount_Aset] at h
  have := cfg.cval_add_sval
  omega

private lemma Pfun_neg (x : Fin cfg.n → ℤˣ) :
    cfg.Pfun (fun j => -x j) = (-1) ^ cfg.sval * cfg.Pfun x :=
  eq_neg_one_pow_mul_of_parity (fun _ hS => cfg.parity_Pfun hS) x

/-- No equation `x_a x_b = ±1` with `a ≠ b` holds on the support of `P`: both indices would be
chosen indices linked on `{D_i f ≠ 0}`, hence in the same block of `A`. -/
private lemma not_linked_supp_Pfun {a b : Fin cfg.n} (hab : a ≠ b)
    (h : ∀ x y, cfg.Pfun x ≠ 0 → cfg.Pfun y ≠ 0 → x a * x b = y a * y b) : False := by
  obtain ⟨x₀, hx₀⟩ := cfg.exists_Pfun_ne_zero
  have hmem : ∀ a b, a ≠ b →
      (∀ x y, cfg.Pfun x ≠ 0 → cfg.Pfun y ≠ 0 → x a * x b = y a * y b) →
      a ∈ reps cfg.Aset := by
    intro a b hab h
    by_contra ha
    have hfl : cfg.Pfun (flip a x₀) = cfg.Pfun x₀ :=
      dependsOn_param cfg.Aset cfg.deriv1 _ _ fun r hr =>
        flip_apply_of_ne' (fun hra : r = a => ha (hra ▸ hr)) x₀
    have h1 := h (flip a x₀) x₀ (by rw [hfl]; exact hx₀) hx₀
    rw [flip_apply_self', flip_apply_of_ne' (Ne.symm hab)] at h1
    exact neg_units_ne_self (x₀ a) (mul_right_cancel h1)
  have ha := hmem a b hab h
  have hb := hmem b a (Ne.symm hab) fun x y hx hy => by
    rw [mul_comm (x b), mul_comm (y b)]
    exact h x y hx hy
  have hlink : Linked cfg.derivSupp a b := fun x hx y hy =>
    h x y (cfg.Pfun_ne_zero_of_mem hx) (cfg.Pfun_ne_zero_of_mem hy)
  have hrep : rep cfg.Aset a = rep cfg.Aset b :=
    rep_eq_rep_iff.mpr ((linked_hull_iff cfg.derivSupp_nonempty).mpr hlink)
  rw [mem_reps.mp ha, mem_reps.mp hb] at hrep
  exact hab hrep

/-- `3/2 ≤ r`: by the integer energy gap `r = 1` or `r ≥ 3/2`, and `r = 1` gives an equation
`x_a = ± x_b` on the support of `P` by the minimum-support structure. -/
private lemma three_halves_le_rval (hS : Setting k) : (3 : ℝ) / 2 ≤ cfg.rval := by
  obtain ⟨x₀, hx₀⟩ := cfg.exists_Pfun_ne_zero
  have hpos := two_pow_card_pos (ι := Fin cfg.n)
  have hr := cfg.rval_mul
  rcases energy_gap cfg.isTernary_Pfun.isIntValued cfg.degLE_Pfun hx₀ with h | h
  · exfalso
    have hmin : 2 ^ cfg.sval * (univ.filter fun x => cfg.Pfun x ≠ 0).card =
        2 ^ Fintype.card (Fin cfg.n) := by
      rw [cfg.sum_sq_Pfun] at h
      exact_mod_cast h
    have : Nonempty (Fin cfg.n) := ⟨cfg.i⟩
    have hpar : ∀ x, cfg.Pfun (fun j => -x j) ≠ 0 ↔ cfg.Pfun x ≠ 0 := fun x => by
      rw [cfg.Pfun_neg x]
      exact ⟨fun h' => right_ne_zero_of_mul h',
        fun h' => mul_ne_zero (pow_ne_zero _ (by norm_num)) h'⟩
    obtain ⟨c, Bs, ε, rp, C, -, hB, -, hcount, hPf⟩ :=
      minSupport_structure_of_parity cfg.degLE_Pfun hmin hpar
    have hs := cfg.one_le_sval hS
    obtain ⟨B, hBmem⟩ : Bs.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [Finset.sum_empty] at hcount
      omega
    have hBc := hB.1 B hBmem
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    refine cfg.not_linked_supp_Pfun hab fun x y hx hy => ?_
    have hfx : InBlockFlat ∅ c Bs ε x := by
      by_contra hc
      exact hx (by rw [hPf x, if_neg hc])
    have hfy : InBlockFlat ∅ c Bs ε y := by
      by_contra hc
      exact hy (by rw [hPf y, if_neg hc])
    have e1 := hfx.2 B hBmem a ha b hb
    have e2 := hfy.2 B hBmem a ha b hb
    rw [units_mul_eq_mul_iff]
    calc x a * y a = ε a * x a * (ε a * y a) := by
          rw [mul_mul_mul_comm, Int.units_mul_self, one_mul]
      _ = ε b * x b * (ε b * y b) := by rw [e1, e2]
      _ = x b * y b := by rw [mul_mul_mul_comm, Int.units_mul_self, one_mul]
  · rw [← hr] at h
    have h' : (3 / 2 : ℝ) * 2 ^ Fintype.card (Fin cfg.n) ≤
        cfg.rval * 2 ^ Fintype.card (Fin cfg.n) := by
      linarith
    exact le_of_mul_le_mul_right h' hpos

/-- `s ≥ 2`: for `s = 1` the odd linear form `P` has either a single coefficient, and then
`P² = 1`, or all coefficients of absolute value at most `1/2`, and then `r ≤ 1`. -/
private lemma two_le_sval (hS : Setting k) : 2 ≤ cfg.sval := by
  have h1 := cfg.one_le_sval hS
  by_contra hs
  have hs1 : cfg.sval = 1 := by omega
  have hdeg : DegLE cfg.Pfun 1 := by
    have h := cfg.degLE_Pfun
    rw [hs1] at h
    exact h
  have hodd : fourier cfg.Pfun ∅ = 0 := by
    by_contra h
    have := cfg.parity_Pfun h
    rw [hs1, card_empty] at this
    norm_num at this
  obtain ⟨hge, hsum⟩ := odd_linear_coeffs cfg.isTernary_Pfun hdeg hodd
  have hexp := OddLinear.eq_sum_fourier_singleton_mul_sgn hdeg hodd
  have hsq : ∑ x, cfg.Pfun x ^ 2 =
      2 ^ Fintype.card (Fin cfg.n) * ∑ j, fourier cfg.Pfun {j} ^ 2 := by
    have h2 : ∀ x, cfg.Pfun x ^ 2 =
        ∑ j, fourier cfg.Pfun {j} * (cfg.Pfun x * chi {j} x) := by
      intro x
      calc cfg.Pfun x ^ 2 = cfg.Pfun x * ∑ j, fourier cfg.Pfun {j} * sgn (x j) := by
            rw [← hexp x, sq]
        _ = _ := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ => ?_
            rw [chi_singleton]
            ring
    rw [sum_congr rfl fun x _ => h2 x, sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, sum_mul_chi_eq]
    ring
  have hr := cfg.rval_mul
  rw [hs1, pow_one, hsq] at hr
  have hpos := two_pow_card_pos (ι := Fin cfg.n)
  have hrc : cfg.rval = 2 * ∑ j, fourier cfg.Pfun {j} ^ 2 := by
    have h3 : cfg.rval * 2 ^ Fintype.card (Fin cfg.n) =
        (2 * ∑ j, fourier cfg.Pfun {j} ^ 2) * 2 ^ Fintype.card (Fin cfg.n) := by
      rw [hr]
      ring
    exact mul_right_cancel₀ hpos.ne' h3
  have h32 := cfg.three_halves_le_rval hS
  by_cases hbig : ∃ j₀, 1 / 2 < |fourier cfg.Pfun {j₀}|
  · obtain ⟨j₀, hj₀⟩ := hbig
    have hzero : ∀ j, j ≠ j₀ → fourier cfg.Pfun {j} = 0 := by
      intro j hj
      by_contra hcj
      have h3 := hge j hcj
      have h4 : |fourier cfg.Pfun {j₀}| + |fourier cfg.Pfun {j}| ≤
          ∑ j, |fourier cfg.Pfun {j}| := by
        have h5 := sum_le_sum_of_subset_of_nonneg (subset_univ {j₀, j})
          (f := fun j => |fourier cfg.Pfun {j}|) fun _ _ _ => abs_nonneg _
        rw [sum_pair (Ne.symm hj)] at h5
        exact h5
      linarith
    apply cfg.not_forall_Pfun_ne_zero hS
    intro x
    rw [hexp x, sum_eq_single j₀ (fun j _ hj => by rw [hzero j hj, zero_mul]) (by simp)]
    refine mul_ne_zero (fun h => ?_) (sgn_ne_zero _)
    rw [h, abs_zero] at hj₀
    linarith
  · have hsmall : ∀ j, |fourier cfg.Pfun {j}| ≤ 1 / 2 := fun j =>
      le_of_not_gt fun h => hbig ⟨j, h⟩
    have h3 : ∑ j, fourier cfg.Pfun {j} ^ 2 ≤ 1 / 2 := by
      calc ∑ j, fourier cfg.Pfun {j} ^ 2 ≤ ∑ j, 1 / 2 * |fourier cfg.Pfun {j}| :=
            sum_le_sum fun j _ => by
              rw [← sq_abs]
              nlinarith [hsmall j, abs_nonneg (fourier cfg.Pfun {j})]
        _ = 1 / 2 * ∑ j, |fourier cfg.Pfun {j}| := by rw [mul_sum]
        _ ≤ 1 / 2 := by linarith
    linarith

/-- `r ≤ 2^s`, since `P² ≤ 1`. -/
private lemma rval_le_two_pow : cfg.rval ≤ 2 ^ cfg.sval := by
  have hr := cfg.rval_mul
  have hpos := two_pow_card_pos (ι := Fin cfg.n)
  have hle : ∑ x, cfg.Pfun x ^ 2 ≤ 2 ^ Fintype.card (Fin cfg.n) := by
    calc ∑ x, cfg.Pfun x ^ 2 ≤ ∑ _x : Fin cfg.n → ℤˣ, (1 : ℝ) :=
          sum_le_sum fun x _ => by
            rw [cfg.isTernary_Pfun.sq x]
            split_ifs <;> norm_num
      _ = 2 ^ Fintype.card (Fin cfg.n) := by
          rw [sum_const, card_univ, card_cube, nsmul_eq_mul, mul_one]
          norm_num
  have h' : cfg.rval * 2 ^ Fintype.card (Fin cfg.n) ≤
      2 ^ cfg.sval * 2 ^ Fintype.card (Fin cfg.n) := by
    rw [hr]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  exact le_of_mul_le_mul_right h' hpos

/-- `h ≤ 2 s r`: each relevant variable of `P` has derivative energy at least `2^{-s-1}`, and the
total derivative energy is at most `s 𝔼 P²`. -/
private lemma hval_le : (cfg.hval : ℝ) ≤ 2 * cfg.sval * cfg.rval := by
  have h := card_rel_ternary_le cfg.isTernary_Pfun cfg.degLE_Pfun (rel cfg.Pfun)
    (fun j hj => mem_rel_iff_occurs.mp hj)
  rw [← cfg.sum_sq_Pfun] at h
  have hr := cfg.rval_mul
  have hpos := two_pow_card_pos (ι := Fin cfg.n)
  have h' : (cfg.hval : ℝ) * 2 ^ Fintype.card (Fin cfg.n) ≤
      2 * cfg.sval * cfg.rval * 2 ^ Fintype.card (Fin cfg.n) := by
    calc (cfg.hval : ℝ) * 2 ^ Fintype.card (Fin cfg.n)
        ≤ 2 ^ (cfg.sval + 1) * cfg.sval * ∑ x, cfg.Pfun x ^ 2 := h
      _ = 2 * cfg.sval * (2 ^ cfg.sval * ∑ x, cfg.Pfun x ^ 2) := by ring
      _ = 2 * cfg.sval * cfg.rval * 2 ^ Fintype.card (Fin cfg.n) := by
          rw [← hr]
          ring
  exact le_of_mul_le_mul_right h' hpos

/-- `N r ≤ (k+1) 2^k`: by the choice of `i`, `N Inf_i(f) ≤ ∑_j Inf_j(f) ≤ d = k + 1`. -/
private lemma card_mul_rval_le : (R (k + 1) : ℝ) * cfg.rval ≤ (k + 1) * 2 ^ k := by
  have hinfl : ∀ j, infl cfg.f j =
      ∑ T : Finset (Fin cfg.n), (if j ∈ T then fourier (toReal cfg.f) T ^ 2 else 0) :=
    fun j => by rw [infl_eq_sum_fourier, sum_filter]
  have h1 : ((relSet cfg.f).card : ℝ) * infl cfg.f cfg.i ≤ ∑ j ∈ relSet cfg.f, infl cfg.f j := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j hj => cfg.min_infl cfg.f j cfg.deg cfg.card_rel hj
  have h2 : ∑ j ∈ relSet cfg.f, infl cfg.f j ≤ ∑ j, infl cfg.f j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => by
      unfold infl
      positivity
  have h3 : ∑ j, infl cfg.f j ≤ (k : ℝ) + 1 := by
    simp_rw [hinfl]
    have := total_influence_le cfg.f cfg.deg
    push_cast at this
    exact this
  rw [cfg.card_rel] at h1
  have h4 : (R (k + 1) : ℝ) * infl cfg.f cfg.i ≤ k + 1 := by linarith
  show (R (k + 1) : ℝ) * (2 ^ k * infl cfg.f cfg.i) ≤ (k + 1) * 2 ^ k
  calc (R (k + 1) : ℝ) * (2 ^ k * infl cfg.f cfg.i)
      = 2 ^ k * ((R (k + 1) : ℝ) * infl cfg.f cfg.i) := by ring
    _ ≤ 2 ^ k * (k + 1) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (k + 1) * 2 ^ k := by ring

end Params

/-- **The bounds (10).** The optimal configuration satisfies the basic inequalities relating
`s = k - c`, `r = 2^k Inf_i f`, `h = R(P)` and `N = R_{k+1}`. -/
theorem params (cfg : Config k) (hS : Setting k) :
    2 ≤ cfg.sval ∧ (3 : ℝ) / 2 ≤ cfg.rval ∧ cfg.rval ≤ 2 ^ cfg.sval ∧
      (cfg.hval : ℝ) ≤ 2 * cfg.sval * cfg.rval ∧
      (R (k + 1) : ℝ) * cfg.rval ≤ (k + 1) * 2 ^ k :=
  ⟨cfg.two_le_sval hS, cfg.three_halves_le_rval hS, cfg.rval_le_two_pow, cfg.hval_le,
    cfg.card_mul_rval_le⟩

end Config

end MaximalRelevantVariables
end MRV_File_Section4

-- === FILE: Gval.lean ===
section MRV_File_Gval


/-!
# The number `g`

`g` is the least number of indices needed to meet every term of degree `d`, over all Boolean
functions of degree at most `d` with `N = R_d` relevant variables.
-/


namespace MaximalRelevantVariables

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `S` meets every term of degree `d` of `f`. -/
def MeetsDegTerms (f : (ι → ℤˣ) → ℤˣ) (d : ℕ) (S : Finset ι) : Prop :=
  ∀ T : Finset ι, T.card = d → fourier (toReal f) T ≠ 0 → (T ∩ S).Nonempty

/-- The least number of indices meeting every term of degree `d`, over all maximizers (realised on
`Fin (R d)` with all variables relevant). -/
noncomputable def gval (d : ℕ) : ℕ :=
  sInf {g | ∃ f : (Fin (R d) → ℤˣ) → ℤˣ, DegLE (toReal f) d ∧ relSet f = univ ∧
    ∃ S : Finset (Fin (R d)), S.card = g ∧ MeetsDegTerms f d S}

end MaximalRelevantVariables
end MRV_File_Gval

-- === FILE: Lemma9.lean ===
section MRV_File_Lemma9


/-!
# Lemma 9: the bound on `g`

For `d = k+1 ≥ 5`, the least hitting number `g = gval d` of the degree-`d` terms satisfies
`(d+2)^2 < 2^{g-1}`, i.e. `d + 2 < 2^{(g-1)/2}`.
-/



namespace MaximalRelevantVariables

open Finset

namespace Lemma9

/-! ### The numerical recursion -/

/-- The hypotheses on a sequence `V_j`: the base bound `2 V_1 ≤ g - 5`, the recursion (16), and
the positivity `V_j ≥ 0` in degree `d - j ≥ 3` given by (15). -/
def RecHyp (d g : ℕ) (V : ℕ → ℝ) : Prop :=
  2 * V 1 ≤ (g : ℝ) - 5 ∧
  (∀ j : ℕ, 1 ≤ j → j + 4 ≤ d → 3 * V j ≤ 2 * (((d : ℝ) - j - 1) / 2 ^ j) →
      V (j + 1) ≤ V j - 1 + max 0 (3 * V j - ((d : ℝ) - j - 1) / 2 ^ j) / 2) ∧
  (∀ j : ℕ, 1 ≤ j → j + 3 ≤ d → 0 ≤ V j)

/-- The recursion gives a negative upper bound in degree at least three, for `g` and every
`d ≥ d₀`. -/
def NegBound (g d₀ : ℕ) : Prop := ∀ d, d₀ ≤ d → ∀ V : ℕ → ℝ, RecHyp d g V → False

lemma negBound_mono {g d₀ d₁ : ℕ} (h : NegBound g d₀) (hd : d₀ ≤ d₁) : NegBound g d₁ :=
  fun d hd' V hV => h d (hd.trans hd') V hV

lemma negBound_le_six {g : ℕ} (hg : g ≤ 6) : NegBound g 5 := by
  intro d hd V ⟨h1, hstep, hpos⟩
  have hg' : (g : ℝ) ≤ 6 := by exact_mod_cast hg
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 := hstep 1 le_rfl (by omega) (by push_cast; linarith)
  have hmax : max 0 (3 * V 1 - ((d : ℝ) - ((1 : ℕ) : ℝ) - 1) / 2 ^ 1) ≤ 0 :=
    max_le le_rfl (by push_cast; linarith)
  have h3 := hpos 2 (by norm_num) (by omega)
  linarith

lemma negBound_seven : NegBound 7 6 := by
  intro d hd V ⟨h1, hstep, hpos⟩
  have hd' : (6 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast at h1
  have h2 := hstep 1 le_rfl (by omega) (by push_cast; linarith)
  have hmax2 : max 0 (3 * V 1 - ((d : ℝ) - ((1 : ℕ) : ℝ) - 1) / 2 ^ 1) ≤ 1 :=
    max_le (by norm_num) (by push_cast; linarith)
  have hV2 : V 2 ≤ 1 / 2 := by linarith
  have h3 := hstep 2 (by norm_num) (by omega) (by push_cast; linarith)
  have hmax3 : max 0 (3 * V 2 - ((d : ℝ) - ((2 : ℕ) : ℝ) - 1) / 2 ^ 2) ≤ 3 / 4 :=
    max_le (by norm_num) (by push_cast; linarith)
  have h4 := hpos 3 (by norm_num) (by omega)
  norm_num at h3
  linarith

lemma negBound_eight : NegBound 8 10 := by
  intro d hd V ⟨h1, hstep, hpos⟩
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast at h1
  have h2 := hstep 1 le_rfl (by omega) (by push_cast; linarith)
  have hmax2 : max 0 (3 * V 1 - ((d : ℝ) - ((1 : ℕ) : ℝ) - 1) / 2 ^ 1) ≤ 1 / 2 :=
    max_le (by norm_num) (by push_cast; linarith)
  have hV2 : V 2 ≤ 3 / 4 := by linarith
  have h3 := hstep 2 (by norm_num) (by omega) (by push_cast; linarith)
  have hmax3 : max 0 (3 * V 2 - ((d : ℝ) - ((2 : ℕ) : ℝ) - 1) / 2 ^ 2) ≤ 1 / 2 :=
    max_le (by norm_num) (by push_cast; linarith)
  norm_num at h3
  have hV3 : V 3 ≤ 0 := by linarith
  have h4 := hstep 3 (by norm_num) (by omega) (by push_cast; linarith)
  have hmax4 : max 0 (3 * V 3 - ((d : ℝ) - ((3 : ℕ) : ℝ) - 1) / 2 ^ 3) ≤ 0 :=
    max_le le_rfl (by push_cast; linarith)
  have h5 := hpos 4 (by norm_num) (by omega)
  norm_num at h4
  linarith

/-- If the recursion gives a negative bound for `g` and `d ≥ d₀`, it does so for `g + 2` and
`d ≥ max (2 d₀ - 1) (3 g - 7)`. -/
lemma negBound_step {g d₀ : ℕ} (hg : 3 ≤ g) (hd₀ : 5 ≤ d₀) (h : NegBound g d₀) :
    NegBound (g + 2) (max (2 * d₀ - 1) (3 * g - 7)) := by
  intro d hd V ⟨h1, hstep, hpos⟩
  have hd1 : 2 * d₀ ≤ d + 1 := by have := le_trans (le_max_left _ _) hd; omega
  have hd2 : 3 * g ≤ d + 7 := by have := le_trans (le_max_right _ _) hd; omega
  have hd1' : (2 : ℝ) * d₀ ≤ d + 1 := by exact_mod_cast hd1
  have hd2' : (3 : ℝ) * g ≤ d + 7 := by exact_mod_cast hd2
  have hd₀' : (5 : ℝ) ≤ d₀ := by exact_mod_cast hd₀
  push_cast at h1
  refine h d₀ le_rfl (fun j => V (j + 1)) ⟨?_, ?_, ?_⟩
  · have h2 := hstep 1 le_rfl (by omega) (by push_cast; linarith)
    have hmax : max 0 (3 * V 1 - ((d : ℝ) - ((1 : ℕ) : ℝ) - 1) / 2 ^ 1) ≤ 0 :=
      max_le le_rfl (by push_cast; linarith)
    show 2 * V (1 + 1) ≤ (g : ℝ) - 5
    linarith
  · intro j hj hj4 hhyp
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hc : ((d₀ : ℝ) - j - 1) / 2 ^ j ≤ ((d : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) / 2 ^ (j + 1) := by
      rw [pow_succ, div_le_div_iff₀ h2j (by positivity)]
      push_cast
      nlinarith
    have h2 := hstep (j + 1) (by omega) (by omega) (by linarith)
    have hmax : max 0 (3 * V (j + 1) - ((d : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) / 2 ^ (j + 1)) ≤
        max 0 (3 * V (j + 1) - ((d₀ : ℝ) - j - 1) / 2 ^ j) :=
      max_le_max le_rfl (by linarith)
    show V (j + 1 + 1) ≤ V (j + 1) - 1 + max 0 (3 * V (j + 1) - ((d₀ : ℝ) - j - 1) / 2 ^ j) / 2
    linarith
  · intro j hj hj3
    exact hpos (j + 1) (by omega) (by omega)

lemma negBound_even (m : ℕ) : NegBound (8 + 2 * m) (9 * 2 ^ m + 1) := by
  induction m with
  | zero => exact negBound_eight
  | succ m ih =>
    have h := negBound_step (by omega) (by have := Nat.one_le_two_pow (n := m); omega) ih
    refine negBound_mono (by convert h using 1; omega) (le_of_eq ?_)
    have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

lemma negBound_odd (m : ℕ) : NegBound (9 + 2 * m) (13 * 2 ^ m + 1) := by
  induction m with
  | zero =>
    have h := negBound_step (by norm_num) (by norm_num) negBound_seven
    exact negBound_mono h (by norm_num)
  | succ m ih =>
    have h := negBound_step (by omega) (by have := Nat.one_le_two_pow (n := m); omega) ih
    refine negBound_mono (by convert h using 1; omega) (le_of_eq ?_)
    have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

/-- The numerical conclusion of the recursion. -/
theorem numeric_final {d g : ℕ} {V : ℕ → ℝ} (hd : 5 ≤ d) (h : RecHyp d g V) :
    ((d : ℝ) + 2) ^ 2 < 2 ^ (g - 1) := by
  by_contra hcon
  push Not at hcon
  have hnat : 2 ^ (g - 1) ≤ (d + 2) ^ 2 := by exact_mod_cast hcon
  rcases Nat.lt_or_ge g 7 with hg | hg
  · exact negBound_le_six (by omega) d hd V h
  obtain ⟨m, rfl | rfl⟩ : ∃ m, g = 7 + 2 * m ∨ g = 8 + 2 * m :=
    ⟨(g - 7) / 2, by omega⟩
  · rcases m with _ | m
    · have h64 : 2 ^ 6 ≤ (d + 2) ^ 2 := by simpa using hnat
      have hd6 : 6 ≤ d := by nlinarith
      exact negBound_seven d hd6 V h
    · have hg' : 7 + 2 * (m + 1) = 9 + 2 * m := by ring
      rw [hg'] at h hnat
      refine negBound_odd m d ?_ V h
      by_contra hlt
      push Not at hlt
      have ht : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow : 2 ^ (9 + 2 * m - 1) = 256 * (2 ^ m) ^ 2 := by
        rw [show 9 + 2 * m - 1 = 8 + 2 * m by omega, pow_add, pow_mul']
        norm_num
      rw [hpow] at hnat
      have hle : d + 2 ≤ 13 * 2 ^ m + 2 := by omega
      have := Nat.pow_le_pow_left hle 2
      nlinarith
  · refine negBound_even m d ?_ V h
    by_contra hlt
    push Not at hlt
    have ht : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (8 + 2 * m - 1) = 128 * (2 ^ m) ^ 2 := by
      rw [show 8 + 2 * m - 1 = 7 + 2 * m by omega, pow_add, pow_mul']
      norm_num
    rw [hpow] at hnat
    have hle : d + 2 ≤ 9 * 2 ^ m + 2 := by omega
    have := Nat.pow_le_pow_left hle 2
    nlinarith

/-! ### A maximizer with all variables relevant, and the value of `g` -/

/-- A maximizer on `Fin (R d)` with every variable relevant. -/
lemma exists_max_fin (d : ℕ) :
    ∃ f : (Fin (R d) → ℤˣ) → ℤˣ, DegLE (toReal f) d ∧ relSet f = univ := by
  obtain ⟨n, f, hf, hcard⟩ := exists_extremizer d
  set K := relSet f with hK
  let e : Fin (R d) ≃ {i // i ∈ K} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let ext : (Fin (R d) → ℤˣ) → (Fin n → ℤˣ) :=
    fun y i => if h : i ∈ K then y (e.symm ⟨i, h⟩) else 1
  refine ⟨fun y => f (ext y), ?_, ?_⟩
  · refine hf.comp_of_degLE_chi ext fun S => ?_
    refine SupportGap.degLE_prod_card S fun i _ => ?_
    by_cases h : i ∈ K
    · refine (degLE_chi {e.symm ⟨i, h⟩}).congr fun y => ?_
      simp [ext, h, chi_singleton]
    · refine (degLE_const 1 1).congr fun y => ?_
      simp [ext, h, sgn]
  · refine eq_univ_of_forall fun m => ?_
    have hm : ((e m) : Fin n) ∈ relSet f := (e m).2
    obtain ⟨x, hx⟩ := mem_relSet.mp hm
    have key : ∀ (z : Fin n → ℤˣ) (w : Fin (R d) → ℤˣ), (∀ m', w m' = z (e m')) →
        f (ext w) = f z := by
      intro z w hw
      refine apply_eq_of_disjoint_relSet (D := Kᶜ) disjoint_compl_left fun i hi => ?_
      have hiK : i ∈ K := by simpa using hi
      simp only [ext, dif_pos hiK, hw, Equiv.apply_symm_apply]
    refine mem_relSet.mpr ⟨fun m' => x (e m'), ?_⟩
    dsimp only
    rw [key (Function.update x _ (-x _)) _ ?_, key x _ (fun _ => rfl)]
    · exact hx
    · intro m'
      by_cases hm' : m' = m
      · subst hm'
        simp
      · rw [Function.update_of_ne hm', Function.update_of_ne]
        intro h
        exact hm' (e.injective (Subtype.ext h))

/-- The infimum defining `g` is attained. -/
lemma gval_mem {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : (Fin (R d) → ℤˣ) → ℤˣ, DegLE (toReal f) d ∧ relSet f = univ ∧
      ∃ S : Finset (Fin (R d)), S.card = gval d ∧ MeetsDegTerms f d S := by
  obtain ⟨f, hf, hrel⟩ := exists_max_fin d
  have hne : {g | ∃ f : (Fin (R d) → ℤˣ) → ℤˣ, DegLE (toReal f) d ∧ relSet f = univ ∧
      ∃ S : Finset (Fin (R d)), S.card = g ∧ MeetsDegTerms f d S}.Nonempty :=
    ⟨_, f, hf, hrel, univ, rfl, fun T hT _ => by
      rw [inter_univ]
      exact card_pos.mp (by omega)⟩
  exact Nat.sInf_mem hne

/-! ### Admissible pairs and the quantities `δ`, `W_a`, `V_j` -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `F` has degree at most `d` and `R_d` relevant variables, and fixing the coordinates in `T`
leaves degree at most `e`. -/
def Adm (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Prop :=
  DegLE (toReal F) d ∧ (relSet F).card = R d ∧ ∀ c, DegLE (toReal (sect F T c)) e

open Classical in
/-- The indicator of a nonconstant function. -/
noncomputable def ncI (φ : (ι → ℤˣ) → ℝ) : ℝ := if ∃ y, Occurs φ y then 1 else 0

/-- The measure `δ` of the nonconstant restrictions. -/
noncomputable def dl (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : ℝ :=
  (∑ c, ncI (toReal (sect F T c))) / 2 ^ Fintype.card ι

/-- The relevant indices outside `T`. -/
noncomputable def Yset (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Finset ι := relSet F \ T

/-- The ratio `|Y| / (2^j δ)`. -/
noncomputable def ratio (j : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : ℝ :=
  (Yset F T).card / (2 ^ j * dl F T)

/-- The expected weight `𝔼_ε w_a(F_ε)`. -/
noncomputable def avgW (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : ℝ :=
  (∑ c, weight (toReal (sect F T c)) a) / 2 ^ Fintype.card ι

/-- `W_a = 2^d 𝔼_ε w_a(F_ε)`. -/
noncomputable def Wv (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : ℝ :=
  2 ^ d * avgW F T a

/-- `∑_{a ∈ Y} W_a²`. -/
noncomputable def Qv (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : ℝ :=
  ∑ a ∈ Yset F T, Wv d F T a ^ 2

/-- The values of the ratio over all admissible pairs in degree `d - j`. -/
def ratioSet (d j : ℕ) : Set ℝ :=
  {r | ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (G : (κ → ℤˣ) → ℤˣ) (U : Finset κ),
    Adm d (d - j) G U ∧ ratio j G U = r}

/-- The maximal ratio. -/
noncomputable def Mx (d j : ℕ) : ℝ := sSup (ratioSet d j)

/-- `V_j = R_{d-j} - 1 - max |Y| / (2^j δ)`. -/
noncomputable def Vv (d j : ℕ) : ℝ := (R (d - j) : ℝ) - 1 - Mx d j

/-- The values of `∑ W_a²` over the pairs attaining the maximal ratio. -/
def QSet (d j : ℕ) : Set ℝ :=
  {q | ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (G : (κ → ℤˣ) → ℤˣ) (U : Finset κ),
    Adm d (d - j) G U ∧ ratio j G U = Mx d j ∧ Qv d G U = q}

/-! ### Finiteness -/

lemma sum_eq_pow_mul (K : Finset ι) (G : (ι → ℤˣ) → ℝ)
    (hG : ∀ x y : ι → ℤˣ, (∀ i ∈ K, x i = y i) → G x = G y) :
    ∑ c, G c = 2 ^ (Fintype.card ι - K.card) *
      ∑ u : {i // i ∈ K} → ℤˣ, G (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1) := by
  rw [← (Equiv.piEquivPiSubtypeProd (fun i => i ∈ K) (fun _ => ℤˣ)).symm.sum_comp,
    Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_congr rfl fun v _ => hG _ (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1)
    (fun i hi => by simp [Equiv.piEquivPiSubtypeProd, hi])]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_units_int, nsmul_eq_mul]
  push_cast
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

lemma exists_nat_sum {α : Type*} [Fintype α] (f : α → ℝ) (B : ℕ)
    (hf : ∀ a, ∃ n : ℕ, f a = n ∧ n ≤ B) : ∃ m : ℕ, ∑ a, f a = m ∧ m ≤ Fintype.card α * B := by
  choose n hn hnB using hf
  refine ⟨∑ a, n a, ?_, ?_⟩
  · rw [Nat.cast_sum]
    exact sum_congr rfl fun a _ => hn a
  · calc ∑ a, n a ≤ ∑ _a : α, B := sum_le_sum fun a _ => hnB a
      _ = Fintype.card α * B := by rw [sum_const, card_univ, smul_eq_mul]

lemma sect_eq_of_eqOn (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) {c c' : ι → ℤˣ}
    (h : ∀ i ∈ T ∩ relSet F, c i = c' i) : sect F T c = sect F T c' := by
  funext x
  refine apply_eq_of_disjoint_relSet (D := T \ relSet F) disjoint_sdiff_self_left fun i hi => ?_
  simp only [glue]
  by_cases hiT : i ∈ T
  · have hiR : i ∈ relSet F := by
      by_contra hc
      exact hi (mem_sdiff.mpr ⟨hiT, hc⟩)
    rw [if_pos hiT, if_pos hiT, h i (mem_inter.mpr ⟨hiT, hiR⟩)]
  · rw [if_neg hiT, if_neg hiT]

lemma ncI_nat (φ : (ι → ℤˣ) → ℝ) : ∃ n : ℕ, ncI φ = n ∧ n ≤ 1 := by
  unfold ncI
  split_ifs
  · exact ⟨1, by norm_num, le_rfl⟩
  · exact ⟨0, by norm_num, zero_le_one⟩

lemma weight_mul_pow_nat {φ : (ι → ℤˣ) → ℝ} {e : ℕ} (hφ : DegLE φ e) (y : ι) :
    ∃ n : ℕ, weight φ y * 2 ^ e = n ∧ n ≤ 2 ^ e := by
  by_cases hy : Occurs φ y
  · have hle := localDeg_le_of_degLE hφ y
    refine ⟨2 ^ (e - localDeg φ y), ?_, Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)⟩
    rw [weight_of_occurs hy]
    push_cast
    rw [show (2 : ℝ) ^ e = 2 ^ (e - localDeg φ y) * 2 ^ localDeg φ y by
      rw [← pow_add]; congr 1; omega]
    rw [← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ _), mul_assoc, ← mul_pow]
    norm_num
  · exact ⟨0, by rw [weight_of_not_occurs hy, zero_mul, Nat.cast_zero], Nat.zero_le _⟩

lemma pow_div_pow_eq {b n N : ℕ} (hb : b ≤ n) (hbN : b ≤ N) (x : ℝ) :
    2 ^ (n - b) * x / 2 ^ n = x * 2 ^ (N - b) / 2 ^ N := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have h1 : (2 : ℝ) ^ (n - b) * 2 ^ N = 2 ^ (N - b) * 2 ^ n := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc 2 ^ (n - b) * x * 2 ^ N = x * (2 ^ (n - b) * 2 ^ N) := by ring
    _ = x * (2 ^ (N - b) * 2 ^ n) := by rw [h1]
    _ = x * 2 ^ (N - b) * 2 ^ n := by ring

lemma dl_eq_nat {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) :
    ∃ m : ℕ, dl F T = m / 2 ^ R d ∧ m ≤ 2 ^ R d := by
  set K := T ∩ relSet F with hKdef
  have hK : K.card ≤ R d := h.2.1 ▸ card_le_card inter_subset_right
  have hKι : K.card ≤ Fintype.card ι := card_le_univ K
  rw [dl, sum_eq_pow_mul K _ (fun x y hxy => by rw [sect_eq_of_eqOn F T hxy])]
  obtain ⟨m, hm, hmB⟩ := exists_nat_sum _ 1 fun u : {i // i ∈ K} → ℤˣ =>
    ncI_nat (toReal (sect F T (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1)))
  rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_coe, mul_one] at hmB
  refine ⟨m * 2 ^ (R d - K.card), ?_, ?_⟩
  · rw [hm, pow_div_pow_eq (N := R d) hKι hK]
    push_cast
    ring
  · calc m * 2 ^ (R d - K.card) ≤ 2 ^ K.card * 2 ^ (R d - K.card) :=
          Nat.mul_le_mul_right _ hmB
      _ = 2 ^ R d := by rw [← pow_add]; congr 1; omega

lemma Wv_eq_nat {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) (he : e ≤ d)
    (a : ι) : ∃ n : ℕ, Wv d F T a = n / 2 ^ R d ∧ n ≤ 2 ^ (d + R d) := by
  set K := T ∩ relSet F with hKdef
  have hK : K.card ≤ R d := h.2.1 ▸ card_le_card inter_subset_right
  have hKι : K.card ≤ Fintype.card ι := card_le_univ K
  have hsum := sum_eq_pow_mul K (fun c => weight (toReal (sect F T c)) a * 2 ^ e)
    (fun x y hxy => by simp only [sect_eq_of_eqOn F T hxy])
  obtain ⟨m, hm, hmB⟩ := exists_nat_sum _ (2 ^ e) fun u : {i // i ∈ K} → ℤˣ =>
    weight_mul_pow_nat (h.2.2 (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1)) a
  rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_coe] at hmB
  rw [hm, ← sum_mul] at hsum
  refine ⟨m * 2 ^ (d - e) * 2 ^ (R d - K.card), ?_, ?_⟩
  · have h2e : (2 : ℝ) ^ d = 2 ^ (d - e) * 2 ^ e := by rw [← pow_add]; congr 1; omega
    have hsum' : ∑ c, weight (toReal (sect F T c)) a =
        2 ^ (Fintype.card ι - K.card) * m / 2 ^ e := by
      rw [eq_div_iff (by positivity), hsum]
    rw [Wv, avgW, hsum', h2e]
    have := pow_div_pow_eq (N := R d) hKι hK (m * 2 ^ (d - e) : ℝ)
    push_cast
    field_simp
    field_simp at this
    linear_combination this
  · calc m * 2 ^ (d - e) * 2 ^ (R d - K.card)
        ≤ 2 ^ K.card * 2 ^ e * 2 ^ (d - e) * 2 ^ (R d - K.card) := by
          gcongr
      _ = 2 ^ (d + R d) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega

lemma Qv_eq_nat {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) (he : e ≤ d) :
    ∃ s : ℕ, Qv d F T = s / 4 ^ R d ∧ s ≤ R d * 4 ^ (d + R d) := by
  choose n hn hnB using Wv_eq_nat h he
  refine ⟨∑ a ∈ Yset F T, n a ^ 2, ?_, ?_⟩
  · have h4 : ((2 : ℝ) ^ R d) ^ 2 = 4 ^ R d := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [Qv, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [hn a, div_pow, h4]
    push_cast
    ring
  · have hY : (Yset F T).card ≤ R d := h.2.1 ▸ card_le_card sdiff_subset
    calc ∑ a ∈ Yset F T, n a ^ 2 ≤ ∑ _a ∈ Yset F T, (2 ^ (d + R d)) ^ 2 :=
          sum_le_sum fun a _ => Nat.pow_le_pow_left (hnB a) 2
      _ = (Yset F T).card * 4 ^ (d + R d) := by
          rw [sum_const, smul_eq_mul, ← pow_mul, mul_comm (d + R d), pow_mul]
          norm_num
      _ ≤ R d * 4 ^ (d + R d) := Nat.mul_le_mul_right _ hY

lemma ratioSet_finite (d j : ℕ) : (ratioSet d j).Finite := by
  refine Set.Finite.subset ((range (R d + 1) ×ˢ range (2 ^ R d + 1)).image
    fun p : ℕ × ℕ => (p.1 : ℝ) / (2 ^ j * ((p.2 : ℝ) / 2 ^ R d))).finite_toSet ?_
  rintro r ⟨κ, _, _, G, U, hadm, rfl⟩
  obtain ⟨m, hm, hmB⟩ := dl_eq_nat hadm
  have hY : (Yset G U).card ≤ R d := hadm.2.1 ▸ card_le_card sdiff_subset
  simp only [coe_image, Set.mem_image, mem_coe, mem_product, mem_range]
  exact ⟨((Yset G U).card, m), ⟨by omega, by omega⟩, by rw [ratio, hm]⟩

lemma QSet_finite (d j : ℕ) : (QSet d j).Finite := by
  refine Set.Finite.subset ((range (R d * 4 ^ (d + R d) + 1)).image
    fun s : ℕ => (s : ℝ) / 4 ^ R d).finite_toSet ?_
  rintro q ⟨κ, _, _, G, U, hadm, -, rfl⟩
  obtain ⟨s, hs, hsB⟩ := Qv_eq_nat hadm (Nat.sub_le d j)
  simp only [coe_image, Set.mem_image, mem_coe, mem_range]
  exact ⟨s, by omega, hs.symm⟩

lemma Mx_nonneg (d j : ℕ) : 0 ≤ Mx d j := by
  refine Real.sSup_nonneg fun r ⟨κ, _, _, G, U, _, hr⟩ => ?_
  rw [← hr, ratio]
  have : 0 ≤ dl G U := by
    unfold dl
    refine div_nonneg (sum_nonneg fun c _ => ?_) (by positivity)
    unfold ncI
    split_ifs <;> norm_num
  positivity

lemma ratio_le_Mx {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d (d - j) F T) :
    ratio j F T ≤ Mx d j :=
  le_csSup (ratioSet_finite d j).bddAbove ⟨ι, _, _, F, T, h, rfl⟩

/-- A pair attaining the maximal ratio, with `∑ W_a²` maximal among those. -/
structure Good (d j : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Prop where
  adm : Adm d (d - j) F T
  att : ratio j F T = Mx d j
  qmax : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (G : (κ → ℤˣ) → ℤˣ) (U : Finset κ),
    Adm d (d - j) G U → ratio j G U = Mx d j → Qv d G U ≤ Qv d F T

lemma exists_good {d j : ℕ} (hM : 0 < Mx d j) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι),
      Good d j F T := by
  have hne : (ratioSet d j).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [Mx, h, Real.sSup_empty] at hM
    exact lt_irrefl _ hM
  obtain ⟨κ, _, _, G, U, hadm, hr⟩ := hne.csSup_mem (ratioSet_finite d j)
  have hQne : (QSet d j).Nonempty := ⟨_, κ, _, _, G, U, hadm, hr, rfl⟩
  obtain ⟨κ', _, _, G', U', hadm', hr', hq'⟩ := hQne.csSup_mem (QSet_finite d j)
  refine ⟨κ', _, _, G', U', hadm', hr', fun κ'' _ _ G'' U'' h1 h2 => ?_⟩
  rw [hq']
  exact le_csSup (QSet_finite d j).bddAbove ⟨κ'', _, _, G'', U'', h1, h2, rfl⟩

/-! ### Restrictions -/

lemma glue_self (T : Finset ι) (x : ι → ℤˣ) : glue T x x = x := by
  funext i
  simp only [glue]
  split_ifs <;> rfl

lemma glue_flip_right {T : Finset ι} {a : ι} (ha : a ∉ T) (c z : ι → ℤˣ) :
    glue T c (flip a z) = flip a (glue T c z) := by
  funext i
  by_cases hia : i = a
  · subst hia
    simp [glue, flip, ha]
  · by_cases hi : i ∈ T
    · simp [glue, flip, hi, Function.update_of_ne hia]
    · simp [glue, flip, hi, Function.update_of_ne hia]

lemma glue_flip_right_mem {T : Finset ι} {a : ι} (ha : a ∈ T) (c z : ι → ℤˣ) :
    glue T c (flip a z) = glue T c z := by
  funext i
  by_cases hi : i ∈ T
  · simp [glue, hi]
  · have hia : i ≠ a := fun h => hi (h ▸ ha)
    simp [glue, flip, hi, Function.update_of_ne hia]

lemma glue_glue (T A : Finset ι) (c c' x : ι → ℤˣ) :
    glue T c (glue A c' x) = glue (T ∪ A) (glue T c c') x := by
  funext i
  by_cases hT : i ∈ T
  · simp [glue, hT]
  · by_cases hA : i ∈ A
    · simp [glue, hT, hA]
    · simp [glue, hT, hA]

lemma sect_sect (F : (ι → ℤˣ) → ℤˣ) (T A : Finset ι) (c c' : ι → ℤˣ) :
    sect (sect F T c) A c' = sect F (T ∪ A) (glue T c c') := by
  funext x
  simp only [sect, glue_glue]

lemma sect_union (F : (ι → ℤˣ) → ℤˣ) (T A : Finset ι) (c : ι → ℤˣ) :
    sect F (T ∪ A) c = sect (sect F T c) A c := by
  rw [sect_sect, glue_self]

lemma isRel_iff_flip {g : (ι → ℤˣ) → ℤˣ} {a : ι} : IsRel g a ↔ ∃ x, g (flip a x) ≠ g x :=
  Iff.rfl

lemma mem_relSet_sect_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {c : ι → ℤˣ} {a : ι} :
    a ∈ relSet (sect F T c) ↔ a ∉ T ∧ ∃ z, F (flip a (glue T c z)) ≠ F (glue T c z) := by
  rw [mem_relSet, isRel_iff_flip]
  constructor
  · rintro ⟨z, hz⟩
    have haT : a ∉ T := fun haT => hz (by simp only [sect, glue_flip_right_mem haT])
    exact ⟨haT, z, by simpa only [sect, glue_flip_right haT] using hz⟩
  · rintro ⟨haT, z, hz⟩
    exact ⟨z, by simpa only [sect, glue_flip_right haT] using hz⟩

lemma relSet_sect_subset (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (c : ι → ℤˣ) :
    relSet (sect F T c) ⊆ Yset F T := by
  intro a ha
  obtain ⟨haT, z, hz⟩ := mem_relSet_sect_iff.mp ha
  exact mem_sdiff.mpr ⟨mem_relSet.mpr ⟨_, hz⟩, haT⟩

lemma relSet_sect_subset_self (g : (ι → ℤˣ) → ℤˣ) (A : Finset ι) (c : ι → ℤˣ) :
    relSet (sect g A c) ⊆ relSet g := by
  intro a ha
  obtain ⟨-, z, hz⟩ := mem_relSet_sect_iff.mp ha
  exact mem_relSet.mpr ⟨_, hz⟩

lemma mem_relSet_sect_self {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} (ha : a ∉ T)
    {x : ι → ℤˣ} (hx : F (flip a x) ≠ F x) : a ∈ relSet (sect F T x) :=
  mem_relSet_sect_iff.mpr ⟨ha, x, by rwa [glue_self]⟩

lemma degLE_sect_of_degLE {g : (ι → ℤˣ) → ℤˣ} {e : ℕ} (hg : DegLE (toReal g) e) (A : Finset ι)
    (c : ι → ℤˣ) : DegLE (toReal (sect g A c)) e := by
  intro U hU
  rw [toReal_sect, fourier_comp_glue]
  refine sum_eq_zero fun S hS => ?_
  simp only [mem_filter, mem_univ, true_and] at hS
  have : U.card ≤ S.card := by
    rw [← hS]
    exact card_le_card sdiff_subset
  rw [hg S (by omega), zero_mul]

lemma ncI_nonneg (φ : (ι → ℤˣ) → ℝ) : 0 ≤ ncI φ := by
  unfold ncI
  split_ifs <;> norm_num

lemma ncI_le_one (φ : (ι → ℤˣ) → ℝ) : ncI φ ≤ 1 := by
  unfold ncI
  split_ifs <;> norm_num

lemma ncI_toReal_of_mem {g : (ι → ℤˣ) → ℤˣ} {a : ι} (ha : a ∈ relSet g) : ncI (toReal g) = 1 := by
  unfold ncI
  rw [if_pos ⟨a, (occurs_toReal_iff g a).mpr ha⟩]

lemma ncI_toReal_of_empty {g : (ι → ℤˣ) → ℤˣ} (h : relSet g = ∅) : ncI (toReal g) = 0 := by
  unfold ncI
  refine if_neg fun ⟨a, ha⟩ => ?_
  have := (occurs_toReal_iff g a).mp ha
  rw [h] at this
  exact notMem_empty a this

lemma ncI_toReal_le {g g' : (ι → ℤˣ) → ℤˣ} (h : relSet g ⊆ relSet g') :
    ncI (toReal g) ≤ ncI (toReal g') := by
  rcases (relSet g).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [ncI_toReal_of_empty h0]
    exact ncI_nonneg _
  · rw [ncI_toReal_of_mem ha, ncI_toReal_of_mem (h ha)]

lemma dl_nonneg (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : 0 ≤ dl F T :=
  div_nonneg (sum_nonneg fun c _ => ncI_nonneg _) (by positivity)

lemma dl_le_one (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : dl F T ≤ 1 := by
  rw [dl, div_le_one (by positivity)]
  calc ∑ c, ncI (toReal (sect F T c)) ≤ ∑ _c : ι → ℤˣ, (1 : ℝ) :=
        sum_le_sum fun c _ => ncI_le_one _
    _ = 2 ^ Fintype.card ι := by simp

lemma dl_pos_of_mem {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} (ha : a ∈ Yset F T) :
    0 < dl F T := by
  obtain ⟨haR, haT⟩ := mem_sdiff.mp ha
  obtain ⟨x, hx⟩ := mem_relSet.mp haR
  refine div_pos (lt_of_lt_of_le ?_ (single_le_sum (fun c _ => ncI_nonneg _) (mem_univ x)))
    (by positivity)
  rw [ncI_toReal_of_mem (mem_relSet_sect_self haT hx)]
  norm_num

lemma card_Y_le {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d (d - j) F T) :
    ((Yset F T).card : ℝ) ≤ 2 ^ j * dl F T * Mx d j := by
  rcases (Yset F T).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [h0, card_empty, Nat.cast_zero]
    have := dl_nonneg F T
    have := Mx_nonneg d j
    positivity
  · have hdl := dl_pos_of_mem ha
    have hr := ratio_le_Mx h
    rw [ratio, div_le_iff₀ (by positivity)] at hr
    linarith

lemma Good.dl_pos {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hM : 0 < Mx d j) : 0 < dl F T := by
  rcases (dl_nonneg F T).lt_or_eq with hlt | heq
  · exact hlt
  · have := h.att
    rw [ratio, ← heq, mul_zero, div_zero] at this
    exact absurd this hM.ne

lemma Good.card_Y {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hM : 0 < Mx d j) : ((Yset F T).card : ℝ) = 2 ^ j * dl F T * Mx d j := by
  have hdl := h.dl_pos hM
  have := h.att
  rw [ratio, div_eq_iff (by positivity)] at this
  linarith

/-! ### Weights of restrictions -/

lemma weight_le_one (φ : (ι → ℤˣ) → ℝ) (y : ι) : weight φ y ≤ 1 := by
  unfold weight
  split_ifs
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · norm_num

lemma weight_ge_of_mem {g : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hg : DegLE (toReal g) d) {a : ι}
    (ha : a ∈ relSet g) : (1 / 2 : ℝ) ^ d ≤ weight (toReal g) a := by
  rw [weight_of_occurs ((occurs_toReal_iff g a).mpr ha)]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (localDeg_le_of_degLE hg a)

lemma weight_toReal_of_notMem {g : (ι → ℤˣ) → ℤˣ} {a : ι} (ha : a ∉ relSet g) :
    weight (toReal g) a = 0 :=
  weight_of_not_occurs fun h => ha ((occurs_toReal_iff g a).mp h)

lemma potential_le_ncI {g : (ι → ℤˣ) → ℤˣ} {e : ℕ} (hg : DegLE (toReal g) e) :
    potential (toReal g) ≤ ncI (toReal g) * (R e / 2 ^ e) := by
  rcases (relSet g).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [ncI_toReal_of_empty h0, zero_mul, potential]
    refine le_of_eq (sum_eq_zero fun y _ => weight_toReal_of_notMem ?_)
    rw [h0]
    exact notMem_empty y
  · rw [ncI_toReal_of_mem ha, one_mul]
    exact potential_le_R g hg

lemma sum_weight_le_potential (φ : (ι → ℤˣ) → ℝ) (Y : Finset ι) :
    ∑ a ∈ Y, weight φ a ≤ potential φ :=
  sum_le_univ_sum_of_nonneg fun a => weight_nonneg φ a

lemma avgW_nonneg (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : 0 ≤ avgW F T a :=
  div_nonneg (sum_nonneg fun c _ => weight_nonneg _ a) (by positivity)

lemma Wv_nonneg (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : 0 ≤ Wv d F T a :=
  mul_nonneg (by positivity) (avgW_nonneg F T a)

/-- **(6)**: `W_a ≥ 1` on `Y`. -/
lemma one_le_Wv {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) {a : ι}
    (ha : a ∈ Yset F T) : 1 ≤ Wv d F T a := by
  obtain ⟨haR, haT⟩ := mem_sdiff.mp ha
  have h1 := weight_le_avg_restrict (toReal F) T haT
  have h2 := weight_ge_of_mem h.1 haR
  have h3 : (1 / 2 : ℝ) ^ d ≤ avgW F T a := by
    rw [avgW, le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) h1
  calc (1 : ℝ) = 2 ^ d * (1 / 2) ^ d := by rw [← mul_pow]; norm_num
    _ ≤ 2 ^ d * avgW F T a := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Lemma 3**: `∑_{a ∈ Y} W_a ≤ 2^j δ R_e`. -/
lemma sum_Wv_le {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) (hed : e ≤ d) :
    ∑ a ∈ Yset F T, Wv d F T a ≤ 2 ^ (d - e) * dl F T * R e := by
  have h2 : (2 : ℝ) ^ d = 2 ^ (d - e) * 2 ^ e := by rw [← pow_add]; congr 1; omega
  have key : ∑ a ∈ Yset F T, ∑ c, weight (toReal (sect F T c)) a ≤
      ∑ c, ncI (toReal (sect F T c)) * (R e / 2 ^ e) := by
    rw [sum_comm]
    exact sum_le_sum fun c _ =>
      (sum_weight_le_potential _ _).trans (potential_le_ncI (h.2.2 c))
  simp only [Wv, avgW, ← mul_sum, ← sum_div]
  rw [dl, h2, ← sum_mul] at *
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  calc 2 ^ (d - e) * 2 ^ e * ∑ a ∈ Yset F T, ∑ c, weight (toReal (sect F T c)) a
      ≤ 2 ^ (d - e) * 2 ^ e * ((∑ c, ncI (toReal (sect F T c))) * (R e / 2 ^ e)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 2 ^ (d - e) * ((∑ c, ncI (toReal (sect F T c))) / 2 ^ Fintype.card ι) * R e *
          2 ^ Fintype.card ι := by
        field_simp

/-! ### The base bound `2 V_1 ≤ g - 5` -/

lemma fourier_sect_eq_zero {g : (ι → ℤˣ) → ℤˣ} {A : Finset ι} {c : ι → ℤˣ} {U : Finset ι}
    (hU : ¬ Disjoint U A) : fourier (toReal (sect g A c)) U = 0 := by
  rw [toReal_sect, fourier_comp_glue]
  refine sum_eq_zero fun S hS => absurd ?_ hU
  simp only [mem_filter, mem_univ, true_and] at hS
  rw [← hS]
  exact sdiff_disjoint

lemma base_bound {k : ℕ} (hS : Setting k) : 2 * Vv (k + 1) 1 ≤ (gval (k + 1) : ℝ) - 5 := by
  obtain ⟨f, hf, hrel, S, hcard, hmeet⟩ := gval_mem (d := k + 1) (by omega)
  have hadm : Adm (k + 1) (k + 1 - 1) f S := by
    refine ⟨hf, by rw [hrel, card_univ, Fintype.card_fin], fun c U hU => ?_⟩
    rcases Nat.lt_or_ge (k + 1) U.card with h1 | h1
    · exact degLE_sect_of_degLE hf S c U h1
    · have hUd : U.card = k + 1 := by omega
      by_cases hdis : Disjoint U S
      · rw [fourier_sect_top f hf S c hUd hdis]
        by_contra hne
        obtain ⟨i, hi⟩ := hmeet U hUd hne
        exact disjoint_left.mp hdis (mem_inter.mp hi).1 (mem_inter.mp hi).2
      · exact fourier_sect_eq_zero hdis
  have hY := card_Y_le hadm
  have hgle : gval (k + 1) ≤ R (k + 1) := by
    rw [← hcard]
    exact (card_le_univ S).trans (by rw [Fintype.card_fin])
  have hYc : ((Yset f S).card : ℝ) = R (k + 1) - gval (k + 1) := by
    rw [Yset, hrel, card_univ_sdiff, Fintype.card_fin, hcard, Nat.cast_sub hgle]
  have hdl := dl_le_one f S
  have hdl0 := dl_nonneg f S
  have hM := Mx_nonneg (k + 1) 1
  have hform := hS.formula k hS.one_le le_rfl
  have hbad := hS.bad
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    have := hS.one_le
    omega
  have hR : 2 * R k + 3 ≤ R (k + 1) := by omega
  have hR' : (2 : ℝ) * R k + 3 ≤ R (k + 1) := by exact_mod_cast hR
  have h2 : (2 : ℝ) ^ 1 * dl f S * Mx (k + 1) 1 ≤ 2 * Mx (k + 1) 1 := by
    rw [pow_one]
    nlinarith
  rw [Vv, show k + 1 - 1 = k from rfl]
  linarith

/-! ### Terms of degree `e`, the sets `I` and `L` -/

/-- `S` is a term of degree `e` of the restrictions: `e` indices of `Y` whose coefficient
`a_S(ε)` does not vanish identically. -/
def IsTerm (e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (S : Finset ι) : Prop :=
  S ⊆ Yset F T ∧ S.card = e ∧ ∃ c, fourier (toReal (sect F T c)) S ≠ 0

open Classical in
/-- `I = {a ∈ Y ; W_a ≥ 2}`. -/
noncomputable def Iset (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Finset ι :=
  (Yset F T).filter fun a => 2 ≤ Wv d F T a

open Classical in
/-- `L`: the union of the terms of degree `e` disjoint from `I`. -/
noncomputable def Lset (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Finset ι :=
  (Yset F T).filter fun a => ∃ S, IsTerm e F T S ∧ Disjoint S (Iset d F T) ∧ a ∈ S

/-- Every term of degree `e` has all its weights at least `5/4`, or meets `I`. -/
def Dich (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Prop :=
  ∀ S, IsTerm e F T S → (∀ a ∈ S, 5 / 4 ≤ Wv d F T a) ∨ (∃ a ∈ S, 2 ≤ Wv d F T a)

lemma mem_Iset {d : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} :
    a ∈ Iset d F T ↔ a ∈ Yset F T ∧ 2 ≤ Wv d F T a := by
  unfold Iset
  rw [mem_filter]

open Classical in
lemma mem_Lset {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} :
    a ∈ Lset d e F T ↔ ∃ S, IsTerm e F T S ∧ Disjoint S (Iset d F T) ∧ a ∈ S := by
  unfold Lset
  rw [mem_filter]
  exact ⟨fun h => h.2, fun ⟨S, hS, hSI, haS⟩ => ⟨hS.1 haS, S, hS, hSI, haS⟩⟩

lemma Iset_subset (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Iset d F T ⊆ Yset F T :=
  fun _ ha => (mem_Iset.mp ha).1

lemma Lset_subset (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Lset d e F T ⊆ Yset F T := by
  intro a ha
  obtain ⟨S, hS, -, haS⟩ := mem_Lset.mp ha
  exact hS.1 haS

lemma disjoint_Lset_Iset (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) :
    Disjoint (Lset d e F T) (Iset d F T) := by
  rw [disjoint_left]
  intro a ha haI
  obtain ⟨S, -, hSI, haS⟩ := mem_Lset.mp ha
  exact disjoint_left.mp hSI haS haI

lemma Dich.five_fourths {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Dich d e F T)
    {a : ι} (ha : a ∈ Lset d e F T) : 5 / 4 ≤ Wv d F T a := by
  obtain ⟨S, hS, hSI, haS⟩ := mem_Lset.mp ha
  rcases h S hS with h1 | ⟨b, hbS, hb⟩
  · exact h1 a haS
  · exact absurd (mem_Iset.mpr ⟨hS.1 hbS, hb⟩) (disjoint_left.mp hSI hbS)

lemma Good.adm' {d j e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hej : e + j = d) : Adm d e F T := by
  have := h.adm
  rwa [show d - j = e by omega] at this

/-- `R_e = 2 R_{e-1} + 2` in the range of the formula. -/
lemma R_rec {k e : ℕ} (hS : Setting k) (he2 : 2 ≤ e) (hek : e ≤ k) :
    (R e : ℝ) = 2 * R (e - 1) + 2 := by
  have h1 := hS.formula e (by omega) hek
  have h2 := hS.formula (e - 1) (by omega) (by omega)
  have hpow : 2 ^ (e - 1) = 2 * 2 ^ (e - 1 - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have : R e = 2 * R (e - 1) + 2 := by omega
  exact_mod_cast this

/-- `R_e = 3 · 2^{e-1} - 2` in the range of the formula. -/
lemma R_formula {k e : ℕ} (hS : Setting k) (he1 : 1 ≤ e) (hek : e ≤ k) :
    (R e : ℝ) = 3 * 2 ^ (e - 1) - 2 := by
  have h1 := hS.formula e he1 hek
  have : ((R e + 2 : ℕ) : ℝ) = ((3 * 2 ^ (e - 1) : ℕ) : ℝ) := by rw [h1]
  push_cast at this
  linarith

/-! ### (14) -/

/-- **(14)**: fixing `I ∪ J` after `T` reduces the degree. -/
lemma step14 {k j e : ℕ} (hS : Setting k) (hej : e + j = k + 1) (hj : 1 ≤ j) (he : 2 ≤ e)
    {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good (k + 1) j F T) (hM : 0 < Mx (k + 1) j)
    {J : Finset ι} (hJL : J ⊆ Lset (k + 1) e F T)
    (hJ : ∀ S, IsTerm e F T S → Disjoint S (Iset (k + 1) F T) → ¬ Disjoint S J) :
    2 ^ (j + 1) * dl F T * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1) ≤
      J.card - ∑ a ∈ Lset (k + 1) e F T, (Wv (k + 1) F T a - 1) := by
  set d := k + 1 with hd
  set I := Iset d F T with hI
  set L := Lset d e F T with hL
  have hadm : Adm d e F T := h.adm' hej
  have hadm' : Adm d (d - (j + 1)) F (T ∪ (I ∪ J)) := by
    refine ⟨hadm.1, hadm.2.1, fun c U hU => ?_⟩
    rw [sect_union]
    have hg := hadm.2.2 c
    rcases Nat.lt_or_ge e U.card with h1 | h1
    · exact degLE_sect_of_degLE hg _ c U h1
    · have hUe : U.card = e := by omega
      by_cases hdis : Disjoint U (I ∪ J)
      · rw [fourier_sect_top (sect F T c) hg (I ∪ J) c hUe hdis]
        by_contra hne
        have hUY : U ⊆ Yset F T := fun a ha =>
          relSet_sect_subset F T c (mem_relSet_of_fourier hne ha)
        exact hJ U ⟨hUY, hUe, c, hne⟩ (disjoint_union_right.mp hdis).1
          (disjoint_union_right.mp hdis).2
      · exact fourier_sect_eq_zero hdis
  have hIY : I ⊆ Yset F T := Iset_subset d F T
  have hLY : L ⊆ Yset F T := Lset_subset d e F T
  have hLI : Disjoint L I := disjoint_Lset_Iset d e F T
  have hJI : Disjoint J I := disjoint_of_subset_left hJL hLI
  have hY' : Yset F (T ∪ (I ∪ J)) = Yset F T \ (I ∪ J) := by
    ext a
    simp only [Yset, mem_sdiff, mem_union]
    tauto
  have hcardY' : ((Yset F (T ∪ (I ∪ J))).card : ℝ) = (Yset F T).card - I.card - J.card := by
    have hsub : I ∪ J ⊆ Yset F T := union_subset hIY (hJL.trans hLY)
    have h1 := card_sdiff_add_card_eq_card hsub
    have h2 := card_union_of_disjoint hJI.symm
    rw [hY']
    have h3 : ((Yset F T \ (I ∪ J)).card : ℝ) + (I.card + J.card) = (Yset F T).card := by
      exact_mod_cast h2 ▸ h1
    linarith
  have hdl' : dl F (T ∪ (I ∪ J)) ≤ dl F T := by
    unfold dl
    gcongr with c
    rw [sect_union F T (I ∪ J) c]
    exact ncI_toReal_le (relSet_sect_subset_self _ _ _)
  have hY'le := card_Y_le hadm'
  rw [hcardY'] at hY'le
  have hM' := Mx_nonneg d (j + 1)
  have hchain : ((Yset F T).card : ℝ) - I.card - J.card ≤ 2 ^ (j + 1) * dl F T * Mx d (j + 1) :=
    hY'le.trans (by gcongr)
  have hsumW := sum_Wv_le hadm (by omega : e ≤ d)
  rw [show d - e = j by omega] at hsumW
  have hcardY := h.card_Y hM
  have hW1 : ∀ a ∈ Yset F T, 1 ≤ Wv d F T a := fun a ha => one_le_Wv hadm ha
  have hsplit : ∑ a ∈ I, (Wv d F T a - 1) + ∑ a ∈ L, (Wv d F T a - 1) ≤
      ∑ a ∈ Yset F T, (Wv d F T a - 1) := by
    rw [← sum_union hLI.symm]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hIY hLY)
      (fun a ha _ => by linarith [hW1 a ha])
  have hIc : (I.card : ℝ) ≤ ∑ a ∈ I, (Wv d F T a - 1) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_le_sum fun a ha => by
      have := (mem_Iset.mp ha).2
      push_cast
      linarith
  have hYsum : ∑ a ∈ Yset F T, (Wv d F T a - 1) =
      ∑ a ∈ Yset F T, Wv d F T a - (Yset F T).card := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  have hRe := R_rec hS he (by omega : e ≤ k)
  have hMv : Mx d j = R e - 1 - Vv d j := by
    rw [Vv, show d - j = e by omega]
    ring
  have hMv' : Mx d (j + 1) = R (e - 1) - 1 - Vv d (j + 1) := by
    rw [Vv, show d - (j + 1) = e - 1 by omega]
    ring
  have hdlpos := h.dl_pos hM
  have h2j : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  rw [hMv] at hcardY
  rw [hMv', h2j] at hchain
  rw [h2j]
  set D := (2 : ℝ) ^ j * dl F T with hD
  set SL := ∑ a ∈ L, (Wv d F T a - 1)
  have e1 : 2 * 2 ^ j * dl F T * (R (e - 1) - 1 - Vv d (j + 1)) =
      2 * D * R (e - 1) - 2 * D - 2 * D * Vv d (j + 1) := by rw [hD]; ring
  have e2 : 2 ^ j * dl F T * (R e - 1 - Vv d j) = D * R e - D - D * Vv d j := by rw [hD]; ring
  have e3 : 2 ^ j * dl F T * R e = D * R e := by rw [hD]
  have e4 : 2 * 2 ^ j * dl F T * (Vv d (j + 1) - Vv d j + 1) =
      2 * D * Vv d (j + 1) - 2 * D * Vv d j + 2 * D := by rw [hD]; ring
  have e5 : D * R e = 2 * D * R (e - 1) + 2 * D := by rw [hRe]; ring
  rw [e1] at hchain
  rw [e2] at hcardY
  rw [e3] at hsumW
  rw [e4]
  linarith

/-! ### (15) -/

lemma sum_sum_glue (T : Finset ι) (G : (ι → ℤˣ) → ℝ) :
    ∑ c, ∑ c', G (glue T c c') = 2 ^ Fintype.card ι * ∑ u, G u := by
  let σ : (ι → ℤˣ) × (ι → ℤˣ) ≃ (ι → ℤˣ) × (ι → ℤˣ) :=
    { toFun := fun p => (glue T p.1 p.2, glue T p.2 p.1)
      invFun := fun p => (glue T p.1 p.2, glue T p.2 p.1)
      left_inv := fun p => by
        ext i <;> by_cases hi : i ∈ T <;> simp [glue, hi]
      right_inv := fun p => by
        ext i <;> by_cases hi : i ∈ T <;> simp [glue, hi] }
  have h1 : ∑ c, ∑ c', G (glue T c c') = ∑ p : (ι → ℤˣ) × (ι → ℤˣ), G (σ p).1 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [h1, σ.sum_comp (fun p => G p.1), Fintype.sum_prod_type, sum_comm]
  simp only [sum_const, card_univ, card_cube, nsmul_eq_mul, mul_sum]
  push_cast
  rfl

/-- Restriction monotonicity (6) for the restrictions `F_{T ∪ A}`. -/
lemma sum_weight_sect_le (F : (ι → ℤˣ) → ℤˣ) (T A : Finset ι) {a : ι} (ha : a ∉ A) :
    ∑ c, weight (toReal (sect F T c)) a ≤ ∑ u, weight (toReal (sect F (T ∪ A) u)) a := by
  have h1 : ∀ c, weight (toReal (sect F T c)) a * 2 ^ Fintype.card ι ≤
      ∑ c', weight (toReal (sect F (T ∪ A) (glue T c c'))) a := fun c => by
    have := weight_le_avg_restrict (toReal (sect F T c)) A ha
    convert this using 3 with c'
    rw [← sect_sect]
    rfl
  have h3 := sum_le_sum fun c (_ : c ∈ univ) => h1 c
  rw [sum_sum_glue T (fun u => weight (toReal (sect F (T ∪ A) u)) a), ← sum_mul] at h3
  nlinarith [two_pow_card_pos (ι := ι)]

lemma potential_eq_sum (g : (ι → ℤˣ) → ℤˣ) {Y : Finset ι} (hY : relSet g ⊆ Y) :
    potential (toReal g) = ∑ a ∈ Y, weight (toReal g) a := by
  rw [potential]
  refine (sum_subset (subset_univ Y) fun a _ haY => weight_toReal_of_notMem ?_).symm
  exact fun h => haY (hY h)

/-- The bound on one restriction behind (15). -/
lemma per_restriction_bound {e : ℕ} (he : 2 ≤ e) {F : (ι → ℤˣ) → ℤˣ} {T I L L0 : Finset ι}
    (hL : ∀ U : Finset ι, U.card = e → (∃ c, fourier (toReal (sect F T c)) U ≠ 0) →
      U ⊆ Yset F T → Disjoint U I → U ⊆ L)
    (hL0c : (L0.card : ℝ) ≤ R e - 5) (c : ι → ℤˣ)
    (hg : DegLE (toReal (sect F T c)) e) :
    2 ^ e * (potential (toReal (sect F (T ∪ I) c)) -
      2 / 5 * ∑ a ∈ L \ L0, weight (toReal (sect F (T ∪ I) c)) a) ≤
      (R e - 2) * ncI (toReal (sect F T c)) := by
  set g := sect F T c with hgdef
  set H := sect F (T ∪ I) c with hHdef
  have hHg : H = sect g I c := sect_union F T I c
  have hH : DegLE (toReal H) e := by rw [hHg]; exact degLE_sect_of_degLE hg I c
  have hRe5 : (5 : ℝ) ≤ R e := by
    have := (L0.card).cast_nonneg (α := ℝ)
    linarith
  have hsum0 : 0 ≤ ∑ a ∈ L \ L0, weight (toReal H) a := sum_nonneg fun a _ => weight_nonneg _ _
  rcases (relSet H).eq_empty_or_nonempty with h0 | ⟨y0, hy0⟩
  · have hpot : potential (toReal H) = 0 := by
      rw [potential_eq_sum H (Y := ∅) (by rw [h0]), sum_empty]
    have hw : ∑ a ∈ L \ L0, weight (toReal H) a = 0 :=
      sum_eq_zero fun a _ => weight_toReal_of_notMem (by rw [h0]; exact notMem_empty a)
    rw [hpot, hw]
    have := ncI_nonneg (toReal g)
    nlinarith
  have hncI : ncI (toReal g) = 1 :=
    ncI_toReal_of_mem (relSet_sect_subset_self g I c (hHg ▸ hy0))
  rw [hncI, mul_one]
  by_cases hlow : ∃ y ∈ relSet H, localDeg (toReal H) y < e
  · obtain ⟨y, hy, hly⟩ := hlow
    have := two_unit_gap H he hH hy hly
    nlinarith [pow_pos (two_pos (α := ℝ)) e]
  push Not at hlow
  have hall : ∀ y ∈ relSet H, localDeg (toReal H) y = e := fun y hy =>
    le_antisymm (localDeg_le_of_degLE hH y) (hlow y hy)
  have hpot : (2 : ℝ) ^ e * potential (toReal H) = (relSet H).card := by
    rw [← spot_eq_mul_potential hH, spot_eq_card_relSet H hall]
  have hRL : relSet H ⊆ L := by
    intro y hy
    obtain ⟨U, hyU, hU, hUc⟩ := exists_localDeg_eq ((occurs_toReal_iff H y).mpr hy)
    rw [hall y hy] at hUc
    have hUH : U ⊆ relSet H := fun a ha => mem_relSet_of_fourier hU ha
    have hUY' : U ⊆ Yset F (T ∪ I) := hUH.trans (relSet_sect_subset F (T ∪ I) c)
    have hUI : Disjoint U I := by
      rw [disjoint_left]
      intro a haU haI
      have := hUY' haU
      simp only [Yset, mem_sdiff, mem_union] at this
      exact this.2 (Or.inr haI)
    have hUY : U ⊆ Yset F T := by
      intro a haU
      have := hUY' haU
      simp only [Yset, mem_sdiff, mem_union] at this ⊢
      exact ⟨this.1, fun h => this.2 (Or.inl h)⟩
    have hU' : fourier (toReal g) U ≠ 0 := by
      rwa [hHg, fourier_sect_top g hg I c hUc hUI] at hU
    exact hL U hUc ⟨c, hU'⟩ hUY hUI hyU
  have hw : (2 : ℝ) ^ e * ∑ a ∈ L \ L0, weight (toReal H) a = ((L \ L0) ∩ relSet H).card := by
    have : ∑ a ∈ L \ L0, weight (toReal H) a =
        ∑ a ∈ L \ L0, if a ∈ relSet H then (1 / 2 : ℝ) ^ e else 0 := by
      refine sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · rw [weight_of_occurs ((occurs_toReal_iff H a).mpr ha), hall a ha]
      · exact weight_toReal_of_notMem ha
    rw [this, ← sum_filter, sum_const, filter_mem_eq_inter, nsmul_eq_mul, mul_left_comm,
      ← mul_pow]
    norm_num
  have hcardR : ((relSet H).card : ℝ) ≤ R e := by exact_mod_cast card_relSet_le_R H hH
  have hcap : ((relSet H).card : ℝ) ≤ ((L \ L0) ∩ relSet H).card + L0.card := by
    have : relSet H ⊆ ((L \ L0) ∩ relSet H) ∪ L0 := by
      intro y hy
      by_cases hy0 : y ∈ L0
      · exact mem_union_right _ hy0
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hRL hy, hy0⟩, hy⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have : (2 : ℝ) ^ e * (potential (toReal H) - 2 / 5 * ∑ a ∈ L \ L0, weight (toReal H) a) =
      (relSet H).card - 2 / 5 * ((L \ L0) ∩ relSet H).card := by
    rw [← hpot, ← hw]
    ring
  rw [this]
  linarith

/-- **(15)**: `∑_{a ∈ L₀} (W_a - 1) ≤ 2^j δ V_j` for `L₀ ⊆ L` with `|L₀| ≤ R_e - 5`. -/
lemma step15 {k j e : ℕ} (hej : e + j = k + 1) (he : 3 ≤ e)
    {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good (k + 1) j F T) (hM : 0 < Mx (k + 1) j)
    (hD : Dich (k + 1) e F T) {L0 : Finset ι} (hL0 : L0 ⊆ Lset (k + 1) e F T)
    (hL0c : (L0.card : ℝ) ≤ R e - 5) :
    ∑ a ∈ L0, (Wv (k + 1) F T a - 1) ≤ 2 ^ j * dl F T * Vv (k + 1) j := by
  set d := k + 1 with hd
  set I := Iset d F T with hI
  set L := Lset d e F T with hL
  have hadm : Adm d e F T := h.adm' hej
  have hIY : I ⊆ Yset F T := Iset_subset d F T
  have hLY : L ⊆ Yset F T := Lset_subset d e F T
  have hLI : Disjoint L I := disjoint_Lset_Iset d e F T
  have hW1 : ∀ a ∈ Yset F T, 1 ≤ Wv d F T a := fun a ha => one_le_Wv hadm ha
  set coef : ι → ℝ := fun a => (if a ∈ I then 0 else 1) - (if a ∈ L \ L0 then 2 / 5 else 0)
    with hcoef
  have hcoef0 : ∀ a, 0 ≤ coef a := by
    intro a
    simp only [hcoef]
    by_cases haL : a ∈ L \ L0
    · have haI : a ∉ I := disjoint_left.mp hLI (mem_sdiff.mp haL).1
      rw [if_neg haI, if_pos haL]
      norm_num
    · rw [if_neg haL]
      split_ifs <;> norm_num
  -- the averaged bound behind (15)
  set H := fun u => sect F (T ∪ I) u with hH
  have hXW : ∀ a ∈ Yset F T, coef a * Wv d F T a ≤
      coef a * (2 ^ d * ((∑ u, weight (toReal (H u)) a) / 2 ^ Fintype.card ι)) := by
    intro a ha
    by_cases haI : a ∈ I
    · have haL : a ∉ L \ L0 := fun h' => disjoint_left.mp hLI (mem_sdiff.mp h').1 haI
      simp only [hcoef, if_pos haI, if_neg haL, sub_zero, zero_mul, le_refl]
    · refine mul_le_mul_of_nonneg_left ?_ (hcoef0 a)
      rw [Wv, avgW]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right (sum_weight_sect_le F T I haI) (by positivity)
  have hrow : ∀ u, ∑ a ∈ Yset F T, coef a * weight (toReal (H u)) a =
      potential (toReal (H u)) - 2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a := by
    intro u
    have hR : relSet (H u) ⊆ Yset F T \ I := by
      intro a ha
      have := relSet_sect_subset F (T ∪ I) u ha
      simp only [Yset, mem_sdiff, mem_union] at this ⊢
      exact ⟨⟨this.1, fun h' => this.2 (Or.inl h')⟩, fun h' => this.2 (Or.inr h')⟩
    rw [potential_eq_sum (H u) hR]
    have h1 : ∑ a ∈ Yset F T \ I, weight (toReal (H u)) a =
        ∑ a ∈ Yset F T, (if a ∈ I then 0 else 1) * weight (toReal (H u)) a := by
      simp only [ite_mul, zero_mul, one_mul]
      rw [sum_ite, sum_const_zero, zero_add]
      congr 1
      ext a
      simp [mem_sdiff, mem_filter]
    have h2 : ∑ a ∈ L \ L0, weight (toReal (H u)) a =
        ∑ a ∈ Yset F T, (if a ∈ L \ L0 then 1 else 0) * weight (toReal (H u)) a := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      congr 1
      ext a
      simp only [mem_filter]
      exact ⟨fun h' => ⟨hLY (mem_sdiff.mp h').1, h'⟩, fun h' => h'.2⟩
    rw [h1, h2, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [hcoef]
    split_ifs <;> ring
  have hper : ∀ u, 2 ^ e * (potential (toReal (H u)) -
      2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a) ≤ (R e - 2) * ncI (toReal (sect F T u)) :=
    fun u => per_restriction_bound (by omega) (fun U hUc ⟨c, hc⟩ hUY hUI => fun a haU =>
      mem_Lset.mpr ⟨U, ⟨hUY, hUc, c, hc⟩, hUI, haU⟩) hL0c u (hadm.2.2 u)
  have hkey : ∑ a ∈ Yset F T, coef a * Wv d F T a ≤ 2 ^ j * dl F T * (R e - 2) := by
    refine (sum_le_sum hXW).trans ?_
    have h2 : (2 : ℝ) ^ d = 2 ^ j * 2 ^ e := by rw [← pow_add]; congr 1; omega
    have hsum : ∑ a ∈ Yset F T, coef a * (2 ^ d * ((∑ u, weight (toReal (H u)) a) /
        2 ^ Fintype.card ι)) = 2 ^ j / 2 ^ Fintype.card ι * ∑ u, 2 ^ e *
          (potential (toReal (H u)) - 2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a) := by
      have hr : ∀ u, 2 ^ e * (potential (toReal (H u)) -
          2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a) =
          ∑ a ∈ Yset F T, 2 ^ e * (coef a * weight (toReal (H u)) a) := fun u => by
        rw [← hrow u, mul_sum]
      simp_rw [hr]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum, ← mul_sum, h2]
      ring
    rw [hsum, dl]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => hper u) (by positivity)).trans
      (le_of_eq ?_)
    rw [← mul_sum]
    ring
  have hpt : ∀ a ∈ Yset F T, 2 + 2 * (if a ∈ L0 then Wv d F T a - 1 else 0) ≤
      coef a * Wv d F T a + Wv d F T a := by
    intro a ha
    have hW := hW1 a ha
    simp only [hcoef]
    by_cases haI : a ∈ I
    · have haL : a ∉ L := fun h' => disjoint_left.mp hLI h' haI
      have haL0 : a ∉ L0 := fun h' => haL (hL0 h')
      have haLL : a ∉ L \ L0 := fun h' => haL (mem_sdiff.mp h').1
      rw [if_pos haI, if_neg haLL, if_neg haL0]
      have := (mem_Iset.mp haI).2
      linarith
    · rw [if_neg haI]
      by_cases haL0 : a ∈ L0
      · have haLL : a ∉ L \ L0 := fun h' => (mem_sdiff.mp h').2 haL0
        rw [if_neg haLL, if_pos haL0]
        linarith
      · rw [if_neg haL0]
        by_cases haL : a ∈ L
        · rw [if_pos (mem_sdiff.mpr ⟨haL, haL0⟩)]
          have := hD.five_fourths haL
          linarith
        · rw [if_neg (fun h' => haL (mem_sdiff.mp h').1)]
          linarith
  have hsumW := sum_Wv_le hadm (by omega : e ≤ d)
  rw [show d - e = j by omega] at hsumW
  have hcardY := h.card_Y hM
  have hL0Y : L0 ⊆ Yset F T := hL0.trans hLY
  have hlhs : ∑ a ∈ Yset F T, (2 + 2 * (if a ∈ L0 then Wv d F T a - 1 else 0)) =
      2 * (Yset F T).card + 2 * ∑ a ∈ L0, (Wv d F T a - 1) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter]
    rw [filter_mem_eq_inter, inter_eq_right.mpr hL0Y]
    ring
  have htot := sum_le_sum hpt
  rw [hlhs, sum_add_distrib] at htot
  rw [Vv, show d - j = e by omega]
  nlinarith

/-! ### Functions read through an injection of coordinates -/

section Pull

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `y ↦ y ∘ e`. -/
def pull (e : ι → κ) (y : κ → ℤˣ) : ι → ℤˣ := fun i => y (e i)

lemma chi_pull (e : ι → κ) (he : Function.Injective e) (S : Finset ι) (y : κ → ℤˣ) :
    chi S (pull e y) = chi (S.map ⟨e, he⟩) y := by
  rw [chi, chi, prod_map]
  rfl

lemma fourier_pull_eq (e : ι → κ) (he : Function.Injective e) (ψ : (ι → ℤˣ) → ℝ)
    (U : Finset κ) :
    fourier (fun y => ψ (pull e y)) U =
      ∑ S ∈ univ.filter (fun S : Finset ι => S.map ⟨e, he⟩ = U), fourier ψ S :=
  fourier_eq_sum_of_eq univ (fourier ψ) (fun S => S.map ⟨e, he⟩) (fun y => by
    rw [fourier_expansion ψ (pull e y)]
    exact sum_congr rfl fun S _ => by rw [chi_pull e he]) U

lemma fourier_pull_map (e : ι → κ) (he : Function.Injective e) (ψ : (ι → ℤˣ) → ℝ)
    (S : Finset ι) : fourier (fun y => ψ (pull e y)) (S.map ⟨e, he⟩) = fourier ψ S := by
  rw [fourier_pull_eq e he]
  have : univ.filter (fun S' : Finset ι => S'.map ⟨e, he⟩ = S.map ⟨e, he⟩) = {S} := by
    ext S'
    simp [map_inj]
  rw [this, sum_singleton]

lemma exists_of_fourier_pull_ne_zero (e : ι → κ) (he : Function.Injective e)
    {ψ : (ι → ℤˣ) → ℝ} {U : Finset κ} (h : fourier (fun y => ψ (pull e y)) U ≠ 0) :
    ∃ S, S.map ⟨e, he⟩ = U ∧ fourier ψ S ≠ 0 := by
  rw [fourier_pull_eq e he] at h
  obtain ⟨S, hS, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨S, (mem_filter.mp hS).2, hne⟩

lemma degLE_pull (e : ι → κ) (he : Function.Injective e) {ψ : (ι → ℤˣ) → ℝ} {m : ℕ}
    (hψ : DegLE ψ m) : DegLE (fun y => ψ (pull e y)) m := by
  intro U hU
  by_contra hne
  obtain ⟨S, rfl, hS⟩ := exists_of_fourier_pull_ne_zero e he hne
  rw [card_map] at hU
  exact hS (hψ S hU)

lemma occurs_pull_iff (e : ι → κ) (he : Function.Injective e) (ψ : (ι → ℤˣ) → ℝ) (i : ι) :
    Occurs (fun y => ψ (pull e y)) (e i) ↔ Occurs ψ i := by
  constructor
  · rintro ⟨U, hiU, hU⟩
    obtain ⟨S, rfl, hS⟩ := exists_of_fourier_pull_ne_zero e he hU
    exact ⟨S, (mem_map' ⟨e, he⟩).mp hiU, hS⟩
  · rintro ⟨S, hiS, hS⟩
    exact ⟨S.map ⟨e, he⟩, (mem_map' ⟨e, he⟩).mpr hiS, by rwa [fourier_pull_map e he]⟩

lemma not_occurs_pull (e : ι → κ) (he : Function.Injective e) (ψ : (ι → ℤˣ) → ℝ) {k : κ}
    (hk : ∀ i, e i ≠ k) : ¬ Occurs (fun y => ψ (pull e y)) k := by
  rintro ⟨U, hkU, hU⟩
  obtain ⟨S, rfl, -⟩ := exists_of_fourier_pull_ne_zero e he hU
  obtain ⟨i, -, hi⟩ := mem_map.mp hkU
  exact hk i hi

lemma localDeg_pull (e : ι → κ) (he : Function.Injective e) (ψ : (ι → ℤˣ) → ℝ) (i : ι) :
    localDeg (fun y => ψ (pull e y)) (e i) = localDeg ψ i := by
  apply le_antisymm
  · refine localDeg_le fun U hiU hU => ?_
    obtain ⟨S, rfl, hS⟩ := exists_of_fourier_pull_ne_zero e he hU
    rw [card_map]
    exact le_localDeg ((mem_map' ⟨e, he⟩).mp hiU) hS
  · refine localDeg_le fun S hiS hS => ?_
    rw [← card_map ⟨e, he⟩]
    exact le_localDeg ((mem_map' ⟨e, he⟩).mpr hiS) (by rwa [fourier_pull_map e he])

lemma weight_toReal_pull (e : ι → κ) (he : Function.Injective e) (g : (ι → ℤˣ) → ℤˣ) (i : ι) :
    weight (toReal (fun y => g (pull e y))) (e i) = weight (toReal g) i := by
  show weight (fun y => toReal g (pull e y)) (e i) = weight (toReal g) i
  by_cases h : Occurs (toReal g) i
  · rw [weight_of_occurs ((occurs_pull_iff e he _ i).mpr h), weight_of_occurs h,
      localDeg_pull e he]
  · rw [weight_of_not_occurs (fun h' => h ((occurs_pull_iff e he _ i).mp h')),
      weight_of_not_occurs h]

lemma weight_toReal_pull_of_notMem (e : ι → κ) (he : Function.Injective e)
    (g : (ι → ℤˣ) → ℤˣ) {k : κ} (hk : ∀ i, e i ≠ k) :
    weight (toReal (fun y => g (pull e y))) k = 0 :=
  weight_of_not_occurs (not_occurs_pull e he (toReal g) hk)

lemma mem_relSet_pull (e : ι → κ) (he : Function.Injective e) (g : (ι → ℤˣ) → ℤˣ) (i : ι) :
    e i ∈ relSet (fun y => g (pull e y)) ↔ i ∈ relSet g := by
  rw [← occurs_toReal_iff, ← occurs_toReal_iff]
  exact occurs_pull_iff e he (toReal g) i

lemma notMem_relSet_pull (e : ι → κ) (he : Function.Injective e) (g : (ι → ℤˣ) → ℤˣ)
    {k : κ} (hk : ∀ i, e i ≠ k) : k ∉ relSet (fun y => g (pull e y)) := by
  rw [← occurs_toReal_iff]
  exact not_occurs_pull e he (toReal g) hk

lemma ncI_pull (e : ι → κ) (he : Function.Injective e) (g : (ι → ℤˣ) → ℤˣ) :
    ncI (toReal (fun y => g (pull e y))) = ncI (toReal g) := by
  rcases (relSet g).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
  · rw [ncI_toReal_of_empty h0, ncI_toReal_of_empty]
    rw [eq_empty_iff_forall_notMem]
    intro k hk
    by_cases h : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := h
      rw [mem_relSet_pull e he, h0] at hk
      exact notMem_empty i hk
    · push Not at h
      exact notMem_relSet_pull e he g h hk
  · rw [ncI_toReal_of_mem hi, ncI_toReal_of_mem ((mem_relSet_pull e he g i).mpr hi)]

lemma degLE_toReal_pull (e : ι → κ) (he : Function.Injective e) {g : (ι → ℤˣ) → ℤˣ} {m : ℕ}
    (hg : DegLE (toReal g) m) : DegLE (toReal (fun y => g (pull e y))) m :=
  degLE_pull e he hg

end Pull

/-! ### The construction of (7) with the indices of `T` fixed -/

/-- The fixed indices of the construction: `T` and the copies of `T ∩ V`. -/
def dblT (T V : Finset ι) : Finset (ι ⊕ V) := T.disjSum (T.subtype (· ∈ V))

lemma inl_mem_dblT {T V : Finset ι} {i : ι} : (Sum.inl i : ι ⊕ V) ∈ dblT T V ↔ i ∈ T := by
  simp [dblT]

lemma inr_mem_dblT {T V : Finset ι} {v : V} :
    (Sum.inr v : ι ⊕ V) ∈ dblT T V ↔ (v : ι) ∈ T := by
  simp [dblT]

lemma glue_dblT_inl {T V : Finset ι} (w y : ι ⊕ V → ℤˣ) (i : ι) :
    glue (dblT T V) w y (Sum.inl i) = glue T (pull Sum.inl w) (pull Sum.inl y) i := by
  simp only [glue, pull, inl_mem_dblT]

lemma neg_units_eq_iff_ne (u s : ℤˣ) : -u = s ↔ u ≠ s := by
  rw [Int.units_ne_iff_eq_neg, neg_eq_iff_eq_neg]

lemma dblIdx_of_mem {V : Finset ι} {i : ι} (hi : i ∈ V) : dblIdx V i = Sum.inr ⟨i, hi⟩ := by
  rw [dblIdx_apply, dif_pos hi]

lemma dblIdx_of_notMem {V : Finset ι} {i : ι} (hi : i ∉ V) : dblIdx V i = Sum.inl i := by
  rw [dblIdx_apply, dif_neg hi]

lemma dblIdx_ne_inl {V : Finset ι} {i : ι} (hi : i ∈ V) (i' : ι) :
    dblIdx V i' ≠ Sum.inl i := by
  by_cases hi' : i' ∈ V
  · rw [dblIdx_of_mem hi']
    exact Sum.inr_ne_inl
  · rw [dblIdx_of_notMem hi']
    intro h
    exact hi' (Sum.inl_injective h ▸ hi)

section DblSect

variable (F : (ι → ℤˣ) → ℤˣ) {p q : ι} {s : ℤˣ} {T V : Finset ι}

lemma sect_dbl_of_eq (hp : p ∈ T) (hq : q ∈ T) {w : ι ⊕ V → ℤˣ}
    (hw : w (Sum.inl p) * w (Sum.inl q) = s) :
    sect (dbl p q s V F) (dblT T V) w = fun y => sect F T (pull Sum.inl w) (pull Sum.inl y) := by
  funext y
  have hside : glue (dblT T V) w y (Sum.inl p) * glue (dblT T V) w y (Sum.inl q) = s := by
    rw [glue_dblT_inl, glue_dblT_inl]
    simpa [glue, pull, hp, hq] using hw
  simp only [sect]
  rw [dbl_of_mul_eq F hside]
  congr 1
  funext i
  exact glue_dblT_inl w y i

lemma otherPt_glue_dblT (hp : p ∈ T) (w y : ι ⊕ V → ℤˣ) :
    otherPt p V (glue (dblT T V) w y) = glue T (otherPt p V w) (pull (dblIdx V) y) := by
  funext i
  by_cases hiV : i ∈ V
  · rw [otherPt_of_mem p _ hiV]
    by_cases hiT : i ∈ T
    · simp [glue, inr_mem_dblT, hiT, otherPt_of_mem p w hiV]
    · simp [glue, inr_mem_dblT, hiT, pull, dblIdx_of_mem hiV]
  · by_cases hip : i = p
    · subst hip
      rw [otherPt_self hiV]
      simp [glue, inl_mem_dblT, hp, otherPt_self hiV]
    · rw [otherPt_of_notMem _ hiV hip]
      by_cases hiT : i ∈ T
      · simp [glue, inl_mem_dblT, hiT, otherPt_of_notMem w hiV hip]
      · simp [glue, inl_mem_dblT, hiT, pull, dblIdx_of_notMem hiV]

lemma sect_dbl_of_ne (hp : p ∈ T) (hq : q ∈ T) {w : ι ⊕ V → ℤˣ}
    (hw : w (Sum.inl p) * w (Sum.inl q) ≠ s) :
    sect (dbl p q s V F) (dblT T V) w =
      fun y => sect F T (otherPt p V w) (pull (dblIdx V) y) := by
  funext y
  have hside : glue (dblT T V) w y (Sum.inl p) * glue (dblT T V) w y (Sum.inl q) ≠ s := by
    rw [glue_dblT_inl, glue_dblT_inl]
    simpa [glue, pull, hp, hq] using hw
  simp only [sect]
  rw [dbl_of_mul_ne F hside, otherPt_glue_dblT hp]

lemma sum_sect_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (Φ : ((ι ⊕ V → ℤˣ) → ℤˣ) → ℝ) :
    ∑ w, Φ (sect (dbl p q s V F) (dblT T V) w) =
      2 ^ V.card * ∑ x : ι → ℤˣ, if x p * x q = s then
        Φ (fun y => sect F T x (pull Sum.inl y)) + Φ (fun y => sect F T x (pull (dblIdx V) y))
      else 0 := by
  have h1 : ∀ w : ι ⊕ V → ℤˣ, Φ (sect (dbl p q s V F) (dblT T V) w) =
      (if w (Sum.inl p) * w (Sum.inl q) = s then
        Φ (fun y => sect F T (pull Sum.inl w) (pull Sum.inl y)) else 0) +
      (if w (Sum.inl p) * w (Sum.inl q) = s then 0 else
        Φ (fun y => sect F T (otherPt p V w) (pull (dblIdx V) y))) := by
    intro w
    by_cases hw : w (Sum.inl p) * w (Sum.inl q) = s
    · rw [sect_dbl_of_eq F hp hq hw, if_pos hw, if_pos hw, add_zero]
    · rw [sect_dbl_of_ne F hp hq hw, if_neg hw, if_neg hw, zero_add]
  have h2 : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then
      Φ (fun y => sect F T (pull Sum.inl w) (pull Sum.inl y)) else 0) =
      2 ^ V.card * ∑ x : ι → ℤˣ, (if x p * x q = s then
        Φ (fun y => sect F T x (pull Sum.inl y)) else 0) :=
    sum_comp_inl_eq V (fun x => if x p * x q = s then
      Φ (fun y => sect F T x (pull Sum.inl y)) else 0)
  have h3 : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then 0 else
      Φ (fun y => sect F T (otherPt p V w) (pull (dblIdx V) y))) =
      ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then
        Φ (fun y => sect F T (pull Sum.inl w) (pull (dblIdx V) y)) else 0) := by
    refine (sum_otherPt_eq hpq hpV hqV (fun u x => if u = s then 0 else
      Φ (fun y => sect F T x (pull (dblIdx V) y)))).trans ?_
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w (Sum.inl p) * w (Sum.inl q) = s
    · have : -(w (Sum.inl p) * w (Sum.inl q)) ≠ s := by
        rw [Ne, neg_units_eq_iff_ne, not_not]
        exact hw
      show (if -(w (Sum.inl p) * w (Sum.inl q)) = s then 0 else _) = _
      rw [if_neg this, if_pos hw]
      rfl
    · have : -(w (Sum.inl p) * w (Sum.inl q)) = s := (neg_units_eq_iff_ne _ _).mpr hw
      show (if -(w (Sum.inl p) * w (Sum.inl q)) = s then 0 else _) = _
      rw [if_pos this, if_neg hw]
  have h4 : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then
      Φ (fun y => sect F T (pull Sum.inl w) (pull (dblIdx V) y)) else 0) =
      2 ^ V.card * ∑ x : ι → ℤˣ, (if x p * x q = s then
        Φ (fun y => sect F T x (pull (dblIdx V) y)) else 0) :=
    sum_comp_inl_eq V (fun x => if x p * x q = s then
      Φ (fun y => sect F T x (pull (dblIdx V) y)) else 0)
  rw [sum_congr rfl fun w _ => h1 w, sum_add_distrib, h2, h3, h4, ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

end DblSect

/-! ### Sides of an equation `x_p x_q = s` among the fixed indices -/

lemma mem_Yset_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} :
    a ∈ Yset F T ↔ ∃ c, a ∈ relSet (sect F T c) := by
  constructor
  · intro ha
    obtain ⟨haR, haT⟩ := mem_sdiff.mp ha
    obtain ⟨x, hx⟩ := mem_relSet.mp haR
    exact ⟨x, mem_relSet_sect_self haT hx⟩
  · rintro ⟨c, hc⟩
    exact relSet_sect_subset F T c hc

open Classical in
/-- The indices relevant in some restriction on the side `x_p x_q = s`. -/
noncomputable def Zs (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) : Finset ι :=
  univ.filter fun i => ∃ x : ι → ℤˣ, x p * x q = s ∧ i ∈ relSet (sect F T x)

open Classical in
lemma mem_Zs {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {i : ι} :
    i ∈ Zs F T p q s ↔ ∃ x : ι → ℤˣ, x p * x q = s ∧ i ∈ relSet (sect F T x) := by
  unfold Zs
  rw [mem_filter]
  exact and_iff_right (mem_univ i)

lemma Zs_subset (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) :
    Zs F T p q s ⊆ Yset F T := fun i hi => by
  obtain ⟨x, -, hx⟩ := mem_Zs.mp hi
  exact relSet_sect_subset F T x hx

lemma Yset_eq_union (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) :
    Yset F T = Zs F T p q 1 ∪ Zs F T p q (-1) := by
  ext i
  rw [mem_union, mem_Yset_iff, mem_Zs, mem_Zs]
  constructor
  · rintro ⟨c, hc⟩
    rcases Int.units_eq_one_or (c p * c q) with h | h
    · exact Or.inl ⟨c, h, hc⟩
    · exact Or.inr ⟨c, h, hc⟩
  · rintro (⟨c, -, hc⟩ | ⟨c, -, hc⟩) <;> exact ⟨c, hc⟩

lemma mem_relSet_onSide_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} (hpq : p ≠ q)
    (hp : p ∈ T) (hq : q ∈ T) (s : ℤˣ) {i : ι} (hiT : i ∉ T) :
    i ∈ relSet (onSide p q s F) ↔ i ∈ Zs F T p q s := by
  have hip : i ≠ p := fun h => hiT (h ▸ hp)
  have hiq : i ≠ q := fun h => hiT (h ▸ hq)
  rw [mem_relSet, isRel_onSide_iff F hpq s hip hiq, mem_Zs]
  constructor
  · rintro ⟨x, hx, hne⟩
    exact ⟨x, hx, mem_relSet_sect_self hiT hne⟩
  · rintro ⟨x, hx, hrel⟩
    obtain ⟨-, z, hz⟩ := mem_relSet_sect_iff.mp hrel
    refine ⟨glue T x z, ?_, hz⟩
    simpa [glue, hp, hq] using hx

lemma mem_onlyOn_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} (hpq : p ≠ q) (hp : p ∈ T)
    (hq : q ∈ T) (s : ℤˣ) {i : ι} (hiT : i ∉ T) :
    i ∈ onlyOn F p q s ↔ i ∈ Zs F T p q s ∧ i ∉ Zs F T p q (-s) := by
  have hip : i ≠ p := fun h => hiT (h ▸ hp)
  have hiq : i ≠ q := fun h => hiT (h ▸ hq)
  rw [← mem_relSet_onSide_iff hpq hp hq s hiT, ← mem_relSet_onSide_iff hpq hp hq (-s) hiT]
  simp [onlyOn, hip, hiq]

lemma notMem_Zs_of_mem {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {i : ι}
    (hi : i ∈ T) : i ∉ Zs F T p q s := fun h =>
  (mem_sdiff.mp (Zs_subset F T p q s h)).2 hi

/-- `h_s(a)`: the average weight of `a` in the restrictions on the side `x_p x_q = s`. -/
noncomputable def hside (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) (a : ι) : ℝ :=
  (∑ x : ι → ℤˣ, if x p * x q = s then weight (toReal (sect F T x)) a else 0) /
    2 ^ Fintype.card ι

lemma hside_nonneg (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) (a : ι) :
    0 ≤ hside F T p q s a :=
  div_nonneg (sum_nonneg fun x _ => by split_ifs <;> simp [weight_nonneg]) (by positivity)

lemma hside_eq_zero {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {a : ι}
    (ha : a ∉ Zs F T p q s) : hside F T p q s a = 0 := by
  rw [hside]
  refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero fun x _ => ?_))
  split_ifs with hx
  · exact weight_toReal_of_notMem fun h => ha (mem_Zs.mpr ⟨x, hx, h⟩)
  · rfl

lemma ite_side_split (u : ℤˣ) (A : ℝ) :
    A = (if u = 1 then A else 0) + (if u = -1 then A else 0) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [if_pos rfl, if_neg (units_ne_neg_self 1), add_zero]
  · rw [if_neg (neg_units_ne_self 1), if_pos rfl, zero_add]

lemma avgW_eq_hside (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (a : ι) :
    avgW F T a = hside F T p q 1 a + hside F T p q (-1) a := by
  rw [avgW, hside, hside, ← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => ite_side_split _ _

lemma dl_eq_sides (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) :
    dl F T = (∑ x : ι → ℤˣ, if x p * x q = 1 then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι +
      (∑ x : ι → ℤˣ, if x p * x q = -1 then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι := by
  rw [dl, ← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => ite_side_split _ _

section DblData

variable (F : (ι → ℤˣ) → ℤˣ) {p q : ι} {s : ℤˣ} {T V : Finset ι}

lemma Yset_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    Yset (dbl p q s V F) (dblT T V) =
      (Zs F T p q s).disjSum ((Zs F T p q s).subtype (· ∈ V)) := by
  ext k
  rw [mem_Yset_iff]
  rcases k with i | v
  · rw [inl_mem_disjSum, mem_Zs]
    constructor
    · rintro ⟨w, hw⟩
      by_cases hs : w (Sum.inl p) * w (Sum.inl q) = s
      · rw [sect_dbl_of_eq F hp hq hs] at hw
        exact ⟨pull Sum.inl w, hs, (mem_relSet_pull Sum.inl Sum.inl_injective _ i).mp hw⟩
      · rw [sect_dbl_of_ne F hp hq hs] at hw
        by_cases hiV : i ∈ V
        · exact absurd hw (notMem_relSet_pull (dblIdx V) (dblIdx V).injective _
            (dblIdx_ne_inl hiV))
        · rw [← dblIdx_of_notMem hiV] at hw
          refine ⟨otherPt p V w, ?_, (mem_relSet_pull (dblIdx V) (dblIdx V).injective _ i).mp hw⟩
          rw [otherPt_mul_otherPt hpq hpV hqV]
          exact (neg_units_eq_iff_ne _ _).mpr hs
    · rintro ⟨x, hx, hrel⟩
      refine ⟨Sum.elim x fun _ => 1, ?_⟩
      have hs : (Sum.elim x fun _ => 1 : ι ⊕ V → ℤˣ) (Sum.inl p) *
          (Sum.elim x fun _ => 1 : ι ⊕ V → ℤˣ) (Sum.inl q) = s := hx
      rw [sect_dbl_of_eq F hp hq hs]
      exact (mem_relSet_pull Sum.inl Sum.inl_injective (sect F T x) i).mpr hrel
  · rw [inr_mem_disjSum, mem_subtype, mem_Zs]
    constructor
    · rintro ⟨w, hw⟩
      by_cases hs : w (Sum.inl p) * w (Sum.inl q) = s
      · rw [sect_dbl_of_eq F hp hq hs] at hw
        exact absurd hw (notMem_relSet_pull Sum.inl Sum.inl_injective _
          fun i h => Sum.inl_ne_inr h)
      · rw [sect_dbl_of_ne F hp hq hs] at hw
        have hv : dblIdx V v = Sum.inr v := dblIdx_of_mem v.2
        rw [← hv] at hw
        refine ⟨otherPt p V w, ?_, (mem_relSet_pull (dblIdx V) (dblIdx V).injective _ v).mp hw⟩
        rw [otherPt_mul_otherPt hpq hpV hqV]
        exact (neg_units_eq_iff_ne _ _).mpr hs
    · rintro ⟨x, hx, hrel⟩
      refine ⟨Sum.elim (Function.update x p (-x p)) fun k => x k, ?_⟩
      have hs : (Sum.elim (Function.update x p (-x p)) fun k => x k : ι ⊕ V → ℤˣ) (Sum.inl p) *
          (Sum.elim (Function.update x p (-x p)) fun k => x k : ι ⊕ V → ℤˣ) (Sum.inl q) ≠ s := by
        rw [Sum.elim_inl, Sum.elim_inl, Function.update_self, Function.update_of_ne hpq.symm,
          neg_mul, hx]
        exact neg_units_ne_self s
      rw [sect_dbl_of_ne F hp hq hs, otherPt_elim hpV]
      have hv : dblIdx V v = Sum.inr v := dblIdx_of_mem v.2
      rw [← hv]
      exact (mem_relSet_pull (dblIdx V) (dblIdx V).injective (sect F T x) v).mpr hrel

lemma avgW_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (k : ι ⊕ V) :
    avgW (dbl p q s V F) (dblT T V) k =
      (∑ x : ι → ℤˣ, if x p * x q = s then
        weight (toReal (fun y => sect F T x (pull Sum.inl y))) k +
          weight (toReal (fun y => sect F T x (pull (dblIdx V) y))) k else 0) /
        2 ^ Fintype.card ι := by
  rw [avgW, sum_sect_dbl F hpq hp hq hpV hqV (fun g => weight (toReal g) k), Fintype.card_sum,
    Fintype.card_coe, pow_add]
  field_simp

lemma avgW_dbl_inl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (i : ι) :
    avgW (dbl p q s V F) (dblT T V) (Sum.inl i) =
      (if i ∈ V then 1 else 2) * hside F T p q s i := by
  rw [avgW_dbl F hpq hp hq hpV hqV, hside, mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h1 : weight (toReal (fun y : ι ⊕ V → ℤˣ => sect F T x (pull Sum.inl y))) (Sum.inl i) =
      weight (toReal (sect F T x)) i := weight_toReal_pull Sum.inl Sum.inl_injective _ i
  have h2 : weight (toReal (fun y => sect F T x (pull (dblIdx V) y))) (Sum.inl i) =
      if i ∈ V then 0 else weight (toReal (sect F T x)) i := by
    split_ifs with hiV
    · exact weight_toReal_pull_of_notMem (dblIdx V) (dblIdx V).injective _ (dblIdx_ne_inl hiV)
    · rw [← dblIdx_of_notMem hiV]
      exact weight_toReal_pull (dblIdx V) (dblIdx V).injective _ i
  rw [h1, h2]
  split_ifs <;> ring

lemma avgW_dbl_inr (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (v : V) :
    avgW (dbl p q s V F) (dblT T V) (Sum.inr v) = hside F T p q s v := by
  rw [avgW_dbl F hpq hp hq hpV hqV, hside]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h1 : weight (toReal (fun y : ι ⊕ V → ℤˣ => sect F T x (pull Sum.inl y))) (Sum.inr v) = 0 :=
    weight_toReal_pull_of_notMem Sum.inl Sum.inl_injective _ fun i h => Sum.inl_ne_inr h
  have h2 : weight (toReal (fun y => sect F T x (pull (dblIdx V) y))) (Sum.inr v) =
      weight (toReal (sect F T x)) v := by
    rw [← dblIdx_of_mem v.2]
    exact weight_toReal_pull (dblIdx V) (dblIdx V).injective _ v
  rw [h1, h2, zero_add]

lemma dl_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    dl (dbl p q s V F) (dblT T V) =
      2 * ((∑ x : ι → ℤˣ, if x p * x q = s then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι) := by
  rw [dl, sum_sect_dbl F hpq hp hq hpV hqV (fun g => ncI (toReal g)), Fintype.card_sum,
    Fintype.card_coe, pow_add]
  have : ∀ x : ι → ℤˣ, (if x p * x q = s then
      ncI (toReal fun y => sect F T x (pull Sum.inl y)) +
        ncI (toReal fun y => sect F T x (pull (dblIdx V) y)) else 0) =
      2 * (if x p * x q = s then ncI (toReal (sect F T x)) else 0) := fun x => by
    rw [ncI_pull (Sum.inl : ι → ι ⊕ V) Sum.inl_injective,
      ncI_pull (dblIdx V) (dblIdx V).injective]
    split_ifs <;> ring
  rw [sum_congr rfl fun x _ => this x, ← mul_sum]
  field_simp

end DblData

lemma adm_dbl {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) {p q : ι}
    (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (s : ℤˣ) (hne : (onlyOn F p q s).Nonempty) :
    Adm d e (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) := by
  have hpV := notMem_onlyOn_left F p q s
  refine ⟨degLE_dbl F h.1 hpq s hpV (notMem_onlyOn_right F p q s) (disjoint_onlyOn F p q s),
    (isMax_dbl F ⟨h.1, h.2.1⟩ hpq s hne).2, fun w => ?_⟩
  by_cases hw : w (Sum.inl p) * w (Sum.inl q) = s
  · rw [sect_dbl_of_eq F hp hq hw]
    exact degLE_toReal_pull Sum.inl Sum.inl_injective (h.2.2 _)
  · rw [sect_dbl_of_ne F hp hq hw]
    exact degLE_toReal_pull (dblIdx _) (dblIdx _).injective (h.2.2 _)

/-! ### The balance of weights on the two sides of an equation -/

lemma notMem_of_mem_Zs {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {i : ι}
    (hi : i ∈ Zs F T p q s) : i ∉ T :=
  (mem_sdiff.mp (Zs_subset F T p q s hi)).2

lemma Qv_dbl {d : ℕ} (F : (ι → ℤˣ) → ℤˣ) {p q : ι} (hpq : p ≠ q) {s : ℤˣ} {T V : Finset ι}
    (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    Qv d (dbl p q s V F) (dblT T V) =
      ∑ i ∈ Zs F T p q s, (2 ^ d * ((if i ∈ V then 1 else 2) * hside F T p q s i)) ^ 2 +
      ∑ i ∈ (Zs F T p q s).filter (· ∈ V), (2 ^ d * hside F T p q s i) ^ 2 := by
  rw [Qv, Yset_dbl F hpq hp hq hpV hqV, sum_disjSum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Wv, avgW_dbl_inl F hpq hp hq hpV hqV]
  · rw [← sum_subtype_eq_sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [Wv, avgW_dbl_inr F hpq hp hq hpV hqV]

lemma card_Yset_dbl (F : (ι → ℤˣ) → ℤˣ) {p q : ι} (hpq : p ≠ q) {s : ℤˣ} {T V : Finset ι}
    (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    (Yset (dbl p q s V F) (dblT T V)).card =
      (Zs F T p q s).card + ((Zs F T p q s).filter (· ∈ V)).card := by
  rw [Yset_dbl F hpq hp hq hpV hqV, card_disjSum, card_subtype]

lemma Qv_le_of_card {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    {κ : Type} [Fintype κ] [DecidableEq κ] {G : (κ → ℤˣ) → ℤˣ} {U : Finset κ}
    (hadm : Adm d (d - j) G U) (hc : ((Yset G U).card : ℝ) = 2 ^ j * dl G U * Mx d j) :
    Qv d G U ≤ Qv d F T := by
  rcases (dl_nonneg G U).lt_or_eq with hpos | h0
  · refine h.qmax κ G U hadm ?_
    rw [ratio, hc, mul_div_cancel_left₀ _ (mul_pos (by positivity) hpos).ne']
  · rw [← h0, mul_zero, zero_mul, Nat.cast_eq_zero, card_eq_zero] at hc
    rw [Qv, hc, sum_empty]
    exact sum_nonneg fun a _ => sq_nonneg _

/-- If an index is relevant on only one side of `x_p x_q = σ`, the weights of the indices
relevant on both sides are balanced. -/
lemma balance {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hM : 0 < Mx d j) {p q : ι} (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) {σ : ℤˣ}
    (hV : (onlyOn F p q σ).Nonempty) {a : ι} (ha1 : a ∈ Zs F T p q 1)
    (ha2 : a ∈ Zs F T p q (-1)) :
    hside F T p q 1 a = hside F T p q (-1) a := by
  have hadm := h.adm
  have hmax : IsMax d F := ⟨hadm.1, hadm.2.1⟩
  have hcardV := card_onlyOn_eq F hmax hpq
  have hne : ∀ s : ℤˣ, (onlyOn F p q s).Nonempty := by
    intro s
    have h1 : 0 < (onlyOn F p q σ).card := card_pos.mpr hV
    rw [← card_pos]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or s with rfl | rfl <;> omega
  have hpV : ∀ s, p ∉ onlyOn F p q s := fun s => notMem_onlyOn_left F p q s
  have hqV : ∀ s, q ∉ onlyOn F p q s := fun s => notMem_onlyOn_right F p q s
  have hadmS : ∀ s, Adm d (d - j) (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) :=
    fun s => adm_dbl hadm hpq hp hq s (hne s)
  have hfilt : ∀ s : ℤˣ, (Zs F T p q s).filter (· ∈ onlyOn F p q s) =
      Zs F T p q s \ Zs F T p q (-s) := by
    intro s
    ext i
    rw [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hi, hiV⟩
      exact ⟨hi, ((mem_onlyOn_iff hpq hp hq s (notMem_of_mem_Zs hi)).mp hiV).2⟩
    · rintro ⟨hi, hi'⟩
      exact ⟨hi, (mem_onlyOn_iff hpq hp hq s (notMem_of_mem_Zs hi)).mpr ⟨hi, hi'⟩⟩
  have hcardS : ∀ s : ℤˣ,
      ((Yset (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s))).card : ℝ) =
        (Zs F T p q s).card + (Zs F T p q s \ Zs F T p q (-s)).card := by
    intro s
    rw [card_Yset_dbl F hpq hp hq (hpV s) (hqV s), hfilt s]
    push_cast
    ring
  have hsum : ((Yset (dbl p q 1 (onlyOn F p q 1) F) (dblT T (onlyOn F p q 1))).card : ℝ) +
      (Yset (dbl p q (-1) (onlyOn F p q (-1)) F) (dblT T (onlyOn F p q (-1)))).card =
        2 * (Yset F T).card := by
    rw [hcardS, hcardS, neg_neg, Yset_eq_union F T p q]
    have h1 := card_sdiff_add_card (Zs F T p q 1) (Zs F T p q (-1))
    have h2 := card_sdiff_add_card (Zs F T p q (-1)) (Zs F T p q 1)
    rw [union_comm] at h2
    have h1' : ((Zs F T p q 1 \ Zs F T p q (-1)).card : ℝ) + (Zs F T p q (-1)).card =
        (Zs F T p q 1 ∪ Zs F T p q (-1)).card := by exact_mod_cast h1
    have h2' : ((Zs F T p q (-1) \ Zs F T p q 1).card : ℝ) + (Zs F T p q 1).card =
        (Zs F T p q 1 ∪ Zs F T p q (-1)).card := by exact_mod_cast h2
    linarith
  have hdlS : ∀ s, dl (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) =
      2 * ((∑ x : ι → ℤˣ, if x p * x q = s then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι) :=
    fun s => dl_dbl F hpq hp hq (hpV s) (hqV s)
  have hdl := dl_eq_sides F T p q
  have hYF := h.card_Y hM
  have hle : ∀ s, ((Yset (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s))).card : ℝ) ≤
      2 ^ j * dl (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) * Mx d j :=
    fun s => card_Y_le (hadmS s)
  have heq : ∀ s, ((Yset (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s))).card : ℝ) =
      2 ^ j * dl (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) * Mx d j := by
    have h1 := hle 1
    have h2 := hle (-1)
    rw [hdlS] at h1 h2
    rw [hdl] at hYF
    intro s
    rw [hdlS]
    rcases Int.units_eq_one_or s with rfl | rfl <;> linarith
  have hQle : ∀ s, Qv d (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) ≤ Qv d F T :=
    fun s => Qv_le_of_card h (hadmS s) (heq s)
  have hQS : ∀ s, Qv d (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) =
      ∑ i ∈ Yset F T, ((2 ^ d * ((if i ∈ onlyOn F p q s then 1 else 2) * hside F T p q s i)) ^ 2 +
        if i ∈ onlyOn F p q s then (2 ^ d * hside F T p q s i) ^ 2 else 0) := by
    intro s
    rw [Qv_dbl F hpq hp hq (hpV s) (hqV s), sum_add_distrib]
    congr 1
    · exact sum_subset (Zs_subset F T p q s) fun i _ hi => by rw [hside_eq_zero hi]; ring
    · rw [sum_filter]
      exact sum_subset (Zs_subset F T p q s) fun i _ hi => by simp [hside_eq_zero hi]
  have hQF : Qv d F T =
      ∑ i ∈ Yset F T, (2 ^ d * (hside F T p q 1 i + hside F T p q (-1) i)) ^ 2 := by
    rw [Qv]
    refine sum_congr rfl fun i _ => ?_
    rw [Wv, avgW_eq_hside F T p q]
  set t : ι → ℝ := fun i =>
    ((2 ^ d * ((if i ∈ onlyOn F p q 1 then 1 else 2) * hside F T p q 1 i)) ^ 2 +
      if i ∈ onlyOn F p q 1 then (2 ^ d * hside F T p q 1 i) ^ 2 else 0) +
    ((2 ^ d * ((if i ∈ onlyOn F p q (-1) then 1 else 2) * hside F T p q (-1) i)) ^ 2 +
      if i ∈ onlyOn F p q (-1) then (2 ^ d * hside F T p q (-1) i) ^ 2 else 0) -
    2 * (2 ^ d * (hside F T p q 1 i + hside F T p q (-1) i)) ^ 2 with ht
  have hsumt : ∑ i ∈ Yset F T, t i ≤ 0 := by
    have h1 := hQle 1
    have h2 := hQle (-1)
    rw [hQS, hQF] at h1 h2
    simp only [ht]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    linarith
  have hpt : ∀ i ∈ Yset F T, t i = if i ∈ Zs F T p q 1 ∧ i ∈ Zs F T p q (-1) then
      2 * (2 ^ d) ^ 2 * (hside F T p q 1 i - hside F T p q (-1) i) ^ 2 else 0 := by
    intro i hi
    have hiT := (mem_sdiff.mp hi).2
    have hV1 := mem_onlyOn_iff (F := F) hpq hp hq 1 hiT
    have hV2 := mem_onlyOn_iff (F := F) hpq hp hq (-1) hiT
    rw [neg_neg] at hV2
    simp only [ht]
    by_cases h1 : i ∈ Zs F T p q 1 <;> by_cases h2 : i ∈ Zs F T p q (-1)
    · have n1 : i ∉ onlyOn F p q 1 := fun h' => (hV1.mp h').2 h2
      have n2 : i ∉ onlyOn F p q (-1) := fun h' => (hV2.mp h').2 h1
      simp only [n1, n2, h1, h2, and_self, ↓reduceIte]
      ring
    · have m1 : i ∈ onlyOn F p q 1 := hV1.mpr ⟨h1, h2⟩
      have n2 : i ∉ onlyOn F p q (-1) := fun h' => h2 (hV2.mp h').1
      simp only [m1, n2, h1, h2, and_false, ↓reduceIte]
      rw [hside_eq_zero h2]
      ring
    · have n1 : i ∉ onlyOn F p q 1 := fun h' => h1 (hV1.mp h').1
      have m2 : i ∈ onlyOn F p q (-1) := hV2.mpr ⟨h2, h1⟩
      simp only [n1, m2, h1, h2, false_and, ↓reduceIte]
      rw [hside_eq_zero h1]
      ring
    · have n1 : i ∉ onlyOn F p q 1 := fun h' => h1 (hV1.mp h').1
      have n2 : i ∉ onlyOn F p q (-1) := fun h' => h2 (hV2.mp h').1
      simp only [n1, n2, h1, h2, and_false, ↓reduceIte]
      rw [hside_eq_zero h1, hside_eq_zero h2]
      ring
  have ht0 : ∀ i ∈ Yset F T, 0 ≤ t i := fun i hi => by
    rw [hpt i hi]
    split_ifs <;> positivity
  have hzero := (sum_eq_zero_iff_of_nonneg ht0).mp (le_antisymm hsumt (sum_nonneg ht0)) a
    (Zs_subset F T p q 1 ha1)
  rw [hpt a (Zs_subset F T p q 1 ha1), if_pos ⟨ha1, ha2⟩] at hzero
  have hD : (0 : ℝ) < 2 * (2 ^ d) ^ 2 := by positivity
  have := (mul_eq_zero.mp hzero).resolve_left hD.ne'
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

/-! ### The coefficient of a top term as a function of the fixed signs -/

/-- `a_S(ε)`: the coefficient of `x^S` in the restriction `F_ε`. -/
noncomputable def coefFn (F : (ι → ℤˣ) → ℤˣ) (T S : Finset ι) (c : ι → ℤˣ) : ℝ :=
  fourier (toReal (sect F T c)) S

lemma coefFn_eq_sum (F : (ι → ℤˣ) → ℤˣ) {T S : Finset ι} (hST : Disjoint S T) (c : ι → ℤˣ) :
    coefFn F T S c =
      ∑ W : Finset ι, (if W ⊆ T then fourier (toReal F) (S ∪ W) else 0) * chi W c := by
  rw [coefFn, toReal_sect, fourier_comp_glue]
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_nbij' (fun U => U ∩ T) (fun W => S ∪ W) (fun U _ => ?_) (fun W hW => ?_)
    (fun U hU => ?_) (fun W hW => ?_) (fun U hU => ?_)
  · simp [inter_subset_right]
  · simp only [mem_filter, mem_univ, true_and] at hW ⊢
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hST, sdiff_eq_empty_iff_subset.mpr hW,
      union_empty]
  · simp only [mem_filter, mem_univ, true_and] at hU
    rw [← hU, sdiff_union_inter]
  · simp only [mem_filter, mem_univ, true_and] at hW
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hST, empty_union,
      inter_eq_left.mpr hW]
  · simp only [mem_filter, mem_univ, true_and] at hU
    rw [← hU, sdiff_union_inter]

lemma fourier_coefFn (F : (ι → ℤˣ) → ℤˣ) {T S : Finset ι} (hST : Disjoint S T) (W : Finset ι) :
    fourier (coefFn F T S) W = if W ⊆ T then fourier (toReal F) (S ∪ W) else 0 :=
  fourier_of_eq_sum (c := fun W => if W ⊆ T then fourier (toReal F) (S ∪ W) else 0)
    (coefFn_eq_sum F hST) W

lemma degLE_coefFn {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} (hF : DegLE (toReal F) d) {T S : Finset ι}
    (hST : Disjoint S T) (hS : S.card = e) (hej : e + j = d) : DegLE (coefFn F T S) j := by
  intro W hW
  rw [fourier_coefFn F hST]
  split_ifs with hWT
  · refine hF _ ?_
    rw [card_union_of_disjoint (disjoint_of_subset_right hWT hST)]
    omega
  · rfl

lemma chi_antipode (W : Finset ι) (x : ι → ℤˣ) :
    chi W (fun i => -x i) = (-1) ^ W.card * chi W x := by
  have h : ∀ i, sgn (-x i) = -1 * sgn (x i) := fun i => by rw [sgn_neg]; ring
  rw [chi, chi]
  simp_rw [h]
  rw [prod_mul_distrib, prod_const]

lemma coefFn_neg {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} (hF : IsMax d F) {T S : Finset ι}
    (hST : Disjoint S T) (hS : S.card = e) (hej : e + j = d) (x : ι → ℤˣ) :
    coefFn F T S (fun i => -x i) = (-1) ^ j * coefFn F T S x := by
  rw [coefFn_eq_sum F hST, coefFn_eq_sum F hST, mul_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [chi_antipode]
  split_ifs with hWT
  · by_cases h0 : fourier (toReal F) (S ∪ W) = 0
    · rw [h0]
      ring
    · have hpar := parity_of_maximizer hF.1 hF.2 h0
      rw [card_union_of_disjoint (disjoint_of_subset_right hWT hST)] at hpar
      have : (-1 : ℝ) ^ W.card = (-1) ^ j := by
        rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := j)]
        congr 1
        omega
      rw [this]
      ring
  · ring

lemma coefFn_congr (F : (ι → ℤˣ) → ℤˣ) (T S : Finset ι) {x y : ι → ℤˣ}
    (h : ∀ i ∈ T, x i = y i) : coefFn F T S x = coefFn F T S y := by
  rw [coefFn, coefFn, sect_eq_of_eqOn F T fun i hi => h i (mem_inter.mp hi).1]

lemma card_mul_le_sum_weight {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (hadm : Adm d e F T)
    {S : Finset ι} {a : ι} (ha : a ∈ S) (P : Finset (ι → ℤˣ))
    (hP : ∀ x ∈ P, coefFn F T S x ≠ 0) :
    (P.card : ℝ) * (1 / 2) ^ e ≤ ∑ x ∈ P, weight (toReal (sect F T x)) a := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => weight_ge_of_mem (hadm.2.2 x) (mem_relSet_of_fourier (hP x hx) ha)

lemma two_pow_mul_half_pow {d e j : ℕ} (hej : e + j = d) :
    (2 : ℝ) ^ d * (1 / 2) ^ e = 2 ^ j := by
  rw [← hej, pow_add, mul_right_comm, ← mul_pow]
  norm_num

lemma Wv_ge_of_support {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (hadm : Adm d e F T)
    (hej : e + j = d) {S : Finset ι} {a : ι} (ha : a ∈ S) (P : Finset (ι → ℤˣ))
    (hP : ∀ x ∈ P, coefFn F T S x ≠ 0) :
    2 ^ j * (P.card : ℝ) / 2 ^ Fintype.card ι ≤ Wv d F T a := by
  have h1 := card_mul_le_sum_weight hadm ha P hP
  have h2 : ∑ x ∈ P, weight (toReal (sect F T x)) a ≤ ∑ x, weight (toReal (sect F T x)) a :=
    sum_le_univ_sum_of_nonneg fun x => weight_nonneg _ a
  rw [Wv, avgW, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc 2 ^ j * (P.card : ℝ) = 2 ^ d * ((P.card : ℝ) * (1 / 2) ^ e) := by
        rw [← two_pow_mul_half_pow hej]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

lemma hside_ge_of_support {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (hadm : Adm d e F T)
    (hej : e + j = d) {S : Finset ι} {a : ι} (ha : a ∈ S) {p q : ι} {σ : ℤˣ}
    (P : Finset (ι → ℤˣ)) (hP : ∀ x ∈ P, coefFn F T S x ≠ 0) (hPσ : ∀ x ∈ P, x p * x q = σ) :
    2 ^ j * (P.card : ℝ) / 2 ^ Fintype.card ι ≤ 2 ^ d * hside F T p q σ a := by
  have h1 := card_mul_le_sum_weight hadm ha P hP
  have h2 : ∑ x ∈ P, weight (toReal (sect F T x)) a ≤
      ∑ x : ι → ℤˣ, if x p * x q = σ then weight (toReal (sect F T x)) a else 0 := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun x hx => mem_filter.mpr ⟨mem_univ x, hPσ x hx⟩) (fun x _ _ => weight_nonneg _ a)
  rw [hside, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc 2 ^ j * (P.card : ℝ) = 2 ^ d * ((P.card : ℝ) * (1 / 2) ^ e) := by
        rw [← two_pow_mul_half_pow hej]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

lemma Wv_eq_sides (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (σ : ℤˣ) (a : ι) :
    Wv d F T a = 2 ^ d * hside F T p q σ a + 2 ^ d * hside F T p q (-σ) a := by
  rw [Wv, avgW_eq_hside F T p q, mul_add]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rfl
  · rw [neg_neg, add_comm]

lemma sum_update_side {p q : ι} (hpq : p ≠ q) (s : ℤˣ) (Φ : (ι → ℤˣ) → ℝ) :
    ∑ c : ι → ℤˣ, Φ (Function.update c p (s * c q)) =
      2 * ∑ c : ι → ℤˣ, if c p * c q = s then Φ c else 0 := by
  have h1 : ∀ c : ι → ℤˣ, Φ (Function.update c p (s * c q)) =
      (if c p * c q = s then Φ c else 0) + (if c p * c q = s then 0 else Φ (flip p c)) := by
    intro c
    by_cases hc : c p * c q = s
    · rw [if_pos hc, if_pos hc, ← units_mul_eq_iff_eq_mul.mp hc,
        Function.update_eq_self, add_zero]
    · rw [if_neg hc, if_neg hc, zero_add, flip, units_mul_ne_iff_eq_neg_mul.mp hc,
        neg_mul, neg_neg]
  have h2 : ∑ c : ι → ℤˣ, (if c p * c q = s then 0 else Φ (flip p c)) =
      ∑ c : ι → ℤˣ, if c p * c q = s then Φ c else 0 := by
    refine Fintype.sum_equiv (flipEquiv p) _ _ fun c => ?_
    show (if c p * c q = s then 0 else Φ (flip p c)) =
      if flip p c p * flip p c q = s then Φ (flip p c) else 0
    have e1 : flip p c p = -c p := by simp [flip]
    have e2 : flip p c q = c q := by simp [flip, Function.update_of_ne hpq.symm]
    rw [e1, e2, neg_mul]
    by_cases hc : c p * c q = s
    · rw [if_pos hc, if_neg fun h => (neg_units_eq_iff_ne _ _).mp h hc]
    · rw [if_neg hc, if_pos ((neg_units_eq_iff_ne _ _).mpr hc)]
  rw [sum_congr rfl fun c _ => h1 c, sum_add_distrib, h2]
  ring

lemma sect_onSide (F : (ι → ℤˣ) → ℤˣ) {T : Finset ι} {p q : ι} (hp : p ∈ T) (hq : q ∈ T)
    (s : ℤˣ) (c : ι → ℤˣ) :
    sect (onSide p q s F) T c = sect F T (Function.update c p (s * c q)) := by
  funext y
  simp only [sect, onSide]
  congr 1
  funext i
  by_cases hip : i = p
  · subst hip
    simp [glue, hp, hq]
  · by_cases hiT : i ∈ T
    · simp [glue, hiT, Function.update_of_ne hip, hq]
    · simp [glue, hiT, Function.update_of_ne hip]

/-- **(6)** on one side of an equation: an index relevant there has weight at least `1/2`. -/
lemma hside_ge_of_mem {d : ℕ} {F : (ι → ℤˣ) → ℤˣ} (hF : DegLE (toReal F) d) {T : Finset ι}
    {p q : ι} (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) {s : ℤˣ} {a : ι}
    (ha : a ∈ Zs F T p q s) : 1 / 2 ≤ 2 ^ d * hside F T p q s a := by
  have haT := notMem_of_mem_Zs ha
  have haG := (mem_relSet_onSide_iff hpq hp hq s haT).mpr ha
  have hG : DegLE (toReal (onSide p q s F)) d :=
    hF.comp_of_degLE_chi (fun x => Function.update x p (s * x q)) (degLE_chi_update p q s)
  have hw := weight_ge_of_mem hG haG
  have h6 := weight_le_avg_restrict (toReal (onSide p q s F)) T haT
  have hsum : ∑ c : ι → ℤˣ, weight (fun x => toReal (onSide p q s F) (glue T c x)) a =
      2 * ∑ c : ι → ℤˣ, if c p * c q = s then weight (toReal (sect F T c)) a else 0 := by
    rw [← sum_update_side hpq s (fun c => weight (toReal (sect F T c)) a)]
    refine sum_congr rfl fun c _ => ?_
    rw [← sect_onSide F hp hq s c]
    rfl
  rw [hsum] at h6
  have hA := (mul_le_mul_of_nonneg_right hw (by positivity :
    (0 : ℝ) ≤ 2 ^ Fintype.card ι)).trans h6
  have h3 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 ^ d)
  have h2d : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc, h2d, one_mul] at h3
  rw [hside, mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith

/-! ### Flats from minimal supports -/

lemma flat_of_minSupport [Nonempty ι] {j : ℕ} {φ : (ι → ℤˣ) → ℝ} (hφ : DegLE φ j)
    (hmin : 2 ^ j * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι)
    (hpar : ∀ x, φ (fun i => -x i) ≠ 0 ↔ φ x ≠ 0) :
    IsFlat (univ.filter fun x => φ x ≠ 0) ∧ eqCount (univ.filter fun x => φ x ≠ 0) = j := by
  obtain ⟨c0, Bs, ε, rep, C, hC, -, -, -, hφeq⟩ := minSupport_structure_of_parity hφ hmin hpar
  set FB := univ.filter fun x => φ x ≠ 0 with hFB
  have hmem : ∀ x, x ∈ FB ↔ InBlockFlat ∅ c0 Bs ε x := by
    intro x
    rw [hFB, mem_filter, hφeq x]
    simp only [mem_univ, true_and]
    split_ifs with h
    · simp only [h, iff_true]
      exact mul_ne_zero hC (prod_ne_zero_iff.mpr fun B _ => pow_ne_zero _ (sgn_ne_zero _))
    · simp [h]
  have hcard : FB.card ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hmin
    have : 0 < 2 ^ Fintype.card ι := by positivity
    omega
  obtain ⟨x0, hx0⟩ := card_ne_zero.mp hcard
  have hlink : ∀ B ∈ Bs, ∀ i ∈ B, ∀ i' ∈ B, Linked FB i i' := by
    intro B hB i hi i' hi' x hx y hy
    have h1 := ((hmem x).mp hx).2 B hB i hi i' hi'
    have h2 := ((hmem y).mp hy).2 B hB i hi i' hi'
    rw [units_mul_eq_mul_iff] at h1 h2
    rw [← h1, ← h2]
  have hhull : hull FB ⊆ FB := by
    intro z hz
    rw [hmem]
    refine ⟨fun i hi => absurd hi (notMem_empty i), fun B hB i hi i' hi' => ?_⟩
    have h1 := mem_hull.mp hz i i' (hlink B hB i hi i' hi') x0 hx0
    have h2 := ((hmem x0).mp hx0).2 B hB i hi i' hi'
    rw [units_mul_eq_mul_iff] at h2 ⊢
    rw [h2, h1]
  have hflat : IsFlat FB := ⟨⟨x0, hx0⟩, Subset.antisymm hhull (subset_hull FB)⟩
  refine ⟨hflat, ?_⟩
  have h1 := card_hull_mul hflat.1
  rw [hflat.2] at h1
  have hpos : 0 < FB.card := Nat.pos_of_ne_zero hcard
  have h2 : 2 ^ eqCount FB = 2 ^ j := by
    have h3 := h1.trans hmin.symm
    rw [mul_comm (2 ^ j)] at h3
    exact Nat.eq_of_mul_eq_mul_left hpos h3
  exact Nat.pow_right_injective le_rfl h2

lemma eqIdx_subset_of_flip {A : Finset (ι → ℤˣ)} (hA : A.Nonempty) {T : Finset ι}
    (hT : ∀ x i, i ∉ T → (flip i x ∈ A ↔ x ∈ A)) : eqIdx A ⊆ T := by
  intro i hi
  by_contra hiT
  obtain ⟨b, hb, hlink⟩ := mem_eqIdx.mp hi
  obtain ⟨x0, hx0⟩ := hA
  have h1 := hlink x0 hx0 (flip i x0) ((hT x0 i hiT).mpr hx0)
  rw [flip, Function.update_self, Function.update_of_ne hb, neg_mul] at h1
  exact units_ne_neg_self _ h1

lemma exists_eq_of_notMem_flat {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {T : Finset ι}
    (hidx : eqIdx A ⊆ T) {x : ι → ℤˣ} (hx : x ∉ A) :
    ∃ p q : ι, ∃ σ : ℤˣ, p ≠ q ∧ p ∈ T ∧ q ∈ T ∧ x p * x q = -σ ∧
      ∀ y ∈ A, y p * y q = σ := by
  rw [← hA.2, mem_hull] at hx
  push Not at hx
  obtain ⟨p, q, hlink, z, hz, hne⟩ := hx
  have hpq : p ≠ q := by
    rintro rfl
    exact hne (by rw [Int.units_mul_self, Int.units_mul_self])
  exact ⟨p, q, z p * z q, hpq, hidx (mem_eqIdx.mpr ⟨q, hpq.symm, hlink⟩),
    hidx (mem_eqIdx.mpr ⟨p, hpq, hlink.symm⟩), Int.units_ne_iff_eq_neg.mp hne,
    fun y hy => hlink y hy z hz⟩

/-! ### The dichotomy for a term of top degree -/

lemma fourier_eq_zero_of_not_subset {e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι}
    (hsect : ∀ c, DegLE (toReal (sect F T c)) e) {S : Finset ι} (hST : Disjoint S T)
    (hS : S.card = e) {U : Finset ι} (hU : Disjoint U S) (hUT : ¬ U ⊆ T) :
    fourier (toReal F) (S ∪ U) = 0 := by
  have hU' : (U \ T).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    exact hUT
  have hS'T : Disjoint (S ∪ U \ T) T := disjoint_union_left.mpr ⟨hST, sdiff_disjoint⟩
  have hS'card : e < (S ∪ U \ T).card := by
    rw [card_union_of_disjoint (disjoint_of_subset_right sdiff_subset hU.symm)]
    have := card_pos.mpr hU'
    omega
  have h1 := fourier_coefFn F hS'T (U ∩ T)
  rw [if_pos inter_subset_right, union_assoc, sdiff_union_inter] at h1
  rw [← h1]
  have : coefFn F T (S ∪ U \ T) = fun _ => 0 := funext fun x => hsect x _ hS'card
  rw [this, fourier_zero]

/-- **The dichotomy**: for a term of degree `e` of the restrictions, either every index of the
term has `W_a ≥ 5/4`, or some index of the term has `W_a ≥ 2`. -/
theorem dich {k j e : ℕ} (hS : Setting k) (hej : e + j = k + 1) (hj : 1 ≤ j) (he : 3 ≤ e)
    {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good (k + 1) j F T) (hM : 0 < Mx (k + 1) j) :
    Dich (k + 1) e F T := by
  intro S hTerm
  obtain ⟨hSY, hScard, c₀, hc₀⟩ := hTerm
  have hadm : Adm (k + 1) e F T := h.adm' hej
  have hmax : IsMax (k + 1) F := ⟨hadm.1, hadm.2.1⟩
  have hST : Disjoint S T := disjoint_left.mpr fun a ha => (mem_sdiff.mp (hSY ha)).2
  have hSnT : ∀ a ∈ S, a ∉ T := fun a ha => (mem_sdiff.mp (hSY ha)).2
  have hφdeg : DegLE (coefFn F T S) j := degLE_coefFn hadm.1 hST hScard hej
  have hφ0 : coefFn F T S c₀ ≠ 0 := hc₀
  rcases support_gap hφdeg hφ0 with hmin | hbig
  swap
  · left
    intro a ha
    have h1 := Wv_ge_of_support hadm hej ha (univ.filter fun x => coefFn F T S x ≠ 0)
      (fun x hx => (mem_filter.mp hx).2)
    have hbig' : (5 : ℝ) * 2 ^ Fintype.card ι ≤
        4 * (2 ^ j * ((univ.filter fun x => coefFn F T S x ≠ 0).card : ℝ)) := by
      exact_mod_cast hbig
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨a₁, ha₁⟩ : S.Nonempty := by
    rw [← card_pos, hScard]
    omega
  have : Nonempty ι := ⟨a₁⟩
  have hpar : ∀ x, coefFn F T S (fun i => -x i) ≠ 0 ↔ coefFn F T S x ≠ 0 := fun x => by
    rw [coefFn_neg hmax hST hScard hej x]
    exact ⟨fun h' h0 => h' (by rw [h0, mul_zero]),
      fun h' => mul_ne_zero (pow_ne_zero _ (by norm_num)) h'⟩
  obtain ⟨hflat, hcount⟩ := flat_of_minSupport hφdeg hmin hpar
  set FB := univ.filter fun x => coefFn F T S x ≠ 0 with hFB
  have hmemFB : ∀ x, x ∈ FB ↔ coefFn F T S x ≠ 0 := fun x => by
    rw [hFB, mem_filter]
    exact and_iff_right (mem_univ x)
  have hFBT : ∀ x i, i ∉ T → (flip i x ∈ FB ↔ x ∈ FB) := fun x i hi => by
    rw [hmemFB, hmemFB, coefFn_congr F T S fun i' hi' => ?_]
    have : i' ≠ i := fun h' => hi (h' ▸ hi')
    simp [flip, Function.update_of_ne this]
  have hidx : eqIdx FB ⊆ T := eqIdx_subset_of_flip hflat.1 hFBT
  have hc₀FB : c₀ ∈ FB := (hmemFB c₀).mpr hφ0
  have hone : 2 ^ j * (FB.card : ℝ) / 2 ^ Fintype.card ι = 1 := by
    have : (2 : ℝ) ^ j * FB.card = 2 ^ Fintype.card ι := by exact_mod_cast hmin
    rw [this, div_self (by positivity)]
  -- the data of an equation separating a point off `FB`
  have hsep : ∀ a ∈ S, ∀ x, x ∉ FB → F (flip a x) ≠ F x →
      ∃ p q : ι, ∃ σ : ℤˣ, p ≠ q ∧ p ∈ T ∧ q ∈ T ∧ (∀ y ∈ FB, y p * y q = σ) ∧
        a ∈ Zs F T p q σ ∧ a ∈ Zs F T p q (-σ) ∧ 1 ≤ 2 ^ (k + 1) * hside F T p q σ a := by
    intro a ha x hx hflip
    obtain ⟨p, q, σ, hpq, hp, hq, hxσ, hFBσ⟩ := exists_eq_of_notMem_flat hflat hidx hx
    refine ⟨p, q, σ, hpq, hp, hq, hFBσ, mem_Zs.mpr ⟨c₀, hFBσ c₀ hc₀FB,
      mem_relSet_of_fourier hφ0 ha⟩, mem_Zs.mpr ⟨x, hxσ, mem_relSet_sect_self (hSnT a ha) hflip⟩,
      ?_⟩
    rw [← hone]
    exact hside_ge_of_support hadm hej ha FB (fun y hy => (hmemFB y).mp hy) hFBσ
  by_cases hall : ∀ a ∈ S, ∀ x, x ∉ FB → F (flip a x) = F x
  · exfalso
    have hφ0' : ∀ x, x ∉ FB → coefFn F T S x = 0 := fun x hx => by
      by_contra h'
      exact hx ((hmemFB x).mpr h')
    have hparam : DegLE (param FB (coefFn F T S)) 0 :=
      (degLE_iff_param hflat hφ0' 0).mp (by rw [add_zero, hcount]; exact hφdeg)
    have hconst : ∀ x, param FB (coefFn F T S) x = fourier (param FB (coefFn F T S)) ∅ :=
      fun x => by
        rw [fourier_expansion (param FB (coefFn F T S)) x, sum_eq_single ∅]
        · rw [chi_empty, mul_one]
        · intro W _ hW
          rw [hparam W (card_pos.mpr (nonempty_iff_ne_empty.mpr hW)), zero_mul]
        · intro h'
          exact absurd (mem_univ _) h'
    set lam := fourier (param FB (coefFn F T S)) ∅ with hlam_def
    have hφu : ∀ x, coefFn F T S x = lam * uFlat FB x := fun x => by
      rw [eq_uFlat_mul_param hflat hφ0' x, hconst, mul_comm]
    have hlam : lam ≠ 0 := fun h0 => hφ0 (by rw [hφu, h0, zero_mul])
    have htop : ∀ U : Finset ι, Disjoint U S →
        fourier (toReal F) (S ∪ U) = lam * fourier (uFlat FB) U := by
      intro U hU
      by_cases hUT : U ⊆ T
      · have h1 := fourier_coefFn F hST U
        rw [if_pos hUT] at h1
        rw [← h1, ← fourier_const_mul]
        exact congrArg (fun φ => fourier φ U) (funext hφu)
      · rw [fourier_eq_zero_of_dependsOn (dependsOn_uFlat FB) fun h' => hUT (h'.trans hidx),
          mul_zero]
        exact fourier_eq_zero_of_not_subset hadm.2.2 hST hScard hU hUT
    have hdeg := degLE_indicator_mul F hadm.1 hflat (S := S) (by rw [hScard, hcount]; omega)
      (by rw [hScard]; omega) (disjoint_of_subset_right hidx hST) hall hlam htop
    have h5 := lemma5 hS.formula F hadm.1 hadm.2.1 hflat (by rw [hcount]; omega)
      (by rw [hcount]; omega) hdeg
    have hRe := hS.formula e (by omega) (by omega)
    have hpow : 2 ^ j * (3 * 2 ^ (e - 1)) = 3 * 2 ^ k := by
      rw [mul_left_comm, ← pow_add, show j + (e - 1) = k by omega]
    rw [hcount, show k + 1 - j = e by omega, hRe, hpow] at h5
    have := hS.bad
    omega
  push Not at hall
  by_cases hsome : ∃ a' ∈ S, ∀ x, x ∉ FB → F (flip a' x) = F x
  · right
    obtain ⟨a, haS, x, hx, hflip⟩ := hall
    obtain ⟨a', ha'S, ha'⟩ := hsome
    obtain ⟨p, q, σ, hpq, hp, hq, hFBσ, haσ, haσ', hge⟩ := hsep a haS x hx hflip
    have hV : (onlyOn F p q σ).Nonempty := by
      refine ⟨a', (mem_onlyOn_iff hpq hp hq σ (hSnT a' ha'S)).mpr ⟨mem_Zs.mpr ⟨c₀,
        hFBσ c₀ hc₀FB, mem_relSet_of_fourier hφ0 ha'S⟩, fun hz => ?_⟩⟩
      obtain ⟨z, hzσ, hrel⟩ := mem_Zs.mp hz
      obtain ⟨-, w, hw⟩ := mem_relSet_sect_iff.mp hrel
      refine hw (ha' _ fun hmem => ?_)
      have h1 := hFBσ _ hmem
      rw [glue_eqOn T z w p hp, glue_eqOn T z w q hq, hzσ] at h1
      exact neg_units_ne_self σ h1
    have hbal : hside F T p q 1 a = hside F T p q (-1) a := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact balance h hM hpq hp hq hV haσ haσ'
      · rw [neg_neg] at haσ'
        exact balance h hM hpq hp hq hV haσ' haσ
    have hbal' : hside F T p q (-σ) a = hside F T p q σ a := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact hbal.symm
      · rw [neg_neg]
        exact hbal
    refine ⟨a, haS, ?_⟩
    rw [Wv_eq_sides (k + 1) F T p q σ a, hbal']
    linarith
  · left
    push Not at hsome
    intro a haS
    obtain ⟨x, hx, hflip⟩ := hsome a haS
    obtain ⟨p, q, σ, hpq, hp, hq, -, -, haσ', hge⟩ := hsep a haS x hx hflip
    have h2 := hside_ge_of_mem hadm.1 hpq hp hq haσ'
    rw [Wv_eq_sides (k + 1) F T p q σ a]
    linarith

/-! ### (16) and the recursion -/

/-- The dichotomy for all maximizers in the relevant range. -/
def DichAll (k : ℕ) : Prop :=
  ∀ j e : ℕ, e + j = k + 1 → 1 ≤ j → 3 ≤ e → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (F : (κ → ℤˣ) → ℤˣ) (T : Finset κ), Good (k + 1) j F T → 0 < Mx (k + 1) j →
      Dich (k + 1) e F T

lemma two_mul_le_two_pow {n : ℕ} (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

lemma R_ge {k e : ℕ} (hS : Setting k) (he : 3 ≤ e) (hek : e ≤ k) : 10 ≤ R e := by
  have h1 := hS.formula e (by omega) hek
  have : 2 ^ 2 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma pos_V {k j : ℕ} (hS : Setting k) (hD : DichAll k) (hj : 1 ≤ j) (hjd : j + 3 ≤ k + 1) :
    0 ≤ Vv (k + 1) j := by
  set e := k + 1 - j with he_def
  have hej : e + j = k + 1 := by omega
  have hR := R_ge hS (by omega : 3 ≤ e) (by omega)
  have hR' : (10 : ℝ) ≤ R e := by exact_mod_cast hR
  rcases (Mx_nonneg (k + 1) j).lt_or_eq with hM | hM
  · obtain ⟨ι, _, _, F, T, h⟩ := exists_good hM
    have h15 := step15 hej (by omega) h hM (hD j e hej hj (by omega) ι F T h hM)
      (empty_subset _) (by rw [card_empty, Nat.cast_zero]; linarith)
    rw [sum_empty] at h15
    have hpos : 0 < 2 ^ j * dl F T := mul_pos (by positivity) (h.dl_pos hM)
    by_contra hneg
    push Not at hneg
    nlinarith
  · rw [Vv, ← hM]
    linarith

/-- **(16)**. -/
lemma step16 {k j : ℕ} (hS : Setting k) (hD : DichAll k) (hj : 1 ≤ j) (hjd : j + 4 ≤ k + 1)
    (hV : 3 * Vv (k + 1) j ≤ 2 * ((((k + 1 : ℕ) : ℝ) - j - 1) / 2 ^ j)) :
    Vv (k + 1) (j + 1) ≤ Vv (k + 1) j - 1 +
      max 0 (3 * Vv (k + 1) j - (((k + 1 : ℕ) : ℝ) - j - 1) / 2 ^ j) / 2 := by
  set e := k + 1 - j with he_def
  have hej : e + j = k + 1 := by omega
  have he4 : 4 ≤ e := by omega
  have hek : e ≤ k := by omega
  have hcast : (((k + 1 : ℕ) : ℝ) - j - 1) = (e : ℝ) - 1 := by
    rw [he_def, Nat.cast_sub (by omega : j ≤ k + 1)]
  rw [hcast] at hV ⊢
  have hRe := R_formula hS (by omega : 1 ≤ e) hek
  have hpe : 2 * (e - 1) ≤ 2 ^ (e - 1) := two_mul_le_two_pow (by omega)
  have hpe' : (2 : ℝ) * ((e : ℝ) - 1) ≤ 2 ^ (e - 1) := by
    have : ((2 * (e - 1) : ℕ) : ℝ) ≤ ((2 ^ (e - 1) : ℕ) : ℝ) := by exact_mod_cast hpe
    push_cast [Nat.cast_sub (by omega : 1 ≤ e)] at this
    linarith
  have h2j : (2 : ℝ) ≤ 2 ^ j := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have he1 : (3 : ℝ) ≤ (e : ℝ) - 1 := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast he4
    linarith
  rcases (Mx_nonneg (k + 1) j).lt_or_eq with hM | hM
  · obtain ⟨ι, _, _, F, T, h⟩ := exists_good hM
    have hDich := hD j e hej hj (by omega) ι F T h hM
    have hdl1 := dl_le_one F T
    have hdlpos := h.dl_pos hM
    set D := (2 : ℝ) ^ j * dl F T with hDdef
    have hDpos : 0 < D := mul_pos (by positivity) hdlpos
    set L := Lset (k + 1) e F T with hL
    have hR22 : 22 ≤ R e := by
      have h1 := hS.formula e (by omega) hek
      have : 2 ^ 3 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨L0, hL0L, hL0c⟩ := exists_subset_card_eq (min_le_left L.card (R e - 5))
    have hL0c' : (L0.card : ℝ) ≤ R e - 5 := by
      have : L0.card ≤ R e - 5 := hL0c ▸ min_le_right _ _
      have : ((L0.card : ℕ) : ℝ) ≤ ((R e - 5 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 5 ≤ R e), Nat.cast_ofNat] at this
    have h15 := step15 hej (by omega) h hM hDich hL0L hL0c'
    have hquarter : ∀ {A : Finset ι}, A ⊆ L → (A.card : ℝ) / 4 ≤
        ∑ a ∈ A, (Wv (k + 1) F T a - 1) := fun {A} hA => by
      rw [div_eq_mul_inv, card_eq_sum_ones, Nat.cast_sum, sum_mul]
      refine sum_le_sum fun a ha => ?_
      have := hDich.five_fourths (hA ha)
      push_cast
      linarith
    have hq0 := hquarter hL0L
    have hVpos : 0 ≤ Vv (k + 1) j := by
      by_contra hneg
      push Not at hneg
      have : D * Vv (k + 1) j < 0 := mul_neg_of_pos_of_neg hDpos hneg
      have := (L0.card).cast_nonneg (α := ℝ)
      linarith
    have hDV : 3 * (D * Vv (k + 1) j) ≤ 2 * ((e : ℝ) - 1) := by
      have h1 : D * Vv (k + 1) j ≤ 2 ^ j * Vv (k + 1) j := by
        rw [hDdef, mul_assoc, mul_comm (dl F T), ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hdl1
      have h2 : 3 * (2 ^ j * Vv (k + 1) j) ≤ 2 * ((e : ℝ) - 1) := by
        have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 ^ j)
        have h4 : (2 : ℝ) ^ j * (2 * (((e : ℝ) - 1) / 2 ^ j)) = 2 * ((e : ℝ) - 1) := by
          field_simp
        rw [h4] at h3
        linarith
      linarith
    have hlt : L0.card < R e - 5 := by
      have : (L0.card : ℝ) < R e - 5 := by
        rw [hRe]
        linarith
      have h' : ((L0.card : ℕ) : ℝ) < ((R e - 5 : ℕ) : ℝ) := by
        rwa [Nat.cast_sub (by omega : 5 ≤ R e), Nat.cast_ofNat]
      exact_mod_cast h'
    have hL0eq : L0 = L := by
      refine eq_of_subset_of_card_le hL0L ?_
      rcases min_choice L.card (R e - 5) with h' | h'
      · rw [hL0c, h']
      · rw [hL0c, h'] at hlt
        omega
    rw [hL0eq] at h15 hq0
    obtain ⟨A, hAL, hAc⟩ := exists_subset_card_eq (min_le_left L.card (e - 1))
    have hJ : ∀ S, IsTerm e F T S → Disjoint S (Iset (k + 1) F T) → ¬ Disjoint S (L \ A) := by
      intro S hS hSI hdis
      have hSL : S ⊆ L := fun a ha => mem_Lset.mpr ⟨S, hS, hSI, ha⟩
      have hSA : S ⊆ A := by
        intro a ha
        by_contra haA
        exact disjoint_left.mp hdis ha (mem_sdiff.mpr ⟨hSL ha, haA⟩)
      have := card_le_card hSA
      rw [hS.2.1, hAc] at this
      have := min_le_right L.card (e - 1)
      omega
    have h14 := step14 hS hej hj (by omega) h hM sdiff_subset hJ
    rw [card_sdiff_of_subset hAL, hAc] at h14
    have h2D : (2 : ℝ) ^ (j + 1) * dl F T = 2 * D := by rw [hDdef, pow_succ]; ring
    rw [h2D] at h14
    set m := max 0 (3 * Vv (k + 1) j - ((e : ℝ) - 1) / 2 ^ j) with hm
    have hm0 : 0 ≤ m := le_max_left _ _
    have hm1 : 3 * Vv (k + 1) j - ((e : ℝ) - 1) / 2 ^ j ≤ m := le_max_right _ _
    have hDe : D * (((e : ℝ) - 1) / 2 ^ j) = dl F T * ((e : ℝ) - 1) := by
      rw [hDdef]
      field_simp
    have hkey : 2 * D * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1) ≤ D * m := by
      rcases le_or_gt L.card (e - 1) with hc | hc
      · rw [min_eq_left hc, Nat.sub_self, Nat.cast_zero] at h14
        have : 0 ≤ ∑ a ∈ L, (Wv (k + 1) F T a - 1) := by
          have := (L.card).cast_nonneg (α := ℝ)
          linarith
        nlinarith
      · rw [min_eq_right hc.le, Nat.cast_sub hc.le, Nat.cast_sub (by omega : 1 ≤ e),
          Nat.cast_one] at h14
        have hDm : D * (3 * Vv (k + 1) j - ((e : ℝ) - 1) / 2 ^ j) ≤ D * m :=
          mul_le_mul_of_nonneg_left hm1 hDpos.le
        have hdle : dl F T * ((e : ℝ) - 1) ≤ (e : ℝ) - 1 := by nlinarith
        have : (L.card : ℝ) ≤ 4 * (D * Vv (k + 1) j) := by linarith
        nlinarith
    have : 2 * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1) ≤ m := by
      have h' : D * (2 * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1)) ≤ D * m := by linarith
      exact le_of_mul_le_mul_left h' hDpos
    linarith
  · exfalso
    have hVj : Vv (k + 1) j = R e - 1 := by
      rw [Vv, ← hM]
      ring
    rw [hVj, hRe] at hV
    have h3 : 2 * ((e : ℝ) - 1) / 2 ^ j ≤ (e : ℝ) - 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [mul_div_assoc'] at hV
    nlinarith

/-- Lemma 9 from the dichotomy. -/
theorem lemma9_of_dich {k : ℕ} (hS : Setting k) (hD : DichAll k) (hk : 5 ≤ k + 1) :
    ((k : ℝ) + 3) ^ 2 < 2 ^ (gval (k + 1) - 1) := by
  have hrec : RecHyp (k + 1) (gval (k + 1)) (Vv (k + 1)) :=
    ⟨base_bound hS, fun j hj hjd hV => step16 hS hD hj hjd hV,
      fun j hj hjd => pos_V hS hD hj hjd⟩
  have := numeric_final hk hrec
  push_cast at this
  convert this using 2
  ring

theorem dichAll {k : ℕ} (hS : Setting k) : DichAll k :=
  fun _ _ hej hj he _ _ _ _ _ h hM => dich hS hej hj he h hM

end Lemma9

/-- **Lemma 9.** The squared form of `d + 2 < 2^{(g-1)/2}`. -/
theorem lemma9 {k : ℕ} (hS : Setting k) :
    5 ≤ k + 1 → ((k : ℝ) + 3) ^ 2 < 2 ^ (gval (k + 1) - 1) :=
  fun hk => Lemma9.lemma9_of_dich hS (Lemma9.dichAll hS) hk

end MaximalRelevantVariables
end MRV_File_Lemma9

-- === FILE: Lemma7.lean ===
section MRV_File_Lemma7


/-!
# Lemma 7

Among the partitions of Lemma 4 (with labels), choose one maximizing the potential
`∑_y |I_y|²`, where `I_y` is the set of sets of the partition whose derivative depends on `y`.
Then for every `y` and every `S` with `1̂_{B_y}(S) ≠ 0`, where `B_y = ⋃_{j ∈ I_y} A_j`, the
character `w_S` is constant on `B_y` and on `{D_y f ≠ 0}`.
-/



namespace MaximalRelevantVariables

open Finset

section Bind

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}

open Classical in
/-- The indicator of the union `B_y` of the sets of a partition whose derivative depends on
`y`. -/
noncomputable def Partition.bind (P : Partition f c m) (y : κ) (x : κ → ℤˣ) : ℝ :=
  if ∃ j, y ∈ rel (deriv (P.idx j) (toReal f)) ∧ x ∈ P.A j then 1 else 0

end Bind

namespace L7

section Maps

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma inl_mem_map_swapInl {a b : κ} {R V : Finset κ} {y : κ} :
    (Sum.inl y : κ ⊕ V) ∈ R.map (swapInl a b V) ↔ Equiv.swap a b y ∈ R := by
  have h : (Sum.inl y : κ ⊕ V) = swapInl a b V (Equiv.swap a b y) := by
    rw [swapInl_apply, Equiv.swap_apply_self]
  rw [h, Finset.mem_map']

lemma inr_notMem_map_swapInl {a b : κ} {R V : Finset κ} (u : V) :
    (Sum.inr u : κ ⊕ V) ∉ R.map (swapInl a b V) := by
  rw [Finset.mem_map]
  rintro ⟨k, -, hk⟩
  rw [swapInl_apply] at hk
  exact Sum.inl_ne_inr hk

lemma inr_notMem_map_inl {R V : Finset κ} (u : V) :
    (Sum.inr u : κ ⊕ V) ∉ R.map Function.Embedding.inl := by
  rw [Finset.mem_map]
  rintro ⟨k, -, hk⟩
  exact Sum.inl_ne_inr hk

lemma inl_mem_map_inl {R V : Finset κ} {y : κ} :
    (Sum.inl y : κ ⊕ V) ∈ R.map Function.Embedding.inl ↔ y ∈ R := by
  have h : (Sum.inl y : κ ⊕ V) = Function.Embedding.inl y := rfl
  rw [h, Finset.mem_map']

lemma inl_mem_map_dblIdx {R V : Finset κ} {y : κ} :
    (Sum.inl y : κ ⊕ V) ∈ R.map (dblIdx V) ↔ y ∈ R ∧ y ∉ V := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨k, hk, hky⟩
    rw [dblIdx_apply] at hky
    by_cases hkV : k ∈ V
    · rw [dif_pos hkV] at hky
      exact absurd hky Sum.inr_ne_inl
    · rw [dif_neg hkV] at hky
      obtain rfl := Sum.inl_injective hky
      exact ⟨hk, hkV⟩
  · rintro ⟨hy, hyV⟩
    exact ⟨y, hy, by rw [dblIdx_apply, dif_neg hyV]⟩

lemma inr_mem_map_dblIdx {R V : Finset κ} (u : V) :
    (Sum.inr u : κ ⊕ V) ∈ R.map (dblIdx V) ↔ u.1 ∈ R := by
  have h : (Sum.inr u : κ ⊕ V) = dblIdx V u.1 := by rw [dblIdx_apply, dif_pos u.2]
  rw [h, Finset.mem_map']

end Maps

section Setup

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c d : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L} {a b : κ}

/-- The family of (7): the old indices off `V'`, and new copies of the indices of `V`. -/
def dblFam (J V V' : Finset κ) : Finset (κ ⊕ V) :=
  (J.filter (· ∉ V')).disjSum (J.subtype (· ∈ V))

lemma inl_mem_dblFam {J V V' : Finset κ} {l : κ} :
    (Sum.inl l : κ ⊕ V) ∈ dblFam J V V' ↔ l ∈ J ∧ l ∉ V' := by
  rw [dblFam, Finset.inl_mem_disjSum, Finset.mem_filter]

lemma inr_mem_dblFam {J V V' : Finset κ} {v : V} :
    (Sum.inr v : κ ⊕ V) ∈ dblFam J V V' ↔ v.1 ∈ J := by
  rw [dblFam, Finset.inr_mem_disjSum, Finset.mem_subtype]

/-- A maximizer with a good family, and two distinct indices linked in one of its flats. -/
structure Setup (d : ℕ) (I₀ : ℝ) (r₀ c : ℕ) (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ)
    (lab : κ → L) (a b : κ) : Prop where
  hf : IsMax d f
  hJ : Good I₀ r₀ c f J lab
  hI : 0 < I₀
  hab : a ≠ b
  link : ∃ j₀ ∈ J, Linked (supp (deriv j₀ (toReal f))) a b

namespace Setup

variable (H : Setup d I₀ r₀ c f J lab a b)
include H

lemma hne {l : κ} (hl : l ∈ J) : (supp (deriv l (toReal f))).Nonempty :=
  H.hJ.supp_nonempty H.hI hl

lemma haJ : a ∉ J := by
  obtain ⟨j₀, hj₀, hlink⟩ := H.link
  exact fun h => H.hJ.notMem_rel a h j₀ hj₀ (mem_rel_of_linked H.hab hlink (H.hne hj₀))

lemma hbJ : b ∉ J := by
  obtain ⟨j₀, hj₀, hlink⟩ := H.link
  exact fun h =>
    H.hJ.notMem_rel b h j₀ hj₀ (mem_rel_of_linked H.hab.symm hlink.symm (H.hne hj₀))

lemma hla {l : κ} (hl : l ∈ J) : l ≠ a := fun h => H.haJ (h ▸ hl)

lemma hlb {l : κ} (hl : l ∈ J) : l ≠ b := fun h => H.hbJ (h ▸ hl)

lemma hlabab : lab a = lab b := by
  obtain ⟨j₀, hj₀, hlink⟩ := H.link
  exact H.hJ.lab_of_linked j₀ hj₀ a b H.hab hlink

lemma side {ε : ℤˣ} {l : κ} (hl : l ∈ onlyOn f a b ε) {x : κ → ℤˣ}
    (hx : x ∈ supp (deriv l (toReal f))) : x a * x b = ε :=
  side_of_mem_onlyOn H.hab hl hx

lemma ab_mem {ε : ℤˣ} {l : κ} (hl : l ∈ J) (hlV : l ∈ onlyOn f a b ε) :
    a ∈ rel (deriv l (toReal f)) ∧ b ∈ rel (deriv l (toReal f)) := by
  have hlk : Linked (supp (deriv l (toReal f))) a b := fun x hx z hz =>
    (H.side hlV hx).trans (H.side hlV hz).symm
  exact ⟨mem_rel_of_linked H.hab hlk (H.hne hl),
    mem_rel_of_linked H.hab.symm hlk.symm (H.hne hl)⟩

/-- An index of `J` on neither side does not see both `a` and `b`. -/
lemma other {ε : ℤˣ} {l : κ} (hl : l ∈ J) (h1 : l ∉ onlyOn f a b ε)
    (h2 : l ∉ onlyOn f a b (-ε)) :
    a ∉ rel (deriv l (toReal f)) ∨ b ∉ rel (deriv l (toReal f)) := by
  by_contra hcon
  push Not at hcon
  have hlk := H.hJ.linked_of_lab l hl a hcon.1 b hcon.2 H.hlabab
  obtain ⟨x₀, hx₀⟩ := H.hne hl
  have hmem := mem_onlyOn_of_side H.hab (x₀ a * x₀ b) (H.hla hl) (H.hlb hl) (H.hne hl)
    fun x hx => hlk x hx x₀ hx₀
  rcases eq_or_ne (x₀ a * x₀ b) ε with h | h
  · rw [h] at hmem
    exact h1 hmem
  · rw [Int.units_ne_iff_eq_neg.mp h] at hmem
    exact h2 hmem

/-- A variable relevant on one side only is relevant only for derivatives on that side. -/
lemma onSide_of_rel {ε : ℤˣ} {y l : κ} (hy : y ∈ onlyOn f a b ε) (hl : l ∈ J)
    (hyl : y ∈ rel (deriv l (toReal f))) : l ∈ onlyOn f a b ε := by
  have hya : y ≠ a := fun h => notMem_onlyOn_left f a b ε (h ▸ hy)
  have hyb : y ≠ b := fun h => notMem_onlyOn_right f a b ε (h ▸ hy)
  have hyl' : y ≠ l := fun h => notMem_rel_deriv l _ (h ▸ hyl)
  have hnot : y ∉ relSet (onSide a b (-ε) f) := fun h =>
    Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) hy h
  by_contra hlV
  by_cases hlV' : l ∈ onlyOn f a b (-ε)
  · obtain ⟨x, hx⟩ := mem_rel.mp hyl
    apply hnot
    by_cases h0 : deriv l (toReal f) x = 0
    · have hx' : flip y x ∈ supp (deriv l (toReal f)) :=
        mem_supp.mpr fun h => hx (h.trans h0.symm)
      have hs := H.side hlV' hx'
      rw [flip, Function.update_of_ne hya.symm, Function.update_of_ne hyb.symm] at hs
      exact mem_relSet_onSide_of_deriv H.hab (H.hla hl) (H.hlb hl) hya hyb hyl' hs hx
    · exact mem_relSet_onSide_of_deriv H.hab (H.hla hl) (H.hlb hl) hya hyb hyl'
        (H.side hlV' (mem_supp.mpr h0)) hx
  · exact hnot (mem_relSet_onSide_of_rel H.hab (H.hla hl) (H.hlb hl) hya hyb hyl' hyl
      (H.other hl hlV hlV') (-ε))

/-- The construction of (7) at the linked indices `a, b`: a maximizer with a good family, the
sums of indicators of its flats with weights, and the relevant variables of its derivatives. -/
lemma dbl_ex (ε : ℤˣ) {V : Finset κ} (hV : V = onlyOn f a b ε) :
    IsMax d (dbl a b ε V f) ∧
      Good I₀ r₀ c (dbl a b ε V f) (dblFam J V (onlyOn f a b (-ε)))
        (Sum.elim lab fun v => lab v.1) ∧
      (∀ (wt : κ → ℝ) (w : κ ⊕ V → ℤˣ), ∑ l' ∈ dblFam J V (onlyOn f a b (-ε)),
          Sum.elim wt (fun v => wt v.1) l' *
            (if w ∈ hull (supp (deriv l' (toReal (dbl a b ε V f)))) then 1 else 0) =
        ∑ l ∈ J, wt l *
          (if dblPt a b ε V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0)) ∧
      (∀ l ∈ J, l ∉ onlyOn f a b (-ε) → (l ∈ V ∨ a ∉ rel (deriv l (toReal f))) →
        rel (deriv (Sum.inl l) (toReal (dbl a b ε V f))) =
          (rel (deriv l (toReal f))).map Function.Embedding.inl) ∧
      (∀ l ∈ J, l ∉ onlyOn f a b (-ε) → l ∉ V → a ∈ rel (deriv l (toReal f)) →
        rel (deriv (Sum.inl l) (toReal (dbl a b ε V f))) =
          (rel (deriv l (toReal f))).map (swapInl a b V)) ∧
      (∀ v : V, rel (deriv (Sum.inr v) (toReal (dbl a b ε V f))) =
          (rel (deriv v.1 (toReal f))).map (dblIdx V)) := by
  obtain ⟨V', hV'⟩ : ∃ V', V' = onlyOn f a b (-ε) := ⟨_, rfl⟩
  rw [← hV']
  obtain ⟨j₀, hj₀, hlink⟩ := H.link
  have hab := H.hab
  have hne : ∀ l ∈ J, (supp (deriv l (toReal f))).Nonempty := fun l hl => H.hne hl
  have haJ := H.haJ
  have hbJ := H.hbJ
  have hla : ∀ l ∈ J, l ≠ a := fun l hl => H.hla hl
  have hlb : ∀ l ∈ J, l ≠ b := fun l hl => H.hlb hl
  have hlabab := H.hlabab
  have haV : a ∉ V := by
    rw [hV]
    exact notMem_onlyOn_left f a b ε
  have hbV : b ∉ V := by
    rw [hV]
    exact notMem_onlyOn_right f a b ε
  have hVV' : ∀ l ∈ V, l ∉ V' := by
    intro l hlV hlV'
    rw [hV] at hlV
    rw [hV'] at hlV'
    exact Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) hlV (onlyOn_subset f a b (-ε) hlV')
  have hsideV : ∀ l ∈ V, ∀ x ∈ supp (deriv l (toReal f)), x a * x b = ε := by
    intro l hl x hx
    rw [hV] at hl
    exact side_of_mem_onlyOn hab hl hx
  have hsideV' : ∀ l ∈ V', ∀ x ∈ supp (deriv l (toReal f)), x a * x b = -ε := by
    intro l hl x hx
    rw [hV'] at hl
    exact side_of_mem_onlyOn hab hl hx
  have hVne : V.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne j₀ hj₀
    have hmem : j₀ ∈ onlyOn f a b (x₀ a * x₀ b) :=
      mem_onlyOn_of_side hab _ (hla j₀ hj₀) (hlb j₀ hj₀) (hne j₀ hj₀)
        fun x hx => hlink x hx x₀ hx₀
    have hc := card_onlyOn_eq f H.hf hab
    have hpos : 0 < (onlyOn f a b (x₀ a * x₀ b)).card := Finset.card_pos.mpr ⟨j₀, hmem⟩
    rw [← Finset.card_pos, hV]
    rcases Int.units_eq_one_or ε with h | h <;>
      rcases Int.units_eq_one_or (x₀ a * x₀ b) with h' | h' <;>
      rw [h] <;> rw [h'] at hpos <;> omega
  have hother : ∀ l ∈ J, l ∉ V → l ∉ V' →
      a ∉ rel (deriv l (toReal f)) ∨ b ∉ rel (deriv l (toReal f)) := by
    intro l hl hlV hlV'
    rw [hV] at hlV
    rw [hV'] at hlV'
    exact H.other hl hlV hlV'
  have hotherV : ∀ l ∈ J, l ∉ V → l ∉ V' → ∀ k ∈ rel (deriv l (toReal f)), k ∉ V := by
    intro l hl hlV hlV' k hk hkV
    have hkl : k ≠ l := fun h => notMem_rel_deriv l _ (h ▸ hk)
    have hka : k ≠ a := fun h => haV (h ▸ hkV)
    have hkb : k ≠ b := fun h => hbV (h ▸ hkV)
    have h := mem_relSet_onSide_of_rel hab (hla l hl) (hlb l hl) hka hkb hkl hk
      (hother l hl hlV hlV') (-ε)
    rw [hV] at hkV
    exact Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) hkV h
  have hR1 : ∀ l ∈ V, deriv (Sum.inl l) (toReal (dbl a b ε V f)) =
      fun w => deriv l (toReal f) (sEmb Function.Embedding.inl 1 w) := by
    intro l hlV
    funext w
    rw [toReal_dbl, deriv_dbl_inl_mem (toReal f) ε haV hbV hlV w, sEmb_inl_one]
    split_ifs with h
    · rfl
    · by_contra hne'
      exact h (hsideV l hlV _ (mem_supp.mpr (Ne.symm hne')))
  have hR4 : ∀ v : V, deriv (Sum.inr v) (toReal (dbl a b ε V f)) =
      fun w => deriv (v : κ) (toReal f) (sEmb (dblIdx V) (Function.update 1 a (-1)) w) := by
    intro v
    funext w
    rw [toReal_dbl, deriv_dbl_inr (toReal f) ε haV hbV v w, sEmb_dblIdx haV]
    split_ifs with h
    · by_contra hne'
      have h' := hsideV v.1 v.2 _ (mem_supp.mpr (Ne.symm hne'))
      rw [otherPt_mul_otherPt hab haV hbV, h] at h'
      exact neg_units_ne_self ε h'
    · rfl
  have hR23 : ∀ l ∈ J, l ∉ V → ∀ (ρ : κ ↪ κ ⊕ V) (s : κ → ℤˣ),
      (∀ w, ∀ k ∈ rel (deriv l (toReal f)), sEmb ρ s w k = dblPt a b ε V w k) →
      deriv (Sum.inl l) (toReal (dbl a b ε V f)) =
        fun w => deriv l (toReal f) (sEmb ρ s w) := by
    intro l hl hlV ρ s hag
    funext w
    rw [toReal_dbl, deriv_dbl_inl (toReal f) ε V (hla l hl) (hlb l hl) hlV, dbl_eq_dblPt]
    exact dependsOn_rel _ _ _ fun k hk => (hag w k hk).symm
  have hA2 : ∀ l ∈ J, l ∉ V → l ∉ V' → a ∉ rel (deriv l (toReal f)) → ∀ w : κ ⊕ V → ℤˣ,
      ∀ k ∈ rel (deriv l (toReal f)),
        sEmb Function.Embedding.inl 1 w k = dblPt a b ε V w k := by
    intro l hl hlV hlV' ha w k hk
    have hkV : k ∉ V := hotherV l hl hlV hlV' k hk
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    rw [sEmb_inl_one]
    by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [dblPt_of_eq h]
    · rw [dblPt_of_ne h, otherPt_of_notMem w hkV hka]
  have hA3 : ∀ l ∈ J, l ∉ V → l ∉ V' → b ∉ rel (deriv l (toReal f)) → ∀ w : κ ⊕ V → ℤˣ,
      ∀ k ∈ rel (deriv l (toReal f)),
        sEmb (swapInl a b V) (Function.update 1 a ε) w k = dblPt a b ε V w k := by
    intro l hl hlV hlV' hb w k hk
    have hkV : k ∉ V := hotherV l hl hlV hlV' k hk
    have hkb : k ≠ b := fun h => hb (h ▸ hk)
    simp only [sEmb, swapInl_apply]
    by_cases hka : k = a
    · rw [hka, Equiv.swap_apply_left, Function.update_self]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [dblPt_of_eq h]
        exact (units_mul_eq_iff_eq_mul.mp h).symm
      · rw [dblPt_of_ne h, otherPt_self haV, units_mul_ne_iff_eq_neg_mul.mp h, neg_mul, neg_neg]
    · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Function.update_of_ne hka, Pi.one_apply, one_mul]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [dblPt_of_eq h]
      · rw [dblPt_of_ne h, otherPt_of_notMem w hkV hka]
  have hinl : ∀ k, (Sum.inl k : κ ⊕ V) ∈ dblFam J V V' → k ∈ J := fun k hk =>
    (inl_mem_dblFam.mp hk).1
  have hterm : ∀ w : κ ⊕ V → ℤˣ, ∀ l ∈ J,
      ((if l ∉ V' then
          (if w ∈ hull (supp (deriv (Sum.inl l) (toReal (dbl a b ε V f)))) then (1 : ℝ)
            else 0)
        else 0) +
        (if l ∈ V then (if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0)
          else 0)) =
      if dblPt a b ε V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0 := by
    intro w l hl
    by_cases hlV : l ∈ V
    · have hlV' := hVV' l hlV
      have hA := hull_side (hne l hl) (hsideV l hlV)
      have e1 : w ∈ hull (supp (deriv (Sum.inl l) (toReal (dbl a b ε V f)))) ↔
          (fun k => w (Sum.inl k)) ∈ hull (supp (deriv l (toReal f))) := by
        rw [mem_hull_supp_of_eq (hR1 l hlV) w, sEmb_inl_one]
      rw [if_pos hlV', if_pos hlV]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · have hout : otherPt a V w ∉ hull (supp (deriv l (toReal f))) := fun hmem => by
          have h' := hA _ hmem
          rw [otherPt_mul_otherPt hab haV hbV, h] at h'
          exact neg_units_ne_self ε h'
        rw [if_neg hout, add_zero, dblPt_of_eq h]
        exact if_congr e1 rfl rfl
      · have hout : (fun k => w (Sum.inl k)) ∉ hull (supp (deriv l (toReal f))) :=
          fun hmem => h (hA _ hmem)
        rw [if_neg (mt e1.mp hout), zero_add, dblPt_of_ne h]
    · rw [if_neg hlV, add_zero]
      by_cases hlV' : l ∈ V'
      · have hout : dblPt a b ε V w ∉ hull (supp (deriv l (toReal f))) := fun hmem => by
          have h' := hull_side (hne l hl) (hsideV' l hlV') _ hmem
          rw [dblPt_side hab ε haV hbV] at h'
          exact neg_units_ne_self ε h'.symm
        rw [if_neg (not_not.mpr hlV'), if_neg hout]
      · rw [if_pos hlV']
        rcases hother l hl hlV hlV' with ha | hb
        · exact if_congr
            ((mem_hull_supp_of_eq (hR23 l hl hlV _ _ (hA2 l hl hlV hlV' ha)) w).trans
              (mem_hull_congr (hne l hl) (hA2 l hl hlV hlV' ha w))) rfl rfl
        · exact if_congr
            ((mem_hull_supp_of_eq (hR23 l hl hlV _ _ (hA3 l hl hlV hlV' hb)) w).trans
              (mem_hull_congr (hne l hl) (hA3 l hl hlV hlV' hb w))) rfl rfl
  have hFw : ∀ (wt : κ → ℝ) (w : κ ⊕ V → ℤˣ), ∑ l' ∈ dblFam J V V',
      Sum.elim wt (fun v => wt v.1) l' *
        (if w ∈ hull (supp (deriv l' (toReal (dbl a b ε V f)))) then 1 else 0) =
      ∑ l ∈ J, wt l *
        (if dblPt a b ε V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0) := by
    intro wt w
    rw [dblFam, Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h2 : ∑ v ∈ J.subtype (· ∈ V), wt v.1 *
        (if w ∈ hull (supp (deriv (Sum.inr v) (toReal (dbl a b ε V f)))) then (1 : ℝ)
          else 0) =
        ∑ l ∈ J.filter (· ∈ V),
          wt l * (if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0) := by
      rw [← Finset.sum_subtype_eq_sum_filter
        (fun l => wt l *
          (if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then (1 : ℝ) else 0))]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      exact if_congr (by rw [mem_hull_supp_of_eq (hR4 v) w, sEmb_dblIdx haV]) rfl rfl
    rw [h2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← hterm w l hl]
    split_ifs <;> ring
  have hF : ∀ w, indF (dbl a b ε V f) (dblFam J V V') w = dbl a b ε V (indF f J) w := by
    intro w
    have h := hFw (fun _ => 1) w
    simp only [Sum.elim_lam_const_lam_const, one_mul] at h
    rw [dbl_eq_dblPt]
    exact h
  have hgood : Good I₀ r₀ c (dbl a b ε V f) (dblFam J V V') (Sum.elim lab fun v => lab v.1) := by
    refine good_of_rep H.hJ H.hI ?_ ?_
    · intro l' hl'
      rcases l' with l | v
      · obtain ⟨hl, hlV'⟩ := inl_mem_dblFam.mp hl'
        by_cases hlV : l ∈ V
        · exact ⟨l, hl, Function.Embedding.inl, 1, hR1 l hlV, fun k _ => rfl, hinl⟩
        · rcases hother l hl hlV hlV' with ha | hb
          · exact ⟨l, hl, Function.Embedding.inl, 1, hR23 l hl hlV _ _ (hA2 l hl hlV hlV' ha),
              fun k _ => rfl, hinl⟩
          · refine ⟨l, hl, swapInl a b V, Function.update 1 a ε,
              hR23 l hl hlV _ _ (hA3 l hl hlV hlV' hb), fun k hk => ?_, fun k hk => ?_⟩
            · have hkb : k ≠ b := fun h => hb (h ▸ hk)
              rw [swapInl_apply, Sum.elim_inl]
              by_cases hka : k = a
              · rw [hka, Equiv.swap_apply_left, hlabab]
              · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
            · rw [swapInl_apply] at hk
              have hk' := hinl _ hk
              have h1 : Equiv.swap a b k ≠ a := fun h => haJ (h ▸ hk')
              have h2 : Equiv.swap a b k ≠ b := fun h => hbJ (h ▸ hk')
              have hka : k ≠ a := fun h => h2 (by rw [h, Equiv.swap_apply_left])
              have hkb : k ≠ b := fun h => h1 (by rw [h, Equiv.swap_apply_right])
              rwa [Equiv.swap_apply_of_ne_of_ne hka hkb] at hk'
      · have hl'' := inr_mem_dblFam.mp hl'
        refine ⟨v.1, hl'', dblIdx V, Function.update 1 a (-1), hR4 v, fun k _ => ?_,
          fun k hk => ?_⟩
        · rw [dblIdx_apply]
          split_ifs <;> rfl
        · rw [dblIdx_apply] at hk
          split_ifs at hk with hkV
          · exact inr_mem_dblFam.mp hk
          · exact hinl k hk
    · intro w
      rw [hF w, dbl_eq_dblPt]
      exact H.hJ.le_one _
  refine ⟨by subst hV; exact isMax_dbl f H.hf hab ε hVne, hgood, hFw, ?_, ?_, ?_⟩
  · intro l hl hlV' h
    by_cases hlV : l ∈ V
    · rw [hR1 l hlV, rel_comp_sEmb]
    · have ha := h.resolve_left hlV
      rw [hR23 l hl hlV _ _ (hA2 l hl hlV hlV' ha), rel_comp_sEmb]
  · intro l hl hlV' hlV ha
    have hb : b ∉ rel (deriv l (toReal f)) :=
      (hother l hl hlV hlV').resolve_left (not_not.mpr ha)
    rw [hR23 l hl hlV _ _ (hA3 l hl hlV hlV' hb), rel_comp_sEmb]
  · intro v
    rw [hR4 v, rel_comp_sEmb]

/-- The new derivatives at old indices see the old variables other than `a, b` as before. -/
lemma rel_inl_of_ne (ε : ℤˣ) {l : κ} (hl : l ∈ J) (hlV' : l ∉ onlyOn f a b (-ε)) {y : κ}
    (hya : y ≠ a) (hyb : y ≠ b) :
    (Sum.inl y : κ ⊕ onlyOn f a b ε) ∈
        rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) ↔
      y ∈ rel (deriv l (toReal f)) := by
  obtain ⟨-, -, -, h3a, h3b, -⟩ := H.dbl_ex ε rfl
  by_cases h : l ∈ onlyOn f a b ε ∨ a ∉ rel (deriv l (toReal f))
  · rw [h3a l hl hlV' h, inl_mem_map_inl]
  · push Not at h
    rw [h3b l hl hlV' h.1 h.2, inl_mem_map_swapInl, Equiv.swap_apply_of_ne_of_ne hya hyb]

lemma rel_inl_a (ε : ℤˣ) {l : κ} (hl : l ∈ J) (hlV' : l ∉ onlyOn f a b (-ε)) :
    (Sum.inl a : κ ⊕ onlyOn f a b ε) ∈
        rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) ↔
      l ∈ onlyOn f a b ε := by
  obtain ⟨-, -, -, h3a, h3b, -⟩ := H.dbl_ex ε rfl
  by_cases hlV : l ∈ onlyOn f a b ε
  · rw [h3a l hl hlV' (Or.inl hlV), inl_mem_map_inl]
    exact iff_of_true (H.ab_mem hl hlV).1 hlV
  · by_cases ha : a ∈ rel (deriv l (toReal f))
    · rw [h3b l hl hlV' hlV ha, inl_mem_map_swapInl, Equiv.swap_apply_left]
      exact iff_of_false ((H.other hl hlV hlV').resolve_left (not_not.mpr ha)) hlV
    · rw [h3a l hl hlV' (Or.inr ha), inl_mem_map_inl]
      exact iff_of_false ha hlV

lemma rel_inl_b (ε : ℤˣ) {l : κ} (hl : l ∈ J) (hlV' : l ∉ onlyOn f a b (-ε)) :
    (Sum.inl b : κ ⊕ onlyOn f a b ε) ∈
        rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) ↔
      l ∈ onlyOn f a b ε ∨ a ∈ rel (deriv l (toReal f)) ∨ b ∈ rel (deriv l (toReal f)) := by
  obtain ⟨-, -, -, h3a, h3b, -⟩ := H.dbl_ex ε rfl
  by_cases hlV : l ∈ onlyOn f a b ε
  · rw [h3a l hl hlV' (Or.inl hlV), inl_mem_map_inl]
    exact iff_of_true (H.ab_mem hl hlV).2 (Or.inl hlV)
  · by_cases ha : a ∈ rel (deriv l (toReal f))
    · rw [h3b l hl hlV' hlV ha, inl_mem_map_swapInl, Equiv.swap_apply_right]
      exact iff_of_true ha (Or.inr (Or.inl ha))
    · rw [h3a l hl hlV' (Or.inr ha), inl_mem_map_inl]
      simp [hlV, ha]

lemma rel_inl_inr (ε : ℤˣ) {l : κ} (hl : l ∈ J) (hlV' : l ∉ onlyOn f a b (-ε))
    (u : onlyOn f a b ε) :
    (Sum.inr u : κ ⊕ onlyOn f a b ε) ∉
      rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) := by
  obtain ⟨-, -, -, h3a, h3b, -⟩ := H.dbl_ex ε rfl
  by_cases h : l ∈ onlyOn f a b ε ∨ a ∉ rel (deriv l (toReal f))
  · rw [h3a l hl hlV' h]
    exact inr_notMem_map_inl u
  · push Not at h
    rw [h3b l hl hlV' h.1 h.2]
    exact inr_notMem_map_swapInl u

end Setup

end Setup

/-! ### The potential `∑_y |I_y|²` -/

section Counts

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `|I_y|`: the number of indices of `J` whose derivative depends on `y`. -/
noncomputable def cnt (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (y : κ) : ℕ :=
  ∑ l ∈ J, if y ∈ rel (deriv l (toReal f)) then 1 else 0

/-- The potential `∑_y |I_y|²`. -/
noncomputable def pot (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) : ℕ :=
  ∑ y, cnt f J y ^ 2

/-- The number of indices of `J ∩ V` whose derivative depends on `y`. -/
noncomputable def cntIn (f : (κ → ℤˣ) → ℤˣ) (J V : Finset κ) (y : κ) : ℕ :=
  ∑ l ∈ J, if l ∈ V ∧ y ∈ rel (deriv l (toReal f)) then 1 else 0

/-- The number of indices of `J \ (V ∪ V')` whose derivative depends on `y`. -/
noncomputable def cntOut (f : (κ → ℤˣ) → ℤˣ) (J V V' : Finset κ) (y : κ) : ℕ :=
  ∑ l ∈ J, if l ∉ V ∧ l ∉ V' ∧ y ∈ rel (deriv l (toReal f)) then 1 else 0

lemma cntOut_comm (f : (κ → ℤˣ) → ℤˣ) (J V V' : Finset κ) (y : κ) :
    cntOut f J V V' y = cntOut f J V' V y :=
  Finset.sum_congr rfl fun _ _ => if_congr (by tauto) rfl rfl

lemma notMem_onlyOn_neg_of_mem {f : (κ → ℤˣ) → ℤˣ} {a b l : κ} {ε : ℤˣ}
    (h : l ∈ onlyOn f a b ε) : l ∉ onlyOn f a b (-ε) := fun h2 =>
  Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) h (onlyOn_subset f a b (-ε) h2)

lemma cnt_eq (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (a b : κ) (ε : ℤˣ) (y : κ) :
    cnt f J y = cntIn f J (onlyOn f a b ε) y + cntIn f J (onlyOn f a b (-ε)) y +
      cntOut f J (onlyOn f a b ε) (onlyOn f a b (-ε)) y := by
  rw [cnt, cntIn, cntIn, cntOut, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l ∈ onlyOn f a b ε
  · have h2 := notMem_onlyOn_neg_of_mem h1
    simp [h1, h2]
  · by_cases h2 : l ∈ onlyOn f a b (-ε)
    · simp [h1, h2]
    · simp [h1, h2]

lemma cnt_le_card (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (y : κ) : cnt f J y ≤ J.card := by
  unfold cnt
  calc ∑ l ∈ J, (if y ∈ rel (deriv l (toReal f)) then 1 else 0)
      ≤ ∑ _l ∈ J, 1 := Finset.sum_le_sum fun l _ => by split_ifs <;> omega
    _ = J.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]

lemma pot_le {L : Type*} {I₀ : ℝ} {r₀ c : ℕ} {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L}
    (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) : pot f J ≤ 2 ^ c * (2 ^ c * r₀) := by
  have h2 : ∑ y, cnt f J y = J.card * r₀ := by
    unfold cnt
    rw [Finset.sum_comm]
    have : ∀ l ∈ J, ∑ y, (if y ∈ rel (deriv l (toReal f)) then 1 else 0) = r₀ := by
      intro l hl
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter,
        hJ.card_rel l hl]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have hJc := hJ.card_le hI
  calc pot f J = ∑ y, cnt f J y * cnt f J y := by
        rw [pot]
        exact Finset.sum_congr rfl fun y _ => sq _
    _ ≤ ∑ y, cnt f J y * J.card :=
        Finset.sum_le_sum fun y _ => Nat.mul_le_mul_left _ (cnt_le_card f J y)
    _ = J.card * (J.card * r₀) := by rw [← Finset.sum_mul, h2]; ring
    _ ≤ 2 ^ c * (2 ^ c * r₀) := Nat.mul_le_mul hJc (Nat.mul_le_mul_right _ hJc)

lemma sum_mem_eq_sum_ite {M : Type*} [AddCommMonoid M] (V : Finset κ) (F : κ → M) :
    ∑ y ∈ V, F y = ∑ y, if y ∈ V then F y else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end Counts

section DblCounts

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c d : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L} {a b : κ}

namespace Setup

variable (H : Setup d I₀ r₀ c f J lab a b)
include H

lemma cnt_dbl (ε : ℤˣ) (y' : κ ⊕ onlyOn f a b ε) :
    cnt (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) y' =
      ∑ l ∈ J, ((if l ∉ onlyOn f a b (-ε) then
          (if y' ∈ rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) then 1
            else 0) else 0) +
        (if l ∈ onlyOn f a b ε then
          (if y' ∈ (rel (deriv l (toReal f))).map (dblIdx (onlyOn f a b ε)) then 1 else 0)
          else 0)) := by
  obtain ⟨-, -, -, -, -, h4⟩ := H.dbl_ex ε rfl
  unfold cnt
  rw [dblFam, Finset.sum_disjSum, Finset.sum_add_distrib]
  have e1 : ∑ l ∈ J.filter (· ∉ onlyOn f a b (-ε)),
      (if y' ∈ rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) then 1
        else 0) =
      ∑ l ∈ J, (if l ∉ onlyOn f a b (-ε) then
        (if y' ∈ rel (deriv (Sum.inl l) (toReal (dbl a b ε (onlyOn f a b ε) f))) then 1
          else 0) else 0) := Finset.sum_filter _ _
  have e2 : ∑ v ∈ J.subtype (· ∈ onlyOn f a b ε),
      (if y' ∈ rel (deriv (Sum.inr v) (toReal (dbl a b ε (onlyOn f a b ε) f))) then 1
        else 0) =
      ∑ l ∈ J, (if l ∈ onlyOn f a b ε then
        (if y' ∈ (rel (deriv l (toReal f))).map (dblIdx (onlyOn f a b ε)) then 1 else 0)
        else 0) := by
    calc _ = ∑ l ∈ J.filter (· ∈ onlyOn f a b ε),
          (if y' ∈ (rel (deriv l (toReal f))).map (dblIdx (onlyOn f a b ε)) then 1 else 0) := by
          rw [← Finset.sum_subtype_eq_sum_filter]
          exact Finset.sum_congr rfl fun v _ => by rw [h4 v]
      _ = _ := Finset.sum_filter _ _
  rw [e1, e2]

lemma cnt_dbl_inl (ε : ℤˣ) {y : κ} (hya : y ≠ a) (hyb : y ≠ b) :
    cnt (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε)))
        (Sum.inl y) =
      cntIn f J (onlyOn f a b ε) y + cntOut f J (onlyOn f a b ε) (onlyOn f a b (-ε)) y +
        (if y ∈ onlyOn f a b ε then 0 else cntIn f J (onlyOn f a b ε) y) := by
  rw [H.cnt_dbl ε]
  by_cases hyV : y ∈ onlyOn f a b ε
  · rw [if_pos hyV, add_zero, cntIn, cntOut, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [inl_mem_map_dblIdx]
    by_cases h1 : l ∈ onlyOn f a b ε
    · have h2 := notMem_onlyOn_neg_of_mem h1
      rw [if_pos h2]
      simp only [H.rel_inl_of_ne ε hl h2 hya hyb]
      simp [h1, hyV]
    · by_cases h2 : l ∈ onlyOn f a b (-ε)
      · simp [h1, h2]
      · rw [if_pos h2]
        simp only [H.rel_inl_of_ne ε hl h2 hya hyb]
        simp [h1, h2]
  · rw [if_neg hyV, cntIn, cntOut, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [inl_mem_map_dblIdx]
    by_cases h1 : l ∈ onlyOn f a b ε
    · have h2 := notMem_onlyOn_neg_of_mem h1
      rw [if_pos h2]
      simp only [H.rel_inl_of_ne ε hl h2 hya hyb]
      simp [h1, hyV]
    · by_cases h2 : l ∈ onlyOn f a b (-ε)
      · simp [h1, h2]
      · rw [if_pos h2]
        simp only [H.rel_inl_of_ne ε hl h2 hya hyb]
        simp [h1, h2]

lemma cnt_dbl_inr (ε : ℤˣ) (u : onlyOn f a b ε) :
    cnt (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε)))
        (Sum.inr u) = cntIn f J (onlyOn f a b ε) u.1 := by
  rw [H.cnt_dbl ε, cntIn]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [inr_mem_map_dblIdx]
  by_cases h2 : l ∈ onlyOn f a b (-ε)
  · have h1 : l ∉ onlyOn f a b ε := fun h1 => notMem_onlyOn_neg_of_mem h1 h2
    simp [h1, h2]
  · rw [if_pos h2, if_neg (H.rel_inl_inr ε hl h2 u)]
    by_cases h1 : l ∈ onlyOn f a b ε
    · simp [h1]
    · simp [h1]

lemma cnt_dbl_a (ε : ℤˣ) :
    cnt (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε)))
        (Sum.inl a) = 2 * cntIn f J (onlyOn f a b ε) a := by
  rw [H.cnt_dbl ε, cntIn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [inl_mem_map_dblIdx]
  have haV := notMem_onlyOn_left f a b ε
  by_cases h1 : l ∈ onlyOn f a b ε
  · have h2 := notMem_onlyOn_neg_of_mem h1
    have ha := (H.ab_mem hl h1).1
    rw [if_pos h2]
    simp only [H.rel_inl_a ε hl h2]
    simp [h1, ha, haV]
  · by_cases h2 : l ∈ onlyOn f a b (-ε)
    · simp [h1, h2]
    · rw [if_pos h2]
      simp only [H.rel_inl_a ε hl h2]
      simp [h1]

lemma cnt_dbl_b (ε : ℤˣ) :
    cnt (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε)))
        (Sum.inl b) = 2 * cntIn f J (onlyOn f a b ε) b +
      cntOut f J (onlyOn f a b ε) (onlyOn f a b (-ε)) a +
      cntOut f J (onlyOn f a b ε) (onlyOn f a b (-ε)) b := by
  rw [H.cnt_dbl ε, cntIn, cntOut, cntOut, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [inl_mem_map_dblIdx]
  have hbV := notMem_onlyOn_right f a b ε
  by_cases h1 : l ∈ onlyOn f a b ε
  · have h2 := notMem_onlyOn_neg_of_mem h1
    have hb := (H.ab_mem hl h1).2
    rw [if_pos h2]
    simp only [H.rel_inl_b ε hl h2]
    simp [h1, hb, hbV]
  · by_cases h2 : l ∈ onlyOn f a b (-ε)
    · simp [h1, h2]
    · rw [if_pos h2]
      simp only [H.rel_inl_b ε hl h2]
      by_cases ha : a ∈ rel (deriv l (toReal f))
      · have hb : b ∉ rel (deriv l (toReal f)) :=
          (H.other hl h1 h2).resolve_left (not_not.mpr ha)
        simp [h1, h2, ha, hb]
      · simp [h1, h2, ha]

lemma cntIn_a_eq_b (ε : ℤˣ) :
    cntIn f J (onlyOn f a b ε) a = cntIn f J (onlyOn f a b ε) b := by
  unfold cntIn
  refine Finset.sum_congr rfl fun l hl => ?_
  by_cases h1 : l ∈ onlyOn f a b ε
  · simp [h1, (H.ab_mem hl h1).1, (H.ab_mem hl h1).2]
  · simp [h1]

lemma cnt_zero_of_mem {ε : ℤˣ} {y : κ} (hy : y ∈ onlyOn f a b ε) :
    cntIn f J (onlyOn f a b (-ε)) y = 0 ∧
      cntOut f J (onlyOn f a b ε) (onlyOn f a b (-ε)) y = 0 := by
  constructor
  · refine Finset.sum_eq_zero fun l hl => if_neg ?_
    rintro ⟨h2, hyl⟩
    exact notMem_onlyOn_neg_of_mem (H.onSide_of_rel hy hl hyl) h2
  · refine Finset.sum_eq_zero fun l hl => if_neg ?_
    rintro ⟨h1, -, hyl⟩
    exact h1 (H.onSide_of_rel hy hl hyl)

lemma pot_dbl (ε : ℤˣ) :
    pot (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) =
      ∑ y, cnt (dbl a b ε (onlyOn f a b ε) f)
          (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.inl y) ^ 2 +
        ∑ y ∈ onlyOn f a b ε, cntIn f J (onlyOn f a b ε) y ^ 2 := by
  rw [pot, Fintype.sum_sum_type]
  congr 1
  rw [← Finset.sum_coe_sort (onlyOn f a b ε)]
  exact Finset.sum_congr rfl fun u _ => by rw [H.cnt_dbl_inr ε u]

/-- The sum of the potentials of the two constructions of (7): with `u_ε(y)` the number of sets
on the side `ε` whose derivative depends on `y`, it exceeds twice the potential by
`2 (u_+ - u_-)²` at every `y ∉ e` relevant on both sides, and by `4 (u_+ - u_-)² + 4 n_a n_b`
at `e = {a, b}`. -/
lemma pot_dbl_sum :
    ((pot (dbl a b 1 (onlyOn f a b 1) f) (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1))) : ℤ) +
        pot (dbl a b (-1) (onlyOn f a b (-1)) f)
          (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1))))) =
      2 * pot f J +
        (4 * ((cntIn f J (onlyOn f a b 1) a : ℤ) - cntIn f J (onlyOn f a b (-1)) a) ^ 2 +
          4 * (cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) a : ℤ) *
            cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) b) +
        ∑ y ∈ (univ.erase a).erase b,
          (if y ∈ onlyOn f a b 1 ∨ y ∈ onlyOn f a b (-1) then 0 else
            2 * ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2) := by
  obtain ⟨X, hX⟩ : ∃ X : κ → ℤ, ∀ y, X y =
      ((cnt (dbl a b 1 (onlyOn f a b 1) f) (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1)))
          (Sum.inl y) : ℤ) ^ 2 +
        (if y ∈ onlyOn f a b 1 then (cntIn f J (onlyOn f a b 1) y : ℤ) ^ 2 else 0)) +
      ((cnt (dbl a b (-1) (onlyOn f a b (-1)) f)
          (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1)))) (Sum.inl y) : ℤ) ^ 2 +
        (if y ∈ onlyOn f a b (-1) then (cntIn f J (onlyOn f a b (-1)) y : ℤ) ^ 2 else 0)) :=
    ⟨_, fun _ => rfl⟩
  have e1 : ((pot (dbl a b 1 (onlyOn f a b 1) f)
      (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1))) : ℤ) +
        pot (dbl a b (-1) (onlyOn f a b (-1)) f)
          (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1))))) = ∑ y, X y := by
    rw [H.pot_dbl 1, H.pot_dbl (-1)]
    push_cast
    rw [sum_mem_eq_sum_ite (onlyOn f a b 1), sum_mem_eq_sum_ite (onlyOn f a b (-1)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => (hX y).symm
  have e2 : (pot f J : ℤ) = ∑ y, (cnt f J y : ℤ) ^ 2 := by
    rw [pot]
    push_cast
    rfl
  have hsplit : ∀ F : κ → ℤ, ∑ y, F y = F a + F b + ∑ y ∈ (univ.erase a).erase b, F y := by
    intro F
    rw [← Finset.add_sum_erase _ F (Finset.mem_univ a),
      ← Finset.add_sum_erase _ F (Finset.mem_erase.mpr ⟨H.hab.symm, Finset.mem_univ b⟩)]
    ring
  have hrest : ∀ y ∈ (univ.erase a).erase b, X y = 2 * (cnt f J y : ℤ) ^ 2 +
      (if y ∈ onlyOn f a b 1 ∨ y ∈ onlyOn f a b (-1) then 0 else
        2 * ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2) := by
    intro y hy
    have hyb : y ≠ b := Finset.ne_of_mem_erase hy
    have hya : y ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
    rw [hX y, H.cnt_dbl_inl 1 hya hyb, H.cnt_dbl_inl (-1) hya hyb, cnt_eq f J a b 1 y]
    simp only [neg_neg]
    rw [cntOut_comm f J (onlyOn f a b (-1)) (onlyOn f a b 1)]
    by_cases h1 : y ∈ onlyOn f a b 1
    · have h2 : y ∉ onlyOn f a b (-1) := notMem_onlyOn_neg_of_mem h1
      obtain ⟨hq, ht⟩ := H.cnt_zero_of_mem h1
      rw [hq, ht]
      simp only [h1, h2, ↓reduceIte, true_or]
      push_cast
      ring
    · by_cases h2 : y ∈ onlyOn f a b (-1)
      · obtain ⟨hq, ht⟩ := H.cnt_zero_of_mem h2
        simp only [neg_neg] at hq ht
        rw [cntOut_comm] at ht
        rw [hq, ht]
        simp only [h1, h2, ↓reduceIte, or_true]
        push_cast
        ring
      · simp only [h1, h2, ↓reduceIte, or_self]
        push_cast
        ring
  have hab' : X a + X b = 2 * (cnt f J a : ℤ) ^ 2 + 2 * (cnt f J b : ℤ) ^ 2 +
      (4 * ((cntIn f J (onlyOn f a b 1) a : ℤ) - cntIn f J (onlyOn f a b (-1)) a) ^ 2 +
        4 * (cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) a : ℤ) *
          cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) b) := by
    have haV1 := notMem_onlyOn_left f a b 1
    have haV2 := notMem_onlyOn_left f a b (-1)
    have hbV1 := notMem_onlyOn_right f a b 1
    have hbV2 := notMem_onlyOn_right f a b (-1)
    rw [hX a, hX b, H.cnt_dbl_a 1, H.cnt_dbl_a (-1), H.cnt_dbl_b 1, H.cnt_dbl_b (-1),
      cnt_eq f J a b 1 a, cnt_eq f J a b 1 b]
    simp only [neg_neg]
    rw [cntOut_comm f J (onlyOn f a b (-1)) (onlyOn f a b 1) a,
      cntOut_comm f J (onlyOn f a b (-1)) (onlyOn f a b 1) b,
      ← H.cntIn_a_eq_b 1, ← H.cntIn_a_eq_b (-1)]
    simp only [haV1, haV2, hbV1, hbV2, ↓reduceIte]
    push_cast
    ring
  have s2 : ∑ y, (cnt f J y : ℤ) ^ 2 = (cnt f J a : ℤ) ^ 2 + (cnt f J b : ℤ) ^ 2 +
      ∑ y ∈ (univ.erase a).erase b, (cnt f J y : ℤ) ^ 2 := hsplit _
  have s3 : ∑ y ∈ (univ.erase a).erase b, X y =
      2 * ∑ y ∈ (univ.erase a).erase b, (cnt f J y : ℤ) ^ 2 +
        ∑ y ∈ (univ.erase a).erase b,
          (if y ∈ onlyOn f a b 1 ∨ y ∈ onlyOn f a b (-1) then 0 else
            2 * ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2) := by
    rw [Finset.sum_congr rfl hrest, Finset.sum_add_distrib, Finset.mul_sum]
  rw [e1, e2, hsplit X, s2, s3]
  linear_combination hab'

lemma pot_dbl_ge :
    2 * (pot f J : ℤ) ≤
        (pot (dbl a b 1 (onlyOn f a b 1) f) (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1))) : ℤ) +
          pot (dbl a b (-1) (onlyOn f a b (-1)) f)
            (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1)))) ∧
      ∀ y, y ≠ a → y ≠ b → y ∉ onlyOn f a b 1 → y ∉ onlyOn f a b (-1) →
        2 * (pot f J : ℤ) +
            2 * ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2 ≤
          (pot (dbl a b 1 (onlyOn f a b 1) f)
              (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1))) : ℤ) +
            pot (dbl a b (-1) (onlyOn f a b (-1)) f)
              (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1)))) := by
  rw [H.pot_dbl_sum]
  have hE : 0 ≤ 4 * ((cntIn f J (onlyOn f a b 1) a : ℤ) - cntIn f J (onlyOn f a b (-1)) a) ^ 2 +
      4 * (cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) a : ℤ) *
        cntOut f J (onlyOn f a b 1) (onlyOn f a b (-1)) b := by positivity
  have hS : ∀ y ∈ (univ.erase a).erase b, (0 : ℤ) ≤
      (if y ∈ onlyOn f a b 1 ∨ y ∈ onlyOn f a b (-1) then 0 else
        2 * ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2) :=
    fun y _ => by split_ifs <;> positivity
  refine ⟨by linarith [Finset.sum_nonneg hS], fun y hya hyb h1 h2 => ?_⟩
  have hy : y ∈ (univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, Finset.mem_univ y⟩⟩
  have h := Finset.single_le_sum hS hy
  rw [if_neg (by tauto : ¬ (y ∈ onlyOn f a b 1 ∨ y ∈ onlyOn f a b (-1)))] at h
  linarith

/-- The construction of (7) applied to a covering family covers the new cube. -/
lemma full_dbl (ε : ℤˣ) (hcov : ∀ x, indF f J x = 1)
    (w : κ ⊕ onlyOn f a b ε → ℤˣ) :
    indF (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) w =
      1 := by
  obtain ⟨-, -, hFw, -, -, -⟩ := H.dbl_ex ε rfl
  have h := hFw (fun _ => 1) w
  simp only [Sum.elim_lam_const_lam_const, one_mul] at h
  unfold indF
  rw [h]
  exact hcov _

end Setup

end DblCounts

/-! ### The union `B_y` -/

section BindF

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L}

/-- `1_{B_y} = ∑_{j ∈ I_y} 1_{A_j}`. -/
noncomputable def bindF (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (y : κ) (x : κ → ℤˣ) : ℝ :=
  ∑ l ∈ J, (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) *
    (if x ∈ hull (supp (deriv l (toReal f))) then 1 else 0)

lemma sum_bindF_mul (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (y : κ) (G : (κ → ℤˣ) → ℝ) :
    ∑ x, bindF f J y x * G x = ∑ l ∈ J, (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) *
      ∑ x ∈ hull (supp (deriv l (toReal f))), G x := by
  unfold bindF
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  have h : ∀ x, (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) *
      (if x ∈ hull (supp (deriv l (toReal f))) then 1 else 0) * G x =
      if x ∈ hull (supp (deriv l (toReal f))) then
        (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) * G x else 0 := by
    intro x
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_ite_mem, Finset.univ_inter]

lemma exists_of_bindF_ne_zero {y : κ} {x : κ → ℤˣ} (h : bindF f J y x ≠ 0) :
    ∃ l ∈ J, y ∈ rel (deriv l (toReal f)) ∧ x ∈ hull (supp (deriv l (toReal f))) := by
  obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨l, hl, ?_, ?_⟩
  · by_contra h'
    rw [if_neg h', zero_mul] at hne
    exact hne rfl
  · by_contra h'
    rw [if_neg h', mul_zero] at hne
    exact hne rfl

lemma flat_unique (hle : ∀ x, indF f J x ≤ 1) {x : κ → ℤˣ} {l l' : κ} (hl : l ∈ J)
    (hl' : l' ∈ J) (hx : x ∈ hull (supp (deriv l (toReal f))))
    (hx' : x ∈ hull (supp (deriv l' (toReal f)))) : l = l' := by
  by_contra hne
  have h2 : (2 : ℝ) ≤ indF f J x := by
    unfold indF
    calc (2 : ℝ) = ∑ k ∈ {l, l'},
          if x ∈ hull (supp (deriv k (toReal f))) then (1 : ℝ) else 0 := by
          rw [Finset.sum_pair hne, if_pos hx, if_pos hx']
          norm_num
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by
            split_ifs <;> norm_num
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hl
          · rw [Finset.mem_singleton.mp hk]
            exact hl'
  linarith [hle x]

lemma exists_flat (hcov : ∀ x, indF f J x = 1) (x : κ → ℤˣ) :
    ∃ l ∈ J, x ∈ hull (supp (deriv l (toReal f))) := by
  have h : indF f J x ≠ 0 := by
    rw [hcov x]
    exact one_ne_zero
  obtain ⟨l, hl, hxl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨l, hl, by_contra fun hx => hxl (if_neg hx)⟩

lemma bindF_eq (hle : ∀ x, indF f J x ≤ 1) (y : κ) {x : κ → ℤˣ} {l : κ} (hl : l ∈ J)
    (hx : x ∈ hull (supp (deriv l (toReal f)))) :
    bindF f J y x = if y ∈ rel (deriv l (toReal f)) then 1 else 0 := by
  unfold bindF
  rw [Finset.sum_eq_single l]
  · rw [if_pos hx, mul_one]
  · intro l' hl' hne
    have : x ∉ hull (supp (deriv l' (toReal f))) := fun h => hne (flat_unique hle hl' hl h hx)
    rw [if_neg this, mul_zero]
  · intro h
    exact absurd hl h

/-- `1_{B_y}` does not depend on `x_y`. -/
lemma bindF_flip (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀) (hcov : ∀ x, indF f J x = 1)
    (y : κ) (x : κ → ℤˣ) : bindF f J y (flip y x) = bindF f J y x := by
  obtain ⟨l₁, hl₁, hx₁⟩ := exists_flat hcov x
  obtain ⟨l₂, hl₂, hx₂⟩ := exists_flat hcov (flip y x)
  rw [bindF_eq hJ.le_one y hl₂ hx₂, bindF_eq hJ.le_one y hl₁ hx₁]
  have key : ∀ {l l' : κ} {z : κ → ℤˣ}, l ∈ J → l' ∈ J →
      z ∈ hull (supp (deriv l (toReal f))) → flip y z ∈ hull (supp (deriv l' (toReal f))) →
      y ∉ rel (deriv l (toReal f)) → l = l' := by
    intro l l' z hl hl' hz hz' hy
    have hyE : y ∉ eqIdx (supp (deriv l (toReal f))) := by
      intro hmem
      rw [mem_eqIdx] at hmem
      obtain ⟨β, hβ, hlk⟩ := hmem
      exact hy (mem_rel_of_linked (Ne.symm hβ) hlk (hJ.supp_nonempty hI hl))
    have hz'' : flip y z ∈ hull (supp (deriv l (toReal f))) :=
      (flip_mem_hull_iff (hJ.supp_nonempty hI hl) hyE).mpr hz
    exact flat_unique hJ.le_one hl hl' hz'' hz'
  by_cases h1 : y ∈ rel (deriv l₁ (toReal f))
  · by_cases h2 : y ∈ rel (deriv l₂ (toReal f))
    · rw [if_pos h1, if_pos h2]
    · have h := key hl₂ hl₁ hx₂ (by rwa [flip_flip]) h2
      rw [h] at h2
      exact absurd h1 h2
  · have h := key hl₁ hl₂ hx₁ hx₂ h1
    rw [h]

lemma fourier_bindF_eq_zero (hJ : Good I₀ r₀ c f J lab) (hI : 0 < I₀)
    (hcov : ∀ x, indF f J x = 1) {y : κ} {S : Finset κ} (hy : y ∈ S) :
    fourier (bindF f J y) S = 0 := by
  rw [fourier]
  have h := sum_eq_zero_of_flip_neg y (fun x => bindF f J y x * chi S x) fun x => by
    rw [bindF_flip hJ hI hcov, chi_flip_of_mem hy, mul_neg]
  rw [h, mul_zero]

end BindF

section BindDbl

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Type*} {I₀ : ℝ} {r₀ c d : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L} {a b : κ}

namespace Setup

variable (H : Setup d I₀ r₀ c f J lab a b)
include H

/-- For `y ∉ V_ε ∪ e`, the new union at `y` is the construction applied to the old one. -/
lemma bindF_dbl (ε : ℤˣ) {y : κ} (hya : y ≠ a) (hyb : y ≠ b) (hyV : y ∉ onlyOn f a b ε)
    (w : κ ⊕ onlyOn f a b ε → ℤˣ) :
    bindF (dbl a b ε (onlyOn f a b ε) f) (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε)))
        (Sum.inl y) w = dbl a b ε (onlyOn f a b ε) (bindF f J y) w := by
  obtain ⟨-, -, hFw, -, -, h4⟩ := H.dbl_ex ε rfl
  rw [dbl_eq_dblPt]
  have h := hFw (fun l => if y ∈ rel (deriv l (toReal f)) then 1 else 0) w
  unfold bindF
  rw [← h]
  refine Finset.sum_congr rfl fun l' hl' => ?_
  congr 1
  rcases l' with l | v
  · obtain ⟨hl, hlV'⟩ := inl_mem_dblFam.mp hl'
    simp only [Sum.elim_inl]
    exact if_congr (H.rel_inl_of_ne ε hl hlV' hya hyb) rfl rfl
  · simp only [Sum.elim_inr]
    rw [h4 v]
    exact if_congr (by rw [inl_mem_map_dblIdx]; exact and_iff_left hyV) rfl rfl

lemma sum_hull_pair {l : κ} (hl : l ∈ J) :
    ∑ x ∈ hull (supp (deriv l (toReal f))), chi {a, b} x =
      ((if l ∈ onlyOn f a b 1 then (1 : ℝ) else 0) -
          (if l ∈ onlyOn f a b (-1) then 1 else 0)) *
        (hull (supp (deriv l (toReal f)))).card := by
  have hchi : ∀ x : κ → ℤˣ, chi {a, b} x = sgn (x a * x b) := fun x => by
    rw [chi, Finset.prod_pair H.hab, sgn_mul]
  by_cases h1 : l ∈ onlyOn f a b 1
  · have h2 : l ∉ onlyOn f a b (-1) := notMem_onlyOn_neg_of_mem h1
    rw [if_pos h1, if_neg h2, sub_zero, one_mul, Finset.card_eq_sum_ones,
      Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hchi, hull_side (H.hne hl) (fun z hz => H.side h1 hz) x hx, sgn_one]
  · by_cases h2 : l ∈ onlyOn f a b (-1)
    · rw [if_neg h1, if_pos h2, zero_sub, neg_one_mul, Finset.card_eq_sum_ones,
        Nat.cast_sum, Nat.cast_one, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hchi, hull_side (H.hne hl) (fun z hz => H.side h2 hz) x hx, sgn_neg, sgn_one]
    · rw [if_neg h1, if_neg h2, sub_zero, zero_mul]
      by_contra hne
      obtain ⟨a', ha', b', hb', hab', hlk⟩ :=
        exists_linked_of_sum_chi ⟨a, Finset.mem_insert_self a {b}⟩ hne
      have hlk' : Linked (supp (deriv l (toReal f))) a b := by
        rw [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
        rcases ha' with e1 | e1 <;> rcases hb' with e2 | e2 <;> rw [e1, e2] at hlk hab'
        · exact absurd rfl hab'
        · exact hlk
        · exact hlk.symm
        · exact absurd rfl hab'
      obtain ⟨x₀, hx₀⟩ := H.hne hl
      have hmem := mem_onlyOn_of_side H.hab (x₀ a * x₀ b) (H.hla hl) (H.hlb hl) (H.hne hl)
        fun x hx => hlk' x hx x₀ hx₀
      rcases Int.units_eq_one_or (x₀ a * x₀ b) with h | h
      · rw [h] at hmem
        exact h1 hmem
      · rw [h] at hmem
        exact h2 hmem

/-- If the sets on the two sides of `e` are equally many in `I_y`, then `1̂_{B_y}(e) = 0`. -/
lemma fourier_pair_eq_zero {y : κ}
    (h : cntIn f J (onlyOn f a b 1) y = cntIn f J (onlyOn f a b (-1)) y) :
    fourier (bindF f J y) {a, b} = 0 := by
  rw [fourier, sum_bindF_mul]
  have hcard : ∀ l ∈ J, ((hull (supp (deriv l (toReal f)))).card : ℝ) =
      2 ^ Fintype.card κ / 2 ^ c := by
    intro l hl
    have h' := card_hull_mul (H.hne hl)
    rw [H.hJ.eqCount_eq l hl] at h'
    rw [eq_div_iff (by positivity)]
    exact_mod_cast h'
  have e : ∑ l ∈ J, (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) *
      ∑ x ∈ hull (supp (deriv l (toReal f))), chi {a, b} x =
      ((cntIn f J (onlyOn f a b 1) y : ℝ) - cntIn f J (onlyOn f a b (-1)) y) *
        (2 ^ Fintype.card κ / 2 ^ c) := by
    rw [cntIn, cntIn, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [H.sum_hull_pair hl, hcard l hl]
    by_cases hy : y ∈ rel (deriv l (toReal f)) <;>
      by_cases h1 : l ∈ onlyOn f a b 1 <;> by_cases h2 : l ∈ onlyOn f a b (-1) <;>
      simp [hy, h1, h2]
  rw [e, h, sub_self, zero_mul, mul_zero]

end Setup

end BindDbl

/-! ### Families of maximal potential -/

section Optimal

variable {κ : Type} [Fintype κ] [DecidableEq κ] {L : Type} {I₀ : ℝ} {r₀ c d Q : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L} {a b : κ}

/-- A maximizer with a good family of flats covering the cube, of potential `Q`. -/
def Opt (d : ℕ) (I₀ : ℝ) (r₀ c Q : ℕ) (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L) :
    Prop :=
  IsMax d f ∧ Good I₀ r₀ c f J lab ∧ (∀ x, indF f J x = 1) ∧ pot f J = Q

/-- `Q` bounds the potential of every covering good family of a maximizer. -/
def PotBound (d : ℕ) (I₀ : ℝ) (r₀ c Q : ℕ) (L : Type) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L),
    IsMax d f → Good I₀ r₀ c f J lab → (∀ x, indF f J x = 1) → pot f J ≤ Q

/-- `w_S` is constant on `B_y` and on `{D_y f ≠ 0}`. -/
def Const (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (y : κ) (S : Finset κ) : Prop :=
  ∃ σ : ℝ, (∀ x, bindF f J y x ≠ 0 → chi S x = σ) ∧
    (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ)

/-- The claim of Lemma 7 for the sets of size `< s`, over all families of potential `Q`. -/
def IHyp (d : ℕ) (I₀ : ℝ) (r₀ c Q : ℕ) (L : Type) (s : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L),
    Opt d I₀ r₀ c Q f J lab → ∀ (y : κ) (T : Finset κ), T.card < s →
      fourier (bindF f J y) T ≠ 0 → Const f J y T

/-- For `e = {a, b} ⊆ S`: `S = e ∪ (S \ e)` and `w_S = w_e w_{S \ e}`. -/
lemma exists_erase_pair (hab : a ≠ b) {S : Finset κ} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ T : Finset κ, a ∉ T ∧ b ∉ T ∧ insert a (insert b T) = S ∧ T.card < S.card ∧
      ∀ x : κ → ℤˣ, chi S x = sgn (x a * x b) * chi T x := by
  have hbS : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have haT : a ∉ (S.erase a).erase b := fun h =>
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h) rfl
  have hbT : b ∉ (S.erase a).erase b := fun h => Finset.ne_of_mem_erase h rfl
  have hins : insert a (insert b ((S.erase a).erase b)) = S := by
    rw [Finset.insert_erase hbS, Finset.insert_erase ha]
  refine ⟨(S.erase a).erase b, haT, hbT, hins,
    (Finset.card_erase_lt_of_mem hbS).trans (Finset.card_erase_lt_of_mem ha), fun x => ?_⟩
  have haT' : a ∉ insert b ((S.erase a).erase b) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hab, haT⟩
  conv_lhs => rw [← hins]
  rw [sgn_mul, chi, chi, Finset.prod_insert haT', Finset.prod_insert hbT, mul_assoc]

namespace Setup

variable (H : Setup d I₀ r₀ c f J lab a b)
include H

/-- For a family of maximal potential, both constructions of (7) have maximal potential, and
`u_+ = u_-` at every `y ∉ e` relevant on both sides. -/
lemma opt_dbl (hO : Opt d I₀ r₀ c Q f J lab) (hQ : PotBound d I₀ r₀ c Q L) :
    (∀ ε : ℤˣ, Opt d I₀ r₀ c Q (dbl a b ε (onlyOn f a b ε) f)
      (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.elim lab fun v => lab v.1)) ∧
    ∀ {y : κ}, y ≠ a → y ≠ b → y ∉ onlyOn f a b 1 → y ∉ onlyOn f a b (-1) →
      cntIn f J (onlyOn f a b 1) y = cntIn f J (onlyOn f a b (-1)) y := by
  have hfull : ∀ ε : ℤˣ, IsMax d (dbl a b ε (onlyOn f a b ε) f) ∧
      Good I₀ r₀ c (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.elim lab fun v => lab v.1) ∧
      ∀ w, indF (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) w = 1 := fun ε => by
    obtain ⟨h1, h2, -⟩ := H.dbl_ex ε rfl
    exact ⟨h1, h2, H.full_dbl ε hO.2.2.1⟩
  have hle : ∀ ε : ℤˣ, pot (dbl a b ε (onlyOn f a b ε) f)
      (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) ≤ Q := fun ε => by
    obtain ⟨h1, h2, h3⟩ := hfull ε
    exact hQ _ _ _ _ h1 h2 h3
  obtain ⟨hge, hge'⟩ := H.pot_dbl_ge
  have hp := hO.2.2.2
  have h1 := hle 1
  have h2 := hle (-1)
  refine ⟨fun ε => ?_, fun {y} hya hyb hy1 hy2 => ?_⟩
  · have hε : pot (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) = Q := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> omega
    exact ⟨(hfull ε).1, (hfull ε).2.1, (hfull ε).2.2, hε⟩
  · have h := hge' y hya hyb hy1 hy2
    have h1' : (pot (dbl a b 1 (onlyOn f a b 1) f)
        (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1))) : ℤ) ≤ Q := by exact_mod_cast h1
    have h2' : (pot (dbl a b (-1) (onlyOn f a b (-1)) f)
        (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1)))) : ℤ) ≤ Q := by
      exact_mod_cast h2
    have hp' : (pot f J : ℤ) = Q := by exact_mod_cast hp
    have hsq : ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2 ≤ 0 := by
      linarith
    have h0 : (cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _))
    omega

/-- The case `y ∈ V_ε`: all the sets of `I_y` lie on the side `ε`, so `1̂_{B_y}(S \ e)` and
`1̂_{B_y}(S)` agree up to sign. -/
lemma step_side {y : κ} {S : Finset κ} (ha : a ∈ S) (hb : b ∈ S)
    {ε : ℤˣ} (hy : y ∈ onlyOn f a b ε) (hS : fourier (bindF f J y) S ≠ 0)
    (IH : ∀ T : Finset κ, T.card < S.card → fourier (bindF f J y) T ≠ 0 → Const f J y T) :
    Const f J y S := by
  obtain ⟨T, -, -, -, hTlt, hchi⟩ := exists_erase_pair H.hab ha hb
  have hBside : ∀ x, bindF f J y x ≠ 0 → x a * x b = ε := by
    intro x hx
    obtain ⟨l, hl, hyl, hxl⟩ := exists_of_bindF_ne_zero hx
    exact hull_side (H.hne hl) (fun z hz => H.side (H.onSide_of_rel hy hl hyl) hz) x hxl
  have hsum : ∑ x, bindF f J y x * chi T x = sgn ε * ∑ x, bindF f J y x * chi S x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : bindF f J y x = 0
    · rw [hx, zero_mul, zero_mul, mul_zero]
    · rw [hchi x, hBside x hx]
      linear_combination (-(bindF f J y x * chi T x)) * sgn_mul_self ε
  have hT0 : fourier (bindF f J y) T = sgn ε * fourier (bindF f J y) S := by
    rw [fourier, fourier, hsum]
    ring
  have hTne : fourier (bindF f J y) T ≠ 0 := by
    rw [hT0]
    exact mul_ne_zero (sgn_ne_zero ε) hS
  obtain ⟨σ, hσ1, hσ2⟩ := IH T hTlt hTne
  refine ⟨sgn ε * σ, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hchi x, hBside x hx, hσ1 x hx]
  · rw [hchi x, H.side hy (mem_supp.mpr hx), hσ2 x hx]

/-- The main case `y ∉ e ∪ V_+ ∪ V_-`: `1̂_{B_y}(e) = 0`, hence `1̂_{B_y}(S \ e) = 0`, and on each
side the induction hypothesis for the construction of (7) gives the sign of `w_{S \ e}`. -/
lemma step_main (hO : Opt d I₀ r₀ c Q f J lab) (hQ : PotBound d I₀ r₀ c Q L) {y : κ}
    {S : Finset κ} (ha : a ∈ S) (hb : b ∈ S) (hya : y ≠ a) (hyb : y ≠ b)
    (hy1 : y ∉ onlyOn f a b 1) (hy2 : y ∉ onlyOn f a b (-1))
    (hS : fourier (bindF f J y) S ≠ 0) (IH : IHyp d I₀ r₀ c Q L S.card) :
    Const f J y S := by
  obtain ⟨T, haT, hbT, hins, hTlt, hchi⟩ := exists_erase_pair H.hab ha hb
  have he : fourier (bindF f J y) {a, b} = 0 :=
    H.fourier_pair_eq_zero ((H.opt_dbl hO hQ).2 hya hyb hy1 hy2)
  have hα : ∀ ε : ℤˣ, (2 : ℝ) / 2 ^ Fintype.card κ *
      ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x =
        fourier (bindF f J y) ∅ := by
    intro ε
    have h := sum_side_mul_chi (bindF f J y) H.hab ε (T := ∅) (Finset.notMem_empty a)
      (Finset.notMem_empty b)
    rw [Finset.insert_empty, he, mul_zero, add_zero] at h
    simpa only [chi_empty, mul_one] using h
  have hβ : ∀ ε : ℤˣ, (2 : ℝ) / 2 ^ Fintype.card κ *
      ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x * chi T x =
        fourier (bindF f J y) T + sgn ε * fourier (bindF f J y) S := by
    intro ε
    have h := sum_side_mul_chi (bindF f J y) H.hab ε haT hbT
    rwa [hins] at h
  have hprop : ∀ (ε : ℤˣ) (σ : ℝ), (∀ x, x a * x b = ε → bindF f J y x ≠ 0 → chi T x = σ) →
      ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x * chi T x =
        σ * ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x := by
    intro ε σ h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    by_cases hBx : bindF f J y x = 0
    · rw [hBx]
      ring
    · rw [h x hx.2 hBx]
      ring
  have hT0 : fourier (bindF f J y) T = 0 := by
    by_contra hT0
    obtain ⟨σ, hσ, -⟩ := IH κ f J lab hO y T hTlt hT0
    have e1 := hβ 1
    have e2 := hβ (-1)
    rw [hprop 1 σ (fun x _ hx => hσ x hx), mul_left_comm, hα 1, sgn_one, one_mul] at e1
    rw [hprop (-1) σ (fun x _ hx => hσ x hx), mul_left_comm, hα (-1), sgn_neg, sgn_one] at e2
    exact hS (by linarith)
  have hside : ∀ ε : ℤˣ, ∃ σ : ℝ, ∀ x : κ → ℤˣ, x a * x b = ε →
      (bindF f J y x ≠ 0 → chi T x = σ) ∧ (deriv y (toReal f) x ≠ 0 → chi T x = σ) := by
    intro ε
    have hyV : y ∉ onlyOn f a b ε := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact hy1
      · exact hy2
    have hO' := (H.opt_dbl hO hQ).1 ε
    have hB' : bindF (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.inl y) =
          dbl a b ε (onlyOn f a b ε) (bindF f J y) :=
      funext fun w => H.bindF_dbl ε hya hyb hyV w
    have hD' : deriv (Sum.inl y) (toReal (dbl a b ε (onlyOn f a b ε) f)) =
        dbl a b ε (onlyOn f a b ε) (deriv y (toReal f)) := by
      rw [toReal_dbl, deriv_dbl_inl (toReal f) ε _ hya hyb hyV]
    have hF' : fourier (bindF (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.inl y))
          (T.map Function.Embedding.inl) ≠ 0 := by
      rw [hB']
      have hval : fourier (bindF f J y) T +
          sgn ε * fourier (bindF f J y) (insert a (insert b T)) ≠ 0 := by
        rw [hins, hT0, zero_add]
        exact mul_ne_zero (sgn_ne_zero ε) hS
      by_cases hTV : Disjoint T (onlyOn f a b ε)
      · rw [fourier_dbl_of_disjoint (bindF f J y) H.hab ε (notMem_onlyOn_left f a b ε)
          (notMem_onlyOn_right f a b ε) haT hbT hTV]
        exact hval
      · rw [fourier_dbl_of_not_disjoint (bindF f J y) H.hab ε (notMem_onlyOn_left f a b ε)
          (notMem_onlyOn_right f a b ε) haT hbT hTV]
        exact div_ne_zero hval two_ne_zero
    obtain ⟨σ, hσ1, hσ2⟩ := IH _ _ _ _ hO' (Sum.inl y) (T.map Function.Embedding.inl)
      (by rw [Finset.card_map]; exact hTlt) hF'
    refine ⟨σ, fun x hx => ?_⟩
    have hws : (Sum.elim x fun _ => 1 : κ ⊕ onlyOn f a b ε → ℤˣ) (Sum.inl a) *
        (Sum.elim x fun _ => 1 : κ ⊕ onlyOn f a b ε → ℤˣ) (Sum.inl b) = ε := hx
    have hchiw : chi (T.map Function.Embedding.inl)
        (Sum.elim x fun _ => 1 : κ ⊕ onlyOn f a b ε → ℤˣ) = chi T x := by
      rw [← chi_comp_embedding]
      rfl
    constructor
    · intro hBx
      have h := hσ1 (Sum.elim x fun _ => 1) (by rw [hB', dbl_of_mul_eq _ hws]; exact hBx)
      rwa [hchiw] at h
    · intro hDx
      have h := hσ2 (Sum.elim x fun _ => 1) (by rw [hD', dbl_of_mul_eq _ hws]; exact hDx)
      rwa [hchiw] at h
  obtain ⟨σ₁, h₁⟩ := hside 1
  obtain ⟨σ₂, h₂⟩ := hside (-1)
  have e1 := hβ 1
  have e2 := hβ (-1)
  rw [hprop 1 σ₁ (fun x hx hBx => (h₁ x hx).1 hBx), mul_left_comm, hα 1, hT0, sgn_one, one_mul,
    zero_add] at e1
  rw [hprop (-1) σ₂ (fun x hx hBx => (h₂ x hx).1 hBx), mul_left_comm, hα (-1), hT0, sgn_neg,
    sgn_one, zero_add] at e2
  have h0 : fourier (bindF f J y) ∅ ≠ 0 := fun h => hS (by rw [h, mul_zero] at e1; exact e1.symm)
  have hσ : σ₂ = -σ₁ := by
    have h' : (σ₂ + σ₁) * fourier (bindF f J y) ∅ = 0 := by linear_combination e2 + e1
    have h'' := (mul_eq_zero.mp h').resolve_right h0
    linarith
  refine ⟨σ₁, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hchi x]
    rcases Int.units_eq_one_or (x a * x b) with h | h
    · rw [h, sgn_one, one_mul, (h₁ x h).1 hx]
    · rw [h, sgn_neg, sgn_one, (h₂ x h).1 hx, hσ]
      ring
  · rw [hchi x]
    rcases Int.units_eq_one_or (x a * x b) with h | h
    · rw [h, sgn_one, one_mul, (h₁ x h).2 hx]
    · rw [h, sgn_neg, sgn_one, (h₂ x h).2 hx, hσ]
      ring

end Setup

/-- The induction step on `|S|`. -/
lemma step (hO : Opt d I₀ r₀ c Q f J lab) (hI : 0 < I₀) (hQ : PotBound d I₀ r₀ c Q L)
    {y : κ} {S : Finset κ} (hS : fourier (bindF f J y) S ≠ 0)
    (IH : IHyp d I₀ r₀ c Q L S.card) : Const f J y S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, fun x _ => chi_empty x, fun x _ => chi_empty x⟩
  have hsum : ∑ l ∈ J, (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) *
      ∑ x ∈ hull (supp (deriv l (toReal f))), chi S x ≠ 0 := by
    rw [← sum_bindF_mul]
    intro h0
    apply hS
    rw [fourier, h0, mul_zero]
  obtain ⟨j₀, hj₀, hj₀S⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hsumS : ∑ x ∈ hull (supp (deriv j₀ (toReal f))), chi S x ≠ 0 := by
    intro h
    rw [h, mul_zero] at hj₀S
    exact hj₀S rfl
  obtain ⟨a, ha, b, hb, hab, hlink⟩ := exists_linked_of_sum_chi hSne hsumS
  have H : Setup d I₀ r₀ c f J lab a b := ⟨hO.1, hO.2.1, hI, hab, ⟨j₀, hj₀, hlink⟩⟩
  have hyS : y ∉ S := fun hy => hS (fourier_bindF_eq_zero hO.2.1 hI hO.2.2.1 hy)
  have hya : y ≠ a := fun h => hyS (by rw [h]; exact ha)
  have hyb : y ≠ b := fun h => hyS (by rw [h]; exact hb)
  have IH' : ∀ T : Finset κ, T.card < S.card → fourier (bindF f J y) T ≠ 0 → Const f J y T :=
    fun T hT hT0 => IH κ f J lab hO y T hT hT0
  by_cases hy1 : y ∈ onlyOn f a b 1
  · exact H.step_side ha hb hy1 hS IH'
  by_cases hy2 : y ∈ onlyOn f a b (-1)
  · exact H.step_side ha hb hy2 hS IH'
  exact H.step_main hO hQ ha hb hya hyb hy1 hy2 hS IH

/-- The claim of Lemma 7, by induction on `|S|` over all families of maximal potential. -/
theorem claim (hI : 0 < I₀) (hQ : PotBound d I₀ r₀ c Q L) (s : ℕ) :
    IHyp d I₀ r₀ c Q L s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro κ _ _ f J lab hO y T hT hT0
    exact step hO hI hQ hT0 fun κ' _ _ g J' lab' hO' y' T' hT' hT'0 =>
      ih T.card hT κ' g J' lab' hO' y' T' hT' hT'0

end Optimal

/-- The family of Lemma 4 before its partition is formed: some maximizer carries a good family
of copies of `D_{i₀} f₀` whose flats cover the cube. -/
lemma exists_full {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {f₀ : (ι → ℤˣ) → ℤˣ}
    (hf₀ : DegLE (toReal f₀) d) (hN₀ : (relSet f₀).card = R d) {i₀ : ι}
    (hi₀ : i₀ ∈ relSet f₀) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ)
      (lab : κ → Finset (Fin (Fintype.card ι))),
      IsMax d f ∧ Good (infl f₀ i₀) (rel (deriv i₀ (toReal f₀))).card
        (eqCount (supp (deriv i₀ (toReal f₀)))) f J lab ∧ ∀ x, indF f J x = 1 := by
  classical
  set c := eqCount (supp (deriv i₀ (toReal f₀))) with hc
  set I₀ := infl f₀ i₀ with hI₀
  set r₀ := (rel (deriv i₀ (toReal f₀))).card with hr₀
  have hI : 0 < I₀ := (infl_pos_iff f₀ i₀).mpr hi₀
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → Finset (Fin (Fintype.card ι))),
    IsMax d f ∧ Good I₀ r₀ c f J lab ∧ J.card = m
  have hP1 : P 1 := by
    have h := good_base (comap e f₀) (e i₀)
    rw [infl_comap, card_rel_deriv_comap, eqCount_supp_deriv_comap] at h
    exact ⟨Fin (Fintype.card ι), inferInstance, inferInstance, comap e f₀, {e i₀}, _,
      ⟨hf₀.comap e, (card_relSet_comap e f₀).trans hN₀⟩, h, Finset.card_singleton _⟩
  have hPle : ∀ m, P m → m ≤ 2 ^ c := by
    rintro m ⟨κ, _, _, f, J, lab, -, hJ, rfl⟩
    exact hJ.card_le hI
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.findGreatest P (2 ^ c) := ⟨_, rfl⟩
  have hMmax : ∀ m, P m → m ≤ M := fun m hm => by
    rw [hM]
    exact Nat.le_findGreatest (hPle m hm) hm
  have hPM : P M := by
    rw [hM]
    exact Nat.findGreatest_spec (hPle 1 hP1) hP1
  have hmax : ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (g : (κ' → ℤˣ) → ℤˣ)
      (J' : Finset κ'), IsMax d g → ∀ lab' : κ' → Finset (Fin (Fintype.card ι)),
      Good I₀ r₀ c g J' lab' → J'.card ≤ M :=
    fun κ' _ _ g J' hg lab' hJ' =>
      hMmax _ ⟨κ', inferInstance, inferInstance, g, J', lab', hg, hJ', rfl⟩
  have hQ : ∀ s : ℕ, ¬ ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → Finset (Fin (Fintype.card ι))),
      IsMax d f ∧ Good I₀ r₀ c f J lab ∧ J.card = M ∧
      ∃ S : Finset κ, S.Nonempty ∧ S.card = s ∧ fourier (indF f J) S ≠ 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      rintro ⟨κ, _, _, f, J, lab, hf, hJ, hJM, S, hSne, rfl, hS⟩
      obtain ⟨κ', _, _, g, J', lab', hg, hJ', hJ'M, T, hTne, hTlt, hT⟩ :=
        descent hf hJ hI hJM hmax hSne hS
      exact ih T.card hTlt ⟨κ', _, _, g, J', lab', hg, hJ', hJ'M, T, hTne, rfl, hT⟩
  obtain ⟨κ, _, _, f, J, lab, hf, hJ, hJM⟩ := hPM
  have hJne : J.Nonempty := by
    rw [← Finset.card_pos, hJM]
    exact lt_of_lt_of_le Nat.one_pos (hMmax 1 hP1)
  refine ⟨κ, inferInstance, inferInstance, f, J, lab, hf, hJ,
    hJ.one_of_fourier hI hJne fun S hS => ?_⟩
  by_contra hS0
  exact hQ S.card ⟨κ, _, _, f, J, lab, hf, hJ, hJM, S, hS, rfl, hS0⟩

end L7

open L7 in
/-- **Lemma 7.** Some maximizer `f` admits a partition of Lemma 4, with labels giving the blocks
of the flats, such that for every `y` and every `S` with `1̂_{B_y}(S) ≠ 0`, the character `w_S`
takes one value on `B_y` and on `{D_y f ≠ 0}`: take a covering family of maximal potential. -/
theorem lemma7 {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {f₀ : (ι → ℤˣ) → ℤˣ}
    (hf₀ : DegLE (toReal f₀) d) (hN₀ : (relSet f₀).card = R d) {i₀ : ι}
    (hi₀ : i₀ ∈ relSet f₀) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : (κ → ℤˣ) → ℤˣ)
      (P : Partition f (eqCount (supp (deriv i₀ (toReal f₀))))
        (2 ^ eqCount (supp (deriv i₀ (toReal f₀)))))
      (lab : κ → Finset (Fin (Fintype.card ι))),
      DegLE (toReal f) d ∧ (relSet f).card = R d ∧
      (∀ j, infl f (P.idx j) = infl f₀ i₀) ∧
      (∀ j, (rel (deriv (P.idx j) (toReal f))).card = (rel (deriv i₀ (toReal f₀))).card) ∧
      (∀ j α β, α ≠ β → Linked (supp (deriv (P.idx j) (toReal f))) α β → lab α = lab β) ∧
      (∀ j, ∀ α ∈ rel (deriv (P.idx j) (toReal f)), ∀ β ∈ rel (deriv (P.idx j) (toReal f)),
        lab α = lab β → Linked (supp (deriv (P.idx j) (toReal f))) α β) ∧
      (∀ y S, fourier (P.bind y) S ≠ 0 → ∃ σ : ℝ, (∀ x, P.bind y x ≠ 0 → chi S x = σ) ∧
        (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ)) := by
  classical
  set c := eqCount (supp (deriv i₀ (toReal f₀))) with hc
  set I₀ := infl f₀ i₀ with hI₀
  set r₀ := (rel (deriv i₀ (toReal f₀))).card with hr₀
  have hI : 0 < I₀ := (infl_pos_iff f₀ i₀).mpr hi₀
  obtain ⟨κ₁, _, _, f₁, J₁, lab₁, hf₁, hJ₁, hcov₁⟩ := exists_full hf₀ hN₀ hi₀
  -- `Pq q`: some maximizer carries a covering good family of potential `q`
  let Pq : ℕ → Prop := fun q => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → Finset (Fin (Fintype.card ι))),
    Opt d I₀ r₀ c q f J lab
  have hPqle : ∀ q, Pq q → q ≤ 2 ^ c * (2 ^ c * r₀) := by
    rintro q ⟨κ, _, _, f, J, lab, -, hJ, -, rfl⟩
    exact pot_le hJ hI
  have hPq₁ : Pq (pot f₁ J₁) :=
    ⟨κ₁, inferInstance, inferInstance, f₁, J₁, lab₁, hf₁, hJ₁, hcov₁, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = Nat.findGreatest Pq (2 ^ c * (2 ^ c * r₀)) := ⟨_, rfl⟩
  have hPQ : Pq Q := by
    rw [hQdef]
    exact Nat.findGreatest_spec (hPqle _ hPq₁) hPq₁
  have hQ : PotBound d I₀ r₀ c Q (Finset (Fin (Fintype.card ι))) := by
    intro κ' _ _ g J' lab' hg hJ' hcov'
    rw [hQdef]
    exact Nat.le_findGreatest (pot_le hJ' hI)
      ⟨κ', inferInstance, inferInstance, g, J', lab', hg, hJ', hcov', rfl⟩
  obtain ⟨κ, _, _, f, J, lab, hO⟩ := hPQ
  have hf := hO.1
  have hJ := hO.2.1
  have hcov := hO.2.2.1
  have hconst : ∀ y S, fourier (bindF f J y) S ≠ 0 → Const f J y S := fun y S hS =>
    claim hI hQ (S.card + 1) κ f J lab hO y S (Nat.lt_succ_self _) hS
  have hJcard : J.card = 2 ^ c := by
    have h1 := hJ.fourier_empty hI
    have h2 : fourier (indF f J) ∅ = 1 := by
      rw [fourier]
      simp only [chi_empty, mul_one, hcov, Finset.sum_const, Finset.card_univ, card_cube,
        nsmul_eq_mul]
      push_cast
      field_simp
    rw [h2, one_mul] at h1
    exact_mod_cast h1.symm
  let eJ : J ≃ Fin (2 ^ c) := Finset.equivFinOfCardEq hJcard
  have hmemJ : ∀ j, (eJ.symm j).1 ∈ J := fun j => (eJ.symm j).2
  have hneJ : ∀ j, (supp (deriv (eJ.symm j).1 (toReal f))).Nonempty := fun j =>
    hJ.supp_nonempty hI (hmemJ j)
  obtain ⟨P, hPidx, hPA⟩ : ∃ P : Partition f c (2 ^ c),
      (∀ j, P.idx j = (eJ.symm j).1) ∧
        ∀ j, P.A j = hull (supp (deriv (eJ.symm j).1 (toReal f))) :=
    ⟨{ idx := fun j => (eJ.symm j).1
       A := fun j => hull (supp (deriv (eJ.symm j).1 (toReal f)))
       flat := fun j => isFlat_hull (hneJ j)
       eq_hull := fun j => rfl
       idx_rel := fun j =>
         (infl_pos_iff f _).mp (lt_of_lt_of_eq hI (hJ.infl_eq _ (hmemJ j)).symm)
       idx_notMem_eqIdx := fun j => by
         rw [eqIdx_hull (hneJ j), mem_eqIdx]
         rintro ⟨β, hβ, hl⟩
         exact notMem_rel_deriv _ _ (mem_rel_of_linked (Ne.symm hβ) hl (hneJ j))
       pairwiseDisjoint := fun j l hjl => by
         rw [Finset.disjoint_left]
         intro x hxj hxl
         exact hjl (eJ.symm.injective
           (Subtype.ext (flat_unique hJ.le_one (hmemJ j) (hmemJ l) hxj hxl)))
       cover := fun x => by
         obtain ⟨k, hk, hxk⟩ := exists_flat hcov x
         refine ⟨eJ ⟨k, hk⟩, ?_⟩
         show x ∈ hull (supp (deriv (eJ.symm (eJ ⟨k, hk⟩)).1 (toReal f)))
         rw [Equiv.symm_apply_apply]
         exact hxk
       eqCount_eq := fun j => by
         rw [eqCount_hull (hneJ j)]
         exact hJ.eqCount_eq _ (hmemJ j) }, fun _ => rfl, fun _ => rfl⟩
  have hbind : ∀ y, P.bind y = bindF f J y := by
    intro y
    funext x
    obtain ⟨l, hl, hxl⟩ := exists_flat hcov x
    rw [bindF_eq hJ.le_one y hl hxl, Partition.bind]
    by_cases hyl : y ∈ rel (deriv l (toReal f))
    · rw [if_pos hyl]
      refine if_pos ⟨eJ ⟨l, hl⟩, ?_, ?_⟩
      · rw [hPidx, Equiv.symm_apply_apply]
        exact hyl
      · rw [hPA, Equiv.symm_apply_apply]
        exact hxl
    · rw [if_neg hyl]
      refine if_neg ?_
      rintro ⟨j, hyj, hxj⟩
      rw [hPidx] at hyj
      rw [hPA] at hxj
      rw [flat_unique hJ.le_one (hmemJ j) hl hxj hxl] at hyj
      exact hyl hyj
  refine ⟨κ, inferInstance, inferInstance, f, P, lab, hf.1, hf.2,
    fun j => by rw [hPidx]; exact hJ.infl_eq _ (hmemJ j),
    fun j => by rw [hPidx]; exact hJ.card_rel _ (hmemJ j),
    fun j α β hαβ hl => by
      rw [hPidx] at hl
      exact hJ.lab_of_linked _ (hmemJ j) α β hαβ hl,
    fun j α hα β hβ hαβ => by
      rw [hPidx] at hα hβ ⊢
      exact hJ.linked_of_lab _ (hmemJ j) α hα β hβ hαβ,
    fun y S hS => ?_⟩
  rw [hbind y] at hS ⊢
  exact hconst y S hS

end MaximalRelevantVariables
end MRV_File_Lemma7

-- === FILE: Lemma3.lean ===
section MRV_File_Lemma3


/-!
# Lemma 3: the construction (4)

Duplicating the variables of least degree level by level, and then adding the parity variable,
turns a Boolean function `u` with an index `i` of least degree `a < d` into a Boolean function
with `2^d w(u) + 2^{d-a}` relevant variables, influence `2^{a-d} Inf_i(u)` at `i`, and at most
`R(D_i u) + d - a + 1` variables in its derivative at `i`.
-/



namespace MaximalRelevantVariables

open Finset

section Aux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Derivatives and sums of squares of expansions -/

lemma occurs_deriv_iff_exists_pair (φ : (ι → ℤˣ) → ℝ) (i j : ι) :
    Occurs (deriv i φ) j ↔ j ≠ i ∧ ∃ T, i ∈ T ∧ j ∈ T ∧ fourier φ T ≠ 0 := by
  constructor
  · rintro ⟨S, hjS, hS⟩
    rw [fourier_deriv] at hS
    split_ifs at hS with hiS
    · exact absurd rfl hS
    · exact ⟨fun h => hiS (h ▸ hjS), insert i S, mem_insert_self i S, mem_insert_of_mem hjS, hS⟩
  · rintro ⟨hji, T, hiT, hjT, hT⟩
    refine ⟨T.erase i, mem_erase.mpr ⟨hji, hjT⟩, ?_⟩
    rw [fourier_deriv, if_neg (notMem_erase i T), insert_erase hiT]
    exact hT

lemma mem_rel_deriv_iff_exists_pair (φ : (ι → ℤˣ) → ℝ) (i j : ι) :
    j ∈ rel (deriv i φ) ↔ j ≠ i ∧ ∃ T, i ∈ T ∧ j ∈ T ∧ fourier φ T ≠ 0 := by
  rw [mem_rel_iff_occurs, occurs_deriv_iff_exists_pair]

lemma sum_sq_fourier_eq_of_injOn {α : Type*} [Fintype α] (c : α → ℝ) (m : α → Finset ι)
    {φ : (ι → ℤˣ) → ℝ} (hφ : ∀ x, φ x = ∑ t, c t * chi (m t) x)
    (hm : ∀ t t', c t ≠ 0 → c t' ≠ 0 → m t = m t' → t = t') (P : Finset ι → Prop)
    [DecidablePred P] :
    ∑ T ∈ univ.filter P, fourier φ T ^ 2 = ∑ t ∈ univ.filter (fun t => P (m t)), c t ^ 2 := by
  have hT : ∀ T, fourier φ T ^ 2 = ∑ t ∈ univ.filter (fun t => m t = T), c t ^ 2 := by
    intro T
    rw [fourier_eq_sum_of_eq univ c m hφ T]
    by_cases h : ∃ t ∈ univ.filter (fun t => m t = T), c t ≠ 0
    · obtain ⟨t₀, ht₀, hc₀⟩ := h
      have hz : ∀ t ∈ univ.filter (fun t => m t = T), t ≠ t₀ → c t = 0 := by
        intro t ht hne
        by_contra hc
        exact hne (hm t t₀ hc hc₀ ((mem_filter.mp ht).2.trans (mem_filter.mp ht₀).2.symm))
      rw [sum_eq_single_of_mem t₀ ht₀ hz,
        sum_eq_single_of_mem t₀ ht₀ fun t ht hne => by rw [hz t ht hne]; ring]
    · push Not at h
      rw [sum_eq_zero h, sum_eq_zero fun t ht => by rw [h t ht]; ring]
      ring
  simp_rw [hT]
  rw [sum_fiberwise_eq_sum_filter]
  congr 1
  ext t
  simp

/-! ### The duplication -/

lemma fourier_ne_zero_of_dupCoef_ne_zero {L : Finset ι} {G : (ι → ℤˣ) → ℝ}
    {t : Finset ι × Fin 4} (ht : dupCoef L G t ≠ 0) : fourier G t.1 ≠ 0 :=
  fun h => ht (dupCoef_eq_zero_of_fourier h)

lemma not_disjoint_of_dupCoef_ne_zero {L : Finset ι} {G : (ι → ℤˣ) → ℝ}
    {t : Finset ι × Fin 4} (ht : dupCoef L G t ≠ 0) (hj : t.2 ≠ 0) : ¬ Disjoint t.1 L :=
  fun hd => ht (by simp [dupCoef, hd, hj])

lemma card_dupMask_le_succ (L : Finset ι) (t : Finset ι × Fin 4) :
    (dupMask L t).card ≤ t.1.card + 1 := by
  obtain ⟨S, j⟩ := t
  fin_cases j
  · simp
  · simpa using card_insert_le (zDup L) (S.map (eOrig L))
  · simp
  · simpa using card_insert_le (zDup L) (S.map (eCopy L))

lemma dupMask_eq_or_card_le {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {b : ℕ}
    (hL : ∀ y ∈ L, localDeg (toReal g) y ≤ b) {t : Finset ι × Fin 4}
    (ht : dupCoef L (toReal g) t ≠ 0) :
    dupMask L t = t.1.map (eOrig L) ∨ (dupMask L t).card ≤ b + 1 := by
  have hS := fourier_ne_zero_of_dupCoef_ne_zero ht
  have hd := not_disjoint_of_dupCoef_ne_zero ht
  obtain ⟨S, j⟩ := t
  by_cases hj : j = 0
  · subst hj
    exact Or.inl rfl
  · obtain ⟨y, hyS, hyL⟩ := not_disjoint_iff.mp (hd hj)
    have h1 : S.card ≤ localDeg (toReal g) y := le_localDeg hyS hS
    have h2 := hL y hyL
    have h3 : (dupMask L (S, j)).card ≤ S.card + 1 := card_dupMask_le_succ L (S, j)
    exact Or.inr (by omega)

lemma localDeg_dup_le {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {b : ℕ}
    (hL : ∀ y ∈ L, localDeg (toReal g) y ≤ b) (v : DupIdx L) {m : ℕ} (hbm : b + 1 ≤ m)
    (hv : ∀ S, v ∈ S.map (eOrig L) → fourier (toReal g) S ≠ 0 → S.card ≤ m) :
    localDeg (toReal (dup L g)) v ≤ m := by
  refine localDeg_le fun T hvT hT => ?_
  obtain ⟨t, -, rfl, ht⟩ := exists_term_of_fourier_ne_zero univ _ _ (toReal_dup_eq L g) hT
  rcases dupMask_eq_or_card_le hL ht with h | h
  · rw [h] at hvT ⊢
    rw [card_map]
    exact hv _ hvT (fourier_ne_zero_of_dupCoef_ne_zero ht)
  · omega

lemma degLE_dup_of_localDeg_le {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {b d : ℕ}
    (hg : DegLE (toReal g) d) (hL : ∀ y ∈ L, localDeg (toReal g) y ≤ b) (hbd : b < d) :
    DegLE (toReal (dup L g)) d := by
  intro T hT
  by_contra hne
  obtain ⟨t, -, rfl, ht⟩ := exists_term_of_fourier_ne_zero univ _ _ (toReal_dup_eq L g) hne
  rcases dupMask_eq_or_card_le hL ht with h | h
  · rw [h, card_map] at hT
    exact fourier_ne_zero_of_dupCoef_ne_zero ht (hg _ hT)
  · omega

lemma mem_of_inl_mem_dupMask {L : Finset ι} {t : Finset ι × Fin 4} {y : ι}
    (h : (Sum.inl y : DupIdx L) ∈ dupMask L t) : y ∈ t.1 := by
  obtain ⟨S, j⟩ := t
  have hc : (Sum.inl y : DupIdx L) ∈ S.map (eCopy L) → y ∈ S := by
    intro hy
    obtain ⟨x, hx, hxy⟩ := mem_map.mp hy
    by_cases hxL : x ∈ L
    · simp [eCopy, copyMap, hxL] at hxy
    · simp only [eCopy, Function.Embedding.coeFn_mk, copyMap, dif_neg hxL,
        Sum.inl.injEq] at hxy
      exact hxy ▸ hx
  fin_cases j <;>
    simp only [Fin.zero_eta, dupMask_zero, Fin.mk_one, dupMask_one, Fin.reduceFinMk, dupMask_two,
      dupMask_three] at h ⊢
  · exact mem_map_eOrig.mp h
  · rcases mem_insert.mp h with h | h
    · simp [zDup] at h
    · exact mem_map_eOrig.mp h
  · exact hc h
  · rcases mem_insert.mp h with h | h
    · simp [zDup] at h
    · exact hc h

lemma dupMask_subset_of_inl_mem {L : Finset ι} {t : Finset ι × Fin 4} {y : ι} (hy : y ∈ L)
    (h : (Sum.inl y : DupIdx L) ∈ dupMask L t) :
    dupMask L t ⊆ insert (zDup L) (t.1.map (eOrig L)) := by
  obtain ⟨S, j⟩ := t
  fin_cases j <;>
    simp only [Fin.zero_eta, dupMask_zero, Fin.mk_one, dupMask_one, Fin.reduceFinMk, dupMask_two,
      dupMask_three] at h ⊢
  · exact subset_insert _ _
  · exact Subset.rfl
  · exact absurd h (image_eCopy_inl hy)
  · rcases mem_insert.mp h with h | h
    · simp [zDup] at h
    · exact absurd h (image_eCopy_inl hy)

lemma zDup_mem_dupMask_iff (L S : Finset ι) (j : Fin 4) :
    zDup L ∈ dupMask L (S, j) ↔ j = 1 ∨ j = 3 := by
  fin_cases j
  · exact iff_of_false (zDup_notMem_map_eOrig L S) (by decide)
  · exact iff_of_true (mem_insert_self _ _) (by decide)
  · exact iff_of_false (zDup_notMem_map_eCopy L S) (by decide)
  · exact iff_of_true (mem_insert_self _ _) (by decide)

lemma erase_zDup_dupMask (L S : Finset ι) (j : Fin 4) :
    (dupMask L (S, j)).erase (zDup L) =
      if j = 0 ∨ j = 1 then S.map (eOrig L) else S.map (eCopy L) := by
  fin_cases j
  · exact erase_eq_of_notMem (zDup_notMem_map_eOrig L S)
  · exact erase_insert (zDup_notMem_map_eOrig L S)
  · exact erase_eq_of_notMem (zDup_notMem_map_eCopy L S)
  · exact erase_insert (zDup_notMem_map_eCopy L S)

lemma eq_of_dupMask_eq {L : Finset ι} {G : (ι → ℤˣ) → ℝ} {t t' : Finset ι × Fin 4}
    (ht : dupCoef L G t ≠ 0) (ht' : dupCoef L G t' ≠ 0) (h : dupMask L t = dupMask L t') :
    t = t' := by
  obtain ⟨S, j⟩ := t
  obtain ⟨S', j'⟩ := t'
  have hd : j ≠ 0 → ¬ Disjoint S L := not_disjoint_of_dupCoef_ne_zero ht
  have hd' : j' ≠ 0 → ¬ Disjoint S' L := not_disjoint_of_dupCoef_ne_zero ht'
  have hz : (j = 1 ∨ j = 3) ↔ (j' = 1 ∨ j' = 3) := by
    rw [← zDup_mem_dupMask_iff L S, ← zDup_mem_dupMask_iff L S', h]
  have he := congrArg (Finset.erase · (zDup L)) h
  simp only [erase_zDup_dupMask] at he
  have key₁ : ∀ a b : Fin 4, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      ((a = 1 ∨ a = 3) ↔ (b = 1 ∨ b = 3)) → a = b := by decide
  have key₂ : ∀ a b : Fin 4, ¬ (a = 0 ∨ a = 1) → ¬ (b = 0 ∨ b = 1) →
      ((a = 1 ∨ a = 3) ↔ (b = 1 ∨ b = 3)) → a = b := by decide
  by_cases ho : j = 0 ∨ j = 1 <;> by_cases ho' : j' = 0 ∨ j' = 1
  · rw [if_pos ho, if_pos ho'] at he
    exact Prod.ext (map_injective _ he) (key₁ j j' ho ho' hz)
  · rw [if_pos ho, if_neg ho'] at he
    exact absurd he (map_eOrig_ne_map_eCopy (hd' fun h0 => ho' (Or.inl h0)))
  · rw [if_neg ho, if_pos ho'] at he
    exact absurd he.symm (map_eOrig_ne_map_eCopy (hd fun h0 => ho (Or.inl h0)))
  · rw [if_neg ho, if_neg ho'] at he
    exact Prod.ext (map_injective _ he) (key₂ j j' ho ho' hz)

lemma occurs_of_occurs_dup_inl {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {y : ι}
    (h : Occurs (toReal (dup L g)) (Sum.inl y)) : Occurs (toReal g) y := by
  obtain ⟨T, hyT, hT⟩ := h
  obtain ⟨t, -, rfl, ht⟩ := exists_term_of_fourier_ne_zero univ _ _ (toReal_dup_eq L g) hT
  exact ⟨t.1, mem_of_inl_mem_dupMask hyT, fourier_ne_zero_of_dupCoef_ne_zero ht⟩

lemma occurs_dup_of_mem {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {y : ι} (hy : y ∈ L)
    (hocc : Occurs (toReal g) y) {v : DupIdx L}
    (hv : v = Sum.inl y ∨ v = Sum.inr (Sum.inl ⟨y, hy⟩) ∨ v = zDup L) :
    Occurs (toReal (dup L g)) v ∧ localDeg (toReal g) y + 1 ≤ localDeg (toReal (dup L g)) v := by
  obtain ⟨S, hyS, hS, hcard⟩ := exists_localDeg_eq hocc
  have hSL : ¬ Disjoint S L := not_disjoint_iff.mpr ⟨y, hyS, hy⟩
  obtain ⟨h1, h3⟩ := fourier_dup_sel L g hSL
  have hne1 : fourier (toReal (dup L g)) (insert (zDup L) (S.map (eOrig L))) ≠ 0 := by
    rw [h1]
    exact div_ne_zero hS two_ne_zero
  have hne3 : fourier (toReal (dup L g)) (insert (zDup L) (S.map (eCopy L))) ≠ 0 := by
    rw [h3]
    exact neg_ne_zero.mpr (div_ne_zero hS two_ne_zero)
  have hc1 : (insert (zDup L) (S.map (eOrig L))).card = localDeg (toReal g) y + 1 := by
    rw [card_insert_of_notMem (zDup_notMem_map_eOrig L S), card_map, hcard]
  have hc3 : (insert (zDup L) (S.map (eCopy L))).card = localDeg (toReal g) y + 1 := by
    rw [card_insert_of_notMem (zDup_notMem_map_eCopy L S), card_map, hcard]
  rcases hv with rfl | rfl | rfl
  · have hm : (Sum.inl y : DupIdx L) ∈ insert (zDup L) (S.map (eOrig L)) :=
      mem_insert_of_mem (mem_map_eOrig.mpr hyS)
    exact ⟨⟨_, hm, hne1⟩, hc1 ▸ le_localDeg hm hne1⟩
  · have hm : (Sum.inr (Sum.inl ⟨y, hy⟩) : DupIdx L) ∈ insert (zDup L) (S.map (eCopy L)) :=
      mem_insert_of_mem ((mem_map_eCopy_copy hy).mpr hyS)
    exact ⟨⟨_, hm, hne3⟩, hc3 ▸ le_localDeg hm hne3⟩
  · have hm : zDup L ∈ insert (zDup L) (S.map (eOrig L)) := mem_insert_self _ _
    exact ⟨⟨_, hm, hne1⟩, hc1 ▸ le_localDeg hm hne1⟩

lemma occurs_dup_inl_of_le {L : Finset ι} {g : (ι → ℤˣ) → ℤˣ} {b : ℕ}
    (hL : ∀ y ∈ L, localDeg (toReal g) y ≤ b) {y : ι} (hocc : Occurs (toReal g) y)
    (hyb : b + 1 ≤ localDeg (toReal g) y) :
    Occurs (toReal (dup L g)) (Sum.inl y) ∧
      localDeg (toReal (dup L g)) (Sum.inl y) = localDeg (toReal g) y := by
  obtain ⟨S, hyS, hS, hcard⟩ := exists_localDeg_eq hocc
  have hSL : Disjoint S L := by
    rw [disjoint_left]
    intro x hxS hxL
    have h1 := le_localDeg hxS hS
    have h2 := hL x hxL
    omega
  have hne : fourier (toReal (dup L g)) (S.map (eOrig L)) ≠ 0 := by
    rw [fourier_dup_orig L g hSL]
    exact hS
  have hm : (Sum.inl y : DupIdx L) ∈ S.map (eOrig L) := mem_map_eOrig.mpr hyS
  refine ⟨⟨_, hm, hne⟩, le_antisymm ?_ ?_⟩
  · exact localDeg_dup_le hL _ hyb fun S' hS' hS'ne =>
      le_localDeg (mem_map_eOrig.mp hS') hS'ne
  · have := le_localDeg hm hne
    rwa [card_map, hcard] at this

lemma infl_dup_inl (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) {i : ι} (hi : i ∈ L) :
    infl (dup L g) (Sum.inl i) * 2 = infl g i := by
  rw [infl_eq_sum_fourier, infl_eq_sum_fourier,
    sum_sq_fourier_eq_of_injOn (dupCoef L (toReal g)) (dupMask L) (toReal_dup_eq L g)
      (fun t t' ht ht' h => eq_of_dupMask_eq ht ht' h) (fun T => Sum.inl i ∈ T),
    sum_filter, sum_filter, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  have hz : (Sum.inl i : DupIdx L) ≠ zDup L := eOrig_ne_zDup L i
  have m1 : (Sum.inl i : DupIdx L) ∈ insert (zDup L) (S.map (eOrig L)) ↔ i ∈ S := by
    rw [mem_insert, mem_map_eOrig, or_iff_right hz]
  have m2 : (Sum.inl i : DupIdx L) ∉ S.map (eCopy L) := image_eCopy_inl hi
  have m3 : (Sum.inl i : DupIdx L) ∉ insert (zDup L) (S.map (eCopy L)) := by
    rw [mem_insert, not_or]
    exact ⟨hz, m2⟩
  rw [Fin.sum_univ_four]
  simp only [dupMask_zero, dupMask_one, dupMask_two, dupMask_three, mem_map_eOrig, m1, m2, m3,
    ↓reduceIte, add_zero]
  by_cases hiS : i ∈ S
  · have hS : ¬ Disjoint S L := not_disjoint_iff.mpr ⟨i, hiS, hi⟩
    simp [hiS, dupCoef, hS]
    ring
  · simp only [hiS, ↓reduceIte, add_zero, zero_mul]

lemma rel_deriv_dup_subset (L : Finset ι) (g : (ι → ℤˣ) → ℤˣ) {i : ι} (hi : i ∈ L) :
    rel (deriv (Sum.inl i) (toReal (dup L g))) ⊆
      insert (zDup L) ((rel (deriv i (toReal g))).map (eOrig L)) := by
  intro v hv
  obtain ⟨hvi, T, hiT, hvT, hT⟩ := (mem_rel_deriv_iff_exists_pair _ _ _).mp hv
  obtain ⟨t, -, rfl, ht⟩ := exists_term_of_fourier_ne_zero univ _ _ (toReal_dup_eq L g) hT
  have hiS := mem_of_inl_mem_dupMask hiT
  rcases mem_insert.mp (dupMask_subset_of_inl_mem hi hiT hvT) with rfl | hv'
  · exact mem_insert_self _ _
  · obtain ⟨y, hyS, rfl⟩ := mem_map.mp hv'
    refine mem_insert_of_mem (mem_map_of_mem _ ((mem_rel_deriv_iff_exists_pair _ _ _).mpr
      ⟨?_, t.1, hiS, hyS, fourier_ne_zero_of_dupCoef_ne_zero ht⟩))
    rintro rfl
    exact hvi rfl

/-! ### The parity variable -/

lemma fourier_parityFun_parityMask (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (S : Finset ι) :
    fourier (toReal (parityFun d f)) (parityMask d S) = fourier (toReal f) S := by
  rw [fourier_eq_sum_of_eq univ _ _ (toReal_parityFun d f), sum_eq_single S]
  · intro S' hS' hne
    simp only [mem_filter, mem_univ, true_and] at hS'
    exact absurd (parityMask_injective d hS') hne
  · simp

lemma infl_parityFun_inl (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    infl (parityFun d f) (Sum.inl i) = infl f i := by
  rw [infl_eq_sum_fourier, infl_eq_sum_fourier,
    sum_sq_fourier_eq_of_injOn (fourier (toReal f)) (parityMask d) (toReal_parityFun d f)
      (fun S S' _ _ h => parityMask_injective d h) (fun T => Sum.inl i ∈ T)]
  simp_rw [mem_parityMask_inl]

lemma rel_deriv_parityFun_subset (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    rel (deriv (Sum.inl i) (toReal (parityFun d f))) ⊆
      insert (Sum.inr ()) ((rel (deriv i (toReal f))).map Function.Embedding.inl) := by
  intro v hv
  obtain ⟨hvi, T, hiT, hvT, hT⟩ := (mem_rel_deriv_iff_exists_pair _ _ _).mp hv
  obtain ⟨S, -, rfl, hS⟩ := exists_term_of_fourier_ne_zero univ _ _ (toReal_parityFun d f) hT
  rcases v with y | ⟨⟩
  · rw [mem_parityMask_inl] at hiT hvT
    exact mem_insert_of_mem (mem_map.mpr ⟨y, (mem_rel_deriv_iff_exists_pair _ _ _).mpr
      ⟨fun h => hvi (h ▸ rfl), S, hiT, hvT, hS⟩, rfl⟩)
  · exact mem_insert_self _ _

lemma card_relSet_lt_parityFun {d : ℕ} {f : (ι → ℤˣ) → ℤˣ} {S : Finset ι}
    (hS : fourier (toReal f) S ≠ 0) (hodd : (d + S.card) % 2 = 1) :
    (relSet f).card < (relSet (parityFun d f)).card := by
  have hu : Sum.inr () ∈ relSet (parityFun d f) :=
    mem_relSet_of_fourier (T := parityMask d S) (by rw [fourier_parityFun_parityMask]; exact hS)
      (by simp [parityMask, hodd])
  have hsub : insert (Sum.inr ()) ((relSet f).map Function.Embedding.inl) ⊆
      relSet (parityFun d f) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hu
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hv
      exact mem_relSet.mpr (isRel_parityFun_old (mem_relSet.mp hj))
  have := card_le_card hsub
  rwa [card_insert_of_notMem (by simp), card_map] at this

end Aux

/-! ### Raising the least degree by one -/

lemma lemma3_step {ι : Type} [Fintype ι] [DecidableEq ι] (h : (ι → ℤˣ) → ℤˣ) {d b : ℕ}
    (hbd : b < d) (hh : DegLE (toReal h) d) (hmin : ∀ j ∈ relSet h, b ≤ localDeg (toReal h) j)
    {i : ι} (hi : i ∈ relSet h) (hib : localDeg (toReal h) i = b) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (h' : (κ → ℤˣ) → ℤˣ) (i' : κ),
      DegLE (toReal h') d ∧ (∀ j ∈ relSet h', b + 1 ≤ localDeg (toReal h') j) ∧
      i' ∈ relSet h' ∧ localDeg (toReal h') i' = b + 1 ∧
      spot d (toReal h') = spot d (toReal h) + 2 ^ (d - (b + 1)) ∧
      infl h' i' * 2 = infl h i ∧
      (rel (deriv i' (toReal h'))).card ≤ (rel (deriv i (toReal h))).card + 1 ∧
      ∃ S, i' ∈ S ∧ fourier (toReal h') S ≠ 0 ∧ S.card = b := by
  classical
  obtain ⟨L, hmemL⟩ : ∃ L : Finset ι,
      ∀ y, y ∈ L ↔ Occurs (toReal h) y ∧ localDeg (toReal h) y ≤ b :=
    ⟨univ.filter fun y => Occurs (toReal h) y ∧ localDeg (toReal h) y ≤ b, fun y => by simp⟩
  have hL : ∀ y ∈ L, localDeg (toReal h) y ≤ b := fun y hy => ((hmemL y).mp hy).2
  have hLeq : ∀ y ∈ L, localDeg (toReal h) y = b := fun y hy =>
    le_antisymm (hL y hy) (hmin y ((occurs_toReal_iff h y).mp ((hmemL y).mp hy).1))
  have hocc_i : Occurs (toReal h) i := (occurs_toReal_iff h i).mpr hi
  have hiL : i ∈ L := (hmemL i).mpr ⟨hocc_i, hib.le⟩
  have hlow : ∀ y (hy : y ∈ L) (v : DupIdx L),
      (v = Sum.inl y ∨ v = Sum.inr (Sum.inl ⟨y, hy⟩) ∨ v = zDup L) →
      Occurs (toReal (dup L h)) v ∧ localDeg (toReal (dup L h)) v = b + 1 := by
    intro y hy v hv
    obtain ⟨hocc, hge⟩ := occurs_dup_of_mem hy ((hmemL y).mp hy).1 hv
    rw [hLeq y hy] at hge
    refine ⟨hocc, le_antisymm ?_ hge⟩
    rcases hv with rfl | rfl | rfl
    · exact localDeg_dup_le hL _ le_rfl fun S hS hSne =>
        ((le_localDeg (mem_map_eOrig.mp hS) hSne).trans (hL y hy)).trans (Nat.le_succ b)
    · exact localDeg_dup_le hL _ le_rfl fun S hS _ => absurd hS (copy_notMem_map_eOrig hy)
    · exact localDeg_dup_le hL _ le_rfl fun S hS _ => absurd hS (zDup_notMem_map_eOrig L S)
  have hhigh : ∀ y, Occurs (toReal h) y → y ∉ L →
      Occurs (toReal (dup L h)) (Sum.inl y) ∧
        localDeg (toReal (dup L h)) (Sum.inl y) = localDeg (toReal h) y ∧
        b + 1 ≤ localDeg (toReal h) y := by
    intro y hy hyL
    have hyb : b + 1 ≤ localDeg (toReal h) y := by
      by_contra hc
      exact hyL ((hmemL y).mpr ⟨hy, by omega⟩)
    obtain ⟨h1, h2⟩ := occurs_dup_inl_of_le hL hy hyb
    exact ⟨h1, h2, hyb⟩
  have hdeg : DegLE (toReal (dup L h)) d := degLE_dup_of_localDeg_le hh hL hbd
  have hmin' : ∀ v ∈ relSet (dup L h), b + 1 ≤ localDeg (toReal (dup L h)) v := by
    intro v hv
    have hv' := (occurs_toReal_iff _ v).mpr hv
    rcases v with y | ⟨y, hy⟩ | ⟨⟩
    · by_cases hyL : y ∈ L
      · exact (hlow y hyL _ (Or.inl rfl)).2.ge
      · obtain ⟨-, h2, h3⟩ := hhigh y (occurs_of_occurs_dup_inl hv') hyL
        omega
    · exact (hlow y hy _ (Or.inr (Or.inl rfl))).2.ge
    · exact (hlow i hiL _ (Or.inr (Or.inr rfl))).2.ge
  have hspot : spot d (toReal (dup L h)) = spot d (toReal h) + 2 ^ (d - (b + 1)) := by
    set A := 2 ^ (d - (b + 1)) with hA
    have hA2 : 2 ^ (d - b) = A + A := by
      rw [hA, ← two_mul, ← pow_succ']
      congr 1
      omega
    let cO : ι → ℕ := fun y =>
      if Occurs (toReal h) y then 2 ^ (d - localDeg (toReal h) y) else 0
    let cN : DupIdx L → ℕ := fun v =>
      if Occurs (toReal (dup L h)) v then 2 ^ (d - localDeg (toReal (dup L h)) v) else 0
    have e1 : spot d (toReal (dup L h)) = ∑ y, cN (Sum.inl y) +
        (∑ y : {y // y ∈ L}, cN (Sum.inr (Sum.inl y)) + cN (zDup L)) := by
      unfold spot
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [cN, zDup]
    have e2 : spot d (toReal h) = ∑ y, cO y := rfl
    have hz : cN (zDup L) = A := by
      obtain ⟨h1, h2⟩ := hlow i hiL (zDup L) (Or.inr (Or.inr rfl))
      simp only [cN, if_pos h1, h2, hA]
    have hc : ∀ y : {y // y ∈ L}, cN (Sum.inr (Sum.inl y)) = A := by
      rintro ⟨y, hy⟩
      obtain ⟨h1, h2⟩ := hlow y hy _ (Or.inr (Or.inl rfl))
      simp only [cN, if_pos h1, h2, hA]
    have hl : ∀ y, cN (Sum.inl y) = if y ∈ L then A else cO y := by
      intro y
      by_cases hyL : y ∈ L
      · obtain ⟨h1, h2⟩ := hlow y hyL _ (Or.inl rfl)
        simp only [cN, if_pos h1, h2, if_pos hyL, hA]
      · rw [if_neg hyL]
        by_cases hy : Occurs (toReal h) y
        · obtain ⟨h1, h2, -⟩ := hhigh y hy hyL
          simp only [cN, cO, if_pos h1, if_pos hy, h2]
        · have : ¬ Occurs (toReal (dup L h)) (Sum.inl y) := fun h' =>
            hy (occurs_of_occurs_dup_inl h')
          simp only [cN, cO, if_neg this, if_neg hy]
    have ho : ∀ y, cO y = (if y ∈ L then A else cO y) + (if y ∈ L then A else 0) := by
      intro y
      by_cases hyL : y ∈ L
      · simp only [cO, if_pos hyL, if_pos ((hmemL y).mp hyL).1, hLeq y hyL, hA2]
      · simp only [if_neg hyL, add_zero]
    rw [e1, e2]
    simp_rw [hl, hc, hz]
    conv_rhs => rw [sum_congr rfl fun y _ => ho y]
    rw [sum_add_distrib]
    simp [sum_ite_mem]
    ring
  obtain ⟨S, hiS, hS, hcard⟩ := exists_localDeg_eq hocc_i
  have hmask : fourier (toReal (dup L h)) (S.map (eOrig L)) ≠ 0 := by
    rw [fourier_dup_orig_of_not_disjoint L h (not_disjoint_iff.mpr ⟨i, hiS, hiL⟩)]
    exact div_ne_zero hS two_ne_zero
  have hrel : (rel (deriv (Sum.inl i) (toReal (dup L h)))).card ≤
      (rel (deriv i (toReal h))).card + 1 := by
    have h1 := card_le_card (rel_deriv_dup_subset L h hiL)
    have h2 := card_insert_le (zDup L) ((rel (deriv i (toReal h))).map (eOrig L))
    rw [card_map] at h2
    omega
  exact ⟨DupIdx L, inferInstance, inferInstance, dup L h, Sum.inl i, hdeg, hmin',
    (occurs_toReal_iff _ _).mp (hlow i hiL _ (Or.inl rfl)).1, (hlow i hiL _ (Or.inl rfl)).2,
    hspot, infl_dup_inl L h hiL, hrel, S.map (eOrig L), mem_map_eOrig.mpr hiS, hmask,
    by rw [card_map, hcard, hib]⟩

/-! ### Iterating up to degree `d` -/

lemma lemma3_iter (m : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (h : (ι → ℤˣ) → ℤˣ)
    {d b : ℕ} (hd : d = b + m + 1) (hh : DegLE (toReal h) d)
    (hmin : ∀ j ∈ relSet h, b ≤ localDeg (toReal h) j) {i : ι} (hi : i ∈ relSet h)
    (hib : localDeg (toReal h) i = b) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (h' : (κ → ℤˣ) → ℤˣ) (i' : κ),
      DegLE (toReal h') d ∧ (∀ j ∈ relSet h', localDeg (toReal h') j = d) ∧
      spot d (toReal h') + 1 = spot d (toReal h) + 2 ^ (m + 1) ∧
      infl h' i' * 2 ^ (m + 1) = infl h i ∧
      (rel (deriv i' (toReal h'))).card ≤ (rel (deriv i (toReal h))).card + (m + 1) ∧
      ∃ S, i' ∈ S ∧ fourier (toReal h') S ≠ 0 ∧ S.card + 1 = d := by
  induction m generalizing ι b with
  | zero =>
    obtain ⟨κ, hκ, hκ', h₁, i₁, hdeg₁, hmin₁, -, -, hspot₁, hinfl₁, hrel₁, S, hiS, hS, hSc⟩ :=
      lemma3_step h (by omega) hh hmin hi hib
    have hd0 : d - (b + 1) = 0 := by omega
    refine ⟨κ, hκ, hκ', h₁, i₁, hdeg₁, fun j hj => le_antisymm (localDeg_le_of_degLE hdeg₁ j)
      (by have := hmin₁ j hj; omega), ?_, by simpa using hinfl₁, by simpa using hrel₁,
      S, hiS, hS, by omega⟩
    rw [hspot₁, hd0]
    simp
  | succ m ih =>
    obtain ⟨κ, hκ, hκ', h₁, i₁, hdeg₁, hmin₁, hi₁, hib₁, hspot₁, hinfl₁, hrel₁, -⟩ :=
      lemma3_step h (by omega) hh hmin hi hib
    obtain ⟨κ', hκ₂, hκ₂', h', i', hdeg', hall', hspot', hinfl', hrel', hmask'⟩ :=
      ih h₁ (b := b + 1) (by omega) hdeg₁ hmin₁ hi₁ hib₁
    have hdm : d - (b + 1) = m + 1 := by omega
    rw [hdm] at hspot₁
    refine ⟨κ', hκ₂, hκ₂', h', i', hdeg', hall', ?_, ?_, by omega, hmask'⟩
    · rw [hspot', hspot₁, pow_succ 2 (m + 1)]
      ring
    · rw [pow_succ, ← mul_assoc, hinfl', hinfl₁]

/-- **Lemma 3**, the construction (4). -/
theorem lemma3_construction {ι : Type} [Fintype ι] [DecidableEq ι] (u : (ι → ℤˣ) → ℤˣ) {d : ℕ}
    (hu : DegLE (toReal u) d) {i : ι} (hi : i ∈ relSet u)
    (hmin : ∀ j ∈ relSet u, localDeg (toReal u) i ≤ localDeg (toReal u) j)
    (ha : localDeg (toReal u) i < d) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (F : (κ → ℤˣ) → ℤˣ) (i' : κ),
      DegLE (toReal F) d ∧
      spot d (toReal u) + 2 ^ (d - localDeg (toReal u) i) ≤ (relSet F).card ∧
      infl F i' * 2 ^ d = infl u i * 2 ^ localDeg (toReal u) i ∧
      (rel (deriv i' (toReal F))).card ≤
        (rel (deriv i (toReal u))).card + (d - localDeg (toReal u) i) + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, d = localDeg (toReal u) i + m + 1 :=
    ⟨d - localDeg (toReal u) i - 1, by omega⟩
  obtain ⟨κ, hκ, hκ', h, i₁, hdeg, hall, hspot, hinfl, hrel, S, -, hS, hSc⟩ :=
    lemma3_iter m u hm hu hmin hi rfl
  have hdm : d - localDeg (toReal u) i = m + 1 := by omega
  have hcard : spot d (toReal u) + 2 ^ (d - localDeg (toReal u) i) ≤
      (relSet (parityFun d h)).card := by
    have h1 := card_relSet_lt_parityFun (d := d) hS (by omega)
    have h2 := spot_eq_card_relSet h hall
    rw [hdm]
    omega
  have hinf : infl (parityFun d h) (Sum.inl i₁) * 2 ^ d =
      infl u i * 2 ^ localDeg (toReal u) i := by
    rw [infl_parityFun_inl, ← hinfl, hm]
    ring
  have hrelF : (rel (deriv (Sum.inl i₁) (toReal (parityFun d h)))).card ≤
      (rel (deriv i (toReal u))).card + (d - localDeg (toReal u) i) + 1 := by
    have h1 := card_le_card (rel_deriv_parityFun_subset d h i₁)
    have h2 := card_insert_le (Sum.inr () : κ ⊕ Unit)
      ((rel (deriv i₁ (toReal h))).map Function.Embedding.inl)
    rw [card_map] at h2
    rw [hdm]
    omega
  exact ⟨κ ⊕ Unit, inferInstance, inferInstance, parityFun d h, Sum.inl i₁,
    degLE_parityFun hdeg, hcard, hinf, hrelF⟩

/-- Lemma 3: if `i ∈ R(u)` and `deg_i(u) ≤ d - t` with `t ≥ 1`, then `2^d w(u) ≤ R_d - 2^t`. -/
theorem lemma3_bound {ι : Type} [Fintype ι] [DecidableEq ι] (u : (ι → ℤˣ) → ℤˣ) {d : ℕ}
    (hu : DegLE (toReal u) d) {i : ι} (hi : i ∈ relSet u) {t : ℕ} (ht : 1 ≤ t)
    (hdeg : localDeg (toReal u) i + t ≤ d) :
    spot d (toReal u) + 2 ^ t ≤ R d := by
  obtain ⟨j, hj, hjmin⟩ := exists_min_image (relSet u) (fun j => localDeg (toReal u) j) ⟨i, hi⟩
  have hji := hjmin i hi
  obtain ⟨κ, hκ, hκ', F, -, hF, hcard, -, -⟩ := lemma3_construction u hu hj hjmin (by omega)
  have h1 := card_relSet_le_R F hF
  have h2 : 2 ^ t ≤ 2 ^ (d - localDeg (toReal u) j) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Lemma 3, the equality case of (4). -/
theorem lemma3_eq {ι : Type} [Fintype ι] [DecidableEq ι] (u : (ι → ℤˣ) → ℤˣ) {d : ℕ}
    (hu : DegLE (toReal u) d) {i : ι} (hi : i ∈ relSet u) {t : ℕ} (ht : 1 ≤ t)
    (hdeg : localDeg (toReal u) i + t ≤ d) (heq : spot d (toReal u) + 2 ^ t = R d) :
    localDeg (toReal u) i + t = d ∧
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (F : (κ → ℤˣ) → ℤˣ) (i' : κ),
      IsMax d F ∧ i' ∈ relSet F ∧ infl F i' * 2 ^ t = infl u i ∧
      (rel (deriv i' (toReal F))).card ≤ (rel (deriv i (toReal u))).card + t + 1 := by
  obtain ⟨j, hj, hjmin⟩ := exists_min_image (relSet u) (fun j => localDeg (toReal u) j) ⟨i, hi⟩
  have hji := hjmin i hi
  have hjt : d - localDeg (toReal u) j ≤ t := by
    obtain ⟨κ, hκ, hκ', F, -, hF, hcard, -, -⟩ := lemma3_construction u hu hj hjmin (by omega)
    have h1 := card_relSet_le_R F hF
    have h2 : 2 ^ (d - localDeg (toReal u) j) ≤ 2 ^ t := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  have hieq : localDeg (toReal u) i + t = d := by omega
  have himin : ∀ k ∈ relSet u, localDeg (toReal u) i ≤ localDeg (toReal u) k := fun k hk => by
    have := hjmin k hk
    omega
  obtain ⟨κ, hκ, hκ', F, i', hF, hcard, hinfl, hrel⟩ :=
    lemma3_construction u hu hi himin (by omega)
  have hdt : d - localDeg (toReal u) i = t := by omega
  rw [hdt] at hcard hrel
  have hR := card_relSet_le_R F hF
  have hinf : infl F i' * 2 ^ t = infl u i := by
    have hpow : (2 : ℝ) ^ d = 2 ^ t * 2 ^ localDeg (toReal u) i := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_assoc] at hinfl
    exact mul_right_cancel₀ (by positivity) hinfl
  have hpos : 0 < infl F i' * 2 ^ t := by
    rw [hinf]
    exact (infl_pos_iff u i).mpr hi
  refine ⟨hieq, κ, hκ, hκ', F, i', ⟨hF, by omega⟩, ?_, hinf, hrel⟩
  exact (infl_pos_iff F i').mp (pos_of_mul_pos_left hpos (by positivity))

end MaximalRelevantVariables
end MRV_File_Lemma3

-- === FILE: Lemma8.lean ===
section MRV_File_Lemma8


/-!
# Lemma 8

For the partition of Lemma 7, two indices `a ≠ b` linked in every set of the partition form a
common pair; there is at most one common pair. Every term of degree `d` of `f` meets the common
pair or the indices relevant for every derivative whose block of the `j`-th set has a relevant
parameter; this gives `g ≤ 2 + G_j`. If equality holds, every such parameter `p` satisfies
`P_j(x) P_j(x^{(p)}) = 0`, which improves the energy bound `R(P_j) ≤ 2 s r`.
-/



namespace MaximalRelevantVariables

open Finset

namespace Partition

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}

/-- The parameter function `P_j` of the `j`-th set. -/
noncomputable def par (P : Partition f c m) (j : Fin m) : (κ → ℤˣ) → ℝ :=
  param (P.A j) (deriv (P.idx j) (toReal f))

/-- The indices relevant for every derivative of the partition. -/
noncomputable def U (P : Partition f c m) : Finset κ :=
  univ.filter fun y => ∀ j, y ∈ rel (deriv (P.idx j) (toReal f))

/-- `G_j`: the relevant parameters of `P_j` outside the indices of `rel D_j \ Z` relevant for
some other derivative only. -/
noncomputable def G (P : Partition f c m) (j : Fin m) : ℕ :=
  (rel (P.par j) \ ((rel (deriv (P.idx j) (toReal f)) \ P.Z) \ P.U)).card

end Partition

/-- The support of `D_y f` lies in `B_y`, as soon as `y` is relevant for some derivative. -/
theorem Partition.exists_of_deriv_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ} (P : Partition f c m)
    (hconst : ∀ y S, fourier (P.bind y) S ≠ 0 → ∃ σ : ℝ, (∀ x, P.bind y x ≠ 0 → chi S x = σ) ∧
      (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ))
    {y : κ} {x : κ → ℤˣ} (hx : deriv y (toReal f) x ≠ 0)
    (hy : ∃ j, y ∈ rel (deriv (P.idx j) (toReal f))) :
    ∃ j, y ∈ rel (deriv (P.idx j) (toReal f)) ∧ x ∈ P.A j := by
  classical
  obtain ⟨j₀, hj₀⟩ := hy
  obtain ⟨x₀, hx₀⟩ := (isRel_iff_exists_deriv f (P.idx j₀)).mp (mem_relSet.mp (P.idx_rel j₀))
  have hx₀A : x₀ ∈ P.A j₀ := by
    rw [P.eq_hull j₀]
    exact subset_hull _ (mem_supp.mpr hx₀)
  have hb₀ : P.bind y x₀ = 1 := by
    unfold Partition.bind
    rw [if_pos ⟨j₀, hj₀, hx₀A⟩]
  have hbx : P.bind y x = P.bind y x₀ := by
    rw [fourier_expansion (P.bind y) x, fourier_expansion (P.bind y) x₀]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : fourier (P.bind y) S = 0
    · simp [hS]
    · obtain ⟨σ, h1, h2⟩ := hconst y S hS
      rw [h2 x hx, h1 x₀ (by rw [hb₀]; exact one_ne_zero)]
  rw [hb₀] at hbx
  unfold Partition.bind at hbx
  by_contra hcon
  rw [if_neg hcon] at hbx
  exact zero_ne_one hbx

namespace L8

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma flipSet_flipSet (B : Finset ι) (x : ι → ℤˣ) : flipSet B (flipSet B x) = x := by
  funext j
  unfold flipSet
  split_ifs <;> simp

lemma chi_flipSet (W B : Finset ι) (x : ι → ℤˣ) :
    chi W (flipSet B x) = (-1) ^ (W ∩ B).card * chi W x := by
  have h : ∀ i ∈ W, sgn (flipSet B x i) = (if i ∈ B then -1 else 1) * sgn (x i) := by
    intro i _
    unfold flipSet
    split_ifs <;> simp [sgn_neg]
  rw [chi, Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, chi]

/-- A character with an odd number of indices in a block sums to zero over a set stable under
flipping the block. -/
lemma sum_chi_eq_zero_of_odd {A' : Finset (ι → ℤˣ)} {B W : Finset ι}
    (hA' : ∀ x ∈ A', flipSet B x ∈ A') (hodd : Odd (W ∩ B).card) :
    ∑ x ∈ A', chi W x = 0 := by
  have h : ∑ x ∈ A', chi W x = ∑ x ∈ A', -chi W x := by
    refine Finset.sum_nbij' (flipSet B) (flipSet B) hA' hA' (fun x _ => flipSet_flipSet B x)
      (fun x _ => flipSet_flipSet B x) fun x _ => ?_
    rw [chi_flipSet, hodd.neg_one_pow]
    ring
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma chi_neg' (S : Finset ι) (x : ι → ℤˣ) :
    chi S (fun j => -x j) = (-1) ^ S.card * chi S x := by
  simp only [chi, sgn_neg]
  exact Finset.prod_neg _

lemma eq_neg_one_pow_mul_of_parity' {φ : (ι → ℤˣ) → ℝ} {m : ℕ}
    (h : ∀ S, fourier φ S ≠ 0 → S.card % 2 = m % 2) (x : ι → ℤˣ) :
    φ (fun j => -x j) = (-1) ^ m * φ x := by
  rw [fourier_expansion φ (fun j => -x j), fourier_expansion φ x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : fourier φ S = 0
  · simp [hS]
  · rw [chi_neg', neg_one_pow_eq_pow_mod_two (R := ℝ) S.card, h S hS,
      ← neg_one_pow_eq_pow_mod_two]
    ring

/-- The derivatives of a maximizer have a parity. -/
lemma deriv_neg_of_max {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hN : (relSet f).card = R d) (i : ι) (x : ι → ℤˣ) :
    deriv i (toReal f) (fun j => -x j) = (-1) ^ (d + 1) * deriv i (toReal f) x := by
  refine eq_neg_one_pow_mul_of_parity' (fun S hS => ?_) x
  rw [fourier_deriv] at hS
  split_ifs at hS with hi
  · exact absurd rfl hS
  · have := parity_of_maximizer hf hN hS
    rw [Finset.card_insert_of_notMem hi] at this
    omega

lemma neg_mem_supp_deriv {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hN : (relSet f).card = R d) (i : ι) {x : ι → ℤˣ} (hx : x ∈ supp (deriv i (toReal f))) :
    (fun j => -x j) ∈ supp (deriv i (toReal f)) := by
  rw [mem_supp] at hx ⊢
  rw [deriv_neg_of_max hf hN]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hx

lemma glue_update_of_notMem' {H : Finset ι} {y : ι} (hy : y ∉ H) (a x : ι → ℤˣ) (v : ℤˣ) :
    glue H a (Function.update x y v) = Function.update (glue H a x) y v := by
  funext l
  by_cases hl : l = y
  · subst hl
    simp [glue, hy]
  · simp [glue, Function.update_of_ne hl]

lemma deriv_comp_glue {H : Finset ι} {y : ι} (hy : y ∉ H) (φ : (ι → ℤˣ) → ℝ) (a : ι → ℤˣ) :
    deriv y (fun x => φ (glue H a x)) = fun x => deriv y φ (glue H a x) := by
  funext x
  simp only [deriv, glue_update_of_notMem' hy]

lemma glue_eq_self_of_agree {H : Finset ι} {a x : ι → ℤˣ} (h : ∀ i ∈ H, x i = a i) :
    glue H a x = x := by
  funext i
  unfold glue
  split_ifs with hi
  · exact (h i hi).symm
  · rfl

lemma glue_flip_of_mem {H : Finset ι} {y : ι} (hy : y ∈ H) (a x : ι → ℤˣ) :
    glue H a (flip y x) = glue H a x := by
  funext l
  unfold glue
  split_ifs with hl
  · rfl
  · rw [flip, Function.update_of_ne (fun h => hl (by rw [h]; exact hy))]

lemma glue_flip_of_notMem' {H : Finset ι} {y : ι} (hy : y ∉ H) (a x : ι → ℤˣ) :
    glue H a (flip y x) = flip y (glue H a x) := by
  rw [flip, glue_update_of_notMem' hy, flip]
  congr 1
  simp [glue, hy]

lemma rel_comp_glue (φ : (ι → ℤˣ) → ℝ) (H : Finset ι) (a : ι → ℤˣ) :
    rel (fun x => φ (glue H a x)) ⊆ rel φ \ H := by
  intro y hy
  obtain ⟨x, hx⟩ := mem_rel.mp hy
  by_cases hyH : y ∈ H
  · exact absurd (by simp only [glue_flip_of_mem hyH]) hx
  · refine mem_sdiff.mpr ⟨mem_rel.mpr ⟨glue H a x, ?_⟩, hyH⟩
    simpa only [glue_flip_of_notMem' hyH] using hx

lemma degLE_comp_glue {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) (H : Finset ι)
    (a : ι → ℤˣ) : DegLE (fun x => φ (glue H a x)) k := by
  intro U hU
  rw [fourier_comp_glue]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hSU := (Finset.mem_filter.mp hS).2
  have hcard : U.card ≤ S.card := by
    rw [← hSU]
    exact Finset.card_le_card Finset.sdiff_subset
  rw [hφ S (lt_of_lt_of_le hU hcard), zero_mul]

lemma glue_glue_swap (H : Finset ι) (a x : ι → ℤˣ) :
    glue H (glue H a x) (glue H x a) = a := by
  funext t
  unfold glue
  split_ifs <;> rfl

/-- Averaging over all restrictions: `∑_a ∑_x g(glue H a x) = 2ⁿ ∑_z g(z)`. -/
lemma sum_sum_glue (g : (ι → ℤˣ) → ℝ) (H : Finset ι) :
    ∑ a, ∑ x, g (glue H a x) = 2 ^ Fintype.card ι * ∑ z, g z := by
  rw [← Finset.sum_product' (f := fun a x => g (glue H a x))]
  have h : ∑ p ∈ (univ : Finset (ι → ℤˣ)) ×ˢ (univ : Finset (ι → ℤˣ)), g (glue H p.1 p.2) =
      ∑ p ∈ (univ : Finset (ι → ℤˣ)) ×ˢ (univ : Finset (ι → ℤˣ)), g p.1 := by
    refine Finset.sum_nbij' (fun p => (glue H p.1 p.2, glue H p.2 p.1))
      (fun p => (glue H p.1 p.2, glue H p.2 p.1)) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun p _ => ?_) (fun p _ => ?_) fun p _ => rfl
    · ext1
      · exact glue_glue_swap H p.1 p.2
      · exact glue_glue_swap H p.2 p.1
    · ext1
      · exact glue_glue_swap H p.1 p.2
      · exact glue_glue_swap H p.2 p.1
  rw [h, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  push_cast
  ring

lemma symmDiff_singleton_of_mem {v : ι} {Y : Finset ι} (hv : v ∈ Y) :
    symmDiff {v} Y = Y.erase v := by
  ext t
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨h1, h2⟩)
    · exact absurd hv h
    · exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨h2, h1⟩

lemma symmDiff_singleton_of_notMem {v : ι} {Y : Finset ι} (hv : v ∉ Y) :
    symmDiff {v} Y = insert v Y := by
  ext t
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨h1, -⟩)
    · exact Or.inl rfl
    · exact Or.inr h1
  · rintro (rfl | h)
    · exact Or.inl ⟨rfl, hv⟩
    · by_cases ht : t = v
      · subst ht
        exact absurd h hv
      · exact Or.inr ⟨h, ht⟩

/-- In the orbit of `V` under `Δ e₁`, `Δ e₂` (two distinct pairs) some set has two elements. -/
lemma orbit_two {e₁ e₂ V : Finset ι} (h1 : e₁.card = 2) (h2 : e₂.card = 2) (hne : e₁ ≠ e₂) :
    2 ≤ V.card ∨ 2 ≤ (symmDiff V e₁).card ∨ 2 ≤ (symmDiff V e₂).card ∨
      2 ≤ (symmDiff (symmDiff V e₁) e₂).card := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hV, hV1, hV2, hV12⟩ := hcon
  rcases Nat.lt_succ_iff.mp hV |>.lt_or_eq with hV0 | hV1'
  · have : V = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    have he : symmDiff (∅ : Finset ι) e₁ = e₁ := by
      ext t
      simp [Finset.mem_symmDiff]
    rw [he] at hV1
    omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hV1'
    have hv1 : v ∈ e₁ := by
      by_contra h
      rw [symmDiff_singleton_of_notMem h, Finset.card_insert_of_notMem h] at hV1
      omega
    have hv2 : v ∈ e₂ := by
      by_contra h
      rw [symmDiff_singleton_of_notMem h, Finset.card_insert_of_notMem h] at hV2
      omega
    have hv12 : v ∉ symmDiff e₁ e₂ := by
      rw [Finset.mem_symmDiff]
      tauto
    rw [symmDiff_assoc, symmDiff_singleton_of_notMem hv12, Finset.card_insert_of_notMem hv12]
      at hV12
    have : symmDiff e₁ e₂ = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hne (symmDiff_eq_bot.mp this)

/-- A function supported on two distinct equations `x_a x_b = σ₁`, `x_{a'} x_{b'} = σ₂` loses
two degrees when the four indices are fixed. -/
lemma degLE_comp_glue_two {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : DegLE φ k) {e₁ e₂ : Finset ι}
    (h1 : e₁.card = 2) (h2 : e₂.card = 2) (hne : e₁ ≠ e₂) {σ₁ σ₂ : ℝ}
    (hσ₁ : ∀ x, φ x * chi e₁ x = σ₁ * φ x) (hσ₂ : ∀ x, φ x * chi e₂ x = σ₂ * φ x)
    (hs₁ : σ₁ ^ 2 = 1) (hs₂ : σ₂ ^ 2 = 1) (a : ι → ℤˣ) :
    DegLE (fun x => φ (glue (e₁ ∪ e₂) a x)) (k - 2) := by
  have hrel : ∀ (e : Finset ι) (σ : ℝ), (∀ x, φ x * chi e x = σ * φ x) → σ ^ 2 = 1 →
      ∀ S, fourier φ S = σ * fourier φ (symmDiff S e) := by
    intro e σ he hs S
    have h : fourier φ (symmDiff S e) = σ * fourier φ S := by
      have h1 : ∑ x, φ x * chi (symmDiff S e) x = σ * ∑ x, φ x * chi S x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← chi_mul, ← mul_assoc, mul_right_comm, he x]
        ring
      rw [sum_mul_chi_eq, sum_mul_chi_eq] at h1
      exact mul_left_cancel₀ two_pow_card_ne_zero (by rw [h1]; ring)
    rw [h, ← mul_assoc, ← sq, hs, one_mul]
  intro U hU
  rw [fourier_comp_glue]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hSU : S \ (e₁ ∪ e₂) = U := (Finset.mem_filter.mp hS).2
  suffices hS0 : fourier φ S = 0 by rw [hS0, zero_mul]
  have hsplit : ∀ S' : Finset ι, S' \ (e₁ ∪ e₂) = U →
      S'.card = U.card + (S' ∩ (e₁ ∪ e₂)).card := by
    intro S' hS'
    rw [← hS', ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hsd : ∀ (S' e : Finset ι), e ⊆ e₁ ∪ e₂ → symmDiff S' e \ (e₁ ∪ e₂) = S' \ (e₁ ∪ e₂) := by
    intro S' e he
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
    constructor
    · rintro ⟨h | ⟨h, -⟩, ht⟩
      · exact ⟨h.1, ht⟩
      · exact absurd (he h) ht
    · rintro ⟨h, ht⟩
      exact ⟨Or.inl ⟨h, fun h' => ht (he h')⟩, ht⟩
  have he₁ : e₁ ⊆ e₁ ∪ e₂ := Finset.subset_union_left
  have he₂ : e₂ ⊆ e₁ ∪ e₂ := Finset.subset_union_right
  have hinter : ∀ (S' e : Finset ι), e ⊆ e₁ ∪ e₂ →
      symmDiff S' e ∩ (e₁ ∪ e₂) = symmDiff (S' ∩ (e₁ ∪ e₂)) e := by
    intro S' e he
    ext t
    simp only [Finset.mem_inter, Finset.mem_symmDiff]
    constructor
    · rintro ⟨h | h, ht⟩
      · exact Or.inl ⟨⟨h.1, ht⟩, h.2⟩
      · exact Or.inr ⟨h.1, fun h' => h.2 h'.1⟩
    · rintro (h | h)
      · exact ⟨Or.inl ⟨h.1.1, h.2⟩, h.1.2⟩
      · exact ⟨Or.inr ⟨h.1, fun h' => h.2 ⟨h', he h.1⟩⟩, he h.1⟩
  have hbig : ∀ S' : Finset ι, S' \ (e₁ ∪ e₂) = U → 2 ≤ (S' ∩ (e₁ ∪ e₂)).card →
      fourier φ S' = 0 := by
    intro S' hS' h2'
    exact hφ S' (by rw [hsplit S' hS']; omega)
  rcases orbit_two (V := S ∩ (e₁ ∪ e₂)) h1 h2 hne with h | h | h | h
  · exact hbig S hSU h
  · rw [hrel e₁ σ₁ hσ₁ hs₁ S, hbig _ (by rw [hsd S e₁ he₁, hSU]) (by rw [hinter S e₁ he₁]; exact h),
      mul_zero]
  · rw [hrel e₂ σ₂ hσ₂ hs₂ S, hbig _ (by rw [hsd S e₂ he₂, hSU]) (by rw [hinter S e₂ he₂]; exact h),
      mul_zero]
  · rw [hrel e₁ σ₁ hσ₁ hs₁ S, hrel e₂ σ₂ hσ₂ hs₂ (symmDiff S e₁),
      hbig _ (by rw [hsd _ e₂ he₂, hsd S e₁ he₁, hSU])
        (by rw [hinter _ e₂ he₂, hinter S e₁ he₁]; exact h), mul_zero, mul_zero]

end Generic

section Generic2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `φ w_e = σ φ` with `σ² = 1`, then `φ̂(S) = σ φ̂(S Δ e)`. -/
lemma fourier_eq_mul_symmDiff {φ : (ι → ℤˣ) → ℝ} {e : Finset ι} {σ : ℝ}
    (he : ∀ x, φ x * chi e x = σ * φ x) (hs : σ ^ 2 = 1) (S : Finset ι) :
    fourier φ S = σ * fourier φ (symmDiff S e) := by
  have h : fourier φ (symmDiff S e) = σ * fourier φ S := by
    have h1 : ∑ x, φ x * chi (symmDiff S e) x = σ * ∑ x, φ x * chi S x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← chi_mul, ← mul_assoc, mul_right_comm, he x]
      ring
    rw [sum_mul_chi_eq, sum_mul_chi_eq] at h1
    exact mul_left_cancel₀ two_pow_card_ne_zero (by rw [h1]; ring)
  rw [h, ← mul_assoc, ← sq, hs, one_mul]

/-- A function invariant under flipping `u` has no Fourier mass on masks containing `u`. -/
lemma fourier_eq_zero_of_flip_inv {g : (ι → ℤˣ) → ℝ} {u : ι} (hg : ∀ x, g (flip u x) = g x)
    {S : Finset ι} (hu : u ∈ S) : fourier g S = 0 := by
  have h : ∑ x, g x * chi S x = 0 := sum_eq_zero_of_flip_neg u _ fun x => by
    rw [hg, chi_flip_of_mem hu]
    ring
  rw [sum_mul_chi_eq] at h
  exact (mul_eq_zero.mp h).resolve_left two_pow_card_ne_zero

/-- A character constant on a set stable under flipping a block meets the block evenly. -/
lemma even_inter_of_chi_const {A' : Finset (ι → ℤˣ)} {B S : Finset ι} {σ : ℝ}
    {x : ι → ℤˣ} (hx : x ∈ A') (hB : flipSet B x ∈ A') (hσ : ∀ y ∈ A', chi S y = σ) :
    Even (S ∩ B).card := by
  have h1 := hσ x hx
  have h2 := hσ _ hB
  rw [chi_flipSet, h1] at h2
  have hσ0 : σ ≠ 0 := by
    rw [← h1]
    exact chi_ne_zero S x
  have h3 : ((-1 : ℝ)) ^ (S ∩ B).card = 1 :=
    mul_right_cancel₀ hσ0 (h2.trans (one_mul σ).symm)
  rcases Nat.even_or_odd (S ∩ B).card with he | ho
  · exact he
  · rw [ho.neg_one_pow] at h3
    norm_num at h3

lemma symmDiff_inter_eq_singleton {V T B : Finset ι} {t : ι} (hTB : T ∩ B = {t})
    (hVB : Disjoint V B) : symmDiff V T ∩ B = {t} := by
  ext q
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  constructor
  · rintro ⟨h | h, hq⟩
    · exact absurd hq (Finset.disjoint_left.mp hVB h.1)
    · rw [← hTB]
      exact Finset.mem_inter.mpr ⟨h.1, hq⟩
  · intro hq
    have hq' : q ∈ T ∩ B := by
      rw [hTB]
      exact hq
    obtain ⟨hqT, hqB⟩ := Finset.mem_inter.mp hq'
    exact ⟨Or.inr ⟨hqT, fun hqV => Finset.disjoint_left.mp hVB hqV hqB⟩, hqB⟩

lemma sum_chi_mul_chi_eq_zero_of_block {A' : Finset (ι → ℤˣ)} {V T B : Finset ι} {t : ι}
    (hA' : ∀ x ∈ A', flipSet B x ∈ A') (hTB : T ∩ B = {t}) (hVB : Disjoint V B) :
    ∑ x ∈ A', chi V x * chi T x = 0 := by
  simp_rw [chi_mul]
  refine sum_chi_eq_zero_of_odd hA' ?_
  rw [symmDiff_inter_eq_singleton hTB hVB, Finset.card_singleton]
  exact odd_one

/-- If every other mask of `F` meets some flippable block oddly against `T`, then summing
`F w_T` over the set only sees the coefficient at `T`. -/
lemma sum_mul_chi_eq_of_odd {F : (ι → ℤˣ) → ℝ} {A' : Finset (ι → ℤˣ)} {T : Finset ι}
    (hodd : ∀ S, S ≠ T → fourier F S ≠ 0 →
      ∃ B : Finset ι, (∀ x ∈ A', flipSet B x ∈ A') ∧ Odd (symmDiff S T ∩ B).card) :
    ∑ x ∈ A', F x * chi T x = fourier F T * A'.card := by
  have h1 : ∀ x, F x * chi T x = ∑ S, fourier F S * chi (symmDiff S T) x := by
    intro x
    rw [fourier_expansion F x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_assoc, chi_mul]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm, Finset.sum_eq_single T]
  · rw [← Finset.mul_sum, symmDiff_self, Finset.bot_eq_empty]
    simp
  · intro S _ hST
    by_cases hS : fourier F S = 0
    · simp [hS]
    · obtain ⟨B, hB, hodd'⟩ := hodd S hST hS
      rw [← Finset.mul_sum, sum_chi_eq_zero_of_odd hB hodd', mul_zero]
  · intro h
    exact absurd (Finset.mem_univ T) h

lemma deriv_flip_self (i : ι) (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    deriv i φ (flip i x) = deriv i φ x := by
  simp only [deriv, flip, Function.update_idem]

lemma notMem_rel_deriv (i : ι) (φ : (ι → ℤˣ) → ℝ) : i ∉ rel (deriv i φ) := by
  intro h
  obtain ⟨x, hx⟩ := mem_rel.mp h
  exact hx (deriv_flip_self i φ x)

/-- A relevant parameter in a trivial block is relevant for the function itself. -/
lemma mem_rel_of_mem_rel_param {A : Finset (ι → ℤˣ)} {φ : (ι → ℤˣ) → ℝ} {r : ι}
    (hr : r ∉ eqIdx A) (h : r ∈ rel (param A φ)) : r ∈ rel φ := by
  obtain ⟨x, hx⟩ := mem_rel.mp h
  have hrep : rep A r = r := rep_eq_self_of_notMem_eqIdx hr
  have hlift : lift A (flip r x) = flip r (lift A x) := by
    funext a
    by_cases ha : a = r
    · subst ha
      simp only [lift, hrep, flip, Function.update_self]
      rw [mul_neg]
    · have hra : rep A a ≠ r := by
        intro h
        apply hr
        have hl : Linked A a r := h ▸ linked_rep A a
        exact mem_eqIdx.mpr ⟨a, ha, hl.symm⟩
      simp only [lift, flip, Function.update_of_ne hra, Function.update_of_ne ha]
  have hu : uFlat A (flip r (lift A x)) = uFlat A (lift A x) :=
    dependsOn_uFlat A _ _ fun q hq => by
      have hqr : q ≠ r := fun h => hr (h ▸ hq)
      simp [flip, Function.update_of_ne hqr]
  refine mem_rel.mpr ⟨lift A x, fun hφ => hx ?_⟩
  simp only [param, hlift, hu, hφ]

lemma exists_agree_of_not_linked {S : Finset (ι → ℤˣ)} (hneg : ∀ x ∈ S, (fun j => -x j) ∈ S)
    {a a' : ι} (hl : ¬ Linked S a a') (s s' : ℤˣ) : ∃ x ∈ S, x a = s ∧ x a' = s' := by
  have key : ∀ x ∈ S, x a * x a' = s * s' → ∃ x ∈ S, x a = s ∧ x a' = s' := by
    intro x hx hxs
    by_cases ha : x a = s
    · refine ⟨x, hx, ha, ?_⟩
      rw [ha] at hxs
      exact mul_left_cancel hxs
    · have h1 : x a = -s := Int.units_ne_iff_eq_neg.mp ha
      have h2 : x a' = -s' := by
        rw [h1] at hxs
        have h3 : s * x a' = s * -s' := by
          rw [mul_neg, ← hxs, neg_mul, neg_neg]
        exact mul_left_cancel h3
      exact ⟨fun j => -x j, hneg x hx, by simp [h1], by simp [h2]⟩
  simp only [Linked, not_forall] at hl
  obtain ⟨x, hx, y, hy, hxy⟩ := hl
  by_cases h : x a * x a' = s * s'
  · exact key x hx h
  · refine key y hy ?_
    have h1 := Int.units_ne_iff_eq_neg.mp h
    have h2 := Int.units_ne_iff_eq_neg.mp hxy
    exact (neg_inj.mp (h1.symm.trans h2)).symm

lemma exists_agree_one {S : Finset (ι → ℤˣ)} (hne : S.Nonempty)
    (hneg : ∀ x ∈ S, (fun j => -x j) ∈ S) (a : ι) (s : ℤˣ) : ∃ x ∈ S, x a = s := by
  obtain ⟨x, hx⟩ := hne
  by_cases ha : x a = s
  · exact ⟨x, hx, ha⟩
  · exact ⟨fun j => -x j, hneg x hx, by simp [Int.units_ne_iff_eq_neg.mp ha]⟩

lemma chi_pair_const {a b : ι} (hab : a ≠ b) {S : Finset (ι → ℤˣ)} (hl : Linked S a b)
    {x y : ι → ℤˣ} (hx : x ∈ S) (hy : y ∈ S) : chi {a, b} x = chi {a, b} y := by
  rw [chi, chi, Finset.prod_pair hab, Finset.prod_pair hab, ← sgn_mul, ← sgn_mul, hl x hx y hy]

lemma uFlat_sq_eq_prod' (A : Finset (ι → ℤˣ)) (x : ι → ℤˣ) :
    uFlat A x ^ 2 = ∏ b ∈ univ.filter (fun b => rep A b ≠ b),
      (1 + sgn (x b) * sgn (relSign A b * x (rep A b))) / 2 := by
  rw [uFlat, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  linear_combination (1 / 4 : ℝ) * sgn_sq (x b) +
    (1 / 4 : ℝ) * sgn_sq (relSign A b * x (rep A b))

/-- For a function vanishing off a flat `A`, `∑ φ² = 2^{-c} ∑ P²`. -/
lemma sum_sq_eq_of_flat' {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {φ : (ι → ℤˣ) → ℝ}
    (hφ : ∀ x, x ∉ A → φ x = 0) :
    ∑ x, φ x ^ 2 = (1 / 2) ^ eqCount A * ∑ x, param A φ x ^ 2 := by
  have key := sum_prod_mul_of_flip A (N := univ.filter fun b => rep A b ≠ b)
    (fun b hb => (mem_filter.mp hb).2) (g := fun x => param A φ x ^ 2) fun b hb x => by
      have hb' : b ∉ reps A := fun h => (mem_filter.mp hb).2 (mem_reps.mp h)
      have h : param A φ (flip b x) = param A φ x := dependsOn_param A φ _ _ fun j hj => by
        have hjb : j ≠ b := fun hjb => hb' (hjb ▸ hj)
        simp [flip, Function.update_of_ne hjb]
      show param A φ (flip b x) ^ 2 = param A φ x ^ 2
      rw [h]
  rw [← eqCount_eq_card_compl_reps] at key
  rw [← key]
  refine sum_congr rfl fun x _ => ?_
  show φ x ^ 2 = _ * param A φ x ^ 2
  rw [← uFlat_sq_eq_prod' A x, ← mul_pow, ← eq_uFlat_mul_param hA hφ x]

/-- The derivative energy of `p` when `φ(x) φ(x^{(p)}) = 0`. -/
lemma sum_sq_deriv_of_mul_flip_eq_zero {φ : (ι → ℤˣ) → ℝ} {p : ι}
    (h : ∀ x, φ x * φ (flip p x) = 0) :
    ∑ x, deriv p φ x ^ 2 = (∑ x, φ x ^ 2) / 2 := by
  have hpt : ∀ x, deriv p φ x ^ 2 = (φ x ^ 2 + φ (flip p x) ^ 2) / 4 := by
    intro x
    have e : deriv p φ x = (φ (Function.update x p 1) - φ (Function.update x p (-1))) / 2 := rfl
    have hx := h x
    rcases Int.units_eq_one_or (x p) with hxp | hxp
    · have h1 : Function.update x p 1 = x := by
        rw [← hxp]
        exact Function.update_eq_self p x
      have h2 : Function.update x p (-1) = flip p x := by rw [flip, hxp]
      rw [e, h1, h2]
      linear_combination (-1 / 2 : ℝ) * hx
    · have h1 : Function.update x p (-1) = x := by
        rw [← hxp]
        exact Function.update_eq_self p x
      have h2 : Function.update x p 1 = flip p x := by rw [flip, hxp, neg_neg]
      rw [e, h1, h2]
      linear_combination (-1 / 2 : ℝ) * hx
  rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.sum_div, Finset.sum_add_distrib]
  have hflip : ∑ x, φ (flip p x) ^ 2 = ∑ x, φ x ^ 2 :=
    (flipEquiv p).sum_comp (fun x => φ x ^ 2)
  rw [hflip]
  ring

/-- **Energy bound.** A ternary function of degree at most `k` with `J` relevant inputs, of which
the inputs in `J₀` satisfy `φ(x) φ(x^{(p)}) = 0`, has
`(|J| - |J₀|) 2ⁿ + |J₀| 2^k ∑ φ² ≤ 2^{k+1} k ∑ φ²`. -/
theorem energy_bound {φ : (ι → ℤˣ) → ℝ} {k : ℕ} (hφ : IsTernary φ) (hk : DegLE φ k)
    {J J₀ : Finset ι} (hJ₀ : J₀ ⊆ J) (hJ : ∀ j ∈ J, ∃ T, j ∈ T ∧ fourier φ T ≠ 0)
    (h0 : ∀ p ∈ J₀, ∀ x, φ x * φ (flip p x) = 0) :
    ((J.card : ℝ) - J₀.card) * 2 ^ Fintype.card ι + J₀.card * 2 ^ k * ∑ x, φ x ^ 2 ≤
      2 ^ (k + 1) * k * ∑ x, φ x ^ 2 := by
  have hpos := two_pow_card_pos (ι := ι)
  have hone : ∀ j ∈ J, (2 : ℝ) ^ Fintype.card ι ≤ 2 ^ (k + 1) * ∑ x, deriv j φ x ^ 2 := by
    intro j hj
    obtain ⟨T, hjT, hT⟩ := hJ j hj
    obtain ⟨x₀, hx₀⟩ := (exists_deriv_ne_zero_iff j φ).mpr ⟨T, hjT, hT⟩
    have hsupp := card_support_ge (hk.deriv j) hx₀
    have hsupp' : ((2 : ℝ) ^ Fintype.card ι) ≤
        2 ^ (k - 1) * ((univ.filter fun x => deriv j φ x ≠ 0).card : ℝ) := by
      exact_mod_cast hsupp
    have hen : ((univ.filter fun x => deriv j φ x ≠ 0).card : ℝ) / 4 ≤ ∑ x, deriv j φ x ^ 2 := by
      rw [Finset.card_filter]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hx
      · linarith [abs_deriv_ternary_ge hφ j x hx]
      · rw [zero_div]
        exact sq_nonneg _
    have hk2 : (2 : ℝ) ^ (k + 1) = 4 * 2 ^ (k - 1) ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · right
        exact h
      · left
        rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
        ring
    rcases hk2 with hk2 | hk0
    · rw [hk2]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (k - 1)]
    · subst hk0
      exfalso
      exact hT (hk T (Finset.card_pos.mpr ⟨j, hjT⟩))
  have htot : ∑ j ∈ J, ∑ x, deriv j φ x ^ 2 ≤ k * ∑ x, φ x ^ 2 := by
    calc ∑ j ∈ J, ∑ x, deriv j φ x ^ 2
        ≤ ∑ j, ∑ x, deriv j φ x ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => Finset.sum_nonneg fun x _ => sq_nonneg _)
      _ = (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (T.card : ℝ) * fourier φ T ^ 2 := by
          simp_rw [sum_sq_deriv]
          rw [← Finset.mul_sum, sum_card_mul]
      _ ≤ (2 : ℝ) ^ Fintype.card ι * ∑ T : Finset ι, (k : ℝ) * fourier φ T ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => ?_) hpos.le
          by_cases hT : fourier φ T = 0
          · simp [hT]
          · have : T.card ≤ k := by
              by_contra h
              exact hT (hk T (not_le.mp h))
            have : (T.card : ℝ) ≤ k := by exact_mod_cast this
            nlinarith [sq_nonneg (fourier φ T)]
      _ = k * ∑ x, φ x ^ 2 := by
          rw [← Finset.mul_sum, sum_sq_eq]
          ring
  have hsplit := Finset.sum_sdiff hJ₀ (f := fun j => ∑ x, deriv j φ x ^ 2)
  have hJ0sum : ∑ j ∈ J₀, ∑ x, deriv j φ x ^ 2 = J₀.card * ((∑ x, φ x ^ 2) / 2) := by
    rw [Finset.sum_congr rfl fun p hp => sum_sq_deriv_of_mul_flip_eq_zero (h0 p hp),
      Finset.sum_const, nsmul_eq_mul]
  have hrest : ((J \ J₀).card : ℝ) * 2 ^ Fintype.card ι ≤
      2 ^ (k + 1) * ∑ j ∈ J \ J₀, ∑ x, deriv j φ x ^ 2 := by
    rw [Finset.mul_sum]
    calc ((J \ J₀).card : ℝ) * 2 ^ Fintype.card ι = ∑ j ∈ J \ J₀, (2 : ℝ) ^ Fintype.card ι := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => hone j (Finset.sdiff_subset hj)
  have hcard : ((J \ J₀).card : ℝ) = J.card - J₀.card := by
    have := Finset.card_sdiff_add_card_eq_card hJ₀
    rw [← this]
    push_cast
    ring
  have hk2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have hp : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
  rw [← hcard]
  calc ((J \ J₀).card : ℝ) * 2 ^ Fintype.card ι + J₀.card * 2 ^ k * ∑ x, φ x ^ 2
      ≤ 2 ^ (k + 1) * ∑ j ∈ J \ J₀, ∑ x, deriv j φ x ^ 2 +
          2 ^ (k + 1) * ∑ j ∈ J₀, ∑ x, deriv j φ x ^ 2 := by
        rw [hJ0sum]
        have h2 : (2 : ℝ) ^ (k + 1) * (J₀.card * ((∑ x, φ x ^ 2) / 2)) =
            J₀.card * 2 ^ k * ∑ x, φ x ^ 2 := by
          rw [hk2]
          ring
        linarith
    _ = 2 ^ (k + 1) * ∑ j ∈ J, ∑ x, deriv j φ x ^ 2 := by
        rw [← mul_add, hsplit]
    _ ≤ 2 ^ (k + 1) * (k * ∑ x, φ x ^ 2) := mul_le_mul_of_nonneg_left htot hp
    _ = 2 ^ (k + 1) * k * ∑ x, φ x ^ 2 := by ring

end Generic2

section PartitionBasics

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}
  (P : Partition f c m)

/-- `I_y`: the sets whose derivative depends on `y`. -/
noncomputable def Iset (y : κ) : Finset (Fin m) :=
  univ.filter fun j => y ∈ rel (deriv (P.idx j) (toReal f))

lemma mem_Iset {y : κ} {j : Fin m} : j ∈ Iset P y ↔ y ∈ rel (deriv (P.idx j) (toReal f)) := by
  simp [Iset]

lemma mem_U {y : κ} : y ∈ P.U ↔ ∀ j, y ∈ rel (deriv (P.idx j) (toReal f)) := by
  simp [Partition.U]

lemma supp_nonempty (j : Fin m) : (supp (deriv (P.idx j) (toReal f))).Nonempty := by
  obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
  exact ⟨x, mem_supp.mpr hx⟩

lemma mem_A_of_ne (j : Fin m) {x : κ → ℤˣ} (hx : deriv (P.idx j) (toReal f) x ≠ 0) :
    x ∈ P.A j := by
  rw [P.eq_hull j]
  exact subset_hull _ (mem_supp.mpr hx)

lemma A_nonempty (j : Fin m) : (P.A j).Nonempty := by
  obtain ⟨x, hx⟩ := supp_nonempty P j
  exact ⟨x, mem_A_of_ne P j (mem_supp.mp hx)⟩

lemma deriv_eq_zero_of_notMem (j : Fin m) {x : κ → ℤˣ} (hx : x ∉ P.A j) :
    deriv (P.idx j) (toReal f) x = 0 := by
  by_contra h
  exact hx (mem_A_of_ne P j h)

lemma linked_A_iff (j : Fin m) {a b : κ} :
    Linked (P.A j) a b ↔ Linked (supp (deriv (P.idx j) (toReal f))) a b := by
  rw [P.eq_hull j]
  exact linked_hull_iff (supp_nonempty P j)

lemma eq_of_mem_A {j l : Fin m} {x : κ → ℤˣ} (hj : x ∈ P.A j) (hl : x ∈ P.A l) : j = l := by
  by_contra h
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint j l h) hj hl

lemma not_linked_of_notMem_rel {φ : (κ → ℤˣ) → ℝ} {a b : κ} (hab : a ≠ b)
    (hne : (supp φ).Nonempty) (ha : a ∉ rel φ) : ¬ Linked (supp φ) a b := by
  intro hl
  obtain ⟨x, hx⟩ := hne
  have hfx : φ (flip a x) = φ x := by
    by_contra h
    exact ha (mem_rel.mpr ⟨x, h⟩)
  have hx' : flip a x ∈ supp φ := by
    rw [mem_supp] at hx ⊢
    rwa [hfx]
  have h := hl x hx (flip a x) hx'
  simp only [flip, Function.update_self, Function.update_of_ne hab.symm] at h
  rw [neg_mul] at h
  exact units_ne_neg_self _ h

lemma eqIdx_A_subset (j : Fin m) : eqIdx (P.A j) ⊆ rel (deriv (P.idx j) (toReal f)) := by
  intro a ha
  obtain ⟨b, hba, hl⟩ := mem_eqIdx.mp ha
  by_contra h
  exact not_linked_of_notMem_rel (Ne.symm hba) (supp_nonempty P j) h ((linked_A_iff P j).mp hl)

lemma mem_rel_of_linked (j : Fin m) {a b : κ} (hab : a ≠ b) (hl : Linked (P.A j) a b) :
    a ∈ rel (deriv (P.idx j) (toReal f)) :=
  eqIdx_A_subset P j (mem_eqIdx.mpr ⟨b, Ne.symm hab, hl⟩)

lemma idx_notMem_rel (j : Fin m) : P.idx j ∉ rel (deriv (P.idx j) (toReal f)) :=
  notMem_rel_deriv _ _

lemma blockOf_mem_blocks (j : Fin m) (t : κ) :
    blockOf (P.A j) t ∈ blocks (supp (deriv (P.idx j) (toReal f))) := by
  rw [← blocks_hull (supp_nonempty P j), ← P.eq_hull j]
  refine mem_blocks.mpr ⟨t, ?_⟩
  ext b
  simp [mem_blockOf]

lemma flipSet_blockOf_mem (j : Fin m) (t : κ) {x : κ → ℤˣ} (hx : x ∈ P.A j) :
    flipSet (blockOf (P.A j) t) x ∈ P.A j := by
  have h := blockOf_mem_blocks P j t
  rw [P.eq_hull j] at h hx ⊢
  exact flipSet_mem_hull h hx

lemma bind_eq_one {y : κ} {x : κ → ℤˣ} {j : Fin m}
    (hy : y ∈ rel (deriv (P.idx j) (toReal f))) (hx : x ∈ P.A j) : P.bind y x = 1 := by
  unfold Partition.bind
  rw [if_pos ⟨j, hy, hx⟩]

lemma bind_eq_zero {y : κ} {x : κ → ℤˣ} {l : Fin m} (hx : x ∈ P.A l)
    (hy : y ∉ rel (deriv (P.idx l) (toReal f))) : P.bind y x = 0 := by
  unfold Partition.bind
  rw [if_neg]
  rintro ⟨j, hj, hxj⟩
  rw [eq_of_mem_A P hxj hx] at hj
  exact hy hj

lemma bind_eq_of_Iset_eq {y z : κ} (h : Iset P y = Iset P z) : P.bind y = P.bind z := by
  funext x
  have hiff : ∀ j, y ∈ rel (deriv (P.idx j) (toReal f)) ↔
      z ∈ rel (deriv (P.idx j) (toReal f)) := fun j => by
    rw [← mem_Iset P, ← mem_Iset P, h]
  unfold Partition.bind
  simp only [hiff]

lemma bind_flip_self (u : κ) (x : κ → ℤˣ) : P.bind u (flip u x) = P.bind u x := by
  have key : ∀ x : κ → ℤˣ, (∃ j, u ∈ rel (deriv (P.idx j) (toReal f)) ∧ x ∈ P.A j) →
      ∃ j, u ∈ rel (deriv (P.idx j) (toReal f)) ∧ flip u x ∈ P.A j := by
    rintro x ⟨j, hu, hx⟩
    obtain ⟨l, hl⟩ := P.cover (flip u x)
    by_cases hul : u ∈ rel (deriv (P.idx l) (toReal f))
    · exact ⟨l, hul, hl⟩
    · exfalso
      have hue : u ∉ eqIdx (supp (deriv (P.idx l) (toReal f))) := by
        intro h
        apply hul
        apply eqIdx_A_subset P l
        rw [P.eq_hull l, eqIdx_hull (supp_nonempty P l)]
        exact h
      have hxl : x ∈ P.A l := by
        rw [P.eq_hull l] at hl ⊢
        exact (flip_mem_hull_iff (supp_nonempty P l) hue).mp hl
      rw [eq_of_mem_A P hx hxl] at hu
      exact hul hu
  unfold Partition.bind
  by_cases h : ∃ j, u ∈ rel (deriv (P.idx j) (toReal f)) ∧ x ∈ P.A j
  · rw [if_pos h, if_pos (key x h)]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    have := key (flip u x) h'
    rwa [flip_flip] at this

/-- `x_a x_b`, `a ≠ b`, is constant on every set of the partition. -/
def Common (a b : κ) : Prop := a ≠ b ∧ ∀ j, Linked (P.A j) a b

open Classical in
/-- The indices of the common products. -/
noncomputable def CI : Finset κ := univ.filter fun a => ∃ b, Common P a b

lemma mem_CI {a : κ} : a ∈ CI P ↔ ∃ b, Common P a b := by
  simp [CI]

lemma Common.symm' {a b : κ} (h : Common P a b) : Common P b a :=
  ⟨h.1.symm, fun j => (h.2 j).symm⟩

lemma CI_subset_U : CI P ⊆ P.U := by
  intro a ha
  obtain ⟨b, hab, hl⟩ := (mem_CI P).mp ha
  exact (mem_U P).mpr fun j => mem_rel_of_linked P j hab (hl j)

end PartitionBasics

section Labelled

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}

/-- The conclusions of Lemma 7 used in Lemma 8. -/
structure Labelled (P : Partition f c m) {L : Type*} (lab : κ → L) : Prop where
  hlab1 : ∀ j α β, α ≠ β → Linked (supp (deriv (P.idx j) (toReal f))) α β → lab α = lab β
  hlab2 : ∀ j, ∀ α ∈ rel (deriv (P.idx j) (toReal f)), ∀ β ∈ rel (deriv (P.idx j) (toReal f)),
    lab α = lab β → Linked (supp (deriv (P.idx j) (toReal f))) α β
  hconst : ∀ y S, fourier (P.bind y) S ≠ 0 → ∃ σ : ℝ, (∀ x, P.bind y x ≠ 0 → chi S x = σ) ∧
    (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ)

variable {P : Partition f c m} {L : Type*} {lab : κ → L}

lemma Labelled.common_of_U (HL : Labelled P lab) {u u' : κ} (hu : u ∈ P.U) (hu' : u' ∈ P.U)
    (hne : u ≠ u') {j : Fin m} (hl : Linked (P.A j) u u') : Common P u u' := by
  refine ⟨hne, fun l => ?_⟩
  have hlab := HL.hlab1 j u u' hne ((linked_A_iff P j).mp hl)
  exact (linked_A_iff P l).mpr (HL.hlab2 l u ((mem_U P).mp hu l) u' ((mem_U P).mp hu' l) hlab)

/-- **The key step.** An index of a term of degree `d` avoiding the common indices is relevant
for every derivative of the partition as soon as it is relevant for one. -/
theorem Labelled.mem_U_of_term (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) {y : κ} (hyT : y ∈ T) {j₁ : Fin m}
    (hy : y ∈ rel (deriv (P.idx j₁) (toReal f))) : y ∈ P.U := by
  classical
  by_contra hyU
  set Zs := univ.filter fun z => Iset P y ⊆ Iset P z ∧ z ∉ P.U with hZs
  have hyZ : y ∈ Zs := by simp [hZs, hyU]
  obtain ⟨z, hzZ, hzmax⟩ := Zs.exists_max_image (fun z => (Iset P z).card) ⟨y, hyZ⟩
  simp only [hZs, Finset.mem_filter, Finset.mem_univ, true_and] at hzZ
  obtain ⟨hyz, hzU⟩ := hzZ
  have hj₁ : z ∈ rel (deriv (P.idx j₁) (toReal f)) :=
    (mem_Iset P).mp (hyz ((mem_Iset P).mpr hy))
  obtain ⟨l, hl⟩ : ∃ l, z ∉ rel (deriv (P.idx l) (toReal f)) := by
    by_contra h
    push Not at h
    exact hzU ((mem_U P).mpr h)
  obtain ⟨x₁, hx₁⟩ := A_nonempty P j₁
  obtain ⟨x₂, hx₂⟩ := A_nonempty P l
  have hb₁ : P.bind z x₁ = 1 := bind_eq_one P hj₁ hx₁
  have hb₂ : P.bind z x₂ = 0 := bind_eq_zero P hx₂ hl
  obtain ⟨S, hSne, hS⟩ : ∃ S : Finset κ, S ≠ ∅ ∧ fourier (P.bind z) S ≠ 0 := by
    by_contra h
    push Not at h
    have hc : ∀ x, P.bind z x = fourier (P.bind z) ∅ := by
      intro x
      rw [fourier_expansion (P.bind z) x, Finset.sum_eq_single ∅]
      · rw [chi_empty, mul_one]
      · intro S _ hS
        rw [h S (Finset.nonempty_iff_ne_empty.mpr hS), zero_mul]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    have := (hc x₁).trans (hc x₂).symm
    rw [hb₁, hb₂] at this
    norm_num at this
  obtain ⟨σ, hσB, -⟩ := HL.hconst z S hS
  have heven : ∀ j ∈ Iset P z, ∀ t, Even (S ∩ blockOf (P.A j) t).card := by
    intro j hj t
    obtain ⟨x, hx⟩ := A_nonempty P j
    have hzj := (mem_Iset P).mp hj
    refine even_inter_of_chi_const (A' := P.A j) (σ := σ) hx (flipSet_blockOf_mem P j t hx)
      fun w hw => ?_
    exact hσB w (by rw [bind_eq_one P hzj hw]; exact one_ne_zero)
  have hpartner : ∀ u ∈ S, ∀ j ∈ Iset P z, ∃ u' ∈ S, u' ≠ u ∧ Linked (P.A j) u u' := by
    intro u hu j hj
    have he := heven j hj u
    have hmem : u ∈ S ∩ blockOf (P.A j) u := Finset.mem_inter.mpr ⟨hu, mem_blockOf_self _ u⟩
    have h2 : 1 < (S ∩ blockOf (P.A j) u).card := by
      rcases Nat.lt_or_ge 1 (S ∩ blockOf (P.A j) u).card with h | h
      · exact h
      · have h1 : (S ∩ blockOf (P.A j) u).card = 1 :=
          le_antisymm h (Finset.card_pos.mpr ⟨u, hmem⟩)
        rw [h1] at he
        exact absurd he (by decide)
    obtain ⟨u', hu', hne⟩ := Finset.exists_mem_ne h2 u
    obtain ⟨hu'S, hu'B⟩ := Finset.mem_inter.mp hu'
    exact ⟨u', hu'S, hne, mem_blockOf.mp hu'B⟩
  have hsub : ∀ u ∈ S, Iset P z ⊆ Iset P u := by
    intro u hu j hj
    obtain ⟨u', -, hne, hl⟩ := hpartner u hu j hj
    exact (mem_Iset P).mpr (mem_rel_of_linked P j hne.symm hl)
  have hSU : ∀ u ∈ S, u ∈ P.U := by
    intro u hu
    by_contra huU
    have hle := hzmax u (by simp [hZs, huU, hyz.trans (hsub u hu)])
    have heq : Iset P z = Iset P u := Finset.eq_of_subset_of_card_le (hsub u hu) hle
    apply hS
    rw [bind_eq_of_Iset_eq P heq]
    exact fourier_eq_zero_of_flip_inv (bind_flip_self P u) hu
  have hSC : ∀ u ∈ S, u ∈ CI P := by
    intro u hu
    obtain ⟨u', hu'S, hne, hl⟩ := hpartner u hu j₁ ((mem_Iset P).mpr hj₁)
    exact (mem_CI P).mpr ⟨u', HL.common_of_U (hSU u hu) (hSU u' hu'S) hne.symm hl⟩
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro u hu huT
    exact Finset.disjoint_left.mp hTC huT (hSC u hu)
  have hDy : ∀ x, deriv y (toReal f) x * chi S x = σ * deriv y (toReal f) x := by
    intro x
    by_cases hx : deriv y (toReal f) x = 0
    · rw [hx, zero_mul, mul_zero]
    · obtain ⟨j, hj, hxj⟩ := P.exists_of_deriv_ne_zero HL.hconst hx ⟨j₁, hy⟩
      have hzj : z ∈ rel (deriv (P.idx j) (toReal f)) :=
        (mem_Iset P).mp (hyz ((mem_Iset P).mpr hj))
      rw [hσB x (by rw [bind_eq_one P hzj hxj]; exact one_ne_zero), mul_comm]
  have hσ2 : σ ^ 2 = 1 := by
    have := hσB x₁ (by rw [hb₁]; exact one_ne_zero)
    rw [← this, sq, chi_mul_self]
  have hd1 : 1 ≤ d := hT ▸ Finset.card_pos.mpr ⟨y, hyT⟩
  have hdisj : Disjoint (T.erase y) S :=
    Finset.disjoint_of_subset_left (Finset.erase_subset y T) hST.symm
  have hcard : d ≤ (symmDiff (T.erase y) S).card := by
    rw [Disjoint.symmDiff_eq_sup hdisj, Finset.sup_eq_union, Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem hyT, hT]
    have : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    omega
  have hzero := (hdeg.deriv y) _ (by omega : d - 1 < (symmDiff (T.erase y) S).card)
  rw [fourier_eq_mul_symmDiff hDy hσ2, symmDiff_symmDiff_cancel_right,
    fourier_deriv_erase y _ hyT] at hzero
  have hσ0 : σ ≠ 0 := by
    intro h
    rw [h] at hσ2
    norm_num at hσ2
  exact hTf ((mul_eq_zero.mp hzero).resolve_left hσ0)

lemma Labelled.term_linked_eq (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) (j : Fin m) {t t' : κ} (ht : t ∈ T) (ht' : t' ∈ T)
    (hl : Linked (P.A j) t t') : t = t' := by
  by_contra hne
  have hu := HL.mem_U_of_term hdeg hT hTf hTC ht (mem_rel_of_linked P j hne hl)
  have hu' := HL.mem_U_of_term hdeg hT hTf hTC ht' (mem_rel_of_linked P j (Ne.symm hne) hl.symm)
  exact Finset.disjoint_left.mp hTC ht ((mem_CI P).mpr ⟨t', HL.common_of_U hu hu' hne hl⟩)

lemma Labelled.blockOf_disjoint_CI (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) (j : Fin m) {t : κ} (ht : t ∈ T) :
    Disjoint (blockOf (P.A j) t) (CI P) := by
  rw [Finset.disjoint_left]
  intro q hq hqC
  have hl := mem_blockOf.mp hq
  by_cases htq : t = q
  · subst htq
    exact Finset.disjoint_left.mp hTC ht hqC
  · have hu := HL.mem_U_of_term hdeg hT hTf hTC ht (mem_rel_of_linked P j htq hl)
    exact Finset.disjoint_left.mp hTC ht
      ((mem_CI P).mpr ⟨q, HL.common_of_U hu (CI_subset_U P hqC) htq hl⟩)

/-- The indices of such a term in nontrivial blocks are at most the number of equations. -/
lemma Labelled.card_inter_eqIdx_le (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) (j : Fin m) :
    (T.filter (· ∈ eqIdx (P.A j))).card ≤ eqCount (P.A j) := by
  classical
  set T' := T.filter (· ∈ eqIdx (P.A j)) with hT'
  have hinj : Set.InjOn (blockOf (P.A j)) T' := by
    intro t ht t' ht' h
    have h' : t' ∈ blockOf (P.A j) t := by
      rw [h]
      exact mem_blockOf_self _ _
    exact HL.term_linked_eq hdeg hT hTf hTC j (Finset.mem_filter.mp ht).1
      (Finset.mem_filter.mp ht').1 (mem_blockOf.mp h')
  have hsub : T'.image (blockOf (P.A j)) ⊆ (blocks (P.A j)).filter (fun B => 2 ≤ B.card) := by
    intro B hB
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hB
    have hte := (Finset.mem_filter.mp ht).2
    obtain ⟨b, hbt, hl⟩ := mem_eqIdx.mp hte
    refine Finset.mem_filter.mpr ⟨mem_blocks.mpr ⟨t, ?_⟩, ?_⟩
    · ext q
      simp [mem_blockOf]
    · have hsub2 : ({t, b} : Finset κ) ⊆ blockOf (P.A j) t := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact mem_blockOf_self _ _
        · rw [Finset.mem_singleton.mp hq]
          exact mem_blockOf.mpr hl
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hbt.symm] at h2
      exact h2
  have hle : ((blocks (P.A j)).filter (fun B => 2 ≤ B.card)).card ≤ eqCount (P.A j) := by
    rw [eqCount_eq_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun B _ => ?_
    split_ifs with h <;> omega
  calc T'.card = (T'.image (blockOf (P.A j))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := hle

lemma Labelled.exists_free_index (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) (j : Fin m) (hc : eqCount (P.A j) + 3 ≤ d) (i p : κ) :
    ∃ t ∈ T, t ∉ eqIdx (P.A j) ∧ t ≠ i ∧ t ≠ p := by
  classical
  have h1 := HL.card_inter_eqIdx_le hdeg hT hTf hTC j
  have h2 := Finset.card_filter_add_card_filter_not (s := T)
    (fun t => t ∈ eqIdx (P.A j))
  set T'' := T.filter (fun t => t ∉ eqIdx (P.A j)) with hT''
  have h3 : 3 ≤ T''.card := by omega
  have h4 : 1 ≤ ((T''.erase i).erase p).card := by
    have := Finset.pred_card_le_card_erase (s := T''.erase i) (a := p)
    have := Finset.pred_card_le_card_erase (s := T'') (a := i)
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp h4
  simp only [Finset.mem_erase, hT'', Finset.mem_filter] at ht
  exact ⟨t, ht.2.2.1, ht.2.2.2, ht.2.1, ht.1⟩

/-- **Restriction to a flat.** Let `T` be a term of degree `d` avoiding the common indices, and
fix the coordinates in `Φ` (disjoint from the blocks of `T` in `A_j`) at a point `xz ∈ A_j`.
If `f = α w_W + β w_{W'}` on the resulting part of `A_j`, where `W, W'` miss the block of some
index of `T`, we get a contradiction: summing `f w_T` there sees only `f̂(T)`. -/
theorem Labelled.gh (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    {T : Finset κ} (hT : T.card = d) (hTf : fourier (toReal f) T ≠ 0)
    (hTC : Disjoint T (CI P)) (j : Fin m) (Φ : Finset κ)
    (hTΦ : ∀ t ∈ T, Disjoint (blockOf (P.A j) t) Φ) {xz : κ → ℤˣ} (hxz : xz ∈ P.A j)
    {W W' : Finset κ} {α β : ℝ}
    (hF : ∀ x ∈ P.A j, (∀ q ∈ Φ, x q = xz q) → toReal f x = α * chi W x + β * chi W' x)
    (hW : ∃ t ∈ T, Disjoint W (blockOf (P.A j) t))
    (hW' : ∃ t ∈ T, Disjoint W' (blockOf (P.A j) t)) : False := by
  classical
  set A' := (P.A j).filter fun x => ∀ q ∈ Φ, x q = xz q with hA'
  have hxzA' : xz ∈ A' := Finset.mem_filter.mpr ⟨hxz, fun _ _ => rfl⟩
  have hclosed : ∀ t ∈ T, ∀ x ∈ A', flipSet (blockOf (P.A j) t) x ∈ A' := by
    intro t ht x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨flipSet_blockOf_mem P j t hx.1, fun q hq => ?_⟩
    have hqB : q ∉ blockOf (P.A j) t := fun h => Finset.disjoint_left.mp (hTΦ t ht) h hq
    simp only [flipSet, hqB, ite_false]
    exact hx.2 q hq
  have hTB : ∀ t ∈ T, T ∩ blockOf (P.A j) t = {t} := by
    intro t ht
    ext q
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hqB⟩
      exact (HL.term_linked_eq hdeg hT hTf hTC j ht hq (mem_blockOf.mp hqB)).symm
    · rintro rfl
      exact ⟨ht, mem_blockOf_self _ _⟩
  have hzeroV : ∀ V : Finset κ, (∃ t ∈ T, Disjoint V (blockOf (P.A j) t)) →
      ∑ x ∈ A', chi V x * chi T x = 0 := by
    rintro V ⟨t, ht, hV⟩
    exact sum_chi_mul_chi_eq_zero_of_block (hclosed t ht) (hTB t ht) hV
  have hother : ∀ S, S ≠ T → fourier (toReal f) S ≠ 0 →
      ∃ B : Finset κ, (∀ x ∈ A', flipSet B x ∈ A') ∧ Odd (symmDiff S T ∩ B).card := by
    intro S hST hS
    suffices h : ∃ t ∈ T, Disjoint S (blockOf (P.A j) t) by
      obtain ⟨t, ht, hdis⟩ := h
      refine ⟨blockOf (P.A j) t, hclosed t ht, ?_⟩
      rw [symmDiff_inter_eq_singleton (hTB t ht) hdis, Finset.card_singleton]
      exact odd_one
    by_contra hcon
    push Not at hcon
    have hSd : S.card ≤ d := by
      by_contra h
      exact hS (hdeg S (not_le.mp h))
    have hpd : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
        Disjoint (S ∩ blockOf (P.A j) t) (S ∩ blockOf (P.A j) t') := by
      intro t ht t' ht' hne
      rw [Finset.disjoint_left]
      intro q hq hq'
      exact hne (HL.term_linked_eq hdeg hT hTf hTC j ht ht'
        ((mem_blockOf.mp (Finset.mem_inter.mp hq).2).trans
          (mem_blockOf.mp (Finset.mem_inter.mp hq').2).symm))
    set Bs := T.biUnion fun t => blockOf (P.A j) t with hBs
    have hcardS : d ≤ (S ∩ Bs).card := by
      rw [Finset.inter_biUnion, Finset.card_biUnion hpd]
      calc d = ∑ _t ∈ T, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hT]
        _ ≤ ∑ t ∈ T, (S ∩ blockOf (P.A j) t).card := Finset.sum_le_sum fun t ht =>
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (hcon t ht))
    have hle := Finset.card_le_card (Finset.inter_subset_left : S ∩ Bs ⊆ S)
    have hScard : S.card = d := by omega
    have hSB : S ⊆ Bs := by
      have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : S ∩ Bs ⊆ S)
        (by omega)
      rw [← h2]
      exact Finset.inter_subset_right
    obtain ⟨s, hsS, hsT⟩ : ∃ s ∈ S, s ∉ T := by
      by_contra h
      push Not at h
      exact hST (Finset.eq_of_subset_of_card_le h (by rw [hT, hScard]))
    obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp (hSB hsS)
    have hts : t ≠ s := fun h => hsT (h ▸ ht)
    have hl : Linked (P.A j) t s := mem_blockOf.mp hst
    have hSC : Disjoint S (CI P) := by
      rw [Finset.disjoint_left]
      intro q hq hqC
      obtain ⟨t', ht', hqt'⟩ := Finset.mem_biUnion.mp (hSB hq)
      exact Finset.disjoint_left.mp (HL.blockOf_disjoint_CI hdeg hT hTf hTC j ht') hqt' hqC
    have hu := HL.mem_U_of_term hdeg hT hTf hTC ht (mem_rel_of_linked P j hts hl)
    have hu' := HL.mem_U_of_term hdeg hScard hS hSC hsS
      (mem_rel_of_linked P j (Ne.symm hts) hl.symm)
    exact Finset.disjoint_left.mp hTC ht ((mem_CI P).mpr ⟨s, HL.common_of_U hu hu' hts hl⟩)
  have h1 := sum_mul_chi_eq_of_odd (A' := A') hother
  have h2' : ∀ x ∈ A', toReal f x * chi T x =
      α * (chi W x * chi T x) + β * (chi W' x * chi T x) := by
    intro x hx
    rw [hF x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2]
    ring
  have h2 : ∑ x ∈ A', toReal f x * chi T x = 0 := by
    rw [Finset.sum_congr rfl h2', Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hzeroV W hW, hzeroV W' hW']
    ring
  rw [h2] at h1
  have hcard : (A'.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨xz, hxzA'⟩).ne'
  exact hTf ((mul_eq_zero.mp h1.symm).resolve_right hcard)

end Labelled

lemma disjoint_blockOf_of_notMem {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Finset (κ → ℤˣ)} {t : κ} (ht : t ∉ eqIdx A) {V : Finset κ} (htV : t ∉ V) :
    Disjoint V (blockOf A t) := by
  rw [Finset.disjoint_left]
  intro q hqV hqB
  have hq : q = t := by
    by_contra hne
    exact ht (mem_eqIdx.mpr ⟨q, hne, mem_blockOf.mp hqB⟩)
  exact htV (hq ▸ hqV)

section HitSection

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}
  (P : Partition f c m)

/-- `X_j`: the indices whose block in `A_j` carries a relevant variable of `P_j`. -/
noncomputable def X (j : Fin m) : Finset κ :=
  univ.filter fun u => rep (P.A j) u ∈ rel (P.par j)

/-- `W_j`: the index `i_j` together with the indices which are not chosen in `A_j`. -/
noncomputable def Wset (j : Fin m) : Finset κ :=
  insert (P.idx j) (univ.filter fun b => rep (P.A j) b ≠ b)

lemma mem_X {j : Fin m} {u : κ} : u ∈ X P j ↔ rep (P.A j) u ∈ rel (P.par j) := by
  simp [X]

lemma rel_par_subset_reps (j : Fin m) : rel (P.par j) ⊆ reps (P.A j) :=
  rel_subset_of_dependsOn (dependsOn_param _ _)

lemma rep_of_mem_rel_par {j : Fin m} {r : κ} (hr : r ∈ rel (P.par j)) : rep (P.A j) r = r :=
  mem_reps.mp (rel_par_subset_reps P j hr)

lemma rel_par_subset_X (j : Fin m) : rel (P.par j) ⊆ X P j := fun r hr =>
  (mem_X P).mpr (by rw [rep_of_mem_rel_par P hr]; exact hr)

lemma mem_X_of_linked {j : Fin m} {u t : κ} (hu : u ∈ X P j) (hl : Linked (P.A j) u t) :
    t ∈ X P j := by
  rw [mem_X] at hu ⊢
  rwa [← rep_eq_rep_iff.mpr hl]

lemma par_eq_of_agree {j : Fin m} {x y : κ → ℤˣ} (h : ∀ r ∈ rel (P.par j), x r = y r) :
    P.par j x = P.par j y :=
  dependsOn_rel _ x y h

lemma deriv_eq_chi_mul_par {j : Fin m} {x : κ → ℤˣ} (hx : x ∈ P.A j) :
    deriv (P.idx j) (toReal f) x =
      chi (univ.filter fun b => rep (P.A j) b ≠ b) x * P.par j x := by
  have hDx := eq_uFlat_mul_param (P.flat j) (fun y hy => deriv_eq_zero_of_notMem P j hy) x
  rw [uFlat_of_mem hx] at hDx
  exact hDx

lemma par_ne_zero_of_deriv {j : Fin m} {x : κ → ℤˣ} (hx : deriv (P.idx j) (toReal f) x ≠ 0) :
    P.par j x ≠ 0 := by
  intro h
  rw [deriv_eq_chi_mul_par P (mem_A_of_ne P j hx), h, mul_zero] at hx
  exact hx rfl

/-- On `A_j`, where `P_j ≠ 0`, the function is `P_j w_{W_j}`. -/
lemma toReal_eq_par_mul_chi {j : Fin m} {x : κ → ℤˣ} (hx : x ∈ P.A j) (hP : P.par j x ≠ 0) :
    toReal f x = P.par j x * chi (Wset P j) x := by
  have hDx := deriv_eq_chi_mul_par P hx
  have hne : deriv (P.idx j) (toReal f) x ≠ 0 := by
    rw [hDx]
    exact mul_ne_zero (chi_ne_zero _ _) hP
  have hiN : P.idx j ∉ univ.filter (fun b => rep (P.A j) b ≠ b) := by
    simp [rep_eq_self_of_notMem_eqIdx (P.idx_notMem_eqIdx j)]
  have hW : chi (Wset P j) x =
      sgn (x (P.idx j)) * chi (univ.filter fun b => rep (P.A j) b ≠ b) x := by
    unfold Wset chi
    rw [Finset.prod_insert hiN]
  rw [toReal_eq_mul_deriv f (P.idx j) x hne, hDx, hW]
  ring

variable {P} {L : Type*} {lab : κ → L}

/-- **The hitting set.** If `Y ⊆ X_j` is a union of blocks of `A_j` and `f` has the form
`α w_{W_j} + β w_{W_j ∪ {p}}` on the part of `A_j` where the coordinates in `Y` are fixed, then
`CI ∪ (U ∩ Y)` meets every term of degree `d` of `f`. -/
theorem Labelled.meets (HL : Labelled P lab) {d : ℕ} (hdeg : DegLE (toReal f) d)
    (hc : c + 3 ≤ d) (j : Fin m) {Y : Finset κ} (hYX : Y ⊆ X P j)
    (hYsat : ∀ u ∈ Y, ∀ t, Linked (P.A j) u t → t ∈ Y) (p : κ)
    {xz : κ → ℤˣ} (hxz : xz ∈ P.A j) {α β : ℝ}
    (hF : ∀ x ∈ P.A j, (∀ q ∈ Y, x q = xz q) →
      toReal f x = α * chi (Wset P j) x + β * chi (insert p (Wset P j)) x) :
    MeetsDegTerms f d (CI P ∪ (P.U ∩ Y)) := by
  intro T hT hTf
  by_contra hempty
  have hdisj : Disjoint T (CI P ∪ (P.U ∩ Y)) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.mp hempty
  have hTC : Disjoint T (CI P) := hdisj.mono_right Finset.subset_union_left
  have hTY : ∀ t ∈ T, t ∉ Y := by
    intro t ht htY
    by_cases htU : t ∈ P.U
    · exact Finset.disjoint_left.mp hdisj ht
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨htU, htY⟩))
    · have hR : ∀ l, t ∉ rel (deriv (P.idx l) (toReal f)) := fun l hl =>
        htU (HL.mem_U_of_term hdeg hT hTf hTC ht hl)
      have hte : t ∉ eqIdx (P.A j) := fun h => hR j (eqIdx_A_subset P j h)
      have hrep := rep_eq_self_of_notMem_eqIdx hte
      have htX := (mem_X P).mp (hYX htY)
      rw [hrep] at htX
      exact hR j (mem_rel_of_mem_rel_param hte htX)
  have hTΦ : ∀ t ∈ T, Disjoint (blockOf (P.A j) t) Y := by
    intro t ht
    rw [Finset.disjoint_left]
    intro q hq hqY
    exact hTY t ht (hYsat q hqY t (mem_blockOf.mp hq).symm)
  have hcount : eqCount (P.A j) + 3 ≤ d := by
    rw [P.eqCount_eq j]
    exact hc
  obtain ⟨t, ht, hte, hti, htp⟩ := HL.exists_free_index hdeg hT hTf hTC j hcount (P.idx j) p
  have hrep := rep_eq_self_of_notMem_eqIdx hte
  have htW : t ∉ Wset P j := by
    simp [Wset, hti, hrep]
  have htW' : t ∉ insert p (Wset P j) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨htp, fun h => htW (by simpa [Wset] using h)⟩
  exact HL.gh hdeg hT hTf hTC j Y hTΦ hxz hF ⟨t, ht, disjoint_blockOf_of_notMem hte htW⟩
    ⟨t, ht, disjoint_blockOf_of_notMem hte htW'⟩

/-- Distinct indices of `(U ∩ X_j) \ CI` have distinct representatives, which are counted
by `G_j`. -/
lemma Labelled.card_UX_le (HL : Labelled P lab) (j : Fin m) :
    ((P.U ∩ X P j) \ CI P).card ≤ P.G j := by
  have hinj : Set.InjOn (rep (P.A j)) ((P.U ∩ X P j) \ CI P : Finset κ) := by
    intro u hu u' hu' h
    by_contra hne
    simp only [Finset.coe_sdiff, Finset.coe_inter, Set.mem_sdiff, Set.mem_inter_iff,
      Finset.mem_coe] at hu hu'
    have hl : Linked (P.A j) u u' := rep_eq_rep_iff.mp h
    exact hu.2 ((mem_CI P).mpr ⟨u', HL.common_of_U hu.1.1 hu'.1.1 hne hl⟩)
  have hsub : ((P.U ∩ X P j) \ CI P).image (rep (P.A j)) ⊆
      rel (P.par j) \ ((rel (deriv (P.idx j) (toReal f)) \ P.Z) \ P.U) := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hu
    refine Finset.mem_sdiff.mpr ⟨(mem_X P).mp hu.1.2, ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    rintro ⟨⟨-, hZ⟩, hU⟩
    by_cases h : rep (P.A j) u = u
    · rw [h] at hU
      exact hU hu.1.1
    · exact hZ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        mem_eqIdx.mpr ⟨u, Ne.symm h, (linked_rep _ u).symm⟩⟩)
  calc ((P.U ∩ X P j) \ CI P).card = (((P.U ∩ X P j) \ CI P).image (rep (P.A j))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma card_CI_union_le (Y : Finset κ) :
    (CI P ∪ (P.U ∩ Y)).card ≤ (CI P).card + ((P.U ∩ Y) \ CI P).card := by
  rw [← Finset.union_sdiff_self_eq_union]
  exact Finset.card_union_le _ _

end HitSection

section GvalTransport

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A set meeting every term of degree `d` of a maximizer has at least `g` elements. -/
theorem gval_le_card {f : (κ → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hN : (relSet f).card = R d) {H : Finset κ} (hH : MeetsDegTerms f d H) :
    gval d ≤ H.card := by
  classical
  set K := relSet f with hK
  let e : Fin (R d) ≃ {i // i ∈ K} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hN])).symm
  let ρ : Fin (R d) ↪ κ := e.toEmbedding.trans (Function.Embedding.subtype _)
  let ext : (Fin (R d) → ℤˣ) → (κ → ℤˣ) :=
    fun y i => if h : i ∈ K then y (e.symm ⟨i, h⟩) else 1
  let g : (Fin (R d) → ℤˣ) → ℤˣ := fun y => f (ext y)
  have hfac : ∀ z : κ → ℤˣ, f z = g (sEmb ρ 1 z) := by
    intro z
    refine apply_eq_of_disjoint_relSet (D := Kᶜ) disjoint_compl_left fun i hi => ?_
    have hiK : i ∈ K := by simpa using hi
    simp [ext, sEmb, ρ, hiK]
  have hfour : ∀ T : Finset (Fin (R d)),
      fourier (toReal g) T = fourier (toReal f) (T.map ρ) := by
    intro T
    have h := sum_comp_sEmb ρ 1 (fun y => toReal g y * chi T y)
    have h2 : ∀ z : κ → ℤˣ, toReal g (sEmb ρ 1 z) * chi T (sEmb ρ 1 z) =
        toReal f z * chi (T.map ρ) z := by
      intro z
      rw [chi_sEmb]
      have h1 : chi T (1 : Fin (R d) → ℤˣ) = 1 := by simp [chi, sgn]
      rw [h1, one_mul]
      simp only [toReal, ← hfac z]
    simp only [h2] at h
    rw [sum_mul_chi_eq, sum_mul_chi_eq, Fintype.card_fin] at h
    have hp1 : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
    have hp2 : (0 : ℝ) < 2 ^ R d := by positivity
    have h3 : (2 : ℝ) ^ Fintype.card κ * 2 ^ R d *
        (fourier (toReal f) (T.map ρ) - fourier (toReal g) T) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h3 with h' | h'
    · exact absurd h' (by positivity)
    · linarith
  have hdeg : DegLE (toReal g) d := by
    intro T hT
    rw [hfour]
    exact hf _ (by rwa [Finset.card_map])
  have hrel : relSet g = univ := by
    refine Finset.eq_univ_of_forall fun m => ?_
    rw [← occurs_toReal_iff]
    have hm : ρ m ∈ relSet f := (e m).2
    obtain ⟨S, hmS, hS⟩ := (occurs_toReal_iff f (ρ m)).mpr hm
    have hSK : ∀ y ∈ S, ∃ m', ρ m' = y := fun y hy =>
      ⟨e.symm ⟨y, (occurs_toReal_iff f y).mp ⟨S, hy, hS⟩⟩, by simp [ρ]⟩
    have hTS : (univ.filter fun m' => ρ m' ∈ S).map ρ = S := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m', hm', rfl⟩
        exact hm'
      · intro hy
        obtain ⟨m', rfl⟩ := hSK y hy
        exact ⟨m', hy, rfl⟩
    refine ⟨univ.filter fun m' => ρ m' ∈ S, by simp [hmS], ?_⟩
    rw [hfour, hTS]
    exact hS
  have hmeet : MeetsDegTerms g d (univ.filter fun m => ρ m ∈ H) := by
    intro T hT hTg
    rw [hfour] at hTg
    obtain ⟨y, hy⟩ := hH (T.map ρ) (by rw [Finset.card_map, hT]) hTg
    obtain ⟨hyT, hyH⟩ := Finset.mem_inter.mp hy
    obtain ⟨m, hmT, rfl⟩ := Finset.mem_map.mp hyT
    exact ⟨m, Finset.mem_inter.mpr ⟨hmT, by simp [hyH]⟩⟩
  have hcard : (univ.filter fun m => ρ m ∈ H).card ≤ H.card := by
    rw [← Finset.card_map ρ]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hy
    simpa using hm
  refine le_trans ?_ hcard
  exact Nat.sInf_le ⟨g, hdeg, hrel, _, rfl, hmeet⟩

/-- **Averaging (12).** If every restriction of the coordinates in `J₀` satisfies
`S(f_α) + t ≤ R_d`, then `t ≤ |J₀|`, and for `|J₀| ≤ t` all of them are equalities. -/
theorem av_bound {f : (κ → ℤˣ) → ℤˣ} {d : ℕ} (hf : DegLE (toReal f) d)
    (hN : (relSet f).card = R d) (J0 : Finset κ) (t : ℕ)
    (h : ∀ α, spot d (toReal (fun x => f (glue J0 α x))) + t ≤ R d) :
    t ≤ J0.card ∧ (J0.card ≤ t → ∀ α, spot d (toReal (fun x => f (glue J0 α x))) + t = R d) := by
  classical
  set n := Fintype.card κ with hn
  have hspot : ∀ α, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) =
      2 ^ d * ∑ y, weight (fun x => toReal f (glue J0 α x)) y := fun α =>
    spot_eq_mul_potential (degLE_comp_glue hf J0 α)
  set K := relSet f \ J0 with hKdef
  have hK : (R d : ℝ) - J0.card ≤ K.card := by
    have h1 := Finset.card_le_card_sdiff_add_card (s := relSet f) (t := J0)
    rw [hN] at h1
    have h2 : (R d : ℝ) ≤ K.card + J0.card := by exact_mod_cast h1
    linarith
  have hw : ∀ y ∈ relSet f, (1 / 2 : ℝ) ^ d ≤ weight (toReal f) y := by
    intro y hy
    rw [weight_of_occurs ((occurs_toReal_iff f y).mpr hy)]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (localDeg_le_of_degLE hf y)
  have hpos : (0 : ℝ) < 2 ^ n := two_pow_card_pos
  have hlow : (K.card : ℝ) * 2 ^ n * (1 / 2) ^ d ≤
      ∑ α : κ → ℤˣ, ∑ y, weight (fun x => toReal f (glue J0 α x)) y := by
    calc (K.card : ℝ) * 2 ^ n * (1 / 2) ^ d = ∑ _y ∈ K, (1 / 2 : ℝ) ^ d * 2 ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ y ∈ K, weight (toReal f) y * 2 ^ n := Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_right (hw y (Finset.mem_sdiff.mp hy).1) hpos.le
      _ ≤ ∑ y ∈ K, ∑ α : κ → ℤˣ, weight (fun x => toReal f (glue J0 α x)) y :=
          Finset.sum_le_sum fun y hy =>
            weight_le_avg_restrict (toReal f) J0 (Finset.mem_sdiff.mp hy).2
      _ = ∑ α : κ → ℤˣ, ∑ y ∈ K, weight (fun x => toReal f (glue J0 α x)) y := Finset.sum_comm
      _ ≤ ∑ α : κ → ℤˣ, ∑ y, weight (fun x => toReal f (glue J0 α x)) y :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ K) fun y _ _ => weight_nonneg _ y
  have hlow' : (K.card : ℝ) * 2 ^ n ≤
      ∑ α : κ → ℤˣ, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) := by
    have h2d : (0 : ℝ) < 2 ^ d := by positivity
    have e1 : ∑ α : κ → ℤˣ, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) =
        2 ^ d * ∑ α : κ → ℤˣ, ∑ y, weight (fun x => toReal f (glue J0 α x)) y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => hspot α
    rw [e1]
    have e2 : (K.card : ℝ) * 2 ^ n = 2 ^ d * ((K.card : ℝ) * 2 ^ n * (1 / 2) ^ d) := by
      have : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination (-(K.card : ℝ) * 2 ^ n) * this
    rw [e2]
    exact mul_le_mul_of_nonneg_left hlow h2d.le
  have hup : ∀ α, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) ≤ R d - t := by
    intro α
    have h1 : ((spot d (toReal (fun x => f (glue J0 α x))) + t : ℕ) : ℝ) ≤ R d := by
      exact_mod_cast h α
    push_cast at h1
    linarith
  have hconst : ∑ _α : κ → ℤˣ, ((R d : ℝ) - t) = 2 ^ n * ((R d : ℝ) - t) := by
    rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    push_cast
    ring
  have hsum : ∑ α : κ → ℤˣ, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) ≤
      2 ^ n * ((R d : ℝ) - t) :=
    (Finset.sum_le_sum fun α _ => hup α).trans hconst.le
  have hKt : (K.card : ℝ) ≤ R d - t := by
    have h1 := hlow'.trans hsum
    nlinarith
  refine ⟨by exact_mod_cast (by linarith : (t : ℝ) ≤ J0.card), fun hle α => ?_⟩
  by_contra hne
  have hlt : spot d (toReal (fun x => f (glue J0 α x))) + t + 1 ≤ R d := by
    have := h α
    omega
  have hlt' : (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) < R d - t := by
    have h1 : ((spot d (toReal (fun x => f (glue J0 α x))) + t + 1 : ℕ) : ℝ) ≤ R d := by
      exact_mod_cast hlt
    push_cast at h1
    linarith
  have hstrict : ∑ α : κ → ℤˣ, (spot d (toReal (fun x => f (glue J0 α x))) : ℝ) <
      2 ^ n * ((R d : ℝ) - t) :=
    (Finset.sum_lt_sum (fun α _ => hup α) ⟨α, Finset.mem_univ _, hlt'⟩).trans_le hconst.le
  have hle' : (J0.card : ℝ) ≤ t := by exact_mod_cast hle
  have h3 : (R d : ℝ) - t ≤ K.card := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hpos.le
  linarith [hlow'.trans_lt hstrict]

/-- `|{α : α_a α_b = σ₁, α_{a'} α_{b'} = σ₂}| = 2^n / 4` for two distinct pairs. -/
lemma card_filter_two_pairs {a b a' b' : κ} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hne : ({a, b} : Finset κ) ≠ {a', b'}) (σ₁ σ₂ : ℤˣ) :
    ((univ.filter fun α : κ → ℤˣ => α a * α b = σ₁ ∧ α a' * α b' = σ₂).card : ℝ) * 4 =
      2 ^ Fintype.card κ := by
  have hind : ∀ u σ : ℤˣ, (if u = σ then (1 : ℝ) else 0) = (1 + sgn σ * sgn u) / 2 := by
    intro u σ
    split_ifs with h
    · rw [h, sgn_mul_self]
      norm_num
    · rw [sgn_eq_neg_of_ne (Ne.symm h), mul_neg, sgn_mul_self]
      norm_num
  have hpt : ∀ α : κ → ℤˣ, (if α a * α b = σ₁ ∧ α a' * α b' = σ₂ then (1 : ℝ) else 0) =
      (1 + sgn σ₁ * chi {a, b} α + sgn σ₂ * chi {a', b'} α +
        sgn σ₁ * sgn σ₂ * chi (symmDiff {a, b} {a', b'}) α) / 4 := by
    intro α
    have e : (if α a * α b = σ₁ ∧ α a' * α b' = σ₂ then (1 : ℝ) else 0) =
        (if α a * α b = σ₁ then (1 : ℝ) else 0) * (if α a' * α b' = σ₂ then (1 : ℝ) else 0) := by
      split_ifs <;> simp_all
    rw [e, hind, hind, ← chi_mul, chi, chi, Finset.prod_pair hab, Finset.prod_pair ha'b']
    simp only [sgn_mul]
    ring
  rw [Finset.natCast_card_filter, Finset.sum_congr rfl fun α _ => hpt α, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_chi, sum_chi, sum_chi]
  have h1 : ({a, b} : Finset κ) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨a, by simp⟩
  have h2 : ({a', b'} : Finset κ) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨a', by simp⟩
  have h3 : symmDiff ({a, b} : Finset κ) {a', b'} ≠ ∅ := fun h =>
    hne (symmDiff_eq_bot.mp h)
  rw [if_neg h1, if_neg h2, if_neg h3]
  simp [Finset.card_univ]

end GvalTransport

/-- The hypotheses of Lemma 8. -/
structure Hyp {k : ℕ} (cfg : Config k) {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℤˣ) → ℤˣ} (P : Partition f cfg.cval (2 ^ cfg.cval)) {L : Type*} (lab : κ → L) :
    Prop where
  setting : Setting k
  hdeg : DegLE (toReal f) (k + 1)
  hcard : (relSet f).card = R (k + 1)
  hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i
  hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card = (rel (deriv cfg.i (toReal cfg.f))).card
  hL : Labelled P lab

section Main

variable {k : ℕ} {cfg : Config k} {κ : Type} [Fintype κ] [DecidableEq κ]
  {f : (κ → ℤˣ) → ℤˣ} {P : Partition f cfg.cval (2 ^ cfg.cval)} {L : Type*} {lab : κ → L}

lemma agree_of_eq {r t : κ} {x y : κ → ℤˣ} (he : x r * x t = y r * y t) (h : x r = y r) :
    x t = y t := by
  rw [h] at he
  exact mul_left_cancel he

lemma Hyp.two_le_k (H : Hyp cfg P lab) : 2 ≤ k := by
  have h1 := (Config.params cfg H.setting).1
  have h2 := cfg.cval_add_sval
  omega

lemma pair_subset_rel {a b : κ} (h : Common P a b) (j : Fin (2 ^ cfg.cval)) :
    ({a, b} : Finset κ) ⊆ rel (deriv (P.idx j) (toReal f)) := by
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | h'
  · exact mem_rel_of_linked P j h.1 (h.2 j)
  · rw [Finset.mem_singleton.mp h']
    exact mem_rel_of_linked P j h.1.symm (h.2 j).symm

/-- Restricting the coordinates of two distinct common pairs lowers the local degree of `i_j`. -/
lemma Hyp.restrict (H : Hyp cfg P lab) {a b a' b' : κ} (h1 : Common P a b)
    (h2 : Common P a' b') (hne : ({a, b} : Finset κ) ≠ {a', b'}) (j : Fin (2 ^ cfg.cval))
    {α xs : κ → ℤˣ} (hxs : xs ∈ supp (deriv (P.idx j) (toReal f)))
    (hagr : ∀ t ∈ ({a, b} ∪ {a', b'} : Finset κ), xs t = α t) :
    P.idx j ∈ relSet (fun x => f (glue ({a, b} ∪ {a', b'}) α x)) ∧
      localDeg (toReal (fun x => f (glue ({a, b} ∪ {a', b'}) α x))) (P.idx j) + 2 ≤ k + 1 := by
  set J0 : Finset κ := {a, b} ∪ {a', b'} with hJ0
  set D := deriv (P.idx j) (toReal f) with hD
  have hJ0R : J0 ⊆ rel D := Finset.union_subset (pair_subset_rel h1 j) (pair_subset_rel h2 j)
  have hiJ0 : P.idx j ∉ J0 := fun h => idx_notMem_rel P j (hJ0R h)
  have hderiv : deriv (P.idx j) (toReal (fun x => f (glue J0 α x))) =
      fun x => D (glue J0 α x) :=
    deriv_comp_glue hiJ0 (toReal f) α
  refine ⟨?_, ?_⟩
  · rw [mem_relSet, isRel_iff_exists_deriv, hderiv]
    refine ⟨xs, ?_⟩
    show D (glue J0 α xs) ≠ 0
    rw [glue_eq_self_of_agree hagr]
    exact mem_supp.mp hxs
  · obtain ⟨x₀, hx₀⟩ := supp_nonempty P j
    have hDk : DegLE D k := by
      have := H.hdeg.deriv (P.idx j)
      simpa using this
    have hσ : ∀ a b : κ, Common P a b → ∀ x, D x * chi {a, b} x = chi {a, b} x₀ * D x := by
      intro a b hab x
      by_cases hx : D x = 0
      · rw [hx, zero_mul, mul_zero]
      · rw [chi_pair_const hab.1 ((linked_A_iff P j).mp (hab.2 j)) (mem_supp.mpr hx) hx₀,
          mul_comm]
    have hsq : ∀ a b : κ, (chi {a, b} x₀) ^ 2 = 1 := fun a b => by rw [sq, chi_mul_self]
    have hdeg2 := degLE_comp_glue_two hDk (Finset.card_pair h1.1) (Finset.card_pair h2.1) hne
      (hσ a b h1) (hσ a' b' h2) (hsq a b) (hsq a' b') α
    have hk := H.two_le_k
    have hloc : localDeg (toReal (fun x => f (glue J0 α x))) (P.idx j) ≤ k - 1 := by
      refine localDeg_le fun S hiS hS => ?_
      have h' : fourier (fun x => D (glue J0 α x)) (S.erase (P.idx j)) ≠ 0 := by
        rw [← hderiv, fourier_deriv_erase _ _ hiS]
        exact hS
      by_contra hlt
      exact h' (hdeg2 _ (by rw [Finset.card_erase_of_mem hiS]; omega))
    omega

/-- Two distinct common pairs force `|J₀| = 4` and equality in (12) for every restriction. -/
lemma Hyp.two_pairs (H : Hyp cfg P lab) {a b a' b' : κ} (h1 : Common P a b)
    (h2 : Common P a' b') (hne : ({a, b} : Finset κ) ≠ {a', b'}) :
    ({a, b} ∪ {a', b'} : Finset κ).card = 4 ∧
      ∀ α, spot (k + 1) (toReal (fun x => f (glue ({a, b} ∪ {a', b'}) α x))) + 4 =
        R (k + 1) := by
  set J0 : Finset κ := {a, b} ∪ {a', b'} with hJ0
  have hall : ∀ α, spot (k + 1) (toReal (fun x => f (glue J0 α x))) + 4 ≤ R (k + 1) := by
    intro α
    obtain ⟨j, hj⟩ := P.cover α
    set S := supp (deriv (P.idx j) (toReal f)) with hSdef
    have hαS : α ∈ hull S := by
      rw [← P.eq_hull j]
      exact hj
    have hneg : ∀ x ∈ S, (fun t => -x t) ∈ S := fun x hx =>
      neg_mem_supp_deriv H.hdeg H.hcard (P.idx j) hx
    have hl1 : Linked S a b := (linked_A_iff P j).mp (h1.2 j)
    have hl2 : Linked S a' b' := (linked_A_iff P j).mp (h2.2 j)
    have hag : ∃ xs ∈ S, ∀ t ∈ J0, xs t = α t := by
      by_cases hl : Linked S a a'
      · obtain ⟨xs, hxs, hxa⟩ := exists_agree_one (supp_nonempty P j) hneg a (α a)
        refine ⟨xs, hxs, fun t ht => ?_⟩
        have hat : Linked S a t := by
          rcases Finset.mem_union.mp ht with h | h
          · rcases Finset.mem_insert.mp h with rfl | h
            · exact linked_refl S _
            · rw [Finset.mem_singleton.mp h]
              exact hl1
          · rcases Finset.mem_insert.mp h with rfl | h
            · exact hl
            · rw [Finset.mem_singleton.mp h]
              exact hl.trans hl2
        exact agree_of_eq (mem_hull.mp hαS a t hat xs hxs).symm hxa
      · obtain ⟨xs, hxs, hxa, hxa'⟩ := exists_agree_of_not_linked hneg hl (α a) (α a')
        refine ⟨xs, hxs, fun t ht => ?_⟩
        rcases Finset.mem_union.mp ht with h | h
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact hxa
          · rw [Finset.mem_singleton.mp h]
            exact agree_of_eq (mem_hull.mp hαS a b hl1 xs hxs).symm hxa
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact hxa'
          · rw [Finset.mem_singleton.mp h]
            exact agree_of_eq (mem_hull.mp hαS a' b' hl2 xs hxs).symm hxa'
    obtain ⟨xs, hxs, hagr⟩ := hag
    obtain ⟨hrel, hloc⟩ := H.restrict h1 h2 hne j hxs hagr
    have h := lemma3_bound _ (degLE_comp_glue H.hdeg J0 α) hrel (t := 2) (by norm_num) hloc
    norm_num at h
    exact h
  have hcard : J0.card ≤ 4 := (Finset.card_union_le _ _).trans
    (by rw [Finset.card_pair h1.1, Finset.card_pair h2.1])
  obtain ⟨hle, heq⟩ := av_bound H.hdeg H.hcard J0 4 hall
  exact ⟨le_antisymm hcard hle, heq hcard⟩

/-- **Uniqueness of the common pair**: two common pairs coincide. -/
theorem Hyp.common_unique (H : Hyp cfg P lab) {a b a' b' : κ} (h1 : Common P a b)
    (h2 : Common P a' b') : ({a, b} : Finset κ) = {a', b'} := by
  by_contra hne
  obtain ⟨h4, hspot⟩ := H.two_pairs h1 h2 hne
  set J0 : Finset κ := {a, b} ∪ {a', b'} with hJ0
  have hdisj : Disjoint ({a, b} : Finset κ) {a', b'} := by
    rw [← Finset.card_union_eq_card_add_card, ← hJ0, h4, Finset.card_pair h1.1,
      Finset.card_pair h2.1]
  have haa' : a ≠ a' := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a _)
    (by rw [h]; exact Finset.mem_insert_self a' _)
  have hnl : ∀ j, ¬ Linked (P.A j) a a' := by
    intro j hl
    have hc : Common P a a' := H.hL.common_of_U (CI_subset_U P ((mem_CI P).mpr ⟨b, h1⟩))
      (CI_subset_U P ((mem_CI P).mpr ⟨b', h2⟩)) haa' hl
    have hne' : ({a, b} : Finset κ) ≠ {a, a'} := by
      intro h
      have hb : b ∈ ({a, a'} : Finset κ) := by
        rw [← h]
        simp
      rcases Finset.mem_insert.mp hb with h' | h'
      · exact h1.1 h'.symm
      · have hba' : b = a' := Finset.mem_singleton.mp h'
        exact Finset.disjoint_left.mp hdisj (show b ∈ ({a, b} : Finset κ) by simp)
          (show b ∈ ({a', b'} : Finset κ) by rw [hba']; simp)
    have h3 := (H.two_pairs h1 hc hne').1
    have h5 : ({a, b} ∪ {a, a'} : Finset κ).card ≤ 3 := by
      have : ({a, b} ∪ {a, a'} : Finset κ) = {a, b, a'} := by
        ext q
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [this]
      exact Finset.card_le_three
    omega
  let j₀ : Fin (2 ^ cfg.cval) := ⟨0, by positivity⟩
  set D := deriv (P.idx j₀) (toReal f) with hD
  obtain ⟨x₀, hx₀⟩ := supp_nonempty P j₀
  have hl₁ : Linked (supp D) a b := (linked_A_iff P j₀).mp (h1.2 j₀)
  have hl₂ : Linked (supp D) a' b' := (linked_A_iff P j₀).mp (h2.2 j₀)
  have hnl₀ : ¬ Linked (supp D) a a' := fun h => hnl j₀ ((linked_A_iff P j₀).mpr h)
  set M₀ := univ.filter fun α : κ → ℤˣ =>
    α a * α b = x₀ a * x₀ b ∧ α a' * α b' = x₀ a' * x₀ b' with hM₀
  have hM₀card : (M₀.card : ℝ) * 4 = 2 ^ Fintype.card κ :=
    card_filter_two_pairs h1.1 h2.1 hne _ _
  have hJa : a ∈ J0 := by simp [hJ0]
  have hJb : b ∈ J0 := by simp [hJ0]
  have hJa' : a' ∈ J0 := by simp [hJ0]
  have hJb' : b' ∈ J0 := by simp [hJ0]
  have hglue0 : ∀ α ∉ M₀, ∀ x, D (glue J0 α x) = 0 := by
    intro α hα x
    by_contra hx
    have hxs := mem_supp.mpr hx
    apply hα
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have := hl₁ _ hxs x₀ hx₀
      simpa only [glue, hJa, hJb, ite_true] using this
    · have := hl₂ _ hxs x₀ hx₀
      simpa only [glue, hJa', hJb', ite_true] using this
  set E : (κ → ℤˣ) → ℝ := fun α => ∑ x, D (glue J0 α x) ^ 2 with hE
  have hEsum : ∑ α ∈ M₀, E α = 2 ^ Fintype.card κ * ∑ z, D z ^ 2 := by
    rw [← sum_sum_glue (fun z => D z ^ 2) J0]
    refine Finset.sum_subset (Finset.subset_univ M₀) fun α _ hα => ?_
    exact Finset.sum_eq_zero fun x _ => by rw [hglue0 α hα x]; ring
  obtain ⟨α, hαM, hαmin⟩ := Finset.exists_min_image M₀ E ⟨x₀, by simp [hM₀]⟩
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hmin : (M₀.card : ℝ) * E α ≤ 2 ^ Fintype.card κ * ∑ z, D z ^ 2 := by
    rw [← hEsum]
    calc (M₀.card : ℝ) * E α = ∑ _β ∈ M₀, E α := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ β ∈ M₀, E β := Finset.sum_le_sum fun β hβ => hαmin β hβ
  have hEα : E α ≤ 4 * ∑ z, D z ^ 2 := by
    have h5 : (2 : ℝ) ^ Fintype.card κ * E α ≤ 2 ^ Fintype.card κ * (4 * ∑ z, D z ^ 2) := by
      calc (2 : ℝ) ^ Fintype.card κ * E α = 4 * (M₀.card * E α) := by
            rw [← hM₀card]
            ring
        _ ≤ 4 * (2 ^ Fintype.card κ * ∑ z, D z ^ 2) := by linarith
        _ = 2 ^ Fintype.card κ * (4 * ∑ z, D z ^ 2) := by ring
    exact le_of_mul_le_mul_left h5 hpos
  have hαM' := (Finset.mem_filter.mp hαM).2
  obtain ⟨xs, hxs, hxa, hxa'⟩ := exists_agree_of_not_linked
    (fun x hx => neg_mem_supp_deriv H.hdeg H.hcard (P.idx j₀) hx) hnl₀ (α a) (α a')
  have hagr : ∀ t ∈ J0, xs t = α t := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact hxa
      · rw [Finset.mem_singleton.mp h]
        exact agree_of_eq ((hl₁ xs hxs x₀ hx₀).trans hαM'.1.symm) hxa
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact hxa'
      · rw [Finset.mem_singleton.mp h]
        exact agree_of_eq ((hl₂ xs hxs x₀ hx₀).trans hαM'.2.symm) hxa'
  obtain ⟨hrelα, hloc⟩ := H.restrict h1 h2 hne j₀ hxs hagr
  have heq : spot (k + 1) (toReal (fun x => f (glue J0 α x))) + 2 ^ 2 = R (k + 1) := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
    exact hspot α
  obtain ⟨-, κ', _, _, F, i', hF, hi', hinflF, hrelF⟩ :=
    lemma3_eq _ (degLE_comp_glue H.hdeg J0 α) hrelα (t := 2) (by norm_num) hloc heq
  have hJ0R : J0 ⊆ rel D := Finset.union_subset (pair_subset_rel h1 j₀) (pair_subset_rel h2 j₀)
  have hiJ0 : P.idx j₀ ∉ J0 := fun h => idx_notMem_rel P j₀ (hJ0R h)
  have hderiv : deriv (P.idx j₀) (toReal (fun x => f (glue J0 α x))) =
      fun x => D (glue J0 α x) :=
    deriv_comp_glue hiJ0 (toReal f) α
  have hinflα : infl (fun x => f (glue J0 α x)) (P.idx j₀) = E α / 2 ^ Fintype.card κ := by
    rw [infl_eq_sum, hderiv]
  have hinfl0 : infl f (P.idx j₀) = (∑ z, D z ^ 2) / 2 ^ Fintype.card κ := infl_eq_sum f _
  have hinflF' : infl F i' ≤ infl cfg.f cfg.i := by
    rw [← H.hinfl j₀, hinfl0]
    have h5 : infl F i' * 4 = E α / 2 ^ Fintype.card κ := by
      rw [← hinflα, ← hinflF]
      norm_num
    have h6 : E α / 2 ^ Fintype.card κ ≤ 4 * ((∑ z, D z ^ 2) / 2 ^ Fintype.card κ) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hEα hpos.le
    linarith
  have hmin' := cfg.min_relDeriv F i' hF.1 hF.2 hi' hinflF'
  have hrelα' : (rel (deriv (P.idx j₀) (toReal (fun x => f (glue J0 α x))))).card + 4 ≤
      (rel D).card := by
    rw [hderiv]
    have h5 := Finset.card_le_card (rel_comp_glue D J0 α)
    rw [Finset.card_sdiff_of_subset hJ0R, h4] at h5
    have h6 := Finset.card_le_card hJ0R
    rw [h4] at h6
    omega
  have h7 : (rel D).card = (rel (deriv cfg.i (toReal cfg.f))).card := H.hrel j₀
  omega

lemma Hyp.card_CI_le (H : Hyp cfg P lab) : (CI P).card ≤ 2 := by
  by_cases h : (CI P).Nonempty
  · obtain ⟨a, ha⟩ := h
    obtain ⟨b, hab⟩ := (mem_CI P).mp ha
    have hsub : CI P ⊆ {a, b} := by
      intro q hq
      obtain ⟨q', hq'⟩ := (mem_CI P).mp hq
      rw [← H.common_unique hq' hab]
      simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

lemma Hyp.hc (H : Hyp cfg P lab) : cfg.cval + 3 ≤ k + 1 := by
  have h1 := (Config.params cfg H.setting).1
  have h2 := cfg.cval_add_sval
  omega

/-- The hitting set `CI ∪ (U ∩ X_j)` gives `g ≤ 2 + |(U ∩ X_j) \ CI|`. -/
theorem Hyp.gval_le_UX (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) :
    gval (k + 1) ≤ 2 + ((P.U ∩ X P j) \ CI P).card := by
  obtain ⟨x₀, hx₀⟩ := supp_nonempty P j
  have hx₀' := mem_supp.mp hx₀
  have hx₀A := mem_A_of_ne P j hx₀'
  have hP0 := par_ne_zero_of_deriv P hx₀'
  have hmeet := H.hL.meets H.hdeg H.hc j (Y := X P j) subset_rfl
    (fun u hu t hl => mem_X_of_linked P hu hl) (P.idx j) hx₀A (α := P.par j x₀) (β := 0)
    (fun x hx hag => by
      have hPx : P.par j x = P.par j x₀ :=
        par_eq_of_agree P fun r hr => hag r (rel_par_subset_X P j hr)
      rw [toReal_eq_par_mul_chi P hx (by rw [hPx]; exact hP0), hPx]
      ring)
  have h1 := gval_le_card H.hdeg H.hcard hmeet
  have h2 := card_CI_union_le (P := P) (X P j)
  have h3 := H.card_CI_le
  omega

/-- **Refinement.** If `|(U ∩ X_j) \ CI| + 2 ≤ g`, then for every `u ∈ (U ∩ X_j) \ CI`,
`P_j(x) P_j(x^{(rep u)}) = 0`: otherwise fixing the coordinates of `X_j` outside the block of
`u` writes `f` as a combination of two characters, giving a smaller hitting set. -/
theorem Hyp.refine (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval))
    (hG : ((P.U ∩ X P j) \ CI P).card + 2 ≤ gval (k + 1))
    {u : κ} (hu : u ∈ (P.U ∩ X P j) \ CI P) (x : κ → ℤˣ) :
    P.par j x * P.par j (flip (rep (P.A j) u) x) = 0 := by
  by_contra hne
  set r := rep (P.A j) u with hr
  set Y := X P j \ blockOf (P.A j) u with hY
  set xz := lift (P.A j) x with hxz
  have hxzA : xz ∈ P.A j := lift_mem (P.flat j) x
  have hv0 : P.par j x ≠ 0 := left_ne_zero_of_mul hne
  have hv1 : P.par j (flip r x) ≠ 0 := right_ne_zero_of_mul hne
  have huX : u ∈ X P j := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2
  have hrrel : r ∈ rel (P.par j) := (mem_X P).mp huX
  have hrr : rep (P.A j) r = r := rep_of_mem_rel_par P hrrel
  have hri : r ≠ P.idx j := by
    intro h
    rw [h] at hrrel
    exact idx_notMem_rel P j (mem_rel_of_mem_rel_param (P.idx_notMem_eqIdx j) hrrel)
  have hrW : r ∉ Wset P j := by
    simp [Wset, hri, hrr]
  have hagree : ∀ y ∈ P.A j, (∀ q ∈ Y, y q = xz q) →
      ∀ q ∈ rel (P.par j), q ≠ r → y q = x q := by
    intro y hy hag q hq hqr
    have hqY : q ∈ Y := by
      refine Finset.mem_sdiff.mpr ⟨rel_par_subset_X P j hq, fun hqB => hqr ?_⟩
      have h1 : rep (P.A j) q = rep (P.A j) u := rep_eq_rep_iff.mpr (mem_blockOf.mp hqB).symm
      rw [rep_of_mem_rel_par P hq] at h1
      exact h1
    rw [hag q hqY, hxz, lift_apply_of_mem_reps _ _ (rel_par_subset_reps P j hq)]
  have hs : sgn (x r) * sgn (x r) = 1 := sgn_mul_self _
  have hF : ∀ y ∈ P.A j, (∀ q ∈ Y, y q = xz q) →
      toReal f y = (P.par j x + P.par j (flip r x)) / 2 * chi (Wset P j) y +
        sgn (x r) * (P.par j x - P.par j (flip r x)) / 2 * chi (insert r (Wset P j)) y := by
    intro y hy hag
    have hPy : P.par j y = if y r = x r then P.par j x else P.par j (flip r x) := by
      split_ifs with hyr
      · exact par_eq_of_agree P fun q hq => by
          by_cases hqr : q = r
          · rw [hqr]
            exact hyr
          · exact hagree y hy hag q hq hqr
      · exact par_eq_of_agree P fun q hq => by
          by_cases hqr : q = r
          · rw [hqr]
            simp only [flip, Function.update_self]
            exact Int.units_ne_iff_eq_neg.mp hyr
          · rw [hagree y hy hag q hq hqr]
            simp [flip, Function.update_of_ne hqr]
    have hPy0 : P.par j y ≠ 0 := by
      rw [hPy]
      split_ifs <;> assumption
    rw [toReal_eq_par_mul_chi P hy hPy0]
    have hchi : chi (insert r (Wset P j)) y = sgn (y r) * chi (Wset P j) y := by
      unfold chi
      rw [Finset.prod_insert hrW]
    rw [hchi, hPy]
    split_ifs with hyr
    · rw [hyr]
      linear_combination
        (-(P.par j x - P.par j (flip r x)) / 2 * chi (Wset P j) y) * hs
    · have h1 : sgn (y r) = -sgn (x r) := by
        rw [Int.units_ne_iff_eq_neg.mp hyr, sgn_neg]
      rw [h1]
      linear_combination ((P.par j x - P.par j (flip r x)) / 2 * chi (Wset P j) y) * hs
  have hYX : Y ⊆ X P j := Finset.sdiff_subset
  have hYsat : ∀ q ∈ Y, ∀ t, Linked (P.A j) q t → t ∈ Y := by
    intro q hq t hl
    obtain ⟨hqX, hqB⟩ := Finset.mem_sdiff.mp hq
    refine Finset.mem_sdiff.mpr ⟨mem_X_of_linked P hqX hl, fun htB => hqB ?_⟩
    exact mem_blockOf.mpr ((mem_blockOf.mp htB).trans hl.symm)
  have hmeet := H.hL.meets H.hdeg H.hc j hYX hYsat r hxzA hF
  have h1 := gval_le_card H.hdeg H.hcard hmeet
  have h2 := card_CI_union_le (P := P) Y
  have h3 := H.card_CI_le
  have h4 : ((P.U ∩ Y) \ CI P).card + 1 ≤ ((P.U ∩ X P j) \ CI P).card := by
    have hsub : (P.U ∩ Y) \ CI P ⊆ ((P.U ∩ X P j) \ CI P).erase u := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqU, hqY⟩ := Finset.mem_inter.mp hq1
      obtain ⟨hqX, hqB⟩ := Finset.mem_sdiff.mp hqY
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hqU, hqX⟩, hq2⟩⟩
      rintro rfl
      exact hqB (mem_blockOf_self _ _)
    have h5 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu] at h5
    have hpos : 0 < ((P.U ∩ X P j) \ CI P).card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  omega

lemma isTernary_par (j : Fin (2 ^ cfg.cval)) : IsTernary (P.par j) := by
  intro x
  have hu := uFlat_sq (P.flat j) (lift (P.A j) x)
  rw [if_pos (lift_mem (P.flat j) x)] at hu
  show deriv (P.idx j) (toReal f) (lift (P.A j) x) * uFlat (P.A j) (lift (P.A j) x) = 0 ∨
    deriv (P.idx j) (toReal f) (lift (P.A j) x) * uFlat (P.A j) (lift (P.A j) x) = 1 ∨
    deriv (P.idx j) (toReal f) (lift (P.A j) x) * uFlat (P.A j) (lift (P.A j) x) = -1
  rcases eq_one_or_eq_neg_one_of_sq_eq_one hu with h | h <;>
    rcases deriv_toReal_cases f (P.idx j) (lift (P.A j) x) with h' | h' | h' <;>
    simp [h, h']

lemma Hyp.degLE_par (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) :
    DegLE (P.par j) cfg.sval := by
  have hD : DegLE (deriv (P.idx j) (toReal f)) (eqCount (P.A j) + cfg.sval) := by
    rw [P.eqCount_eq j, cfg.cval_add_sval]
    have := H.hdeg.deriv (P.idx j)
    simpa using this
  exact (degLE_iff_param (P.flat j) (fun y hy => deriv_eq_zero_of_notMem P j hy) _).mp hD

/-- `r = 2^s 𝔼 P_j²`. -/
lemma Hyp.rval_mul (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) :
    cfg.rval * 2 ^ Fintype.card κ = 2 ^ cfg.sval * ∑ x, P.par j x ^ 2 := by
  have h1 : infl f (P.idx j) =
      (∑ x, deriv (P.idx j) (toReal f) x ^ 2) / 2 ^ Fintype.card κ := infl_eq_sum f _
  have h2 : ∑ x, deriv (P.idx j) (toReal f) x ^ 2 =
      (1 / 2) ^ cfg.cval * ∑ x, P.par j x ^ 2 := by
    have := sum_sq_eq_of_flat' (P.flat j) (fun y hy => deriv_eq_zero_of_notMem P j hy)
    rw [P.eqCount_eq j] at this
    exact this
  have hk : (2 : ℝ) ^ k = 2 ^ cfg.cval * 2 ^ cfg.sval := by
    rw [← pow_add, cfg.cval_add_sval]
  have hc : (2 : ℝ) ^ cfg.cval * (1 / 2) ^ cfg.cval = 1 := by
    rw [← mul_pow]
    norm_num
  show 2 ^ k * infl cfg.f cfg.i * 2 ^ Fintype.card κ = _
  rw [← H.hinfl j, h1, mul_assoc, div_mul_cancel₀ _ two_pow_card_ne_zero, h2, hk]
  linear_combination (2 ^ cfg.sval * ∑ x, P.par j x ^ 2) * hc

/-- **The energy bound**: `R(P_j) + (r - 1)|J₀| ≤ 2 s r` for a set `J₀` of variables of `P_j`
along which `P_j` vanishes on one of every two neighbours. -/
theorem Hyp.energy (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) {J₀ : Finset κ}
    (hJ₀ : J₀ ⊆ rel (P.par j)) (h0 : ∀ p ∈ J₀, ∀ x, P.par j x * P.par j (flip p x) = 0) :
    ((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * J₀.card ≤ 2 * cfg.sval * cfg.rval := by
  have hJ : ∀ q ∈ rel (P.par j), ∃ T, q ∈ T ∧ fourier (P.par j) T ≠ 0 := fun q hq =>
    mem_rel_iff_occurs.mp hq
  have h := energy_bound (isTernary_par j) (H.degLE_par j) hJ₀ hJ h0
  have hE : (2 : ℝ) ^ cfg.sval * ∑ x, P.par j x ^ 2 = cfg.rval * 2 ^ Fintype.card κ :=
    (H.rval_mul j).symm
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have e1 : (J₀.card : ℝ) * 2 ^ cfg.sval * ∑ x, P.par j x ^ 2 =
      J₀.card * (cfg.rval * 2 ^ Fintype.card κ) := by
    rw [mul_assoc, hE]
  have e2 : (2 : ℝ) ^ (cfg.sval + 1) * cfg.sval * ∑ x, P.par j x ^ 2 =
      2 * cfg.sval * (cfg.rval * 2 ^ Fintype.card κ) := by
    rw [← hE]
    ring
  rw [e1, e2] at h
  have h' : (((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * J₀.card) * 2 ^ Fintype.card κ ≤
      (2 * cfg.sval * cfg.rval) * 2 ^ Fintype.card κ := by
    have e3 : (((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * J₀.card) * 2 ^ Fintype.card κ =
        (((rel (P.par j)).card : ℝ) - J₀.card) * 2 ^ Fintype.card κ +
          J₀.card * (cfg.rval * 2 ^ Fintype.card κ) := by ring
    have e4 : (2 * cfg.sval * cfg.rval : ℝ) * 2 ^ Fintype.card κ =
        2 * cfg.sval * (cfg.rval * 2 ^ Fintype.card κ) := by ring
    rw [e3, e4]
    exact h
  exact le_of_mul_le_mul_right h' hpos

lemma Labelled.injOn_rep (HL : Labelled P lab) (j : Fin (2 ^ cfg.cval)) :
    Set.InjOn (rep (P.A j)) ((P.U ∩ X P j) \ CI P : Finset κ) := by
  intro u hu u' hu' h
  by_contra hne
  simp only [Finset.coe_sdiff, Finset.coe_inter, Set.mem_sdiff, Set.mem_inter_iff,
    Finset.mem_coe] at hu hu'
  exact hu.2 ((mem_CI P).mpr ⟨u', HL.common_of_U hu.1.1 hu'.1.1 hne (rep_eq_rep_iff.mp h)⟩)

end Main

end L8

/-- **Lemma 8**, with the bounds on `R(P_j)` it gives. -/
theorem lemma8 {k : ℕ} (cfg : Config k) (hS : Setting k) {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℤˣ) → ℤˣ} (P : Partition f cfg.cval (2 ^ cfg.cval)) {L : Type*} (lab : κ → L)
    (hfdeg : DegLE (toReal f) (k + 1)) (hfcard : (relSet f).card = R (k + 1))
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card)
    (hlab1 : ∀ j α β, α ≠ β → Linked (supp (deriv (P.idx j) (toReal f))) α β → lab α = lab β)
    (hlab2 : ∀ j, ∀ α ∈ rel (deriv (P.idx j) (toReal f)), ∀ β ∈ rel (deriv (P.idx j) (toReal f)),
      lab α = lab β → Linked (supp (deriv (P.idx j) (toReal f))) α β)
    (hconst : ∀ y S, fourier (P.bind y) S ≠ 0 → ∃ σ : ℝ, (∀ x, P.bind y x ≠ 0 → chi S x = σ) ∧
      (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ))
    (j : Fin (2 ^ cfg.cval)) :
    gval (k + 1) ≤ 2 + P.G j ∧
      (P.G j + 2 ≤ gval (k + 1) →
        ((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * ((gval (k + 1) : ℝ) - 2) ≤
          2 * cfg.sval * cfg.rval) ∧
      ((rel (P.par j)).card : ℝ) ≤ 2 * cfg.sval * cfg.rval := by
  have H : L8.Hyp cfg P lab := ⟨hS, hfdeg, hfcard, hinfl, hrel, ⟨hlab1, hlab2, hconst⟩⟩
  have hg := H.gval_le_UX j
  have hUX := H.hL.card_UX_le j
  have hr := (Config.params cfg hS).2.1
  refine ⟨by omega, fun hG => ?_, ?_⟩
  · set J₀ := ((P.U ∩ L8.X P j) \ L8.CI P).image (rep (P.A j)) with hJ₀def
    have hJ₀card : J₀.card = ((P.U ∩ L8.X P j) \ L8.CI P).card :=
      Finset.card_image_of_injOn (H.hL.injOn_rep j)
    have hJ₀ : J₀ ⊆ rel (P.par j) := by
      intro q hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      exact (L8.mem_X P).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2
    have h0 : ∀ p ∈ J₀, ∀ x, P.par j x * P.par j (flip p x) = 0 := by
      intro p hp x
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact H.refine j (by omega) hu x
    have hE := H.energy j hJ₀ h0
    have hgJ : (gval (k + 1) : ℝ) - 2 ≤ J₀.card := by
      have h1 : gval (k + 1) ≤ 2 + J₀.card := by
        rw [hJ₀card]
        exact hg
      have h2 : (gval (k + 1) : ℝ) ≤ 2 + J₀.card := by exact_mod_cast h1
      linarith
    have hr1 : (0 : ℝ) ≤ cfg.rval - 1 := by linarith
    have h3 := mul_le_mul_of_nonneg_left hgJ hr1
    linarith
  · have hE := H.energy j (J₀ := ∅) (Finset.empty_subset _) (by simp)
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hE
    exact hE

end MaximalRelevantVariables
end MRV_File_Lemma8

-- === FILE: Section6.lean ===
section MRV_File_Section6


/-!
# Section 6: counting

All the geometric content of Sections 4–6 is packaged here into the two arithmetic inputs of
`NumericCore`: the case `c = 0` and the case `c > 0`.

The proof develops, as local lemmas:

* Lemma 6 for every optimal pair: the indicator of `{D_i f ≠ 0}` has the same coefficients as
  `P(B | A) 1_A` along a set `B` given by equations outside which `D_y f` vanishes, and each
  remaining relevant variable contributes at least `5/4` in expectation to `2^d w`;
* the doubling construction (7) applied to the derivative of an optimal pair, which keeps the
  flat `A` up to the substituted equation;
* the case `c = 0`;
* the counts of Section 6 for a partition into flats of copies of `D_i f`: the rows and columns
  of the spectrum (`d_y`, `t_y`, `Inf_y`), the weight after fixing `i_j` and `R(D_{i_j} f)`, and
  the weight after fixing `Z ∪ D ∪ {i_1, …, i_m}`;
* an optimal configuration whose equations use the fewest indices, for which every derivative of
  the partition has at most `h` relevant variables outside the indices of its equations.
-/



namespace MaximalRelevantVariables

open Finset

namespace Sec6

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Characters on flats -/

/-- `χ_S` is constant on `X`. -/
def ConstOn (S : Finset ι) (X : Finset (ι → ℤˣ)) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, chi S x = chi S x'

lemma ConstOn.mono {S : Finset ι} {X Y : Finset (ι → ℤˣ)} (h : ConstOn S X) (hYX : Y ⊆ X) :
    ConstOn S Y := fun x hx x' hx' => h x (hYX hx) x' (hYX hx')

lemma ConstOn.symmDiff {S T : Finset ι} {X : Finset (ι → ℤˣ)} (hS : ConstOn S X)
    (hT : ConstOn T X) : ConstOn (symmDiff S T) X := fun x hx x' hx' => by
  rw [← chi_mul, ← chi_mul, hS x hx x' hx', hT x hx x' hx']

lemma chi_pair {a b : ι} (hab : a ≠ b) (x : ι → ℤˣ) : chi {a, b} x = sgn (x a * x b) := by
  rw [chi, prod_pair hab, sgn_mul]

lemma constOn_pair_iff {a b : ι} (hab : a ≠ b) {X : Finset (ι → ℤˣ)} :
    ConstOn {a, b} X ↔ Linked X a b := by
  simp only [ConstOn, Linked, chi_pair hab]
  constructor
  · intro h x hx x' hx'
    exact sgn_injective (h x hx x' hx')
  · intro h x hx x' hx'
    rw [h x hx x' hx']

lemma chi_congr {S : Finset ι} {x y : ι → ℤˣ} (h : ∀ j ∈ S, x j = y j) : chi S x = chi S y :=
  prod_congr rfl fun j hj => by rw [h j hj]

lemma blockOf_mem_blocks (A : Finset (ι → ℤˣ)) (a : ι) : blockOf A a ∈ blocks A :=
  mem_blocks.mpr ⟨a, by ext b; simp [mem_blockOf]⟩

/-- A flat on which `χ_S` is constant contains two distinct linked indices of `S`. -/
lemma exists_linked_of_constOn {B : Finset (ι → ℤˣ)} (hB : IsFlat B) {S : Finset ι}
    (hS : ConstOn S B) (hne : S.Nonempty) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Linked B a b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, hx⟩ := hB.1
  have hx' : flipSet (blockOf B a) x ∈ B := by
    have h := flipSet_mem_hull (blockOf_mem_blocks B a) (subset_hull B hx)
    rwa [hB.2] at h
  have hchi : chi S (flipSet (blockOf B a) x) = chi S (flip a x) := by
    refine chi_congr fun j hj => ?_
    by_cases hja : j = a
    · subst hja
      simp [flipSet, flip, mem_blockOf_self]
    · have hjP : j ∉ blockOf B a := fun h => hcon a ha j hj (Ne.symm hja) (mem_blockOf.mp h)
      simp [flipSet, hjP, flip, Function.update_of_ne hja]
  have h1 := hS x hx _ hx'
  rw [hchi, chi_flip_of_mem ha] at h1
  exact chi_ne_zero S x (by linarith)

/-- Pointwise product of sign vectors. -/
def mulPt (v x : ι → ℤˣ) : ι → ℤˣ := fun j => v j * x j

/-- A character which is not constant on a flat sums to zero over it. -/
lemma sum_chi_eq_zero_of_not_constOn {B : Finset (ι → ℤˣ)} (hB : IsFlat B) {S : Finset ι}
    (hS : ¬ ConstOn S B) : ∑ x ∈ B, chi S x = 0 := by
  simp only [ConstOn, not_forall] at hS
  obtain ⟨x, hx, x', hx', hne⟩ := hS
  set v : ι → ℤˣ := fun j => x j * x' j with hv
  have hmem : ∀ z ∈ B, mulPt v z ∈ B := by
    intro z hz
    have h : mulPt v z ∈ hull B := by
      refine mem_hull.mpr fun a b hab w hw => ?_
      have h1 := hab x hx w hw
      have h2 := hab x' hx' w hw
      have h3 := hab z hz w hw
      calc mulPt v z a * mulPt v z b = (x a * x b) * (x' a * x' b) * (z a * z b) := by
            simp only [mulPt, hv]; ac_rfl
        _ = (w a * w b) * (w a * w b) * (w a * w b) := by rw [h1, h2, h3]
        _ = w a * w b := by rw [Int.units_mul_self, one_mul]
    rwa [hB.2] at h
  have hinv : ∀ z, mulPt v (mulPt v z) = z := fun z => funext fun j => by
    simp only [mulPt, hv]
    calc x j * x' j * (x j * x' j * z j) = (x j * x j) * (x' j * x' j) * z j := by ac_rfl
      _ = z j := by rw [Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]
  have hxx : chi S x * chi S x' = -1 := by
    rcases chi_eq_one_or S x with h | h <;> rcases chi_eq_one_or S x' with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · rw [h, h']; norm_num
    · rw [h, h']; norm_num
    · exact absurd (h.trans h'.symm) hne
  have hchi : ∀ z, chi S (mulPt v z) = -chi S z := fun z => by
    have : chi S (mulPt v z) = chi S x * chi S x' * chi S z := by
      simp only [chi, mulPt, hv, sgn_mul, prod_mul_distrib]
    rw [this, hxx]
    ring
  have hsum : ∑ z ∈ B, chi S (mulPt v z) = ∑ z ∈ B, chi S z :=
    sum_nbij' (mulPt v) (mulPt v) hmem hmem (fun z _ => hinv z) (fun z _ => hinv z)
      (fun z _ => rfl)
  simp only [hchi, sum_neg_distrib] at hsum
  linarith

/-- With no equations, two distinct indices are never linked. -/
lemma not_linked_of_eqCount_eq_zero {S : Finset (ι → ℤˣ)} (h0 : eqCount S = 0) {a b : ι}
    (hab : a ≠ b) : ¬ Linked S a b := by
  intro hl
  have h2 : 2 ≤ (blockOf S a).card := by
    have hsub : ({a, b} : Finset ι) ⊆ blockOf S a := by
      intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact mem_blockOf_self S c
      · rw [mem_singleton.mp hc]
        exact mem_blockOf.mpr hl
    have := card_le_card hsub
    rwa [card_pair hab] at this
  have h1 := single_le_sum (f := fun B : Finset ι => B.card - 1) (fun _ _ => Nat.zero_le _)
    (blockOf_mem_blocks S a)
  rw [← eqCount_eq_sum, h0] at h1
  omega

lemma exists_side_of_not_linked {X : Finset (ι → ℤˣ)} {a b : ι} (h : ¬ Linked X a b)
    (ε : ℤˣ) : ∃ x ∈ X, x a * x b = ε := by
  by_contra hc
  push Not at hc
  apply h
  intro x hx x' hx'
  rw [Int.units_ne_iff_eq_neg.mp (hc x hx), Int.units_ne_iff_eq_neg.mp (hc x' hx')]

/-! ### Supports and sides -/

/-- The indicator of the support. -/
noncomputable def ind (φ : (ι → ℤˣ) → ℝ) : (ι → ℤˣ) → ℝ := fun x => if φ x = 0 then 0 else 1

lemma ind_dbl (a b : ι) (ε : ℤˣ) (V : Finset ι) (φ : (ι → ℤˣ) → ℝ) :
    ind (dbl a b ε V φ) = dbl a b ε V (ind φ) := by
  funext w
  by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [dbl_of_mul_eq _ h]
    simp only [ind, dbl_of_mul_eq _ h]
  · rw [dbl_of_mul_ne _ h]
    simp only [ind, dbl_of_mul_ne _ h]

lemma card_side_add (X : Finset (ι → ℤˣ)) (a b : ι) :
    (X.filter fun x => x a * x b = 1).card + (X.filter fun x => x a * x b = -1).card =
      X.card := by
  have h : (X.filter fun x => x a * x b = -1) = X.filter fun x => ¬ (x a * x b = 1) :=
    filter_congr fun x _ => Int.units_ne_iff_eq_neg.symm
  rw [h, card_filter_add_card_filter_not]

lemma sum_sgn_side (X : Finset (ι → ℤˣ)) (a b : ι) :
    ∑ x ∈ X, sgn (x a * x b) =
      ((X.filter fun x => x a * x b = 1).card : ℝ) -
        (X.filter fun x => x a * x b = -1).card := by
  rw [← sum_filter_add_sum_filter_not X (fun x => x a * x b = 1)]
  have h1 : ∑ x ∈ X.filter (fun x => x a * x b = 1), sgn (x a * x b) =
      (X.filter fun x => x a * x b = 1).card := by
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, sgn_one]]
    simp
  have h2 : ∑ x ∈ X.filter (fun x => ¬ x a * x b = 1), sgn (x a * x b) =
      -((X.filter fun x => x a * x b = -1).card : ℝ) := by
    have hf : X.filter (fun x => ¬ x a * x b = 1) = X.filter (fun x => x a * x b = -1) :=
      filter_congr fun x _ => Int.units_ne_iff_eq_neg
    rw [hf, sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, sgn_neg, sgn_one]]
    simp
  rw [h1, h2]
  ring

lemma fourier_ind_pair (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) :
    fourier (ind φ) {a, b} = ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      (((supp φ).filter fun x => x a * x b = 1).card -
        ((supp φ).filter fun x => x a * x b = -1).card : ℝ) := by
  rw [fourier, ← sum_sgn_side]
  congr 1
  rw [supp, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [chi_pair hab]
  simp only [ind]
  split_ifs <;> simp_all

/-- The support of a doubled function. -/
lemma card_supp_dbl (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) {V : Finset ι}
    (haV : a ∉ V) (hbV : b ∉ V) :
    ((supp (dbl a b ε V φ)).card : ℝ) =
      2 * 2 ^ V.card * ((supp φ).filter fun x => x a * x b = ε).card := by
  set G : (ι → ℤˣ) → ℝ := fun x => if x a * x b = ε ∧ φ x ≠ 0 then 1 else 0 with hG
  set H : ℤˣ → (ι → ℤˣ) → ℝ := fun s y => if s ≠ ε ∧ φ y ≠ 0 then 1 else 0 with hH
  have hsplit : ∀ w : ι ⊕ V → ℤˣ, (if dbl a b ε V φ w ≠ 0 then (1 : ℝ) else 0) =
      G (fun j => w (Sum.inl j)) + H (w (Sum.inl a) * w (Sum.inl b)) (otherPt a V w) := by
    intro w
    by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [dbl_of_mul_eq φ h]
      simp [hG, hH, h]
    · rw [dbl_of_mul_ne φ h]
      simp [hG, hH, h]
  have h1 : ((supp (dbl a b ε V φ)).card : ℝ) =
      ∑ w, (if dbl a b ε V φ w ≠ 0 then (1 : ℝ) else 0) := by
    rw [supp, natCast_card_filter]
  have h2 := sum_otherPt_eq hab haV hbV H
  have h3 : ∀ w : ι ⊕ V → ℤˣ, H (-(w (Sum.inl a) * w (Sum.inl b))) (fun j => w (Sum.inl j)) =
      G (fun j => w (Sum.inl j)) := by
    intro w
    have : -(w (Sum.inl a) * w (Sum.inl b)) ≠ ε ↔ w (Sum.inl a) * w (Sum.inl b) = ε := by
      rw [Int.units_ne_iff_eq_neg, neg_inj]
    simp only [hH, hG, this]
  have h4 : (((supp φ).filter fun x => x a * x b = ε).card : ℝ) = ∑ x, G x := by
    rw [hG, ← natCast_card_filter]
    congr 2
    ext x
    simp [supp, and_comm]
  rw [h1, sum_congr rfl fun w _ => hsplit w, sum_add_distrib, h2, sum_congr rfl fun w _ => h3 w,
    sum_comp_inl_eq, h4]
  ring

/-- The influence of an old index in a doubled function. -/
lemma infl_dbl (g : (ι → ℤˣ) → ℤˣ) {a b j : ι} (hab : a ≠ b) (ε : ℤˣ) {V : Finset ι}
    (haV : a ∉ V) (hbV : b ∉ V) (hja : j ≠ a) (hjb : j ≠ b) (hjV : j ∉ V) :
    infl (dbl a b ε V g) (Sum.inl j) =
      2 * ((supp (deriv j (toReal g))).filter fun x => x a * x b = ε).card /
        2 ^ Fintype.card ι := by
  unfold infl
  rw [toReal_dbl, deriv_dbl_inl _ ε V hja hjb hjV, card_supp_dbl _ hab ε haV hbV,
    Fintype.card_sum, Fintype.card_coe, pow_add]
  field_simp

/-! ### Relevance on the sides -/

lemma deriv_ne_zero_iff_flip (g : (ι → ℤˣ) → ℤˣ) (y : ι) (z : ι → ℤˣ) :
    deriv y (toReal g) z ≠ 0 ↔ g (flip y z) ≠ g z := by
  rw [deriv_toReal_ne_zero_iff]
  rcases Int.units_eq_one_or (z y) with h | h
  · have h1 : Function.update z y 1 = z := by rw [← h, Function.update_eq_self]
    have h2 : Function.update z y (-1) = flip y z := by rw [flip, h]
    rw [h1, h2]
    exact ne_comm
  · have h1 : Function.update z y (-1) = z := by rw [← h, Function.update_eq_self]
    have h2 : Function.update z y 1 = flip y z := by rw [flip, h, neg_neg]
    rw [h1, h2]

lemma mem_relSet_onSide_of_deriv (g : (ι → ℤˣ) → ℤˣ) {a b j : ι} (hab : a ≠ b) (hja : j ≠ a)
    (hjb : j ≠ b) {ε : ℤˣ} {x : ι → ℤˣ} (hx : deriv j (toReal g) x ≠ 0)
    (hxε : x a * x b = ε) : j ∈ relSet (onSide a b ε g) := by
  rw [mem_relSet, isRel_onSide_iff g hab ε hja hjb]
  exact ⟨x, hxε, (deriv_ne_zero_iff_flip g j x).mp hx⟩

/-- A variable whose derivative vanishes off a set on one side is relevant on that side only. -/
lemma mem_onlyOn_of_vanish (g : (ι → ℤˣ) → ℤˣ) {a b y : ι} (hab : a ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) (hy : y ∈ relSet g) {B : Finset (ι → ℤˣ)}
    (hyB : ∀ x, x ∉ B → deriv y (toReal g) x = 0) {ε : ℤˣ} (hBε : ∀ x ∈ B, x a * x b = ε) :
    y ∈ onlyOn g a b ε := by
  obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g y).mp (mem_relSet.mp hy)
  have hxB : x ∈ B := by
    by_contra h
    exact hx (hyB x h)
  simp only [onlyOn, mem_sdiff, mem_insert, mem_singleton, not_or]
  refine ⟨⟨mem_relSet_onSide_of_deriv g hab hya hyb hx (hBε x hxB), fun h => ?_⟩, hya, hyb⟩
  rw [mem_relSet, isRel_onSide_iff g hab (-ε) hya hyb] at h
  obtain ⟨z, hz, hzne⟩ := h
  have hzd := (deriv_ne_zero_iff_flip g y z).mpr hzne
  have hzB : z ∈ B := by
    by_contra h
    exact hzd (hyB z h)
  have := hBε z hzB
  rw [hz] at this
  exact units_ne_neg_self ε this.symm

/-! ### Relevant variables of real functions on the sides -/

lemma flip_at_self (i : ι) (x : ι → ℤˣ) : flip i x i = -x i := by
  simp [flip]

lemma flip_at_ne {i j : ι} (h : j ≠ i) (x : ι → ℤˣ) : flip i x j = x j := by
  simp [flip, Function.update_of_ne h]

lemma flip_comm (i j : ι) (x : ι → ℤˣ) : flip i (flip j x) = flip j (flip i x) := by
  funext l
  by_cases hi : l = i <;> by_cases hj : l = j
  · subst hi; subst hj; rfl
  · subst hi; simp [flip_at_self, flip_at_ne hj]
  · subst hj; simp [flip_at_self, flip_at_ne hi]
  · simp [flip_at_ne hi, flip_at_ne hj]

lemma update_flip_comm {a c : ι} (hca : c ≠ a) (x : ι → ℤˣ) (v : ℤˣ) :
    Function.update (flip c x) a v = flip c (Function.update x a v) := by
  funext l
  by_cases hl : l = a
  · subst hl
    rw [Function.update_self, flip_at_ne (Ne.symm hca), Function.update_self]
  · rw [Function.update_of_ne hl]
    by_cases hlc : l = c
    · subst hlc
      rw [flip_at_self, flip_at_self, Function.update_of_ne hca]
    · rw [flip_at_ne hlc, flip_at_ne hlc, Function.update_of_ne hl]

lemma update_flip_self (a : ι) (x : ι → ℤˣ) (v : ℤˣ) :
    Function.update (flip a x) a v = Function.update x a v := by
  rw [flip, Function.update_idem]

lemma mem_rel_of_flip {φ : (ι → ℤˣ) → ℝ} {c : ι} {x : ι → ℤˣ} (h : φ (flip c x) ≠ φ x) :
    c ∈ rel φ :=
  mem_rel.mpr ⟨x, h⟩

lemma notMem_rel_onSide_left (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) :
    a ∉ rel (onSide a b ε φ) := by
  intro h
  obtain ⟨x, hx⟩ := mem_rel.mp h
  apply hx
  simp only [onSide]
  rw [update_flip_self, flip_at_ne (Ne.symm hab)]

lemma mem_rel_of_mem_rel_onSide (φ : (ι → ℤˣ) → ℝ) {a b c : ι} (ε : ℤˣ) (hca : c ≠ a)
    (hcb : c ≠ b) (h : c ∈ rel (onSide a b ε φ)) : c ∈ rel φ := by
  obtain ⟨x, hx⟩ := mem_rel.mp h
  simp only [onSide] at hx
  rw [flip_at_ne (Ne.symm hcb), update_flip_comm hca] at hx
  exact mem_rel_of_flip hx

lemma mem_rel_onSide_of_flip (φ : (ι → ℤˣ) → ℝ) {a b c : ι} {ε : ℤˣ} (hca : c ≠ a)
    (hcb : c ≠ b) {y : ι → ℤˣ} (hy : y a * y b = ε) (h : φ (flip c y) ≠ φ y) :
    c ∈ rel (onSide a b ε φ) := by
  have hy' : flip c y a * flip c y b = ε := by
    rw [flip_at_ne (Ne.symm hca), flip_at_ne (Ne.symm hcb), hy]
  refine mem_rel_of_flip (x := y) ?_
  rw [onSide_of_mul_eq φ hy', onSide_of_mul_eq φ hy]
  exact h

lemma card_rel_onSide_le (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ) :
    (rel (onSide a b ε φ)).card ≤ (rel φ).card := by
  have hsub : rel (onSide a b ε φ) ⊆ (rel φ).image fun c => if c = a then b else c := by
    intro c hc
    rw [mem_image]
    by_cases hca : c = a
    · exact absurd (hca ▸ hc) (notMem_rel_onSide_left φ hab ε)
    by_cases hcb : c = b
    · rw [hcb] at hc ⊢
      obtain ⟨x, hx⟩ := mem_rel.mp hc
      simp only [onSide] at hx
      set z := Function.update x a (ε * x b) with hz
      have hpt : Function.update (flip b x) a (ε * flip b x b) = flip a (flip b z) := by
        funext l
        by_cases hla : l = a
        · rw [hla, Function.update_self, flip_at_self, flip_at_self, flip_at_ne hab, hz,
            Function.update_self, mul_neg]
        · rw [Function.update_of_ne hla, flip_at_ne hla]
          by_cases hlb : l = b
          · rw [hlb, flip_at_self, flip_at_self, hz, Function.update_of_ne (Ne.symm hab)]
          · rw [flip_at_ne hlb, flip_at_ne hlb, hz, Function.update_of_ne hla]
      rw [hpt] at hx
      by_cases hb : φ (flip b z) = φ z
      · refine ⟨a, mem_rel_of_flip (x := flip b z) ?_, by simp⟩
        rw [hb]
        exact hx
      · exact ⟨b, mem_rel_of_flip hb, by simp⟩
    · exact ⟨c, mem_rel_of_mem_rel_onSide φ ε hca hcb hc, by simp [hca]⟩
  exact (card_le_card hsub).trans card_image_le

lemma deriv_onSide (φ : (ι → ℤˣ) → ℝ) {a b i : ι} (hia : i ≠ a) (hib : i ≠ b) (ε : ℤˣ) :
    onSide a b ε (deriv i φ) = deriv i (onSide a b ε φ) := by
  funext x
  simp only [onSide, deriv]
  rw [Function.update_of_ne (Ne.symm hib), Function.update_of_ne (Ne.symm hib),
    Function.update_comm hia, Function.update_comm hia]

lemma rel_deriv_subset (φ : (ι → ℤˣ) → ℝ) (i : ι) : rel (deriv i φ) ⊆ rel φ := by
  intro c hc
  obtain ⟨x, hx⟩ := mem_rel.mp hc
  by_cases hci : c = i
  · subst hci
    apply absurd _ hx
    simp only [deriv]
    rw [update_flip_self, update_flip_self]
  · simp only [deriv] at hx
    rw [update_flip_comm hci, update_flip_comm hci] at hx
    by_contra hcon
    have h1 : φ (flip c (Function.update x i 1)) = φ (Function.update x i 1) := by
      by_contra h
      exact hcon (mem_rel_of_flip h)
    have h2 : φ (flip c (Function.update x i (-1))) = φ (Function.update x i (-1)) := by
      by_contra h
      exact hcon (mem_rel_of_flip h)
    rw [h1, h2] at hx
    exact hx rfl

lemma rel_onSide_deriv_subset (g : (ι → ℤˣ) → ℤˣ) {a b i : ι} (hia : i ≠ a) (hib : i ≠ b)
    (ε : ℤˣ) : rel (onSide a b ε (deriv i (toReal g))) ⊆ relSet (onSide a b ε g) := by
  rw [deriv_onSide _ hia hib]
  refine (rel_deriv_subset _ i).trans ?_
  have : onSide a b ε (toReal g) = toReal (onSide a b ε g) := rfl
  rw [this, rel_toReal]

/-! ### Relevant variables of doubled real functions -/

lemma side_otherPt {a b : ι} (hab : a ≠ b) {ε : ℤˣ} {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V)
    {w : ι ⊕ V → ℤˣ} (h : w (Sum.inl a) * w (Sum.inl b) ≠ ε) :
    otherPt a V w a * otherPt a V w b = ε := by
  rw [otherPt_mul_otherPt hab haV hbV, Int.units_ne_iff_eq_neg.mp h, neg_neg]

lemma flip_inl_comp {V : Finset ι} (w : ι ⊕ V → ℤˣ) (c : ι) :
    (fun j => flip (Sum.inl c) w (Sum.inl j)) = flip c (fun j => w (Sum.inl j)) :=
  inl_update_inl w c _

lemma flip_inr_comp {V : Finset ι} (w : ι ⊕ V → ℤˣ) (v : V) :
    (fun j => flip (Sum.inr v) w (Sum.inl j)) = fun j => w (Sum.inl j) :=
  inl_update_inr w v _

lemma mem_rel_onSide_of_inr (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) {v : V}
    (h : Sum.inr v ∈ rel (dbl a b ε V φ)) : (v : ι) ∈ rel (onSide a b ε φ) := by
  have hva : (v : ι) ≠ a := fun h => haV (h ▸ v.2)
  have hvb : (v : ι) ≠ b := fun h => hbV (h ▸ v.2)
  obtain ⟨w, hw⟩ := mem_rel.mp h
  rw [flip, dbl_update_inr] at hw
  by_cases he : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [if_pos he, dbl_of_mul_eq φ he] at hw
    exact absurd rfl hw
  · rw [if_neg he, dbl_of_mul_ne φ he] at hw
    have hz : Function.update (otherPt a V w) (v : ι) (-w (Sum.inr v)) =
        flip (v : ι) (otherPt a V w) := by
      rw [flip, otherPt_of_mem a w v.2]
    rw [hz] at hw
    exact mem_rel_onSide_of_flip φ hva hvb (side_otherPt hab haV hbV he) hw

lemma mem_rel_onSide_of_inl (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) {c : ι} (hca : c ≠ a) (hcb : c ≠ b)
    (h : Sum.inl c ∈ rel (dbl a b ε V φ)) : c ∈ rel (onSide a b ε φ) := by
  obtain ⟨w, hw⟩ := mem_rel.mp h
  by_cases hcV : c ∈ V
  · rw [flip, dbl_update_inl_of_mem φ ε haV hbV hcV] at hw
    by_cases he : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [if_pos he, dbl_of_mul_eq φ he] at hw
      exact mem_rel_onSide_of_flip φ hca hcb he hw
    · rw [if_neg he, dbl_of_mul_ne φ he] at hw
      exact absurd rfl hw
  · rw [flip, dbl_update_inl_of_notMem φ ε hca hcb hcV] at hw
    by_cases he : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [dbl_of_mul_eq _ he, dbl_of_mul_eq φ he] at hw
      exact mem_rel_onSide_of_flip φ hca hcb he hw
    · rw [dbl_of_mul_ne _ he, dbl_of_mul_ne φ he] at hw
      have hz : Function.update (otherPt a V w) c (-w (Sum.inl c)) = flip c (otherPt a V w) := by
        rw [flip, otherPt_of_notMem w hcV hca]
      rw [hz] at hw
      exact mem_rel_onSide_of_flip φ hca hcb (side_otherPt hab haV hbV he) hw

lemma dbl_eq_onSide_of_disjoint (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) (hV : Disjoint V (rel (onSide a b ε φ)))
    (w : ι ⊕ V → ℤˣ) : dbl a b ε V φ w = onSide a b ε φ (fun j => w (Sum.inl j)) := by
  by_cases he : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [dbl_of_mul_eq φ he, onSide_of_mul_eq φ he]
  · rw [dbl_of_mul_ne φ he, ← onSide_of_mul_eq φ (side_otherPt hab haV hbV he)]
    refine dependsOn_rel _ _ _ fun j hj => ?_
    have hjV : j ∉ V := fun h => disjoint_left.mp hV h hj
    have hja : j ≠ a := fun h => notMem_rel_onSide_left φ hab ε (h ▸ hj)
    exact otherPt_of_notMem w hjV hja

lemma rel_comp_inl_subset {V : Finset ι} (ψ : (ι → ℤˣ) → ℝ) :
    rel (fun w : ι ⊕ V → ℤˣ => ψ (fun j => w (Sum.inl j))) ⊆
      (rel ψ).map Function.Embedding.inl := by
  intro p hp
  obtain ⟨w, hw⟩ := mem_rel.mp hp
  rcases p with c | v
  · rw [flip_inl_comp] at hw
    exact mem_map.mpr ⟨c, mem_rel_of_flip hw, rfl⟩
  · rw [flip_inr_comp] at hw
    exact absurd rfl hw

lemma card_rel_dbl_le_of_disjoint (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) (hV : Disjoint V (rel (onSide a b ε φ))) :
    (rel (dbl a b ε V φ)).card ≤ (rel φ).card := by
  have : dbl a b ε V φ = fun w => onSide a b ε φ (fun j => w (Sum.inl j)) :=
    funext (dbl_eq_onSide_of_disjoint φ hab ε haV hbV hV)
  rw [this]
  refine (card_le_card (rel_comp_inl_subset _)).trans ?_
  rw [card_map]
  exact card_rel_onSide_le φ hab ε

lemma card_rel_dbl_le_split (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {V : Finset ι} (haV : a ∉ V) (hbV : b ∉ V) :
    (rel (dbl a b ε V φ)).card ≤
      2 + (rel (onSide a b ε φ) \ {a, b}).card + (V ∩ rel (onSide a b ε φ)).card := by
  set W := rel (onSide a b ε φ)
  have hsub : rel (dbl a b ε V φ) ⊆
      ({Sum.inl a, Sum.inl b} ∪ (W \ {a, b}).map Function.Embedding.inl) ∪
        ((univ.filter fun v : V => (v : ι) ∈ W).map Function.Embedding.inr) := by
    intro p hp
    rcases p with c | v
    · by_cases hc : c = a ∨ c = b
      · rcases hc with rfl | rfl <;> simp
      · push Not at hc
        have := mem_rel_onSide_of_inl φ hab ε haV hbV hc.1 hc.2 hp
        refine mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨c, ?_, rfl⟩))
        simp [W, this, hc.1, hc.2]
    · have := mem_rel_onSide_of_inr φ hab ε haV hbV hp
      refine mem_union_right _ (mem_map.mpr ⟨v, ?_, rfl⟩)
      simp [W, this]
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h3 := card_union_le ({Sum.inl a, Sum.inl b} : Finset (ι ⊕ V))
    ((W \ {a, b}).map (Function.Embedding.inl : ι ↪ ι ⊕ V))
  have h4 : ({Sum.inl a, Sum.inl b} : Finset (ι ⊕ V)).card ≤ 2 := card_le_two
  have h5 : ((univ.filter fun v : V => (v : ι) ∈ W).map
      (Function.Embedding.inr : V ↪ ι ⊕ V)).card ≤ (V ∩ W).card := by
    rw [card_map]
    have : ((univ.filter fun v : V => (v : ι) ∈ W).map (Function.Embedding.subtype _)) ⊆
        V ∩ W := by
      intro x hx
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact mem_inter.mpr ⟨v.2, hv⟩
    have := card_le_card this
    rwa [card_map] at this
  rw [card_map] at h3
  omega

/-- **Doubling does not increase `R(D_i f)` on average.** -/
lemma card_rel_dbl_add_le (g : (ι → ℤˣ) → ℤˣ) (φ : (ι → ℤˣ) → ℝ) {a b : ι} (hab : a ≠ b)
    (hφ : ∀ ε, rel (onSide a b ε φ) ⊆ relSet (onSide a b ε g)) :
    (rel (dbl a b 1 (onlyOn g a b 1) φ)).card +
        (rel (dbl a b (-1) (onlyOn g a b (-1)) φ)).card ≤ 2 * (rel φ).card := by
  have hK1 : ∀ ε : ℤˣ, ∀ c ∈ onlyOn g a b ε, c ∉ rel (onSide a b (-ε) φ) := fun ε c hc h =>
    disjoint_left.mp (disjoint_onlyOn g a b ε) hc (hφ (-ε) h)
  have hab' : ∀ ε : ℤˣ, ∀ c ∈ onlyOn g a b ε, c ≠ a ∧ c ≠ b := fun ε c hc =>
    ⟨fun h => notMem_onlyOn_left g a b ε (h ▸ hc), fun h => notMem_onlyOn_right g a b ε (h ▸ hc)⟩
  by_cases hboth : a ∈ rel φ ∧ b ∈ rel φ
  · -- both `a` and `b` are relevant
    set R' := rel φ \ {a, b}
    have hR' : R'.card + 2 = (rel φ).card := by
      have hsub : ({a, b} : Finset ι) ⊆ rel φ := by
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact hboth.1
        · rw [mem_singleton.mp hc]; exact hboth.2
      have := card_sdiff_add_card_eq_card hsub
      rw [card_pair hab] at this
      exact this
    have hbound : ∀ ε : ℤˣ, (rel (dbl a b ε (onlyOn g a b ε) φ)).card + (R' ∩ onlyOn g a b (-ε)).card
        ≤ 2 + R'.card + (R' ∩ onlyOn g a b ε).card := by
      intro ε
      have h1 := card_rel_dbl_le_split φ hab ε (notMem_onlyOn_left g a b ε)
        (notMem_onlyOn_right g a b ε)
      have h2 : rel (onSide a b ε φ) \ {a, b} ⊆ R' \ onlyOn g a b (-ε) := by
        intro c hc
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
        simp only [R', mem_sdiff, mem_insert, mem_singleton, not_or]
        refine ⟨⟨mem_rel_of_mem_rel_onSide φ ε hc.2.1 hc.2.2 hc.1, hc.2.1, hc.2.2⟩, fun h => ?_⟩
        have := hK1 (-ε) c h
        rw [neg_neg] at this
        exact this hc.1
      have h3 : onlyOn g a b ε ∩ rel (onSide a b ε φ) ⊆ R' ∩ onlyOn g a b ε := by
        intro c hc
        rw [mem_inter] at hc
        obtain ⟨hca, hcb⟩ := hab' ε c hc.1
        simp only [R', mem_inter, mem_sdiff, mem_insert, mem_singleton, not_or]
        exact ⟨⟨mem_rel_of_mem_rel_onSide φ ε hca hcb hc.2, hca, hcb⟩, hc.1⟩
      have h4 := card_le_card h2
      have h5 := card_le_card h3
      have h6 := card_sdiff_add_card_inter R' (onlyOn g a b (-ε))
      omega
    have e1 := hbound 1
    have e2 := hbound (-1)
    rw [neg_neg] at e2
    omega
  · -- one of `a`, `b` is irrelevant: the two sides have the same relevant variables
    have hsame : ∀ ε : ℤˣ, ∀ c, c ≠ a → c ≠ b → c ∈ rel (onSide a b ε φ) →
        c ∈ rel (onSide a b (-ε) φ) := by
      intro ε c hca hcb hc
      by_cases ha : a ∈ rel φ
      · have hb : b ∉ rel φ := fun hb => hboth ⟨ha, hb⟩
        have heq : ∀ x, onSide a b ε φ x = onSide a b (-ε) φ (flip b x) := by
          intro x
          simp only [onSide]
          refine dependsOn_rel φ _ _ fun j hj => ?_
          have hjb : j ≠ b := fun h => hb (h ▸ hj)
          by_cases hja : j = a
          · rw [hja, Function.update_self, Function.update_self, flip_at_self, mul_neg, neg_mul,
              neg_neg]
          · rw [Function.update_of_ne hja, Function.update_of_ne hja, flip_at_ne hjb]
        obtain ⟨x, hx⟩ := mem_rel.mp hc
        rw [heq, heq, flip_comm] at hx
        exact mem_rel_of_flip hx
      · have heq : ∀ ε' : ℤˣ, onSide a b ε' φ = φ := by
          intro ε'
          funext x
          simp only [onSide]
          refine dependsOn_rel φ _ _ fun j hj => ?_
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          rw [Function.update_of_ne hja]
        rw [heq] at hc ⊢
        exact hc
    have hdisj : ∀ ε : ℤˣ, Disjoint (onlyOn g a b ε) (rel (onSide a b ε φ)) := by
      intro ε
      rw [disjoint_left]
      intro c hc hc'
      obtain ⟨hca, hcb⟩ := hab' ε c hc
      exact hK1 ε c hc (hsame ε c hca hcb hc')
    have e1 := card_rel_dbl_le_of_disjoint φ hab 1 (notMem_onlyOn_left g a b 1)
      (notMem_onlyOn_right g a b 1) (hdisj 1)
    have e2 := card_rel_dbl_le_of_disjoint φ hab (-1) (notMem_onlyOn_left g a b (-1))
      (notMem_onlyOn_right g a b (-1)) (hdisj (-1))
    omega

/-! ### A flat read on the old coordinates of a doubled cube -/

/-- The points of the doubled cube whose old coordinates lie in `B`. -/
noncomputable def liftB (V : Finset ι) (B : Finset (ι → ℤˣ)) : Finset (ι ⊕ V → ℤˣ) :=
  univ.filter fun w => (fun j => w (Sum.inl j)) ∈ B

lemma mem_liftB {V : Finset ι} {B : Finset (ι → ℤˣ)} {w : ι ⊕ V → ℤˣ} :
    w ∈ liftB V B ↔ (fun j => w (Sum.inl j)) ∈ B := by
  simp [liftB]

lemma elim_mem_liftB {V : Finset ι} {B : Finset (ι → ℤˣ)} {x : ι → ℤˣ} (hx : x ∈ B) :
    (Sum.elim x (fun _ => 1) : ι ⊕ V → ℤˣ) ∈ liftB V B :=
  mem_liftB.mpr hx

lemma linked_liftB_inl_iff {V : Finset ι} {B : Finset (ι → ℤˣ)} {p q : ι} :
    Linked (liftB V B) (Sum.inl p) (Sum.inl q) ↔ Linked B p q := by
  constructor
  · intro h x hx x' hx'
    exact h _ (elim_mem_liftB (V := V) hx) _ (elim_mem_liftB (V := V) hx')
  · intro h w hw w' hw'
    exact h _ (mem_liftB.mp hw) _ (mem_liftB.mp hw')

lemma not_linked_liftB_inr {V : Finset ι} {B : Finset (ι → ℤˣ)} (hB : B.Nonempty) (v : V)
    {q : ι ⊕ V} (hq : q ≠ Sum.inr v) : ¬ Linked (liftB V B) (Sum.inr v) q := by
  intro h
  obtain ⟨x, hx⟩ := hB
  set w : ι ⊕ V → ℤˣ := Sum.elim x (fun _ => 1)
  have hw : w ∈ liftB V B := elim_mem_liftB hx
  have hw' : flip (Sum.inr v) w ∈ liftB V B := by
    rw [mem_liftB, flip_inr_comp]
    exact mem_liftB.mp hw
  have := h w hw _ hw'
  rw [flip_at_self, flip_at_ne hq, neg_mul] at this
  exact units_ne_neg_self _ this

lemma isFlat_liftB (V : Finset ι) {B : Finset (ι → ℤˣ)} (hB : IsFlat B) : IsFlat (liftB V B) := by
  obtain ⟨x₀, hx₀⟩ := hB.1
  refine ⟨⟨_, elim_mem_liftB hx₀⟩, Subset.antisymm (fun z hz => ?_) (subset_hull _)⟩
  rw [mem_liftB, ← hB.2, mem_hull]
  intro p q hpq x hx
  exact mem_hull.mp hz _ _ (linked_liftB_inl_iff.mpr hpq) _ (elim_mem_liftB hx)

lemma inl_notMem_eqIdx_liftB {V : Finset ι} {B : Finset (ι → ℤˣ)} (hB : B.Nonempty) {j : ι}
    (hj : j ∉ eqIdx B) : (Sum.inl j : ι ⊕ V) ∉ eqIdx (liftB V B) := by
  intro h
  obtain ⟨q, hq, hl⟩ := mem_eqIdx.mp h
  rcases q with q | v
  · exact hj (mem_eqIdx.mpr ⟨q, fun h => hq (by rw [h]), linked_liftB_inl_iff.mp hl⟩)
  · exact not_linked_liftB_inr hB v Sum.inl_ne_inr hl.symm

lemma constOn_liftB {V : Finset ι} {B : Finset (ι → ℤˣ)} {T : Finset ι} (hT : ConstOn T B) :
    ConstOn (T.map Function.Embedding.inl) (liftB V B) := by
  intro w hw w' hw'
  rw [← chi_comp_embedding, ← chi_comp_embedding]
  exact hT _ (mem_liftB.mp hw) _ (mem_liftB.mp hw')

lemma deriv_dbl_vanish (g : (ι → ℤˣ) → ℤˣ) {a b y : ι} (ε : ℤˣ) {V : Finset ι} (haV : a ∉ V)
    (hbV : b ∉ V) (hyV : y ∈ V) {B : Finset (ι → ℤˣ)}
    (hvan : ∀ x, x ∉ B → deriv y (toReal g) x = 0) :
    ∀ w, w ∉ liftB V B → deriv (Sum.inl y) (toReal (dbl a b ε V g)) w = 0 := by
  intro w hw
  rw [toReal_dbl, deriv_dbl_inl_mem _ ε haV hbV hyV]
  split_ifs
  · exact hvan _ (fun h => hw (mem_liftB.mpr h))
  · rfl

lemma sgn_ne_zero (u : ℤˣ) : sgn u ≠ 0 := by
  rcases sgn_eq_one_or u with h | h <;> rw [h] <;> norm_num

/-! ### Coefficients of sections -/

lemma rel_deriv_eq_nbr (g : (ι → ℤˣ) → ℤˣ) (i : ι) : rel (deriv i (toReal g)) = nbr g i := by
  apply Subset.antisymm
  · exact rel_subset_of_dependsOn fun x y hxy => deriv_eq_of_eqOn_nbr g i hxy
  · intro j hj
    exact mem_rel_iff_occurs.mpr (exists_mask_deriv_of_mem_nbr hj)

/-- The coefficient of `χ_V` in the section of `g` with the coordinates in `H` fixed to `a`. -/
noncomputable def secCoef (g : (ι → ℤˣ) → ℤˣ) (H V : Finset ι) (a : ι → ℤˣ) : ℝ :=
  fourier (toReal (sect g H a)) V

lemma secCoef_eq (g : (ι → ℤˣ) → ℤˣ) (H V : Finset ι) (a : ι → ℤˣ) :
    secCoef g H V a =
      ∑ S ∈ univ.filter (fun S => S \ H = V), fourier (toReal g) S * chi (S ∩ H) a := by
  rw [secCoef, toReal_sect, fourier_comp_glue]

lemma fourier_secCoef (g : (ι → ℤˣ) → ℤˣ) (H S₀ : Finset ι) :
    fourier (secCoef g H (S₀ \ H)) (S₀ ∩ H) = fourier (toReal g) S₀ := by
  rw [fourier_eq_sum_of_eq _ (fourier (toReal g)) (fun S => S ∩ H) (secCoef_eq g H (S₀ \ H)),
    sum_eq_single S₀]
  · intro S hS hne
    simp only [mem_filter, mem_univ, true_and] at hS
    exfalso
    apply hne
    rw [← sdiff_union_inter S H, ← sdiff_union_inter S₀ H, hS.1, hS.2]
  · intro h
    exfalso
    apply h
    simp

lemma degLE_secCoef (g : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hg : DegLE (toReal g) d) (H V : Finset ι) :
    DegLE (secCoef g H V) (d - V.card) := by
  refine DegLE.congr ?_ (fun a => (secCoef_eq g H V a).symm)
  refine DegLE.sum fun S hS => ?_
  by_cases hS0 : fourier (toReal g) S = 0
  · exact (degLE_zero_fun _).congr fun x => by rw [hS0, zero_mul]
  · have hSd : S.card ≤ d := by
      by_contra h
      exact hS0 (hg S (not_le.mp h))
    have hSV : S \ H = V := (mem_filter.mp hS).2
    have hcard := card_sdiff_add_card_inter S H
    rw [hSV] at hcard
    exact ((degLE_chi (S ∩ H)).mono (by omega)).const_mul _

lemma chi_neg (S : Finset ι) (a : ι → ℤˣ) : chi S (fun l => -a l) = (-1) ^ S.card * chi S a := by
  simp only [chi, sgn_neg]
  exact prod_neg _

lemma secCoef_neg (g : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hg : DegLE (toReal g) d)
    (hpar : ∀ S, fourier (toReal g) S ≠ 0 → S.card % 2 = d % 2) (H V : Finset ι)
    (a : ι → ℤˣ) : secCoef g H V (fun l => -a l) = (-1) ^ (d - V.card) * secCoef g H V a := by
  rw [secCoef_eq, secCoef_eq, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  by_cases hS0 : fourier (toReal g) S = 0
  · rw [hS0, zero_mul, zero_mul, mul_zero]
  · have hSd : S.card ≤ d := by
      by_contra h
      exact hS0 (hg S (not_le.mp h))
    have hSV : S \ H = V := (mem_filter.mp hS).2
    have hcard := card_sdiff_add_card_inter S H
    rw [hSV] at hcard
    have hp := hpar S hS0
    rw [chi_neg, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := d - V.card)]
    have : (S ∩ H).card % 2 = (d - V.card) % 2 := by omega
    rw [this]
    ring

lemma secCoef_congr (g : (ι → ℤˣ) → ℤˣ) (H V : Finset ι) {a a' : ι → ℤˣ}
    (h : ∀ l ∈ H, a l = a' l) : secCoef g H V a = secCoef g H V a' := by
  have : sect g H a = sect g H a' := by
    funext x
    simp only [sect]
    congr 1
    funext l
    by_cases hl : l ∈ H
    · simp [glue, hl, h l hl]
    · simp [glue, hl]
  rw [secCoef, secCoef, this]

lemma glue_update_of_mem {H : Finset ι} {p : ι} (hp : p ∈ H) (a x : ι → ℤˣ) (v : ℤˣ) :
    glue H (Function.update a p v) x = Function.update (glue H a x) p v := by
  funext l
  by_cases hl : l = p
  · subst hl
    simp [glue, hp]
  · simp [glue, Function.update_of_ne hl]

/-- Fixing `x_p = s x_q` maps the cube two-to-one onto the side `x_p x_q = s`. -/
lemma sum_update_side (G : (ι → ℤˣ) → ℝ) {p q : ι} (hpq : p ≠ q) (s : ℤˣ) :
    ∑ a, G (Function.update a p (s * a q)) =
      2 * ∑ a ∈ univ.filter (fun a : ι → ℤˣ => a p * a q = s), G a := by
  rw [← sum_filter_add_sum_filter_not univ (fun a : ι → ℤˣ => a p * a q = s)]
  have h1 : ∑ a ∈ univ.filter (fun a : ι → ℤˣ => a p * a q = s),
      G (Function.update a p (s * a q)) =
        ∑ a ∈ univ.filter (fun a : ι → ℤˣ => a p * a q = s), G a := by
    refine sum_congr rfl fun a ha => ?_
    have := (mem_filter.mp ha).2
    rw [← units_mul_eq_iff_eq_mul.mp this, Function.update_eq_self]
  have h2 : ∑ a ∈ univ.filter (fun a : ι → ℤˣ => ¬ a p * a q = s),
      G (Function.update a p (s * a q)) =
        ∑ a ∈ univ.filter (fun a : ι → ℤˣ => a p * a q = s), G a := by
    refine sum_nbij' (flip p) (flip p) ?_ ?_ (fun a _ => flip_flip p a) (fun a _ => flip_flip p a)
      ?_
    · intro a ha
      have := (mem_filter.mp ha).2
      simp only [mem_filter, mem_univ, true_and]
      rw [flip_at_self, flip_at_ne (Ne.symm hpq), neg_mul, Int.units_ne_iff_eq_neg.mp this,
        neg_neg]
    · intro a ha
      have := (mem_filter.mp ha).2
      simp only [mem_filter, mem_univ, true_and]
      rw [flip_at_self, flip_at_ne (Ne.symm hpq), neg_mul, this]
      exact (units_ne_neg_self s).symm
    · intro a ha
      have := (mem_filter.mp ha).2
      rw [flip, units_mul_ne_iff_eq_neg_mul.mp this, neg_mul, neg_neg]
  rw [h1, h2]
  ring

/-! ### The flat of a doubled function -/

/-- The point of the old cube at which the doubled function is evaluated. -/
def dpt (a b : ι) (ε : ℤˣ) (V : Finset ι) (w : ι ⊕ V → ℤˣ) : ι → ℤˣ :=
  if w (Sum.inl a) * w (Sum.inl b) = ε then fun j => w (Sum.inl j) else otherPt a V w

lemma dbl_eq_dpt {α : Type*} (a b : ι) (ε : ℤˣ) (V : Finset ι) (φ : (ι → ℤˣ) → α)
    (w : ι ⊕ V → ℤˣ) : dbl a b ε V φ w = φ (dpt a b ε V w) := by
  by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [dbl_of_mul_eq φ h, dpt, if_pos h]
  · rw [dbl_of_mul_ne φ h, dpt, if_neg h]

/-- Outside `V` the old point is read off from the new one, with `x_a = ε x_b`. -/
lemma dpt_apply_of_notMem {a b : ι} {ε : ℤˣ} {V : Finset ι} {p : ι} (hpV : p ∉ V)
    (w : ι ⊕ V → ℤˣ) :
    dpt a b ε V w p = (if p = a then ε else 1) * w (Sum.inl (if p = a then b else p)) := by
  by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
  · rw [dpt, if_pos h]
    by_cases hpa : p = a
    · subst hpa
      rw [if_pos rfl, if_pos rfl]
      exact units_mul_eq_iff_eq_mul.mp h
    · rw [if_neg hpa, if_neg hpa, one_mul]
  · rw [dpt, if_neg h]
    by_cases hpa : p = a
    · subst hpa
      rw [if_pos rfl, if_pos rfl, otherPt_self hpV,
        units_mul_eq_iff_eq_mul.mp (Int.units_ne_iff_eq_neg.mp h), neg_mul, neg_neg]
    · rw [if_neg hpa, if_neg hpa, one_mul, otherPt_of_notMem w hpV hpa]

lemma mem_supp_dbl_iff {φ : (ι → ℤˣ) → ℝ} {a b : ι} {ε : ℤˣ} {V : Finset ι}
    {w : ι ⊕ V → ℤˣ} : w ∈ supp (dbl a b ε V φ) ↔ dpt a b ε V w ∈ supp φ := by
  rw [mem_supp, mem_supp, dbl_eq_dpt]

/-- The indicator of a set of points. -/
noncomputable def indS (A : Finset (ι → ℤˣ)) : (ι → ℤˣ) → ℝ := fun x => if x ∈ A then 1 else 0

lemma supp_indS (A : Finset (ι → ℤˣ)) : supp (indS A) = A := by
  ext x
  simp [supp, indS]

/-- The hull of the doubled support lies in the doubled hull, when `V` avoids the equations. -/
lemma hull_supp_dbl_subset {φ : (ι → ℤˣ) → ℝ} {a b : ι} {ε : ℤˣ} {V : Finset ι}
    (hV : ∀ p ∈ eqIdx (supp φ), p ∉ V) (hne : (supp (dbl a b ε V φ)).Nonempty) :
    hull (supp (dbl a b ε V φ)) ⊆ supp (dbl a b ε V (indS (hull (supp φ)))) := by
  obtain ⟨w₁, hw₁⟩ := hne
  have hw₁X : dpt a b ε V w₁ ∈ supp φ := mem_supp_dbl_iff.mp hw₁
  intro w hw
  rw [mem_supp_dbl_iff, supp_indS]
  refine mem_hull.mpr fun p q hpq x hx => ?_
  by_cases hpq' : p = q
  · subst hpq'
    rw [Int.units_mul_self, Int.units_mul_self]
  have hpV : p ∉ V := hV p (mem_eqIdx.mpr ⟨q, Ne.symm hpq', hpq⟩)
  have hqV : q ∉ V := hV q (mem_eqIdx.mpr ⟨p, hpq', hpq.symm⟩)
  have hd : ∀ w' : ι ⊕ V → ℤˣ, dpt a b ε V w' p * dpt a b ε V w' q =
      ((if p = a then ε else 1) * (if q = a then ε else 1)) *
        (w' (Sum.inl (if p = a then b else p)) * w' (Sum.inl (if q = a then b else q))) :=
    fun w' => by
      rw [dpt_apply_of_notMem hpV, dpt_apply_of_notMem hqV]
      ac_rfl
  have hlink : Linked (supp (dbl a b ε V φ)) (Sum.inl (if p = a then b else p))
      (Sum.inl (if q = a then b else q)) := by
    intro u hu u' hu'
    have := hpq _ (mem_supp_dbl_iff.mp hu) _ (mem_supp_dbl_iff.mp hu')
    rw [hd, hd] at this
    exact mul_left_cancel this
  rw [hd w, mem_hull.mp hw _ _ hlink w₁ hw₁, ← hd w₁]
  exact hpq _ hw₁X x hx

/-- Flipping the block of `a` exchanges the two sides of `x_a x_b` in a hull. -/
lemma card_hull_side {X : Finset (ι → ℤˣ)} {a b : ι} (hnl : ¬ Linked X a b) (ε : ℤˣ) :
    ((hull X).filter fun x => x a * x b = ε).card =
      ((hull X).filter fun x => x a * x b = -ε).card := by
  have hXne : X.Nonempty := by
    by_contra h
    apply hnl
    intro x hx
    exact absurd ⟨x, hx⟩ h
  have hab : a ≠ b := fun h => hnl (h ▸ linked_refl X a)
  have hbP : b ∉ blockOf X a := fun h => hnl (mem_blockOf.mp h)
  have haP : a ∈ blockOf X a := mem_blockOf_self X a
  have hside : ∀ x : ι → ℤˣ, flipSet (blockOf X a) x a * flipSet (blockOf X a) x b =
      -(x a * x b) := fun x => by
    simp [flipSet, haP, hbP]
  have hinv : ∀ x : ι → ℤˣ, flipSet (blockOf X a) (flipSet (blockOf X a) x) = x := fun x => by
    funext l
    by_cases hl : l ∈ blockOf X a <;> simp [flipSet, hl]
  have hmem : ∀ x ∈ hull X, flipSet (blockOf X a) x ∈ hull X := fun x hx =>
    flipSet_mem_hull (blockOf_mem_blocks X a) hx
  refine card_nbij' (flipSet (blockOf X a)) (flipSet (blockOf X a)) ?_ ?_
    (fun x _ => hinv x) (fun x _ => hinv x)
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hmem x hx1, by rw [hside, hx2]⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hmem x hx1, by rw [hside, hx2, neg_neg]⟩

lemma card_hull_side_mul_two {X : Finset (ι → ℤˣ)} {a b : ι} (hnl : ¬ Linked X a b) (ε : ℤˣ) :
    2 * ((hull X).filter fun x => x a * x b = ε).card = (hull X).card := by
  have h := card_filter_add_card_filter_not (s := hull X) (fun x : ι → ℤˣ => x a * x b = ε)
  have hf : ((hull X).filter fun x => ¬ x a * x b = ε) =
      (hull X).filter fun x => x a * x b = -ε :=
    filter_congr fun x _ => Int.units_ne_iff_eq_neg
  rw [hf, ← card_hull_side hnl ε] at h
  omega

/-- A character constant on one side of a flat is constant on the flat, possibly after
multiplying by `x_a x_b`. -/
lemma constOn_or_of_side {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {a b : ι} (hab : a ≠ b)
    (hnl : ¬ Linked A a b) (ε : ℤˣ) {T : Finset ι} (haT : a ∉ T) (hbT : b ∉ T)
    (hT : ConstOn T (A.filter fun x => x a * x b = ε)) :
    ConstOn T A ∨ ConstOn (insert a (insert b T)) A := by
  have htrip : ∀ x ∈ A, ∀ x' ∈ A, ∀ z ∈ A, (fun l => x l * x' l * z l) ∈ A := by
    intro x hx x' hx' z hz
    have h : (fun l => x l * x' l * z l) ∈ hull A := by
      refine mem_hull.mpr fun p q hpq w hw => ?_
      have h1 := hpq x hx w hw
      have h2 := hpq x' hx' w hw
      have h3 := hpq z hz w hw
      calc x p * x' p * z p * (x q * x' q * z q) = (x p * x q) * (x' p * x' q) * (z p * z q) := by
            ac_rfl
        _ = (w p * w q) * (w p * w q) * (w p * w q) := by rw [h1, h2, h3]
        _ = w p * w q := by rw [Int.units_mul_self, one_mul]
    rwa [hA.2] at h
  have hchi3 : ∀ x x' z : ι → ℤˣ, chi T (fun l => x l * x' l * z l) =
      chi T x * chi T x' * chi T z := fun x x' z => by
    simp only [chi, sgn_mul, prod_mul_distrib]
  obtain ⟨x₀, hx₀, hx₀ε⟩ := exists_side_of_not_linked hnl ε
  obtain ⟨u₀, hu₀, hu₀ε⟩ := exists_side_of_not_linked hnl (-ε)
  have hx₀' : x₀ ∈ A.filter fun x => x a * x b = ε := mem_filter.mpr ⟨hx₀, hx₀ε⟩
  -- on the other side `χ_T` is constant as well
  have hother : ∀ u ∈ A, u a * u b = -ε → chi T u = chi T u₀ := by
    intro u hu huε
    have hz : (fun l => u l * u₀ l * x₀ l) ∈ A.filter fun x => x a * x b = ε := by
      refine mem_filter.mpr ⟨htrip u hu u₀ hu₀ x₀ hx₀, ?_⟩
      calc u a * u₀ a * x₀ a * (u b * u₀ b * x₀ b) = (u a * u b) * (u₀ a * u₀ b) * (x₀ a * x₀ b) := by
            ac_rfl
        _ = ε := by rw [huε, hu₀ε, hx₀ε, neg_mul_neg, Int.units_mul_self, one_mul]
    have h := hT _ hz _ hx₀'
    rw [hchi3] at h
    have hx0 : chi T x₀ ≠ 0 := chi_ne_zero T x₀
    have h' : chi T u * chi T u₀ = 1 := by
      have : chi T u * chi T u₀ * chi T x₀ = 1 * chi T x₀ := by rw [h, one_mul]
      exact mul_right_cancel₀ hx0 this
    calc chi T u = chi T u * (chi T u₀ * chi T u₀) := by rw [chi_mul_self, mul_one]
      _ = (chi T u * chi T u₀) * chi T u₀ := by ring
      _ = chi T u₀ := by rw [h', one_mul]
  have hside : ∀ x ∈ A, x a * x b = ε ∨ x a * x b = -ε := fun x _ => by
    by_cases h : x a * x b = ε
    · exact Or.inl h
    · exact Or.inr (Int.units_ne_iff_eq_neg.mp h)
  have hchiS : ∀ x : ι → ℤˣ, chi (insert a (insert b T)) x = sgn (x a * x b) * chi T x := by
    intro x
    rw [chi, prod_insert (by simp [hab, haT]), prod_insert hbT, ← mul_assoc, ← sgn_mul]
    rfl
  by_cases hcase : chi T u₀ = chi T x₀
  · left
    have hall : ∀ x ∈ A, chi T x = chi T x₀ := by
      intro x hx
      rcases hside x hx with h | h
      · exact hT _ (mem_filter.mpr ⟨hx, h⟩) _ hx₀'
      · rw [hother x hx h, hcase]
    intro x hx x' hx'
    rw [hall x hx, hall x' hx']
  · right
    have hneg : chi T u₀ = -chi T x₀ := by
      have hsq : chi T u₀ * chi T u₀ = chi T x₀ * chi T x₀ := by
        rw [chi_mul_self, chi_mul_self]
      have h0 : (chi T u₀ - chi T x₀) * (chi T u₀ + chi T x₀) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd (sub_eq_zero.mp h) hcase
      · linarith
    have hall : ∀ x ∈ A, chi (insert a (insert b T)) x = sgn ε * chi T x₀ := by
      intro x hx
      rw [hchiS]
      rcases hside x hx with h | h
      · rw [h, hT _ (mem_filter.mpr ⟨hx, h⟩) _ hx₀']
      · rw [h, hother x hx h, hneg, sgn_neg]
        ring
    intro x hx x' hx'
    rw [hall x hx, hall x' hx']

/-- If `χ_T` is constant on the support of `φ`, multiplying by `χ_T` rescales the coefficients of
its indicator. -/
lemma fourier_ind_symmDiff (φ : (ι → ℤˣ) → ℝ) (T U : Finset ι) (τ : ℝ)
    (hτ : ∀ x, φ x ≠ 0 → chi T x = τ) :
    fourier (ind φ) (symmDiff T U) = τ * fourier (ind φ) U := by
  have hsum : ∑ x, ind φ x * chi (symmDiff T U) x = τ * ∑ x, ind φ x * chi U x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← chi_mul]
    by_cases hx : φ x = 0
    · simp [ind, hx]
    · rw [hτ x hx]
      ring
  rw [fourier, fourier, hsum]
  ring

/-! ### The indices of the equations -/

/-- The equations of a set use at most twice as many indices as there are independent
equations. -/
lemma card_eqIdx_le (S : Finset (ι → ℤˣ)) : (eqIdx S).card ≤ 2 * eqCount S := by
  classical
  set N := (blocks S).filter fun B => 2 ≤ B.card with hN
  have hsub : eqIdx S ⊆ N.biUnion id := by
    intro a ha
    obtain ⟨b, hba, hab⟩ := mem_eqIdx.mp ha
    have hB : (univ.filter fun c => Linked S a c) ∈ blocks S := mem_blocks.mpr ⟨a, rfl⟩
    refine mem_biUnion.mpr ⟨univ.filter fun c => Linked S a c, mem_filter.mpr ⟨hB, ?_⟩,
      mem_filter.mpr ⟨mem_univ _, linked_refl S a⟩⟩
    have h2 : ({a, b} : Finset ι) ⊆ univ.filter fun c => Linked S a c := by
      intro c hc
      rcases mem_insert.mp hc with hc | hc
      · rw [hc]
        exact mem_filter.mpr ⟨mem_univ _, linked_refl S _⟩
      · rw [mem_singleton.mp hc]
        exact mem_filter.mpr ⟨mem_univ _, hab⟩
    have := card_le_card h2
    rwa [card_pair hba.symm] at this
  calc (eqIdx S).card ≤ (N.biUnion id).card := card_le_card hsub
    _ ≤ ∑ B ∈ N, (id B).card := card_biUnion_le
    _ ≤ ∑ B ∈ N, 2 * (B.card - 1) := sum_le_sum fun B hB => by
        have := (mem_filter.mp hB).2
        simp only [id]
        omega
    _ ≤ ∑ B ∈ blocks S, 2 * (B.card - 1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ = 2 * eqCount S := by rw [← mul_sum, eqCount_eq_sum]

/-- The indices of the equations on a nonempty support are relevant. -/
lemma eqIdx_subset_rel {φ : (ι → ℤˣ) → ℝ} (hne : (supp φ).Nonempty) :
    eqIdx (supp φ) ⊆ rel φ := by
  intro a ha
  obtain ⟨b, hba, hab⟩ := mem_eqIdx.mp ha
  obtain ⟨x, hx⟩ := hne
  refine mem_rel.mpr ⟨x, fun h => ?_⟩
  have hx' : flip a x ∈ supp φ := mem_supp.mpr (by rw [h]; exact mem_supp.mp hx)
  have := hab _ hx' x hx
  rw [flip, Function.update_self, Function.update_of_ne hba, neg_mul] at this
  exact neg_units_ne_self _ this

lemma lift_flip_of_notMem {A : Finset (ι → ℤˣ)} {y : ι} (hy : y ∉ eqIdx A) (x : ι → ℤˣ) :
    lift A (flip y x) = flip y (lift A x) := by
  have hry : rep A y = y := rep_eq_self_of_notMem_eqIdx hy
  funext a
  by_cases hay : a = y
  · subst hay
    simp only [lift, flip, hry, Function.update_self, mul_neg]
  · have hra : rep A a ≠ y := by
      intro h
      apply hay
      by_contra hne
      exact hy (mem_eqIdx.mpr ⟨a, hne, by rw [← h]; exact (linked_rep A a).symm⟩)
    simp only [lift, flip, Function.update_of_ne hra, Function.update_of_ne hay]

/-- A relevant index outside the equations of `A` is relevant for the parameter function. -/
lemma rel_sdiff_eqIdx_subset_rel_param {A : Finset (ι → ℤˣ)} (hA : IsFlat A)
    {φ : (ι → ℤˣ) → ℝ} (hφ : ∀ x, x ∉ A → φ x = 0) : rel φ \ eqIdx A ⊆ rel (param A φ) := by
  intro y hy
  obtain ⟨hyr, hyE⟩ := mem_sdiff.mp hy
  obtain ⟨z, hz⟩ := mem_rel.mp hyr
  have hzA : z ∈ A := by
    by_contra hzA
    have hfz : flip y z ∉ A := by
      intro h
      have h' : flip y z ∈ hull A := by
        rw [hA.2]
        exact h
      rw [flip_mem_hull_iff hA.1 hyE, hA.2] at h'
      exact hzA h'
    exact hz (by rw [hφ z hzA, hφ _ hfz])
  refine mem_rel.mpr ⟨z, fun h => hz ?_⟩
  have hu := uFlat_sq hA z
  rw [if_pos hzA] at hu
  simp only [param, lift_flip_of_notMem hyE, lift_of_mem hzA] at h
  have hu' : uFlat A (flip y z) = uFlat A z := dependsOn_uFlat A _ _ fun a ha => by
    rw [flip, Function.update_of_ne (fun (h : a = y) => hyE (h ▸ ha))]
  rw [hu'] at h
  calc φ (flip y z) = φ (flip y z) * uFlat A z * uFlat A z := by
        rw [mul_assoc, ← sq, hu, mul_one]
    _ = φ z * uFlat A z * uFlat A z := by rw [h]
    _ = φ z := by rw [mul_assoc, ← sq, hu, mul_one]

end Generic

section Rename

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma linked_supp_comp_equiv (e : α ≃ β) (φ : (α → ℤˣ) → ℝ) (a b : β) :
    Linked (supp fun w : β → ℤˣ => φ (fun j => w (e j))) a b ↔
      Linked (supp φ) (e.symm a) (e.symm b) := by
  constructor
  · intro h x hx y hy
    have key : ∀ z : α → ℤˣ, z ∈ supp φ →
        (fun l => z (e.symm l)) ∈ supp fun w : β → ℤˣ => φ (fun j => w (e j)) := by
      intro z hz
      rw [mem_supp]
      simpa using mem_supp.mp hz
    exact h _ (key x hx) _ (key y hy)
  · intro h w hw w' hw'
    have h1 := mem_supp.mp hw
    have h2 := mem_supp.mp hw'
    have h1' : (fun j => w (e j)) ∈ supp φ := mem_supp.mpr h1
    have h2' : (fun j => w' (e j)) ∈ supp φ := mem_supp.mpr h2
    have := h _ h1' _ h2'
    simpa using this

/-- Renaming the variables does not change the number of indices of the equations. -/
lemma card_eqIdx_supp_comp_equiv (e : α ≃ β) (φ : (α → ℤˣ) → ℝ) :
    (eqIdx (supp fun w : β → ℤˣ => φ (fun j => w (e j)))).card = (eqIdx (supp φ)).card := by
  refine card_bij' (fun a _ => e.symm a) (fun a _ => e a) (fun a ha => ?_) (fun a ha => ?_)
    (fun a _ => by simp) (fun a _ => by simp)
  · obtain ⟨b, hba, hab⟩ := mem_eqIdx.mp ha
    exact mem_eqIdx.mpr ⟨e.symm b, fun h => hba (e.symm.injective h),
      (linked_supp_comp_equiv e φ a b).mp hab⟩
  · obtain ⟨b, hba, hab⟩ := mem_eqIdx.mp ha
    refine mem_eqIdx.mpr ⟨e b, fun h => hba (e.injective h), ?_⟩
    rw [linked_supp_comp_equiv]
    simpa using hab

end Rename

/-! ### Optimal pairs -/

section Opt

variable {k : ℕ}

/-- `(g, j)` is optimal for the order of (9): a maximizer with a relevant index `j` of least
influence and least `R(D_j g)`. -/
def IsOpt (cfg : Config k) {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ)
    (j : κ) : Prop :=
  DegLE (toReal g) (k + 1) ∧ (relSet g).card = R (k + 1) ∧ j ∈ relSet g ∧
    infl g j ≤ infl cfg.f cfg.i ∧
    (rel (deriv j (toReal g))).card ≤ (rel (deriv cfg.i (toReal cfg.f))).card

variable {cfg : Config k} {κ : Type} [Fintype κ] [DecidableEq κ] {g : (κ → ℤˣ) → ℤˣ} {j : κ}

lemma IsOpt.infl_eq (h : IsOpt cfg g j) : infl g j = infl cfg.f cfg.i :=
  le_antisymm h.2.2.2.1 (cfg.min_infl g j h.1 h.2.1 h.2.2.1)

lemma IsOpt.card_rel_eq (h : IsOpt cfg g j) :
    (rel (deriv j (toReal g))).card = (rel (deriv cfg.i (toReal cfg.f))).card :=
  le_antisymm h.2.2.2.2 (cfg.min_relDeriv g j h.1 h.2.1 h.2.2.1 h.2.2.2.1)

lemma IsOpt.eqCount_le (h : IsOpt cfg g j) :
    eqCount (supp (deriv j (toReal g))) ≤ cfg.cval :=
  cfg.max_c g j h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

lemma isOpt_self (cfg : Config k) : IsOpt cfg cfg.f cfg.i :=
  ⟨cfg.deg, cfg.card_rel, cfg.irel, le_rfl, le_rfl⟩

lemma notMem_onlyOn_of_not_linked {a b : κ} (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (hnl : ¬ Linked (supp (deriv j (toReal g))) a b) (ε : ℤˣ) : j ∉ onlyOn g a b ε := by
  obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl (-ε)
  have := mem_relSet_onSide_of_deriv g hab hja hjb (mem_supp.mp hx) hxε
  simp only [onlyOn, mem_sdiff]
  exact fun h => h.1.2 this

/-- **The doubling step.** If `a, b` are not linked on `{D_j g ≠ 0}` and some variable is relevant
on one side only, both doublings are optimal, and `𝔼 I χ_{ab} = 0`. -/
theorem dbl_setup (hg : IsOpt cfg g j) {a b : κ} (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (hnl : ¬ Linked (supp (deriv j (toReal g))) a b)
    (hne : (onlyOn g a b 1).Nonempty ∨ (onlyOn g a b (-1)).Nonempty) :
    fourier (ind (deriv j (toReal g))) {a, b} = 0 ∧
      ∀ ε : ℤˣ, IsOpt cfg (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j) := by
  have hmax : IsMax (k + 1) g := ⟨hg.1, hg.2.1⟩
  have hcardV := card_onlyOn_eq g hmax hab
  have hne' : ∀ ε : ℤˣ, (onlyOn g a b ε).Nonempty := by
    have h1 : (onlyOn g a b 1).Nonempty := by
      rcases hne with h | h
      · exact h
      · rw [← card_pos, hcardV, card_pos]; exact h
    have h2 : (onlyOn g a b (-1)).Nonempty := by
      rw [← card_pos, ← hcardV, card_pos]; exact h1
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h1
    · exact h2
  have hjV := notMem_onlyOn_of_not_linked hab hja hjb hnl
  have hjside : ∀ ε : ℤˣ, j ∈ relSet (onSide a b ε g) := fun ε => by
    obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl ε
    exact mem_relSet_onSide_of_deriv g hab hja hjb (mem_supp.mp hx) hxε
  have hGmax : ∀ ε : ℤˣ, IsMax (k + 1) (dbl a b ε (onlyOn g a b ε) g) := fun ε =>
    isMax_dbl g hmax hab ε (hne' ε)
  have hGj : ∀ ε : ℤˣ, Sum.inl j ∈ relSet (dbl a b ε (onlyOn g a b ε) g) := fun ε =>
    (inl_mem_relSet_dbl_of_ne g hab ε (notMem_onlyOn_left g a b ε) (notMem_onlyOn_right g a b ε)
      hja hjb).mpr (hjside ε)
  set c : ℤˣ → ℕ := fun ε => ((supp (deriv j (toReal g))).filter fun x => x a * x b = ε).card
    with hc
  have hinfl : ∀ ε : ℤˣ, infl (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j) =
      2 * (c ε : ℝ) / 2 ^ Fintype.card κ := fun ε =>
    infl_dbl g hab ε (notMem_onlyOn_left g a b ε) (notMem_onlyOn_right g a b ε) hja hjb (hjV ε)
  have hsum : c 1 + c (-1) = (supp (deriv j (toReal g))).card := card_side_add _ a b
  have hge : ∀ ε : ℤˣ, ((supp (deriv j (toReal g))).card : ℝ) ≤ 2 * c ε := by
    intro ε
    have h1 := cfg.min_infl _ _ (hGmax ε).1 (hGmax ε).2 (hGj ε)
    rw [hinfl, ← hg.infl_eq, infl] at h1
    exact (div_le_div_iff_of_pos_right two_pow_card_pos).mp h1
  have h1 := hge 1
  have h2 := hge (-1)
  have hsum' : (c 1 : ℝ) + c (-1) = (supp (deriv j (toReal g))).card := by exact_mod_cast hsum
  have heq : (c 1 : ℝ) = c (-1) := by linarith
  refine ⟨?_, fun ε => ?_⟩
  · rw [fourier_ind_pair _ hab]
    simp only [hc] at heq
    rw [heq, sub_self, mul_zero]
  have hinfl_eq : infl (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j) = infl g j := by
    rw [hinfl, infl]
    congr 1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> linarith
  have hderiv : ∀ ε' : ℤˣ, deriv (Sum.inl j) (toReal (dbl a b ε' (onlyOn g a b ε') g)) =
      dbl a b ε' (onlyOn g a b ε') (deriv j (toReal g)) := fun ε' => by
    rw [toReal_dbl, deriv_dbl_inl _ ε' _ hja hjb (hjV ε')]
  have hadd := card_rel_dbl_add_le g (deriv j (toReal g)) hab
    (fun ε' => rel_onSide_deriv_subset g hja hjb ε')
  have hlow : ∀ ε' : ℤˣ, (rel (deriv cfg.i (toReal cfg.f))).card ≤
      (rel (dbl a b ε' (onlyOn g a b ε') (deriv j (toReal g)))).card := by
    intro ε'
    have h := cfg.min_relDeriv _ _ (hGmax ε').1 (hGmax ε').2 (hGj ε')
      (by
        have : infl (dbl a b ε' (onlyOn g a b ε') g) (Sum.inl j) = infl g j := by
          rw [hinfl, infl]
          congr 1
          rcases Int.units_eq_one_or ε' with rfl | rfl <;> linarith
        rw [this]
        exact hg.2.2.2.1)
    rwa [hderiv] at h
  refine ⟨(hGmax ε).1, (hGmax ε).2, hGj ε, hinfl_eq.trans_le hg.2.2.2.1, ?_⟩
  rw [hderiv]
  have e1 := hlow 1
  have e2 := hlow (-1)
  have e3 := hg.card_rel_eq
  rcases Int.units_eq_one_or ε with rfl | rfl <;> omega

/-- **Lemma 6, first assertion, for `c = 0`.** If `D_y g` vanishes off a flat `B` not using `j, y`,
then every nonempty mask whose character is constant on `B` has `𝔼 I χ_S = 0`, where `I` is the
indicator of `{D_j g ≠ 0}`. -/
theorem fourier_ind_eq_zero_c0 (hc : cfg.cval = 0) (n : ℕ) :
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j y : κ)
      (B : Finset (κ → ℤˣ)) (S : Finset κ), S.card = n → IsOpt cfg g j → y ∈ relSet g →
      y ∉ rel (deriv j (toReal g)) → IsFlat B → j ∉ eqIdx B → y ∉ eqIdx B →
      (∀ x, x ∉ B → deriv y (toReal g) x = 0) → S.Nonempty → ConstOn S B →
      fourier (ind (deriv j (toReal g))) S = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro κ _ _ g j y B S hSn hg hy hyj hB hjB hyB hvan hSne hconst
  obtain ⟨a, haS, b, hbS, hab, hlink⟩ := exists_linked_of_constOn hB hconst hSne
  have haE : a ∈ eqIdx B := mem_eqIdx.mpr ⟨b, Ne.symm hab, hlink⟩
  have hbE : b ∈ eqIdx B := mem_eqIdx.mpr ⟨a, hab, hlink.symm⟩
  have hja : j ≠ a := fun h => hjB (h ▸ haE)
  have hjb : j ≠ b := fun h => hjB (h ▸ hbE)
  have hya : y ≠ a := fun h => hyB (h ▸ haE)
  have hyb : y ≠ b := fun h => hyB (h ▸ hbE)
  obtain ⟨x₀, hx₀⟩ := hB.1
  set ε := x₀ a * x₀ b with hε
  have hBε : ∀ x ∈ B, x a * x b = ε := fun x hx => hlink x hx x₀ hx₀
  have hyV : y ∈ onlyOn g a b ε := mem_onlyOn_of_vanish g hab hya hyb hy hvan hBε
  have hc0 : eqCount (supp (deriv j (toReal g))) = 0 := Nat.le_zero.mp (hc ▸ hg.eqCount_le)
  have hnl := not_linked_of_eqCount_eq_zero hc0 hab
  have hneV : (onlyOn g a b 1).Nonempty ∨ (onlyOn g a b (-1)).Nonempty := by
    rcases Int.units_eq_one_or ε with h | h
    · exact Or.inl ⟨y, h ▸ hyV⟩
    · exact Or.inr ⟨y, h ▸ hyV⟩
  obtain ⟨hpair, hGopt⟩ := dbl_setup hg hab hja hjb hnl hneV
  set T := S \ {a, b} with hT
  have hTa : a ∉ T := by simp [hT]
  have hTb : b ∉ T := by simp [hT]
  have hS_eq : S = insert a (insert b T) := by
    ext c
    simp only [hT, mem_insert, mem_sdiff, mem_singleton, not_or]
    constructor
    · intro hc
      by_cases hca : c = a
      · exact Or.inl hca
      · by_cases hcb : c = b
        · exact Or.inr (Or.inl hcb)
        · exact Or.inr (Or.inr ⟨hc, hca, hcb⟩)
    · rintro (rfl | rfl | ⟨hc, -⟩)
      · exact haS
      · exact hbS
      · exact hc
  by_cases hTe : T = ∅
  · have : S = {a, b} := by rw [hS_eq, hTe]; simp
    rw [this]
    exact hpair
  have hTne : T.Nonempty := nonempty_iff_ne_empty.mpr hTe
  have hTcard : T.card < n := by
    have h1 : S.card = T.card + 2 := by
      rw [hS_eq, card_insert_of_notMem (by simp [hab, hTa]), card_insert_of_notMem hTb]
    omega
  have hTconst : ConstOn T B := by
    have hsd : symmDiff S {a, b} = T := by
      ext c
      simp only [mem_symmDiff, hT, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · rcases h1 with rfl | rfl
          · exact absurd haS h2
          · exact absurd hbS h2
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h1, h2⟩
    rw [← hsd]
    exact hconst.symmDiff ((constOn_pair_iff hab).mpr hlink)
  have h1 : fourier (ind (deriv j (toReal g))) T = 0 :=
    ih T.card hTcard g j y B T rfl hg hy hyj hB hjB hyB hvan hTne hTconst
  set V := onlyOn g a b ε with hV
  have haV : a ∉ V := notMem_onlyOn_left g a b ε
  have hbV : b ∉ V := notMem_onlyOn_right g a b ε
  have hjV : j ∉ V := notMem_onlyOn_of_not_linked hab hja hjb hnl ε
  have hG := hGopt ε
  have hyG : (Sum.inl y : κ ⊕ V) ∈ relSet (dbl a b ε V g) :=
    (inl_mem_relSet_dbl_of_ne g hab ε haV hbV hya hyb).mpr (onlyOn_subset g a b ε hyV)
  have hderiv : deriv (Sum.inl j) (toReal (dbl a b ε V g)) = dbl a b ε V (deriv j (toReal g)) := by
    rw [toReal_dbl, deriv_dbl_inl _ ε _ hja hjb hjV]
  have hyjG : (Sum.inl y : κ ⊕ V) ∉ rel (deriv (Sum.inl j) (toReal (dbl a b ε V g))) := by
    rw [hderiv]
    intro h
    exact hyj (mem_rel_of_mem_rel_onSide _ ε hya hyb
      (mem_rel_onSide_of_inl _ hab ε haV hbV hya hyb h))
  have h2 := ih T.card hTcard (dbl a b ε V g) (Sum.inl j) (Sum.inl y) (liftB V B)
    (T.map Function.Embedding.inl) (card_map _) hG hyG hyjG (isFlat_liftB V hB)
    (inl_notMem_eqIdx_liftB hB.1 hjB) (inl_notMem_eqIdx_liftB hB.1 hyB)
    (deriv_dbl_vanish g ε haV hbV hyV hvan) (hTne.map) (constOn_liftB hTconst)
  rw [hderiv, ind_dbl] at h2
  rw [hS_eq]
  by_cases hTV : Disjoint T V
  · rw [fourier_dbl_of_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left (sgn_ne_zero ε)
  · rw [fourier_dbl_of_not_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    have h3 : sgn ε * fourier (ind (deriv j (toReal g))) (insert a (insert b T)) = 0 := by
      linarith
    exact (mul_eq_zero.mp h3).resolve_left (sgn_ne_zero ε)

/-- **Lemma 6, first assertion, consequence for `c = 0`.** If `D_y g` vanishes off a flat `B`
not using `j, y`, then `B` meets `{D_j g ≠ 0}`. -/
theorem exists_mem_supp_c0 (hc : cfg.cval = 0) (hg : IsOpt cfg g j) {y : κ} (hy : y ∈ relSet g)
    (hyj : y ∉ rel (deriv j (toReal g))) {B : Finset (κ → ℤˣ)} (hB : IsFlat B)
    (hjB : j ∉ eqIdx B) (hyB : y ∉ eqIdx B) (hvan : ∀ x, x ∉ B → deriv y (toReal g) x = 0) :
    ∃ x ∈ B, deriv j (toReal g) x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set φ := ind (deriv j (toReal g)) with hφ
  set ψ : (κ → ℤˣ) → ℝ := fun x => if x ∈ B then 1 else 0 with hψ
  have hlhs : ∑ x, φ x * ψ x = 0 := sum_eq_zero fun x _ => by
    by_cases hx : x ∈ B
    · simp [hφ, ind, hcon x hx]
    · simp [hψ, hx]
  have hrhs : ∑ S, fourier φ S * fourier ψ S = fourier φ ∅ * fourier ψ ∅ := by
    refine sum_eq_single ∅ (fun S _ hS => ?_) (fun h => absurd (mem_univ _) h)
    by_cases hcS : ConstOn S B
    · rw [hφ, fourier_ind_eq_zero_c0 hc S.card g j y B S rfl hg hy hyj hB hjB hyB hvan
        (nonempty_iff_ne_empty.mpr hS) hcS, zero_mul]
    · have hsum : ∑ x, ψ x * chi S x = ∑ x ∈ B, chi S x := by
        simp only [hψ, ite_mul, one_mul, zero_mul]
        rw [sum_ite_mem, univ_inter]
      have hψS : fourier ψ S = 0 := by
        rw [fourier, hsum, sum_chi_eq_zero_of_not_constOn hB hcS, mul_zero]
      rw [hψS, mul_zero]
  have h := sum_mul_eq φ ψ
  rw [hlhs, hrhs] at h
  obtain ⟨x₁, hx₁⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
  obtain ⟨x₀, hx₀⟩ := hB.1
  have hφ0 : 0 < fourier φ ∅ := by
    rw [fourier]
    refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ φ x * chi ∅ x := fun x _ => by
      simp only [hφ, ind, chi_empty, mul_one]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₁))
    simp [hφ, ind, hx₁]
  have hψ0 : 0 < fourier ψ ∅ := by
    rw [fourier]
    refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ ψ x * chi ∅ x := fun x _ => by
      simp only [hψ, chi_empty, mul_one]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₀))
    simp [hψ, hx₀]
  have := mul_pos (two_pow_card_pos (ι := κ)) (mul_pos hφ0 hψ0)
  rw [← h] at this
  exact lt_irrefl 0 this

/-- The indices of the equations of `A` are relevant on both sides of `x_a x_b`. -/
lemma notMem_onlyOn_of_mem_eqIdx {a b : κ} (hja : j ≠ a) (hjb : j ≠ b)
    (hnl : ¬ Linked (supp (deriv j (toReal g))) a b) (ε : ℤˣ) {p : κ}
    (hp : p ∈ eqIdx (supp (deriv j (toReal g)))) : p ∉ onlyOn g a b ε := by
  by_cases hpa : p = a
  · rw [hpa]
    exact notMem_onlyOn_left g a b ε
  by_cases hpb : p = b
  · rw [hpb]
    exact notMem_onlyOn_right g a b ε
  obtain ⟨q, hqp, hl⟩ := mem_eqIdx.mp hp
  obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl (-ε)
  have hfl : deriv j (toReal g) (flip p x) = 0 := by
    by_contra h
    have := hl _ (mem_supp.mpr h) _ hx
    rw [flip_at_self, flip_at_ne hqp, neg_mul] at this
    exact units_ne_neg_self _ this.symm
  have hne : deriv j (toReal g) (flip p x) ≠ deriv j (toReal g) x := by
    rw [hfl]
    exact (mem_supp.mp hx).symm
  have hrel : p ∈ relSet (onSide a b (-ε) g) :=
    rel_onSide_deriv_subset g hja hjb (-ε) (mem_rel_onSide_of_flip _ hpa hpb hxε hne)
  simp only [onlyOn, mem_sdiff]
  exact fun h => h.1.2 hrel

/-- **The doubled flat.** For an optimal pair with `c` equations and `a, b` not linked, the
doubled derivative again has `c` equations, and a character of old indices avoiding `a, b` which
is constant on the new flat gives `w_T` or `w_T x_a x_b` constant on `A`. -/
theorem dbl_flat (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) {a b : κ} (hab : a ≠ b)
    (hja : j ≠ a) (hjb : j ≠ b) (hnl : ¬ Linked (supp (deriv j (toReal g))) a b) (ε : ℤˣ)
    (hG : IsOpt cfg (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j)) :
    eqCount (supp (deriv (Sum.inl j) (toReal (dbl a b ε (onlyOn g a b ε) g)))) = cfg.cval ∧
    ∀ T : Finset κ, a ∉ T → b ∉ T →
      ConstOn (T.map Function.Embedding.inl)
        (hull (supp (deriv (Sum.inl j) (toReal (dbl a b ε (onlyOn g a b ε) g))))) →
      ConstOn T (hull (supp (deriv j (toReal g)))) ∨
        ConstOn (insert a (insert b T)) (hull (supp (deriv j (toReal g)))) := by
  have haV : a ∉ onlyOn g a b ε := notMem_onlyOn_left g a b ε
  have hbV : b ∉ onlyOn g a b ε := notMem_onlyOn_right g a b ε
  have hjV : j ∉ onlyOn g a b ε := notMem_onlyOn_of_not_linked hab hja hjb hnl ε
  have hderiv : deriv (Sum.inl j) (toReal (dbl a b ε (onlyOn g a b ε) g)) =
      dbl a b ε (onlyOn g a b ε) (deriv j (toReal g)) := by
    rw [toReal_dbl, deriv_dbl_inl _ ε _ hja hjb hjV]
  have hle : eqCount (supp (dbl a b ε (onlyOn g a b ε) (deriv j (toReal g)))) ≤ cfg.cval := by
    have := hG.eqCount_le
    rwa [hderiv] at this
  rw [hderiv]
  set V := onlyOn g a b ε with hV
  set φ := deriv j (toReal g) with hφ
  have hXne : (supp φ).Nonempty := by
    obtain ⟨x, hx, -⟩ := exists_side_of_not_linked hnl ε
    exact ⟨x, hx⟩
  have hlift : ∀ z ∈ (hull (supp φ)).filter (fun x => x a * x b = ε),
      (Sum.elim z (fun _ => (1 : ℤˣ)) : κ ⊕ V → ℤˣ) ∈ supp (dbl a b ε V (indS (hull (supp φ)))) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
    refine mem_supp_dbl_iff.mpr ?_
    rw [supp_indS, dpt, if_pos (by simpa using hz2)]
    simpa using hz1
  have hX'ne : (supp (dbl a b ε V φ)).Nonempty := by
    obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl ε
    refine ⟨Sum.elim x (fun _ => (1 : ℤˣ)), mem_supp_dbl_iff.mpr ?_⟩
    rw [dpt, if_pos (by simpa using hxε)]
    simpa using hx
  have hsub := hull_supp_dbl_subset
    (fun p hp => notMem_onlyOn_of_mem_eqIdx (g := g) hja hjb hnl ε hp) hX'ne
  set L := supp (dbl a b ε V (indS (hull (supp φ)))) with hL
  have hLcard : L.card * 2 ^ cfg.cval = 2 ^ Fintype.card (κ ⊕ V) := by
    have h1 := card_supp_dbl (indS (hull (supp φ))) hab ε haV hbV
    rw [supp_indS] at h1
    have h2 := card_hull_side_mul_two hnl ε
    have h3 := card_hull_mul hXne
    rw [heq] at h3
    have h1' : L.card = 2 ^ V.card * (hull (supp φ)).card := by
      have : (L.card : ℝ) = 2 ^ V.card * (hull (supp φ)).card := by
        rw [h1, ← h2]
        push_cast
        ring
      exact_mod_cast this
    rw [h1', mul_assoc, h3, Fintype.card_sum, Fintype.card_coe, pow_add, mul_comm]
  have hX'card := card_hull_mul hX'ne
  have hcard_le : L.card ≤ (hull (supp (dbl a b ε V φ))).card := by
    have : L.card * 2 ^ eqCount (supp (dbl a b ε V φ)) ≤
        (hull (supp (dbl a b ε V φ))).card * 2 ^ eqCount (supp (dbl a b ε V φ)) := by
      rw [hX'card, ← hLcard]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hle)
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have hEq : hull (supp (dbl a b ε V φ)) = L := eq_of_subset_of_card_le hsub hcard_le
  refine ⟨?_, fun T haT hbT hT => ?_⟩
  · have h1 : L.card * 2 ^ eqCount (supp (dbl a b ε V φ)) = L.card * 2 ^ cfg.cval := by
      rw [← hEq] at hLcard ⊢
      rw [hX'card, hLcard]
    have hLpos : 0 < L.card := by
      rw [← hEq]
      exact card_pos.mpr (hX'ne.mono (subset_hull _))
    exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left hLpos h1)
  · refine constOn_or_of_side (isFlat_hull hXne) hab (by rwa [linked_hull_iff hXne]) ε haT hbT ?_
    have hchi : ∀ z : κ → ℤˣ, chi (T.map Function.Embedding.inl)
        (Sum.elim z (fun _ => (1 : ℤˣ)) : κ ⊕ V → ℤˣ) = chi T z := by
      intro z
      simp [chi, prod_map]
    intro x hx x' hx'
    have := hT _ (hEq ▸ hlift x hx) _ (hEq ▸ hlift x' hx')
    rwa [hchi, hchi] at this

/-- **Lemma 6, first assertion.** If `D_y g` vanishes off a flat `B` not using `j, y`, then
`𝔼 I χ_S = 0` for every mask whose character is constant on `B` but not on `A`, where `I` is the
indicator of `{D_j g ≠ 0}` and `A` its hull. -/
theorem fourier_ind_eq_zero (n : ℕ) :
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j y : κ)
      (B : Finset (κ → ℤˣ)) (S : Finset κ), S.card = n → IsOpt cfg g j →
      eqCount (supp (deriv j (toReal g))) = cfg.cval → y ∈ relSet g →
      y ∉ rel (deriv j (toReal g)) → IsFlat B → j ∉ eqIdx B → y ∉ eqIdx B →
      (∀ x, x ∉ B → deriv y (toReal g) x = 0) → ConstOn S B →
      ¬ ConstOn S (hull (supp (deriv j (toReal g)))) →
      fourier (ind (deriv j (toReal g))) S = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro κ _ _ g j y B S hSn hg heq hy hyj hB hjB hyB hvan hconst hnA
  have hSne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hnA fun x _ x' _ => by rw [chi_empty, chi_empty]
  obtain ⟨a, haS, b, hbS, hab, hlink⟩ := exists_linked_of_constOn hB hconst hSne
  have haE : a ∈ eqIdx B := mem_eqIdx.mpr ⟨b, Ne.symm hab, hlink⟩
  have hbE : b ∈ eqIdx B := mem_eqIdx.mpr ⟨a, hab, hlink.symm⟩
  have hja : j ≠ a := fun h => hjB (h ▸ haE)
  have hjb : j ≠ b := fun h => hjB (h ▸ hbE)
  have hya : y ≠ a := fun h => hyB (h ▸ haE)
  have hyb : y ≠ b := fun h => hyB (h ▸ hbE)
  obtain ⟨x₀, hx₀⟩ := hB.1
  set ε := x₀ a * x₀ b with hε
  have hBε : ∀ x ∈ B, x a * x b = ε := fun x hx => hlink x hx x₀ hx₀
  have hyV : y ∈ onlyOn g a b ε := mem_onlyOn_of_vanish g hab hya hyb hy hvan hBε
  set T := S \ {a, b} with hT
  have hTa : a ∉ T := by simp [hT]
  have hTb : b ∉ T := by simp [hT]
  have hS_eq : S = insert a (insert b T) := by
    ext c
    simp only [hT, mem_insert, mem_sdiff, mem_singleton, not_or]
    constructor
    · intro hc
      by_cases hca : c = a
      · exact Or.inl hca
      · by_cases hcb : c = b
        · exact Or.inr (Or.inl hcb)
        · exact Or.inr (Or.inr ⟨hc, hca, hcb⟩)
    · rintro (rfl | rfl | ⟨hc, -⟩)
      · exact haS
      · exact hbS
      · exact hc
  have hTcard : T.card < n := by
    have h1 : S.card = T.card + 2 := by
      rw [hS_eq, card_insert_of_notMem (by simp [hab, hTa]), card_insert_of_notMem hTb]
    omega
  have hsd : symmDiff S {a, b} = T := by
    ext c
    simp only [mem_symmDiff, hT, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · rcases h1 with rfl | rfl
        · exact absurd haS h2
        · exact absurd hbS h2
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h1, h2⟩
  have hSsd : symmDiff T {a, b} = S := by
    rw [← hsd, symmDiff_symmDiff_cancel_right]
  have hTconst : ConstOn T B := by
    rw [← hsd]
    exact hconst.symmDiff ((constOn_pair_iff hab).mpr hlink)
  have hXne : (supp (deriv j (toReal g))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
    exact ⟨x, mem_supp.mpr hx⟩
  by_cases hlX : Linked (supp (deriv j (toReal g))) a b
  · -- the product `x_a x_b` is constant on `A`
    have hpairA : ConstOn {a, b} (hull (supp (deriv j (toReal g)))) :=
      (constOn_pair_iff hab).mpr ((linked_hull_iff hXne).mpr hlX)
    have hTnA : ¬ ConstOn T (hull (supp (deriv j (toReal g)))) := by
      intro h
      apply hnA
      rw [← hSsd]
      exact h.symmDiff hpairA
    have h1 := ih T.card hTcard g j y B T rfl hg heq hy hyj hB hjB hyB hvan hTconst hTnA
    obtain ⟨x₁, hx₁⟩ := hXne
    have hτ : ∀ x, deriv j (toReal g) x ≠ 0 → chi {a, b} x = sgn (x₁ a * x₁ b) := fun x hx => by
      rw [chi_pair hab, hlX x (mem_supp.mpr hx) x₁ hx₁]
    rw [← hSsd, symmDiff_comm, fourier_ind_symmDiff _ {a, b} T _ hτ, h1, mul_zero]
  have hneV : (onlyOn g a b 1).Nonempty ∨ (onlyOn g a b (-1)).Nonempty := by
    rcases Int.units_eq_one_or ε with h | h
    · exact Or.inl ⟨y, h ▸ hyV⟩
    · exact Or.inr ⟨y, h ▸ hyV⟩
  obtain ⟨hpair, hGopt⟩ := dbl_setup hg hab hja hjb hlX hneV
  by_cases hTA : ConstOn T (hull (supp (deriv j (toReal g))))
  · -- `w_T` is constant on `A`: use `𝔼 I χ_{ab} = 0`
    obtain ⟨x₁, hx₁⟩ := hXne
    have hτ : ∀ x, deriv j (toReal g) x ≠ 0 → chi T x = chi T x₁ := fun x hx =>
      hTA x (subset_hull _ (mem_supp.mpr hx)) x₁ (subset_hull _ hx₁)
    rw [← hSsd, fourier_ind_symmDiff _ T {a, b} _ hτ, hpair, mul_zero]
  have h1 : fourier (ind (deriv j (toReal g))) T = 0 :=
    ih T.card hTcard g j y B T rfl hg heq hy hyj hB hjB hyB hvan hTconst hTA
  have hG := hGopt ε
  obtain ⟨heq', hflat⟩ := dbl_flat heq hab hja hjb hlX ε hG
  set V := onlyOn g a b ε with hV
  have haV : a ∉ V := notMem_onlyOn_left g a b ε
  have hbV : b ∉ V := notMem_onlyOn_right g a b ε
  have hjV : j ∉ V := notMem_onlyOn_of_not_linked hab hja hjb hlX ε
  have hyG : (Sum.inl y : κ ⊕ V) ∈ relSet (dbl a b ε V g) :=
    (inl_mem_relSet_dbl_of_ne g hab ε haV hbV hya hyb).mpr (onlyOn_subset g a b ε hyV)
  have hderiv : deriv (Sum.inl j) (toReal (dbl a b ε V g)) = dbl a b ε V (deriv j (toReal g)) := by
    rw [toReal_dbl, deriv_dbl_inl _ ε _ hja hjb hjV]
  have hyjG : (Sum.inl y : κ ⊕ V) ∉ rel (deriv (Sum.inl j) (toReal (dbl a b ε V g))) := by
    rw [hderiv]
    intro h
    exact hyj (mem_rel_of_mem_rel_onSide _ ε hya hyb
      (mem_rel_onSide_of_inl _ hab ε haV hbV hya hyb h))
  have hT'nA : ¬ ConstOn (T.map Function.Embedding.inl)
      (hull (supp (deriv (Sum.inl j) (toReal (dbl a b ε V g))))) := by
    intro h
    rcases hflat T hTa hTb h with h' | h'
    · exact hTA h'
    · apply hnA
      rw [hS_eq]
      exact h'
  have h2 := ih T.card hTcard (dbl a b ε V g) (Sum.inl j) (Sum.inl y) (liftB V B)
    (T.map Function.Embedding.inl) (card_map _) hG heq' hyG hyjG (isFlat_liftB V hB)
    (inl_notMem_eqIdx_liftB hB.1 hjB) (inl_notMem_eqIdx_liftB hB.1 hyB)
    (deriv_dbl_vanish g ε haV hbV hyV hvan) (constOn_liftB hTconst) hT'nA
  rw [hderiv, ind_dbl] at h2
  rw [hS_eq]
  by_cases hTV : Disjoint T V
  · rw [fourier_dbl_of_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left (sgn_ne_zero ε)
  · rw [fourier_dbl_of_not_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    have h3 : sgn ε * fourier (ind (deriv j (toReal g))) (insert a (insert b T)) = 0 := by
      linarith
    exact (mul_eq_zero.mp h3).resolve_left (sgn_ne_zero ε)

lemma fourier_indS_empty_pos {A : Finset (κ → ℤˣ)} (hA : A.Nonempty) : 0 < fourier (indS A) ∅ := by
  rw [fourier]
  refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
  obtain ⟨x₀, hx₀⟩ := hA
  have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ indS A x * chi ∅ x := fun x _ => by
    simp only [indS, chi_empty, mul_one]
    split_ifs <;> norm_num
  refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₀))
  simp [indS, hx₀]

lemma fourier_indS_of_not_constOn {A : Finset (κ → ℤˣ)} (hA : IsFlat A) {S : Finset κ}
    (hS : ¬ ConstOn S A) : fourier (indS A) S = 0 := by
  have hsum : ∑ x, indS A x * chi S x = ∑ x ∈ A, chi S x := by
    simp only [indS, ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
  rw [fourier, hsum, sum_chi_eq_zero_of_not_constOn hA hS, mul_zero]

lemma symmDiff_empty' (S : Finset κ) : symmDiff S (∅ : Finset κ) = S := by
  ext c
  simp [mem_symmDiff]

/-- **Lemma 6, first assertion, consequence.** If `D_y g` vanishes off a flat `B` not using
`j, y` and `B` meets `A`, then `B` meets `{D_j g ≠ 0}`: indeed `𝔼(I 1_B) = (𝔼 I) P(B | A)`. -/
theorem exists_mem_supp (hg : IsOpt cfg g j)
    (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) {y : κ} (hy : y ∈ relSet g)
    (hyj : y ∉ rel (deriv j (toReal g))) {B : Finset (κ → ℤˣ)} (hB : IsFlat B)
    (hjB : j ∉ eqIdx B) (hyB : y ∉ eqIdx B) (hvan : ∀ x, x ∉ B → deriv y (toReal g) x = 0)
    (hAB : ∃ x ∈ B, x ∈ hull (supp (deriv j (toReal g)))) :
    ∃ x ∈ B, deriv j (toReal g) x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hXne : (supp (deriv j (toReal g))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
    exact ⟨x, mem_supp.mpr hx⟩
  have hAflat := isFlat_hull hXne
  set A := hull (supp (deriv j (toReal g))) with hA
  set φ := ind (deriv j (toReal g)) with hφ
  have hlhs : ∑ x, φ x * indS B x = 0 := sum_eq_zero fun x _ => by
    by_cases hx : x ∈ B
    · simp [hφ, ind, hcon x hx]
    · simp [indS, hx]
  obtain ⟨x₁, hx₁⟩ := hXne
  have hα0 := fourier_indS_empty_pos hAflat.1
  have hφ0 : 0 < fourier φ ∅ := by
    rw [fourier]
    refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ φ x * chi ∅ x := fun x _ => by
      simp only [hφ, ind, chi_empty, mul_one]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₁))
    simp [hφ, ind, mem_supp.mp hx₁]
  have hindA : ind (indS A) = indS A := funext fun x => by
    by_cases hx : x ∈ A <;> simp [ind, indS, hx]
  have hkey : ∀ S, fourier φ S * fourier (indS B) S =
      (fourier φ ∅ / fourier (indS A) ∅) * (fourier (indS A) S * fourier (indS B) S) := by
    intro S
    by_cases hSA : ConstOn S A
    · have h1 := fourier_ind_symmDiff (deriv j (toReal g)) S ∅ (chi S x₁) fun x hx =>
        hSA x (subset_hull _ (mem_supp.mpr hx)) x₁ (subset_hull _ hx₁)
      have h2 := fourier_ind_symmDiff (indS A) S ∅ (chi S x₁) fun x hx =>
        hSA x (by by_contra h; simp [indS, h] at hx) x₁ (subset_hull _ hx₁)
      rw [symmDiff_empty'] at h1 h2
      rw [hindA] at h2
      rw [hφ, h1, h2]
      field_simp
    · rw [fourier_indS_of_not_constOn hAflat hSA, zero_mul, mul_zero]
      by_cases hSB : ConstOn S B
      · rw [hφ, fourier_ind_eq_zero S.card g j y B S rfl hg heq hy hyj hB hjB hyB hvan hSB hSA,
          zero_mul]
      · rw [fourier_indS_of_not_constOn hB hSB, mul_zero]
  have h := sum_mul_eq φ (indS B)
  have h' := sum_mul_eq (indS A) (indS B)
  rw [sum_congr rfl fun S _ => hkey S, ← mul_sum] at h
  have hαψ : 0 < ∑ x, indS A x * indS B x := by
    obtain ⟨x₂, hx₂B, hx₂A⟩ := hAB
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ indS A x * indS B x := fun x _ => by
      simp only [indS]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₂))
    simp [indS, hx₂A, hx₂B]
  have hpos : 0 < ∑ x, φ x * indS B x := by
    rw [h, mul_left_comm, ← h']
    exact mul_pos (div_pos hφ0 hα0) hαψ
  linarith

/-- **Lemma 6, second assertion, from the first.** A relevant variable outside `{j} ∪ R(D_j g)`
contributes at least `5/4` in expectation to `2^d w_y` of the sections over `R(D_j g)`, provided
every flat `B` not using `j, y` off which `D_y g` vanishes meets `{D_j g ≠ 0}`. -/
theorem weight_bound_of_key (hS : Setting k) (hg : IsOpt cfg g j) {y : κ}
    (hy : y ∈ exterior g j)
    (hkey : ∀ B : Finset (κ → ℤˣ), IsFlat B → j ∉ eqIdx B → y ∉ eqIdx B →
      (∀ x, x ∉ B → deriv y (toReal g) x = 0) → ∃ x ∈ B, deriv j (toReal g) x ≠ 0) :
    5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := by
  have hyrel : y ∈ relSet g := by
    simp only [exterior, mem_sdiff] at hy
    exact hy.1
  have hyj : y ≠ j := by
    simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
    exact hy.2.1
  have hyH : y ∉ nbr g j := by
    simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
    exact hy.2.2
  have hjH : j ∉ nbr g j := fun h => (mem_nbr.mp h).1 rfl
  obtain ⟨a₀, ha₀⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
  have hdegS : ∀ a, DegLE (toReal (sect g (nbr g j) a)) k :=
    degLE_sect g hS.one_le hg.1 j ha₀
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hw0 : ∀ a, 0 ≤ (2 : ℝ) ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := fun a =>
    mul_nonneg (by positivity) (weight_nonneg _ y)
  have hsub : ∀ X : Finset (κ → ℤˣ), ∑ a ∈ X, (2 : ℝ) ^ (k + 1) *
      weight (toReal (sect g (nbr g j) a)) y ≤
        ∑ a, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := fun X =>
    sum_le_sum_of_subset_of_nonneg (subset_univ X) fun a _ _ => hw0 a
  -- a mask of maximal size containing `y` with a nonzero section coefficient
  set 𝒱 := univ.filter fun V : Finset κ => y ∈ V ∧ ∃ a, secCoef g (nbr g j) V a ≠ 0 with h𝒱
  have h𝒱ne : 𝒱.Nonempty := by
    obtain ⟨S₀, hyS₀, hS₀⟩ := (isRel_iff_fourier g y).mp (mem_relSet.mp hyrel)
    refine ⟨S₀ \ nbr g j, mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hyS₀, hyH⟩, ?_⟩⟩
    rw [← fourier_secCoef g (nbr g j) S₀] at hS₀
    exact exists_ne_zero_of_fourier_ne_zero hS₀
  obtain ⟨V, hV, hVmax⟩ := exists_max_image 𝒱 card h𝒱ne
  obtain ⟨hyV, a₁, ha₁⟩ := (mem_filter.mp hV).2
  have hloc_le : ∀ a, localDeg (toReal (sect g (nbr g j) a)) y ≤ V.card := fun a =>
    localDeg_le fun W hyW hW => hVmax W (mem_filter.mpr ⟨mem_univ _, hyW, a, hW⟩)
  have hw_eq : ∀ a, secCoef g (nbr g j) V a ≠ 0 →
      weight (toReal (sect g (nbr g j) a)) y = (1 / 2 : ℝ) ^ V.card := by
    intro a ha
    have hocc : Occurs (toReal (sect g (nbr g j) a)) y := ⟨V, hyV, ha⟩
    rw [weight_of_occurs hocc, le_antisymm (hloc_le a) (le_localDeg hyV ha)]
  have hmk : V.card ≤ k := (le_localDeg hyV ha₁).trans (localDeg_le_of_degLE (hdegS a₁) y)
  have hdegV : DegLE (secCoef g (nbr g j) V) (k + 1 - V.card) := degLE_secCoef g hg.1 _ V
  have h2u : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ V.card = 2 ^ (k + 1 - V.card) := by
    have : k + 1 = (k + 1 - V.card) + V.card := by omega
    rw [this, pow_add, one_div_pow, mul_assoc, mul_one_div_cancel (pow_ne_zero _ two_ne_zero),
      mul_one, Nat.add_sub_cancel]
  set Bset := univ.filter fun a => secCoef g (nbr g j) V a ≠ 0 with hBset
  have ha₁B : a₁ ∈ Bset := mem_filter.mpr ⟨mem_univ _, ha₁⟩
  have hsumB : ∑ a ∈ Bset, (2 : ℝ) ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y =
      (Bset.card : ℝ) * 2 ^ (k + 1 - V.card) := by
    rw [sum_congr rfl fun a ha => by rw [hw_eq a (mem_filter.mp ha).2, h2u], sum_const,
      nsmul_eq_mul]
  rcases support_gap hdegV ha₁ with hmin | hgap
  swap
  · have hgap' : (5 : ℝ) * 2 ^ Fintype.card κ ≤ 4 * (2 ^ (k + 1 - V.card) * Bset.card) := by
      exact_mod_cast hgap
    have := hsub Bset
    rw [hsumB] at this
    linarith
  -- the extremal case: the support of the coefficient is a flat
  have hmin' : (2 : ℝ) ^ (k + 1 - V.card) * Bset.card = 2 ^ Fintype.card κ := by
    exact_mod_cast hmin
  have : Nonempty κ := ⟨j⟩
  have hparV : ∀ a, secCoef g (nbr g j) V (fun l => -a l) ≠ 0 ↔ secCoef g (nbr g j) V a ≠ 0 := by
    intro a
    rw [secCoef_neg g hg.1 (fun S hS => parity_of_maximizer hg.1 hg.2.1 hS)]
    constructor
    · intro h h'
      apply h
      rw [h', mul_zero]
    · intro h
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h
  obtain ⟨c, Bs, ε, rep, C, hC, -, -, -, hφ⟩ := minSupport_structure_of_parity hdegV hmin hparV
  have hmemB : ∀ a, a ∈ Bset ↔ InBlockFlat ∅ c Bs ε a := by
    intro a
    rw [mem_filter, hφ a]
    simp only [mem_univ, true_and]
    constructor
    · intro h
      by_contra h'
      rw [if_neg h'] at h
      exact h rfl
    · intro h
      rw [if_pos h]
      exact mul_ne_zero hC (prod_ne_zero_iff.mpr fun B _ => pow_ne_zero _ (sgn_ne_zero _))
  have hBflat : IsFlat Bset := by
    refine ⟨⟨a₁, ha₁B⟩, Subset.antisymm (fun z hz => ?_) (subset_hull _)⟩
    rw [hmemB]
    refine ⟨fun l hl => absurd hl (notMem_empty l), fun B hB l hl l' hl' => ?_⟩
    have hlink : Linked Bset l l' := by
      intro x hx x' hx'
      have h1 := ((hmemB x).mp hx).2 B hB l hl l' hl'
      have h2 := ((hmemB x').mp hx').2 B hB l hl l' hl'
      rw [units_mul_eq_mul_iff] at h1 h2
      rw [← h1, ← h2]
    have h1 := ((hmemB a₁).mp ha₁B).2 B hB l hl l' hl'
    rw [units_mul_eq_mul_iff] at h1 ⊢
    rw [h1]
    exact (mem_hull.mp hz l l' hlink a₁ ha₁B).symm
  have hE : ∀ p, p ∈ eqIdx Bset → p ∈ nbr g j := by
    intro p hp
    by_contra hpH
    obtain ⟨q, hqp, hl⟩ := mem_eqIdx.mp hp
    have hfl : flip p a₁ ∈ Bset := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [secCoef_congr g _ V (a' := a₁) (fun l hl => flip_at_ne (fun h : l = p => hpH (h ▸ hl)) a₁)]
      exact ha₁
    have := hl _ hfl _ ha₁B
    rw [flip_at_self, flip_at_ne hqp, neg_mul] at this
    exact units_ne_neg_self _ this.symm
  have hjE : j ∉ eqIdx Bset := fun h => hjH (hE j h)
  have hyE : y ∉ eqIdx Bset := fun h => hyH (hE y h)
  by_cases hcase : ∀ x, x ∉ Bset → deriv y (toReal g) x = 0
  · exfalso
    obtain ⟨x, hxB, hx⟩ := hkey Bset hBflat hjE hyE hcase
    have h0 : secCoef g (nbr g j) V x = 0 := by
      rw [secCoef, fourier_sect_active g j hx V, if_neg]
      intro hVj
      rw [hVj, mem_singleton] at hyV
      exact hyj hyV
    exact (mem_filter.mp hxB).2 h0
  push Not at hcase
  obtain ⟨x₀, hx₀B, hx₀⟩ := hcase
  -- a violated equation
  have hx₀hull : x₀ ∉ hull Bset := by
    rw [hBflat.2]
    exact hx₀B
  rw [mem_hull] at hx₀hull
  push Not at hx₀hull
  obtain ⟨p, q, hpq, x₁, hx₁, hne⟩ := hx₀hull
  have hpq' : p ≠ q := by
    intro h
    apply hne
    rw [h, Int.units_mul_self, Int.units_mul_self]
  have hpH : p ∈ nbr g j := hE p (mem_eqIdx.mpr ⟨q, Ne.symm hpq', hpq⟩)
  have hqH : q ∈ nbr g j := hE q (mem_eqIdx.mpr ⟨p, hpq', hpq.symm⟩)
  have hyp : y ≠ p := fun h => hyH (h ▸ hpH)
  have hyq : y ≠ q := fun h => hyH (h ▸ hqH)
  set σ := x₁ p * x₁ q with hσ
  have hσB : ∀ x ∈ Bset, x p * x q = σ := fun x hx => hpq x hx x₁ hx₁
  have hx₀σ : x₀ p * x₀ q = -σ := Int.units_ne_iff_eq_neg.mp hne
  -- the restriction to the side `x_p x_q = -σ`
  set g' := onSide p q (-σ) (toReal g) with hg'
  have hdeg' : DegLE g' (k + 1) := hg.1.comp_of_degLE_chi _ (degLE_chi_update p q (-σ))
  have hyrel' : y ∈ rel g' := by
    have h1 := (deriv_ne_zero_iff_flip g y x₀).mp hx₀
    have hside : flip y x₀ p * flip y x₀ q = -σ := by
      rw [flip_at_ne (Ne.symm hyp), flip_at_ne (Ne.symm hyq), hx₀σ]
    refine mem_rel_of_flip (x := x₀) ?_
    rw [hg', onSide_of_mul_eq _ hside, onSide_of_mul_eq _ hx₀σ]
    intro h
    exact h1 (sgn_injective h)
  have hwy : (1 / 2 : ℝ) ^ (k + 1) ≤ weight g' y := by
    rw [weight_of_occurs (mem_rel_iff_occurs.mp hyrel')]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (localDeg_le_of_degLE hdeg' y)
  have hres := weight_le_avg_restrict g' (nbr g j) hyH
  have hsect : ∀ a, (fun x => g' (glue (nbr g j) a x)) =
      toReal (sect g (nbr g j) (Function.update a p (-σ * a q))) := by
    intro a
    funext x
    rw [hg', toReal_sect]
    simp only [onSide]
    rw [glue_eqOn _ a x q hqH, glue_update_of_mem hpH]
  simp only [hsect] at hres
  have hτ : ∑ a, weight (toReal (sect g (nbr g j) (Function.update a p (-σ * a q)))) y =
      2 * ∑ a ∈ univ.filter (fun a : κ → ℤˣ => a p * a q = -σ),
        weight (toReal (sect g (nbr g j) a)) y :=
    sum_update_side (fun a => weight (toReal (sect g (nbr g j) a)) y) hpq' (-σ)
  rw [hτ] at hres
  have hdisj : Disjoint Bset (univ.filter fun a : κ → ℤˣ => a p * a q = -σ) := by
    rw [disjoint_left]
    intro a ha ha'
    have h1 := hσB a ha
    rw [(mem_filter.mp ha').2] at h1
    exact units_ne_neg_self σ h1.symm
  have hunion := hsub (Bset ∪ univ.filter fun a : κ → ℤˣ => a p * a q = -σ)
  rw [sum_union hdisj, hsumB, ← mul_sum] at hunion
  have hkey : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ Fintype.card κ ≤
      2 * ∑ a ∈ univ.filter (fun a : κ → ℤˣ => a p * a q = -σ),
        weight (toReal (sect g (nbr g j) a)) y :=
    (mul_le_mul_of_nonneg_right hwy hpos.le).trans hres
  have h2d : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have h3 : (2 : ℝ) ^ Fintype.card κ ≤ 2 * (2 ^ (k + 1) *
      ∑ a ∈ univ.filter (fun a : κ → ℤˣ => a p * a q = -σ),
        weight (toReal (sect g (nbr g j) a)) y) := by
    have := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1))
    rw [← mul_assoc, h2d, one_mul] at this
    linarith
  rw [mul_comm (Bset.card : ℝ), hmin'] at hunion
  linarith

lemma notMem_rel_deriv_of_exterior {y : κ} (hy : y ∈ exterior g j) :
    y ∈ relSet g ∧ y ∉ rel (deriv j (toReal g)) := by
  simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
  refine ⟨hy.1, ?_⟩
  rw [rel_deriv_eq_nbr]
  exact hy.2.2

/-- **Lemma 6, second assertion, for `c = 0`.** -/
theorem weight_bound_c0 (hS : Setting k) (hc : cfg.cval = 0) (hg : IsOpt cfg g j) {y : κ}
    (hy : y ∈ exterior g j) :
    5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := by
  obtain ⟨hyrel, hyj⟩ := notMem_rel_deriv_of_exterior hy
  exact weight_bound_of_key hS hg hy fun B hB hjB hyB hvan =>
    exists_mem_supp_c0 hc hg hyrel hyj hB hjB hyB hvan

/-- **Lemma 6, second assertion.** If `y ∉ {j} ∪ R(D_j g)` is relevant for the restriction of `g`
to `A`, fixing `R(D_j g)` gives an expectation of at least `5/4` for `2^d w_y`. -/
theorem weight_bound (hS : Setting k) (hg : IsOpt cfg g j)
    (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) {y : κ} (hy : y ∈ exterior g j)
    (hyA : ∃ x ∈ hull (supp (deriv j (toReal g))), deriv y (toReal g) x ≠ 0) :
    5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := by
  obtain ⟨hyrel, hyj⟩ := notMem_rel_deriv_of_exterior hy
  refine weight_bound_of_key hS hg hy fun B hB hjB hyB hvan =>
    exists_mem_supp hg heq hyrel hyj hB hjB hyB hvan ?_
  obtain ⟨x, hxA, hx⟩ := hyA
  refine ⟨x, ?_, hxA⟩
  by_contra hxB
  exact hx (hvan x hxB)

/-- **The count for `c = 0`.** `5 (N - h - 1) ≤ 8 R_k (1 - r / 2^k)` with `h = |R(D_i f)|`. -/
theorem count_c0 (hS : Setting k) (hc : cfg.cval = 0) :
    5 * ((R (k + 1) : ℝ) - (nbr cfg.f cfg.i).card - 1) ≤ 8 * R k * (1 - cfg.rval / 2 ^ k) := by
  have hg := isOpt_self cfg
  set n := Fintype.card (Fin cfg.n) with hn
  have hpos : (0 : ℝ) < 2 ^ n := two_pow_card_pos
  have hY : ((exterior cfg.f cfg.i).card : ℝ) + (nbr cfg.f cfg.i).card + 1 = R (k + 1) := by
    have := card_exterior cfg.f cfg.irel
    rw [cfg.card_rel] at this
    exact_mod_cast this
  obtain ⟨a₀, ha₀⟩ := (isRel_iff_exists_deriv cfg.f cfg.i).mp (mem_relSet.mp cfg.irel)
  -- the upper bound on each section
  have hup : ∀ a : Fin cfg.n → ℤˣ, ∑ y ∈ exterior cfg.f cfg.i,
      weight (toReal (sect cfg.f (nbr cfg.f cfg.i) a)) y ≤
        (R k : ℝ) / 2 ^ k - (R k : ℝ) / 2 ^ k *
          (if deriv cfg.i (toReal cfg.f) a ≠ 0 then 1 else 0) := by
    intro a
    by_cases ha : deriv cfg.i (toReal cfg.f) a ≠ 0
    · rw [if_pos ha, mul_one, sub_self]
      refine le_of_eq (sum_eq_zero fun y hy => weight_sect_active cfg.f cfg.i ha ?_)
      simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
      exact hy.2.1
    · rw [if_neg ha, mul_zero, sub_zero]
      refine le_trans ?_ (potential_le_R _ (degLE_sect cfg.f hS.one_le cfg.deg cfg.i ha₀ a))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => weight_nonneg _ y
  have hact : ∑ a : Fin cfg.n → ℤˣ, (if deriv cfg.i (toReal cfg.f) a ≠ 0 then (1 : ℝ) else 0) =
      cfg.rval / 2 ^ k * 2 ^ n := by
    rw [← natCast_card_filter, Config.rval]
    have : (univ.filter fun a => deriv cfg.i (toReal cfg.f) a ≠ 0) =
        supp (deriv cfg.i (toReal cfg.f)) := rfl
    rw [this, infl]
    field_simp
    rfl
  have hsum : ∑ y ∈ exterior cfg.f cfg.i, ∑ a : Fin cfg.n → ℤˣ,
      (2 : ℝ) ^ (k + 1) * weight (toReal (sect cfg.f (nbr cfg.f cfg.i) a)) y ≤
        2 ^ (k + 1) * ((R k : ℝ) / 2 ^ k * 2 ^ n - (R k : ℝ) / 2 ^ k * (cfg.rval / 2 ^ k * 2 ^ n)) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun a _ => hup a).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, hact, sum_const, card_univ, card_cube, nsmul_eq_mul]
    push_cast
    ring
  have hlow : ((exterior cfg.f cfg.i).card : ℝ) * (5 * 2 ^ n) ≤
      4 * ∑ y ∈ exterior cfg.f cfg.i, ∑ a : Fin cfg.n → ℤˣ,
        (2 : ℝ) ^ (k + 1) * weight (toReal (sect cfg.f (nbr cfg.f cfg.i) a)) y := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => weight_bound_c0 hS hc hg hy
  have hk : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hmain : ((exterior cfg.f cfg.i).card : ℝ) * (5 * 2 ^ n) ≤
      8 * R k * (1 - cfg.rval / 2 ^ k) * 2 ^ n := by
    refine hlow.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans (le_of_eq ?_))
    rw [hk]
    field_simp
    ring
  have h5 : ((exterior cfg.f cfg.i).card : ℝ) * 5 ≤ 8 * R k * (1 - cfg.rval / 2 ^ k) := by
    have := (mul_le_mul_iff_of_pos_right hpos).mp (by linarith [hmain] :
      ((exterior cfg.f cfg.i).card : ℝ) * 5 * 2 ^ n ≤ 8 * R k * (1 - cfg.rval / 2 ^ k) * 2 ^ n)
    exact this
  linarith

/-- With no equations the parameter function is `D_i f` itself. -/
lemma hval_eq_of_cval_eq_zero (hc : cfg.cval = 0) :
    cfg.hval = (nbr cfg.f cfg.i).card := by
  have hE : ∀ a, a ∉ eqIdx cfg.Aset := by
    intro a ha
    rw [Config.Aset, eqIdx_hull cfg.derivSupp_nonempty] at ha
    obtain ⟨b, hba, hl⟩ := mem_eqIdx.mp ha
    exact not_linked_of_eqCount_eq_zero hc (Ne.symm hba) hl
  have hrep : ∀ a, rep cfg.Aset a = a := fun a => rep_eq_self_of_notMem_eqIdx (hE a)
  have hsign : ∀ a, relSign cfg.Aset a = 1 := by
    intro a
    unfold relSign
    split_ifs with h
    · rw [hrep a, Int.units_mul_self]
    · rfl
  have hlift : ∀ x, lift cfg.Aset x = x := fun x => funext fun a => by
    simp only [lift, hsign a, hrep a, one_mul]
  have hu : ∀ x, uFlat cfg.Aset x = 1 := by
    intro x
    unfold uFlat
    have : (univ.filter fun b => rep cfg.Aset b ≠ b) = ∅ :=
      filter_eq_empty_iff.mpr fun b _ => by rw [hrep b]; exact fun h => h rfl
    rw [this, prod_empty]
  have hP : cfg.Pfun = deriv cfg.i (toReal cfg.f) := by
    funext x
    simp only [Config.Pfun, param, hlift, hu, mul_one, Config.deriv1]
  rw [Config.hval, hP, rel_deriv_eq_nbr]

/-- The configuration uses the fewest indices in its equations among all optimal pairs with the
same number of equations. -/
def MinEq (cfg : Config k) : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ), IsOpt cfg g j →
    eqCount (supp (deriv j (toReal g))) = cfg.cval →
    (eqIdx cfg.derivSupp).card ≤ (eqIdx (supp (deriv j (toReal g)))).card

/-- Among the optimal configurations there is one whose equations use the fewest indices. -/
theorem exists_config_minEq (k : ℕ) : ∃ cfg : Config k, MinEq cfg := by
  classical
  obtain ⟨cfg₀⟩ := nonempty_config k
  let Q : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), IsOpt cfg₀ g j ∧
      eqCount (supp (deriv j (toReal g))) = cfg₀.cval ∧
      (eqIdx (supp (deriv j (toReal g)))).card = m
  have hQ : ∃ m, Q m := ⟨_, Fin cfg₀.n, inferInstance, inferInstance, cfg₀.f, cfg₀.i,
    isOpt_self cfg₀, rfl, rfl⟩
  obtain ⟨κ, _, _, g, j, hopt, hc, hm⟩ := Nat.find_spec hQ
  have hinfl := hopt.infl_eq
  have hrel := hopt.card_rel_eq
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let cfg : Config k :=
    { n := Fintype.card κ
      f := comap e g
      i := e j
      deg := hopt.1.comap e
      card_rel := (card_relSet_comap e g).trans hopt.2.1
      irel := mem_relSet.mpr ((isRel_comap e g j).mpr (mem_relSet.mp hopt.2.2.1))
      min_infl := by
        intro κ' _ _ g' j' hg' hcard' hj'
        rw [infl_comap, hinfl]
        exact cfg₀.min_infl g' j' hg' hcard' hj'
      min_relDeriv := by
        intro κ' _ _ g' j' hg' hcard' hj' hle
        rw [infl_comap, hinfl] at hle
        rw [card_rel_deriv_comap, hrel]
        exact cfg₀.min_relDeriv g' j' hg' hcard' hj' hle
      max_c := by
        intro κ' _ _ g' j' hg' hcard' hj' hle hle'
        rw [infl_comap, hinfl] at hle
        rw [card_rel_deriv_comap, hrel] at hle'
        rw [eqCount_supp_deriv_comap, hc]
        exact cfg₀.max_c g' j' hg' hcard' hj' hle hle' }
  have hinfl' : infl cfg.f cfg.i = infl cfg₀.f cfg₀.i := (infl_comap e g j).trans hinfl
  have hrel' : (rel (deriv cfg.i (toReal cfg.f))).card =
      (rel (deriv cfg₀.i (toReal cfg₀.f))).card :=
    (card_rel_deriv_comap e g j).trans hrel
  have hc' : cfg.cval = cfg₀.cval := (eqCount_supp_deriv_comap e g j).trans hc
  refine ⟨cfg, ?_⟩
  intro κ' _ _ g' j' hopt' hc''
  have h1 : (eqIdx cfg.derivSupp).card = Nat.find hQ := by
    rw [← hm]
    show (eqIdx (supp (deriv (e j) (toReal (comap e g))))).card = _
    rw [deriv_toReal_comap]
    exact card_eqIdx_supp_comp_equiv e _
  rw [h1]
  refine Nat.find_min' hQ ⟨κ', inferInstance, inferInstance, g', j', ?_, hc''.trans hc', rfl⟩
  exact ⟨hopt'.1, hopt'.2.1, hopt'.2.2.1, hopt'.2.2.2.1.trans hinfl'.le,
    hopt'.2.2.2.2.trans hrel'.le⟩

/-- **The derivatives are copies.** For a configuration whose equations use the fewest indices,
every optimal pair with the same number of equations has at most `h` relevant variables of its
derivative outside the indices of its equations. -/
lemma card_rel_sdiff_eqIdx_le (hmin : MinEq cfg) (hg : IsOpt cfg g j)
    (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) :
    (rel (deriv j (toReal g)) \ eqIdx (supp (deriv j (toReal g)))).card ≤ cfg.hval := by
  have hne : (supp (deriv j (toReal g))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
    exact ⟨x, mem_supp.mpr hx⟩
  have h1 := card_sdiff_add_card_eq_card (eqIdx_subset_rel hne)
  have h2 := hmin g j hg heq
  have h3 := hg.card_rel_eq
  have h4 : (rel cfg.deriv1).card ≤
      (rel cfg.deriv1 \ eqIdx cfg.Aset).card + (eqIdx cfg.Aset).card := by
    calc (rel cfg.deriv1).card ≤ (rel cfg.deriv1 \ eqIdx cfg.Aset ∪ eqIdx cfg.Aset).card := by
          refine card_le_card fun y hy => ?_
          by_cases hyE : y ∈ eqIdx cfg.Aset
          · exact mem_union_right _ hyE
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hyE⟩)
      _ ≤ _ := card_union_le _ _
  have h4' : (eqIdx cfg.Aset).card = (eqIdx cfg.derivSupp).card := by
    rw [Config.Aset, eqIdx_hull cfg.derivSupp_nonempty]
  have h5 : (rel cfg.deriv1 \ eqIdx cfg.Aset).card ≤ cfg.hval := by
    refine card_le_card (rel_sdiff_eqIdx_subset_rel_param cfg.isFlat_Aset fun x hx => ?_)
    by_contra hne'
    exact hx (cfg.derivSupp_subset_Aset (mem_supp.mpr hne'))
  have h6 : (rel cfg.deriv1).card = (rel (deriv cfg.i (toReal cfg.f))).card := rfl
  omega

end Opt

section Part

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma mem_flat_of_agree {A : Finset (κ → ℤˣ)} (hA : IsFlat A) {x x' : κ → ℤˣ} (hx : x ∈ A)
    (h : ∀ l ∈ eqIdx A, x' l = x l) : x' ∈ A := by
  rw [← hA.2, mem_hull]
  intro p q hpq z hz
  by_cases hpq' : p = q
  · subst hpq'
    rw [Int.units_mul_self, Int.units_mul_self]
  · rw [h p (mem_eqIdx.mpr ⟨q, Ne.symm hpq', hpq⟩), h q (mem_eqIdx.mpr ⟨p, hpq', hpq.symm⟩)]
    exact hpq x hx z hz

lemma glue_update_of_notMem {H : Finset κ} {y : κ} (hy : y ∉ H) (a x : κ → ℤˣ) (v : ℤˣ) :
    glue H a (Function.update x y v) = Function.update (glue H a x) y v := by
  funext l
  by_cases hl : l = y
  · subst hl
    simp [glue, hy]
  · simp [glue, Function.update_of_ne hl]

/-- A coefficient of a monomial containing `y` vanishes on a flat (with equations in the fixed
coordinates) on which `D_y f` vanishes. -/
lemma secCoef_eq_zero_of_vanish (g : (κ → ℤˣ) → ℤˣ) {H : Finset κ} {A : Finset (κ → ℤˣ)}
    (hA : IsFlat A) (hAH : eqIdx A ⊆ H) {y : κ} (hyH : y ∉ H)
    (hvan : ∀ x ∈ A, deriv y (toReal g) x = 0) {T : Finset κ} (hyT : y ∈ T) {a : κ → ℤˣ}
    (ha : a ∈ A) : secCoef g H T a = 0 := by
  have hD : deriv y (toReal (sect g H a)) = fun _ => 0 := by
    funext z
    have hz : glue H a z ∈ A := mem_flat_of_agree hA ha fun l hl => glue_eqOn H a z l (hAH hl)
    have := hvan _ hz
    simp only [deriv, toReal_sect, glue_update_of_notMem hyH] at this ⊢
    exact this
  rw [secCoef, ← fourier_deriv_erase y _ hyT, hD, fourier_zero]

variable {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}

/-- The column degree `d_y = max |F \ Z|` over the rows `F ∋ y` of the spectrum support. -/
noncomputable def colDeg (f : (κ → ℤˣ) → ℤˣ) (Z : Finset κ) (y : κ) : ℕ :=
  (univ.filter fun F : Finset κ => y ∈ F ∧ fourier (toReal f) F ≠ 0).sup fun F => (F \ Z).card

/-- The number `t_y` of sets of the partition on which `f` depends on `y`. -/
noncomputable def depCount (P : Partition f c m) (y : κ) : ℕ :=
  (univ.filter fun j => ∃ x ∈ P.A j, deriv y (toReal f) x ≠ 0).card

lemma exists_row (f : (κ → ℤˣ) → ℤˣ) (Z : Finset κ) {y : κ} (hy : y ∈ relSet f) :
    ∃ F, y ∈ F ∧ fourier (toReal f) F ≠ 0 ∧ colDeg f Z y = (F \ Z).card := by
  set 𝓕 := univ.filter fun F : Finset κ => y ∈ F ∧ fourier (toReal f) F ≠ 0 with h𝓕
  have hne : 𝓕.Nonempty := by
    obtain ⟨F, hyF, hF⟩ := (isRel_iff_fourier f y).mp (mem_relSet.mp hy)
    exact ⟨F, mem_filter.mpr ⟨mem_univ _, hyF, hF⟩⟩
  obtain ⟨F, hF, hFmax⟩ := exists_max_image 𝓕 (fun F => (F \ Z).card) hne
  obtain ⟨-, hyF, hfF⟩ := mem_filter.mp hF
  exact ⟨F, hyF, hfF, le_antisymm (Finset.sup_le fun G hG => hFmax G hG)
    (le_sup (f := fun F => (F \ Z).card) hF)⟩

lemma le_colDeg {Z F : Finset κ} {y : κ} (hyF : y ∈ F) (hF : fourier (toReal f) F ≠ 0) :
    (F \ Z).card ≤ colDeg f Z y :=
  le_sup (f := fun F => (F \ Z).card) (mem_filter.mpr ⟨mem_univ _, hyF, hF⟩)

lemma one_le_colDeg {Z : Finset κ} {y : κ} (hy : y ∈ relSet f) (hyZ : y ∉ Z) :
    1 ≤ colDeg f Z y := by
  obtain ⟨F, hyF, hF, -⟩ := exists_row f Z hy
  exact (card_pos.mpr ⟨y, mem_sdiff.mpr ⟨hyF, hyZ⟩⟩).trans_le (le_colDeg hyF hF)

/-- Counting the ones of the columns by rows: `∑_{y ∈ C} Inf_y / d_y ≤ 1`. -/
lemma sum_infl_div_colDeg_le (Z C : Finset κ) (hC : ∀ y ∈ C, y ∉ Z) :
    ∑ y ∈ C, infl f y / (colDeg f Z y : ℝ) ≤ 1 := by
  calc ∑ y ∈ C, infl f y / (colDeg f Z y : ℝ)
      = ∑ y ∈ C, ∑ F, (if y ∈ F then fourier (toReal f) F ^ 2 / (colDeg f Z y : ℝ) else 0) := by
        refine sum_congr rfl fun y _ => ?_
        rw [infl_eq_sum_fourier, sum_div, sum_filter]
    _ = ∑ F, ∑ y ∈ C, (if y ∈ F then fourier (toReal f) F ^ 2 / (colDeg f Z y : ℝ) else 0) :=
        sum_comm
    _ ≤ ∑ F, fourier (toReal f) F ^ 2 := sum_le_sum fun F _ => ?_
    _ = 1 := sum_sq_fourier_toReal f
  rw [← sum_filter]
  by_cases hF : fourier (toReal f) F = 0
  · rw [hF]
    simp
  set Q := C.filter fun y => y ∈ F with hQ
  have hQF : Q ⊆ F \ Z := fun y hy => by
    obtain ⟨hyC, hyF⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨hyF, hC y hyC⟩
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · rw [hQe, sum_empty]
    positivity
  have hQpos : (0 : ℝ) < Q.card := by exact_mod_cast card_pos.mpr hQne
  calc ∑ y ∈ Q, fourier (toReal f) F ^ 2 / (colDeg f Z y : ℝ)
      ≤ ∑ y ∈ Q, fourier (toReal f) F ^ 2 / (Q.card : ℝ) := by
        refine sum_le_sum fun y hy => ?_
        refine div_le_div_of_nonneg_left (sq_nonneg _) hQpos ?_
        exact_mod_cast (card_le_card hQF).trans (le_colDeg (mem_filter.mp hy).2 hF)
    _ = fourier (toReal f) F ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
        field_simp

lemma card_A_mul (P : Partition f c m) (j : Fin m) :
    (P.A j).card * 2 ^ c = 2 ^ Fintype.card κ := by
  have hne : (supp (deriv (P.idx j) (toReal f))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
    exact ⟨x, mem_supp.mpr hx⟩
  have h := card_hull_mul hne
  rw [← eqCount_hull hne, ← P.eq_hull j, P.eqCount_eq j] at h
  exact h

lemma eqIdx_subset_Z (P : Partition f c m) (j : Fin m) : eqIdx (P.A j) ⊆ P.Z :=
  subset_biUnion_of_mem (fun j => eqIdx (P.A j)) (mem_univ j)

/-- **The column bound** `2^{d_y - d} ≤ t_y / m`, from Lemma 2 applied to the coefficient of a
row realizing `d_y`. -/
lemma colDeg_bound (P : Partition f c m) {d : ℕ} (hdeg : DegLE (toReal f) d) {y : κ}
    (hy : y ∈ relSet f) (hyZ : y ∉ P.Z) :
    2 ^ colDeg f P.Z y * 2 ^ c ≤ 2 ^ d * depCount P y := by
  obtain ⟨F, hyF, hfF, hdd⟩ := exists_row f P.Z hy
  set T := F \ P.Z with hT
  have hyT : y ∈ T := mem_sdiff.mpr ⟨hyF, hyZ⟩
  have hTd : T.card ≤ d :=
    (card_le_card sdiff_subset).trans (not_lt.mp fun h => hfF (hdeg F h))
  have hcoef : fourier (secCoef f P.Z T) (F ∩ P.Z) ≠ 0 := by
    rw [hT, fourier_secCoef]
    exact hfF
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_fourier_ne_zero hcoef
  have h1 := card_support_ge (degLE_secCoef f hdeg P.Z T) hx₀
  set J := univ.filter fun j => ∃ x ∈ P.A j, deriv y (toReal f) x ≠ 0 with hJ
  have hsub : (univ.filter fun x => secCoef f P.Z T x ≠ 0) ⊆ J.biUnion P.A := by
    intro x hx
    obtain ⟨j, hj⟩ := P.cover x
    refine mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, hj⟩
    by_contra hcon
    push Not at hcon
    exact (mem_filter.mp hx).2
      (secCoef_eq_zero_of_vanish f (P.flat j) (eqIdx_subset_Z P j) hyZ hcon hyT hj)
  have h2 := (card_le_card hsub).trans card_biUnion_le
  have h3 : (∑ j ∈ J, (P.A j).card) * 2 ^ c = depCount P y * 2 ^ Fintype.card κ := by
    rw [sum_mul, sum_congr rfl fun j _ => card_A_mul P j, sum_const, smul_eq_mul]
    rfl
  have h4 : 2 ^ c * 2 ^ Fintype.card κ ≤ 2 ^ (d - T.card) * depCount P y * 2 ^ Fintype.card κ := by
    calc 2 ^ c * 2 ^ Fintype.card κ = 2 ^ Fintype.card κ * 2 ^ c := mul_comm _ _
      _ ≤ 2 ^ (d - T.card) * (univ.filter fun x => secCoef f P.Z T x ≠ 0).card * 2 ^ c :=
          Nat.mul_le_mul_right _ h1
      _ ≤ 2 ^ (d - T.card) * (∑ j ∈ J, (P.A j).card) * 2 ^ c := by gcongr
      _ = 2 ^ (d - T.card) * depCount P y * 2 ^ Fintype.card κ := by rw [mul_assoc, h3, mul_assoc]
  have h5 : 2 ^ c ≤ 2 ^ (d - T.card) * depCount P y :=
    Nat.le_of_mul_le_mul_right h4 (by positivity)
  rw [hdd]
  calc 2 ^ T.card * 2 ^ c ≤ 2 ^ T.card * (2 ^ (d - T.card) * depCount P y) :=
        Nat.mul_le_mul_left _ h5
    _ = 2 ^ d * depCount P y := by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hTd]

/-! ### Fixing a larger set of coordinates -/

lemma glue_glue_of_subset {H J : Finset κ} (hHJ : H ⊆ J) (a b x : κ → ℤˣ) :
    glue H a (glue J b x) = glue J (glue H a b) x := by
  funext l
  by_cases hlH : l ∈ H
  · simp [glue, hlH, hHJ hlH]
  · by_cases hlJ : l ∈ J
    · simp [glue, hlH, hlJ]
    · simp [glue, hlH, hlJ]

lemma sum_glue_pair (H : Finset κ) (W : (κ → ℤˣ) → ℝ) :
    ∑ a, ∑ b, W (glue H a b) = 2 ^ Fintype.card κ * ∑ a, W a := by
  have hinv1 : ∀ a b : κ → ℤˣ, glue H (glue H a b) (glue H b a) = a := fun a b => by
    funext l
    by_cases hl : l ∈ H <;> simp [glue, hl]
  have hinv2 : ∀ a b : κ → ℤˣ, glue H (glue H b a) (glue H a b) = b := fun a b => by
    funext l
    by_cases hl : l ∈ H <;> simp [glue, hl]
  let e : (κ → ℤˣ) × (κ → ℤˣ) ≃ (κ → ℤˣ) × (κ → ℤˣ) :=
    { toFun := fun p => (glue H p.1 p.2, glue H p.2 p.1)
      invFun := fun p => (glue H p.1 p.2, glue H p.2 p.1)
      left_inv := fun p => Prod.ext (hinv1 p.1 p.2) (hinv2 p.1 p.2)
      right_inv := fun p => Prod.ext (hinv1 p.1 p.2) (hinv2 p.1 p.2) }
  have h : ∑ p : (κ → ℤˣ) × (κ → ℤˣ), W (glue H p.1 p.2) =
      ∑ p : (κ → ℤˣ) × (κ → ℤˣ), W p.1 :=
    Fintype.sum_equiv e _ _ fun p => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only at h
  rw [h, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_const, card_univ, card_cube, nsmul_eq_mul]
  push_cast
  ring

/-- **Restriction monotonicity (6)** for nested sets of fixed coordinates. -/
theorem sum_weight_sect_mono (f : (κ → ℤˣ) → ℤˣ) {H J : Finset κ} (hHJ : H ⊆ J) {y : κ}
    (hyJ : y ∉ J) :
    ∑ a, weight (toReal (sect f H a)) y ≤ ∑ a, weight (toReal (sect f J a)) y := by
  have h1 : ∀ a, weight (toReal (sect f H a)) y * 2 ^ Fintype.card κ ≤
      ∑ b, weight (toReal (sect f J (glue H a b))) y := by
    intro a
    have he : ∀ b, (fun x => toReal (sect f H a) (glue J b x)) =
        toReal (sect f J (glue H a b)) := fun b => by
      funext x
      rw [toReal_sect, toReal_sect]
      simp only
      rw [glue_glue_of_subset hHJ]
    have := weight_le_avg_restrict (toReal (sect f H a)) J hyJ
    simp only [he] at this
    exact this
  have h2 := sum_le_sum fun a (_ : a ∈ (univ : Finset (κ → ℤˣ))) => h1 a
  rw [← sum_mul, sum_glue_pair H (fun z => weight (toReal (sect f J z)) y), mul_comm] at h2
  exact le_of_mul_le_mul_left h2 two_pow_card_pos

lemma fourier_const_of_nonempty (c : ℝ) {U : Finset κ} (hU : U.Nonempty) :
    fourier (fun _ : κ → ℤˣ => c) U = 0 := by
  have : (fun _ : κ → ℤˣ => c) = fun x => c * chi ∅ x := funext fun x => by
    rw [chi_empty, mul_one]
  rw [this, fourier_const_mul, fourier_chi, if_neg, mul_zero]
  intro h
  rw [← h] at hU
  exact not_nonempty_empty hU

lemma weight_const (c : ℝ) (y : κ) : weight (fun _ : κ → ℤˣ => c) y = 0 := by
  apply weight_of_not_occurs
  rintro ⟨U, hyU, hU⟩
  exact hU (fourier_const_of_nonempty c ⟨y, hyU⟩)

/-- On an active point, a section fixing `{i} ∪ R(D_i f)` is constant. -/
lemma toReal_sect_const {f : (κ → ℤˣ) → ℤˣ} {i : κ} {J : Finset κ}
    (hJ : insert i (nbr f i) ⊆ J) {a : κ → ℤˣ} (ha : deriv i (toReal f) a ≠ 0) (x : κ → ℤˣ) :
    toReal (sect f J a) x = toReal f a := by
  have hiJ : i ∈ J := hJ (mem_insert_self i _)
  have hder : deriv i (toReal f) (glue J a x) = deriv i (toReal f) a :=
    deriv_eq_of_eqOn_nbr f i (fun l hl => glue_eqOn J a x l (hJ (mem_insert_of_mem hl)))
  have hne : deriv i (toReal f) (glue J a x) ≠ 0 := by
    rw [hder]
    exact ha
  rw [toReal_sect]
  simp only
  rw [toReal_eq_of_deriv f i _ hne, hder, glue_eqOn J a x i hiJ, toReal_eq_of_deriv f i a ha]

/-- Every section fixing `{i} ∪ R(D_i f)` has degree at most `k = d - 1`. -/
lemma degLE_sect_of_subset (f : (κ → ℤˣ) → ℤˣ) {k : ℕ} (hf : DegLE (toReal f) (k + 1))
    {i : κ} {J : Finset κ} (hJ : insert i (nbr f i) ⊆ J) {a₀ : κ → ℤˣ}
    (ha₀ : deriv i (toReal f) a₀ ≠ 0) (a : κ → ℤˣ) : DegLE (toReal (sect f J a)) k := by
  intro U hU
  by_cases hU' : k + 1 < U.card
  · rw [toReal_sect, fourier_comp_glue]
    refine sum_eq_zero fun S hS => ?_
    simp only [mem_filter, mem_univ, true_and] at hS
    have : U.card ≤ S.card := by
      rw [← hS]
      exact card_le_card sdiff_subset
    rw [hf S (by omega), zero_mul]
  · have hUd : U.card = k + 1 := by omega
    by_cases hUJ : Disjoint U J
    · rw [fourier_sect_top f hf J a hUd hUJ]
      have h0 := fourier_sect_top f hf J a₀ hUd hUJ
      have hconst : toReal (sect f J a₀) = fun _ => toReal f a₀ :=
        funext (toReal_sect_const hJ ha₀)
      rw [hconst, fourier_const_of_nonempty _ (card_pos.mp (by omega))] at h0
      exact h0.symm
    · rw [toReal_sect, fourier_comp_glue]
      refine sum_eq_zero fun S hS => ?_
      exfalso
      simp only [mem_filter, mem_univ, true_and] at hS
      apply hUJ
      rw [← hS]
      exact sdiff_disjoint

end Part

section Count

variable {k : ℕ} {cfg : Config k} {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ}

/-- **The weight after fixing `Z ∪ D ∪ {i_1, …, i_m}`.** Each remaining variable gives at least
`5/4` by Lemma 6 and (6), while on the `m` disjoint sets `{D_{i_j} f ≠ 0}` of total measure
`2^{-s} r` the restriction is constant. -/
theorem count_D (hS : Setting k) (P : Partition f cfg.cval (2 ^ cfg.cval))
    (hfdeg : DegLE (toReal f) (k + 1)) (hfcard : (relSet f).card = R (k + 1))
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card) :
    5 * ((R (k + 1) : ℝ) + 2 -
        ((univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z).card -
        3 * 2 ^ cfg.cval) ≤ 8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) := by
  set D := (univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z with hD
  set J := P.Z ∪ D ∪ univ.image P.idx with hJ
  set Y := relSet f \ J with hY
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hopt : ∀ l, IsOpt cfg f (P.idx l) := fun l =>
    ⟨hfdeg, hfcard, P.idx_rel l, (hinfl l).le, (hrel l).le⟩
  have hsuppne : ∀ l, (supp (deriv (P.idx l) (toReal f))).Nonempty := fun l => by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx l)).mp (mem_relSet.mp (P.idx_rel l))
    exact ⟨x, mem_supp.mpr hx⟩
  have heq : ∀ l, eqCount (supp (deriv (P.idx l) (toReal f))) = cfg.cval := fun l => by
    rw [← eqCount_hull (hsuppne l), ← P.eq_hull l, P.eqCount_eq l]
  have hnbrJ : ∀ l, insert (P.idx l) (nbr f (P.idx l)) ⊆ J := by
    intro l y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ l))
    · rw [← rel_deriv_eq_nbr] at hy
      by_cases hyZ : y ∈ P.Z
      · exact mem_union_left _ (mem_union_left _ hyZ)
      · exact mem_union_left _ (mem_union_right _
          (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨l, mem_univ _, hy⟩, hyZ⟩))
  -- every remaining variable gives at least `5/4`
  have hlow : ∀ y ∈ Y, 5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f J a)) y := by
    intro y hy
    obtain ⟨hyrel, hyJ⟩ := mem_sdiff.mp hy
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f y).mp (mem_relSet.mp hyrel)
    obtain ⟨l, hxl⟩ := P.cover x
    have hyext : y ∈ exterior f (P.idx l) := mem_sdiff.mpr ⟨hyrel, fun h => hyJ (hnbrJ l h)⟩
    have hyA : ∃ x ∈ hull (supp (deriv (P.idx l) (toReal f))), deriv y (toReal f) x ≠ 0 :=
      ⟨x, P.eq_hull l ▸ hxl, hx⟩
    have h1 := weight_bound hS (hopt l) (heq l) hyext hyA
    have h2 := sum_weight_sect_mono f ((subset_insert _ _).trans (hnbrJ l)) hyJ
    rw [← mul_sum] at h1 ⊢
    have h3 : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left h2 h3]
  -- every point gives at most `R_k / 2^k`, and nothing on the active points
  set U := univ.biUnion fun l => supp (deriv (P.idx l) (toReal f)) with hU
  have l₀ : Fin (2 ^ cfg.cval) := ⟨0, by positivity⟩
  obtain ⟨a₀, ha₀⟩ := hsuppne l₀
  have hup : ∀ a : κ → ℤˣ, ∑ y ∈ Y, weight (toReal (sect f J a)) y ≤
      (R k : ℝ) / 2 ^ k - (R k : ℝ) / 2 ^ k * (if a ∈ U then 1 else 0) := by
    intro a
    by_cases ha : a ∈ U
    · rw [if_pos ha, mul_one, sub_self]
      obtain ⟨l, -, hal⟩ := mem_biUnion.mp ha
      have hc : toReal (sect f J a) = fun _ => toReal f a :=
        funext (toReal_sect_const (hnbrJ l) (mem_supp.mp hal))
      refine le_of_eq (sum_eq_zero fun y _ => ?_)
      rw [hc, weight_const]
    · rw [if_neg ha, mul_zero, sub_zero]
      refine le_trans ?_
        (potential_le_R _ (degLE_sect_of_subset f hfdeg (hnbrJ l₀) (mem_supp.mp ha₀) a))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => weight_nonneg _ y
  have hUcard : (U.card : ℝ) = cfg.rval / 2 ^ cfg.sval * 2 ^ Fintype.card κ := by
    have hdisj : ∀ l ∈ (univ : Finset (Fin (2 ^ cfg.cval))), ∀ l' ∈ univ, l ≠ l' →
        Disjoint (supp (deriv (P.idx l) (toReal f))) (supp (deriv (P.idx l') (toReal f))) := by
      intro l _ l' _ hll'
      refine (P.pairwiseDisjoint l l' hll').mono ?_ ?_
      · rw [P.eq_hull l]
        exact subset_hull _
      · rw [P.eq_hull l']
        exact subset_hull _
    have hl : ∀ l, ((supp (deriv (P.idx l) (toReal f))).card : ℝ) =
        infl cfg.f cfg.i * 2 ^ Fintype.card κ := by
      intro l
      rw [← hinfl l, infl]
      field_simp
    rw [hU, card_biUnion hdisj]
    push_cast
    rw [sum_congr rfl fun l _ => hl l, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Config.rval]
    have hks : (2 : ℝ) ^ k = 2 ^ cfg.cval * 2 ^ cfg.sval := by
      rw [← pow_add, cfg.cval_add_sval]
    rw [hks]
    push_cast
    field_simp
  have hsumY : (Y.card : ℝ) * (5 * 2 ^ Fintype.card κ) ≤
      4 * ∑ y ∈ Y, ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f J a)) y := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => hlow y hy
  have hsumA : ∑ y ∈ Y, ∑ a : κ → ℤˣ, (2 : ℝ) ^ (k + 1) * weight (toReal (sect f J a)) y ≤
      2 ^ (k + 1) * ((R k : ℝ) / 2 ^ k * 2 ^ Fintype.card κ - (R k : ℝ) / 2 ^ k * U.card) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun a _ => hup a).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, card_cube, nsmul_eq_mul, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hk2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hmain : (Y.card : ℝ) * (5 * 2 ^ Fintype.card κ) ≤
      8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) * 2 ^ Fintype.card κ := by
    refine hsumY.trans ((mul_le_mul_of_nonneg_left hsumA (by norm_num)).trans (le_of_eq ?_))
    rw [hUcard, hk2]
    field_simp
    ring
  have h5 : (Y.card : ℝ) * 5 ≤ 8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) := by
    have : (Y.card : ℝ) * 5 * 2 ^ Fintype.card κ ≤
        8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) * 2 ^ Fintype.card κ := by
      linarith [hmain]
    exact le_of_mul_le_mul_right this hpos
  -- the number of remaining variables
  have hYcard : (R (k + 1) : ℝ) + 2 - D.card - 3 * 2 ^ cfg.cval ≤ Y.card := by
    have hZ : P.Z.card ≤ 2 * (2 ^ cfg.cval - 1) := P.card_Z_le
    have hJc : J.card ≤ P.Z.card + D.card + 2 ^ cfg.cval := by
      have h1 := card_union_le P.Z D
      have h2 : (univ.image P.idx).card ≤ 2 ^ cfg.cval :=
        card_image_le.trans (by simp)
      have h3 : J.card ≤ (P.Z ∪ D).card + (univ.image P.idx).card :=
        card_union_le (P.Z ∪ D) (univ.image P.idx)
      omega
    have hYc : (relSet f).card ≤ Y.card + J.card := by
      calc (relSet f).card ≤ (relSet f \ J ∪ J).card := by
            refine card_le_card fun y hy => ?_
            by_cases hyJ : y ∈ J
            · exact mem_union_right _ hyJ
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hyJ⟩)
        _ ≤ Y.card + J.card := card_union_le _ _
    rw [hfcard] at hYc
    have h1 : 1 ≤ 2 ^ cfg.cval := Nat.one_le_two_pow
    have h2 : R (k + 1) + 2 + 2 ≤ Y.card + D.card + 3 * 2 ^ cfg.cval + 2 := by omega
    have h3 : ((R (k + 1) + 2 + 2 : ℕ) : ℝ) ≤ (Y.card + D.card + 3 * 2 ^ cfg.cval + 2 : ℕ) := by
      exact_mod_cast h2
    push_cast at h3
    linarith
  linarith

/-- **(6)**: a relevant variable of a function of degree at most `d` has weight at least
`2^{-d}`. -/
lemma weight_ge_of_mem_relSet {g : (κ → ℤˣ) → ℤˣ} {d : ℕ} (hg : DegLE (toReal g) d) {a : κ}
    (ha : a ∈ relSet g) : (1 / 2 : ℝ) ^ d ≤ weight (toReal g) a := by
  rw [weight_of_occurs ((occurs_toReal_iff g a).mpr ha)]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (localDeg_le_of_degLE hg a)

/-- **The weight after fixing `i_j` and `R(D_{i_j} f)`.** Every remaining variable gives at least
`1` by (6), and each one on which `f` depends in `A_j` gives at least `5/4` by Lemma 6. -/
theorem count_one (hS : Setting k) (P : Partition f cfg.cval (2 ^ cfg.cval))
    (hfdeg : DegLE (toReal f) (k + 1)) (hfcard : (relSet f).card = R (k + 1))
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card) (l : Fin (2 ^ cfg.cval)) :
    (((exterior f (P.idx l)).filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) ≤
      4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
        (R (k + 1) - 1 - (rel (deriv cfg.i (toReal cfg.f))).card)) := by
  set H := insert (P.idx l) (nbr f (P.idx l)) with hH
  set E := (exterior f (P.idx l)).filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0
    with hE
  set F := (exterior f (P.idx l)).filter fun y => ¬ ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0
    with hF
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hopt : IsOpt cfg f (P.idx l) := ⟨hfdeg, hfcard, P.idx_rel l, (hinfl l).le, (hrel l).le⟩
  have hsuppne : (supp (deriv (P.idx l) (toReal f))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx l)).mp (mem_relSet.mp (P.idx_rel l))
    exact ⟨x, mem_supp.mpr hx⟩
  have heq : eqCount (supp (deriv (P.idx l) (toReal f))) = cfg.cval := by
    rw [← eqCount_hull hsuppne, ← P.eq_hull l, P.eqCount_eq l]
  obtain ⟨a₀, ha₀⟩ := hsuppne
  have hext : ((exterior f (P.idx l)).card : ℝ) =
      R (k + 1) - 1 - (rel (deriv cfg.i (toReal cfg.f))).card := by
    have := card_exterior f (P.idx_rel l)
    rw [hfcard, ← rel_deriv_eq_nbr, hrel l] at this
    have h' : ((exterior f (P.idx l)).card : ℝ) + (rel (deriv cfg.i (toReal cfg.f))).card + 1 =
        R (k + 1) := by
      exact_mod_cast this
    linarith
  -- every remaining variable gives at least `1`
  have hlow1 : ∀ y ∈ exterior f (P.idx l), (2 : ℝ) ^ Fintype.card κ ≤
      ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f H a)) y := by
    intro y hy
    have hyH : y ∉ H := (mem_sdiff.mp hy).2
    have h1 := weight_le_avg_restrict (toReal f) H hyH
    have h2 := weight_ge_of_mem_relSet hfdeg (mem_sdiff.mp hy).1
    have h3 : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ Fintype.card κ ≤
        ∑ a, weight (toReal (sect f H a)) y :=
      le_trans (mul_le_mul_of_nonneg_right h2 hpos.le) h1
    have h4 : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [← mul_sum]
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1))
    calc (2 : ℝ) ^ Fintype.card κ
        = 2 ^ (k + 1) * ((1 / 2) ^ (k + 1) * 2 ^ Fintype.card κ) := by
          rw [← mul_assoc, h4, one_mul]
      _ ≤ _ := h5
  -- and those on which `f` depends in `A_j` give at least `5/4`
  have hlow2 : ∀ y ∈ E, 5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f H a)) y := by
    intro y hy
    obtain ⟨hyext, x, hxA, hx⟩ := mem_filter.mp hy
    have h1 := weight_bound hS hopt heq hyext ⟨x, P.eq_hull l ▸ hxA, hx⟩
    have h2 := sum_weight_sect_mono f (subset_insert (P.idx l) (nbr f (P.idx l)))
      (mem_sdiff.mp hyext).2
    rw [← mul_sum] at h1 ⊢
    have h3 : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left h2 h3]
  -- every point gives at most `R_k / 2^k`, and nothing on `{D_{i_j} f ≠ 0}`
  have hup : ∀ a : κ → ℤˣ, ∑ y ∈ exterior f (P.idx l), weight (toReal (sect f H a)) y ≤
      (R k : ℝ) / 2 ^ k - (R k : ℝ) / 2 ^ k *
        (if deriv (P.idx l) (toReal f) a ≠ 0 then 1 else 0) := by
    intro a
    by_cases ha : deriv (P.idx l) (toReal f) a ≠ 0
    · rw [if_pos ha, mul_one, sub_self]
      have hc : toReal (sect f H a) = fun _ => toReal f a :=
        funext (toReal_sect_const subset_rfl ha)
      refine le_of_eq (sum_eq_zero fun y _ => ?_)
      rw [hc, weight_const]
    · rw [if_neg ha, mul_zero, sub_zero]
      refine le_trans ?_
        (potential_le_R _ (degLE_sect_of_subset f hfdeg subset_rfl (mem_supp.mp ha₀) a))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => weight_nonneg _ y
  have hact : ∑ a : κ → ℤˣ, (if deriv (P.idx l) (toReal f) a ≠ 0 then (1 : ℝ) else 0) =
      cfg.rval / 2 ^ k * 2 ^ Fintype.card κ := by
    rw [← natCast_card_filter, Config.rval]
    have : (univ.filter fun a => deriv (P.idx l) (toReal f) a ≠ 0) =
        supp (deriv (P.idx l) (toReal f)) := rfl
    rw [this, ← hinfl l, infl]
    field_simp
  have hsum : ∑ y ∈ exterior f (P.idx l), ∑ a : κ → ℤˣ,
      (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y ≤
      2 ^ (k + 1) * ((R k : ℝ) / 2 ^ k * 2 ^ Fintype.card κ -
        (R k : ℝ) / 2 ^ k * (cfg.rval / 2 ^ k * 2 ^ Fintype.card κ)) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun a _ => hup a).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, hact, sum_const, card_univ, card_cube, nsmul_eq_mul]
    push_cast
    ring
  have hlow : (((exterior f (P.idx l)).card : ℝ) + E.card / 4) * 2 ^ Fintype.card κ ≤
      ∑ y ∈ exterior f (P.idx l), ∑ a : κ → ℤˣ,
        (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y := by
    rw [← sum_filter_add_sum_filter_not (exterior f (P.idx l))
      (fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0)]
    have h1 := card_nsmul_le_sum E
      (fun y => ∑ a : κ → ℤˣ, (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y)
      (5 / 4 * 2 ^ Fintype.card κ) fun y hy => by
        have := hlow2 y hy
        linarith
    have h2 := card_nsmul_le_sum F
      (fun y => ∑ a : κ → ℤˣ, (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y)
      (2 ^ Fintype.card κ) fun y hy => hlow1 y (mem_filter.mp hy).1
    rw [nsmul_eq_mul] at h1 h2
    have hc := card_filter_add_card_filter_not (s := exterior f (P.idx l))
      (fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0)
    have hc' : (E.card : ℝ) * 2 ^ Fintype.card κ + F.card * 2 ^ Fintype.card κ =
        (exterior f (P.idx l)).card * 2 ^ Fintype.card κ := by
      rw [← add_mul]
      congr 1
      exact_mod_cast hc
    linarith
  have hk2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hmain : (((exterior f (P.idx l)).card : ℝ) + E.card / 4) * 2 ^ Fintype.card κ ≤
      (2 * R k * (1 - cfg.rval / 2 ^ k)) * 2 ^ Fintype.card κ := by
    refine hlow.trans (hsum.trans (le_of_eq ?_))
    rw [hk2]
    field_simp
  have h := le_of_mul_le_mul_right hmain hpos
  rw [hext] at h
  linarith

/-- **The columns.** Summing over the sets of the partition the number of variables on which
`f` depends there. -/
theorem count_C (hS : Setting k) (P : Partition f cfg.cval (2 ^ cfg.cval))
    (hfdeg : DegLE (toReal f) (k + 1)) (hfcard : (relSet f).card = R (k + 1))
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card)
    (hcopy : ∀ j, (rel (deriv (P.idx j) (toReal f)) \
      eqIdx (supp (deriv (P.idx j) (toReal f)))).card ≤ cfg.hval) :
    ∑ y ∈ relSet f \ P.Z, (depCount P y : ℝ) ≤
      2 ^ cfg.cval * (cfg.hval + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
        (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval))) := by
  set C := relSet f \ P.Z with hC
  have hswap : ∑ y ∈ C, (depCount P y : ℝ) = ∑ l : Fin (2 ^ cfg.cval),
      ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) := by
    simp only [depCount, natCast_card_filter]
    exact sum_comm
  rw [hswap]
  have hbound : ∀ l : Fin (2 ^ cfg.cval),
      ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) ≤
        cfg.hval + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
          (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval)) := by
    intro l
    have hsuppne : (supp (deriv (P.idx l) (toReal f))).Nonempty := by
      obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx l)).mp (mem_relSet.mp (P.idx_rel l))
      exact ⟨x, mem_supp.mpr hx⟩
    have heq : eqCount (supp (deriv (P.idx l) (toReal f))) = cfg.cval := by
      rw [← eqCount_hull hsuppne, ← P.eq_hull l, P.eqCount_eq l]
    have hEl : eqIdx (P.A l) = eqIdx (supp (deriv (P.idx l) (toReal f))) := by
      rw [P.eq_hull l, eqIdx_hull hsuppne]
    set K := rel (deriv (P.idx l) (toReal f)) \ eqIdx (supp (deriv (P.idx l) (toReal f)))
      with hK
    set E := (exterior f (P.idx l)).filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0
      with hE
    have hsub : (C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0) ⊆
        insert (P.idx l) K ∪ E := by
      intro y hy
      obtain ⟨hyC, hdep⟩ := mem_filter.mp hy
      obtain ⟨hyrel, hyZ⟩ := mem_sdiff.mp hyC
      by_cases hyH : y ∈ insert (P.idx l) (nbr f (P.idx l))
      · refine mem_union_left _ ?_
        rcases mem_insert.mp hyH with h | h
        · rw [h]
          exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_sdiff.mpr ⟨?_, fun hy' => hyZ ?_⟩)
          · rw [rel_deriv_eq_nbr]
            exact h
          · rw [← hEl] at hy'
            exact eqIdx_subset_Z P l hy'
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyrel, hyH⟩, hdep⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (insert (P.idx l) K) E
    have h3 := card_insert_le (P.idx l) K
    have h4 : K.card ≤ cfg.hval := hcopy l
    have h5 := count_one hS P hfdeg hfcard hinfl hrel l
    have h6 : (rel (deriv cfg.i (toReal cfg.f))).card ≤ 2 * cfg.cval + cfg.hval := by
      have e1 : K.card + (eqIdx (supp (deriv (P.idx l) (toReal f)))).card =
          (rel (deriv (P.idx l) (toReal f))).card :=
        card_sdiff_add_card_eq_card (eqIdx_subset_rel hsuppne)
      have e2 := card_eqIdx_le (supp (deriv (P.idx l) (toReal f)))
      rw [heq] at e2
      have e3 := hrel l
      omega
    have h7 : ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) ≤
        cfg.hval + 1 + E.card := by
      have : (C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card ≤
          cfg.hval + 1 + E.card := by
        omega
      exact_mod_cast this
    have h6' : ((rel (deriv cfg.i (toReal cfg.f))).card : ℝ) ≤ 2 * cfg.cval + cfg.hval := by
      exact_mod_cast h6
    linarith
  calc ∑ l : Fin (2 ^ cfg.cval),
        ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ)
      ≤ ∑ _l : Fin (2 ^ cfg.cval), ((cfg.hval : ℝ) + 1 + 4 * (2 * R k *
          (1 - cfg.rval / 2 ^ k) - (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval))) :=
        sum_le_sum fun l _ => hbound l
    _ = 2 ^ cfg.cval * (cfg.hval + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
          (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Count

section Final

variable {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ} {c m : ℕ}

/-- The sets of the partition whose derivative depends on `y`. -/
noncomputable def idxSet (P : Partition f c m) (y : κ) : Finset (Fin m) :=
  univ.filter fun j => y ∈ rel (deriv (P.idx j) (toReal f))

lemma filter_mem_rel_eq (P : Partition f c m) (j : Fin m) :
    ((univ.biUnion fun l => rel (deriv (P.idx l) (toReal f))) \ P.Z).filter
      (fun y => y ∈ rel (deriv (P.idx j) (toReal f))) =
      rel (deriv (P.idx j) (toReal f)) \ P.Z := by
  ext y
  simp only [mem_filter, mem_sdiff, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, hyZ⟩, hy⟩
    exact ⟨hy, hyZ⟩
  · rintro ⟨hy, hyZ⟩
    exact ⟨⟨⟨j, hy⟩, hyZ⟩, hy⟩

/-- `|D| = ∑_j ∑_{y ∈ R(D_j) \ Z} 1 / |I_y|`. -/
lemma card_eq_sum_inv (P : Partition f c m) :
    (((univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z).card : ℝ) =
      ∑ j, ∑ y ∈ rel (deriv (P.idx j) (toReal f)) \ P.Z, 1 / ((idxSet P y).card : ℝ) := by
  set D := (univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z with hD
  have h1 : ∀ y ∈ D, ∑ j ∈ idxSet P y, 1 / ((idxSet P y).card : ℝ) = 1 := by
    intro y hy
    obtain ⟨j, -, hj⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
    have hpos : (0 : ℝ) < (idxSet P y).card := by
      exact_mod_cast card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    rw [sum_const, nsmul_eq_mul]
    field_simp
  calc (D.card : ℝ) = ∑ y ∈ D, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ y ∈ D, ∑ j ∈ idxSet P y, 1 / ((idxSet P y).card : ℝ) :=
        sum_congr rfl fun y hy => (h1 y hy).symm
    _ = ∑ y ∈ D, ∑ j, if y ∈ rel (deriv (P.idx j) (toReal f)) then
          1 / ((idxSet P y).card : ℝ) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [idxSet, sum_filter]
    _ = ∑ j, ∑ y ∈ D, if y ∈ rel (deriv (P.idx j) (toReal f)) then
          1 / ((idxSet P y).card : ℝ) else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_filter, hD, filter_mem_rel_eq]

/-- `∑_{y ∈ D} |I_y| = ∑_j |R(D_j) \ Z|`. -/
lemma sum_card_idxSet (P : Partition f c m) :
    ∑ y ∈ (univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z, (idxSet P y).card =
      ∑ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card := by
  simp_rw [idxSet, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter, filter_mem_rel_eq]

/-- The contribution of one set: `∑_{y ∈ R(D_j) \ Z} 1/|I_y| ≤ R(P_j) - (1 - 1/m) G_j`. -/
lemma sum_inv_le (P : Partition f c m) (hm : 1 ≤ m) (j : Fin m)
    (hsub : rel (deriv (P.idx j) (toReal f)) \ P.Z ⊆ rel (P.par j)) :
    ∑ y ∈ rel (deriv (P.idx j) (toReal f)) \ P.Z, 1 / ((idxSet P y).card : ℝ) ≤
      (rel (P.par j)).card - (1 - 1 / (m : ℝ)) * P.G j := by
  set Q := rel (deriv (P.idx j) (toReal f)) \ P.Z with hQ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsplit := sum_filter_add_sum_filter_not Q (fun y => y ∈ P.U)
    (fun y => 1 / ((idxSet P y).card : ℝ))
  have hU : ∀ y ∈ Q.filter (fun y => y ∈ P.U), 1 / ((idxSet P y).card : ℝ) = 1 / m := by
    intro y hy
    have hyU := (mem_filter.mp hy).2
    have : idxSet P y = univ := by
      refine eq_univ_of_forall fun l => mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact (mem_filter.mp hyU).2 l
    rw [this, card_univ, Fintype.card_fin]
  have hnU : ∀ y ∈ Q.filter (fun y => y ∉ P.U), 1 / ((idxSet P y).card : ℝ) ≤ 1 := by
    intro y hy
    have hyQ := (mem_filter.mp hy).1
    have hpos : (1 : ℝ) ≤ (idxSet P y).card := by
      exact_mod_cast card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hyQ).1⟩⟩
    rw [div_le_one (by linarith)]
    exact hpos
  have hfU : Q.filter (fun y => y ∉ P.U) = Q \ P.U := by
    ext y
    simp [mem_filter, mem_sdiff]
  have hcard1 : (Q \ P.U).card + P.G j = (rel (P.par j)).card := by
    rw [Partition.G, ← hQ, add_comm]
    exact card_sdiff_add_card_eq_card (sdiff_subset.trans hsub)
  have hcard2 : (Q.filter (fun y => y ∈ P.U)).card ≤ P.G j := by
    rw [Partition.G, ← hQ]
    refine card_le_card fun y hy => ?_
    obtain ⟨hyQ, hyU⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨hsub hyQ, fun h => (mem_sdiff.mp h).2 hyU⟩
  have hcard1' : ((Q \ P.U).card : ℝ) + P.G j = (rel (P.par j)).card := by
    exact_mod_cast hcard1
  have hcard2' : ((Q.filter (fun y => y ∈ P.U)).card : ℝ) ≤ P.G j := by exact_mod_cast hcard2
  have hs1 : ∑ y ∈ Q.filter (fun y => y ∈ P.U), 1 / ((idxSet P y).card : ℝ) =
      (Q.filter (fun y => y ∈ P.U)).card * (1 / m) := by
    rw [sum_congr rfl hU, sum_const, nsmul_eq_mul]
  have hs2 : ∑ y ∈ Q.filter (fun y => y ∉ P.U), 1 / ((idxSet P y).card : ℝ) ≤ (Q \ P.U).card := by
    calc _ ≤ ∑ y ∈ Q.filter (fun y => y ∉ P.U), (1 : ℝ) := sum_le_sum hnU
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, hfU]
  have hinv : 0 ≤ 1 / (m : ℝ) := by positivity
  rw [← hsplit, hs1]
  nlinarith

/-- Summing the contributions of the sets, with `g - 2 ≤ G_j` and `R(P_j) ≤ h`. -/
lemma sum_le_of_forall {m : ℕ} (hm : 1 ≤ m) (X Rj Gj : Fin m → ℝ) (h g : ℝ)
    (hX : ∀ j, X j ≤ Rj j - (1 - 1 / (m : ℝ)) * Gj j) (hR : ∀ j, Rj j ≤ h)
    (hG : ∀ j, g - 2 ≤ Gj j) :
    ∑ j, X j ≤ m * h - (m - 1) * (g - 2) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcoef : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hmR
  have hj : ∀ j, X j ≤ h - (1 - 1 / (m : ℝ)) * (g - 2) := by
    intro j
    have := mul_le_mul_of_nonneg_left (hG j) hcoef
    linarith [hX j, hR j]
  calc ∑ j, X j ≤ ∑ _j : Fin m, (h - (1 - 1 / (m : ℝ)) * (g - 2)) := sum_le_sum fun j _ => hj j
    _ = m * h - (m - 1) * (g - 2) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Summing the contributions of the sets, with `g - 1 ≤ G_j`, or `g - 2 ≤ G_j` and
`R(P_j) + 1 ≤ h`. -/
lemma sum_le_of_forall' {m : ℕ} (hm : 1 ≤ m) (X Rj Gj : Fin m → ℝ) (h g : ℝ)
    (hX : ∀ j, X j ≤ Rj j - (1 - 1 / (m : ℝ)) * Gj j) (hR : ∀ j, Rj j ≤ h)
    (hG : ∀ j, g - 1 ≤ Gj j ∨ (g - 2 ≤ Gj j ∧ Rj j + 1 ≤ h)) :
    ∑ j, X j ≤ m * h - (m - 1) * (g - 1) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcoef : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hmR
  have hcoef1 : 1 - 1 / (m : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hj : ∀ j, X j ≤ h - (1 - 1 / (m : ℝ)) * (g - 1) := by
    intro j
    rcases hG j with hG1 | ⟨hG2, hR1⟩
    · have := mul_le_mul_of_nonneg_left hG1 hcoef
      linarith [hX j, hR j]
    · have := mul_le_mul_of_nonneg_left hG2 hcoef
      linarith [hX j]
  calc ∑ j, X j ≤ ∑ _j : Fin m, (h - (1 - 1 / (m : ℝ)) * (g - 1)) := sum_le_sum fun j _ => hj j
    _ = m * h - (m - 1) * (g - 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- `k ≥ 4` from `R_{k+1} ≥ 3 · 2^k - 1`, `r ≥ 3/2` and `R_{k+1} r ≤ (k+1) 2^k`. -/
lemma four_le_k {k N : ℕ} {r : ℝ} (hN : (3 : ℝ) * 2 ^ k - 1 ≤ N) (hr : 3 / 2 ≤ r)
    (hinf : (N : ℝ) * r ≤ (k + 1) * 2 ^ k) : 4 ≤ k := by
  by_contra! hk
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : ((3 : ℝ) * 2 ^ k - 1) * (3 / 2) ≤ (k + 1) * 2 ^ k := by
    nlinarith [mul_le_mul_of_nonneg_left hr hN0]
  interval_cases k <;> norm_num at h1

/-- `g ≥ 4` from `(k + 3)² < 2^{g-1}` and `k ≥ 4`. -/
lemma four_le_g {k g : ℕ} (hk : 4 ≤ k) (hg : ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1)) : 4 ≤ g := by
  by_contra! hlt
  have hpow : (2 : ℝ) ^ (g - 1) ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end Final

end Sec6

open Sec6

/-- **The geometric content of Sections 4–6.** At the first degree `d = k + 1` where the formula
fails, the optimal configuration of Section 4 produces either the `c = 0` inequality or, in the
case `c > 0`, the full column data required by `numeric_core`. -/
theorem section_data (k : ℕ) (hS : Setting k) :
    (∃ (h : ℕ) (r : ℝ), 3 / 2 ≤ r ∧ (h : ℝ) ≤ 2 * k * r ∧
        (R (k + 1) : ℝ) * r ≤ (k + 1) * 2 ^ k ∧
        5 * ((R (k + 1) : ℝ) - h - 1) ≤ 8 * R k * (1 - r / 2 ^ k)) ∨
    (∃ (s c h g : ℕ) (r : ℝ) (α : Type) (_ : Fintype α) (_ : DecidableEq α)
        (C D : Finset α) (dd t : α → ℕ) (inf : α → ℝ),
        c + s = k ∧ 2 ≤ s ∧ 1 ≤ c ∧
        3 / 2 ≤ r ∧ r ≤ 2 ^ s ∧ (h : ℝ) ≤ 2 * s * r ∧
        (R (k + 1) : ℝ) * r ≤ (k + 1) * 2 ^ k ∧
        (5 ≤ k + 1 → ((k : ℝ) + 3) ^ 2 < 2 ^ (g - 1)) ∧ (g : ℝ) - 2 ≤ h ∧
        D ⊆ C ∧ (R (k + 1) : ℝ) - 2 * (2 ^ c - 1) ≤ C.card ∧
        (∑ y ∈ C, inf y / dd y ≤ 1) ∧ (∀ y ∈ C, r ≤ 2 ^ k * inf y) ∧
        (∀ y ∈ C, 1 ≤ dd y) ∧ (∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y) ∧
        (∑ y ∈ D, (t y : ℝ) ≤ 2 ^ c * h) ∧
        (∑ y ∈ C, (t y : ℝ) ≤
          2 ^ c * (h + 1 + 4 * (2 * R k * (1 - r / 2 ^ k) - (R (k + 1) - 1 - 2 * c - h)))) ∧
        5 * ((R (k + 1) : ℝ) + 2 - D.card - 3 * 2 ^ c) ≤ 8 * R k * (1 - r / 2 ^ s) ∧
        (D.card : ℝ) ≤ 2 ^ c * h - (2 ^ c - 1) * (g - 2) ∧
        (s ≤ 4 → (D.card : ℝ) ≤ 2 ^ c * h - (2 ^ c - 1) * (g - 1))) := by
  obtain ⟨cfg, hmin⟩ := exists_config_minEq k
  have hp := cfg.params hS
  by_cases hc : cfg.cval = 0
  · left
    have hsk : cfg.sval = k := by
      have := cfg.cval_add_sval
      omega
    refine ⟨cfg.hval, cfg.rval, hp.2.1, ?_, hp.2.2.2.2, ?_⟩
    · have := hp.2.2.2.1
      rw [hsk] at this
      exact this
    · rw [hval_eq_of_cval_eq_zero hc]
      exact count_c0 hS hc
  · right
    have hc1 : 1 ≤ cfg.cval := Nat.one_le_iff_ne_zero.mpr hc
    -- Lemma 4 for the optimal pair, with the partition of Lemma 7, and the conclusions of
    -- Lemma 8 for this partition
    obtain ⟨κ, _, _, f, P, lab, hfdeg, hfcard, hinfl, hrel, hlab1, hlab2, hconst⟩ :=
      lemma7 cfg.deg cfg.card_rel cfg.irel
    change Partition f cfg.cval (2 ^ cfg.cval) at P
    have h8 := fun j => lemma8 cfg hS P lab hfdeg hfcard hinfl hrel hlab1 hlab2 hconst j
    set C := relSet f \ P.Z with hC
    set D := (univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z with hD
    have hCZ : ∀ y ∈ C, y ∉ P.Z := fun y hy => (mem_sdiff.mp hy).2
    have hDC : D ⊆ C := by
      intro y hy
      obtain ⟨hy1, hyZ⟩ := mem_sdiff.mp hy
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp hy1
      refine mem_sdiff.mpr ⟨?_, hyZ⟩
      rw [← rel_toReal]
      exact rel_deriv_subset _ _ hj
    have hCcard : (R (k + 1) : ℝ) - 2 * (2 ^ cfg.cval - 1) ≤ C.card := by
      have h1 : P.Z.card ≤ 2 * (2 ^ cfg.cval - 1) := P.card_Z_le
      have h2 : (relSet f).card ≤ C.card + P.Z.card := by
        calc (relSet f).card ≤ (relSet f \ P.Z ∪ P.Z).card := by
              refine card_le_card fun y hy => ?_
              by_cases hyZ : y ∈ P.Z
              · exact mem_union_right _ hyZ
              · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hyZ⟩)
          _ ≤ C.card + P.Z.card := card_union_le _ _
      rw [hfcard] at h2
      have h3 : 1 ≤ 2 ^ cfg.cval := Nat.one_le_two_pow
      have h1' : (P.Z.card : ℝ) ≤ 2 * ((2 : ℝ) ^ cfg.cval - 1) := by
        have : (P.Z.card : ℝ) ≤ ((2 * (2 ^ cfg.cval - 1) : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_sub h3] at this
        push_cast at this
        exact this
      have h2' : (R (k + 1) : ℝ) ≤ C.card + P.Z.card := by exact_mod_cast h2
      linarith
    have hcopy : ∀ j, (rel (deriv (P.idx j) (toReal f)) \
        eqIdx (supp (deriv (P.idx j) (toReal f)))).card ≤ cfg.hval := by
      intro j
      have hsuppne : (supp (deriv (P.idx j) (toReal f))).Nonempty := by
        obtain ⟨x, hx⟩ :=
          (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
        exact ⟨x, mem_supp.mpr hx⟩
      have heq : eqCount (supp (deriv (P.idx j) (toReal f))) = cfg.cval := by
        rw [← eqCount_hull hsuppne, ← P.eq_hull j, P.eqCount_eq j]
      exact card_rel_sdiff_eqIdx_le hmin
        ⟨hfdeg, hfcard, P.idx_rel j, (hinfl j).le, (hrel j).le⟩ heq
    have hCt := count_C hS P hfdeg hfcard hinfl hrel hcopy
    have h5 := count_D hS P hfdeg hfcard hinfl hrel
    -- the value `h = ⌊2 s r⌋` bounds `h` of the optimal configuration and every `R(P_j)`
    set h₀ := ⌊2 * (cfg.sval : ℝ) * cfg.rval⌋₊ with hh₀
    have hr0 : (0 : ℝ) ≤ cfg.rval := by linarith [hp.2.1]
    have hh₀le : (h₀ : ℝ) ≤ 2 * cfg.sval * cfg.rval := Nat.floor_le (by positivity)
    have hvh : (cfg.hval : ℝ) ≤ h₀ := by
      have h : cfg.hval ≤ h₀ := Nat.le_floor hp.2.2.2.1
      exact_mod_cast h
    have hRh : ∀ j, ((rel (P.par j)).card : ℝ) ≤ h₀ := fun j => by
      have h : (rel (P.par j)).card ≤ h₀ := Nat.le_floor (h8 j).2.2
      exact_mod_cast h
    have hm1 : 1 ≤ 2 ^ cfg.cval := Nat.one_le_two_pow
    have hmR : ((2 ^ cfg.cval : ℕ) : ℝ) = (2 : ℝ) ^ cfg.cval := by push_cast; ring
    have hgG : ∀ j, (gval (k + 1) : ℝ) - 2 ≤ P.G j := fun j => by
      have := (h8 j).1
      have h' : (gval (k + 1) : ℝ) ≤ 2 + P.G j := by exact_mod_cast this
      linarith
    have hsub : ∀ j, rel (deriv (P.idx j) (toReal f)) \ P.Z ⊆ rel (P.par j) := by
      intro j y hy
      obtain ⟨hyr, hyZ⟩ := mem_sdiff.mp hy
      refine rel_sdiff_eqIdx_subset_rel_param (P.flat j) (fun x hx => ?_) (mem_sdiff.mpr ⟨hyr, ?_⟩)
      · by_contra hne
        exact hx (by rw [P.eq_hull j]; exact subset_hull _ (mem_supp.mpr hne))
      · exact fun h => hyZ (mem_biUnion.mpr ⟨j, mem_univ _, h⟩)
    have hGle : ∀ j, (P.G j : ℝ) ≤ (rel (P.par j)).card := fun j => by
      exact_mod_cast card_le_card (sdiff_subset : rel (P.par j) \ _ ⊆ _)
    have hsum := card_eq_sum_inv P
    rw [← hD] at hsum
    have hper := fun j => sum_inv_le P hm1 j (hsub j)
    have hcoef : (0 : ℝ) ≤ 1 - 1 / ((2 ^ cfg.cval : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact_mod_cast hm1
    have hg2 : (gval (k + 1) : ℝ) - 2 ≤ h₀ :=
      ((hgG 0).trans (hGle 0)).trans (hRh 0)
    have hDt : ∑ y ∈ D, (depCount P y : ℝ) ≤ 2 ^ cfg.cval * h₀ := by
      have hle : ∀ y ∈ D, depCount P y ≤ (idxSet P y).card := by
        intro y hy
        refine card_le_card fun l hl => ?_
        obtain ⟨x, hxA, hx⟩ := (mem_filter.mp hl).2
        obtain ⟨j', -, hj'⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
        obtain ⟨j'', hyj'', hxj''⟩ := P.exists_of_deriv_ne_zero hconst hx ⟨j', hj'⟩
        have hl' : l = j'' := by
          by_contra hne
          exact Finset.disjoint_left.mp (P.pairwiseDisjoint l j'' hne) hxA hxj''
        exact mem_filter.mpr ⟨mem_univ _, hl' ▸ hyj''⟩
      have h1 : ∑ y ∈ D, depCount P y ≤ ∑ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card := by
        rw [← sum_card_idxSet]
        exact sum_le_sum hle
      have h2 : ∀ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card ≤ cfg.hval := by
        intro j
        refine le_trans (card_le_card fun y hy => ?_) (hcopy j)
        obtain ⟨hyr, hyZ⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨hyr, fun h => hyZ (mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩)⟩
        have hne : (supp (deriv (P.idx j) (toReal f))).Nonempty := by
          obtain ⟨x, hx⟩ :=
            (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
          exact ⟨x, mem_supp.mpr hx⟩
        rw [P.eq_hull j, eqIdx_hull hne]
        exact h
      have h3 : ∑ y ∈ D, depCount P y ≤ 2 ^ cfg.cval * cfg.hval := by
        refine h1.trans ?_
        calc ∑ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card ≤ ∑ _j : Fin (2 ^ cfg.cval),
              cfg.hval := sum_le_sum fun j _ => h2 j
          _ = 2 ^ cfg.cval * cfg.hval := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have h3' : ∑ y ∈ D, (depCount P y : ℝ) ≤ 2 ^ cfg.cval * cfg.hval := by exact_mod_cast h3
      calc ∑ y ∈ D, (depCount P y : ℝ) ≤ 2 ^ cfg.cval * cfg.hval := h3'
        _ ≤ 2 ^ cfg.cval * h₀ := mul_le_mul_of_nonneg_left hvh (by positivity)
    have hl : (D.card : ℝ) ≤ 2 ^ cfg.cval * h₀ - (2 ^ cfg.cval - 1) * (gval (k + 1) - 2) := by
      rw [hsum, ← hmR]
      exact sum_le_of_forall hm1 _ (fun j => ((rel (P.par j)).card : ℝ)) (fun j => (P.G j : ℝ))
        _ _ hper hRh hgG
    have hm : cfg.sval ≤ 4 →
        (D.card : ℝ) ≤ 2 ^ cfg.cval * h₀ - (2 ^ cfg.cval - 1) * (gval (k + 1) - 1) := by
      intro _
      have hk4 : 4 ≤ k := by
        refine four_le_k (N := R (k + 1)) (r := cfg.rval) ?_ hp.2.1 hp.2.2.2.2
        have := hS.bad
        have h' : (3 : ℝ) * 2 ^ k ≤ R (k + 1) + 1 := by exact_mod_cast this
        linarith
      have hg4 : (4 : ℝ) ≤ gval (k + 1) := by
        exact_mod_cast four_le_g hk4 (lemma9 hS (by omega))
      rw [hsum, ← hmR]
      refine sum_le_of_forall' hm1 _ (fun j => ((rel (P.par j)).card : ℝ))
        (fun j => (P.G j : ℝ)) _ _ hper hRh fun j => ?_
      by_cases hG : P.G j + 2 ≤ gval (k + 1)
      · -- equality in the hitting bound: the refined energy bound applies
        right
        refine ⟨hgG j, ?_⟩
        have href := (h8 j).2.1 hG
        have h1 : (1 : ℝ) ≤ (cfg.rval - 1) * ((gval (k + 1) : ℝ) - 2) := by
          nlinarith [hp.2.1]
        have h2 : (((rel (P.par j)).card + 1 : ℕ) : ℝ) ≤ 2 * cfg.sval * cfg.rval := by
          push_cast
          linarith
        have h3 : (rel (P.par j)).card + 1 ≤ h₀ := Nat.le_floor h2
        exact_mod_cast h3
      · left
        push Not at hG
        have : gval (k + 1) ≤ P.G j + 1 := by omega
        have : (gval (k + 1) : ℝ) ≤ P.G j + 1 := by exact_mod_cast this
        linarith
    have hCt' : ∑ y ∈ C, (depCount P y : ℝ) ≤
        2 ^ cfg.cval * (h₀ + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
          (R (k + 1) - 1 - 2 * cfg.cval - h₀))) := by
      refine hCt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith
    refine ⟨cfg.sval, cfg.cval, h₀, gval (k + 1), cfg.rval, κ, inferInstance, inferInstance,
      C, D, colDeg f P.Z, depCount P, fun y => infl f y,
      cfg.cval_add_sval, hp.1, hc1, hp.2.1, hp.2.2.1, hh₀le, hp.2.2.2.2, lemma9 hS, hg2,
      hDC, hCcard, sum_infl_div_colDeg_le P.Z C hCZ, ?_, ?_, ?_, hDt, hCt', h5, hl, hm⟩
    · intro y hy
      exact mul_le_mul_of_nonneg_left (cfg.min_infl f y hfdeg hfcard (mem_sdiff.mp hy).1)
        (by positivity)
    · intro y hy
      exact one_le_colDeg (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
    · intro y hy
      have := colDeg_bound P hfdeg (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
      exact_mod_cast this

end MaximalRelevantVariables
end MRV_File_Section6

-- === FILE: UpperBound.lean ===
section MRV_File_UpperBound


/-!
# The upper bound

Sections 4–7 of the paper show that the formula `R_d + 2 = 3 · 2^{d-1}` cannot fail for the first
time at any degree. All the geometric content of Sections 4–6 is packaged by `section_data`
(see `MaximalRelevantVariables.Section6`) into the two arithmetic inputs of `NumericCore`: the case
`c = 0` and the case `c > 0`.
-/


namespace MaximalRelevantVariables

open Finset

/-- **The upper bound.** The formula `R_d + 2 = 3 · 2^{d-1}` cannot fail for the first time at
degree `k + 1`. -/
theorem not_setting (k : ℕ) : ¬ Setting k := by
  intro hS
  have hk : 1 ≤ k := hS.one_le
  have hRk : (R k : ℝ) + 2 = 3 * 2 ^ (k - 1) := by
    exact_mod_cast hS.formula k hk le_rfl
  have hN : (3 : ℝ) * 2 ^ k - 1 ≤ R (k + 1) := by
    have h : (3 : ℝ) * 2 ^ k ≤ (R (k + 1) : ℝ) + 1 := by exact_mod_cast hS.bad
    linarith
  rcases section_data k hS with
    ⟨h, r, hr, hh, hinf, hc0⟩ |
    ⟨s, c, h, g, r, α, _, _, C, D, dd, t, inf, hcs, hs, hc, hr, hr2, hh, hinf, h13, hgh,
      hDC, hC, hsum, hinfy, hdd, hdt, hDt, hCt, hrem, hD, hD'⟩
  · exact numeric_c_zero k h (R (k + 1)) (R k) r hk hRk hN hr hh hinf hc0
  · exact numeric_core k s c h g (R (k + 1)) (R k) r hcs hs hc hRk hN hr hr2 hh hinf h13 hgh
      C D hDC dd t inf hC hsum hinfy hdd hdt hDt hCt hrem hD hD'

end MaximalRelevantVariables
end MRV_File_UpperBound

-- === FILE: Main.lean ===
section MRV_File_Main


/-!
# Theorem 1

The lower bound `R_{d+1} ≥ 2 R_d + 2` is the construction of `Doubling`. The upper bound says
that the formula `R_d + 2 = 3 · 2^{d-1}` cannot fail for the first time at any degree.
-/


namespace MaximalRelevantVariables

lemma R_one : R 1 = 1 := by
  apply le_antisymm
  · exact R_le_of_forall fun n f hf => by simpa using card_relSet_le f hf
  · exact one_le_R le_rfl

/-- `R_d + 2 = 3 · 2^{d-1}` for `d ≥ 1`. -/
theorem R_add_two : ∀ d : ℕ, 1 ≤ d → R d + 2 = 3 * 2 ^ (d - 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [R_one]
    have hk' : R k + 2 = 3 * 2 ^ (k - 1) := ih k (by omega) hk
    have hlow := R_succ_ge hk
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    by_contra hne
    apply not_setting k
    refine ⟨hk, fun j hj1 hjk => ih j (by omega) hj1, ?_⟩
    simp only [Nat.add_sub_cancel] at hne ⊢
    omega

end MaximalRelevantVariables
end MRV_File_Main



namespace MaximalRelevantVariables

theorem walsh_expansion {n : ℕ} (f : BooleanFunction n) (x : Cube n) :
    ((f x : ℤ) : ℝ) = ∑ T : Finset (Fin n), walshCoeff f T * walsh T x := by
  have h := fourier_expansion (toReal f) x
  simp only [walshCoeff_eq_fourier]
  exact h

theorem walshCoeff_unique {n : ℕ} (f : BooleanFunction n) (c : Finset (Fin n) → ℝ)
    (hc : ∀ x : Cube n, ((f x : ℤ) : ℝ) = ∑ T : Finset (Fin n), c T * walsh T x) :
    c = walshCoeff f := by
  funext T
  rw [walshCoeff_eq_fourier]
  exact (fourier_of_eq_sum (φ := toReal f) (fun x => hc x) T).symm

theorem maxRelevant_isGreatest (d : ℕ) : IsGreatest (relevantCounts d) (maxRelevant d) :=
  ⟨maxRelevant_mem d, fun _ hN => le_maxRelevant hN⟩

theorem theorem_1 :
    (∀ d : ℕ, 2 ≤ d → maxRelevant d = 2 * maxRelevant (d - 1) + 2) ∧
    (∀ d : ℕ, 1 ≤ d → maxRelevant d = 3 * 2 ^ (d - 1) - 2) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · have h1 := R_add_two d (by omega)
    have h2 := R_add_two (d - 1) (by omega)
    have hpow : 2 ^ (d - 1) = 2 * 2 ^ (d - 1 - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [← R_eq_maxRelevant, ← R_eq_maxRelevant]
    omega
  · have h1 := R_add_two d hd
    rw [← R_eq_maxRelevant]
    omega

end MaximalRelevantVariables

namespace OMA_MRV_Bridge

open scoped BigOperators ENNReal

private lemma mem_restrictDegree_iff_degOf {n m : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    p ∈ MvPolynomial.restrictDegree (Fin n) ℝ m ↔ ∀ i : Fin n, MvPolynomial.degreeOf i p ≤ m := by
  have hdef : p ∈ MvPolynomial.restrictDegree (Fin n) ℝ m ↔ ∀ s ∈ p.support, ∀ i : Fin n, s i ≤ m := by
    rw [MvPolynomial.restrictDegree, MvPolynomial.mem_restrictSupport_iff, Set.subset_def]
    simp only [Finset.mem_coe, Set.mem_ofPred_eq]
  rw [hdef]
  constructor
  · intro h i
    rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    exact h s hs i
  · intro h s hs i
    exact (MvPolynomial.degreeOf_le_iff.mp (h i)) s hs

private lemma mem_relevantSet_iff {n : ℕ} (g : MaximalRelevantVariables.BooleanFunction n) (i : Fin n) :
    i ∈ MaximalRelevantVariables.relevantSet g ↔ MaximalRelevantVariables.IsRelevant g i := by
  unfold MaximalRelevantVariables.relevantSet
  simp [Finset.mem_filter]

private lemma mem_relevantVars_iff {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    i ∈ OMA.S_relevant_variables_bounded_degree_boolean_functions.relevantVars f ↔
      ∃ x : Fin n → Bool, f (Function.update x i (!(x i))) ≠ f x := by
  unfold OMA.S_relevant_variables_bounded_degree_boolean_functions.relevantVars
  simp [Finset.mem_filter]

private def bToSign (b : Bool) : ℤˣ := if b then -1 else 1
private def signToB (u : ℤˣ) : Bool := decide (u = -1)

private lemma bToSign_signToB (u : ℤˣ) : bToSign (signToB u) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma signToB_bToSign (b : Bool) : signToB (bToSign b) = b := by
  cases b <;> decide

private lemma bToSign_not (b : Bool) : bToSign (!b) = -bToSign b := by
  cases b <;> decide

private lemma bToSign_injective : Function.Injective bToSign := by
  intro a b h
  have := congrArg signToB h
  simpa [signToB_bToSign] using this

private lemma bToSign_toReal (b : Bool) :
    ((bToSign b : ℤ) : ℝ) = 1 - 2 * (if b then (1 : ℝ) else 0) := by
  cases b
  · simp [bToSign]
  · simp [bToSign]; norm_num

private lemma indicator_eq_half (b : Bool) :
    (if b then (1 : ℝ) else 0) = (1 - ((bToSign b : ℤ) : ℝ)) / 2 := by
  cases b <;> simp [bToSign]

private def toMRV {n : ℕ} (f : (Fin n → Bool) → Bool) : MaximalRelevantVariables.BooleanFunction n :=
  fun y => bToSign (f (fun i => signToB (y i)))

private def fromMRV {n : ℕ} (g : MaximalRelevantVariables.BooleanFunction n) : (Fin n → Bool) → Bool :=
  fun x => signToB (g (fun i => bToSign (x i)))

private lemma toMRV_fromMRV {n : ℕ} (g : MaximalRelevantVariables.BooleanFunction n) :
    toMRV (fromMRV g) = g := by
  funext y
  simp [toMRV, fromMRV, bToSign_signToB]

private lemma card_relevantVars_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (OMA.S_relevant_variables_bounded_degree_boolean_functions.relevantVars f).card =
      (MaximalRelevantVariables.relevantSet (toMRV f)).card := by
  congr 1
  ext i
  rw [mem_relevantVars_iff, mem_relevantSet_iff]
  simp only [MaximalRelevantVariables.IsRelevant, toMRV]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => bToSign (x j), ?_⟩
    have hupd : (fun j => signToB (Function.update (fun k => bToSign (x k)) i (-bToSign (x i)) j)) =
        Function.update x i (!(x i)) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [← bToSign_not, signToB_bToSign]
      · simp [hj, signToB_bToSign]
    have hbase : (fun j => signToB (bToSign (x j))) = x := by
      funext j; exact signToB_bToSign (x j)
    rw [hupd, hbase]
    exact fun heq => hx (bToSign_injective heq)
  · rintro ⟨y, hy⟩
    refine ⟨fun j => signToB (y j), ?_⟩
    have hupd : Function.update (fun j => signToB (y j)) i (!(signToB (y i))) =
        fun j => signToB (Function.update y i (-y i) j) := by
      funext j
      by_cases hj : j = i
      · subst hj
        rcases Int.units_eq_one_or (y j) with h | h <;> simp [h, signToB]
      · simp [hj]
    rw [hupd]
    exact fun heq => hy (congrArg bToSign heq)

private lemma eval_prod_half_sub {n : ℕ} (s : Finset (Fin n)) (y : MaximalRelevantVariables.Cube n) :
    ∏ i ∈ s, ((1 - ((y i : ℤ) : ℝ)) / 2) =
      ∑ T ∈ s.powerset, ((2 : ℝ)⁻¹ ^ s.card * (-1 : ℝ) ^ T.card) *
        MaximalRelevantVariables.walsh T y := by
  have h1 : ∏ i ∈ s, ((1 - ((y i : ℤ) : ℝ)) / 2) =
      (2 : ℝ)⁻¹ ^ s.card * ∏ i ∈ s, (1 + (-((y i : ℤ) : ℝ))) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [h1, Finset.prod_one_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_neg]
  simp only [MaximalRelevantVariables.walsh]
  ring

private lemma degree_le_of_DegreeAtMost {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : OMA.S_relevant_variables_bounded_degree_boolean_functions.DegreeAtMost f d) :
    MaximalRelevantVariables.degree (toMRV f) ≤ d := by
  classical
  obtain ⟨p, hp_ml, hp_deg, hp_eval⟩ := hf
  have hml : ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ 1 := by
    intro m hm i
    exact (MvPolynomial.degreeOf_le_iff.mp ((mem_restrictDegree_iff_degOf p).mp hp_ml i)) m hm
  let c : Finset (Fin n) → ℝ := fun T =>
    (if T = ∅ then (1 : ℝ) else 0) -
      2 * ∑ m ∈ p.support, if T ⊆ m.support then
        MvPolynomial.coeff m p * ((2 : ℝ)⁻¹ ^ m.support.card * (-1 : ℝ) ^ T.card) else 0
  have hsupp_card : ∀ m ∈ p.support, m.support.card ≤ d := by
    intro m hm
    have hsum : m.sum (fun _ e => e) = m.support.card := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle : m i ≤ 1 := hml m hm i
      omega
    have hle_tot : m.sum (fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun s => s.sum fun _ e => e) hm
    omega
  have hc_zero : ∀ T : Finset (Fin n), d < T.card → c T = 0 := by
    intro T hT
    have hne : T ≠ ∅ := by intro h; subst h; simp at hT
    simp only [c, if_neg hne, zero_sub, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hns : ¬ T ⊆ m.support := fun hsub => by
      have := Finset.card_le_card hsub
      have := hsupp_card m hm
      omega
    simp [hns]
  have heq : ∀ y : MaximalRelevantVariables.Cube n,
      ((toMRV f y : ℤ) : ℝ) = ∑ T : Finset (Fin n), c T * MaximalRelevantVariables.walsh T y := by
    intro y
    let x : Fin n → Bool := fun i => signToB (y i)
    have hx_pt : ∀ i : Fin n,
        OMA.S_relevant_variables_bounded_degree_boolean_functions.toPoint x i =
          (1 - ((y i : ℤ) : ℝ)) / 2 := by
      intro i
      simp only [OMA.S_relevant_variables_bounded_degree_boolean_functions.toPoint, x]
      rw [indicator_eq_half, bToSign_signToB]
    have hfp : ((toMRV f y : ℤ) : ℝ) =
        1 - 2 * MvPolynomial.eval (OMA.S_relevant_variables_bounded_degree_boolean_functions.toPoint x) p := by
      change ((bToSign (f x) : ℤ) : ℝ) = _
      rw [bToSign_toReal, hp_eval x]
    rw [hfp, MvPolynomial.eval_eq']
    have hmon : ∀ m ∈ p.support,
        (∏ i, OMA.S_relevant_variables_bounded_degree_boolean_functions.toPoint x i ^ m i) =
          ∏ i ∈ m.support, ((1 - ((y i : ℤ) : ℝ)) / 2) := by
      intro m hm
      rw [← Finset.prod_subset (Finset.subset_univ m.support)]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle : m i ≤ 1 := hml m hm i
        have h1 : m i = 1 := by omega
        rw [h1, pow_one, hx_pt i]
      · intro i _ hi
        have h0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
        rw [h0, pow_zero]
    have hsum_eq :
        ∑ m ∈ p.support, MvPolynomial.coeff m p *
            ∏ i, OMA.S_relevant_variables_bounded_degree_boolean_functions.toPoint x i ^ m i =
        ∑ m ∈ p.support, ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))),
          (if T ⊆ m.support then
            MvPolynomial.coeff m p * ((2 : ℝ)⁻¹ ^ m.support.card * (-1 : ℝ) ^ T.card) else 0) *
            MaximalRelevantVariables.walsh T y := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hmon m hm, eval_prod_half_sub, Finset.mul_sum]
      have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T ⊆ m.support) =
          m.support.powerset := by
        ext T; simp [Finset.mem_powerset]
      have hrhs : ∑ T : Finset (Fin n),
          (if T ⊆ m.support then
            MvPolynomial.coeff m p * ((2 : ℝ)⁻¹ ^ m.support.card * (-1 : ℝ) ^ T.card) else 0) *
            MaximalRelevantVariables.walsh T y =
          ∑ T ∈ m.support.powerset,
            (MvPolynomial.coeff m p * ((2 : ℝ)⁻¹ ^ m.support.card * (-1 : ℝ) ^ T.card)) *
              MaximalRelevantVariables.walsh T y := by
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
      rw [hrhs]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [hsum_eq, Finset.sum_comm]
    have h1eq : (1 : ℝ) = ∑ T : Finset (Fin n),
        (if T = ∅ then (1 : ℝ) else 0) * MaximalRelevantVariables.walsh T y := by
      simp [MaximalRelevantVariables.walsh]
    calc (1 : ℝ) - 2 * ∑ T : Finset (Fin n), ∑ m ∈ p.support,
            (if T ⊆ m.support then
              MvPolynomial.coeff m p * ((2 : ℝ)⁻¹ ^ m.support.card * (-1 : ℝ) ^ T.card) else 0) *
              MaximalRelevantVariables.walsh T y
        = (∑ T : Finset (Fin n),
            (if T = ∅ then (1 : ℝ) else 0) * MaximalRelevantVariables.walsh T y) -
          ∑ T : Finset (Fin n), 2 * ∑ m ∈ p.support,
            (if T ⊆ m.support then
              MvPolynomial.coeff m p * ((2 : ℝ)⁻¹ ^ m.support.card * (-1 : ℝ) ^ T.card) else 0) *
              MaximalRelevantVariables.walsh T y := by rw [← h1eq, Finset.mul_sum]
      _ = ∑ T : Finset (Fin n), c T * MaximalRelevantVariables.walsh T y := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun T _ => ?_
          simp only [c, sub_mul]
          congr 1
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  have hwc : c = MaximalRelevantVariables.walshCoeff (toMRV f) :=
    MaximalRelevantVariables.walshCoeff_unique (toMRV f) c heq
  unfold MaximalRelevantVariables.degree
  refine Finset.sup_le fun T hT => ?_
  simp only [MaximalRelevantVariables.spectrumSupport, Finset.mem_filter, Finset.mem_univ,
    true_and, ← hwc] at hT
  by_contra hgt
  exact hT (hc_zero T (Nat.lt_of_not_le hgt))

private lemma degreeOf_lin_of_ne {n : ℕ} {i b : Fin n} (h : b ≠ i) :
    MvPolynomial.degreeOf i (1 - 2 * MvPolynomial.X b : MvPolynomial (Fin n) ℝ) = 0 := by
  refine Nat.le_zero.mp ?_
  refine le_trans (MvPolynomial.degreeOf_sub_le i _ _) (max_le (by simp) ?_)
  refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
  have h2 : MvPolynomial.degreeOf i (2 : MvPolynomial (Fin n) ℝ) = 0 := by
    rw [show (2 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (2 : ℝ) from
      (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ) 2).symm]
    exact MvPolynomial.degreeOf_C (2 : ℝ) i
  have hX : MvPolynomial.degreeOf i (MvPolynomial.X b : MvPolynomial (Fin n) ℝ) = 0 := by
    rw [MvPolynomial.degreeOf_X_of_ne h.symm]
  rw [h2, hX]

private lemma degreeOf_lin_self {n : ℕ} (i : Fin n) :
    MvPolynomial.degreeOf i (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ≤ 1 := by
  refine le_trans (MvPolynomial.degreeOf_sub_le i _ _) (max_le (by simp) ?_)
  refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
  have h2 : MvPolynomial.degreeOf i (2 : MvPolynomial (Fin n) ℝ) = 0 := by
    rw [show (2 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (2 : ℝ) from
      (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ) 2).symm]
    exact MvPolynomial.degreeOf_C (2 : ℝ) i
  have hX : MvPolynomial.degreeOf i (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ≤ 1 := by
    simp
  rw [h2, zero_add]
  exact hX

private lemma degreeOf_prod_lin_of_notMem {n : ℕ} {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) :
    MvPolynomial.degreeOf i (∏ j ∈ s, (1 - 2 * MvPolynomial.X j : MvPolynomial (Fin n) ℝ)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    have hbi : b ≠ i := fun h => hi (h ▸ Finset.mem_insert_self b t)
    have hit : i ∉ t := fun h => hi (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb]
    refine Nat.le_zero.mp ?_
    refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
    rw [degreeOf_lin_of_ne hbi, ih hit]

private lemma prod_lin_mem_restrictDegree {n : ℕ} (T : Finset (Fin n)) :
    (∏ i ∈ T, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) ∈
      MvPolynomial.restrictDegree (Fin n) ℝ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mem_restrictDegree_iff_degOf]
    intro i; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mem_restrictDegree_iff_degOf]
    intro i
    by_cases hia : i = a
    · subst hia
      refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
      rw [degreeOf_prod_lin_of_notMem ha, add_zero]
      exact degreeOf_lin_self i
    · refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
      rw [degreeOf_lin_of_ne (Ne.symm hia), zero_add]
      exact (mem_restrictDegree_iff_degOf _).mp ih i

private lemma totalDegree_prod_lin_le {n : ℕ} (T : Finset (Fin n)) :
    (∏ i ∈ T, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ T.card := by
  classical
  refine le_trans (MvPolynomial.totalDegree_finsetProd T _) ?_
  calc ∑ i ∈ T, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree
      ≤ ∑ _i ∈ T, 1 := Finset.sum_le_sum fun i _ => by
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have h2 : (2 : MvPolynomial (Fin n) ℝ).totalDegree = 0 := by
          rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := ℝ)) 2]
          exact MvPolynomial.totalDegree_C (2 : ℝ)
        rw [h2, zero_add, MvPolynomial.totalDegree_X]
    _ = T.card := by simp

private lemma DegreeAtMost_of_degree_le {n d : ℕ} {g : MaximalRelevantVariables.BooleanFunction n}
    (hg : MaximalRelevantVariables.degree g ≤ d) :
    OMA.S_relevant_variables_bounded_degree_boolean_functions.DegreeAtMost (fromMRV g) d := by
  classical
  let q : MvPolynomial (Fin n) ℝ :=
    ∑ T ∈ MaximalRelevantVariables.spectrumSupport g,
      MvPolynomial.C (MaximalRelevantVariables.walshCoeff g T) *
        ∏ i ∈ T, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin n) ℝ)
  let p : MvPolynomial (Fin n) ℝ := MvPolynomial.C ((2 : ℝ)⁻¹) * (1 - q)
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [mem_restrictDegree_iff_degOf]
    intro i
    refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    refine le_trans (MvPolynomial.degreeOf_sub_le i _ _) (max_le (by simp) ?_)
    refine le_trans (MvPolynomial.degreeOf_sum_le i _ _) ?_
    refine Finset.sup_le fun T _ => ?_
    refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    exact (mem_restrictDegree_iff_degOf _).mp (prod_lin_mem_restrictDegree T) i
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    refine Finset.sup_le fun T hT => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (totalDegree_prod_lin_le T) ?_
    exact le_trans (Finset.le_sup (f := Finset.card) hT) hg
  · intro x
    let y : MaximalRelevantVariables.Cube n := fun i => bToSign (x i)
    have hq_eval : MvPolynomial.eval (OMA.S_relevant_variables_bounded_degree_boolean_functions.toPoint x) q =
        ((g y : ℤ) : ℝ) := by
      have hexp := MaximalRelevantVariables.walsh_expansion g y
      rw [hexp]
      have hsub : ∑ T : Finset (Fin n),
            MaximalRelevantVariables.walshCoeff g T * MaximalRelevantVariables.walsh T y =
          ∑ T ∈ MaximalRelevantVariables.spectrumSupport g,
            MaximalRelevantVariables.walshCoeff g T * MaximalRelevantVariables.walsh T y := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_
        simp only [MaximalRelevantVariables.spectrumSupport, Finset.mem_filter, Finset.mem_univ,
          true_and, not_not] at hT
        simp [hT]
      rw [hsub]
      simp only [q, map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_sub, map_one,
        map_ofNat, MvPolynomial.eval_X, MaximalRelevantVariables.walsh]
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [OMA.S_relevant_variables_bounded_degree_boolean_functions.toPoint, y, bToSign_toReal]
    simp only [p, map_mul, MvPolynomial.eval_C, map_sub, map_one, hq_eval, fromMRV]
    change (2 : ℝ)⁻¹ * (1 - ((g y : ℤ) : ℝ)) = if signToB (g y) then (1 : ℝ) else 0
    rw [indicator_eq_half (signToB (g y)), bToSign_signToB]
    ring

private lemma pad_cube_deg_and_rel {m n d : ℕ} (hmn : m ≤ n)
    (g : MaximalRelevantVariables.BooleanFunction m)
    (hg_deg : MaximalRelevantVariables.degree g ≤ d) :
    ∃ g' : MaximalRelevantVariables.BooleanFunction n,
      MaximalRelevantVariables.degree g' ≤ d ∧
      (MaximalRelevantVariables.relevantSet g').card =
        (MaximalRelevantVariables.relevantSet g).card := by
  classical
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let g' : MaximalRelevantVariables.BooleanFunction n := fun y => g (fun i => y (emb i))
  refine ⟨g', ?_, ?_⟩
  · let c : Finset (Fin n) → ℝ := fun T =>
      if h : ∃ S : Finset (Fin m), S.map emb = T then
        MaximalRelevantVariables.walshCoeff g h.choose
      else 0
    have heq : ∀ y : MaximalRelevantVariables.Cube n,
        ((g' y : ℤ) : ℝ) = ∑ T : Finset (Fin n), c T * MaximalRelevantVariables.walsh T y := by
      intro y
      have hexp := MaximalRelevantVariables.walsh_expansion g (fun i => y (emb i))
      change ((g (fun i => y (emb i)) : ℤ) : ℝ) = _
      rw [hexp]
      have hmap_eq : ∀ S : Finset (Fin m),
          c (S.map emb) * MaximalRelevantVariables.walsh (S.map emb) y =
            MaximalRelevantVariables.walshCoeff g S *
              MaximalRelevantVariables.walsh S (fun i => y (emb i)) := by
        intro S
        have hex : ∃ S' : Finset (Fin m), S'.map emb = S.map emb := ⟨S, rfl⟩
        have hch : hex.choose = S := Finset.map_injective emb hex.choose_spec
        simp only [c, dif_pos hex, hch, MaximalRelevantVariables.walsh, Finset.prod_map]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun S : Finset (Fin m) => S.map emb)))]
      · rw [Finset.sum_image (fun a _ b _ h => Finset.map_injective emb h)]
        exact Finset.sum_congr rfl fun S _ => hmap_eq S
      · intro T _ hT
        have hne : ¬ ∃ S : Finset (Fin m), S.map emb = T := fun ⟨S, hS⟩ =>
          hT (Finset.mem_image.mpr ⟨S, Finset.mem_univ _, hS⟩)
        simp [c, dif_neg hne]
    have hwc : c = MaximalRelevantVariables.walshCoeff g' :=
      MaximalRelevantVariables.walshCoeff_unique g' c heq
    unfold MaximalRelevantVariables.degree
    refine Finset.sup_le fun T hT => ?_
    simp only [MaximalRelevantVariables.spectrumSupport, Finset.mem_filter, Finset.mem_univ,
      true_and, ← hwc] at hT
    by_cases hex : ∃ S : Finset (Fin m), S.map emb = T
    · simp only [c, dif_pos hex] at hT
      have hS_mem : hex.choose ∈ MaximalRelevantVariables.spectrumSupport g := by
        simp [MaximalRelevantVariables.spectrumSupport, hT]
      have hcard : T.card = hex.choose.card := by
        have hspec := congrArg Finset.card hex.choose_spec
        rw [Finset.card_map] at hspec
        exact hspec.symm
      rw [hcard]
      exact le_trans (Finset.le_sup (f := Finset.card) hS_mem) hg_deg
    · simp [c, dif_neg hex] at hT
  · have hset : MaximalRelevantVariables.relevantSet g' =
        (MaximalRelevantVariables.relevantSet g).map emb := by
      ext j
      rw [mem_relevantSet_iff, Finset.mem_map]
      simp only [mem_relevantSet_iff, MaximalRelevantVariables.IsRelevant, g']
      constructor
      · rintro ⟨y, hy⟩
        have hmem : ∃ i : Fin m, emb i = j := by
          by_contra hnone
          push Not at hnone
          have heq_in : (fun i => Function.update y j (-y j) (emb i)) = fun i => y (emb i) := by
            funext i
            exact Function.update_of_ne (hnone i) (-y j) y
          rw [heq_in] at hy
          exact hy rfl
        obtain ⟨i, rfl⟩ := hmem
        refine ⟨i, ⟨fun k => y (emb k), ?_⟩, rfl⟩
        have heq_in : (fun k => Function.update y (emb i) (-y (emb i)) (emb k)) =
            Function.update (fun k => y (emb k)) i (-y (emb i)) := by
          funext k
          by_cases hk : k = i
          · subst hk; simp
          · have hne : emb k ≠ emb i := fun h => hk (emb.injective h)
            simp [hk, hne]
        rw [heq_in] at hy
        exact hy
      · rintro ⟨i, ⟨x, hx⟩, rfl⟩
        let y : MaximalRelevantVariables.Cube n := fun j =>
          if h : j.val < m then x ⟨j.val, h⟩ else 1
        refine ⟨y, ?_⟩
        have hbase : (fun k => y (emb k)) = x := by
          funext k; simp [y, emb, k.isLt]
        have hupd : (fun k => Function.update y (emb i) (-y (emb i)) (emb k)) =
            Function.update x i (-x i) := by
          funext k
          by_cases hk : k = i
          · subst hk; simp [y, emb, k.isLt]
          · have hne : emb k ≠ emb i := fun h => hk (emb.injective h)
            simp [hk, y, emb, k.isLt]
        rw [hupd, hbase]
        exact hx
    rw [hset, Finset.card_map]

theorem main_proof :
    (∀ d : ℕ, 1 ≤ d →
      OMA.S_relevant_variables_bounded_degree_boolean_functions.maxRelevant d =
        ((3 * 2 ^ (d - 1) - 2 : ℕ) : ℕ∞)) ∧
    OMA.S_relevant_variables_bounded_degree_boolean_functions.C44 = 3 / 2 := by
  have hMRV : ∀ d : ℕ, 1 ≤ d → MaximalRelevantVariables.maxRelevant d = 3 * 2 ^ (d - 1) - 2 :=
    MaximalRelevantVariables.theorem_1.2
  have hR : ∀ d : ℕ, 1 ≤ d →
      OMA.S_relevant_variables_bounded_degree_boolean_functions.maxRelevant d =
        ((3 * 2 ^ (d - 1) - 2 : ℕ) : ℕ∞) := by
    intro d hd
    apply le_antisymm
    · refine iSup₂_le fun n _ => iSup₂_le fun f hf => ?_
      rw [Nat.cast_le]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Finset.eq_empty_of_isEmpty (OMA.S_relevant_variables_bounded_degree_boolean_functions.relevantVars f)]
        simp
      · have hdeg := degree_le_of_DegreeAtMost hf
        have hmem : (MaximalRelevantVariables.relevantSet (toMRV f)).card ∈
            MaximalRelevantVariables.relevantCounts d := ⟨n, hn, toMRV f, hdeg, rfl⟩
        have hle := (MaximalRelevantVariables.maxRelevant_isGreatest d).2 hmem
        rw [hMRV d hd] at hle
        rw [card_relevantVars_eq f]
        exact hle
    · obtain ⟨m, _, g, hg_deg, hg_card⟩ := (MaximalRelevantVariables.maxRelevant_isGreatest d).1
      rw [hMRV d hd] at hg_card
      let n : ℕ := max m d
      obtain ⟨g', hg'_deg, hg'_card⟩ := pad_cube_deg_and_rel (le_max_left m d) g hg_deg
      let f : (Fin n → Bool) → Bool := fromMRV g'
      have hf_deg : OMA.S_relevant_variables_bounded_degree_boolean_functions.DegreeAtMost f d :=
        DegreeAtMost_of_degree_le hg'_deg
      have hf_card : (OMA.S_relevant_variables_bounded_degree_boolean_functions.relevantVars f).card =
          3 * 2 ^ (d - 1) - 2 := by
        rw [card_relevantVars_eq f, toMRV_fromMRV g', hg'_card, hg_card]
      calc ((3 * 2 ^ (d - 1) - 2 : ℕ) : ℕ∞)
          = ((OMA.S_relevant_variables_bounded_degree_boolean_functions.relevantVars f).card : ℕ∞) := by
            rw [hf_card]
        _ ≤ OMA.S_relevant_variables_bounded_degree_boolean_functions.maxRelevantOn d n :=
            le_iSup₂_of_le f hf_deg le_rfl
        _ ≤ OMA.S_relevant_variables_bounded_degree_boolean_functions.maxRelevant d :=
            le_iSup₂_of_le n (le_max_right m d) le_rfl
  refine ⟨hR, ?_⟩
  apply le_antisymm
  · refine iSup₂_le fun d hd => ?_
    change (OMA.S_relevant_variables_bounded_degree_boolean_functions.maxRelevant d : ENNReal) / 2 ^ d ≤ 3 / 2
    rw [hR d hd]
    have hle_nat : (3 * 2 ^ (d - 1) - 2 : ℕ) * 2 ≤ 3 * 2 ^ d := by
      have hp : 2 ^ d = 2 * 2 ^ (d - 1) := by
        rw [← pow_succ']
        congr 1; omega
      omega
    have h2ne : ((2 : ENNReal) ^ d) ≠ 0 := by positivity
    have h2top : ((2 : ENNReal) ^ d) ≠ ⊤ := by finiteness
    rw [ENNReal.div_le_iff_le_mul (Or.inl h2ne) (Or.inl h2top)]
    have h2ne' : (2 : ENNReal) ≠ 0 := by norm_num
    have h2top' : (2 : ENNReal) ≠ ⊤ := by norm_num
    have hcast : ((3 * 2 ^ (d - 1) - 2 : ℕ) : ENNReal) ≤ 3 / 2 * 2 ^ d := by
      have hmul : (3 : ENNReal) / 2 * 2 ^ d = (3 * 2 ^ d : ENNReal) / 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [hmul, ENNReal.le_div_iff_mul_le (Or.inl h2ne') (Or.inl h2top')]
      exact_mod_cast hle_nat
    exact_mod_cast hcast
  · by_contra hlt
    push Not at hlt
    set C := OMA.S_relevant_variables_bounded_degree_boolean_functions.C44 with hCdef
    have hCtop : C ≠ ⊤ := ne_top_of_lt hlt
    have hpos : (0 : ℝ) < (3 / 2 : ℝ) - C.toReal := by
      have h1 : C.toReal < ((3 : ENNReal) / 2).toReal :=
        ENNReal.toReal_strict_mono (by finiteness) hlt
      have h2 : ((3 : ENNReal) / 2).toReal = (3 / 2 : ℝ) := by
        rw [ENNReal.toReal_div]; norm_num
      linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
      (show (0 : ℝ) < ((3 / 2 : ℝ) - C.toReal) / 2 by linarith)
      (by norm_num : (1 / 2 : ℝ) < 1)
    let d := k + 1
    have hstep : (((3 * 2 ^ (d - 1) - 2 : ℕ) : ENNReal) / 2 ^ d) ≤ C := by
      calc (((3 * 2 ^ (d - 1) - 2 : ℕ) : ENNReal) / 2 ^ d)
          = (OMA.S_relevant_variables_bounded_degree_boolean_functions.maxRelevant d : ENNReal) / 2 ^ d := by
            rw [hR d (by omega)]; norm_cast
        _ ≤ C := le_iSup₂_of_le d (by omega) le_rfl
    have hreal : ((3 * 2 ^ (d - 1) - 2 : ℕ) : ℝ) / (2 : ℝ) ^ d ≤ C.toReal := by
      have h1 := ENNReal.toReal_mono hCtop hstep
      have h2 : ((((3 * 2 ^ (d - 1) - 2 : ℕ) : ENNReal) / 2 ^ d)).toReal =
          ((3 * 2 ^ (d - 1) - 2 : ℕ) : ℝ) / (2 : ℝ) ^ d := by
        rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
      linarith
    have hge3 : 2 ≤ 3 * 2 ^ (d - 1) := by
      have : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
      omega
    have hlhs : ((3 * 2 ^ (d - 1) - 2 : ℕ) : ℝ) / (2 : ℝ) ^ d = (3 / 2 : ℝ) - 2 / (2 : ℝ) ^ d := by
      rw [Nat.cast_sub hge3]
      push_cast
      have : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
        rw [← pow_succ']; congr 1
      rw [this]
      field_simp
    have h2d : 2 / (2 : ℝ) ^ d = (1 / 2 : ℝ) ^ k := by
      change 2 / (2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k
      rw [pow_succ', one_div_pow]
      field_simp
    rw [hlhs, h2d] at hreal
    linarith

end OMA_MRV_Bridge


theorem OMA.solution :
    type_of% @OMA.S_relevant_variables_bounded_degree_boolean_functions.main :=
  OMA_MRV_Bridge.main_proof
