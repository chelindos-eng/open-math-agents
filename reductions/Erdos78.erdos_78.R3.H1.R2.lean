import OMAReductions.R_Erdos78_erdos_78_R3
import Mathlib

/-
# Walsh-Hadamard Fourier Subspace-Bias Reduction for Erdős 78 (`R3.H1.R2`)

Reduces `OMA.R_Erdos78_erdos_78_R3.H1` (explicit weakly-explicit subspace-evasive vectors in `𝔽₂ᵐ`,
Problem 1 of Pudlák-Rödl 2004) to two independent hypotheses:

* `H1` (pure Fourier / Walsh-Hadamard bias core): a polynomial-time single-bit oracle
  `g : List Bool × ℕ × ℕ → Bool` defining `N` vectors `v 0, ..., v (N - 1) ∈ 𝔽₂ᵐ` at fixed
  dimension `m = 4 * (Nat.log2 N + 1)` such that for every linear subspace `W ≤ 𝔽₂ᵐ` of exact
  dimension `m / 2 = 2 * (Nat.log2 N + 1)`, the sum of signed Walsh-Hadamard biases
  `∑ α ∈ W \ {0}, ∑ x < N, (-1)^(α ⬝ᵥ v x)` is strictly less than `c * 2^(m/2) * log N`.
  Non-constructively, a uniformly random family achieves this for `c > 4 / log 2` by the union
  bound over the at most `4 * 2^(m^2/4)` half-dimensional subspaces.
* `H2` (poly-time vector assembly): iterating a polynomial-time bit oracle over
  `i ∈ List.range (4 * (Nat.log2 xs.length + 1))` remains polynomial-time.

`main` proves unconditionally via exact `𝔽₂` character-sum orthogonality, the dual-annihilator
dimension identity, subspace shrinking, and the unconditional bound `N < 2^(m/2)` that `H1` and `H2`
imply `OMA.R_Erdos78_erdos_78_R3.H1`.
-/

namespace OMA.R_Erdos78_erdos_78_R3_H1_R2

open Filter Real ComplexityTheory Module
open scoped Classical

private lemma zmod2_val_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  fin_cases a <;> fin_cases b <;> decide

private lemma char_sum_submodule {m : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2))
    (u : Fin m → ZMod 2) :
    ∑ α : W, (-1 : ℤ) ^ (α.1 ⬝ᵥ u).val =
      if (∀ α ∈ W, α ⬝ᵥ u = 0) then (2 : ℤ) ^ finrank (ZMod 2) W else 0 := by
  split_ifs with h
  · have hterm : ∀ α : W, (-1 : ℤ) ^ (α.1 ⬝ᵥ u).val = 1 := fun α => by
      rw [h α.1 α.2]; simp
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : Fintype.card W = 2 ^ finrank (ZMod 2) W := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
      simpa [ZMod.card] using this
    exact_mod_cast hcard
  · push Not at h
    obtain ⟨β, hβW, hβne⟩ := h
    have hβ1 : β ⬝ᵥ u = 1 := (zmod2_val_eq_zero_or_one (β ⬝ᵥ u)).resolve_left hβne
    let S : ℤ := ∑ α : W, (-1 : ℤ) ^ (α.1 ⬝ᵥ u).val
    let e : W ≃ W := Equiv.addRight ⟨β, hβW⟩
    have hS : S = -S := by
      have h1 : S = ∑ α : W, (-1 : ℤ) ^ ((e α).1 ⬝ᵥ u).val :=
        (Equiv.sum_comp e (fun α : W => (-1 : ℤ) ^ (α.1 ⬝ᵥ u).val)).symm
      calc S = ∑ α : W, (-1 : ℤ) ^ ((e α).1 ⬝ᵥ u).val := h1
        _ = ∑ α : W, -((-1 : ℤ) ^ (α.1 ⬝ᵥ u).val) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            change (-1 : ℤ) ^ ((α.1 + β) ⬝ᵥ u).val = _
            rw [add_dotProduct, hβ1, neg_one_pow_zmod2_add, ZMod.val_one]
            norm_num
        _ = -S := by rw [Finset.sum_neg_distrib]
    omega

private lemma count_annihilator_eq_fourier {m N : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2))
    (v : ℕ → Fin m → ZMod 2) :
    (2 : ℤ) ^ finrank (ZMod 2) W *
        ((Finset.range N).filter (fun x => ∀ α ∈ W, α ⬝ᵥ v x = 0)).card =
      (N : ℤ) +
        ∑ α ∈ Finset.univ.filter (fun α : Fin m → ZMod 2 => α ∈ W ∧ α ≠ 0),
          ∑ x ∈ Finset.range N, (-1 : ℤ) ^ (α ⬝ᵥ v x).val := by
  have hsum_eq :
      ∑ x ∈ Finset.range N, ∑ α : W, (-1 : ℤ) ^ (α.1 ⬝ᵥ v x).val =
        (2 : ℤ) ^ finrank (ZMod 2) W *
          ((Finset.range N).filter (fun x => ∀ α ∈ W, α ⬝ᵥ v x = 0)).card := by
    calc ∑ x ∈ Finset.range N, ∑ α : W, (-1 : ℤ) ^ (α.1 ⬝ᵥ v x).val
        = ∑ x ∈ Finset.range N,
            if (∀ α ∈ W, α ⬝ᵥ v x = 0) then (2 : ℤ) ^ finrank (ZMod 2) W else 0 := by
          refine Finset.sum_congr rfl fun x _ => char_sum_submodule W (v x)
      _ = ∑ _x ∈ (Finset.range N).filter (fun x => ∀ α ∈ W, α ⬝ᵥ v x = 0),
            (2 : ℤ) ^ finrank (ZMod 2) W := by
          rw [Finset.sum_filter]
      _ = (2 : ℤ) ^ finrank (ZMod 2) W *
            ((Finset.range N).filter (fun x => ∀ α ∈ W, α ⬝ᵥ v x = 0)).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hsum_eq, Finset.sum_comm]
  have hsub :
      ∑ α : W, ∑ x ∈ Finset.range N, (-1 : ℤ) ^ (α.1 ⬝ᵥ v x).val =
        ∑ α ∈ Finset.univ.filter (fun α : Fin m → ZMod 2 => α ∈ W),
          ∑ x ∈ Finset.range N, (-1 : ℤ) ^ (α ⬝ᵥ v x).val := by
    symm
    refine Finset.sum_bij (fun α hα => (⟨α, (Finset.mem_filter.mp hα).2⟩ : W))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
      (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hsub]
  have hzero_mem : (0 : Fin m → ZMod 2) ∈ Finset.univ.filter (fun α : Fin m → ZMod 2 => α ∈ W) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.zero_mem⟩
  rw [← Finset.add_sum_erase _ _ hzero_mem]
  have hdc : ∑ x ∈ Finset.range N, (-1 : ℤ) ^ ((0 : Fin m → ZMod 2) ⬝ᵥ v x).val = (N : ℤ) := by
    simp
  rw [hdc]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext α
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

private lemma exists_ortho_submodule_finrank_eq {m d : ℕ}
    (U : Submodule (ZMod 2) (Fin m → ZMod 2)) (hU : finrank (ZMod 2) U ≤ d) (hd : 2 * d ≤ m) :
    ∃ W : Submodule (ZMod 2) (Fin m → ZMod 2),
      finrank (ZMod 2) W = d ∧ ∀ u ∈ U, ∀ α ∈ W, α ⬝ᵥ u = 0 := by
  let e := dotProductEquiv (ZMod 2) (Fin m)
  let D : Submodule (ZMod 2) (Fin m → ZMod 2) :=
    U.dualAnnihilator.map (e.symm : Module.Dual (ZMod 2) (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
  have hDdim : d ≤ finrank (ZMod 2) D := by
    have hmap : finrank (ZMod 2) D = finrank (ZMod 2) U.dualAnnihilator :=
      LinearEquiv.finrank_map_eq e.symm U.dualAnnihilator
    have hadd : finrank (ZMod 2) U + finrank (ZMod 2) U.dualAnnihilator = m := by
      rw [Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_fin_fun]
    omega
  let b := Module.finBasis (ZMod 2) D
  let f : Fin d → (Fin m → ZMod 2) := fun j => (b (Fin.castLE hDdim j)).1
  have hf_li : LinearIndependent (ZMod 2) f :=
    (b.linearIndependent.comp (Fin.castLE hDdim) (Fin.castLE_injective hDdim)).map'
      D.subtype D.ker_subtype
  refine ⟨Submodule.span (ZMod 2) (Set.range f), ?_, ?_⟩
  · rw [finrank_span_eq_card hf_li, Fintype.card_fin]
  · intro u hu α hα
    have hαD : α ∈ D := by
      have hle : Submodule.span (ZMod 2) (Set.range f) ≤ D := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact (b (Fin.castLE hDdim j)).2
      exact hle hα
    rcases hαD with ⟨φ, hφ, rfl⟩
    have h0 : φ u = 0 := (Submodule.mem_dualAnnihilator φ).mp hφ u hu
    change (e.symm φ) ⬝ᵥ u = 0
    exact (congrArg (fun ψ => ψ u) (e.apply_symm_apply φ)).trans h0

private lemma lt_sq_two_pow_log2_succ (N : ℕ) : N < 2 ^ (2 * (Nat.log2 N + 1)) := by
  have h1 : N < 2 ^ (Nat.log2 N + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have h2 : 2 ^ (Nat.log2 N + 1) ≤ 2 ^ (2 * (Nat.log2 N + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact lt_of_lt_of_le h1 h2

private lemma ncard_le_filter_card {m N : ℕ} (v : ℕ → Fin m → ZMod 2)
    (U : Submodule (ZMod 2) (Fin m → ZMod 2)) (W : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hortho : ∀ u ∈ U, ∀ α ∈ W, α ⬝ᵥ u = 0) :
    Set.ncard {x : ℕ | x < N ∧ v x ∈ U} ≤
      ((Finset.range N).filter (fun x => ∀ α ∈ W, α ⬝ᵥ v x = 0)).card := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ ((Finset.range N).filter _).finite_toSet
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
  exact ⟨hx.1, fun α hα => hortho (v x) hx.2 α hα⟩

def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ g : List Bool × ℕ × ℕ → Bool, IsPolyTime g ∧
    ∀ᶠ N : ℕ in atTop,
      ∀ W : Submodule (ZMod 2) (Fin (4 * (Nat.log2 N + 1)) → ZMod 2),
        finrank (ZMod 2) W = 2 * (Nat.log2 N + 1) →
        ((∑ α ∈ Finset.univ.filter (fun α : Fin (4 * (Nat.log2 N + 1)) → ZMod 2 => α ∈ W ∧ α ≠ 0),
          ∑ x ∈ Finset.range N,
            (-1 : ℤ) ^ (α ⬝ᵥ fun i : Fin (4 * (Nat.log2 N + 1)) =>
              if g (List.replicate N true, x, i.val) then (1 : ZMod 2) else 0).val : ℤ) : ℝ) <
          c * (2 : ℝ) ^ (2 * (Nat.log2 N + 1)) * log N

def H2 : Prop :=
  ∀ g : List Bool × ℕ × ℕ → Bool, IsPolyTime g →
    IsPolyTime (fun p : List Bool × ℕ =>
      (List.range (4 * (Nat.log2 p.1.length + 1))).map (fun i => g (p.1, p.2, i)))

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R3.H1 := by
  rintro ⟨c, hc, g, hg, hev⟩ h2
  refine ⟨c + 1, by linarith,
    fun p : List Bool × ℕ =>
      (List.range (4 * (Nat.log2 p.1.length + 1))).map (fun i => g (p.1, p.2, i)),
    h2 g hg, ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ log N := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have he3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (le_trans he3.le hN3)
  filter_upwards [hev, hlog] with N hN hlog1
  set d := 2 * (Nat.log2 N + 1) with hd
  set m := 4 * (Nat.log2 N + 1) with hm
  have hm2d : 2 * d = m := by omega
  refine ⟨m, ?_, ?_⟩
  · intro x _
    simp [List.length_map, List.length_range, List.length_replicate, hm]
  · intro U hU
    have hUd : finrank (ZMod 2) U ≤ d := by
      have : (m + 1) / 2 = d := by omega
      rwa [this] at hU
    obtain ⟨W, hWdim, hortho⟩ := exists_ortho_submodule_finrank_eq U hUd (by omega)
    let v : ℕ → Fin m → ZMod 2 := fun x i =>
      if g (List.replicate N true, x, i.val) then (1 : ZMod 2) else 0
    have hget : ∀ x : ℕ, (fun i : Fin m =>
        if ((List.range (4 * (Nat.log2 (List.replicate N true).length + 1))).map
          (fun j => g (List.replicate N true, x, j))).getD i.val false
        then (1 : ZMod 2) else 0) = v x := by
      intro x
      funext i
      simp only [List.length_replicate, v]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (show i.val < 4 * (Nat.log2 N + 1) from i.isLt)]
      simp
    simp_rw [hget]
    have hcnt_le :
        Set.ncard {x : ℕ | x < N ∧ v x ∈ U} ≤
          ((Finset.range N).filter (fun x => ∀ α ∈ W, α ⬝ᵥ v x = 0)).card :=
      ncard_le_filter_card v U W hortho
    have hfour := count_annihilator_eq_fourier (N := N) W v
    rw [hWdim] at hfour
    have hfour_r :
        (2 : ℝ) ^ d * (((Finset.range N).filter (fun x => ∀ α ∈ W, α ⬝ᵥ v x = 0)).card : ℝ) =
          (N : ℝ) +
            ((∑ α ∈ Finset.univ.filter (fun α : Fin m → ZMod 2 => α ∈ W ∧ α ≠ 0),
              ∑ x ∈ Finset.range N, (-1 : ℤ) ^ (α ⬝ᵥ v x).val : ℤ) : ℝ) := by
      exact_mod_cast hfour
    have hbound := hN W hWdim
    have hN_lt_pow : (N : ℝ) < (2 : ℝ) ^ d := by
      exact_mod_cast lt_sq_two_pow_log2_succ N
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hN_lt_dc : (N : ℝ) < (2 : ℝ) ^ d * log N := by
      calc (N : ℝ) < (2 : ℝ) ^ d := hN_lt_pow
        _ = (2 : ℝ) ^ d * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ d * log N := by gcongr
    have hmul_lt :
        (2 : ℝ) ^ d * (Set.ncard {x : ℕ | x < N ∧ v x ∈ U} : ℝ) <
          (2 : ℝ) ^ d * ((c + 1) * log N) := by
      calc (2 : ℝ) ^ d * (Set.ncard {x : ℕ | x < N ∧ v x ∈ U} : ℝ)
          ≤ (2 : ℝ) ^ d * (((Finset.range N).filter (fun x => ∀ α ∈ W, α ⬝ᵥ v x = 0)).card : ℝ) := by
            gcongr
        _ = (N : ℝ) +
              ((∑ α ∈ Finset.univ.filter (fun α : Fin m → ZMod 2 => α ∈ W ∧ α ≠ 0),
                ∑ x ∈ Finset.range N, (-1 : ℤ) ^ (α ⬝ᵥ v x).val : ℤ) : ℝ) := hfour_r
        _ < (2 : ℝ) ^ d * log N + c * (2 : ℝ) ^ d * log N := by linarith
        _ = (2 : ℝ) ^ d * ((c + 1) * log N) := by ring
    exact lt_of_mul_lt_mul_left hmul_lt hpow_pos.le

end OMA.R_Erdos78_erdos_78_R3_H1_R2
