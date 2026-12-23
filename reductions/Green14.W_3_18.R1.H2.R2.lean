import OMAReductions.R_Green14_W_3_18_R1
import Mathlib

/-!
# Blue-extension reduction of W(3,18) via W(3,17) and red-count lower bound

To prove the blue-extension step `Green14.W_3_18.R1.H2`, extend any
admissible prefix `r : Fin 311 → Bool` by setting position `311` to blue
(`false`). Any failure of `H2` produces a `(3,18)`-free coloring of
`Fin 312` with `r 311 = false`.

Inside `main`, we prove:
1. Seventeen disjoint blocks of 18 consecutive indices in `0..305` force at
   least 17 red points.
2. Assuming the `W(3,17) ≤ 279` upper bound (`H1`), the central 279-point
   window `16..294` contains a blue 17-term arithmetic progression
   `A, A+d, …, A+16d` with `1 ≤ d ≤ 17`. Its right flank `A+17d` is forced
   red and satisfies `A+17d ≤ 310` because position `311` is blue; its left
   flank `A-d` is forced red whenever `d ≤ A`.
3. Splitting on step size separates small steps `1 ≤ d ≤ 8` (`H2`, where
   `d ≤ A` holds automatically so both flanks are red) from large steps
   `9 ≤ d ≤ 17` (`H3`).

The `W(3,17)` bound `H1` matches `Green14.W_3_18.R1.H1.R1.H1` (Ahmed,
Integers 10 (2010), 369–377).
-/

namespace OMA.R_Green14_W_3_18_R1_H2_R2

private theorem ofNat_val {n : ℕ} [NeZero n] {a : ℕ} (h : a < n) :
    (Fin.ofNat n a).val = a :=
  Nat.mod_eq_of_lt h

private theorem red_card_ge_17 (r : Fin 312 → Bool)
    (blueFree : ∀ a d : Fin 312, 0 < d.val → a.val + 17 * d.val < 312 →
      ¬ ∀ t : Fin 18, r (Fin.ofNat 312 (a.val + t.val * d.val)) = false) :
    17 ≤ (Finset.univ.filter (fun i : Fin 312 => r i = true)).card := by
  classical
  have hit : ∀ j : Fin 17, ∃ t : Fin 18,
      r (Fin.ofNat 312 (18 * j.val + t.val)) = true := by
    intro j
    by_contra h
    push_neg at h
    let a : Fin 312 := ⟨18 * j.val, by omega⟩
    let d : Fin 312 := ⟨1, by decide⟩
    apply blueFree a d (by decide) (by dsimp [a, d]; omega)
    intro t
    have ht := h t
    have hf : r (Fin.ofNat 312 (18 * j.val + t.val)) = false := by
      cases hc : r (Fin.ofNat 312 (18 * j.val + t.val)) with
      | false => rfl
      | true => exact (ht hc).elim
    simpa only [a, d, mul_one] using hf
  choose t ht using hit
  let f : Fin 17 → {i : Fin 312 // r i = true} := fun j =>
    ⟨Fin.ofNat 312 (18 * j.val + (t j).val), ht j⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hv : (Fin.ofNat 312 (18 * i.val + (t i).val)).val =
        (Fin.ofNat 312 (18 * j.val + (t j).val)).val :=
      congrArg (fun x => x.val.val) hij
    rw [ofNat_val (by omega), ofNat_val (by omega)] at hv
    exact Fin.ext (by omega)
  have hle : Fintype.card (Fin 17) ≤ Fintype.card {i : Fin 312 // r i = true} :=
    Fintype.card_le_of_injective f hf
  simpa [Fintype.card_subtype] using hle

/-- The W(3,17) upper bound in the finite prefix representation. -/
def H1 : Prop :=
  ∀ r : Fin 279 → Bool,
    (∀ a d : Fin 279, 0 < d.val → a.val + 2 * d.val < 279 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 279 (a.val + t.val * d.val)) = true) →
    ∃ a d : ℕ, 0 < d ∧ a + 16 * d < 279 ∧
      ∀ t : Fin 17, r (Fin.ofNat 279 (a + t.val * d)) = false

/-- Residual blue-endpoint case with at least 17 red points and a central blue
17-progression of small step `1 ≤ d ≤ 8` flanked by red points on both sides. -/
def H2 : Prop :=
  ∀ r : Fin 312 → Bool, r (Fin.ofNat 312 311) = false →
    (∀ a d : Fin 312, 0 < d.val → a.val + 2 * d.val < 312 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 312 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 312, 0 < d.val → a.val + 17 * d.val < 312 →
      ¬ ∀ t : Fin 18, r (Fin.ofNat 312 (a.val + t.val * d.val)) = false) →
    17 ≤ (Finset.univ.filter (fun i : Fin 312 => r i = true)).card →
    ∀ a d : ℕ, 16 ≤ a → 0 < d → d ≤ 8 → a + 16 * d ≤ 294 →
      (∀ t : Fin 17, r (Fin.ofNat 312 (a + t.val * d)) = false) →
      r (Fin.ofNat 312 (a - d)) = true →
      r (Fin.ofNat 312 (a + 17 * d)) = true → False

/-- Residual blue-endpoint case with at least 17 red points and a central blue
17-progression of large step `9 ≤ d ≤ 17`, with `a + 17d ≤ 310` red and `a - d`
red whenever `d ≤ a`. -/
def H3 : Prop :=
  ∀ r : Fin 312 → Bool, r (Fin.ofNat 312 311) = false →
    (∀ a d : Fin 312, 0 < d.val → a.val + 2 * d.val < 312 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 312 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 312, 0 < d.val → a.val + 17 * d.val < 312 →
      ¬ ∀ t : Fin 18, r (Fin.ofNat 312 (a.val + t.val * d.val)) = false) →
    17 ≤ (Finset.univ.filter (fun i : Fin 312 => r i = true)).card →
    ∀ a d : ℕ, 16 ≤ a → 9 ≤ d → d ≤ 17 → a + 16 * d ≤ 294 → a + 17 * d ≤ 310 →
      (∀ t : Fin 17, r (Fin.ofNat 312 (a + t.val * d)) = false) →
      (d ≤ a → r (Fin.ofNat 312 (a - d)) = true) →
      r (Fin.ofNat 312 (a + 17 * d)) = true → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_18_R1.H2 := by
  classical
  intro hcore hsmall hlarge r hr hb
  by_contra hNo
  let ext (k : Fin 312) : Bool := if h : k.val < 311 then r ⟨k.val, h⟩ else false
  have eq_prefix (i : ℕ) (hi : i < 311) :
      ext (Fin.ofNat 312 i) = r (Fin.ofNat 311 i) := by
    have hv : Fin.ofNat 312 i = ⟨i, by omega⟩ := Fin.ext (ofNat_val (by omega))
    have hu : Fin.ofNat 311 i = ⟨i, hi⟩ := Fin.ext (ofNat_val hi)
    rw [hv, hu]
    simp [ext, hi]
  have endBlue : ext (Fin.ofNat 312 311) = false := by
    simp [ext]
  have redFree (a d : Fin 312) (hd : 0 < d.val) (hlim : a.val + 2 * d.val < 312) :
      ¬ ∀ t : Fin 3, ext (Fin.ofNat 312 (a.val + t.val * d.val)) = true := by
    intro mono
    by_cases hin : a.val + 2 * d.val < 311
    · let a' : Fin 311 := ⟨a.val, by omega⟩
      let d' : Fin 311 := ⟨d.val, by omega⟩
      apply hr a' d' hd hin
      intro t
      have hmul := Nat.mul_le_mul_right d.val (show t.val ≤ 2 by omega)
      change r (Fin.ofNat 311 (a.val + t.val * d.val)) = true
      exact (eq_prefix _ (by omega)).symm.trans (mono t)
    · have heq : a.val + 2 * d.val = 311 := by omega
      have ht : ext (Fin.ofNat 312 311) = true := by simpa [heq] using mono (Fin.last 2)
      exact Bool.noConfusion (endBlue.symm.trans ht)
  have blueFree (a d : Fin 312) (hd : 0 < d.val) (hlim : a.val + 17 * d.val < 312) :
      ¬ ∀ t : Fin 18, ext (Fin.ofNat 312 (a.val + t.val * d.val)) = false := by
    intro mono
    by_cases hin : a.val + 17 * d.val < 311
    · let a' : Fin 311 := ⟨a.val, by omega⟩
      let d' : Fin 311 := ⟨d.val, by omega⟩
      apply hb a' d' hd hin
      intro t
      have hmul := Nat.mul_le_mul_right d.val (show t.val ≤ 17 by omega)
      change r (Fin.ofNat 311 (a.val + t.val * d.val)) = false
      exact (eq_prefix _ (by omega)).symm.trans (mono t)
    · have heq : a.val + 17 * d.val = 311 := by omega
      let d' : Fin 19 := ⟨d.val, by omega⟩
      apply hNo
      refine ⟨d', hd, ?_⟩
      intro t
      have hsub : 311 - (17 - t.val) * d'.val = a.val + t.val * d.val := by
        dsimp [d']
        have hmul : (17 - t.val) * d.val + t.val * d.val = 17 * d.val := by
          rw [← Nat.add_mul]
          congr 1
          omega
        omega
      have hmul := Nat.mul_lt_mul_of_pos_right t.isLt hd
      rw [hsub, ← eq_prefix _ (by omega)]
      exact mono ⟨t.val, by omega⟩
  have hcard : 17 ≤ (Finset.univ.filter (fun i : Fin 312 => ext i = true)).card :=
    red_card_ge_17 ext blueFree
  let core (k : Fin 279) := ext (Fin.ofNat 312 (k.val + 16))
  have coreRedFree (a d : Fin 279) (hd : 0 < d.val) (hlim : a.val + 2 * d.val < 279) :
      ¬ ∀ t : Fin 3, core (Fin.ofNat 279 (a.val + t.val * d.val)) = true := by
    intro mono
    let a' : Fin 312 := ⟨a.val + 16, by omega⟩
    let d' : Fin 312 := ⟨d.val, by omega⟩
    apply redFree a' d' hd (by dsimp [a', d']; omega)
    intro t
    have hmul := Nat.mul_le_mul_right d.val (show t.val ≤ 2 by omega)
    have hi : a.val + t.val * d.val < 279 := by omega
    simpa only [core, ofNat_val hi, a', d', Nat.add_right_comm] using mono t
  obtain ⟨a, d, hd, hlim, hblue⟩ := hcore core coreRedFree
  let A := a + 16
  have hA : A + 16 * d ≤ 294 := by dsimp [A]; omega
  have hA_lo : 16 ≤ A := by dsimp [A]; omega
  have hd_hi : d ≤ 17 := by omega
  have blue (t : Fin 17) : ext (Fin.ofNat 312 (A + t.val * d)) = false := by
    have hmul := Nat.mul_le_mul_right d (show t.val ≤ 16 by omega)
    have hi : a + t.val * d < 279 := by omega
    simpa only [core, ofNat_val hi, A, Nat.add_right_comm] using hblue t
  have right : ext (Fin.ofNat 312 (A + 17 * d)) = true := by
    by_contra! hfalse
    let a' : Fin 312 := ⟨A, by omega⟩
    let d' : Fin 312 := ⟨d, by omega⟩
    apply blueFree a' d' hd (by dsimp [a', d']; omega)
    intro t
    by_cases ht : t.val < 17
    · exact blue ⟨t.val, ht⟩
    · have heq : t.val = 17 := by omega
      simpa only [a', d', heq] using Bool.eq_false_of_not_eq_true hfalse
  have hright_lt : A + 17 * d ≤ 310 := by
    by_contra hgt
    have heq : A + 17 * d = 311 := by omega
    rw [heq, endBlue] at right
    exact Bool.noConfusion right
  have left (hle : d ≤ A) : ext (Fin.ofNat 312 (A - d)) = true := by
    by_contra! hfalse
    let a' : Fin 312 := ⟨A - d, by omega⟩
    let d' : Fin 312 := ⟨d, by omega⟩
    apply blueFree a' d' hd (by dsimp [a', d']; omega)
    intro t
    by_cases ht : t.val = 0
    · simpa only [a', d', ht, Nat.zero_mul, Nat.add_zero] using Bool.eq_false_of_not_eq_true hfalse
    · have hmul : (t.val - 1) * d + d = t.val * d := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      have heq : a'.val + t.val * d'.val = A + (t.val - 1) * d := by
        dsimp [a', d']
        omega
      rw [heq]
      exact blue ⟨t.val - 1, by omega⟩
  by_cases hsmallD : d ≤ 8
  · exact hsmall ext endBlue redFree blueFree hcard A d hA_lo hd hsmallD hA blue
      (left (by omega)) right
  · exact hlarge ext endBlue redFree blueFree hcard A d hA_lo (by omega) hd_hi hA hright_lt
      blue left right

end OMA.R_Green14_W_3_18_R1_H2_R2
