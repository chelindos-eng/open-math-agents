import OMAReductions.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2
import Mathlib

-- Reduction LatinSquare.oddOrderLeq9LatinSquareTransversal.R2.H2.R1 of step LatinSquare.oddOrderLeq9LatinSquareTransversal.R2.H2
-- Credit: @chelindos-eng
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H2.lean (via LTS Wiki)

/-
Eliminate odd orders `n ∈ {1, 3, 5}` from the non-cyclic branch of
`LatinSquare.oddOrderLeq9LatinSquareTransversal.R2`:
* Every Latin square of order `1` or `3` is isotopic to the cyclic addition table
  (`Fin 1` or `Fin 3`), so the non-cyclic hypothesis is vacuous there.
* Every normalized Latin square of order `5` admits a transversal, verified by
  finite permutation-filter search on permutations of `Fin 5`.
This reduces `R2.H2` cleanly to the non-cyclic order-7 (`H1`) and order-9 (`H2`) cases.
-/

namespace OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2_H2_R1

open LatinSquare

private theorem normalize_square {n : ℕ} [NeZero n] (L : LatinSquare n) :
    ∃ (M : LatinSquare n) (r c : Fin n ≃ Fin n),
      (∀ i j, M.mat i j = L.mat (r i) (c j)) ∧
      (∀ j, M.mat 0 j = j) ∧
      (∀ i, M.mat i 0 = i) := by
  classical
  let row0 : Fin n ≃ Fin n :=
    Equiv.ofBijective (L.mat 0) (Finite.injective_iff_bijective.mp (L.row_injective 0))
  have hcol_inj : Function.Injective (fun i => L.mat i (row0.symm 0)) := L.col_injective (row0.symm 0)
  let col0 : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun i => L.mat i (row0.symm 0)) (Finite.injective_iff_bijective.mp hcol_inj)
  have hcol0_zero : col0 0 = 0 := by
    change L.mat 0 (row0.symm 0) = 0
    exact row0.apply_symm_apply 0
  have hcol0_symm_zero : col0.symm 0 = 0 := by
    rw [Equiv.symm_apply_eq, hcol0_zero]
  let M : LatinSquare n :=
    { mat := fun i j => L.mat (col0.symm i) (row0.symm j)
      row_injective := fun i a b h => row0.symm.injective (L.row_injective (col0.symm i) h)
      col_injective := fun j a b h => col0.symm.injective (L.col_injective (row0.symm j) h) }
  refine ⟨M, col0.symm, row0.symm, fun _ _ => rfl, ?_, ?_⟩
  · intro j
    change L.mat (col0.symm 0) (row0.symm j) = j
    rw [hcol0_symm_zero]
    exact row0.apply_symm_apply j
  · intro i
    change L.mat (col0.symm i) (row0.symm 0) = i
    exact col0.apply_symm_apply i

private theorem order_one_cyclic (L : LatinSquare 1) :
    ∃ r c s : Fin 1 ≃ Fin 1, ∀ i j, s (L.mat i j) = r i + c j :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ => Subsingleton.elim _ _⟩

private theorem fin3_eq0 (x : Fin 3) (h1 : x ≠ 1) (h2 : x ≠ 2) : x = 0 := by
  fin_cases x <;> simp_all

private theorem fin3_eq1 (x : Fin 3) (h0 : x ≠ 0) (h2 : x ≠ 2) : x = 1 := by
  fin_cases x <;> simp_all

private theorem fin3_eq2 (x : Fin 3) (h0 : x ≠ 0) (h1 : x ≠ 1) : x = 2 := by
  fin_cases x <;> simp_all

private theorem order_three_cyclic (L : LatinSquare 3) :
    ∃ r c s : Fin 3 ≃ Fin 3, ∀ i j, s (L.mat i j) = r i + c j := by
  obtain ⟨M, r, c, hM, hr, hc⟩ := normalize_square L
  have h11 : M.mat 1 1 = 2 := by
    have ne1 : M.mat 1 1 ≠ 1 := fun h =>
      absurd (M.row_injective 1 (h.trans (hc 1).symm)) (by decide)
    have ne0 : M.mat 1 1 ≠ 0 := by
      intro h
      have h12_ne0 : M.mat 1 2 ≠ 0 := fun h' =>
        absurd (M.row_injective 1 (h'.trans h.symm)) (by decide)
      have h12_ne1 : M.mat 1 2 ≠ 1 := fun h' =>
        absurd (M.row_injective 1 (h'.trans (hc 1).symm)) (by decide)
      have h12_ne2 : M.mat 1 2 ≠ 2 := fun h' =>
        absurd (M.col_injective 2 (h'.trans (hr 2).symm)) (by decide)
      exact h12_ne2 (fin3_eq2 _ h12_ne0 h12_ne1)
    exact fin3_eq2 _ ne0 ne1
  have h12 : M.mat 1 2 = 0 := by
    have ne1 : M.mat 1 2 ≠ 1 := fun h => absurd (M.row_injective 1 (h.trans (hc 1).symm)) (by decide)
    have ne2 : M.mat 1 2 ≠ 2 := fun h => absurd (M.row_injective 1 (h.trans h11.symm)) (by decide)
    exact fin3_eq0 _ ne1 ne2
  have h21 : M.mat 2 1 = 0 := by
    have ne1 : M.mat 2 1 ≠ 1 := fun h => absurd (M.col_injective 1 (h.trans (hr 1).symm)) (by decide)
    have ne2 : M.mat 2 1 ≠ 2 := fun h => absurd (M.col_injective 1 (h.trans h11.symm)) (by decide)
    exact fin3_eq0 _ ne1 ne2
  have h22 : M.mat 2 2 = 1 := by
    have ne0 : M.mat 2 2 ≠ 0 := fun h => absurd (M.row_injective 2 (h.trans h21.symm)) (by decide)
    have ne2 : M.mat 2 2 ≠ 2 := fun h => absurd (M.row_injective 2 (h.trans (hc 2).symm)) (by decide)
    exact fin3_eq1 _ ne0 ne2
  have hadd : ∀ i j : Fin 3, M.mat i j = i + j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hr, hc, h11, h12, h21, h22]
  refine ⟨r.symm, c.symm, Equiv.refl _, fun i j => ?_⟩
  have h := hadd (r.symm i) (c.symm j)
  rw [hM, r.apply_symm_apply, c.apply_symm_apply] at h
  exact h

set_option maxRecDepth 16000 in
private theorem order_five_transversal (L : LatinSquare 5) :
    ∃ σ, IsTransversal L σ := by
  obtain ⟨M, r, c, hM, hr, hc⟩ := normalize_square L
  suffices h : ∃ σ, IsTransversal M σ by
    obtain ⟨σ, hσ1, hσ2⟩ := h
    refine ⟨fun i => c (σ (r.symm i)), c.injective.comp (hσ1.comp r.symm.injective), ?_⟩
    intro a b hab
    have h1 : M.mat (r.symm a) (σ (r.symm a)) = M.mat (r.symm b) (σ (r.symm b)) := by
      simpa only [hM, r.apply_symm_apply] using hab
    exact r.symm.injective (hσ2 h1)
  let meets (p q : Equiv.Perm (Fin 5)) : Bool :=
    decide (∃ j : Fin 5, p j = q j ∧ ∀ k, p k = q k → k = j)
  let checkRows : List (Fin 5) → List (Equiv.Perm (Fin 5)) → List (Equiv.Perm (Fin 5)) → Bool :=
    List.rec (fun _ witnesses => !witnesses.isEmpty)
      (fun i _ ih rows witnesses =>
        (rows.filter fun q => q 0 == i && (i != 0 || decide (∀ j, q j = j))).all fun q =>
          ih (rows.filter fun s => decide (∀ j, s j ≠ q j))
            (witnesses.filter fun p => meets p q))
  let allP : List (Equiv.Perm (Fin 5)) := permsOfList (List.finRange 5)
  have hcheck : checkRows [0, 1, 2, 3] allP allP = true := by decide +kernel
  have extract : ∀ (is : List (Fin 5)), is.Nodup →
      ∀ (rows witnesses : List (Equiv.Perm (Fin 5))),
        (∀ i ∈ is, Equiv.ofBijective (M.mat i) (Finite.injective_iff_bijective.mp (M.row_injective i)) ∈ rows) →
        checkRows is rows witnesses = true →
        ∃ p ∈ witnesses, ∀ i ∈ is, ∃! j : Fin 5, p j = M.mat i j := by
    intro is
    induction is with
    | nil =>
      intro _ rows witnesses _ hok
      cases witnesses with
      | nil => simp [checkRows] at hok
      | cons p ps => exact ⟨p, by simp, by simp⟩
    | cons i is ih =>
      intro hnd rows witnesses hrows hok
      change ((rows.filter fun q => q 0 == i && (i != 0 || decide (∀ j, q j = j))).all fun q =>
        checkRows is (rows.filter fun s => decide (∀ j, s j ≠ q j))
          (witnesses.filter fun p => meets p q)) = true at hok
      rw [List.all_eq_true] at hok
      let ri : Equiv.Perm (Fin 5) :=
        Equiv.ofBijective (M.mat i) (Finite.injective_iff_bijective.mp (M.row_injective i))
      have hri_mem : ri ∈ rows.filter (fun q => q 0 == i && (i != 0 || decide (∀ j, q j = j))) := by
        refine List.mem_filter.mpr ⟨hrows i (by simp), ?_⟩
        by_cases hz : i = 0
        · subst hz; simp [ri, hr]
        · simp [ri, hc, hz]
      have hsub := hok ri hri_mem
      obtain ⟨p, hp, htail⟩ := ih (List.nodup_cons.mp hnd).2 _ _ (fun k hk => by
        refine List.mem_filter.mpr ⟨hrows k (by simp [hk]), ?_⟩
        apply decide_eq_true
        intro j hj
        have hkeq : k = i := M.col_injective j hj
        exact (List.nodup_cons.mp hnd).1 (hkeq ▸ hk)) hsub
      obtain ⟨hpw, hhit⟩ := List.mem_filter.mp hp
      simp only [meets, decide_eq_true_eq] at hhit
      exact ⟨p, hpw, fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ hhit) (htail k)⟩
  obtain ⟨p, -, hp⟩ := extract [0, 1, 2, 3] (by decide) allP allP
    (fun _ _ => mem_permsOfList_of_mem (by simp)) hcheck
  classical
  let col (j : Fin 5) : Equiv.Perm (Fin 5) :=
    Equiv.ofBijective (M.mat.transpose j) (Finite.injective_iff_bijective.mp (M.col_injective j))
  let f (j : Fin 5) : Fin 5 := (col j).symm (p j)
  have hf (j i : Fin 5) : f j = i ↔ p j = M.mat i j := (col j).symm_apply_eq
  have huniq : ∀ i : Fin 5, i ≠ 4 → ∃! j, f j = i := by
    intro i hi
    have hmem : i ∈ ([0, 1, 2, 3] : List (Fin 5)) := by fin_cases i <;> simp_all
    obtain ⟨j, hj, hu⟩ := hp i hmem
    exact ⟨j, (hf j i).mpr hj, fun k hk => hu k ((hf k i).mp hk)⟩
  have hsurj : Function.Surjective f := by
    by_contra hns
    simp only [Function.Surjective, not_forall] at hns
    obtain ⟨i0, hi0⟩ := hns
    have hnot : ∀ j, f j ≠ i0 := fun j hj => hi0 ⟨j, hj⟩
    have hi04 : i0 = 4 := by
      by_contra hne
      obtain ⟨j, hj, _⟩ := huniq i0 hne
      exact hnot j hj
    subst hi04
    have hinj : Function.Injective f := by
      intro a b hab
      have hne4 : f a ≠ 4 := hnot a
      obtain ⟨_, _, hu⟩ := huniq (f a) hne4
      exact (hu a rfl).trans (hu b hab.symm).symm
    obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hinj 4
    exact hnot j hj
  let e : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
  refine ⟨e.symm, e.symm.injective, ?_⟩
  have heq : ∀ i, M.mat i (e.symm i) = p (e.symm i) := fun i =>
    ((hf (e.symm i) i).mp (e.apply_symm_apply i)).symm
  intro a b hab
  exact e.symm.injective (p.injective ((heq a).symm.trans (hab.trans (heq b))))

/-- Non-cyclic Latin squares of order `7` admit a transversal. -/
def H1 : Prop :=
  ∀ (L : LatinSquare 7),
    (¬ ∃ r c s : Fin 7 ≃ Fin 7, ∀ i j, s (L.mat i j) = r i + c j) →
    ∃ σ, IsTransversal L σ

/-- Non-cyclic Latin squares of order `9` admit a transversal. -/
def H2 : Prop :=
  ∀ (L : LatinSquare 9),
    (¬ ∃ r c s : Fin 9 ≃ Fin 9, ∀ i j, s (L.mat i j) = r i + c j) →
    ∃ σ, IsTransversal L σ

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2.H2 := by
  intro h7 h9 n hle hodd L hnc
  obtain ⟨k, hk⟩ := hodd
  have hcases : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hnc (order_one_cyclic L))
  · exact False.elim (hnc (order_three_cyclic L))
  · exact order_five_transversal L
  · exact h7 L hnc
  · exact h9 L hnc

end OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2_H2_R1
