import OMAReductions.R_opg_diagonal_ramsey_numbers_R2

-- Reduction opg-diagonal-ramsey-numbers.R2.H2.R2 of step opg-diagonal-ramsey-numbers.R2.H2
-- Credit: @chelindos-eng

/-!
# Square-grid tripling and local quadratic-gap reduction

To prove the pointwise tripling bound
  log R(3n, 3n) ≤ 3 log R(n, n) + C sqrt(n)  (eventually),
it suffices to establish two independent, Real.sqrt-free estimates on the
sparse sequence of perfect squares m²:

* H1: the tripling inequality along squares only,
    log R(3 m², 3 m²) ≤ 3 log R(m², m²) + C₁ m  (eventually).
* H2: a local increment bound across consecutive square gaps [m², (m+1)²],
    log R((m+1)², (m+1)²) ≤ log R(m², m²) + C₂ m  (eventually).
  (Notice H2 involves no factor of 3 and is strictly weaker than a bounded
  consecutive ratio R(k+1, k+1) ≤ K R(k, k).)

Given 
, let m = ⌊√n⌋ and  = ⌊√(3 m²)⌋. Then m² ≤ n,
² ≤ 3 m² ≤ 3 n < 3 (m+1)² ≤ (r+3)², and  ≤ 2 m. Applying H2 three
times across [r², (r+3)²], combining with H1 at m, and using monotonicity
and positivity of diagonalRamsey yields the target bound with constant
C₁ + 9 C₂.
-/

namespace OMA.R_opg_diagonal_ramsey_numbers_R2_H2_R2

open Filter OMA.S_opg_diagonal_ramsey_numbers

-- Source: proofs/opg-diagonal-ramsey-numbers.R3.H2.lean
private lemma top_isContained_of_clique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (f : Fin k → V) (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    (⊤ : SimpleGraph (Fin k)).IsContained G := by
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact G.loopless.irrefl (f i) (hij ▸ hf i j hne)
  exact ⟨⟨⟨f, fun {i j} hij => hf i j hij⟩, hinj⟩⟩

-- Source: proofs/opg-diagonal-ramsey-numbers.R3.H2.lean
private lemma compl_comap_of_injective {V W : Type*} {G : SimpleGraph W} {g : V → W}
    (hg : Function.Injective g) : (G.comap g)ᶜ = Gᶜ.comap g := by
  ext x y
  simp [SimpleGraph.compl_adj, hg.ne_iff]

-- Source: proofs/opg-diagonal-ramsey-numbers.R3.H2.lean
private lemma clique_lift_comap {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    {g : Fin m → V}
    (h : (⊤ : SimpleGraph (Fin k)).IsContained (G.comap g)) :
    (⊤ : SimpleGraph (Fin k)).IsContained G := by
  obtain ⟨f⟩ := h
  exact top_isContained_of_clique (fun i => g (f i)) (fun i j hij => f.toHom.map_rel hij)

-- Source: proofs/opg-diagonal-ramsey-numbers.R3.H2.lean
private lemma clique_extend_comap {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    {v₀ : V} {g : Fin m → V} (hg : ∀ i, G.Adj v₀ (g i))
    (h : (⊤ : SimpleGraph (Fin k)).IsContained (G.comap g)) :
    (⊤ : SimpleGraph (Fin (k + 1))).IsContained G := by
  obtain ⟨f⟩ := h
  refine top_isContained_of_clique (Fin.cases v₀ (fun i => g (f i))) (fun i j => ?_)
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro hne; exact absurd rfl hne
  · intro _; exact hg (f j)
  · intro _; exact (hg (f i)).symm
  · intro hne
    exact f.toHom.map_rel (show (⊤ : SimpleGraph (Fin k)).Adj i j from fun hij =>
      hne (congrArg Fin.succ hij))

-- Source: proofs/opg-diagonal-ramsey-numbers.R3.H2.lean
private theorem ramsey_asym : ∀ s a b : ℕ, a + b = s →
    ∀ {N : ℕ}, (a + b).choose a ≤ N → ∀ C : SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin (a + 1))).IsContained C ∨
    (⊤ : SimpleGraph (Fin (b + 1))).IsContained Cᶜ := by
  intro s
  induction s with
  | zero =>
    intro a b hab N hN C
    have ha : a = 0 := by omega
    subst ha
    have hpos : 0 < N := by
      have : 1 ≤ N := by simpa using hN
      omega
    exact Or.inl (top_isContained_of_clique (fun _ => ⟨0, hpos⟩)
      (fun i j hij => absurd (Fin.ext (by omega)) hij))
  | succ s ih =>
    intro a b hab N hN C
    cases a with
    | zero =>
      have hpos : 0 < N := by
        have : 1 ≤ N := by simpa using hN
        omega
      exact Or.inl (top_isContained_of_clique (fun _ => ⟨0, hpos⟩)
        (fun i j hij => absurd (Fin.ext (by omega)) hij))
    | succ a' =>
      cases b with
      | zero =>
        have hpos : 0 < N := by
          have : 1 ≤ N := by simpa using hN
          omega
        exact Or.inr (top_isContained_of_clique (fun _ => ⟨0, hpos⟩)
          (fun i j hij => absurd (Fin.ext (by omega)) hij))
      | succ b' =>
        classical
        have hsum : (a' + 1 + (b' + 1)).choose (a' + 1) =
            (a' + (b' + 1)).choose a' + ((a' + 1) + b').choose (a' + 1) := by
          have h1 : a' + 1 + (b' + 1) = s + 1 := by omega
          have h2 : a' + (b' + 1) = s := by omega
          have h3 : (a' + 1) + b' = s := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        have hpos1 : 1 ≤ (a' + (b' + 1)).choose a' := Nat.choose_pos (by omega)
        have hpos2 : 1 ≤ ((a' + 1) + b').choose (a' + 1) := Nat.choose_pos (by omega)
        have hN2 : 2 ≤ N := by omega
        let v₀ : Fin N := ⟨0, by omega⟩
        let S : Finset (Fin N) := Finset.univ.erase v₀
        let S₁ : Finset (Fin N) := S.filter (fun v => C.Adj v₀ v)
        let S₂ : Finset (Fin N) := S.filter (fun v => ¬ C.Adj v₀ v)
        have hScard : S.card = N - 1 := by simp [S]
        have hpart : S₁.card + S₂.card = N - 1 := by
          rw [← hScard]
          exact Finset.card_filter_add_card_filter_not (s := S) (p := fun v => C.Adj v₀ v)
        by_cases h1 : (a' + (b' + 1)).choose a' ≤ S₁.card
        · let g : Fin S₁.card → Fin N := fun i => (S₁.equivFin.symm i).1
          have hg_inj : Function.Injective g :=
            Subtype.val_injective.comp S₁.equivFin.symm.injective
          have hg_adj : ∀ i, C.Adj v₀ (g i) := fun i =>
            (Finset.mem_filter.mp (S₁.equivFin.symm i).2).2
          rcases ih a' (b' + 1) (by omega) h1 (C.comap g) with hL | hR
          · exact Or.inl (clique_extend_comap hg_adj hL)
          · rw [compl_comap_of_injective hg_inj] at hR
            exact Or.inr (clique_lift_comap hR)
        · have h2 : ((a' + 1) + b').choose (a' + 1) ≤ S₂.card := by omega
          let g : Fin S₂.card → Fin N := fun i => (S₂.equivFin.symm i).1
          have hg_inj : Function.Injective g :=
            Subtype.val_injective.comp S₂.equivFin.symm.injective
          have hg_cadj : ∀ i, Cᶜ.Adj v₀ (g i) := fun i => by
            have hmem := Finset.mem_filter.mp (S₂.equivFin.symm i).2
            have hne : g i ≠ v₀ := (Finset.mem_erase.mp hmem.1).1
            exact ⟨hne.symm, hmem.2⟩
          rcases ih (a' + 1) b' (by omega) h2 (C.comap g) with hL | hR
          · exact Or.inl (clique_lift_comap hL)
          · rw [compl_comap_of_injective hg_inj] at hR
            exact Or.inr (clique_extend_comap hg_cadj hR)

private lemma ramsey_nonempty (k : ℕ) :
    {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin k)).IsContained C ∨
      (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ}.Nonempty := by
  cases k with
  | zero =>
    exact ⟨0, fun C => Or.inl (top_isContained_of_clique Fin.elim0 (fun i => Fin.elim0 i))⟩
  | succ k =>
    exact ⟨(k + k).choose k, fun C => ramsey_asym (k + k) k k rfl le_rfl C⟩

private lemma ramsey_pos {k : ℕ} (hk : 0 < k) : 0 < diagonalRamsey k := by
  by_contra h
  have hz : diagonalRamsey k = 0 := Nat.eq_zero_of_not_pos h
  have hm := Nat.sInf_mem (ramsey_nonempty k)
  rw [show sInf _ = diagonalRamsey k from rfl, hz] at hm
  rcases hm (⊥ : SimpleGraph (Fin 0)) with hc | hc <;>
    obtain ⟨f⟩ := hc <;> exact Fin.elim0 (f ⟨0, hk⟩)

private lemma ramsey_mono {a b : ℕ} (hab : a ≤ b) :
    diagonalRamsey a ≤ diagonalRamsey b := by
  have hcopy : (⊤ : SimpleGraph (Fin a)).IsContained (⊤ : SimpleGraph (Fin b)) :=
    (SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hab)).isContained
  have hsub :
      {N : ℕ | ∀ C : SimpleGraph (Fin N),
        (⊤ : SimpleGraph (Fin b)).IsContained C ∨
        (⊤ : SimpleGraph (Fin b)).IsContained Cᶜ} ⊆
      {N : ℕ | ∀ C : SimpleGraph (Fin N),
        (⊤ : SimpleGraph (Fin a)).IsContained C ∨
        (⊤ : SimpleGraph (Fin a)).IsContained Cᶜ} :=
    fun _ h C => (h C).imp hcopy.trans hcopy.trans
  exact Nat.sInf_le (hsub (Nat.sInf_mem (ramsey_nonempty b)))

private lemma log_ramsey_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (diagonalRamsey a : ℝ) ≤ Real.log (diagonalRamsey b : ℝ) :=
  Real.log_le_log (by exact_mod_cast ramsey_pos ha) (by exact_mod_cast ramsey_mono hab)

def H1 : Prop :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ᶠ m : ℕ in atTop,
    Real.log (diagonalRamsey (3 * m ^ 2) : ℝ) ≤
      3 * Real.log (diagonalRamsey (m ^ 2) : ℝ) + C₁ * m

def H2 : Prop :=
  ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ m : ℕ in atTop,
    Real.log (diagonalRamsey ((m + 1) ^ 2) : ℝ) ≤
      Real.log (diagonalRamsey (m ^ 2) : ℝ) + C₂ * m

theorem main : H1 → H2 → OMA.R_opg_diagonal_ramsey_numbers_R2.H2 := by
  rintro ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp h1
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp h2
  let M : ℕ := max 1 (max M₁ M₂)
  refine ⟨C₁ + 9 * C₂, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (M ^ 2)] with n hn
  let m : ℕ := Nat.sqrt n
  have hm_ge_M : M ≤ m := by
    have hsq : M ^ 2 ≤ m ^ 2 ∨ m < M := by
      by_cases h : M ≤ m
      · exact Or.inl (Nat.pow_le_pow_left h 2)
      · exact Or.inr (Nat.lt_of_not_ge h)
    rcases hsq with _ | hlt
    · exact Nat.le_of_not_lt (fun h => by
        have := Nat.lt_succ_sqrt n
        have : (m + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h 2
        nlinarith)
    · have := Nat.lt_succ_sqrt n
      have : (m + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hlt 2
      nlinarith
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm_ge_M
  have hm_M1 : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge_M
  have hm_M2 : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge_M
  have hm_sq_le : m ^ 2 ≤ n := by
    simpa only [sq] using Nat.sqrt_le n
  have hn_lt_succ : n < (m + 1) ^ 2 := by
    simpa only [sq] using Nat.lt_succ_sqrt n
  let r : ℕ := Nat.sqrt (3 * m ^ 2)
  have hr_sq_le : r ^ 2 ≤ 3 * m ^ 2 := by
    rw [sq]; exact Nat.sqrt_le (3 * m ^ 2)
  have h3m_lt : 3 * m ^ 2 < (r + 1) ^ 2 := by
    rw [sq (r + 1)]; exact Nat.lt_succ_sqrt (3 * m ^ 2)
  have hm_le_r : m ≤ r := by
    by_contra hlt
    have : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hr_le_2m : r ≤ 2 * m := by nlinarith
  have h3n_le : 3 * n ≤ (r + 3) ^ 2 := by nlinarith
  have hr_M2 : M₂ ≤ r := le_trans hm_M2 hm_le_r
  have step0 := hM₂ r hr_M2
  have step1 := hM₂ (r + 1) (by omega)
  have step2 := hM₂ (r + 2) (by omega)
  have hgap :
      Real.log (diagonalRamsey ((r + 3) ^ 2) : ℝ) ≤
        Real.log (diagonalRamsey (r ^ 2) : ℝ) + 9 * C₂ * (m : ℝ) := by
    have hsum : (r : ℝ) + ((r + 1 : ℕ) : ℝ) + ((r + 2 : ℕ) : ℝ) ≤ 9 * (m : ℝ) := by
      have : r + (r + 1) + (r + 2) ≤ 9 * m := by omega
      exact_mod_cast this
    have hmul : C₂ * ((r : ℝ) + ((r + 1 : ℕ) : ℝ) + ((r + 2 : ℕ) : ℝ)) ≤ 9 * C₂ * (m : ℝ) := by
      nlinarith
    linarith
  have hmono_hi :
      Real.log (diagonalRamsey (3 * n) : ℝ) ≤
        Real.log (diagonalRamsey ((r + 3) ^ 2) : ℝ) :=
    log_ramsey_mono (by nlinarith) h3n_le
  have hmono_mid :
      Real.log (diagonalRamsey (r ^ 2) : ℝ) ≤
        Real.log (diagonalRamsey (3 * m ^ 2) : ℝ) :=
    log_ramsey_mono (by nlinarith) hr_sq_le
  have hmono_lo :
      Real.log (diagonalRamsey (m ^ 2) : ℝ) ≤
        Real.log (diagonalRamsey n : ℝ) :=
    log_ramsey_mono (by nlinarith) hm_sq_le
  have htri :
      Real.log (diagonalRamsey (3 * m ^ 2) : ℝ) ≤
        3 * Real.log (diagonalRamsey (m ^ 2) : ℝ) + C₁ * (m : ℝ) :=
    hM₁ m hm_M1
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsq : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm_sq_le
    exact (Real.le_sqrt (Nat.cast_nonneg m) (Nat.cast_nonneg n)).mpr hsq
  have hconst : (C₁ + 9 * C₂) * (m : ℝ) ≤ (C₁ + 9 * C₂) * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_left hm_le_sqrt (by positivity)
  linarith

end OMA.R_opg_diagonal_ramsey_numbers_R2_H2_R2
