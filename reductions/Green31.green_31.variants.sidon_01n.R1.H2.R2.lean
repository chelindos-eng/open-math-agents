import OMAReductions.R_Green31_green_31_variants_sidon_01n_R1

-- Reduction Green31.green_31.variants.sidon_01n.R1.H2.R2 of step Green31.green_31.variants.sidon_01n.R1.H2
-- Credit: @chelindos-eng

/-!
# Probabilistic alteration reduction for binary Sidon sets in `{0, 1}^n`

Every nontrivial coordinatewise `ℕ`-sum collision `a + b = c + d` in `{0, 1}^n` consists of
four pairwise distinct vectors, because `a = b` forces `2 a_i = c_i + d_i` and hence `a = c = d`
in every bit. Thus the nontrivial collisions of a set `S ⊆ {0, 1}^n` form a 4-uniform hypergraph
on `S`, and an independent set in that hypergraph is a binary Sidon subset of `S`.

By random subsampling at rational density `p / q ∈ (0, 1]` and deleting one vertex from each
surviving 4-edge (`H1`), any almost-binary-Sidon family `S_n` whose 4-uniform collision
hypergraph admits a net surplus of size at least `2^{0.51 n}` (`H2`) yields true binary Sidon
sets of size at least `2^{0.51 n}`.
-/

namespace OMA.R_Green31_green_31_variants_sidon_01n_R1_H2_R2

open Finset Filter

private theorem val_eq_of_two_mul_eq_add {a c d : ZMod 2}
    (h : a.val + a.val = c.val + d.val) : a = c ∧ a = d := by
  have ha : a.val < 2 := a.val_lt
  have hc : c.val < 2 := c.val_lt
  have hd : d.val < 2 := d.val_lt
  exact ⟨ZMod.val_injective 2 (by omega), ZMod.val_injective 2 (by omega)⟩

private theorem distinct_of_collision {n : ℕ} {a b c d : 𝔽₂ n}
    (h : ∀ i, (a i).val + (b i).val = (c i).val + (d i).val)
    (bad : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hac : a ≠ c := by
    intro hac; subst hac
    have hbd : b = d := funext fun i =>
      ZMod.val_injective 2 (by have hi := h i; omega)
    exact bad (Or.inl ⟨rfl, hbd⟩)
  have had : a ≠ d := by
    intro had; subst had
    have hbc : b = c := funext fun i =>
      ZMod.val_injective 2 (by have hi := h i; omega)
    exact bad (Or.inr ⟨rfl, hbc⟩)
  have hbc : b ≠ c := by
    intro hbc; subst hbc
    have had' : a = d := funext fun i =>
      ZMod.val_injective 2 (by have hi := h i; omega)
    exact bad (Or.inr ⟨had', rfl⟩)
  have hbd : b ≠ d := by
    intro hbd; subst hbd
    have hac' : a = c := funext fun i =>
      ZMod.val_injective 2 (by have hi := h i; omega)
    exact bad (Or.inl ⟨hac', rfl⟩)
  have hab : a ≠ b := by
    intro hab; subst hab
    have hpair : ∀ i, a i = c i ∧ a i = d i := fun i =>
      val_eq_of_two_mul_eq_add (h i)
    exact hac (funext fun i => (hpair i).1)
  have hcd : c ≠ d := by
    intro hcd; subst hcd
    have hpair : ∀ i, c i = a i ∧ c i = b i := fun i =>
      val_eq_of_two_mul_eq_add (h i).symm
    exact hac (funext fun i => (hpair i).1.symm)
  exact ⟨hab, hac, had, hbc, hbd, hcd⟩

private theorem card_four_of_collision {n : ℕ} {a b c d : 𝔽₂ n}
    (h : ∀ i, (a i).val + (b i).val = (c i).val + (d i).val)
    (bad : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    ({a, b, c, d} : Finset (𝔽₂ n)).card = 4 := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := distinct_of_collision h bad
  simp [card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]

private theorem isBinarySidon_of_avoid {n : ℕ} {S T : Finset (𝔽₂ n)}
    {E : Finset (Finset (𝔽₂ n))} (hTS : T ⊆ S)
    (hcov : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      (∀ i, (a i).val + (b i).val = (c i).val + (d i).val) →
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      ({a, b, c, d} : Finset (𝔽₂ n)) ∈ E)
    (havoid : ∀ e ∈ E, ¬ (e ⊆ T)) :
    Green31.IsBinarySidon (T : Set (𝔽₂ n)) := by
  intro a b c d ha hb hc hd hsum
  by_contra bad
  have hmem : ({a, b, c, d} : Finset (𝔽₂ n)) ∈ E :=
    hcov a (hTS ha) b (hTS hb) c (hTS hc) d (hTS hd) (fun i => congrFun hsum i) bad
  have hsub : ({a, b, c, d} : Finset (𝔽₂ n)) ⊆ T := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  exact havoid _ hmem hsub

/-- Probabilistic alteration (deletion) bound for 4-uniform hypergraphs: sampling vertices
independently at rational probability `p / q ∈ (0, 1]` and removing one vertex per surviving
4-edge yields an independent set `T ⊆ S` with `p q^3 |S| ≤ p^4 |E| + q^4 |T|`. -/
def H1 : Prop :=
  ∀ {α : Type} [DecidableEq α] (S : Finset α) (E : Finset (Finset α)) (p q : ℕ),
    0 < p → p ≤ q →
    (∀ e ∈ E, e ⊆ S ∧ e.card = 4) →
    ∃ T ⊆ S, (∀ e ∈ E, ¬ (e ⊆ T)) ∧
      p * q ^ 3 * S.card ≤ p ^ 4 * E.card + q ^ 4 * T.card

/-- Almost-binary-Sidon construction: there exist sets `S_n ⊆ {0, 1}^n` and rational sampling
parameters `0 < p_n ≤ q_n` whose 4-uniform collision hypergraphs leave a net alteration
surplus of at least `2^{0.51 n}` eventually. -/
def H2 : Prop :=
  ∃ (S : (n : ℕ) → Finset (𝔽₂ n)) (p q : ℕ → ℕ),
    (∀ n, 0 < p n ∧ p n ≤ q n) ∧
    ∀ᶠ n in atTop,
      ∃ (E : Finset (Finset (𝔽₂ n))) (m : ℕ),
        (∀ a ∈ S n, ∀ b ∈ S n, ∀ c ∈ S n, ∀ d ∈ S n,
          (∀ i, (a i).val + (b i).val = (c i).val + (d i).val) →
          ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
          ({a, b, c, d} : Finset (𝔽₂ n)) ∈ E) ∧
        p n ^ 4 * E.card + m ≤ p n * q n ^ 3 * (S n).card ∧
        q n ^ 400 * 2 ^ (51 * n) ≤ m ^ 100

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_sidon_01n_R1.H2 := by
  classical
  intro alter ⟨S, p, q, hpq, hevt⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevt
  have hfam : ∀ n : ℕ, ∃ T : Finset (𝔽₂ n),
      Green31.IsBinarySidon (T : Set (𝔽₂ n)) ∧ (N ≤ n → 2 ^ (51 * n) ≤ T.card ^ 100) := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨E, m, hcov, hsurp, hbound⟩ := hN n hn
      obtain ⟨hp, hle⟩ := hpq n
      let E' : Finset (Finset (𝔽₂ n)) := E.filter fun e => e ⊆ S n ∧ e.card = 4
      have hE' : ∀ e ∈ E', e ⊆ S n ∧ e.card = 4 := fun _ he => (mem_filter.mp he).2
      have hE'card : E'.card ≤ E.card := card_filter_le _ _
      have hcov' : ∀ a ∈ S n, ∀ b ∈ S n, ∀ c ∈ S n, ∀ d ∈ S n,
          (∀ i, (a i).val + (b i).val = (c i).val + (d i).val) →
          ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
          ({a, b, c, d} : Finset (𝔽₂ n)) ∈ E' := by
        intro a ha b hb c hc d hd hsum bad
        refine mem_filter.mpr ⟨hcov a ha b hb c hc d hd hsum bad, ?_, card_four_of_collision hsum bad⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨T, hTS, havoid, hcard⟩ := alter (S n) E' (p n) (q n) hp hle hE'
      refine ⟨T, isBinarySidon_of_avoid hTS hcov' havoid, fun _ => ?_⟩
      have hm : m ≤ q n ^ 4 * T.card := by
        have hmul : p n ^ 4 * E'.card ≤ p n ^ 4 * E.card := Nat.mul_le_mul_left _ hE'card
        omega
      have hpow : q n ^ 400 * 2 ^ (51 * n) ≤ q n ^ 400 * T.card ^ 100 := by
        calc q n ^ 400 * 2 ^ (51 * n)
            ≤ m ^ 100 := hbound
          _ ≤ (q n ^ 4 * T.card) ^ 100 := Nat.pow_le_pow_left hm 100
          _ = q n ^ 400 * T.card ^ 100 := by rw [mul_pow, ← pow_mul]
      exact Nat.le_of_mul_le_mul_left hpow (pow_pos (lt_of_lt_of_le hp hle) 400)
    · refine ⟨∅, ?_, fun h => (hn h).elim⟩
      simp [Green31.IsBinarySidon]
  choose T hT hTcard using hfam
  exact ⟨T, hT, eventually_atTop.mpr ⟨N, hTcard⟩⟩

end OMA.R_Green31_green_31_variants_sidon_01n_R1_H2_R2
