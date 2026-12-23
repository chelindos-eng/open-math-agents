import OMAReductions.R_arxiv_2610_22875_R1_H2_R1

-- Reduction arxiv-2610.22875.R1.H2.R1.H1.R1 of step arxiv-2610.22875.R1.H2.R1.H1
-- Credit: @chelindos-eng
--
-- Proves unconditionally:
--   1. four_upper: zarankiewicz m 4 <= m + 6 for all m.
--   2. four_eq: zarankiewicz m 4 = m + 6 for all m >= 6 (via the 6 two-element
--      subsets of Fin 4 plus weight-1 rows).
--   3. six_four_witness: an explicit admissible configuration on 6 x 4 with
--      zarankiewicz 6 4 = 12 singles, 4 disjoint doubles, and 4 <= 5 holes,
--      certified rigid by explicit propagation from the 4 holes.
-- Remaining hypotheses:
--   H1: the four-column case n = 4 with m >= 7 (given zarankiewicz m 4 = m + 6).
--   H2: the general case 5 <= n <= m.

namespace OMA.R_arxiv_2610_22875_R1_H2_R1_H1_R1

open Finset OMA.S_arxiv_2610_22875 OMA.R_arxiv_2610_22875_R1_H2_R1

private lemma four_row_weight_bound {w : ℕ} (hw : w ≤ 4) :
    w ≤ 1 + w * (w - 1) / 2 := by
  interval_cases w <;> decide

private lemma four_upper (m : ℕ) : zarankiewicz m 4 ≤ m + 6 := by
  unfold zarankiewicz
  apply csSup_le
  · exact ⟨0, ∅, by simp [NoFourCycle], rfl⟩
  rintro r ⟨E, hE, rfl⟩
  let S (i : Fin m) := univ.filter fun j : Fin 4 => (i, j) ∈ E
  have hcard : E.card = ∑ i : Fin m, (S i).card := by
    have heq : E = univ.biUnion fun i : Fin m => ({i} : Finset (Fin m)) ×ˢ S i := by
      ext ⟨i, j⟩
      simp [S]
    conv_lhs => rw [heq]
    rw [card_biUnion]
    · simp
    · intro i _ j _ hij
      refine disjoint_left.mpr ?_
      rintro ⟨p, q⟩ h1 h2
      have hi : p = i := by simpa using (mem_product.mp h1).1
      have hj : p = j := by simpa using (mem_product.mp h2).1
      exact hij (hi.symm.trans hj)
  have hpairs : ∑ i : Fin m, (S i).card.choose 2 ≤ (univ : Finset (Fin 4)).card.choose 2 := by
    let P (i : Fin m) := (S i).powersetCard 2
    have hdisj : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint P := by
      intro i _ k _ hik
      refine disjoint_left.mpr ?_
      intro s hs1 hs2
      obtain ⟨hsub1, hcs1⟩ := mem_powersetCard.mp hs1
      obtain ⟨hsub2, _⟩ := mem_powersetCard.mp hs2
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcs1
      have ha1 : (i, a) ∈ E := by simpa [S] using hsub1 (by simp)
      have hb1 : (i, b) ∈ E := by simpa [S] using hsub1 (by simp)
      have ha2 : (k, a) ∈ E := by simpa [S] using hsub2 (by simp)
      have hb2 : (k, b) ∈ E := by simpa [S] using hsub2 (by simp)
      exact hE i k a b hik hab ⟨ha1, hb1, ha2, hb2⟩
    have hsub : (univ.biUnion P) ⊆ (univ : Finset (Fin 4)).powersetCard 2 := by
      intro s hs
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hs
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hi).2⟩
    calc ∑ i : Fin m, (S i).card.choose 2
        = ∑ i : Fin m, (P i).card := by simp [P]
      _ = (univ.biUnion P).card := (card_biUnion hdisj).symm
      _ ≤ ((univ : Finset (Fin 4)).powersetCard 2).card := card_le_card hsub
      _ = (univ : Finset (Fin 4)).card.choose 2 := card_powersetCard 2 univ
  have hchoose_univ : (univ : Finset (Fin 4)).card.choose 2 = 6 := by decide
  rw [hchoose_univ] at hpairs
  have hsum_le : ∑ i : Fin m, (S i).card ≤ ∑ i : Fin m, (1 + (S i).card.choose 2) := by
    apply sum_le_sum
    intro i _
    have hle : (S i).card ≤ 4 := by simpa using card_le_univ (S i)
    rw [Nat.choose_two_right]
    exact four_row_weight_bound hle
  rw [sum_add_distrib] at hsum_le
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_le
  omega

private lemma four_lower {m : ℕ} (hm : 6 ≤ m) : m + 6 ≤ zarankiewicz m 4 := by
  let E : Finset (Cell m 4) :=
    univ.filter fun c =>
      (c.1.val = 0 ∧ (c.2 = 0 ∨ c.2 = 1)) ∨
      (c.1.val = 1 ∧ (c.2 = 0 ∨ c.2 = 2)) ∨
      (c.1.val = 2 ∧ (c.2 = 0 ∨ c.2 = 3)) ∨
      (c.1.val = 3 ∧ (c.2 = 1 ∨ c.2 = 2)) ∨
      (c.1.val = 4 ∧ (c.2 = 1 ∨ c.2 = 3)) ∨
      (c.1.val = 5 ∧ (c.2 = 2 ∨ c.2 = 3)) ∨
      (6 ≤ c.1.val ∧ c.2 = 0)
  have hf : NoFourCycle E := by
    intro i k j l hik hjl h
    simp only [E, mem_filter, mem_univ, true_and] at h
    have hi : i.val ≠ k.val := fun hv => hik (Fin.ext hv)
    fin_cases j <;> fin_cases l <;> simp_all <;> omega
  have hcard : E.card = m + 6 := by
    let S (i : Fin m) := univ.filter fun j : Fin 4 => (i, j) ∈ E
    have heq : E = univ.biUnion fun i : Fin m => ({i} : Finset (Fin m)) ×ˢ S i := by
      ext ⟨i, j⟩
      simp [S]
    have hEcard : E.card = ∑ i : Fin m, (S i).card := by
      conv_lhs => rw [heq]
      rw [card_biUnion]
      · simp
      · intro i _ j _ hij
        refine disjoint_left.mpr ?_
        rintro ⟨p, q⟩ h1 h2
        have hi : p = i := by simpa using (mem_product.mp h1).1
        have hj : p = j := by simpa using (mem_product.mp h2).1
        exact hij (hi.symm.trans hj)
    have hrow : ∀ i : Fin m, (S i).card = 1 + if i.val < 6 then 1 else 0 := by
      intro i
      by_cases h0 : i.val = 0
      · have : S i = {0, 1} := by ext j; fin_cases j <;> simp [S, E, h0]
        simp [this, h0]
      by_cases h1 : i.val = 1
      · have : S i = {0, 2} := by ext j; fin_cases j <;> simp [S, E, h1]
        simp [this, h1]
      by_cases h2 : i.val = 2
      · have : S i = {0, 3} := by ext j; fin_cases j <;> simp [S, E, h2]
        simp [this, h2]
      by_cases h3 : i.val = 3
      · have : S i = {1, 2} := by ext j; fin_cases j <;> simp [S, E, h3]
        simp [this, h3]
      by_cases h4 : i.val = 4
      · have : S i = {1, 3} := by ext j; fin_cases j <;> simp [S, E, h4]
        simp [this, h4]
      by_cases h5 : i.val = 5
      · have : S i = {2, 3} := by ext j; fin_cases j <;> simp [S, E, h5]
        simp [this, h5]
      have h6 : 6 ≤ i.val := by omega
      have : S i = {0} := by ext j; fin_cases j <;> simp [S, E, h6] <;> omega
      simp [this, show ¬ i.val < 6 by omega]
    rw [hEcard]
    simp_rw [hrow]
    rw [sum_add_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hlt6 : (univ.filter fun i : Fin m => i.val < 6).card = 6 := by
      let f : Fin 6 → Fin m := fun t => ⟨t.val, by omega⟩
      have hinj : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using h)
      have himg : univ.image f = univ.filter fun i : Fin m => i.val < 6 := by
        ext i
        constructor
        · intro hi
          obtain ⟨t, _, rfl⟩ := mem_image.mp hi
          exact mem_filter.mpr ⟨mem_univ _, t.isLt⟩
        · intro hi
          refine mem_image.mpr ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, ?_⟩
          exact Fin.ext rfl
      rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hsum_ite : (∑ i : Fin m, if i.val < 6 then 1 else 0) = 6 := by
      simpa [sum_boole] using hlt6
    omega
  rw [← hcard]
  unfold zarankiewicz
  apply le_csSup
  · refine ⟨m * 4, ?_⟩
    rintro r ⟨F, _, rfl⟩
    exact cap F
  · exact ⟨E, hf, rfl⟩

private lemma four_eq {m : ℕ} (hm : 6 ≤ m) : zarankiewicz m 4 = m + 6 :=
  le_antisymm (four_upper m) (four_lower hm)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private lemma six_four_witness :
    ∃ L : Configuration 6 4, Admissible L ∧ L.single.card = zarankiewicz 6 4 ∧
      6 * 4 ≤ (occupied L).card + 5 := by
  let L : Configuration 6 4 :=
    ⟨{(0,0),(0,1),(1,0),(1,2),(2,0),(2,3),(3,1),(3,2),(4,1),(4,3),(5,2),(5,3)},
      {((2,2),(4,0)), ((5,1),(3,0)), ((1,3),(2,1)), ((0,2),(3,3))}⟩
  have hf : NoFourCycle L.single := by
    unfold NoFourCycle
    dsimp only [L]
    decide +kernel
  have hsep : ∀ e ∈ L.double, e.1 ≠ e.2 ∧ e.1 ∉ L.single ∧ e.2 ∉ L.single ∧
      ∀ d ∈ L.double, e ≠ d → e.1 ≠ d.1 ∧ e.1 ≠ d.2 ∧ e.2 ≠ d.1 ∧ e.2 ≠ d.2 := by
    dsimp only [L]
    decide +kernel
  have hocc : (occupied L).card = 20 := by
    dsimp only [L, occupied]
    decide +kernel
  have hhs : L.single.card = 12 := by
    dsimp only [L]
    decide +kernel
  have hcount : (occupied L).card = L.single.card + 2 * L.double.card :=
    count_disjoint hsep
  have hirr : IsIrreducible L := by
    apply rigid hsep
    intro D sym rect hole link
    have col (u v : Fin 6) (j : Fin 4) : D (u, j) (v, j) = 0 := by linarith [rect u v j j]
    have row (u : Fin 6) (j k : Fin 4) : D (u, j) (u, k) = 0 := by
      linarith [rect u u j k, sym (u, j) (u, k)]
    have h03 : ∀ d, D (0, 3) d = 0 := hole (0, 3) (by dsimp only [L, occupied]; decide +kernel)
    have h11 : ∀ d, D (1, 1) d = 0 := hole (1, 1) (by dsimp only [L, occupied]; decide +kernel)
    have h42 : ∀ d, D (4, 2) d = 0 := hole (4, 2) (by dsimp only [L, occupied]; decide +kernel)
    have h50 : ∀ d, D (5, 0) d = 0 := hole (5, 0) (by dsimp only [L, occupied]; decide +kernel)
    have e1 : ∀ d, D (2, 2) d = D (4, 0) d := by
      apply link ((2, 2), (4, 0)) (by simp [L])
      linarith [rect 2 4 2 0, h42 (2, 0), sym (2, 0) (4, 2)]
    have e2 : ∀ d, D (5, 1) d = D (3, 0) d := by
      apply link ((5, 1), (3, 0)) (by simp [L])
      linarith [rect 5 3 1 0, h50 (3, 1)]
    have e3 : ∀ d, D (1, 3) d = D (2, 1) d := by
      apply link ((1, 3), (2, 1)) (by simp [L])
      linarith [rect 1 2 3 1, h11 (2, 3)]
    have e4 : ∀ d, D (0, 2) d = D (3, 3) d := by
      apply link ((0, 2), (3, 3)) (by simp [L])
      linarith [rect 0 3 2 3, h03 (3, 2)]
    have hp_cases (p : Fin 6) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by
      fin_cases p <;> simp
    have hq_cases (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
      fin_cases q <;> simp
    have k1 : ∀ d, D (2, 2) d = 0 := by
      rintro ⟨p, q⟩
      rcases hp_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hq_cases q with rfl | rfl | rfl | rfl
      · linarith [e1 (0, 0), col 4 0 0]
      · linarith [rect 2 0 2 1, e3 (0, 2), sym (1, 3) (0, 2), e4 (1, 3),
          sym (3, 3) (1, 3), col 1 3 3]
      · linarith [col 2 0 2]
      · linarith [h03 (2, 2), sym (2, 2) (0, 3)]
      · linarith [e1 (1, 0), col 4 1 0]
      · linarith [h11 (2, 2), sym (2, 2) (1, 1)]
      · linarith [col 2 1 2]
      · linarith [e3 (2, 2), sym (2, 2) (1, 3), sym (2, 2) (2, 1), row 2 2 1]
      · linarith [row 2 2 0]
      · linarith [row 2 2 1]
      · linarith [row 2 2 2]
      · linarith [row 2 2 3]
      · linarith [e1 (3, 0), col 4 3 0]
      · linarith [e1 (3, 1), rect 4 3 0 1, e2 (4, 1), sym (4, 1) (3, 0), sym (4, 1) (5, 1),
          col 4 5 1]
      · linarith [col 2 3 2]
      · linarith [e4 (2, 2), sym (2, 2) (3, 3), sym (2, 2) (0, 2), col 2 0 2]
      · linarith [e1 (4, 0), row 4 0 0]
      · linarith [e1 (4, 1), row 4 0 1]
      · linarith [e1 (4, 2), row 4 0 2]
      · linarith [e1 (4, 3), row 4 0 3]
      · linarith [e1 (5, 0), col 4 5 0]
      · linarith [e1 (5, 1), e2 (4, 0), sym (4, 0) (5, 1), sym (4, 0) (3, 0), col 4 3 0]
      · linarith [col 2 5 2]
      · linarith [e1 (5, 3), rect 4 5 0 3, h50 (4, 3), sym (4, 3) (5, 0)]
    have k1' : ∀ d, D (4, 0) d = 0 := fun d => by rw [← e1 d, k1 d]
    have k2 : ∀ d, D (5, 1) d = 0 := by
      rintro ⟨p, q⟩
      rcases hp_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hq_cases q with rfl | rfl | rfl | rfl
      · linarith [e2 (0, 0), col 3 0 0]
      · linarith [col 5 0 1]
      · linarith [e2 (0, 2), e4 (3, 0), sym (3, 0) (0, 2), sym (3, 0) (3, 3), row 3 0 3]
      · linarith [h03 (5, 1), sym (5, 1) (0, 3)]
      · linarith [e2 (1, 0), col 3 1 0]
      · linarith [col 5 1 1]
      · linarith [rect 5 1 1 2, h11 (5, 2), sym (5, 2) (1, 1)]
      · linarith [e3 (5, 1), sym (5, 1) (1, 3), sym (5, 1) (2, 1), col 5 2 1]
      · linarith [e2 (2, 0), col 3 2 0]
      · linarith [col 5 2 1]
      · linarith [k1 (5, 1), sym (5, 1) (2, 2)]
      · linarith [e2 (2, 3), rect 3 2 0 3, e4 (2, 0),
          rect 0 2 2 0, k1 (0, 0), sym (0, 0) (2, 2)]
      · linarith [e2 (3, 0), row 3 0 0]
      · linarith [e2 (3, 1), row 3 0 1]
      · linarith [e2 (3, 2), row 3 0 2]
      · linarith [e2 (3, 3), row 3 0 3]
      · linarith [e2 (4, 0), col 3 4 0]
      · linarith [col 5 4 1]
      · linarith [h42 (5, 1), sym (5, 1) (4, 2)]
      · linarith [e2 (4, 3), rect 3 4 0 3, k1' (3, 3), sym (3, 3) (4, 0)]
      · linarith [row 5 1 0]
      · linarith [row 5 1 1]
      · linarith [row 5 1 2]
      · linarith [row 5 1 3]
    have k2' : ∀ d, D (3, 0) d = 0 := fun d => by rw [← e2 d, k2 d]
    have k3 : ∀ d, D (1, 3) d = 0 := by
      rintro ⟨p, q⟩
      rcases hp_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hq_cases q with rfl | rfl | rfl | rfl
      · linarith [rect 1 0 3 0, h03 (1, 0), sym (1, 0) (0, 3)]
      · linarith [e3 (0, 1), col 2 0 1]
      · linarith [e4 (1, 3), sym (1, 3) (0, 2), sym (1, 3) (3, 3), col 1 3 3]
      · linarith [col 1 0 3]
      · linarith [row 1 3 0]
      · linarith [row 1 3 1]
      · linarith [row 1 3 2]
      · linarith [row 1 3 3]
      · linarith [e3 (2, 0), row 2 1 0]
      · linarith [e3 (2, 1), row 2 1 1]
      · linarith [e3 (2, 2), row 2 1 2]
      · linarith [e3 (2, 3), row 2 1 3]
      · linarith [k2' (1, 3), sym (1, 3) (3, 0)]
      · linarith [e3 (3, 1), col 2 3 1]
      · linarith [e3 (3, 2), rect 2 3 1 2, k1 (3, 1)]
      · linarith [col 1 3 3]
      · linarith [k1' (1, 3), sym (1, 3) (4, 0)]
      · linarith [e3 (4, 1), col 2 4 1]
      · linarith [h42 (1, 3), sym (1, 3) (4, 2)]
      · linarith [col 1 4 3]
      · linarith [h50 (1, 3), sym (1, 3) (5, 0)]
      · linarith [e3 (5, 1), col 2 5 1]
      · linarith [e3 (5, 2), rect 2 5 1 2, k1 (5, 1)]
      · linarith [col 1 5 3]
    have k3' : ∀ d, D (2, 1) d = 0 := fun d => by rw [← e3 d, k3 d]
    have k4 : ∀ d, D (0, 2) d = 0 := by
      rintro ⟨p, q⟩
      rcases hp_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hq_cases q with rfl | rfl | rfl | rfl
      · linarith [row 0 2 0]
      · linarith [row 0 2 1]
      · linarith [row 0 2 2]
      · linarith [row 0 2 3]
      · linarith [e4 (1, 0), rect 3 1 3 0, k2' (1, 3)]
      · linarith [h11 (0, 2), sym (0, 2) (1, 1)]
      · linarith [col 0 1 2]
      · linarith [e4 (1, 3), col 3 1 3]
      · linarith [rect 0 2 2 0, k1 (0, 0), sym (0, 0) (2, 2)]
      · linarith [k3' (0, 2), sym (0, 2) (2, 1)]
      · linarith [col 0 2 2]
      · linarith [e4 (2, 3), col 3 2 3]
      · linarith [e4 (3, 0), row 3 3 0]
      · linarith [e4 (3, 1), row 3 3 1]
      · linarith [e4 (3, 2), row 3 3 2]
      · linarith [e4 (3, 3), row 3 3 3]
      · linarith [k1' (0, 2), sym (0, 2) (4, 0)]
      · linarith [rect 0 4 2 1, h42 (0, 1), sym (0, 1) (4, 2)]
      · linarith [col 0 4 2]
      · linarith [e4 (4, 3), col 3 4 3]
      · linarith [h50 (0, 2), sym (0, 2) (5, 0)]
      · linarith [k2 (0, 2), sym (0, 2) (5, 1)]
      · linarith [col 0 5 2]
      · linarith [e4 (5, 3), col 3 5 3]
    have k4' : ∀ d, D (3, 3) d = 0 := fun d => by rw [← e4 d, k4 d]
    apply outside_singles (G := L) hf sym rect
    intro c hc d
    by_cases ho : c ∈ occupied L
    · obtain ⟨e, he, hc'⟩ := mem_biUnion.mp ((mem_union.mp ho).resolve_left hc)
      simp only [L, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp only [mem_insert, mem_singleton] at hc' <;>
        rcases hc' with rfl | rfl
      · exact k1 d
      · exact k1' d
      · exact k2 d
      · exact k2' d
      · exact k3 d
      · exact k3' d
      · exact k4 d
      · exact k4' d
    · exact hole c ho d
  refine ⟨L, ⟨hcount, hf, hirr⟩, ?_, ?_⟩
  · rw [hhs, four_eq (by omega)]
  · omega

/-- Four-column case with at least 7 rows, given zarankiewicz m 4 = m + 6. -/
def H1 : Prop :=
  ∀ m : ℕ, 7 ≤ m → zarankiewicz m 4 = m + 6 → ∀ G : Configuration m 4, Admissible G →
    G.single.card + 1 = zarankiewicz m 4 → (occupied G).card = m * 4 →
    (∀ a b : Fin 4, a ≠ b →
      (G.double.filter fun e => (e.1.1, Equiv.swap a b e.1.2) ∈ G.single ∧
        (e.2.1, Equiv.swap a b e.2.2) ∈ G.single).card +
        2 * (univ.filter fun i => (i, a) ∈ G.single ∧ (i, b) ∈ G.single).card ≤ 2) →
    (∀ a b : Fin m, a ≠ b →
      (G.double.filter fun e => (Equiv.swap a b e.1.1, e.1.2) ∈ G.single ∧
        (Equiv.swap a b e.2.1, e.2.2) ∈ G.single).card +
        2 * (univ.filter fun j => (a, j) ∈ G.single ∧ (b, j) ∈ G.single).card ≤ 2) →
    (∀ K : Configuration m 4, K.single.card = zarankiewicz m 4 → NoFourCycle K.single →
      (occupied K).card = K.single.card + 2 * K.double.card →
      (∀ e ∈ K.double, (e.1.1, e.2.2) ∈ K.single ∧ (e.2.1, e.1.2) ∉ occupied K ∧
        (∀ s, (e.1.1, s) ∈ occupied K → s ≠ e.1.2 → (e.1.1, s) ∈ K.single) ∧
        (∀ i, (i, e.2.2) ∈ occupied K → i ≠ e.2.1 → (i, e.2.2) ∈ K.single)) →
      (occupied K).card + 7 ≤ m * 4) →
    ∃ L : Configuration m 4, Admissible L ∧ L.single.card = zarankiewicz m 4 ∧
      m * 4 ≤ (occupied L).card + 5

/-- General case with minimum width at least 5. -/
def H2 : Prop :=
  ∀ m n : ℕ, 5 ≤ n → n ≤ m → ∀ G : Configuration m n, Admissible G →
    G.single.card + 1 = zarankiewicz m n → (occupied G).card = m * n →
    (∀ a b : Fin n, a ≠ b →
      (G.double.filter fun e => (e.1.1, Equiv.swap a b e.1.2) ∈ G.single ∧
        (e.2.1, Equiv.swap a b e.2.2) ∈ G.single).card +
        2 * (univ.filter fun i => (i, a) ∈ G.single ∧ (i, b) ∈ G.single).card ≤ 2) →
    (∀ a b : Fin m, a ≠ b →
      (G.double.filter fun e => (Equiv.swap a b e.1.1, e.1.2) ∈ G.single ∧
        (Equiv.swap a b e.2.1, e.2.2) ∈ G.single).card +
        2 * (univ.filter fun j => (a, j) ∈ G.single ∧ (b, j) ∈ G.single).card ≤ 2) →
    (∀ K : Configuration m n, K.single.card = zarankiewicz m n → NoFourCycle K.single →
      (occupied K).card = K.single.card + 2 * K.double.card →
      (∀ e ∈ K.double, (e.1.1, e.2.2) ∈ K.single ∧ (e.2.1, e.1.2) ∉ occupied K ∧
        (∀ s, (e.1.1, s) ∈ occupied K → s ≠ e.1.2 → (e.1.1, s) ∈ K.single) ∧
        (∀ i, (i, e.2.2) ∈ occupied K → i ≠ e.2.1 → (i, e.2.2) ∈ K.single)) →
      (occupied K).card + 7 ≤ m * n) →
    ∃ L : Configuration m n, Admissible L ∧ L.single.card = zarankiewicz m n ∧
      m * n ≤ (occupied L).card + 5

theorem main : H1 → H2 → OMA.R_arxiv_2610_22875_R1_H2_R1.H1 := by
  intro h1 h2 m n hn hm hsum G hG hsz hocc hc hr hp
  by_cases hn4 : n = 4
  · subst hn4
    by_cases hm6 : m = 6
    · subst hm6
      exact six_four_witness
    · exact h1 m (by omega) (four_eq (by omega)) G hG hsz hocc hc hr hp
  · exact h2 m n (by omega) hm G hG hsz hocc hc hr hp

end OMA.R_arxiv_2610_22875_R1_H2_R1_H1_R1
