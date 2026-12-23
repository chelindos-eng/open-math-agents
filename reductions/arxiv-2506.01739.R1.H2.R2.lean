import OMAReductions.R_arxiv_2506_01739_R1
import Mathlib

/-!
Reduction of `arxiv-2506.01739.R1.H2` (the upper-bound half of the Brown–Erdős–Sós `(10, 8)`
problem for `3`-uniform hypergraphs) via tight-connected component decomposition and shadow
bounds.

We prove unconditionally inside this reduction:
1. Local link bound: every edge `e` in a `(10, 8)`-free `3`-uniform hypergraph meets at most
   `7` edges (including `e` itself) in at least `2` vertices.
2. Tight-connected components (under the relation `2 ≤ (e₁ ∩ e₂).card`) have size at most `7`,
   pairwise disjoint pair-shadows, and satisfy `2 * |V(C)| ≤ |∂C| + 3`.
3. Every component with `|C| ≤ 6` satisfies `3 * |C| ≤ 2 * |∂C|` (by elementary shadow counting
   on `4` and `5` vertices and the BFS bound for `|V(C)| ≥ 6`).
4. Every component with `|C| = 7` either has `|V(C)| = 9` (hence `|∂C| ≥ 15` and
   `3 * |C| ≤ 2 * |∂C|`), or has `5 ≤ |V(C)| ≤ 8` and is completely vertex-disjoint from all
   other edges of the hypergraph (contributing at most `7n / 5` edges in total).
5. Summing over all components yields the unconditional finite bound
   `15 * edges.card ≤ 5 * n ^ 2 + 21 * n`, i.e., `edges.card ≤ (1 / 3) * n ^ 2 + (7 / 5) * n`.

This unconditionally discharges every constant `c > 1 / 3` and reduces the remaining range
`3 / 16 < c ≤ 1 / 3` (with the proved local link bound carried as a hypothesis) into the
intermediate range `1 / 4 < c ≤ 1 / 3` (`H1`) and the tight range `3 / 16 < c ≤ 1 / 4` (`H2`).
-/

namespace OMA.R_arxiv_2506_01739_R1_H2_R2

open OMA.S_arxiv_2506_01739

private lemma local_link_le_seven {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3) (hav : AvoidsEightInTen edges)
    {e : Finset (Fin n)} (he : e ∈ edges) :
    (edges.filter (fun e' => 2 ≤ (e ∩ e').card)).card ≤ 7 := by
  by_contra hlt
  have h8 : 8 ≤ (edges.filter (fun e' => 2 ≤ (e ∩ e').card)).card := by omega
  have he_mem : e ∈ edges.filter (fun e' => 2 ≤ (e ∩ e').card) := by
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    rw [Finset.inter_self, h3 e he]
    omega
  have h7 : 7 ≤ ((edges.filter (fun e' => 2 ≤ (e ∩ e').card)).erase e).card := by
    have := Finset.card_erase_add_one he_mem
    omega
  obtain ⟨rest, hrest_sub, hrest_card⟩ := Finset.exists_subset_card_eq h7
  have he_notin : e ∉ rest := fun h => (Finset.mem_erase.mp (hrest_sub h)).1 rfl
  have hchosen_sub : insert e rest ⊆ edges := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact he
    · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hrest_sub hx'))).1
  have hchosen_card : (insert e rest).card = 8 := by
    rw [Finset.card_insert_of_notMem he_notin, hrest_card]
  have hspan : (insert e rest).biUnion (fun x => x) ⊆
      e ∪ rest.biUnion (fun x => x \ e) := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨x, hx, hvx⟩ := hv
    rw [Finset.mem_union]
    by_cases hve : v ∈ e
    · left; exact hve
    · right
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (hve hvx).elim
      · exact Finset.mem_biUnion.mpr ⟨x, hx', Finset.mem_sdiff.mpr ⟨hvx, hve⟩⟩
  have hsdiff_le : ∀ x ∈ rest, (x \ e).card ≤ 1 := by
    intro x hx
    have hxf := Finset.mem_filter.mp (Finset.mem_of_mem_erase (hrest_sub hx))
    have hx3 : x.card = 3 := h3 x hxf.1
    have h1 := Finset.card_sdiff_add_card_inter x e
    rw [Finset.inter_comm] at h1
    omega
  have hcard_le : ((insert e rest).biUnion (fun x => x)).card ≤ 10 := by
    calc
      ((insert e rest).biUnion (fun x => x)).card
          ≤ (e ∪ rest.biUnion (fun x => x \ e)).card := Finset.card_le_card hspan
      _ ≤ e.card + (rest.biUnion (fun x => x \ e)).card := Finset.card_union_le _ _
      _ ≤ 3 + ∑ x ∈ rest, (x \ e).card := by
            have := Finset.card_biUnion_le (s := rest) (t := fun x => x \ e)
            have he3 := h3 e he
            omega
      _ ≤ 3 + ∑ _x ∈ rest, 1 := by
            have := Finset.sum_le_sum hsdiff_le
            omega
      _ = 10 := by simp [hrest_card]
  have hgt := hav (insert e rest) hchosen_sub hchosen_card
  omega

private lemma pair_shadow_card_eq_three {n : ℕ} {e : Finset (Fin n)} (he : e.card = 3) :
    (e.powersetCard 2).card = 3 := by
  rw [Finset.card_powersetCard, he]
  decide

private lemma two_new_pairs_of_sdiff_singleton {n : ℕ}
    {U e : Finset (Fin n)} {v : Fin n} (he3 : e.card = 3) (hdiff : e \ U = {v}) :
    2 ≤ (e.powersetCard 2 \ U.powersetCard 2).card := by
  have hv_mem : v ∈ e \ U := by rw [hdiff]; simp
  have hve : v ∈ e := (Finset.mem_sdiff.mp hv_mem).1
  have hvU : v ∉ U := (Finset.mem_sdiff.mp hv_mem).2
  have hrem_card : (e.erase v).card = 2 := by
    have := Finset.card_erase_add_one hve
    omega
  obtain ⟨x, y, hxy, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have hx_mem : x ∈ e.erase v := by rw [hrem_eq]; simp
  have hy_mem : y ∈ e.erase v := by rw [hrem_eq]; simp
  have hxv : x ≠ v := (Finset.mem_erase.mp hx_mem).1
  have hyv : y ≠ v := (Finset.mem_erase.mp hy_mem).1
  have hxe : x ∈ e := (Finset.mem_erase.mp hx_mem).2
  have hye : y ∈ e := (Finset.mem_erase.mp hy_mem).2
  have hsub : ({({v, x} : Finset (Fin n)), ({v, y} : Finset (Fin n))} : Finset (Finset (Fin n)))
      ⊆ e.powersetCard 2 \ U.powersetCard 2 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxv.symm⟩, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hve
        · rw [Finset.mem_singleton.mp hz']; exact hxe
      · intro hpU
        exact hvU ((Finset.mem_powersetCard.mp hpU).1 (by simp))
    · rw [Finset.mem_singleton.mp hp']
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hyv.symm⟩, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hve
        · rw [Finset.mem_singleton.mp hz']; exact hye
      · intro hpU
        exact hvU ((Finset.mem_powersetCard.mp hpU).1 (by simp))
  have hp_ne : ({v, x} : Finset (Fin n)) ≠ {v, y} := by
    intro heq
    have hx_in : x ∈ ({v, y} : Finset (Fin n)) := by rw [← heq]; simp
    rcases Finset.mem_insert.mp hx_in with h1 | h2
    · exact hxv h1
    · exact hxy (Finset.mem_singleton.mp h2)
  calc
    2 = ({({v, x} : Finset (Fin n)), ({v, y} : Finset (Fin n))} : Finset (Finset (Fin n))).card :=
      (Finset.card_pair hp_ne).symm
    _ ≤ (e.powersetCard 2 \ U.powersetCard 2).card := Finset.card_le_card hsub

private lemma rtg_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {x y : α} (h : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen R y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact Relation.ReflTransGen.head (hsym b c hbc) ih

private lemma tight_step_exists {n : ℕ} (edges : Finset (Finset (Fin n)))
    (e0 : Finset (Fin n)) (S : Finset (Finset (Fin n)))
    (hclosed : ∀ a ∈ edges, ∀ b ∈ edges, 2 ≤ (a ∩ b).card →
      (Relation.ReflTransGen (fun x y => x ∈ edges ∧ y ∈ edges ∧ 2 ≤ (x ∩ y).card) e0 a →
       Relation.ReflTransGen (fun x y => x ∈ edges ∧ y ∈ edges ∧ 2 ≤ (x ∩ y).card) e0 b))
    (hS_sub : ∀ x ∈ S, x ∈ edges ∧
      Relation.ReflTransGen (fun a b => a ∈ edges ∧ b ∈ edges ∧ 2 ≤ (a ∩ b).card) e0 x)
    (hS_ne : S.Nonempty)
    (y : Finset (Fin n)) (_hy_mem : y ∈ edges)
    (hy_rel : Relation.ReflTransGen (fun a b => a ∈ edges ∧ b ∈ edges ∧ 2 ≤ (a ∩ b).card) e0 y)
    (hy_not : y ∉ S) :
    ∃ a ∈ S, ∃ b ∈ edges, b ∉ S ∧
      Relation.ReflTransGen (fun x z => x ∈ edges ∧ z ∈ edges ∧ 2 ≤ (x ∩ z).card) e0 b ∧
      2 ≤ (a ∩ b).card := by
  classical
  let R := fun a b : Finset (Fin n) => a ∈ edges ∧ b ∈ edges ∧ 2 ≤ (a ∩ b).card
  have hsym : ∀ a b, R a b → R b a := fun a b ⟨ha, hb, hi⟩ =>
    ⟨hb, ha, by rwa [Finset.inter_comm]⟩
  obtain ⟨x, hxS⟩ := hS_ne
  have hxy : Relation.ReflTransGen R x y := by
    have hxe0 : Relation.ReflTransGen R x e0 :=
      rtg_symm hsym (hS_sub x hxS).2
    exact Relation.ReflTransGen.trans hxe0 hy_rel
  have hex : ∀ {u v : Finset (Fin n)}, Relation.ReflTransGen R u v →
      u ∈ S → v ∉ S →
      ∃ a ∈ S, ∃ b ∈ edges, b ∉ S ∧ Relation.ReflTransGen R e0 b ∧ 2 ≤ (a ∩ b).card := by
    intro u v huv
    induction huv with
    | refl =>
      intro hu hnu
      exact (hnu hu).elim
    | @tail b c h_ub h_bc ih =>
      intro hu hnc
      by_cases hbS : b ∈ S
      · refine ⟨b, hbS, c, h_bc.2.1, hnc, ?_, h_bc.2.2⟩
        exact hclosed b h_bc.1 c h_bc.2.1 h_bc.2.2 (hS_sub b hbS).2
      · exact ih hu hbS
  exact hex hxy hxS hy_not

private lemma tight_component_inductive_subset {n : ℕ}
    (edges C : Finset (Finset (Fin n))) (h3 : ∀ e ∈ edges, e.card = 3)
    (hC_sub : C ⊆ edges) (e0 : Finset (Fin n)) (he0 : e0 ∈ C)
    (hC_eq : ∀ x, x ∈ C ↔ x ∈ edges ∧
      Relation.ReflTransGen (fun a b => a ∈ edges ∧ b ∈ edges ∧ 2 ≤ (a ∩ b).card) e0 x) :
    ∀ k, 1 ≤ k → k ≤ C.card →
      ∃ S ⊆ C, S.card = k ∧
        (S.biUnion (fun e => e)).card ≤ k + 2 ∧
        2 * (S.biUnion (fun e => e)).card ≤
          (S.biUnion (fun e => e.powersetCard 2)).card + 3 := by
  intro k hk1 hkc
  induction k, hk1 using Nat.le_induction with
  | base =>
    refine ⟨{e0}, Finset.singleton_subset_iff.mpr he0, by simp, ?_, ?_⟩
    · simp [h3 e0 (hC_sub he0)]
    · simp [h3 e0 (hC_sub he0), pair_shadow_card_eq_three (h3 e0 (hC_sub he0))]
  | succ m hm ih =>
    obtain ⟨S, hS_sub, hS_card, hU_le, hP_le⟩ := ih (Nat.le_of_succ_le hkc)
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hlt : S.card < C.card := by omega
    have hne : ¬ (C ⊆ S) := fun h => by
      have := Finset.card_le_card h
      omega
    obtain ⟨y, hyC, hy_not⟩ := Finset.not_subset.mp hne
    have hclosed : ∀ a ∈ edges, ∀ b ∈ edges, 2 ≤ (a ∩ b).card →
        (Relation.ReflTransGen (fun x z => x ∈ edges ∧ z ∈ edges ∧ 2 ≤ (x ∩ z).card) e0 a →
         Relation.ReflTransGen (fun x z => x ∈ edges ∧ z ∈ edges ∧ 2 ≤ (x ∩ z).card) e0 b) :=
      fun a ha b hb hi hra => Relation.ReflTransGen.tail hra ⟨ha, hb, hi⟩
    have hS_rel : ∀ x ∈ S, x ∈ edges ∧
        Relation.ReflTransGen (fun a b => a ∈ edges ∧ b ∈ edges ∧ 2 ≤ (a ∩ b).card) e0 x :=
      fun x hx => (hC_eq x).mp (hS_sub hx)
    obtain ⟨a, haS, b, hbE, hb_not, hb_rel, hab⟩ :=
      tight_step_exists edges e0 S hclosed hS_rel hS_ne y (hC_sub hyC) ((hC_eq y).mp hyC).2 hy_not
    have hbC : b ∈ C := (hC_eq b).mpr ⟨hbE, hb_rel⟩
    let U := S.biUnion (fun e => e)
    let P := S.biUnion (fun e => e.powersetCard 2)
    have ha_sub_U : a ⊆ U := fun v hv => Finset.mem_biUnion.mpr ⟨a, haS, hv⟩
    have hinter_le : 2 ≤ (b ∩ U).card := by
      refine le_trans hab (Finset.card_le_card ?_)
      intro v hv
      have h1 := Finset.mem_inter.mp hv
      exact Finset.mem_inter.mpr ⟨h1.2, ha_sub_U h1.1⟩
    have hb3 : b.card = 3 := h3 b hbE
    have hdiff_le : (b \ U).card ≤ 1 := by
      have := Finset.card_sdiff_add_card_inter b U
      omega
    have hU'_eq : (insert b S).biUnion (fun e => e) = U ∪ (b \ U) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, U]
      constructor
      · rintro ⟨x, rfl | hxS, hvx⟩
        · by_cases hvU : ∃ w ∈ S, v ∈ w
          · left; exact hvU
          · right; exact ⟨hvx, hvU⟩
        · left; exact ⟨x, hxS, hvx⟩
      · rintro (⟨x, hxS, hvx⟩ | ⟨hvb, _⟩)
        · exact ⟨x, Or.inr hxS, hvx⟩
        · exact ⟨b, Or.inl rfl, hvb⟩
    have hdisj_U : Disjoint U (b \ U) := disjoint_sdiff_self_right
    have hU'_card : ((insert b S).biUnion (fun e => e)).card = U.card + (b \ U).card := by
      rw [hU'_eq, Finset.card_union_of_disjoint hdisj_U]
    have hP_sub : P ⊆ (insert b S).biUnion (fun e => e.powersetCard 2) := by
      intro p hp
      obtain ⟨x, hxS, hpx⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_insert_of_mem hxS, hpx⟩
    refine ⟨insert b S, Finset.insert_subset hbC hS_sub, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hb_not, hS_card]
    · have hU_le' : U.card ≤ m + 2 := hU_le
      rw [hU'_card]; omega
    · have hP_le' : 2 * U.card ≤ P.card + 3 := hP_le
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiff_le with hd0 | hd1
      · rw [hU'_card, hd0]
        have := Finset.card_le_card hP_sub
        omega
      · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hd1
        have hnew := two_new_pairs_of_sdiff_singleton hb3 hv_eq
        have hP_sub_U : P ⊆ U.powersetCard 2 := by
          intro p hp
          obtain ⟨x, hxS, hpx⟩ := Finset.mem_biUnion.mp hp
          have hx := Finset.mem_powersetCard.mp hpx
          refine Finset.mem_powersetCard.mpr ⟨?_, hx.2⟩
          intro z hz
          exact Finset.mem_biUnion.mpr ⟨x, hxS, hx.1 hz⟩
        have hnew_sub : (b.powersetCard 2 \ U.powersetCard 2) ⊆
            ((insert b S).biUnion (fun e => e.powersetCard 2)) \ P := by
          intro p hp
          have h1 := Finset.mem_sdiff.mp hp
          refine Finset.mem_sdiff.mpr ⟨?_, fun hpP => h1.2 (hP_sub_U hpP)⟩
          exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_insert_self b S, h1.1⟩
        have hP'_ge : P.card + 2 ≤ ((insert b S).biUnion (fun e => e.powersetCard 2)).card := by
          have hsdiff_card := Finset.card_le_card hnew_sub
          have hunion := Finset.card_sdiff_add_card_eq_card hP_sub
          omega
        rw [hU'_card, hd1]
        omega

private lemma triples_containing_pair_card {n : ℕ} {U p : Finset (Fin n)}
    (hpU : p ⊆ U) (hp2 : p.card = 2) :
    ((U.powersetCard 3).filter (fun e => p ⊆ e)).card = U.card - 2 := by
  have heq : (U.powersetCard 3).filter (fun e => p ⊆ e) =
      (U \ p).image (fun v => insert v p) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨heU, he3⟩, hpe⟩
      have hcard : (e \ p).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hpe
        omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
      have hv_mem : v ∈ e \ p := by rw [hv]; simp
      refine ⟨v, ⟨heU (Finset.mem_sdiff.mp hv_mem).1, (Finset.mem_sdiff.mp hv_mem).2⟩, ?_⟩
      ext z
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hzp)
        · exact (Finset.mem_sdiff.mp hv_mem).1
        · exact hpe hzp
      · intro hze
        by_cases hzp : z ∈ p
        · right; exact hzp
        · left
          have : z ∈ e \ p := Finset.mem_sdiff.mpr ⟨hze, hzp⟩
          rw [hv] at this
          exact Finset.mem_singleton.mp this
    · rintro ⟨v, ⟨hvU, hvp⟩, rfl⟩
      refine ⟨⟨Finset.insert_subset hvU hpU, ?_⟩, Finset.subset_insert v p⟩
      rw [Finset.card_insert_of_notMem hvp, hp2]
  rw [heq, Finset.card_image_of_injOn]
  · rw [Finset.card_sdiff_of_subset hpU, hp2]
  · intro x hx y hy hxy
    have hx' := (Finset.mem_sdiff.mp hx).2
    have hy' := (Finset.mem_sdiff.mp hy).2
    dsimp only at hxy
    have hmem : x ∈ insert y p := by rw [← hxy]; simp
    rcases Finset.mem_insert.mp hmem with rfl | hxp
    · rfl
    · exact (hx' hxp).elim

private lemma triples_containing_two_pairs_card_le_one {n : ℕ} {U p1 p2 : Finset (Fin n)}
    (hp1 : p1.card = 2) (hp2 : p2.card = 2) (hne : p1 ≠ p2) :
    (((U.powersetCard 3).filter (fun e => p1 ⊆ e)) ∩
     ((U.powersetCard 3).filter (fun e => p2 ⊆ e))).card ≤ 1 := by
  have hunion_gt : 3 ≤ (p1 ∪ p2).card := by
    by_contra hlt
    have hle : (p1 ∪ p2).card ≤ 2 := by omega
    have hsub1 : p1 ⊆ p1 ∪ p2 := Finset.subset_union_left
    have hsub2 : p2 ⊆ p1 ∪ p2 := Finset.subset_union_right
    have heq1 : p1 = p1 ∪ p2 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have heq2 : p2 = p1 ∪ p2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact hne (heq1.trans heq2.symm)
  refine Finset.card_le_one.mpr ?_
  intro e1 he1 e2 he2
  have h1 := Finset.mem_inter.mp he1
  have h2 := Finset.mem_inter.mp he2
  have he1c : e1.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1.1).1).2
  have he2c : e2.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2.1).1).2
  have hsub1 : p1 ∪ p2 ⊆ e1 := Finset.union_subset (Finset.mem_filter.mp h1.1).2 (Finset.mem_filter.mp h1.2).2
  have hsub2 : p1 ∪ p2 ⊆ e2 := Finset.union_subset (Finset.mem_filter.mp h2.1).2 (Finset.mem_filter.mp h2.2).2
  have h1eq : p1 ∪ p2 = e1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
  have h2eq : p1 ∪ p2 = e2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
  exact h1eq.symm.trans h2eq

private lemma shadow_bound_le_six {n : ℕ} (C : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ C, e.card = 3)
    (hbfs : 2 * (C.biUnion (fun e => e)).card ≤
      (C.biUnion (fun e => e.powersetCard 2)).card + 3)
    (hkle : C.card ≤ 6) :
    3 * C.card ≤ 2 * (C.biUnion (fun e => e.powersetCard 2)).card := by
  let U := C.biUnion (fun e => e)
  let P := C.biUnion (fun e => e.powersetCard 2)
  change 3 * C.card ≤ 2 * P.card
  have hbfs' : 2 * U.card ≤ P.card + 3 := hbfs
  have hP_sub_U : P ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨e, heC, hpe⟩ := Finset.mem_biUnion.mp hp
    have hpe' := Finset.mem_powersetCard.mp hpe
    refine Finset.mem_powersetCard.mpr ⟨fun z hz => Finset.mem_biUnion.mpr ⟨e, heC, hpe'.1 hz⟩, hpe'.2⟩
  have hC_sub_U : C ⊆ U.powersetCard 3 := fun e he =>
    Finset.mem_powersetCard.mpr ⟨fun z hz => Finset.mem_biUnion.mpr ⟨e, he, hz⟩, h3 e he⟩
  by_cases h0 : C.card = 0
  · omega
  by_cases h1 : C.card = 1
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [P, Finset.singleton_biUnion, Finset.card_singleton,
      pair_shadow_card_eq_three (h3 e (by simp))]
    omega
  by_cases h2 : C.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have ha3 : a.card = 3 := h3 a (by simp)
    have hb3 : b.card = 3 := h3 b (by simp)
    have hU4 : 4 ≤ U.card := by
      have : a ⊂ a ∪ b := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
        intro heq
        have hbsub : b ⊆ a := by rw [heq]; exact Finset.subset_union_right
        exact hab (Finset.eq_of_subset_of_card_le hbsub (by omega)).symm
      have hlt := Finset.card_lt_card this
      have hUeq : U = a ∪ b := by simp [U]
      rw [hUeq]; omega
    have hbfs' : 2 * U.card ≤ P.card + 3 := hbfs
    omega
  have h3le : 3 ≤ C.card := by omega
  have hU4 : 4 ≤ U.card := by
    have hle := Finset.card_le_card hC_sub_U
    rw [Finset.card_powersetCard] at hle
    by_contra hlt
    have hc : U.card ≤ 3 := by omega
    have hch : Nat.choose U.card 3 ≤ 1 := by
      interval_cases hUc : U.card <;> decide
    omega
  by_cases h4le : C.card ≤ 4
  · by_cases hU5 : 5 ≤ U.card
    · omega
    · have hUeq4 : U.card = 4 := by omega
      have hP_all : U.powersetCard 2 ⊆ P := by
        intro p hp
        by_contra hnp
        have hp' := Finset.mem_powersetCard.mp hp
        have hdisj : Disjoint C ((U.powersetCard 3).filter (fun e => p ⊆ e)) := by
          refine Finset.disjoint_left.mpr ?_
          intro e heC heF
          exact hnp (Finset.mem_biUnion.mpr ⟨e, heC,
            Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp heF).2, hp'.2⟩⟩)
        have hunion_sub : C ∪ ((U.powersetCard 3).filter (fun e => p ⊆ e)) ⊆ U.powersetCard 3 :=
          Finset.union_subset hC_sub_U (Finset.filter_subset _ _)
        have hcard_le := Finset.card_le_card hunion_sub
        rw [Finset.card_union_of_disjoint hdisj, triples_containing_pair_card hp'.1 hp'.2,
            Finset.card_powersetCard, hUeq4] at hcard_le
        have hc43 : Nat.choose 4 3 = 4 := by decide
        omega
      have hP6 : P.card = 6 := by
        have heq := Finset.Subset.antisymm hP_sub_U hP_all
        rw [heq, Finset.card_powersetCard, hUeq4]
        decide
      omega
  have h5le : 5 ≤ C.card := by omega
  have hU5 : 5 ≤ U.card := by
    have hle := Finset.card_le_card hC_sub_U
    rw [Finset.card_powersetCard] at hle
    by_contra hlt
    have hUeq4 : U.card = 4 := by omega
    rw [hUeq4] at hle
    have hc43 : Nat.choose 4 3 = 4 := by decide
    omega
  by_cases hU6 : 6 ≤ U.card
  · omega
  have hUeq5 : U.card = 5 := by omega
  have hU2_card : (U.powersetCard 2).card = 10 := by
    rw [Finset.card_powersetCard, hUeq5]; decide
  have hU3_card : (U.powersetCard 3).card = 10 := by
    rw [Finset.card_powersetCard, hUeq5]; decide
  have hmissing_card : (U.powersetCard 2 \ P).card = 10 - P.card := by
    have := Finset.card_sdiff_add_card_eq_card hP_sub_U
    omega
  by_cases h5eq : C.card = 5
  · by_contra hlt
    have hP7 : P.card ≤ 7 := by omega
    have h3m : 3 ≤ (U.powersetCard 2 \ P).card := by omega
    obtain ⟨M, hM_sub, hM_card⟩ := Finset.exists_subset_card_eq h3m
    obtain ⟨p1, M1, hp1_notin, hM_eq, hM1_card⟩ := Finset.card_eq_succ.mp hM_card
    obtain ⟨p2, p3, hp23, hM1_eq⟩ := Finset.card_eq_two.mp hM1_card
    have hp1_in : p1 ∈ U.powersetCard 2 \ P := hM_sub (by rw [← hM_eq]; simp)
    have hp2_in : p2 ∈ U.powersetCard 2 \ P := hM_sub (by rw [← hM_eq, hM1_eq]; simp)
    have hp3_in : p3 ∈ U.powersetCard 2 \ P := hM_sub (by rw [← hM_eq, hM1_eq]; simp)
    have hp12 : p1 ≠ p2 := fun h => hp1_notin (by rw [hM1_eq, h]; simp)
    have hp13 : p1 ≠ p3 := fun h => hp1_notin (by rw [hM1_eq, h]; simp)
    let T := fun p : Finset (Fin n) => (U.powersetCard 3).filter (fun e => p ⊆ e)
    have ht1 : (T p1).card = 3 := by
      have hp := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp1_in).1
      rw [show (T p1).card = U.card - 2 from triples_containing_pair_card hp.1 hp.2, hUeq5]
    have ht2 : (T p2).card = 3 := by
      have hp := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp2_in).1
      rw [show (T p2).card = U.card - 2 from triples_containing_pair_card hp.1 hp.2, hUeq5]
    have ht3 : (T p3).card = 3 := by
      have hp := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp3_in).1
      rw [show (T p3).card = U.card - 2 from triples_containing_pair_card hp.1 hp.2, hUeq5]
    have hi12 : (T p1 ∩ T p2).card ≤ 1 := triples_containing_two_pairs_card_le_one
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp1_in).1).2
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp2_in).1).2 hp12
    have hi13 : (T p1 ∩ T p3).card ≤ 1 := triples_containing_two_pairs_card_le_one
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp1_in).1).2
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp3_in).1).2 hp13
    have hi23 : (T p2 ∩ T p3).card ≤ 1 := triples_containing_two_pairs_card_le_one
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp2_in).1).2
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp3_in).1).2 hp23
    have hT12 : 5 ≤ (T p1 ∪ T p2).card := by
      have := Finset.card_union_add_card_inter (T p1) (T p2)
      omega
    have hT12_3 : ((T p1 ∪ T p2) ∩ T p3).card ≤ 2 := by
      rw [Finset.union_inter_distrib_right]
      exact le_trans (Finset.card_union_le _ _) (by omega)
    have hT123 : 6 ≤ ((T p1 ∪ T p2) ∪ T p3).card := by
      have := Finset.card_union_add_card_inter (T p1 ∪ T p2) (T p3)
      omega
    have hdisj : Disjoint C ((T p1 ∪ T p2) ∪ T p3) := by
      refine Finset.disjoint_left.mpr ?_
      intro e heC heT
      rcases Finset.mem_union.mp heT with h12 | h3'
      · rcases Finset.mem_union.mp h12 with h1' | h2'
        · exact (Finset.mem_sdiff.mp hp1_in).2 (Finset.mem_biUnion.mpr ⟨e, heC,
            Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp h1').2,
              (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp1_in).1).2⟩⟩)
        · exact (Finset.mem_sdiff.mp hp2_in).2 (Finset.mem_biUnion.mpr ⟨e, heC,
            Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp h2').2,
              (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp2_in).1).2⟩⟩)
      · exact (Finset.mem_sdiff.mp hp3_in).2 (Finset.mem_biUnion.mpr ⟨e, heC,
          Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp h3').2,
            (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp3_in).1).2⟩⟩)
    have hsub_all : C ∪ ((T p1 ∪ T p2) ∪ T p3) ⊆ U.powersetCard 3 :=
      Finset.union_subset hC_sub_U (Finset.union_subset
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _))
    have hcard_all := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hdisj, hU3_card] at hcard_all
    omega
  · have h6eq : C.card = 6 := by omega
    by_contra hlt
    have hP8 : P.card ≤ 8 := by omega
    have h2m : 2 ≤ (U.powersetCard 2 \ P).card := by omega
    obtain ⟨M, hM_sub, hM_card⟩ := Finset.exists_subset_card_eq h2m
    obtain ⟨p1, p2, hp12, hM_eq⟩ := Finset.card_eq_two.mp hM_card
    have hp1_in : p1 ∈ U.powersetCard 2 \ P := hM_sub (by rw [hM_eq]; simp)
    have hp2_in : p2 ∈ U.powersetCard 2 \ P := hM_sub (by rw [hM_eq]; simp)
    let T := fun p : Finset (Fin n) => (U.powersetCard 3).filter (fun e => p ⊆ e)
    have ht1 : (T p1).card = 3 := by
      have hp := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp1_in).1
      rw [show (T p1).card = U.card - 2 from triples_containing_pair_card hp.1 hp.2, hUeq5]
    have ht2 : (T p2).card = 3 := by
      have hp := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp2_in).1
      rw [show (T p2).card = U.card - 2 from triples_containing_pair_card hp.1 hp.2, hUeq5]
    have hi12 : (T p1 ∩ T p2).card ≤ 1 := triples_containing_two_pairs_card_le_one
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp1_in).1).2
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp2_in).1).2 hp12
    have hT12 : 5 ≤ (T p1 ∪ T p2).card := by
      have := Finset.card_union_add_card_inter (T p1) (T p2)
      omega
    have hdisj : Disjoint C (T p1 ∪ T p2) := by
      refine Finset.disjoint_left.mpr ?_
      intro e heC heT
      rcases Finset.mem_union.mp heT with h1' | h2'
      · exact (Finset.mem_sdiff.mp hp1_in).2 (Finset.mem_biUnion.mpr ⟨e, heC,
          Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp h1').2,
            (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp1_in).1).2⟩⟩)
      · exact (Finset.mem_sdiff.mp hp2_in).2 (Finset.mem_biUnion.mpr ⟨e, heC,
          Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp h2').2,
            (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp2_in).1).2⟩⟩)
    have hsub_all : C ∪ (T p1 ∪ T p2) ⊆ U.powersetCard 3 :=
      Finset.union_subset hC_sub_U
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hcard_all := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hdisj, hU3_card] at hcard_all
    omega

private lemma fifteen_mul_card_le {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3) (hav : AvoidsEightInTen edges) :
    15 * edges.card ≤ 5 * n * n + 21 * n := by
  classical
  let R := fun a b : Finset (Fin n) => a ∈ edges ∧ b ∈ edges ∧ 2 ≤ (a ∩ b).card
  have hsym : ∀ a b, R a b → R b a := fun a b ⟨ha, hb, hi⟩ =>
    ⟨hb, ha, by rwa [Finset.inter_comm]⟩
  let comp := fun e : Finset (Fin n) => edges.filter (fun x => Relation.ReflTransGen R e x)
  have hcomp_eq_of_mem : ∀ e1 ∈ edges, ∀ e2 ∈ edges, e2 ∈ comp e1 → comp e1 = comp e2 := by
    intro e1 _ e2 _ hmem
    have h12 : Relation.ReflTransGen R e1 e2 := (Finset.mem_filter.mp hmem).2
    have h21 : Relation.ReflTransGen R e2 e1 := rtg_symm hsym h12
    ext x
    simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, Relation.ReflTransGen.trans h21 h⟩,
           fun ⟨hx, h⟩ => ⟨hx, Relation.ReflTransGen.trans h12 h⟩⟩
  have hcomp_mem_self : ∀ e ∈ edges, e ∈ comp e := fun e he =>
    Finset.mem_filter.mpr ⟨he, Relation.ReflTransGen.refl⟩
  have hcomp_prop : ∀ e0 ∈ edges,
      (comp e0).card ≤ 7 ∧
      ((comp e0).biUnion (fun e => e)).card ≤ (comp e0).card + 2 ∧
      2 * ((comp e0).biUnion (fun e => e)).card ≤
        ((comp e0).biUnion (fun e => e.powersetCard 2)).card + 3 := by
    intro e0 he0
    have hC_sub : comp e0 ⊆ edges := Finset.filter_subset _ _
    have hC_eq : ∀ x, x ∈ comp e0 ↔ x ∈ edges ∧ Relation.ReflTransGen R e0 x :=
      fun x => Finset.mem_filter
    have hle7 : (comp e0).card ≤ 7 := by
      by_contra hlt
      have h8 : 8 ≤ (comp e0).card := by omega
      obtain ⟨S, hS_sub, hS_card, hU_le, _⟩ :=
        tight_component_inductive_subset edges (comp e0) h3 hC_sub e0 (hcomp_mem_self e0 he0) hC_eq 8 (by omega) h8
      have hgt := hav S (hS_sub.trans hC_sub) hS_card
      omega
    have hpos : 1 ≤ (comp e0).card := Finset.card_pos.mpr ⟨e0, hcomp_mem_self e0 he0⟩
    obtain ⟨S, hS_sub, hS_card, hU_le, hP_le⟩ :=
      tight_component_inductive_subset edges (comp e0) h3 hC_sub e0 (hcomp_mem_self e0 he0) hC_eq (comp e0).card hpos le_rfl
    have hSeq : S = comp e0 := Finset.eq_of_subset_of_card_le hS_sub (by omega)
    rw [hSeq] at hU_le hP_le
    exact ⟨hle7, hU_le, hP_le⟩
  let comps := edges.image comp
  have hcomps_disj : Set.PairwiseDisjoint (comps : Set (Finset (Finset (Fin n)))) id := by
    intro C1 hC1 C2 hC2 hne
    obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.mp hC2
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    have h1 := hcomp_eq_of_mem e1 he1 x (Finset.mem_filter.mp hx1).1 hx1
    have h2 := hcomp_eq_of_mem e2 he2 x (Finset.mem_filter.mp hx2).1 hx2
    exact hne (h1.trans h2.symm)
  have hcomps_union : comps.biUnion id = edges := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, comps, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨e, _, rfl⟩, hx⟩
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      exact ⟨comp x, ⟨x, hx, rfl⟩, hcomp_mem_self x hx⟩
  have htotal_edges : edges.card = ∑ C ∈ comps, C.card := by
    rw [← hcomps_union, Finset.card_biUnion hcomps_disj]
    rfl
  let comps_main := comps.filter (fun C =>
    3 * C.card ≤ 2 * (C.biUnion (fun e => e.powersetCard 2)).card)
  let comps_iso := comps.filter (fun C =>
    ¬ (3 * C.card ≤ 2 * (C.biUnion (fun e => e.powersetCard 2)).card))
  have hsplit : ∑ C ∈ comps, C.card =
      (∑ C ∈ comps_main, C.card) + (∑ C ∈ comps_iso, C.card) := by
    exact (Finset.sum_filter_add_sum_filter_not comps _ _).symm
  have hpair_disj : Set.PairwiseDisjoint
      (comps_main : Set (Finset (Finset (Fin n)))) (fun C => C.biUnion (fun e => e.powersetCard 2)) := by
    intro C1 hC1 C2 hC2 hne
    obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC1).1
    obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC2).1
    refine Finset.disjoint_left.mpr ?_
    intro p hp1 hp2
    obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp1
    obtain ⟨b, hb, hpb⟩ := Finset.mem_biUnion.mp hp2
    have hpa' := Finset.mem_powersetCard.mp hpa
    have hpb' := Finset.mem_powersetCard.mp hpb
    have hab : 2 ≤ (a ∩ b).card := by
      rw [← hpa'.2]
      exact Finset.card_le_card (Finset.subset_inter hpa'.1 hpb'.1)
    have hae : a ∈ edges := (Finset.mem_filter.mp ha).1
    have hbe : b ∈ edges := (Finset.mem_filter.mp hb).1
    have h1a : comp e1 = comp a := hcomp_eq_of_mem e1 he1 a hae ha
    have h2b : comp e2 = comp b := hcomp_eq_of_mem e2 he2 b hbe hb
    have hb_in_a : b ∈ comp a := Finset.mem_filter.mpr ⟨hbe, Relation.ReflTransGen.single ⟨hae, hbe, hab⟩⟩
    have hab_eq : comp a = comp b := hcomp_eq_of_mem a hae b hbe hb_in_a
    exact hne (h1a.trans (hab_eq.trans h2b.symm))
  have hmain_bound : 3 * ∑ C ∈ comps_main, C.card ≤ n * n := by
    calc
      3 * ∑ C ∈ comps_main, C.card
          = ∑ C ∈ comps_main, 3 * C.card := Finset.mul_sum _ _ _
      _ ≤ ∑ C ∈ comps_main, 2 * (C.biUnion (fun e => e.powersetCard 2)).card :=
            Finset.sum_le_sum (fun C hC => (Finset.mem_filter.mp hC).2)
      _ = 2 * ∑ C ∈ comps_main, (C.biUnion (fun e => e.powersetCard 2)).card :=
            (Finset.mul_sum _ _ _).symm
      _ = 2 * (comps_main.biUnion (fun C => C.biUnion (fun e => e.powersetCard 2))).card := by
            rw [Finset.card_biUnion hpair_disj]
      _ ≤ 2 * ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
            refine Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)
            intro p hp
            obtain ⟨C, _, hpC⟩ := Finset.mem_biUnion.mp hp
            obtain ⟨e, _, hpe⟩ := Finset.mem_biUnion.mp hpC
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hpe).2⟩
      _ = 2 * Nat.choose n 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ = n * (n - 1) := by
            rw [Nat.choose_two_right, mul_comm]
            have heven : 2 ∣ n * (n - 1) := by
              rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · exact ⟨k * (2 * k - 1), by ring⟩
              · exact ⟨(2 * k + 1) * k, by simp; ring⟩
            exact Nat.div_mul_cancel heven
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hiso_info : ∀ C ∈ comps_iso, C.card = 7 ∧
      5 ≤ (C.biUnion (fun e => e)).card ∧ (C.biUnion (fun e => e)).card ≤ 8 := by
    intro C hC
    have hCf := Finset.mem_filter.mp hC
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp hCf.1
    obtain ⟨hle7, hU_le, hP_le⟩ := hcomp_prop e0 he0
    have hC3 : ∀ e ∈ comp e0, e.card = 3 := fun e he => h3 e (Finset.mem_filter.mp he).1
    have hnot6 : ¬ (comp e0).card ≤ 6 := fun h6 => hCf.2 (shadow_bound_le_six (comp e0) hC3 hP_le h6)
    have h7 : (comp e0).card = 7 := by omega
    have hU5 : 5 ≤ ((comp e0).biUnion (fun e => e)).card := by
      by_contra hlt
      have hUle4 : ((comp e0).biUnion (fun e => e)).card ≤ 4 := by omega
      have hsub : comp e0 ⊆ ((comp e0).biUnion (fun e => e)).powersetCard 3 := fun e he =>
        Finset.mem_powersetCard.mpr ⟨fun z hz => Finset.mem_biUnion.mpr ⟨e, he, hz⟩, hC3 e he⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_powersetCard] at hle
      have hch : Nat.choose ((comp e0).biUnion (fun e => e)).card 3 ≤ 4 := by
        interval_cases ((comp e0).biUnion (fun e => e)).card <;> decide
      omega
    have hUle8 : ((comp e0).biUnion (fun e => e)).card ≤ 8 := by
      by_contra hgt
      have hUeq9 : ((comp e0).biUnion (fun e => e)).card = 9 := by omega
      exact hCf.2 (by omega)
    exact ⟨h7, hU5, hUle8⟩
  have hiso_vdisj : Set.PairwiseDisjoint
      (comps_iso : Set (Finset (Finset (Fin n)))) (fun C => C.biUnion (fun e => e)) := by
    intro C1 hC1 C2 hC2 hne
    have h1 := hiso_info C1 hC1
    have h2 := hiso_info C2 hC2
    have hdisjC : Disjoint C1 C2 :=
      hcomps_disj (Finset.mem_filter.mp hC1).1 (Finset.mem_filter.mp hC2).1 hne
    have hC1_sub : C1 ⊆ edges := by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC1).1
      exact Finset.filter_subset _ _
    have hC2_sub : C2 ⊆ edges := by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC2).1
      exact Finset.filter_subset _ _
    refine Finset.disjoint_left.mpr ?_
    intro v hv1 hv2
    obtain ⟨e, he2, hve⟩ := Finset.mem_biUnion.mp hv2
    have he_notin : e ∉ C1 := fun he1 => Finset.disjoint_left.mp hdisjC he1 he2
    have hchosen_sub : insert e C1 ⊆ edges := Finset.insert_subset (hC2_sub he2) hC1_sub
    have hchosen_card : (insert e C1).card = 8 := by
      rw [Finset.card_insert_of_notMem he_notin, h1.1]
    have hspan : (insert e C1).biUnion (fun x => x) ⊆ (C1.biUnion (fun x => x)) ∪ (e.erase v) := by
      intro w hw
      obtain ⟨x, hx, hwx⟩ := Finset.mem_biUnion.mp hw
      rw [Finset.mem_union]
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · by_cases hwv : w = v
        · left; subst hwv; exact hv1
        · right; exact Finset.mem_erase.mpr ⟨hwv, hwx⟩
      · left; exact Finset.mem_biUnion.mpr ⟨x, hx1, hwx⟩
    have hcard_le : ((insert e C1).biUnion (fun x => x)).card ≤ 10 := by
      have he3 := h3 e (hC2_sub he2)
      have her := Finset.card_erase_add_one hve
      calc
        ((insert e C1).biUnion (fun x => x)).card
            ≤ ((C1.biUnion (fun x => x)) ∪ (e.erase v)).card := Finset.card_le_card hspan
        _ ≤ (C1.biUnion (fun x => x)).card + (e.erase v).card := Finset.card_union_le _ _
        _ ≤ 8 + 2 := by omega
        _ = 10 := by omega
    have hgt := hav (insert e C1) hchosen_sub hchosen_card
    omega
  have hiso_bound : 5 * ∑ C ∈ comps_iso, C.card ≤ 7 * n := by
    have hsum7 : ∑ C ∈ comps_iso, C.card = 7 * comps_iso.card := by
      rw [Finset.sum_congr rfl (fun C hC => (hiso_info C hC).1), Finset.sum_const, smul_eq_mul, mul_comm]
    have h5n : 5 * comps_iso.card ≤ n := by
      calc
        5 * comps_iso.card
            = ∑ _C ∈ comps_iso, 5 := by simp [mul_comm]
        _ ≤ ∑ C ∈ comps_iso, (C.biUnion (fun e => e)).card :=
              Finset.sum_le_sum (fun C hC => (hiso_info C hC).2.1)
        _ = (comps_iso.biUnion (fun C => C.biUnion (fun e => e))).card := by
              rw [Finset.card_biUnion hiso_vdisj]
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    omega
  rw [htotal_edges, hsplit, mul_assoc 5 n n]
  omega

/-- Intermediate upper-bound range `1 / 4 < c ≤ 1 / 3` with the proved local link bound
(every edge shares at least two vertices with at most `7` edges, including itself). -/
def H1 : Prop :=
  ∀ c : ℝ, 1 / 4 < c → c ≤ 1 / 3 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ edges : Finset (Finset (Fin n)), (∀ e ∈ edges, e.card = 3) → AvoidsEightInTen edges →
      (∀ e ∈ edges, (edges.filter (fun e' => 2 ≤ (e ∩ e').card)).card ≤ 7) →
      (edges.card : ℝ) ≤ c * (n : ℝ) ^ 2

/-- Tight upper-bound range `3 / 16 < c ≤ 1 / 4` with the proved local link bound
(every edge shares at least two vertices with at most `7` edges, including itself). -/
def H2 : Prop :=
  ∀ c : ℝ, 3 / 16 < c → c ≤ 1 / 4 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ edges : Finset (Finset (Fin n)), (∀ e ∈ edges, e.card = 3) → AvoidsEightInTen edges →
      (∀ e ∈ edges, (edges.filter (fun e' => 2 ≤ (e ∩ e').card)).card ≤ 7) →
      (edges.card : ℝ) ≤ c * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_2506_01739_R1.H2 := by
  intro h1 h2 c hc
  by_cases hc13 : 1 / 3 < c
  · let N := Nat.ceil (21 / (15 * c - 5))
    refine ⟨N, fun n hn edges h3 hav => ?_⟩
    have hnat := fifteen_mul_card_le edges h3 hav
    have hreal : (15 : ℝ) * (edges.card : ℝ) ≤ 5 * (n : ℝ) ^ 2 + 21 * (n : ℝ) := by
      have : ((15 * edges.card : ℕ) : ℝ) ≤ ((5 * n * n + 21 * n : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at this
      linarith [sq (n : ℝ)]
    have hden : (0 : ℝ) < 15 * c - 5 := by linarith
    have hNle : 21 / (15 * c - 5) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    have h21 : 21 ≤ (15 * c - 5) * (n : ℝ) := (div_le_iff₀ hden).mp hNle |>.trans_eq (mul_comm _ _)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  · push Not at hc13
    by_cases hc14 : 1 / 4 < c
    · obtain ⟨N, hN⟩ := h1 c hc14 hc13
      exact ⟨N, fun n hn edges h3 hav =>
        hN n hn edges h3 hav (fun e he => local_link_le_seven edges h3 hav he)⟩
    · push Not at hc14
      obtain ⟨N, hN⟩ := h2 c hc hc14
      exact ⟨N, fun n hn edges h3 hav =>
        hN n hn edges h3 hav (fun e he => local_link_le_seven edges h3 hav he)⟩

end OMA.R_arxiv_2506_01739_R1_H2_R2
