import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2
import Mathlib

/-!
# Sharpened `p(G)`-stratified reduction of `R2.H2` (Written on the Wall II - Conjecture 40)

Discharges `p(G) = 1` unconditionally and splits minimal 2-connected non-bipartite counterexamples
to Conjecture 40 into three sharpened regimes (`p(G) = 2`, `p(G) = 3`, `p(G) ≥ 4`), establishing
properties absent from `R2.H2.R1`:

1. **Global tightness and vertex-deletion monotonicity (all `p(G) ≥ 2`):**
   - Exact equality `p(G) + b(G) = 2 f(G)`.
   - `p(G - v) ≤ p(G)` for every vertex `v`.
   - `p(G - o) = p(G) - 1` for every maximum induced bipartite subgraph `B` and every `o ∉ B`.
2. **`p(G) = 2` (`H1`):**
   - Every maximum induced bipartite subgraph `B = X ⊔ Y` is strictly balanced (`|X| = |Y|`),
     satisfies `f(G[B]) = f(G) = |X| + 1`, is traceable (`p(G[B]) = 1`), and has `p(G - o) = 1`
     for all `o ∉ B`.
   - Both sides `X` and `Y` satisfy the generalized Double Hall Property against **every**
     independent set `W` disjoint from that side, and every adjacent pair outside a side shares
     a common neighbour inside that side.
3. **`p(G) = 3` (`H2`):**
   - Exact extremal structure: `|X| = α(G) = f(G) - 1`, `|Y| = α(G) - 1 = f(G) - 2`,
     `b(G) = 2 α(G) - 1`, `f(G) = α(G) + 1`, and `p(G - o) = 2` for all `o ∉ B`.
   - The larger side `X` satisfies full generalized DHP and adjacent-pair common-neighbour
     obstructions against arbitrary independent sets / edges outside `X`, while `Y` satisfies
     deficiency-1 generalized DHP.
4. **`p(G) ≥ 4` (`H3`):**
   - Exact tightness, `p(G - o) = p(G) - 1` for all `o ∉ B`, `p(G - v) ≤ p(G)` for all `v`,
     imbalance bound `|X| + 2 ≤ |Y| + p(G)`, generalized DHP bound on arbitrary independent sets
     disjoint from `X`, and explicit short-cycle bound: for any `T` disjoint from `X` with
     `p(G) / 2 + 1 ≤ |T|`, `G[X ∪ T]` contains a cycle of length at most `2 |T|`.

-- Source: helper lemmas `pathCoverNumber_pos_of_nonempty`, `b_le_b_delete`, `b_add_two_le_two_f`,
-- `two_le_b_of_two_le_card`, `not_indep_of_pathCoverNumber_eq_one`, `cycle_two_distinct_neighbors`,
-- `isAcyclic_indep_union_leaves` adapted from
-- `reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.H2.R1.lean`.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H2_R2

open SimpleGraph

section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma card_le_forest (G : SimpleGraph V) (F : Finset V)
    (hF : (G.induce (F : Set V)).IsAcyclic) :
    F.card ≤ G.largestInducedForestSize := by
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨s, _, hs⟩ => hs ▸ Finset.card_le_univ s⟩
  · exact ⟨F, hF, rfl⟩

omit [DecidableEq V] in
private lemma card_le_bipartite (G : SimpleGraph V) (B : Finset V)
    (hB : (G.induce (B : Set V)).IsBipartite) :
    B.card ≤ G.largestInducedBipartiteSubgraphSize := by
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨s, _, hs⟩ => hs ▸ Finset.card_le_univ s⟩
  · exact ⟨B, hB, rfl⟩

private lemma exists_max_bipartite (G : SimpleGraph V) :
    ∃ B : Finset V, (G.induce (B : Set V)).IsBipartite ∧
      B.card = G.largestInducedBipartiteSubgraphSize := by
  have hne : { n | ∃ s : Finset V, (G.induce (s : Set V)).IsBipartite ∧ s.card = n }.Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
    exact ⟨fun _ => 0, by simp⟩
  have hbdd : BddAbove { n | ∃ s : Finset V, (G.induce (s : Set V)).IsBipartite ∧ s.card = n } :=
    ⟨Fintype.card V, fun n ⟨s, _, hs⟩ => hs ▸ Finset.card_le_univ s⟩
  exact Nat.sSup_mem hne hbdd

private lemma exists_min_path_cover {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) :
    ∃ P : Finset (Finset W), P.card = H.pathCoverNumber ∧ IsPathCover H P := by
  have hne : { k | ∃ P : Finset (Finset W), P.card = k ∧ IsPathCover H P }.Nonempty := by
    classical
    refine ⟨(Finset.univ.image (fun v : W => ({v} : Finset W))).card,
      Finset.univ.image (fun v : W => ({v} : Finset W)), rfl, ?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      obtain ⟨v1, _, rfl⟩ := Finset.mem_image.mp hs1
      obtain ⟨v2, _, rfl⟩ := Finset.mem_image.mp hs2
      have hv : v1 ≠ v2 := fun h => hne (by rw [h])
      exact Finset.disjoint_singleton.mpr hv
    · intro v _
      exact Finset.mem_biUnion.mpr ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v),
        Finset.mem_singleton_self v⟩
    · intro s hs
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  exact Nat.sInf_mem hne

/-- Lemma 1: deleting a vertex drops `pathCoverNumber` by at most 1. -/
private lemma p_le_delete_add_one (G : SimpleGraph V) (o : V) :
    G.pathCoverNumber ≤
      (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber + 1 := by
  let S : Set V := ((({o} : Finset V)ᶜ : Finset V) : Set V)
  let H := G.induce S
  obtain ⟨P, hPcard, hPdisj, hPcov, hPpath⟩ := exists_min_path_cover H
  let lift : Finset S → Finset V := fun s => s.image Subtype.val
  let P' : Finset (Finset V) := P.image lift
  have ho_not_lift : ∀ s : Finset S, o ∉ lift s := by
    intro s ho
    obtain ⟨x, _, hxv⟩ := Finset.mem_image.mp ho
    have hx : x.val ≠ o := by simpa [S] using x.prop
    exact hx hxv
  have hsingle_not_P' : ({o} : Finset V) ∉ P' := by
    intro hmem
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
    exact ho_not_lift s (hs.symm ▸ Finset.mem_singleton_self o)
  let Q : Finset (Finset V) := insert {o} P'
  have hQcov : IsPathCover G Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      rcases Finset.mem_insert.mp hs1 with rfl | hs1' <;>
        rcases Finset.mem_insert.mp hs2 with rfl | hs2'
      · exact absurd rfl hne
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2'
        exact Finset.disjoint_singleton_left.mpr (ho_not_lift t)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs1'
        exact Finset.disjoint_singleton_right.mpr (ho_not_lift t)
      · obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp hs1'
        obtain ⟨t2, ht2, rfl⟩ := Finset.mem_image.mp hs2'
        have htne : t1 ≠ t2 := fun h => hne (by rw [h])
        have hd := hPdisj t1 ht1 t2 ht2 htne
        rw [Finset.disjoint_left] at hd ⊢
        intro x hx1 hx2
        obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨y2, hy2, hy⟩ := Finset.mem_image.mp hx2
        have heq : y1 = y2 := Subtype.ext hy.symm
        exact hd hy1 (heq ▸ hy2)
    · intro v _
      by_cases hvo : v = o
      · subst hvo
        exact Finset.mem_biUnion.mpr ⟨{v}, Finset.mem_insert_self _ _, Finset.mem_singleton_self v⟩
      · have hvS : v ∈ S := by simp [S, hvo]
        have hmem := hPcov (Finset.mem_univ ⟨v, hvS⟩)
        obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.mp hmem
        exact Finset.mem_biUnion.mpr ⟨lift t,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift ht),
          Finset.mem_image_of_mem Subtype.val hvt⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact ⟨o, o, Walk.nil, Walk.IsPath.nil, by simp⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs'
        obtain ⟨u, v, p, hp, hpt⟩ := hPpath t ht
        let emb : H ↪g G := SimpleGraph.Embedding.induce S
        refine ⟨emb.toHom u, emb.toHom v, p.map emb.toHom,
          (Walk.isPath_map_iff_of_injective emb.injective).mpr hp, ?_⟩
        ext x
        simp only [lift, hpt, Finset.mem_image, List.mem_toFinset, Walk.support_map, List.mem_map]
        rfl
  have hle : G.pathCoverNumber ≤ Q.card :=
    Nat.sInf_le ⟨Q, rfl, hQcov⟩
  have hQcard : Q.card ≤ P.card + 1 := by
    rw [Finset.card_insert_of_notMem hsingle_not_P']
    exact Nat.add_le_add_right Finset.card_image_le 1
  change G.pathCoverNumber ≤ H.pathCoverNumber + 1
  omega

/-- Lemma 2: deleting a vertex drops `largestInducedBipartiteSubgraphSize` by at most 1. -/
private lemma b_le_delete_add_one (G : SimpleGraph V) (v : V) :
    G.largestInducedBipartiteSubgraphSize ≤
      (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedBipartiteSubgraphSize + 1 := by
  let S : Set V := ((({v} : Finset V)ᶜ : Finset V) : Set V)
  let H := G.induce S
  obtain ⟨B, hBbip, hBcard⟩ := exists_max_bipartite G
  let B' : Finset S := Finset.univ.filter (fun x : S => x.val ∈ B)
  have hB'bip : (H.induce (B' : Set S)).IsBipartite := by
    rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hBbip ⊢
    obtain ⟨c, hc⟩ := hBbip
    refine ⟨fun x => c x.val, ?_⟩
    intro x hx y hy hxy
    simp only [B', Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hc x.val hx y.val hy hxy
  have hB'card : B'.card = (B.erase v).card := by
    apply Finset.card_bij (fun (x : S) _ => x.val)
    · intro x hx
      simp only [B', Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hne : x.val ≠ v := by simpa [S] using x.prop
      exact Finset.mem_erase.mpr ⟨hne, hx⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      obtain ⟨hne, hyB⟩ := Finset.mem_erase.mp hy
      have hyS : y ∈ S := by simp [S, hne]
      exact ⟨⟨y, hyS⟩, by simp [B', hyB], rfl⟩
  have hle : B'.card ≤ H.largestInducedBipartiteSubgraphSize := card_le_bipartite H B' hB'bip
  have hBerase : B.card ≤ (B.erase v).card + 1 := by
    by_cases hv : v ∈ B
    · rw [Finset.card_erase_of_mem hv]
      have : 1 ≤ B.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    · rw [Finset.erase_eq_of_notMem hv]; omega
  change G.largestInducedBipartiteSubgraphSize ≤ H.largestInducedBipartiteSubgraphSize + 1
  omega

private lemma cycle_two_distinct_neighbors {W : Type*} {H : SimpleGraph W}
    {u : W} (c : H.Walk u u) (hc : c.IsCycle) :
    ∃ a b : W, a ≠ b ∧ H.Adj u a ∧ H.Adj u b ∧ a ∈ c.support ∧ b ∈ c.support := by
  have hlen : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ a _ h1 c1 =>
    have hlen1 : 2 ≤ c1.length := by simp at hlen; omega
    have hne_nil : ¬ c1.Nil := by
      intro hnil
      rw [← SimpleGraph.Walk.length_eq_zero_iff] at hnil
      omega
    let b := c1.penultimate
    have hbu : H.Adj b u := c1.adj_penultimate hne_nil
    have hba : a ≠ b := by
      cases c1 with
      | nil => simp at hlen1
      | @cons _ x _ h2 c2 =>
        cases c2 with
        | nil => simp at hlen1
        | @cons _ y _ h3 c3 =>
          have hnodup : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 c3))).support.tail.Nodup :=
            hc.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup
          intro heq
          have hb_mem : b ∈ (SimpleGraph.Walk.cons h3 c3).support := by
            show (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 c3)).penultimate ∈
              (SimpleGraph.Walk.cons h3 c3).support
            have hp : (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 c3)).penultimate =
                (SimpleGraph.Walk.cons h3 c3).penultimate := by
              cases c3 with
              | nil => simp [SimpleGraph.Walk.penultimate]
              | cons _ _ => simp [SimpleGraph.Walk.penultimate]
            rw [hp]
            exact SimpleGraph.Walk.getVert_mem_support (SimpleGraph.Walk.cons h3 c3) _
          have ha_not : a ∉ (SimpleGraph.Walk.cons h3 c3).support := by
            simpa [SimpleGraph.Walk.support_cons] using (List.nodup_cons.mp hnodup).1
          exact ha_not (heq ▸ hb_mem)
    refine ⟨a, b, hba, h1, hbu.symm, ?_, ?_⟩
    · simp [SimpleGraph.Walk.support_cons]
    · exact List.mem_cons_of_mem u (SimpleGraph.Walk.getVert_mem_support c1 _)

omit [Fintype V] in
private lemma isAcyclic_indep_union_leaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (I S : Finset V) (_hdisj : Disjoint I S)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (x₀ : V)
    (hdeg : ∀ x ∈ S, x ≠ x₀ → (I.filter (fun y => G.Adj x y)).card ≤ 1) :
    (G.induce ((I ∪ S : Finset V) : Set V)).IsAcyclic := by
  intro u c hc
  have hS_eq : ∀ w : ((I ∪ S : Finset V) : Set V), w ∈ c.support → w.val ∈ S → w.val = x₀ := by
    intro w hw hwS
    let cw := c.rotate w hw
    have hcw : cw.IsCycle := hc.rotate hw
    obtain ⟨a, b, hab, hwa, hwb, _, _⟩ := cycle_two_distinct_neighbors cw hcw
    by_contra hne
    have haI : a.val ∈ I := by
      rcases Finset.mem_union.mp a.prop with h | h
      · exact h
      · exact False.elim (hS w.val hwS a.val h hwa)
    have hbI : b.val ∈ I := by
      rcases Finset.mem_union.mp b.prop with h | h
      · exact h
      · exact False.elim (hS w.val hwS b.val h hwb)
    have hsub : ({a.val, b.val} : Finset V) ⊆ I.filter (fun y => G.Adj w.val y) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨haI, hwa⟩
      · exact Finset.mem_filter.mpr ⟨hbI, hwb⟩
    have h2 : 2 ≤ (I.filter (fun y => G.Adj w.val y)).card := by
      have hne_val : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      calc 2 = ({a.val, b.val} : Finset V).card := (Finset.card_pair hne_val).symm
        _ ≤ (I.filter (fun y => G.Adj w.val y)).card := Finset.card_le_card hsub
    have h1 := hdeg w.val hwS hne
    omega
  have hI_absurd : ∀ w : ((I ∪ S : Finset V) : Set V), w ∈ c.support → w.val ∈ I → False := by
    intro w hw hwI
    let cw := c.rotate w hw
    have hcw : cw.IsCycle := hc.rotate hw
    obtain ⟨a, b, hab, hwa, hwb, ha_mem, hb_mem⟩ := cycle_two_distinct_neighbors cw hcw
    have ha_c : a ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c w hw).mp ha_mem
    have hb_c : b ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c w hw).mp hb_mem
    have haS : a.val ∈ S := by
      rcases Finset.mem_union.mp a.prop with h | h
      · exact False.elim (hI w.val hwI a.val h hwa)
      · exact h
    have hbS : b.val ∈ S := by
      rcases Finset.mem_union.mp b.prop with h | h
      · exact False.elim (hI w.val hwI b.val h hwb)
      · exact h
    have ha_eq : a.val = x₀ := hS_eq a ha_c haS
    have hb_eq : b.val = x₀ := hS_eq b hb_c hbS
    exact hab (Subtype.ext (ha_eq.trans hb_eq.symm))
  rcases Finset.mem_union.mp u.prop with huI | huS
  · exact hI_absurd u (SimpleGraph.Walk.start_mem_support c) huI
  · obtain ⟨a, _, _, hua, _, ha_mem, _⟩ := cycle_two_distinct_neighbors c hc
    have haI : a.val ∈ I := by
      rcases Finset.mem_union.mp a.prop with h | h
      · exact h
      · exact False.elim (hS u.val huS a.val h hua)
    exact hI_absurd a ha_mem haI

/-- Lemma 3: generalized `D₂` bound (for arbitrary disjoint independent sets `X, W`, `W.Nonempty`). -/
private lemma gen_d2_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (X W : Finset V) (hdisj : Disjoint X W)
    (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hWind : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v)
    (hWne : W.Nonempty) :
    W.card + X.card ≤
      (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).card +
        G.largestInducedForestSize := by
  let Z := X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)
  show W.card + X.card ≤ Z.card + G.largestInducedForestSize
  have hZX : Z ⊆ X := Finset.filter_subset _ _
  by_cases hZ0 : Z = ∅
  · obtain ⟨w0, _⟩ := hWne
    have hacyc : (G.induce ((W ∪ X : Finset V) : Set V)).IsAcyclic := by
      apply isAcyclic_indep_union_leaves G W X hdisj.symm hWind hXind w0
      intro x hx _
      have hxZ : x ∉ Z := by simp [hZ0]
      simp only [Z, Finset.mem_filter, not_and, not_le] at hxZ
      have := hxZ hx
      omega
    have hle := card_le_forest G (W ∪ X) hacyc
    rw [Finset.card_union_of_disjoint hdisj.symm] at hle
    omega
  · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hZ0
    have hx0X : x0 ∈ X := hZX hx0
    let S := (X \ Z) ∪ {x0}
    have hSX : S ⊆ X := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_sdiff.mp h).1
      · rw [Finset.mem_singleton.mp h]; exact hx0X
    have hdisjWS : Disjoint W S := Disjoint.mono_right hSX hdisj.symm
    have hSind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := fun u hu v hv => hXind u (hSX hu) v (hSX hv)
    have hacyc : (G.induce ((W ∪ S : Finset V) : Set V)).IsAcyclic := by
      apply isAcyclic_indep_union_leaves G W S hdisjWS hWind hSind x0
      intro x hx hne
      have hxXZ : x ∈ X \ Z := by
        rcases Finset.mem_union.mp hx with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h) hne
      have hxX := (Finset.mem_sdiff.mp hxXZ).1
      have hxnotZ := (Finset.mem_sdiff.mp hxXZ).2
      simp only [Z, Finset.mem_filter, not_and, not_le] at hxnotZ
      have := hxnotZ hxX
      omega
    have hle := card_le_forest G (W ∪ S) hacyc
    have hx0not : x0 ∉ X \ Z := fun h => (Finset.mem_sdiff.mp h).2 hx0
    have hScard : S.card = X.card - Z.card + 1 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hx0not),
        Finset.card_singleton, Finset.card_sdiff_of_subset hZX]
    have hZleX : Z.card ≤ X.card := Finset.card_le_card hZX
    rw [Finset.card_union_of_disjoint hdisjWS, hScard] at hle
    omega

/-- Lemma 3b: sharper `+1` version when the filtered set `Z` is nonempty. -/
private lemma gen_d2_bound_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (X W : Finset V) (hdisj : Disjoint X W)
    (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hWind : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v)
    (hZne : (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).Nonempty) :
    W.card + X.card + 1 ≤
      (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).card +
        G.largestInducedForestSize := by
  let Z := X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)
  show W.card + X.card + 1 ≤ Z.card + G.largestInducedForestSize
  have hZX : Z ⊆ X := Finset.filter_subset _ _
  obtain ⟨x0, hx0⟩ := hZne
  have hx0X : x0 ∈ X := hZX hx0
  let S := (X \ Z) ∪ {x0}
  have hSX : S ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_sdiff.mp h).1
    · rw [Finset.mem_singleton.mp h]; exact hx0X
  have hdisjWS : Disjoint W S := Disjoint.mono_right hSX hdisj.symm
  have hSind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := fun u hu v hv => hXind u (hSX hu) v (hSX hv)
  have hacyc : (G.induce ((W ∪ S : Finset V) : Set V)).IsAcyclic := by
    apply isAcyclic_indep_union_leaves G W S hdisjWS hWind hSind x0
    intro x hx hne
    have hxXZ : x ∈ X \ Z := by
      rcases Finset.mem_union.mp hx with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.mp h) hne
    have hxX := (Finset.mem_sdiff.mp hxXZ).1
    have hxnotZ := (Finset.mem_sdiff.mp hxXZ).2
    simp only [Z, Finset.mem_filter, not_and, not_le] at hxnotZ
    have := hxnotZ hxX
    omega
  have hle := card_le_forest G (W ∪ S) hacyc
  have hx0not : x0 ∉ X \ Z := fun h => (Finset.mem_sdiff.mp h).2 hx0
  have hScard : S.card = X.card - Z.card + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hx0not),
      Finset.card_singleton, Finset.card_sdiff_of_subset hZX]
  have hZleX : Z.card ≤ X.card := Finset.card_le_card hZX
  rw [Finset.card_union_of_disjoint hdisjWS, hScard] at hle
  omega

/-- Lemma 4: when `f(G) = |X| + 1` for an independent set `X`, every edge outside `X` has a common
neighbour in `X`. -/
private lemma adj_common_neighbor_of_f_eq_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hf : G.largestInducedForestSize = X.card + 1)
    (u v : V) (hu : u ∉ X) (hv : v ∉ X) (huv : G.Adj u v) :
    ∃ x ∈ X, G.Adj x u ∧ G.Adj x v := by
  by_contra hno
  push Not at hno
  let F : Finset V := X ∪ {u, v}
  have hacyc : (G.induce (F : Set V)).IsAcyclic := by
    intro w c hc
    have hnoX : ∀ x : (F : Set V), x ∈ c.support → x.val ∈ X → False := by
      intro x hx hxX
      let cx := c.rotate x hx
      have hcx : cx.IsCycle := hc.rotate hx
      obtain ⟨a, b, hab, hxa, hxb, _, _⟩ := cycle_two_distinct_neighbors cx hcx
      have ha_uv : a.val = u ∨ a.val = v := by
        rcases Finset.mem_union.mp a.prop with haX | haUV
        · exact False.elim (hXind x.val hxX a.val haX hxa)
        · simpa using haUV
      have hb_uv : b.val = u ∨ b.val = v := by
        rcases Finset.mem_union.mp b.prop with hbX | hbUV
        · exact False.elim (hXind x.val hxX b.val hbX hxb)
        · simpa using hbUV
      rcases ha_uv with ha' | ha' <;> rcases hb_uv with hb' | hb'
      · exact hab (Subtype.ext (ha'.trans hb'.symm))
      · exact hno x.val hxX (ha' ▸ hxa) (hb' ▸ hxb)
      · exact hno x.val hxX (hb' ▸ hxb) (ha' ▸ hxa)
      · exact hab (Subtype.ext (ha'.trans hb'.symm))
    have hsub : c.support.tail.toFinset ⊆ (Finset.univ.filter (fun z : (F : Set V) => z.val = u ∨ z.val = v)) := by
      intro z hz
      rw [List.mem_toFinset] at hz
      have hzc : z ∈ c.support := List.mem_of_mem_tail hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
      rcases Finset.mem_union.mp z.prop with hzX | hzUV
      · exact False.elim (hnoX z hzc hzX)
      · simpa using hzUV
    have hcard_tail : c.support.tail.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
      omega
    have hcard_uv : (Finset.univ.filter (fun z : (F : Set V) => z.val = u ∨ z.val = v)).card ≤ 2 := by
      have himg : (Finset.univ.filter (fun z : (F : Set V) => z.val = u ∨ z.val = v)).image Subtype.val ⊆ {u, v} := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simpa using hz
      have h1 := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at h1
      exact h1.trans (Finset.card_le_two)
    have hle := Finset.card_le_card hsub
    have h3 := hc.three_le_length
    omega
  have hdisj : Disjoint X {u, v} := by
    rw [Finset.disjoint_right]
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hle := card_le_forest G F hacyc
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv.ne] at hle
  omega

/-- Lemma 5: if `f(G) < |X| + |T|` for disjoint `X, T` with `X` independent, then `G[X ∪ T]`
contains a cycle of length at most `2 * |T|`. -/
private lemma short_cycle_of_card_gt_f (G : SimpleGraph V) (X T : Finset V)
    (hdisj : Disjoint X T)
    (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hgt : G.largestInducedForestSize < X.card + T.card) :
    ∃ (u : ((X ∪ T : Finset V) : Set V)) (c : (G.induce ((X ∪ T : Finset V) : Set V)).Walk u u),
      c.IsCycle ∧ c.length ≤ 2 * T.card := by
  have hnot : ¬ (G.induce ((X ∪ T : Finset V) : Set V)).IsAcyclic := by
    intro hacyc
    have hle := card_le_forest G (X ∪ T) hacyc
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  unfold SimpleGraph.IsAcyclic at hnot
  push Not at hnot
  obtain ⟨u, c, hc⟩ := hnot
  refine ⟨u, c, hc, ?_⟩
  have hlen_pos : 0 < c.length := lt_of_lt_of_le (by norm_num) hc.three_le_length
  let f : Fin c.length → ((X ∪ T : Finset V) : Set V) := fun i => c.getVert i.val
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : i.val < c.length := i.isLt
    have hj : j.val < c.length := j.isLt
    -- Map `i` to `i + 1` in `c.support.tail` (wait: simpler, use `c.support` indices in `1..c.length` or rotate!)
    -- Actually, `c.support.tail[i] = c.getVert (i + 1)`, and `c.getVert c.length = u = c.getVert 0`!
    let g : Fin c.length → ((X ∪ T : Finset V) : Set V) := fun k => c.getVert (k.val + 1)
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have hg_get : ∀ k : Fin c.length, g k = c.support.tail[k.val]'(by omega) := by
      intro k
      have hk1 : k.val + 1 < c.support.length := by rw [Walk.length_support]; omega
      show c.getVert (k.val + 1) = c.support.tail[k.val]'(by omega)
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem c (by omega)]
    have hg_inj : Function.Injective g := by
      intro a b hab
      rw [hg_get a, hg_get b] at hab
      have h := List.nodup_iff_injective_getElem.mp hc.support_nodup
        (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab
      exact Fin.ext (by simpa using congrArg Fin.val h)
    -- `f i = g ((i + c.length - 1) % c.length)`
    let shift : Fin c.length → Fin c.length := fun k =>
      ⟨(k.val + (c.length - 1)) % c.length, Nat.mod_lt _ hlen_pos⟩
    have hfg : ∀ k : Fin c.length, f k = g (shift k) := by
      intro k
      show c.getVert k.val = c.getVert ((k.val + (c.length - 1)) % c.length + 1)
      by_cases hk0 : k.val = 0
      · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega),
          show c.length - 1 + 1 = c.length by omega, Walk.getVert_zero, Walk.getVert_length]
      · have hmod : (k.val + (c.length - 1)) % c.length = k.val - 1 := by
          have heq : k.val + (c.length - 1) = (k.val - 1) + c.length := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show k.val - 1 + 1 = k.val by omega]
    have hshift_inj : Function.Injective shift := by
      intro a b hab
      have hval := congrArg Fin.val hab
      have ha := a.isLt
      have hb := b.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · have h1 : (a.val + (c.length - 1)) % c.length = c.length - 1 := by
          rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.val + (c.length - 1)) % c.length = b.val - 1 := by
          rw [show b.val + (c.length - 1) = (b.val - 1) + c.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        dsimp [shift] at hval; omega
      · have h1 : (a.val + (c.length - 1)) % c.length = a.val - 1 := by
          rw [show a.val + (c.length - 1) = (a.val - 1) + c.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.val + (c.length - 1)) % c.length = c.length - 1 := by
          rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega)]
        dsimp [shift] at hval; omega
      · have h1 : (a.val + (c.length - 1)) % c.length = a.val - 1 := by
          rw [show a.val + (c.length - 1) = (a.val - 1) + c.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.val + (c.length - 1)) % c.length = b.val - 1 := by
          rw [show b.val + (c.length - 1) = (b.val - 1) + c.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        dsimp [shift] at hval; exact Fin.ext (by omega)
    rw [hfg i, hfg j] at hij
    exact hshift_inj (hg_inj hij)
  let IX : Finset (Fin c.length) := Finset.univ.filter (fun i => (f i).val ∈ X)
  let IT : Finset (Fin c.length) := Finset.univ.filter (fun i => (f i).val ∈ T)
  have hpart : IX.card + IT.card = c.length := by
    have hunion : IX ∪ IT = Finset.univ := by
      ext i
      simp only [IX, IT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.mem_union.mp (f i).prop
    have hdisjI : Disjoint IX IT := by
      rw [Finset.disjoint_left]
      intro i hiX hiT
      simp only [IX, IT, Finset.mem_filter, Finset.mem_univ, true_and] at hiX hiT
      exact Finset.disjoint_left.mp hdisj hiX hiT
    rw [← Finset.card_union_of_disjoint hdisjI, hunion, Finset.card_fin]
  have hnext_adj : ∀ i : Fin c.length,
      G.Adj (f i).val (f ⟨(i.val + 1) % c.length, Nat.mod_lt _ hlen_pos⟩).val := by
    intro i
    have hi := i.isLt
    have hadj : (G.induce ((X ∪ T : Finset V) : Set V)).Adj (c.getVert i.val) (c.getVert (i.val + 1)) :=
      Walk.adj_getVert_succ c hi
    by_cases hlast : i.val + 1 = c.length
    · have hmod : (i.val + 1) % c.length = 0 := by rw [hlast, Nat.mod_self]
      show G.Adj (c.getVert i.val).val (c.getVert ((i.val + 1) % c.length)).val
      rw [hmod, Walk.getVert_zero]
      have hlast_val : (c.getVert (i.val + 1)).val = u.val :=
        congrArg Subtype.val (by rw [hlast, Walk.getVert_length])
      have hadj' : G.Adj (c.getVert i.val).val (c.getVert (i.val + 1)).val := hadj
      rwa [hlast_val] at hadj'
    · have hmod : (i.val + 1) % c.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      show G.Adj (c.getVert i.val).val (c.getVert ((i.val + 1) % c.length)).val
      rw [hmod]
      simpa [SimpleGraph.induce_adj] using hadj
  have hIX_le_IT : IX.card ≤ IT.card := by
    let nxt : Fin c.length → Fin c.length := fun i => ⟨(i.val + 1) % c.length, Nat.mod_lt _ hlen_pos⟩
    apply Finset.card_le_card_of_injOn nxt
    · intro i hi
      simp only [IX, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [IT, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp (f (nxt i)).prop with hX | hT
      · exact False.elim (hXind _ hi _ hX (hnext_adj i))
      · exact hT
    · intro a _ b _ hab
      have hval := congrArg Fin.val hab
      dsimp [nxt] at hval
      have ha := a.isLt
      have hb := b.isLt
      by_cases h1 : a.val + 1 = c.length <;> by_cases h2 : b.val + 1 = c.length
      · exact Fin.ext (by omega)
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        exact Fin.ext (by omega)
  have hIT_le_T : IT.card ≤ T.card := by
    have hsub : IT.image (fun i => (f i).val) ⊆ T := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hi).2
    have hle := Finset.card_le_card hsub
    have hinj : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp hf_inj
    rw [Finset.card_image_of_injective _ hinj] at hle
    exact hle
  omega

private lemma pathCoverNumber_pos_of_nonempty {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hW : Nonempty W) : 1 ≤ H.pathCoverNumber := by
  classical
  have hex : ∃ P : Finset (Finset W), H.IsPathCover P := by
    refine ⟨Finset.univ.image (fun v : W => ({v} : Finset W)), ?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      rcases Finset.mem_image.mp hs1 with ⟨v1, _, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨v2, _, rfl⟩
      rw [Finset.disjoint_singleton]
      intro heq
      exact hne (by subst heq; rfl)
    · intro v _
      rw [Finset.mem_biUnion]
      exact ⟨{v}, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, Finset.mem_singleton_self v⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨v, _, rfl⟩
      exact ⟨v, v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  have hne : ({ k | ∃ P : Finset (Finset W), P.card = k ∧ H.IsPathCover P }).Nonempty := by
    rcases hex with ⟨P, hP⟩
    exact ⟨P.card, P, rfl, hP⟩
  obtain ⟨P, hPcard, hP⟩ := Nat.sInf_mem hne
  change 1 ≤ sInf { k | ∃ P : Finset (Finset W), P.card = k ∧ H.IsPathCover P }
  rw [← hPcard]
  obtain ⟨w⟩ := hW
  have hw := hP.2.1 (Finset.mem_univ w)
  rw [Finset.mem_biUnion] at hw
  rcases hw with ⟨s, hs, _⟩
  exact Finset.one_le_card.mpr ⟨s, hs⟩

private lemma b_le_b_delete (G : SimpleGraph V) (B : Finset V) (o : V)
    (hB : (G.induce (B : Set V)).IsBipartite) (ho : o ∉ B) :
    B.card ≤ (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).largestInducedBipartiteSubgraphSize := by
  classical
  let W := (({o} : Finset V)ᶜ : Finset V)
  let H := G.induce (W : Set V)
  let B' : Finset (W : Set V) := Finset.univ.filter (fun x : (W : Set V) => x.val ∈ B)
  have hcard : B'.card = B.card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x1 _ x2 _ h; exact Subtype.ext h
    · intro b hb
      have hbo : b ∈ W := by
        simp only [W, Finset.mem_compl, Finset.mem_singleton]
        exact fun h => ho (h ▸ hb)
      exact ⟨⟨b, hbo⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  have hbip' : (H.induce (B' : Set (W : Set V))).IsBipartite := by
    rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hB ⊢
    rcases hB with ⟨c, hc⟩
    refine ⟨fun x => c x.val, ?_⟩
    intro u hu v hv huv
    exact hc u.val (Finset.mem_filter.mp hu).2 v.val (Finset.mem_filter.mp hv).2 huv
  rw [← hcard]
  unfold SimpleGraph.largestInducedBipartiteSubgraphSize
  apply le_csSup
  · exact ⟨Fintype.card (W : Set V), fun n ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩
  · exact ⟨B', hbip', rfl⟩

/-- Unconditional lower bound `b(G) + 2 ≤ 2 f(G)` for any graph with `2 ≤ b(G)`. -/
private lemma b_add_two_le_two_f (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb2 : 2 ≤ G.largestInducedBipartiteSubgraphSize) :
    G.largestInducedBipartiteSubgraphSize + 2 ≤ 2 * G.largestInducedForestSize := by
  obtain ⟨B, hB, hBcard⟩ := exists_max_bipartite G
  rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hB
  rcases hB with ⟨c, hc⟩
  let X := B.filter (fun v => c v = 0)
  let Y := B.filter (fun v => c v = 1)
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    have h0 := (Finset.mem_filter.mp hvX).2
    have h1 := (Finset.mem_filter.mp hvY).2
    rw [h0] at h1; exact absurd h1 (by decide)
  have hunion : X ∪ Y = B := by
    ext v
    simp only [X, Y, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      match c v with
      | ⟨0, _⟩ => exact Or.inl ⟨hv, rfl⟩
      | ⟨1, _⟩ => exact Or.inr ⟨hv, rfl⟩
  have hsum : X.card + Y.card = B.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := by
    intro u hu v hv hadj
    exact hc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v := by
    intro u hu v hv hadj
    exact hc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have isAcyclic_indep : ∀ (I : Finset V), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      (G.induce (I : Set V)).IsAcyclic := by
    intro I hI u c hc
    have hlen := hc.three_le_length
    cases c with
    | nil => simp at hlen
    | @cons _ w _ hadj _ => exact hI u.val u.prop w.val w.prop hadj
  by_cases hX0 : X = ∅
  · have hYB : Y = B := by rw [← hunion, hX0, Finset.empty_union]
    have hf := card_le_forest G B (isAcyclic_indep B (hYB ▸ hYind))
    omega
  · by_cases hY0 : Y = ∅
    · have hXB : X = B := by rw [← hunion, hY0, Finset.union_empty]
      have hf := card_le_forest G B (isAcyclic_indep B (hXB ▸ hXind))
      omega
    · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
      obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hY0
      have hF1 : (G.induce ((X ∪ {y0} : Finset V) : Set V)).IsAcyclic :=
        isAcyclic_indep_union_leaves G X {y0}
          (Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj hy0))
          hXind
          (fun u hu v hv hadj => by
            rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact G.ne_of_adj hadj rfl)
          y0
          (fun x hx hne => by rw [Finset.mem_singleton] at hx; exact absurd hx hne)
      have hF2 : (G.induce ((Y ∪ {x0} : Finset V) : Set V)).IsAcyclic :=
        isAcyclic_indep_union_leaves G Y {x0}
          (Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp hdisj hx0))
          hYind
          (fun u hu v hv hadj => by
            rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact G.ne_of_adj hadj rfl)
          x0
          (fun x hx hne => by rw [Finset.mem_singleton] at hx; exact absurd hx hne)
      have hc1 : X.card + 1 ≤ G.largestInducedForestSize := by
        have h := card_le_forest G (X ∪ {y0}) hF1
        rwa [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj hy0)),
          Finset.card_singleton] at h
      have hc2 : Y.card + 1 ≤ G.largestInducedForestSize := by
        have h := card_le_forest G (Y ∪ {x0}) hF2
        rwa [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp hdisj hx0)),
          Finset.card_singleton] at h
      omega

/-- Any graph with at least 2 vertices has `2 ≤ b(G)`. -/
private lemma two_le_b_of_two_le_card (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    2 ≤ G.largestInducedBipartiteSubgraphSize := by
  classical
  have h1 : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
  obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp h1
  have hbip : (G.induce (({u, v} : Finset V) : Set V)).IsBipartite := by
    rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
    refine ⟨fun x => if x = u then 0 else 1, ?_⟩
    intro a ha b hb hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (G.ne_of_adj hadj rfl)
    · simp [huv.symm]
    · simp [huv.symm]
    · exact False.elim (G.ne_of_adj hadj rfl)
  have h := card_le_bipartite G {u, v} hbip
  rwa [Finset.card_pair huv] at h

omit [Fintype V] in
/-- An edgeless induced subgraph on at least two vertices cannot have path cover number 1. -/
private lemma not_indep_of_pathCoverNumber_eq_one (G : SimpleGraph V) (B : Finset V)
    (hB2 : 2 ≤ B.card) (hBind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hp1 : (G.induce (B : Set V)).pathCoverNumber = 1) : False := by
  classical
  let H := G.induce (B : Set V)
  have hne : ({ k | ∃ P : Finset (Finset (B : Set V)), P.card = k ∧ H.IsPathCover P }).Nonempty := by
    refine ⟨(Finset.univ.image (fun x : (B : Set V) => ({x} : Finset (B : Set V)))).card,
      Finset.univ.image (fun x : (B : Set V) => ({x} : Finset (B : Set V))), rfl, ?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      rcases Finset.mem_image.mp hs1 with ⟨x1, _, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨x2, _, rfl⟩
      rw [Finset.disjoint_singleton]
      exact fun heq => hne (by subst heq; rfl)
    · intro x _
      rw [Finset.mem_biUnion]
      exact ⟨{x}, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, Finset.mem_singleton_self x⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
      exact ⟨x, x, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  obtain ⟨P, hPcard, hP⟩ := Nat.sInf_mem hne
  change H.pathCoverNumber = 1 at hp1
  unfold SimpleGraph.pathCoverNumber at hp1
  rw [hp1] at hPcard
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hPcard
  obtain ⟨u, v, q, _, hs⟩ := hP.2.2 s (Finset.mem_singleton_self s)
  have hqnil : s.card = 1 := by
    cases q with
    | nil => simp [hs]
    | @cons _ w _ hadj _ => exact False.elim (hBind u.val u.prop w.val w.prop hadj)
  have hcov : (Finset.univ : Finset (B : Set V)).card ≤ s.card := by
    have hsub : (Finset.univ : Finset (B : Set V)) ⊆ s := by
      intro x hx
      have hmem := hP.2.1 hx
      simpa using hmem
    exact Finset.card_le_card hsub
  have hcardB : (Finset.univ : Finset (B : Set V)).card = B.card := by
    simp
  omega

omit [DecidableEq V] in
private lemma f_induce_le (G : SimpleGraph V) (B : Finset V) :
    (G.induce (B : Set V)).largestInducedForestSize ≤ G.largestInducedForestSize := by
  classical
  have hne : ({ n | ∃ s : Finset (B : Set V),
      ((G.induce (B : Set V)).induce (s : Set (B : Set V))).IsAcyclic ∧ s.card = n }).Nonempty :=
    ⟨0, ∅, fun u c hc => by
      have := hc.three_le_length
      cases c with
      | nil => simp at this
      | cons _ _ => exact absurd u.prop (by simp), rfl⟩
  have hbdd : BddAbove { n | ∃ s : Finset (B : Set V),
      ((G.induce (B : Set V)).induce (s : Set (B : Set V))).IsAcyclic ∧ s.card = n } :=
    ⟨Fintype.card (B : Set V), fun n ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩
  obtain ⟨s, hs, hsc⟩ := Nat.sSup_mem hne hbdd
  let s' : Finset V := s.image Subtype.val
  have hcard : s'.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hacyc : (G.induce (s' : Set V)).IsAcyclic := by
    intro u c hc
    have hmem : ∀ w : (s' : Set V), ∃ hw : w.val ∈ B, (⟨w.val, hw⟩ : (B : Set V)) ∈ s := by
      intro w
      obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp w.prop
      refine ⟨hxv ▸ x.prop, ?_⟩
      convert hx using 1
      exact Subtype.ext hxv.symm
    let φ : (G.induce (s' : Set V)) ↪g ((G.induce (B : Set V)).induce (s : Set (B : Set V))) :=
      { toFun := fun w => ⟨⟨w.val, (hmem w).1⟩, (hmem w).2⟩
        inj' := fun a b h => Subtype.ext (congrArg (fun z => z.val.val) h)
        map_rel_iff' := by intro a b; rfl }
    exact hs (c.map φ.toHom) (hc.map φ.injective)
  calc (G.induce (B : Set V)).largestInducedForestSize
      = s.card := hsc.symm
    _ = s'.card := hcard.symm
    _ ≤ G.largestInducedForestSize := card_le_forest G s' hacyc

private lemma connected_of_pathCoverNumber_eq_one {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hW : Nonempty W) (hp : H.pathCoverNumber = 1) : H.Connected := by
  classical
  obtain ⟨P, hPcard, hP⟩ := exists_min_path_cover H
  rw [hp] at hPcard
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hPcard
  obtain ⟨u, v, q, _, hs⟩ := hP.2.2 s (Finset.mem_singleton_self s)
  have hall : ∀ w : W, w ∈ q.support := by
    intro w
    have hw := hP.2.1 (Finset.mem_univ w)
    rw [hs] at hw
    simpa [Finset.mem_biUnion, Finset.mem_singleton] using hw
  exact ⟨fun a b => (q.takeUntil a (hall a)).reachable.symm.trans
    (q.takeUntil b (hall b)).reachable⟩

private lemma exists_outside_of_not_isBipartite (G : SimpleGraph V) (B : Finset V)
    (hBip : (G.induce (B : Set V)).IsBipartite) (hnb : ¬ G.IsBipartite) :
    ∃ o : V, o ∉ B := by
  by_contra h
  push Not at h
  rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hBip
  rcases hBip with ⟨c, hc⟩
  exact hnb ⟨SimpleGraph.Coloring.mk c (fun {u v} huv => hc u (h u) v (h v) huv)⟩

omit [Fintype V] in
private lemma exists_bipartition (G : SimpleGraph V) (B : Finset V)
    (hBip : (G.induce (B : Set V)).IsBipartite) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = B ∧
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) := by
  classical
  rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hBip
  rcases hBip with ⟨c, hc⟩
  let X := B.filter (fun v => c v = 0)
  let Y := B.filter (fun v => c v = 1)
  refine ⟨X, Y, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvX hvY
    have h0 := (Finset.mem_filter.mp hvX).2
    have h1 := (Finset.mem_filter.mp hvY).2
    rw [h0] at h1; exact absurd h1 (by decide)
  · ext v
    simp only [X, Y, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      match c v with
      | ⟨0, _⟩ => exact Or.inl ⟨hv, rfl⟩
      | ⟨1, _⟩ => exact Or.inr ⟨hv, rfl⟩
  · intro u hu v hv hadj
    exact hc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · intro u hu v hv hadj
    exact hc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

omit [Fintype V] in
private lemma isBipartite_of_bipartition (G : SimpleGraph V) (B X Y : Finset V)
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = B)
    (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) :
    (G.induce (B : Set V)).IsBipartite := by
  classical
  rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
  refine ⟨fun v => if v ∈ X then 0 else 1, ?_⟩
  intro u hu v hv hadj
  rw [← hunion, Finset.mem_union] at hu hv
  rcases hu with huX | huY <;> rcases hv with hvX | hvY
  · exact False.elim (hXind u huX v hvX hadj)
  · have hvnotX : v ∉ X := Finset.disjoint_right.mp hdisj hvY
    simp [huX, hvnotX]
  · have hunotX : u ∉ X := Finset.disjoint_right.mp hdisj huY
    simp [hunotX, hvX]
  · exact False.elim (hYind u huY v hvY hadj)

private lemma indep_add_one_le_forest_of_nonbip (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnb : ¬ G.IsBipartite) (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    I.card + 1 ≤ G.largestInducedForestSize := by
  have hex : ∃ o : V, o ∉ I := by
    by_contra h; push Not at h
    exact hnb ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2))
      (fun {u v} huv => absurd huv (hI u (h u) v (h v)))⟩
  obtain ⟨o, ho⟩ := hex
  have hdisj : Disjoint I ({o} : Finset V) := Finset.disjoint_singleton_right.mpr ho
  have hacyc : (G.induce ((I ∪ {o} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_indep_union_leaves G I {o} hdisj hI
      (fun u hu v hv hadj => by
        rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact G.ne_of_adj hadj rfl)
      o (fun x hx hne => by rw [Finset.mem_singleton] at hx; exact absurd hx hne)
  have hle := card_le_forest G (I ∪ {o}) hacyc
  rwa [Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at hle

private lemma star_le_forest (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (hdisj : Disjoint X Y)
    (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) (hYne : Y.Nonempty) :
    X.card + 1 ≤ G.largestInducedForestSize := by
  obtain ⟨y0, hy0⟩ := hYne
  have hdisj' : Disjoint X ({y0} : Finset V) :=
    Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj hy0)
  have hacyc : (G.induce ((X ∪ {y0} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_indep_union_leaves G X {y0} hdisj' hXind
      (fun u hu v hv hadj => by
        rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact G.ne_of_adj hadj rfl)
      y0 (fun x hx hne => by rw [Finset.mem_singleton] at hx; exact absurd hx hne)
  have hle := card_le_forest G (X ∪ {y0}) hacyc
  rwa [Finset.card_union_of_disjoint hdisj', Finset.card_singleton] at hle

end

/-- Sharpened `p(G) = 2` branch of `R2.H2`: exact tightness `b(G) + 2 = 2 f(G)`, balanced
maximum induced bipartite cores `B = X ⊔ Y` with `f(G[B]) = f(G) = |X| + 1`, `p(G[B]) = 1`,
`p(G - o) = 1` for all `o ∉ B`, two-sided generalized DHP and adjacent-pair common-neighbour
obstructions, and `p(G - v) ≤ 2` for all `v`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    5 ≤ Fintype.card V → G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) → ¬ G.IsBipartite →
    G.pathCoverNumber = 2 → 4 ≤ G.largestInducedBipartiteSubgraphSize →
    G.largestInducedBipartiteSubgraphSize + 2 = 2 * G.largestInducedForestSize →
    (∀ S : Finset V, Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < 2 + S.card) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber ≤ 2 ∧
      (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedForestSize =
        G.largestInducedForestSize) →
    (∀ a b : V, G.Adj a b →
      G.largestInducedForestSize < (G.deleteEdges {s(a, b)}).largestInducedForestSize) →
    (∀ (B X Y : Finset V), B.card = G.largestInducedBipartiteSubgraphSize →
      Disjoint X Y → X ∪ Y = B →
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
      X.card = Y.card ∧ 2 ≤ X.card ∧ G.largestInducedForestSize = X.card + 1 ∧
      (G.induce (B : Set V)).pathCoverNumber = 1 ∧
      (G.induce (B : Set V)).largestInducedForestSize = G.largestInducedForestSize ∧
      (∀ o : V, o ∉ B → (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber = 1) ∧
      (∀ W : Finset V, Disjoint X W → (∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v) → 2 ≤ W.card →
        W.card ≤ (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).card) ∧
      (∀ W : Finset V, Disjoint Y W → (∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v) → 2 ≤ W.card →
        W.card ≤ (Y.filter (fun y => 2 ≤ (W.filter (fun x => G.Adj y x)).card)).card) ∧
      (∀ u v : V, u ∉ X → v ∉ X → G.Adj u v → ∃ x ∈ X, G.Adj x u ∧ G.Adj x v) ∧
      (∀ u v : V, u ∉ Y → v ∉ Y → G.Adj u v → ∃ y ∈ Y, G.Adj y u ∧ G.Adj y v)) →
    2 + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

/-- Sharpened `p(G) = 3` branch of `R2.H2`: exact tightness `b(G) + 3 = 2 f(G)`, every maximum
induced bipartite core `B = X ⊔ Y` with `|Y| ≤ |X|` satisfies `|Y| + 1 = |X|`, `f(G) = |X| + 1`,
`α(G) = |X|`, full generalized DHP and adjacent-pair common-neighbour obstructions on `X`,
deficiency-1 generalized DHP on `Y`, `p(G - o) = 2` for all `o ∉ B`, and `p(G - v) ≤ 3`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ Fintype.card V → G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) → ¬ G.IsBipartite →
    G.pathCoverNumber = 3 → 3 ≤ G.largestInducedBipartiteSubgraphSize →
    G.largestInducedBipartiteSubgraphSize + 3 = 2 * G.largestInducedForestSize →
    (∀ S : Finset V, Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < 3 + S.card) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber ≤ 3 ∧
      (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedForestSize =
        G.largestInducedForestSize) →
    (∀ a b : V, G.Adj a b →
      G.largestInducedForestSize < (G.deleteEdges {s(a, b)}).largestInducedForestSize) →
    (∀ (B X Y : Finset V), B.card = G.largestInducedBipartiteSubgraphSize →
      Disjoint X Y → X ∪ Y = B → Y.card ≤ X.card →
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
      Y.card + 1 = X.card ∧ 2 ≤ X.card ∧ G.largestInducedForestSize = X.card + 1 ∧
      (∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ X.card) ∧
      (G.induce (B : Set V)).pathCoverNumber ≤ 2 ∧
      (∀ o : V, o ∉ B → (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber = 2) ∧
      (∀ W : Finset V, Disjoint X W → (∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v) → 2 ≤ W.card →
        W.card ≤ (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).card) ∧
      (∀ W : Finset V, Disjoint Y W → (∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v) → 3 ≤ W.card →
        W.card ≤ (Y.filter (fun y => 2 ≤ (W.filter (fun x => G.Adj y x)).card)).card + 1) ∧
      (∀ u v : V, u ∉ X → v ∉ X → G.Adj u v → ∃ x ∈ X, G.Adj x u ∧ G.Adj x v)) →
    3 + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

/-- Sharpened `p(G) ≥ 4` branch of `R2.H2`: exact tightness `p(G) + b(G) = 2 f(G)`,
`p(G - o) + 1 = p(G)` for all `o ∉ B`, `p(G - v) ≤ p(G)` for all `v`, imbalance bound
`|X| + 2 ≤ |Y| + p(G)`, generalized DHP bound on arbitrary independent sets disjoint from `X`,
and short-cycle bound `∃ cycle of length ≤ 2 |T|` in `G[X ∪ T]` for `p(G) / 2 + 1 ≤ |T|`. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V → G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) → ¬ G.IsBipartite →
    4 ≤ G.pathCoverNumber →
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize = 2 * G.largestInducedForestSize →
    (∀ S : Finset V,
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < G.pathCoverNumber + S.card) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber ≤
        G.pathCoverNumber ∧
      (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedForestSize =
        G.largestInducedForestSize) →
    (∀ a b : V, G.Adj a b →
      G.largestInducedForestSize < (G.deleteEdges {s(a, b)}).largestInducedForestSize) →
    (∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber < G.pathCoverNumber ∧
      (∀ o : V, o ∉ B → (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber + 1 =
        G.pathCoverNumber)) →
    (∀ (B X Y : Finset V), B.card = G.largestInducedBipartiteSubgraphSize →
      Disjoint X Y → X ∪ Y = B → Y.card ≤ X.card →
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
      X.card + 1 ≤ G.largestInducedForestSize ∧ X.card + 2 ≤ Y.card + G.pathCoverNumber ∧
      (∀ W : Finset V, Disjoint X W → (∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v) → W.Nonempty →
        W.card + X.card ≤ (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).card +
          G.largestInducedForestSize) ∧
      (∀ T : Finset V, Disjoint X T → G.pathCoverNumber / 2 + 1 ≤ T.card →
        ∃ (u : ((X ∪ T : Finset V) : Set V))
          (c : (G.induce ((X ∪ T : Finset V) : Set V)).Walk u u),
          c.IsCycle ∧ c.length ≤ 2 * T.card)) →
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

theorem main : H1 → H2 → H3 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2.H2 := by
  intro h1 h2 h3 V _ _ G hn hconn h2c hnb hsc hsub hA hC hB hE hD
  classical
  have hb2 : 2 ≤ G.largestInducedBipartiteSubgraphSize := two_le_b_of_two_le_card G (by omega)
  have hp1 : 1 ≤ G.pathCoverNumber :=
    pathCoverNumber_pos_of_nonempty G (Fintype.card_pos_iff.mp (by omega))
  by_cases hdone : G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤
      2 * G.largestInducedForestSize
  · exact hdone
  · have hle_f : 2 * G.largestInducedForestSize ≤
        G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize := by omega
    obtain ⟨B0, hB0ip, hB0card⟩ := exists_max_bipartite G
    obtain ⟨o0, ho0⟩ := exists_outside_of_not_isBipartite G B0 hB0ip hnb
    have htight : G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize =
        2 * G.largestInducedForestSize := by
      have h1' := p_le_delete_add_one G o0
      have h2' := b_le_b_delete G B0 o0 hB0ip ho0
      have h3' := hC o0
      omega
    have hpv_le : ∀ v : V,
        (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber ≤
          G.pathCoverNumber := by
      intro v
      have h1' := b_le_delete_add_one G v
      have h2' := hB v
      omega
    have hpo_eq : ∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
        B.card = G.largestInducedBipartiteSubgraphSize →
        ∀ o : V, o ∉ B →
          (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber + 1 =
            G.pathCoverNumber := by
      intro B hBip hBcard o ho
      have h1' := p_le_delete_add_one G o
      have h2' := b_le_b_delete G B o hBip ho
      have h3' := hB o
      omega
    have hnot1 : G.pathCoverNumber ≠ 1 := by
      intro hp_eq1
      have h := b_add_two_le_two_f G hb2
      omega
    by_cases hp_eq2 : G.pathCoverNumber = 2
    · have hb_tight : G.largestInducedBipartiteSubgraphSize + 2 = 2 * G.largestInducedForestSize := by
        omega
      have hB0_eq : ∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
          B.card = G.largestInducedBipartiteSubgraphSize →
          (G.induce (B : Set V)).pathCoverNumber = 1 := by
        intro B hBip hBcard
        have hlt := hsub B hBip hBcard
        have hpos : 1 ≤ (G.induce (B : Set V)).pathCoverNumber := by
          apply pathCoverNumber_pos_of_nonempty
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          exact ⟨⟨b, hb⟩⟩
        omega
      have hX_ne_of_bip : ∀ B X Y : Finset V, B.card = G.largestInducedBipartiteSubgraphSize →
          Disjoint X Y → X ∪ Y = B →
          (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
          X.Nonempty ∧ Y.Nonempty := by
        intro B X Y hBcard hdisj hunion hXind hYind
        have hBip := isBipartite_of_bipartition G B X Y hdisj hunion hXind hYind
        have hBp1 := hB0_eq B hBip hBcard
        constructor
        · by_contra hXe; rw [Finset.not_nonempty_iff_eq_empty] at hXe
          exact not_indep_of_pathCoverNumber_eq_one G B (by omega)
            (by rw [← hunion, hXe, Finset.empty_union]; exact hYind) hBp1
        · by_contra hYe; rw [Finset.not_nonempty_iff_eq_empty] at hYe
          exact not_indep_of_pathCoverNumber_eq_one G B (by omega)
            (by rw [← hunion, hYe, Finset.union_empty]; exact hXind) hBp1
      have hb4 : 4 ≤ G.largestInducedBipartiteSubgraphSize := by
        obtain ⟨X0, Y0, hd0, hu0, hXi0, hYi0⟩ := exists_bipartition G B0 hB0ip
        obtain ⟨hX0ne, hY0ne⟩ := hX_ne_of_bip B0 X0 Y0 hB0card hd0 hu0 hXi0 hYi0
        have hsum0 : X0.card + Y0.card = B0.card := by
          rw [← Finset.card_union_of_disjoint hd0, hu0]
        have hfX0 := star_le_forest G X0 Y0 hd0 hXi0 hY0ne
        have hfY0 := star_le_forest G Y0 X0 hd0.symm hYi0 hX0ne
        have hXY0 : X0.card = Y0.card := by omega
        have hfeq0 : G.largestInducedForestSize = X0.card + 1 := by omega
        by_contra hlt4
        have hX0_eq1 : X0.card = 1 := by omega
        have hY0_eq1 : Y0.card = 1 := by omega
        have hf_eq2 : G.largestInducedForestSize = 2 := by omega
        have hclq : ∀ u v : V, u ≠ v → G.Adj u v := by
          intro u v huv
          by_contra hno
          have hind : ∀ a ∈ ({u, v} : Finset V), ∀ b ∈ ({u, v} : Finset V), ¬ G.Adj a b := by
            intro a ha b hb hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact G.ne_of_adj hab rfl
            · exact hno hab
            · exact hno hab.symm
            · exact G.ne_of_adj hab rfl
          have h := indep_add_one_le_forest_of_nonbip G hnb {u, v} hind
          rw [Finset.card_pair huv] at h
          omega
        let L := (Finset.univ : Finset V).toList
        have hnd : L.Nodup := Finset.nodup_toList _
        have hcov : ∀ v : V, v ∈ L := fun v => Finset.mem_toList.mpr (Finset.mem_univ v)
        have hch : L.IsChain G.Adj :=
          List.isChain_iff_getElem.mpr fun i hi =>
            hclq L[i] L[i + 1] (fun heq => by
              have h := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩)
                (a₂ := ⟨i + 1, hi⟩) heq
              have hv := congrArg Fin.val h
              simp at hv)
        have hneL : L ≠ [] := by
          intro he
          have hv : V := Classical.choice (Fintype.card_pos_iff.mp (by omega))
          simpa [he] using hcov hv
        have hwalk : ∀ (l : List V), l ≠ [] → l.Nodup → l.IsChain G.Adj →
            ∃ (u v : V) (q : G.Walk u v), q.IsPath ∧ q.support = l := by
          intro l
          induction l with
          | nil => intro h; exact absurd rfl h
          | cons a t ih =>
            intro _ hnd_l hch_l
            cases t with
            | nil => exact ⟨a, a, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
            | cons b r =>
              rw [List.nodup_cons] at hnd_l
              rw [List.isChain_cons_cons] at hch_l
              obtain ⟨u, v, q, hqp, hqs⟩ := ih (List.cons_ne_nil b r) hnd_l.2 hch_l.2
              have hu : u = b := by
                have hhd : q.support.head? = some u := by
                  cases q <;> rfl
                have := congrArg List.head? hqs
                rw [hhd] at this
                exact Option.some.inj this
              subst hu
              refine ⟨a, v, SimpleGraph.Walk.cons hch_l.1 q, ?_, by simp [hqs]⟩
              rw [SimpleGraph.Walk.cons_isPath_iff]
              exact ⟨hqp, by rw [hqs]; exact hnd_l.1⟩
        obtain ⟨u, v, q, hqp, hqs⟩ := hwalk L hneL hnd hch
        have hcovP : G.IsPathCover {q.support.toFinset} := by
          refine ⟨by simp, ?_, ?_⟩
          · intro w _
            simp only [hqs, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left,
              id_eq, List.mem_toFinset]
            exact hcov w
          · intro s hs
            rw [Finset.mem_singleton.mp hs]
            exact ⟨u, v, q, hqp, rfl⟩
        have hple1 : G.pathCoverNumber ≤ 1 := by
          unfold SimpleGraph.pathCoverNumber
          apply Nat.sInf_le
          exact ⟨{q.support.toFinset}, by simp, hcovP⟩
        omega
      have hn5 : 5 ≤ Fintype.card V := by
        have hlt : B0.card < Fintype.card V := by
          calc B0.card < (Finset.univ : Finset V).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.subset_univ _, fun h => ho0 (h ▸ Finset.mem_univ o0)⟩)
            _ = Fintype.card V := Finset.card_univ
        omega
      rw [hp_eq2]
      apply h1 V G hn5 hconn h2c hnb hp_eq2 hb4 hb_tight (by simpa [hp_eq2] using hsc)
        (fun v => ⟨by simpa [hp_eq2] using hpv_le v, hA v⟩) hE
      intro B X Y hBcard hdisj hunion hXind hYind
      have hBip := isBipartite_of_bipartition G B X Y hdisj hunion hXind hYind
      have hBp1 := hB0_eq B hBip hBcard
      obtain ⟨hXne, hYne⟩ := hX_ne_of_bip B X Y hBcard hdisj hunion hXind hYind
      have hsum : X.card + Y.card = B.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hfX := star_le_forest G X Y hdisj hXind hYne
      have hfY := star_le_forest G Y X hdisj.symm hYind hXne
      have hXY : X.card = Y.card := by omega
      have hX2 : 2 ≤ X.card := by omega
      have hf_eqX : G.largestInducedForestSize = X.card + 1 := by omega
      have hf_eqY : G.largestInducedForestSize = Y.card + 1 := by omega
      have hBconn : (G.induce (B : Set V)).Connected :=
        connected_of_pathCoverNumber_eq_one (G.induce (B : Set V))
          (let ⟨x, hx⟩ := hXne; ⟨⟨x, hunion ▸ Finset.mem_union_left Y hx⟩⟩) hBp1
      have hfB_eq : (G.induce (B : Set V)).largestInducedForestSize = G.largestInducedForestSize := by
        have hle := f_induce_le G B
        have hbB : (G.induce (B : Set V)).largestInducedBipartiteSubgraphSize = B.card := by
          apply le_antisymm
          · apply csSup_le
            · refine ⟨0, ∅, ?_, rfl⟩
              rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
              exact ⟨fun _ => 0, by simp⟩
            · rintro n ⟨s, _, rfl⟩
              exact s.card_le_univ.trans (by simp)
          · have huniv : ((G.induce (B : Set V)).induce ((Finset.univ : Finset (B : Set V)) : Set (B : Set V))).IsBipartite := by
              rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hBip ⊢
              rcases hBip with ⟨c, hc⟩
              exact ⟨fun x => c x.val, fun u _ v _ huv => hc u.val u.prop v.val v.prop huv⟩
            have h := card_le_bipartite (G.induce (B : Set V)) Finset.univ huniv
            simpa using h
        have hBlt : B.card < Fintype.card V := by
          obtain ⟨o, ho⟩ := exists_outside_of_not_isBipartite G B hBip hnb
          calc B.card < (Finset.univ : Finset V).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.subset_univ _, fun h => ho (h ▸ Finset.mem_univ o)⟩)
            _ = Fintype.card V := Finset.card_univ
        have hD_B := hD B (by omega) hBlt hBconn
        omega
      refine ⟨hXY, hX2, hf_eqX, hBp1, hfB_eq, ?_, ?_, ?_, ?_, ?_⟩
      · intro o ho
        have := hpo_eq B hBip hBcard o ho
        omega
      · intro W hdisjW hWind hW2
        have hZne : (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).Nonempty := by
          by_contra hZ0
          rw [Finset.not_nonempty_iff_eq_empty] at hZ0
          have h := gen_d2_bound G X W hdisjW hXind hWind (Finset.card_pos.mp (by omega))
          rw [hZ0, Finset.card_empty] at h
          omega
        have := gen_d2_bound_succ G X W hdisjW hXind hWind hZne
        omega
      · intro W hdisjW hWind hW2
        have hZne : (Y.filter (fun y => 2 ≤ (W.filter (fun x => G.Adj y x)).card)).Nonempty := by
          by_contra hZ0
          rw [Finset.not_nonempty_iff_eq_empty] at hZ0
          have h := gen_d2_bound G Y W hdisjW hYind hWind (Finset.card_pos.mp (by omega))
          rw [hZ0, Finset.card_empty] at h
          omega
        have := gen_d2_bound_succ G Y W hdisjW hYind hWind hZne
        omega
      · exact fun u v hu hv huv => adj_common_neighbor_of_f_eq_succ G X hXind hf_eqX u v hu hv huv
      · exact fun u v hu hv huv => adj_common_neighbor_of_f_eq_succ G Y hYind hf_eqY u v hu hv huv
    · by_cases hp_eq3 : G.pathCoverNumber = 3
      · have hb_tight : G.largestInducedBipartiteSubgraphSize + 3 =
            2 * G.largestInducedForestSize := by omega
        have hb3 : 3 ≤ G.largestInducedBipartiteSubgraphSize := by
          have := b_add_two_le_two_f G hb2
          omega
        have hn4 : 4 ≤ Fintype.card V := by
          have hlt : B0.card < Fintype.card V := by
            calc B0.card < (Finset.univ : Finset V).card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.subset_univ _, fun h => ho0 (h ▸ Finset.mem_univ o0)⟩)
              _ = Fintype.card V := Finset.card_univ
          omega
        rw [hp_eq3]
        apply h2 V G hn4 hconn h2c hnb hp_eq3 hb3 hb_tight (by simpa [hp_eq3] using hsc)
          (fun v => ⟨by simpa [hp_eq3] using hpv_le v, hA v⟩) hE
        intro B X Y hBcard hdisj hunion hYleX hXind hYind
        have hBip := isBipartite_of_bipartition G B X Y hdisj hunion hXind hYind
        have hsum : X.card + Y.card = B.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hYne : Y.Nonempty := by
          by_contra hYe; rw [Finset.not_nonempty_iff_eq_empty] at hYe
          have hXB : X = B := by rw [← hunion, hYe, Finset.union_empty]
          have h := indep_add_one_le_forest_of_nonbip G hnb B (hXB ▸ hXind)
          omega
        have hfX := star_le_forest G X Y hdisj hXind hYne
        have hYX1 : Y.card + 1 = X.card := by omega
        have hX2 : 2 ≤ X.card := by omega
        have hf_eqX : G.largestInducedForestSize = X.card + 1 := by omega
        have hBsub := hsub B hBip hBcard
        refine ⟨hYX1, hX2, hf_eqX, ?_, by omega, ?_, ?_, ?_, ?_⟩
        · intro I hI
          have := indep_add_one_le_forest_of_nonbip G hnb I hI
          omega
        · intro o ho
          have := hpo_eq B hBip hBcard o ho
          omega
        · intro W hdisjW hWind hW2
          have hZne : (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).Nonempty := by
            by_contra hZ0
            rw [Finset.not_nonempty_iff_eq_empty] at hZ0
            have h := gen_d2_bound G X W hdisjW hXind hWind (Finset.card_pos.mp (by omega))
            rw [hZ0, Finset.card_empty] at h
            omega
          have := gen_d2_bound_succ G X W hdisjW hXind hWind hZne
          omega
        · intro W hdisjW hWind hW3
          have hZne : (Y.filter (fun y => 2 ≤ (W.filter (fun x => G.Adj y x)).card)).Nonempty := by
            by_contra hZ0
            rw [Finset.not_nonempty_iff_eq_empty] at hZ0
            have h := gen_d2_bound G Y W hdisjW hYind hWind (Finset.card_pos.mp (by omega))
            rw [hZ0, Finset.card_empty] at h
            omega
          have := gen_d2_bound_succ G Y W hdisjW hYind hWind hZne
          omega
        · exact fun u v hu hv huv => adj_common_neighbor_of_f_eq_succ G X hXind hf_eqX u v hu hv huv
      · have hp4 : 4 ≤ G.pathCoverNumber := by omega
        apply h3 V G hn hconn h2c hnb hp4 htight hsc (fun v => ⟨hpv_le v, hA v⟩) hE
          (fun B hBip hBcard => ⟨hsub B hBip hBcard, hpo_eq B hBip hBcard⟩)
        intro B X Y hBcard hdisj hunion hYleX hXind hYind
        have hsum : X.card + Y.card = B.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hfX : X.card + 1 ≤ G.largestInducedForestSize :=
          indep_add_one_le_forest_of_nonbip G hnb X hXind
        have himb : X.card + 2 ≤ Y.card + G.pathCoverNumber := by omega
        refine ⟨hfX, himb, ?_, ?_⟩
        · intro W hdisjW hWind hWne
          exact gen_d2_bound G X W hdisjW hXind hWind hWne
        · intro T hdisjT hTcard
          have hgt : G.largestInducedForestSize < X.card + T.card := by omega
          exact short_cycle_of_card_gt_f G X T hdisjT hXind hgt

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H2_R2
