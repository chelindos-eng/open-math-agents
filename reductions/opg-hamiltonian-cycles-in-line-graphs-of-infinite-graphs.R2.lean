import OMAStatements.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs

-- Reduction opg-hamiltonian-cycles-in-line-graphs-of-infinite-graphs.R2 of Hamiltonian cycles in line graphs of infinite graphs
-- Credit: @chelindos-eng
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction to classical finite Thomassen and countably infinite connected Mohar on `ℕ`

This reduction strictly sharpens `R1` by proving in Lean:
1. The four-edge-connectivity conjunct follows from the four-vertex-connectivity conjunct
   (`lineGraph_fourVertexConnected`, reused from
   `proofs/opg-hamiltonian-cycles-in-line-graphs-of-infinite-graphs.R1.H2.lean`).
2. Any locally finite graph `G` with a four-vertex-connected line graph can be replaced by a
   single connected component `G'` (removing all isolated vertices and other components) with
   `G'.lineGraph ≃g G.lineGraph`.
3. Every connected locally finite graph is countable (by induction on BFS ball radius).
4. Graph isomorphisms induce isomorphisms of line graphs and preserve both
   `IsFourVertexConnected` and `HasHamiltonianCircle`.
5. For finite graphs, a classical spanning cycle (`p.IsCycle ∧ ∀ w, w ∈ p.support`) yields a
   Hamiltonian circle in the topological cycle space.

As a result, the problem reduces to two clean statements:
* `H1`: Thomassen's conjecture for finite connected graphs on `Fin n`, stated with a classical
  spanning cycle in `G.lineGraph`.
* `H2`: Mohar's conjecture for connected locally finite graphs on `ℕ`.
-/

namespace OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R2

open Classical
open OMA.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs

-- Source: proofs/opg-hamiltonian-cycles-in-line-graphs-of-infinite-graphs.R1.H2.lean (via LTS Wiki)
private lemma exists_mem_notMem_of_card_lt_encard {α : Type*} {T : Set α} (A : Finset α)
    (hlt : (A.card : ℕ∞) < T.encard) : ∃ x ∈ T, x ∉ A := by
  by_contra h
  push Not at h
  have hsub : T ⊆ (A : Set α) := fun x hx => Finset.mem_coe.mpr (h x hx)
  have hle : T.encard ≤ (A.card : ℕ∞) := by
    calc T.encard ≤ (A : Set α).encard := Set.encard_le_encard hsub
      _ = (A.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard A
  exact not_le_of_gt hlt hle

private lemma mem_edgeCut_singleton {V : Type*} {G : SimpleGraph V} {u : V} {e : Sym2 V}
    (he : e ∈ edgeCut G {u}) : e ∈ G.edgeSet ∧ ∃ w : V, w ≠ u ∧ e = s(u, w) := by
  rcases he with ⟨heG, x, hx, y, hy, rfl⟩
  rw [Set.mem_singleton_iff] at hx hy
  subst hx
  exact ⟨heG, y, hy, rfl⟩

private lemma non_incident_ne {V : Type*} {u w₀ w : V} {e₄ : Sym2 V}
    (hw₀_ne : w₀ ≠ u) (he₀_ne : s(u, w) ≠ s(u, w₀)) (hw₀_mem : w₀ ∈ e₄) :
    e₄ ≠ s(u, w) := by
  intro heq
  rw [heq, Sym2.mem_iff] at hw₀_mem
  rcases hw₀_mem with h1 | h2
  · exact hw₀_ne h1
  · apply he₀_ne
    rw [h2]

private lemma five_edges_of_fourEdgeConnected {V : Type*} {G : SimpleGraph V}
    (hG : IsFourEdgeConnected G) : Nonempty (Fin 5 ↪ G.edgeSet) := by
  rcases hG with ⟨hnt, hcut⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hu_ne : ({u} : Set V).Nonempty := Set.singleton_nonempty u
  have huc_ne : ({u} : Set V)ᶜ.Nonempty := ⟨v, fun hv => huv (Set.mem_singleton_iff.mp hv).symm⟩
  have h4u : (4 : ℕ∞) ≤ (edgeCut G {u}).encard := hcut {u} hu_ne huc_ne
  obtain ⟨e₀, he₀, _⟩ := exists_mem_notMem_of_card_lt_encard (∅ : Finset (Sym2 V))
    (lt_of_lt_of_le (by simp) h4u)
  have hc1 : (({e₀} : Finset (Sym2 V)).card : ℕ∞) < 4 := by
    rw [Finset.card_singleton]
    decide
  obtain ⟨e₁, he₁, he₁_not⟩ := exists_mem_notMem_of_card_lt_encard {e₀} (lt_of_lt_of_le hc1 h4u)
  have hc2 : ((insert e₁ ({e₀} : Finset (Sym2 V))).card : ℕ∞) < 4 := by
    have hle : (insert e₁ ({e₀} : Finset (Sym2 V))).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (by decide)
  obtain ⟨e₂, he₂, he₂_not⟩ := exists_mem_notMem_of_card_lt_encard (insert e₁ {e₀})
    (lt_of_lt_of_le hc2 h4u)
  have hc3 : ((insert e₂ (insert e₁ ({e₀} : Finset (Sym2 V)))).card : ℕ∞) < 4 := by
    have hle : (insert e₂ (insert e₁ ({e₀} : Finset (Sym2 V)))).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (by decide)
  obtain ⟨e₃, he₃, he₃_not⟩ := exists_mem_notMem_of_card_lt_encard (insert e₂ (insert e₁ {e₀}))
    (lt_of_lt_of_le hc3 h4u)
  rcases mem_edgeCut_singleton he₀ with ⟨he₀G, w₀, hw₀_ne, he₀_eq⟩
  rcases mem_edgeCut_singleton he₁ with ⟨he₁G, w₁, _, he₁_eq⟩
  rcases mem_edgeCut_singleton he₂ with ⟨he₂G, w₂, _, he₂_eq⟩
  rcases mem_edgeCut_singleton he₃ with ⟨he₃G, w₃, _, he₃_eq⟩
  have hw₀_ne_set : ({w₀} : Set V).Nonempty := Set.singleton_nonempty w₀
  have hw₀c_ne : ({w₀} : Set V)ᶜ.Nonempty :=
    ⟨u, fun hu => hw₀_ne (Set.mem_singleton_iff.mp hu).symm⟩
  have h4w : (4 : ℕ∞) ≤ (edgeCut G {w₀}).encard := hcut {w₀} hw₀_ne_set hw₀c_ne
  obtain ⟨e₄, he₄, he₄_not⟩ := exists_mem_notMem_of_card_lt_encard {e₀} (lt_of_lt_of_le hc1 h4w)
  rcases mem_edgeCut_singleton he₄ with ⟨he₄G, z, _, he₄_eq⟩
  have hw₀_mem_e₄ : w₀ ∈ e₄ := by
    rw [he₄_eq]
    exact Sym2.mem_mk_left w₀ z
  have h10 : e₁ ≠ e₀ := by simpa using he₁_not
  have h21 : e₂ ≠ e₁ := fun h => he₂_not (by simp [h])
  have h20 : e₂ ≠ e₀ := fun h => he₂_not (by simp [h])
  have h32 : e₃ ≠ e₂ := fun h => he₃_not (by simp [h])
  have h31 : e₃ ≠ e₁ := fun h => he₃_not (by simp [h])
  have h30 : e₃ ≠ e₀ := fun h => he₃_not (by simp [h])
  have h40 : e₄ ≠ e₀ := by simpa using he₄_not
  have h41 : e₄ ≠ e₁ := by
    rw [he₁_eq]
    exact non_incident_ne hw₀_ne (by rwa [← he₁_eq, ← he₀_eq]) hw₀_mem_e₄
  have h42 : e₄ ≠ e₂ := by
    rw [he₂_eq]
    exact non_incident_ne hw₀_ne (by rwa [← he₂_eq, ← he₀_eq]) hw₀_mem_e₄
  have h43 : e₄ ≠ e₃ := by
    rw [he₃_eq]
    exact non_incident_ne hw₀_ne (by rwa [← he₃_eq, ← he₀_eq]) hw₀_mem_e₄
  let a₀ : G.edgeSet := ⟨e₀, he₀G⟩
  let a₁ : G.edgeSet := ⟨e₁, he₁G⟩
  let a₂ : G.edgeSet := ⟨e₂, he₂G⟩
  let a₃ : G.edgeSet := ⟨e₃, he₃G⟩
  let a₄ : G.edgeSet := ⟨e₄, he₄G⟩
  have ha10 : a₁ ≠ a₀ := fun h => h10 (congrArg Subtype.val h)
  have ha20 : a₂ ≠ a₀ := fun h => h20 (congrArg Subtype.val h)
  have ha21 : a₂ ≠ a₁ := fun h => h21 (congrArg Subtype.val h)
  have ha30 : a₃ ≠ a₀ := fun h => h30 (congrArg Subtype.val h)
  have ha31 : a₃ ≠ a₁ := fun h => h31 (congrArg Subtype.val h)
  have ha32 : a₃ ≠ a₂ := fun h => h32 (congrArg Subtype.val h)
  have ha40 : a₄ ≠ a₀ := fun h => h40 (congrArg Subtype.val h)
  have ha41 : a₄ ≠ a₁ := fun h => h41 (congrArg Subtype.val h)
  have ha42 : a₄ ≠ a₂ := fun h => h42 (congrArg Subtype.val h)
  have ha43 : a₄ ≠ a₃ := fun h => h43 (congrArg Subtype.val h)
  let f : Fin 5 → G.edgeSet := fun i =>
    match i.1 with
    | 0 => a₀
    | 1 => a₁
    | 2 => a₂
    | 3 => a₃
    | _ => a₄
  refine ⟨⟨f, ?_⟩⟩
  rintro ⟨iv, hi⟩ ⟨jv, hj⟩ heq
  apply Fin.ext
  dsimp only [f] at heq ⊢
  interval_cases iv <;> interval_cases jv
  all_goals first
    | rfl
    | exact False.elim (ha10 heq)
    | exact False.elim (ha10 heq.symm)
    | exact False.elim (ha20 heq)
    | exact False.elim (ha20 heq.symm)
    | exact False.elim (ha21 heq)
    | exact False.elim (ha21 heq.symm)
    | exact False.elim (ha30 heq)
    | exact False.elim (ha30 heq.symm)
    | exact False.elim (ha31 heq)
    | exact False.elim (ha31 heq.symm)
    | exact False.elim (ha32 heq)
    | exact False.elim (ha32 heq.symm)
    | exact False.elim (ha40 heq)
    | exact False.elim (ha40 heq.symm)
    | exact False.elim (ha41 heq)
    | exact False.elim (ha41 heq.symm)
    | exact False.elim (ha42 heq)
    | exact False.elim (ha42 heq.symm)
    | exact False.elim (ha43 heq)
    | exact False.elim (ha43 heq.symm)

private lemma lineGraph_induce_reachable_of_common_vertex {V : Type*} {G : SimpleGraph V}
    {S : Finset G.edgeSet} (a b : ↥((S : Set G.edgeSet)ᶜ)) (v : V)
    (hva : v ∈ (a.1.1 : Sym2 V)) (hvb : v ∈ (b.1.1 : Sym2 V)) :
    (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable a b := by
  by_cases hab : a = b
  · subst hab
    exact SimpleGraph.Reachable.refl a
  · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hadj : (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Adj a b :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, v, hva, hvb⟩
    exact hadj.reachable

private lemma lineGraph_fourVertexConnected {V : Type*} (G : SimpleGraph V)
    (hG : IsFourEdgeConnected G) : IsFourVertexConnected G.lineGraph := by
  have hemb_ne : Nonempty (Fin 5 ↪ G.edgeSet) := five_edges_of_fourEdgeConnected hG
  refine ⟨hemb_ne, fun S hS => ?_⟩
  obtain ⟨emb⟩ := hemb_ne
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let T : Finset G.edgeSet := Finset.univ.map emb
  have hT_card : T.card = 5 := by simp [T]
  have hnot_sub : ¬ T ⊆ S := by
    intro hsub
    have hle : T.card ≤ S.card := Finset.card_le_card hsub
    omega
  obtain ⟨e₀, _, he₀_notS⟩ := Finset.not_subset.mp hnot_sub
  let a₀ : ↥((S : Set G.edgeSet)ᶜ) := ⟨e₀, fun h => he₀_notS (Finset.mem_coe.mp h)⟩
  refine ⟨a₀, fun b => ?_⟩
  let F : Set (Sym2 V) := Subtype.val '' (S : Set G.edgeSet)
  have hF_encard : F.encard ≤ (S.card : ℕ∞) := by
    calc F.encard ≤ (S : Set G.edgeSet).encard := Set.encard_image_le _ _
      _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
  let G' : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ s(x, y) ∉ F
    symm := ⟨fun x y ⟨hadj, hnot⟩ => ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
    loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl x hadj⟩
  }
  have hG'_reach : ∀ u₁ u₂ : V, G'.Reachable u₁ u₂ := by
    intro u₁ u₂
    by_contra hnot
    let C : Set V := {x : V | G'.Reachable u₁ x}
    have hC_ne : C.Nonempty := ⟨u₁, SimpleGraph.Reachable.refl u₁⟩
    have hCc_ne : Cᶜ.Nonempty := ⟨u₂, hnot⟩
    have h4C : (4 : ℕ∞) ≤ (edgeCut G C).encard := hG.2 C hC_ne hCc_ne
    have hsubF : edgeCut G C ⊆ F := by
      rintro e ⟨heG, x, hx, y, hy, rfl⟩
      by_contra hnotF
      have hadjG : G.Adj x y := G.mem_edgeSet.mp heG
      have hadjG' : G'.Adj x y := ⟨hadjG, hnotF⟩
      exact hy (hx.trans hadjG'.reachable)
    have hle : (4 : ℕ∞) ≤ (S.card : ℕ∞) :=
      le_trans h4C (le_trans (Set.encard_le_encard hsubF) hF_encard)
    have hle_nat : 4 ≤ S.card := Nat.cast_le.mp hle
    omega
  have hhas_endpoint : ∀ c : ↥((S : Set G.edgeSet)ᶜ), ∃ u : V, u ∈ (c.1.1 : Sym2 V) := by
    rintro ⟨⟨ec, _⟩, _⟩
    induction ec using Sym2.ind with
    | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩
  obtain ⟨u₁, hu₁⟩ := hhas_endpoint a₀
  obtain ⟨u₂, hu₂⟩ := hhas_endpoint b
  obtain ⟨p⟩ := hG'_reach u₁ u₂
  have hwalk : ∀ {u v : V} (q : G'.Walk u v), v ∈ (b.1.1 : Sym2 V) →
      ∀ (c : ↥((S : Set G.edgeSet)ᶜ)), u ∈ (c.1.1 : Sym2 V) →
        (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable c b := by
    intro u v q
    induction q with
    | nil =>
      intro hv c hc
      exact lineGraph_induce_reachable_of_common_vertex c b _ hc hv
    | @cons x y _ hadj q' ih =>
      intro hv c hc
      have hadjG : G.Adj x y := hadj.1
      have hnotF : s(x, y) ∉ F := hadj.2
      let exy : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadjG⟩
      have hexy_compl : exy ∈ (S : Set G.edgeSet)ᶜ := by
        intro hmemS
        exact hnotF ⟨exy, hmemS, rfl⟩
      let d : ↥((S : Set G.edgeSet)ᶜ) := ⟨exy, hexy_compl⟩
      have hcd : (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable c d :=
        lineGraph_induce_reachable_of_common_vertex c d x hc (Sym2.mem_mk_left x y)
      have hdb := ih hv d (Sym2.mem_mk_right x y)
      exact hcd.trans hdb
  exact hwalk p hu₂ a₀ hu₁

/-! ### Graph isomorphism transport for `edgeCut`, `InCycleSpace`, `HasHamiltonianCircle`, `IsFourVertexConnected` -/

private lemma sym2_map_mem_edgeCut_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (S : Set W) (e : Sym2 V) :
    Sym2.map φ e ∈ edgeCut H S ↔ e ∈ edgeCut G (φ ⁻¹' S) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [edgeCut, Sym2.map_mk, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet,
      Set.mem_preimage]
    constructor
    · rintro ⟨hadj, a, ha, b, hb, heq⟩
      refine ⟨(φ.map_rel_iff).mp hadj, ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, ha, y, hb, rfl⟩
      · exact ⟨y, ha, x, hb, Sym2.eq_swap⟩
    · rintro ⟨hadj, a, ha, b, hb, heq⟩
      refine ⟨(φ.map_rel_iff).mpr hadj, ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨φ x, ha, φ y, hb, rfl⟩
      · exact ⟨φ y, ha, φ x, hb, Sym2.eq_swap⟩

private lemma image_sym2_inter_edgeCut {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (F : Set (Sym2 V)) (S : Set W) :
    Sym2.map φ '' F ∩ edgeCut H S = Sym2.map φ '' (F ∩ edgeCut G (φ ⁻¹' S)) := by
  ext e'
  constructor
  · rintro ⟨⟨e, heF, rfl⟩, hecut⟩
    exact ⟨e, ⟨heF, (sym2_map_mem_edgeCut_iff φ S e).mp hecut⟩, rfl⟩
  · rintro ⟨e, ⟨heF, hecut⟩, rfl⟩
    exact ⟨⟨e, heF, rfl⟩, (sym2_map_mem_edgeCut_iff φ S e).mpr hecut⟩

private lemma image_sym2_edgeCut {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (S : Set W) :
    edgeCut H S = Sym2.map φ '' edgeCut G (φ ⁻¹' S) := by
  ext e'
  have heq : Sym2.map φ (Sym2.map φ.symm e') = e' := by simp [Sym2.map_map]
  constructor
  · intro h
    refine ⟨Sym2.map φ.symm e', ?_, heq⟩
    rw [← heq] at h
    exact (sym2_map_mem_edgeCut_iff φ S _).mp h
  · rintro ⟨e₀, he₀, rfl⟩
    exact (sym2_map_mem_edgeCut_iff φ S e₀).mpr he₀

private lemma inCycleSpace_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {F : Set (Sym2 V)} (hF : InCycleSpace G F) :
    InCycleSpace H (Sym2.map φ '' F) := by
  have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
  refine ⟨?_, ?_⟩
  · rintro _ ⟨e, heF, rfl⟩
    have heG : e ∈ G.edgeSet := hF.1 heF
    induction e using Sym2.ind with
    | _ x y => exact (φ.map_rel_iff).mpr (G.mem_edgeSet.mp heG)
  · intro S hSfin
    rw [image_sym2_edgeCut φ S] at hSfin
    have hpre_fin : (edgeCut G (φ ⁻¹' S)).Finite := hSfin.of_finite_image hinj.injOn
    rw [image_sym2_inter_edgeCut φ F S, Set.ncard_image_of_injective _ hinj]
    exact hF.2 (φ ⁻¹' S) hpre_fin

private lemma hasHamiltonianCircle_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : HasHamiltonianCircle G) : HasHamiltonianCircle H := by
  rcases hG with ⟨F, hFne, hFcyc, hFmin, hFspan⟩
  have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
  refine ⟨Sym2.map φ '' F, hFne.image _, inCycleSpace_map φ hFcyc, ?_, ?_⟩
  · intro K hKsub hKne hKcyc
    let K' : Set (Sym2 V) := Sym2.map φ.symm '' K
    have hmapK' : Sym2.map φ '' K' = K := by
      ext e'
      simp only [K', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨e'', he'', rfl⟩, rfl⟩
        simpa [Sym2.map_map] using he''
      · intro he'
        refine ⟨Sym2.map φ.symm e', ⟨e', he', rfl⟩, ?_⟩
        simp [Sym2.map_map]
    have hK'sub : K' ⊆ F := by
      rintro _ ⟨e', he', rfl⟩
      rcases hKsub he' with ⟨e, heF, rfl⟩
      simpa [Sym2.map_map] using heF
    have hK'eq : K' = F := hFmin K' hK'sub (hKne.image _) (inCycleSpace_map φ.symm hKcyc)
    rw [← hmapK', hK'eq]
  · intro w
    obtain ⟨y, hy⟩ := hFspan (φ.symm w)
    refine ⟨φ y, s(φ.symm w, y), hy, ?_⟩
    simp [Sym2.map_mk]

private lemma isFourVertexConnected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : IsFourVertexConnected G) : IsFourVertexConnected H := by
  refine ⟨?_, ?_⟩
  · obtain ⟨emb⟩ := hG.1
    exact ⟨emb.trans φ.toEquiv.toEmbedding⟩
  · intro S hS
    let S' : Finset V := S.image φ.symm
    have hS'_card : S'.card < 4 := lt_of_le_of_lt Finset.card_image_le hS
    have hconn : (G.induce (S' : Set V)ᶜ).Connected := hG.2 S' hS'_card
    let ψ : ↥((S' : Set V)ᶜ) → ↥((S : Set W)ᶜ) := fun x =>
      ⟨φ x.1, fun hx => x.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨φ x.1, hx, by simp⟩))⟩
    have hsurj : Function.Surjective ψ := by
      intro y
      refine ⟨⟨φ.symm y.1, fun hx => ?_⟩, Subtype.ext (by simp [ψ])⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨w, hw, heq⟩
      exact y.2 (by simpa [φ.symm.injective heq] using hw)
    have hconn_iff : ∀ a b : ↥((S' : Set V)ᶜ),
        (G.induce (S' : Set V)ᶜ).Reachable a b →
        (H.induce (S : Set W)ᶜ).Reachable (ψ a) (ψ b) := by
      intro a b h
      obtain ⟨p⟩ := h
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y _ hadj _ ih =>
        have hadjH : (H.induce (S : Set W)ᶜ).Adj (ψ x) (ψ y) := (φ.map_rel_iff).mpr hadj
        exact hadjH.reachable.trans ih
    obtain ⟨v₀⟩ := hconn.nonempty
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨ψ v₀, fun w => ?_⟩
    obtain ⟨v, rfl⟩ := hsurj w
    exact hconn_iff v₀ v (hconn v₀ v)

/-! ### Line-graph isomorphism from root-graph isomorphism and connected component -/

private def lineGraphIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.lineGraph ≃g H.lineGraph where
  toFun e := ⟨Sym2.map φ e.1, by
    rcases e with ⟨ec, hec⟩
    induction ec using Sym2.ind with
    | _ x y => exact (φ.map_rel_iff).mpr (G.mem_edgeSet.mp hec)⟩
  invFun e := ⟨Sym2.map φ.symm e.1, by
    rcases e with ⟨ec, hec⟩
    induction ec using Sym2.ind with
    | _ x y => exact (φ.symm.map_rel_iff).mpr (H.mem_edgeSet.mp hec)⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])
  map_rel_iff' {e₁ e₂} := by
    simp only [SimpleGraph.lineGraph_adj_iff_exists, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hne, w, hw1, hw2⟩
      refine ⟨fun h => hne (by simp [h]), φ.symm w, ?_, ?_⟩
      · rcases Sym2.mem_map.mp hw1 with ⟨v, hv, rfl⟩
        simpa using hv
      · rcases Sym2.mem_map.mp hw2 with ⟨v, hv, rfl⟩
        simpa using hv
    · rintro ⟨hne, v, hv1, hv2⟩
      refine ⟨fun h => hne (Subtype.ext ((Sym2.map.injective φ.injective) (congrArg Subtype.val h))), φ v,
        Sym2.mem_map.mpr ⟨v, hv1, rfl⟩, Sym2.mem_map.mpr ⟨v, hv2, rfl⟩⟩

private lemma lineGraph_connected_of_fourVC {V : Type*} {G : SimpleGraph V}
    (h4 : IsFourVertexConnected G.lineGraph) : G.lineGraph.Connected := by
  have h0 : (G.lineGraph.induce ((∅ : Finset G.edgeSet) : Set G.edgeSet)ᶜ).Connected :=
    h4.2 ∅ (by simp)
  obtain ⟨v₀⟩ := h0.nonempty
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨v₀.1, fun w => ?_⟩
  let w' : ↥(((∅ : Finset G.edgeSet) : Set G.edgeSet)ᶜ) := ⟨w, by simp⟩
  obtain ⟨p⟩ := h0 v₀ w'
  exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩

private lemma endpoints_in_component_of_walk {V : Type*} {G : SimpleGraph V}
    {v₀ : V} {e₁ e₂ : G.edgeSet} (p : G.lineGraph.Walk e₁ e₂)
    (h₁ : ∀ u ∈ (e₁.1 : Sym2 V), G.Reachable v₀ u) :
    ∀ u ∈ (e₂.1 : Sym2 V), G.Reachable v₀ u := by
  induction p with
  | nil => exact h₁
  | @cons a b _ hadj q ih =>
    apply ih
    rcases SimpleGraph.lineGraph_adj_iff_exists.mp hadj with ⟨_, w, hwa, hwb⟩
    have hv₀w : G.Reachable v₀ w := h₁ w hwa
    intro u hu
    rcases b with ⟨ec, hec⟩
    induction ec using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeSet.mp hec
      rw [Sym2.mem_iff] at hwb hu
      rcases hwb with rfl | rfl <;> rcases hu with rfl | rfl
      · exact hv₀w
      · exact hv₀w.trans hxy.reachable
      · exact hv₀w.trans hxy.symm.reachable
      · exact hv₀w

private lemma component_connected {V : Type*} {G : SimpleGraph V} (v₀ : V) :
    (G.induce {v : V | G.Reachable v₀ v}).Connected := by
  let C : Set V := {v : V | G.Reachable v₀ v}
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩, fun w => ?_⟩
  obtain ⟨p⟩ := w.2
  have hlift : ∀ {x y : V} (q : G.Walk x y) (hx : x ∈ C),
      (G.induce C).Reachable ⟨x, hx⟩ ⟨y, hx.trans q.reachable⟩ := by
    intro x y q
    induction q with
    | nil => intro hx; exact SimpleGraph.Reachable.refl _
    | @cons a b _ hadj q' ih =>
      intro hx
      have hb : b ∈ C := hx.trans hadj.reachable
      have hadjC : (G.induce C).Adj ⟨a, hx⟩ ⟨b, hb⟩ := hadj
      exact hadjC.reachable.trans (ih hb)
  exact hlift p (SimpleGraph.Reachable.refl v₀)

private lemma countable_of_connected_locallyFinite {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hfin : ∀ v : V, (G.neighborSet v).Finite) : Countable V := by
  obtain ⟨v₀⟩ := hconn.nonempty
  let B : ℕ → Set V := fun n => {v : V | ∃ p : G.Walk v₀ v, p.length ≤ n}
  have hB_fin : ∀ n : ℕ, (B n).Finite := by
    intro n
    induction n with
    | zero =>
      refine Set.finite_singleton v₀ |>.subset ?_
      rintro v ⟨p, hp⟩
      have hlen : p.length = 0 := Nat.le_zero.mp hp
      cases p with
      | nil => exact Set.mem_singleton v₀
      | cons _ _ => simp at hlen
    | succ n ih =>
      have hsub : B (n + 1) ⊆ B n ∪ ⋃ u ∈ B n, G.neighborSet u := by
        rintro v ⟨p, hp⟩
        by_cases hle : p.length ≤ n
        · exact Or.inl ⟨p, hle⟩
        · have heq : p.length = n + 1 := by omega
          have hrev := p.reverse
          cases hr : p.reverse with
          | nil =>
            have : p.length = 0 := by
              have := congrArg SimpleGraph.Walk.length hr
              simpa using this
            omega
          | @cons _ u _ hadj q =>
            right
            have hqlen : q.length = n := by
              have := congrArg SimpleGraph.Walk.length hr
              simp [heq] at this
              omega
            refine Set.mem_biUnion ⟨q.reverse, by simpa using hqlen.le⟩ ?_
            exact hadj.symm
      exact (ih.union (ih.biUnion fun u _ => hfin u)).subset hsub
  have huniv : (Set.univ : Set V) = ⋃ n : ℕ, B n := by
    ext v
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    obtain ⟨p⟩ := hconn v₀ v
    exact ⟨p.length, p, le_rfl⟩
  have hct : (Set.univ : Set V).Countable := by
    rw [huniv]
    exact Set.countable_iUnion fun n => (hB_fin n).countable
  exact Set.countable_univ_iff.mp hct

/-! ### Classical finite spanning cycle implies `HasHamiltonianCircle` -/

private lemma walk_crossing_parity {W : Type*} {H : SimpleGraph W} {S : Set W}
    {u v : W} (p : H.Walk u v) :
    Even ((p.edges.filter (fun e => decide (e ∈ edgeCut H S))).length) ↔ (u ∈ S ↔ v ∈ S) := by
  induction p with
  | nil => simp
  | @cons a b _ hadj q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.filter_cons]
    have hmem : s(a, b) ∈ edgeCut H S ↔ ¬ (a ∈ S ↔ b ∈ S) := by
      simp only [edgeCut, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, hadj, true_and]
      constructor
      · rintro ⟨x, hx, y, hy, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact fun h => hy (h.mp hx)
        · exact fun h => hy (h.mpr hx)
      · intro hnot
        by_cases ha : a ∈ S
        · have hb : b ∉ S := fun hb => hnot ⟨fun _ => hb, fun _ => ha⟩
          exact ⟨a, ha, b, hb, rfl⟩
        · have hb : b ∈ S := by
            by_contra hb
            exact hnot ⟨fun h => absurd h ha, fun h => absurd h hb⟩
          exact ⟨b, hb, a, ha, Sym2.eq_swap⟩
    by_cases hcut : s(a, b) ∈ edgeCut H S
    · simp only [decide_eq_true hcut, ↓reduceIte, List.length_cons, Nat.even_add_one]
      have hne := hmem.mp hcut
      rw [← not_iff_not, ih]
      tauto
    · simp only [decide_eq_false hcut, Bool.false_eq_true, ↓reduceIte]
      have heq : a ∈ S ↔ b ∈ S := by
        by_contra hne
        exact hcut (hmem.mpr hne)
      rw [ih, heq]

private lemma list_toFinset_inter_card_eq_filter {α : Type*} [DecidableEq α]
    (l : List α) (hnodup : l.Nodup) (P : α → Prop) [DecidablePred P] :
    ((l.toFinset : Set α) ∩ {x | P x}).ncard = (l.filter (fun x => decide (P x))).length := by
  have hfn : (l.filter (fun x => decide (P x))).Nodup := hnodup.filter _
  have heq : (l.toFinset : Set α) ∩ {x | P x} = ((l.filter (fun x => decide (P x))).toFinset : Set α) := by
    ext x
    simp
  rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hfn]

private lemma hasHamiltonianCircle_of_spanning_cycle {W : Type*} [Finite W] {H : SimpleGraph W}
    {v₀ : W} (p : H.Walk v₀ v₀) (hcyc : p.IsCycle) (hspan : ∀ w : W, w ∈ p.support) :
    HasHamiltonianCircle H := by
  let F : Set (Sym2 W) := {e | e ∈ p.edges}
  have hF_eq : F = (p.edges.toFinset : Set (Sym2 W)) := by ext e; simp [F]
  have hF_ne : F.Nonempty := by
    have hpos : 0 < p.edges.length := by
      rw [SimpleGraph.Walk.length_edges]
      exact lt_of_lt_of_le (by decide : 0 < 3) hcyc.three_le_length
    cases h : p.edges with
    | nil => simp [h] at hpos
    | cons e _ => exact ⟨e, by simp [F, h]⟩
  have hF_sub : F ⊆ H.edgeSet := fun e he => p.edges_subset_edgeSet he
  have hF_cyc : InCycleSpace H F := by
    refine ⟨hF_sub, fun S _ => ?_⟩
    rw [hF_eq]
    have hcard := list_toFinset_inter_card_eq_filter p.edges hcyc.edges_nodup (fun e => e ∈ edgeCut H S)
    change Even (((p.edges.toFinset : Set (Sym2 W)) ∩ {e | e ∈ edgeCut H S}).ncard)
    rw [hcard]
    exact (walk_crossing_parity p).mpr Iff.rfl
  -- Every vertex in a cycle is incident to exactly 2 edges of p.edges.
  have hdeg_two : ∀ w : W, (F ∩ edgeCut H {w}).ncard = 2 := by
    intro w
    let q : H.Walk w w := p.rotate w (hspan w)
    have hq_cyc : q.IsCycle := hcyc.rotate (hspan w)
    have hq_edges : F = {e | e ∈ q.edges} := by
      ext e
      simp only [F, q, Set.mem_ofPred_eq, SimpleGraph.Walk.rotate]
      have hspec := SimpleGraph.Walk.take_spec p (hspan w)
      have heq_edges : p.edges = (p.takeUntil w (hspan w)).edges ++ (p.dropUntil w (hspan w)).edges := by
        conv_lhs => rw [← hspec]
        exact SimpleGraph.Walk.edges_append _ _
      rw [heq_edges, SimpleGraph.Walk.edges_append, List.mem_append, List.mem_append, or_comm]
    have hq_eq : F = (q.edges.toFinset : Set (Sym2 W)) := by
      ext e; simp [hq_edges]
    cases hq : q with
    | nil =>
      have := hq_cyc.three_le_length
      simp [hq] at this
    | @cons _ a _ ha q₁ =>
      cases hq₁ : q₁.reverse with
      | nil =>
        have := hq_cyc.three_le_length
        have hlen : q₁.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hq₁
          simpa using this
        simp [hq, hlen] at this
      | @cons _ b _ hb q₂ =>
        -- q = cons ha (q₂.reverse.concat hb.symm)
        have hq_mem_cut : ∀ e ∈ q.edges, e ∈ edgeCut H {w} ↔ e = s(w, a) ∨ e = s(w, b) := by
          intro e he
          rw [hq, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he1
          · simp only [true_or, iff_true]
            exact ⟨H.mem_edgeSet.mpr ha, w, Set.mem_singleton w, a,
              fun h => H.loopless.irrefl w (by simp [Set.mem_singleton_iff.mp h] at ha), rfl⟩
          · have he_rev : e ∈ q₁.reverse.edges := by
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
              exact he1
            rw [hq₁, SimpleGraph.Walk.edges_cons, List.mem_cons] at he_rev
            rcases he_rev with rfl | he2
            · simp only [or_true, iff_true]
              exact ⟨H.mem_edgeSet.mpr hb, w, Set.mem_singleton w, b,
                fun h => H.loopless.irrefl w (by simp [Set.mem_singleton_iff.mp h] at hb), rfl⟩
            · have hw_not_q2 : w ∉ q₂.support := by
                have hnd : q.support.tail.Nodup := hq_cyc.support_nodup
                have hq_rev_supp : q₁.reverse.support = w :: q₂.support := by
                  rw [hq₁, SimpleGraph.Walk.support_cons]
                have htail_eq : q.support.tail = q₁.support := by
                  rw [hq, SimpleGraph.Walk.support_cons, List.tail_cons]
                rw [htail_eq] at hnd
                have hnd_rev : q₁.reverse.support.Nodup := by
                  rw [SimpleGraph.Walk.support_reverse]
                  exact List.nodup_reverse.mpr hnd
                rw [hq_rev_supp, List.nodup_cons] at hnd_rev
                exact hnd_rev.1
              have hnot_mem : w ∉ e := by
                intro hwe
                induction e using Sym2.ind with
                | _ x y =>
                  rw [Sym2.mem_iff] at hwe
                  rcases hwe with rfl | rfl
                  · exact hw_not_q2 (q₂.fst_mem_support_of_mem_edges he2)
                  · exact hw_not_q2 (q₂.snd_mem_support_of_mem_edges he2)
              constructor
              · rintro ⟨_, x, hx, y, _, rfl⟩
                rw [Set.mem_singleton_iff.mp hx] at hnot_mem
                exact absurd (Sym2.mem_mk_left w y) hnot_mem
              · rintro (rfl | rfl)
                · exact absurd (Sym2.mem_mk_left w a) hnot_mem
                · exact absurd (Sym2.mem_mk_left w b) hnot_mem
        have hab_ne : s(w, a) ≠ s(w, b) := by
          intro heq
          have ha_eq_b : a = b := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
            · exact h
            · exact absurd h1 (H.ne_of_adj hb)
          subst ha_eq_b
          have hnd : q.edges.Nodup := hq_cyc.edges_nodup
          rw [hq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          have hmem1 : s(w, a) ∈ q₁.edges := by
            have : s(w, a) ∈ q₁.reverse.edges := by rw [hq₁, SimpleGraph.Walk.edges_cons]; simp
            rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
          exact hnd.1 hmem1
        have hset_eq : F ∩ edgeCut H {w} = ({s(w, a), s(w, b)} : Set (Sym2 W)) := by
          ext e
          simp only [hq_edges, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨he, hcut⟩
            exact (hq_mem_cut e he).mp hcut
          · rintro (rfl | rfl)
            · have hm : s(w, a) ∈ q.edges := by rw [hq, SimpleGraph.Walk.edges_cons]; simp
              exact ⟨hm, (hq_mem_cut s(w, a) hm).mpr (Or.inl rfl)⟩
            · have hm1 : s(w, b) ∈ q₁.edges := by
                have : s(w, b) ∈ q₁.reverse.edges := by rw [hq₁, SimpleGraph.Walk.edges_cons]; simp
                rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
              have hm : s(w, b) ∈ q.edges := by
                rw [hq, SimpleGraph.Walk.edges_cons]
                exact List.mem_cons_of_mem _ hm1
              exact ⟨hm, (hq_mem_cut s(w, b) hm).mpr (Or.inr rfl)⟩
        rw [hset_eq, Set.ncard_pair hab_ne]
  refine ⟨F, hF_ne, hF_cyc, ?_, ?_⟩
  · -- Minimality: in any nonempty even subset K ⊆ F, every vertex incident to K has both F-edges in K.
    intro K hKsub hKne hKcyc
    have hlocal : ∀ w : W, (∃ e ∈ K, w ∈ e) → ∀ e ∈ F, w ∈ e → e ∈ K := by
      intro w ⟨e₁, he₁K, hw₁⟩ e₂ he₂F hw₂
      have hcut_sub : K ∩ edgeCut H {w} ⊆ F ∩ edgeCut H {w} :=
        Set.inter_subset_inter_left _ hKsub
      have hcut_fin : (edgeCut H {w}).Finite := Set.toFinite _
      have heven : Even ((K ∩ edgeCut H {w}).ncard) := hKcyc.2 {w} hcut_fin
      have hle : (K ∩ edgeCut H {w}).ncard ≤ 2 := by
        calc (K ∩ edgeCut H {w}).ncard ≤ (F ∩ edgeCut H {w}).ncard :=
              Set.ncard_le_ncard hcut_sub ((Set.toFinite _))
          _ = 2 := hdeg_two w
      have hmem_cut : ∀ e, e ∈ H.edgeSet → w ∈ e → e ∈ edgeCut H {w} := by
        intro e heH hwe
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : H.Adj x y := H.mem_edgeSet.mp heH
          rw [Sym2.mem_iff] at hwe
          rcases hwe with rfl | rfl
          · exact ⟨heH, w, Set.mem_singleton w, y,
              fun hy => H.ne_of_adj hxy (Set.mem_singleton_iff.mp hy).symm, rfl⟩
          · exact ⟨heH, w, Set.mem_singleton w, x,
              fun hx => H.ne_of_adj hxy (Set.mem_singleton_iff.mp hx), Sym2.eq_swap⟩
      have he₁_in : e₁ ∈ K ∩ edgeCut H {w} := ⟨he₁K, hmem_cut e₁ (hF_sub (hKsub he₁K)) hw₁⟩
      have hpos : 0 < (K ∩ edgeCut H {w}).ncard :=
        Set.ncard_pos (Set.toFinite _) |>.mpr ⟨e₁, he₁_in⟩
      have hcard_eq : (K ∩ edgeCut H {w}).ncard = 2 := by
        rcases heven with ⟨k, hk⟩
        omega
      have heq_set : K ∩ edgeCut H {w} = F ∩ edgeCut H {w} :=
        Set.eq_of_subset_of_ncard_le hcut_sub (by rw [hcard_eq, hdeg_two w]) (Set.toFinite _)
      have he₂_in : e₂ ∈ F ∩ edgeCut H {w} := ⟨he₂F, hmem_cut e₂ (hF_sub he₂F) hw₂⟩
      rw [← heq_set] at he₂_in
      exact he₂_in.1
    -- Since p is a single walk containing all of F, propagate membership in K along p.
    have hprop : ∀ {x y : W} (q : H.Walk x y), (∀ e ∈ q.edges, e ∈ F) →
        (∃ e ∈ q.edges, e ∈ K) → ∀ e ∈ q.edges, e ∈ K := by
      intro x y q
      induction q with
      | nil => intro _ _ e he; simp at he
      | @cons a b _ hab r ih =>
        intro hrF ⟨e₀, he₀, he₀K⟩
        have hheadF : s(a, b) ∈ F := hrF s(a, b) (by simp)
        have htailF : ∀ e ∈ r.edges, e ∈ F := fun e he => hrF e (List.mem_cons_of_mem _ he)
        have hheadK : s(a, b) ∈ K := by
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he₀
          rcases he₀ with rfl | he₀r
          · exact he₀K
          · -- First propagate in r to find an edge incident to b, then step to s(a, b).
            have hall_r : ∀ e ∈ r.edges, e ∈ K := ih htailF ⟨e₀, he₀r, he₀K⟩
            cases r with
            | nil => simp at he₀r
            | @cons _ c _ hbc r' =>
              have hbcK : s(b, c) ∈ K := hall_r s(b, c) (by simp)
              exact hlocal b ⟨s(b, c), hbcK, Sym2.mem_mk_left b c⟩ s(a, b) hheadF (Sym2.mem_mk_right a b)
        intro e he
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | her
        · exact hheadK
        · cases r with
          | nil => simp at her
          | @cons _ c _ hbc r' =>
            have hbcF : s(b, c) ∈ F := htailF s(b, c) (by simp)
            have hbcK : s(b, c) ∈ K :=
              hlocal b ⟨s(a, b), hheadK, Sym2.mem_mk_right a b⟩ s(b, c) hbcF (Sym2.mem_mk_left b c)
            exact ih htailF ⟨s(b, c), by simp, hbcK⟩ e her
    apply Set.Subset.antisymm hKsub
    intro e heF
    rcases hKne with ⟨e₀, he₀K⟩
    exact hprop p (fun _ h => h) ⟨e₀, hKsub he₀K, he₀K⟩ e heF
  · intro w
    have hpos : (F ∩ edgeCut H {w}).ncard = 2 := hdeg_two w
    have hne : (F ∩ edgeCut H {w}).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    rcases hne with ⟨e, heF, _, x, hx, y, _, rfl⟩
    rw [Set.mem_singleton_iff.mp hx] at heF
    exact ⟨y, heF⟩

private def transport_from_equiv {V W : Type*} {G : SimpleGraph V} (e : V ≃ W) :
    G ≃g SimpleGraph.comap e.symm G where
  toEquiv := e
  map_rel_iff' := fun {a b} => by simp

/-! ### Target hypotheses -/

/-- Finite Thomassen conjecture: every finite connected graph on `Fin n` whose line graph is
four-vertex-connected has a classical spanning cycle in its line graph. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    IsFourVertexConnected G.lineGraph →
    ∃ (v : G.edgeSet) (p : G.lineGraph.Walk v v), p.IsCycle ∧ ∀ w : G.edgeSet, w ∈ p.support

/-- Countably infinite Mohar conjecture: every connected locally finite graph on `ℕ` whose line
graph is four-vertex-connected has a Hamiltonian circle in its line graph. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph ℕ), G.Connected →
    (∀ v : ℕ, (G.neighborSet v).Finite) →
    IsFourVertexConnected G.lineGraph →
    HasHamiltonianCircle G.lineGraph

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs.main := by
  intro h1 h2 V G hfin
  have hLG : IsFourVertexConnected G.lineGraph → HasHamiltonianCircle G.lineGraph := by
    intro h4
    obtain ⟨emb⟩ := h4.1
    let e₀ : G.edgeSet := emb ⟨0, by decide⟩
    obtain ⟨v₀, hv₀⟩ : ∃ v : V, v ∈ (e₀.1 : Sym2 V) := by
      rcases e₀ with ⟨ec, _⟩
      induction ec using Sym2.ind with
      | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
    let C : Set V := {v : V | G.Reachable v₀ v}
    let G' : SimpleGraph C := G.induce C
    have hLG_conn : G.lineGraph.Connected := lineGraph_connected_of_fourVC h4
    have hG'_conn : G'.Connected := component_connected v₀
    have hG'_fin : ∀ v : C, (G'.neighborSet v).Finite := by
      intro v
      have hinj : Function.Injective (Subtype.val : C → V) := Subtype.val_injective
      have hsub : Subtype.val '' G'.neighborSet v ⊆ G.neighborSet v.1 := by
        rintro _ ⟨w, hw, rfl⟩
        exact hw
      exact ((hfin v.1).subset hsub).of_finite_image hinj.injOn
    have hC_count : Countable C := countable_of_connected_locallyFinite hG'_conn hG'_fin
    have he_in_C : ∀ e : G.edgeSet, ∀ u ∈ (e.1 : Sym2 V), u ∈ C := by
      intro e
      obtain ⟨p⟩ := hLG_conn e₀ e
      exact endpoints_in_component_of_walk p (fun u hu => by
        rcases e₀ with ⟨ec, hec⟩
        induction ec using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := G.mem_edgeSet.mp hec
          rw [Sym2.mem_iff] at hv₀ hu
          rcases hv₀ with rfl | rfl <;> rcases hu with rfl | rfl
          · exact SimpleGraph.Reachable.refl _
          · exact hxy.reachable
          · exact hxy.symm.reachable
          · exact SimpleGraph.Reachable.refl _)
    let φLG : G'.lineGraph ≃g G.lineGraph := {
      toFun := fun e => ⟨Sym2.map Subtype.val e.1, by
        rcases e with ⟨ec, hec⟩
        induction ec using Sym2.ind with
        | _ x y => exact G'.mem_edgeSet.mp hec⟩
      invFun := fun e => ⟨Sym2.pmap Subtype.mk e.1 (fun u hu => he_in_C e u hu), by
        rcases e with ⟨ec, hec⟩
        induction ec using Sym2.ind with
        | _ x y => exact G.mem_edgeSet.mp hec⟩
      left_inv := fun e => Subtype.ext (by
        rcases e with ⟨ec, hec⟩
        induction ec using Sym2.ind with
        | _ x y =>
          have hmem : ∀ a ∈ s(x.1, y.1), a ∈ C := fun a ha => by
            rw [Sym2.mem_iff] at ha
            rcases ha with rfl | rfl
            · exact x.2
            · exact y.2
          change Sym2.pmap Subtype.mk s(x.1, y.1) hmem = s(x, y)
          rfl)
      right_inv := fun e => Subtype.ext (by
        rcases e with ⟨ec, hec⟩
        induction ec using Sym2.ind with
        | _ x y =>
          have hmem : ∀ a ∈ s(x, y), a ∈ C := fun a ha =>
            he_in_C ⟨s(x, y), hec⟩ a ha
          change Sym2.map Subtype.val (Sym2.pmap Subtype.mk s(x, y) hmem) = s(x, y)
          rfl)
      map_rel_iff' := fun {e₁ e₂} => by
        simp only [SimpleGraph.lineGraph_adj_iff_exists, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨hne, w, hw1, hw2⟩
          rcases Sym2.mem_map.mp hw1 with ⟨v₁, hv₁, rfl⟩
          rcases Sym2.mem_map.mp hw2 with ⟨v₂, hv₂, hv_eq⟩
          have hv12 : v₁ = v₂ := Subtype.val_injective hv_eq.symm
          subst hv12
          exact ⟨fun h => hne (by simp [h]), v₁, hv₁, hv₂⟩
        · rintro ⟨hne, v, hv1, hv2⟩
          refine ⟨fun h => hne (Subtype.ext ((Sym2.map.injective Subtype.val_injective) (congrArg Subtype.val h))), v.1,
            Sym2.mem_map.mpr ⟨v, hv1, rfl⟩, Sym2.mem_map.mpr ⟨v, hv2, rfl⟩⟩
    }
    have h4' : IsFourVertexConnected G'.lineGraph := isFourVertexConnected_of_iso φLG.symm h4
    have hHC' : HasHamiltonianCircle G'.lineGraph := by
      rcases finite_or_infinite C with hCfin | hCinf
      · let e : C ≃ Fin (Nat.card C) := Finite.equivFin C
        let G₀ : SimpleGraph (Fin (Nat.card C)) := SimpleGraph.comap e.symm G'
        let ψ : G' ≃g G₀ := transport_from_equiv e
        let ψLG : G'.lineGraph ≃g G₀.lineGraph := lineGraphIsoOfIso ψ
        have hG₀_conn : G₀.Connected := by
          rw [SimpleGraph.connected_iff_exists_forall_reachable]
          refine ⟨ψ ⟨v₀, SimpleGraph.Reachable.refl v₀⟩, fun w => ?_⟩
          obtain ⟨p⟩ := hG'_conn ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ (ψ.symm w)
          exact ⟨(p.map ψ.toHom).copy rfl (ψ.apply_symm_apply w)⟩
        have h4₀ : IsFourVertexConnected G₀.lineGraph := isFourVertexConnected_of_iso ψLG h4'
        obtain ⟨v, p, hcyc, hspan⟩ := h1 (Nat.card C) G₀ hG₀_conn h4₀
        have hHC₀ : HasHamiltonianCircle G₀.lineGraph :=
          hasHamiltonianCircle_of_spanning_cycle p hcyc hspan
        exact hasHamiltonianCircle_of_iso ψLG.symm hHC₀
      · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := C) (β := ℕ)
        let G₀ : SimpleGraph ℕ := SimpleGraph.comap e.symm G'
        let ψ : G' ≃g G₀ := transport_from_equiv e
        let ψLG : G'.lineGraph ≃g G₀.lineGraph := lineGraphIsoOfIso ψ
        have hG₀_conn : G₀.Connected := by
          rw [SimpleGraph.connected_iff_exists_forall_reachable]
          refine ⟨ψ ⟨v₀, SimpleGraph.Reachable.refl v₀⟩, fun w => ?_⟩
          obtain ⟨p⟩ := hG'_conn ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ (ψ.symm w)
          exact ⟨(p.map ψ.toHom).copy rfl (ψ.apply_symm_apply w)⟩
        have hG₀_fin : ∀ v : ℕ, (G₀.neighborSet v).Finite := by
          intro v
          have hsub : G₀.neighborSet v ⊆ ψ '' G'.neighborSet (ψ.symm v) := by
            intro w hw
            refine ⟨ψ.symm w, ?_, by simp⟩
            exact (ψ.symm.map_rel_iff).mpr hw
          exact ((hG'_fin (ψ.symm v)).image ψ).subset hsub
        have h4₀ : IsFourVertexConnected G₀.lineGraph := isFourVertexConnected_of_iso ψLG h4'
        have hHC₀ : HasHamiltonianCircle G₀.lineGraph := h2 G₀ hG₀_conn hG₀_fin h4₀
        exact hasHamiltonianCircle_of_iso ψLG.symm hHC₀
    exact hasHamiltonianCircle_of_iso φLG hHC'
  exact ⟨fun hedge => hLG (lineGraph_fourVertexConnected G hedge), hLG⟩

end OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R2
