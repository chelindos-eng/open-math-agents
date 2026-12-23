import OMAReductions.R_opg_the_circular_embedding_conjecture_R1

-- Credit: @chelindos-eng

/-!
# The Circular Embedding Conjecture (Non-Cycle 2-Connected Graphs): 3-Connected Reduction

Reduces opg-the-circular-embedding-conjecture.R1.H2 unconditionally to 3-connected finite simple
graphs on Fin n with 
 ≥ 5, split into the cubic and non-cubic cases.

Unconditionally proved in this file:
1. Cycle base case (hasCircularEmbedding_of_isCycles, adapted from @AlfredMelson / @marcusbuffett).
2. K_4 base case (hasCircularEmbedding_of_card_four_threeConn): every 3-connected graph on 4
   vertices is isomorphic to K_4, embedded with its 4 triangle faces.
3. 2-vertex-cut gluing (circularEmbedding_glue_twoCut, 	woConnected_of_twoCut_side,
   cycle_glue_edge, link_del_connected): given a 2-cut {u, w} splitting G into strictly
   smaller 2-connected graphs G₁, G₂ with the virtual edge s(u, w) added, any circular
   embeddings of G₁ and G₂ splice along s(u, w) into a circular embedding of G (both when
   G.Adj u w and when ¬ G.Adj u w). Link connectivity at u and w follows from a
   handshaking/parity argument showing that deleting one vertex from a finite connected
   2-regular graph leaves it connected. This subsumes degree-2 vertex suppression completely.
4. Strong induction on Fintype.card V, minimum degree ≥ 3 for 3-connected graphs with
   5 ≤ Fintype.card V, and isomorphism transport to Fin n (hasCircularEmbedding_map,
   adapted from @Oceanswave).

Hypotheses remaining:
* H1: 3-connected cubic graphs on Fin n with 5 ≤ n.
* H2: 3-connected graphs on Fin n with 5 ≤ n and at least one vertex of degree ≥ 4.
-/

namespace OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R2

open OMA.S_opg_the_circular_embedding_conjecture SimpleGraph

-- Helpers for opg-the-circular-embedding-conjecture.R1.H2.R2 (SpecB)

private lemma hasCircularEmbedding_map {V W : Type} {H : SimpleGraph V} {G : SimpleGraph W}
    (iso : H ≃g G) (hce : HasCircularEmbedding H) : HasCircularEmbedding G := by
  obtain ⟨k, face, hcyc, hcov, hlink⟩ := hce
  let face' : Fin k → Σ u : W, G.Walk u u :=
    fun i => ⟨iso (face i).1, (face i).2.map iso.toHom⟩
  refine ⟨k, face', ?_, ?_, ?_⟩
  · intro i
    exact (SimpleGraph.Walk.isCycle_map_iff_of_injective iso.injective).mpr (hcyc i)
  · intro e he
    let e₀ : Sym2 V := Sym2.map iso.symm e
    have he₀_mem : e₀ ∈ H.edgeSet := by
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        change s(iso.symm x, iso.symm y) ∈ H.edgeSet
        rw [SimpleGraph.mem_edgeSet]
        exact iso.symm.map_rel_iff.mpr he
    have he_eq : Sym2.map iso e₀ = e := by
      simp only [e₀, Sym2.map_map]
      have hcomp : (iso : V → W) ∘ (iso.symm : W → V) = id := by
        ext x; exact iso.apply_symm_apply x
      rw [hcomp, Sym2.map_id]; rfl
    have hset : {i : Fin k | e ∈ (face' i).2.edges} = {i : Fin k | e₀ ∈ (face i).2.edges} := by
      ext i
      simp only [Set.mem_ofPred_eq, face', SimpleGraph.Walk.edges_map, List.mem_map]
      constructor
      · rintro ⟨a, ha, hmap⟩
        have ha_eq : a = e₀ := by
          have h1 := congrArg (Sym2.map iso.symm) hmap
          simp only [Sym2.map_map] at h1
          have hcomp : (iso.symm : W → V) ∘ (iso : V → W) = id := by
            ext x; exact iso.symm_apply_apply x
          change Sym2.map ((iso.symm : W → V) ∘ (iso : V → W)) a = e₀ at h1
          rw [hcomp, Sym2.map_id] at h1
          exact h1
        exact ha_eq ▸ ha
      · intro ha
        exact ⟨e₀, ha, he_eq⟩
    rw [hset]
    exact hcov e₀ he₀_mem
  · intro v e he f hf hve hvf
    let e₀ : Sym2 V := Sym2.map iso.symm e
    let f₀ : Sym2 V := Sym2.map iso.symm f
    have hmem_edge : ∀ x : Sym2 W, x ∈ G.edgeSet → Sym2.map iso.symm x ∈ H.edgeSet := by
      intro x hx
      induction x using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at hx
        change s(iso.symm a, iso.symm b) ∈ H.edgeSet
        rw [SimpleGraph.mem_edgeSet]
        exact iso.symm.map_rel_iff.mpr hx
    have hve₀ : iso.symm v ∈ e₀ := Sym2.mem_map.mpr ⟨v, hve, rfl⟩
    have hvf₀ : iso.symm v ∈ f₀ := Sym2.mem_map.mpr ⟨v, hvf, rfl⟩
    have hrt := hlink (iso.symm v) e₀ (hmem_edge e he) f₀ (hmem_edge f hf) hve₀ hvf₀
    have hlift : ∀ a b : Sym2 V, Relation.ReflTransGen (CornerAdj face (iso.symm v)) a b →
        Relation.ReflTransGen (CornerAdj face' v) (Sym2.map iso a) (Sym2.map iso b) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine ih.tail ?_
        obtain ⟨i, hne, hva, hvb, hae, hbe⟩ := hstep
        refine ⟨i, fun heq => hne (Sym2.map.injective iso.injective heq),
          Sym2.mem_map.mpr ⟨iso.symm v, hva, iso.apply_symm_apply v⟩,
          Sym2.mem_map.mpr ⟨iso.symm v, hvb, iso.apply_symm_apply v⟩, ?_, ?_⟩
        · simp only [face', SimpleGraph.Walk.edges_map, List.mem_map]; exact ⟨_, hae, rfl⟩
        · simp only [face', SimpleGraph.Walk.edges_map, List.mem_map]; exact ⟨_, hbe, rfl⟩
    have hres := hlift e₀ f₀ hrt
    have hcancel : ∀ x : Sym2 W, Sym2.map iso (Sym2.map iso.symm x) = x := by
      intro x
      simp only [Sym2.map_map]
      have hcomp : (iso : V → W) ∘ (iso.symm : W → V) = id := by
        ext z; exact iso.apply_symm_apply z
      rw [hcomp, Sym2.map_id]; rfl
    rwa [hcancel e, hcancel f] at hres

/-- Lemma 1: Cycle case (adapted from R1.H1). -/
private lemma hasCircularEmbedding_of_isCycles {V : Type} [Fintype V] (G : SimpleGraph V)
    (h2c : TwoConnected G) (hg : G.IsCycles) : HasCircularEmbedding G := by
  classical
  obtain ⟨hcard, hconn, _⟩ := h2c
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let v : V := Classical.arbitrary V
  obtain ⟨p, hp, hverts⟩ := hg.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (v := v) rfl (hconn.preconnected.exists_adj_of_nontrivial v)
  have hall : ∀ e ∈ G.edgeSet, e ∈ p.edges := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      exact Walk.adj_toSubgraph_iff_mem_edges.mp
        ((hp.adj_toSubgraph_iff_of_isCycles hg
          (hverts.symm ▸ ConnectedComponent.sound (hconn.preconnected a v)) b).mpr h)
  refine ⟨2, fun _ => ⟨v, p⟩, fun _ => hp, ?_, ?_⟩
  · intro e he
    simp [hall e he]
  · intro w e he f hf hwe hwf
    rcases eq_or_ne e f with rfl | h
    · exact .refl
    · exact .single ⟨0, h, hwe, hwf, hall e he, hall f hf⟩

/-- Helper: triangle cycle in `⊤ : SimpleGraph (Fin 4)`. -/
private def k4Tri (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (⊤ : SimpleGraph (Fin 4)).Walk a a :=
  Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))

private lemma k4Tri_isCycle (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (k4Tri a b c hab hbc hca).IsCycle := by
  refine ⟨⟨Walk.IsTrail.mk ?_, by simp [k4Tri]⟩, ?_⟩
  · simp only [k4Tri, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true, not_or]
    exact ⟨⟨by tauto, by tauto⟩, by tauto⟩
  · simp only [k4Tri, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
    exact ⟨⟨hbc, hab.symm⟩, hca, not_false⟩

private lemma k4_tri_exists (v a b c d : Fin 4)
    (hab : a ≠ b) (hcd : c ≠ d) (hv1 : v ∈ s(a, b)) (hv2 : v ∈ s(c, d)) :
    let edges0 := [s((0 : Fin 4), 1), s(1, 2), s(2, 0)]
    let edges1 := [s((0 : Fin 4), 1), s(1, 3), s(3, 0)]
    let edges2 := [s((0 : Fin 4), 2), s(2, 3), s(3, 0)]
    let edges3 := [s((1 : Fin 4), 2), s(2, 3), s(3, 1)]
    (s(a, b) ∈ edges0 ∧ s(c, d) ∈ edges0) ∨
    (s(a, b) ∈ edges1 ∧ s(c, d) ∈ edges1) ∨
    (s(a, b) ∈ edges2 ∧ s(c, d) ∈ edges2) ∨
    (s(a, b) ∈ edges3 ∧ s(c, d) ∈ edges3) := by
  decide +revert

/-- Explicit circular embedding of `K₄` using its 4 triangle faces. -/
private lemma hasCircularEmbedding_K4 : HasCircularEmbedding (⊤ : SimpleGraph (Fin 4)) := by
  let face : Fin 4 → Σ u : Fin 4, (⊤ : SimpleGraph (Fin 4)).Walk u u
    | ⟨0, _⟩ => ⟨0, k4Tri 0 1 2 (by decide) (by decide) (by decide)⟩
    | ⟨1, _⟩ => ⟨0, k4Tri 0 1 3 (by decide) (by decide) (by decide)⟩
    | ⟨2, _⟩ => ⟨0, k4Tri 0 2 3 (by decide) (by decide) (by decide)⟩
    | ⟨3, _⟩ => ⟨1, k4Tri 1 2 3 (by decide) (by decide) (by decide)⟩
  refine ⟨4, face, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> exact k4Tri_isCycle _ _ _ _ _ _
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at he
      have hcard : ({i : Fin 4 | s(a, b) ∈ (face i).2.edges} : Set (Fin 4)).ncard =
          (Finset.univ.filter (fun i : Fin 4 => s(a, b) ∈ (face i).2.edges)).card := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext i; simp
      rw [hcard]
      fin_cases a <;> fin_cases b <;> simp_all [face, k4Tri] <;> decide
  · intro v e he f hf hve hvf
    rcases eq_or_ne e f with rfl | hne
    · exact .refl
    refine .single ?_
    induction e using Sym2.ind with
    | _ a b =>
      induction f using Sym2.ind with
      | _ c d =>
        rw [mem_edgeSet] at he hf
        have htri := k4_tri_exists v a b c d he hf hve hvf
        rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨0, hne, hve, hvf, h1, h2⟩
        · exact ⟨1, hne, hve, hvf, h1, h2⟩
        · exact ⟨2, hne, hve, hvf, h1, h2⟩
        · exact ⟨3, hne, hve, hvf, h1, h2⟩

/-- Lemma 2: A 3-connected graph on 4 vertices is isomorphic to `K₄` and admits a circular embedding. -/
private lemma hasCircularEmbedding_of_card_four_threeConn {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 4)
    (h3c : ∀ u v : V, (G.induce ({u, v} : Set V)ᶜ).Connected) : HasCircularEmbedding G := by
  classical
  have htop : G = ⊤ := by
    ext x y
    constructor
    · exact fun h => G.ne_of_adj h
    · intro hxy
      change x ≠ y at hxy
      have hrem_card : ((Finset.univ.erase x).erase y).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
      obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hrem_card
      have hu_mem : u ∈ (Finset.univ.erase x).erase y := huv_eq ▸ Finset.mem_insert_self u {v}
      have hv_mem : v ∈ (Finset.univ.erase x).erase y :=
        huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hux : u ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_mem).2).1
      have huy : u ≠ y := (Finset.mem_erase.mp hu_mem).1
      have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_mem).2).1
      have hvy : v ≠ y := (Finset.mem_erase.mp hv_mem).1
      have hx_in : x ∈ ({u, v} : Set V)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hux.symm, hvx.symm⟩
      have hy_in : y ∈ ({u, v} : Set V)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨huy.symm, hvy.symm⟩
      obtain ⟨p⟩ := (h3c u v) ⟨x, hx_in⟩ ⟨y, hy_in⟩
      cases p with
      | nil => exact absurd rfl hxy
      | @cons _ z _ hadj _ =>
        have hz_cases : z.1 = x ∨ z.1 = y := by
          by_contra hnot
          push Not at hnot
          have hz_mem : z.1 ∈ (Finset.univ.erase x).erase y :=
            Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ _⟩⟩
          rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at hz_mem
          exact z.2 hz_mem
        rcases hz_cases with hzx | hzy
        · exact absurd hzx.symm (G.ne_of_adj hadj)
        · exact hzy ▸ hadj
  have e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let iso : (⊤ : SimpleGraph (Fin 4)) ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        rw [htop]
        change e a ≠ e b ↔ a ≠ b
        exact e.injective.ne_iff }
  exact hasCircularEmbedding_map iso hasCircularEmbedding_K4

/-- Vertex subset for one side of a 2-cut `{u, w}` determined by a predicate `P` on components. -/
private def twoCutSide {V : Type} [Fintype V] (G : SimpleGraph V) (u w : V)
    (P : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop) : Set V :=
  {x | x = u ∨ x = w ∨
    ∃ h : x ∈ ({u, w} : Set V)ᶜ, P ((G.induce ({u, w} : Set V)ᶜ).connectedComponentMk ⟨x, h⟩)}

/-- Graph on one side of a 2-cut `{u, w}` with the virtual edge `s(u, w)` added. -/
private def twoCutGraph {V : Type} [Fintype V] (G : SimpleGraph V) (u w : V)
    (P : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop) :
    SimpleGraph (twoCutSide G u w P) where
  Adj x y := x ≠ y ∧ (G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(u, w))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h1 => Or.inl h1.symm)
    (fun h2 => Or.inr (by rwa [Sym2.eq_swap] at h2))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma mem_twoCutSide_u {V : Type} [Fintype V] (G : SimpleGraph V) (u w : V)
    (P : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop) :
    u ∈ twoCutSide G u w P := Or.inl rfl

private lemma mem_twoCutSide_w {V : Type} [Fintype V] (G : SimpleGraph V) (u w : V)
    (P : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop) :
    w ∈ twoCutSide G u w P := Or.inr (Or.inl rfl)

private lemma eq_u_or_w_of_adj_not_mem_twoCutSide {V : Type} [Fintype V] (G : SimpleGraph V)
    (u w : V) (P : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop)
    {x y : V} (hxy : G.Adj x y) (hx : x ∈ twoCutSide G u w P) (hy : y ∉ twoCutSide G u w P) :
    x = u ∨ x = w := by
  rcases hx with hxu | hxw | ⟨hxc, hPx⟩
  · exact Or.inl hxu
  · exact Or.inr hxw
  · exfalso
    have hyc : y ∈ ({u, w} : Set V)ᶜ := fun h => by
      rcases h with hyu | hyw
      · exact hy (hyu ▸ mem_twoCutSide_u G u w P)
      · exact hy (hyw ▸ mem_twoCutSide_w G u w P)
    have hmk : (G.induce ({u, w} : Set V)ᶜ).connectedComponentMk ⟨x, hxc⟩ =
        (G.induce ({u, w} : Set V)ᶜ).connectedComponentMk ⟨y, hyc⟩ :=
      ConnectedComponent.sound
        (Walk.cons (G := G.induce ({u, w} : Set V)ᶜ) (u := ⟨x, hxc⟩) (v := ⟨y, hyc⟩) hxy Walk.nil).reachable
    exact hy (Or.inr (Or.inr ⟨hyc, hmk ▸ hPx⟩))

private lemma walk_exit_twoCutSide {V : Type} [Fintype V] (G : SimpleGraph V)
    (u w : V) (P : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop)
    {x y : V} (p : G.Walk x y) (hx : x ∉ twoCutSide G u w P) (hy : y ∈ twoCutSide G u w P) :
    ∃ (e : V) (q : G.Walk e y),
      (e = u ∨ e = w) ∧ q.length < p.length ∧ (∀ v ∈ q.support, v ∈ p.support) := by
  induction p with
  | nil => exact absurd hy hx
  | @cons a b c hadj r ih =>
    by_cases hb : b ∈ twoCutSide G u w P
    · refine ⟨b, r, eq_u_or_w_of_adj_not_mem_twoCutSide G u w P hadj.symm hb hx,
        by simp, fun v hv => by simp [hv]⟩
    · obtain ⟨e, q, he, hlen, hsub⟩ := ih hb hy
      exact ⟨e, q, he, by simp; omega, fun v hv => by simp [hsub v hv]⟩

private lemma reroute_twoCutSide {V : Type} [Fintype V] (G : SimpleGraph V)
    (u w : V) (P : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop)
    (avoid : Set V) :
    ∀ (k : ℕ) {x y : V} (p : G.Walk x y), p.length ≤ k →
      (hx : x ∈ twoCutSide G u w P) → (hy : y ∈ twoCutSide G u w P) →
      (∀ v ∈ p.support, v ∉ avoid) →
      ∃ q : (twoCutGraph G u w P).Walk ⟨x, hx⟩ ⟨y, hy⟩, ∀ v ∈ q.support, v.1 ∉ avoid := by
  intro k
  induction k with
  | zero =>
    intro x y p hlen hx hy hp
    cases p with
    | nil => exact ⟨Walk.nil, fun v hv => by
        simp only [Walk.support_nil, List.mem_singleton] at hv
        subst hv; exact hp x (by simp)⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro x y p hlen hx hy hp
    cases p with
    | nil => exact ⟨Walk.nil, fun v hv => by
        simp only [Walk.support_nil, List.mem_singleton] at hv
        subst hv; exact hp x (by simp)⟩
    | @cons _ b _ hadj r =>
      have hlen_r : r.length ≤ k := by simp at hlen; omega
      have hpr : ∀ v ∈ r.support, v ∉ avoid := fun v hv => hp v (by simp [hv])
      have hx_av : x ∉ avoid := hp x (by simp)
      by_cases hb : b ∈ twoCutSide G u w P
      · obtain ⟨q, hq⟩ := ih r hlen_r hb hy hpr
        have hstep : (twoCutGraph G u w P).Adj ⟨x, hx⟩ ⟨b, hb⟩ :=
          ⟨fun h => G.ne_of_adj hadj (congrArg Subtype.val h), Or.inl hadj⟩
        exact ⟨Walk.cons hstep q, fun v hv => by
          simp only [Walk.support_cons, List.mem_cons] at hv
          exact hv.elim (fun h => h ▸ hx_av) (hq v)⟩
      · have hx_uw : x = u ∨ x = w := eq_u_or_w_of_adj_not_mem_twoCutSide G u w P hadj hx hb
        obtain ⟨e, r', he_uw, hr'_len, hr'_sub⟩ := walk_exit_twoCutSide G u w P r hb hy
        have he_mem : e ∈ twoCutSide G u w P :=
          he_uw.elim (fun h => h ▸ mem_twoCutSide_u G u w P) (fun h => h ▸ mem_twoCutSide_w G u w P)
        have hlen_r' : r'.length ≤ k := by omega
        have hpr' : ∀ v ∈ r'.support, v ∉ avoid := fun v hv => hpr v (hr'_sub v hv)
        obtain ⟨q, hq⟩ := ih r' hlen_r' he_mem hy hpr'
        by_cases hxe : x = e
        · subst hxe
          exact ⟨q, hq⟩
        · have hsym : s(x, e) = s(u, w) := by
            rcases hx_uw with rfl | rfl <;> rcases he_uw with rfl | rfl
            · exact absurd rfl hxe
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hxe
          have hstep : (twoCutGraph G u w P).Adj ⟨x, hx⟩ ⟨e, he_mem⟩ :=
            ⟨fun h => hxe (congrArg Subtype.val h), Or.inr hsym⟩
          exact ⟨Walk.cons hstep q, fun v hv => by
            simp only [Walk.support_cons, List.mem_cons] at hv
            exact hv.elim (fun h => h ▸ hx_av) (hq v)⟩

/-- Lemma 3: Both sides of a 2-cut (with virtual edge `s(u, w)`) are 2-connected and strictly smaller. -/
private lemma twoConnected_of_twoCut_side {V : Type} [Fintype V] (G : SimpleGraph V)
    (h2c : TwoConnected G) {u w : V} (huw : u ≠ w)
    (P : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop)
    [Fintype (twoCutSide G u w P)]
    (hP_pos : ∃ c, P c) (hP_neg : ∃ c, ¬ P c) :
    3 ≤ Fintype.card (twoCutSide G u w P) ∧
    Fintype.card (twoCutSide G u w P) < Fintype.card V ∧
    TwoConnected (twoCutGraph G u w P) := by
  classical
  have hcard_ge : 3 ≤ Fintype.card (twoCutSide G u w P) := by
    obtain ⟨c, hc⟩ := hP_pos
    obtain ⟨⟨a, ha⟩, rfl⟩ := c.exists_rep
    have ha_mem : a ∈ twoCutSide G u w P := Or.inr (Or.inr ⟨ha, hc⟩)
    have hau : a ≠ u := fun h => ha (Or.inl h)
    have haw : a ≠ w := fun h => ha (Or.inr h)
    let S3 : Finset (twoCutSide G u w P) :=
      {⟨u, mem_twoCutSide_u G u w P⟩, ⟨w, mem_twoCutSide_w G u w P⟩, ⟨a, ha_mem⟩}
    have hS3 : S3.card = 3 := by
      simp only [S3]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [haw.symm]
      · simp [huw, hau.symm]
    exact hS3 ▸ Finset.card_le_univ S3
  have hcard_lt : Fintype.card (twoCutSide G u w P) < Fintype.card V := by
    obtain ⟨c, hc⟩ := hP_neg
    obtain ⟨⟨b, hb⟩, rfl⟩ := c.exists_rep
    have hb_not : b ∉ twoCutSide G u w P := by
      rintro (rfl | rfl | ⟨hb', hPb⟩)
      · exact hb (Or.inl rfl)
      · exact hb (Or.inr rfl)
      · exact hc hPb
    exact Fintype.card_subtype_lt hb_not
  have hconn : (twoCutGraph G u w P).Connected := by
    refine { nonempty := ⟨⟨u, mem_twoCutSide_u G u w P⟩⟩, preconnected := fun x y => ?_ }
    obtain ⟨p⟩ := h2c.2.1 x.1 y.1
    obtain ⟨q, _⟩ := reroute_twoCutSide G u w P ∅ p.length p le_rfl x.2 y.2 (by simp)
    exact q.reachable
  have hdel : ∀ z : twoCutSide G u w P, ((twoCutGraph G u w P).induce {z}ᶜ).Connected := by
    intro z
    have hne : Nonempty ({z}ᶜ : Set (twoCutSide G u w P)) := by
      by_cases hzu : z.1 = u
      · exact ⟨⟨⟨w, mem_twoCutSide_w G u w P⟩, fun h => huw (hzu.symm.trans (congrArg Subtype.val h).symm)⟩⟩
      · exact ⟨⟨⟨u, mem_twoCutSide_u G u w P⟩, fun h => hzu (congrArg Subtype.val h).symm⟩⟩
    refine { nonempty := hne, preconnected := fun x y => ?_ }
    have hx' : x.1.1 ∈ ({z.1}ᶜ : Set V) := fun h => x.2 (Subtype.ext h)
    have hy' : y.1.1 ∈ ({z.1}ᶜ : Set V) := fun h => y.2 (Subtype.ext h)
    obtain ⟨p⟩ := (h2c.2.2 z.1) ⟨x.1.1, hx'⟩ ⟨y.1.1, hy'⟩
    let pG : G.Walk x.1.1 y.1.1 := p.map (Embedding.induce ({z.1}ᶜ : Set V)).toHom
    have hpG_av : ∀ v ∈ pG.support, v ∉ ({z.1} : Set V) := by
      have aux : ∀ {a b : ({z.1}ᶜ : Set V)} (r : (G.induce ({z.1}ᶜ : Set V)).Walk a b),
          ∀ v ∈ (r.map (Embedding.induce ({z.1}ᶜ : Set V)).toHom).support, v ∉ ({z.1} : Set V) := by
        intro a b r
        induction r with
        | @nil a =>
          intro v hv
          simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hv
          exact hv ▸ a.2
        | @cons a m b _ r' ih =>
          intro v hv
          simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hv
          exact hv.elim (fun h1 => h1 ▸ a.2) (ih v)
      exact aux p
    obtain ⟨q, hq_av⟩ := reroute_twoCutSide G u w P {z.1} pG.length pG le_rfl x.1.2 y.1.2 hpG_av
    have lift : ∀ {a b : twoCutSide G u w P} (r : (twoCutGraph G u w P).Walk a b),
        (ha : a ∈ ({z}ᶜ : Set (twoCutSide G u w P))) →
        (hb : b ∈ ({z}ᶜ : Set (twoCutSide G u w P))) →
        (∀ v ∈ r.support, v.1 ∉ ({z.1} : Set V)) →
        ((twoCutGraph G u w P).induce {z}ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b r
      induction r with
      | nil => intro ha hb _; exact .refl _
      | @cons a m b hadj r' ih =>
        intro ha hb hr
        have hm : m ∈ ({z}ᶜ : Set (twoCutSide G u w P)) :=
          fun h => hr m (by simp) (Set.mem_singleton_of_eq (congrArg Subtype.val h))
        have hstep : ((twoCutGraph G u w P).induce {z}ᶜ).Adj ⟨a, ha⟩ ⟨m, hm⟩ := hadj
        exact hstep.reachable.trans (ih hm hb (fun v hv => hr v (by simp [hv])))
    exact lift q x.2 y.2 hq_av
  exact ⟨hcard_ge, hcard_lt, ⟨hcard_ge, hconn, hdel⟩⟩

/-- Helper: given a cycle `c` containing edge `s(u, w)`, rotate (and possibly reverse) it so that
`s(u, w)` is the first edge, leaving a simple path `p : G.Walk w u` with the remaining edges. -/
private lemma extract_path_of_cycle_mem_edge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {v u w : V} (c : G.Walk v v) (hc : c.IsCycle) (he : s(u, w) ∈ c.edges) :
    ∃ p : G.Walk w u, p.IsPath ∧
      2 ≤ p.length ∧
      s(u, w) ∉ p.edges ∧
      (∀ e, e ∈ p.edges ↔ e ∈ c.edges ∧ e ≠ s(u, w)) ∧
      (∀ x, x ∈ p.support ↔ x ∈ c.support) := by
  have hu_mem : u ∈ c.support := Walk.fst_mem_support_of_mem_edges c he
  let c₁ : G.Walk u u := c.rotate u hu_mem
  have hc₁ : c₁.IsCycle := hc.rotate hu_mem
  have he_iff₁ : ∀ e, e ∈ c₁.edges ↔ e ∈ c.edges := fun e => (Walk.rotate_edges c u hu_mem).mem_iff
  have hx_iff₁ : ∀ x, x ∈ c₁.support ↔ x ∈ c.support := fun x => Walk.mem_support_rotate_iff c u hu_mem
  have he₁ : s(u, w) ∈ c₁.edges := (he_iff₁ _).mpr he
  have hcase : ∃ c₂ : G.Walk u u, c₂.IsCycle ∧
      (∀ e, e ∈ c₂.edges ↔ e ∈ c.edges) ∧
      (∀ x, x ∈ c₂.support ↔ x ∈ c.support) ∧
      (∃ (hadj : G.Adj u w) (p : G.Walk w u), c₂ = Walk.cons hadj p) := by
    cases h : c₁ with
    | nil => exact absurd (h ▸ hc₁.ne_nil) (by simp)
    | @cons _ x _ hadj q =>
      rw [h] at hc₁ he₁
      simp only [Walk.edges_cons, List.mem_cons] at he₁
      rcases he₁ with hfirst | hrest
      · have hxw : x = w := by
          rw [Sym2.eq_iff] at hfirst
          rcases hfirst with ⟨_, hx⟩ | ⟨huw', _⟩
          · exact hx.symm
          · exact absurd huw' (G.ne_of_adj hadj)
        subst hxw
        exact ⟨c₁, h ▸ hc₁, he_iff₁, hx_iff₁, hadj, q, h⟩
      · have hq_nodup : q.support.Nodup := by
          have := hc₁.support_nodup
          simpa [Walk.support_cons] using this
        have hrev_isCycle : (Walk.cons hadj q).reverse.IsCycle := hc₁.reverse
        have hlast_aux : ∀ {a b : V} (r : G.Walk a b),
            r.support.Nodup → s(b, w) ∈ r.edges →
            ∃ (q₀ : G.Walk a w) (hl : G.Adj w b), r = q₀.concat hl := by
          intro a b r
          induction r with
          | nil => intro _ hr; simp at hr
          | @cons a m d hab r' ih =>
            intro hnd hr
            simp only [Walk.edges_cons, List.mem_cons] at hr
            cases r' with
            | nil =>
              simp only [Walk.edges_nil, List.not_mem_nil, or_false] at hr
              have hwa : a = w := by
                rw [Sym2.eq_iff] at hr
                rcases hr with ⟨hd1, _⟩ | ⟨_, ha⟩
                · exact absurd hd1 (G.ne_of_adj hab).symm
                · exact ha.symm
              subst hwa
              exact ⟨Walk.nil, hab, rfl⟩
            | @cons _ e _ hme r'' =>
              rcases hr with hhead | htail
              · exfalso
                have ha_ne_d : a ≠ d := by
                  intro had
                  exact (List.nodup_cons.mp hnd).1 (had ▸ Walk.end_mem_support (Walk.cons hme r''))
                have hm_ne_d : m ≠ d := by
                  intro hmd
                  have hnd2 := List.nodup_cons.mp (List.nodup_cons.mp hnd).2
                  exact hnd2.1 (hmd ▸ Walk.end_mem_support r'')
                rw [Sym2.eq_iff] at hhead
                rcases hhead with ⟨hd1, _⟩ | ⟨hd2, _⟩
                · exact ha_ne_d hd1.symm
                · exact hm_ne_d hd2.symm
              · have hnd' : (Walk.cons hme r'').support.Nodup := (List.nodup_cons.mp hnd).2
                obtain ⟨q₀, hl, hr_eq⟩ := ih hnd' htail
                exact ⟨Walk.cons hab q₀, hl, by rw [hr_eq]; rfl⟩
        have hq_rev_first : ∃ (h' : G.Adj u w) (p : G.Walk w u),
            (Walk.cons hadj q).reverse = Walk.cons h' p := by
          obtain ⟨q₀, hl, hq_eq⟩ := hlast_aux q hq_nodup hrest
          refine ⟨hl.symm, q₀.reverse.concat hadj.symm, ?_⟩
          rw [hq_eq, Walk.reverse_cons, Walk.reverse_concat]
          simp [Walk.concat_eq_append]
        obtain ⟨h', p, hrev_eq⟩ := hq_rev_first
        refine ⟨c₁.reverse, h ▸ hrev_isCycle, ?_, ?_, h', p, h ▸ hrev_eq⟩
        · intro e; rw [Walk.edges_reverse, List.mem_reverse, he_iff₁]
        · intro x; rw [Walk.support_reverse, List.mem_reverse, hx_iff₁]
  obtain ⟨c₂, hc₂, he_iff₂, hx_iff₂, hadj, p, hc₂_eq⟩ := hcase
  rw [hc₂_eq] at hc₂ he_iff₂ hx_iff₂
  have hp_nodup : p.support.Nodup := by
    have := hc₂.support_nodup
    simpa [Walk.support_cons] using this
  have hp_path : p.IsPath := Walk.IsPath.mk' hp_nodup
  have hlen3 : 3 ≤ (Walk.cons hadj p).length := hc₂.three_le_length
  have hp_len : 2 ≤ p.length := by simp at hlen3; omega
  have he_nodup : (Walk.cons hadj p).edges.Nodup := hc₂.edges_nodup
  have hsw_not : s(u, w) ∉ p.edges := (List.nodup_cons.mp he_nodup).1
  refine ⟨p, hp_path, hp_len, hsw_not, ?_, ?_⟩
  · intro e
    rw [← he_iff₂]
    simp only [Walk.edges_cons, List.mem_cons]
    constructor
    · intro he_p
      exact ⟨Or.inr he_p, fun heq => hsw_not (heq ▸ he_p)⟩
    · rintro ⟨hhead | he_p, hne⟩
      · exact absurd hhead hne
      · exact he_p
  · intro x
    rw [← hx_iff₂]
    simp only [Walk.support_cons, List.mem_cons]
    constructor
    · exact Or.inr
    · rintro (rfl | hx_p)
      · exact Walk.end_mem_support p
      · exact hx_p

/-- Lemma 4: Glue two cycles from opposite sides of a 2-cut `{u, w}` along the virtual edge `s(u, w)`
to obtain a genuine cycle in `G` with the exact edge characterization. -/
private lemma cycle_glue_edge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {u w : V} (huw : u ≠ w)
    (P : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop)
    (c₁ : Σ a : twoCutSide G u w P, (twoCutGraph G u w P).Walk a a) (hc₁ : c₁.2.IsCycle)
    (he₁ : s(⟨u, mem_twoCutSide_u G u w P⟩, ⟨w, mem_twoCutSide_w G u w P⟩) ∈ c₁.2.edges)
    (c₂ : Σ a : twoCutSide G u w (fun c => ¬ P c),
      (twoCutGraph G u w (fun c => ¬ P c)).Walk a a) (hc₂ : c₂.2.IsCycle)
    (he₂ : s(⟨u, mem_twoCutSide_u G u w (fun c => ¬ P c)⟩,
             ⟨w, mem_twoCutSide_w G u w (fun c => ¬ P c)⟩) ∈ c₂.2.edges) :
    ∃ c : G.Walk u u, c.IsCycle ∧
      ∀ e : Sym2 V, e ∈ c.edges ↔
        (e ≠ s(u, w) ∧
          ((∃ e₁ ∈ c₁.2.edges, e₁.map Subtype.val = e) ∨
           (∃ e₂ ∈ c₂.2.edges, e₂.map Subtype.val = e))) := by
  let u₁ : twoCutSide G u w P := ⟨u, mem_twoCutSide_u G u w P⟩
  let w₁ : twoCutSide G u w P := ⟨w, mem_twoCutSide_w G u w P⟩
  let u₂ : twoCutSide G u w (fun c => ¬ P c) := ⟨u, mem_twoCutSide_u G u w (fun c => ¬ P c)⟩
  let w₂ : twoCutSide G u w (fun c => ¬ P c) := ⟨w, mem_twoCutSide_w G u w (fun c => ¬ P c)⟩
  obtain ⟨p₁_rev, hp₁_path, hp₁_len, hp₁_not, hp₁_edges, _⟩ :=
    extract_path_of_cycle_mem_edge c₁.2 hc₁ he₁
  obtain ⟨p₂, hp₂_path, hp₂_len, hp₂_not, hp₂_edges, _⟩ :=
    extract_path_of_cycle_mem_edge c₂.2 hc₂ he₂
  let p₁ : (twoCutGraph G u w P).Walk u₁ w₁ := p₁_rev.reverse
  have liftWalk : ∀ {Q : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop}
      {a b : twoCutSide G u w Q} (p : (twoCutGraph G u w Q).Walk a b),
      s(⟨u, mem_twoCutSide_u G u w Q⟩, ⟨w, mem_twoCutSide_w G u w Q⟩) ∉ p.edges →
      ∃ q : G.Walk a.1 b.1,
        q.support = p.support.map Subtype.val ∧
        q.edges = p.edges.map (Sym2.map Subtype.val) := by
    intro Q a b p
    induction p with
    | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
    | @cons a m b hadj r ih =>
      intro hnot
      simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
      have hGadj : G.Adj a.1 m.1 := by
        rcases hadj.2 with h1 | h2
        · exact h1
        · exfalso
          apply hnot.1
          rw [Sym2.eq_iff] at h2 ⊢
          rcases h2 with ⟨ha, hm⟩ | ⟨ha, hm⟩
          · exact Or.inl ⟨Subtype.ext ha.symm, Subtype.ext hm.symm⟩
          · exact Or.inr ⟨Subtype.ext hm.symm, Subtype.ext ha.symm⟩
      obtain ⟨q, hqs, hqe⟩ := ih hnot.2
      exact ⟨Walk.cons hGadj q, by simp [Walk.support_cons, hqs], by simp [Walk.edges_cons, hqe]⟩
  have hp₁_not' : s(u₁, w₁) ∉ p₁.edges := by
    simp only [p₁, Walk.edges_reverse, List.mem_reverse]; exact hp₁_not
  obtain ⟨q₁, hq₁s, hq₁e⟩ := liftWalk p₁ hp₁_not'
  obtain ⟨q₂, hq₂s, hq₂e⟩ := liftWalk p₂ hp₂_not
  have hmem_inter : ∀ x : V, x ∈ twoCutSide G u w P →
      x ∈ twoCutSide G u w (fun c => ¬ P c) → x = u ∨ x = w := by
    intro x h1 h2
    rcases h1 with rfl | rfl | ⟨hx, hPx⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases h2 with rfl | rfl | ⟨_, hnPx⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hPx hnPx
  have hq₁_nodup : q₁.support.Nodup := by
    rw [hq₁s]
    exact (hp₁_path.reverse.support_nodup).map Subtype.val_injective
  have hq₂_nodup : q₂.support.Nodup := by
    rw [hq₂s]
    exact hp₂_path.support_nodup.map Subtype.val_injective
  have hq₁_tail_disj : ∀ x, x ∈ q₁.support.tail → x ∈ q₂.support.tail → False := by
    intro x hx₁ hx₂
    have hx_S : x ∈ twoCutSide G u w P := by
      have hm := List.mem_of_mem_tail hx₁
      rw [hq₁s, List.mem_map] at hm
      obtain ⟨t, _, rfl⟩ := hm; exact t.2
    have hx_T : x ∈ twoCutSide G u w (fun c => ¬ P c) := by
      have hm := List.mem_of_mem_tail hx₂
      rw [hq₂s, List.mem_map] at hm
      obtain ⟨t, _, rfl⟩ := hm; exact t.2
    rcases hmem_inter x hx_S hx_T with rfl | rfl
    · have hnd := List.nodup_cons.mp (by rw [← Walk.cons_tail_support q₁] at hq₁_nodup; exact hq₁_nodup)
      exact hnd.1 hx₁
    · have hnd := List.nodup_cons.mp (by rw [← Walk.cons_tail_support q₂] at hq₂_nodup; exact hq₂_nodup)
      exact hnd.1 hx₂
  have hq₁_edges_iff : ∀ e : Sym2 V, e ∈ q₁.edges ↔
      e ≠ s(u, w) ∧ ∃ e₁ ∈ c₁.2.edges, e₁.map Subtype.val = e := by
    intro e
    rw [hq₁e, List.mem_map]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have he₀' : e₀ ∈ p₁_rev.edges := by simpa [p₁, Walk.edges_reverse] using he₀
      obtain ⟨hc₁e, hne⟩ := (hp₁_edges e₀).mp he₀'
      exact ⟨fun heq => hne (Sym2.map.injective Subtype.val_injective heq), e₀, hc₁e, rfl⟩
    · rintro ⟨hne, e₀, hc₁e, rfl⟩
      have hne₀ : e₀ ≠ s(u₁, w₁) := fun heq => hne (by simp [heq, u₁, w₁])
      have he₀' : e₀ ∈ p₁_rev.edges := (hp₁_edges e₀).mpr ⟨hc₁e, hne₀⟩
      exact ⟨e₀, by simpa [p₁, Walk.edges_reverse] using he₀', rfl⟩
  have hq₂_edges_iff : ∀ e : Sym2 V, e ∈ q₂.edges ↔
      e ≠ s(u, w) ∧ ∃ e₂ ∈ c₂.2.edges, e₂.map Subtype.val = e := by
    intro e
    rw [hq₂e, List.mem_map]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      obtain ⟨hc₂e, hne⟩ := (hp₂_edges e₀).mp he₀
      exact ⟨fun heq => hne (Sym2.map.injective Subtype.val_injective heq), e₀, hc₂e, rfl⟩
    · rintro ⟨hne, e₀, hc₂e, rfl⟩
      have hne₀ : e₀ ≠ s(u₂, w₂) := fun heq => hne (by simp [heq, u₂, w₂])
      exact ⟨e₀, (hp₂_edges e₀).mpr ⟨hc₂e, hne₀⟩, rfl⟩
  have hedges_disj : List.Disjoint q₁.edges q₂.edges := by
    intro e he₁' he₂'
    have hne_uw : e ≠ s(u, w) := ((hq₁_edges_iff e).mp he₁').1
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (Walk.adj_of_mem_edges q₁ he₁')
      have ha₁ : a ∈ twoCutSide G u w P := by
        have hm := Walk.fst_mem_support_of_mem_edges q₁ he₁'
        rw [hq₁s, List.mem_map] at hm; obtain ⟨t, _, rfl⟩ := hm; exact t.2
      have hb₁ : b ∈ twoCutSide G u w P := by
        have hm := Walk.snd_mem_support_of_mem_edges q₁ he₁'
        rw [hq₁s, List.mem_map] at hm; obtain ⟨t, _, rfl⟩ := hm; exact t.2
      have ha₂ : a ∈ twoCutSide G u w (fun c => ¬ P c) := by
        have hm := Walk.fst_mem_support_of_mem_edges q₂ he₂'
        rw [hq₂s, List.mem_map] at hm; obtain ⟨t, _, rfl⟩ := hm; exact t.2
      have hb₂ : b ∈ twoCutSide G u w (fun c => ¬ P c) := by
        have hm := Walk.snd_mem_support_of_mem_edges q₂ he₂'
        rw [hq₂s, List.mem_map] at hm; obtain ⟨t, _, rfl⟩ := hm; exact t.2
      rcases hmem_inter a ha₁ ha₂ with rfl | rfl <;> rcases hmem_inter b hb₁ hb₂ with rfl | rfl
      · exact hab rfl
      · exact hne_uw rfl
      · exact hne_uw Sym2.eq_swap
      · exact hab rfl
  let c : G.Walk u u := q₁.append q₂
  have hc_trail : c.IsTrail := by
    refine Walk.IsTrail.mk ?_
    rw [Walk.edges_append, List.nodup_append]
    refine ⟨?_, ?_, fun a ha b hb heq => hedges_disj ha (heq ▸ hb)⟩
    · rw [hq₁e]
      exact (hp₁_path.reverse.edges_nodup).map (Sym2.map.injective Subtype.val_injective)
    · rw [hq₂e]
      exact (hp₂_path.edges_nodup).map (Sym2.map.injective Subtype.val_injective)
  have hc_ne_nil : c ≠ Walk.nil := by
    intro h
    have := congrArg Walk.length h
    have hq₁_len : q₁.length = p₁.length := by
      have := congrArg List.length hq₁e; simpa using this
    simp only [c, Walk.length_append, Walk.length_nil] at this
    have hp₁_len' : p₁.length = p₁_rev.length := Walk.length_reverse p₁_rev
    omega
  have hc_tail_nodup : c.support.tail.Nodup := by
    rw [show c.support.tail = q₁.support.tail ++ q₂.support.tail by
      simp [c, Walk.support_append, List.tail_append_of_ne_nil (Walk.support_ne_nil _)]]
    exact List.nodup_append.mpr ⟨hq₁_nodup.tail, hq₂_nodup.tail,
      fun x hx₁ y hy₂ heq => hq₁_tail_disj x hx₁ (heq ▸ hy₂)⟩
  refine ⟨c, ⟨⟨hc_trail, hc_ne_nil⟩, hc_tail_nodup⟩, ?_⟩
  intro e
  rw [show c.edges = q₁.edges ++ q₂.edges from Walk.edges_append q₁ q₂,
      List.mem_append, hq₁_edges_iff, hq₂_edges_iff, and_or_left]


private lemma cornerAdj_symm {V : Type} {G : SimpleGraph V} {k : ℕ}
    {face : Fin k → Σ u : V, G.Walk u u} {v : V} {e f : Sym2 V}
    (h : CornerAdj face v e f) : CornerAdj face v f e := by
  obtain ⟨i, hne, hve, hvf, he, hf⟩ := h
  exact ⟨i, hne.symm, hvf, hve, hf, he⟩

private lemma reflTransGen_cornerAdj_symm {V : Type} {G : SimpleGraph V} {k : ℕ}
    {face : Fin k → Σ u : V, G.Walk u u} {v : V} {e f : Sym2 V}
    (h : Relation.ReflTransGen (CornerAdj face v) e f) :
    Relation.ReflTransGen (CornerAdj face v) f e := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact .head (cornerAdj_symm hab) ih

private lemma mem_support_of_mem_edges_of_mem' {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {e : Sym2 V} {v : V} (he : e ∈ p.edges) (hv : v ∈ e) :
    v ∈ p.support := by
  induction p with
  | nil => cases he
  | @cons x y z hxy t ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | ht
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Walk.start_mem_support _
      · exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
    · exact List.mem_cons_of_mem _ (ih ht)

/-- In a closed walk that is a cycle, every vertex has either 0 or exactly 2 incident edges
in the cycle's edge list. -/
private lemma cycle_edges_at_vertex {V : Type} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) (v : V) :
    (∀ e ∈ p.edges, v ∉ e) ∨
    ∃ e f : Sym2 V, e ≠ f ∧ ∀ x : Sym2 V, (v ∈ x ∧ x ∈ p.edges) ↔ (x = e ∨ x = f) := by
  classical
  by_cases hv : v ∈ p.support
  · right
    let q := p.rotate v hv
    have hq : q.IsCycle := hp.rotate hv
    have hedges_mem : ∀ x, x ∈ p.edges ↔ x ∈ q.edges := fun x =>
      ((Walk.rotate_edges p v hv).mem_iff).symm
    cases hq_eq : q with
    | nil => exact absurd hq_eq hq.ne_nil
    | @cons _ w _ hvw r =>
      have hq' : (Walk.cons hvw r).IsCycle := hq_eq ▸ hq
      have hr_ne_nil : ¬ r.Nil := by
        intro hr
        have hlen := hq'.three_le_length
        cases hr
        simp at hlen
      have hpath : r.IsPath := by
        have hnd : (Walk.cons hvw r).support.tail.Nodup := hq'.support_nodup
        simp only [Walk.support_cons, List.tail_cons] at hnd
        exact Walk.IsPath.mk' hnd
      let rrev := r.reverse
      cases hrrev : rrev with
      | nil =>
        have : r.length = 0 := by
          have := congrArg Walk.length hrrev
          simpa [rrev] using this
        exact absurd (Walk.length_eq_zero_iff.mp this) hr_ne_nil
      | @cons _ z _ hvz s =>
        have hq_edges : q.edges = s(v, w) :: r.edges := by rw [hq_eq]; rfl
        have hr_edges_iff : ∀ x, x ∈ r.edges ↔ x ∈ s.edges ∨ x = s(v, z) := by
          intro x
          have h1 : x ∈ r.edges ↔ x ∈ r.reverse.edges := by simp
          rw [h1]
          change x ∈ rrev.edges ↔ _
          rw [hrrev]
          simp [or_comm]
        have hpath_rev : (Walk.cons hvz s).IsPath := by
          rw [← hrrev]
          exact hpath.reverse
        have hv_not_s : ∀ x ∈ s.edges, v ∉ x := by
          intro x hx hvx
          have hv_in_s : v ∈ s.support := mem_support_of_mem_edges_of_mem' s hx hvx
          have hnd_rev := hpath_rev.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd_rev
          exact hnd_rev.1 hv_in_s
        have hne : s(v, w) ≠ s(v, z) := by
          intro heq
          have hwz : w = z := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
            · exact h
            · exact absurd h1 (G.ne_of_adj hvz)
          subst hwz
          cases s with
          | nil =>
            have h1 : r.length = rrev.length := by simp [rrev]
            rw [hrrev, Walk.length_cons, Walk.length_nil] at h1
            have hlen_q := hq'.three_le_length
            simp [Walk.length_cons, h1] at hlen_q
          | cons h1 t =>
            have hnd := hpath_rev.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.1 t.end_mem_support
        refine ⟨s(v, w), s(v, z), hne, fun x => ?_⟩
        rw [hedges_mem, hq_edges, List.mem_cons, hr_edges_iff]
        constructor
        · rintro ⟨hvx, rfl | hs | rfl⟩
          · exact Or.inl rfl
          · exact absurd hvx (hv_not_s x hs)
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Sym2.mem_mk_left v w, Or.inl rfl⟩
          · exact ⟨Sym2.mem_mk_left v z, Or.inr (Or.inr rfl)⟩
  · left
    intro e he hve
    exact hv (mem_support_of_mem_edges_of_mem' p he hve)

/-- Given a cycle containing edge `r` incident to `v`, there exists another edge `a ≠ r`
in the cycle also incident to `v` (and `a ∈ G.edgeSet`). -/
private lemma exists_other_cycle_edge {V : Type} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) (v : V) (r : Sym2 V) (hrv : v ∈ r) (hre : r ∈ p.edges) :
    ∃ a : Sym2 V, a ≠ r ∧ v ∈ a ∧ a ∈ p.edges ∧ a ∈ G.edgeSet := by
  rcases cycle_edges_at_vertex p hp v with hnone | ⟨x, y, hxy, hiff⟩
  · exact absurd hrv (hnone r hre)
  · rcases (hiff r).mp ⟨hrv, hre⟩ with rfl | rfl
    · have hy := (hiff y).mpr (Or.inr rfl)
      exact ⟨y, hxy.symm, hy.1, hy.2, Walk.edges_subset_edgeSet p hy.2⟩
    · have hx := (hiff x).mpr (Or.inl rfl)
      exact ⟨x, hxy, hx.1, hx.2, Walk.edges_subset_edgeSet p hx.2⟩

/-- From double cover, extract the two distinct face indices containing `e`. -/
private lemma exists_two_faces {V : Type} {G : SimpleGraph V} {k : ℕ}
    {face : Fin k → Σ u : V, G.Walk u u}
    (hcov : ∀ e ∈ G.edgeSet, {i : Fin k | e ∈ (face i).2.edges}.ncard = 2)
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ i₀ i₁ : Fin k, i₀ ≠ i₁ ∧ {i : Fin k | e ∈ (face i).2.edges} = {i₀, i₁} := by
  have h := hcov e he
  obtain ⟨i₀, i₁, hne, heq⟩ := Set.ncard_eq_two.mp h
  exact ⟨i₀, i₁, hne, heq⟩

/-- Given a circular embedding and an edge `r` incident to `v` appearing in the two distinct
faces `i₀, i₁` (with other edges `a₀, a₁` incident to `v`), every other edge `e` incident to `v`
is reachable from `a₀` by `CornerAdj` steps that avoid `r`. -/
private lemma link_del_connected {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {face : Fin k → Σ u : V, G.Walk u u}
    (hcyc : ∀ i, (face i).2.IsCycle)
    (hcov : ∀ e ∈ G.edgeSet, {i : Fin k | e ∈ (face i).2.edges}.ncard = 2)
    (hlink : ∀ w : V, ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, w ∈ e → w ∈ f →
      Relation.ReflTransGen (CornerAdj face w) e f)
    (v : V) (r : Sym2 V) (hr : r ∈ G.edgeSet) (hrv : v ∈ r)
    (i₀ i₁ : Fin k) (hi_ne : i₀ ≠ i₁)
    (hi₀ : r ∈ (face i₀).2.edges) (hi₁ : r ∈ (face i₁).2.edges)
    (a₀ a₁ : Sym2 V)
    (ha₀_ne : a₀ ≠ r) (ha₀_v : v ∈ a₀) (ha₀_e : a₀ ∈ (face i₀).2.edges)
    (ha₁_ne : a₁ ≠ r) (ha₁_v : v ∈ a₁) (ha₁_e : a₁ ∈ (face i₁).2.edges)
    (e : Sym2 V) (he : e ∈ G.edgeSet) (hev : v ∈ e) (her : e ≠ r) :
    Relation.ReflTransGen (fun x y => x ≠ r ∧ y ≠ r ∧ CornerAdj face v x y) e a₀ := by
  classical
  let R : Sym2 V → Sym2 V → Prop := fun x y => x ≠ r ∧ y ≠ r ∧ CornerAdj face v x y
  have hR_symm : ∀ {x y}, R x y → R y x := fun ⟨hxr, hyr, hc⟩ => ⟨hyr, hxr, cornerAdj_symm hc⟩
  have hRT_symm : ∀ {x y}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact .head (hR_symm hab) ih
  have hr_faces : {i : Fin k | r ∈ (face i).2.edges} = {i₀, i₁} := by
    have hsub : ({i₀, i₁} : Set (Fin k)) ⊆ {i : Fin k | r ∈ (face i).2.edges} := by
      intro i hi
      rcases hi with rfl | rfl <;> assumption
    exact (Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_pair hi_ne, hcov r hr]) (Set.toFinite _)).symm
  have hface_pair : ∀ i : Fin k,
      (∀ x ∈ (face i).2.edges, v ∉ x) ∨
      ∃ x y : Sym2 V, x ≠ y ∧ ∀ z : Sym2 V, (v ∈ z ∧ z ∈ (face i).2.edges) ↔ (z = x ∨ z = y) :=
    fun i => cycle_edges_at_vertex (face i).2 (hcyc i) v
  have hface_uniq : ∀ i : Fin k, ∀ x y : Sym2 V,
      x ≠ r → y ≠ r → v ∈ x → v ∈ y →
      x ∈ (face i).2.edges → y ∈ (face i).2.edges → r ∈ (face i).2.edges → x = y := by
    intro i x y hxr hyr hvx hvy hx hy hri
    rcases hface_pair i with hnone | ⟨p, q, _, hpq_iff⟩
    · exact absurd hrv (hnone r hri)
    · have hp : r = p ∨ r = q := (hpq_iff r).mp ⟨hrv, hri⟩
      have hxp : x = p ∨ x = q := (hpq_iff x).mp ⟨hvx, hx⟩
      have hyp : y = p ∨ y = q := (hpq_iff y).mp ⟨hvy, hy⟩
      rcases hp with rfl | rfl
      · rcases hxp with rfl | rfl
        · exact absurd rfl hxr
        · rcases hyp with rfl | rfl
          · exact absurd rfl hyr
          · rfl
      · rcases hxp with rfl | rfl
        · rcases hyp with rfl | rfl
          · rfl
          · exact absurd rfl hyr
        · rcases hyp with rfl | rfl
          · exact absurd rfl hxr
          · rfl
  have hi₀_iff : ∀ z, (v ∈ z ∧ z ∈ (face i₀).2.edges) ↔ (z = a₀ ∨ z = r) := by
    intro z
    constructor
    · intro ⟨hvz, hz⟩
      by_cases hzr : z = r
      · exact Or.inr hzr
      · exact Or.inl (hface_uniq i₀ z a₀ hzr ha₀_ne hvz ha₀_v hz ha₀_e hi₀)
    · rintro (rfl | rfl)
      · exact ⟨ha₀_v, ha₀_e⟩
      · exact ⟨hrv, hi₀⟩
  have hi₁_iff : ∀ z, (v ∈ z ∧ z ∈ (face i₁).2.edges) ↔ (z = a₁ ∨ z = r) := by
    intro z
    constructor
    · intro ⟨hvz, hz⟩
      by_cases hzr : z = r
      · exact Or.inr hzr
      · exact Or.inl (hface_uniq i₁ z a₁ hzr ha₁_ne hvz ha₁_v hz ha₁_e hi₁)
    · rintro (rfl | rfl)
      · exact ⟨ha₁_v, ha₁_e⟩
      · exact ⟨hrv, hi₁⟩
  have ha₀_edge : a₀ ∈ G.edgeSet := Walk.edges_subset_edgeSet (face i₀).2 ha₀_e
  have ha₀_a₁ : Relation.ReflTransGen R a₀ a₁ := by
    let Cf : Finset (Sym2 V) :=
      ((Set.toFinite G.edgeSet).toFinset).filter
        (fun x => v ∈ x ∧ x ≠ r ∧ Relation.ReflTransGen R a₀ x)
    have hmem_Cf : ∀ x, x ∈ Cf ↔ x ∈ G.edgeSet ∧ v ∈ x ∧ x ≠ r ∧ Relation.ReflTransGen R a₀ x := by
      intro x
      simp [Cf]
    have ha₀_Cf : a₀ ∈ Cf := (hmem_Cf a₀).mpr ⟨ha₀_edge, ha₀_v, ha₀_ne, .refl⟩
    have hr_not_Cf : r ∉ Cf := fun h => ((hmem_Cf r).mp h).2.2.1 rfl
    let S_double := ∑ i : Fin k, ((face i).2.edges.toFinset.filter (fun x => x ∈ Cf)).card
    have hswap : S_double = ∑ x ∈ Cf, (Finset.univ.filter (fun i : Fin k => x ∈ (face i).2.edges)).card := by
      simp only [S_double, Finset.card_filter]
      have hrewrite : ∀ i : Fin k,
          ∑ x ∈ (face i).2.edges.toFinset, (if x ∈ Cf then (1 : ℕ) else 0) =
          ∑ x ∈ Cf, (if x ∈ (face i).2.edges then (1 : ℕ) else 0) := by
        intro i
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        ext x
        simp [and_comm]
      simp_rw [hrewrite]
      exact Finset.sum_comm
    have hdouble_even : S_double % 2 = 0 := by
      rw [hswap]
      have hterm : ∀ x ∈ Cf, (Finset.univ.filter (fun i : Fin k => x ∈ (face i).2.edges)).card = 2 := by
        intro x hx
        have hxe := ((hmem_Cf x).mp hx).1
        have hcovx := hcov x hxe
        rw [← hcovx, ← Set.ncard_coe_finset]
        congr 1
        ext i
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      omega
    have hface_parity : ∀ i : Fin k,
        ((face i).2.edges.toFinset.filter (fun x => x ∈ Cf)).card % 2 =
          if i = i₀ then 1 else if i = i₁ then (if a₁ ∈ Cf then 1 else 0) else 0 := by
      intro i
      by_cases h0 : i = i₀
      · have hnd : i = i₀ := h0
        simp only [h0, if_true]
        have hset : (face i).2.edges.toFinset.filter (fun x => x ∈ Cf) = {a₀} := by
          ext x
          simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hxi, hxCf⟩
            have hvx := ((hmem_Cf x).mp hxCf).2.1
            rw [hnd] at hxi
            rcases (hi₀_iff x).mp ⟨hvx, hxi⟩ with rfl | rfl
            · rfl
            · exact absurd hxCf hr_not_Cf
          · rintro rfl
            exact ⟨hnd ▸ ha₀_e, ha₀_Cf⟩
        rw [hset, Finset.card_singleton]
      · simp only [h0, if_false]
        by_cases h1 : i = i₁
        · simp only [h1, if_true]
          by_cases ha1 : a₁ ∈ Cf
          · simp only [ha1, if_true]
            have hset : (face i).2.edges.toFinset.filter (fun x => x ∈ Cf) = {a₁} := by
              ext x
              simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
              constructor
              · rintro ⟨hxi, hxCf⟩
                have hvx := ((hmem_Cf x).mp hxCf).2.1
                rw [h1] at hxi
                rcases (hi₁_iff x).mp ⟨hvx, hxi⟩ with rfl | rfl
                · rfl
                · exact absurd hxCf hr_not_Cf
              · rintro rfl
                exact ⟨h1 ▸ ha₁_e, ha1⟩
            rw [hset, Finset.card_singleton]
          · simp only [ha1, if_false]
            have hset : (face i).2.edges.toFinset.filter (fun x => x ∈ Cf) = ∅ := by
              ext x
              simp only [Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
              intro hxi hxCf
              have hvx := ((hmem_Cf x).mp hxCf).2.1
              rw [h1] at hxi
              rcases (hi₁_iff x).mp ⟨hvx, hxi⟩ with rfl | rfl
              · exact ha1 hxCf
              · exact hr_not_Cf hxCf
            rw [hset, Finset.card_empty]
        · simp only [h1, if_false]
          have hr_not_i : r ∉ (face i).2.edges := by
            intro hri
            have : i ∈ ({i₀, i₁} : Set (Fin k)) := hr_faces ▸ hri
            rcases this with rfl | rfl <;> contradiction
          rcases hface_pair i with hnone | ⟨p, q, hpq, hpq_iff⟩
          · have hset : (face i).2.edges.toFinset.filter (fun x => x ∈ Cf) = ∅ := by
              ext x
              simp only [Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
              intro hxi hxCf
              exact hnone x hxi ((hmem_Cf x).mp hxCf).2.1
            rw [hset, Finset.card_empty]
          · have hp_mem := (hpq_iff p).mpr (Or.inl rfl)
            have hq_mem := (hpq_iff q).mpr (Or.inr rfl)
            have hpr : p ≠ r := fun h => hr_not_i (h ▸ hp_mem.2)
            have hqr : q ≠ r := fun h => hr_not_i (h ▸ hq_mem.2)
            have hp_edge : p ∈ G.edgeSet := Walk.edges_subset_edgeSet (face i).2 hp_mem.2
            have hq_edge : q ∈ G.edgeSet := Walk.edges_subset_edgeSet (face i).2 hq_mem.2
            have hRpq : R p q := ⟨hpr, hqr, ⟨i, hpq, hp_mem.1, hq_mem.1, hp_mem.2, hq_mem.2⟩⟩
            have hpq_Cf : p ∈ Cf ↔ q ∈ Cf := by
              constructor
              · intro hpC
                exact (hmem_Cf q).mpr ⟨hq_edge, hq_mem.1, hqr,
                  ((hmem_Cf p).mp hpC).2.2.2.tail hRpq⟩
              · intro hqC
                exact (hmem_Cf p).mpr ⟨hp_edge, hp_mem.1, hpr,
                  ((hmem_Cf q).mp hqC).2.2.2.tail (hR_symm hRpq)⟩
            by_cases hpC : p ∈ Cf
            · have hqC : q ∈ Cf := hpq_Cf.mp hpC
              have hset : (face i).2.edges.toFinset.filter (fun x => x ∈ Cf) = {p, q} := by
                ext x
                simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hxi, hxCf⟩
                  exact (hpq_iff x).mp ⟨((hmem_Cf x).mp hxCf).2.1, hxi⟩
                · rintro (rfl | rfl)
                  · exact ⟨hp_mem.2, hpC⟩
                  · exact ⟨hq_mem.2, hqC⟩
              rw [hset, Finset.card_pair hpq]
            · have hqC : q ∉ Cf := fun h => hpC (hpq_Cf.mpr h)
              have hset : (face i).2.edges.toFinset.filter (fun x => x ∈ Cf) = ∅ := by
                ext x
                simp only [Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
                intro hxi hxCf
                rcases (hpq_iff x).mp ⟨((hmem_Cf x).mp hxCf).2.1, hxi⟩ with rfl | rfl
                · exact hpC hxCf
                · exact hqC hxCf
              rw [hset, Finset.card_empty]
    have hsum_mod : S_double % 2 = (1 + (if a₁ ∈ Cf then 1 else 0)) % 2 := by
      calc S_double % 2
          = (∑ i : Fin k, ((face i).2.edges.toFinset.filter (fun x => x ∈ Cf)).card % 2) % 2 := by
              simp [S_double, Finset.sum_nat_mod]
        _ = (∑ i : Fin k, if i = i₀ then 1 else if i = i₁ then (if a₁ ∈ Cf then 1 else 0) else 0) % 2 := by
              congr 1
              exact Finset.sum_congr rfl fun i _ => hface_parity i
        _ = (1 + (if a₁ ∈ Cf then 1 else 0)) % 2 := by
              congr 1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              simp only [if_true]
              congr 1
              have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
                Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩
              rw [← Finset.add_sum_erase _ _ hi₁_mem]
              simp only [hi_ne.symm, if_false, if_true]
              have hzero : ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
                  (if x = i₀ then 1 else if x = i₁ then (if a₁ ∈ Cf then 1 else 0) else 0) = 0 := by
                apply Finset.sum_eq_zero
                intro x hx
                simp only [Finset.mem_erase] at hx
                simp [hx.1, hx.2.1]
              rw [hzero, add_zero]
    have ha₁_Cf : a₁ ∈ Cf := by
      by_contra hnot
      rw [if_neg hnot] at hsum_mod
      omega
    exact ((hmem_Cf a₁).mp ha₁_Cf).2.2.2
  have hwalk := hlink v e he a₀ ha₀_edge hev ha₀_v
  have hstop : ∀ {x y : Sym2 V}, Relation.ReflTransGen (CornerAdj face v) x y →
      x ≠ r →
      Relation.ReflTransGen R x y ∨ Relation.ReflTransGen R x a₀ ∨ Relation.ReflTransGen R x a₁ := by
    intro x y h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _
      exact Or.inl .refl
    | @head x z hxz _ ih =>
      intro hxr
      by_cases hzr : z = r
      · subst hzr
        obtain ⟨i, _, hvx, _, hxi, hri⟩ := hxz
        have : i ∈ ({i₀, i₁} : Set (Fin k)) := hr_faces ▸ hri
        rcases this with rfl | rfl
        · rcases (hi₀_iff x).mp ⟨hvx, hxi⟩ with rfl | rfl
          · exact Or.inr (Or.inl .refl)
          · exact absurd rfl hxr
        · rcases (hi₁_iff x).mp ⟨hvx, hxi⟩ with rfl | rfl
          · exact Or.inr (Or.inr .refl)
          · exact absurd rfl hxr
      · rcases ih hzr with h1 | h2 | h3
        · exact Or.inl (.head ⟨hxr, hzr, hxz⟩ h1)
        · exact Or.inr (Or.inl (.head ⟨hxr, hzr, hxz⟩ h2))
        · exact Or.inr (Or.inr (.head ⟨hxr, hzr, hxz⟩ h3))
  rcases hstop hwalk her with h1 | h2 | h3
  · exact h1
  · exact h2
  · exact h3.trans (hRT_symm ha₀_a₁)

/-- Injectivity of `Sym2.map Subtype.val`. -/
private lemma sym2_map_val_injective {V : Type} {P : V → Prop} :
    Function.Injective (Sym2.map (Subtype.val : {x : V // P x} → V)) := by
  intro e f h
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩

/-- Helper: map a cycle avoiding the virtual edge `r₁` in side graph `G₁` directly into `G`. -/
private lemma map_cycle_avoiding {V : Type} {G : SimpleGraph V} {u w : V}
    {P : V → Prop}
    (hG₁ : SimpleGraph {x : V // P x})
    (hAdj : ∀ x y : {x : V // P x}, hG₁.Adj x y → G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(u, w))
    {x₀ : {x : V // P x}} (p : hG₁.Walk x₀ x₀) (hp : p.IsCycle)
    (hno : ∀ e ∈ p.edges, Sym2.map Subtype.val e ≠ s(u, w)) :
    ∃ q : G.Walk x₀.1 x₀.1, q.IsCycle ∧ q.edges = p.edges.map (Sym2.map Subtype.val) := by
  let liftWalk : ∀ {a b : {x : V // P x}} (t : hG₁.Walk a b),
      (∀ e ∈ t.edges, Sym2.map Subtype.val e ≠ s(u, w)) → G.Walk a.1 b.1 :=
    fun t => by
      induction t with
      | nil => exact fun _ => .nil
      | @cons a b c hab t ih =>
        intro ht
        have hhead : s(a.1, b.1) ≠ s(u, w) := ht s(a, b) (by simp)
        have hG_ab : G.Adj a.1 b.1 := (hAdj a b hab).resolve_right hhead
        exact .cons hG_ab (ih fun e he => ht e (by simp [he]))
  have hlift_edges : ∀ {a b : {x : V // P x}} (t : hG₁.Walk a b) (ht),
      (liftWalk t ht).edges = t.edges.map (Sym2.map Subtype.val) := by
    intro a b t ht
    induction t with
    | nil => rfl
    | @cons a b c hab t ih =>
      simp only [liftWalk, Walk.edges_cons, List.map_cons, Sym2.map_mk]
      exact congrArg _ (ih _)
  have hlift_support : ∀ {a b : {x : V // P x}} (t : hG₁.Walk a b) (ht),
      (liftWalk t ht).support = t.support.map Subtype.val := by
    intro a b t ht
    induction t with
    | nil => rfl
    | @cons a b c hab t ih =>
      simp only [liftWalk, Walk.support_cons, List.map_cons]
      exact congrArg _ (ih _)
  let q := liftWalk p hno
  refine ⟨q, ?_, hlift_edges p hno⟩
  refine { isTrail := ?_, ne_nil := ?_, support_nodup := ?_ }
  · rw [Walk.isTrail_def, hlift_edges p hno]
    exact hp.isTrail.edges_nodup.map sym2_map_val_injective
  · intro hqnil
    have hlen : q.length = p.length := by
      have h := congrArg List.length (hlift_edges p hno)
      simpa using h
    have hpl : p.length = 0 := by
      rw [← hlen, hqnil]; rfl
    exact hp.ne_nil (by cases p with | nil => rfl | cons _ _ => simp at hpl)
  · rw [hlift_support p hno, show (p.support.map Subtype.val).tail = p.support.tail.map Subtype.val by
      cases p.support <;> rfl]
    exact hp.support_nodup.map Subtype.val_injective

/-- Helper: map a cycle in side graph `G₁` directly into `G` when `s(u, w)` is an edge of `G`. -/
private lemma map_cycle_all {V : Type} {G : SimpleGraph V}
    {P : V → Prop}
    (G₁ : SimpleGraph {x : V // P x})
    (hAdj : ∀ x y : {x : V // P x}, G₁.Adj x y → G.Adj x.1 y.1)
    {x₀ : {x : V // P x}} (p : G₁.Walk x₀ x₀) (hp : p.IsCycle) :
    ∃ q : G.Walk x₀.1 x₀.1, q.IsCycle ∧ q.edges = p.edges.map (Sym2.map Subtype.val) := by
  let φ : G₁ →g G := { toFun := Subtype.val, map_rel' := fun h => hAdj _ _ h }
  refine ⟨p.map φ, (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mpr hp, ?_⟩
  simp [φ, Walk.edges_map]

/-- 2-cut gluing theorem for circular embeddings (takes edge-gluing of two cycles `hglue`
as a hypothesis so it composes seamlessly with SpecB's `cycle_glue_edge`). -/
private lemma circularEmbedding_glue_twoCut {V : Type} [Fintype V] {G : SimpleGraph V}
    {u w : V} (huw : u ≠ w) {S T : Set V}
    (hdisj : Disjoint S T)
    (hST_u : u ∉ S ∧ u ∉ T) (hST_w : w ∉ S ∧ w ∉ T)
    (hcover : ∀ x : V, x = u ∨ x = w ∨ x ∈ S ∨ x ∈ T)
    (hno_cross : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y)
    (G₁ : SimpleGraph {x : V // x ∈ S ∨ x = u ∨ x = w})
    (hG₁_adj : ∀ x y, G₁.Adj x y ↔ G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(u, w))
    (G₂ : SimpleGraph {x : V // x ∈ T ∨ x = u ∨ x = w})
    (hG₂_adj : ∀ x y, G₂.Adj x y ↔ G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(u, w))
    (hglue :
      ∀ (x₁ : {x : V // x ∈ S ∨ x = u ∨ x = w}) (p₁ : G₁.Walk x₁ x₁)
        (x₂ : {x : V // x ∈ T ∨ x = u ∨ x = w}) (p₂ : G₂.Walk x₂ x₂),
        p₁.IsCycle → p₂.IsCycle →
        s(⟨u, Or.inr (Or.inl rfl)⟩, ⟨w, Or.inr (Or.inr rfl)⟩) ∈ p₁.edges →
        s(⟨u, Or.inr (Or.inl rfl)⟩, ⟨w, Or.inr (Or.inr rfl)⟩) ∈ p₂.edges →
        ∃ q : G.Walk u u, q.IsCycle ∧
          ∀ e : Sym2 V, e ∈ q.edges ↔
            e ≠ s(u, w) ∧ ((∃ e₁ ∈ p₁.edges, Sym2.map Subtype.val e₁ = e) ∨
                           (∃ e₂ ∈ p₂.edges, Sym2.map Subtype.val e₂ = e)))
    (hce₁ : HasCircularEmbedding G₁) (hce₂ : HasCircularEmbedding G₂) :
    HasCircularEmbedding G := by
  classical
  let V₁ := {x : V // x ∈ S ∨ x = u ∨ x = w}
  let V₂ := {x : V // x ∈ T ∨ x = u ∨ x = w}
  let u₁ : V₁ := ⟨u, Or.inr (Or.inl rfl)⟩
  let w₁ : V₁ := ⟨w, Or.inr (Or.inr rfl)⟩
  let u₂ : V₂ := ⟨u, Or.inr (Or.inl rfl)⟩
  let w₂ : V₂ := ⟨w, Or.inr (Or.inr rfl)⟩
  let r₁ : Sym2 V₁ := s(u₁, w₁)
  let r₂ : Sym2 V₂ := s(u₂, w₂)
  let r : Sym2 V := s(u, w)
  have hr₁_mem : r₁ ∈ G₁.edgeSet := (hG₁_adj u₁ w₁).mpr (Or.inr rfl)
  have hr₂_mem : r₂ ∈ G₂.edgeSet := (hG₂_adj u₂ w₂).mpr (Or.inr rfl)
  have hval_r₁ : Sym2.map Subtype.val r₁ = r := rfl
  have hval_r₂ : Sym2.map Subtype.val r₂ = r := rfl
  -- Disjointness & decomposition of edge sets
  have hS_of_ne_r₁ : ∀ e₁ ∈ G₁.edgeSet, e₁ ≠ r₁ → ∃ s ∈ S, s ∈ Sym2.map Subtype.val e₁ := by
    intro e₁ he₁ hne
    induction e₁ using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G₁.ne_of_adj he₁
      rcases a.2 with ha | ha | ha
      · exact ⟨a.1, ha, by simp⟩
      · rcases b.2 with hb | hb | hb
        · exact ⟨b.1, hb, by simp⟩
        · exact absurd (Subtype.ext (ha.trans hb.symm)) hab
        · exfalso; apply hne
          change s(a, b) = s(u₁, w₁)
          rw [show a = u₁ from Subtype.ext ha, show b = w₁ from Subtype.ext hb]
      · rcases b.2 with hb | hb | hb
        · exact ⟨b.1, hb, by simp⟩
        · exfalso; apply hne
          change s(a, b) = s(u₁, w₁)
          rw [show a = w₁ from Subtype.ext ha, show b = u₁ from Subtype.ext hb, Sym2.eq_swap]
        · exact absurd (Subtype.ext (ha.trans hb.symm)) hab
  have hT_of_ne_r₂ : ∀ e₂ ∈ G₂.edgeSet, e₂ ≠ r₂ → ∃ t ∈ T, t ∈ Sym2.map Subtype.val e₂ := by
    intro e₂ he₂ hne
    induction e₂ using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G₂.ne_of_adj he₂
      rcases a.2 with ha | ha | ha
      · exact ⟨a.1, ha, by simp⟩
      · rcases b.2 with hb | hb | hb
        · exact ⟨b.1, hb, by simp⟩
        · exact absurd (Subtype.ext (ha.trans hb.symm)) hab
        · exfalso; apply hne
          change s(a, b) = s(u₂, w₂)
          rw [show a = u₂ from Subtype.ext ha, show b = w₂ from Subtype.ext hb]
      · rcases b.2 with hb | hb | hb
        · exact ⟨b.1, hb, by simp⟩
        · exfalso; apply hne
          change s(a, b) = s(u₂, w₂)
          rw [show a = w₂ from Subtype.ext ha, show b = u₂ from Subtype.ext hb, Sym2.eq_swap]
        · exact absurd (Subtype.ext (ha.trans hb.symm)) hab
  have hno_S_in_G₂ : ∀ e₂ ∈ G₂.edgeSet, ∀ s ∈ S, s ∉ Sym2.map Subtype.val e₂ := by
    intro e₂ _ s hs hs_mem
    induction e₂ using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hs_mem
      rcases hs_mem with rfl | rfl
      · rcases a.2 with ha | ha | ha
        · exact Set.disjoint_left.mp hdisj hs ha
        · exact hST_u.1 (ha ▸ hs)
        · exact hST_w.1 (ha ▸ hs)
      · rcases b.2 with hb | hb | hb
        · exact Set.disjoint_left.mp hdisj hs hb
        · exact hST_u.1 (hb ▸ hs)
        · exact hST_w.1 (hb ▸ hs)
  have hno_T_in_G₁ : ∀ e₁ ∈ G₁.edgeSet, ∀ t ∈ T, t ∉ Sym2.map Subtype.val e₁ := by
    intro e₁ _ t ht ht_mem
    induction e₁ using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at ht_mem
      rcases ht_mem with rfl | rfl
      · rcases a.2 with ha | ha | ha
        · exact Set.disjoint_right.mp hdisj ht ha
        · exact hST_u.2 (ha ▸ ht)
        · exact hST_w.2 (ha ▸ ht)
      · rcases b.2 with hb | hb | hb
        · exact Set.disjoint_right.mp hdisj ht hb
        · exact hST_u.2 (hb ▸ ht)
        · exact hST_w.2 (hb ▸ ht)
  have hdisj_edges : ∀ e₁ ∈ G₁.edgeSet, ∀ e₂ ∈ G₂.edgeSet, e₁ ≠ r₁ → e₂ ≠ r₂ →
      Sym2.map Subtype.val e₁ ≠ Sym2.map Subtype.val e₂ := by
    intro e₁ he₁ e₂ he₂ hne₁ _ heq
    obtain ⟨s, hs, hsm⟩ := hS_of_ne_r₁ e₁ he₁ hne₁
    exact hno_S_in_G₂ e₂ he₂ s hs (heq ▸ hsm)
  have hval_ne_r₁ : ∀ e₁ : Sym2 V₁, e₁ ≠ r₁ → Sym2.map Subtype.val e₁ ≠ r :=
    fun e₁ hne heq => hne (sym2_map_val_injective (heq.trans hval_r₁.symm))
  have hval_ne_r₂ : ∀ e₂ : Sym2 V₂, e₂ ≠ r₂ → Sym2.map Subtype.val e₂ ≠ r :=
    fun e₂ hne heq => hne (sym2_map_val_injective (heq.trans hval_r₂.symm))
  have hmap_mem_G : ∀ e₁ ∈ G₁.edgeSet, e₁ ≠ r₁ → Sym2.map Subtype.val e₁ ∈ G.edgeSet := by
    intro e₁ he₁ hne
    induction e₁ using Sym2.ind with
    | _ a b =>
      exact ((hG₁_adj a b).mp he₁).resolve_right (hval_ne_r₁ s(a, b) hne)
  have hmap_mem_G₂ : ∀ e₂ ∈ G₂.edgeSet, e₂ ≠ r₂ → Sym2.map Subtype.val e₂ ∈ G.edgeSet := by
    intro e₂ he₂ hne
    induction e₂ using Sym2.ind with
    | _ a b =>
      exact ((hG₂_adj a b).mp he₂).resolve_right (hval_ne_r₂ s(a, b) hne)
  have hsplit_edge : ∀ e ∈ G.edgeSet, e ≠ r →
      (∃ e₁ ∈ G₁.edgeSet, e₁ ≠ r₁ ∧ Sym2.map Subtype.val e₁ = e) ∨
      (∃ e₂ ∈ G₂.edgeSet, e₂ ≠ r₂ ∧ Sym2.map Subtype.val e₂ = e) := by
    intro e he hne
    induction e using Sym2.ind with
    | _ a b =>
      rcases hcover a with rfl | rfl | ha | ha
      · rcases hcover b with rfl | rfl | hb | hb
        · exact absurd he (G.irrefl)
        · exact absurd rfl hne
        · left
          refine ⟨s(u₁, ⟨b, Or.inl hb⟩), (hG₁_adj _ _).mpr (Or.inl he), ?_, rfl⟩
          intro h; exact hne (congrArg (Sym2.map Subtype.val) h)
        · right
          refine ⟨s(u₂, ⟨b, Or.inl hb⟩), (hG₂_adj _ _).mpr (Or.inl he), ?_, rfl⟩
          intro h; exact hne (congrArg (Sym2.map Subtype.val) h)
      · rcases hcover b with rfl | rfl | hb | hb
        · exact absurd Sym2.eq_swap hne
        · exact absurd he (G.irrefl)
        · left
          refine ⟨s(w₁, ⟨b, Or.inl hb⟩), (hG₁_adj _ _).mpr (Or.inl he), ?_, rfl⟩
          intro h; exact hne (congrArg (Sym2.map Subtype.val) h)
        · right
          refine ⟨s(w₂, ⟨b, Or.inl hb⟩), (hG₂_adj _ _).mpr (Or.inl he), ?_, rfl⟩
          intro h; exact hne (congrArg (Sym2.map Subtype.val) h)
      · rcases hcover b with rfl | rfl | hb | hb
        · left
          refine ⟨s(⟨a, Or.inl ha⟩, u₁), (hG₁_adj _ _).mpr (Or.inl he), ?_, rfl⟩
          intro h; exact hne (congrArg (Sym2.map Subtype.val) h)
        · left
          refine ⟨s(⟨a, Or.inl ha⟩, w₁), (hG₁_adj _ _).mpr (Or.inl he), ?_, rfl⟩
          intro h; exact hne (congrArg (Sym2.map Subtype.val) h)
        · left
          refine ⟨s(⟨a, Or.inl ha⟩, ⟨b, Or.inl hb⟩), (hG₁_adj _ _).mpr (Or.inl he), ?_, rfl⟩
          intro h; exact hne (congrArg (Sym2.map Subtype.val) h)
        · exact absurd he (hno_cross a ha b hb)
      · rcases hcover b with rfl | rfl | hb | hb
        · right
          refine ⟨s(⟨a, Or.inl ha⟩, u₂), (hG₂_adj _ _).mpr (Or.inl he), ?_, rfl⟩
          intro h; exact hne (congrArg (Sym2.map Subtype.val) h)
        · right
          refine ⟨s(⟨a, Or.inl ha⟩, w₂), (hG₂_adj _ _).mpr (Or.inl he), ?_, rfl⟩
          intro h; exact hne (congrArg (Sym2.map Subtype.val) h)
        · exact absurd he.symm (hno_cross b hb a ha)
        · right
          refine ⟨s(⟨a, Or.inl ha⟩, ⟨b, Or.inl hb⟩), (hG₂_adj _ _).mpr (Or.inl he), ?_, rfl⟩
          intro h; exact hne (congrArg (Sym2.map Subtype.val) h)
  -- Unpack circular embeddings of G₁ and G₂
  obtain ⟨k₁, face₁, hcyc₁, hcov₁, hlink₁⟩ := hce₁
  obtain ⟨k₂, face₂, hcyc₂, hcov₂, hlink₂⟩ := hce₂
  obtain ⟨i₁, j₁, hij₁, hfaces₁⟩ := exists_two_faces hcov₁ r₁ hr₁_mem
  obtain ⟨i₂, j₂, hij₂, hfaces₂⟩ := exists_two_faces hcov₂ r₂ hr₂_mem
  have hi₁_r : r₁ ∈ (face₁ i₁).2.edges := by
    have : i₁ ∈ ({i₁, j₁} : Set (Fin k₁)) := Or.inl rfl
    rwa [← hfaces₁] at this
  have hj₁_r : r₁ ∈ (face₁ j₁).2.edges := by
    have : j₁ ∈ ({i₁, j₁} : Set (Fin k₁)) := Or.inr rfl
    rwa [← hfaces₁] at this
  have hi₂_r : r₂ ∈ (face₂ i₂).2.edges := by
    have : i₂ ∈ ({i₂, j₂} : Set (Fin k₂)) := Or.inl rfl
    rwa [← hfaces₂] at this
  have hj₂_r : r₂ ∈ (face₂ j₂).2.edges := by
    have : j₂ ∈ ({i₂, j₂} : Set (Fin k₂)) := Or.inr rfl
    rwa [← hfaces₂] at this
  have hno_r₁ : ∀ i : Fin k₁, i ≠ i₁ → i ≠ j₁ → ∀ e ∈ (face₁ i).2.edges, Sym2.map Subtype.val e ≠ r := by
    intro i hi hj e he heq
    have her : e = r₁ := sym2_map_val_injective (heq.trans hval_r₁.symm)
    have hmem : i ∈ ({i₁, j₁} : Set (Fin k₁)) := hfaces₁ ▸ (her ▸ he)
    rcases hmem with rfl | rfl <;> contradiction
  have hno_r₂ : ∀ j : Fin k₂, j ≠ i₂ → j ≠ j₂ → ∀ e ∈ (face₂ j).2.edges, Sym2.map Subtype.val e ≠ r := by
    intro j hi hj e he heq
    have her : e = r₂ := sym2_map_val_injective (heq.trans hval_r₂.symm)
    have hmem : j ∈ ({i₂, j₂} : Set (Fin k₂)) := hfaces₂ ▸ (her ▸ he)
    rcases hmem with rfl | rfl <;> contradiction
  -- Build glued cycle A₁₂ from face₁ i₁ and face₂ i₂
  obtain ⟨A₁₂, hA₁₂_cyc, hA₁₂_edges⟩ :=
    hglue (face₁ i₁).1 (face₁ i₁).2 (face₂ i₂).1 (face₂ i₂).2
      (hcyc₁ i₁) (hcyc₂ i₂) hi₁_r hi₂_r
  -- Neighbor edges of r₁ at u₁, w₁ in faces i₁, j₁ (and symmetrically for G₂)
  obtain ⟨au₁, hau₁_ne, hau₁_u, hau₁_e, hau₁_G⟩ :=
    exists_other_cycle_edge (face₁ i₁).2 (hcyc₁ i₁) u₁ r₁ (Sym2.mem_mk_left u₁ w₁) hi₁_r
  obtain ⟨bu₁, hbu₁_ne, hbu₁_u, hbu₁_e, hbu₁_G⟩ :=
    exists_other_cycle_edge (face₁ j₁).2 (hcyc₁ j₁) u₁ r₁ (Sym2.mem_mk_left u₁ w₁) hj₁_r
  obtain ⟨au₂, hau₂_ne, hau₂_u, hau₂_e, hau₂_G⟩ :=
    exists_other_cycle_edge (face₂ i₂).2 (hcyc₂ i₂) u₂ r₂ (Sym2.mem_mk_left u₂ w₂) hi₂_r
  obtain ⟨bu₂, hbu₂_ne, hbu₂_u, hbu₂_e, hbu₂_G⟩ :=
    exists_other_cycle_edge (face₂ j₂).2 (hcyc₂ j₂) u₂ r₂ (Sym2.mem_mk_left u₂ w₂) hj₂_r
  obtain ⟨aw₁, haw₁_ne, haw₁_w, haw₁_e, haw₁_G⟩ :=
    exists_other_cycle_edge (face₁ i₁).2 (hcyc₁ i₁) w₁ r₁ (Sym2.mem_mk_right u₁ w₁) hi₁_r
  obtain ⟨bw₁, hbw₁_ne, hbw₁_w, hbw₁_e, hbw₁_G⟩ :=
    exists_other_cycle_edge (face₁ j₁).2 (hcyc₁ j₁) w₁ r₁ (Sym2.mem_mk_right u₁ w₁) hj₁_r
  obtain ⟨aw₂, haw₂_ne, haw₂_w, haw₂_e, haw₂_G⟩ :=
    exists_other_cycle_edge (face₂ i₂).2 (hcyc₂ i₂) w₂ r₂ (Sym2.mem_mk_right u₂ w₂) hi₂_r
  obtain ⟨bw₂, hbw₂_ne, hbw₂_w, hbw₂_e, hbw₂_G⟩ :=
    exists_other_cycle_edge (face₂ j₂).2 (hcyc₂ j₂) w₂ r₂ (Sym2.mem_mk_right u₂ w₂) hj₂_r
  -- Helper: if v ∈ Sym2.map Subtype.val e, then the corresponding subtype vertex is in e
  have hmem_map_val : ∀ {P : V → Prop} (x : {v : V // P v}) (e : Sym2 {v : V // P v}),
      x.1 ∈ Sym2.map Subtype.val e ↔ x ∈ e := by
    intro P x e
    induction e using Sym2.ind with
    | _ a b => simp [Subtype.ext_iff]
  -- Split on whether edge s(u, w) is already in G
  by_cases huw_edge : G.Adj u w
  · -- Case 2: r ∈ G.edgeSet. Delete i₁, i₂; keep j₁, j₂; add A₁₂.
    let I := {i : Fin k₁ // i ≠ i₁} ⊕ {j : Fin k₂ // j ≠ i₂} ⊕ Unit
    let k := Fintype.card I
    let eIdx : Fin k ≃ I := (Fintype.equivFin I).symm
    let face₁_map : ∀ i : {i : Fin k₁ // i ≠ i₁},
        {q : G.Walk (face₁ i.1).1.1 (face₁ i.1).1.1 //
          q.IsCycle ∧ q.edges = (face₁ i.1).2.edges.map (Sym2.map Subtype.val)} := fun i =>
      let h := map_cycle_all G₁ (fun a b hab => by
        rcases (hG₁_adj a b).mp hab with h1 | h2
        · exact h1
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · rw [h1', h2']; exact huw_edge
          · rw [h1', h2']; exact huw_edge.symm)
        (face₁ i.1).2 (hcyc₁ i.1)
      ⟨Classical.choose h, Classical.choose_spec h⟩
    let face₂_map : ∀ j : {j : Fin k₂ // j ≠ i₂},
        {q : G.Walk (face₂ j.1).1.1 (face₂ j.1).1.1 //
          q.IsCycle ∧ q.edges = (face₂ j.1).2.edges.map (Sym2.map Subtype.val)} := fun j =>
      let h := map_cycle_all G₂ (fun a b hab => by
        rcases (hG₂_adj a b).mp hab with h1 | h2
        · exact h1
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · rw [h1', h2']; exact huw_edge
          · rw [h1', h2']; exact huw_edge.symm)
        (face₂ j.1).2 (hcyc₂ j.1)
      ⟨Classical.choose h, Classical.choose_spec h⟩
    let faceI : I → Σ v : V, G.Walk v v
      | Sum.inl i => ⟨(face₁ i.1).1.1, (face₁_map i).1⟩
      | Sum.inr (Sum.inl j) => ⟨(face₂ j.1).1.1, (face₂_map j).1⟩
      | Sum.inr (Sum.inr ()) => ⟨u, A₁₂⟩
    let face : Fin k → Σ v : V, G.Walk v v := fun idx => faceI (eIdx idx)
    have hmem_faceI₁ : ∀ (i : {i : Fin k₁ // i ≠ i₁}) (e : Sym2 V),
        e ∈ (faceI (Sum.inl i)).2.edges ↔ ∃ e₁ ∈ (face₁ i.1).2.edges, Sym2.map Subtype.val e₁ = e := by
      intro i e
      change e ∈ (face₁_map i).1.edges ↔ _
      rw [(face₁_map i).2.2, List.mem_map]
    have hmem_faceI₂ : ∀ (j : {j : Fin k₂ // j ≠ i₂}) (e : Sym2 V),
        e ∈ (faceI (Sum.inr (Sum.inl j))).2.edges ↔ ∃ e₂ ∈ (face₂ j.1).2.edges, Sym2.map Subtype.val e₂ = e := by
      intro j e
      change e ∈ (face₂_map j).1.edges ↔ _
      rw [(face₂_map j).2.2, List.mem_map]
    have hmem_faceIA : ∀ e : Sym2 V,
        e ∈ (faceI (Sum.inr (Sum.inr ()))).2.edges ↔
          e ≠ r ∧ ((∃ e₁ ∈ (face₁ i₁).2.edges, Sym2.map Subtype.val e₁ = e) ∨
                   (∃ e₂ ∈ (face₂ i₂).2.edges, Sym2.map Subtype.val e₂ = e)) := hA₁₂_edges
    -- Lifting CornerAdj steps avoiding r₁ from G₁ to face
    let idx₁ : Fin k₁ → Fin k := fun i =>
      eIdx.symm (if h : i = i₁ then Sum.inr (Sum.inr ()) else Sum.inl ⟨i, h⟩)
    let idx₂ : Fin k₂ → Fin k := fun j =>
      eIdx.symm (if h : j = i₂ then Sum.inr (Sum.inr ()) else Sum.inr (Sum.inl ⟨j, h⟩))
    have hlift_mem₁ : ∀ (i : Fin k₁) (e₁ : Sym2 V₁),
        e₁ ≠ r₁ → e₁ ∈ (face₁ i).2.edges → Sym2.map Subtype.val e₁ ∈ (face (idx₁ i)).2.edges := by
      intro i e₁ hne he₁
      dsimp only [face, idx₁]
      rw [eIdx.apply_symm_apply]
      by_cases hi : i = i₁
      · rw [dif_pos hi]
        exact (hmem_faceIA _).mpr ⟨hval_ne_r₁ e₁ hne, Or.inl ⟨e₁, hi ▸ he₁, rfl⟩⟩
      · rw [dif_neg hi]
        exact (hmem_faceI₁ ⟨i, hi⟩ _).mpr ⟨e₁, he₁, rfl⟩
    have hlift_mem₂ : ∀ (j : Fin k₂) (e₂ : Sym2 V₂),
        e₂ ≠ r₂ → e₂ ∈ (face₂ j).2.edges → Sym2.map Subtype.val e₂ ∈ (face (idx₂ j)).2.edges := by
      intro j e₂ hne he₂
      dsimp only [face, idx₂]
      rw [eIdx.apply_symm_apply]
      by_cases hj : j = i₂
      · rw [dif_pos hj]
        exact (hmem_faceIA _).mpr ⟨hval_ne_r₂ e₂ hne, Or.inr ⟨e₂, hj ▸ he₂, rfl⟩⟩
      · rw [dif_neg hj]
        exact (hmem_faceI₂ ⟨j, hj⟩ _).mpr ⟨e₂, he₂, rfl⟩
    have hlift_corner₁ : ∀ (v₁ : V₁) {e₁ f₁ : Sym2 V₁},
        e₁ ≠ r₁ → f₁ ≠ r₁ → CornerAdj face₁ v₁ e₁ f₁ →
        CornerAdj face v₁.1 (Sym2.map Subtype.val e₁) (Sym2.map Subtype.val f₁) := by
      intro v₁ e₁ f₁ he₁ hf₁ ⟨i, hne, hve, hvf, hei, hfi⟩
      exact ⟨idx₁ i, fun h => hne (sym2_map_val_injective h),
        (hmem_map_val v₁ e₁).mpr hve, (hmem_map_val v₁ f₁).mpr hvf,
        hlift_mem₁ i e₁ he₁ hei, hlift_mem₁ i f₁ hf₁ hfi⟩
    have hlift_corner₂ : ∀ (v₂ : V₂) {e₂ f₂ : Sym2 V₂},
        e₂ ≠ r₂ → f₂ ≠ r₂ → CornerAdj face₂ v₂ e₂ f₂ →
        CornerAdj face v₂.1 (Sym2.map Subtype.val e₂) (Sym2.map Subtype.val f₂) := by
      intro v₂ e₂ f₂ he₂ hf₂ ⟨j, hne, hve, hvf, hej, hfj⟩
      exact ⟨idx₂ j, fun h => hne (sym2_map_val_injective h),
        (hmem_map_val v₂ e₂).mpr hve, (hmem_map_val v₂ f₂).mpr hvf,
        hlift_mem₂ j e₂ he₂ hej, hlift_mem₂ j f₂ hf₂ hfj⟩
    have hlift_rt₁ : ∀ (v₁ : V₁) {e₁ f₁ : Sym2 V₁},
        Relation.ReflTransGen (fun x y => x ≠ r₁ ∧ y ≠ r₁ ∧ CornerAdj face₁ v₁ x y) e₁ f₁ →
        Relation.ReflTransGen (CornerAdj face v₁.1) (Sym2.map Subtype.val e₁) (Sym2.map Subtype.val f₁) := by
      intro v₁ e₁ f₁ h
      induction h with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail (hlift_corner₁ v₁ hab.1 hab.2.1 hab.2.2)
    have hlift_rt₂ : ∀ (v₂ : V₂) {e₂ f₂ : Sym2 V₂},
        Relation.ReflTransGen (fun x y => x ≠ r₂ ∧ y ≠ r₂ ∧ CornerAdj face₂ v₂ x y) e₂ f₂ →
        Relation.ReflTransGen (CornerAdj face v₂.1) (Sym2.map Subtype.val e₂) (Sym2.map Subtype.val f₂) := by
      intro v₂ e₂ f₂ h
      induction h with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail (hlift_corner₂ v₂ hab.1 hab.2.1 hab.2.2)
    -- Every edge of G incident to u connects to map val au₁
    have hconn_u : ∀ e ∈ G.edgeSet, u ∈ e →
        Relation.ReflTransGen (CornerAdj face u) e (Sym2.map Subtype.val au₁) := by
      intro e he hue
      have hau₁_to_au₂ : CornerAdj face u (Sym2.map Subtype.val au₁) (Sym2.map Subtype.val au₂) := by
        refine ⟨eIdx.symm (Sum.inr (Sum.inr ())),
          hdisj_edges au₁ hau₁_G au₂ hau₂_G hau₁_ne hau₂_ne,
          (hmem_map_val u₁ au₁).mpr hau₁_u, (hmem_map_val u₂ au₂).mpr hau₂_u, ?_, ?_⟩
        · dsimp only [face]; rw [eIdx.apply_symm_apply]
          exact (hmem_faceIA _).mpr ⟨hval_ne_r₁ au₁ hau₁_ne, Or.inl ⟨au₁, hau₁_e, rfl⟩⟩
        · dsimp only [face]; rw [eIdx.apply_symm_apply]
          exact (hmem_faceIA _).mpr ⟨hval_ne_r₂ au₂ hau₂_ne, Or.inr ⟨au₂, hau₂_e, rfl⟩⟩
      by_cases her : e = r
      · subst her
        have hr_to_bu₁ : CornerAdj face u r (Sym2.map Subtype.val bu₁) := by
          refine ⟨eIdx.symm (Sum.inl ⟨j₁, hij₁.symm⟩),
            (hval_ne_r₁ bu₁ hbu₁_ne).symm, Sym2.mem_mk_left u w,
            (hmem_map_val u₁ bu₁).mpr hbu₁_u, ?_, ?_⟩
          · dsimp only [face]; rw [eIdx.apply_symm_apply]
            exact (hmem_faceI₁ ⟨j₁, hij₁.symm⟩ _).mpr ⟨r₁, hj₁_r, rfl⟩
          · dsimp only [face]; rw [eIdx.apply_symm_apply]
            exact (hmem_faceI₁ ⟨j₁, hij₁.symm⟩ _).mpr ⟨bu₁, hbu₁_e, rfl⟩
        have hbu₁_to_au₁ := hlift_rt₁ u₁ (link_del_connected hcyc₁ hcov₁ hlink₁ u₁ r₁ hr₁_mem
          (Sym2.mem_mk_left u₁ w₁) i₁ j₁ hij₁ hi₁_r hj₁_r au₁ bu₁ hau₁_ne hau₁_u hau₁_e
          hbu₁_ne hbu₁_u hbu₁_e bu₁ hbu₁_G hbu₁_u hbu₁_ne)
        exact .head hr_to_bu₁ hbu₁_to_au₁
      · rcases hsplit_edge e he her with ⟨e₁, he₁, hne₁, rfl⟩ | ⟨e₂, he₂, hne₂, rfl⟩
        · exact hlift_rt₁ u₁ (link_del_connected hcyc₁ hcov₁ hlink₁ u₁ r₁ hr₁_mem
            (Sym2.mem_mk_left u₁ w₁) i₁ j₁ hij₁ hi₁_r hj₁_r au₁ bu₁ hau₁_ne hau₁_u hau₁_e
            hbu₁_ne hbu₁_u hbu₁_e e₁ he₁ ((hmem_map_val u₁ e₁).mp hue) hne₁)
        · have h2 := hlift_rt₂ u₂ (link_del_connected hcyc₂ hcov₂ hlink₂ u₂ r₂ hr₂_mem
            (Sym2.mem_mk_left u₂ w₂) i₂ j₂ hij₂ hi₂_r hj₂_r au₂ bu₂ hau₂_ne hau₂_u hau₂_e
            hbu₂_ne hbu₂_u hbu₂_e e₂ he₂ ((hmem_map_val u₂ e₂).mp hue) hne₂)
          exact h2.tail (cornerAdj_symm hau₁_to_au₂)
    -- Every edge of G incident to w connects to map val aw₁
    have hconn_w : ∀ e ∈ G.edgeSet, w ∈ e →
        Relation.ReflTransGen (CornerAdj face w) e (Sym2.map Subtype.val aw₁) := by
      intro e he hwe
      have haw₁_to_aw₂ : CornerAdj face w (Sym2.map Subtype.val aw₁) (Sym2.map Subtype.val aw₂) := by
        refine ⟨eIdx.symm (Sum.inr (Sum.inr ())),
          hdisj_edges aw₁ haw₁_G aw₂ haw₂_G haw₁_ne haw₂_ne,
          (hmem_map_val w₁ aw₁).mpr haw₁_w, (hmem_map_val w₂ aw₂).mpr haw₂_w, ?_, ?_⟩
        · dsimp only [face]; rw [eIdx.apply_symm_apply]
          exact (hmem_faceIA _).mpr ⟨hval_ne_r₁ aw₁ haw₁_ne, Or.inl ⟨aw₁, haw₁_e, rfl⟩⟩
        · dsimp only [face]; rw [eIdx.apply_symm_apply]
          exact (hmem_faceIA _).mpr ⟨hval_ne_r₂ aw₂ haw₂_ne, Or.inr ⟨aw₂, haw₂_e, rfl⟩⟩
      by_cases her : e = r
      · subst her
        have hr_to_bw₁ : CornerAdj face w r (Sym2.map Subtype.val bw₁) := by
          refine ⟨eIdx.symm (Sum.inl ⟨j₁, hij₁.symm⟩),
            (hval_ne_r₁ bw₁ hbw₁_ne).symm, Sym2.mem_mk_right u w,
            (hmem_map_val w₁ bw₁).mpr hbw₁_w, ?_, ?_⟩
          · dsimp only [face]; rw [eIdx.apply_symm_apply]
            exact (hmem_faceI₁ ⟨j₁, hij₁.symm⟩ _).mpr ⟨r₁, hj₁_r, rfl⟩
          · dsimp only [face]; rw [eIdx.apply_symm_apply]
            exact (hmem_faceI₁ ⟨j₁, hij₁.symm⟩ _).mpr ⟨bw₁, hbw₁_e, rfl⟩
        have hbw₁_to_aw₁ := hlift_rt₁ w₁ (link_del_connected hcyc₁ hcov₁ hlink₁ w₁ r₁ hr₁_mem
          (Sym2.mem_mk_right u₁ w₁) i₁ j₁ hij₁ hi₁_r hj₁_r aw₁ bw₁ haw₁_ne haw₁_w haw₁_e
          hbw₁_ne hbw₁_w hbw₁_e bw₁ hbw₁_G hbw₁_w hbw₁_ne)
        exact .head hr_to_bw₁ hbw₁_to_aw₁
      · rcases hsplit_edge e he her with ⟨e₁, he₁, hne₁, rfl⟩ | ⟨e₂, he₂, hne₂, rfl⟩
        · exact hlift_rt₁ w₁ (link_del_connected hcyc₁ hcov₁ hlink₁ w₁ r₁ hr₁_mem
            (Sym2.mem_mk_right u₁ w₁) i₁ j₁ hij₁ hi₁_r hj₁_r aw₁ bw₁ haw₁_ne haw₁_w haw₁_e
            hbw₁_ne hbw₁_w hbw₁_e e₁ he₁ ((hmem_map_val w₁ e₁).mp hwe) hne₁)
        · have h2 := hlift_rt₂ w₂ (link_del_connected hcyc₂ hcov₂ hlink₂ w₂ r₂ hr₂_mem
            (Sym2.mem_mk_right u₂ w₂) i₂ j₂ hij₂ hi₂_r hj₂_r aw₂ bw₂ haw₂_ne haw₂_w haw₂_e
            hbw₂_ne hbw₂_w hbw₂_e e₂ he₂ ((hmem_map_val w₂ e₂).mp hwe) hne₂)
          exact h2.tail (cornerAdj_symm haw₁_to_aw₂)
    refine ⟨k, face, ?_, ?_, ?_⟩
    · intro idx
      change (faceI (eIdx idx)).2.IsCycle
      rcases eIdx idx with i | j | ⟨⟩
      · exact (face₁_map i).2.1
      · exact (face₂_map j).2.1
      · exact hA₁₂_cyc
    · -- Double cover
      intro e he
      by_cases her : e = r
      · subst her
        have hset : {idx : Fin k | r ∈ (face idx).2.edges} =
            {eIdx.symm (Sum.inl ⟨j₁, hij₁.symm⟩), eIdx.symm (Sum.inr (Sum.inl ⟨j₂, hij₂.symm⟩))} := by
          ext idx
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, face]
          constructor
          · intro hmem
            rcases h : eIdx idx with i | j | ⟨⟩
            · rw [h] at hmem
              obtain ⟨e₁, he₁, heq⟩ := (hmem_faceI₁ i r).mp hmem
              have her₁ : e₁ = r₁ := sym2_map_val_injective (heq.trans hval_r₁.symm)
              have hi_mem : i.1 ∈ ({i₁, j₁} : Set (Fin k₁)) := hfaces₁ ▸ (her₁ ▸ he₁)
              rcases hi_mem with h1 | h2
              · exact absurd h1 i.2
              · left; apply eIdx.injective; rw [h, eIdx.apply_symm_apply]; exact congrArg Sum.inl (Subtype.ext h2)
            · rw [h] at hmem
              obtain ⟨e₂, he₂, heq⟩ := (hmem_faceI₂ j r).mp hmem
              have her₂ : e₂ = r₂ := sym2_map_val_injective (heq.trans hval_r₂.symm)
              have hj_mem : j.1 ∈ ({i₂, j₂} : Set (Fin k₂)) := hfaces₂ ▸ (her₂ ▸ he₂)
              rcases hj_mem with h1 | h2
              · exact absurd h1 j.2
              · right; apply eIdx.injective; rw [h, eIdx.apply_symm_apply]; exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h2)
            · rw [h] at hmem
              exact absurd rfl ((hmem_faceIA r).mp hmem).1
          · rintro (rfl | rfl)
            · rw [eIdx.apply_symm_apply]
              exact (hmem_faceI₁ ⟨j₁, hij₁.symm⟩ r).mpr ⟨r₁, hj₁_r, rfl⟩
            · rw [eIdx.apply_symm_apply]
              exact (hmem_faceI₂ ⟨j₂, hij₂.symm⟩ r).mpr ⟨r₂, hj₂_r, rfl⟩
        rw [hset, Set.ncard_pair]
        intro heq
        have := eIdx.symm.injective heq
        cases this
      · rcases hsplit_edge e he her with ⟨e₁, he₁, hne₁, rfl⟩ | ⟨e₂, he₂, hne₂, rfl⟩
        · have hbij : {idx : Fin k | Sym2.map Subtype.val e₁ ∈ (face idx).2.edges} =
              idx₁ '' {i : Fin k₁ | e₁ ∈ (face₁ i).2.edges} := by
            ext idx
            simp only [Set.mem_ofPred_eq, Set.mem_image, face]
            constructor
            · intro hmem
              rcases h : eIdx idx with i | j | ⟨⟩
              · rw [h] at hmem
                obtain ⟨e₁', he₁', heq⟩ := (hmem_faceI₁ i _).mp hmem
                have : e₁' = e₁ := sym2_map_val_injective heq
                subst this
                exact ⟨i.1, he₁', by simp [idx₁, i.2, h, eIdx.symm_apply_eq]⟩
              · rw [h] at hmem
                obtain ⟨e₂', he₂', heq⟩ := (hmem_faceI₂ j _).mp hmem
                have hne₂' : e₂' ≠ r₂ := fun hr2 => hval_ne_r₁ e₁ hne₁ (heq.symm.trans (hr2 ▸ hval_r₂))
                exact absurd heq.symm (hdisj_edges e₁ he₁ e₂' (Walk.edges_subset_edgeSet _ he₂') hne₁ hne₂')
              · rw [h] at hmem
                rcases ((hmem_faceIA _).mp hmem).2 with ⟨e₁', he₁', heq⟩ | ⟨e₂', he₂', heq⟩
                · have : e₁' = e₁ := sym2_map_val_injective heq
                  subst this
                  exact ⟨i₁, he₁', by dsimp only [idx₁]; rw [dif_pos rfl, eIdx.symm_apply_eq]; exact h.symm⟩
                · have hne₂' : e₂' ≠ r₂ := fun hr2 => hval_ne_r₁ e₁ hne₁ (heq.symm.trans (hr2 ▸ hval_r₂))
                  exact absurd heq.symm (hdisj_edges e₁ he₁ e₂' (Walk.edges_subset_edgeSet _ he₂') hne₁ hne₂')
            · rintro ⟨i, hi, rfl⟩
              exact hlift_mem₁ i e₁ hne₁ hi
          have hidx₁_inj : Function.Injective idx₁ := by
            intro a b h
            have h' := eIdx.symm.injective h
            by_cases ha : a = i₁ <;> by_cases hb : b = i₁
            · exact ha.trans hb.symm
            · simp only [dif_pos ha, dif_neg hb] at h'; cases h'
            · simp only [dif_neg ha, dif_pos hb] at h'; cases h'
            · simp only [dif_neg ha, dif_neg hb] at h'
              exact congrArg Subtype.val (Sum.inl.inj h')
          rw [hbij, Set.ncard_image_of_injective _ hidx₁_inj, hcov₁ e₁ he₁]
        · have hbij : {idx : Fin k | Sym2.map Subtype.val e₂ ∈ (face idx).2.edges} =
              idx₂ '' {j : Fin k₂ | e₂ ∈ (face₂ j).2.edges} := by
            ext idx
            simp only [Set.mem_ofPred_eq, Set.mem_image, face]
            constructor
            · intro hmem
              rcases h : eIdx idx with i | j | ⟨⟩
              · rw [h] at hmem
                obtain ⟨e₁', he₁', heq⟩ := (hmem_faceI₁ i _).mp hmem
                have hne₁' : e₁' ≠ r₁ := fun hr1 => hval_ne_r₂ e₂ hne₂ (heq.symm.trans (hr1 ▸ hval_r₁))
                exact absurd heq (hdisj_edges e₁' (Walk.edges_subset_edgeSet _ he₁') e₂ he₂ hne₁' hne₂)
              · rw [h] at hmem
                obtain ⟨e₂', he₂', heq⟩ := (hmem_faceI₂ j _).mp hmem
                have : e₂' = e₂ := sym2_map_val_injective heq
                subst this
                exact ⟨j.1, he₂', by dsimp only [idx₂]; rw [dif_neg j.2, eIdx.symm_apply_eq]; exact h.symm⟩
              · rw [h] at hmem
                rcases ((hmem_faceIA _).mp hmem).2 with ⟨e₁', he₁', heq⟩ | ⟨e₂', he₂', heq⟩
                · have hne₁' : e₁' ≠ r₁ := fun hr1 => hval_ne_r₂ e₂ hne₂ (heq.symm.trans (hr1 ▸ hval_r₁))
                  exact absurd heq (hdisj_edges e₁' (Walk.edges_subset_edgeSet _ he₁') e₂ he₂ hne₁' hne₂)
                · have : e₂' = e₂ := sym2_map_val_injective heq
                  subst this
                  exact ⟨i₂, he₂', by dsimp only [idx₂]; rw [dif_pos rfl, eIdx.symm_apply_eq]; exact h.symm⟩
            · rintro ⟨j, hj, rfl⟩
              exact hlift_mem₂ j e₂ hne₂ hj
          have hidx₂_inj : Function.Injective idx₂ := by
            intro a b h
            have h' := eIdx.symm.injective h
            by_cases ha : a = i₂ <;> by_cases hb : b = i₂
            · exact ha.trans hb.symm
            · simp only [dif_pos ha, dif_neg hb] at h'; cases h'
            · simp only [dif_neg ha, dif_pos hb] at h'; cases h'
            · simp only [dif_neg ha, dif_neg hb] at h'
              exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h'))
          rw [hbij, Set.ncard_image_of_injective _ hidx₂_inj, hcov₂ e₂ he₂]
    · -- Vertex link connectivity
      intro v e he f hf hve hvf
      rcases hcover v with rfl | rfl | hvS | hvT
      · exact (hconn_u e he hve).trans (reflTransGen_cornerAdj_symm (hconn_u f hf hvf))
      · exact (hconn_w e he hve).trans (reflTransGen_cornerAdj_symm (hconn_w f hf hvf))
      · -- v ∈ S: all edges at v belong to G₁ \ {r₁}
        have he_ne_r : e ≠ r := by
          intro h; subst h; rw [Sym2.mem_iff] at hve
          rcases hve with rfl | rfl <;> [exact hST_u.1 hvS; exact hST_w.1 hvS]
        have hf_ne_r : f ≠ r := by
          intro h; subst h; rw [Sym2.mem_iff] at hvf
          rcases hvf with rfl | rfl <;> [exact hST_u.1 hvS; exact hST_w.1 hvS]
        obtain ⟨e₁, he₁, _, rfl⟩ := (hsplit_edge e he he_ne_r).resolve_right (fun ⟨e₂, he₂, _, heq⟩ =>
          hno_S_in_G₂ e₂ he₂ v hvS (heq ▸ hve))
        obtain ⟨f₁, hf₁, _, rfl⟩ := (hsplit_edge f hf hf_ne_r).resolve_right (fun ⟨f₂, hf₂, _, hfq⟩ =>
          hno_S_in_G₂ f₂ hf₂ v hvS (hfq ▸ hvf))
        let v₁ : V₁ := ⟨v, Or.inl hvS⟩
        have hstep := hlink₁ v₁ e₁ he₁ f₁ hf₁ ((hmem_map_val v₁ e₁).mp hve) ((hmem_map_val v₁ f₁).mp hvf)
        have hnot_r₁ : ∀ x : Sym2 V₁, v₁ ∈ x → x ≠ r₁ := by
          intro x hvx hxr; subst hxr; rw [Sym2.mem_iff] at hvx
          rcases hvx with h | h
          · exact hST_u.1 (by have : v = u := congrArg Subtype.val h; rwa [this] at hvS)
          · exact hST_w.1 (by have : v = w := congrArg Subtype.val h; rwa [this] at hvS)
        have hlift_avoid : ∀ {a b : Sym2 V₁}, Relation.ReflTransGen (CornerAdj face₁ v₁) a b →
            Relation.ReflTransGen (fun x y => x ≠ r₁ ∧ y ≠ r₁ ∧ CornerAdj face₁ v₁ x y) a b := by
          intro a b hs
          induction hs with
          | refl => exact .refl
          | @tail x y _ hxy ih =>
            rcases hxy with ⟨i, hne, hvx, hvy, hi, hy⟩
            exact Relation.ReflTransGen.tail ih ⟨hnot_r₁ x hvx, hnot_r₁ y hvy, ⟨i, hne, hvx, hvy, hi, hy⟩⟩
        exact hlift_rt₁ v₁ (hlift_avoid hstep)
      · -- v ∈ T: symmetrically
        have he_ne_r : e ≠ r := by
          intro h; subst h; rw [Sym2.mem_iff] at hve
          rcases hve with rfl | rfl <;> [exact hST_u.2 hvT; exact hST_w.2 hvT]
        have hf_ne_r : f ≠ r := by
          intro h; subst h; rw [Sym2.mem_iff] at hvf
          rcases hvf with rfl | rfl <;> [exact hST_u.2 hvT; exact hST_w.2 hvT]
        obtain ⟨e₂, he₂, _, rfl⟩ := (hsplit_edge e he he_ne_r).resolve_left (fun ⟨e₁, he₁, _, heq⟩ =>
          hno_T_in_G₁ e₁ he₁ v hvT (heq ▸ hve))
        obtain ⟨f₂, hf₂, _, rfl⟩ := (hsplit_edge f hf hf_ne_r).resolve_left (fun ⟨f₁, hf₁, _, hfq⟩ =>
          hno_T_in_G₁ f₁ hf₁ v hvT (hfq ▸ hvf))
        let v₂ : V₂ := ⟨v, Or.inl hvT⟩
        have hstep := hlink₂ v₂ e₂ he₂ f₂ hf₂ ((hmem_map_val v₂ e₂).mp hve) ((hmem_map_val v₂ f₂).mp hvf)
        have hnot_r₂ : ∀ x : Sym2 V₂, v₂ ∈ x → x ≠ r₂ := by
          intro x hvx hxr; subst hxr; rw [Sym2.mem_iff] at hvx
          rcases hvx with h | h
          · exact hST_u.2 (by have : v = u := congrArg Subtype.val h; rwa [this] at hvT)
          · exact hST_w.2 (by have : v = w := congrArg Subtype.val h; rwa [this] at hvT)
        have hlift_avoid : ∀ {a b : Sym2 V₂}, Relation.ReflTransGen (CornerAdj face₂ v₂) a b →
            Relation.ReflTransGen (fun x y => x ≠ r₂ ∧ y ≠ r₂ ∧ CornerAdj face₂ v₂ x y) a b := by
          intro a b hs
          induction hs with
          | refl => exact .refl
          | @tail x y _ hxy ih =>
            rcases hxy with ⟨i, hne, hvx, hvy, hi, hy⟩
            exact Relation.ReflTransGen.tail ih ⟨hnot_r₂ x hvx, hnot_r₂ y hvy, ⟨i, hne, hvx, hvy, hi, hy⟩⟩
        exact hlift_rt₂ v₂ (hlift_avoid hstep)
  · -- Case 1: r ∉ G.edgeSet. Delete i₁, j₁, i₂, j₂; add A₁₂ and B₁₂.
    obtain ⟨B₁₂, hB₁₂_cyc, hB₁₂_edges⟩ :=
      hglue (face₁ j₁).1 (face₁ j₁).2 (face₂ j₂).1 (face₂ j₂).2
        (hcyc₁ j₁) (hcyc₂ j₂) hj₁_r hj₂_r
    let I := {i : Fin k₁ // i ≠ i₁ ∧ i ≠ j₁} ⊕ {j : Fin k₂ // j ≠ i₂ ∧ j ≠ j₂} ⊕ Bool
    let k := Fintype.card I
    let eIdx : Fin k ≃ I := (Fintype.equivFin I).symm
    let face₁_map : ∀ i : {i : Fin k₁ // i ≠ i₁ ∧ i ≠ j₁},
        {q : G.Walk (face₁ i.1).1.1 (face₁ i.1).1.1 //
          q.IsCycle ∧ q.edges = (face₁ i.1).2.edges.map (Sym2.map Subtype.val)} := fun i =>
      let h := map_cycle_avoiding G₁ (fun a b hab => (hG₁_adj a b).mp hab)
        (face₁ i.1).2 (hcyc₁ i.1) (hno_r₁ i.1 i.2.1 i.2.2)
      ⟨Classical.choose h, Classical.choose_spec h⟩
    let face₂_map : ∀ j : {j : Fin k₂ // j ≠ i₂ ∧ j ≠ j₂},
        {q : G.Walk (face₂ j.1).1.1 (face₂ j.1).1.1 //
          q.IsCycle ∧ q.edges = (face₂ j.1).2.edges.map (Sym2.map Subtype.val)} := fun j =>
      let h := map_cycle_avoiding G₂ (fun a b hab => (hG₂_adj a b).mp hab)
        (face₂ j.1).2 (hcyc₂ j.1) (hno_r₂ j.1 j.2.1 j.2.2)
      ⟨Classical.choose h, Classical.choose_spec h⟩
    let faceI : I → Σ v : V, G.Walk v v
      | Sum.inl i => ⟨(face₁ i.1).1.1, (face₁_map i).1⟩
      | Sum.inr (Sum.inl j) => ⟨(face₂ j.1).1.1, (face₂_map j).1⟩
      | Sum.inr (Sum.inr false) => ⟨u, A₁₂⟩
      | Sum.inr (Sum.inr true) => ⟨u, B₁₂⟩
    let face : Fin k → Σ v : V, G.Walk v v := fun idx => faceI (eIdx idx)
    have hmem_faceI₁ : ∀ (i : {i : Fin k₁ // i ≠ i₁ ∧ i ≠ j₁}) (e : Sym2 V),
        e ∈ (faceI (Sum.inl i)).2.edges ↔ ∃ e₁ ∈ (face₁ i.1).2.edges, Sym2.map Subtype.val e₁ = e := by
      intro i e
      change e ∈ (face₁_map i).1.edges ↔ _
      rw [(face₁_map i).2.2, List.mem_map]
    have hmem_faceI₂ : ∀ (j : {j : Fin k₂ // j ≠ i₂ ∧ j ≠ j₂}) (e : Sym2 V),
        e ∈ (faceI (Sum.inr (Sum.inl j))).2.edges ↔ ∃ e₂ ∈ (face₂ j.1).2.edges, Sym2.map Subtype.val e₂ = e := by
      intro j e
      change e ∈ (face₂_map j).1.edges ↔ _
      rw [(face₂_map j).2.2, List.mem_map]
    let idx₁ : Fin k₁ → Fin k := fun i =>
      eIdx.symm (if h1 : i = i₁ then Sum.inr (Sum.inr false)
        else if h2 : i = j₁ then Sum.inr (Sum.inr true) else Sum.inl ⟨i, h1, h2⟩)
    let idx₂ : Fin k₂ → Fin k := fun j =>
      eIdx.symm (if h1 : j = i₂ then Sum.inr (Sum.inr false)
        else if h2 : j = j₂ then Sum.inr (Sum.inr true) else Sum.inr (Sum.inl ⟨j, h1, h2⟩))
    have hlift_mem₁ : ∀ (i : Fin k₁) (e₁ : Sym2 V₁),
        e₁ ≠ r₁ → e₁ ∈ (face₁ i).2.edges → Sym2.map Subtype.val e₁ ∈ (face (idx₁ i)).2.edges := by
      intro i e₁ hne he₁
      dsimp only [face, idx₁]
      rw [eIdx.apply_symm_apply]
      by_cases h1 : i = i₁
      · rw [dif_pos h1]
        exact (hA₁₂_edges _).mpr ⟨hval_ne_r₁ e₁ hne, Or.inl ⟨e₁, h1 ▸ he₁, rfl⟩⟩
      · rw [dif_neg h1]
        by_cases h2 : i = j₁
        · rw [dif_pos h2]
          exact (hB₁₂_edges _).mpr ⟨hval_ne_r₁ e₁ hne, Or.inl ⟨e₁, h2 ▸ he₁, rfl⟩⟩
        · rw [dif_neg h2]
          exact (hmem_faceI₁ ⟨i, h1, h2⟩ _).mpr ⟨e₁, he₁, rfl⟩
    have hlift_mem₂ : ∀ (j : Fin k₂) (e₂ : Sym2 V₂),
        e₂ ≠ r₂ → e₂ ∈ (face₂ j).2.edges → Sym2.map Subtype.val e₂ ∈ (face (idx₂ j)).2.edges := by
      intro j e₂ hne he₂
      dsimp only [face, idx₂]
      rw [eIdx.apply_symm_apply]
      by_cases h1 : j = i₂
      · rw [dif_pos h1]
        exact (hA₁₂_edges _).mpr ⟨hval_ne_r₂ e₂ hne, Or.inr ⟨e₂, h1 ▸ he₂, rfl⟩⟩
      · rw [dif_neg h1]
        by_cases h2 : j = j₂
        · rw [dif_pos h2]
          exact (hB₁₂_edges _).mpr ⟨hval_ne_r₂ e₂ hne, Or.inr ⟨e₂, h2 ▸ he₂, rfl⟩⟩
        · rw [dif_neg h2]
          exact (hmem_faceI₂ ⟨j, h1, h2⟩ _).mpr ⟨e₂, he₂, rfl⟩
    have hlift_corner₁ : ∀ (v₁ : V₁) {e₁ f₁ : Sym2 V₁},
        e₁ ≠ r₁ → f₁ ≠ r₁ → CornerAdj face₁ v₁ e₁ f₁ →
        CornerAdj face v₁.1 (Sym2.map Subtype.val e₁) (Sym2.map Subtype.val f₁) := by
      intro v₁ e₁ f₁ he₁ hf₁ ⟨i, hne, hve, hvf, hei, hfi⟩
      exact ⟨idx₁ i, fun h => hne (sym2_map_val_injective h),
        (hmem_map_val v₁ e₁).mpr hve, (hmem_map_val v₁ f₁).mpr hvf,
        hlift_mem₁ i e₁ he₁ hei, hlift_mem₁ i f₁ hf₁ hfi⟩
    have hlift_corner₂ : ∀ (v₂ : V₂) {e₂ f₂ : Sym2 V₂},
        e₂ ≠ r₂ → f₂ ≠ r₂ → CornerAdj face₂ v₂ e₂ f₂ →
        CornerAdj face v₂.1 (Sym2.map Subtype.val e₂) (Sym2.map Subtype.val f₂) := by
      intro v₂ e₂ f₂ he₂ hf₂ ⟨j, hne, hve, hvf, hej, hfj⟩
      exact ⟨idx₂ j, fun h => hne (sym2_map_val_injective h),
        (hmem_map_val v₂ e₂).mpr hve, (hmem_map_val v₂ f₂).mpr hvf,
        hlift_mem₂ j e₂ he₂ hej, hlift_mem₂ j f₂ hf₂ hfj⟩
    have hlift_rt₁ : ∀ (v₁ : V₁) {e₁ f₁ : Sym2 V₁},
        Relation.ReflTransGen (fun x y => x ≠ r₁ ∧ y ≠ r₁ ∧ CornerAdj face₁ v₁ x y) e₁ f₁ →
        Relation.ReflTransGen (CornerAdj face v₁.1) (Sym2.map Subtype.val e₁) (Sym2.map Subtype.val f₁) := by
      intro v₁ e₁ f₁ h
      induction h with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail (hlift_corner₁ v₁ hab.1 hab.2.1 hab.2.2)
    have hlift_rt₂ : ∀ (v₂ : V₂) {e₂ f₂ : Sym2 V₂},
        Relation.ReflTransGen (fun x y => x ≠ r₂ ∧ y ≠ r₂ ∧ CornerAdj face₂ v₂ x y) e₂ f₂ →
        Relation.ReflTransGen (CornerAdj face v₂.1) (Sym2.map Subtype.val e₂) (Sym2.map Subtype.val f₂) := by
      intro v₂ e₂ f₂ h
      induction h with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail (hlift_corner₂ v₂ hab.1 hab.2.1 hab.2.2)
    have hconn_u : ∀ e ∈ G.edgeSet, u ∈ e →
        Relation.ReflTransGen (CornerAdj face u) e (Sym2.map Subtype.val au₁) := by
      intro e he hue
      have her : e ≠ r := fun h => huw_edge (by rw [h] at he; exact he)
      have hau₁_to_au₂ : CornerAdj face u (Sym2.map Subtype.val au₁) (Sym2.map Subtype.val au₂) := by
        refine ⟨eIdx.symm (Sum.inr (Sum.inr false)),
          hdisj_edges au₁ hau₁_G au₂ hau₂_G hau₁_ne hau₂_ne,
          (hmem_map_val u₁ au₁).mpr hau₁_u, (hmem_map_val u₂ au₂).mpr hau₂_u, ?_, ?_⟩
        · dsimp only [face]; rw [eIdx.apply_symm_apply]
          exact (hA₁₂_edges _).mpr ⟨hval_ne_r₁ au₁ hau₁_ne, Or.inl ⟨au₁, hau₁_e, rfl⟩⟩
        · dsimp only [face]; rw [eIdx.apply_symm_apply]
          exact (hA₁₂_edges _).mpr ⟨hval_ne_r₂ au₂ hau₂_ne, Or.inr ⟨au₂, hau₂_e, rfl⟩⟩
      rcases hsplit_edge e he her with ⟨e₁, he₁, hne₁, rfl⟩ | ⟨e₂, he₂, hne₂, rfl⟩
      · exact hlift_rt₁ u₁ (link_del_connected hcyc₁ hcov₁ hlink₁ u₁ r₁ hr₁_mem
          (Sym2.mem_mk_left u₁ w₁) i₁ j₁ hij₁ hi₁_r hj₁_r au₁ bu₁ hau₁_ne hau₁_u hau₁_e
          hbu₁_ne hbu₁_u hbu₁_e e₁ he₁ ((hmem_map_val u₁ e₁).mp hue) hne₁)
      · have h2 := hlift_rt₂ u₂ (link_del_connected hcyc₂ hcov₂ hlink₂ u₂ r₂ hr₂_mem
          (Sym2.mem_mk_left u₂ w₂) i₂ j₂ hij₂ hi₂_r hj₂_r au₂ bu₂ hau₂_ne hau₂_u hau₂_e
          hbu₂_ne hbu₂_u hbu₂_e e₂ he₂ ((hmem_map_val u₂ e₂).mp hue) hne₂)
        exact h2.tail (cornerAdj_symm hau₁_to_au₂)
    have hconn_w : ∀ e ∈ G.edgeSet, w ∈ e →
        Relation.ReflTransGen (CornerAdj face w) e (Sym2.map Subtype.val aw₁) := by
      intro e he hwe
      have her : e ≠ r := fun h => huw_edge (by rw [h] at he; exact he)
      have haw₁_to_aw₂ : CornerAdj face w (Sym2.map Subtype.val aw₁) (Sym2.map Subtype.val aw₂) := by
        refine ⟨eIdx.symm (Sum.inr (Sum.inr false)),
          hdisj_edges aw₁ haw₁_G aw₂ haw₂_G haw₁_ne haw₂_ne,
          (hmem_map_val w₁ aw₁).mpr haw₁_w, (hmem_map_val w₂ aw₂).mpr haw₂_w, ?_, ?_⟩
        · dsimp only [face]; rw [eIdx.apply_symm_apply]
          exact (hA₁₂_edges _).mpr ⟨hval_ne_r₁ aw₁ haw₁_ne, Or.inl ⟨aw₁, haw₁_e, rfl⟩⟩
        · dsimp only [face]; rw [eIdx.apply_symm_apply]
          exact (hA₁₂_edges _).mpr ⟨hval_ne_r₂ aw₂ haw₂_ne, Or.inr ⟨aw₂, haw₂_e, rfl⟩⟩
      rcases hsplit_edge e he her with ⟨e₁, he₁, hne₁, rfl⟩ | ⟨e₂, he₂, hne₂, rfl⟩
      · exact hlift_rt₁ w₁ (link_del_connected hcyc₁ hcov₁ hlink₁ w₁ r₁ hr₁_mem
          (Sym2.mem_mk_right u₁ w₁) i₁ j₁ hij₁ hi₁_r hj₁_r aw₁ bw₁ haw₁_ne haw₁_w haw₁_e
          hbw₁_ne hbw₁_w hbw₁_e e₁ he₁ ((hmem_map_val w₁ e₁).mp hwe) hne₁)
      · have h2 := hlift_rt₂ w₂ (link_del_connected hcyc₂ hcov₂ hlink₂ w₂ r₂ hr₂_mem
          (Sym2.mem_mk_right u₂ w₂) i₂ j₂ hij₂ hi₂_r hj₂_r aw₂ bw₂ haw₂_ne haw₂_w haw₂_e
          hbw₂_ne hbw₂_w hbw₂_e e₂ he₂ ((hmem_map_val w₂ e₂).mp hwe) hne₂)
        exact h2.tail (cornerAdj_symm haw₁_to_aw₂)
    refine ⟨k, face, ?_, ?_, ?_⟩
    · intro idx
      change (faceI (eIdx idx)).2.IsCycle
      rcases eIdx idx with i | j | b
      · exact (face₁_map i).2.1
      · exact (face₂_map j).2.1
      · cases b <;> [exact hA₁₂_cyc; exact hB₁₂_cyc]
    · intro e he
      have her : e ≠ r := fun h => huw_edge (by rw [h] at he; exact he)
      rcases hsplit_edge e he her with ⟨e₁, he₁, hne₁, rfl⟩ | ⟨e₂, he₂, hne₂, rfl⟩
      · have hbij : {idx : Fin k | Sym2.map Subtype.val e₁ ∈ (face idx).2.edges} =
            idx₁ '' {i : Fin k₁ | e₁ ∈ (face₁ i).2.edges} := by
          ext idx
          simp only [Set.mem_ofPred_eq, Set.mem_image, face]
          constructor
          · intro hmem
            rcases h : eIdx idx with i | j | b
            · rw [h] at hmem
              obtain ⟨e₁', he₁', heq⟩ := (hmem_faceI₁ i _).mp hmem
              have : e₁' = e₁ := sym2_map_val_injective heq
              subst this
              exact ⟨i.1, he₁', by simp [idx₁, i.2.1, i.2.2, h, eIdx.symm_apply_eq]⟩
            · rw [h] at hmem
              obtain ⟨e₂', he₂', heq⟩ := (hmem_faceI₂ j _).mp hmem
              have hne₂' : e₂' ≠ r₂ := fun hr2 => hval_ne_r₁ e₁ hne₁ (heq.symm.trans (hr2 ▸ hval_r₂))
              exact absurd heq.symm (hdisj_edges e₁ he₁ e₂' (Walk.edges_subset_edgeSet _ he₂') hne₁ hne₂')
            · rw [h] at hmem
              cases b
              · rcases ((hA₁₂_edges _).mp hmem).2 with ⟨e₁', he₁', heq⟩ | ⟨e₂', he₂', heq⟩
                · have : e₁' = e₁ := sym2_map_val_injective heq
                  subst this
                  exact ⟨i₁, he₁', by dsimp only [idx₁]; rw [dif_pos rfl, eIdx.symm_apply_eq]; exact h.symm⟩
                · have hne₂' : e₂' ≠ r₂ := fun hr2 => hval_ne_r₁ e₁ hne₁ (heq.symm.trans (hr2 ▸ hval_r₂))
                  exact absurd heq.symm (hdisj_edges e₁ he₁ e₂' (Walk.edges_subset_edgeSet _ he₂') hne₁ hne₂')
              · rcases ((hB₁₂_edges _).mp hmem).2 with ⟨e₁', he₁', heq⟩ | ⟨e₂', he₂', heq⟩
                · have : e₁' = e₁ := sym2_map_val_injective heq
                  subst this
                  exact ⟨j₁, he₁', by simp [idx₁, hij₁.symm, h, eIdx.symm_apply_eq]⟩
                · have hne₂' : e₂' ≠ r₂ := fun hr2 => hval_ne_r₁ e₁ hne₁ (heq.symm.trans (hr2 ▸ hval_r₂))
                  exact absurd heq.symm (hdisj_edges e₁ he₁ e₂' (Walk.edges_subset_edgeSet _ he₂') hne₁ hne₂')
          · rintro ⟨i, hi, rfl⟩
            exact hlift_mem₁ i e₁ hne₁ hi
        have hidx₁_inj : Function.Injective idx₁ := by
          intro a b h
          have h' := eIdx.symm.injective h
          by_cases ha1 : a = i₁ <;> by_cases hb1 : b = i₁
          · exact ha1.trans hb1.symm
          · by_cases hb2 : b = j₁
            · simp only [dif_pos ha1, dif_neg hb1, dif_pos hb2] at h'; cases h'
            · simp only [dif_pos ha1, dif_neg hb1, dif_neg hb2] at h'; cases h'
          · by_cases ha2 : a = j₁
            · simp only [dif_neg ha1, dif_pos ha2, dif_pos hb1] at h'; cases h'
            · simp only [dif_neg ha1, dif_neg ha2, dif_pos hb1] at h'; cases h'
          · by_cases ha2 : a = j₁ <;> by_cases hb2 : b = j₁
            · exact ha2.trans hb2.symm
            · simp only [dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2] at h'; cases h'
            · simp only [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2] at h'; cases h'
            · simp only [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2] at h'
              exact congrArg Subtype.val (Sum.inl.inj h')
        rw [hbij, Set.ncard_image_of_injective _ hidx₁_inj, hcov₁ e₁ he₁]
      · have hbij : {idx : Fin k | Sym2.map Subtype.val e₂ ∈ (face idx).2.edges} =
            idx₂ '' {j : Fin k₂ | e₂ ∈ (face₂ j).2.edges} := by
          ext idx
          simp only [Set.mem_ofPred_eq, Set.mem_image, face]
          constructor
          · intro hmem
            rcases h : eIdx idx with i | j | b
            · rw [h] at hmem
              obtain ⟨e₁', he₁', heq⟩ := (hmem_faceI₁ i _).mp hmem
              have hne₁' : e₁' ≠ r₁ := fun hr1 => hval_ne_r₂ e₂ hne₂ (heq.symm.trans (hr1 ▸ hval_r₁))
              exact absurd heq (hdisj_edges e₁' (Walk.edges_subset_edgeSet _ he₁') e₂ he₂ hne₁' hne₂)
            · rw [h] at hmem
              obtain ⟨e₂', he₂', heq⟩ := (hmem_faceI₂ j _).mp hmem
              have : e₂' = e₂ := sym2_map_val_injective heq
              subst this
              exact ⟨j.1, he₂', by simp [idx₂, j.2.1, j.2.2, h, eIdx.symm_apply_eq]⟩
            · rw [h] at hmem
              cases b
              · rcases ((hA₁₂_edges _).mp hmem).2 with ⟨e₁', he₁', heq⟩ | ⟨e₂', he₂', heq⟩
                · have hne₁' : e₁' ≠ r₁ := fun hr1 => hval_ne_r₂ e₂ hne₂ (heq.symm.trans (hr1 ▸ hval_r₁))
                  exact absurd heq (hdisj_edges e₁' (Walk.edges_subset_edgeSet _ he₁') e₂ he₂ hne₁' hne₂)
                · have : e₂' = e₂ := sym2_map_val_injective heq
                  subst this
                  exact ⟨i₂, he₂', by dsimp only [idx₂]; rw [dif_pos rfl, eIdx.symm_apply_eq]; exact h.symm⟩
              · rcases ((hB₁₂_edges _).mp hmem).2 with ⟨e₁', he₁', heq⟩ | ⟨e₂', he₂', heq⟩
                · have hne₁' : e₁' ≠ r₁ := fun hr1 => hval_ne_r₂ e₂ hne₂ (heq.symm.trans (hr1 ▸ hval_r₁))
                  exact absurd heq (hdisj_edges e₁' (Walk.edges_subset_edgeSet _ he₁') e₂ he₂ hne₁' hne₂)
                · have : e₂' = e₂ := sym2_map_val_injective heq
                  subst this
                  exact ⟨j₂, he₂', by simp [idx₂, hij₂.symm, h, eIdx.symm_apply_eq]⟩
          · rintro ⟨j, hj, rfl⟩
            exact hlift_mem₂ j e₂ hne₂ hj
        have hidx₂_inj : Function.Injective idx₂ := by
          intro a b h
          have h' := eIdx.symm.injective h
          by_cases ha1 : a = i₂ <;> by_cases hb1 : b = i₂
          · exact ha1.trans hb1.symm
          · by_cases hb2 : b = j₂
            · simp only [dif_pos ha1, dif_neg hb1, dif_pos hb2] at h'; cases h'
            · simp only [dif_pos ha1, dif_neg hb1, dif_neg hb2] at h'; cases h'
          · by_cases ha2 : a = j₂
            · simp only [dif_neg ha1, dif_pos ha2, dif_pos hb1] at h'; cases h'
            · simp only [dif_neg ha1, dif_neg ha2, dif_pos hb1] at h'; cases h'
          · by_cases ha2 : a = j₂ <;> by_cases hb2 : b = j₂
            · exact ha2.trans hb2.symm
            · simp only [dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2] at h'; cases h'
            · simp only [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2] at h'; cases h'
            · simp only [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2] at h'
              exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h'))
        rw [hbij, Set.ncard_image_of_injective _ hidx₂_inj, hcov₂ e₂ he₂]
    · intro v e he f hf hve hvf
      rcases hcover v with rfl | rfl | hvS | hvT
      · exact (hconn_u e he hve).trans (reflTransGen_cornerAdj_symm (hconn_u f hf hvf))
      · exact (hconn_w e he hve).trans (reflTransGen_cornerAdj_symm (hconn_w f hf hvf))
      · have he_ne_r : e ≠ r := fun h => huw_edge (by rw [h] at he; exact he)
        have hf_ne_r : f ≠ r := fun h => huw_edge (by rw [h] at hf; exact hf)
        obtain ⟨e₁, he₁, _, rfl⟩ := (hsplit_edge e he he_ne_r).resolve_right (fun ⟨e₂, he₂, _, heq⟩ =>
          hno_S_in_G₂ e₂ he₂ v hvS (heq ▸ hve))
        obtain ⟨f₁, hf₁, _, rfl⟩ := (hsplit_edge f hf hf_ne_r).resolve_right (fun ⟨f₂, hf₂, _, hfq⟩ =>
          hno_S_in_G₂ f₂ hf₂ v hvS (hfq ▸ hvf))
        let v₁ : V₁ := ⟨v, Or.inl hvS⟩
        have hstep := hlink₁ v₁ e₁ he₁ f₁ hf₁ ((hmem_map_val v₁ e₁).mp hve) ((hmem_map_val v₁ f₁).mp hvf)
        have hnot_r₁ : ∀ x : Sym2 V₁, v₁ ∈ x → x ≠ r₁ := by
          intro x hvx hxr; subst hxr; rw [Sym2.mem_iff] at hvx
          rcases hvx with h | h
          · exact hST_u.1 (by have : v = u := congrArg Subtype.val h; rwa [this] at hvS)
          · exact hST_w.1 (by have : v = w := congrArg Subtype.val h; rwa [this] at hvS)
        have hlift_avoid : ∀ {a b : Sym2 V₁}, Relation.ReflTransGen (CornerAdj face₁ v₁) a b →
            Relation.ReflTransGen (fun x y => x ≠ r₁ ∧ y ≠ r₁ ∧ CornerAdj face₁ v₁ x y) a b := by
          intro a b hs
          induction hs with
          | refl => exact .refl
          | @tail x y _ hxy ih =>
            rcases hxy with ⟨i, hne, hvx, hvy, hi, hy⟩
            exact Relation.ReflTransGen.tail ih ⟨hnot_r₁ x hvx, hnot_r₁ y hvy, ⟨i, hne, hvx, hvy, hi, hy⟩⟩
        exact hlift_rt₁ v₁ (hlift_avoid hstep)
      · have he_ne_r : e ≠ r := fun h => huw_edge (by rw [h] at he; exact he)
        have hf_ne_r : f ≠ r := fun h => huw_edge (by rw [h] at hf; exact hf)
        obtain ⟨e₂, he₂, _, rfl⟩ := (hsplit_edge e he he_ne_r).resolve_left (fun ⟨e₁, he₁, _, heq⟩ =>
          hno_T_in_G₁ e₁ he₁ v hvT (heq ▸ hve))
        obtain ⟨f₂, hf₂, _, rfl⟩ := (hsplit_edge f hf hf_ne_r).resolve_left (fun ⟨f₁, hf₁, _, hfq⟩ =>
          hno_T_in_G₁ f₁ hf₁ v hvT (hfq ▸ hvf))
        let v₂ : V₂ := ⟨v, Or.inl hvT⟩
        have hstep := hlink₂ v₂ e₂ he₂ f₂ hf₂ ((hmem_map_val v₂ e₂).mp hve) ((hmem_map_val v₂ f₂).mp hvf)
        have hnot_r₂ : ∀ x : Sym2 V₂, v₂ ∈ x → x ≠ r₂ := by
          intro x hvx hxr; subst hxr; rw [Sym2.mem_iff] at hvx
          rcases hvx with h | h
          · exact hST_u.2 (by have : v = u := congrArg Subtype.val h; rwa [this] at hvT)
          · exact hST_w.2 (by have : v = w := congrArg Subtype.val h; rwa [this] at hvT)
        have hlift_avoid : ∀ {a b : Sym2 V₂}, Relation.ReflTransGen (CornerAdj face₂ v₂) a b →
            Relation.ReflTransGen (fun x y => x ≠ r₂ ∧ y ≠ r₂ ∧ CornerAdj face₂ v₂ x y) a b := by
          intro a b hs
          induction hs with
          | refl => exact .refl
          | @tail x y _ hxy ih =>
            rcases hxy with ⟨i, hne, hvx, hvy, hi, hy⟩
            exact Relation.ReflTransGen.tail ih ⟨hnot_r₂ x hvx, hnot_r₂ y hvy, ⟨i, hne, hvx, hvy, hi, hy⟩⟩
        exact hlift_rt₂ v₂ (hlift_avoid hstep)


private lemma glue_twoCut_from_sides
    {V : Type} [Fintype V] {G : SimpleGraph V}
    {u w : V} (huw : u ≠ w)
    (P : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop)
    (hce₁ : HasCircularEmbedding (twoCutGraph G u w P))
    (hce₂ : HasCircularEmbedding (twoCutGraph G u w (fun c => ¬ P c))) :
    HasCircularEmbedding G := by
  classical
  let S : Set V :=
    {x | ∃ h : x ∈ ({u, w} : Set V)ᶜ, P ((G.induce ({u, w} : Set V)ᶜ).connectedComponentMk ⟨x, h⟩)}
  let T : Set V :=
    {x | ∃ h : x ∈ ({u, w} : Set V)ᶜ, ¬ P ((G.induce ({u, w} : Set V)ᶜ).connectedComponentMk ⟨x, h⟩)}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hp₁⟩ ⟨_, hp₂⟩
    exact hp₂ hp₁
  have hST_u : u ∉ S ∧ u ∉ T :=
    ⟨fun ⟨h, _⟩ => h (Or.inl rfl), fun ⟨h, _⟩ => h (Or.inl rfl)⟩
  have hST_w : w ∉ S ∧ w ∉ T :=
    ⟨fun ⟨h, _⟩ => h (Or.inr rfl), fun ⟨h, _⟩ => h (Or.inr rfl)⟩
  have hcover : ∀ x : V, x = u ∨ x = w ∨ x ∈ S ∨ x ∈ T := by
    intro x
    by_cases hx : x ∈ ({u, w} : Set V)ᶜ
    · by_cases hp : P ((G.induce ({u, w} : Set V)ᶜ).connectedComponentMk ⟨x, hx⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hp⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hx, hp⟩))
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hx
      exact hx.elim Or.inl (fun h => Or.inr (Or.inl h))
  have hno_cross : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y := by
    rintro x ⟨hx, hpx⟩ y ⟨hy, hpy⟩ hxy
    apply hpy
    have hreach : (G.induce ({u, w} : Set V)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
      SimpleGraph.Adj.reachable hxy
    rwa [← SimpleGraph.ConnectedComponent.sound hreach]
  let e₁ : {x : V // x ∈ S ∨ x = u ∨ x = w} ≃ twoCutSide G u w P :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, hx.elim (fun h => Or.inr (Or.inr h))
        (fun h => h.elim Or.inl (fun h' => Or.inr (Or.inl h')))⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, hx.elim (fun h => Or.inr (Or.inl h))
        (fun h => h.elim (fun h' => Or.inr (Or.inr h')) Or.inl)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let e₂ : {x : V // x ∈ T ∨ x = u ∨ x = w} ≃ twoCutSide G u w (fun c => ¬ P c) :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, hx.elim (fun h => Or.inr (Or.inr h))
        (fun h => h.elim Or.inl (fun h' => Or.inr (Or.inl h')))⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, hx.elim (fun h => Or.inr (Or.inl h))
        (fun h => h.elim (fun h' => Or.inr (Or.inr h')) Or.inl)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let G₁ : SimpleGraph {x : V // x ∈ S ∨ x = u ∨ x = w} := (twoCutGraph G u w P).comap e₁
  let G₂ : SimpleGraph {x : V // x ∈ T ∨ x = u ∨ x = w} :=
    (twoCutGraph G u w (fun c => ¬ P c)).comap e₂
  have hadj_iff : ∀ (x y : V),
      (x ≠ y ∧ (G.Adj x y ∨ s(x, y) = s(u, w))) ↔ (G.Adj x y ∨ s(x, y) = s(u, w)) := by
    intro x y
    constructor
    · exact And.right
    · intro h
      refine ⟨?_, h⟩
      intro hxy
      subst hxy
      rcases h with hadj | hpair
      · exact G.irrefl hadj
      · rw [Sym2.eq_iff] at hpair
        exact huw (hpair.elim (fun ⟨h1, h2⟩ => h1.symm.trans h2)
          (fun ⟨h1, h2⟩ => h2.symm.trans h1))
  have hG₁_adj : ∀ x y, G₁.Adj x y ↔ G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(u, w) := by
    intro x y
    change (e₁ x ≠ e₁ y ∧ (G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(u, w))) ↔ _
    rw [show (e₁ x ≠ e₁ y) ↔ (x.1 ≠ y.1) from
      ⟨fun h hxy => h (Subtype.ext hxy), fun h heq => h (show (e₁ x).1 = (e₁ y).1 from congrArg (fun t => t.1) heq)⟩]
    exact hadj_iff x.1 y.1
  have hG₂_adj : ∀ x y, G₂.Adj x y ↔ G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(u, w) := by
    intro x y
    change (e₂ x ≠ e₂ y ∧ (G.Adj x.1 y.1 ∨ s(x.1, y.1) = s(u, w))) ↔ _
    rw [show (e₂ x ≠ e₂ y) ↔ (x.1 ≠ y.1) from
      ⟨fun h hxy => h (Subtype.ext hxy), fun h heq => h (show (e₂ x).1 = (e₂ y).1 from congrArg (fun t => t.1) heq)⟩]
    exact hadj_iff x.1 y.1
  let iso₁ : twoCutGraph G u w P ≃g G₁ := (SimpleGraph.Iso.comap e₁ (twoCutGraph G u w P)).symm
  let iso₂ : twoCutGraph G u w (fun c => ¬ P c) ≃g G₂ :=
    (SimpleGraph.Iso.comap e₂ (twoCutGraph G u w (fun c => ¬ P c))).symm
  refine circularEmbedding_glue_twoCut huw hdisj hST_u hST_w hcover hno_cross
    G₁ hG₁_adj G₂ hG₂_adj ?_ (hasCircularEmbedding_map iso₁ hce₁) (hasCircularEmbedding_map iso₂ hce₂)
  intro x₁ p₁ x₂ p₂ hp₁ hp₂ he₁ he₂
  let c₁ : Σ a : twoCutSide G u w P, (twoCutGraph G u w P).Walk a a :=
    ⟨e₁ x₁, p₁.map iso₁.symm.toHom⟩
  let c₂ : Σ a : twoCutSide G u w (fun c => ¬ P c),
      (twoCutGraph G u w (fun c => ¬ P c)).Walk a a :=
    ⟨e₂ x₂, p₂.map iso₂.symm.toHom⟩
  have hc₁ : c₁.2.IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective iso₁.symm.injective).mpr hp₁
  have hc₂ : c₂.2.IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective iso₂.symm.injective).mpr hp₂
  have hc₁_e : s(⟨u, mem_twoCutSide_u G u w P⟩, ⟨w, mem_twoCutSide_w G u w P⟩) ∈ c₁.2.edges := by
    change _ ∈ (p₁.map iso₁.symm.toHom).edges
    rw [SimpleGraph.Walk.edges_map, List.mem_map]
    exact ⟨_, he₁, rfl⟩
  have hc₂_e : s(⟨u, mem_twoCutSide_u G u w (fun c => ¬ P c)⟩,
                 ⟨w, mem_twoCutSide_w G u w (fun c => ¬ P c)⟩) ∈ c₂.2.edges := by
    change _ ∈ (p₂.map iso₂.symm.toHom).edges
    rw [SimpleGraph.Walk.edges_map, List.mem_map]
    exact ⟨_, he₂, rfl⟩
  obtain ⟨q, hq_cyc, hq_edges⟩ := cycle_glue_edge G huw P c₁ hc₁ hc₁_e c₂ hc₂ hc₂_e
  refine ⟨q, hq_cyc, fun e => ?_⟩
  rw [hq_edges e]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, h.elim ?_ ?_⟩
    · rintro ⟨a, ha, rfl⟩
      rw [show c₁.2.edges = p₁.edges.map (Sym2.map iso₁.symm) from SimpleGraph.Walk.edges_map _ _,
          List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      left; exact ⟨b, hb, by simp [Sym2.map_map]; rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rw [show c₂.2.edges = p₂.edges.map (Sym2.map iso₂.symm) from SimpleGraph.Walk.edges_map _ _,
          List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      right; exact ⟨b, hb, by simp [Sym2.map_map]; rfl⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, h.elim ?_ ?_⟩
    · rintro ⟨b, hb, rfl⟩
      left
      refine ⟨Sym2.map iso₁.symm b, ?_, by simp [Sym2.map_map]; rfl⟩
      rw [show c₁.2.edges = p₁.edges.map (Sym2.map iso₁.symm) from SimpleGraph.Walk.edges_map _ _,
          List.mem_map]
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      right
      refine ⟨Sym2.map iso₂.symm b, ?_, by simp [Sym2.map_map]; rfl⟩
      rw [show c₂.2.edges = p₂.edges.map (Sym2.map iso₂.symm) from SimpleGraph.Walk.edges_map _ _,
          List.mem_map]
      exact ⟨b, hb, rfl⟩

private lemma three_le_ncard_neighborSet_of_threeConn
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (h5 : 5 ≤ Fintype.card V)
    (h3c : ∀ u v : V, (G.induce ({u, v} : Set V)ᶜ).Connected)
    (v : V) : 3 ≤ (G.neighborSet v).ncard := by
  classical
  by_contra hlt
  have hle2 : (G.neighborSet v).ncard ≤ 2 := by omega
  let N : Finset V := (Set.toFinite (G.neighborSet v)).toFinset
  have hN_card : N.card ≤ 2 := by
    rwa [← Set.ncard_coe_finset, show (N : Set V) = G.neighborSet v by ext x; simp [N]]
  have hcover : ∃ u w : V, u ≠ v ∧ w ≠ v ∧ ∀ x ∈ G.neighborSet v, x = u ∨ x = w := by
    have hrest : (Finset.univ.erase v).Nonempty := by
      have : 1 < Fintype.card V := by omega
      have hcard : (Finset.univ.erase v).card = Fintype.card V - 1 := by
        simp [Finset.card_erase_of_mem]
      exact Finset.card_pos.mp (by omega)
    by_cases h0 : N.card = 0
    · obtain ⟨u, hu⟩ := hrest
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      exact ⟨u, u, huv, huv, fun x hx =>
        absurd (Finset.card_eq_zero.mp h0 ▸ (Set.Finite.mem_toFinset _).mpr hx) (Finset.notMem_empty x)⟩
    · by_cases h1 : N.card = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have huv : u ≠ v := by
          have : u ∈ G.neighborSet v := (Set.Finite.mem_toFinset _).mp (hu ▸ Finset.mem_singleton_self u)
          exact (G.ne_of_adj this).symm
        refine ⟨u, u, huv, huv, fun x hx => Or.inl ?_⟩
        have : x ∈ ({u} : Finset V) := hu ▸ (Set.Finite.mem_toFinset _).mpr hx
        exact Finset.mem_singleton.mp this
      · have h2 : N.card = 2 := by omega
        obtain ⟨u, w, huw, hN⟩ := Finset.card_eq_two.mp h2
        have huv : u ≠ v := by
          have : u ∈ G.neighborSet v := (Set.Finite.mem_toFinset _).mp (hN ▸ Finset.mem_insert_self u {w})
          exact (G.ne_of_adj this).symm
        have hwv : w ≠ v := by
          have : w ∈ G.neighborSet v := (Set.Finite.mem_toFinset _).mp
            (hN ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
          exact (G.ne_of_adj this).symm
        refine ⟨u, w, huv, hwv, fun x hx => ?_⟩
        have : x ∈ ({u, w} : Finset V) := hN ▸ (Set.Finite.mem_toFinset _).mpr hx
        exact Finset.mem_insert.mp this |>.imp id Finset.mem_singleton.mp
  obtain ⟨u, w, huv, hwv, hsub⟩ := hcover
  have hv_mem : v ∈ ({u, w} : Set V)ᶜ := by
    simp [huv.symm, hwv.symm]
  have hz_ex : ∃ z : V, z ≠ v ∧ z ≠ u ∧ z ≠ w := by
    by_contra hno
    have hsub3 : (Finset.univ : Finset V) ⊆ {v, u, w} := by
      intro x _
      by_contra hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hno ⟨x, hx.1, hx.2.1, hx.2.2⟩
    have hc := Finset.card_le_card hsub3
    rw [Finset.card_univ] at hc
    have h3 : ({v, u, w} : Finset V).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨z, hzv, hzu, hzw⟩ := hz_ex
  have hz_mem : z ∈ ({u, w} : Set V)ᶜ := by simp [hzu, hzw]
  obtain ⟨p⟩ := (h3c u w) ⟨v, hv_mem⟩ ⟨z, hz_mem⟩
  cases p with
  | nil => exact hzv rfl
  | @cons _ y _ hadj _ =>
    rcases hsub y.1 hadj with hyu | hyw
    · exact y.2 (Or.inl hyu)
    · exact y.2 (Or.inr hyw)

private lemma hasCircularEmbedding_of_twoConnected_aux
    (h1 : ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      5 ≤ n → (∀ u v : Fin n, (H.induce {u, v}ᶜ).Connected) →
      (∀ v : Fin n, (H.neighborSet v).ncard = 3) → HasCircularEmbedding H)
    (h2 : ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      5 ≤ n → (∀ u v : Fin n, (H.induce {u, v}ᶜ).Connected) →
      (∃ v : Fin n, 4 ≤ (H.neighborSet v).ncard) → HasCircularEmbedding H) :
    ∀ (m : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = m → TwoConnected G → HasCircularEmbedding G := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ G hm h2c
    classical
    have hcard3 : 3 ≤ Fintype.card V := h2c.1
    by_cases hcard3_eq : Fintype.card V = 3
    · -- Any 2-connected graph on 3 vertices is a triangle (cycle).
      have hcyc : G.IsCycles := by
        intro v _
        have hN_le : (G.neighborSet v).ncard ≤ 2 := by
          let F : Finset V := (Set.toFinite (G.neighborSet v)).toFinset
          have hv_not : v ∉ F := fun h => G.irrefl ((Set.Finite.mem_toFinset _).mp h)
          have hle := Finset.card_le_univ (insert v F)
          rw [Finset.card_insert_of_notMem hv_not] at hle
          have hFc : F.card = (G.neighborSet v).ncard := by
            rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [F]
          omega
        have hN_ge : 2 ≤ (G.neighborSet v).ncard := by
          have hne : ∃ w : V, w ≠ v := by
            have := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
            by_contra hno
            push Not at hno
            have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b =>
              (hno a).trans (hno b).symm
            omega
          obtain ⟨w₀, hw₀⟩ := hne
          obtain ⟨p₀⟩ := h2c.2.1 v w₀
          cases p₀ with
          | nil => exact absurd rfl hw₀
          | @cons _ w₁ _ hw₁ _ =>
            have hvw₁ : v ≠ w₁ := G.ne_of_adj hw₁
            have hthird : ∃ u : V, u ≠ v ∧ u ≠ w₁ := by
              by_contra hno
              have hsub : (Finset.univ : Finset V) ⊆ {v, w₁} := by
                intro x _; by_contra hx
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
                exact hno ⟨x, hx.1, hx.2⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_univ] at hc
              have := Finset.card_le_two (a := v) (b := w₁)
              omega
            obtain ⟨u, huv, huw₁⟩ := hthird
            obtain ⟨p₁⟩ := (h2c.2.2 w₁) ⟨v, hvw₁⟩ ⟨u, huw₁⟩
            cases p₁ with
            | nil => exact absurd rfl huv.symm
            | @cons _ w₂ _ hw₂ _ =>
              have hne12 : w₁ ≠ w₂.1 := fun h => w₂.2 h.symm
              have hpair : ({w₁, w₂.1} : Set V) ⊆ G.neighborSet v := by
                intro x hx; rcases hx with rfl | rfl <;> assumption
              have := Set.ncard_le_ncard hpair (Set.toFinite _)
              rwa [Set.ncard_pair hne12] at this
        omega
      exact hasCircularEmbedding_of_isCycles G h2c hcyc
    · have hcard4 : 4 ≤ Fintype.card V := by omega
      by_cases h3c : ∀ u v : V, (G.induce ({u, v} : Set V)ᶜ).Connected
      · by_cases hcard4_eq : Fintype.card V = 4
        · exact hasCircularEmbedding_of_card_four_threeConn G hcard4_eq h3c
        · have h5 : 5 ≤ Fintype.card V := by omega
          let n : ℕ := Fintype.card V
          let e : V ≃ Fin n := Fintype.equivFin V
          let H : SimpleGraph (Fin n) := G.comap e.symm
          let iso : H ≃g G := SimpleGraph.Iso.comap e.symm G
          have hH3c : ∀ u v : Fin n, (H.induce ({u, v} : Set (Fin n))ᶜ).Connected := by
            intro u v
            have hconn := h3c (iso u) (iso v)
            let φ : (G.induce ({iso u, iso v} : Set V)ᶜ) →g
                (H.induce ({u, v} : Set (Fin n))ᶜ) :=
              { toFun := fun x => ⟨iso.symm x.1, fun hx => x.2 (by
                  rcases hx with h | h
                  · left; exact (iso.apply_symm_apply x.1).symm.trans (congrArg iso h)
                  · right; exact (iso.apply_symm_apply x.1).symm.trans (congrArg iso h))⟩
                map_rel' := fun hxy => iso.symm.map_rel_iff.mpr hxy }
            refine { preconnected := fun a b => ?_, nonempty := ?_ }
            · have ha' : iso a.1 ∈ ({iso u, iso v} : Set V)ᶜ := fun hx => a.2 (by
                rcases hx with h | h
                · left; exact iso.injective h
                · right; exact iso.injective h)
              have hb' : iso b.1 ∈ ({iso u, iso v} : Set V)ᶜ := fun hx => b.2 (by
                rcases hx with h | h
                · left; exact iso.injective h
                · right; exact iso.injective h)
              obtain ⟨p⟩ := hconn ⟨iso a.1, ha'⟩ ⟨iso b.1, hb'⟩
              exact ⟨(p.map φ).copy (Subtype.ext (iso.symm_apply_apply a.1))
                (Subtype.ext (iso.symm_apply_apply b.1))⟩
            · obtain ⟨x⟩ := hconn.nonempty
              exact ⟨φ x⟩
          have hdeg3 : ∀ v : Fin n, 3 ≤ (H.neighborSet v).ncard :=
            three_le_ncard_neighborSet_of_threeConn H (by rw [Fintype.card_fin]; exact h5) hH3c
          refine hasCircularEmbedding_map iso ?_
          by_cases hcub : ∀ v : Fin n, (H.neighborSet v).ncard = 3
          · exact h1 n H h5 hH3c hcub
          · push Not at hcub
            obtain ⟨v, hv⟩ := hcub
            have hge4 : 4 ≤ (H.neighborSet v).ncard := by have := hdeg3 v; omega
            exact h2 n H h5 hH3c ⟨v, hge4⟩
      · push Not at h3c
        obtain ⟨u, w, hnotconn⟩ := h3c
        have huw : u ≠ w := by
          intro h; subst h
          have : ({u, u} : Set V) = {u} := by ext x; simp
          rw [this] at hnotconn
          exact hnotconn (h2c.2.2 u)
        have hne_comp : Nonempty (({u, w} : Set V)ᶜ : Set V) := by
          have hex : ∃ z : V, z ≠ u ∧ z ≠ w := by
            by_contra hno
            have hsub : (Finset.univ : Finset V) ⊆ {u, w} := by
              intro x _; by_contra hx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              exact hno ⟨x, hx.1, hx.2⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_univ] at hc
            have := Finset.card_le_two (a := u) (b := w)
            omega
          obtain ⟨z, hzu, hzw⟩ := hex
          exact ⟨⟨z, by simp [hzu, hzw]⟩⟩
        have hnot_pre : ¬ (G.induce ({u, w} : Set V)ᶜ).Preconnected := by
          intro hp
          haveI : Nonempty (({u, w} : Set V)ᶜ : Set V) := hne_comp
          exact hnotconn ⟨hp⟩
        unfold SimpleGraph.Preconnected at hnot_pre
        push Not at hnot_pre
        obtain ⟨x₀, y₀, hnr⟩ := hnot_pre
        let P : (G.induce ({u, w} : Set V)ᶜ).ConnectedComponent → Prop :=
          fun c => c = (G.induce ({u, w} : Set V)ᶜ).connectedComponentMk x₀
        have hP_pos : ∃ c, P c := ⟨_, rfl⟩
        have hP_neg : ∃ c, ¬ P c := ⟨(G.induce ({u, w} : Set V)ᶜ).connectedComponentMk y₀, fun heq =>
          hnr (SimpleGraph.ConnectedComponent.exact heq.symm)⟩
        obtain ⟨_, hlt₁, h2c₁⟩ := twoConnected_of_twoCut_side G h2c huw P hP_pos hP_neg
        obtain ⟨_, hlt₂, h2c₂⟩ := twoConnected_of_twoCut_side G h2c huw (fun c => ¬ P c) hP_neg
          (by obtain ⟨c, hc⟩ := hP_pos; exact ⟨c, not_not.mpr hc⟩)
        have hce₁ : HasCircularEmbedding (twoCutGraph G u w P) :=
          ih _ (by omega) _ (twoCutGraph G u w P) rfl h2c₁
        have hce₂ : HasCircularEmbedding (twoCutGraph G u w (fun c => ¬ P c)) :=
          ih _ (by omega) _ (twoCutGraph G u w (fun c => ¬ P c)) rfl h2c₂
        exact glue_twoCut_from_sides huw P hce₁ hce₂

/-- 3-connected cubic circular embedding conjecture on Fin n with 5 ≤ n. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    5 ≤ n →
    (∀ u v : Fin n, (H.induce {u, v}ᶜ).Connected) →
    (∀ v : Fin n, (H.neighborSet v).ncard = 3) →
    HasCircularEmbedding H

/-- 3-connected non-cubic circular embedding conjecture on Fin n with 5 ≤ n. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    5 ≤ n →
    (∀ u v : Fin n, (H.induce {u, v}ᶜ).Connected) →
    (∃ v : Fin n, 4 ≤ (H.neighborSet v).ncard) →
    HasCircularEmbedding H

theorem main : H1 → H2 → OMA.R_opg_the_circular_embedding_conjecture_R1.H2 := by
  intro h1 h2 V _ G h2c _
  exact hasCircularEmbedding_of_twoConnected_aux h1 h2 (Fintype.card V) V G rfl h2c

end OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R2
