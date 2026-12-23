import OMAStatements.S_arxiv_2403_19573

/-!
# R3: degree-moment reduction separating paths, stars, double stars, and spiders

This reduction splits `OMA.S_arxiv_2403_19573.main` into four hypotheses:

* `H1`: equal `principalCoeff` sequences force equal order `m = n`, equal leaf
  count `|{v | deg v = 1}|`, and equal wedge count `∑ v, (deg v).choose 2`.
  (Proved in `R2.H2`'s `StableColoringBridge` for `n ≥ 4`, and trivial for `n ≤ 3`.)
* `H2`: trees of order at least 75 with a unique branching vertex (`deg ≥ 3`)
  are determined up to isomorphism by `principalCoeff`.
* `H3`: trees of order less than 75 with a unique branching vertex (`deg ≥ 3`)
  are determined up to isomorphism by `principalCoeff`.
* `H4`: pairs of trees each having at least two branching vertices (`deg ≥ 3`)
  and at least three non-leaf vertices (`leafCount + 3 ≤ order`).

Inside `main`, `H1` alone already settles all trees of order at most 3, all paths
(`leafCount = 2`), all stars (`leafCount = m - 1`), and all double stars
(`leafCount = m - 2`, i.e., all diameter-3 trees). Thus `H4` excludes every path,
every star, every double star, and every spider.
-/

open SimpleGraph
open OMA.S_arxiv_2403_19573
open scoped Classical

namespace OMA.R_arxiv_2403_19573_R3

/-- Any two finite trees on at most three vertices are isomorphic. -/
private theorem iso_of_card_le_three {m : ℕ}
    (G H : SimpleGraph (Fin m)) (hG : G.IsTree) (hH : H.IsTree) (hm : m ≤ 3) :
    Nonempty (G ≃g H) := by
  have hm_pos : 0 < m := by
    have := hG.connected.nonempty
    exact Fin.pos this.some
  interval_cases m
  · refine ⟨⟨Equiv.refl _, ?_⟩⟩
    intro a b
    have : a = b := Subsingleton.elim a b
    subst this
    simp
  · have hG01 : G.Adj 0 1 := by
      have hc := hG.connected.preconnected 0 1
      obtain ⟨p⟩ := hc
      cases p with
      | cons h _ =>
        rename_i w _
        fin_cases w
        · exact absurd h (G.loopless.irrefl _)
        · exact h
    have hH01 : H.Adj 0 1 := by
      have hc := hH.connected.preconnected 0 1
      obtain ⟨p⟩ := hc
      cases p with
      | cons h _ =>
        rename_i w _
        fin_cases w
        · exact absurd h (H.loopless.irrefl _)
        · exact h
    refine ⟨⟨Equiv.refl _, ?_⟩⟩
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hG01, hG01.symm, hH01, hH01.symm]
  · -- m = 3: every tree on 3 vertices has a unique vertex of degree 2
    have hcenter (T : SimpleGraph (Fin 3)) (hT : T.IsTree) :
        ∃ c : Fin 3, ∀ v : Fin 3, v ≠ c → (T.Adj c v ∧ ∀ w : Fin 3, T.Adj v w ↔ w = c) := by
      have hsum : ∑ v : Fin 3, T.degree v = 4 := by
        have hcard := hT.card_edgeFinset
        have hhand := T.sum_degrees_eq_twice_card_edges
        simp only [Fintype.card_fin] at hcard
        omega
      have hdeg_le (v : Fin 3) : T.degree v ≤ 2 := by
        have := T.degree_lt_card_verts v
        simp only [Fintype.card_fin] at this
        omega
      have hdeg_pos (v : Fin 3) : 1 ≤ T.degree v := by
        obtain ⟨w, hw⟩ : ∃ w : Fin 3, w ≠ v := by
          fin_cases v
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        obtain ⟨p⟩ := hT.connected.preconnected v w
        cases p with
        | nil => exact (hw rfl).elim
        | cons h _ => exact Finset.card_pos.mpr ⟨_, by simpa using h⟩
      have hex : ∃ c : Fin 3, T.degree c = 2 := by
        by_contra h
        push Not at h
        have hle1 : ∀ v : Fin 3, T.degree v ≤ 1 := fun v => by
          have := hdeg_le v; have := h v; omega
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
          (fun v _ => hle1 v)
        simp at this
        omega
      obtain ⟨c, hc⟩ := hex
      refine ⟨c, ?_⟩
      have hadj_c : ∀ v : Fin 3, v ≠ c → T.Adj c v := by
        have hsub : T.neighborFinset c ⊆ Finset.univ.erase c := by
          intro v hv
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact (T.ne_of_adj (by simpa using hv)).symm
        have hcard_eq : (T.neighborFinset c).card = (Finset.univ.erase c).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hc, Finset.card_erase_of_mem (Finset.mem_univ _)]
          simp
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        intro v hv
        have : v ∈ T.neighborFinset c := by rw [heq]; simp [hv]
        simpa using this
      have hno_other : ∀ u v : Fin 3, u ≠ c → v ≠ c → ¬ T.Adj u v := by
        intro u v hu hv huv
        have h1 : T.Adj c u := hadj_c u hu
        have h2 : T.Adj c v := hadj_c v hv
        have huv_ne : u ≠ v := T.ne_of_adj huv
        have hsub : ({s(c, u), s(c, v), s(u, v)} : Finset (Sym2 (Fin 3))) ⊆ T.edgeFinset := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> simpa [SimpleGraph.mem_edgeFinset]
        have hcard3 : ({s(c, u), s(c, v), s(u, v)} : Finset (Sym2 (Fin 3))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Sym2.eq_iff, hu, hv, hu.symm, hv.symm]
          · simp [Sym2.eq_iff, hu, hv, huv_ne, hu.symm, hv.symm, huv_ne.symm]
        have hedge : T.edgeFinset.card = 2 := by
          have := hT.card_edgeFinset
          simp only [Fintype.card_fin] at this
          omega
        have hle := Finset.card_le_card hsub
        omega
      intro v hv
      refine ⟨hadj_c v hv, fun w => ?_⟩
      constructor
      · intro hvw
        by_contra hwc
        exact hno_other v w hv hwc hvw
      · rintro rfl
        exact (hadj_c v hv).symm
    obtain ⟨cG, hcG⟩ := hcenter G hG
    obtain ⟨cH, hcH⟩ := hcenter H hH
    let e : Fin 3 ≃ Fin 3 := Equiv.swap cG cH
    refine ⟨⟨e, ?_⟩⟩
    intro a b
    have ha : a = cG ∨ a ≠ cG := eq_or_ne a cG
    have hb : b = cG ∨ b ≠ cG := eq_or_ne b cG
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · simp [e]
    · have heb : e b ≠ cH := fun h => hb (e.injective (by simpa [e] using h))
      simp only [e, Equiv.swap_apply_left]
      exact ⟨fun _ => (hcG b hb).1, fun _ => (hcH _ heb).1⟩
    · have hea : e a ≠ cH := fun h => ha (e.injective (by simpa [e] using h))
      simp only [e, Equiv.swap_apply_left]
      exact ⟨fun _ => (hcG a ha).1.symm, fun _ => (hcH _ hea).1.symm⟩
    · have hea : e a ≠ cH := fun h => ha (e.injective (by simpa [e] using h))
      have heb : e b ≠ cH := fun h => hb (e.injective (by simpa [e] using h))
      have h1 : ¬ G.Adj a b := fun h => hb ((hcG a ha).2 b |>.mp h)
      have h2 : ¬ H.Adj (e a) (e b) := fun h => heb ((hcH (e a) hea).2 (e b) |>.mp h)
      simp [h1, h2]

private theorem tree_deg_pos {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.IsTree) (hm : 2 ≤ m)
    (v : Fin m) : 1 ≤ G.degree v := by
  let w : Fin m := if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : v ≠ w := by
    intro h
    have hv := congrArg Fin.val h
    by_cases h0 : v.val = 0
    · simp [w, h0] at hv
    · simp [w, h0] at hv
  obtain ⟨p⟩ := hG.connected v w
  have aux : ∀ {x y : Fin m} (q : G.Walk x y), x ≠ y → 1 ≤ G.degree x := by
    intro x y q hxy
    cases q with
    | nil => exact False.elim (hxy rfl)
    | @cons _ u _ hadj _ =>
      have hmem : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr hadj
      exact Finset.card_pos.mpr ⟨u, hmem⟩
  exact aux p hne

private theorem tree_sum_degrees {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.IsTree) (hm : 1 ≤ m) :
    ∑ v : Fin m, G.degree v = 2 * (m - 1) := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hG.card_edgeFinset
  simp only [Fintype.card_fin] at h2
  omega

private theorem tree_leaf_card_ge_two {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.IsTree)
    (hm : 2 ≤ m) :
    2 ≤ (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card := by
  let L := Finset.univ.filter (fun v : Fin m => G.degree v = 1)
  let R := Finset.univ.filter (fun v : Fin m => ¬ (G.degree v = 1))
  have hpart : L.card + R.card = m := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun v => G.degree v = 1) (fun _ => (1 : ℕ))
    simpa [L, R] using this
  have hsum : ∑ v : Fin m, G.degree v = (∑ v ∈ L, G.degree v) + (∑ v ∈ R, G.degree v) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => G.degree v = 1) _
  have hLsum : ∑ v ∈ L, G.degree v = L.card := by
    calc ∑ v ∈ L, G.degree v = ∑ _v ∈ L, 1 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = L.card := by simp
  have hRsum : 2 * R.card ≤ ∑ v ∈ R, G.degree v := by
    calc 2 * R.card = ∑ _v ∈ R, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ R, G.degree v := by
        apply Finset.sum_le_sum
        intro v hv
        have hpos := tree_deg_pos G hG hm v
        have hne := (Finset.mem_filter.mp hv).2
        omega
  have htot := tree_sum_degrees G hG (by omega)
  change 2 ≤ L.card
  omega

private theorem tree_deg_le_two_of_leaf_card_eq_two {m : ℕ} (G : SimpleGraph (Fin m))
    (hG : G.IsTree) (hm : 2 ≤ m)
    (hL : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card = 2) :
    ∀ v : Fin m, G.degree v ≤ 2 := by
  let L := Finset.univ.filter (fun v : Fin m => G.degree v = 1)
  let R := Finset.univ.filter (fun v : Fin m => ¬ (G.degree v = 1))
  have hLcard : L.card = 2 := hL
  have hpart : L.card + R.card = m := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun v => G.degree v = 1) (fun _ => (1 : ℕ))
    simpa [L, R] using this
  have hsum : ∑ v : Fin m, G.degree v = (∑ v ∈ L, G.degree v) + (∑ v ∈ R, G.degree v) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => G.degree v = 1) _
  have hLsum : ∑ v ∈ L, G.degree v = L.card := by
    calc ∑ v ∈ L, G.degree v = ∑ _v ∈ L, 1 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = L.card := by simp
  have hRge : ∀ v ∈ R, 2 ≤ G.degree v := by
    intro v hv
    have hpos := tree_deg_pos G hG hm v
    have hne := (Finset.mem_filter.mp hv).2
    omega
  have htot := tree_sum_degrees G hG (by omega)
  have hReq : ∑ v ∈ R, G.degree v = ∑ _v ∈ R, 2 := by
    have hge : ∑ _v ∈ R, 2 ≤ ∑ v ∈ R, G.degree v := Finset.sum_le_sum hRge
    simp only [Finset.sum_const, smul_eq_mul] at hge ⊢
    omega
  intro v
  by_cases hv : G.degree v = 1
  · omega
  · have hmem : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    have := (Finset.sum_eq_sum_iff_of_le hRge).mp hReq.symm v hmem
    omega

private theorem exists_deg_ge_three_of_leaf_ge_three {m : ℕ} (G : SimpleGraph (Fin m))
    (hG : G.IsTree) (hm : 2 ≤ m)
    (hL : 3 ≤ (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card) :
    ∃ v : Fin m, 3 ≤ G.degree v := by
  by_contra h
  push Not at h
  let L := Finset.univ.filter (fun v : Fin m => G.degree v = 1)
  let R := Finset.univ.filter (fun v : Fin m => ¬ (G.degree v = 1))
  have hpart : L.card + R.card = m := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun v => G.degree v = 1) (fun _ => (1 : ℕ))
    simpa [L, R] using this
  have hsum : ∑ v : Fin m, G.degree v = (∑ v ∈ L, G.degree v) + (∑ v ∈ R, G.degree v) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => G.degree v = 1) _
  have hLsum : ∑ v ∈ L, G.degree v = L.card := by
    calc ∑ v ∈ L, G.degree v = ∑ _v ∈ L, 1 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = L.card := by simp
  have hRsum : ∑ v ∈ R, G.degree v = 2 * R.card := by
    calc ∑ v ∈ R, G.degree v = ∑ _v ∈ R, 2 := by
          apply Finset.sum_congr rfl
          intro v hv
          have hpos := tree_deg_pos G hG hm v
          have hne := (Finset.mem_filter.mp hv).2
          have hle := h v
          omega
      _ = 2 * R.card := by simp [mul_comm]
  have htot := tree_sum_degrees G hG (by omega)
  change 3 ≤ L.card at hL
  omega

private theorem neighbor_eq_of_deg_eq_one {m : ℕ} {G : SimpleGraph (Fin m)} {u v w : Fin m}
    (hdeg : G.degree u = 1) (hv : G.Adj u v) (hw : G.Adj u w) : w = v := by
  have hv' : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hv
  have hw' : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hw
  have hcard : (G.neighborFinset u).card = 1 := hdeg
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hvx : v = x := Finset.mem_singleton.mp (hx ▸ hv')
  have hwx : w = x := Finset.mem_singleton.mp (hx ▸ hw')
  exact hwx.trans hvx.symm

private theorem neighbor_eq_or_of_deg_le_two {m : ℕ} {G : SimpleGraph (Fin m)}
    {u v₁ v₂ w : Fin m} (hdeg : G.degree u ≤ 2) (hne : v₁ ≠ v₂)
    (h₁ : G.Adj u v₁) (h₂ : G.Adj u v₂) (hw : G.Adj u w) : w = v₁ ∨ w = v₂ := by
  by_contra h
  push Not at h
  have hsub : ({v₁, v₂, w} : Finset (Fin m)) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset u _).mpr h₁
    · exact (G.mem_neighborFinset u _).mpr h₂
    · exact (G.mem_neighborFinset u _).mpr hw
  have hcard3 : ({v₁, v₂, w} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h.2.symm]
    · simp [hne, h.1.symm]
  have hle := Finset.card_le_card hsub
  change ({v₁, v₂, w} : Finset (Fin m)).card ≤ G.degree u at hle
  omega

private theorem exists_path_iso {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.IsTree) (hm : 2 ≤ m)
    (hL : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card = 2) :
    ∃ e : Fin m ≃ Fin m, ∀ i j : Fin m,
      G.Adj (e i) (e j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  have hdeg_le := tree_deg_le_two_of_leaf_card_eq_two G hG hm hL
  obtain ⟨a, b, hab, hLab⟩ := Finset.card_eq_two.mp hL
  have ha_mem : a ∈ Finset.univ.filter (fun v : Fin m => G.degree v = 1) := by
    rw [hLab]; simp
  have hb_mem : b ∈ Finset.univ.filter (fun v : Fin m => G.degree v = 1) := by
    rw [hLab]; simp
  have hda : G.degree a = 1 := (Finset.mem_filter.mp ha_mem).2
  have hdb : G.degree b = 1 := (Finset.mem_filter.mp hb_mem).2
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath a b
  have hlen_pos : 0 < p.length := by
    by_contra h
    have h0 : p.length = 0 := by omega
    exact hab (Walk.eq_of_length_eq_zero h0)
  have hget_inj : ∀ i j, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j := by
    intro i j hi hj heq
    have hi' : i < p.support.length := by rw [Walk.length_support]; omega
    have hj' : j < p.support.length := by rw [Walk.length_support]; omega
    have heq' : p.support[(⟨i, hi'⟩ : Fin p.support.length).val] =
        p.support[(⟨j, hj'⟩ : Fin p.support.length).val] := by
      have h1 : p.support[i]'hi' = p.getVert i := (p.getVert_eq_support_getElem hi).symm
      have h2 : p.support[j]'hj' = p.getVert j := (p.getVert_eq_support_getElem hj).symm
      simpa only [h1, h2] using heq
    have hfin := (List.nodup_iff_injective_getElem.mp hp.support_nodup) heq'
    exact congrArg Fin.val hfin
  have hmem_get : ∀ v, v ∈ p.support → ∃ k ≤ p.length, p.getVert k = v := by
    intro v hv
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hv
    rw [Walk.length_support] at hk
    refine ⟨k, by omega, ?_⟩
    rw [p.getVert_eq_support_getElem (by omega)]
    exact hkv
  have hclosed : ∀ x ∈ p.support, ∀ y, G.Adj x y → y ∈ p.support := by
    intro x hx y hxy
    obtain ⟨k, hk, rfl⟩ := hmem_get x hx
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : p.getVert 0 = a := Walk.getVert_zero p
      have h1 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ hlen_pos
      have hy : y = p.getVert 1 := neighbor_eq_of_deg_eq_one (h0.symm ▸ hda) h1 hxy
      rw [hy]
      exact Walk.getVert_mem_support p 1
    · by_cases hkl : k = p.length
      · subst hkl
        have hl : p.getVert p.length = b := Walk.getVert_length p
        have hprev : G.Adj (p.getVert p.length) (p.getVert (p.length - 1)) := by
          have := p.adj_getVert_succ (i := p.length - 1) (by omega)
          rw [Nat.sub_add_cancel hlen_pos] at this
          exact this.symm
        have hy : y = p.getVert (p.length - 1) := neighbor_eq_of_deg_eq_one (hl.symm ▸ hdb) hprev hxy
        rw [hy]
        exact Walk.getVert_mem_support p (p.length - 1)
      · have hprev : G.Adj (p.getVert k) (p.getVert (k - 1)) := by
          have := p.adj_getVert_succ (i := k - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega)] at this
          exact this.symm
        have hnext : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
        have hne : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
          intro heq
          have := hget_inj (k - 1) (k + 1) (by omega) (by omega) heq
          omega
        rcases neighbor_eq_or_of_deg_le_two (hdeg_le _) hne hprev hnext hxy with rfl | rfl
        · exact Walk.getVert_mem_support p (k - 1)
        · exact Walk.getVert_mem_support p (k + 1)
  have hall : ∀ v : Fin m, v ∈ p.support := by
    intro v
    obtain ⟨q⟩ := hG.connected a v
    have hwalk : ∀ {u w : Fin m} (r : G.Walk u w), u ∈ p.support → w ∈ p.support := by
      intro u w r hu
      induction r with
      | nil => exact hu
      | @cons x y z hxy _ ih => exact ih (hclosed x hu y hxy)
    exact hwalk q (Walk.start_mem_support p)
  have hplen : p.length + 1 = m := by
    have hlen : p.support.length = p.support.toFinset.card :=
      (List.toFinset_card_of_nodup hp.support_nodup).symm
    have hto : p.support.toFinset = Finset.univ := by
      ext v
      simp [hall v]
    rw [hto, Finset.card_fin, Walk.length_support] at hlen
    exact hlen
  let f : Fin m → Fin m := fun i => p.getVert i.val
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hget_inj i.val j.val (by omega) (by omega) hij
  let e : Fin m ≃ Fin m := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨e, ?_⟩
  intro i j
  constructor
  · intro hadj
    change G.Adj (p.getVert i.val) (p.getVert j.val) at hadj
    by_cases hi0 : i.val = 0
    · have h0 : p.getVert 0 = a := Walk.getVert_zero p
      have h1 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      have hj : p.getVert j.val = p.getVert 1 :=
        neighbor_eq_of_deg_eq_one (h0.symm ▸ hda) h1 (hi0 ▸ hadj)
      have hjeq := hget_inj j.val 1 (by omega) (by omega) hj
      left; omega
    · by_cases hil : i.val = p.length
      · have hl : p.getVert p.length = b := Walk.getVert_length p
        have hprev : G.Adj (p.getVert p.length) (p.getVert (p.length - 1)) := by
          have := p.adj_getVert_succ (i := p.length - 1) (by omega)
          rw [Nat.sub_add_cancel hlen_pos] at this
          exact this.symm
        have hj : p.getVert j.val = p.getVert (p.length - 1) :=
          neighbor_eq_of_deg_eq_one (hl.symm ▸ hdb) hprev (hil ▸ hadj)
        have hjeq := hget_inj j.val (p.length - 1) (by omega) (by omega) hj
        right; omega
      · have hprev : G.Adj (p.getVert i.val) (p.getVert (i.val - 1)) := by
          have := p.adj_getVert_succ (i := i.val - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega)] at this
          exact this.symm
        have hnext : G.Adj (p.getVert i.val) (p.getVert (i.val + 1)) :=
          p.adj_getVert_succ (by omega)
        have hne : p.getVert (i.val - 1) ≠ p.getVert (i.val + 1) := by
          intro heq
          have := hget_inj (i.val - 1) (i.val + 1) (by omega) (by omega) heq
          omega
        rcases neighbor_eq_or_of_deg_le_two (hdeg_le _) hne hprev hnext hadj with h | h
        · have hjeq := hget_inj j.val (i.val - 1) (by omega) (by omega) h
          right; omega
        · have hjeq := hget_inj j.val (i.val + 1) (by omega) (by omega) h
          left; omega
  · intro h
    change G.Adj (p.getVert i.val) (p.getVert j.val)
    rcases h with hij | hji
    · rw [← hij]
      exact p.adj_getVert_succ (by omega)
    · rw [← hji]
      exact (p.adj_getVert_succ (by omega)).symm

private theorem iso_of_leaf_card_eq_two {m : ℕ} (G H : SimpleGraph (Fin m))
    (hG : G.IsTree) (hH : H.IsTree) (hm : 2 ≤ m)
    (hLG : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card = 2)
    (hLH : (Finset.univ.filter (fun v : Fin m => H.degree v = 1)).card = 2) :
    Nonempty (G ≃g H) := by
  obtain ⟨eG, heG⟩ := exists_path_iso G hG hm hLG
  obtain ⟨eH, heH⟩ := exists_path_iso H hH hm hLH
  refine ⟨{
    toEquiv := eG.symm.trans eH
    map_rel_iff' := ?_
  }⟩
  intro x y
  have hx : eG (eG.symm x) = x := eG.apply_symm_apply x
  have hy : eG (eG.symm y) = y := eG.apply_symm_apply y
  calc H.Adj (eH (eG.symm x)) (eH (eG.symm y))
      ↔ ((eG.symm x).val + 1 = (eG.symm y).val ∨ (eG.symm y).val + 1 = (eG.symm x).val) :=
        heH _ _
    _ ↔ G.Adj (eG (eG.symm x)) (eG (eG.symm y)) := (heG _ _).symm
    _ ↔ G.Adj x y := by rw [hx, hy]
private theorem iso_of_bijective_hom_to_tree_B {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (hG : G.Connected) (hH : H.IsTree)
    (hmap : ∀ ⦃v w⦄, G.Adj v w → H.Adj (e v) (e w)) : Nonempty (G ≃g H) := by
  have hle : G ≤ H.comap e := hmap
  have ht : (H.comap e).IsTree := (SimpleGraph.Iso.comap e H).isTree_iff.mpr hH
  have hrev : H.comap e ≤ G := (isTree_iff_minimal_connected.mp ht).2 hG hle
  exact ⟨{ e with map_rel_iff' := fun {_ _} => ⟨fun h => hrev h, fun h => hle h⟩ }⟩

private theorem deg_pos_of_connected_card_ge_two {m : ℕ}
    (G : SimpleGraph (Fin m)) (hG : G.Connected) (hm : 2 ≤ m) (v : Fin m) :
    0 < G.degree v := by
  have ⟨w, hw⟩ : ∃ w : Fin m, w ≠ v := by
    by_cases h : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun he => by have := congrArg Fin.val he; simp [h] at this⟩
    · exact ⟨⟨0, by omega⟩, fun he => by have := congrArg Fin.val he; exact h this.symm⟩
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ u _ hadj _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

private theorem unique_neighbor_of_deg_eq_one {m : ℕ}
    (G : SimpleGraph (Fin m)) {v u w : Fin m} (hv : G.degree v = 1)
    (h1 : G.Adj v u) (h2 : G.Adj v w) : u = w := by
  have hcard : (G.neighborFinset v).card = 1 := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hv
  have ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hu : u = x := by
    have : u ∈ ({x} : Finset (Fin m)) := hx ▸ (G.mem_neighborFinset v u).mpr h1
    simpa using this
  have hw : w = x := by
    have : w ∈ ({x} : Finset (Fin m)) := hx ▸ (G.mem_neighborFinset v w).mpr h2
    simpa using this
  exact hu.trans hw.symm

private theorem not_adj_of_deg_eq_one_pair {m : ℕ}
    (G : SimpleGraph (Fin m)) (hG : G.Connected) (hm : 3 ≤ m)
    {v w : Fin m} (hv : G.degree v = 1) (hw : G.degree w = 1) : ¬ G.Adj v w := by
  intro hadj
  have hstay : ∀ {a b : Fin m} (p : G.Walk a b), (a = v ∨ a = w) → (b = v ∨ b = w) := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | @cons x y z hxy _ ih =>
      apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (unique_neighbor_of_deg_eq_one G hv hxy hadj)
      · exact Or.inl (unique_neighbor_of_deg_eq_one G hw hxy hadj.symm)
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ {v, w} := by
    intro z _
    obtain ⟨p⟩ := hG v z
    rcases hstay p (Or.inl rfl) with rfl | rfl <;> simp
  have hle : m ≤ 2 := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ ≤ ({v, w} : Finset (Fin m)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  omega

private theorem iso_of_leaf_card_eq_sub_one {m : ℕ}
    (G H : SimpleGraph (Fin m)) (hG : G.IsTree) (hH : H.IsTree) (hm : 3 ≤ m)
    (hLG : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card = m - 1)
    (hLH : (Finset.univ.filter (fun v : Fin m => H.degree v = 1)).card = m - 1) :
    Nonempty (G ≃g H) := by
  have hcenter (T : SimpleGraph (Fin m)) (hT : T.IsTree)
      (hLT : (Finset.univ.filter (fun v : Fin m => T.degree v = 1)).card = m - 1) :
      ∃ c : Fin m, ∀ v w : Fin m, T.Adj v w → v = c ∨ w = c := by
    have hcomp : (Finset.univ.filter (fun v : Fin m => ¬ T.degree v = 1)).card = 1 := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun v => T.degree v = 1)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcomp
    refine ⟨c, ?_⟩
    intro v w hvw
    by_contra h
    push Not at h
    have hv : T.degree v = 1 := by
      by_contra hne
      have : v ∈ ({c} : Finset (Fin m)) := hc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
      exact h.1 (by simpa using this)
    have hw : T.degree w = 1 := by
      by_contra hne
      have : w ∈ ({c} : Finset (Fin m)) := hc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩
      exact h.2 (by simpa using this)
    exact not_adj_of_deg_eq_one_pair T hT.connected hm hv hw hvw
  obtain ⟨cG, hcG⟩ := hcenter G hG hLG
  obtain ⟨cH, hcH⟩ := hcenter H hH hLH
  have hstarH : ∀ w : Fin m, w ≠ cH → H.Adj cH w := by
    intro w hw
    obtain ⟨p⟩ := hH.connected w cH
    cases p with
    | nil => exact (hw rfl).elim
    | @cons _ z _ hwx _ =>
      rcases hcH w z hwx with rfl | rfl
      · exact (hw rfl).elim
      · exact hwx.symm
  let e : Fin m ≃ Fin m := Equiv.swap cG cH
  refine iso_of_bijective_hom_to_tree_B e hG.connected hH ?_
  intro v w hvw
  have hne : e v ≠ e w := e.injective.ne (G.ne_of_adj hvw)
  rcases hcG v w hvw with h | h
  · rw [h] at hne ⊢
    have hv : e cG = cH := Equiv.swap_apply_left cG cH
    rw [hv] at hne ⊢
    exact hstarH (e w) hne.symm
  · rw [h] at hne ⊢
    have hw : e cG = cH := Equiv.swap_apply_left cG cH
    rw [hw] at hne ⊢
    exact (hstarH (e v) hne).symm

private theorem double_star_structure {m : ℕ}
    (G : SimpleGraph (Fin m)) (hG : G.IsTree) (hm : 4 ≤ m)
    (hLG : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card = m - 2) :
    ∃ u₁ u₂ : Fin m, u₁ ≠ u₂ ∧ G.Adj u₁ u₂ ∧
      (∀ v : Fin m, G.degree v = 1 ↔ v ≠ u₁ ∧ v ≠ u₂) ∧
      (G.degree u₁ + G.degree u₂ = m) ∧
      (∑ v : Fin m, (G.degree v).choose 2 =
        (G.degree u₁).choose 2 + (G.degree u₂).choose 2) ∧
      ((Finset.univ.filter (fun x : Fin m => x ≠ u₂ ∧ G.Adj u₁ x)).card = G.degree u₁ - 1) ∧
      ((Finset.univ.filter (fun x : Fin m => x ≠ u₁ ∧ G.Adj u₂ x)).card = G.degree u₂ - 1) ∧
      (∀ v w : Fin m, G.Adj v w →
        (v = u₁ ∧ w = u₂) ∨ (v = u₂ ∧ w = u₁) ∨
        (v = u₁ ∧ w ≠ u₂) ∨ (w = u₁ ∧ v ≠ u₂) ∨
        (v = u₂ ∧ w ≠ u₁) ∨ (w = u₂ ∧ v ≠ u₁)) := by
  have hcomp : (Finset.univ.filter (fun v : Fin m => ¬ G.degree v = 1)).card = 2 := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun v => G.degree v = 1)
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    omega
  obtain ⟨u₁, u₂, hne, hset⟩ := Finset.card_eq_two.mp hcomp
  have hleaf_iff (v : Fin m) : G.degree v = 1 ↔ v ≠ u₁ ∧ v ≠ u₂ := by
    constructor
    · intro hv
      constructor
      · intro h; rw [h] at hv
        have : u₁ ∈ Finset.univ.filter (fun v : Fin m => ¬ G.degree v = 1) := by
          rw [hset]; simp
        exact (Finset.mem_filter.mp this).2 hv
      · intro h; rw [h] at hv
        have : u₂ ∈ Finset.univ.filter (fun v : Fin m => ¬ G.degree v = 1) := by
          rw [hset]; simp
        exact (Finset.mem_filter.mp this).2 hv
    · intro ⟨h1, h2⟩
      by_contra hnl
      have : v ∈ ({u₁, u₂} : Finset (Fin m)) :=
        hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim h1 h2
  have hadj : G.Adj u₁ u₂ := by
    obtain ⟨w⟩ := hG.connected u₁ u₂
    let p := w.toPath
    cases hp : p.val with
    | nil => exact (hne rfl).elim
    | @cons _ x _ hux rest =>
      by_cases hx : x = u₂
      · exact hx ▸ hux
      · exfalso
        have hpath := p.property
        rw [hp] at hpath
        have hxu₁ : x ≠ u₁ := (G.ne_of_adj hux).symm
        have hxdeg : G.degree x = 1 := (hleaf_iff x).mpr ⟨hxu₁, hx⟩
        cases rest with
        | nil => exact hx rfl
        | @cons _ y _ hxy rest' =>
          have hy : y = u₁ := unique_neighbor_of_deg_eq_one G hxdeg hxy hux.symm
          have hmem : u₁ ∈ (SimpleGraph.Walk.cons hxy rest').support := by
            rw [← hy]; simp
          exact (List.nodup_cons.mp hpath.support_nodup).1 hmem
  have hsum_deg : G.degree u₁ + G.degree u₂ = m := by
    have hshake : ∑ v : Fin m, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have hedge : G.edgeFinset.card + 1 = m := by
      simpa [Fintype.card_fin, Nat.card_eq_fintype_card] using hG.card_edgeFinset
    have hsplit : ∑ v : Fin m, G.degree v =
        (∑ v ∈ ({u₁, u₂} : Finset (Fin m)), G.degree v) +
        (∑ v ∈ Finset.univ.filter (fun v : Fin m => G.degree v = 1), G.degree v) := by
      have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun v => ¬ G.degree v = 1) (f := fun v => G.degree v)
      simpa [hset] using h.symm
    have hpair : ∑ v ∈ ({u₁, u₂} : Finset (Fin m)), G.degree v = G.degree u₁ + G.degree u₂ := by
      simp [Finset.sum_pair hne]
    have hleaves : ∑ v ∈ Finset.univ.filter (fun v : Fin m => G.degree v = 1), G.degree v = m - 2 := by
      have : ∑ v ∈ Finset.univ.filter (fun v : Fin m => G.degree v = 1), G.degree v =
          ∑ _v ∈ Finset.univ.filter (fun v : Fin m => G.degree v = 1), 1 :=
        Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      rw [this, Finset.sum_const, smul_eq_mul, mul_one, hLG]
    omega
  have hwedge : ∑ v : Fin m, (G.degree v).choose 2 =
      (G.degree u₁).choose 2 + (G.degree u₂).choose 2 := by
    have hsplit : ∑ v : Fin m, (G.degree v).choose 2 =
        (∑ v ∈ ({u₁, u₂} : Finset (Fin m)), (G.degree v).choose 2) +
        (∑ v ∈ Finset.univ.filter (fun v : Fin m => G.degree v = 1), (G.degree v).choose 2) := by
      have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun v => ¬ G.degree v = 1) (f := fun v => (G.degree v).choose 2)
      simpa [hset] using h.symm
    have hzero : ∑ v ∈ Finset.univ.filter (fun v : Fin m => G.degree v = 1),
        (G.degree v).choose 2 = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]
      rfl
    rw [hsplit, hzero, add_zero, Finset.sum_pair hne]
  have hcard1 : (Finset.univ.filter (fun x : Fin m => x ≠ u₂ ∧ G.Adj u₁ x)).card = G.degree u₁ - 1 := by
    have heq : Finset.univ.filter (fun x : Fin m => x ≠ u₂ ∧ G.Adj u₁ x) =
        (G.neighborFinset u₁).erase u₂ := by
      ext x; simp [G.mem_neighborFinset]
    rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset u₁ u₂).mpr hadj),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hcard2 : (Finset.univ.filter (fun x : Fin m => x ≠ u₁ ∧ G.Adj u₂ x)).card = G.degree u₂ - 1 := by
    have heq : Finset.univ.filter (fun x : Fin m => x ≠ u₁ ∧ G.Adj u₂ x) =
        (G.neighborFinset u₂).erase u₁ := by
      ext x; simp [G.mem_neighborFinset]
    rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset u₂ u₁).mpr hadj.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hedges : ∀ v w : Fin m, G.Adj v w →
      (v = u₁ ∧ w = u₂) ∨ (v = u₂ ∧ w = u₁) ∨
      (v = u₁ ∧ w ≠ u₂) ∨ (w = u₁ ∧ v ≠ u₂) ∨
      (v = u₂ ∧ w ≠ u₁) ∨ (w = u₂ ∧ v ≠ u₁) := by
    intro v w hvw
    by_cases h1 : v = u₁
    · by_cases h2 : w = u₂
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · by_cases h2 : v = u₂
      · by_cases h1' : w = u₁
        · exact Or.inr (Or.inl ⟨h2, h1'⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1'⟩))))
      · by_cases hw1 : w = u₁
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw1, h2⟩)))
        · by_cases hw2 : w = u₂
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw2, h1⟩))))
          · exact (not_adj_of_deg_eq_one_pair G hG.connected (by omega)
              ((hleaf_iff v).mpr ⟨h1, h2⟩) ((hleaf_iff w).mpr ⟨hw1, hw2⟩) hvw).elim
  exact ⟨u₁, u₂, hne, hadj, hleaf_iff, hsum_deg, hwedge, hcard1, hcard2, hedges⟩

private theorem iso_of_leaf_card_eq_sub_two {m : ℕ}
    (G H : SimpleGraph (Fin m)) (hG : G.IsTree) (hH : H.IsTree) (hm : 4 ≤ m)
    (hLG : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card = m - 2)
    (hLH : (Finset.univ.filter (fun v : Fin m => H.degree v = 1)).card = m - 2)
    (hW : ∑ v : Fin m, (G.degree v).choose 2 = ∑ w : Fin m, (H.degree w).choose 2) :
    Nonempty (G ≃g H) := by
  obtain ⟨u₁, u₂, hu_ne, hu_adj, hG_leaf, hG_sum, hG_w, hG_c1, hG_c2, hG_edges⟩ :=
    double_star_structure G hG hm hLG
  obtain ⟨v₁, v₂, hv_ne, hv_adj, hH_leaf, hH_sum, hH_w, hH_c1, hH_c2, hH_edges⟩ :=
    double_star_structure H hH hm hLH
  have hd_match :
      (G.degree u₁ = H.degree v₁ ∧ G.degree u₂ = H.degree v₂) ∨
      (G.degree u₁ = H.degree v₂ ∧ G.degree u₂ = H.degree v₁) := by
    have hw_eq : (G.degree u₁).choose 2 + (G.degree u₂).choose 2 =
        (H.degree v₁).choose 2 + (H.degree v₂).choose 2 := by
      rw [← hG_w, ← hH_w, hW]
    have hmul : G.degree u₁ * (G.degree u₁ - 1) + G.degree u₂ * (G.degree u₂ - 1) =
        H.degree v₁ * (H.degree v₁ - 1) + H.degree v₂ * (H.degree v₂ - 1) := by
      have htwo (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have h1 := htwo (G.degree u₁)
      have h2 := htwo (G.degree u₂)
      have h3 := htwo (H.degree v₁)
      have h4 := htwo (H.degree v₂)
      omega
    have hpos1 : 1 ≤ G.degree u₁ := deg_pos_of_connected_card_ge_two G hG.connected (by omega) u₁
    have hpos2 : 1 ≤ G.degree u₂ := deg_pos_of_connected_card_ge_two G hG.connected (by omega) u₂
    have hpos3 : 1 ≤ H.degree v₁ := deg_pos_of_connected_card_ge_two H hH.connected (by omega) v₁
    have hpos4 : 1 ≤ H.degree v₂ := deg_pos_of_connected_card_ge_two H hH.connected (by omega) v₂
    have hmulZ : (G.degree u₁ : ℤ) * ((G.degree u₁ : ℤ) - 1) +
        (G.degree u₂ : ℤ) * ((G.degree u₂ : ℤ) - 1) =
        (H.degree v₁ : ℤ) * ((H.degree v₁ : ℤ) - 1) +
        (H.degree v₂ : ℤ) * ((H.degree v₂ : ℤ) - 1) := by
      exact_mod_cast hmul
    have hsumZ : (G.degree u₁ : ℤ) + (G.degree u₂ : ℤ) =
        (H.degree v₁ : ℤ) + (H.degree v₂ : ℤ) := by
      exact_mod_cast (hG_sum.trans hH_sum.symm)
    have hfac : ((G.degree u₁ : ℤ) - (H.degree v₁ : ℤ)) *
        ((G.degree u₁ : ℤ) - (H.degree v₂ : ℤ)) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> omega
  have build (w₁ w₂ : Fin m) (hw_ne : w₁ ≠ w₂) (hw_adj : H.Adj w₁ w₂)
      (hw_leaf : ∀ x : Fin m, H.degree x = 1 ↔ x ≠ w₁ ∧ x ≠ w₂)
      (hw_c1 : (Finset.univ.filter (fun x : Fin m => x ≠ w₂ ∧ H.Adj w₁ x)).card = H.degree w₁ - 1)
      (hw_c2 : (Finset.univ.filter (fun x : Fin m => x ≠ w₁ ∧ H.Adj w₂ x)).card = H.degree w₂ - 1)
      (hd1 : G.degree u₁ = H.degree w₁) (hd2 : G.degree u₂ = H.degree w₂) :
      Nonempty (G ≃g H) := by
    let L₁ := Finset.univ.filter (fun x : Fin m => x ≠ u₂ ∧ G.Adj u₁ x)
    let L₂ := Finset.univ.filter (fun x : Fin m => x ≠ u₁ ∧ G.Adj u₂ x)
    let M₁ := Finset.univ.filter (fun x : Fin m => x ≠ w₂ ∧ H.Adj w₁ x)
    let M₂ := Finset.univ.filter (fun x : Fin m => x ≠ w₁ ∧ H.Adj w₂ x)
    have hL_disj : ∀ x, ¬ (x ∈ L₁ ∧ x ∈ L₂) := by
      intro x ⟨h1, h2⟩
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      have hdeg : G.degree x = 1 := (hG_leaf x).mpr ⟨(G.ne_of_adj h1'.2).symm, h1'.1⟩
      exact hu_ne (unique_neighbor_of_deg_eq_one G hdeg h1'.2.symm h2'.2.symm)
    have hM_disj : ∀ x, ¬ (x ∈ M₁ ∧ x ∈ M₂) := by
      intro x ⟨h1, h2⟩
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      have hdeg : H.degree x = 1 := (hw_leaf x).mpr ⟨(H.ne_of_adj h1'.2).symm, h1'.1⟩
      exact hw_ne (unique_neighbor_of_deg_eq_one H hdeg h1'.2.symm h2'.2.symm)
    have hL_cover : ∀ x : Fin m, x ≠ u₁ → x ≠ u₂ → x ∈ L₁ ∨ x ∈ L₂ := by
      intro x hx1 hx2
      obtain ⟨p⟩ := hG.connected x u₁
      cases p with
      | nil => exact (hx1 rfl).elim
      | @cons _ y _ hxy _ =>
        rcases hG_edges x y hxy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩
        · exact (hx1 h).elim
        · exact (hx2 h).elim
        · exact (hx1 h).elim
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx2, hxy.symm⟩)
        · exact (hx2 h).elim
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1, hxy.symm⟩)
    have hM_cover : ∀ x : Fin m, x ≠ w₁ → x ≠ w₂ → x ∈ M₁ ∨ x ∈ M₂ := by
      intro x hx1 hx2
      obtain ⟨p⟩ := hH.connected x w₁
      cases p with
      | nil => exact (hx1 rfl).elim
      | @cons _ y _ hxy _ =>
        have hdeg : H.degree x = 1 := (hw_leaf x).mpr ⟨hx1, hx2⟩
        by_cases hy1 : y = w₁
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx2, hy1 ▸ hxy.symm⟩)
        · by_cases hy2 : y = w₂
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1, hy2 ▸ hxy.symm⟩)
          · exact (not_adj_of_deg_eq_one_pair H hH.connected (by omega)
              hdeg ((hw_leaf y).mpr ⟨hy1, hy2⟩) hxy).elim
    let f₁ : L₁ ≃ M₁ := Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe]; exact hG_c1.trans (by rw [hd1, ← hw_c1]))
    let f₂ : L₂ ≃ M₂ := Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe]; exact hG_c2.trans (by rw [hd2, ← hw_c2]))
    let toFun (x : Fin m) : Fin m :=
      if h1 : x = u₁ then w₁
      else if h2 : x = u₂ then w₂
      else if hL1 : x ∈ L₁ then (f₁ ⟨x, hL1⟩).val
      else (f₂ ⟨x, (hL_cover x h1 h2).resolve_left hL1⟩).val
    let invFun (y : Fin m) : Fin m :=
      if h1 : y = w₁ then u₁
      else if h2 : y = w₂ then u₂
      else if hM1 : y ∈ M₁ then (f₁.symm ⟨y, hM1⟩).val
      else (f₂.symm ⟨y, (hM_cover y h1 h2).resolve_left hM1⟩).val
    have hL1_ne : ∀ {x} (h : x ∈ L₁), x ≠ u₁ ∧ x ≠ u₂ := fun h =>
      ⟨(G.ne_of_adj (Finset.mem_filter.mp h).2.2).symm, (Finset.mem_filter.mp h).2.1⟩
    have hL2_ne : ∀ {x} (h : x ∈ L₂), x ≠ u₁ ∧ x ≠ u₂ := fun h =>
      ⟨(Finset.mem_filter.mp h).2.1, (G.ne_of_adj (Finset.mem_filter.mp h).2.2).symm⟩
    have hM1_ne : ∀ {y} (h : y ∈ M₁), y ≠ w₁ ∧ y ≠ w₂ := fun h =>
      ⟨(H.ne_of_adj (Finset.mem_filter.mp h).2.2).symm, (Finset.mem_filter.mp h).2.1⟩
    have hM2_ne : ∀ {y} (h : y ∈ M₂), y ≠ w₁ ∧ y ≠ w₂ := fun h =>
      ⟨(Finset.mem_filter.mp h).2.1, (H.ne_of_adj (Finset.mem_filter.mp h).2.2).symm⟩
    have hto_u1 : toFun u₁ = w₁ := by simp [toFun]
    have hto_u2 : toFun u₂ = w₂ := by simp [toFun, hu_ne.symm]
    have hto_L1 {x} (h : x ∈ L₁) : toFun x = (f₁ ⟨x, h⟩).val := by
      have ⟨h1, h2⟩ := hL1_ne h
      simp [toFun, h1, h2, h]
    have hto_L2 {x} (h : x ∈ L₂) : toFun x = (f₂ ⟨x, h⟩).val := by
      have ⟨h1, h2⟩ := hL2_ne h
      have hnot : x ∉ L₁ := fun h' => hL_disj x ⟨h', h⟩
      simp [toFun, h1, h2, hnot]
    have hinv_w1 : invFun w₁ = u₁ := by simp [invFun]
    have hinv_w2 : invFun w₂ = u₂ := by simp [invFun, hw_ne.symm]
    have hinv_M1 {y} (h : y ∈ M₁) : invFun y = (f₁.symm ⟨y, h⟩).val := by
      have ⟨h1, h2⟩ := hM1_ne h
      simp [invFun, h1, h2, h]
    have hinv_M2 {y} (h : y ∈ M₂) : invFun y = (f₂.symm ⟨y, h⟩).val := by
      have ⟨h1, h2⟩ := hM2_ne h
      have hnot : y ∉ M₁ := fun h' => hM_disj y ⟨h', h⟩
      simp [invFun, h1, h2, hnot]
    let e : Fin m ≃ Fin m :=
      { toFun := toFun
        invFun := invFun
        left_inv := by
          intro x
          by_cases h1 : x = u₁
          · rw [h1, hto_u1, hinv_w1]
          · by_cases h2 : x = u₂
            · rw [h2, hto_u2, hinv_w2]
            · rcases hL_cover x h1 h2 with hx | hx
              · rw [hto_L1 hx, hinv_M1 (f₁ ⟨x, hx⟩).property]
                simp
              · rw [hto_L2 hx, hinv_M2 (f₂ ⟨x, hx⟩).property]
                simp
        right_inv := by
          intro y
          by_cases h1 : y = w₁
          · rw [h1, hinv_w1, hto_u1]
          · by_cases h2 : y = w₂
            · rw [h2, hinv_w2, hto_u2]
            · rcases hM_cover y h1 h2 with hy | hy
              · rw [hinv_M1 hy, hto_L1 (f₁.symm ⟨y, hy⟩).property]
                simp
              · rw [hinv_M2 hy, hto_L2 (f₂.symm ⟨y, hy⟩).property]
                simp }
    refine iso_of_bijective_hom_to_tree_B e hG.connected hH ?_
    intro x y hxy
    change H.Adj (toFun x) (toFun y)
    rcases hG_edges x y hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩
    · rw [hto_u1, hto_u2]; exact hw_adj
    · rw [hto_u2, hto_u1]; exact hw_adj.symm
    · have hmem : y ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy, hxy⟩
      rw [hto_u1, hto_L1 hmem]
      exact (Finset.mem_filter.mp (f₁ ⟨y, hmem⟩).property).2.2
    · have hmem : x ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hxy.symm⟩
      rw [hto_u1, hto_L1 hmem]
      exact (Finset.mem_filter.mp (f₁ ⟨x, hmem⟩).property).2.2.symm
    · have hmem : y ∈ L₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy, hxy⟩
      rw [hto_u2, hto_L2 hmem]
      exact (Finset.mem_filter.mp (f₂ ⟨y, hmem⟩).property).2.2
    · have hmem : x ∈ L₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hxy.symm⟩
      rw [hto_u2, hto_L2 hmem]
      exact (Finset.mem_filter.mp (f₂ ⟨x, hmem⟩).property).2.2.symm
  rcases hd_match with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · exact build v₁ v₂ hv_ne hv_adj hH_leaf hH_c1 hH_c2 hd1 hd2
  · have hH_leaf' : ∀ x : Fin m, H.degree x = 1 ↔ x ≠ v₂ ∧ x ≠ v₁ := by
      intro x; rw [hH_leaf x, and_comm]
    exact build v₂ v₁ hv_ne.symm hv_adj.symm hH_leaf' hH_c2 hH_c1 hd1 hd2

/-- Equal stable principal specialization counts force equal order, leaf count,
and wedge count (sum of C(deg v, 2)) for every pair of finite trees. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    G.IsTree → H.IsTree →
    (∀ d : ℕ, principalCoeff G d = principalCoeff H d) →
    m = n ∧
      (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card =
        (Finset.univ.filter (fun w : Fin n => H.degree w = 1)).card ∧
      ∑ v : Fin m, (G.degree v).choose 2 = ∑ w : Fin n, (H.degree w).choose 2

/-- A tree of order at least 75 with a unique branching vertex (degree ≥ 3) is
determined up to isomorphism by its stable principal specialization counts. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    G.IsTree → H.IsTree → 75 ≤ m →
    (∃! c : Fin m, 3 ≤ G.degree c) →
    (∀ d : ℕ, principalCoeff G d = principalCoeff H d) →
    Nonempty (G ≃g H)

/-- A tree of order less than 75 with a unique branching vertex (degree ≥ 3) is
determined up to isomorphism by its stable principal specialization counts. -/
def H3 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    G.IsTree → H.IsTree → m < 75 →
    (∃! c : Fin m, 3 ≤ G.degree c) →
    (∀ d : ℕ, principalCoeff G d = principalCoeff H d) →
    Nonempty (G ≃g H)

/-- Pairs of trees each having at least two branching vertices (degree ≥ 3) and
at least three non-leaf vertices (excluding all paths, stars, double stars, and
all spiders) are distinguished by their stable principal specialization counts. -/
def H4 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    G.IsTree → H.IsTree →
    (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card + 3 ≤ m →
    (Finset.univ.filter (fun w : Fin n => H.degree w = 1)).card + 3 ≤ n →
    (∃ u v : Fin m, u ≠ v ∧ 3 ≤ G.degree u ∧ 3 ≤ G.degree v) →
    (∃ u v : Fin n, u ≠ v ∧ 3 ≤ H.degree u ∧ 3 ≤ H.degree v) →
    (∀ d : ℕ, principalCoeff G d = principalCoeff H d) →
    Nonempty (G ≃g H)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2403_19573.main := by
  intro hinv hlarge hsmall hres m n G H hG hH hcoeff
  obtain ⟨hmn, hL, hW⟩ := hinv m n G H hG hH hcoeff
  subst n
  by_cases hm3 : m ≤ 3
  · exact iso_of_card_le_three G H hG hH hm3
  have hm4 : 4 ≤ m := by omega
  have hLge2 : 2 ≤ (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card :=
    tree_leaf_card_ge_two G hG (by omega)
  have hLle : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card ≤ m - 1 := by
    have hlt : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card < m := by
      have hcard := Finset.card_le_univ (Finset.univ.filter (fun v : Fin m => G.degree v = 1))
      simp only [Fintype.card_fin] at hcard
      by_contra hge
      have heq : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp only [Fintype.card_fin]; omega)
      have hall : ∀ v : Fin m, G.degree v = 1 := fun v => by
        have hv : v ∈ Finset.univ.filter (fun v : Fin m => G.degree v = 1) := by
          rw [heq]; exact Finset.mem_univ v
        exact (Finset.mem_filter.mp hv).2
      have hsum : ∑ v : Fin m, G.degree v = m := by simp [hall]
      have hhand := G.sum_degrees_eq_twice_card_edges
      have hedge := hG.card_edgeFinset
      simp only [Fintype.card_fin] at hedge
      omega
    omega
  by_cases hL2 : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card = 2
  · exact iso_of_leaf_card_eq_two G H hG hH (by omega) hL2 (hL.symm.trans hL2)
  by_cases hL1 : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card = m - 1
  · exact iso_of_leaf_card_eq_sub_one G H hG hH (by omega) hL1 (hL.symm.trans hL1)
  by_cases hLsub2 : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card = m - 2
  · exact iso_of_leaf_card_eq_sub_two G H hG hH hm4 hLsub2 (hL.symm.trans hLsub2) hW
  have hLG_int : (Finset.univ.filter (fun v : Fin m => G.degree v = 1)).card + 3 ≤ m := by omega
  have hLH_int : (Finset.univ.filter (fun v : Fin m => H.degree v = 1)).card + 3 ≤ m := by omega
  have hG_branch : ∃ u : Fin m, 3 ≤ G.degree u :=
    exists_deg_ge_three_of_leaf_ge_three G hG (by omega) (by omega)
  have hH_branch : ∃ u : Fin m, 3 ≤ H.degree u :=
    exists_deg_ge_three_of_leaf_ge_three H hH (by omega) (by omega)
  by_cases hG1 : ∃! c : Fin m, 3 ≤ G.degree c
  · by_cases h75 : 75 ≤ m
    · exact hlarge m m G H hG hH h75 hG1 hcoeff
    · exact hsmall m m G H hG hH (by omega) hG1 hcoeff
  by_cases hH1 : ∃! c : Fin m, 3 ≤ H.degree c
  · by_cases h75 : 75 ≤ m
    · obtain ⟨e⟩ := hlarge m m H G hH hG h75 hH1 (fun d => (hcoeff d).symm)
      exact ⟨e.symm⟩
    · obtain ⟨e⟩ := hsmall m m H G hH hG (by omega) hH1 (fun d => (hcoeff d).symm)
      exact ⟨e.symm⟩
  have hG2 : ∃ u v : Fin m, u ≠ v ∧ 3 ≤ G.degree u ∧ 3 ≤ G.degree v := by
    obtain ⟨u, hu⟩ := hG_branch
    by_contra h
    push Not at h
    exact hG1 ⟨u, hu, fun v hv => by
      by_contra hvu
      have := h u v (Ne.symm hvu) hu
      omega⟩
  have hH2 : ∃ u v : Fin m, u ≠ v ∧ 3 ≤ H.degree u ∧ 3 ≤ H.degree v := by
    obtain ⟨u, hu⟩ := hH_branch
    by_contra h
    push Not at h
    exact hH1 ⟨u, hu, fun v hv => by
      by_contra hvu
      have := h u v (Ne.symm hvu) hu
      omega⟩
  exact hres m m G H hG hH hLG_int hLH_int hG2 hH2 hcoeff

end OMA.R_arxiv_2403_19573_R3
