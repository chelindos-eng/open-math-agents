import OMAStatements.S_opg_does_the_symmetric_chromatic_function_distinguish_trees
import Mathlib

-- Reduction opg-does-the-symmetric-chromatic-function-distinguish-trees.R2 of Does the chromatic symmetric function distinguish between trees?
-- Credit: @chelindos-eng
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of Stanley's tree conjecture: degree-square invariant and resolution of all trees of diameter ≤ 3

Unconditionally reduces `OMA.S_opg_does_the_symmetric_chromatic_function_distinguish_trees.main`
to non-double-star trees of order `≥ 5`:
1. Vertex-count invariance (`card_eq_of_chromSymCoeff_eq`) and resolution of `|V| ≤ 2`.
   -- Source: reductions/opg-does-the-symmetric-chromatic-function-distinguish-trees.R1.lean (via LTS Wiki)
2. Unique proper 2-coloring and bipartition-size invariance (`bipartition_sizes_eq`).
   -- Source: reductions/opg-does-the-symmetric-chromatic-function-distinguish-trees.R1.H2.R1.lean (@galkatz373, via LTS Wiki)
3. **Degree-square-sum invariance (`sum_deg_pred_sq_eq`):** evaluating `chromSymCoeff` at
   `d = (3, 1, ..., 1)` recovers the count of independent 3-subsets; since trees are triangle-free,
   double counting yields `|Indep₃(T)| + (n - 1)(n - 2) = C(n, 3) + ∑ v, C(deg v, 2)`, hence
   `∑ v, (T.degree v - 1)^2 = ∑ w, (T'.degree w - 1)^2`.
4. **Sharp convexity bound & complete resolution of all trees of diameter ≤ 3:**
   for any tree with bipartition `(A, B)` of sizes `(p, q)`,
   `∑ v, (T.degree v - 1)^2 ≤ (p - 1)^2 + (q - 1)^2`, with equality if and only if `T` is a
   star (`p = 1`) or double star `S_{p-1, q-1}` (`p ≥ 2`). Thus all trees of diameter ≤ 3
   (including all stars, all double stars, and all trees with `|V| ≤ 4`) are unconditionally resolved.
5. Splits the remaining non-double-star trees (`|V| ≥ 5`, `2 ≤ p ≤ q`, equal bipartitions, and
   equal `∑ (deg v - 1)^2 < (p - 1)^2 + (q - 1)^2`) into `5 ≤ |V| ≤ 29` (`H1`) and `30 ≤ |V|` (`H2`).
-/

namespace OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R2

open OMA.S_opg_does_the_symmetric_chromatic_function_distinguish_trees
open scoped Classical

-- Source: reductions/opg-does-the-symmetric-chromatic-function-distinguish-trees.R1.lean (via LTS Wiki)
private lemma card_eq_of_chromSymCoeff_eq {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (h : ∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) :
    Fintype.card V = Fintype.card W := by
  let n := Fintype.card V
  let d : ℕ →₀ ℕ := Finset.sum (Finset.range n) (fun i => Finsupp.single i 1)
  have hd_apply : ∀ i : ℕ, d i = if i < n then 1 else 0 := by
    intro i
    simp only [d, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    by_cases hi : i < n
    · rw [if_pos hi, Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
    · rw [if_neg hi, Finset.sum_eq_zero]
      intro b hb
      have hbn : b < n := Finset.mem_range.mp hb
      have hbi : b ≠ i := fun hEq => hi (hEq ▸ hbn)
      simp [hbi]
  let e : V ≃ Fin n := Fintype.equivFin V
  let f₀ : V → ℕ := fun v => (e v).1
  have hf₀_prop : (∀ u v, T.Adj u v → f₀ u ≠ f₀ v) ∧
      ∀ i : ℕ, (Finset.univ.filter fun v => f₀ v = i).card = d i := by
    constructor
    · intro u v huv hEq
      exact T.ne_of_adj huv (e.injective (Fin.ext hEq))
    · intro i
      rw [hd_apply]
      by_cases hi : i < n
      · rw [if_pos hi]
        have huniq : Finset.univ.filter (fun v => f₀ v = i) = {e.symm ⟨i, hi⟩} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f₀]
          constructor
          · intro hEq
            have : e v = ⟨i, hi⟩ := Fin.ext hEq
            rw [← this, e.symm_apply_apply]
          · intro hv
            rw [hv, e.apply_symm_apply]
        rw [huniq, Finset.card_singleton]
      · rw [if_neg hi, Finset.card_eq_zero]
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, f₀]
        intro hEq
        exact hi (hEq ▸ (e v).isLt)
  have hfin : ({f : V → ℕ | (∀ u v, T.Adj u v → f u ≠ f v) ∧
      ∀ i : ℕ, (Finset.univ.filter fun v => f v = i).card = d i}).Finite := by
    have hbox : (Set.pi Set.univ fun _ : V => Set.Iio n).Finite :=
      Set.Finite.pi fun _ => Set.finite_lt_nat n
    refine hbox.subset ?_
    rintro f ⟨_, hf⟩ v _
    show f v < n
    by_contra hge
    have hc := hf (f v)
    rw [hd_apply, if_neg hge, Finset.card_eq_zero] at hc
    have hmem : v ∈ Finset.univ.filter (fun x => f x = f v) := by simp
    rw [hc] at hmem
    exact Finset.notMem_empty v hmem
  have hpos : 0 < chromSymCoeff T d := by
    rw [chromSymCoeff, Set.ncard_pos hfin]
    exact ⟨f₀, hf₀_prop⟩
  rw [h d, chromSymCoeff] at hpos
  obtain ⟨f₁, _, hf₁⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  have hrange : ∀ w : W, f₁ w ∈ Finset.range n := by
    intro w
    rw [Finset.mem_range]
    by_contra hge
    have hc := hf₁ (f₁ w)
    rw [hd_apply, if_neg hge, Finset.card_eq_zero] at hc
    have hmem : w ∈ Finset.univ.filter (fun x => f₁ x = f₁ w) := by simp
    rw [hc] at hmem
    exact Finset.notMem_empty w hmem
  have hpart : Fintype.card W = ∑ i ∈ Finset.range n, (Finset.univ.filter fun w => f₁ w = i).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun w _ => hrange w)
  rw [hpart]
  have hsum1 : ∑ i ∈ Finset.range n, (Finset.univ.filter fun w => f₁ w = i).card =
      ∑ _i ∈ Finset.range n, 1 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hf₁ i, hd_apply, if_pos (Finset.mem_range.mp hi)]
  rw [hsum1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma tree_iso_of_card_eq_one {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hV : Fintype.card V = 1) (hW : Fintype.card W = 1) : Nonempty (T ≃g T') := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  refine ⟨{ toEquiv := Fintype.equivOfCardEq (by omega), map_rel_iff' := ?_ }⟩
  intro a b
  have hab : a = b := Subsingleton.elim a b
  subst hab
  simp

-- Source: reductions/opg-does-the-symmetric-chromatic-function-distinguish-trees.R1.H2.R1.lean (@galkatz373, via LTS Wiki)
private theorem exists_two_coloring_of_tree {V : Type} {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ c : V → Bool, ∀ u v : V, T.Adj u v → c u ≠ c v := by
  obtain ⟨r⟩ := hT.connected.nonempty
  have hpath : ∀ v : V, ∃ p : T.Walk r v, p.IsPath := fun v =>
    let ⟨p, hp, _⟩ := hT.existsUnique_path r v; ⟨p, hp⟩
  choose P hP using hpath
  have huniq : ∀ {v : V} (q : T.Walk r v), q.IsPath → q = P v := by
    intro v q hq
    obtain ⟨_, _, hu⟩ := hT.existsUnique_path r v
    exact (hu q hq).trans (hu (P v) (hP v)).symm
  refine ⟨fun v => decide (Odd (P v).length), fun u v huv => ?_⟩
  have hdiff : (P v).length = (P u).length + 1 ∨ (P u).length = (P v).length + 1 := by
    by_cases hv : v ∈ (P u).support
    · have htake : (P u).takeUntil v hv = P v := huniq _ ((hP u).takeUntil hv)
      have hu_not_v : u ∉ (P v).support := by
        rw [← htake]
        intro hu_mem
        have hspec := SimpleGraph.Walk.take_spec (P u) hv
        have hnd := (hP u).support_nodup
        rw [← hspec, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
        have hu_tail : u ∈ ((P u).dropUntil v hv).support.tail := by
          cases hd : (P u).dropUntil v hv with
          | nil => exact absurd rfl huv.ne.symm
          | cons _ q =>
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact q.end_mem_support
        exact hnd.2.2 u hu_mem u hu_tail rfl
      let q : T.Walk r u := (P v).append (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil)
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.nodup_append, List.nodup_singleton, List.mem_singleton]
        exact ⟨(hP v).support_nodup, trivial, fun x hx y hy heq => hu_not_v (hy ▸ heq ▸ hx)⟩
      have hq_eq : q = P u := huniq q hq_path
      right
      rw [← hq_eq]
      simp [q, SimpleGraph.Walk.length_append]
    · let q : T.Walk r v := (P u).append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.nodup_append, List.nodup_singleton, List.mem_singleton]
        exact ⟨(hP u).support_nodup, trivial, fun x hx y hy heq => hv (hy ▸ heq ▸ hx)⟩
      have hq_eq : q = P v := huniq q hq_path
      left
      rw [← hq_eq]
      simp [q, SimpleGraph.Walk.length_append]
  dsimp only
  rcases hdiff with h | h
  · rw [h]; intro heq
    have hiff : Odd ((P u).length + 1) ↔ Odd (P u).length := by
      simpa using (decide_eq_decide.mp heq.symm)
    rcases Nat.even_or_odd (P u).length with ⟨k, hk⟩ | ⟨k, hk⟩
    · have := hiff.mp ⟨k, by omega⟩; obtain ⟨m, hm⟩ := this; omega
    · have := hiff.mpr ⟨k, hk⟩; obtain ⟨m, hm⟩ := this; omega
  · rw [h]; intro heq
    have hiff : Odd ((P v).length + 1) ↔ Odd (P v).length := by
      simpa using (decide_eq_decide.mp heq)
    rcases Nat.even_or_odd (P v).length with ⟨k, hk⟩ | ⟨k, hk⟩
    · have := hiff.mp ⟨k, by omega⟩; obtain ⟨m, hm⟩ := this; omega
    · have := hiff.mpr ⟨k, hk⟩; obtain ⟨m, hm⟩ := this; omega

-- Source: reductions/opg-does-the-symmetric-chromatic-function-distinguish-trees.R1.H2.R1.lean (@galkatz373, via LTS Wiki)
private theorem two_coloring_unique {V : Type} {T : SimpleGraph V} (hc : T.Connected)
    (c₁ c₂ : V → Bool)
    (h₁ : ∀ u v : V, T.Adj u v → c₁ u ≠ c₁ v)
    (h₂ : ∀ u v : V, T.Adj u v → c₂ u ≠ c₂ v) :
    c₁ = c₂ ∨ c₁ = fun v => !(c₂ v) := by
  obtain ⟨r⟩ := hc.nonempty
  have hwalk : ∀ {x y : V} (p : T.Walk x y),
      (c₁ x = c₂ x → c₁ y = c₂ y) ∧ (c₁ x = !(c₂ x) → c₁ y = !(c₂ y)) := by
    intro x y p
    induction p with
    | nil => exact ⟨id, id⟩
    | @cons a b d hab q ih =>
      have ha1 := h₁ a b hab
      have ha2 := h₂ a b hab
      constructor
      · intro h
        apply ih.1
        cases h1a : c₁ a <;> cases h1b : c₁ b <;> cases h2a : c₂ a <;> cases h2b : c₂ b <;> simp_all
      · intro h
        apply ih.2
        cases h1a : c₁ a <;> cases h1b : c₁ b <;> cases h2a : c₂ a <;> cases h2b : c₂ b <;> simp_all
  by_cases hr : c₁ r = c₂ r
  · left; funext v; obtain ⟨p⟩ := hc.preconnected r v; exact (hwalk p).1 hr
  · right; funext v; obtain ⟨p⟩ := hc.preconnected r v
    have hr' : c₁ r = !(c₂ r) := by cases h1 : c₁ r <;> cases h2 : c₂ r <;> simp_all
    exact (hwalk p).2 hr'

-- Source: reductions/opg-does-the-symmetric-chromatic-function-distinguish-trees.R1.H2.R1.lean (@galkatz373, via LTS Wiki)
private theorem bipartition_sizes_eq {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hT' : T'.IsTree)
    (hcoeff : ∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d)
    (c : V → Bool) (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (c' : W → Bool) (hc' : ∀ u v, T'.Adj u v → c' u ≠ c' v) :
    let a := (Finset.univ.filter fun v => c v = false).card
    let b := (Finset.univ.filter fun v => c v = true).card
    let a' := (Finset.univ.filter fun w => c' w = false).card
    let b' := (Finset.univ.filter fun w => c' w = true).card
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  intro a b a' b'
  let d : ℕ →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have hd0 : d 0 = a := by simp [d]
  have hd1 : d 1 = b := by simp [d]
  have hd_ge2 : ∀ k : ℕ, 2 ≤ k → d k = 0 := by
    intro k hk
    simp only [d, Finsupp.add_apply, Finsupp.single_apply]
    have h0 : (0 : ℕ) ≠ k := by omega
    have h1 : (1 : ℕ) ≠ k := by omega
    simp [h0, h1]
  let f₀ : V → ℕ := fun v => if c v then 1 else 0
  have hf₀ : (∀ u v, T.Adj u v → f₀ u ≠ f₀ v) ∧
      ∀ i : ℕ, (Finset.univ.filter fun v => f₀ v = i).card = d i := by
    constructor
    · intro u v huv heq
      have hne := hc u v huv
      dsimp only [f₀] at heq
      cases hcu : c u <;> cases hcv : c v <;> simp_all
    · intro i
      by_cases hi0 : i = 0
      · subst hi0; rw [hd0]
        congr 1; ext v; simp [f₀]
      · by_cases hi1 : i = 1
        · subst hi1; rw [hd1]
          congr 1; ext v; simp [f₀]
        · rw [hd_ge2 i (by omega), Finset.card_eq_zero]
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, f₀]
          cases c v <;> simp [Ne.symm hi0, Ne.symm hi1]
  have hfin : ({f : V → ℕ | (∀ u v, T.Adj u v → f u ≠ f v) ∧
      ∀ i : ℕ, (Finset.univ.filter fun v => f v = i).card = d i}).Finite := by
    have hbox : (Set.pi Set.univ fun _ : V => Set.Iio 2).Finite :=
      Set.Finite.pi fun _ => Set.finite_lt_nat 2
    refine hbox.subset ?_
    rintro f ⟨_, hf⟩ v _
    show f v < 2
    by_contra hge
    have hc_fv := hf (f v)
    rw [hd_ge2 (f v) (by omega), Finset.card_eq_zero] at hc_fv
    have hmem : v ∈ Finset.univ.filter (fun x => f x = f v) := by simp
    rw [hc_fv] at hmem
    exact Finset.notMem_empty v hmem
  have hpos : 0 < chromSymCoeff T d := by
    rw [chromSymCoeff, Set.ncard_pos hfin]
    exact ⟨f₀, hf₀⟩
  rw [hcoeff d, chromSymCoeff] at hpos
  obtain ⟨f₁, hf₁_prop, hf₁_card⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  have hf₁_lt2 : ∀ w : W, f₁ w < 2 := by
    intro w
    by_contra hge
    have hc_fw := hf₁_card (f₁ w)
    rw [hd_ge2 (f₁ w) (by omega), Finset.card_eq_zero] at hc_fw
    have hmem : w ∈ Finset.univ.filter (fun x => f₁ x = f₁ w) := by simp
    rw [hc_fw] at hmem
    exact Finset.notMem_empty w hmem
  let c₁ : W → Bool := fun w => decide (f₁ w = 1)
  have hc₁ : ∀ u v, T'.Adj u v → c₁ u ≠ c₁ v := by
    intro u v huv heq
    have hne := hf₁_prop u v huv
    have hu := hf₁_lt2 u
    have hv := hf₁_lt2 v
    dsimp only [c₁] at heq
    have hiff := decide_eq_decide.mp heq
    omega
  have hc₁_a : (Finset.univ.filter fun w => c₁ w = false).card = a := by
    rw [← hd0, ← hf₁_card 0]
    congr 1; ext w
    have hw := hf₁_lt2 w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₁, decide_eq_false_iff_not]
    omega
  have hc₁_b : (Finset.univ.filter fun w => c₁ w = true).card = b := by
    rw [← hd1, ← hf₁_card 1]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₁, decide_eq_true_eq]
  rcases two_coloring_unique hT'.connected c₁ c' hc₁ hc' with rfl | hflip
  · left; exact ⟨hc₁_a.symm, hc₁_b.symm⟩
  · right
    have ha_eq : (Finset.univ.filter fun w => c₁ w = false) =
        Finset.univ.filter fun w => c' w = true := by
      ext w; rw [hflip]; simp
    have hb_eq : (Finset.univ.filter fun w => c₁ w = true) =
        Finset.univ.filter fun w => c' w = false := by
      ext w; rw [hflip]; simp
    exact ⟨hc₁_a ▸ congrArg Finset.card ha_eq, hc₁_b ▸ congrArg Finset.card hb_eq⟩

-- Source: reductions/opg-does-the-symmetric-chromatic-function-distinguish-trees.R1.H2.R1.lean (@galkatz373, via LTS Wiki)
private theorem card_false_add_card_true {α : Type} [Fintype α] (f : α → Bool) :
    (Finset.univ.filter fun x => f x = false).card +
      (Finset.univ.filter fun x => f x = true).card = Fintype.card α := by
  rw [← Finset.card_union_of_disjoint]
  · rw [show (Finset.univ.filter fun x => f x = false) ∪ (Finset.univ.filter fun x => f x = true) =
        Finset.univ by ext x; cases f x <;> simp]
    exact Finset.card_univ
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    rw [hx1] at hx2
    exact Bool.false_ne_true hx2

private lemma one_le_degree_of_tree {V : Type} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card V) (v : V) : 1 ≤ T.degree v := by
  have hother : ∃ w : V, w ≠ v := by
    by_contra h; push Not at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => (h x).trans (h y).symm
    omega
  obtain ⟨w, hw⟩ := hother
  obtain ⟨p⟩ := hT.connected.preconnected v w
  cases p with
  | nil => exact absurd rfl hw.symm
  | @cons _ x _ hvx _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.pos_of_ne_zero (Finset.card_ne_zero.mpr ⟨x, by simpa using hvx⟩)

private lemma chromSymCoeff_indep3_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    (n : ℕ) (hn : Fintype.card V = n) (h3 : 3 ≤ n) :
    let d : ℕ →₀ ℕ := Finsupp.single 0 3 +
      Finset.sum (Finset.Icc 1 (n - 3)) (fun i => Finsupp.single i 1)
    chromSymCoeff G d =
      ((Finset.univ.powersetCard 3).filter fun S : Finset V =>
        ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v).card * Nat.factorial (n - 3) := by
  intro d
  have hd0 : d 0 = 3 := by
    simp only [d, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    have : ∑ i ∈ Finset.Icc 1 (n - 3), (if i = 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := (Finset.mem_Icc.mp hi).1
        simp [show i ≠ 0 by omega]
    rw [this]; simp
  have hd_mid : ∀ i : ℕ, 1 ≤ i → i ≤ n - 3 → d i = 1 := by
    intro i hi1 hi2
    simp only [d, Finsupp.add_apply, Finsupp.single_apply, if_neg (show 0 ≠ i by omega),
      zero_add, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi]
    · intro hni; exact absurd (Finset.mem_Icc.mpr ⟨hi1, hi2⟩) hni
  have hd_hi : ∀ i : ℕ, n - 2 ≤ i → d i = 0 := by
    intro i hi
    simp only [d, Finsupp.add_apply, Finsupp.single_apply, if_neg (show 0 ≠ i by omega),
      zero_add, Finsupp.coe_finsetSum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun b hb => by
      have := (Finset.mem_Icc.mp hb).2
      simp [show b ≠ i by omega]
  let Indep3 := {S : Finset V // S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v}
  let Col3 := {f : V → ℕ // (∀ u v, G.Adj u v → f u ≠ f v) ∧
    ∀ i : ℕ, (Finset.univ.filter fun v => f v = i).card = d i}
  let target := Σ S : Indep3, {v : V // v ∉ S.1} ≃ Fin (n - 3)
  have hS_compl_card : ∀ S : Indep3, Fintype.card {v : V // v ∉ S.1} = n - 3 := by
    intro S
    rw [Fintype.card_subtype_compl, hn, Fintype.card_coe, S.2.1]
  have hf_bound : ∀ f : Col3, ∀ v : V, f.1 v ≤ n - 3 := by
    intro f v
    by_contra hgt
    have hc := f.2.2 (f.1 v)
    rw [hd_hi (f.1 v) (by omega), Finset.card_eq_zero] at hc
    have hmem : v ∈ Finset.univ.filter (fun x => f.1 x = f.1 v) := by simp
    rw [hc] at hmem
    exact Finset.notMem_empty v hmem
  let toF : Col3 → target := fun f =>
    let S : Indep3 := ⟨Finset.univ.filter fun v => f.1 v = 0, by
      refine ⟨(f.2.2 0).trans hd0, ?_⟩
      intro u hu v hv huv
      have hu0 : f.1 u = 0 := (Finset.mem_filter.mp hu).2
      have hv0 : f.1 v = 0 := (Finset.mem_filter.mp hv).2
      exact f.2.1 u v huv (hu0.trans hv0.symm)⟩
    let g : {v : V // v ∉ S.1} → Fin (n - 3) := fun v =>
      ⟨f.1 v.1 - 1, by
        have hv0 : f.1 v.1 ≠ 0 := fun h => v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hvb := hf_bound f v.1
        omega⟩
    have hg_inj : Function.Injective g := by
      intro u v huv
      have hfu : f.1 u.1 ≠ 0 := fun h => u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hfv : f.1 v.1 ≠ 0 := fun h => v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hsub : f.1 u.1 - 1 = f.1 v.1 - 1 := congrArg Fin.val huv
      have hEq : f.1 u.1 = f.1 v.1 := by omega
      have hcard1 : (Finset.univ.filter fun x => f.1 x = f.1 u.1).card = 1 :=
        (f.2.2 (f.1 u.1)).trans (hd_mid (f.1 u.1) (by omega) (hf_bound f u.1))
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      have huw : u.1 = w := by
        have : u.1 ∈ Finset.univ.filter (fun x => f.1 x = f.1 u.1) := by simp
        rw [hw] at this; exact Finset.mem_singleton.mp this
      have hvw : v.1 = w := by
        have : v.1 ∈ Finset.univ.filter (fun x => f.1 x = f.1 u.1) := by simp [hEq]
        rw [hw] at this; exact Finset.mem_singleton.mp this
      exact Subtype.ext (huw.trans hvw.symm)
    have hg_surj : Function.Surjective g := by
      intro k
      have hcard1 : (Finset.univ.filter fun x => f.1 x = k.1 + 1).card = 1 :=
        (f.2.2 (k.1 + 1)).trans (hd_mid (k.1 + 1) (by omega) (by have := k.isLt; omega))
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (hcard1 ▸ Nat.one_pos)
      have hfv : f.1 v = k.1 + 1 := (Finset.mem_filter.mp hv).2
      have hnotS : v ∉ S.1 := fun h => by
        have : f.1 v = 0 := (Finset.mem_filter.mp h).2; omega
      exact ⟨⟨v, hnotS⟩, Fin.ext (by simp [g, hfv])⟩
    ⟨S, Equiv.ofBijective g ⟨hg_inj, hg_surj⟩⟩
  let fromF : target → Col3 := fun ⟨S, e⟩ =>
    let f : V → ℕ := fun v => if hv : v ∈ S.1 then 0 else (e ⟨v, hv⟩).1 + 1
    ⟨f, by
      constructor
      · intro u v huv heq
        by_cases hu : u ∈ S.1 <;> by_cases hv : v ∈ S.1
        · exact S.2.2 u hu v hv huv
        · simp [f, hu, hv] at heq
        · simp [f, hu, hv] at heq
        · simp only [f, dif_neg hu, dif_neg hv, Nat.add_right_cancel_iff] at heq
          have : (⟨u, hu⟩ : {x : V // x ∉ S.1}) = ⟨v, hv⟩ := e.injective (Fin.ext heq)
          exact G.ne_of_adj huv (congrArg Subtype.val this)
      · intro i
        by_cases hi0 : i = 0
        · subst hi0; rw [hd0]
          have hfilt : (Finset.univ.filter fun v => f v = 0) = S.1 := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
            by_cases hv : v ∈ S.1 <;> simp [hv]
          rw [hfilt, S.2.1]
        · by_cases hile : i ≤ n - 3
          · rw [hd_mid i (by omega) hile]
            let w := e.symm ⟨i - 1, by omega⟩
            have hfilt : (Finset.univ.filter fun v => f v = i) = {w.1} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
              constructor
              · intro hv
                by_cases hmem : v ∈ S.1
                · simp [hmem, Ne.symm hi0] at hv
                · simp only [dif_neg hmem] at hv
                  have hev : e ⟨v, hmem⟩ = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  have : (⟨v, hmem⟩ : {x : V // x ∉ S.1}) = w := by
                    simp [w, ← hev]
                  exact congrArg Subtype.val this
              · intro hv
                subst hv
                rw [dif_neg w.2]
                simp [w]; omega
            rw [hfilt, Finset.card_singleton]
          · rw [hd_hi i (by omega), Finset.card_eq_zero]
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, f]
            by_cases hv : v ∈ S.1
            · simp [hv, Ne.symm hi0]
            · simp only [dif_neg hv]
              have := (e ⟨v, hv⟩).isLt
              omega⟩
  have hEqv : Col3 ≃ target :=
    { toFun := toF
      invFun := fromF
      left_inv := fun f => by
        apply Subtype.ext; funext v
        dsimp only [toF, fromF]
        by_cases hv : f.1 v = 0
        · have hmem : v ∈ Finset.univ.filter (fun x => f.1 x = 0) := by simp [hv]
          simp [hmem, hv]
        · have hnot : v ∉ Finset.univ.filter (fun x => f.1 x = 0) := by simp [hv]
          simp only [dif_neg hnot]
          change f.1 v - 1 + 1 = f.1 v
          omega
      right_inv := fun ⟨S, e⟩ => by
        have hS_eq : (toF (fromF ⟨S, e⟩)).1 = S := by
          apply Subtype.ext; ext v
          simp only [toF, fromF, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hv : v ∈ S.1 <;> simp [hv]
        refine Sigma.ext hS_eq ?_
        have hcast : ∀ (S₁ S₂ : Indep3) (h : S₁ = S₂)
            (e₁ : {x : V // x ∉ S₁.1} ≃ Fin (n - 3)) (e₂ : {x : V // x ∉ S₂.1} ≃ Fin (n - 3)),
            (∀ (v : V) (hv₁ : v ∉ S₁.1) (hv₂ : v ∉ S₂.1), e₁ ⟨v, hv₁⟩ = e₂ ⟨v, hv₂⟩) →
            HEq e₁ e₂ := by
          intro S₁ S₂ h e₁ e₂ hval; subst h
          exact heq_of_eq (Equiv.ext fun ⟨v, hv⟩ => hval v hv hv)
        refine hcast _ _ hS_eq _ _ fun v hv₁ hv₂ => ?_
        apply Fin.ext
        change (if h : v ∈ S.1 then 0 else (e ⟨v, h⟩).1 + 1) - 1 = (e ⟨v, hv₂⟩).1
        rw [dif_neg hv₂]
        omega }
  let hFintypeCol3 : Fintype Col3 := Fintype.ofEquiv target hEqv.symm
  have hcard_eq : chromSymCoeff G d = @Fintype.card Col3 hFintypeCol3 := by
    unfold chromSymCoeff
    rw [← Nat.card_coe_set_eq, ← @Nat.card_eq_fintype_card Col3 hFintypeCol3]
    rfl
  rw [hcard_eq, @Fintype.card_congr Col3 target hFintypeCol3 _ hEqv, Fintype.card_sigma]
  have hfac : ∀ S : Indep3,
      Fintype.card ({v : V // v ∉ S.1} ≃ Fin (n - 3)) = Nat.factorial (n - 3) := by
    intro S
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [hS_compl_card S, Fintype.card_fin])),
      hS_compl_card S]
  simp_rw [hfac]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  rw [Fintype.card_subtype]
  congr 1; ext S
  simp [Finset.mem_powersetCard]

private lemma edgesIn_card_le_two {V : Type} [Fintype V] {T : SimpleGraph V}
    (c : V → Bool) (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (S : Finset V) (hS : S.card = 3) :
    (T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card ≤ 2 := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hS
  have hsub : (T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ ({a, b, d} : Finset V)) ⊆
      {s(a, b), s(a, d), s(b, d)} := by
    intro e he
    have heS : ∀ v ∈ e, v ∈ ({a, b, d} : Finset V) := (Finset.mem_filter.mp he).2
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hx := heS x (Sym2.mem_mk_left x y)
      have hy := heS y (Sym2.mem_mk_right x y)
      have hne : x ≠ y := T.ne_of_adj (by simpa using (Finset.mem_filter.mp he).1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Sym2.eq_swap)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact absurd rfl hne
  by_contra hgt
  have hcard3 : ({s(a, b), s(a, d), s(b, d)} : Finset (Sym2 V)).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
      (by simp)))
  have hEq : (T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ ({a, b, d} : Finset V)) =
      {s(a, b), s(a, d), s(b, d)} :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hab_adj : T.Adj a b := by
    have : s(a, b) ∈ T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ ({a, b, d} : Finset V) := by
      rw [hEq]; simp
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp this).1
  have had_adj : T.Adj a d := by
    have : s(a, d) ∈ T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ ({a, b, d} : Finset V) := by
      rw [hEq]; simp
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp this).1
  have hbd_adj : T.Adj b d := by
    have : s(b, d) ∈ T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ ({a, b, d} : Finset V) := by
      rw [hEq]; simp
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp this).1
  have h1 := hc a b hab_adj
  have h2 := hc a d had_adj
  have h3 := hc b d hbd_adj
  cases hca : c a <;> cases hcb : c b <;> cases hcd : c d <;> simp_all

private lemma sum_edgesIn_eq {V : Type} [Fintype V] (T : SimpleGraph V) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard 3,
      (T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card =
      T.edgeFinset.card * (Fintype.card V - 2) := by
  have hswap :
      ∑ S ∈ (Finset.univ : Finset V).powersetCard 3,
        (T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card =
      ∑ e ∈ T.edgeFinset,
        ((Finset.univ : Finset V).powersetCard 3 |>.filter fun S => ∀ v ∈ e, v ∈ S).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  have heach : ∀ e ∈ T.edgeFinset,
      ((Finset.univ : Finset V).powersetCard 3 |>.filter fun S => ∀ v ∈ e, v ∈ S).card =
        Fintype.card V - 2 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : u ≠ v := T.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
      have hcard_rest : ((Finset.univ.erase u).erase v).card = Fintype.card V - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        omega
      rw [← hcard_rest]
      symm
      refine Finset.card_bij (fun w _ => insert u (insert v {w})) ?_ ?_ ?_
      · intro w hw
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]),
            Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
        · intro x hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
      · intro w₁ hw₁ w₂ hw₂ hEq
        have h1v : w₁ ≠ v := (Finset.mem_erase.mp hw₁).1
        have h1u : w₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).1
        have hmem : w₁ ∈ insert u (insert v ({w₂} : Finset V)) := by rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact absurd rfl h1u
        · exact absurd rfl h1v
        · rfl
      · intro S hS
        have hSm := Finset.mem_filter.mp hS
        have hS3 : S.card = 3 := (Finset.mem_powersetCard.mp hSm.1).2
        have huS : u ∈ S := hSm.2 u (Sym2.mem_mk_left u v)
        have hvS : v ∈ S := hSm.2 v (Sym2.mem_mk_right u v)
        have hcard1 : ((S.erase u).erase v).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvS⟩),
            Finset.card_erase_of_mem huS, hS3]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
        have hw_mem : w ∈ (S.erase u).erase v := by rw [hw]; simp
        have hwv : w ≠ v := (Finset.mem_erase.mp hw_mem).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
        have hwS : w ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).2
        refine ⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩, ?_⟩
        exact Finset.eq_of_subset_of_card_le
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption)
          (by rw [hS3, Finset.card_insert_of_notMem (by simp [huv, hwu.symm]),
              Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton])
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]

private lemma sum_edgesIn_choose_two_eq {V : Type} [Fintype V] (T : SimpleGraph V)
    (c : V → Bool) (hc : ∀ u v, T.Adj u v → c u ≠ c v) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard 3,
      ((T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card).choose 2 =
      ∑ v : V, (T.degree v).choose 2 := by
  have hL :
      ∑ S ∈ (Finset.univ : Finset V).powersetCard 3,
        ((T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card).choose 2 =
      (Finset.univ.powersetCard 3 |>.filter fun S =>
        (T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card = 2).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hle := edgesIn_card_le_two c hc S (Finset.mem_powersetCard.mp hS).2
    interval_cases h : (T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card <;> simp
  have hR :
      ∑ v : V, (T.degree v).choose 2 =
      ((Finset.univ : Finset V).sigma fun v => (T.neighborFinset v).powersetCard 2).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
  rw [hL, hR]
  symm
  refine Finset.card_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_
  · rintro ⟨v, P⟩ hp
    have hP := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP.2
    have hvx : T.Adj v x := by
      have : x ∈ T.neighborFinset v := hP.1 (by simp)
      exact (SimpleGraph.mem_neighborFinset T v x).mp this
    have hvy : T.Adj v y := by
      have : y ∈ T.neighborFinset v := hP.1 (by simp)
      exact (SimpleGraph.mem_neighborFinset T v y).mp this
    have hvx_ne : v ≠ x := T.ne_of_adj hvx
    have hvy_ne : v ≠ y := T.ne_of_adj hvy
    have hnot_xy : ¬ T.Adj x y := fun h => by
      have h1 := hc v x hvx; have h2 := hc v y hvy; have h3 := hc x y h
      cases hcv : c v <;> cases hcx : c x <;> cases hcy : c y <;> simp_all
    have hcard3 : (insert v ({x, y} : Finset V)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hvx_ne, hvy_ne]), Finset.card_pair hxy]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩, ?_⟩
    have hEq : (T.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ insert v ({x, y} : Finset V)) =
        {s(v, x), s(v, y)} := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_insert,
          Finset.mem_singleton, Sym2.mem_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk]
        constructor
        · rintro ⟨hab, hmem⟩
          have ha := hmem a (Or.inl rfl)
          have hb := hmem b (Or.inr rfl)
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact absurd rfl (T.ne_of_adj hab)
          · left; left; exact ⟨rfl, rfl⟩
          · right; left; exact ⟨rfl, rfl⟩
          · left; right; exact ⟨rfl, rfl⟩
          · exact absurd rfl (T.ne_of_adj hab)
          · exact absurd hab hnot_xy
          · right; right; exact ⟨rfl, rfl⟩
          · exact absurd hab.symm hnot_xy
          · exact absurd rfl (T.ne_of_adj hab)
        · rintro ((⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩))
          · rw [ha, hb]; exact ⟨hvx, fun w hw => by rcases hw with rfl | rfl <;> simp⟩
          · rw [ha, hb]; exact ⟨hvx.symm, fun w hw => by rcases hw with rfl | rfl <;> simp⟩
          · rw [ha, hb]; exact ⟨hvy, fun w hw => by rcases hw with rfl | rfl <;> simp⟩
          · rw [ha, hb]; exact ⟨hvy.symm, fun w hw => by rcases hw with rfl | rfl <;> simp⟩
    rw [hEq, Finset.card_pair]
    intro hsym
    have := Sym2.eq_iff.mp hsym
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · exact hxy h
    · exact hvy_ne h
  · -- injectivity
    rintro ⟨v₁, P₁⟩ hp₁ ⟨v₂, P₂⟩ hp₂ hEq
    have hP₁ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₁).2
    have hP₂ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₂).2
    obtain ⟨x₁, y₁, hx₁y₁, rfl⟩ := Finset.card_eq_two.mp hP₁.2
    obtain ⟨x₂, y₂, hx₂y₂, rfl⟩ := Finset.card_eq_two.mp hP₂.2
    have hv₁x : T.Adj v₁ x₁ := (SimpleGraph.mem_neighborFinset T v₁ x₁).mp (hP₁.1 (by simp))
    have hv₁y : T.Adj v₁ y₁ := (SimpleGraph.mem_neighborFinset T v₁ y₁).mp (hP₁.1 (by simp))
    have hv₂x : T.Adj v₂ x₂ := (SimpleGraph.mem_neighborFinset T v₂ x₂).mp (hP₂.1 (by simp))
    have hv₂y : T.Adj v₂ y₂ := (SimpleGraph.mem_neighborFinset T v₂ y₂).mp (hP₂.1 (by simp))
    have hcx₁ : c x₁ = c y₁ := by
      have h1 := hc v₁ x₁ hv₁x; have h2 := hc v₁ y₁ hv₁y
      cases hcv : c v₁ <;> cases hcx : c x₁ <;> cases hcy : c y₁ <;> simp_all
    have hcx₂ : c x₂ = c y₂ := by
      have h1 := hc v₂ x₂ hv₂x; have h2 := hc v₂ y₂ hv₂y
      cases hcv : c v₂ <;> cases hcx : c x₂ <;> cases hcy : c y₂ <;> simp_all
    have hv_eq : v₁ = v₂ := by
      have hv₁_mem : v₁ ∈ insert v₂ ({x₂, y₂} : Finset V) := hEq ▸ Finset.mem_insert_self v₁ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_mem
      rcases hv₁_mem with h | h | h
      · exact h
      · exfalso
        have hx₂_eq : x₂ = v₁ := h.symm
        have hx₁_mem : x₁ ∈ insert v₂ ({x₂, y₂} : Finset V) := hEq ▸ by simp
        have hy₁_mem : y₁ ∈ insert v₂ ({x₂, y₂} : Finset V) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem hy₁_mem
        have hc1 := hc v₁ x₁ hv₁x
        have hc2 := hc v₁ y₁ hv₁y
        have hcv₂ : c v₂ ≠ c v₁ := hx₂_eq ▸ hc v₂ x₂ hv₂x
        have hcy₂ : c y₂ = c v₁ := hx₂_eq ▸ hcx₂.symm
        have hx₁_eq : x₁ = v₂ := by
          rcases hx₁_mem with hx | hx | hx
          · exact hx
          · exact absurd (hx.trans h.symm) (T.ne_of_adj hv₁x).symm
          · exact absurd (hx ▸ hcy₂) hc1.symm
        have hy₁_eq : y₁ = v₂ := by
          rcases hy₁_mem with hy | hy | hy
          · exact hy
          · exact absurd (hy.trans h.symm) (T.ne_of_adj hv₁y).symm
          · exact absurd (hy ▸ hcy₂) hc2.symm
        exact hx₁y₁ (hx₁_eq.trans hy₁_eq.symm)
      · exfalso
        have hy₂_eq : y₂ = v₁ := h.symm
        have hx₁_mem : x₁ ∈ insert v₂ ({x₂, y₂} : Finset V) := hEq ▸ by simp
        have hy₁_mem : y₁ ∈ insert v₂ ({x₂, y₂} : Finset V) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem hy₁_mem
        have hc1 := hc v₁ x₁ hv₁x
        have hc2 := hc v₁ y₁ hv₁y
        have hcx₂' : c x₂ = c v₁ := hy₂_eq ▸ hcx₂
        have hx₁_eq : x₁ = v₂ := by
          rcases hx₁_mem with hx | hx | hx
          · exact hx
          · exact absurd (hx ▸ hcx₂') hc1.symm
          · exact absurd (hx.trans h.symm) (T.ne_of_adj hv₁x).symm
        have hy₁_eq : y₁ = v₂ := by
          rcases hy₁_mem with hy | hy | hy
          · exact hy
          · exact absurd (hy ▸ hcx₂') hc2.symm
          · exact absurd (hy.trans h.symm) (T.ne_of_adj hv₁y).symm
        exact hx₁y₁ (hx₁_eq.trans hy₁_eq.symm)
    subst hv_eq
    have hP_eq : ({x₁, y₁} : Finset V) = {x₂, y₂} := by
      have h1 : v₁ ∉ ({x₁, y₁} : Finset V) := by
        simp [T.ne_of_adj hv₁x, T.ne_of_adj hv₁y]
      have h2 : v₁ ∉ ({x₂, y₂} : Finset V) := by
        simp [T.ne_of_adj hv₂x, T.ne_of_adj hv₂y]
      have := congrArg (fun S => S.erase v₁) hEq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
    exact Sigma.ext rfl (heq_of_eq hP_eq)
  · -- surjectivity
    intro S hS
    have hSm := Finset.mem_filter.mp hS
    have hS3 : S.card = 3 := (Finset.mem_powersetCard.mp hSm.1).2
    obtain ⟨e₁, e₂, hne, hE⟩ := Finset.card_eq_two.mp hSm.2
    have he₁_mem : e₁ ∈ T.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ S := by rw [hE]; simp
    have he₂_mem : e₂ ∈ T.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ S := by rw [hE]; simp
    induction e₁ using Sym2.inductionOn with
    | _ a b =>
      induction e₂ using Sym2.inductionOn with
      | _ u w =>
        have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₁_mem).1
        have huw : T.Adj u w := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₂_mem).1
        have haS : a ∈ S := (Finset.mem_filter.mp he₁_mem).2 a (Sym2.mem_mk_left a b)
        have hbS : b ∈ S := (Finset.mem_filter.mp he₁_mem).2 b (Sym2.mem_mk_right a b)
        have huS : u ∈ S := (Finset.mem_filter.mp he₂_mem).2 u (Sym2.mem_mk_left u w)
        have hwS : w ∈ S := (Finset.mem_filter.mp he₂_mem).2 w (Sym2.mem_mk_right u w)
        have hcommon : ∃ v x y, T.Adj v x ∧ T.Adj v y ∧ x ≠ y ∧ S = insert v {x, y} := by
          by_cases h1 : a = u
          · subst h1
            have hbw : b ≠ w := fun h => hne (by rw [h])
            refine ⟨a, b, w, hab, huw, hbw, ?_⟩
            exact (Finset.eq_of_subset_of_card_le (by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption)
              (by rw [hS3, Finset.card_insert_of_notMem (by simp [T.ne_of_adj hab, T.ne_of_adj huw]),
                Finset.card_pair hbw])).symm
          · by_cases h2 : a = w
            · subst h2
              have hbu : b ≠ u := fun h => hne (by rw [h, Sym2.eq_swap])
              refine ⟨a, b, u, hab, huw.symm, hbu, ?_⟩
              exact (Finset.eq_of_subset_of_card_le (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption)
                (by rw [hS3, Finset.card_insert_of_notMem (by simp [T.ne_of_adj hab, T.ne_of_adj huw.symm]),
                  Finset.card_pair hbu])).symm
            · by_cases h3 : b = u
              · subst h3
                have haw : a ≠ w := fun h => hne (by rw [h, Sym2.eq_swap])
                refine ⟨b, a, w, hab.symm, huw, haw, ?_⟩
                exact (Finset.eq_of_subset_of_card_le (by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption)
                  (by rw [hS3, Finset.card_insert_of_notMem (by simp [T.ne_of_adj hab.symm, T.ne_of_adj huw]),
                    Finset.card_pair haw])).symm
              · by_cases h4 : b = w
                · subst h4
                  have hau : a ≠ u := fun h => hne (by rw [h])
                  refine ⟨b, a, u, hab.symm, huw.symm, hau, ?_⟩
                  exact (Finset.eq_of_subset_of_card_le (by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl <;> assumption)
                    (by rw [hS3, Finset.card_insert_of_notMem (by simp [T.ne_of_adj hab.symm, T.ne_of_adj huw.symm]),
                      Finset.card_pair hau])).symm
                · exfalso
                  have hsub : ({a, b, u, w} : Finset V) ⊆ S := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl | rfl <;> assumption
                  have hcard4 : ({a, b, u, w} : Finset V).card = 4 := by
                    rw [Finset.card_insert_of_notMem (by simp [T.ne_of_adj hab, h1, h2]),
                      Finset.card_insert_of_notMem (by simp [h3, h4]),
                      Finset.card_pair (T.ne_of_adj huw)]
                  have := Finset.card_le_card hsub
                  omega
        obtain ⟨v, x, y, hvx, hvy, hxy, rfl⟩ := hcommon
        refine ⟨⟨v, {x, y}⟩, ?_, rfl⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (SimpleGraph.mem_neighborFinset T v _).mpr hvx
        · exact (SimpleGraph.mem_neighborFinset T v _).mpr hvy

private lemma sum_deg_pred_sq_eq {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hcard : Fintype.card V = Fintype.card W)
    (h3 : 3 ≤ Fintype.card V)
    (hcoeff : ∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) :
    ∑ v : V, (T.degree v - 1) ^ 2 = ∑ w : W, (T'.degree w - 1) ^ 2 := by
  let n := Fintype.card V
  have h1 := chromSymCoeff_indep3_eq T n rfl h3
  have h2 := chromSymCoeff_indep3_eq T' n hcard.symm h3
  have hindep :
      ((Finset.univ.powersetCard 3).filter fun S : Finset V =>
        ∀ u ∈ S, ∀ v ∈ S, ¬ T.Adj u v).card =
      ((Finset.univ.powersetCard 3).filter fun S : Finset W =>
        ∀ u ∈ S, ∀ v ∈ S, ¬ T'.Adj u v).card := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - 3))
    rw [← h1, ← h2]
    exact hcoeff _
  have hident : ∀ {U : Type} [Fintype U] (G : SimpleGraph U), G.IsTree →
      ((Finset.univ.powersetCard 3).filter fun S : Finset U =>
        ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v).card + G.edgeFinset.card * (Fintype.card U - 2) =
      (Fintype.card U).choose 3 + ∑ v : U, (G.degree v).choose 2 := by
    intro U _ G hG
    obtain ⟨c, hc⟩ := exists_two_coloring_of_tree hG
    have hpt : ∀ S ∈ (Finset.univ : Finset U).powersetCard 3,
        (if (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card = 0 then 1 else 0) +
          (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card =
        1 + ((G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card).choose 2 := by
      intro S hS
      have hle := edgesIn_card_le_two c hc S (Finset.mem_powersetCard.mp hS).2
      interval_cases h : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card <;> simp
    have hsum := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have h0 :
        ∑ S ∈ (Finset.univ : Finset U).powersetCard 3,
          (if (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card = 0 then 1 else 0) =
        ((Finset.univ.powersetCard 3).filter fun S : Finset U =>
          ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hiff : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card = 0 ↔
          ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        constructor
        · intro hempty u hu v hv huv
          exact hempty s(u, v) (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv,
            fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩)
        · intro hno e he
          induction e using Sym2.inductionOn with
          | _ u v =>
            have hmem := Finset.mem_filter.mp he
            exact hno u (hmem.2 u (Sym2.mem_mk_left u v)) v (hmem.2 v (Sym2.mem_mk_right u v))
              (SimpleGraph.mem_edgeFinset.mp hmem.1)
      simp [hiff]
    rw [h0, sum_edgesIn_eq G, sum_edgesIn_choose_two_eq G c hc, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_one] at hsum
    exact hsum
  have hiT := hident T hT
  have hiT' := hident T' hT'
  have heT : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have heT' : T'.edgeFinset.card + 1 = Fintype.card W := hT'.card_edgeFinset
  have hchoose_eq : ∑ v : V, (T.degree v).choose 2 = ∑ w : W, (T'.degree w).choose 2 := by
    have he_eq : T.edgeFinset.card = T'.edgeFinset.card := by omega
    rw [he_eq, hcard] at hiT
    omega
  have hdeg_rel : ∀ {U : Type} [Fintype U] (G : SimpleGraph U), G.IsTree → 2 ≤ Fintype.card U →
      2 * ∑ v : U, (G.degree v).choose 2 =
        (∑ v : U, (G.degree v - 1) ^ 2) + (Fintype.card U - 2) := by
    intro U _ G hG h2
    have hpt : ∀ v : U, 2 * (G.degree v).choose 2 = (G.degree v - 1) ^ 2 + (G.degree v - 1) := by
      intro v
      have hd : 1 ≤ G.degree v := one_le_degree_of_tree hG h2 v
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (G.degree v)).two_dvd]
      have hsucc : G.degree v = (G.degree v - 1) + 1 := by omega
      have hsub : (G.degree v - 1) + 1 - 1 = G.degree v - 1 := by omega
      rw [hsucc, hsub]
      ring
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_add_distrib]
    congr 1
    have hsum_deg := G.sum_degrees_eq_twice_card_edges
    have hsum_sub : (∑ v : U, (G.degree v - 1)) + Fintype.card U = ∑ v : U, G.degree v := by
      have : (∑ v : U, (G.degree v - 1)) + ∑ _v : U, 1 = ∑ v : U, G.degree v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (one_le_degree_of_tree hG h2 v)
      simpa using this
    have := hG.card_edgeFinset
    omega
  have rT := hdeg_rel T hT (by omega)
  have rT' := hdeg_rel T' hT' (by omega)
  omega

private lemma sum_sq_le_sq_sum {α : Type} (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [Nat.zero_le (f a), Nat.zero_le (∑ x ∈ s, f x)]

private lemma sum_sq_eq_sq_sum_iff {α : Type} (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ s, f x ^ 2 = (∑ x ∈ s, f x) ^ 2 ↔
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = 0 ∨ f y = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hle := sum_sq_le_sq_sum s f
    constructor
    · intro heq
      have hsq : (f a + ∑ x ∈ s, f x) ^ 2 =
          f a ^ 2 + (∑ x ∈ s, f x) ^ 2 + 2 * (f a * ∑ x ∈ s, f x) := by ring
      have hsub : ∑ x ∈ s, f x ^ 2 = (∑ x ∈ s, f x) ^ 2 := by
        rw [hsq] at heq
        omega
      have hmul : f a * ∑ x ∈ s, f x = 0 := by
        rw [hsq, hsub] at heq
        omega
      have hall := ih.mp hsub
      intro x hx y hy hxy
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · rcases Nat.mul_eq_zero.mp hmul with hfa | hsum
        · exact Or.inl hfa
        · exact Or.inr ((Finset.sum_eq_zero_iff.mp hsum) y hy)
      · rcases Nat.mul_eq_zero.mp hmul with hfa | hsum
        · exact Or.inr hfa
        · exact Or.inl ((Finset.sum_eq_zero_iff.mp hsum) x hx)
      · exact hall x hx y hy hxy
    · intro hall
      have hsub : ∑ x ∈ s, f x ^ 2 = (∑ x ∈ s, f x) ^ 2 :=
        ih.mpr fun x hx y hy hxy => hall x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
      have hmul : f a * ∑ x ∈ s, f x = 0 := by
        by_cases hfa : f a = 0
        · simp [hfa]
        · have hs0 : ∑ x ∈ s, f x = 0 :=
            Finset.sum_eq_zero fun y hy =>
              (hall a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy)
                (fun h => ha (h ▸ hy))).resolve_left hfa
          simp [hs0]
      nlinarith

private lemma sum_deg_part_eq_card_edges {V : Type} [Fintype V] (T : SimpleGraph V)
    (c : V → Bool) (hc : ∀ u v, T.Adj u v → c u ≠ c v) (b : Bool) :
    ∑ v ∈ Finset.univ.filter (fun v => c v = b), T.degree v = T.edgeFinset.card := by
  have hsum : ∑ v ∈ Finset.univ.filter (fun v => c v = b), T.degree v =
      ∑ v ∈ Finset.univ.filter (fun v => c v = b),
        (T.edgeFinset.filter fun e => v ∈ e).card := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
        ((SimpleGraph.mem_neighborFinset T v u).mp hu), Sym2.mem_mk_left v u⟩
    · intro u₁ _ u₂ _ hEq
      have := Sym2.eq_iff.mp hEq
      rcases this with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      have hm := Finset.mem_filter.mp he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : T.Adj x y := SimpleGraph.mem_edgeFinset.mp hm.1
        rcases Sym2.mem_iff.mp hm.2 with rfl | rfl
        · exact ⟨y, (SimpleGraph.mem_neighborFinset T v y).mpr hxy, rfl⟩
        · exact ⟨x, (SimpleGraph.mem_neighborFinset T v x).mpr hxy.symm, Sym2.eq_swap⟩
  rw [hsum]
  conv_lhs =>
    arg 2; ext v
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : T.Adj x y := SimpleGraph.mem_edgeFinset.mp he
    have hne : c x ≠ c y := hc x y hxy
    have huniq : (Finset.univ.filter fun v => c v = b ∧ v ∈ s(x, y)).card = 1 := by
      cases hcx : c x <;> cases hcy : c y <;> cases hb : b
      all_goals try (exact absurd (hcx.trans hcy.symm) hne)
      · have hEq : (Finset.univ.filter fun v => c v = false ∧ v ∈ s(x, y)) = {x} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩; exact rfl; rw [hcy] at hv; exact absurd hv (by decide)
          · rintro rfl; exact ⟨hcx, Or.inl rfl⟩
        rw [hEq, Finset.card_singleton]
      · have hEq : (Finset.univ.filter fun v => c v = true ∧ v ∈ s(x, y)) = {y} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩; rw [hcx] at hv; exact absurd hv (by decide); exact rfl
          · rintro rfl; exact ⟨hcy, Or.inr rfl⟩
        rw [hEq, Finset.card_singleton]
      · have hEq : (Finset.univ.filter fun v => c v = false ∧ v ∈ s(x, y)) = {y} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩; rw [hcx] at hv; exact absurd hv (by decide); exact rfl
          · rintro rfl; exact ⟨hcy, Or.inr rfl⟩
        rw [hEq, Finset.card_singleton]
      · have hEq : (Finset.univ.filter fun v => c v = true ∧ v ∈ s(x, y)) = {x} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩; exact rfl; rw [hcy] at hv; exact absurd hv (by decide)
          · rintro rfl; exact ⟨hcx, Or.inl rfl⟩
        rw [hEq, Finset.card_singleton]
    rw [← Finset.sum_filter]
    have hfl : (Finset.univ.filter fun v => c v = b).filter (fun v => v ∈ s(x, y)) =
        Finset.univ.filter fun v => c v = b ∧ v ∈ s(x, y) := by
      ext v; simp [Finset.mem_filter]
    rw [hfl, ← Finset.card_eq_sum_ones, huniq]

private lemma sum_deg_pred_sq_le {V : Type} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card V)
    (c : V → Bool) (hc : ∀ u v, T.Adj u v → c u ≠ c v) :
    let p := (Finset.univ.filter fun v => c v = false).card
    let q := (Finset.univ.filter fun v => c v = true).card
    ∑ v : V, (T.degree v - 1) ^ 2 ≤ (p - 1) ^ 2 + (q - 1) ^ 2 := by
  intro p q
  let A := Finset.univ.filter fun v => c v = false
  let B := Finset.univ.filter fun v => c v = true
  have hpq : p + q = Fintype.card V := card_false_add_card_true c
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    rw [h1] at h2; exact Bool.false_ne_true h2
  have hAB_union : A ∪ B = Finset.univ := by ext x; cases c x <;> simp [A, B]
  have hsplit : ∑ v : V, (T.degree v - 1) ^ 2 =
      (∑ a ∈ A, (T.degree a - 1) ^ 2) + ∑ b ∈ B, (T.degree b - 1) ^ 2 := by
    rw [← Finset.sum_union hAB_disj, hAB_union]
  have hsumA : ∑ a ∈ A, (T.degree a - 1) = q - 1 := by
    have h1 : ∑ a ∈ A, T.degree a = T.edgeFinset.card := sum_deg_part_eq_card_edges T c hc false
    have h2 : (∑ a ∈ A, (T.degree a - 1)) + p = ∑ a ∈ A, T.degree a := by
      have : (∑ a ∈ A, (T.degree a - 1)) + ∑ _a ∈ A, 1 = ∑ a ∈ A, T.degree a := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (one_le_degree_of_tree hT h2 a)
      simpa [A, p] using this
    have h3 : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    omega
  have hsumB : ∑ b ∈ B, (T.degree b - 1) = p - 1 := by
    have h1 : ∑ b ∈ B, T.degree b = T.edgeFinset.card := sum_deg_part_eq_card_edges T c hc true
    have h2 : (∑ b ∈ B, (T.degree b - 1)) + q = ∑ b ∈ B, T.degree b := by
      have : (∑ b ∈ B, (T.degree b - 1)) + ∑ _b ∈ B, 1 = ∑ b ∈ B, T.degree b := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (one_le_degree_of_tree hT h2 b)
      simpa [B, q] using this
    have h3 : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    omega
  rw [hsplit]
  have hbA := sum_sq_le_sq_sum A (fun a => T.degree a - 1)
  have hbB := sum_sq_le_sq_sum B (fun b => T.degree b - 1)
  rw [hsumA] at hbA
  rw [hsumB] at hbB
  omega

private lemma double_star_char {V : Type} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card V)
    (c : V → Bool) (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (hp_pos : 1 ≤ (Finset.univ.filter fun v => c v = false).card)
    (hq_pos : 1 ≤ (Finset.univ.filter fun v => c v = true).card)
    (heq : ∑ v : V, (T.degree v - 1) ^ 2 =
      ((Finset.univ.filter fun v => c v = false).card - 1) ^ 2 +
      ((Finset.univ.filter fun v => c v = true).card - 1) ^ 2) :
    ∃ a₀ b₀ : V, c a₀ = false ∧ c b₀ = true ∧
      ∀ u v : V, T.Adj u v ↔
        (u = a₀ ∧ c v = true) ∨ (v = a₀ ∧ c u = true) ∨
        (u = b₀ ∧ c v = false) ∨ (v = b₀ ∧ c u = false) := by
  let A := Finset.univ.filter fun v => c v = false
  let B := Finset.univ.filter fun v => c v = true
  let p := A.card
  let q := B.card
  have hpq : p + q = Fintype.card V := card_false_add_card_true c
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    rw [h1] at h2; exact Bool.false_ne_true h2
  have hAB_union : A ∪ B = Finset.univ := by ext x; cases c x <;> simp [A, B]
  have hsplit : ∑ v : V, (T.degree v - 1) ^ 2 =
      (∑ a ∈ A, (T.degree a - 1) ^ 2) + ∑ b ∈ B, (T.degree b - 1) ^ 2 := by
    rw [← Finset.sum_union hAB_disj, hAB_union]
  have hsumA : ∑ a ∈ A, (T.degree a - 1) = q - 1 := by
    have h1 : ∑ a ∈ A, T.degree a = T.edgeFinset.card := sum_deg_part_eq_card_edges T c hc false
    have h2 : (∑ a ∈ A, (T.degree a - 1)) + p = ∑ a ∈ A, T.degree a := by
      have : (∑ a ∈ A, (T.degree a - 1)) + ∑ _a ∈ A, 1 = ∑ a ∈ A, T.degree a := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (one_le_degree_of_tree hT h2 a)
      simpa [A, p] using this
    have h3 : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    omega
  have hsumB : ∑ b ∈ B, (T.degree b - 1) = p - 1 := by
    have h1 : ∑ b ∈ B, T.degree b = T.edgeFinset.card := sum_deg_part_eq_card_edges T c hc true
    have h2 : (∑ b ∈ B, (T.degree b - 1)) + q = ∑ b ∈ B, T.degree b := by
      have : (∑ b ∈ B, (T.degree b - 1)) + ∑ _b ∈ B, 1 = ∑ b ∈ B, T.degree b := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (one_le_degree_of_tree hT h2 b)
      simpa [B, q] using this
    have h3 : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    omega
  have hsplit' : (∑ a ∈ A, (T.degree a - 1) ^ 2) + (∑ b ∈ B, (T.degree b - 1) ^ 2) =
      (p - 1) ^ 2 + (q - 1) ^ 2 := by
    rw [← hsplit, heq]
  have hbA := sum_sq_le_sq_sum A (fun a => T.degree a - 1)
  have hbB := sum_sq_le_sq_sum B (fun b => T.degree b - 1)
  rw [hsumA] at hbA
  rw [hsumB] at hbB
  have heqA : ∑ a ∈ A, (T.degree a - 1) ^ 2 = (∑ a ∈ A, (T.degree a - 1)) ^ 2 := by
    rw [hsumA]; omega
  have heqB : ∑ b ∈ B, (T.degree b - 1) ^ 2 = (∑ b ∈ B, (T.degree b - 1)) ^ 2 := by
    rw [hsumB]; omega
  have hpairA := (sum_sq_eq_sq_sum_iff A (fun a => T.degree a - 1)).mp heqA
  have hpairB := (sum_sq_eq_sq_sum_iff B (fun b => T.degree b - 1)).mp heqB
  obtain ⟨a₀, ha₀A, ha₀_deg, ha₀_other⟩ :
      ∃ a₀ ∈ A, T.degree a₀ = q ∧ ∀ a ∈ A, a ≠ a₀ → T.degree a = 1 := by
    by_cases hq1 : q = 1
    · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hp_pos
      have hzero := Finset.sum_eq_zero_iff.mp (hsumA.trans (by omega))
      have hd1 : ∀ a ∈ A, T.degree a = 1 := fun a ha => by
        have := hzero a ha; have := one_le_degree_of_tree hT h2 a; omega
      exact ⟨a₀, ha₀, (hd1 a₀ ha₀).trans hq1.symm, fun a ha _ => hd1 a ha⟩
    · have hne0 : ∃ a₀ ∈ A, T.degree a₀ - 1 ≠ 0 := by
        by_contra hall; push Not at hall
        have hz : ∑ a ∈ A, (T.degree a - 1) = 0 := Finset.sum_eq_zero hall
        rw [hz] at hsumA
        change 1 ≤ q at hq_pos
        omega
      obtain ⟨a₀, ha₀, ha₀_ne⟩ := hne0
      have hother : ∀ a ∈ A, a ≠ a₀ → T.degree a = 1 := fun a ha hne => by
        have := (hpairA a₀ ha₀ a ha hne.symm).resolve_left ha₀_ne
        have := one_le_degree_of_tree hT h2 a; omega
      have hdeg0 : T.degree a₀ = q := by
        have hsum_single : ∑ a ∈ A, (T.degree a - 1) = T.degree a₀ - 1 := by
          rw [Finset.sum_eq_single a₀]
          · intro a ha hne; have := hother a ha hne; omega
          · intro h; exact absurd ha₀ h
        omega
      exact ⟨a₀, ha₀, hdeg0, hother⟩
  obtain ⟨b₀, hb₀B, hb₀_deg, hb₀_other⟩ :
      ∃ b₀ ∈ B, T.degree b₀ = p ∧ ∀ b ∈ B, b ≠ b₀ → T.degree b = 1 := by
    by_cases hp1 : p = 1
    · obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hq_pos
      have hzero := Finset.sum_eq_zero_iff.mp (hsumB.trans (by omega))
      have hd1 : ∀ b ∈ B, T.degree b = 1 := fun b hb => by
        have := hzero b hb; have := one_le_degree_of_tree hT h2 b; omega
      exact ⟨b₀, hb₀, (hd1 b₀ hb₀).trans hp1.symm, fun b hb _ => hd1 b hb⟩
    · have hne0 : ∃ b₀ ∈ B, T.degree b₀ - 1 ≠ 0 := by
        by_contra hall; push Not at hall
        have hz : ∑ b ∈ B, (T.degree b - 1) = 0 := Finset.sum_eq_zero hall
        rw [hz] at hsumB
        change 1 ≤ p at hp_pos
        omega
      obtain ⟨b₀, hb₀, hb₀_ne⟩ := hne0
      have hother : ∀ b ∈ B, b ≠ b₀ → T.degree b = 1 := fun b hb hne => by
        have := (hpairB b₀ hb₀ b hb hne.symm).resolve_left hb₀_ne
        have := one_le_degree_of_tree hT h2 b; omega
      have hdeg0 : T.degree b₀ = p := by
        have hsum_single : ∑ b ∈ B, (T.degree b - 1) = T.degree b₀ - 1 := by
          rw [Finset.sum_eq_single b₀]
          · intro b hb hne; have := hother b hb hne; omega
          · intro h; exact absurd hb₀ h
        omega
      exact ⟨b₀, hb₀, hdeg0, hother⟩
  have hca₀ : c a₀ = false := (Finset.mem_filter.mp ha₀A).2
  have hcb₀ : c b₀ = true := (Finset.mem_filter.mp hb₀B).2
  have hNa₀ : T.neighborFinset a₀ = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset T a₀ w).mp hw
      have hne := hc a₀ w hadj
      rw [hca₀] at hne
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases cw : c w
      · exact absurd cw.symm hne
      · rfl
    · rw [SimpleGraph.card_neighborFinset_eq_degree, ha₀_deg]
  have hNb₀ : T.neighborFinset b₀ = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset T b₀ w).mp hw
      have hne := hc b₀ w hadj
      rw [hcb₀] at hne
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases cw : c w
      · rfl
      · exact absurd cw.symm hne
    · rw [SimpleGraph.card_neighborFinset_eq_degree, hb₀_deg]
  refine ⟨a₀, b₀, hca₀, hcb₀, fun u v => ?_⟩
  constructor
  · intro huv
    have hne := hc u v huv
    by_cases hu : u = a₀
    · left; refine ⟨hu, ?_⟩; subst hu; rw [hca₀] at hne
      cases hcv : c v
      · exact absurd hcv.symm hne
      · rfl
    · by_cases hv : v = a₀
      · right; left; refine ⟨hv, ?_⟩; subst hv; rw [hca₀] at hne
        cases hcu : c u
        · exact absurd hcu hne
        · rfl
      · by_cases hcu : c u = false
        · have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩
          have hd1 : (T.neighborFinset u).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact ha₀_other u huA hu
          have hb₀_in : b₀ ∈ T.neighborFinset u :=
            (SimpleGraph.mem_neighborFinset T u b₀).mpr
              ((SimpleGraph.mem_neighborFinset T b₀ u).mp (by rw [hNb₀]; exact huA)).symm
          have hv_in : v ∈ T.neighborFinset u := (SimpleGraph.mem_neighborFinset T u v).mpr huv
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
          have hvb₀ : v = b₀ := by
            rw [hw] at hb₀_in hv_in
            exact (Finset.mem_singleton.mp hv_in).trans (Finset.mem_singleton.mp hb₀_in).symm
          right; right; right; exact ⟨hvb₀, hcu⟩
        · have hcuT : c u = true := by
            cases cu : c u
            · exact absurd cu hcu
            · rfl
          have hcv : c v = false := by
            rw [hcuT] at hne
            cases cv : c v
            · rfl
            · exact absurd cv.symm hne
          have huB : u ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcuT⟩
          by_cases hub₀ : u = b₀
          · right; right; left; exact ⟨hub₀, hcv⟩
          · have hd1 : (T.neighborFinset u).card = 1 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hb₀_other u huB hub₀
            have ha₀_in : a₀ ∈ T.neighborFinset u :=
              (SimpleGraph.mem_neighborFinset T u a₀).mpr
                ((SimpleGraph.mem_neighborFinset T a₀ u).mp (by rw [hNa₀]; exact huB)).symm
            have hv_in : v ∈ T.neighborFinset u := (SimpleGraph.mem_neighborFinset T u v).mpr huv
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
            have hva₀ : v = a₀ := by
              rw [hw] at ha₀_in hv_in
              exact (Finset.mem_singleton.mp hv_in).trans (Finset.mem_singleton.mp ha₀_in).symm
            exact absurd hva₀ hv
  · rintro (⟨hu, hcv⟩ | ⟨hv, hcu⟩ | ⟨hu, hcv⟩ | ⟨hv, hcu⟩)
    · rw [hu]
      exact (SimpleGraph.mem_neighborFinset T a₀ v).mp
        (by rw [hNa₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩)
    · rw [hv]
      exact ((SimpleGraph.mem_neighborFinset T a₀ u).mp
        (by rw [hNa₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩)).symm
    · rw [hu]
      exact (SimpleGraph.mem_neighborFinset T b₀ v).mp
        (by rw [hNb₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩)
    · rw [hv]
      exact ((SimpleGraph.mem_neighborFinset T b₀ u).mp
        (by rw [hNb₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩)).symm

private lemma double_star_iso {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (c : V → Bool) (c' : W → Bool)
    (hp : (Finset.univ.filter fun v => c v = false).card =
      (Finset.univ.filter fun w => c' w = false).card)
    (hq : (Finset.univ.filter fun v => c v = true).card =
      (Finset.univ.filter fun w => c' w = true).card)
    (a₀ b₀ : V) (hca₀ : c a₀ = false) (hcb₀ : c b₀ = true)
    (hT : ∀ u v : V, T.Adj u v ↔
      (u = a₀ ∧ c v = true) ∨ (v = a₀ ∧ c u = true) ∨
      (u = b₀ ∧ c v = false) ∨ (v = b₀ ∧ c u = false))
    (a₀' b₀' : W) (hca₀' : c' a₀' = false) (hcb₀' : c' b₀' = true)
    (hT' : ∀ u v : W, T'.Adj u v ↔
      (u = a₀' ∧ c' v = true) ∨ (v = a₀' ∧ c' u = true) ∨
      (u = b₀' ∧ c' v = false) ∨ (v = b₀' ∧ c' u = false)) :
    Nonempty (T ≃g T') := by
  have hcA : Fintype.card {v : V // c v = false} = Fintype.card {w : W // c' w = false} := by
    simpa [Fintype.card_subtype] using hp
  have hcB : Fintype.card {v : V // c v = true} = Fintype.card {w : W // c' w = true} := by
    simpa [Fintype.card_subtype] using hq
  let eA0 := Fintype.equivOfCardEq hcA
  let eA := eA0.trans (Equiv.swap (eA0 ⟨a₀, hca₀⟩) ⟨a₀', hca₀'⟩)
  let eB0 := Fintype.equivOfCardEq hcB
  let eB := eB0.trans (Equiv.swap (eB0 ⟨b₀, hcb₀⟩) ⟨b₀', hcb₀'⟩)
  have heAa₀ : eA ⟨a₀, hca₀⟩ = ⟨a₀', hca₀'⟩ := by simp [eA]
  have heBb₀ : eB ⟨b₀, hcb₀⟩ = ⟨b₀', hcb₀'⟩ := by simp [eB]
  let toF : V → W := fun v =>
    if h : c v = false then (eA ⟨v, h⟩).1 else (eB ⟨v, by cases cv : c v <;> simp_all⟩).1
  let invF : W → V := fun w =>
    if h : c' w = false then (eA.symm ⟨w, h⟩).1 else (eB.symm ⟨w, by cases cw : c' w <;> simp_all⟩).1
  let e : V ≃ W :=
    { toFun := toF
      invFun := invF
      left_inv := fun v => by
        dsimp only [toF, invF]
        by_cases hv : c v = false
        · simp only [dif_pos hv, dif_pos (eA ⟨v, hv⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hvt : c v = true := by cases cv : c v <;> simp_all
          have hne : c' (eB ⟨v, hvt⟩).1 ≠ false := by rw [(eB ⟨v, hvt⟩).2]; decide
          simp only [dif_neg hv, dif_neg hne, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun w => by
        dsimp only [toF, invF]
        by_cases hw : c' w = false
        · simp only [dif_pos hw, dif_pos (eA.symm ⟨w, hw⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hwt : c' w = true := by cases cw : c' w <;> simp_all
          have hne : c (eB.symm ⟨w, hwt⟩).1 ≠ false := by rw [(eB.symm ⟨w, hwt⟩).2]; decide
          simp only [dif_neg hw, dif_neg hne, Subtype.coe_eta, Equiv.apply_symm_apply] }
  have hcol : ∀ v : V, c' (e v) = c v := by
    intro v
    change c' (toF v) = c v
    dsimp only [toF]
    by_cases hv : c v = false
    · rw [dif_pos hv, (eA ⟨v, hv⟩).2, hv]
    · have hvt : c v = true := by cases cv : c v <;> simp_all
      rw [dif_neg hv, (eB ⟨v, hvt⟩).2, hvt]
  have hea₀ : e a₀ = a₀' := by
    change toF a₀ = a₀'
    dsimp only [toF]; rw [dif_pos hca₀, heAa₀]
  have heb₀ : e b₀ = b₀' := by
    have hne : c b₀ ≠ false := by rw [hcb₀]; decide
    change toF b₀ = b₀'
    dsimp only [toF]; rw [dif_neg hne, heBb₀]
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  rw [hT, hT']
  have hua : e u = a₀' ↔ u = a₀ := by rw [← hea₀]; exact e.injective.eq_iff
  have hva : e v = a₀' ↔ v = a₀ := by rw [← hea₀]; exact e.injective.eq_iff
  have hub : e u = b₀' ↔ u = b₀ := by rw [← heb₀]; exact e.injective.eq_iff
  have hvb : e v = b₀' ↔ v = b₀ := by rw [← heb₀]; exact e.injective.eq_iff
  simp [hua, hva, hub, hvb, hcol]

/-- Non-double-star trees of order `5 ≤ |V| = |W| ≤ 29` with equal bipartition sizes `(p, q)`
(`2 ≤ p ≤ q`) and equal degree-square sum strictly below the double-star bound `(p-1)^2 + (q-1)^2`. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W),
    Fintype.card V = Fintype.card W → 5 ≤ Fintype.card V → Fintype.card V ≤ 29 →
    T.IsTree → T'.IsTree → (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
    (∃ (p q : ℕ) (c : V → Bool) (c' : W → Bool),
      2 ≤ p ∧ p ≤ q ∧ p + q = Fintype.card V ∧
      (∀ u v, T.Adj u v → c u ≠ c v) ∧
      (Finset.univ.filter fun v => c v = false).card = p ∧
      (Finset.univ.filter fun v => c v = true).card = q ∧
      (∀ u v, T'.Adj u v → c' u ≠ c' v) ∧
      (Finset.univ.filter fun w => c' w = false).card = p ∧
      (Finset.univ.filter fun w => c' w = true).card = q ∧
      (∑ v : V, (T.degree v - 1) ^ 2) = (∑ w : W, (T'.degree w - 1) ^ 2) ∧
      (∑ v : V, (T.degree v - 1) ^ 2) < (p - 1) ^ 2 + (q - 1) ^ 2) →
    Nonempty (T ≃g T')

/-- Non-double-star trees of order `30 ≤ |V| = |W|` with equal bipartition sizes `(p, q)`
(`2 ≤ p ≤ q`) and equal degree-square sum strictly below the double-star bound `(p-1)^2 + (q-1)^2`. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W),
    Fintype.card V = Fintype.card W → 30 ≤ Fintype.card V →
    T.IsTree → T'.IsTree → (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
    (∃ (p q : ℕ) (c : V → Bool) (c' : W → Bool),
      2 ≤ p ∧ p ≤ q ∧ p + q = Fintype.card V ∧
      (∀ u v, T.Adj u v → c u ≠ c v) ∧
      (Finset.univ.filter fun v => c v = false).card = p ∧
      (Finset.univ.filter fun v => c v = true).card = q ∧
      (∀ u v, T'.Adj u v → c' u ≠ c' v) ∧
      (Finset.univ.filter fun w => c' w = false).card = p ∧
      (Finset.univ.filter fun w => c' w = true).card = q ∧
      (∑ v : V, (T.degree v - 1) ^ 2) = (∑ w : W, (T'.degree w - 1) ^ 2) ∧
      (∑ v : V, (T.degree v - 1) ^ 2) < (p - 1) ^ 2 + (q - 1) ^ 2) →
    Nonempty (T ≃g T')

theorem main : H1 → H2 → type_of% @OMA.S_opg_does_the_symmetric_chromatic_function_distinguish_trees.main := by
  intro h1 h2 V W _ _ T T' hT hT' hcoeff
  have hcard : Fintype.card V = Fintype.card W := card_eq_of_chromSymCoeff_eq T T' hcoeff
  have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  by_cases h1V : Fintype.card V = 1
  · exact tree_iso_of_card_eq_one T T' h1V (by omega)
  have h2V : 2 ≤ Fintype.card V := by omega
  obtain ⟨c0, hc0⟩ := exists_two_coloring_of_tree hT
  obtain ⟨c0', hc0'⟩ := exists_two_coloring_of_tree hT'
  have hsum0 := card_false_add_card_true c0
  have hsum0' := card_false_add_card_true c0'
  obtain ⟨c, hc, hc_le⟩ : ∃ c : V → Bool, (∀ u v, T.Adj u v → c u ≠ c v) ∧
      (Finset.univ.filter fun v => c v = false).card ≤
      (Finset.univ.filter fun v => c v = true).card := by
    by_cases hle : (Finset.univ.filter fun v => c0 v = false).card ≤
        (Finset.univ.filter fun v => c0 v = true).card
    · exact ⟨c0, hc0, hle⟩
    · refine ⟨fun v => !(c0 v), fun u v huv h => hc0 u v huv
        (by cases c0 u <;> cases c0 v <;> simp_all), ?_⟩
      have hf : (Finset.univ.filter fun v => (!(c0 v)) = false) =
          Finset.univ.filter fun v => c0 v = true := by ext v; cases c0 v <;> simp
      have ht : (Finset.univ.filter fun v => (!(c0 v)) = true) =
          Finset.univ.filter fun v => c0 v = false := by ext v; cases c0 v <;> simp
      rw [hf, ht]; omega
  obtain ⟨c', hc', hc'_le⟩ : ∃ c' : W → Bool, (∀ u v, T'.Adj u v → c' u ≠ c' v) ∧
      (Finset.univ.filter fun w => c' w = false).card ≤
      (Finset.univ.filter fun w => c' w = true).card := by
    by_cases hle : (Finset.univ.filter fun w => c0' w = false).card ≤
        (Finset.univ.filter fun w => c0' w = true).card
    · exact ⟨c0', hc0', hle⟩
    · refine ⟨fun w => !(c0' w), fun u v huv h => hc0' u v huv
        (by cases c0' u <;> cases c0' v <;> simp_all), ?_⟩
      have hf : (Finset.univ.filter fun w => (!(c0' w)) = false) =
          Finset.univ.filter fun w => c0' w = true := by ext w; cases c0' w <;> simp
      have ht : (Finset.univ.filter fun w => (!(c0' w)) = true) =
          Finset.univ.filter fun w => c0' w = false := by ext w; cases c0' w <;> simp
      rw [hf, ht]; omega
  let p := (Finset.univ.filter fun v => c v = false).card
  let q := (Finset.univ.filter fun v => c v = true).card
  let p' := (Finset.univ.filter fun w => c' w = false).card
  let q' := (Finset.univ.filter fun w => c' w = true).card
  have hpq : p + q = Fintype.card V := card_false_add_card_true c
  have hp'q' : p' + q' = Fintype.card W := card_false_add_card_true c'
  have hbip := bipartition_sizes_eq T T' hT' hcoeff c hc c' hc'
  have hp_eq : p = p' := by
    rcases hbip with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega
  have hq_eq : q = q' := by omega
  have hp_pos : 1 ≤ p := by
    by_contra h0
    have hall : ∀ v : V, c v = true := fun v => by
      cases hv : c v
      · have : 0 < p := Finset.card_pos.mpr ⟨v, by simp [hv]⟩; omega
      · rfl
    obtain ⟨v₀⟩ := hT.connected.nonempty
    have hother : ∃ v₁ : V, v₁ ≠ v₀ := by
      by_contra h; push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => (h x).trans (h y).symm
      omega
    obtain ⟨v₁, hv₁⟩ := hother
    obtain ⟨pw⟩ := hT.connected.preconnected v₀ v₁
    cases pw with
    | nil => exact absurd rfl hv₁
    | @cons _ w _ hadj _ => exact hc v₀ w hadj ((hall v₀).trans (hall w).symm)
  have hq_pos : 1 ≤ q := by omega
  by_cases heq2 : Fintype.card V = 2
  · have hp1 : p = 1 := by omega
    have hq1 : q = 1 := by omega
    have hsqT : ∑ v : V, (T.degree v - 1) ^ 2 = (p - 1) ^ 2 + (q - 1) ^ 2 := by
      have hle : ∑ v : V, (T.degree v - 1) ^ 2 ≤ (p - 1) ^ 2 + (q - 1) ^ 2 :=
        sum_deg_pred_sq_le T hT h2V c hc
      rw [hp1, hq1] at hle ⊢; omega
    have hsqT' : ∑ w : W, (T'.degree w - 1) ^ 2 = (p' - 1) ^ 2 + (q' - 1) ^ 2 := by
      have hle : ∑ w : W, (T'.degree w - 1) ^ 2 ≤ (p' - 1) ^ 2 + (q' - 1) ^ 2 :=
        sum_deg_pred_sq_le T' hT' (by omega) c' hc'
      have hp'1 : p' = 1 := by omega
      have hq'1 : q' = 1 := by omega
      rw [hp'1, hq'1] at hle ⊢; omega
    obtain ⟨a₀, b₀, hca₀, hcb₀, hcharT⟩ := double_star_char T hT h2V c hc hp_pos hq_pos hsqT
    obtain ⟨a₀', b₀', hca₀', hcb₀', hcharT'⟩ :=
      double_star_char T' hT' (by omega) c' hc' (by omega) (by omega) hsqT'
    exact double_star_iso T T' c c' hp_eq hq_eq a₀ b₀ hca₀ hcb₀ hcharT a₀' b₀' hca₀' hcb₀' hcharT'
  have h3V : 3 ≤ Fintype.card V := by omega
  have hsq_eq := sum_deg_pred_sq_eq T T' hT hT' hcard h3V hcoeff
  have hsq_le := sum_deg_pred_sq_le T hT h2V c hc
  by_cases hds : ∑ v : V, (T.degree v - 1) ^ 2 = (p - 1) ^ 2 + (q - 1) ^ 2
  · obtain ⟨a₀, b₀, hca₀, hcb₀, hcharT⟩ := double_star_char T hT h2V c hc hp_pos hq_pos hds
    obtain ⟨a₀', b₀', hca₀', hcb₀', hcharT'⟩ :=
      double_star_char T' hT' (by omega) c' hc' (by omega) (by omega)
        (show ∑ w : W, (T'.degree w - 1) ^ 2 = (p' - 1) ^ 2 + (q' - 1) ^ 2 by
          rw [← hsq_eq, hds, hp_eq, hq_eq])
    exact double_star_iso T T' c c' hp_eq hq_eq a₀ b₀ hca₀ hcb₀ hcharT a₀' b₀' hca₀' hcb₀' hcharT'
  have hsq_lt : ∑ v : V, (T.degree v - 1) ^ 2 < (p - 1) ^ 2 + (q - 1) ^ 2 :=
    lt_of_le_of_ne hsq_le hds
  have hp_ge2 : 2 ≤ p := by
    by_contra hlt
    have hp1 : p = 1 := by omega
    -- If p = 1, the unique vertex in A must have degree q, and all vertices in B degree 1.
    have hA_card : (Finset.univ.filter fun v => c v = false).card = 1 := hp1
    have hB_card : (Finset.univ.filter fun v => c v = true).card = q := rfl
    have hsumA := sum_deg_part_eq_card_edges T c hc false
    have hsumB := sum_deg_part_eq_card_edges T c hc true
    have hA_sub : ∑ a ∈ Finset.univ.filter (fun v => c v = false), (T.degree a - 1) ^ 2 =
        (q - 1) ^ 2 := by
      obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hA_card
      rw [ha₀, Finset.sum_singleton]
      rw [ha₀, Finset.sum_singleton] at hsumA
      have := hT.card_edgeFinset
      congr 1; omega
    have hB_sub : ∑ b ∈ Finset.univ.filter (fun v => c v = true), (T.degree b - 1) ^ 2 = 0 := by
      have hsub : (∑ b ∈ Finset.univ.filter (fun v => c v = true), (T.degree b - 1)) + q =
          T.edgeFinset.card := by
        rw [← hsumB]
        have hq_sum : q = ∑ _b ∈ Finset.univ.filter (fun v => c v = true), 1 := by
          simp [q]
        rw [hq_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (one_le_degree_of_tree hT h2V b)
      have hte : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
      have hsum0 : ∑ b ∈ Finset.univ.filter (fun v => c v = true), (T.degree b - 1) = 0 := by omega
      have hzero := Finset.sum_eq_zero_iff.mp hsum0
      exact Finset.sum_eq_zero fun b hb => by rw [hzero b hb]; simp
    have hdisj : Disjoint (Finset.univ.filter fun v => c v = false)
        (Finset.univ.filter fun v => c v = true) := by
      rw [Finset.disjoint_left]; intro x hx hy
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      rw [h1] at h2; exact Bool.false_ne_true h2
    have hunion : (Finset.univ.filter fun v => c v = false) ∪
        (Finset.univ.filter fun v => c v = true) = Finset.univ := by ext x; cases c x <;> simp
    have htot : ∑ v : V, (T.degree v - 1) ^ 2 = (q - 1) ^ 2 := by
      rw [← hunion, Finset.sum_union hdisj, hA_sub, hB_sub, add_zero]
    simp [hp1] at hsq_lt
    omega
  have h5V : 5 ≤ Fintype.card V := by
    by_contra hlt5
    have h4V : Fintype.card V = 4 := by omega
    have hp2 : p = 2 := by omega
    have hq2 : q = 2 := by omega
    have hsumA := sum_deg_part_eq_card_edges T c hc false
    have hsumB := sum_deg_part_eq_card_edges T c hc true
    have hAB_sum : ∀ b : Bool,
        (Finset.univ.filter fun v => c v = b).card = 2 →
        ∑ x ∈ Finset.univ.filter (fun v => c v = b), (T.degree x - 1) ^ 2 = 1 := by
      intro b hb
      obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp hb
      have hsb := sum_deg_part_eq_card_edges T c hc b
      rw [hEq, Finset.sum_pair hxy] at hsb
      have dx := one_le_degree_of_tree hT h2V x
      have dy := one_le_degree_of_tree hT h2V y
      have := hT.card_edgeFinset
      rw [hEq, Finset.sum_pair hxy]
      have : (T.degree x - 1 = 1 ∧ T.degree y - 1 = 0) ∨
             (T.degree x - 1 = 0 ∧ T.degree y - 1 = 1) := by omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hdisj : Disjoint (Finset.univ.filter fun v => c v = false)
        (Finset.univ.filter fun v => c v = true) := by
      rw [Finset.disjoint_left]; intro x hx hy
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      rw [h1] at h2; exact Bool.false_ne_true h2
    have hunion : (Finset.univ.filter fun v => c v = false) ∪
        (Finset.univ.filter fun v => c v = true) = Finset.univ := by ext x; cases c x <;> simp
    have htot : ∑ v : V, (T.degree v - 1) ^ 2 = 2 := by
      rw [← hunion, Finset.sum_union hdisj, hAB_sum false hp2, hAB_sum true hq2]
    rw [htot, hp2, hq2] at hsq_lt
    omega
  by_cases hle29 : Fintype.card V ≤ 29
  · exact h1 V W T T' hcard h5V hle29 hT hT' hcoeff
      ⟨p, q, c, c', hp_ge2, hc_le, hpq, hc, rfl, rfl, hc', hp_eq.symm, hq_eq.symm, hsq_eq, hsq_lt⟩
  · exact h2 V W T T' hcard (by omega) hT hT' hcoeff
      ⟨p, q, c, c', hp_ge2, hc_le, hpq, hc, rfl, rfl, hc', hp_eq.symm, hq_eq.symm, hsq_eq, hsq_lt⟩

end OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R2
