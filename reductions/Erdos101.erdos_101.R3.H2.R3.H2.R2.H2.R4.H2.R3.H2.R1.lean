import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R3

/-!
# High-degree core pruning and convex-hull separation for outside four-point lines

We reduce `OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R3.H2` by proving three
unconditional combinatorial lemmas inside `main`:
1. Each line spanned by two distinct points of `B` contains at most 2 points of `T \ B`
   (since `NonCollinearFor 5`), yielding the exact double-counting bound
   `2 * (T \ B).card ≤ B.card * (B.card - 1)`.
2. Every dense family `F₀` of four-point lines avoiding `B` contains a nonempty high-degree
   core `(U, F)` with `U ⊆ T \ B`, `F ⊆ F₀`, every line of `F` having all 4 of its `T`-points
   in `U`, minimum degree `T.card ≤ 4 * m * deg_F(p)` for all `p ∈ U`, and retained density
   `3 * T.card ^ 2 ≤ 4 * m * F.card`.
3. Splitting the four-point lines with two points outside `convexHull ℝ B` into mixed lines
   (at least one `U`-point inside `convexHull ℝ B`) and completely exterior lines (all four
   `U`-points outside `convexHull ℝ B`) and pruning each branch separately gives `H1` and `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R3_H2_R1

open EuclideanGeometry
open scoped BigOperators Classical

private theorem finiteFourLines (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  refine (Set.finite_range
    (fun z : ↥T × ↥T => line[ℝ, (z.1 : ℝ²), (z.2 : ℝ²)])).subset ?_
  intro L hL
  rcases hL with ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
  exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩

private theorem at_most_four_on_line (T : Finset ℝ²)
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (a b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ (T.filter (fun p => p ∈ line[ℝ, a, b])).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h5
  apply hnc (U : Set ℝ²)
    (Finset.coe_subset.mpr (hUsub.trans (Finset.filter_subset _ _)))
    U.finite_toSet (by simpa using hUcard)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (Finset.mem_filter.mp (hUsub hp)).2
  exact ⟨u, hu.symm⟩

private theorem diff_card_le_anchor_pairs (T B : Finset ℝ²)
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    (hsec : ∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ u ∈ B, ∃ v ∈ B,
      a ≠ b ∧ u ≠ v ∧ line[ℝ, a, b] ≠ line[ℝ, u, v] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, u, v]) :
    2 * (T \ B).card ≤ B.card * (B.card - 1) := by
  let lineOf : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun z => line[ℝ, z.1, z.2]
  let LB : Finset (AffineSubspace ℝ ℝ²) := B.offDiag.image lineOf
  have hLB_card : 2 * LB.card ≤ B.card * (B.card - 1) := by
    have hsum_eq : ∑ L ∈ LB, (B.offDiag.filter (fun z => lineOf z = L)).card =
        B.offDiag.card := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := B.offDiag) (t := LB) (f := lineOf)
        (fun z hz => Finset.mem_image_of_mem lineOf hz)
      exact h.symm
    have hge2 : ∀ L ∈ LB, 2 ≤ (B.offDiag.filter (fun z => lineOf z = L)).card := by
      intro L hL
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
      have hpair_sub : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)) ⊆
          B.offDiag.filter (fun z => lineOf z = lineOf (a, b)) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_filter.mpr ⟨hab, rfl⟩
        · have hz' : z = (b, a) := Finset.mem_singleton.mp hz
          subst hz'
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hne.symm⟩, ?_⟩
          change line[ℝ, b, a] = line[ℝ, a, b]
          rw [Set.pair_comm]
      have hne_pair : (a, b) ≠ (b, a) := by
        intro h
        exact hne (congrArg Prod.fst h)
      have hc2 : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)).card = 2 :=
        Finset.card_pair hne_pair
      exact (Finset.card_le_card hpair_sub).trans_eq' hc2
    have hle : 2 * LB.card ≤ B.offDiag.card := by
      calc
        2 * LB.card = ∑ _L ∈ LB, 2 := by
          simp [Finset.sum_const, Nat.mul_comm]
        _ ≤ ∑ L ∈ LB, (B.offDiag.filter (fun z => lineOf z = L)).card :=
          Finset.sum_le_sum hge2
        _ = B.offDiag.card := hsum_eq
    have hoff : B.offDiag.card = B.card * (B.card - 1) := by
      rw [Finset.offDiag_card]
      cases hB : B.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    exact hoff ▸ hle
  let inc : Finset (ℝ² × AffineSubspace ℝ ℝ²) :=
    ((T \ B) ×ˢ LB).filter (fun z => z.1 ∈ z.2)
  have hlow : 2 * (T \ B).card ≤ inc.card := by
    have hsum : inc.card = ∑ p ∈ T \ B, (inc.filter (fun z => z.1 = p)).card :=
      Finset.card_eq_sum_card_fiberwise (fun z hz => (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)
    rw [hsum]
    calc
      2 * (T \ B).card = ∑ _p ∈ T \ B, 2 := by
        simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ ∑ p ∈ T \ B, (inc.filter (fun z => z.1 = p)).card := by
        refine Finset.sum_le_sum ?_
        intro p hp
        obtain ⟨a, ha, b, hb, u, hu, v, hv, hab, huv, hne, hpa, hpu⟩ := hsec p hp
        have h1 : (p, line[ℝ, a, b]) ∈ inc.filter (fun z => z.1 = p) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hp,
              Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩⟩, hpa⟩, rfl⟩
        have h2 : (p, line[ℝ, u, v]) ∈ inc.filter (fun z => z.1 = p) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hp,
              Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩⟩, hpu⟩, rfl⟩
        have hsub : ({(p, line[ℝ, a, b]), (p, line[ℝ, u, v])} : Finset (ℝ² × AffineSubspace ℝ ℝ²)) ⊆
            inc.filter (fun z => z.1 = p) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact h1
          · exact (Finset.mem_singleton.mp hz) ▸ h2
        have hne' : (p, line[ℝ, a, b]) ≠ (p, line[ℝ, u, v]) := fun h => hne (congrArg Prod.snd h)
        exact (Finset.card_le_card hsub).trans_eq' (Finset.card_pair hne')
  have hup : inc.card ≤ 2 * LB.card := by
    have hsum : inc.card = ∑ L ∈ LB, (inc.filter (fun z => z.2 = L)).card :=
      Finset.card_eq_sum_card_fiberwise (fun z hz => (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2)
    rw [hsum]
    calc
      ∑ L ∈ LB, (inc.filter (fun z => z.2 = L)).card ≤ ∑ _L ∈ LB, 2 := by
        refine Finset.sum_le_sum ?_
        intro L hL
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hL
        obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
        have hfib_le : (inc.filter (fun z => z.2 = lineOf (a, b))).card ≤
            ((T \ B).filter (fun p => p ∈ lineOf (a, b))).card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro z hz
            obtain ⟨hzinc, hzL⟩ := Finset.mem_filter.mp hz
            obtain ⟨hzprod, hmem⟩ := Finset.mem_filter.mp hzinc
            refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hzprod).1, ?_⟩
            rwa [← hzL]
          · intro z1 hz1 z2 hz2 hfst
            have h1 := (Finset.mem_filter.mp hz1).2
            have h2 := (Finset.mem_filter.mp hz2).2
            exact Prod.ext hfst (h1.trans h2.symm)
        have hdisj : Disjoint ((T \ B).filter (fun p => p ∈ lineOf (a, b))) ({a, b} : Finset ℝ²) := by
          rw [Finset.disjoint_left]
          intro p hp hpab
          have hp_notB : p ∉ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
          rcases Finset.mem_insert.mp hpab with rfl | hpab
          · exact hp_notB ha
          · exact hp_notB ((Finset.mem_singleton.mp hpab) ▸ hb)
        have hunion : ((T \ B).filter (fun p => p ∈ lineOf (a, b))) ∪ ({a, b} : Finset ℝ²) ⊆
            T.filter (fun p => p ∈ line[ℝ, a, b]) := by
          intro p hp
          rcases Finset.mem_union.mp hp with hp | hp
          · obtain ⟨hpTB, hpL⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpTB).1, hpL⟩
          · rcases Finset.mem_insert.mp hp with hpEq | hp
            · rw [hpEq]
              exact Finset.mem_filter.mpr ⟨hBT ha, left_mem_affineSpan_pair ℝ a b⟩
            · rw [Finset.mem_singleton.mp hp]
              exact Finset.mem_filter.mpr ⟨hBT hb, right_mem_affineSpan_pair ℝ a b⟩
        have hle4 : (((T \ B).filter (fun p => p ∈ lineOf (a, b))) ∪ ({a, b} : Finset ℝ²)).card ≤ 4 :=
          (Finset.card_le_card hunion).trans (at_most_four_on_line T hnc a b)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne] at hle4
        omega
      _ = 2 * LB.card := by
        simp [Finset.sum_const, Nat.mul_comm]
  exact hlow.trans (hup.trans hLB_card)

private theorem core_prune_aux (T : Finset ℝ²) (m : ℕ) :
    ∀ (k : ℕ) (U : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)),
      U.card = k →
      (∀ L ∈ F, ∀ x ∈ T, x ∈ L → x ∈ U) →
      ∃ U' ⊆ U, ∃ F' ⊆ F,
        (∀ L ∈ F', ∀ x ∈ T, x ∈ L → x ∈ U') ∧
        (∀ p ∈ U', T.card ≤ 4 * m * (F'.filter (fun L => p ∈ L)).card) ∧
        4 * m * (F.card - F'.card) ≤ (U.card - U'.card) * T.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U F hUk hsub
    by_cases hgood : ∀ p ∈ U, T.card ≤ 4 * m * (F.filter (fun L => p ∈ L)).card
    · exact ⟨U, Finset.Subset.refl _, F, Finset.Subset.refl _, hsub, hgood, by simp⟩
    · push Not at hgood
      obtain ⟨p, hpU, hdeg⟩ := hgood
      let U₁ := U.erase p
      let F₁ := F.filter (fun L => p ∉ L)
      have hU₁_card : U₁.card < k := by
        rw [← hUk]
        exact Finset.card_erase_lt_of_mem hpU
      have hsub₁ : ∀ L ∈ F₁, ∀ x ∈ T, x ∈ L → x ∈ U₁ := by
        intro L hL x hxT hxL
        obtain ⟨hLF, hpL⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_erase.mpr ⟨fun hxp => hpL (hxp ▸ hxL), hsub L hLF x hxT hxL⟩
      obtain ⟨U', hU'sub, F', hF'sub, hinv', hdeg', hacc'⟩ := ih U₁.card hU₁_card U₁ F₁ rfl hsub₁
      have hFpart : (F.filter (fun L => p ∈ L)).card + F₁.card = F.card := by
        simpa [F₁] using Finset.card_filter_add_card_filter_not (s := F) (p := fun L => p ∈ L)
      have hF'le : F'.card ≤ F₁.card := Finset.card_le_card hF'sub
      have hU'le : U'.card ≤ U₁.card := Finset.card_le_card hU'sub
      have hU₁eq : U₁.card + 1 = U.card := by
        have := Finset.card_erase_add_one hpU
        exact this
      refine ⟨U', hU'sub.trans (Finset.erase_subset p U),
        F', hF'sub.trans (Finset.filter_subset _ _), hinv', hdeg', ?_⟩
      have hFdiff : F.card - F'.card = (F.filter (fun L => p ∈ L)).card + (F₁.card - F'.card) := by
        omega
      have hUdiff : U.card - U'.card = (U₁.card - U'.card) + 1 := by
        omega
      rw [hFdiff, hUdiff, Nat.mul_add, Nat.add_mul, one_mul]
      omega

private theorem core_prune (T U₀ : Finset ℝ²) (F₀ : Finset (AffineSubspace ℝ ℝ²))
    (m : ℕ) (hm : 0 < m) (hTpos : 0 < T.card) (hU₀T : U₀ ⊆ T)
    (hF₀4 : ∀ L ∈ F₀, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hsub₀ : ∀ L ∈ F₀, ∀ x ∈ T, x ∈ L → x ∈ U₀)
    (hF₀dense : T.card ^ 2 ≤ m * F₀.card) :
    ∃ U ⊆ U₀, ∃ F ⊆ F₀, U.Nonempty ∧
      (∀ L ∈ F, ∀ x ∈ T, x ∈ L → x ∈ U) ∧
      (∀ p ∈ U, T.card ≤ 4 * m * (F.filter (fun L => p ∈ L)).card) ∧
      3 * T.card ^ 2 ≤ 4 * m * F.card := by
  obtain ⟨U, hUsub, F, hFsub, hinv, hdeg, hacc⟩ :=
    core_prune_aux T m U₀.card U₀ F₀ rfl hsub₀
  have hU₀le : U₀.card ≤ T.card := Finset.card_le_card hU₀T
  have hFle : F.card ≤ F₀.card := Finset.card_le_card hFsub
  have hloss : 4 * m * (F₀.card - F.card) ≤ m * F₀.card := by
    calc
      4 * m * (F₀.card - F.card) ≤ (U₀.card - U.card) * T.card := hacc
      _ ≤ T.card * T.card := Nat.mul_le_mul_right _ (by omega)
      _ = T.card ^ 2 := (sq T.card).symm
      _ ≤ m * F₀.card := hF₀dense
  have h4loss : 4 * (F₀.card - F.card) ≤ F₀.card := by
    have : m * (4 * (F₀.card - F.card)) ≤ m * F₀.card := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hloss
    exact Nat.le_of_mul_le_mul_left this hm
  have hkeep : 3 * F₀.card ≤ 4 * F.card := by omega
  have hdense : 3 * T.card ^ 2 ≤ 4 * m * F.card := by
    calc
      3 * T.card ^ 2 ≤ 3 * (m * F₀.card) := Nat.mul_le_mul_left 3 hF₀dense
      _ = m * (3 * F₀.card) := by ac_rfl
      _ ≤ m * (4 * F.card) := Nat.mul_le_mul_left m hkeep
      _ = 4 * m * F.card := by ac_rfl
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, mul_zero] at hdense
    have : 0 < 3 * T.card ^ 2 := by positivity
    omega
  have hUne : U.Nonempty := by
    obtain ⟨L, hLF⟩ := hFne
    rcases (hF₀4 L (hFsub hLF)).1 with ⟨p, hpT, q, _, _, hLeq⟩
    exact ⟨p, hinv L hLF p hpT (hLeq ▸ left_mem_affineSpan_pair ℝ p q)⟩
  exact ⟨U, hUsub, F, hFsub, hUne, hinv, hdeg, hdense⟩

private theorem line_four_of_subset {T U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hUT : U ⊆ T) (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hinv : ∀ x ∈ T, x ∈ L → x ∈ U) :
    L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  rcases hL with ⟨⟨p, hpT, q, hqT, hpq, rfl⟩, hcard⟩
  refine ⟨⟨p, hinv p hpT (left_mem_affineSpan_pair ℝ p q),
    q, hinv q hqT (right_mem_affineSpan_pair ℝ p q), hpq, rfl⟩, ?_⟩
  have heq : (↑line[ℝ, p, q] : Set ℝ²) ∩ (U : Set ℝ²) =
      (↑line[ℝ, p, q] : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext x
    constructor
    · rintro ⟨hxL, hxU⟩; exact ⟨hxL, hUT hxU⟩
    · rintro ⟨hxL, hxT⟩; exact ⟨hxL, hinv x hxT hxL⟩
  exact heq ▸ hcard

/-- High-degree core bound for mixed four-point lines (at least one `U`-point inside
`convexHull ℝ B` and at least two distinct `U`-points outside `convexHull ℝ B`). -/
def H1 : Prop :=
  ∀ d C : ℕ, 0 < d →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      2 * (T \ B).card ≤ B.card * (B.card - 1) →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ u ∈ B, ∃ v ∈ B,
        a ≠ b ∧ u ≠ v ∧ line[ℝ, a, b] ≠ line[ℝ, u, v] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, u, v]) →
      ∀ (U : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)),
        U ⊆ T \ B → U.Nonempty →
        (∀ L ∈ F, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
          L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
          (∃ w ∈ U, w ∈ L ∧ w ∈ convexHull ℝ (B : Set ℝ²)) ∧
          (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
            x ∉ convexHull ℝ (B : Set ℝ²) ∧ y ∉ convexHull ℝ (B : Set ℝ²))) →
        (∀ p ∈ U, T.card ≤ d * (F.filter (fun L => p ∈ L)).card) →
        d * F.card < 3 * T.card ^ 2

/-- High-degree core bound for completely exterior four-point lines (all four `U`-points
strictly outside `convexHull ℝ B`). -/
def H2 : Prop :=
  ∀ d C : ℕ, 0 < d →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      2 * (T \ B).card ≤ B.card * (B.card - 1) →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ u ∈ B, ∃ v ∈ B,
        a ≠ b ∧ u ≠ v ∧ line[ℝ, a, b] ≠ line[ℝ, u, v] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, u, v]) →
      ∀ (U : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)),
        U ⊆ T \ B → U.Nonempty →
        (∀ L ∈ F, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
          L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
          (∀ x ∈ U, x ∈ L → x ∉ convexHull ℝ (B : Set ℝ²))) →
        (∀ p ∈ U, T.card ≤ d * (F.filter (fun L => p ∈ L)).card) →
        d * F.card < 3 * T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R3.H2 := by
  intro h₁ h₂ d C hd
  obtain ⟨K₁, N₁, g₁⟩ := h₁ (8 * d) C (by omega)
  obtain ⟨K₂, N₂, g₂⟩ := h₂ (8 * d) C (by omega)
  refine ⟨max K₁ K₂, max 1 (max N₁ N₂), ?_⟩
  intro T B hN hnc hgp hBT hB hK hsec
  have hTpos : 0 < T.card := (le_max_left 1 (max N₁ N₂)).trans hN
  have hN₁ : N₁ ≤ T.card := (le_max_left N₁ N₂).trans ((le_max_right 1 _).trans hN)
  have hN₂ : N₂ ≤ T.card := (le_max_right N₁ N₂).trans ((le_max_right 1 _).trans hN)
  have hK₁ : K₁ * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
    (Nat.mul_le_mul_right T.card (le_max_left K₁ K₂)).trans_lt hK
  have hK₂ : K₂ * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
    (Nat.mul_le_mul_right T.card (le_max_right K₁ K₂)).trans_lt hK
  have hcap := diff_card_le_anchor_pairs T B hnc hBT hsec
  let Fset : Set (AffineSubspace ℝ ℝ²) :=
    {L : AffineSubspace ℝ ℝ² |
      L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
        x ∉ convexHull ℝ (B : Set ℝ²) ∧
        y ∉ convexHull ℝ (B : Set ℝ²)}
  have hfin : Fset.Finite := (finiteFourLines T).subset (fun _ hL => hL.1)
  let F₀ : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
  have hcardF₀ : Fset.ncard = F₀.card := by
    have hcoe : (↑F₀ : Set (AffineSubspace ℝ ℝ²)) = Fset := by
      ext L; simp [F₀]
    rw [← hcoe, Set.ncard_coe_finset]
  change d * Fset.ncard < T.card ^ 2
  rw [hcardF₀]
  by_contra hbad
  have hdense₀ : T.card ^ 2 ≤ d * F₀.card := by omega
  let Fmix : Finset (AffineSubspace ℝ ℝ²) :=
    F₀.filter (fun L => ∃ w ∈ T, w ∈ L ∧ w ∈ convexHull ℝ (B : Set ℝ²))
  let Fdisj : Finset (AffineSubspace ℝ ℝ²) :=
    F₀.filter (fun L => ¬ ∃ w ∈ T, w ∈ L ∧ w ∈ convexHull ℝ (B : Set ℝ²))
  have hsplit : Fmix.card + Fdisj.card = F₀.card :=
    Finset.card_filter_add_card_filter_not (s := F₀)
      (p := fun L => ∃ w ∈ T, w ∈ L ∧ w ∈ convexHull ℝ (B : Set ℝ²))
  have hsubTB : ∀ L ∈ F₀, ∀ x ∈ T, x ∈ L → x ∈ T \ B := by
    intro L hLF x hxT hxL
    have hL' : L ∈ Fset := hfin.mem_toFinset.mp hLF
    exact Finset.mem_sdiff.mpr ⟨hxT, fun hxB => hL'.2.1 x hxB hxL⟩
  have hcases : T.card ^ 2 ≤ (2 * d) * Fmix.card ∨ T.card ^ 2 ≤ (2 * d) * Fdisj.card := by
    have hsum : d * Fmix.card + d * Fdisj.card = d * F₀.card := by
      rw [← Nat.mul_add, hsplit]
    have h1 : (2 * d) * Fmix.card = 2 * (d * Fmix.card) := by ring
    have h2 : (2 * d) * Fdisj.card = 2 * (d * Fdisj.card) := by ring
    omega
  rcases hcases with hmix | hdisj
  · obtain ⟨U, hUsub, F, hFsub, hUne, hinv, hdeg, hdense⟩ :=
      core_prune T (T \ B) Fmix (2 * d) (by omega) hTpos Finset.sdiff_subset
        (fun L hL => (hfin.mem_toFinset.mp (Finset.mem_filter.mp hL).1).1)
        (fun L hL => hsubTB L (Finset.mem_filter.mp hL).1)
        hmix
    have hUT : U ⊆ T := hUsub.trans Finset.sdiff_subset
    have hFprop : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        (∃ w ∈ U, w ∈ L ∧ w ∈ convexHull ℝ (B : Set ℝ²)) ∧
        (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
          x ∉ convexHull ℝ (B : Set ℝ²) ∧ y ∉ convexHull ℝ (B : Set ℝ²)) := by
      intro L hLF
      obtain ⟨hLF₀, w, hwT, hwL, hwC⟩ := Finset.mem_filter.mp (hFsub hLF)
      have hLset : L ∈ Fset := hfin.mem_toFinset.mp hLF₀
      obtain ⟨x, hxT, y, hyT, hxy, hxL, hyL, hxC, hyC⟩ := hLset.2.2
      exact ⟨line_four_of_subset hUT hLset.1 (hinv L hLF), hLset.1, hLset.2.1,
        ⟨w, hinv L hLF w hwT hwL, hwL, hwC⟩,
        ⟨x, hinv L hLF x hxT hxL, y, hinv L hLF y hyT hyL, hxy, hxL, hyL, hxC, hyC⟩⟩
    have hdeg' : ∀ p ∈ U, T.card ≤ (8 * d) * (F.filter (fun L => p ∈ L)).card := by
      intro p hp
      have := hdeg p hp
      rwa [show 4 * (2 * d) = 8 * d by omega] at this
    have hlt := g₁ T B hN₁ hnc hgp hBT hB hcap hK₁ hsec U F hUsub hUne hFprop hdeg'
    have hdense' : 3 * T.card ^ 2 ≤ (8 * d) * F.card := by
      rwa [show 4 * (2 * d) = 8 * d by omega] at hdense
    omega
  · obtain ⟨U, hUsub, F, hFsub, hUne, hinv, hdeg, hdense⟩ :=
      core_prune T (T \ B) Fdisj (2 * d) (by omega) hTpos Finset.sdiff_subset
        (fun L hL => (hfin.mem_toFinset.mp (Finset.mem_filter.mp hL).1).1)
        (fun L hL => hsubTB L (Finset.mem_filter.mp hL).1)
        hdisj
    have hUT : U ⊆ T := hUsub.trans Finset.sdiff_subset
    have hFprop : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        (∀ x ∈ U, x ∈ L → x ∉ convexHull ℝ (B : Set ℝ²)) := by
      intro L hLF
      obtain ⟨hLF₀, hno⟩ := Finset.mem_filter.mp (hFsub hLF)
      have hLset : L ∈ Fset := hfin.mem_toFinset.mp hLF₀
      refine ⟨line_four_of_subset hUT hLset.1 (hinv L hLF), hLset.1, hLset.2.1, ?_⟩
      intro x hxU hxL hxC
      exact hno ⟨x, hUT hxU, hxL, hxC⟩
    have hdeg' : ∀ p ∈ U, T.card ≤ (8 * d) * (F.filter (fun L => p ∈ L)).card := by
      intro p hp
      have := hdeg p hp
      rwa [show 4 * (2 * d) = 8 * d by omega] at this
    have hlt := g₂ T B hN₂ hnc hgp hBT hB hcap hK₂ hsec U F hUsub hUne hFprop hdeg'
    have hdense' : 3 * T.card ^ 2 ≤ (8 * d) * F.card := by
      rwa [show 4 * (2 * d) = 8 * d by omega] at hdense
    omega

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R3_H2_R1
