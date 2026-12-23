import OMAReductions.R_wp_what_is_the_perfect_value_of_komi_R1

/-!
# Dihedral Symmetry (`D₄`) Opening Reduction for `wp-what-is-the-perfect-value-of-komi.R1.H2`

Reduces White's komi-7 defense from the initial 19 × 19 board (`362` possible Black opening moves:
`361` stone placements plus immediate pass) to the **`55` canonical opening positions** in the
fundamental octant `0 ≤ r ≤ c ≤ 9`, split cleanly into three strategic classes:
- `H1`: Black opens at tengen `(9, 9)` (`1` move, the unique `D₄`-fixed point);
- `H2`: Black opens on lines 1–3 in the canonical octant (`0 ≤ r ≤ 2`, `r ≤ c ≤ 9`; `27` moves);
- `H3`: Black opens on lines 4–9 in the canonical octant excluding tengen
  (`3 ≤ r ≤ c ≤ 9`, `(r, c) ≠ (9, 9)`; `27` moves).

Inside `main`, we prove:
1. Full equivariance of `reaches`, `clear`, `place`, `score`, `margin`, `Step` (including
   positional-superko history injectivity), and `Forces` under every adjacency-preserving
   bijection `e : Point ≃ Point`, instantiated to the `D₄` generators (vertical reflection,
   horizontal reflection, and diagonal transpose);
2. Non-suicide simplification `place empty .black p = Function.update empty p (some .black)`;
3. Immediate discharge of Black's opening pass (White replies with pass, ending at
   `margin empty = 0 ≤ 7`).
-/

namespace OMA.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1

open OMA.S_wp_what_is_the_perfect_value_of_komi

private theorem reaches_comp (e : Point ≃ Point)
    (he : ∀ p q, adjacent (e p) (e q) ↔ adjacent p q)
    (b : Board) (p : Point) (target : Option Side) :
    reaches (b ∘ e.symm) (e p) target ↔ reaches b p target := by
  have he_symm : ∀ x y, adjacent (e.symm x) (e.symm y) ↔ adjacent x y := by
    intro x y
    simpa using (he (e.symm x) (e.symm y)).symm
  constructor
  · rintro ⟨hne, q, hwalk, r, hadj, hrtgt⟩
    have lift : ∀ {u v},
        Relation.ReflTransGen (fun x y => adjacent x y ∧ (b ∘ e.symm) y = (b ∘ e.symm) (e p)) u v →
        Relation.ReflTransGen (fun x y => adjacent x y ∧ b y = b p) (e.symm u) (e.symm v) := by
      intro u v hw
      induction hw with
      | refl => exact .refl
      | tail _ hab ih =>
        exact ih.tail ⟨(he_symm _ _).mpr hab.1, by simpa using hab.2⟩
    refine ⟨by simpa using hne, e.symm q, ?_, e.symm r, (he_symm q r).mpr hadj, by simpa using hrtgt⟩
    simpa using lift hwalk
  · rintro ⟨hne, q, hwalk, r, hadj, hrtgt⟩
    have lift : ∀ {u v},
        Relation.ReflTransGen (fun x y => adjacent x y ∧ b y = b p) u v →
        Relation.ReflTransGen (fun x y => adjacent x y ∧ (b ∘ e.symm) y = (b ∘ e.symm) (e p)) (e u) (e v) := by
      intro u v hw
      induction hw with
      | refl => exact .refl
      | tail _ hab ih =>
        exact ih.tail ⟨(he _ _).mpr hab.1, by simpa using hab.2⟩
    exact ⟨by simpa using hne, e q, lift hwalk, e r, (he q r).mpr hadj, by simpa using hrtgt⟩

private theorem clear_comp (e : Point ≃ Point)
    (he : ∀ p q, adjacent (e p) (e q) ↔ adjacent p q)
    (b : Board) (c : Side) :
    clear (b ∘ e.symm) c = clear b c ∘ e.symm := by
  funext q
  have h := reaches_comp e he b (e.symm q) none
  simp only [Equiv.apply_symm_apply] at h
  simp only [clear, Function.comp_apply]
  by_cases hr : reaches b (e.symm q) none
  · simp [h, hr]
  · simp [h, hr]

private theorem update_comp (e : Point ≃ Point) (b : Board) (p : Point) (v : Option Side) :
    Function.update (b ∘ e.symm) (e p) v = Function.update b p v ∘ e.symm := by
  funext q
  simp only [Function.comp_apply, Function.update_apply]
  by_cases h : e.symm q = p
  · have hq : q = e p := by simpa using congrArg e h
    simp [hq]
  · have hq : q ≠ e p := fun hqe => h (by simpa using congrArg e.symm hqe)
    simp [h, hq]

private theorem place_comp (e : Point ≃ Point)
    (he : ∀ p q, adjacent (e p) (e q) ↔ adjacent p q)
    (b : Board) (c : Side) (p : Point) :
    place (b ∘ e.symm) c (e p) = place b c p ∘ e.symm := by
  simp only [place, update_comp, clear_comp e he]

private theorem score_comp (e : Point ≃ Point)
    (he : ∀ p q, adjacent (e p) (e q) ↔ adjacent p q)
    (b : Board) (c : Side) :
    score (b ∘ e.symm) c = score b c := by
  classical
  unfold score
  refine Finset.card_bij (fun q _ => e.symm q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have h1 := reaches_comp e he b (e.symm q) (some c)
    have h2 := reaches_comp e he b (e.symm q) (some c.other)
    simp only [Equiv.apply_symm_apply] at h1 h2
    simpa only [Function.comp_apply, h1, h2] using hq
  · intro q₁ _ q₂ _ h
    exact e.symm.injective h
  · intro p hp
    refine ⟨e p, ?_, e.symm_apply_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have h1 := reaches_comp e he b p (some c)
    have h2 := reaches_comp e he b p (some c.other)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, h1, h2] using hp

private theorem margin_comp (e : Point ≃ Point)
    (he : ∀ p q, adjacent (e p) (e q) ↔ adjacent p q)
    (b : Board) :
    margin (b ∘ e.symm) = margin b := by
  simp only [margin, score_comp e he]

private theorem comp_symm_injective (e : Point ≃ Point) :
    Function.Injective (fun b : Board => b ∘ e.symm) := by
  intro b₁ b₂ h
  funext p
  simpa using congrFun h (e p)

private theorem step_comp (e : Point ≃ Point)
    (he : ∀ p q, adjacent (e p) (e q) ↔ adjacent p q)
    {s t : Position} (h : Step s t) :
    Step ⟨s.board ∘ e.symm, s.toMove, s.seen.map (· ∘ e.symm), s.passes⟩
         ⟨t.board ∘ e.symm, t.toMove, t.seen.map (· ∘ e.symm), t.passes⟩ := by
  cases h with
  | pass live =>
    exact Step.pass _ live
  | stone p live vacant fresh =>
    have hv : (s.board ∘ e.symm) (e p) = none := by simpa using vacant
    have hf : place (s.board ∘ e.symm) s.toMove (e p) ∉ s.seen.map (· ∘ e.symm) := by
      rw [place_comp e he, List.mem_map]
      rintro ⟨b, hb, hbeq⟩
      exact fresh (comp_symm_injective e hbeq ▸ hb)
    simpa [place_comp e he] using
      Step.stone ⟨s.board ∘ e.symm, s.toMove, s.seen.map (· ∘ e.symm), s.passes⟩ (e p) live hv hf

private theorem step_of_comp (e : Point ≃ Point)
    (he : ∀ p q, adjacent (e p) (e q) ↔ adjacent p q)
    {s t : Position}
    (h : Step ⟨s.board ∘ e.symm, s.toMove, s.seen.map (· ∘ e.symm), s.passes⟩ t) :
    ∃ t', Step s t' ∧
      t = ⟨t'.board ∘ e.symm, t'.toMove, t'.seen.map (· ∘ e.symm), t'.passes⟩ := by
  have he_symm : ∀ x y, adjacent (e.symm x) (e.symm y) ↔ adjacent x y := by
    intro x y
    simpa using (he (e.symm x) (e.symm y)).symm
  have hback := step_comp e.symm he_symm h
  have hb : (s.board ∘ e.symm) ∘ e.symm.symm = s.board := by
    funext p; simp
  have hs : (s.seen.map (· ∘ e.symm)).map (· ∘ e.symm.symm) = s.seen := by
    rw [List.map_map]
    convert List.map_id s.seen using 2
    funext b p; simp
  refine ⟨⟨t.board ∘ e.symm.symm, t.toMove, t.seen.map (· ∘ e.symm.symm), t.passes⟩, ?_, ?_⟩
  · rwa [hb, hs] at hback
  · cases t
    simp only [Position.mk.injEq, and_true, true_and]
    constructor
    · funext p; simp
    · rw [List.map_map]
      symm
      convert List.map_id _ using 2
      funext b p; simp

private theorem forces_comp (e : Point ≃ Point)
    (he : ∀ p q, adjacent (e p) (e q) ↔ adjacent p q)
    (player : Side) (k : Int) {s : Position}
    (h : Forces player (fun b => margin b ≤ k) s) :
    Forces player (fun b => margin b ≤ k)
      ⟨s.board ∘ e.symm, s.toMove, s.seen.map (· ∘ e.symm), s.passes⟩ := by
  induction h with
  | terminal twoPasses result =>
    exact .terminal twoPasses (by simpa [margin_comp e he] using result)
  | own turn legal _ ih =>
    exact .own turn (step_comp e he legal) ih
  | opponent turn live _ ih =>
    refine .opponent turn live fun t ht => ?_
    obtain ⟨t', ht', rfl⟩ := step_of_comp e he ht
    exact ih t' ht'

private theorem forces_opening_equiv (e : Point ≃ Point)
    (he : ∀ p q, adjacent (e p) (e q) ↔ adjacent p q)
    (p : Point)
    (h : Forces .white (fun b => margin b ≤ 7)
      ⟨Function.update empty (e p) (some .black), .white,
        [Function.update empty (e p) (some .black), empty], 0⟩) :
    Forces .white (fun b => margin b ≤ 7)
      ⟨Function.update empty p (some .black), .white,
        [Function.update empty p (some .black), empty], 0⟩ := by
  have he_symm : ∀ x y, adjacent (e.symm x) (e.symm y) ↔ adjacent x y := by
    intro x y
    simpa using (he (e.symm x) (e.symm y)).symm
  have hemp : empty ∘ e = empty := rfl
  have hup : Function.update empty (e p) (some .black) ∘ e =
      Function.update empty p (some .black) := by
    have := update_comp e.symm empty (e p) (some .black)
    simpa [hemp] using this.symm
  have hfc := forces_comp e.symm he_symm .white 7 h
  change Forces .white (fun b => margin b ≤ 7)
    ⟨Function.update empty (e p) (some .black) ∘ e, .white,
      [Function.update empty (e p) (some .black) ∘ e, empty ∘ e], 0⟩ at hfc
  rwa [hup, hemp] at hfc

private theorem adj_flipV (p q : Point) :
    adjacent (p.1.rev, p.2) (q.1.rev, q.2) ↔ adjacent p q := by
  simp only [adjacent, Fin.rev_inj, Fin.val_rev]
  omega

private theorem adj_flipH (p q : Point) :
    adjacent (p.1, p.2.rev) (q.1, q.2.rev) ↔ adjacent p q := by
  simp only [adjacent, Fin.rev_inj, Fin.val_rev]
  omega

private theorem adj_swap (p q : Point) :
    adjacent (p.2, p.1) (q.2, q.1) ↔ adjacent p q := by
  simp only [adjacent, or_comm]

private theorem place_empty_black (p : Point) :
    place empty .black p = Function.update empty p (some .black) := by
  have hcw : clear (Function.update empty p (some .black)) .white =
      Function.update empty p (some .black) := by
    funext q
    simp only [clear]
    split_ifs with h
    · exfalso
      by_cases hqp : q = p
      · subst hqp; simp at h
      · simp [Function.update_of_ne hqp, empty] at h
    · rfl
  rw [place, Side.other, hcw]
  funext q
  simp only [clear]
  split_ifs with h
  · exfalso
    have hqp : q = p := by
      by_contra hne
      simp [Function.update_of_ne hne, empty] at h
    subst hqp
    apply h.2
    refine ⟨by simp, q, .refl, ?_⟩
    by_cases h0 : q.1.val = 0
    · refine ⟨(⟨1, by omega⟩, q.2), ?_, ?_⟩
      · right; exact ⟨rfl, Or.inl (by dsimp; omega)⟩
      · have hne : ((⟨1, by omega⟩ : Fin 19), q.2) ≠ q := by
          intro heq
          have := congrArg (fun x : Point => x.1.val) heq
          dsimp at this; omega
        rw [Function.update_of_ne hne]; rfl
    · refine ⟨(⟨q.1.val - 1, by omega⟩, q.2), ?_, ?_⟩
      · right; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
      · have hne : ((⟨q.1.val - 1, by omega⟩ : Fin 19), q.2) ≠ q := by
          intro heq
          have := congrArg (fun x : Point => x.1.val) heq
          dsimp at this; omega
        rw [Function.update_of_ne hne]; rfl
  · rfl

private theorem margin_empty : margin empty = 0 := by
  classical
  have hscore : ∀ c : Side, score empty c = 0 := by
    intro c
    unfold score
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    simp only [not_or, not_and]
    refine ⟨by simp [empty], fun _ ⟨_, _, r, _, hr⟩ => by simp [empty] at hr⟩
  simp [margin, hscore]

/-- White can hold Black's margin to at most `7` after Black opens at tengen `(9, 9)`. -/
def H1 : Prop :=
  Forces .white (fun b => margin b ≤ 7)
    ⟨Function.update empty (9, 9) (some .black), .white,
      [Function.update empty (9, 9) (some .black), empty], 0⟩

/-- White can hold Black's margin to at most `7` after Black opens on lines 1–3 in the
`D₄`-fundamental octant (`0 ≤ r ≤ 2`, `r ≤ c ≤ 9`, `27` opening points). -/
def H2 : Prop :=
  ∀ p : Point, p.1.val ≤ 2 → p.1.val ≤ p.2.val → p.2.val ≤ 9 →
    Forces .white (fun b => margin b ≤ 7)
      ⟨Function.update empty p (some .black), .white,
        [Function.update empty p (some .black), empty], 0⟩

/-- White can hold Black's margin to at most `7` after Black opens on lines 4–9 in the
`D₄`-fundamental octant excluding tengen (`3 ≤ r ≤ c ≤ 9`, `(r, c) ≠ (9, 9)`, `27` points). -/
def H3 : Prop :=
  ∀ p : Point, 3 ≤ p.1.val → p.1.val ≤ p.2.val → p.2.val ≤ 9 → p ≠ (9, 9) →
    Forces .white (fun b => margin b ≤ 7)
      ⟨Function.update empty p (some .black), .white,
        [Function.update empty p (some .black), empty], 0⟩

theorem main : H1 → H2 → H3 → OMA.R_wp_what_is_the_perfect_value_of_komi_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_wp_what_is_the_perfect_value_of_komi_R1.H2
  refine Forces.opponent (by decide) (by decide) fun t ht => ?_
  cases ht with
  | pass _ =>
    exact Forces.own rfl (Step.pass _ (by decide))
      (Forces.terminal rfl (by dsimp [initial]; rw [margin_empty]; norm_num))
  | stone p _ _ _ =>
    dsimp [initial]
    rw [place_empty_black p]
    have hcanon : ∀ q : Point, q.1.val ≤ q.2.val → q.2.val ≤ 9 →
        Forces .white (fun b => margin b ≤ 7)
          ⟨Function.update empty q (some .black), .white,
            [Function.update empty q (some .black), empty], 0⟩ := by
      intro q hle h9
      by_cases hrow : q.1.val ≤ 2
      · exact h2 q hrow hle h9
      · by_cases htengen : q = (9, 9)
        · subst htengen; exact h1
        · exact h3 q (by omega) hle h9 htengen
    have hhalf : ∀ q : Point, q.1.val ≤ 9 → q.2.val ≤ 9 →
        Forces .white (fun b => margin b ≤ 7)
          ⟨Function.update empty q (some .black), .white,
            [Function.update empty q (some .black), empty], 0⟩ := by
      intro q hr hc
      by_cases hle : q.1.val ≤ q.2.val
      · exact hcanon q hle hc
      · exact forces_opening_equiv (Equiv.prodComm (Fin 19) (Fin 19)) adj_swap q
          (hcanon (q.2, q.1) (by dsimp; omega) hr)
    have hrow : ∀ q : Point, q.1.val ≤ 9 →
        Forces .white (fun b => margin b ≤ 7)
          ⟨Function.update empty q (some .black), .white,
            [Function.update empty q (some .black), empty], 0⟩ := by
      intro q hr
      by_cases hc : q.2.val ≤ 9
      · exact hhalf q hr hc
      · exact forces_opening_equiv (Equiv.prodCongr (Equiv.refl (Fin 19)) Fin.revPerm)
          adj_flipH q (hhalf (q.1, q.2.rev) hr (by simp [Fin.val_rev]; omega))
    by_cases hr : p.1.val ≤ 9
    · exact hrow p hr
    · exact forces_opening_equiv (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin 19)))
        adj_flipV p (hrow (p.1.rev, p.2) (by simp [Fin.val_rev]; omega))

end OMA.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1
