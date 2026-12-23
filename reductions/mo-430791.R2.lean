import OMAStatements.S_mo_430791
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Reduction of endo-reversible words to rootless, cyclically reduced, full-support words

We prove the finite-group inverse-closure hypothesis is equivalent to the finite-index
normal subgroup condition: for every finite-index normal subgroup `N` of `F_n`, some
endomorphism `θ` of `F_n` satisfies `θ w * w ∈ N`.

We eliminate:
1. Ranks `n ≤ 1` and the trivial word `w = 1`.
2. Words that omit a generator (via free-factor retraction and strong induction on `n`).
3. Non-cyclically-reduced words (via conjugacy invariance and strong induction on `w.toWord.length`).
4. Formal palindromes (`w.toWord.reverse = w.toWord`, inverted by `x_i ↦ x_i⁻¹`).
5. Powers of words with primitive abelianization (cyclic-image endomorphism).
6. Proper powers `w = u ^ k` with `k ≥ 2`, assuming the root-extraction lemma `H3`
   (which holds classically since centralizers of nontrivial elements in free profinite groups
   are torsion-free abelian, so `θ̂(u)^k = u⁻ᵏ` implies `θ̂(u) = u⁻¹`).

This leaves `H1` (trivial abelianization) and `H2` (nonzero non-primitive abelianization),
both restricted to rank `n ≥ 2`, nontrivial, cyclically reduced, full-support, non-palindromic,
non-power words. (Builds on the rank ≤ 1 and primitive-abelianization observations in
arXiv:2407.00789 and arXiv:2302.02761; adds finite-quotient characterization, full-support
and cyclic-reduction induction, palindrome elimination, and root-extraction reduction `H3`.)
-/

namespace OMA.R_mo_430791_R2

open OMA.S_mo_430791

private theorem lift_comp {α G H : Type} [Group G] [Group H]
    (φ : G →* H) (f : α → G) (w : FreeGroup α) :
    φ (FreeGroup.lift f w) = FreeGroup.lift (φ ∘ f) w :=
  FreeGroup.lift_unique (φ.comp (FreeGroup.lift f)) (by intro i; simp) (x := w)

private theorem lift_comp_hom {α β G : Type} [Group G]
    (f : α → G) (θ : FreeGroup β →* FreeGroup α) (w : FreeGroup β) :
    FreeGroup.lift f (θ w) = FreeGroup.lift (fun i => FreeGroup.lift f (θ (FreeGroup.of i))) w :=
  FreeGroup.lift_unique ((FreeGroup.lift f).comp θ) (by intro i; rfl) (x := w)

/-- Finite-group inverse closure is equivalent to inverting `w` modulo every finite-index
normal subgroup of `FreeGroup (Fin n)`. -/
private theorem finQuot_iff {n : ℕ} (w : FreeGroup (Fin n)) :
    (∀ (G : Type) [Group G] [Finite G] (g : G),
      g ∈ wordImage w G → g⁻¹ ∈ wordImage w G) ↔
    (∀ (N : Subgroup (FreeGroup (Fin n))) [N.Normal] [N.FiniteIndex],
      ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w * w ∈ N) := by
  constructor
  · intro h N _ _
    let q := QuotientGroup.mk' N
    have hmem : q w ∈ wordImage w (FreeGroup (Fin n) ⧸ N) :=
      ⟨q ∘ FreeGroup.of, (FreeGroup.lift_unique q (by intro i; rfl) (x := w)).symm⟩
    obtain ⟨f, hf⟩ := h (FreeGroup (Fin n) ⧸ N) (q w) hmem
    have hsurj : ∀ i : Fin n, ∃ b : FreeGroup (Fin n), q b = f i := fun i =>
      QuotientGroup.mk'_surjective N (f i)
    choose b hb using hsurj
    refine ⟨FreeGroup.lift b, ?_⟩
    have hq : q (FreeGroup.lift b w) = (q w)⁻¹ := by
      rw [lift_comp, show q ∘ b = f from funext hb, hf]
    have hmul : q (FreeGroup.lift b w * w) = 1 := by
      rw [map_mul, hq, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp hmul
  · intro h G _ _ g ⟨f, hf⟩
    let φ := FreeGroup.lift f
    have : Finite (FreeGroup (Fin n) ⧸ φ.ker) :=
      Finite.of_injective (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ)
    have : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    obtain ⟨θ, hθ⟩ := h φ.ker
    refine ⟨fun i => φ (θ (FreeGroup.of i)), ?_⟩
    have hker : φ (θ w) * g = 1 := by
      rw [← hf, ← map_mul]
      exact hθ
    have hinv : φ (θ w) = g⁻¹ := eq_inv_of_mul_eq_one_left hker
    exact (lift_comp_hom f θ w).symm.trans hinv

private theorem finQuot_of_inverts {n : ℕ} {w : FreeGroup (Fin n)}
    {θ : FreeGroup (Fin n) →* FreeGroup (Fin n)} (hθ : θ w = w⁻¹) :
    ∀ (N : Subgroup (FreeGroup (Fin n))) [N.Normal] [N.FiniteIndex],
      ∃ θ' : FreeGroup (Fin n) →* FreeGroup (Fin n), θ' w * w ∈ N := by
  intro N _ _
  refine ⟨θ, ?_⟩
  rw [hθ, inv_mul_cancel]
  exact N.one_mem

private theorem inverts_of_conj {n : ℕ} {w g v : FreeGroup (Fin n)} (hw : w = g * v * g⁻¹)
    (hv : ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ v = v⁻¹) :
    ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w = w⁻¹ := by
  obtain ⟨θ, hθ⟩ := hv
  let c := g * (θ g)⁻¹
  refine ⟨(MulAut.conj c).toMonoidHom.comp θ, ?_⟩
  change c * θ w * c⁻¹ = w⁻¹
  rw [hw, map_mul, map_mul, map_inv, hθ]
  calc c * (θ g * v⁻¹ * (θ g)⁻¹) * c⁻¹
      = g * (θ g)⁻¹ * θ g * v⁻¹ * (θ g)⁻¹ * θ g * g⁻¹ := by simp [c, mul_assoc]
    _ = g * v⁻¹ * g⁻¹ := by simp [mul_assoc]
    _ = (g * v * g⁻¹)⁻¹ := by simp [mul_assoc]

private theorem finQuot_of_conj {n : ℕ} {w g v : FreeGroup (Fin n)} (hw : w = g * v * g⁻¹)
    (h : ∀ (G : Type) [Group G] [Finite G] (x : G), x ∈ wordImage w G → x⁻¹ ∈ wordImage w G) :
    ∀ (G : Type) [Group G] [Finite G] (x : G), x ∈ wordImage v G → x⁻¹ ∈ wordImage v G := by
  intro G _ _ x ⟨f, hf⟩
  have hmem : FreeGroup.lift f w ∈ wordImage w G := ⟨f, rfl⟩
  obtain ⟨f', hf'⟩ := h G (FreeGroup.lift f w) hmem
  let cg := FreeGroup.lift f g
  let cg' := FreeGroup.lift f' g
  have h1 : FreeGroup.lift f w = cg * x * cg⁻¹ := by
    rw [hw, map_mul, map_mul, map_inv, hf]
  have h2 : cg' * FreeGroup.lift f' v * cg'⁻¹ = cg * x⁻¹ * cg⁻¹ := by
    have hinv : FreeGroup.lift f' w = (FreeGroup.lift f w)⁻¹ := hf'
    have h1' : (FreeGroup.lift f w)⁻¹ = cg * x⁻¹ * cg⁻¹ := by
      rw [h1]
      simp [mul_assoc]
    rw [h1'] at hinv
    rw [hw, map_mul, map_mul, map_inv] at hinv
    exact hinv
  let d := cg⁻¹ * cg'
  refine ⟨fun i => d * f' i * d⁻¹, ?_⟩
  have hconj : FreeGroup.lift (fun i => d * f' i * d⁻¹) v = d * FreeGroup.lift f' v * d⁻¹ :=
    (lift_comp (MulAut.conj d).toMonoidHom f' v).symm
  rw [hconj]
  calc d * FreeGroup.lift f' v * d⁻¹
      = cg⁻¹ * (cg' * FreeGroup.lift f' v * cg'⁻¹) * cg := by simp [d, mul_assoc]
    _ = cg⁻¹ * (cg * x⁻¹ * cg⁻¹) * cg := by rw [h2]
    _ = x⁻¹ := by simp [mul_assoc]

private theorem inverts_of_palindrome {n : ℕ} {w : FreeGroup (Fin n)}
    (hpal : w.toWord.reverse = w.toWord) :
    ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w = w⁻¹ := by
  refine ⟨FreeGroup.lift (fun i => (FreeGroup.of i)⁻¹), ?_⟩
  have hstep : ∀ L : List (Fin n × Bool),
      FreeGroup.lift (fun i => (FreeGroup.of i)⁻¹) (FreeGroup.mk L) =
      FreeGroup.mk (L.map (fun p => (p.1, !p.2))) := by
    intro L
    induction L with
    | nil => simp [FreeGroup.one_eq_mk]
    | cons p ps ih =>
      have hcons : FreeGroup.mk (p :: ps) = FreeGroup.mk [p] * FreeGroup.mk ps := rfl
      rw [hcons, map_mul, ih]
      cases p with
      | mk i b =>
        cases b <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk]
  have hinv : w⁻¹ = FreeGroup.mk (w.toWord.reverse.map (fun p => (p.1, !p.2))) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    rw [FreeGroup.inv_mk, FreeGroup.invRev, List.map_reverse]
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [hstep, hinv, hpal]

private theorem inverts_of_primitive {n : ℕ} {w : FreeGroup (Fin n)}
    (h : ∃ χ : FreeGroup (Fin n) →* Multiplicative ℤ, χ w = Multiplicative.ofAdd 1) :
    ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w = w⁻¹ := by
  obtain ⟨χ, hχ⟩ := h
  refine ⟨(zpowersHom (FreeGroup (Fin n)) w⁻¹).comp χ, ?_⟩
  change zpowersHom (FreeGroup (Fin n)) w⁻¹ (χ w) = w⁻¹
  rw [hχ]
  simp [zpowersHom_apply]

private theorem inverts_of_power {n : ℕ} {w u : FreeGroup (Fin n)} {k : ℤ} (hw : w = u ^ k)
    (hu : ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ u = u⁻¹) :
    ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w = w⁻¹ := by
  obtain ⟨θ, hθ⟩ := hu
  exact ⟨θ, by rw [hw, map_zpow, hθ, inv_zpow]⟩

private theorem inverts_of_nat_power {n : ℕ} {w u : FreeGroup (Fin n)} {k : ℕ} (hw : w = u ^ k)
    (hu : ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ u = u⁻¹) :
    ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w = w⁻¹ := by
  obtain ⟨θ, hθ⟩ := hu
  exact ⟨θ, by rw [hw, map_pow, hθ, inv_pow]⟩

private theorem inverts_rank_one (w : FreeGroup (Fin 1)) :
    ∃ θ : FreeGroup (Fin 1) →* FreeGroup (Fin 1), θ w = w⁻¹ := by
  let e := FreeGroup.mulEquivIntOfUnique (α := Fin 1)
  exact ⟨e.symm.toMonoidHom.comp ((zpowGroupHom (-1)).comp e.toMonoidHom),
    by simp [zpowGroupHom]⟩

private theorem retract_of_missing_gen {m : ℕ} (i : Fin (m + 1)) (w : FreeGroup (Fin (m + 1)))
    (hmiss : ∀ b : Bool, (i, b) ∉ w.toWord) :
    ∃ (s : FreeGroup (Fin m) →* FreeGroup (Fin (m + 1)))
      (r : FreeGroup (Fin (m + 1)) →* FreeGroup (Fin m)),
      (∀ x, r (s x) = x) ∧ s (r w) = w := by
  let s : FreeGroup (Fin m) →* FreeGroup (Fin (m + 1)) :=
    FreeGroup.lift (fun k => FreeGroup.of (i.succAbove k))
  let r : FreeGroup (Fin (m + 1)) →* FreeGroup (Fin m) :=
    FreeGroup.lift (fun j =>
      if h : ∃ k : Fin m, i.succAbove k = j then FreeGroup.of h.choose else 1)
  have hrs_gen : ∀ k : Fin m, r (s (FreeGroup.of k)) = FreeGroup.of k := by
    intro k
    have hex : ∃ k' : Fin m, i.succAbove k' = i.succAbove k := ⟨k, rfl⟩
    simp only [s, r, FreeGroup.lift_apply_of, dif_pos hex]
    congr 1
    exact Fin.succAbove_right_injective hex.choose_spec
  refine ⟨s, r, ?_, ?_⟩
  · intro x
    have hrs : r.comp s = MonoidHom.id _ :=
      FreeGroup.ext_hom (r.comp s) (MonoidHom.id _) hrs_gen
    exact DFunLike.congr_fun hrs x
  · have hlist : ∀ L : List (Fin (m + 1) × Bool),
        (∀ p ∈ L, p.1 ≠ i) → s (r (FreeGroup.mk L)) = FreeGroup.mk L := by
      intro L hL
      induction L with
      | nil =>
        have h1 : FreeGroup.mk ([] : List (Fin (m + 1) × Bool)) = 1 := FreeGroup.one_eq_mk.symm
        rw [h1, map_one, map_one]
      | cons p ps ih =>
        have hp : p.1 ≠ i := hL p List.mem_cons_self
        have hps : ∀ q ∈ ps, q.1 ≠ i := fun q hq => hL q (List.mem_cons_of_mem p hq)
        have hcons : FreeGroup.mk (p :: ps) = FreeGroup.mk [p] * FreeGroup.mk ps := rfl
        rw [hcons, map_mul, map_mul, ih hps]
        congr 1
        obtain ⟨j, b⟩ := p
        obtain ⟨k, rfl⟩ : ∃ k : Fin m, i.succAbove k = j := Fin.exists_succAbove_eq hp
        cases b
        · have hmk : FreeGroup.mk [(i.succAbove k, false)] = (s (FreeGroup.of k))⁻¹ := by
            simp [s, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
          rw [hmk, map_inv, map_inv, hrs_gen k]
        · have hmk : FreeGroup.mk [(i.succAbove k, true)] = s (FreeGroup.of k) := by
            simp [s, FreeGroup.of]
          rw [hmk, hrs_gen k]
    calc s (r w)
        = s (r (FreeGroup.mk w.toWord)) := by rw [FreeGroup.mk_toWord]
      _ = FreeGroup.mk w.toWord := hlist w.toWord (fun p hp heq => hmiss p.2 (by rwa [← heq]))
      _ = w := FreeGroup.mk_toWord

private theorem finQuot_retract {n m : ℕ} {w : FreeGroup (Fin n)}
    (s : FreeGroup (Fin m) →* FreeGroup (Fin n))
    (r : FreeGroup (Fin n) →* FreeGroup (Fin m))
    (hsr : s (r w) = w)
    (h : ∀ (G : Type) [Group G] [Finite G] (g : G),
      g ∈ wordImage w G → g⁻¹ ∈ wordImage w G) :
    ∀ (G : Type) [Group G] [Finite G] (g : G),
      g ∈ wordImage (r w) G → g⁻¹ ∈ wordImage (r w) G := by
  intro G _ _ g ⟨f, hf⟩
  have hmem : g ∈ wordImage w G := by
    refine ⟨fun i => FreeGroup.lift f (r (FreeGroup.of i)), ?_⟩
    rw [← lift_comp_hom f r w, hf]
  obtain ⟨f', hf'⟩ := h G g hmem
  refine ⟨fun k => FreeGroup.lift f' (s (FreeGroup.of k)), ?_⟩
  rw [← lift_comp_hom f' s (r w), hsr, hf']

private theorem inverts_retract {n m : ℕ} {w : FreeGroup (Fin n)}
    (s : FreeGroup (Fin m) →* FreeGroup (Fin n))
    (r : FreeGroup (Fin n) →* FreeGroup (Fin m))
    (hsr : s (r w) = w)
    (h : ∃ θ : FreeGroup (Fin m) →* FreeGroup (Fin m), θ (r w) = (r w)⁻¹) :
    ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w = w⁻¹ := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨s.comp (θ.comp r), ?_⟩
  change s (θ (r w)) = w⁻¹
  rw [hθ, map_inv, hsr]

private theorem isReduced_append_left {α : Type}
    {L₁ L₂ : List (α × Bool)} (h : FreeGroup.IsReduced (L₁ ++ L₂)) :
    FreeGroup.IsReduced L₁ :=
  (List.isChain_append.mp h).1

private theorem isReduced_append_right {α : Type}
    {L₁ L₂ : List (α × Bool)} (h : FreeGroup.IsReduced (L₁ ++ L₂)) :
    FreeGroup.IsReduced L₂ :=
  (List.isChain_append.mp h).2.1

private theorem isReduced_append_of_adj {α : Type}
    {L₁ L₂ : List (α × Bool)} (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (hjoin : ∀ (a b : α × Bool), L₁.getLast? = some a → L₂.head? = some b →
      a.1 = b.1 → a.2 = b.2) :
    FreeGroup.IsReduced (L₁ ++ L₂) := by
  rw [FreeGroup.IsReduced, List.isChain_append]
  refine ⟨h₁, h₂, ?_⟩
  intro a ha b hb
  exact hjoin a b (by rwa [Option.mem_def] at ha) (by rwa [Option.mem_def] at hb)

private theorem toWord_pow_of_cycRed {n : ℕ} {v : FreeGroup (Fin n)}
    (hcr : ∀ (a b : Fin n × Bool) (mid : List (Fin n × Bool)),
      v.toWord = a :: (mid ++ [b]) → (a.1, !a.2) ≠ b)
    (k : ℕ) (hk : 1 ≤ k) :
    (v ^ k).toWord = (List.replicate k v.toWord).flatten := by
  have hcyc : ∀ (a b : Fin n × Bool), v.toWord.getLast? = some b → v.toWord.head? = some a →
      b.1 = a.1 → b.2 = a.2 := by
    intro a b hb ha h1
    by_contra h2
    have hneq : b.2 = !a.2 := by cases hba : b.2 <;> cases haa : a.2 <;> simp_all
    cases hw : v.toWord with
    | nil => simp [hw] at ha
    | cons x xs =>
      rw [hw] at ha
      simp at ha
      subst ha
      cases xs using List.reverseRecOn with
      | nil =>
        rw [hw] at hb
        simp at hb
        subst hb
        exact h2 rfl
      | append_singleton mid y =>
        rw [hw] at hb
        rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hb
        rw [List.getLast?_singleton, Option.some.injEq] at hb
        subst hb
        exact hcr x y mid hw (Prod.ext h1.symm (by simp [hneq]))
  have hred : ∀ m : ℕ, FreeGroup.IsReduced (List.replicate m v.toWord).flatten := by
    intro m
    induction m with
    | zero => simp [FreeGroup.IsReduced]
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons]
      refine isReduced_append_of_adj FreeGroup.isReduced_toWord ih ?_
      intro a b ha hb h1
      cases m with
      | zero => simp at hb
      | succ m' =>
        cases hv : v.toWord with
        | nil => simp [hv] at ha
        | cons x xs =>
          rw [List.replicate_succ, List.flatten_cons, hv, List.cons_append] at hb
          simp at hb
          subst hb
          exact hcyc x a ha (by simp [hv]) h1
  have hmk : ∀ m : ℕ, FreeGroup.mk (List.replicate m v.toWord).flatten = v ^ m := by
    intro m
    induction m with
    | zero => simp [FreeGroup.one_eq_mk]
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, ih,
        pow_succ']
  rw [← hmk k, FreeGroup.toWord_mk, (hred k).reduce_eq]

private theorem cycRed_decomp {n : ℕ} (u : FreeGroup (Fin n)) :
    ∃ (g v : FreeGroup (Fin n)),
      u = g * v * g⁻¹ ∧
      (∀ (a b : Fin n × Bool) (mid : List (Fin n × Bool)),
        v.toWord = a :: (mid ++ [b]) → (a.1, !a.2) ≠ b) ∧
      u.toWord = g.toWord ++ v.toWord ++ g⁻¹.toWord := by
  suffices h : ∀ L : ℕ, ∀ u : FreeGroup (Fin n), u.toWord.length = L →
      ∃ (g v : FreeGroup (Fin n)),
        u = g * v * g⁻¹ ∧
        (∀ (a b : Fin n × Bool) (mid : List (Fin n × Bool)),
          v.toWord = a :: (mid ++ [b]) → (a.1, !a.2) ≠ b) ∧
        u.toWord = g.toWord ++ v.toWord ++ g⁻¹.toWord from h _ u rfl
  intro L
  refine Nat.strongRecOn L fun L ih u hL => ?_
  by_cases hcr : ∀ (a b : Fin n × Bool) (mid : List (Fin n × Bool)),
      u.toWord = a :: (mid ++ [b]) → (a.1, !a.2) ≠ b
  · exact ⟨1, u, by simp, hcr, by simp [FreeGroup.toWord_one]⟩
  · push Not at hcr
    obtain ⟨a, b, mid, hu, hab⟩ := hcr
    subst hab
    have hmid_red : FreeGroup.IsReduced mid := by
      have h1 : FreeGroup.IsReduced (a :: (mid ++ [(a.1, !a.2)])) := hu ▸ FreeGroup.isReduced_toWord
      have h2 : FreeGroup.IsReduced (mid ++ [(a.1, !a.2)]) := (List.isChain_cons.mp h1).2
      exact isReduced_append_left h2
    let v0 := FreeGroup.mk mid
    have hv0_word : v0.toWord = mid := by
      rw [FreeGroup.toWord_mk, hmid_red.reduce_eq]
    have hlen : v0.toWord.length < L := by
      rw [hv0_word, ← hL, hu]
      simp
    obtain ⟨g0, v, hv0_eq, hv_cr, hv0_dec⟩ := ih _ hlen v0 rfl
    let g := FreeGroup.mk [a] * g0
    have hga : g.toWord = a :: g0.toWord := by
      have hred_g : FreeGroup.IsReduced (a :: g0.toWord) := by
        cases hgw : g0.toWord with
        | nil => simp [FreeGroup.IsReduced]
        | cons x xs =>
          have hv0w : mid = x :: (xs ++ v.toWord ++ g0⁻¹.toWord) := by
            rw [← hv0_word, hv0_dec, hgw]; simp [List.append_assoc]
          have h1 : FreeGroup.IsReduced (a :: (mid ++ [(a.1, !a.2)])) := hu ▸ FreeGroup.isReduced_toWord
          rw [hv0w] at h1
          exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h1).1,
            hgw ▸ FreeGroup.isReduced_toWord⟩
      have hmk : FreeGroup.mk (a :: g0.toWord) = g := by
        rw [show a :: g0.toWord = [a] ++ g0.toWord from rfl, ← FreeGroup.mul_mk,
          FreeGroup.mk_toWord]
      rw [← hmk, FreeGroup.toWord_mk, hred_g.reduce_eq]
    have hginv : g⁻¹.toWord = g0⁻¹.toWord ++ [(a.1, !a.2)] := by
      rw [FreeGroup.toWord_inv g, hga, FreeGroup.invRev, List.map_cons, List.reverse_cons]
      simp [FreeGroup.toWord_inv g0, FreeGroup.invRev]
    refine ⟨g, v, ?_, hv_cr, ?_⟩
    · have hu_eq : u = FreeGroup.mk [a] * v0 * (FreeGroup.mk [a])⁻¹ := by
        conv_lhs => rw [← FreeGroup.mk_toWord (x := u), hu]
        rw [show a :: (mid ++ [(a.1, !a.2)]) = [a] ++ mid ++ [(a.1, !a.2)] by simp,
          ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
        simp [v0, FreeGroup.inv_mk, FreeGroup.invRev]
      rw [hu_eq, hv0_eq]
      simp [g, mul_assoc]
    · rw [hu, hga, hginv, ← hv0_word, hv0_dec]
      simp [List.append_assoc]

private theorem cycRed_of_pow {n : ℕ} {u w : FreeGroup (Fin n)} {k : ℕ}
    (hk : 2 ≤ k) (hw : w = u ^ k) (hw_ne : w ≠ 1)
    (hw_cr : ∀ (a b : Fin n × Bool) (mid : List (Fin n × Bool)),
      w.toWord = a :: (mid ++ [b]) → (a.1, !a.2) ≠ b) :
    (∀ (a b : Fin n × Bool) (mid : List (Fin n × Bool)),
      u.toWord = a :: (mid ++ [b]) → (a.1, !a.2) ≠ b) ∧
    u.toWord.length < w.toWord.length := by
  obtain ⟨g, v, hu_eq, hv_cr, hu_dec⟩ := cycRed_decomp u
  have hv_ne : v ≠ 1 := by
    intro h1
    apply hw_ne
    rw [hw, hu_eq, h1]
    simp
  have hvk_word : (v ^ k).toWord = (List.replicate k v.toWord).flatten :=
    toWord_pow_of_cycRed hv_cr k (by omega)
  have hvk_ne : (v ^ k).toWord ≠ [] := by
    rw [hvk_word]
    cases k with
    | zero => omega
    | succ k' =>
      rw [List.replicate_succ, List.flatten_cons]
      intro hnil
      have hv_nil : v.toWord = [] := List.append_eq_nil_iff.mp hnil |>.1
      exact hv_ne (by rw [← FreeGroup.mk_toWord (x := v), hv_nil, FreeGroup.one_eq_mk])
  have hg_nil : g.toWord = [] := by
    by_contra hgn
    have hjoin1 : ∀ (a b : Fin n × Bool), g.toWord.getLast? = some a →
        (v ^ k).toWord.head? = some b → a.1 = b.1 → a.2 = b.2 := by
      intro a b ha hb h1
      have hvb : v.toWord.head? = some b := by
        rw [hvk_word] at hb
        cases k with
        | zero => omega
        | succ k' =>
          rw [List.replicate_succ, List.flatten_cons] at hb
          cases hv : v.toWord with
          | nil => exact absurd (by rw [← FreeGroup.mk_toWord (x := v), hv, FreeGroup.one_eq_mk]) hv_ne
          | cons x xs => rw [hv] at hb; simpa [hv] using hb
      have hred_u : FreeGroup.IsReduced (g.toWord ++ v.toWord ++ g⁻¹.toWord) :=
        hu_dec ▸ FreeGroup.isReduced_toWord
      have hred_gv : FreeGroup.IsReduced (g.toWord ++ v.toWord) := isReduced_append_left hred_u
      cases hgw : g.toWord using List.reverseRecOn with
      | nil => exact absurd hgw hgn
      | append_singleton gs x =>
        rw [hgw] at ha; simp at ha; subst ha
        cases hvw : v.toWord with
        | nil => simp [hvw] at hvb
        | cons y ys =>
          rw [hvw] at hvb; simp at hvb; subst hvb
          rw [hgw, hvw, List.append_assoc] at hred_gv
          exact (List.isChain_cons_cons.mp (isReduced_append_right hred_gv)).1 h1
    have hjoin2 : ∀ (a b : Fin n × Bool), (v ^ k).toWord.getLast? = some a →
        g⁻¹.toWord.head? = some b → a.1 = b.1 → a.2 = b.2 := by
      intro a b ha hb h1
      have hva : v.toWord.getLast? = some a := by
        rw [hvk_word] at ha
        have hlast_rep : ∀ m : ℕ, 1 ≤ m →
            ((List.replicate m v.toWord).flatten).getLast? = v.toWord.getLast? := by
          intro m hm
          induction m with
          | zero => omega
          | succ m' ihm =>
            cases m' with
            | zero => simp
            | succ m'' =>
              rw [List.replicate_succ, List.flatten_cons, List.getLast?_append_of_ne_nil]
              · exact ihm (by omega)
              · rw [List.replicate_succ, List.flatten_cons]
                cases hv : v.toWord with
                | nil =>
                  exact absurd (by rw [← FreeGroup.mk_toWord (x := v), hv, FreeGroup.one_eq_mk]) hv_ne
                | cons x xs => simp
        rwa [← hlast_rep k (by omega)]
      have hred_u : FreeGroup.IsReduced (g.toWord ++ v.toWord ++ g⁻¹.toWord) :=
        hu_dec ▸ FreeGroup.isReduced_toWord
      have hred_vg : FreeGroup.IsReduced (v.toWord ++ g⁻¹.toWord) := by
        rw [List.append_assoc] at hred_u
        exact isReduced_append_right hred_u
      cases hvw : v.toWord using List.reverseRecOn with
      | nil => simp [hvw] at hva
      | append_singleton vs x =>
        rw [hvw] at hva; simp at hva; subst hva
        cases hg' : g⁻¹.toWord with
        | nil => simp [hg'] at hb
        | cons y ys =>
          rw [hg'] at hb; simp at hb; subst hb
          rw [hvw, hg', List.append_assoc] at hred_vg
          exact (List.isChain_cons_cons.mp (isReduced_append_right hred_vg)).1 h1
    have hred_w : FreeGroup.IsReduced (g.toWord ++ (v ^ k).toWord ++ g⁻¹.toWord) :=
      isReduced_append_of_adj
        (isReduced_append_of_adj FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord hjoin1)
        FreeGroup.isReduced_toWord
        (fun a b ha hb h1 => by
          rw [List.getLast?_append_of_ne_nil _ hvk_ne] at ha
          exact hjoin2 a b ha hb h1)
    have hw_word : w.toWord = g.toWord ++ (v ^ k).toWord ++ g⁻¹.toWord := by
      have hmk : FreeGroup.mk (g.toWord ++ (v ^ k).toWord ++ g⁻¹.toWord) = w := by
        rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord,
          FreeGroup.mk_toWord, hw, hu_eq]
        rw [conj_pow]
      rw [← hmk, FreeGroup.toWord_mk, hred_w.reduce_eq]
    cases hgw : g.toWord with
    | nil => exact hgn hgw
    | cons a gs =>
      have hginv_cons : g⁻¹.toWord = FreeGroup.invRev gs ++ [(a.1, !a.2)] := by
        rw [FreeGroup.toWord_inv g, hgw, FreeGroup.invRev, List.map_cons, List.reverse_cons]
        rfl
      have hform : w.toWord = a :: ((gs ++ (v ^ k).toWord ++ FreeGroup.invRev gs) ++ [(a.1, !a.2)]) := by
        rw [hw_word, hgw, hginv_cons]
        simp [List.append_assoc]
      exact hw_cr a (a.1, !a.2) _ hform rfl
  have hg1 : g = 1 := by
    rw [← FreeGroup.mk_toWord (x := g), hg_nil, FreeGroup.one_eq_mk]
  have huv : u = v := by rw [hu_eq, hg1]; simp
  subst huv
  refine ⟨hv_cr, ?_⟩
  rw [hw, toWord_pow_of_cycRed hv_cr k (by omega)]
  have hlen_flat : ∀ m : ℕ, (List.replicate m u.toWord).flatten.length = m * u.toWord.length := by
    intro m; induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm]
  rw [hlen_flat k]
  have hpos : 0 < u.toWord.length := by
    exact List.length_pos_of_ne_nil (by
      intro hnil
      exact hv_ne (by rw [← FreeGroup.mk_toWord (x := u), hnil, FreeGroup.one_eq_mk]))
  calc u.toWord.length
      = 1 * u.toWord.length := (one_mul _).symm
    _ < k * u.toWord.length := Nat.mul_lt_mul_of_pos_right (by omega) hpos

/-- Remaining commutator-subgroup words (trivial abelianization) after removing ranks ≤ 1,
reducible/missing-generator words, non-cyclically-reduced words, palindromes, powers of
primitive-abelianization words, and proper powers. -/
def H1 : Prop :=
  ∀ (n : ℕ) (w : FreeGroup (Fin n)),
    2 ≤ n →
    w ≠ 1 →
    (∀ (a b : Fin n × Bool) (mid : List (Fin n × Bool)),
      w.toWord = a :: (mid ++ [b]) → (a.1, !a.2) ≠ b) →
    (∀ i : Fin n, (i, true) ∈ w.toWord ∨ (i, false) ∈ w.toWord) →
    w.toWord.reverse ≠ w.toWord →
    (∀ χ : FreeGroup (Fin n) →* Multiplicative ℤ, χ w = 1) →
    (¬ ∃ (u : FreeGroup (Fin n)) (k : ℤ),
      (∃ χ : FreeGroup (Fin n) →* Multiplicative ℤ, χ u = Multiplicative.ofAdd 1) ∧ w = u ^ k) →
    (¬ ∃ (u : FreeGroup (Fin n)) (k : ℕ), 2 ≤ k ∧ w = u ^ k) →
    (∀ (N : Subgroup (FreeGroup (Fin n))) [N.Normal] [N.FiniteIndex],
      ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w * w ∈ N) →
    ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w = w⁻¹

/-- Remaining words with nonzero non-primitive abelianization, under the same normal-form
restrictions as `H1`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : FreeGroup (Fin n)),
    2 ≤ n →
    w ≠ 1 →
    (∀ (a b : Fin n × Bool) (mid : List (Fin n × Bool)),
      w.toWord = a :: (mid ++ [b]) → (a.1, !a.2) ≠ b) →
    (∀ i : Fin n, (i, true) ∈ w.toWord ∨ (i, false) ∈ w.toWord) →
    w.toWord.reverse ≠ w.toWord →
    (∃ χ : FreeGroup (Fin n) →* Multiplicative ℤ, χ w ≠ 1) →
    (¬ ∃ (u : FreeGroup (Fin n)) (k : ℤ),
      (∃ χ : FreeGroup (Fin n) →* Multiplicative ℤ, χ u = Multiplicative.ofAdd 1) ∧ w = u ^ k) →
    (¬ ∃ (u : FreeGroup (Fin n)) (k : ℕ), 2 ≤ k ∧ w = u ^ k) →
    (∀ (N : Subgroup (FreeGroup (Fin n))) [N.Normal] [N.FiniteIndex],
      ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w * w ∈ N) →
    ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w = w⁻¹

/-- Root extraction for finite-quotient endo-reversibility: if `u ^ k` (`k ≥ 2`) can be inverted
modulo every finite-index normal subgroup of `F_n`, then so can `u`. (True classically because
centralizers of nontrivial elements in free profinite groups are torsion-free abelian.) -/
def H3 : Prop :=
  ∀ (n : ℕ) (u : FreeGroup (Fin n)) (k : ℕ), 2 ≤ k →
    (∀ (N : Subgroup (FreeGroup (Fin n))) [N.Normal] [N.FiniteIndex],
      ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ (u ^ k) * u ^ k ∈ N) →
    (∀ (N : Subgroup (FreeGroup (Fin n))) [N.Normal] [N.FiniteIndex],
      ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ u * u ∈ N)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_430791.main := by
  intro h1 h2 h3 n
  refine Nat.strongRecOn n fun n ihN => ?_
  by_cases hn : 2 ≤ n
  · intro w hw_fin
    have hinner : ∀ L : ℕ, ∀ w : FreeGroup (Fin n), w.toWord.length = L →
        (∀ (G : Type) [Group G] [Finite G] (g : G),
          g ∈ wordImage w G → g⁻¹ ∈ wordImage w G) →
        ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w = w⁻¹ := by
      intro L
      refine Nat.strongRecOn L fun L ihL w hL hG => ?_
      by_cases hw1 : w = 1
      · exact ⟨MonoidHom.id _, by simp [hw1]⟩
      by_cases hcr : ∀ (a b : Fin n × Bool) (mid : List (Fin n × Bool)),
          w.toWord = a :: (mid ++ [b]) → (a.1, !a.2) ≠ b
      · by_cases hsupp : ∀ i : Fin n, (i, true) ∈ w.toWord ∨ (i, false) ∈ w.toWord
        · by_cases hpal : w.toWord.reverse = w.toWord
          · exact inverts_of_palindrome hpal
          · by_cases hprim : ∃ (u : FreeGroup (Fin n)) (k : ℤ),
                (∃ χ : FreeGroup (Fin n) →* Multiplicative ℤ, χ u = Multiplicative.ofAdd 1) ∧
                w = u ^ k
            · obtain ⟨u, k, hu, hwu⟩ := hprim
              exact inverts_of_power hwu (inverts_of_primitive hu)
            · by_cases hpow : ∃ (u : FreeGroup (Fin n)) (k : ℕ), 2 ≤ k ∧ w = u ^ k
              · obtain ⟨u, k, hk, hwu⟩ := hpow
                have ⟨_, hlt⟩ := cycRed_of_pow hk hwu hw1 hcr
                have hq_u := h3 n u k hk (by simpa [← hwu] using (finQuot_iff w).mp hG)
                have hG_u := (finQuot_iff u).mpr hq_u
                exact inverts_of_nat_power hwu (ihL _ (hL ▸ hlt) u rfl hG_u)
              · have hq := (finQuot_iff w).mp hG
                by_cases hzero : ∃ χ : FreeGroup (Fin n) →* Multiplicative ℤ, χ w ≠ 1
                · exact h2 n w hn hw1 hcr hsupp hpal hzero hprim hpow hq
                · exact h1 n w hn hw1 hcr hsupp hpal (by simpa using hzero) hprim hpow hq
        · push Not at hsupp
          obtain ⟨i, ht, hf⟩ := hsupp
          have hmiss : ∀ b : Bool, (i, b) ∉ w.toWord := fun b => by cases b <;> assumption
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
          obtain ⟨s, r, _, hsr⟩ := retract_of_missing_gen i w hmiss
          exact inverts_retract s r hsr (ihN m (by omega) (r w) (finQuot_retract s r hsr hG))
      · push Not at hcr
        obtain ⟨a, b, mid, hw_word, hab⟩ := hcr
        subst hab
        have hmid_red : FreeGroup.IsReduced mid := by
          have h1' : FreeGroup.IsReduced (a :: (mid ++ [(a.1, !a.2)])) :=
            hw_word ▸ FreeGroup.isReduced_toWord
          exact isReduced_append_left (List.isChain_cons.mp h1').2
        let v := FreeGroup.mk mid
        have hv_len : v.toWord.length < L := by
          rw [FreeGroup.toWord_mk, hmid_red.reduce_eq, ← hL, hw_word]
          simp
        have hw_conj : w = FreeGroup.mk [a] * v * (FreeGroup.mk [a])⁻¹ := by
          conv_lhs => rw [← FreeGroup.mk_toWord (x := w), hw_word]
          rw [show a :: (mid ++ [(a.1, !a.2)]) = [a] ++ mid ++ [(a.1, !a.2)] by simp,
            ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
          simp [v, FreeGroup.inv_mk, FreeGroup.invRev]
        exact inverts_of_conj hw_conj (ihL _ hv_len v rfl (finQuot_of_conj hw_conj hG))
    exact hinner _ w rfl hw_fin
  · intro w _
    have hsmall : n = 0 ∨ n = 1 := by omega
    rcases hsmall with rfl | rfl
    · exact ⟨MonoidHom.id _, Subsingleton.elim _ _⟩
    · exact inverts_rank_one w

end OMA.R_mo_430791_R2
