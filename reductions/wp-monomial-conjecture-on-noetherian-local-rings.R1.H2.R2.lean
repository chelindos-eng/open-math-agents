import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R1

/-!
# Hochster's monomial conjecture (d ≥ 2, t ≥ 1): reduction to complete local domains,
# dimension 2, and characteristic split

Parent: `wp-monomial-conjecture-on-noetherian-local-rings.R1.H2`.

We prove inside `main`:
1. Passing to the maximal-ideal-adic completion `R̂ = AdicCompletion (maximalIdeal R) R`
   preserves Noetherianity (via a surjective ring homomorphism from `MvPowerSeries (Fin n) R`),
   locality, completeness, the parameter radical property, and Krull dimension `d`
   (by Krull's height theorem for `≤ d` and flat going-down for `≥ d`).
2. Passing to a top-dimensional minimal prime quotient `R̂ ⧸ P` yields a complete Noetherian
   local domain of Krull dimension `d`, preserving the parameter system and completeness.
3. The weakly regular (Cohen–Macaulay) case holds directly by peeling powers one parameter at a time.
4. Splitting by dimension (`d = 2` vs `d ≥ 3`) and characteristic trichotomy reduces the open
   remainder to four strictly stronger settings, all for non-Cohen–Macaulay complete Noetherian
   local domains:
   * `H1`: dimension `d = 2` (all characteristics);
   * `H2`: dimension `d ≥ 3`, equal characteristic `p > 0` (`p` prime);
   * `H3`: dimension `d ≥ 3`, equal characteristic `0`;
   * `H4`: dimension `d ≥ 3`, mixed characteristic `(0, p)` (`p` prime).
-/

namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R1_H2_R2

open IsLocalRing RingTheory.Sequence

/-! ### Part 1: Noetherianity of adic completion via multivariate power series -/

private def deg {n : ℕ} (α : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, α i

private lemma deg_mono {n : ℕ} {α β : Fin n →₀ ℕ} (h : α ≤ β) : deg α ≤ deg β :=
  Finset.sum_le_sum fun i _ => h i

private noncomputable def B (n k : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range k).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩).filter
    (fun α => deg α < k)

private lemma mem_B {n k : ℕ} {α : Fin n →₀ ℕ} : α ∈ B n k ↔ deg α < k := by
  simp only [B, Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Function.Embedding.coeFn_mk]
  constructor
  · exact And.right
  · intro h
    refine ⟨⟨α, fun i => ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩, h⟩
    exact lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)) h

private lemma isLowerSet_B (n k : ℕ) : IsLowerSet (B n k : Set (Fin n →₀ ℕ)) := by
  intro α β hβα hα
  rw [Finset.mem_coe, mem_B] at hα ⊢
  exact lt_of_le_of_lt (deg_mono hβα) hα

private lemma prod_pow_mem_ideal_pow {R : Type} [CommRing R] {n : ℕ} (a : Fin n → R)
    (I : Ideal R) (ha : ∀ i, a i ∈ I) (α : Fin n →₀ ℕ) :
    (α.prod fun i e => a i ^ e) ∈ I ^ deg α := by
  have hprod : (α.prod fun i e => a i ^ e) = ∏ i : Fin n, a i ^ α i :=
    Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun i _ => pow_zero _)
  rw [hprod]
  have : ∀ s : Finset (Fin n), (∏ i ∈ s, a i ^ α i) ∈ I ^ (∑ i ∈ s, α i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.prod_cons, Finset.sum_cons, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ha i) (α i)) ih
  exact this Finset.univ

private lemma eval_mem_pow_of_disjoint {R : Type} [CommRing R] {n k : ℕ} (a : Fin n → R)
    (I : Ideal R) (ha : ∀ i, a i ∈ I) (p : MvPolynomial (Fin n) R)
    (hp : ∀ α, α ∈ p.support → k ≤ deg α) :
    MvPolynomial.eval a p ∈ I ^ k := by
  rw [MvPolynomial.eval_eq']
  refine Submodule.sum_mem _ fun α hα => ?_
  have hmem : (α.prod fun i e => a i ^ e) ∈ I ^ deg α := prod_pow_mem_ideal_pow a I ha α
  have hle : I ^ deg α ≤ I ^ k := Ideal.pow_le_pow_right (hp α hα)
  have heq : (∏ i : Fin n, a i ^ α i) = α.prod fun i e => a i ^ e := by
    symm
    exact Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun i _ => pow_zero _)
  rw [heq]
  exact Ideal.mul_mem_left _ _ (hle hmem)

private lemma deg_eq_of_isHomogeneous {R : Type} [CommRing R] {n d : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous d) {α : Fin n →₀ ℕ} (hα : α ∈ p.support) :
    deg α = d := by
  have hc : MvPolynomial.coeff α p ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  have hw := hp hc
  simpa [deg, Finsupp.weight_apply, Finsupp.sum_fintype] using hw

private noncomputable def evalTruncHom {R : Type} [CommRing R] {n : ℕ} (a : Fin n → R)
    (I : Ideal R) (ha : ∀ i, a i ∈ I) (k : ℕ) :
    MvPowerSeries (Fin n) R →+* R ⧸ (I ^ k • ⊤ : Ideal R) where
  toFun F :=
    Ideal.Quotient.mk (I ^ k • ⊤ : Ideal R)
      (MvPolynomial.eval a (MvPowerSeries.truncFinset R (B n k) F))
  map_one' := by
    cases k with
    | zero =>
      apply Ideal.Quotient.eq.mpr
      simp
    | succ k =>
      have h0 : (0 : Fin n →₀ ℕ) ∈ B n (k + 1) := by rw [mem_B]; simp [deg]
      rw [MvPowerSeries.truncFinset_one h0, map_one, map_one]
  map_mul' F G := by
    rw [← map_mul, ← map_mul]
    apply Ideal.Quotient.eq.mpr
    rw [show (I ^ k • ⊤ : Ideal R) = I ^ k by simp, ← map_sub]
    apply eval_mem_pow_of_disjoint a I ha
    intro α hα
    by_contra hlt
    push Not at hlt
    have hmemB : α ∈ B n k := mem_B.mpr hlt
    have hcoeff := MvPowerSeries.coeff_truncFinset_mul_truncFinset_eq_coeff_mul
      (isLowerSet_B n k) F G hmemB
    have hzero : MvPolynomial.coeff α
        (MvPowerSeries.truncFinset R (B n k) (F * G) -
          MvPowerSeries.truncFinset R (B n k) F * MvPowerSeries.truncFinset R (B n k) G) = 0 := by
      rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncFinset_of_mem _ hmemB, hcoeff, sub_self]
    exact (MvPolynomial.mem_support_iff.mp hα) hzero
  map_zero' := by simp
  map_add' F G := by simp [map_add]

private noncomputable def toAdicCompletion {R : Type} [CommRing R] {n : ℕ} (a : Fin n → R)
    (I : Ideal R) (ha : ∀ i, a i ∈ I) :
    MvPowerSeries (Fin n) R →+* AdicCompletion I R where
  toFun F :=
    ⟨fun k => evalTruncHom a I ha k F, by
      intro m k hmk
      change AdicCompletion.transitionMap I R hmk (evalTruncHom a I ha k F) =
        evalTruncHom a I ha m F
      dsimp only [evalTruncHom]
      rw [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        AdicCompletion.transitionMap_ideal_mk]
      apply Ideal.Quotient.eq.mpr
      rw [show (I ^ m • ⊤ : Ideal R) = I ^ m by simp, ← map_sub]
      apply eval_mem_pow_of_disjoint a I ha
      intro α hα
      by_contra hlt
      push Not at hlt
      have hmemM : α ∈ B n m := mem_B.mpr hlt
      have hmemK : α ∈ B n k := mem_B.mpr (lt_of_lt_of_le hlt hmk)
      have hzero : MvPolynomial.coeff α
          (MvPowerSeries.truncFinset R (B n k) F - MvPowerSeries.truncFinset R (B n m) F) = 0 := by
        rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncFinset_of_mem _ hmemK,
          MvPowerSeries.coeff_truncFinset_of_mem _ hmemM, sub_self]
      exact (MvPolynomial.mem_support_iff.mp hα) hzero⟩
  map_one' := by
    apply AdicCompletion.ext; intro k
    change evalTruncHom a I ha k 1 = (1 : AdicCompletion I R).val k
    rw [AdicCompletion.val_one, map_one]
  map_mul' F G := by
    apply AdicCompletion.ext; intro k
    change evalTruncHom a I ha k (F * G) = evalTruncHom a I ha k F * evalTruncHom a I ha k G
    exact map_mul (evalTruncHom a I ha k) F G
  map_zero' := by
    apply AdicCompletion.ext; intro k
    change evalTruncHom a I ha k 0 = (0 : AdicCompletion I R).val k
    rw [AdicCompletion.val_zero_apply, map_zero]
  map_add' F G := by
    apply AdicCompletion.ext; intro k
    change evalTruncHom a I ha k (F + G) = evalTruncHom a I ha k F + evalTruncHom a I ha k G
    exact map_add (evalTruncHom a I ha k) F G

/-- The adic completion of a Noetherian commutative ring at any ideal is Noetherian. -/
private lemma isNoetherianRing_adicCompletion {R : Type} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg R).mp ‹IsNoetherianRing R› I
  let e : Fin s.card ≃ s := s.equivFin.symm
  let n : ℕ := s.card
  let a : Fin n → R := fun i => (e i).val
  have hrange : Set.range a = (s : Set R) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).property
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [a]⟩
  have hspan : Ideal.span (Set.range a) = I := by rw [hrange, hs]
  have ha : ∀ i, a i ∈ I := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  let φ := toAdicCompletion a I ha
  have hsurj : Function.Surjective φ := by
    intro y
    have hlift : ∀ k : ℕ, ∃ r : R, Ideal.Quotient.mk (I ^ k • ⊤ : Ideal R) r = y.val k :=
      fun k => Ideal.Quotient.mk_surjective (y.val k)
    choose r hr using hlift
    have hp_exists : ∀ d : ℕ, ∃ p : MvPolynomial (Fin n) R,
        p.IsHomogeneous d ∧
        (if d = 0 then MvPolynomial.eval a p = r 1
         else MvPolynomial.eval a p = r (d + 1) - r d) := by
      intro d
      cases d with
      | zero =>
        exact ⟨MvPolynomial.C (r 1), MvPolynomial.isHomogeneous_C _ _, by simp⟩
      | succ d =>
        have hdiff : r (d + 2) - r (d + 1) ∈ (Ideal.span (Set.range a)) ^ (d + 1) := by
          rw [hspan]
          have hcompat : AdicCompletion.transitionMap I R (Nat.le_succ (d + 1)) (y.val (d + 2)) =
              y.val (d + 1) := y.property (Nat.le_succ (d + 1))
          rw [← hr (d + 2), ← hr (d + 1), AdicCompletion.transitionMap_ideal_mk] at hcompat
          simpa using Ideal.Quotient.eq.mp hcompat
        obtain ⟨p, hp_hom, hp_ev⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous a _).mp hdiff
        exact ⟨p, hp_hom, by simpa using hp_ev⟩
    choose p hp_hom hp_ev using hp_exists
    have hsum : ∀ k : ℕ, 1 ≤ k →
        ∑ d ∈ Finset.range k, MvPolynomial.eval a (p d) = r k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simpa using hp_ev 0
      | succ k hk ih =>
        rw [Finset.sum_range_succ, ih]
        have hk0 : k ≠ 0 := by omega
        have hevk := hp_ev k
        simp only [hk0, ↓reduceIte] at hevk
        rw [hevk, add_sub_cancel]
    let F : MvPowerSeries (Fin n) R := fun α => MvPolynomial.coeff α (p (deg α))
    refine ⟨F, ?_⟩
    apply AdicCompletion.ext
    intro k
    change evalTruncHom a I ha k F = y.val k
    cases k with
    | zero =>
      rw [← hr 0]
      apply Ideal.Quotient.eq.mpr
      simp
    | succ k =>
      have htrunc : MvPowerSeries.truncFinset R (B n (k + 1)) F =
          ∑ d ∈ Finset.range (k + 1), p d := by
        ext α
        rw [MvPolynomial.coeff_sum]
        by_cases hα : deg α < k + 1
        · rw [MvPowerSeries.coeff_truncFinset_of_mem _ (mem_B.mpr hα)]
          change MvPolynomial.coeff α (p (deg α)) =
            ∑ d ∈ Finset.range (k + 1), MvPolynomial.coeff α (p d)
          rw [Finset.sum_eq_single (deg α)]
          · intro d _ hd
            by_contra hc
            have hdeg := deg_eq_of_isHomogeneous (hp_hom d) (MvPolynomial.mem_support_iff.mpr hc)
            exact hd hdeg.symm
          · intro hnot
            exact absurd (Finset.mem_range.mpr hα) hnot
        · rw [MvPowerSeries.coeff_truncFinset_eq_zero _ (fun h => hα (mem_B.mp h))]
          symm
          apply Finset.sum_eq_zero
          intro d hd
          by_contra hc
          have hdeg := deg_eq_of_isHomogeneous (hp_hom d) (MvPolynomial.mem_support_iff.mpr hc)
          have hlt := Finset.mem_range.mp hd
          omega
      dsimp only [evalTruncHom]
      rw [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, htrunc, map_sum,
        hsum (k + 1) (Nat.succ_pos k), hr (k + 1)]
  exact isNoetherianRing_of_surjective _ _ φ hsurj

/-! ### Part 2: Reduction lemmas (completion, prime component, completeness, Krull dimension) -/

/-- Any ring homomorphism pulls back monomial nonmembership. -/
private lemma monomial_not_mem_of_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (d : ℕ) (x : Fin d → R) (t : ℕ)
    (h : (∏ i, f (x i)) ^ t ∉ Ideal.span (Set.range fun i => f (x i) ^ (t + 1))) :
    (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1)) := by
  intro hx
  apply h
  have hm := Ideal.mem_map_of_mem f hx
  rw [Ideal.map_span, ← Set.range_comp, map_pow, map_prod] at hm
  simpa only [Function.comp_def, map_pow] using hm

/-- Every commutative nontrivial ring of finite Krull dimension `d` has a prime ideal `P`
whose quotient `R ⧸ P` also has Krull dimension `d`.
-- Source: adapted from proofs/wp-monomial-conjecture-on-noetherian-local-rings.R3.H1.lean
-/
private lemma top_dim_prime (R : Type) [CommRing R] [Nontrivial R] (d : ℕ)
    (hd : ringKrullDim R = d) :
    ∃ P : Ideal R, P.IsPrime ∧ ringKrullDim (R ⧸ P) = d := by
  obtain ⟨l, hl⟩ := (Order.le_krullDim_iff (α := PrimeSpectrum R) (n := d)).mp
    (le_of_eq hd.symm)
  refine ⟨l.head.asIdeal, l.head.isPrime, le_antisymm ?_ ?_⟩
  · exact hd ▸ ringKrullDim_quotient_le _
  · rw [ringKrullDim_quotient]
    have mem : ∀ i, l i ∈ PrimeSpectrum.zeroLocus (R := R) (l.head.asIdeal : Set R) := by
      intro i
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      exact (l.monotone (Fin.zero_le i) : l.head ≤ l i)
    let m : LTSeries (PrimeSpectrum.zeroLocus (R := R) (l.head.asIdeal : Set R)) :=
      ⟨l.length, fun i => ⟨l i, mem i⟩, fun i => l.step i⟩
    have := Order.LTSeries.length_le_krullDim m
    rw [← hl]
    exact_mod_cast this

/-- Characteristic trichotomy for a local domain: equal characteristic `p > 0`,
equal characteristic `0`, or mixed characteristic `(0, p)`. -/
private lemma char_trichotomy (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] :
    (∃ p : ℕ, p.Prime ∧ CharP R p) ∨
    (CharZero R ∧ CharZero (ResidueField R)) ∨
    (CharZero R ∧ ∃ p : ℕ, p.Prime ∧ CharP (ResidueField R) p) := by
  rcases CharP.char_is_prime_or_zero R (ringChar R) with hRp | hR0
  · exact Or.inl ⟨ringChar R, hRp, ringChar.charP R⟩
  · have hRchar0 : CharP R 0 := hR0 ▸ ringChar.charP R
    have hRzero : CharZero R := CharP.charP_to_charZero R
    rcases CharP.char_is_prime_or_zero (ResidueField R) (ringChar (ResidueField R)) with hkp | hk0
    · exact Or.inr (Or.inr ⟨hRzero, ringChar (ResidueField R), hkp, ringChar.charP _⟩)
    · have hkchar0 : CharP (ResidueField R) 0 := hk0 ▸ ringChar.charP _
      have hkzero : CharZero (ResidueField R) := CharP.charP_to_charZero (ResidueField R)
      exact Or.inr (Or.inl ⟨hRzero, hkzero⟩)

/-- Surjective local ring homomorphisms preserve radical-equals-maximal-ideal. -/
private lemma radical_map_eq_maximalIdeal_of_surjective {R S : Type}
    [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) (hf : Function.Surjective f) (I : Ideal R)
    (hI : I.radical = maximalIdeal R) : (I.map f).radical = maximalIdeal S := by
  have e : Ideal.map f I.radical = maximalIdeal S := by
    rw [hI, map_maximalIdeal_of_surjective f hf]
  apply le_antisymm
  · have h : I.map f ≤ maximalIdeal S := e ▸ Ideal.map_mono (f := f) Ideal.le_radical
    exact (Ideal.radical_mono h).trans (Ideal.IsPrime.radical (inferInstance :
      (maximalIdeal S).IsPrime)).le
  · rw [← e]
    exact Ideal.map_radical_le f

/-- A local ring hom whose map of the maximal ideal is the target maximal ideal preserves
radical-equals-maximal-ideal. -/
private lemma radical_map_eq_maximalIdeal_of_map_eq {R S : Type}
    [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) (hm : (maximalIdeal R).map f = maximalIdeal S) (I : Ideal R)
    (hI : I.radical = maximalIdeal R) : (I.map f).radical = maximalIdeal S := by
  apply le_antisymm
  · have h : I.map f ≤ maximalIdeal S := hm ▸ hI ▸ Ideal.map_mono (f := f) Ideal.le_radical
    exact (Ideal.radical_mono h).trans (Ideal.IsPrime.radical (inferInstance :
      (maximalIdeal S).IsPrime)).le
  · rw [← hm, ← hI]
    exact Ideal.map_radical_le f

/-- A quotient of a complete Noetherian local ring by a prime ideal is complete with respect
to its maximal ideal. -/
private lemma isAdicComplete_quotient {R : Type} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (P : Ideal R) [P.IsPrime]
    [IsLocalRing (R ⧸ P)] :
    IsAdicComplete (maximalIdeal (R ⧸ P)) (R ⧸ P) := by
  let q : R →+* R ⧸ P := Ideal.Quotient.mk P
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hmq : (maximalIdeal R).map q = maximalIdeal (R ⧸ P) :=
    map_maximalIdeal_of_surjective q hq
  have hpow : ∀ n : ℕ, (maximalIdeal (R ⧸ P)) ^ n = ((maximalIdeal R) ^ n).map q := by
    intro n; rw [← hmq, Ideal.map_pow]
  have hH : IsHausdorff (maximalIdeal (R ⧸ P)) (R ⧸ P) := by
    refine ⟨fun x hx => ?_⟩
    have hmem : x ∈ ⨅ n : ℕ, (maximalIdeal (R ⧸ P)) ^ n := by
      rw [Ideal.mem_iInf]
      intro n
      have hn := hx n
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hn
      simpa using hn
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (R ⧸ P)).ne_top] at hmem
    simpa using hmem
  have hP : IsPrecomplete (maximalIdeal (R ⧸ P)) (R ⧸ P) := by
    refine ⟨fun f hf => ?_⟩
    have step : ∀ (n : ℕ) (x : R), q x = f n →
        ∃ y : R, q y = f (n + 1) ∧ y - x ∈ (maximalIdeal R) ^ n := by
      intro n x hx
      have hfn := hf (Nat.le_succ n)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hpow n] at hfn
      have hmem : f (n + 1) - f n ∈ ((maximalIdeal R) ^ n).map q := by
        have hneg := (((maximalIdeal R) ^ n).map q).neg_mem hfn
        rwa [neg_sub] at hneg
      rw [Ideal.mem_map_iff_of_surjective q hq] at hmem
      obtain ⟨δ, hδ, hδq⟩ := hmem
      refine ⟨x + δ, ?_, by simpa using hδ⟩
      rw [map_add, hx, hδq, add_sub_cancel]
    have h0 := hq (f 0)
    choose a0 ha0 using h0
    let lift : ∀ n : ℕ, {x : R // q x = f n} :=
      Nat.rec ⟨a0, ha0⟩ fun n prev =>
        let h := step n prev.1 prev.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    have hstep : ∀ n : ℕ, (lift (n + 1)).1 - (lift n).1 ∈ (maximalIdeal R) ^ n := by
      intro n
      exact (Classical.choose_spec (step n (lift n).1 (lift n).2)).2
    have hcauchy : ∀ {m n : ℕ}, m ≤ n →
        (lift m).1 ≡ (lift n).1 [SMOD ((maximalIdeal R) ^ m • ⊤ : Submodule R R)] := by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have hdiff : (lift n).1 - (lift m).1 ∈ (maximalIdeal R) ^ m := by
        induction n, hmn using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [show (lift (k + 1)).1 - (lift m).1 =
            ((lift (k + 1)).1 - (lift k).1) + ((lift k).1 - (lift m).1) by ring]
          exact Ideal.add_mem _ (Ideal.pow_le_pow_right hk (hstep k)) ih
      have hneg := ((maximalIdeal R) ^ m).neg_mem hdiff
      rwa [neg_sub] at hneg
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := maximalIdeal R) (M := R) (fun n => (lift n).1) hcauchy
    refine ⟨q L, fun n => ?_⟩
    have hn := hL n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hn ⊢
    rw [hpow n, ← (lift n).2, ← map_sub]
    exact Ideal.mem_map_of_mem q hn
  exact { toIsHausdorff := hH, toIsPrecomplete := hP }

/-- If `R̂ = AdicCompletion (maximalIdeal R) R` is Noetherian, then it preserves Krull dimension
given a system of parameters `x : Fin d → R`. -/
private lemma ringKrullDim_adicCompletion {R : Type} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (d : ℕ) (hd : ringKrullDim R = d)
    (x : Fin d → R) (hx : (Ideal.span (Set.range x)).radical = maximalIdeal R)
    [IsNoetherianRing (AdicCompletion (maximalIdeal R) R)] :
    ringKrullDim (AdicCompletion (maximalIdeal R) R) = d := by
  let Rhat := AdicCompletion (maximalIdeal R) R
  let f : R →+* Rhat := algebraMap R Rhat
  have hm : (maximalIdeal R).map f = maximalIdeal Rhat :=
    (AdicCompletion.maximalIdeal_eq_map (R := R)).symm
  have hrad : (Ideal.span (Set.range (f ∘ x))).radical = maximalIdeal Rhat := by
    have := radical_map_eq_maximalIdeal_of_map_eq f hm (Ideal.span (Set.range x)) hx
    rwa [Ideal.map_span, ← Set.range_comp] at this
  apply le_antisymm
  · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    have hmin : maximalIdeal Rhat ∈ (Ideal.span (Set.range (f ∘ x))).minimalPrimes := by
      refine ⟨⟨(maximalIdeal.isMaximal Rhat).isPrime, hrad ▸ Ideal.le_radical⟩, ?_⟩
      rintro q ⟨hq, hle⟩ _
      have := Ideal.radical_mono hle
      rwa [hrad, hq.radical] at this
    have hht := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes
      (Ideal.span (Set.range (f ∘ x))) (maximalIdeal Rhat) hmin
    have hcard : (Ideal.span (Set.range (f ∘ x))).spanRank.toENat ≤ d := by
      classical
      rw [Submodule.spanRank_toENat_eq_iInf_finset_card]
      let s : Finset Rhat := Finset.univ.image (f ∘ x)
      refine iInf_le_of_le ⟨s, by simp [s]; rfl⟩ ?_
      exact_mod_cast (Finset.card_image_le.trans (by simp : (Finset.univ : Finset (Fin d)).card ≤ d))
    exact WithBot.coe_le_coe.mpr (hht.trans hcard)
  · obtain ⟨l, hl⟩ := (Order.le_krullDim_iff (α := PrimeSpectrum R) (n := d)).mp
      (le_of_eq hd.symm)
    have hlast : l.last.asIdeal = maximalIdeal R := by
      by_contra hne
      have hlt : l.last < ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩ :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal l.last.isPrime.ne_top)
          (fun h => hne (congrArg PrimeSpectrum.asIdeal h))
      let l' : LTSeries (PrimeSpectrum R) :=
        l.snoc ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩ hlt
      have hle : ((l'.length : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R :=
        Order.LTSeries.length_le_krullDim l'
      rw [RelSeries.snoc_length, hl, hd] at hle
      have : d + 1 ≤ d := by exact_mod_cast hle
      omega
    have : (maximalIdeal Rhat).LiesOver l.last.asIdeal := by
      rw [hlast]
      exact ⟨(IsLocalRing.maximalIdeal_comap f).symm⟩
    have : Module.Flat R Rhat := AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
    obtain ⟨L, hLlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l (maximalIdeal Rhat)
    have := Order.LTSeries.length_le_krullDim L
    rw [hLlen, hl] at this
    exact_mod_cast this

/-! ### Part 3: The weakly regular (Cohen–Macaulay) case -/

private lemma jacobson_annihilator_self (R : Type) [CommRing R] [IsLocalRing R] :
    (Module.annihilator R R).jacobson = maximalIdeal R := by
  refine IsLocalRing.jacobson_eq_maximalIdeal _ ?_
  intro h
  have h1 : (1 : R) ∈ Module.annihilator R R := h ▸ Submodule.mem_top
  rw [Module.mem_annihilator] at h1
  have h2 := h1 1
  rw [smul_eq_mul, one_mul] at h2
  exact one_ne_zero h2

private lemma perm_reg {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {L L' : List R} (h : IsWeaklyRegular R L) (hp : L.Perm L')
    (hm : ∀ r ∈ L, r ∈ maximalIdeal R) : IsWeaklyRegular R L' :=
  h.of_perm_of_subset_jacobson_annihilator hp
    (fun r hr => (jacobson_annihilator_self R).symm ▸ hm r hr)

private lemma pow_head {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (b : R) (L : List R) (n : ℕ) (hn : 1 ≤ n) (hm : ∀ r ∈ b :: L, r ∈ maximalIdeal R)
    (h : IsWeaklyRegular R (b :: L)) : IsWeaklyRegular R (b ^ n :: L) := by
  have h1 : IsWeaklyRegular R (L ++ [b]) := perm_reg h (List.perm_append_singleton b L).symm hm
  rw [isWeaklyRegular_append_iff] at h1
  have h2 : IsWeaklyRegular R (L ++ [b ^ n]) := by
    rw [isWeaklyRegular_append_iff]
    refine ⟨h1.1, ?_⟩
    rw [isWeaklyRegular_cons_iff] at h1 ⊢
    exact ⟨h1.2.1.pow n, by simp⟩
  have hm' : ∀ r ∈ L ++ [b ^ n], r ∈ maximalIdeal R := by
    intro r hr
    rcases List.mem_append.mp hr with hL | hb
    · exact hm r (List.mem_cons_of_mem b hL)
    · rw [List.mem_singleton.mp hb]
      exact (maximalIdeal R).pow_mem_of_mem (hm b (List.mem_cons_self ..)) n hn
  exact perm_reg h2 (List.perm_append_singleton (b ^ n) L) hm'

private lemma pow_prefix {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (xs ys : List R) (n : ℕ) (hn : 1 ≤ n) (hm : ∀ r ∈ xs ++ ys, r ∈ maximalIdeal R)
    (h : IsWeaklyRegular R (xs ++ ys)) :
    IsWeaklyRegular R (xs.map (· ^ n) ++ ys) := by
  induction xs generalizing ys with
  | nil => simpa using h
  | cons a xs ih =>
    have h1 : IsWeaklyRegular R (a ^ n :: (xs ++ ys)) :=
      pow_head a (xs ++ ys) n hn hm h
    have hm1 : ∀ r ∈ xs ++ (a ^ n :: ys), r ∈ maximalIdeal R := by
      intro r hr
      rcases List.mem_append.mp hr with hxs | hcons
      · exact hm r (by simp [hxs])
      · rcases List.mem_cons.mp hcons with rfl | hys
        · exact (maximalIdeal R).pow_mem_of_mem (hm a (by simp)) n hn
        · exact hm r (by simp [hys])
    have hp1 : (a ^ n :: (xs ++ ys)).Perm (xs ++ (a ^ n :: ys)) :=
      ((List.perm_append_singleton (a ^ n) (xs ++ ys)).symm.trans
        (by rw [List.append_assoc])).trans
        (List.Perm.append_left xs (List.perm_append_singleton (a ^ n) ys))
    have hm_head : ∀ r ∈ a ^ n :: (xs ++ ys), r ∈ maximalIdeal R := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hrest
      · exact (maximalIdeal R).pow_mem_of_mem (hm a (by simp)) n hn
      · exact hm r (List.mem_cons_of_mem a hrest)
    have h2 : IsWeaklyRegular R (xs.map (· ^ n) ++ (a ^ n :: ys)) :=
      ih (a ^ n :: ys) hm1 (perm_reg h1 hp1 hm_head)
    have hm2 : ∀ r ∈ xs.map (· ^ n) ++ (a ^ n :: ys), r ∈ maximalIdeal R := by
      intro r hr
      rcases List.mem_append.mp hr with hmap | hcons
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmap
        exact (maximalIdeal R).pow_mem_of_mem (hm x (by simp [hx])) n hn
      · rcases List.mem_cons.mp hcons with rfl | hys
        · exact (maximalIdeal R).pow_mem_of_mem (hm a (by simp)) n hn
        · exact hm r (by simp [hys])
    have hp2 : (xs.map (· ^ n) ++ (a ^ n :: ys)).Perm (a ^ n :: (xs.map (· ^ n) ++ ys)) :=
      ((List.Perm.append_left _ (List.perm_append_singleton (a ^ n) ys).symm).trans
        (by rw [← List.append_assoc])).trans
        (List.perm_append_singleton (a ^ n) (xs.map (· ^ n) ++ ys))
    exact perm_reg h2 hp2 hm2

private lemma peel_reg {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (xs ys : List R) (t : ℕ) (ht : 1 ≤ t)
    (hm : ∀ r ∈ xs ++ ys, r ∈ maximalIdeal R)
    (hreg : IsWeaklyRegular R (xs ++ ys)) :
    xs.prod ^ t ∉ Ideal.ofList (xs.map (· ^ (t + 1)) ++ ys) := by
  induction xs generalizing ys with
  | nil =>
    intro hmem
    have hle : Ideal.ofList ys ≤ maximalIdeal R := by
      rw [Ideal.ofList, Ideal.span_le]
      intro r hr
      exact hm r (by simpa using hr)
    exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ (hle (by simpa using hmem)) isUnit_one)
  | cons a xs ih =>
    intro hmem
    let J : Ideal R := Ideal.ofList (xs.map (· ^ (t + 1)) ++ ys)
    have hJeq : Ideal.ofList (a ^ (t + 1) :: (xs.map (· ^ (t + 1)) ++ ys)) =
        Ideal.span {a ^ (t + 1)} ⊔ J := by
      change Ideal.span ({w | w ∈ a ^ (t + 1) :: (xs.map (· ^ (t + 1)) ++ ys)} : Set R) =
        Ideal.span {a ^ (t + 1)} ⊔ Ideal.span ({w | w ∈ xs.map (· ^ (t + 1)) ++ ys} : Set R)
      rw [← Ideal.span_union]
      congr 1; ext w; simp [List.mem_cons]
    rw [List.map_cons, List.cons_append, hJeq, Submodule.mem_sup] at hmem
    obtain ⟨u, hu, v, hv, huv⟩ := hmem
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
    have hprod : a ^ t * (xs.prod ^ t - a * r) ∈ J := by
      rw [List.prod_cons] at huv
      have : a ^ t * (xs.prod ^ t - a * r) = v := by
        calc a ^ t * (xs.prod ^ t - a * r)
            = (a * xs.prod) ^ t - a ^ (t + 1) * r := by ring
          _ = (a ^ (t + 1) * r + v) - a ^ (t + 1) * r := by
              rw [← huv]
          _ = v := by ring
      rwa [this]
    have hperm0 : (a :: (xs ++ ys)).Perm (xs ++ (a :: ys)) :=
      ((List.perm_append_singleton a (xs ++ ys)).symm.trans
        (by rw [List.append_assoc])).trans
        (List.Perm.append_left xs (List.perm_append_singleton a ys))
    have hm_all : ∀ r ∈ xs ++ (a :: ys), r ∈ maximalIdeal R := by
      intro r hr
      exact hm r (hperm0.symm.subset hr)
    have hreg_pow : IsWeaklyRegular R (xs.map (· ^ (t + 1)) ++ (a :: ys)) :=
      pow_prefix xs (a :: ys) (t + 1) (by omega) hm_all (perm_reg hreg hperm0 hm)
    have hperm_end : (xs.map (· ^ (t + 1)) ++ (a :: ys)).Perm
        ((xs.map (· ^ (t + 1)) ++ ys) ++ [a]) :=
      (List.Perm.append_left _ (List.perm_append_singleton a ys).symm).trans
        (by rw [← List.append_assoc])
    have hm_pow : ∀ w ∈ xs.map (· ^ (t + 1)) ++ (a :: ys), w ∈ maximalIdeal R := by
      intro w hw
      rcases List.mem_append.mp hw with hmap | hcons
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmap
        exact (maximalIdeal R).pow_mem_of_mem (hm x (by simp [hx])) (t + 1) (by omega)
      · rcases List.mem_cons.mp hcons with hwa | hys
        · rw [hwa]; exact hm a (by simp)
        · exact hm w (by simp [hys])
    have hreg_last : IsWeaklyRegular R ((xs.map (· ^ (t + 1)) ++ ys) ++ [a]) :=
      perm_reg hreg_pow hperm_end hm_pow
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_cons_iff] at hreg_last
    have hsmul : IsSMulRegular (R ⧸ J) (a ^ t) := by
      have htmp := hreg_last.2.1.pow t
      change IsSMulRegular (R ⧸ (J • ⊤ : Ideal R)) (a ^ t) at htmp
      rwa [smul_eq_mul, Ideal.mul_top] at htmp
    have hzero : Submodule.Quotient.mk (p := J) (a ^ t • (xs.prod ^ t - a * r)) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact hprod
    have hsub : xs.prod ^ t - a * r ∈ J := by
      have : a ^ t • (Submodule.Quotient.mk (p := J) (xs.prod ^ t - a * r)) = a ^ t • 0 := by
        rw [smul_zero, ← Submodule.Quotient.mk_smul, hzero]
      have hz := hsmul this
      exact (Submodule.Quotient.mk_eq_zero (p := J)).mp hz
    have hmem_next : xs.prod ^ t ∈ Ideal.ofList (xs.map (· ^ (t + 1)) ++ (a :: ys)) := by
      have heq : Ideal.ofList (xs.map (· ^ (t + 1)) ++ (a :: ys)) = Ideal.span {a} ⊔ J := by
        have hp : (xs.map (· ^ (t + 1)) ++ (a :: ys)).Perm (a :: (xs.map (· ^ (t + 1)) ++ ys)) :=
          ((List.Perm.append_left _ (List.perm_append_singleton a ys).symm).trans
            (by rw [← List.append_assoc])).trans
            (List.perm_append_singleton a (xs.map (· ^ (t + 1)) ++ ys))
        have hsp : Ideal.ofList (xs.map (· ^ (t + 1)) ++ (a :: ys)) =
            Ideal.ofList (a :: (xs.map (· ^ (t + 1)) ++ ys)) := by
          unfold Ideal.ofList; congr 1; ext w; exact hp.mem_iff
        rw [hsp]
        change Ideal.span ({w | w ∈ a :: (xs.map (· ^ (t + 1)) ++ ys)} : Set R) =
          Ideal.span {a} ⊔ Ideal.span ({w | w ∈ xs.map (· ^ (t + 1)) ++ ys} : Set R)
        rw [← Ideal.span_union]
        congr 1; ext w; simp [List.mem_cons]
      rw [heq, Submodule.mem_sup]
      exact ⟨a * r, Ideal.mem_span_singleton.mpr (dvd_mul_right a r),
        xs.prod ^ t - a * r, hsub, by ring⟩
    exact ih (a :: ys) hm_all (perm_reg hreg hperm0 hm) hmem_next

private lemma monomial_of_weaklyRegular {R : Type} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (d : ℕ) (x : Fin d → R)
    (hx : (Ideal.span (Set.range x)).radical = maximalIdeal R)
    (hreg : IsWeaklyRegular R (List.ofFn x)) (t : ℕ) (ht : 1 ≤ t) :
    (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1)) := by
  have hm : ∀ r ∈ List.ofFn x ++ [], r ∈ maximalIdeal R := by
    intro r hr
    rw [List.append_nil, List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    have : x i ∈ (Ideal.span (Set.range x)).radical := Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩)
    rwa [hx] at this
  have hpeel := peel_reg (List.ofFn x) [] t ht hm (by simpa using hreg)
  intro hmem
  apply hpeel
  have hprod : (List.ofFn x).prod = ∏ i, x i := List.prod_ofFn
  rw [hprod]
  have hspan : Ideal.ofList ((List.ofFn x).map (· ^ (t + 1)) ++ []) =
      Ideal.span (Set.range fun i => x i ^ (t + 1)) := by
    rw [List.append_nil, Ideal.ofList, List.map_ofFn]
    congr 1
    ext r
    simp [Function.comp_def]
  rwa [hspan]

/-! ### Target hypotheses -/

/-- Dimension 2 complete Noetherian local domains, non-Cohen–Macaulay. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R],
    ringKrullDim R = (2 : ℕ) →
    ∀ x : Fin 2 → R, (Ideal.span (Set.range x)).radical = maximalIdeal R →
    ¬ IsWeaklyRegular R (List.ofFn x) →
    ∀ t : ℕ, 1 ≤ t →
      (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1))

/-- Dimension ≥ 3, equal characteristic `p > 0`, complete Noetherian local domains, non-CM. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (p : ℕ), p.Prime → CharP R p →
    ∀ (d : ℕ), 3 ≤ d → ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = maximalIdeal R →
    ¬ IsWeaklyRegular R (List.ofFn x) →
    ∀ t : ℕ, 1 ≤ t →
      (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1))

/-- Dimension ≥ 3, equal characteristic `0`, complete Noetherian local domains, non-CM. -/
def H3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CharZero R] [CharZero (ResidueField R)]
    (d : ℕ), 3 ≤ d → ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = maximalIdeal R →
    ¬ IsWeaklyRegular R (List.ofFn x) →
    ∀ t : ℕ, 1 ≤ t →
      (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1))

/-- Dimension ≥ 3, mixed characteristic `(0, p)`, complete Noetherian local domains, non-CM. -/
def H4 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CharZero R] (p : ℕ), p.Prime →
    CharP (ResidueField R) p →
    ∀ (d : ℕ), 3 ≤ d → ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = maximalIdeal R →
    ¬ IsWeaklyRegular R (List.ofFn x) →
    ∀ t : ℕ, 1 ≤ t →
      (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R1.H2 := by
  intro h1 h2 h3 h4 R _ _ _ d hd x hx t hd2 ht1
  -- Step 1: Pass to the m-adic completion R̂ = AdicCompletion (maximalIdeal R) R
  let Rhat := AdicCompletion (maximalIdeal R) R
  have : IsNoetherianRing Rhat := isNoetherianRing_adicCompletion (maximalIdeal R)
  have : IsLocalRing Rhat := inferInstance
  have : IsAdicComplete (maximalIdeal Rhat) Rhat := inferInstance
  let f : R →+* Rhat := algebraMap R Rhat
  have hd_hat : ringKrullDim Rhat = d := ringKrullDim_adicCompletion d hd x hx
  have hm_hat : (maximalIdeal R).map f = maximalIdeal Rhat :=
    (AdicCompletion.maximalIdeal_eq_map (R := R)).symm
  have hx_hat : (Ideal.span (Set.range (f ∘ x))).radical = maximalIdeal Rhat := by
    have := radical_map_eq_maximalIdeal_of_map_eq f hm_hat (Ideal.span (Set.range x)) hx
    rwa [Ideal.map_span, ← Set.range_comp] at this
  apply monomial_not_mem_of_map f d x t
  -- Step 2: Pass to a top-dimensional minimal prime quotient Q = R̂ ⧸ P
  obtain ⟨P, hP, hD⟩ := top_dim_prime Rhat d hd_hat
  have : P.IsPrime := hP
  let q : Rhat →+* Rhat ⧸ P := Ideal.Quotient.mk P
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let : IsLocalRing (Rhat ⧸ P) := IsLocalRing.of_surjective' q hq
  have : IsDomain (Rhat ⧸ P) := Ideal.Quotient.isDomain P
  have : IsNoetherianRing (Rhat ⧸ P) := isNoetherianRing_of_surjective _ _ q hq
  have : IsAdicComplete (maximalIdeal (Rhat ⧸ P)) (Rhat ⧸ P) := isAdicComplete_quotient P
  have hx_q : (Ideal.span (Set.range (q ∘ f ∘ x))).radical = maximalIdeal (Rhat ⧸ P) := by
    have := radical_map_eq_maximalIdeal_of_surjective q hq (Ideal.span (Set.range (f ∘ x))) hx_hat
    rwa [Ideal.map_span, ← Set.range_comp] at this
  apply monomial_not_mem_of_map q d (f ∘ x) t
  -- Step 3: Handle the weakly regular (Cohen–Macaulay) case directly
  by_cases hreg : IsWeaklyRegular (Rhat ⧸ P) (List.ofFn (q ∘ f ∘ x))
  · exact monomial_of_weaklyRegular d (q ∘ f ∘ x) hx_q hreg t ht1
  -- Step 4: Split by dimension (d = 2 vs d ≥ 3) and characteristic trichotomy
  rcases eq_or_lt_of_le hd2 with rfl | hd3
  · exact h1 (Rhat ⧸ P) hD (q ∘ f ∘ x) hx_q hreg t ht1
  · rcases char_trichotomy (Rhat ⧸ P) with ⟨p, hp, hcp⟩ | ⟨hcz, hkcz⟩ | ⟨hcz, p, hp, hkcp⟩
    · exact h2 (Rhat ⧸ P) p hp hcp d hd3 hD (q ∘ f ∘ x) hx_q hreg t ht1
    · exact h3 (Rhat ⧸ P) d hd3 hD (q ∘ f ∘ x) hx_q hreg t ht1
    · exact h4 (Rhat ⧸ P) p hp hkcp d hd3 hD (q ∘ f ∘ x) hx_q hreg t ht1

end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R1_H2_R2
