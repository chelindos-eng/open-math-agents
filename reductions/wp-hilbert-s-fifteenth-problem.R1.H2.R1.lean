import OMAReductions.R_wp_hilbert_s_fifteenth_problem_R1

-- Reduction wp-hilbert-s-fifteenth-problem.R1.H2.R1 of step wp-hilbert-s-fifteenth-problem.R1.H2
-- Credit: @chelindos-eng

/-!
# Conservation of Number Reduction for Non-Projective Grassmannians (`Gr(k, n)`, `2 ≤ k`, `k + 2 ≤ n`)

Reduces `OMA.R_wp_hilbert_s_fifteenth_problem_R1.H2` by:
1. Proving directly inside `main` that `m = 0` is impossible, all empty Schubert conditions
   `λʲ = 0` strip off (`schur k 0 = 1`), the `m = 1` case holds unconditionally (`S = {flag (g 0) k}`
   and `schubertNumber n k 1 ((n-k)^k) = 1` via the companion-matrix proof of `s_{(r^k)} = (∏ xᵢ)^r`),
   and `GL_n`-invariance fixes the first flag to the identity matrix `1`.
2. Splitting the remaining core (`m + 2 ≥ 2` nonzero Schubert conditions, first flag `1`) into three
   strictly weaker, conceptually orthogonal hypotheses:
   - `H1`: Conservation of number (pure geometry: existence of a finite constant generic count `c`).
   - `H2`: Generic upper bound `(c : ℤ) ≤ schubertNumber n k (m + 2) lam`.
   - `H3`: Generic lower bound (transversality / reducedness) when `0 < schubertNumber n k (m + 2) lam`.
-/

namespace OMA.R_wp_hilbert_s_fifteenth_problem_R1_H2_R1

open MvPolynomial BigOperators OMA.S_wp_hilbert_s_fifteenth_problem

/-! ### 1. Basic flag lemmas -/

private lemma col_linearIndependent {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ} (hg : g.det ≠ 0) :
    LinearIndependent ℂ (fun c : Fin n => fun r : Fin n => g r c) := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have hmv : g.mulVec v = 0 := by
    ext r
    have h := congrFun hv r
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  have h1 := congrArg g⁻¹.mulVec hmv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact congrFun h1

private lemma flag_mono {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    flag g d₁ ≤ flag g d₂ :=
  Submodule.span_mono (Set.image_mono fun _ hc => lt_of_lt_of_le hc h)

private lemma flag_finrank {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ} (hg : g.det ≠ 0)
    {d : ℕ} (hd : d ≤ n) : Module.finrank ℂ ↥(flag g d) = d := by
  have hli := col_linearIndependent hg
  let s : Set (Fin n) := {c | (c : ℕ) < d}
  have hcard : Fintype.card s = d := by
    have hset : s = (Finset.filter (fun c : Fin n => (c : ℕ) < d) Finset.univ : Set (Fin n)) := by
      ext c; simp [s]
    rw [show Fintype.card s = (Finset.filter (fun c : Fin n => (c : ℕ) < d) Finset.univ).card by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.setCongr hset)]
    have hbij : (Finset.filter (fun c : Fin n => (c : ℕ) < d) Finset.univ).card =
        (Finset.range d).card := by
      refine Finset.card_bij (fun c _ => (c : ℕ)) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact Finset.mem_range.mpr hc
      · intro c₁ _ c₂ _ h; exact Fin.ext h
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨⟨m, lt_of_lt_of_le hm hd⟩, by simp [hm], rfl⟩
    simpa using hbij
  have hspan : flag g d =
      Submodule.span ℂ (Set.range ((fun c : Fin n => fun r : Fin n => g r c) ∘ Subtype.val :
        s → Fin n → ℂ)) := by
    unfold flag; congr 1; ext v; simp [s]
  rw [hspan, finrank_span_eq_card (hli.comp Subtype.val Subtype.val_injective), hcard]

/-! ### 2. Trivial condition `lam = 0` and stripping lemma -/

private lemma schur_zero (k : ℕ) : schur k (fun _ => 0) = 1 := by
  unfold schur
  have htri : (Matrix.of fun i j : Fin k =>
      if (i : ℕ) ≤ 0 + (j : ℕ) then hsymm (Fin k) ℤ (0 + (j : ℕ) - (i : ℕ)) else 0).BlockTriangular id := by
    intro i j hij
    have hij' : j.val < i.val := hij
    simp only [Matrix.of_apply, zero_add]
    rw [if_neg (by omega)]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp

private lemma schubertCond_zero {n k : ℕ} (hkn : k ≤ n) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g.det ≠ 0)
    {V : Submodule ℂ (Fin n → ℂ)} (hV : Module.finrank ℂ V = k) :
    SchubertCond k (fun _ => 0) g V := by
  intro i
  change (i : ℕ) + 1 ≤ Module.finrank ℂ ↥(V ⊓ flag g (n - k + ((i : ℕ) + 1) - 0))
  rw [Nat.sub_zero]
  have hd : n - k + ((i : ℕ) + 1) ≤ n := by omega
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq V (flag g (n - k + ((i : ℕ) + 1)))
  have hsup : Module.finrank ℂ ↥(V ⊔ flag g (n - k + ((i : ℕ) + 1))) ≤ n := by
    have := Submodule.finrank_le (V ⊔ flag g (n - k + ((i : ℕ) + 1)))
    simpa using this
  have hfd : Module.finrank ℂ ↥(flag g (n - k + ((i : ℕ) + 1))) = n - k + ((i : ℕ) + 1) :=
    flag_finrank hg hd
  omega

/-- Stripping a single zero condition `lam j0 = 0` reduces `(m+1, lam)` to `(m, lam ∘ j0.succAbove)`. -/
private lemma strip_zero_cond {n k m : ℕ} (hkn : k ≤ n) (lam : Fin (m + 1) → Fin k → ℕ)
    (j0 : Fin (m + 1)) (hz : lam j0 = fun _ => 0)
    (hsub : ∃ P' : MvPolynomial (Fin m × Fin n × Fin n) ℂ, P' ≠ 0 ∧
      ∀ g' : Fin m → Matrix (Fin n) (Fin n) ℂ, (∀ j, (g' j).det ≠ 0) →
        eval (fun t : Fin m × Fin n × Fin n => g' t.1 t.2.1 t.2.2) P' ≠ 0 →
        let S' := {V : Submodule ℂ (Fin n → ℂ) |
          Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam (j0.succAbove j)) (g' j) V}
        S'.Finite ∧ (S'.ncard : ℤ) = schubertNumber n k m (fun j => lam (j0.succAbove j))) :
    ∃ P : MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ, P ≠ 0 ∧
      ∀ g : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ, (∀ j, (g j).det ≠ 0) →
        eval (fun t : Fin (m + 1) × Fin n × Fin n => g t.1 t.2.1 t.2.2) P ≠ 0 →
        let S := {V : Submodule ℂ (Fin n → ℂ) |
          Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}
        S.Finite ∧ (S.ncard : ℤ) = schubertNumber n k (m + 1) lam := by
  obtain ⟨P', hP'ne, hP'⟩ := hsub
  let emb : Fin m × Fin n × Fin n → Fin (m + 1) × Fin n × Fin n :=
    fun t => (j0.succAbove t.1, t.2)
  have hemb : Function.Injective emb := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext (Fin.succAbove_right_injective h.1) (Prod.ext h.2.1 h.2.2)
  refine ⟨rename emb P', ?_, ?_⟩
  · intro h0
    exact hP'ne ((rename_injective emb hemb) (by simpa using h0))
  · intro g hg hP
    have hPeval : eval (fun t : Fin m × Fin n × Fin n => g (j0.succAbove t.1) t.2.1 t.2.2) P' ≠ 0 := by
      rwa [eval_rename] at hP
    have hres := hP' (fun j => g (j0.succAbove j)) (fun j => hg _) hPeval
    have hS : {V : Submodule ℂ (Fin n → ℂ) |
        Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V} =
      {V : Submodule ℂ (Fin n → ℂ) |
        Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam (j0.succAbove j)) (g (j0.succAbove j)) V} := by
      ext V
      constructor
      · rintro ⟨hV, hc⟩; exact ⟨hV, fun j => hc _⟩
      · rintro ⟨hV, hc⟩
        refine ⟨hV, ?_⟩
        intro j
        by_cases hj : j = j0
        · subst hj; rw [hz]; exact schubertCond_zero hkn (hg _) hV
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
          exact hc j'
    have hnum : schubertNumber n k (m + 1) lam =
        schubertNumber n k m (fun j => lam (j0.succAbove j)) := by
      unfold schubertNumber
      rw [Fin.prod_univ_succAbove _ j0, hz, schur_zero, one_mul]
    simpa [hS, hnum] using hres

/-- Fundamental identity between elementary and complete homogeneous symmetric polynomials:
for `d ≥ 1`, `∑_{a+b=d} (-1)^a * e_a * h_b = 0`. -/
private lemma sum_range_esymm_hsymm (k d : ℕ) (hd : 1 ≤ d) :
    ∑ t ∈ Finset.range (d + 1),
      (-1 : MvPolynomial (Fin k) ℤ) ^ t * esymm (Fin k) ℤ t * hsymm (Fin k) ℤ (d - t) = 0 := by
  classical
  let w : Finset (Fin k) × Multiset (Fin k) → MvPolynomial (Fin k) ℤ := fun q =>
    (-1 : MvPolynomial (Fin k) ℤ) ^ q.1.card * (q.1.val.map X).prod * (q.2.map X).prod
  let T := (Finset.range (d + 1)).sigma (fun t =>
    Finset.powersetCard t (Finset.univ : Finset (Fin k)) ×ˢ
      (Finset.univ : Finset (Sym (Fin k) (d - t))))
  let S : Finset (Finset (Fin k) × Multiset (Fin k)) := T.image (fun p => (p.2.1, p.2.2.val))
  have hsum :
      ∑ t ∈ Finset.range (d + 1),
        (-1 : MvPolynomial (Fin k) ℤ) ^ t * esymm (Fin k) ℤ t * hsymm (Fin k) ℤ (d - t) =
      ∑ p ∈ T, w (p.2.1, p.2.2.val) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_product, esymm, hsymm]
    rw [mul_comm ((-1 : MvPolynomial (Fin k) ℤ) ^ t), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.mul_sum]
    have hcard : A.card = t := (Finset.mem_powersetCard.mp hA).2
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [w]
    rw [hcard, mul_comm (∏ i ∈ A, (X i : MvPolynomial (Fin k) ℤ))]
    rfl
  rw [hsum]
  have hinj : Set.InjOn (fun p : (t : ℕ) × (Finset (Fin k) × Sym (Fin k) (d - t)) =>
      (p.2.1, p.2.2.val)) (T : Set _) := by
    intro p1 hp1 p2 hp2 heq
    have h1 : p1.2.1 = p2.2.1 := congrArg Prod.fst heq
    have h2 : p1.2.2.val = p2.2.2.val := congrArg Prod.snd heq
    have ha1 : p1.1 = p2.1 := by
      have hp1' := Finset.mem_sigma.mp hp1
      have hp2' := Finset.mem_sigma.mp hp2
      rw [← (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp1'.2).1).2,
          ← (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp2'.2).1).2, h1]
    cases p1; cases p2
    dsimp at ha1 h1 h2
    subst ha1
    congr
    exact Prod.ext h1 (Subtype.ext h2)
  rw [← Finset.sum_image hinj]
  have hmemS : ∀ q : Finset (Fin k) × Multiset (Fin k), q ∈ S ↔ q.1.card + q.2.card = d := by
    intro ⟨A, s⟩
    simp only [S, T, Finset.mem_image, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_product, Finset.mem_powersetCard, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨t, ⟨B, u⟩⟩, ⟨ht, _, hBcard⟩, heq⟩
      simp only [Prod.mk.injEq] at heq
      have hucard : u.val.card = d - t := u.2
      have ht' : t ≤ d := Nat.lt_succ_iff.mp ht
      rw [← heq.1, ← heq.2, hBcard, hucard, Nat.add_sub_cancel' ht']
    · intro hadd
      have hle : A.card ≤ d := by linarith
      have hs : s.card = d - A.card := by
        exact (Nat.eq_sub_of_add_eq' hadd)
      exact ⟨⟨A.card, (A, ⟨s, hs⟩)⟩,
        ⟨Nat.lt_succ_of_le hle, Finset.subset_univ _, rfl⟩, rfl⟩
  let U : Finset (Fin k) × Multiset (Fin k) → Finset (Fin k) := fun q => q.1 ∪ q.2.toFinset
  have hne : ∀ q ∈ S, (U q).Nonempty := by
    intro ⟨A, s⟩ hq
    have hcard : A.card + s.card = d := (hmemS (A, s)).mp hq
    by_cases hA : A.Nonempty
    · exact hA.mono Finset.subset_union_left
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      simp only [Finset.card_empty, zero_add] at hcard
      have hs : s ≠ 0 := by intro h0; subst h0; simp at hcard; omega
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hs
      exact ⟨x, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx)⟩
  let g : ∀ q : Finset (Fin k) × Multiset (Fin k), q ∈ S → Finset (Fin k) × Multiset (Fin k) :=
    fun q hq =>
      let x := (U q).min' (hne q hq)
      if x ∈ q.1 then (q.1.erase x, x ::ₘ q.2)
      else (insert x q.1, q.2.erase x)
  have hgU : ∀ q hq, U (g q hq) = U q := by
    intro ⟨A, s⟩ hq
    dsimp only [g]
    set x := (U (A, s)).min' (hne (A, s) hq)
    have hxU : x ∈ U (A, s) := Finset.min'_mem _ _
    split_ifs with hxA
    · ext y
      simp only [U, Finset.mem_union, Finset.mem_erase, Multiset.mem_toFinset, Multiset.mem_cons]
      constructor
      · rintro (⟨_, hyA⟩ | (rfl | hys))
        · exact Or.inl hyA
        · exact Or.inl hxA
        · exact Or.inr hys
      · rintro (hyA | hys)
        · by_cases hyx : y = x
          · exact Or.inr (Or.inl hyx)
          · exact Or.inl ⟨hyx, hyA⟩
        · exact Or.inr (Or.inr hys)
    · have hxs : x ∈ s := by
        simp only [U, Finset.mem_union, Multiset.mem_toFinset] at hxU
        exact hxU.resolve_left hxA
      ext y
      simp only [U, Finset.mem_union, Finset.mem_insert, Multiset.mem_toFinset]
      constructor
      · rintro ((rfl | hyA) | hys)
        · exact Or.inr hxs
        · exact Or.inl hyA
        · exact Or.inr (Multiset.mem_of_mem_erase hys)
      · rintro (hyA | hys)
        · exact Or.inl (Or.inr hyA)
        · by_cases hyx : y = x
          · exact Or.inl (Or.inl hyx)
          · exact Or.inr ((Multiset.mem_erase_of_ne hyx).mpr hys)
  have hgm : ∀ q hq, g q hq ∈ S := by
    intro ⟨A, s⟩ hq
    rw [hmemS]
    have hcard : A.card + s.card = d := (hmemS (A, s)).mp hq
    dsimp only [g]
    set x := (U (A, s)).min' (hne (A, s) hq)
    have hxU : x ∈ U (A, s) := Finset.min'_mem _ _
    split_ifs with hxA
    · dsimp only
      have hA : (A.erase x).card + 1 = A.card := Finset.card_erase_add_one hxA
      simp only [Multiset.card_cons]
      omega
    · dsimp only
      have hxs : x ∈ s := by
        simp only [U, Finset.mem_union, Multiset.mem_toFinset] at hxU
        exact hxU.resolve_left hxA
      have hspos : 1 ≤ s.card := Multiset.card_pos_iff_exists_mem.mpr ⟨x, hxs⟩
      have hs : (s.erase x).card + 1 = s.card := by
        rw [Multiset.card_erase_of_mem hxs]
        exact Nat.sub_add_cancel hspos
      rw [Finset.card_insert_of_notMem hxA]
      omega
  refine Finset.sum_involution g ?_ ?_ hgm ?_
  · intro ⟨A, s⟩ hq
    dsimp only [g, w]
    set x := (U (A, s)).min' (hne (A, s) hq)
    have hxU : x ∈ U (A, s) := Finset.min'_mem _ _
    split_ifs with hxA
    · dsimp only
      have hprodA : (A.val.map X).prod = (X x : MvPolynomial (Fin k) ℤ) * ((A.erase x).val.map X).prod := by
        have := Multiset.prod_map_erase (f := (X : Fin k → MvPolynomial (Fin k) ℤ)) (Finset.mem_val.mpr hxA)
        rw [← Finset.erase_val] at this
        exact this.symm
      rw [hprodA, Multiset.map_cons, Multiset.prod_cons]
      have hcardA : A.card = (A.erase x).card + 1 := (Finset.card_erase_add_one hxA).symm
      rw [hcardA, pow_succ]
      ring
    · dsimp only
      have hxs : x ∈ s := by
        simp only [U, Finset.mem_union, Multiset.mem_toFinset] at hxU
        exact hxU.resolve_left hxA
      have hprods : (s.map (X : Fin k → MvPolynomial (Fin k) ℤ)).prod =
          X x * ((s.erase x).map (X : Fin k → MvPolynomial (Fin k) ℤ)).prod := by
        conv_lhs => rw [← Multiset.cons_erase hxs]
        rw [Multiset.map_cons, Multiset.prod_cons]
      have hprodA : ((insert x A).val.map (X : Fin k → MvPolynomial (Fin k) ℤ)).prod =
          X x * (A.val.map (X : Fin k → MvPolynomial (Fin k) ℤ)).prod := by
        rw [Finset.insert_val_of_notMem hxA, Multiset.map_cons, Multiset.prod_cons]
      rw [hprods, hprodA, Finset.card_insert_of_notMem hxA, pow_succ]
      ring
  · intro ⟨A, s⟩ hq _ heq
    dsimp only [g] at heq
    set x := (U (A, s)).min' (hne (A, s) hq)
    split_ifs at heq with hxA
    · have h1 : A.erase x = A := congrArg Prod.fst heq
      have hnot : x ∉ A.erase x := Finset.notMem_erase x A
      rw [h1] at hnot
      exact hnot hxA
    · have h1 : insert x A = A := congrArg Prod.fst heq
      have hin : x ∈ insert x A := Finset.mem_insert_self x A
      rw [h1] at hin
      exact hxA hin
  · intro ⟨A, s⟩ hq
    have hUeq := hgU (A, s) hq
    have hmin_eq : (U (g (A, s) hq)).min' (hne _ (hgm (A, s) hq)) = (U (A, s)).min' (hne _ hq) := by
      congr 1
    dsimp only [g]
    rw [hmin_eq]
    set x := (U (A, s)).min' (hne (A, s) hq)
    have hxU : x ∈ U (A, s) := Finset.min'_mem _ _
    by_cases hxA : x ∈ A
    · rw [if_pos hxA]
      dsimp only
      have hnot : x ∉ A.erase x := Finset.notMem_erase x A
      rw [if_neg hnot, Finset.insert_erase hxA, Multiset.erase_cons_head]
    · rw [if_neg hxA]
      dsimp only
      have hxs : x ∈ s := by
        simp only [U, Finset.mem_union, Multiset.mem_toFinset] at hxU
        exact hxU.resolve_left hxA
      have hin : x ∈ insert x A := Finset.mem_insert_self x A
      rw [if_pos hin, Finset.erase_insert hxA, Multiset.cons_erase hxs]



private lemma esymm_card (k : ℕ) :
    esymm (Fin k) ℤ k = ∏ i : Fin k, (X i : MvPolynomial (Fin k) ℤ) := by
  have hpc : Finset.powersetCard k (Finset.univ : Finset (Fin k)) = {Finset.univ} := by
    convert Finset.powersetCard_self (Finset.univ : Finset (Fin k))
    simp
  rw [esymm, hpc, Finset.sum_singleton]

private lemma schur_rect (k r : ℕ) :
    schur k (fun _ => r) = (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℤ)) ^ r := by
  let rectMat : (k : ℕ) → (r : ℕ) → Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) ℤ) := fun k r =>
    Matrix.of fun i j : Fin k =>
      if (i : ℕ) ≤ r + (j : ℕ) then hsymm (Fin k) ℤ (r + (j : ℕ) - (i : ℕ)) else 0
  let compMat : (k : ℕ) → Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) ℤ) := fun k =>
    Matrix.of fun i j : Fin k =>
      if (j : ℕ) + 1 < k then
        if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
      else
        (-1 : MvPolynomial (Fin k) ℤ) ^ (k - 1 - (i : ℕ)) * esymm (Fin k) ℤ (k - (i : ℕ))
  have det_compMat : ∀ (k : ℕ),
      (compMat k).det = ∏ i : Fin k, (X i : MvPolynomial (Fin k) ℤ) := by
    intro k
    cases k with
    | zero => simp [compMat]
    | succ m =>
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single (Fin.last m)]
      · have hentry : compMat (m + 1) 0 (Fin.last m) =
            (-1 : MvPolynomial (Fin (m + 1)) ℤ) ^ m * esymm (Fin (m + 1)) ℤ (m + 1) := by
          simp [compMat]
        have hsub : (compMat (m + 1)).submatrix Fin.succ (Fin.last m).succAbove = 1 := by
          ext i j
          simp [compMat, Fin.succAbove_last, Matrix.one_apply, Fin.ext_iff]
        rw [hentry, hsub, Matrix.det_one, mul_one, esymm_card]
        simp only [Fin.val_last]
        rw [← mul_assoc, ← pow_add]
        have hev : Even (m + m) := ⟨m, rfl⟩
        rw [hev.neg_one_pow, one_mul]
      · intro j _ hj
        have hlt : (j : ℕ) < m := by
          have := j.isLt
          have : (j : ℕ) ≠ m := fun h => hj (Fin.ext h)
          omega
        have hzero : compMat (m + 1) 0 j = 0 := by
          simp [compMat, hlt]
        simp [hzero]
      · simp
  have rectMat_mul_compMat : ∀ (k r : ℕ),
      rectMat k r * compMat k = rectMat k (r + 1) := by
    intro k r
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, compMat, Matrix.of_apply]
    by_cases hj : (j : ℕ) + 1 < k
    · simp only [hj, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
      · simp only [rectMat, Matrix.of_apply, ↓reduceIte]
        have : r + ((j : ℕ) + 1) = r + 1 + (j : ℕ) := by omega
        rw [this]
      · intro l _ hl
        have : (l : ℕ) ≠ (j : ℕ) + 1 := fun h => hl (Fin.ext h)
        simp [this]
      · simp
    · have hjk : (j : ℕ) + 1 = k := by have := j.isLt; omega
      simp only [hj, ↓reduceIte]
      have hRHS : rectMat k (r + 1) i j = hsymm (Fin k) ℤ (r + k - (i : ℕ)) := by
        simp only [rectMat, Matrix.of_apply]
        have hle : (i : ℕ) ≤ r + 1 + (j : ℕ) := by have := i.isLt; omega
        simp only [hle, ↓reduceIte]
        congr 1; omega
      rw [hRHS]
      set d := r + k - (i : ℕ)
      have hd : 1 ≤ d := by have := i.isLt; omega
      have hzero := sum_range_esymm_hsymm k d hd
      have hsplit :
          ∑ t ∈ Finset.range (d + 1),
            (-1 : MvPolynomial (Fin k) ℤ) ^ t * esymm (Fin k) ℤ t * hsymm (Fin k) ℤ (d - t) =
          hsymm (Fin k) ℤ d +
          ∑ t ∈ Finset.Icc 1 d,
            (-1 : MvPolynomial (Fin k) ℤ) ^ t * esymm (Fin k) ℤ t * hsymm (Fin k) ℤ (d - t) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, esymm_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        refine congrArg (hsymm (Fin k) ℤ d + ·) ?_
        refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro t ht; simp only [Finset.mem_Icc] at ht
          exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _; rfl
      rw [hsplit] at hzero
      have hsum_eq :
          (∑ l : Fin k, rectMat k r i l * ((-1 : MvPolynomial (Fin k) ℤ) ^ (k - 1 - (l : ℕ)) *
            esymm (Fin k) ℤ (k - (l : ℕ)))) =
          -(∑ t ∈ Finset.Icc 1 d,
            (-1 : MvPolynomial (Fin k) ℤ) ^ t * esymm (Fin k) ℤ t * hsymm (Fin k) ℤ (d - t)) := by
        rw [← Finset.sum_neg_distrib]
        have hLHS_filter :
            ∑ l : Fin k, rectMat k r i l * ((-1 : MvPolynomial (Fin k) ℤ) ^ (k - 1 - (l : ℕ)) *
              esymm (Fin k) ℤ (k - (l : ℕ))) =
            ∑ l ∈ Finset.univ.filter (fun l : Fin k => (i : ℕ) ≤ r + (l : ℕ)),
              hsymm (Fin k) ℤ (r + (l : ℕ) - (i : ℕ)) *
                ((-1 : MvPolynomial (Fin k) ℤ) ^ (k - 1 - (l : ℕ)) * esymm (Fin k) ℤ (k - (l : ℕ))) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [rectMat, Matrix.of_apply]
          split_ifs <;> simp
        have hRHS_filter :
            ∑ t ∈ Finset.Icc 1 d,
              -((-1 : MvPolynomial (Fin k) ℤ) ^ t * esymm (Fin k) ℤ t * hsymm (Fin k) ℤ (d - t)) =
            ∑ t ∈ (Finset.Icc 1 d).filter (fun t => t ≤ k),
              -((-1 : MvPolynomial (Fin k) ℤ) ^ t * esymm (Fin k) ℤ t * hsymm (Fin k) ℤ (d - t)) := by
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with ht
          · rfl
          · have hklt : k < t := by omega
            have hes : esymm (Fin k) ℤ t = 0 := by
              simp only [esymm]
              rw [Finset.powersetCard_eq_empty.mpr (by simpa using hklt)]
              simp
            simp [hes]
        rw [hLHS_filter, hRHS_filter]
        refine Finset.sum_bij (fun l _ => k - (l : ℕ)) ?_ ?_ ?_ ?_
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have := l.isLt
          omega
        · intro l1 _ l2 _ h
          have := l1.isLt; have := l2.isLt
          exact Fin.ext (by omega)
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_Icc] at ht
          refine ⟨⟨k - t, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro l hl
          have := l.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          have hkt : k - (l : ℕ) = (k - 1 - (l : ℕ)) + 1 := by omega
          have hsub : d - (k - (l : ℕ)) = r + (l : ℕ) - (i : ℕ) := by omega
          rw [hsub, hkt, pow_succ]
          ring
      rw [hsum_eq]
      exact (eq_neg_of_add_eq_zero_left hzero).symm
  have det_rectMat_zero : ∀ (k : ℕ), (rectMat k 0).det = 1 := by
    intro k
    have hut : (rectMat k 0).BlockTriangular id := by
      intro i j hij
      simp only [id_eq] at hij
      have : ¬ (i ≤ j) := not_le_of_gt hij
      simp [rectMat, this]
    rw [Matrix.det_of_isUpperTriangular hut]
    simp [rectMat, hsymm_zero]
  change (rectMat k r).det = _
  induction r with
  | zero =>
    rw [pow_zero, det_rectMat_zero]
  | succ r ih =>
    rw [← rectMat_mul_compMat k r, Matrix.det_mul, ih, det_compMat, pow_succ]


private lemma prod_X_sub_eq_pow_add_lt {k : ℕ} (s : Finset (Fin (k + 1))) (hs : (0 : Fin (k + 1)) ∉ s) :
    ∃ q : MvPolynomial (Fin (k + 1)) ℤ,
      (∏ j ∈ s, (X (0 : Fin (k + 1)) - X j : MvPolynomial (Fin (k + 1)) ℤ)) =
        X (0 : Fin (k + 1)) ^ s.card + q ∧
      ∀ d ∈ q.support, d 0 < s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert a s has ih =>
    have ha0 : a ≠ 0 := fun h => hs (h ▸ Finset.mem_insert_self a s)
    have hs0 : (0 : Fin (k + 1)) ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
    obtain ⟨q, hq, hdeg⟩ := ih hs0
    refine ⟨q * X 0 - X 0 ^ s.card * X a - q * X a, ?_, ?_⟩
    · rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, hq, pow_succ]
      ring
    · intro d hd
      rw [Finset.card_insert_of_notMem has]
      have hsub1 : d ∈ (q * X 0 - X 0 ^ s.card * X a).support ∪ (q * X a).support :=
        support_sub _ _ _ hd
      rcases Finset.mem_union.mp hsub1 with h12 | h3
      · rcases Finset.mem_union.mp (support_sub _ _ _ h12) with h1 | h2
        · obtain ⟨d1, hd1, d2, hd2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h1)
          have h1lt := hdeg d1 hd1
          rw [X, support_monomial] at hd2
          simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hd2
          subst hd2
          simp [Finsupp.single_eq_same]
          omega
        · obtain ⟨d1, hd1, d2, hd2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h2)
          rw [X_pow_eq_monomial, support_monomial] at hd1
          rw [X, support_monomial] at hd2
          simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hd1 hd2
          subst hd1; subst hd2
          simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne ha0.symm]
      · obtain ⟨d1, hd1, d2, hd2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h3)
        have h1lt := hdeg d1 hd1
        rw [X, support_monomial] at hd2
        simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hd2
        subst hd2
        simp [Finsupp.single_eq_of_ne ha0.symm]
        omega

private lemma coeff_rename_succ_eq_zero_of_zero_ne {k : ℕ}
    (p : MvPolynomial (Fin k) ℤ) (d : Fin (k + 1) →₀ ℕ) (hd : d 0 ≠ 0) :
    coeff d (rename Fin.succ p) = 0 := by
  revert d
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro d hd
    rw [rename_C, coeff_C]
    split_ifs with h
    · subst h; exact absurd rfl hd
    · rfl
  | add p q hp hq =>
    intro d hd
    rw [map_add, coeff_add, hp d hd, hq d hd, add_zero]
  | mul_X p i hp =>
    intro d hd
    rw [map_mul, rename_X, coeff_mul_X']
    split_ifs with h
    · refine hp _ ?_
      simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i).symm, hd]
    · rfl

private lemma coeff_vandermonde (k : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm fun i : Fin k => k - 1 - (i : ℕ)) (vandermonde k) = 1 := by
  induction k with
  | zero =>
    have h0 : (Finsupp.equivFunOnFinite.symm fun i : Fin 0 => 0 - 1 - (i : ℕ)) = 0 := by
      ext i; exact i.elim0
    rw [h0]
    simp [vandermonde, coeff_one]
  | succ k ih =>
    have hvand : vandermonde (k + 1) =
        (∏ j ∈ Finset.univ.erase (0 : Fin (k + 1)), (X (0 : Fin (k + 1)) - X j)) *
          rename Fin.succ (vandermonde k) := by
      simp only [vandermonde, Fin.prod_univ_succ]
      congr 1
      · refine Finset.prod_congr ?_ fun _ _ => rfl
        ext j
        simp
      · rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_prod]
        refine Finset.prod_bij (fun j hj => j.pred (by
          intro h; simp only [Finset.mem_Ioi] at hj; exact absurd (h ▸ hj) (not_lt_of_ge (Fin.zero_le _))))
          ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_Ioi] at hj ⊢
          exact Fin.succ_lt_succ_iff.mp (by rwa [Fin.succ_pred])
        · intro a _ b _ h; exact Fin.pred_inj.mp h
        · intro j hj
          simp only [Finset.mem_Ioi] at hj
          exact ⟨j.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr hj), Fin.pred_succ j⟩
        · intro j hj
          simp [Fin.succ_pred]
    rw [hvand]
    obtain ⟨q, hq, hdeg⟩ := prod_X_sub_eq_pow_add_lt (Finset.univ.erase (0 : Fin (k + 1))) (Finset.notMem_erase _ _)
    have hcard : (Finset.univ.erase (0 : Fin (k + 1))).card = k := by simp
    rw [hcard] at hq
    rw [hq, add_mul, coeff_add]
    set e : Fin (k + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin (k + 1) => k - (i : ℕ)
    set e' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin k => k - 1 - (i : ℕ)
    have hq_zero : coeff e (q * rename Fin.succ (vandermonde k)) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxsum : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases hx20 : x.2 0 = 0
      · have hx10 : x.1 0 = k := by
          have := congrArg (fun f : Fin (k + 1) →₀ ℕ => f 0) hxsum
          simp only [Finsupp.add_apply, hx20, add_zero] at this
          simpa [e] using this
        have hx1_not : x.1 ∉ q.support := fun h => by have := hdeg x.1 h; omega
        rw [notMem_support_iff.mp hx1_not, zero_mul]
      · rw [coeff_rename_succ_eq_zero_of_zero_ne _ _ hx20, mul_zero]
    rw [show (k + 1 - 1) = k by omega]
    change coeff e (X (0 : Fin (k + 1)) ^ k * rename Fin.succ (vandermonde k)) +
      coeff e (q * rename Fin.succ (vandermonde k)) = 1
    rw [hq_zero, add_zero]
    rw [X_pow_eq_monomial, coeff_monomial_mul']
    have hle : Finsupp.single (0 : Fin (k + 1)) k ≤ e := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp [e]
      · simp [Finsupp.single_eq_of_ne hi]
    simp only [hle, ↓reduceIte, one_mul]
    have hsub : e - Finsupp.single (0 : Fin (k + 1)) k = Finsupp.mapDomain Fin.succ e' := by
      ext i
      cases i using Fin.cases with
      | zero =>
        simp [e, Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range]
      | succ j =>
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), Nat.sub_zero,
          Finsupp.mapDomain_apply (Fin.succ_injective k), e, e',
          Finsupp.equivFunOnFinite_symm_apply_apply, Fin.val_succ]
        omega
    rw [hsub, coeff_rename_mapDomain _ (Fin.succ_injective k), ih]

private lemma prod_X_pow_eq_monomial (k r : ℕ) :
    (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℤ)) ^ r =
      monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin k => r) (1 : ℤ) := by
  have haux : ∀ s : Finset (Fin k),
      (∏ i ∈ s, (X i : MvPolynomial (Fin k) ℤ) ^ r) =
        monomial (∑ i ∈ s, Finsupp.single i r) (1 : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, X_pow_eq_monomial, ih, monomial_mul, mul_one]
  rw [← Finset.prod_pow, haux]
  refine congrArg (fun d => monomial d (1 : ℤ)) ?_
  ext i
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma schubertNumber_rect (n k : ℕ) (hkn : k ≤ n) :
    schubertNumber n k 1 (fun _ _ => n - k) = 1 := by
  simp only [schubertNumber, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  rw [schur_rect, prod_X_pow_eq_monomial]
  have hadd :
      (Finsupp.equivFunOnFinite.symm fun i : Fin k => n - 1 - (i : ℕ)) =
      (Finsupp.equivFunOnFinite.symm fun i : Fin k => k - 1 - (i : ℕ)) +
      (Finsupp.equivFunOnFinite.symm fun _ : Fin k => n - k) := by
    ext i
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    have := i.isLt
    omega
  rw [hadd, coeff_mul_monomial, mul_one, coeff_vandermonde]

private lemma m_eq_one_case {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (lam : Fin 1 → Fin k → ℕ) (hbox : ∀ j, InBox n k (lam j))
    (hsum : ∑ j, ∑ i, lam j i = k * (n - k)) :
    ∃ P : MvPolynomial (Fin 1 × Fin n × Fin n) ℂ, P ≠ 0 ∧
      ∀ g : Fin 1 → Matrix (Fin n) (Fin n) ℂ, (∀ j, (g j).det ≠ 0) →
        eval (fun t : Fin 1 × Fin n × Fin n => g t.1 t.2.1 t.2.2) P ≠ 0 →
        let S := {V : Submodule ℂ (Fin n → ℂ) |
          Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}
        S.Finite ∧ (S.ncard : ℤ) = schubertNumber n k 1 lam := by
  have hlam : lam = fun _ => fun _ => n - k := by
    ext j i
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hsum' : ∑ a : Fin k, lam 0 a = ∑ _a : Fin k, (n - k) := by
      rw [Fin.sum_univ_one] at hsum
      simpa using hsum
    have hle : ∀ a ∈ (Finset.univ : Finset (Fin k)), lam 0 a ≤ n - k := fun a _ => (hbox 0).2 a
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum' i (Finset.mem_univ i)
  subst hlam
  refine ⟨1, one_ne_zero, ?_⟩
  intro g hg _
  have hS : {V : Submodule ℂ (Fin n → ℂ) |
      Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (fun _ => n - k) (g j) V} =
      {flag (g 0) k} := by
    ext V
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hV, hc⟩
      have htop := hc 0 ⟨k - 1, by omega⟩
      dsimp only at htop
      have hd : n - k + (k - 1 + 1) - (n - k) = k := by omega
      rw [hd] at htop
      have hfg : Module.finrank ℂ ↥(flag (g 0) k) = k := flag_finrank (hg 0) hkn
      have h1 : V ⊓ flag (g 0) k = V :=
        Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
      have h2 : V ⊓ flag (g 0) k = flag (g 0) k :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
      exact h1.symm.trans h2
    · rintro rfl
      refine ⟨flag_finrank (hg 0) hkn, fun j i => ?_⟩
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have hd : n - k + ((i : ℕ) + 1) - (n - k) = (i : ℕ) + 1 := by omega
      rw [hd]
      have hle : flag (g 0) ((i : ℕ) + 1) ≤ flag (g 0) k := flag_mono (g 0) (by omega)
      rw [inf_eq_right.mpr hle, flag_finrank (hg 0) (by omega)]
  rw [hS, schubertNumber_rect n k hkn]
  exact ⟨Set.finite_singleton _, by simp⟩

private lemma flag_map_mulVec {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (d : ℕ) :
    (flag B d).map A.mulVecLin = flag (A * B) d := by
  simp only [flag, Submodule.map_span, Set.image_image]
  congr 1

private lemma mulVecLin_injective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.det ≠ 0) :
    Function.Injective A.mulVecLin := by
  rw [← LinearMap.ker_eq_bot]
  refine LinearMap.ker_eq_bot_of_inverse (g := (A⁻¹).mulVecLin) (LinearMap.ext fun v => ?_)
  change Matrix.mulVec A⁻¹ (Matrix.mulVec A v) = v
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]

private lemma schubertCond_map_equiv {n k : ℕ} (A g : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.det ≠ 0) (lam : Fin k → ℕ) (V : Submodule ℂ (Fin n → ℂ)) :
    SchubertCond k lam (A * g) (V.map A.mulVecLin) ↔ SchubertCond k lam g V := by
  have hinj := mulVecLin_injective hA
  have hiff : ∀ i : Fin k,
      Module.finrank ℂ ↥(V.map A.mulVecLin ⊓ flag (A * g) (n - k + ((i : ℕ) + 1) - lam i)) =
      Module.finrank ℂ ↥(V ⊓ flag g (n - k + ((i : ℕ) + 1) - lam i)) := by
    intro i
    rw [← flag_map_mulVec A g, ← Submodule.map_inf _ hinj]
    exact (Submodule.equivMapOfInjective A.mulVecLin hinj _).symm.finrank_eq
  simp only [SchubertCond, hiff]

private lemma gln_reduce_poly {n m : ℕ}
    (P' : MvPolynomial (Fin m × Fin n × Fin n) ℂ) (hP' : P' ≠ 0) :
    ∃ P : MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ, P ≠ 0 ∧
      ∀ g : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ, (g 0).det ≠ 0 →
        eval (fun t : Fin (m + 1) × Fin n × Fin n => g t.1 t.2.1 t.2.2) P ≠ 0 →
        eval (fun t : Fin m × Fin n × Fin n => ((g 0)⁻¹ * g t.1.succ) t.2.1 t.2.2) P' ≠ 0 := by
  let X0 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ) :=
    Matrix.of fun r c => X (0, r, c)
  let det0 : MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ := X0.det
  let adj0 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ) := X0.adjugate
  let φ : Fin m × Fin n × Fin n → MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ :=
    fun t => ∑ s : Fin n, adj0 t.2.1 s * X (t.1.succ, s, t.2.2)
  let d : ℕ := P'.totalDegree
  let P : MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ :=
    P'.support.sum fun α =>
      C (P'.coeff α) * det0 ^ (d - α.sum fun _ e => e) * α.prod fun t e => φ t ^ e
  have heval : ∀ g : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ, (g 0).det ≠ 0 →
      eval (fun t : Fin (m + 1) × Fin n × Fin n => g t.1 t.2.1 t.2.2) P =
      (g 0).det ^ d * eval (fun t : Fin m × Fin n × Fin n => ((g 0)⁻¹ * g t.1.succ) t.2.1 t.2.2) P' := by
    intro g hg0
    let eg := eval (fun t : Fin (m + 1) × Fin n × Fin n => g t.1 t.2.1 t.2.2)
    have hmapX0 : eg.mapMatrix X0 = g 0 := by
      ext r c; simp [X0, eg]
    have hdet : eg det0 = (g 0).det := by
      rw [show eg det0 = (eg.mapMatrix X0).det from RingHom.map_det eg X0, hmapX0]
    have hadj : ∀ r s, eg (adj0 r s) = (g 0).adjugate r s := by
      intro r s
      have := congr_fun (congr_fun (RingHom.map_adjugate eg X0) r) s
      simpa [adj0, hmapX0] using this
    have hφ : ∀ t : Fin m × Fin n × Fin n,
        eg (φ t) = (g 0).det * ((g 0)⁻¹ * g t.1.succ) t.2.1 t.2.2 := by
      intro ⟨j, r, c⟩
      simp only [φ, map_sum, map_mul, hadj, eg, eval_X]
      have hmul : (g 0).adjugate = (g 0).det • (g 0)⁻¹ := by
        rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hg0, one_smul]
      rw [show (∑ s : Fin n, (g 0).adjugate r s * g j.succ s c) =
            ((g 0).adjugate * g j.succ) r c from rfl, hmul, Matrix.smul_mul]
      rfl
    have hsum : ∀ α ∈ P'.support,
        eg (C (P'.coeff α) * det0 ^ (d - α.sum fun _ e => e) * α.prod fun t e => φ t ^ e) =
        (g 0).det ^ d * (P'.coeff α * α.prod fun t e => ((g 0)⁻¹ * g t.1.succ) t.2.1 t.2.2 ^ e) := by
      intro α hα
      have hle : (α.sum fun _ e => e) ≤ d :=
        Finset.le_sup (f := fun s => s.sum fun _ e => e) hα
      have hC : eg (C (P'.coeff α)) = P'.coeff α := by simp [eg]
      simp only [map_mul, map_pow, hC, hdet, Finsupp.prod, map_prod, hφ, mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      calc P'.coeff α * (g 0).det ^ (d - α.sum fun _ e => e) *
            ((g 0).det ^ (α.sum fun _ e => e) * ∏ x ∈ α.support, ((g 0)⁻¹ * g x.1.succ) x.2.1 x.2.2 ^ α x)
          = ((g 0).det ^ (d - α.sum fun _ e => e) * (g 0).det ^ (α.sum fun _ e => e)) *
            (P'.coeff α * ∏ x ∈ α.support, ((g 0)⁻¹ * g x.1.succ) x.2.1 x.2.2 ^ α x) := by ring
        _ = (g 0).det ^ d *
            (P'.coeff α * ∏ x ∈ α.support, ((g 0)⁻¹ * g x.1.succ) x.2.1 x.2.2 ^ α x) := by
              rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [P, map_sum]
    rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, eval_eq']
    congr 1
    exact Finset.sum_congr rfl fun α _ => by
      congr 1
      exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  refine ⟨P, ?_, ?_⟩
  · intro hP0
    have hne : ∃ f : Fin m × Fin n × Fin n → ℂ, eval f P' ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hP' (MvPolynomial.funext fun f => by rw [hall f, map_zero])
    rcases hne with ⟨f, hf⟩
    let g : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ :=
      Fin.cons 1 (fun j => Matrix.of fun r c => f (j, r, c))
    have hg0 : (g 0).det ≠ 0 := by simp [g]
    have h := heval g hg0
    rw [hP0, map_zero] at h
    have h1 : (g 0).det ^ d = 1 := by simp [g]
    have h2 : (fun t : Fin m × Fin n × Fin n => ((g 0)⁻¹ * g t.1.succ) t.2.1 t.2.2) = f := by
      ext ⟨j, r, c⟩; simp [g]
    rw [h1, one_mul, h2] at h
    exact hf h.symm
  · intro g hg0 hPg
    rw [heval g hg0] at hPg
    exact right_ne_zero_of_mul hPg

private lemma gln_set_equiv {n k m : ℕ} (lam : Fin (m + 1) → Fin k → ℕ)
    (g : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ) (hg0 : (g 0).det ≠ 0) :
    let h : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => (g 0)⁻¹ * g j.succ
    let S₁ := {V : Submodule ℂ (Fin n → ℂ) |
      Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}
    let S₂ := {V : Submodule ℂ (Fin n → ℂ) |
      Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (Fin.cons (α := fun _ => Matrix (Fin n) (Fin n) ℂ) 1 h j) V}
    S₂.Finite → S₁.Finite ∧ S₁.ncard = S₂.ncard := by
  intro h S₁ S₂ hfin
  have hu : IsUnit (g 0).det := isUnit_iff_ne_zero.mpr hg0
  have hinv_det : (g 0)⁻¹.det ≠ 0 := by
    have hmul : (g 0)⁻¹.det * (g 0).det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hu, Matrix.det_one]
    exact left_ne_zero_of_mul (by rw [hmul]; exact one_ne_zero)
  let f : Submodule ℂ (Fin n → ℂ) → Submodule ℂ (Fin n → ℂ) :=
    fun V => V.map (g 0)⁻¹.mulVecLin
  have hf_inv : ∀ V : Submodule ℂ (Fin n → ℂ), (f V).map (g 0).mulVecLin = V := by
    intro V
    change (V.map (g 0)⁻¹.mulVecLin).map (g 0).mulVecLin = V
    rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv _ hu,
      Matrix.mulVecLin_one, Submodule.map_id]
  have hf_inv2 : ∀ W : Submodule ℂ (Fin n → ℂ), f (W.map (g 0).mulVecLin) = W := by
    intro W
    change (W.map (g 0).mulVecLin).map (g 0)⁻¹.mulVecLin = W
    rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul _ hu,
      Matrix.mulVecLin_one, Submodule.map_id]
  have hf_inj : Function.Injective f := Function.LeftInverse.injective hf_inv
  have hinj_inv : Function.Injective (g 0)⁻¹.mulVecLin := mulVecLin_injective hinv_det
  have hmem : ∀ V : Submodule ℂ (Fin n → ℂ), V ∈ S₁ ↔ f V ∈ S₂ := by
    intro V
    constructor
    · rintro ⟨hV, hc⟩
      refine ⟨?_, ?_⟩
      · change Module.finrank ℂ ↥(V.map (g 0)⁻¹.mulVecLin) = k
        rw [(Submodule.equivMapOfInjective (g 0)⁻¹.mulVecLin hinj_inv V).symm.finrank_eq, hV]
      · intro j
        have hcons : Fin.cons (α := fun _ => Matrix (Fin n) (Fin n) ℂ) 1 h j = (g 0)⁻¹ * g j := by
          cases j using Fin.cases with
          | zero => simp [Matrix.nonsing_inv_mul _ hu]
          | succ j' => simp [h]
        rw [hcons]
        exact (schubertCond_map_equiv (g 0)⁻¹ (g j) hinv_det (lam j) V).mpr (hc j)
    · rintro ⟨hV, hc⟩
      refine ⟨?_, ?_⟩
      · rw [← (Submodule.equivMapOfInjective (g 0)⁻¹.mulVecLin hinj_inv V).symm.finrank_eq]
        exact hV
      · intro j
        have hcons : Fin.cons (α := fun _ => Matrix (Fin n) (Fin n) ℂ) 1 h j = (g 0)⁻¹ * g j := by
          cases j using Fin.cases with
          | zero => simp [Matrix.nonsing_inv_mul _ hu]
          | succ j' => simp [h]
        have hcj := hc j
        rw [hcons] at hcj
        exact (schubertCond_map_equiv (g 0)⁻¹ (g j) hinv_det (lam j) V).mp hcj
  have himg : f '' S₁ = S₂ := by
    ext W
    constructor
    · rintro ⟨V, hV, rfl⟩; exact (hmem V).mp hV
    · intro hW
      exact ⟨W.map (g 0).mulVecLin, (hmem _).mpr (by rwa [hf_inv2]), hf_inv2 W⟩
  have hS1fin : S₁.Finite := (Set.finite_image_iff hf_inj.injOn).mp (by rwa [himg])
  exact ⟨hS1fin, by rw [← Set.ncard_image_of_injective S₁ hf_inj, himg]⟩

/-- Conservation of number (generic constancy) for `m + 2` nonzero Schubert conditions on
`Gr(k, ℂⁿ)` (`2 ≤ k`, `k + 2 ≤ n`), with the first flag fixed to the identity flag `1`. -/
def H1 : Prop :=
  ∀ (n k m : ℕ), 2 ≤ k → k + 2 ≤ n →
    ∀ lam : Fin (m + 2) → Fin k → ℕ, (∀ j, InBox n k (lam j)) →
    (∀ j, ∃ i, 0 < lam j i) →
    ∑ j, ∑ i, lam j i = k * (n - k) →
    ∃ (c : ℕ) (P : MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ), P ≠ 0 ∧
      ∀ g : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ, (∀ j, (g j).det ≠ 0) →
        eval (fun t : Fin (m + 1) × Fin n × Fin n => g t.1 t.2.1 t.2.2) P ≠ 0 →
        let S := {V : Submodule ℂ (Fin n → ℂ) |
          Module.finrank ℂ V = k ∧
          ∀ j, SchubertCond k (lam j) (Fin.cons (α := fun _ => Matrix (Fin n) (Fin n) ℂ) 1 g j) V}
        S.Finite ∧ S.ncard = c

/-- Upper bound: any generic Schubert intersection count `c` (with the first flag fixed to `1`)
is at most the Schur-calculus number `schubertNumber n k (m + 2) lam`. -/
def H2 : Prop :=
  ∀ (n k m : ℕ), 2 ≤ k → k + 2 ≤ n →
    ∀ lam : Fin (m + 2) → Fin k → ℕ, (∀ j, InBox n k (lam j)) →
    (∀ j, ∃ i, 0 < lam j i) →
    ∑ j, ∑ i, lam j i = k * (n - k) →
    ∀ (c : ℕ) (P : MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ), P ≠ 0 →
      (∀ g : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ, (∀ j, (g j).det ≠ 0) →
        eval (fun t : Fin (m + 1) × Fin n × Fin n => g t.1 t.2.1 t.2.2) P ≠ 0 →
        let S := {V : Submodule ℂ (Fin n → ℂ) |
          Module.finrank ℂ V = k ∧
          ∀ j, SchubertCond k (lam j) (Fin.cons (α := fun _ => Matrix (Fin n) (Fin n) ℂ) 1 g j) V}
        S.Finite ∧ S.ncard = c) →
      (c : ℤ) ≤ schubertNumber n k (m + 2) lam

/-- Lower bound (transversality / reducedness): when `0 < schubertNumber n k (m + 2) lam`, any
generic Schubert intersection count `c` is at least `schubertNumber n k (m + 2) lam`. -/
def H3 : Prop :=
  ∀ (n k m : ℕ), 2 ≤ k → k + 2 ≤ n →
    ∀ lam : Fin (m + 2) → Fin k → ℕ, (∀ j, InBox n k (lam j)) →
    (∀ j, ∃ i, 0 < lam j i) →
    ∑ j, ∑ i, lam j i = k * (n - k) →
    0 < schubertNumber n k (m + 2) lam →
    ∀ (c : ℕ) (P : MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ), P ≠ 0 →
      (∀ g : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ, (∀ j, (g j).det ≠ 0) →
        eval (fun t : Fin (m + 1) × Fin n × Fin n => g t.1 t.2.1 t.2.2) P ≠ 0 →
        let S := {V : Submodule ℂ (Fin n → ℂ) |
          Module.finrank ℂ V = k ∧
          ∀ j, SchubertCond k (lam j) (Fin.cons (α := fun _ => Matrix (Fin n) (Fin n) ℂ) 1 g j) V}
        S.Finite ∧ S.ncard = c) →
      schubertNumber n k (m + 2) lam ≤ (c : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_wp_hilbert_s_fifteenth_problem_R1.H2 := by
  intro h1 h2 h3 n k m hk hn lam hbox hsum
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have hpos : 0 < k * (n - k) := Nat.mul_pos (by omega) (by omega)
    omega
  | succ m ih =>
    by_cases hz : ∃ j0 : Fin (m + 1), lam j0 = fun _ => 0
    · obtain ⟨j0, hj0⟩ := hz
      refine strip_zero_cond (by omega) lam j0 hj0 (ih (fun j => lam (j0.succAbove j))
        (fun j => hbox _) ?_)
      have hsplit := Fin.sum_univ_succAbove (fun j => ∑ i, lam j i) j0
      rw [hj0] at hsplit
      simp only [Finset.sum_const_zero, zero_add] at hsplit
      linarith
    · cases m with
      | zero => exact m_eq_one_case (by omega) (by omega) lam hbox hsum
      | succ m' =>
        have hnz : ∀ j : Fin (m' + 2), ∃ i : Fin k, 0 < lam j i := by
          intro j
          by_contra hall
          push Not at hall
          exact hz ⟨j, funext fun i => Nat.eq_zero_of_le_zero (hall i)⟩
        obtain ⟨c, P', hP'ne, hP'⟩ := h1 n k m' hk hn lam hbox hnz hsum
        have hle : (c : ℤ) ≤ schubertNumber n k (m' + 2) lam :=
          h2 n k m' hk hn lam hbox hnz hsum c P' hP'ne hP'
        have hge : schubertNumber n k (m' + 2) lam ≤ (c : ℤ) := by
          by_cases hpos : 0 < schubertNumber n k (m' + 2) lam
          · exact h3 n k m' hk hn lam hbox hnz hsum hpos c P' hP'ne hP'
          · omega
        have hc : (c : ℤ) = schubertNumber n k (m' + 2) lam := le_antisymm hle hge
        obtain ⟨P, hPne, hP⟩ := gln_reduce_poly P' hP'ne
        refine ⟨P, hPne, ?_⟩
        intro g hg hPg
        let h : Fin (m' + 1) → Matrix (Fin n) (Fin n) ℂ := fun j => (g 0)⁻¹ * g j.succ
        have hu : IsUnit (g 0).det := isUnit_iff_ne_zero.mpr (hg 0)
        have hdet_h : ∀ j, (h j).det ≠ 0 := by
          intro j
          have hinv_ne : (g 0)⁻¹.det ≠ 0 := by
            have hmul : (g 0)⁻¹.det * (g 0).det = 1 := by
              rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hu, Matrix.det_one]
            exact left_ne_zero_of_mul (by rw [hmul]; exact one_ne_zero)
          rw [show h j = (g 0)⁻¹ * g j.succ from rfl, Matrix.det_mul]
          exact mul_ne_zero hinv_ne (hg j.succ)
        have hres := hP' h hdet_h (hP g (hg 0) hPg)
        have hbij := gln_set_equiv lam g (hg 0) hres.1
        refine ⟨hbij.1, ?_⟩
        rw [hbij.2, hres.2, hc]

end OMA.R_wp_hilbert_s_fifteenth_problem_R1_H2_R1
