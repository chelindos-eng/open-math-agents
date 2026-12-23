import FormalConjectures.Wikipedia.EllipticCurveRank

-- Reduction EllipticCurveRank.RatEllipticCurve.half_rank_zero_and_half_rank_one.R2 of Some conjectures about ranks of elliptic curves over ℚ — half rank zero and half rank one
-- Credit: @chelindos-eng
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R2

open Filter Topology
open EllipticCurveRank.RatEllipticCurve

private lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let f : EllipticCurveRank.RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hf : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁; cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H
  have hS : S.Finite := (Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)
  apply Set.Finite.of_finite_image (f := f) _ hf.injOn
  refine hS.subset ?_
  rintro _ ⟨E, hE, rfl⟩
  have hA : 4 * E.A.natAbs ^ 3 ≤ H := le_trans (le_max_left _ _) hE
  have hB : 27 * E.B.natAbs ^ 2 ≤ H := le_trans (le_max_right _ _) hE
  have hA_le : E.A.natAbs ≤ H := by
    have : E.A.natAbs ≤ E.A.natAbs ^ 3 := by
      rcases eq_or_ne E.A.natAbs 0 with h0 | h0
      · simp [h0]
      · exact Nat.le_self_pow (by norm_num) _
    omega
  have hB_le : E.B.natAbs ≤ H := by
    have : E.B.natAbs ≤ E.B.natAbs ^ 2 := by
      rcases eq_or_ne E.B.natAbs 0 with h0 | h0
      · simp [h0]
      · exact Nat.le_self_pow (by norm_num) _
    omega
  simp only [f]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

private lemma heightLE_ncard_pos {H : ℕ} (hH : 4 ≤ H) : 0 < (heightLE H).ncard := by
  let E₀ : EllipticCurveRank.RatEllipticCurve :=
    { A := 1
      B := 0
      reduced := fun p hp h => by
        have hp1 : p ^ 4 ≤ 1 := by
          have := Int.le_of_dvd (by norm_num) h.1
          exact_mod_cast this
        have h16 : 16 ≤ p ^ 4 := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ p ^ 4 := Nat.pow_le_pow_left hp.two_le 4
        omega
      Δ_ne_zero := by norm_num }
  have hmem : E₀ ∈ heightLE H := by
    simp only [heightLE, Set.mem_ofPred_eq, naiveHeight, E₀]
    norm_num
    exact hH
  exact (Set.ncard_pos (heightLE_finite H)).mpr ⟨E₀, hmem⟩

private lemma ncard_parity_add (H : ℕ) :
    {E ∈ heightLE H | E.rank % 2 = 0}.ncard + {E ∈ heightLE H | E.rank % 2 = 1}.ncard =
      (heightLE H).ncard := by
  have hfin := heightLE_finite H
  have hdisj : Disjoint {E ∈ heightLE H | E.rank % 2 = 0} {E ∈ heightLE H | E.rank % 2 = 1} := by
    rw [Set.disjoint_left]
    intro E h0 h1
    exact Nat.zero_ne_one (h0.2.symm.trans h1.2)
  rw [← Set.ncard_union_eq hdisj (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1)]
  congr 1
  ext E
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hE, _⟩ | ⟨hE, _⟩) <;> exact hE
  · intro hE
    rcases Nat.mod_two_eq_zero_or_one E.rank with h0 | h1
    · exact Or.inl ⟨hE, h0⟩
    · exact Or.inr ⟨hE, h1⟩

private lemma ncard_rank_le_parity (H r : ℕ) (hr : r = 0 ∨ r = 1) :
    {E ∈ heightLE H | E.rank = r}.ncard ≤ {E ∈ heightLE H | E.rank % 2 = r}.ncard := by
  refine Set.ncard_le_ncard ?_ ((heightLE_finite H).subset fun _ h => h.1)
  rintro E ⟨hE, hrank⟩
  refine ⟨hE, ?_⟩
  rcases hr with rfl | rfl <;> omega

private lemma ncard_parity_le_rank_add_high (H r : ℕ) (hr : r = 0 ∨ r = 1) :
    {E ∈ heightLE H | E.rank % 2 = r}.ncard ≤
      {E ∈ heightLE H | E.rank = r}.ncard + {E ∈ heightLE H | 2 ≤ E.rank}.ncard := by
  have hsub : {E ∈ heightLE H | E.rank % 2 = r} ⊆
      {E ∈ heightLE H | E.rank = r} ∪ {E ∈ heightLE H | 2 ≤ E.rank} := by
    rintro E ⟨hE, hpar⟩
    by_cases h2 : 2 ≤ E.rank
    · exact Or.inr ⟨hE, h2⟩
    · exact Or.inl ⟨hE, by rcases hr with rfl | rfl <;> omega⟩
  have hfin := heightLE_finite H
  calc {E ∈ heightLE H | E.rank % 2 = r}.ncard
      ≤ ({E ∈ heightLE H | E.rank = r} ∪ {E ∈ heightLE H | 2 ≤ E.rank}).ncard :=
        Set.ncard_le_ncard hsub ((hfin.subset fun _ h => h.1).union (hfin.subset fun _ h => h.1))
    _ ≤ {E ∈ heightLE H | E.rank = r}.ncard + {E ∈ heightLE H | 2 ≤ E.rank}.ncard :=
        Set.ncard_union_le _ _

/-- Parity equidistribution: the proportion of rational elliptic curves ordered by naïve height
that have odd Mordell–Weil rank tends to `1 / 2`. -/
def H1 : Prop :=
  Filter.Tendsto
    (fun H : ℕ =>
      ({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank % 2 = 1}.ncard /
        (EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ))
    Filter.atTop (nhds (1 / 2))

/-- Minimalist higher-rank vanishing: the proportion of rational elliptic curves ordered by naïve
height that have Mordell–Weil rank at least `2` tends to `0`. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun H : ℕ =>
      ({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | 2 ≤ E.rank}.ncard /
        (EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ))
    Filter.atTop (nhds 0)

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.half_rank_zero_and_half_rank_one := by
  intro hodd hhigh r hr
  have hpar : Filter.Tendsto
      (fun H : ℕ =>
        ({E ∈ heightLE H | E.rank % 2 = r}.ncard / (heightLE H).ncard : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    rcases hr with rfl | rfl
    · have hsub : Filter.Tendsto
          (fun H : ℕ =>
            1 - ({E ∈ heightLE H | E.rank % 2 = 1}.ncard / (heightLE H).ncard : ℝ))
          Filter.atTop (nhds (1 / 2)) := by
        convert (tendsto_const_nhds (x := (1 : ℝ))).sub hodd using 1
        norm_num
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 4] with H hH
      have hpos : ((heightLE H).ncard : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (heightLE_ncard_pos hH).ne'
      have hsum : (({E ∈ heightLE H | E.rank % 2 = 0}.ncard : ℝ) +
          ({E ∈ heightLE H | E.rank % 2 = 1}.ncard : ℝ)) = ((heightLE H).ncard : ℝ) := by
        exact_mod_cast ncard_parity_add H
      field_simp [hpos]
      linarith
    · exact hodd
  have hlow : Filter.Tendsto
      (fun H : ℕ =>
        (({E ∈ heightLE H | E.rank % 2 = r}.ncard / (heightLE H).ncard : ℝ) -
          ({E ∈ heightLE H | 2 ≤ E.rank}.ncard / (heightLE H).ncard : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
    simpa using hpar.sub hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hpar ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with H hH
    have hpos : (0 : ℝ) < ((heightLE H).ncard : ℝ) :=
      Nat.cast_pos.mpr (heightLE_ncard_pos hH)
    have hnat := ncard_parity_le_rank_add_high H r hr
    have hreal : ({E ∈ heightLE H | E.rank % 2 = r}.ncard : ℝ) ≤
        ({E ∈ heightLE H | E.rank = r}.ncard : ℝ) +
        ({E ∈ heightLE H | 2 ≤ E.rank}.ncard : ℝ) := by
      exact_mod_cast hnat
    rw [sub_le_iff_le_add, ← add_div]
    exact div_le_div_of_nonneg_right hreal hpos.le
  · filter_upwards [Filter.eventually_ge_atTop 4] with H hH
    have hpos : (0 : ℝ) < ((heightLE H).ncard : ℝ) :=
      Nat.cast_pos.mpr (heightLE_ncard_pos hH)
    have hreal : ({E ∈ heightLE H | E.rank = r}.ncard : ℝ) ≤
        ({E ∈ heightLE H | E.rank % 2 = r}.ncard : ℝ) := by
      exact_mod_cast ncard_rank_le_parity H r hr
    exact div_le_div_of_nonneg_right hreal hpos.le

end OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R2
