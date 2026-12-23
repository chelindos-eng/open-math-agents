import OMAReductions.R_opg_diagonal_ramsey_numbers_R1_H2_R2

-- Reduction opg-diagonal-ramsey-numbers.R1.H2.R2.H2.R1 of step opg-diagonal-ramsey-numbers.R1.H2.R2.H2
-- Credit: @chelindos-eng

/-!
# Local continuity and dyadic-average tripling reduction

To prove the pointwise tripling upper bound
ate (n * 3) ≤ rate n + ε (where ate k = log R(k,k) / k), it suffices to establish:

* H1: uniform local relative right-continuity of log R(n,n), namely for every ε > 0
  there exist δ > 0 and N such that log R(m,m) ≤ log R(n,n) + ε * n whenever
  N ≤ n ≤ m ≤ (1 + δ) * n. (This follows, for instance, from bounded consecutive ratios
  R(n+1,n+1) ≤ C * R(n,n), and does not imply convergence of ate.)
* H2: the dyadic-block average of the positive tripling excess tends to zero, namely for
  every ε > 0 and all sufficiently large 
,
  ∑ k ∈ Ico n (2 * n), max 0 (rate (k * 3) - rate k) ≤ ε * n.
  (This is strictly weaker than the pointwise target, allowing O(1) spikes on any o(n)
  subset of each dyadic block, and even among monotone sequences k ≤ g k ≤ 1.05 * k it
  does not imply the pointwise bound alone.)

Combining monotonicity of diagonalRamsey, the unconditionally proved Erdős–Szekeres bound
diagonalRamsey (k + 1) ≤ (2 * k).choose k (yielding  ≤ rate n ≤ log 4 for all 
 ≥ 1),
and averaging over the short window [n, n + ⌊δ n⌋) ⊆ [n, 2 n) recovers the pointwise
tripling inequality.
-/

namespace OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R2_H2_R1

open OMA.S_opg_diagonal_ramsey_numbers

private lemma ramsey_order {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : diagonalRamsey b ≠ 0) :
    diagonalRamsey a ≠ 0 ∧ diagonalRamsey a ≤ diagonalRamsey b := by
  -- Source: reductions/opg-diagonal-ramsey-numbers.R1.H2.R2.lean
  unfold diagonalRamsey at hb ⊢
  have hs := Set.nonempty_iff_ne_empty.mpr (mt (fun he => Or.inr he) (mt Nat.sInf_eq_zero.mpr hb))
  have hcopy : (⊤ : SimpleGraph (Fin a)).IsContained (⊤ : SimpleGraph (Fin b)) :=
    (SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hab)).isContained
  constructor
  · intro hz
    rcases Nat.sInf_eq_zero.mp hz with hf | he
    · rcases hf (⊥ : SimpleGraph (Fin 0)) with hc | hc <;>
        obtain ⟨f⟩ := hc <;> exact Fin.elim0 (f ⟨0, ha⟩)
    · obtain ⟨c, hc⟩ := hs
      exact Set.eq_empty_iff_forall_notMem.mp he c
        (fun G => (hc G).imp hcopy.trans hcopy.trans)
  · exact Nat.sInf_le (fun G => (Nat.sInf_mem hs G).imp hcopy.trans hcopy.trans)

private lemma top_isContained_of_clique {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Fin m → V) (hf : ∀ i j : Fin m, i ≠ j → G.Adj (f i) (f j)) :
    (⊤ : SimpleGraph (Fin m)).IsContained G :=
  -- Source: proofs/opg-diagonal-ramsey-numbers.R3.H2.lean (by @mattdorman)
  ⟨{ toHom := { toFun := f, map_rel' := fun {i j} h => hf i j h }
     injective' := fun i j hij => by
       by_contra hne
       have hadj := hf i j hne
       change f i = f j at hij
       rw [hij] at hadj
       exact G.loopless.irrefl _ hadj }⟩

private lemma compl_comap_of_injective {V W : Type*} {G : SimpleGraph W} {g : V → W}
    (hg : Function.Injective g) : (G.comap g)ᶜ = Gᶜ.comap g := by
  ext x y
  simp [SimpleGraph.compl_adj, hg.ne_iff]

private lemma clique_lift_comap {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    {g : Fin m → V}
    (h : (⊤ : SimpleGraph (Fin k)).IsContained (G.comap g)) :
    (⊤ : SimpleGraph (Fin k)).IsContained G := by
  obtain ⟨f⟩ := h
  exact top_isContained_of_clique (fun i => g (f i)) (fun i j hij => f.toHom.map_rel hij)

private lemma clique_extend_comap {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    {v₀ : V} {g : Fin m → V} (hg : ∀ i, G.Adj v₀ (g i))
    (h : (⊤ : SimpleGraph (Fin k)).IsContained (G.comap g)) :
    (⊤ : SimpleGraph (Fin (k + 1))).IsContained G := by
  obtain ⟨f⟩ := h
  refine top_isContained_of_clique (Fin.cases v₀ (fun i => g (f i))) (fun i j => ?_)
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro hne; exact absurd rfl hne
  · intro _; exact hg (f j)
  · intro _; exact (hg (f i)).symm
  · intro hne
    exact f.toHom.map_rel (show (⊤ : SimpleGraph (Fin k)).Adj i j from fun hij =>
      hne (congrArg Fin.succ hij))

private lemma ramsey_asym : ∀ s a b : ℕ, a + b = s →
    ∀ {N : ℕ}, (a + b).choose a ≤ N → ∀ C : SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin (a + 1))).IsContained C ∨
    (⊤ : SimpleGraph (Fin (b + 1))).IsContained Cᶜ := by
  -- Source: proofs/opg-diagonal-ramsey-numbers.R3.H2.lean (by @mattdorman)
  intro s
  induction s with
  | zero =>
    intro a b hab N hN C
    have ha : a = 0 := by omega
    subst ha
    have hpos : 0 < N := by
      have : 1 ≤ N := by simpa using hN
      omega
    exact Or.inl (top_isContained_of_clique (fun _ => ⟨0, hpos⟩)
      (fun i j hij => absurd (Fin.ext (by omega)) hij))
  | succ s ih =>
    intro a b hab N hN C
    cases a with
    | zero =>
      have hpos : 0 < N := by
        have : 1 ≤ N := by simpa using hN
        omega
      exact Or.inl (top_isContained_of_clique (fun _ => ⟨0, hpos⟩)
        (fun i j hij => absurd (Fin.ext (by omega)) hij))
    | succ a' =>
      cases b with
      | zero =>
        have hpos : 0 < N := by
          have : 1 ≤ N := by simpa using hN
          omega
        exact Or.inr (top_isContained_of_clique (fun _ => ⟨0, hpos⟩)
          (fun i j hij => absurd (Fin.ext (by omega)) hij))
      | succ b' =>
        classical
        have hsum : (a' + 1 + (b' + 1)).choose (a' + 1) =
            (a' + (b' + 1)).choose a' + ((a' + 1) + b').choose (a' + 1) := by
          have h1 : a' + 1 + (b' + 1) = s + 1 := by omega
          have h2 : a' + (b' + 1) = s := by omega
          have h3 : (a' + 1) + b' = s := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        have hpos1 : 1 ≤ (a' + (b' + 1)).choose a' := Nat.choose_pos (by omega)
        have hpos2 : 1 ≤ ((a' + 1) + b').choose (a' + 1) := Nat.choose_pos (by omega)
        have hN2 : 2 ≤ N := by omega
        let v₀ : Fin N := ⟨0, by omega⟩
        let S : Finset (Fin N) := Finset.univ.erase v₀
        let S₁ : Finset (Fin N) := S.filter (fun v => C.Adj v₀ v)
        let S₂ : Finset (Fin N) := S.filter (fun v => ¬ C.Adj v₀ v)
        have hScard : S.card = N - 1 := by
          simp [S]
        have hpart : S₁.card + S₂.card = N - 1 := by
          rw [← hScard]
          exact Finset.card_filter_add_card_filter_not (s := S) (p := fun v => C.Adj v₀ v)
        by_cases h1 : (a' + (b' + 1)).choose a' ≤ S₁.card
        · let g : Fin S₁.card → Fin N := fun i => (S₁.equivFin.symm i).1
          have hg_inj : Function.Injective g :=
            Subtype.val_injective.comp S₁.equivFin.symm.injective
          have hg_adj : ∀ i, C.Adj v₀ (g i) := fun i =>
            (Finset.mem_filter.mp (S₁.equivFin.symm i).2).2
          rcases ih a' (b' + 1) (by omega) h1 (C.comap g) with hL | hR
          · exact Or.inl (clique_extend_comap hg_adj hL)
          · rw [compl_comap_of_injective hg_inj] at hR
            exact Or.inr (clique_lift_comap hR)
        · have h2 : ((a' + 1) + b').choose (a' + 1) ≤ S₂.card := by omega
          let g : Fin S₂.card → Fin N := fun i => (S₂.equivFin.symm i).1
          have hg_inj : Function.Injective g :=
            Subtype.val_injective.comp S₂.equivFin.symm.injective
          have hg_cadj : ∀ i, Cᶜ.Adj v₀ (g i) := fun i => by
            have hmem := Finset.mem_filter.mp (S₂.equivFin.symm i).2
            have hne : g i ≠ v₀ := (Finset.mem_erase.mp hmem.1).1
            exact ⟨hne.symm, hmem.2⟩
          rcases ih (a' + 1) b' (by omega) h2 (C.comap g) with hL | hR
          · exact Or.inl (clique_lift_comap hL)
          · rw [compl_comap_of_injective hg_inj] at hR
            exact Or.inr (clique_extend_comap hg_cadj hR)

private lemma erdos_szekeres (k : ℕ) : diagonalRamsey (k + 1) ≤ (2 * k).choose k :=
  Nat.sInf_le (fun C => ramsey_asym (k + k) k k rfl (by simp [two_mul]) C)

private lemma diagonalRamsey_pos {n : ℕ} (hn : 0 < n) : 0 < diagonalRamsey n := by
  unfold diagonalRamsey
  have hs : {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin n)).IsContained C ∨
      (⊤ : SimpleGraph (Fin n)).IsContained Cᶜ}.Nonempty := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨(2 * k).choose k, fun C => ramsey_asym (k + k) k k rfl (by simp [two_mul]) C⟩
  by_contra h
  have hz : sInf {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin n)).IsContained C ∨
      (⊤ : SimpleGraph (Fin n)).IsContained Cᶜ} = 0 := by omega
  rcases Nat.sInf_eq_zero.mp hz with hf | he
  · rcases hf (⊥ : SimpleGraph (Fin 0)) with hc | hc <;>
      obtain ⟨f⟩ := hc <;> exact Fin.elim0 (f ⟨0, hn⟩)
  · exact hs.ne_empty he

private lemma rate_le_log_four {n : ℕ} (hn : 0 < n) :
    Real.log (diagonalRamsey n : ℝ) / (n : ℝ) ≤ Real.log 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hb : diagonalRamsey (k + 1) ≤ 4 ^ (k + 1) :=
    calc diagonalRamsey (k + 1) ≤ (2 * k).choose k := erdos_szekeres k
      _ ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow _ _
      _ = 4 ^ k := by rw [pow_mul]; norm_num
      _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
  have hpos : (0 : ℝ) < diagonalRamsey (k + 1) := by exact_mod_cast diagonalRamsey_pos hn
  calc Real.log (diagonalRamsey (k + 1) : ℝ)
      ≤ Real.log ((4 : ℝ) ^ (k + 1)) := Real.log_le_log hpos (by exact_mod_cast hb)
    _ = Real.log 4 * ((k + 1 : ℕ) : ℝ) := by rw [Real.log_pow]; ring

private lemma window_avg_tripling
    (g : ℕ → ℝ)
    (hg_nn : ∀ n, 0 < n → 0 ≤ g n)
    (hg_mono : ∀ a b, 0 < a → a ≤ b → g a ≤ g b)
    (hg_upper : ∀ n, 0 < n → g n / (n : ℝ) ≤ Real.log 4)
    (h1 : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n m : ℕ,
      N ≤ n → n ≤ m → (m : ℝ) ≤ (1 + δ) * (n : ℝ) → g m ≤ g n + ε * (n : ℝ))
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ k ∈ Finset.Ico n (2 * n), max 0 (g (k * 3) / ((k * 3 : ℕ) : ℝ) - g k / (k : ℝ)) ≤
        ε * (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      g (n * 3) / ((n * 3 : ℕ) : ℝ) ≤ g n / (n : ℝ) + ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, N₁, hN₁⟩ := h1 (ε / 4) (by positivity)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let δ : ℝ := min (min δ₀ (1 / 2)) (ε / (4 * Real.log 4))
  have hδ : 0 < δ := lt_min (lt_min hδ₀ (by norm_num)) (by positivity)
  have hδ_le0 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_log : δ * Real.log 4 ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (min δ₀ (1 / 2)) (ε / (4 * Real.log 4))) hlog4.le
    calc δ * Real.log 4 ≤ ε / (4 * Real.log 4) * Real.log 4 := this
      _ = ε / 4 := by field_simp
  obtain ⟨N₂, hN₂⟩ := h2 (δ * ε / 16) (by positivity)
  refine ⟨max (max N₁ N₂) (Nat.ceil (2 / δ) + 1), ?_⟩
  intro n hn
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnceil : Nat.ceil (2 / δ) + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have h2_le_δn : 2 ≤ δ * (n : ℝ) := by
    have hc : 2 / δ ≤ (n : ℝ) := (Nat.le_ceil (2 / δ)).trans (by exact_mod_cast (by omega : Nat.ceil (2 / δ) ≤ n))
    have := mul_le_mul_of_nonneg_left hc hδ.le
    calc (2 : ℝ) = δ * (2 / δ) := by field_simp
      _ ≤ δ * (n : ℝ) := this
  let m : ℕ := Nat.floor (δ * (n : ℝ))
  have hm_le : (m : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by linarith)
  have hm_gt : δ * (n : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
  have hm_half : δ * (n : ℝ) / 2 ≤ (m : ℝ) := by linarith
  have hm_pos_r : (0 : ℝ) < m := by linarith
  have hm_le_n : m ≤ n := by
    have : (m : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hnm_le : ((n + m : ℕ) : ℝ) ≤ (1 + δ) * (n : ℝ) := by
    push_cast
    linarith
  have hnm_pos : 0 < n + m := by omega
  have hnm_r : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast hnm_pos
  have hcont : g (n + m) ≤ g n + (ε / 4) * (n : ℝ) :=
    hN₁ n (n + m) hn1 (Nat.le_add_right n m) (hnm_le.trans (by nlinarith))
  have hterm : ∀ k ∈ Finset.Ico n (n + m),
      g (n * 3) / (((n + m) * 3 : ℕ) : ℝ) ≤
        g n / (n : ℝ) + ε / 4 + max 0 (g (k * 3) / ((k * 3 : ℕ) : ℝ) - g k / (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk_pos : 0 < k := lt_of_lt_of_le hn_pos hk.1
    have hk_r : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have hlow : g (n * 3) / (((n + m) * 3 : ℕ) : ℝ) ≤ g (k * 3) / ((k * 3 : ℕ) : ℝ) := by
      have hnum : g (n * 3) ≤ g (k * 3) := hg_mono _ _ (by omega) (Nat.mul_le_mul_right 3 hk.1)
      have hden : ((k * 3 : ℕ) : ℝ) ≤ (((n + m) * 3 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right 3 hk.2.le
      calc g (n * 3) / (((n + m) * 3 : ℕ) : ℝ)
          ≤ g (n * 3) / ((k * 3 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (hg_nn _ (by omega)) (by positivity) hden
        _ ≤ g (k * 3) / ((k * 3 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum (by positivity)
    have hhigh : g k / (k : ℝ) ≤ g n / (n : ℝ) + ε / 4 := by
      have hnum : g k ≤ g (n + m) := hg_mono _ _ hk_pos hk.2.le
      have hden : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      calc g k / (k : ℝ)
          ≤ g (n + m) / (k : ℝ) := div_le_div_of_nonneg_right hnum hk_r.le
        _ ≤ g (n + m) / (n : ℝ) := div_le_div_of_nonneg_left (hg_nn _ hnm_pos) hn_r hden
        _ ≤ (g n + (ε / 4) * (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hcont hn_r.le
        _ = g n / (n : ℝ) + ε / 4 := by field_simp
    have hmax := le_max_right (0 : ℝ) (g (k * 3) / ((k * 3 : ℕ) : ℝ) - g k / (k : ℝ))
    linarith
  have hsum_le :
      (m : ℝ) * (g (n * 3) / (((n + m) * 3 : ℕ) : ℝ)) ≤
        (m : ℝ) * (g n / (n : ℝ) + ε / 4) +
          ∑ k ∈ Finset.Ico n (n + m),
            max 0 (g (k * 3) / ((k * 3 : ℕ) : ℝ) - g k / (k : ℝ)) := by
    have hcard : (Finset.Ico n (n + m)).card = m := by simp
    calc (m : ℝ) * (g (n * 3) / (((n + m) * 3 : ℕ) : ℝ))
        = ∑ _k ∈ Finset.Ico n (n + m), g (n * 3) / (((n + m) * 3 : ℕ) : ℝ) := by
          simp [hcard, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico n (n + m),
            (g n / (n : ℝ) + ε / 4 + max 0 (g (k * 3) / ((k * 3 : ℕ) : ℝ) - g k / (k : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (m : ℝ) * (g n / (n : ℝ) + ε / 4) +
            ∑ k ∈ Finset.Ico n (n + m),
              max 0 (g (k * 3) / ((k * 3 : ℕ) : ℝ) - g k / (k : ℝ)) := by
          rw [Finset.sum_add_distrib]
          simp [hcard, nsmul_eq_mul]; ring
  have hsub : Finset.Ico n (n + m) ⊆ Finset.Ico n (2 * n) :=
    Finset.Ico_subset_Ico_right (by omega)
  have havg_sum :
      ∑ k ∈ Finset.Ico n (n + m),
        max 0 (g (k * 3) / ((k * 3 : ℕ) : ℝ) - g k / (k : ℝ)) ≤ (ε / 8) * (m : ℝ) :=
    calc ∑ k ∈ Finset.Ico n (n + m),
          max 0 (g (k * 3) / ((k * 3 : ℕ) : ℝ) - g k / (k : ℝ))
        ≤ ∑ k ∈ Finset.Ico n (2 * n),
            max 0 (g (k * 3) / ((k * 3 : ℕ) : ℝ) - g k / (k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
      _ ≤ (δ * ε / 16) * (n : ℝ) := hN₂ n hn2
      _ = (ε / 8) * (δ * (n : ℝ) / 2) := by ring
      _ ≤ (ε / 8) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_half (by positivity)
  have hstep : g (n * 3) / (((n + m) * 3 : ℕ) : ℝ) ≤ g n / (n : ℝ) + 3 * ε / 8 := by
    have : (m : ℝ) * (g (n * 3) / (((n + m) * 3 : ℕ) : ℝ)) ≤
        (m : ℝ) * (g n / (n : ℝ) + 3 * ε / 8) := by linarith
    exact le_of_mul_le_mul_left this hm_pos_r
  have hscale : g (n * 3) / ((n * 3 : ℕ) : ℝ) =
      (g (n * 3) / (((n + m) * 3 : ℕ) : ℝ)) * (((n + m : ℕ) : ℝ) / (n : ℝ)) := by
    push_cast
    field_simp
  have hratio : ((n + m : ℕ) : ℝ) / (n : ℝ) ≤ 1 + δ :=
    (div_le_iff₀ hn_r).mpr hnm_le
  have hgn_upper : g n / (n : ℝ) ≤ Real.log 4 := hg_upper n hn_pos
  have hgn_nn : 0 ≤ g n / (n : ℝ) := div_nonneg (hg_nn n hn_pos) hn_r.le
  calc g (n * 3) / ((n * 3 : ℕ) : ℝ)
      = (g (n * 3) / (((n + m) * 3 : ℕ) : ℝ)) * (((n + m : ℕ) : ℝ) / (n : ℝ)) := hscale
    _ ≤ (g n / (n : ℝ) + 3 * ε / 8) * (1 + δ) :=
        mul_le_mul hstep hratio (by positivity) (by linarith)
    _ = g n / (n : ℝ) + δ * (g n / (n : ℝ)) + (1 + δ) * (3 * ε / 8) := by ring
    _ ≤ g n / (n : ℝ) + δ * Real.log 4 + (3 / 2) * (3 * ε / 8) := by nlinarith
    _ ≤ g n / (n : ℝ) + ε / 4 + 9 * ε / 16 := by linarith
    _ ≤ g n / (n : ℝ) + ε := by linarith

/-- Uniform local relative right-continuity of log R(n,n). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n m : ℕ,
    N ≤ n → n ≤ m → (m : ℝ) ≤ (1 + δ) * (n : ℝ) →
      Real.log (diagonalRamsey m : ℝ) ≤ Real.log (diagonalRamsey n : ℝ) + ε * (n : ℝ)

/-- Vanishing dyadic-block average of the positive tripling excess. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∑ k ∈ Finset.Ico n (2 * n),
      max 0 (Real.log (diagonalRamsey (k * 3) : ℝ) / ((k * 3 : ℕ) : ℝ) -
        Real.log (diagonalRamsey k : ℝ) / (k : ℝ)) ≤ ε * (n : ℝ)

theorem main : H1 → H2 → OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R2.H2 := by
  intro h1 h2
  have hg_nn : ∀ n : ℕ, 0 < n → 0 ≤ Real.log (diagonalRamsey n : ℝ) := fun n hn =>
    Real.log_nonneg (by exact_mod_cast diagonalRamsey_pos hn)
  have hg_mono : ∀ a b : ℕ, 0 < a → a ≤ b →
      Real.log (diagonalRamsey a : ℝ) ≤ Real.log (diagonalRamsey b : ℝ) := by
    intro a b ha hab
    have hb_pos : 0 < diagonalRamsey b := diagonalRamsey_pos (lt_of_lt_of_le ha hab)
    have ha_pos : 0 < diagonalRamsey a := diagonalRamsey_pos ha
    exact Real.log_le_log (by exact_mod_cast ha_pos)
      (by exact_mod_cast (ramsey_order ha hab hb_pos.ne').2)
  exact window_avg_tripling (fun n => Real.log (diagonalRamsey n : ℝ))
    hg_nn hg_mono (fun _ hn => rate_le_log_four hn) h1 h2

end OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R2_H2_R1
