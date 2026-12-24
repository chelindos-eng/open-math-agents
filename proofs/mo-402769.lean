import OMAStatements.S_mo_402769

theorem OMA.solution : type_of% @OMA.S_mo_402769.main := by
  intro P q hq hq_sum
  have h_hasProd_exp : ∀ {ι : Type} (f : ι → ℝ), Summable f →
      HasProd (fun i => Real.exp (f i)) (Real.exp (∑' i, f i)) := by
    intro ι f hf
    rw [HasProd]
    have hcomp := (Real.continuous_exp.tendsto (∑' i, f i)).comp hf.hasSum
    exact hcomp.congr (fun s => by simp [Real.exp_sum])
  have h_log_series : ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun k : ℕ => (z ^ (k + 1) / (((k + 1 : ℕ) : ℂ))).re) (-Real.log ‖1 - z‖) := by
    intro z hz
    have h0 := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
    simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at h0
    have hre := Complex.reCLM.hasSum h0
    simpa [Complex.reCLM_apply, Complex.log_re] using hre
  have h_abs_log_bound : ∀ z : ℂ, ‖z‖ < 1 → |Real.log ‖1 - z‖| ≤ ‖z‖ / (1 - ‖z‖) := by
    intro z hz
    have hser := h_log_series z hz
    have hgeom : HasSum (fun k : ℕ => ‖z‖ ^ (k + 1)) (‖z‖ / (1 - ‖z‖)) := by
      have hg := (hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖
      have heq : (fun k : ℕ => ‖z‖ * ‖z‖ ^ k) = (fun k : ℕ => ‖z‖ ^ (k + 1)) := by
        ext k; ring
      rw [heq, ← div_eq_mul_inv] at hg
      exact hg
    have hterm_le : ∀ k : ℕ, |(z ^ (k + 1) / (((k + 1 : ℕ) : ℂ))).re| ≤ ‖z‖ ^ (k + 1) := by
      intro k
      calc |(z ^ (k + 1) / (((k + 1 : ℕ) : ℂ))).re|
          ≤ ‖z ^ (k + 1) / (((k + 1 : ℕ) : ℂ))‖ := Complex.abs_re_le_norm _
        _ = ‖z‖ ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
            rw [norm_div, norm_pow, Complex.norm_natCast]
        _ ≤ ‖z‖ ^ (k + 1) :=
            div_le_self (pow_nonneg (norm_nonneg z) _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    have habs_sum : Summable (fun k : ℕ => |(z ^ (k + 1) / (((k + 1 : ℕ) : ℂ))).re|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hgeom.summable
    have hnorm_sum : Summable (fun k : ℕ => ‖(z ^ (k + 1) / (((k + 1 : ℕ) : ℂ))).re‖) := by
      simpa only [Real.norm_eq_abs] using habs_sum
    have h1 : |-Real.log ‖1 - z‖| ≤ ∑' k : ℕ, |(z ^ (k + 1) / (((k + 1 : ℕ) : ℂ))).re| := by
      rw [← hser.tsum_eq, ← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
    have h2 : ∑' k : ℕ, |(z ^ (k + 1) / (((k + 1 : ℕ) : ℂ))).re| ≤ ∑' k : ℕ, ‖z‖ ^ (k + 1) :=
      habs_sum.tsum_le_tsum hterm_le hgeom.summable
    rw [abs_neg] at h1
    exact h1.trans (h2.trans_eq hgeom.tsum_eq)
  have h_inner_bound : ∀ (γ : P) (m : ℕ),
      |Real.log ‖1 - q γ ^ (m + 2)‖| ≤ ‖q γ‖ ^ 2 / (1 - ‖q γ‖ ^ 2) * ‖q γ‖ ^ m := by
    intro γ m
    have hr := hq γ
    have hpow_lt : ‖q γ ^ (m + 2)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hr (by omega)
    have hden_pos : 0 < 1 - ‖q γ‖ ^ 2 := by
      have : ‖q γ‖ ^ 2 < 1 := by nlinarith [norm_nonneg (q γ)]
      linarith
    have hpow_le : ‖q γ‖ ^ (m + 2) ≤ ‖q γ‖ ^ 2 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) 2)
        (pow_le_one₀ (norm_nonneg _) hr.le)
    calc |Real.log ‖1 - q γ ^ (m + 2)‖|
        ≤ ‖q γ ^ (m + 2)‖ / (1 - ‖q γ ^ (m + 2)‖) := h_abs_log_bound _ hpow_lt
      _ = ‖q γ‖ ^ (m + 2) / (1 - ‖q γ‖ ^ (m + 2)) := by rw [norm_pow]
      _ ≤ ‖q γ‖ ^ (m + 2) / (1 - ‖q γ‖ ^ 2) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) hden_pos (by linarith)
      _ = ‖q γ‖ ^ 2 / (1 - ‖q γ‖ ^ 2) * ‖q γ‖ ^ m := by
          rw [pow_add]; ring
  have h_inner_abs_summable : ∀ γ : P,
      Summable (fun m : ℕ => |Real.log ‖1 - q γ ^ (m + 2)‖|) := by
    intro γ
    have hgeom := (hasSum_geometric_of_lt_one (norm_nonneg (q γ)) (hq γ)).summable.mul_left
      (‖q γ‖ ^ 2 / (1 - ‖q γ‖ ^ 2))
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (h_inner_bound γ) hgeom
  have h_inner_tsum_le : ∀ γ : P,
      ∑' m : ℕ, |Real.log ‖1 - q γ ^ (m + 2)‖| ≤
        ‖q γ‖ ^ 2 / ((1 - ‖q γ‖ ^ 2) * (1 - ‖q γ‖)) := by
    intro γ
    have hgeom := (hasSum_geometric_of_lt_one (norm_nonneg (q γ)) (hq γ)).mul_left
      (‖q γ‖ ^ 2 / (1 - ‖q γ‖ ^ 2))
    calc ∑' m : ℕ, |Real.log ‖1 - q γ ^ (m + 2)‖|
        ≤ ∑' m : ℕ, ‖q γ‖ ^ 2 / (1 - ‖q γ‖ ^ 2) * ‖q γ‖ ^ m :=
          (h_inner_abs_summable γ).tsum_le_tsum (h_inner_bound γ) hgeom.summable
      _ = ‖q γ‖ ^ 2 / (1 - ‖q γ‖ ^ 2) * (1 - ‖q γ‖)⁻¹ := hgeom.tsum_eq
      _ = ‖q γ‖ ^ 2 / ((1 - ‖q γ‖ ^ 2) * (1 - ‖q γ‖)) := by
          rw [div_mul_eq_div_mul_one_div, inv_eq_one_div, div_mul_div_comm, mul_one]
  have h_inner_summable : ∀ γ : P,
      Summable (fun m : ℕ => -Real.log ‖1 - q γ ^ (m + 2)‖) := by
    intro γ
    exact Summable.of_norm_bounded (h_inner_abs_summable γ) (fun m => by simp [Real.norm_eq_abs])
  have h_exp_inner : ∀ γ : P,
      HasProd (fun m : ℕ => ‖1 - q γ ^ (m + 2)‖⁻¹)
        (Real.exp (∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖)) := by
    intro γ
    have hp := h_hasProd_exp (fun m : ℕ => -Real.log ‖1 - q γ ^ (m + 2)‖) (h_inner_summable γ)
    have hfun : (fun m : ℕ => Real.exp (-Real.log ‖1 - q γ ^ (m + 2)‖)) =
        (fun m : ℕ => ‖1 - q γ ^ (m + 2)‖⁻¹) := by
      ext m
      have hne : 1 - q γ ^ (m + 2) ≠ 0 := by
        intro heq
        have h1 : q γ ^ (m + 2) = 1 := (sub_eq_zero.mp heq).symm
        have hlt : ‖q γ ^ (m + 2)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hq γ) (by omega)
        rw [h1, norm_one] at hlt
        exact lt_irrefl _ hlt
      rw [Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hne)]
    rwa [hfun] at hp
  have h_trace : ∀ γ : P,
      (∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖) =
        ∑' k : ℕ, (q γ ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - q γ ^ (k + 1)))).re := by
    intro γ
    set z := q γ
    have hz : ‖z‖ < 1 := hq γ
    let g : ℕ → ℕ → ℝ := fun m k => (z ^ ((m + 2) * (k + 1)) / (((k + 1 : ℕ) : ℂ))).re
    have hg_bound : ∀ m k : ℕ, |g m k| ≤ ‖z‖ ^ ((m + 2) * (k + 1)) := by
      intro m k
      calc |g m k|
          ≤ ‖z ^ ((m + 2) * (k + 1)) / (((k + 1 : ℕ) : ℂ))‖ := Complex.abs_re_le_norm _
        _ = ‖z‖ ^ ((m + 2) * (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
            rw [norm_div, norm_pow, Complex.norm_natCast]
        _ ≤ ‖z‖ ^ ((m + 2) * (k + 1)) :=
            div_le_self (pow_nonneg (norm_nonneg z) _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    have hnorm_sum_swap : Summable (fun km : ℕ × ℕ => ‖z‖ ^ ((km.2 + 2) * (km.1 + 1))) := by
      refine (summable_prod_of_nonneg (fun _ => pow_nonneg (norm_nonneg z) _)).mpr ⟨?_, ?_⟩
      · intro k
        have hr : ‖z‖ ^ (k + 1) < 1 :=
          pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero k)
        have hg := (hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg z) _) hr).summable.mul_left
          (‖z‖ ^ (2 * (k + 1)))
        have heq_fn : (fun m : ℕ => ‖z‖ ^ (2 * (k + 1)) * (‖z‖ ^ (k + 1)) ^ m) =
            (fun m : ℕ => ‖z‖ ^ ((m + 2) * (k + 1))) := by
          ext m; rw [← pow_mul, ← pow_add]; congr 1; ring
        rwa [heq_fn] at hg
      · have hsq_lt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
        have hdom := (hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg z) 2) hsq_lt).summable.mul_left
          (‖z‖ ^ 2 / (1 - ‖z‖))
        refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => pow_nonneg (norm_nonneg z) _)) ?_ hdom
        intro k
        have hr : ‖z‖ ^ (k + 1) < 1 :=
          pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero k)
        have hle : ‖z‖ ^ (k + 1) ≤ ‖z‖ := by
          simpa using pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.succ_pos k)
        have hg := (hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg z) _) hr).mul_left
          (‖z‖ ^ (2 * (k + 1)))
        have heq_fn : (fun m : ℕ => ‖z‖ ^ (2 * (k + 1)) * (‖z‖ ^ (k + 1)) ^ m) =
            (fun m : ℕ => ‖z‖ ^ ((m + 2) * (k + 1))) := by
          ext m; rw [← pow_mul, ← pow_add]; congr 1; ring
        rw [heq_fn] at hg
        rw [hg.tsum_eq, ← div_eq_mul_inv]
        calc ‖z‖ ^ (2 * (k + 1)) / (1 - ‖z‖ ^ (k + 1))
            ≤ ‖z‖ ^ (2 * (k + 1)) / (1 - ‖z‖) :=
              div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) _) (by linarith) (by linarith)
          _ = ‖z‖ ^ 2 / (1 - ‖z‖) * (‖z‖ ^ 2) ^ k := by
              rw [← pow_mul, show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]; ring
    have hg_sum : Summable (Function.uncurry g) := by
      have hswap : Summable (fun mk : ℕ × ℕ => ‖z‖ ^ ((mk.1 + 2) * (mk.2 + 1))) :=
        (Equiv.prodComm ℕ ℕ).summable_iff.mp hnorm_sum_swap
      exact Summable.of_norm_bounded hswap (fun mk => by simpa [Real.norm_eq_abs, Function.uncurry] using hg_bound mk.1 mk.2)
    have hrow : ∀ m : ℕ, -Real.log ‖1 - z ^ (m + 2)‖ = ∑' k : ℕ, g m k := by
      intro m
      have hpm : ‖z ^ (m + 2)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
      have hs := h_log_series (z ^ (m + 2)) hpm
      have heq_fn : (fun k : ℕ => ((z ^ (m + 2)) ^ (k + 1) / (((k + 1 : ℕ) : ℂ))).re) =
          (fun k : ℕ => g m k) := by
        ext k; simp only [g, pow_mul]
      rw [heq_fn] at hs
      exact hs.tsum_eq.symm
    have hcol : ∀ k : ℕ,
        ∑' m : ℕ, g m k =
          (z ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - z ^ (k + 1)))).re := by
      intro k
      have hr : ‖z ^ (k + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero k)
      have h1 := (hasSum_geometric_of_norm_lt_one hr).mul_left
        (z ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ)))
      have heq_fn : (fun m : ℕ => z ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ)) * (z ^ (k + 1)) ^ m) =
          (fun m : ℕ => z ^ ((m + 2) * (k + 1)) / (((k + 1 : ℕ) : ℂ))) := by
        ext m; rw [← pow_mul, div_mul_eq_mul_div, ← pow_add]; congr 2; ring
      have heq_val : z ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ)) * (1 - z ^ (k + 1))⁻¹ =
          z ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - z ^ (k + 1))) := by
        rw [div_mul_eq_div_mul_one_div, inv_eq_one_div, div_mul_div_comm, mul_one]
      rw [heq_fn, heq_val] at h1
      have hre := Complex.reCLM.hasSum h1
      simpa [g, Complex.reCLM_apply] using hre.tsum_eq
    calc ∑' m : ℕ, -Real.log ‖1 - z ^ (m + 2)‖
        = ∑' m : ℕ, ∑' k : ℕ, g m k := tsum_congr hrow
      _ = ∑' k : ℕ, ∑' m : ℕ, g m k := hg_sum.tsum_comm.symm
      _ = ∑' k : ℕ, (z ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - z ^ (k + 1)))).re :=
          tsum_congr hcol
  have h_double_abs : Summable (fun pm : P × ℕ => |Real.log ‖1 - q pm.1 ^ (pm.2 + 2)‖|) := by
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨h_inner_abs_summable, ?_⟩
    set S : Set P := {γ : P | (1 / 2 : ℝ) < ‖q γ‖}
    have hS_fin : S.Finite := by
      have ht := hq_sum.tendsto_cofinite_zero
      have hev : ∀ᶠ γ in Filter.cofinite, ‖q γ‖ ^ 2 < 1 / 4 :=
        ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      have hfin4 : {γ : P | ¬ ‖q γ‖ ^ 2 < 1 / 4}.Finite := Filter.eventually_cofinite.mp hev
      refine hfin4.subset ?_
      intro γ hγ
      change ¬ ‖q γ‖ ^ 2 < 1 / 4
      have hlt : (1 / 2 : ℝ) < ‖q γ‖ := hγ
      nlinarith
    have h_ind_sum : Summable (S.indicator (fun γ => ∑' m : ℕ, |Real.log ‖1 - q γ ^ (m + 2)‖|)) := by
      refine summable_of_ne_finset_zero (s := hS_fin.toFinset) ?_
      intro γ hγ
      exact Set.indicator_of_notMem (by simpa [hS_fin.mem_toFinset] using hγ) _
    have h_dom : Summable (fun γ : P => 4 * ‖q γ‖ ^ 2 +
        S.indicator (fun γ => ∑' m : ℕ, |Real.log ‖1 - q γ ^ (m + 2)‖|) γ) :=
      (hq_sum.mul_left 4).add h_ind_sum
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => abs_nonneg _)) ?_ h_dom
    intro γ
    by_cases hγ : γ ∈ S
    · rw [Set.indicator_of_mem hγ]
      linarith [sq_nonneg ‖q γ‖]
    · rw [Set.indicator_of_notMem hγ, add_zero]
      have hle_half : ‖q γ‖ ≤ 1 / 2 := not_lt.mp hγ
      have hden1 : (1 / 2 : ℝ) ≤ 1 - ‖q γ‖ ^ 2 := by nlinarith [norm_nonneg (q γ)]
      have hden2 : (1 / 2 : ℝ) ≤ 1 - ‖q γ‖ := by linarith
      calc ∑' m : ℕ, |Real.log ‖1 - q γ ^ (m + 2)‖|
          ≤ ‖q γ‖ ^ 2 / ((1 - ‖q γ‖ ^ 2) * (1 - ‖q γ‖)) := h_inner_tsum_le γ
        _ ≤ ‖q γ‖ ^ 2 / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
              (mul_le_mul hden1 hden2 (by norm_num) (by linarith))
        _ = 4 * ‖q γ‖ ^ 2 := by ring
  have h_outer_summable : Summable (fun γ : P => ∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖) := by
    have h_abs_outer : Summable (fun γ : P => ∑' m : ℕ, |Real.log ‖1 - q γ ^ (m + 2)‖|) :=
      ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp h_double_abs).2
    refine Summable.of_norm_bounded h_abs_outer ?_
    intro γ
    rw [Real.norm_eq_abs]
    have hnorm_inner : Summable (fun m : ℕ => ‖-Real.log ‖1 - q γ ^ (m + 2)‖‖) := by
      simpa only [Real.norm_eq_abs, abs_neg] using h_inner_abs_summable γ
    have h1 := norm_tsum_le_tsum_norm hnorm_inner
    simpa only [Real.norm_eq_abs, abs_neg] using h1
  refine ⟨fun γ => ⟨h_inner_abs_summable γ, (h_exp_inner γ).multipliable, h_trace γ⟩,
    h_double_abs, ?_⟩
  have hprod_eq : ∀ γ : P,
      ∏' m : ℕ, ‖1 - q γ ^ (m + 2)‖⁻¹ = Real.exp (∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖) :=
    fun γ => (h_exp_inner γ).tprod_eq
  rw [tprod_congr hprod_eq]
  exact (h_hasProd_exp (fun γ : P => ∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖)
    h_outer_summable).tprod_eq.symm
