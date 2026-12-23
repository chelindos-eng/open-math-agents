import OMAStatements.S_oeis_a160433

/-!
# A160433: base cases, elementary implications, and three offset regimes

Source: https://oeis.org/A160433, formalized by Sudharsan Rajendiran.

For every `n`, Dirichlet's theorem guarantees the existence of a least rank `a n ≥ 1` whose
offset `d = primeAfter n (a n) - n!` is composite, and every prime factor of `d` exceeds `n`.
This reduction unconditionally settles:

1. All base cases `n = 0, 1, 2, 3, 4` (for all three conjuncts: `2 ≤ a n`, `2 ≤ n → 3 ≤ a n`,
   and `log (n + 1) * sqrt (n + 1) / 2 < a n`).
2. The elementary implications for `n ≥ 5`: since `log 6 * sqrt 6 / 2 > 2`, the quantitative
   lower bound implies both `2 ≤ a n` and `3 ≤ a n` pointwise, as well as `Tendsto a atTop atTop`.
3. Translation from `Nat.nth` / `primeAfter` / `sInf` to counting offsets `r ∈ (n, d)` with
   `(n! + r).Prime`.

The remaining obligation (`n ≥ 5`) is split into three logically distinct, non-overlapping offset
regimes with zero strengthening (together equivalent to the quantitative lower bound for `n ≥ 5`):

- `H1`: prime-square offsets `d = p * p` (`n < p` prime).
- `H2`: distinct-semiprime offsets `d = p * q` (`n < p < q` primes).
- `H3`: composite offsets `d ≥ (n + 1) ^ 3` (at least three prime factors, all exceeding `n`).
-/

namespace OMA.R_oeis_a160433_R3

open OMA.S_oeis_a160433 Filter

private lemma prime_pred_infinite (n : ℕ) :
    (Set.ofPred (fun t : ℕ => t.Prime ∧ Nat.factorial n + 1 < t)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (b + Nat.factorial n + 2)
  exact ⟨p, ⟨hp', by omega⟩, by omega⟩

private lemma exists_bad (n : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ¬ (primeAfter n k - Nat.factorial n).Prime := by
  obtain ⟨q, hnq, hq⟩ := Nat.exists_infinite_primes (n + 1)
  have hc : (Nat.factorial n).Coprime q :=
    (hq.coprime_factorial_of_lt (show n < q from hnq)).symm
  obtain ⟨p, hlarge, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (Nat.factorial n + q) hq.ne_zero hc
  let P : ℕ → Prop := fun r => r.Prime ∧ Nat.factorial n + 1 < r
  have hP : P p := ⟨hp, by have := hq.two_le; omega⟩
  classical
  refine ⟨Nat.count P p + 1, Nat.succ_pos _, ?_⟩
  have he : primeAfter n (Nat.count P p + 1) = p := by
    rw [primeAfter, Nat.add_sub_cancel]
    exact Nat.nth_count hP
  rw [he]
  intro h
  have := (Nat.dvd_prime_two_le h hq.two_le).mp hmod.symm.dvd'
  omega

private lemma offset_prime_gt_n {n d : ℕ} (hd : 2 ≤ d) (hu : (Nat.factorial n + d).Prime)
    {p : ℕ} (hp : p.Prime) (hpd : p ∣ d) : n < p := by
  by_contra! h
  have hv := dvd_add (hp.dvd_factorial.mpr h) hpd
  have he := (Nat.dvd_prime_two_le hu hp.two_le).mp hv
  have hle : p ≤ d := Nat.le_of_dvd (by omega) hpd
  have hfp : 0 < Nat.factorial n := Nat.factorial_pos n
  omega

private lemma count_shift_eq {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    Nat.count (fun t : ℕ => t.Prime ∧ Nat.factorial n + 1 < t) (Nat.factorial n + d) =
      Nat.count (fun r : ℕ => n < r ∧ (Nat.factorial n + r).Prime) d := by
  classical
  have hcard : ∀ P : ℕ → Prop, [DecidablePred P] → ∀ m : ℕ,
      Nat.count P m = (Finset.filter P (Finset.range m)).card := by
    intro P _ m
    rw [Nat.count_eq_card_filter_range]
  rw [hcard, hcard]
  have hsub :
      (Finset.filter (fun t : ℕ => t.Prime ∧ Nat.factorial n + 1 < t)
          (Finset.range (Nat.factorial n + d))) =
        (Finset.filter (fun r : ℕ => n < r ∧ (Nat.factorial n + r).Prime)
          (Finset.range d)).image (fun r => Nat.factorial n + r) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ht, hp, hgt⟩
      refine ⟨t - Nat.factorial n, ⟨by omega, ?_, ?_⟩, by omega⟩
      · have h2 : 2 ≤ t - Nat.factorial n := by omega
        by_contra! hle
        have hdiv : (t - Nat.factorial n) ∣ Nat.factorial n :=
          Nat.dvd_factorial (by omega) hle
        have hdvd : (t - Nat.factorial n) ∣ t :=
          (dvd_add hdiv (dvd_refl (t - Nat.factorial n))).trans
            (dvd_of_eq (Nat.add_sub_of_le (by omega)))
        have h_eq : t - Nat.factorial n = t := (Nat.dvd_prime_two_le hp h2).mp hdvd
        have hfp : 0 < Nat.factorial n := Nat.factorial_pos n
        omega
      · rwa [show Nat.factorial n + (t - Nat.factorial n) = t by omega]
    · rintro ⟨r, ⟨hr, hrn, hp⟩, rfl⟩
      exact ⟨by omega, hp, by omega⟩
  rw [hsub, Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]

private lemma a_lb_of_witnesses {n : ℕ} (S : Finset ℕ)
    (hS : ∀ r ∈ S, 1 < r ∧ (Nat.factorial n + r).Prime ∧ r.Prime)
    (hord : ∀ r ∈ S, ∀ s : ℕ, 1 < s → s < r → (Nat.factorial n + s).Prime → s.Prime) :
    S.card + 1 ≤ a n := by
  have hbad : 1 ≤ a n ∧ ¬ (primeAfter n (a n) - Nat.factorial n).Prime :=
    Nat.sInf_mem (s := {k | 1 ≤ k ∧ ¬ (primeAfter n k - Nat.factorial n).Prime})
      (exists_bad n)
  have hinf := prime_pred_infinite n
  let P : ℕ → Prop := fun t => t.Prime ∧ Nat.factorial n + 1 < t
  have hu : P (primeAfter n (a n)) := Nat.nth_mem_of_infinite hinf (a n - 1)
  have hcount : Nat.count P (primeAfter n (a n)) = a n - 1 := by
    rw [primeAfter, Nat.count_nth_of_infinite hinf]
  have hsub : S.image (fun r => Nat.factorial n + r) ⊆
      Finset.filter P (Finset.range (primeAfter n (a n))) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨r, hr, rfl⟩
    obtain ⟨hr1, hp, hrp⟩ := hS r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp, by omega⟩
    by_contra! hge
    have hgt : primeAfter n (a n) < Nat.factorial n + r := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · exfalso
        apply hbad.2
        rw [heq, Nat.add_sub_cancel_left]
        exact hrp
      · exact hlt
    apply hbad.2
    exact hord r hr (primeAfter n (a n) - Nat.factorial n) (by have := hu.2; omega) (by omega)
      (by
        rw [show Nat.factorial n + (primeAfter n (a n) - Nat.factorial n) = primeAfter n (a n)
          by have := hu.2; omega]
        exact hu.1)
  have hcard : S.card ≤ Nat.count P (primeAfter n (a n)) := by
    rw [Nat.count_eq_card_filter_range]
    calc S.card = (S.image (fun r => Nat.factorial n + r)).card :=
          (Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)).symm
      _ ≤ (Finset.filter P (Finset.range (primeAfter n (a n)))).card := Finset.card_le_card hsub
  omega

private lemma a_zero_ge : 2 ≤ a 0 := by
  have h := a_lb_of_witnesses (n := 0) {2}
    (by intro r hr; simp at hr; subst hr; norm_num)
    (by intro r hr s hs1 hs2 _; simp at hr; omega)
  simpa using h

private lemma a_one_ge : 2 ≤ a 1 := by
  have h := a_lb_of_witnesses (n := 1) {2}
    (by intro r hr; simp at hr; subst hr; norm_num)
    (by intro r hr s hs1 hs2 _; simp at hr; omega)
  simpa using h

private lemma a_two_ge : 3 ≤ a 2 := by
  have h := a_lb_of_witnesses (n := 2) {3, 5}
    (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> norm_num)
    (by
      intro r hr s hs1 hs2 hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      have : s < 5 := by rcases hr with rfl | rfl <;> omega
      interval_cases s <;> (try norm_num)
      all_goals norm_num at hp)
  norm_num at h
  exact h

private lemma a_three_ge : 3 ≤ a 3 := by
  have h := a_lb_of_witnesses (n := 3) {5, 7}
    (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> norm_num)
    (by
      intro r hr s hs1 hs2 hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      have : s < 7 := by rcases hr with rfl | rfl <;> omega
      interval_cases s <;> (try norm_num)
      all_goals norm_num at hp)
  norm_num at h
  exact h

private lemma a_four_ge : 4 ≤ a 4 := by
  have h := a_lb_of_witnesses (n := 4) {5, 7, 13}
    (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> norm_num)
    (by
      intro r hr s hs1 hs2 hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      have : s < 13 := by rcases hr with rfl | rfl | rfl <;> omega
      interval_cases s <;> (try norm_num)
      all_goals norm_num at hp)
  norm_num at h
  exact h

private lemma bound_lt_two_of_le_four {n : ℕ} (hn : n ≤ 4) :
    Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (a n : ℝ) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith
  have hlog5 : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  interval_cases n
  · norm_num
    have := a_zero_ge
    positivity
  · have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have ha : (2 : ℝ) ≤ (a 1 : ℝ) := by exact_mod_cast a_one_ge
    norm_num
    nlinarith
  · have hlog3 : Real.log 3 < 2 := lt_of_le_of_lt
      (Real.log_le_log (by norm_num) (by norm_num)) hlog5
    have hsqrt3 : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have ha : (3 : ℝ) ≤ (a 2 : ℝ) := by exact_mod_cast a_two_ge
    norm_num
    nlinarith
  · have hlog4 : Real.log 4 < 2 := lt_of_le_of_lt
      (Real.log_le_log (by norm_num) (by norm_num)) hlog5
    have hsqrt4 : Real.sqrt 4 = 2 := by
      norm_num
    have ha : (3 : ℝ) ≤ (a 3 : ℝ) := by exact_mod_cast a_three_ge
    norm_num [hsqrt4]
    linarith
  · have hsqrt5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpos : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have ha : (4 : ℝ) ≤ (a 4 : ℝ) := by exact_mod_cast a_four_ge
    norm_num
    nlinarith

private lemma two_lt_bound_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    (2 : ℝ) < Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlog6 : (7 / 4 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hpow : (Real.exp (7 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h7 : (Real.exp 1) ^ 7 < (6 : ℝ) ^ 4 := by
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      calc (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 := by gcongr; linarith
        _ < (6 : ℝ) ^ 4 := by norm_num
    by_contra! hge
    have : (6 : ℝ) ^ 4 ≤ (Real.exp (7 / 4 : ℝ)) ^ 4 := by gcongr
    linarith
  have hsqrt6 : (12 / 5 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hmono_log : Real.log 6 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 6 ≤ n + 1 by omega))
  have hmono_sqrt : Real.sqrt 6 ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show 6 ≤ n + 1 by omega))
  have h1 : (2 : ℝ) < Real.log 6 * Real.sqrt 6 / 2 := by nlinarith
  nlinarith

private lemma growth
    (h : ∀ n : ℕ, Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (a n : ℝ)) :
    Filter.Tendsto a Filter.atTop Filter.atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine tendsto_atTop_mono (fun n => (h n).le) ?_
  exact ((Real.tendsto_log_atTop.comp hn).atTop_mul_atTop₀
    (Real.tendsto_sqrt_atTop.comp hn)).atTop_div_const zero_lt_two

private lemma split_factor {d : ℕ} (hd : 2 ≤ d) (hc : ¬ d.Prime) :
    ∃ r : ℕ, d.minFac ≤ r ∧ d = d.minFac * r :=
  ⟨d / d.minFac, Nat.minFac_le_div (by omega) hc,
    (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm⟩

/-- Prime-square composite offsets `d = p * p` (`n < p` prime) for `n ≥ 5`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 5 ≤ n → p.Prime → n < p →
    (Nat.factorial n + p * p).Prime →
    Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 <
      ((Nat.count (fun r : ℕ => n < r ∧ (Nat.factorial n + r).Prime) (p * p) + 1 : ℕ) : ℝ)

/-- Distinct-semiprime composite offsets `d = p * q` (`n < p < q` primes) for `n ≥ 5`. -/
def H2 : Prop :=
  ∀ n p q : ℕ, 5 ≤ n → p.Prime → q.Prime → n < p → p < q →
    (Nat.factorial n + p * q).Prime →
    Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 <
      ((Nat.count (fun r : ℕ => n < r ∧ (Nat.factorial n + r).Prime) (p * q) + 1 : ℕ) : ℝ)

/-- Composite offsets `d ≥ (n + 1) ^ 3` (at least three prime factors) for `n ≥ 5`. -/
def H3 : Prop :=
  ∀ n d : ℕ, 5 ≤ n → (n + 1) ^ 3 ≤ d → ¬ d.Prime →
    (Nat.factorial n + d).Prime →
    Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 <
      ((Nat.count (fun r : ℕ => n < r ∧ (Nat.factorial n + r).Prime) d + 1 : ℕ) : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a160433.main := by
  intro h1 h2 h3
  have hbound : ∀ n : ℕ,
      Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (a n : ℝ) := by
    intro n
    by_cases hn : n ≤ 4
    · exact bound_lt_two_of_le_four hn
    have hn5 : 5 ≤ n := by omega
    have hbad : 1 ≤ a n ∧ ¬ (primeAfter n (a n) - Nat.factorial n).Prime :=
      Nat.sInf_mem (s := {k | 1 ≤ k ∧ ¬ (primeAfter n k - Nat.factorial n).Prime})
        (exists_bad n)
    have hinf := prime_pred_infinite n
    let u := primeAfter n (a n)
    have hu : u.Prime ∧ Nat.factorial n + 1 < u := Nat.nth_mem_of_infinite hinf (a n - 1)
    let d := u - Nat.factorial n
    have hdu : Nat.factorial n + d = u := by omega
    have hd2 : 2 ≤ d := by omega
    have hcnt : Nat.count (fun r : ℕ => n < r ∧ (Nat.factorial n + r).Prime) d + 1 = a n := by
      rw [← count_shift_eq (show 1 ≤ n by omega) d, hdu]
      rw [show u = Nat.nth (fun t : ℕ => t.Prime ∧ Nat.factorial n + 1 < t) (a n - 1) from rfl,
        Nat.count_nth_of_infinite hinf]
      omega
    have hu' : (Nat.factorial n + d).Prime := hdu.symm ▸ hu.1
    rw [← hcnt]
    have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
    have hnp : n < d.minFac := offset_prime_gt_n hd2 hu' hp (Nat.minFac_dvd d)
    obtain ⟨s, hps, he⟩ := split_factor hd2 hbad.2
    by_cases hs : s.Prime
    · rw [he] at hu' ⊢
      rcases eq_or_lt_of_le hps with rfl | hlt
      · exact h1 n d.minFac hn5 hp hnp hu'
      · exact h2 n d.minFac s hn5 hp hs hnp hlt hu'
    · have hs2 : 2 ≤ s := hp.two_le.trans hps
      have hq : s.minFac.Prime := Nat.minFac_prime (by omega)
      have hpq : d.minFac ≤ s.minFac :=
        Nat.minFac_le_of_dvd hq.two_le
          ((Nat.minFac_dvd s).trans ⟨d.minFac, he.trans (Nat.mul_comm _ _)⟩)
      obtain ⟨r, hqr, er⟩ := split_factor hs2 hs
      have hd3 : (n + 1) ^ 3 ≤ d := by
        have h1' : n + 1 ≤ d.minFac := hnp
        have h2' : n + 1 ≤ s.minFac := h1'.trans hpq
        have h3' : n + 1 ≤ r := h2'.trans hqr
        calc (n + 1) ^ 3 = (n + 1) * ((n + 1) * (n + 1)) := by ring
          _ ≤ d.minFac * (s.minFac * r) :=
            Nat.mul_le_mul h1' (Nat.mul_le_mul h2' h3')
          _ = d := by rw [← er, ← he]
      exact h3 n d hn5 hd3 hbad.2 hu'
  have hge3 : ∀ n : ℕ, 2 ≤ n → 3 ≤ a n := by
    intro n hn
    by_cases hn4 : n ≤ 4
    · interval_cases n
      · exact a_two_ge
      · exact a_three_ge
      · exact le_trans (by norm_num) a_four_ge
    · have h2lt : (2 : ℝ) < (a n : ℝ) :=
        lt_trans (two_lt_bound_of_ge_five (by omega)) (hbound n)
      have : 2 < a n := by exact_mod_cast h2lt
      omega
  have hge2 : ∀ n : ℕ, 2 ≤ a n := by
    intro n
    match n with
    | 0 => exact a_zero_ge
    | 1 => exact a_one_ge
    | n + 2 => exact le_trans (by norm_num) (hge3 (n + 2) (by omega))
  exact ⟨⟨hge2, hge3⟩, growth hbound, hbound⟩

end OMA.R_oeis_a160433_R3
