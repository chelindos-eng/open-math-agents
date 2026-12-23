import OMAStatements.S_oeis_a006370
import Mathlib

/-!
# Collatz reduction modulo 2^16 * 3^4 = 5,308,416 (98.25% elimination, no base hypothesis)

This reduction is independent of `oeis-a006370.R1` (mod 32, 87.50% eliminated) and
`oeis-a006370.R2` (mod 96, 91.67% eliminated, plus an open finite base hypothesis for `n < 1000`).

Inside Lean, `main` proves that every positive integer either reaches `1` directly or
reduces strictly below `n` outside the surviving `93,016` of `5,308,416` residue classes
(`1.752%`, eliminating `98.248%`):

1. **Mod-32 forward descent** (`28/32 = 87.50%`): every residue outside `{7, 15, 27, 31}`
   drops strictly below `n` within at most 8 steps (uniformly for `n >= 2`).
2. **Mod-`2^16` Terras stopping-time sieve** (`6078/8192 = 74.19%` of the remaining lifts,
   leaving `2114/65536 = 3.226%`): a kernel-checked certificate `terrasCert 28 16 r 0 0`
   verifies `97 ^ o < 2 ^ e * 32 ^ o` within `e <= 16` even steps, which forces strict
   descent for all `n >= 32`. The four smaller exceptions `n in {7, 15, 27, 31}` are
   certified to descend directly by kernel computation.
3. **Mod-81 backward coalescence sieve** (`37/81 = 45.68%` eliminated):
   * `n % 3 = 2` (`n = 6k + 5`): `m = 4k + 3 < n` reaches `n` in 2 steps.
   * `n % 9 = 4` (`n = 18k + 13`): `m = 16k + 11 < n` reaches `n` in 5 steps.
   * `n % 81 = 10` (`n = 162k + 91`): `m = 128k + 71 < n` reaches `n` in 10 steps.
   Since the only cycle containing `1` is `{1, 2, 4}`, any `n >= 5` reached from a
   smaller positive integer `m` inherits `ReachesOne n` from `ReachesOne m`.
4. **Strong induction** closes the Collatz conjecture from `H1`..`H4` with no separate
   finite base-case hypothesis.
-/

namespace OMA.R_oeis_a006370_R3

open OMA.S_oeis_a006370

section

private lemma collatzStep_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  have he : Even n := Nat.even_iff.mpr h
  simp [collatzStep, he]

private lemma collatzStep_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  have ho : ¬ Even n := by
    rw [Nat.even_iff]
    omega
  simp [collatzStep, ho]

private lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  by_cases h : n % 2 = 0
  · rw [collatzStep_even h]; omega
  · rw [collatzStep_odd (by omega)]; omega

private lemma iterate_pos {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < collatzStep^[m] n := by
  induction m generalizing n with
  | zero => simpa using hn
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_pos hn)

private lemma iterate_one_le_four (j : ℕ) : collatzStep^[j] 1 ≤ 4 := by
  have hcases : collatzStep^[j] 1 = 1 ∨ collatzStep^[j] 1 = 2 ∨ collatzStep^[j] 1 = 4 := by
    induction j with
    | zero => left; rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h
      · right; right; rw [h, collatzStep_odd (by omega)]
      · left; rw [h, collatzStep_even (by omega)]
      · right; left; rw [h, collatzStep_even (by omega)]
  omega

private lemma reachesOne_of_pred {m n s : ℕ} (hn : 5 ≤ n)
    (hs : collatzStep^[s] m = n) (hm : ReachesOne m) : ReachesOne n := by
  obtain ⟨t, ht⟩ := hm
  by_cases hle : s ≤ t
  · refine ⟨t - s, ?_⟩
    rw [← hs, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, ht]
  · exfalso
    have heq : collatzStep^[s - t] 1 = n := by
      rw [← ht, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : t ≤ s), hs]
    have hbound := iterate_one_le_four (s - t)
    omega

private lemma st (x y : ℕ) (h : (x % 2 = 0 ∧ y = x / 2) ∨ (x % 2 = 1 ∧ y = 3 * x + 1)) :
    collatzStep x = y := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact collatzStep_even h
  · exact collatzStep_odd h

private lemma descent_mod32 {n : ℕ} (hn : 2 ≤ n)
    (hnot : n % 32 ≠ 7 ∧ n % 32 ≠ 15 ∧ n % 32 ≠ 27 ∧ n % 32 ≠ 31) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  have hr : n % 32 < 32 := Nat.mod_lt _ (by norm_num)
  generalize hs : n % 32 = s at hr hnot
  interval_cases s
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 0 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 0) (16 * t + 0) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 1 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 1) (96 * t + 4) (by omega), st (96 * t + 4) (48 * t + 2) (by omega),
        st (48 * t + 2) (24 * t + 1) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 2 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 2) (16 * t + 1) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 3 := ⟨n / 32, by omega⟩
    refine ⟨6, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 3) (96 * t + 10) (by omega), st (96 * t + 10) (48 * t + 5) (by omega),
        st (48 * t + 5) (144 * t + 16) (by omega), st (144 * t + 16) (72 * t + 8) (by omega),
        st (72 * t + 8) (36 * t + 4) (by omega), st (36 * t + 4) (18 * t + 2) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 4 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 4) (16 * t + 2) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 5 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 5) (96 * t + 16) (by omega), st (96 * t + 16) (48 * t + 8) (by omega),
        st (48 * t + 8) (24 * t + 4) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 6 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 6) (16 * t + 3) (by omega)]; omega
  · exact absurd rfl hnot.1
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 8 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 8) (16 * t + 4) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 9 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 9) (96 * t + 28) (by omega), st (96 * t + 28) (48 * t + 14) (by omega),
        st (48 * t + 14) (24 * t + 7) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 10 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 10) (16 * t + 5) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 11 := ⟨n / 32, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 11) (96 * t + 34) (by omega), st (96 * t + 34) (48 * t + 17) (by omega),
        st (48 * t + 17) (144 * t + 52) (by omega), st (144 * t + 52) (72 * t + 26) (by omega),
        st (72 * t + 26) (36 * t + 13) (by omega), st (36 * t + 13) (108 * t + 40) (by omega),
        st (108 * t + 40) (54 * t + 20) (by omega), st (54 * t + 20) (27 * t + 10) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 12 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 12) (16 * t + 6) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 13 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 13) (96 * t + 40) (by omega), st (96 * t + 40) (48 * t + 20) (by omega),
        st (48 * t + 20) (24 * t + 10) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 14 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 14) (16 * t + 7) (by omega)]; omega
  · exact absurd rfl hnot.2.1
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 16 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 16) (16 * t + 8) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 17 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 17) (96 * t + 52) (by omega), st (96 * t + 52) (48 * t + 26) (by omega),
        st (48 * t + 26) (24 * t + 13) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 18 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 18) (16 * t + 9) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 19 := ⟨n / 32, by omega⟩
    refine ⟨6, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 19) (96 * t + 58) (by omega), st (96 * t + 58) (48 * t + 29) (by omega),
        st (48 * t + 29) (144 * t + 88) (by omega), st (144 * t + 88) (72 * t + 44) (by omega),
        st (72 * t + 44) (36 * t + 22) (by omega), st (36 * t + 22) (18 * t + 11) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 20 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 20) (16 * t + 10) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 21 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 21) (96 * t + 64) (by omega), st (96 * t + 64) (48 * t + 32) (by omega),
        st (48 * t + 32) (24 * t + 16) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 22 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 22) (16 * t + 11) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 23 := ⟨n / 32, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 23) (96 * t + 70) (by omega), st (96 * t + 70) (48 * t + 35) (by omega),
        st (48 * t + 35) (144 * t + 106) (by omega), st (144 * t + 106) (72 * t + 53) (by omega),
        st (72 * t + 53) (216 * t + 160) (by omega), st (216 * t + 160) (108 * t + 80) (by omega),
        st (108 * t + 80) (54 * t + 40) (by omega), st (54 * t + 40) (27 * t + 20) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 24 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 24) (16 * t + 12) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 25 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 25) (96 * t + 76) (by omega), st (96 * t + 76) (48 * t + 38) (by omega),
        st (48 * t + 38) (24 * t + 19) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 26 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 26) (16 * t + 13) (by omega)]; omega
  · exact absurd rfl hnot.2.2.1
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 28 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 28) (16 * t + 14) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 29 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 29) (96 * t + 88) (by omega), st (96 * t + 88) (48 * t + 44) (by omega),
        st (48 * t + 44) (24 * t + 22) (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 30 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 30) (16 * t + 15) (by omega)]; omega
  · exact absurd rfl hnot.2.2.2

private lemma coalesce_mod6_5 {n : ℕ} (h : n % 6 = 5) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ collatzStep^[2] m = n := by
  have hk : n = 6 * (n / 6) + 5 := by omega
  set k := n / 6
  refine ⟨4 * k + 3, by omega, by omega, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (4 * k + 3) (12 * k + 10) (by omega), st (12 * k + 10) (6 * k + 5) (by omega)]
  omega

private lemma coalesce_mod18_13 {n : ℕ} (h : n % 18 = 13) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ collatzStep^[5] m = n := by
  have hk : n = 18 * (n / 18) + 13 := by omega
  set k := n / 18
  refine ⟨16 * k + 11, by omega, by omega, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (16 * k + 11) (48 * k + 34) (by omega), st (48 * k + 34) (24 * k + 17) (by omega),
      st (24 * k + 17) (72 * k + 52) (by omega), st (72 * k + 52) (36 * k + 26) (by omega),
      st (36 * k + 26) (18 * k + 13) (by omega)]
  omega

private lemma coalesce_mod162_91 {n : ℕ} (h : n % 162 = 91) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ collatzStep^[10] m = n := by
  have hk : n = 162 * (n / 162) + 91 := by omega
  set k := n / 162
  refine ⟨128 * k + 71, by omega, by omega, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (128 * k + 71) (384 * k + 214) (by omega), st (384 * k + 214) (192 * k + 107) (by omega),
      st (192 * k + 107) (576 * k + 322) (by omega), st (576 * k + 322) (288 * k + 161) (by omega),
      st (288 * k + 161) (864 * k + 484) (by omega), st (864 * k + 484) (432 * k + 242) (by omega),
      st (432 * k + 242) (216 * k + 121) (by omega), st (216 * k + 121) (648 * k + 364) (by omega),
      st (648 * k + 364) (324 * k + 182) (by omega), st (324 * k + 182) (162 * k + 91) (by omega)]
  omega

private lemma prefix_bound (n m : ℕ) (hge : ∀ t ≤ m, n ≤ collatzStep^[t] n) :
    2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card *
      n ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card *
      collatzStep^[m] n ≤
    (3 * n + 1) ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card * n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun t ht => hge t (Nat.le_succ_of_le ht))
    set e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    set o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    have hm_not : m ∉ Finset.range m := by simp
    have hstep : collatzStep^[m + 1] n = collatzStep (collatzStep^[m] n) :=
      Function.iterate_succ_apply' collatzStep m n
    by_cases hev : collatzStep^[m] n % 2 = 0
    · have hne : ¬ (collatzStep^[m] n % 2 = 1) := by omega
      have he_card :
          ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card = e + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hev, Finset.card_insert_of_notMem]
        simp [hm_not]
      have ho_card :
          ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 1)).card = o := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hne]
      rw [he_card, ho_card, hstep, collatzStep_even hev]
      have hdiv : 2 * (collatzStep^[m] n / 2) = collatzStep^[m] n := by omega
      calc
        2 ^ (e + 1) * n ^ o * (collatzStep^[m] n / 2)
            = 2 ^ e * n ^ o * (2 * (collatzStep^[m] n / 2)) := by rw [pow_succ]; ring
        _ = 2 ^ e * n ^ o * collatzStep^[m] n := by rw [hdiv]
        _ ≤ (3 * n + 1) ^ o * n := ih'
    · have hodd : collatzStep^[m] n % 2 = 1 := by omega
      have he_card :
          ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card = e := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hev]
      have ho_card :
          ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 1)).card = o + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hodd, Finset.card_insert_of_notMem]
        simp [hm_not]
      rw [he_card, ho_card, hstep, collatzStep_odd hodd]
      have hge_m : n ≤ collatzStep^[m] n := hge m (Nat.le_succ m)
      have hmul_step : n * (3 * collatzStep^[m] n + 1) ≤ (3 * n + 1) * collatzStep^[m] n := by
        nlinarith
      calc
        2 ^ e * n ^ (o + 1) * (3 * collatzStep^[m] n + 1)
            = 2 ^ e * n ^ o * (n * (3 * collatzStep^[m] n + 1)) := by rw [pow_succ]; ring
        _ ≤ 2 ^ e * n ^ o * ((3 * n + 1) * collatzStep^[m] n) :=
            Nat.mul_le_mul_left _ hmul_step
        _ = (3 * n + 1) * (2 ^ e * n ^ o * collatzStep^[m] n) := by ring
        _ ≤ (3 * n + 1) * ((3 * n + 1) ^ o * n) := Nat.mul_le_mul_left _ ih'
        _ = (3 * n + 1) ^ (o + 1) * n := by rw [pow_succ]; ring

private lemma descent_of_ratio {n m : ℕ} (hn : 32 ≤ n)
    (hratio :
      97 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card <
      2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card *
        32 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card) :
    ∃ t : ℕ, collatzStep^[t] n < n := by
  by_contra! hge
  set e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  set o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  have hpb := prefix_bound n m (fun t _ => hge t)
  have hge_m : n ≤ collatzStep^[m] n := hge m
  have hstep1 : 2 ^ e * n ^ o * n ≤ (3 * n + 1) ^ o * n :=
    le_trans (Nat.mul_le_mul_left _ hge_m) hpb
  have hstep2 : 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o :=
    Nat.le_of_mul_le_mul_right hstep1 (by omega : 0 < n)
  have hlin : 32 * (3 * n + 1) ≤ 97 * n := by omega
  have hpow : (32 * (3 * n + 1)) ^ o ≤ (97 * n) ^ o := Nat.pow_le_pow_left hlin o
  have hstep3 : 2 ^ e * 32 ^ o * n ^ o ≤ 97 ^ o * n ^ o := calc
    2 ^ e * 32 ^ o * n ^ o
        = 32 ^ o * (2 ^ e * n ^ o) := by ring
    _ ≤ 32 ^ o * (3 * n + 1) ^ o := Nat.mul_le_mul_left _ hstep2
    _ = (32 * (3 * n + 1)) ^ o := by rw [mul_pow]
    _ ≤ (97 * n) ^ o := hpow
    _ = 97 ^ o * n ^ o := by rw [mul_pow]
  have hnpos : 0 < n ^ o := Nat.pow_pos (by omega)
  have hstep4 : 2 ^ e * 32 ^ o ≤ 97 ^ o :=
    Nat.le_of_mul_le_mul_right hstep3 hnpos
  omega

private lemma step_congr (K n r : ℕ) (hK : 0 < K) (h : n % 2 ^ K = r % 2 ^ K) :
    n % 2 = r % 2 ∧
    (n % 2 = 0 → collatzStep n % 2 ^ (K - 1) = collatzStep r % 2 ^ (K - 1)) ∧
    (n % 2 = 1 → collatzStep n % 2 ^ K = collatzStep r % 2 ^ K) := by
  have h2 : n % 2 = r % 2 := by
    have hd : 2 ∣ 2 ^ K := dvd_pow_self 2 (by omega)
    rw [← Nat.mod_mod_of_dvd n hd, h, Nat.mod_mod_of_dvd r hd]
  refine ⟨h2, ?_, ?_⟩
  · intro hn0
    have hr0 : r % 2 = 0 := by omega
    rw [collatzStep_even hn0, collatzStep_even hr0]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    simp only [Nat.succ_sub_one]
    rw [← Nat.mod_mul_right_div_self n 2 (2 ^ k), ← Nat.mod_mul_right_div_self r 2 (2 ^ k),
      ← pow_succ', h]
  · intro hn1
    have hr1 : r % 2 = 1 := by omega
    rw [collatzStep_odd hn1, collatzStep_odd hr1]
    change (3 * n + 1) % 2 ^ K = (3 * r + 1) % 2 ^ K
    exact Nat.ModEq.add_right 1 (Nat.ModEq.mul_left 3 h)

private def terrasCert : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, K, r, e, o =>
    if 97 ^ o < 2 ^ e * 32 ^ o then true
    else match K with
    | 0 => false
    | K' + 1 =>
      if r % 2 = 0 then terrasCert fuel K' ((r / 2) % 2 ^ K') (e + 1) o
      else terrasCert fuel (K' + 1) ((3 * r + 1) % 2 ^ (K' + 1)) e (o + 1)

private lemma terrasCert_sound (fuel K n r k : ℕ)
    (hmod : collatzStep^[k] n % 2 ^ K = r % 2 ^ K)
    (hcert : terrasCert fuel K r
      ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card = true) :
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      97 ^ o < 2 ^ e * 32 ^ o := by
  induction fuel generalizing K r k with
  | zero => simp [terrasCert] at hcert
  | succ fuel ih =>
    unfold terrasCert at hcert
    by_cases hwin :
        97 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card <
        2 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card *
        32 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    · exact ⟨k, hwin⟩
    · simp only [hwin, ↓reduceIte] at hcert
      cases K with
      | zero => simp at hcert
      | succ K' =>
        obtain ⟨hpar, hev_mod, hodd_mod⟩ := step_congr (K' + 1) (collatzStep^[k] n) r (by omega) hmod
        by_cases hr0 : r % 2 = 0
        · simp only [hr0, ↓reduceIte] at hcert
          have hn0 : collatzStep^[k] n % 2 = 0 := by omega
          have hmod' : collatzStep^[k + 1] n % 2 ^ K' = ((r / 2) % 2 ^ K') % 2 ^ K' := by
            rw [Function.iterate_succ_apply', Nat.mod_mod]
            simpa [collatzStep_even hr0] using hev_mod hn0
          have hni0 : k ∉ (Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0) := by simp
          have he_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card =
              ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card + 1 := by
            rw [Finset.range_add_one, Finset.filter_insert]
            simp [hn0, Finset.card_insert_of_notMem hni0]
          have ho_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] n % 2 = 1)).card =
              ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card := by
            rw [Finset.range_add_one, Finset.filter_insert]
            simp [hn0]
          rw [← he_succ, ← ho_succ] at hcert
          exact ih K' ((r / 2) % 2 ^ K') (k + 1) hmod' hcert
        · simp only [hr0, ↓reduceIte] at hcert
          have hn1 : collatzStep^[k] n % 2 = 1 := by omega
          have hmod' : collatzStep^[k + 1] n % 2 ^ (K' + 1) =
              ((3 * r + 1) % 2 ^ (K' + 1)) % 2 ^ (K' + 1) := by
            rw [Function.iterate_succ_apply', Nat.mod_mod]
            simpa [collatzStep_odd (by omega : r % 2 = 1)] using hodd_mod hn1
          have hni1 : k ∉ (Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1) := by simp
          have he_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card =
              ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
            rw [Finset.range_add_one, Finset.filter_insert]
            simp [hn1]
          have ho_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] n % 2 = 1)).card =
              ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card + 1 := by
            rw [Finset.range_add_one, Finset.filter_insert]
            simp [hn1, Finset.card_insert_of_notMem hni1]
          rw [← he_succ, ← ho_succ] at hcert
          exact ih (K' + 1) ((3 * r + 1) % 2 ^ (K' + 1)) (k + 1) hmod' hcert

private def checkRowAux (mask r32 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, q =>
    (mask.testBit q || terrasCert 28 16 (r32 + 32 * q) 0 0) &&
    checkRowAux mask r32 rem (q + 1)

private lemma checkRowAux_sound (mask r32 rem q : ℕ)
    (hchk : checkRowAux mask r32 rem q = true) :
    ∀ k, k < rem → mask.testBit (q + k) = true ∨ terrasCert 28 16 (r32 + 32 * (q + k)) 0 0 = true := by
  induction rem generalizing q with
  | zero => intro k hk; omega
  | succ rem ih =>
    simp only [checkRowAux, Bool.and_eq_true, Bool.or_eq_true] at hchk
    rcases hchk with ⟨hhead, htail⟩
    intro k hk
    cases k with
    | zero => simpa using hhead
    | succ k =>
      have hres := ih (q + 1) htail k (by omega)
      simpa [show q + 1 + k = q + (k + 1) by omega] using hres

private lemma close_cert {n r32 : ℕ} (hn : 32 ≤ n) (hr : n % 32 = r32)
    (hcert : terrasCert 28 16 (r32 + 32 * (n / 32 % 2048)) 0 0 = true) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  have hmod : collatzStep^[0] n % 2 ^ 16 = (r32 + 32 * (n / 32 % 2048)) % 2 ^ 16 := by
    have hr_eq : r32 + 32 * (n / 32 % 2048) = n % 65536 := by
      have h1 : n % 65536 % 32 = n % 32 := Nat.mod_mod_of_dvd n ⟨2048, by norm_num⟩
      have h2 : n % 65536 / 32 = n / 32 % 2048 := by
        rw [show (65536 : ℕ) = 32 * 2048 by norm_num]
        exact Nat.mod_mul_right_div_self n 32 2048
      rw [← hr, ← h1, ← h2, Nat.mod_add_div]
    rw [hr_eq, Function.iterate_zero_apply, show (2 : ℕ) ^ 16 = 65536 by norm_num, Nat.mod_mod]
  obtain ⟨m, hm⟩ := terrasCert_sound 28 16 n (r32 + 32 * (n / 32 % 2048)) 0 hmod (by simpa using hcert)
  exact descent_of_ratio hn hm

private def cStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

private lemma cStep_eq (n : ℕ) : cStep n = collatzStep n := by
  unfold cStep collatzStep
  by_cases h : n % 2 = 0
  · rw [if_pos h, if_pos (Nat.even_iff.mpr h)]
  · rw [if_neg h, if_neg (by rw [Nat.even_iff]; omega)]

private def dropsIn (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | s + 1, x => decide (x < n) || dropsIn n s (cStep x)

private lemma dropsIn_sound (n s x : ℕ) (h : dropsIn n s x = true) :
    ∃ k : ℕ, collatzStep^[k] x < n := by
  induction s generalizing x with
  | zero =>
    simp only [dropsIn, decide_eq_true_eq] at h
    exact ⟨0, h⟩
  | succ s ih =>
    simp only [dropsIn, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hlt | htail
    · exact ⟨0, hlt⟩
    · obtain ⟨k, hk⟩ := ih (cStep x) htail
      rw [cStep_eq] at hk
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

private lemma drops_7 : dropsIn 7 15 7 = true := by decide +kernel
private lemma drops_15 : dropsIn 15 15 15 = true := by decide +kernel
private lemma drops_27 : dropsIn 27 100 27 = true := by decide +kernel
private lemma drops_31 : dropsIn 31 100 31 = true := by decide +kernel

private lemma chk0 : checkRowAux 0x800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c 7 2048 0 = true := by decide +kernel
private lemma chk1 : checkRowAux 0x80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c0800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a 15 2048 0 = true := by decide +kernel
private lemma chk2 : checkRowAux 0x81010180011011840101010500140081051001850184100485040181019001958191101001000085010101050015018005100095019000048500019105140195810111108190108501000105001400840501019501901084810401810100108505911111011010858100000501110180041001910110100481140115051401810190018081901104010001050015018501110190018410840104011104941185059100018190008481010101011501840511011101801080851001150514111485010081819001848100010401140085051101950084108481100185019011850501109101100185810101050114008105100191019410048510010501900195 27 2048 0 = true := by decide +kernel
private lemma chk3 : checkRowAux 0xa0a9f8bb8aa8ead8a0b9b879e8b9f29091b9a299aba8f21a8098fa81e8a8e258b2b9f0b9a188e292e898b8b8a9a0d2d191b93299a928f01a8888f891b8b8a249aab9babb8b88e091c8b9f079e8b89231a098a2998b38e2988898f809f2b8f219b2b9a8baeb80e292c8b930c9e9b8d2519088b0b9aa28e21a9898b891f0b8e05398b9babaaba0aa5b80b970d1c9b9e270b0889219aab8e29a8818ea9962a8f251b8b9f288e980e293a0987899a9b8d2f0b1a9b2b9aa18f0929898f899eaa89253a8b9b2b1c928ead98090f039a8b97230b098a2b9abb8e09a9898f289e2a8b25ba298f0b8c9a0ead8e8983819a099f29191a9a2b8aaa0d01a98987a81f838a253 31 2048 0 = true := by decide +kernel

end

/-- Surviving mod-65536 lifts of `n ≡ 7 (mod 32)` (`395/2048`) outside the mod-81
backward-coalescence classes (`37/81` removed). -/
def H1 : Prop :=
  ∀ n : ℕ, 32 ≤ n → n % 32 = 7 →
    Nat.testBit 0x800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c (n / 32 % 2048) = true →
    n % 3 ≠ 2 → n % 9 ≠ 4 → n % 81 ≠ 10 →
    ∃ k : ℕ, collatzStep^[k] n < n

/-- Surviving mod-65536 lifts of `n ≡ 15 (mod 32)` (`395/2048`) outside the mod-81
backward-coalescence classes (`37/81` removed). -/
def H2 : Prop :=
  ∀ n : ℕ, 32 ≤ n → n % 32 = 15 →
    Nat.testBit 0x80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c0800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a (n / 32 % 2048) = true →
    n % 3 ≠ 2 → n % 9 ≠ 4 → n % 81 ≠ 10 →
    ∃ k : ℕ, collatzStep^[k] n < n

/-- Surviving mod-65536 lifts of `n ≡ 27 (mod 32)` (`395/2048`) outside the mod-81
backward-coalescence classes (`37/81` removed). -/
def H3 : Prop :=
  ∀ n : ℕ, 32 ≤ n → n % 32 = 27 →
    Nat.testBit 0x81010180011011840101010500140081051001850184100485040181019001958191101001000085010101050015018005100095019000048500019105140195810111108190108501000105001400840501019501901084810401810100108505911111011010858100000501110180041001910110100481140115051401810190018081901104010001050015018501110190018410840104011104941185059100018190008481010101011501840511011101801080851001150514111485010081819001848100010401140085051101950084108481100185019011850501109101100185810101050114008105100191019410048510010501900195 (n / 32 % 2048) = true →
    n % 3 ≠ 2 → n % 9 ≠ 4 → n % 81 ≠ 10 →
    ∃ k : ℕ, collatzStep^[k] n < n

/-- Surviving mod-65536 lifts of `n ≡ 31 (mod 32)` (`929/2048`) outside the mod-81
backward-coalescence classes (`37/81` removed). -/
def H4 : Prop :=
  ∀ n : ℕ, 32 ≤ n → n % 32 = 31 →
    Nat.testBit 0xa0a9f8bb8aa8ead8a0b9b879e8b9f29091b9a299aba8f21a8098fa81e8a8e258b2b9f0b9a188e292e898b8b8a9a0d2d191b93299a928f01a8888f891b8b8a249aab9babb8b88e091c8b9f079e8b89231a098a2998b38e2988898f809f2b8f219b2b9a8baeb80e292c8b930c9e9b8d2519088b0b9aa28e21a9898b891f0b8e05398b9babaaba0aa5b80b970d1c9b9e270b0889219aab8e29a8818ea9962a8f251b8b9f288e980e293a0987899a9b8d2f0b1a9b2b9aa18f0929898f899eaa89253a8b9b2b1c928ead98090f039a8b97230b098a2b9abb8e09a9898f289e2a8b25ba298f0b8c9a0ead8e8983819a099f29191a9a2b8aaa0d01a98987a81f838a253 (n / 32 % 2048) = true →
    n % 3 ≠ 2 → n % 9 ≠ 4 → n % 81 ≠ 10 →
    ∃ k : ℕ, collatzStep^[k] n < n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a006370.main := by
  intro h1 h2 h3 h4 n
  show 0 < n → ReachesOne n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he1 : n = 1
    · exact ⟨0, by rw [he1]; rfl⟩
    have hn2 : 2 ≤ n := by omega
    by_cases h32 : n % 32 ≠ 7 ∧ n % 32 ≠ 15 ∧ n % 32 ≠ 27 ∧ n % 32 ≠ 31
    · obtain ⟨k, hk⟩ := descent_mod32 hn2 h32
      obtain ⟨j, hj⟩ := ih _ hk (iterate_pos hn k)
      exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
    have hcases32 : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31 := by omega
    by_cases hlt32 : n < 32
    · rcases hcases32 with hr | hr | hr | hr
      · have hn7 : n = 7 := by omega
        subst hn7
        obtain ⟨k, hk⟩ := dropsIn_sound 7 15 7 drops_7
        obtain ⟨j, hj⟩ := ih _ hk (iterate_pos hn k)
        exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
      · have hn15 : n = 15 := by omega
        subst hn15
        obtain ⟨k, hk⟩ := dropsIn_sound 15 15 15 drops_15
        obtain ⟨j, hj⟩ := ih _ hk (iterate_pos hn k)
        exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
      · have hn27 : n = 27 := by omega
        subst hn27
        obtain ⟨k, hk⟩ := dropsIn_sound 27 100 27 drops_27
        obtain ⟨j, hj⟩ := ih _ hk (iterate_pos hn k)
        exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
      · have hn31 : n = 31 := by omega
        subst hn31
        obtain ⟨k, hk⟩ := dropsIn_sound 31 100 31 drops_31
        obtain ⟨j, hj⟩ := ih _ hk (iterate_pos hn k)
        exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
    have hge32 : 32 ≤ n := by omega
    have hodd : n % 2 = 1 := by omega
    by_cases hm3 : n % 3 = 2
    · obtain ⟨m, hmpos, hmlt, hmeq⟩ := coalesce_mod6_5 (by omega : n % 6 = 5)
      exact reachesOne_of_pred (by omega) hmeq (ih m hmlt hmpos)
    by_cases hm9 : n % 9 = 4
    · obtain ⟨m, hmpos, hmlt, hmeq⟩ := coalesce_mod18_13 (by omega : n % 18 = 13)
      exact reachesOne_of_pred (by omega) hmeq (ih m hmlt hmpos)
    by_cases hm81 : n % 81 = 10
    · obtain ⟨m, hmpos, hmlt, hmeq⟩ := coalesce_mod162_91 (by omega : n % 162 = 91)
      exact reachesOne_of_pred (by omega) hmeq (ih m hmlt hmpos)
    have hq : n / 32 % 2048 < 2048 := Nat.mod_lt _ (by norm_num)
    have hdesc : ∃ k : ℕ, collatzStep^[k] n < n := by
      rcases hcases32 with hr | hr | hr | hr
      · rcases checkRowAux_sound 0x800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c 7 2048 0 chk0 (n / 32 % 2048) hq with hbit | hcert
        · rw [Nat.zero_add] at hbit; exact h1 n hge32 hr hbit hm3 hm9 hm81
        · rw [Nat.zero_add] at hcert; exact close_cert hge32 hr hcert
      · rcases checkRowAux_sound 0x80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c0800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a 15 2048 0 chk1 (n / 32 % 2048) hq with hbit | hcert
        · rw [Nat.zero_add] at hbit; exact h2 n hge32 hr hbit hm3 hm9 hm81
        · rw [Nat.zero_add] at hcert; exact close_cert hge32 hr hcert
      · rcases checkRowAux_sound 0x81010180011011840101010500140081051001850184100485040181019001958191101001000085010101050015018005100095019000048500019105140195810111108190108501000105001400840501019501901084810401810100108505911111011010858100000501110180041001910110100481140115051401810190018081901104010001050015018501110190018410840104011104941185059100018190008481010101011501840511011101801080851001150514111485010081819001848100010401140085051101950084108481100185019011850501109101100185810101050114008105100191019410048510010501900195 27 2048 0 chk2 (n / 32 % 2048) hq with hbit | hcert
        · rw [Nat.zero_add] at hbit; exact h3 n hge32 hr hbit hm3 hm9 hm81
        · rw [Nat.zero_add] at hcert; exact close_cert hge32 hr hcert
      · rcases checkRowAux_sound 0xa0a9f8bb8aa8ead8a0b9b879e8b9f29091b9a299aba8f21a8098fa81e8a8e258b2b9f0b9a188e292e898b8b8a9a0d2d191b93299a928f01a8888f891b8b8a249aab9babb8b88e091c8b9f079e8b89231a098a2998b38e2988898f809f2b8f219b2b9a8baeb80e292c8b930c9e9b8d2519088b0b9aa28e21a9898b891f0b8e05398b9babaaba0aa5b80b970d1c9b9e270b0889219aab8e29a8818ea9962a8f251b8b9f288e980e293a0987899a9b8d2f0b1a9b2b9aa18f0929898f899eaa89253a8b9b2b1c928ead98090f039a8b97230b098a2b9abb8e09a9898f289e2a8b25ba298f0b8c9a0ead8e8983819a099f29191a9a2b8aaa0d01a98987a81f838a253 31 2048 0 chk3 (n / 32 % 2048) hq with hbit | hcert
        · rw [Nat.zero_add] at hbit; exact h4 n hge32 hr hbit hm3 hm9 hm81
        · rw [Nat.zero_add] at hcert; exact close_cert hge32 hr hcert
    obtain ⟨k, hk⟩ := hdesc
    obtain ⟨j, hj⟩ := ih _ hk (iterate_pos hn k)
    exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩

end OMA.R_oeis_a006370_R3
