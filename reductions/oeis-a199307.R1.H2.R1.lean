import OMAReductions.R_oeis_a199307_R1

-- Reduction oeis-a199307.R1.H2.R1 of step oeis-a199307.R1.H2
-- Credit: @chelindos-eng

/-!
# Cube-root sieve, Möbius parity, and cubic-residue Euler product for `4 * k ^ 3 + 1`

This reduction simplifies step `oeis-a199307.R1.H2` (the Bateman–Horn asymptotic for
`4 * k ^ 3 + 1`) in three elementary, fully verified steps before stating the two analytic
inputs:

1. **Exact local root count and Euler product simplification.** For every prime `p`, the root
   count `ω(p) = Set.ncard {n : ZMod p | 4 * n ^ 3 + 1 = 0}` equals `0` for `p = 2`, `1` for
   `p = 3` and every odd prime `p ≡ 2 (mod 3)` (so all those factors cancel to `1`), and
   `3` or `0` for `p ≡ 1 (mod 3)` according to whether `(2 : ZMod p) ^ ((p - 1) / 3) = 1`.
   Thus the Euler product equals
   `2 * ∏_{p < N, p ≡ 1 (mod 3)} (1 - 1/p)⁻¹ * (1 - ω(p)/p)` for all `N ≥ 3`.
2. **Absence of prime squares.** For every `k ≥ 1`, `4 * k ^ 3 + 1 ≠ p ^ 2`: writing an odd
   `p = 2t + 1` gives `t(t + 1) = k ^ 3` with `gcd(t, t + 1) = 1`, forcing two consecutive
   positive cubes.
3. **Cube-root sieve and Möbius projector.** Keeping `k ∈ [1, ⌊x⌋]` with
   `4 * k ^ 3 + 1 < (4 * k ^ 3 + 1).minFac ^ 3` restricts `4 * k ^ 3 + 1` to primes and
   products of two distinct primes, so `1 - μ(4 * k ^ 3 + 1)` equals `2` on primes and `0` on
   composites.

The two hypotheses below are the cube-root-sieve decomposition of the Bateman–Horn asymptotic
for `4 * k ^ 3 + 1`:
* `H1`: the count of cube-root-sifted `k ≤ x` is asymptotic to `(1 + log 2) * (C / 3) * x / log x`.
* `H2`: the negated Möbius sum over the same sifted set is asymptotic to
  `(1 - log 2) * (C / 3) * x / log x`.

Averaging `H1` and `H2` recovers `π_{4k^3+1}(x) ~ (C / 3) * x / log x`.
-/

namespace OMA.R_oeis_a199307_R1_H2_R1

open Filter Asymptotics
open scoped Topology Asymptotics

section LocalRootCounts

open scoped Classical

private lemma ncard_roots_two :
    Set.ncard {n : ZMod 2 | (4 : ZMod 2) * n ^ 3 + 1 = 0} = 0 := by
  have h : {n : ZMod 2 | (4 : ZMod 2) * n ^ 3 + 1 = 0} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    fin_cases n <;> decide
  rw [h, Set.ncard_empty]

private lemma ncard_roots_three :
    Set.ncard {n : ZMod 3 | (4 : ZMod 3) * n ^ 3 + 1 = 0} = 1 := by
  have h : {n : ZMod 3 | (4 : ZMod 3) * n ^ 3 + 1 = 0} = {(2 : ZMod 3)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    fin_cases n
    · exact iff_of_false (by decide) (by intro h; exact absurd (congrArg (ZMod.val (n := 3)) h) (by decide))
    · exact iff_of_false (by decide) (by intro h; exact absurd (congrArg (ZMod.val (n := 3)) h) (by decide))
    · exact iff_of_true (by decide) rfl
  rw [h, Set.ncard_singleton]

private lemma pow_cube_inv_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2)
    (x : ZMod p) : (x ^ 3) ^ (2 * (p / 3) + 1) = x := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · subst hx
    have hpos : 2 * (p / 3) + 1 ≠ 0 := by omega
    simp [zero_pow hpos]
  · have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
    have hexp : 3 * (2 * (p / 3) + 1) = (p - 1) * 2 + 1 := by omega
    rw [← pow_mul, hexp, pow_add, pow_mul, hfermat, one_pow, one_mul, pow_one]

private lemma ncard_roots_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p % 3 = 2) :
    Set.ncard {n : ZMod p | (4 : ZMod p) * n ^ 3 + 1 = 0} = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    have hge : 2 ≤ p := hp.two_le
    omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2ne h2ne
  let c : ZMod p := -(4 : ZMod p)⁻¹
  let d : ℕ := 2 * (p / 3) + 1
  have hset : {n : ZMod p | (4 : ZMod p) * n ^ 3 + 1 = 0} = {c ^ d} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hn
      have hcube : n ^ 3 = c := by
        have h1 : (4 : ZMod p) * n ^ 3 = -1 := eq_neg_of_add_eq_zero_left hn
        calc n ^ 3 = (4 : ZMod p)⁻¹ * ((4 : ZMod p) * n ^ 3) := by
              rw [← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]
          _ = (4 : ZMod p)⁻¹ * (-1) := by rw [h1]
          _ = c := by simp [c]
      calc n = (n ^ 3) ^ d := (pow_cube_inv_mod_three_eq_two hp hmod n).symm
        _ = c ^ d := by rw [hcube]
    · intro hn
      rw [hn]
      have hcube : (c ^ d) ^ 3 = c := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_cube_inv_mod_three_eq_two hp hmod c
      rw [hcube]
      simp [c, mul_inv_cancel₀ h4ne]
  rw [hset, Set.ncard_singleton]

private lemma exists_prim_third_root {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hp_ge : 4 ≤ p := by
    have := hp.two_le
    omega
  let k : ℕ := (p - 1) / 3
  have hkpos : 0 < k := by omega
  have h3k : 3 * k = p - 1 := by omega
  have hklt : k < orderOf g := by rw [hord]; omega
  refine ⟨((g ^ k : (ZMod p)ˣ) : ZMod p), ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm k 3, h3k, ← hord, pow_orderOf_eq_one,
      Units.val_one]
  · intro h
    have hgk : g ^ k = 1 := Units.ext (by simpa using h)
    have hd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hgk
    exact Nat.not_le_of_gt hklt (Nat.le_of_dvd hkpos hd)

private lemma ncard_roots_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    Set.ncard {n : ZMod p | (4 : ZMod p) * n ^ 3 + 1 = 0} =
      if ∃ r : ZMod p, r ^ 3 = 2 then 3 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge : 5 ≤ p := by
    have := hp.two_le
    by_contra hlt
    have hp4 : p = 4 := by omega
    subst hp4
    norm_num at hp
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hm2ne : -(2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2ne
  have hbij : Set.ncard {n : ZMod p | (4 : ZMod p) * n ^ 3 + 1 = 0} =
      Set.ncard {r : ZMod p | r ^ 3 = 2} := by
    let e : ZMod p ≃ ZMod p :=
      { toFun := fun n => -(2 : ZMod p) * n
        invFun := fun r => (-(2 : ZMod p))⁻¹ * r
        left_inv := fun n => by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hm2ne, one_mul]
        right_inv := fun r => by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hm2ne, one_mul] }
    have himg : e '' {n : ZMod p | (4 : ZMod p) * n ^ 3 + 1 = 0} =
        {r : ZMod p | r ^ 3 = 2} := by
      ext r
      constructor
      · rintro ⟨n, hn, rfl⟩
        change (-(2 : ZMod p) * n) ^ 3 = 2
        calc (-(2 : ZMod p) * n) ^ 3 = -(2 : ZMod p) * ((4 : ZMod p) * n ^ 3) := by ring
          _ = -(2 : ZMod p) * (-1) := by rw [eq_neg_of_add_eq_zero_left hn]
          _ = 2 := by ring
      · intro hr
        refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
        change (4 : ZMod p) * (e.symm r) ^ 3 + 1 = 0
        have heq : -(2 : ZMod p) * ((4 : ZMod p) * (e.symm r) ^ 3 + 1) = 0 := by
          have : (-(2 : ZMod p) * e.symm r) ^ 3 = 2 := by
            change (-(2 : ZMod p) * ((-(2 : ZMod p))⁻¹ * r)) ^ 3 = 2
            rw [← mul_assoc, mul_inv_cancel₀ hm2ne, one_mul]
            exact hr
          calc -(2 : ZMod p) * ((4 : ZMod p) * (e.symm r) ^ 3 + 1)
              = (-(2 : ZMod p) * e.symm r) ^ 3 - 2 := by ring
            _ = 0 := by rw [this, sub_self]
        exact (mul_eq_zero.mp heq).resolve_left hm2ne
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  rw [hbij]
  split_ifs with hcube
  · obtain ⟨r₀, hr₀⟩ := hcube
    have hr₀ne : r₀ ≠ 0 := by
      intro h
      subst h
      simp at hr₀
      exact h2ne hr₀.symm
    obtain ⟨ω, hω3, hωne⟩ := exists_prim_third_root hp hmod
    have hωne0 : ω ≠ 0 := by
      intro h
      subst h
      norm_num at hω3
    have hωsum : ω ^ 2 + ω + 1 = 0 := by
      have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
        calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
          _ = 0 := by rw [hω3, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hωne)
    have hω2ne1 : ω ^ 2 ≠ 1 := by
      intro h
      apply hωne
      calc ω = ω ^ 3 := by
            rw [show ω ^ 3 = ω * ω ^ 2 by ring, h, mul_one]
        _ = 1 := hω3
    have hω2neω : ω ^ 2 ≠ ω := by
      intro h
      apply hωne
      exact mul_left_cancel₀ hωne0 (by simpa [sq] using h)
    have hset : {r : ZMod p | r ^ 3 = 2} = {r₀, ω * r₀, ω ^ 2 * r₀} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hr
        let u := r * r₀⁻¹
        have hu3 : u ^ 3 = 1 := by
          simp only [u, mul_pow, inv_pow, hr, hr₀, mul_inv_cancel₀ h2ne]
        have hfac : (u - 1) * (u - ω) * (u - ω ^ 2) = 0 := by
          calc (u - 1) * (u - ω) * (u - ω ^ 2)
              = u ^ 3 - (ω ^ 2 + ω + 1) * u ^ 2 +
                  (ω ^ 3 + ω ^ 2 + ω) * u - ω ^ 3 := by ring
            _ = u ^ 3 - 0 * u ^ 2 + (1 + ω ^ 2 + ω) * u - 1 := by rw [hωsum, hω3]
            _ = u ^ 3 - 1 := by
                have : 1 + ω ^ 2 + ω = 0 := by linear_combination hωsum
                rw [this]
                ring
            _ = 0 := by rw [hu3, sub_self]
        have hcases : u = 1 ∨ u = ω ∨ u = ω ^ 2 := by
          rcases mul_eq_zero.mp hfac with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
          · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
        have hrmul : r = u * r₀ := by
          simp only [u, mul_assoc, inv_mul_cancel₀ hr₀ne, mul_one]
        rcases hcases with h1 | h2 | h3
        · left; rw [hrmul, h1, one_mul]
        · right; left; rw [hrmul, h2]
        · right; right; rw [hrmul, h3]
      · rintro (rfl | rfl | rfl)
        · exact hr₀
        · rw [mul_pow, hω3, one_mul, hr₀]
        · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hω3, one_pow,
            one_mul, hr₀]
    rw [hset]
    have hd1 : r₀ ≠ ω * r₀ := by
      intro h
      apply hωne
      exact mul_right_cancel₀ hr₀ne (by simpa using h.symm)
    have hd2 : r₀ ≠ ω ^ 2 * r₀ := by
      intro h
      apply hω2ne1
      exact mul_right_cancel₀ hr₀ne (by simpa using h.symm)
    have hd3 : ω * r₀ ≠ ω ^ 2 * r₀ := by
      intro h
      apply hω2neω
      exact mul_right_cancel₀ hr₀ne h.symm
    rw [Set.ncard_insert_of_notMem (by simp [hd1, hd2])]
    rw [Set.ncard_insert_of_notMem (by simp [hd3])]
    rw [Set.ncard_singleton]
  · have h : {r : ZMod p | r ^ 3 = 2} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hr
      exact hcube ⟨r, hr⟩
    rw [h, Set.ncard_empty]

private lemma is_cube_two_iff {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    (∃ r : ZMod p, r ^ 3 = 2) ↔ (2 : ZMod p) ^ ((p - 1) / 3) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge : 5 ≤ p := by
    have := hp.two_le
    by_contra hlt
    have hp4 : p = 4 := by omega
    subst hp4
    norm_num at hp
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  let k : ℕ := (p - 1) / 3
  have hkpos : 0 < k := by omega
  have h3k : 3 * k = p - 1 := by omega
  constructor
  · rintro ⟨r, hr⟩
    have hrne : r ≠ 0 := by
      intro h
      subst h
      simp at hr
      exact h2ne hr.symm
    rw [← hr, ← pow_mul, h3k]
    exact ZMod.pow_card_sub_one_eq_one hrne
  · intro hpow
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hu_pow : u ^ k = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      simpa [u] using hpow)
    have hgz : g ^ (m * (k : ℤ)) = 1 := by
      rw [zpow_mul, hm, zpow_natCast, hu_pow]
    have hdvd : ((p - 1 : ℕ) : ℤ) ∣ m * (k : ℤ) := by
      rw [← hord]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hgz
    have hdvd3 : (3 : ℤ) ∣ m := by
      have hcast : ((p - 1 : ℕ) : ℤ) = (3 : ℤ) * (k : ℤ) := by exact_mod_cast h3k.symm
      rw [hcast] at hdvd
      have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hkpos.ne'
      exact (mul_dvd_mul_iff_right hk0).mp hdvd
    obtain ⟨t, ht⟩ := hdvd3
    refine ⟨((g ^ t : (ZMod p)ˣ) : ZMod p), ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
      show t * (3 : ℕ) = m by omega, hm]
    simp [u]

private lemma euler_product_eq_filter_mod_three_eq_one {N : ℕ} (hN : 3 ≤ N) :
    (∏ p ∈ Nat.primesBelow N,
        (1 - (1 : ℝ) / p)⁻¹ *
          (1 - (Set.ncard {n : ZMod p | (4 : ZMod p) * n ^ 3 + 1 = 0} : ℝ) / p)) =
      2 * ∏ p ∈ (Nat.primesBelow N).filter (fun p => p % 3 = 1),
        (1 - (1 : ℝ) / p)⁻¹ *
          (1 - (if ∃ r : ZMod p, r ^ 3 = 2 then (3 : ℝ) else 0) / p) := by
  have h2mem : (2 : ℕ) ∈ Nat.primesBelow N := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  rw [← Finset.mul_prod_erase _ _ h2mem]
  have hf2 : (1 - (1 : ℝ) / (2 : ℕ))⁻¹ *
      (1 - (Set.ncard {n : ZMod 2 | (4 : ZMod 2) * n ^ 3 + 1 = 0} : ℝ) / (2 : ℕ)) = 2 := by
    rw [ncard_roots_two]
    norm_num
  rw [hf2]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not ((Nat.primesBelow N).erase 2) (fun p => p % 3 = 1)]
  have hfilt : ((Nat.primesBelow N).erase 2).filter (fun p => p % 3 = 1) =
      (Nat.primesBelow N).filter (fun p => p % 3 = 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · intro h
      refine ⟨⟨?_, h.1⟩, h.2⟩
      intro h2
      subst h2
      omega
  have hone : ∏ p ∈ ((Nat.primesBelow N).erase 2).filter (fun p => ¬ p % 3 = 1),
      (1 - (1 : ℝ) / p)⁻¹ *
        (1 - (Set.ncard {n : ZMod p | (4 : ZMod p) * n ^ 3 + 1 = 0} : ℝ) / p) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_erase] at hp
    obtain ⟨⟨hp2, hpmem⟩, hnot1⟩ := hp
    have hprime : p.Prime := (Nat.mem_primesBelow.mp hpmem).2
    have hnc : Set.ncard {n : ZMod p | (4 : ZMod p) * n ^ 3 + 1 = 0} = 1 := by
      have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have hp3 : p = 3 := by
          have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
          rcases hprime.eq_one_or_self_of_dvd 3 hd with h | h
          · omega
          · exact h.symm
        subst hp3
        exact ncard_roots_three
      · exact (hnot1 h1).elim
      · exact ncard_roots_mod_three_eq_two hprime hp2 h2
    rw [hnc, Nat.cast_one]
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.one_lt
    have hne : (1 : ℝ) - (1 : ℝ) / (p : ℝ) ≠ 0 := by
      have : (1 : ℝ) / (p : ℝ) < 1 := by rwa [div_lt_one (by linarith)]
      linarith
    exact inv_mul_cancel₀ hne
  rw [hone, mul_one, hfilt]
  refine Finset.prod_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter] at hp
  have hprime : p.Prime := (Nat.mem_primesBelow.mp hp.1).2
  rw [ncard_roots_mod_three_eq_one hprime hp.2]
  split_ifs <;> norm_num

private lemma euler_product_eq_filter_euler_criterion {N : ℕ} (hN : 3 ≤ N) :
    (∏ p ∈ Nat.primesBelow N,
        (1 - (1 : ℝ) / p)⁻¹ *
          (1 - (Set.ncard {n : ZMod p | (4 : ZMod p) * n ^ 3 + 1 = 0} : ℝ) / p)) =
      2 * ∏ p ∈ (Nat.primesBelow N).filter (fun p => p % 3 = 1),
        (1 - (1 : ℝ) / p)⁻¹ *
          (1 - (if (2 : ZMod p) ^ ((p - 1) / 3) = 1 then (3 : ℝ) else 0) / p) := by
  rw [euler_product_eq_filter_mod_three_eq_one hN]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter] at hp
  have hprime : p.Prime := (Nat.mem_primesBelow.mp hp.1).2
  simp only [is_cube_two_iff hprime hp.2]

end LocalRootCounts

section CubeRootSieve

private lemma four_mul_cube_add_one_ne_sq {k p : ℕ} (hk : 1 ≤ k) :
    4 * k ^ 3 + 1 ≠ p ^ 2 := by
  intro h
  have hp_odd : Odd p := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    obtain ⟨t, ht⟩ := heven
    have hmod := congrArg (· % 2) h
    rw [ht] at hmod
    ring_nf at hmod
    omega
  obtain ⟨t, ht⟩ := hp_odd
  have hkt : k ^ 3 = t * (t + 1) := by
    nlinarith
  have hk3 : 1 ≤ k ^ 3 := one_le_pow₀ hk
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have : t = 0 := by omega
    subst this
    omega
  have hcop : Nat.Coprime t (t + 1) := by
    simp [Nat.coprime_self_add_right]
  have hgcd1 : IsUnit (gcd t (t + 1)) := by
    change IsUnit (Nat.gcd t (t + 1))
    rw [hcop.gcd_eq_one]
    exact isUnit_one
  have hgcd2 : IsUnit (gcd (t + 1) t) := by
    change IsUnit (Nat.gcd (t + 1) t)
    rw [hcop.symm.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hgcd1 hkt.symm
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hgcd2 (by linarith : (t + 1) * t = k ^ 3)
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have : a = 0 := by omega
    subst this
    omega
  have hab : a < b := by
    by_contra hba
    have hle : b ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (Nat.le_of_not_lt hba) 3
    omega
  have hb_ge : a + 1 ≤ b := hab
  have hcube : (a + 1) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hb_ge 3
  nlinarith

private lemma neg_moebius_test {k : ℕ} (hk : 1 ≤ k)
    (hs : 4 * k ^ 3 + 1 < (4 * k ^ 3 + 1).minFac ^ 3) :
    (1 : ℝ) + -(ArithmeticFunction.moebius (4 * k ^ 3 + 1) : ℝ) =
      if (4 * k ^ 3 + 1).Prime then 2 else 0 := by
  set m : ℕ := 4 * k ^ 3 + 1 with hm_def
  by_cases hp : m.Prime
  · rw [if_pos hp, ArithmeticFunction.moebius_apply_prime hp]
    norm_num
  · rw [if_neg hp]
    have hk3 : 1 ≤ k ^ 3 := one_le_pow₀ hk
    have hm_ne1 : m ≠ 1 := by omega
    set p : ℕ := m.minFac with hp_def
    have hp_prime : p.Prime := Nat.minFac_prime hm_ne1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    obtain ⟨q, hq_eq⟩ := hp_dvd
    have hq_ne0 : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq_eq
      omega
    have hq_ne1 : q ≠ 1 := by
      intro hq1
      rw [hq1, mul_one] at hq_eq
      exact hp (hq_eq ▸ hp_prime)
    have hq_prime : q.Prime := by
      by_contra hq_np
      set r : ℕ := q.minFac
      have hr_prime : r.Prime := Nat.minFac_prime hq_ne1
      have hr_dvd_q : r ∣ q := Nat.minFac_dvd q
      have hr_sq : r ^ 2 ≤ q :=
        Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hq_ne0) hq_np
      have hp_le_r : p ≤ r :=
        Nat.minFac_le_of_dvd hr_prime.two_le (hr_dvd_q.trans ⟨p, by linarith⟩)
      have hpr_cube : p ^ 3 ≤ m := by
        calc p ^ 3 = p * p ^ 2 := by ring
          _ ≤ p * r ^ 2 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp_le_r 2)
          _ ≤ p * q := Nat.mul_le_mul_left p hr_sq
          _ = m := hq_eq.symm
      omega
    have hne : p ≠ q := by
      intro heq
      apply four_mul_cube_add_one_ne_sq (k := k) (p := p) hk
      rw [← hm_def, hq_eq, ← heq, sq]
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hne
    have hμ : ArithmeticFunction.moebius m = 1 := by
      rw [hq_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp_prime,
        ArithmeticFunction.moebius_apply_prime hq_prime]
      norm_num
    rw [hμ]
    norm_num

private lemma cube_sieve_projector (x : ℝ) :
    (((Finset.range (⌊x⌋₊ + 1)).filter
        (fun k : ℕ => 1 ≤ k ∧ 4 * k ^ 3 + 1 < (4 * k ^ 3 + 1).minFac ^ 3)).card : ℝ) +
      (∑ k ∈ (Finset.range (⌊x⌋₊ + 1)).filter
          (fun k : ℕ => 1 ≤ k ∧ 4 * k ^ 3 + 1 < (4 * k ^ 3 + 1).minFac ^ 3),
          (-(ArithmeticFunction.moebius (4 * k ^ 3 + 1) : ℝ))) =
    2 * (((Finset.range (⌊x⌋₊ + 1)).filter
        (fun k : ℕ => (4 * k ^ 3 + 1).Prime)).card : ℝ) := by
  set S : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter
    (fun k : ℕ => 1 ≤ k ∧ 4 * k ^ 3 + 1 < (4 * k ^ 3 + 1).minFac ^ 3)
  have hsum : (S.card : ℝ) +
      ∑ k ∈ S, (-(ArithmeticFunction.moebius (4 * k ^ 3 + 1) : ℝ)) =
      ∑ k ∈ S, ((1 : ℝ) + -(ArithmeticFunction.moebius (4 * k ^ 3 + 1) : ℝ)) := by
    rw [Finset.sum_add_distrib]
    simp
  rw [hsum]
  have hcong : ∑ k ∈ S, ((1 : ℝ) + -(ArithmeticFunction.moebius (4 * k ^ 3 + 1) : ℝ)) =
      ∑ k ∈ S, if (4 * k ^ 3 + 1).Prime then (2 : ℝ) else 0 :=
    Finset.sum_congr rfl fun k hk => by
      have hk' := (Finset.mem_filter.mp hk).2
      exact neg_moebius_test hk'.1 hk'.2
  rw [hcong, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  have hfilt : S.filter (fun k : ℕ => (4 * k ^ 3 + 1).Prime) =
      (Finset.range (⌊x⌋₊ + 1)).filter (fun k : ℕ => (4 * k ^ 3 + 1).Prime) := by
    ext k
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hr, _⟩, hp⟩
      exact ⟨hr, hp⟩
    · rintro ⟨hr, hp⟩
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        norm_num at hp
      have hs : 4 * k ^ 3 + 1 < (4 * k ^ 3 + 1).minFac ^ 3 := by
        rw [hp.minFac_eq]
        simpa using pow_lt_pow_right₀ hp.one_lt (show 1 < 3 by decide)
      exact ⟨⟨hr, hk1, hs⟩, hp⟩
  rw [hfilt]

end CubeRootSieve


/-- Explicit `p ≡ 1 (mod 3)` cubic-residue Euler product convergence implies that the number
of `k ∈ [1, ⌊x⌋]` such that `4 * k ^ 3 + 1` has no prime factor `≤ (4 * k ^ 3 + 1) ^ (1/3)`
is asymptotic to `(1 + log 2) * (C / 3) * x / log x`. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C →
    Tendsto (fun N : ℕ => 2 * ∏ p ∈ (Nat.primesBelow N).filter (fun p => p % 3 = 1),
        (1 - (1 : ℝ) / p)⁻¹ *
          (1 - (if (2 : ZMod p) ^ ((p - 1) / 3) = 1 then (3 : ℝ) else 0) / p))
      atTop (𝓝 C) →
    Tendsto (fun x : ℝ =>
        (((Finset.range (⌊x⌋₊ + 1)).filter
          (fun k : ℕ => 1 ≤ k ∧ 4 * k ^ 3 + 1 < (4 * k ^ 3 + 1).minFac ^ 3)).card : ℝ) /
        (C / 3 * x / Real.log x))
      atTop (𝓝 (1 + Real.log 2))

/-- On the same cube-root-sifted set (where every `4 * k ^ 3 + 1` is prime or a product of
two distinct primes), the negated Möbius sum `-μ(4 * k ^ 3 + 1)` is asymptotic to
`(1 - log 2) * (C / 3) * x / log x`. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C →
    Tendsto (fun N : ℕ => 2 * ∏ p ∈ (Nat.primesBelow N).filter (fun p => p % 3 = 1),
        (1 - (1 : ℝ) / p)⁻¹ *
          (1 - (if (2 : ZMod p) ^ ((p - 1) / 3) = 1 then (3 : ℝ) else 0) / p))
      atTop (𝓝 C) →
    Tendsto (fun x : ℝ =>
        (∑ k ∈ (Finset.range (⌊x⌋₊ + 1)).filter
          (fun k : ℕ => 1 ≤ k ∧ 4 * k ^ 3 + 1 < (4 * k ^ 3 + 1).minFac ^ 3),
          (-(ArithmeticFunction.moebius (4 * k ^ 3 + 1) : ℝ))) /
        (C / 3 * x / Real.log x))
      atTop (𝓝 (1 - Real.log 2))

theorem main : H1 → H2 → OMA.R_oeis_a199307_R1.H2 := by
  intro h1 h2 C hC hconv
  have hconv_exp :
      Tendsto (fun N : ℕ => 2 * ∏ p ∈ (Nat.primesBelow N).filter (fun p => p % 3 = 1),
          (1 - (1 : ℝ) / p)⁻¹ *
            (1 - (if (2 : ZMod p) ^ ((p - 1) / 3) = 1 then (3 : ℝ) else 0) / p))
        atTop (𝓝 C) := by
    refine hconv.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    exact euler_product_eq_filter_euler_criterion hN
  have hlim1 := h1 C hC hconv_exp
  have hlim2 := h2 C hC hconv_exp
  have hsum := hlim1.add hlim2
  rw [show (1 + Real.log 2) + (1 - Real.log 2) = 2 by ring] at hsum
  have hhalf := hsum.div_const 2
  rw [show (2 : ℝ) / 2 = 1 by norm_num] at hhalf
  have hg_ne : ∀ᶠ x : ℝ in atTop, C / 3 * x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    positivity
  refine (Asymptotics.isEquivalent_iff_tendsto_one (hg_ne.mono fun _ hx => hx)).2 ?_
  refine hhalf.congr' ?_
  filter_upwards with x
  dsimp only [Pi.div_apply]
  rw [← add_div, cube_sieve_projector x]
  ring

end OMA.R_oeis_a199307_R1_H2_R1
