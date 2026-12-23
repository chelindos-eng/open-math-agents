import OMAStatements.S_oeis_a123375
import Mathlib

-- Reduction oeis-a123375.R2 of A123375: Least k such that the difference between consecutive semiprimes A065516(k) equals n, or 0 if no such k exists.
-- Credit: @chelindos-eng
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Strategy:
-- 1. Prove the small gap cases n = 1, 2, 3, 4, 6 unconditionally using explicit consecutive semiprime pairs.
-- 2. For any n ≥ 1 and prime s ∤ n (with s = 2 for odd n, and an odd prime s > n for even n),
--    construct by iterated Chinese Remainder Theorem a modulus M > 0 and residue r such that
--    every interior integer s * x + i (0 < i < n) with x ≡ r [MOD M] is divisible by a distinct
--    prime cube p_i^3 (p_i > max s n), and therefore cannot be semiprime.
-- 3. This eliminates the "no semiprime strictly in between" condition completely and splits the
--    remaining gaps into two Chen-type two-linear-form hypotheses: H1 (odd n ≥ 5) and H2 (even n ≥ 8).

namespace OMA.R_oeis_a123375_R2

open OMA.S_oeis_a123375

private lemma isSemiprime_infinite : Set.Infinite {m : ℕ | IsSemiprime m} := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  refine ⟨2 * p, ⟨2, p, Nat.prime_two, hp, rfl⟩, ?_⟩
  omega

private lemma exists_gap_of_consecutive (m n : ℕ) (hn : 0 < n)
    (hm : IsSemiprime m) (hmn : IsSemiprime (m + n))
    (hmid : ∀ i : ℕ, 0 < i → i < n → ¬ IsSemiprime (m + i)) :
    ∃ k : ℕ, 0 < k ∧ gap k = n := by
  classical
  have hinf := isSemiprime_infinite
  let j := Nat.count IsSemiprime m
  refine ⟨j + 1, Nat.succ_pos j, ?_⟩
  have hj : Nat.nth IsSemiprime j = m := Nat.nth_count hm
  have hmn_nth : Nat.nth IsSemiprime (Nat.count IsSemiprime (m + n)) = m + n := Nat.nth_count hmn
  have hlt_count : j < Nat.count IsSemiprime (m + n) := by
    by_contra h
    have heq_c : j = Nat.count IsSemiprime (m + n) :=
      le_antisymm (Nat.count_monotone IsSemiprime (by omega)) (by omega)
    have heq_m : m = m + n := hj.symm.trans (by rw [heq_c, hmn_nth])
    omega
  have hle : Nat.nth IsSemiprime (j + 1) ≤ m + n := by
    rw [← hmn_nth]
    exact (Nat.nth_strictMono hinf).monotone hlt_count
  have hgt : m < Nat.nth IsSemiprime (j + 1) := by
    rw [← hj]
    exact Nat.nth_strictMono hinf (Nat.lt_succ_self j)
  have hmem : IsSemiprime (Nat.nth IsSemiprime (j + 1)) := Nat.nth_mem_of_infinite hinf (j + 1)
  have heq : Nat.nth IsSemiprime (j + 1) = m + n := by
    by_contra hne
    have hlt : Nat.nth IsSemiprime (j + 1) < m + n := lt_of_le_of_ne hle hne
    have hcontra := hmid (Nat.nth IsSemiprime (j + 1) - m) (by omega) (by omega)
    rw [Nat.add_sub_cancel' hgt.le] at hcontra
    exact hcontra hmem
  simp only [gap, semiprime, Nat.add_sub_cancel]
  rw [hj, heq]
  omega

private lemma not_isSemiprime_of_prime {m : ℕ} (hm : m.Prime) : ¬ IsSemiprime m := by
  rintro ⟨p, q, hp, hq, h⟩
  rcases hm.isUnit_or_isUnit h with hp1 | hq1
  · exact hp.ne_one (Nat.isUnit_iff.mp hp1)
  · exact hq.ne_one (Nat.isUnit_iff.mp hq1)

private lemma not_isSemiprime_of_triple_mul {a b c m : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hm : m = a * b * c) : ¬ IsSemiprime m := by
  rintro ⟨p, q, hp, hq, heq⟩
  subst hm
  have hpd : p ∣ a * b * c := ⟨q, heq⟩
  have hdiv_prime : ∀ x y : ℕ, 1 < x → 1 < y → ¬ (x * y).Prime := by
    intro x y hx hy hpr
    rcases hpr.isUnit_or_isUnit rfl with h1 | h2
    · exact (Nat.ne_of_gt hx) (Nat.isUnit_iff.mp h1)
    · exact (Nat.ne_of_gt hy) (Nat.isUnit_iff.mp h2)
  rcases hp.dvd_mul.mp hpd with hab | hc'
  · rcases hp.dvd_mul.mp hab with ha' | hb'
    · obtain ⟨t, rfl⟩ := ha'
      have ht : 0 < t := by nlinarith
      have hqt : q = t * b * c := by nlinarith
      have : q = t * (b * c) := by linarith
      rcases hq.isUnit_or_isUnit this with h1 | h2
      · have ht1 : t = 1 := Nat.isUnit_iff.mp h1
        rw [ht1, one_mul] at this
        exact hdiv_prime b c hb hc (this ▸ hq)
      · have hbc : b * c = 1 := Nat.isUnit_iff.mp h2
        nlinarith
    · obtain ⟨t, rfl⟩ := hb'
      have ht : 0 < t := by nlinarith
      have hqt : q = t * (a * c) := by nlinarith
      rcases hq.isUnit_or_isUnit hqt with h1 | h2
      · have ht1 : t = 1 := Nat.isUnit_iff.mp h1
        rw [ht1, one_mul] at hqt
        exact hdiv_prime a c ha hc (hqt ▸ hq)
      · have hac : a * c = 1 := Nat.isUnit_iff.mp h2
        nlinarith
  · obtain ⟨t, rfl⟩ := hc'
    have ht : 0 < t := by nlinarith
    have hqt : q = t * (a * b) := by nlinarith
    rcases hq.isUnit_or_isUnit hqt with h1 | h2
    · have ht1 : t = 1 := Nat.isUnit_iff.mp h1
      rw [ht1, one_mul] at hqt
      exact hdiv_prime a b ha hb (hqt ▸ hq)
    · have hab : a * b = 1 := Nat.isUnit_iff.mp h2
      nlinarith

private lemma not_isSemiprime_of_prime_cube_dvd {p m : ℕ} (hp : p.Prime) (hd : p ^ 3 ∣ m) :
    ¬ IsSemiprime m := by
  obtain ⟨k, rfl⟩ := hd
  by_cases hk : k = 0
  · subst hk
    rintro ⟨q₁, q₂, hq₁, hq₂, h⟩
    exact (mul_pos hq₁.pos hq₂.pos).ne' (by simpa using h.symm)
  · refine not_isSemiprime_of_triple_mul hp.one_lt hp.one_lt (a := p) (b := p) (c := p * k) ?_ (by ring)
    have hp2 : 2 ≤ p := hp.two_le
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    nlinarith

private lemma exists_crt_interior (n s : ℕ) (_hn : 0 < n) (hs : s.Prime) (hsn : ¬ s ∣ n)
    (hpar : Even n → Odd s) :
    ∀ d : ℕ, 1 ≤ d → d ≤ n → ∃ M r : ℕ,
      0 < M ∧
      (Even n → 2 ∣ M ∧ Odd r) ∧
      Nat.Coprime r M ∧
      Nat.Coprime (s * r + n) (s * M) ∧
      (∀ x : ℕ, x ≡ r [MOD M] → ∀ i : ℕ, 0 < i → i < d → ¬ IsSemiprime (s * x + i)) := by
  intro d hd1 hdn
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      by_cases he : Even n
      · refine ⟨2, 1, by norm_num, fun _ => ⟨dvd_refl 2, by decide⟩, by norm_num, ?_, ?_⟩
        · rw [Nat.coprime_mul_iff_right]
          refine ⟨?_, ?_⟩
          · rw [Nat.coprime_comm, hs.coprime_iff_not_dvd]
            intro hdvd
            apply hsn
            rw [mul_one] at hdvd
            exact (Nat.dvd_add_right (dvd_refl s)).mp hdvd
          · rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
            have hos := hpar he
            obtain ⟨a, ha⟩ := he
            obtain ⟨b, hb⟩ := hos
            omega
        · intro x _ i hi1 hi2; omega
      · refine ⟨1, 1, by norm_num, fun h => (he h).elim, by norm_num, ?_, ?_⟩
        · rw [mul_one, Nat.coprime_comm, hs.coprime_iff_not_dvd]
          intro hdvd
          apply hsn
          simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub hdvd (dvd_refl s)
        · intro x _ i hi1 hi2; omega
    · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hd_lt : d < n := Nat.lt_of_succ_le hdn
      obtain ⟨M, r, hMpos, hMpar, hrM, hsrM, hinter⟩ := ih hd_pos hd_lt.le
      obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (max (max s n) M + 1)
      have hps : s < p := by omega
      have hpn : n < p := by omega
      have hpM : M < p := by omega
      have hcop_Mp : Nat.Coprime M (p ^ 3) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hMpos hpM)).symm).pow_right 3
      have hcop_sp : Nat.Coprime s (p ^ 3) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs.pos hps)).symm).pow_right 3
      have hp3_pos : 0 < p ^ 3 := pow_pos hp.pos 3
      have hp3_gt1 : 1 < p ^ 3 := one_lt_pow₀ hp.one_lt (by norm_num)
      have hdp3 : d ≤ p ^ 3 := by
        have hp_le : p ≤ p ^ 3 := Nat.le_self_pow (by norm_num) p
        omega
      let aZ : ℤ := Nat.gcdA s (p ^ 3) % (p ^ 3 : ℤ)
      have haZ_nonneg : 0 ≤ aZ := Int.emod_nonneg _ (by exact_mod_cast hp3_pos.ne')
      let u : ℕ := aZ.toNat
      have huZ : (u : ℤ) = aZ := Int.toNat_of_nonneg haZ_nonneg
      have hu : (s * u) % p ^ 3 = 1 := by
        have hbez : (1 : ℤ) = (s : ℤ) * Nat.gcdA s (p ^ 3) + (p ^ 3 : ℤ) * Nat.gcdB s (p ^ 3) := by
          have hg := Nat.gcd_eq_gcd_ab s (p ^ 3)
          rw [hcop_sp.gcd_eq_one] at hg
          simpa using hg
        have hmodZ : ((s * u : ℕ) : ℤ) % (p ^ 3 : ℤ) = 1 := by
          push_cast
          rw [huZ]
          have : (s : ℤ) * aZ % (p ^ 3 : ℤ) = ((s : ℤ) * Nat.gcdA s (p ^ 3)) % (p ^ 3 : ℤ) := by
            simp [aZ, Int.mul_emod]
          rw [this]
          have hsub : (s : ℤ) * Nat.gcdA s (p ^ 3) = 1 + (p ^ 3 : ℤ) * (-Nat.gcdB s (p ^ 3)) := by
            linarith
          rw [hsub, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp3_gt1)]
        exact_mod_cast hmodZ
      let c := u * (p ^ 3 - d)
      have hsc_mod : s * c + d ≡ 0 [MOD p ^ 3] := by
        change (s * (u * (p ^ 3 - d)) + d) % p ^ 3 = 0 % p ^ 3
        have h1 : s * (u * (p ^ 3 - d)) % p ^ 3 = ((s * u % p ^ 3) * ((p ^ 3 - d) % p ^ 3)) % p ^ 3 := by
          rw [← mul_assoc, Nat.mul_mod]
        rw [Nat.add_mod, h1, hu, one_mul, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hdp3, Nat.mod_self, Nat.zero_mod]
      let r' := (Nat.chineseRemainder hcop_Mp r c).val
      have hr'_M : r' ≡ r [MOD M] := (Nat.chineseRemainder hcop_Mp r c).property.1
      have hr'_p : r' ≡ c [MOD p ^ 3] := (Nat.chineseRemainder hcop_Mp r c).property.2
      have hsr'_d : p ^ 3 ∣ s * r' + d := by
        have hmod : s * r' + d ≡ s * c + d [MOD p ^ 3] := (hr'_p.mul_left s).add_right d
        exact Nat.dvd_of_mod_eq_zero (hmod.trans hsc_mod)
      refine ⟨M * p ^ 3, r', mul_pos hMpos hp3_pos, ?_, ?_, ?_, ?_⟩
      · intro he
        obtain ⟨h2M, hrodd⟩ := hMpar he
        refine ⟨dvd_mul_of_dvd_left h2M _, ?_⟩
        have hmod2 : r' ≡ r [MOD 2] := hr'_M.of_dvd h2M
        rw [Nat.odd_iff] at hrodd ⊢
        change r' % 2 = r % 2 at hmod2
        omega
      · rw [Nat.coprime_mul_iff_right]
        refine ⟨?_, ?_⟩
        · rw [Nat.Coprime, hr'_M.gcd_eq]
          exact hrM
        · rw [Nat.coprime_pow_right_iff (by norm_num)]
          refine (hp.coprime_iff_not_dvd.mpr ?_).symm
          intro hpr'
          have hpd : p ∣ d := by
            have h1 : p ∣ s * r' := dvd_mul_of_dvd_right hpr' s
            have h2 : p ∣ s * r' + d := dvd_trans (dvd_pow_self p (by norm_num)) hsr'_d
            exact (Nat.dvd_add_right h1).mp h2
          exact Nat.not_dvd_of_pos_of_lt hd_pos (lt_trans hd_lt hpn) hpd
      · rw [← mul_assoc, Nat.coprime_mul_iff_right]
        refine ⟨?_, ?_⟩
        · have hmod : s * r' + n ≡ s * r + n [MOD s * M] := by
            change (s * r' + n) % (s * M) = (s * r + n) % (s * M)
            rw [Nat.add_mod, Nat.mul_mod_mul_left, hr'_M, ← Nat.mul_mod_mul_left, ← Nat.add_mod]
          rw [Nat.Coprime, hmod.gcd_eq]
          exact hsrM
        · rw [Nat.coprime_pow_right_iff (by norm_num)]
          refine (hp.coprime_iff_not_dvd.mpr ?_).symm
          intro hpn'
          have hpd : p ∣ n - d := by
            have h1 : p ∣ s * r' + d := dvd_trans (dvd_pow_self p (by norm_num)) hsr'_d
            have hsub : (s * r' + n) - (s * r' + d) = n - d := by omega
            rw [← hsub]
            exact Nat.dvd_sub hpn' h1
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hpd
      · intro x hx i hi1 hi2
        by_cases hid : i < d
        · exact hinter x ((hx.of_dvd (dvd_mul_right M (p ^ 3))).trans hr'_M) i hi1 hid
        · have hi_eq : i = d := by omega
          subst hi_eq
          have hxp : x ≡ r' [MOD p ^ 3] := hx.of_dvd (dvd_mul_left (p ^ 3) M)
          have hsx_mod : s * x + i ≡ s * r' + i [MOD p ^ 3] := (hxp.mul_left s).add_right i
          have hdvd : p ^ 3 ∣ s * x + i := by
            exact Nat.dvd_of_mod_eq_zero (Eq.trans hsx_mod (Nat.mod_eq_zero_of_dvd hsr'_d))
          exact not_isSemiprime_of_prime_cube_dvd hp hdvd

/-- Odd gaps n ≥ 5 reduced via CRT prime cubes to finding a prime p = M * t + r
such that 2 * p + n is semiprime. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n →
  ∀ M r : ℕ, 0 < M → Nat.Coprime r M → Nat.Coprime (2 * r + n) (2 * M) →
    ∃ t : ℕ, (M * t + r).Prime ∧ IsSemiprime (2 * (M * t + r) + n)

/-- Even gaps n ≥ 8 reduced via CRT prime cubes to finding a prime p = M * t + r
such that s * p + n is semiprime, for an odd prime s not dividing n. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → Even n →
  ∀ s : ℕ, s.Prime → Odd s → ¬ s ∣ n →
  ∀ M r : ℕ, 0 < M → 2 ∣ M → Odd r → Nat.Coprime r M → Nat.Coprime (s * r + n) (s * M) →
    ∃ t : ℕ, (M * t + r).Prime ∧ IsSemiprime (s * (M * t + r) + n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a123375.main := by
  intro h1 h2 n hn
  -- Unconditionally settle the small cases n = 1, 2, 3, 4, 6
  by_cases hn1 : n = 1
  · subst hn1
    exact exists_gap_of_consecutive 14 1 (by norm_num)
      ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
      ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
      (fun i hi1 hi2 => by omega)
  by_cases hn2 : n = 2
  · subst hn2
    refine exists_gap_of_consecutive 4 2 (by norm_num)
      ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
      ⟨2, 3, by norm_num, by norm_num, by norm_num⟩ ?_
    intro i hi1 hi2
    have : i = 1 := by omega
    subst this
    exact not_isSemiprime_of_prime (by norm_num)
  by_cases hn3 : n = 3
  · subst hn3
    refine exists_gap_of_consecutive 6 3 (by norm_num)
      ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
      ⟨3, 3, by norm_num, by norm_num, by norm_num⟩ ?_
    intro i hi1 hi2
    interval_cases i
    · exact not_isSemiprime_of_prime (by norm_num)
    · exact not_isSemiprime_of_prime_cube_dvd (p := 2) (by norm_num) (by norm_num)
  by_cases hn4 : n = 4
  · subst hn4
    refine exists_gap_of_consecutive 10 4 (by norm_num)
      ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
      ⟨2, 7, by norm_num, by norm_num, by norm_num⟩ ?_
    intro i hi1 hi2
    interval_cases i
    · exact not_isSemiprime_of_prime (by norm_num)
    · exact not_isSemiprime_of_triple_mul (a := 2) (b := 2) (c := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact not_isSemiprime_of_prime (by norm_num)
  by_cases hn6 : n = 6
  · subst hn6
    refine exists_gap_of_consecutive 15 6 (by norm_num)
      ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
      ⟨3, 7, by norm_num, by norm_num, by norm_num⟩ ?_
    intro i hi1 hi2
    interval_cases i
    · exact not_isSemiprime_of_prime_cube_dvd (p := 2) (by norm_num) (by norm_num)
    · exact not_isSemiprime_of_prime (by norm_num)
    · exact not_isSemiprime_of_triple_mul (a := 2) (b := 3) (c := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact not_isSemiprime_of_prime (by norm_num)
    · exact not_isSemiprime_of_triple_mul (a := 2) (b := 2) (c := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- General case: split by parity and invoke the CRT prime-cube construction
  rcases Nat.even_or_odd n with he | ho
  · have hn8 : 8 ≤ n := by
      obtain ⟨k, hk⟩ := he
      omega
    obtain ⟨s, hsgt, hs⟩ := Nat.exists_infinite_primes (max 3 (n + 1))
    have hs_odd : Odd s := hs.odd_of_ne_two (by omega)
    have hsn : ¬ s ∣ n := Nat.not_dvd_of_pos_of_lt hn (by omega)
    obtain ⟨M, r, hMpos, hMpar, hrM, hsrM, hinter⟩ :=
      exists_crt_interior n s hn hs hsn (fun _ => hs_odd) n hn le_rfl
    obtain ⟨h2M, hrodd⟩ := hMpar he
    obtain ⟨t, htp, hsp⟩ := h2 n hn8 he s hs hs_odd hsn M r hMpos h2M hrodd hrM hsrM
    refine exists_gap_of_consecutive (s * (M * t + r)) n hn ⟨s, M * t + r, hs, htp, rfl⟩ hsp ?_
    intro i hi1 hi2
    refine hinter (M * t + r) ?_ i hi1 hi2
    change (M * t + r) % M = r % M
    simp
  · have hn5 : 5 ≤ n := by
      obtain ⟨k, hk⟩ := ho
      omega
    have h2n : ¬ 2 ∣ n := by
      intro hd
      obtain ⟨k, hk⟩ := ho
      omega
    obtain ⟨M, r, hMpos, _, hrM, hsrM, hinter⟩ :=
      exists_crt_interior n 2 hn Nat.prime_two h2n (fun he => (Nat.not_even_iff_odd.mpr ho he).elim) n hn le_rfl
    obtain ⟨t, htp, hsp⟩ := h1 n hn5 ho M r hMpos hrM hsrM
    refine exists_gap_of_consecutive (2 * (M * t + r)) n hn ⟨2, M * t + r, Nat.prime_two, htp, rfl⟩ hsp ?_
    intro i hi1 hi2
    refine hinter (M * t + r) ?_ i hi1 hi2
    change (M * t + r) % M = r % M
    simp

end OMA.R_oeis_a123375_R2
