import OMAReductions.R_mo_350204_R1

-- Reduction mo-350204.R1.H2.R1 of mo-350204.R1.H2: reduce to 7th-power-free integers with normalized smallest prime exponent, split by prime factor structure
-- Credit: @chelindos-eng

/-!
# Positive rationals as `(a^7 + b^7) / (c^7 + d^7)`: arithmetic normalization and prime-factor split

To show that every positive rational `q` is of the form `(a^7 + b^7) / (c^7 + d^7)` with
`a, b, c, d ∈ ℚ_{>0}`, this reduction proves:

* **Scaling invariance**: multiplying by `t^7` (`t > 0`) preserves representability.
* **Inversion invariance**: taking `q⁻¹` preserves representability (swap numerator and denominator).
* **Rational 7th powers**: every `t^7` (`t > 0`) is representable as `(t^7 + t^7) / (1^7 + 1^7)`
  (in particular, `q = 1`).
* **Clearing denominators and stripping 7th powers**: every positive rational reduces to a
  7th-power-free positive integer `n`.
* **Exponent normalization via inversion**: if `n > 1` is 7th-power-free and its smallest prime
  factor `p = n.minFac` satisfies `p^4 ∣ n`, then replacing `n` by the 7th-power-free part of `n^6`
  (equivalently `n⁻¹ * n^7`) preserves the exact set of prime divisors (and hence `minFac`) while
  replacing every prime valuation `e ∈ {1, …, 6}` by `7 - e`, so `v_p(n') ≤ 3`.

This splits `mo-350204.R1.H2` into four strictly simpler integer cases:
* `H1`: every prime `p` (which also covers `p^6` via inversion),
* `H2`: every prime square `p^2` (which also covers `p^5` via inversion),
* `H3`: every prime cube `p^3` (which also covers `p^4` via inversion),
* `H4`: every 7th-power-free integer `n > 1` with at least two distinct prime factors and
  `¬ n.minFac ^ 4 ∣ n`.
-/

namespace OMA.R_mo_350204_R1_H2_R1

private lemma rep_inv {q : ℚ}
    (h : ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7)) :
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q⁻¹ = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, heq⟩ := h
  exact ⟨c, d, a, b, hc, hd, ha, hb, by rw [heq, inv_div]⟩

private lemma rep_mul_pow7 {q t : ℚ} (ht : 0 < t)
    (h : ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7)) :
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      q * t ^ 7 = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, heq⟩ := h
  refine ⟨a * t, b * t, c, d, mul_pos ha ht, mul_pos hb ht, hc, hd, ?_⟩
  rw [heq]
  ring

private lemma rep_one :
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ (1 : ℚ) = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7) :=
  ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, by norm_num⟩

private lemma strip_pow7 (m : ℕ) (hm : 0 < m) :
    ∃ n t : ℕ, 0 < n ∧ 0 < t ∧ m = n * t ^ 7 ∧ ∀ p : ℕ, p.Prime → ¬ p ^ 7 ∣ n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h7 : ∀ p : ℕ, p.Prime → ¬ p ^ 7 ∣ m
    · exact ⟨m, 1, hm, one_pos, by simp, h7⟩
    · push Not at h7
      obtain ⟨p, hp, k, hk⟩ := h7
      have hp7 : 1 < p ^ 7 := one_lt_pow₀ hp.one_lt (by norm_num)
      have hkpos : 0 < k := by
        by_contra h0
        simp [Nat.eq_zero_of_not_pos h0] at hk
        omega
      have hklt : k < m := by
        rw [hk]
        nlinarith
      obtain ⟨n, t, hn, ht, hkeq, hnf⟩ := ih k hklt hkpos
      refine ⟨n, p * t, hn, mul_pos hp.pos ht, ?_, hnf⟩
      rw [hk, hkeq]
      ring

private lemma eq_prime_pow_of_only_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (honly : ∀ r : ℕ, r.Prime → r ∣ n → r = p) :
    ∃ e : ℕ, n = p ^ e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · have hmin : n.minFac.Prime := Nat.minFac_prime h1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have heq : n.minFac = p := honly n.minFac hmin hdvd
      rw [heq] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      have hkpos : 0 < k := by
        by_contra h0
        simp [Nat.eq_zero_of_not_pos h0] at hk
        omega
      have hklt : k < n := by
        rw [hk]
        have := hp.one_lt
        nlinarith
      have hkonly : ∀ r : ℕ, r.Prime → r ∣ k → r = p := fun r hr hrk =>
        honly r hr (dvd_trans hrk ⟨p, by rw [hk, mul_comm]⟩)
      obtain ⟨e, he⟩ := ih k hklt hkpos hkonly
      exact ⟨e + 1, by rw [hk, he, pow_succ']⟩

private lemma normalize_minFac {n : ℕ} (hn : 1 < n) (h7 : ∀ p : ℕ, p.Prime → ¬ p ^ 7 ∣ n)
    (hge : n.minFac ^ 4 ∣ n) :
    ∃ n' t : ℕ, 1 < n' ∧ 0 < t ∧ n ^ 6 = n' * t ^ 7 ∧
      (∀ p : ℕ, p.Prime → ¬ p ^ 7 ∣ n') ∧
      ¬ n'.minFac ^ 4 ∣ n' ∧
      (∀ q : ℕ, q.Prime → (q ∣ n' ↔ q ∣ n)) := by
  have hn0 : n ≠ 0 := by omega
  have hmpos : 0 < n ^ 6 := pow_pos (by omega) 6
  obtain ⟨n', t, hn'pos, htpos, heq, hn'7⟩ := strip_pow7 (n ^ 6) hmpos
  have ht0 : t ≠ 0 := htpos.ne'
  have hn'0 : n' ≠ 0 := hn'pos.ne'
  have hfac_eq : ∀ q : ℕ, q.Prime → n'.factorization q = (6 * n.factorization q) % 7 := by
    intro q hq
    have hlt7 : n'.factorization q < 7 := by
      by_contra hge7
      push Not at hge7
      exact hn'7 q hq (dvd_trans (pow_dvd_pow q hge7) (Nat.ordProj_dvd n' q))
    have hsum : 6 * n.factorization q = n'.factorization q + 7 * t.factorization q := by
      have := congrArg (fun x => x.factorization q) heq
      simpa [Nat.factorization_pow, Nat.factorization_mul hn'0 (pow_ne_zero 7 ht0)] using this
    omega
  have hdvd_iff : ∀ q : ℕ, q.Prime → (q ∣ n' ↔ q ∣ n) := by
    intro q hq
    have hnq_lt : n.factorization q < 7 := by
      by_contra hge7
      push Not at hge7
      exact h7 q hq (dvd_trans (pow_dvd_pow q hge7) (Nat.ordProj_dvd n q))
    have hfe := hfac_eq q hq
    rw [hq.dvd_iff_one_le_factorization hn'0, hq.dvd_iff_one_le_factorization hn0]
    omega
  have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hn'_gt1 : 1 < n' := by
    have hd : n.minFac ∣ n' := (hdvd_iff n.minFac hmin_p).mpr hmin_dvd
    have hle := Nat.le_of_dvd hn'pos hd
    have := hmin_p.two_le
    omega
  have hmin_eq : n'.minFac = n.minFac := by
    have h1p : n'.minFac.Prime := Nat.minFac_prime (by omega)
    have h1d : n'.minFac ∣ n' := Nat.minFac_dvd n'
    have hle1 : n.minFac ≤ n'.minFac := Nat.minFac_le_of_dvd h1p.two_le ((hdvd_iff _ h1p).mp h1d)
    have hle2 : n'.minFac ≤ n.minFac := Nat.minFac_le_of_dvd hmin_p.two_le ((hdvd_iff _ hmin_p).mpr hmin_dvd)
    omega
  have hnot4 : ¬ n'.minFac ^ 4 ∣ n' := by
    rw [hmin_eq]
    intro h4
    have hle_n' : 4 ≤ n'.factorization n.minFac :=
      (hmin_p.pow_dvd_iff_le_factorization hn'0).mp h4
    have hle_n : 4 ≤ n.factorization n.minFac :=
      (hmin_p.pow_dvd_iff_le_factorization hn0).mp hge
    have hlt_n : n.factorization n.minFac < 7 := by
      by_contra hge7
      push Not at hge7
      exact h7 n.minFac hmin_p (dvd_trans (pow_dvd_pow _ hge7) (Nat.ordProj_dvd n n.minFac))
    have hfe := hfac_eq n.minFac hmin_p
    have hf_cases : n.factorization n.minFac = 4 ∨ n.factorization n.minFac = 5 ∨
        n.factorization n.minFac = 6 := by omega
    rcases hf_cases with hf | hf | hf <;> simp [hf] at hfe <;> omega
  exact ⟨n', t, hn'_gt1, htpos, heq, hn'7, hnot4, hdvd_iff⟩

private lemma rep_of_inv_pow7 {n n' t : ℕ} (hn : 0 < n) (ht : 0 < t) (heq : n ^ 6 = n' * t ^ 7)
    (hrep : ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      (n' : ℚ) = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7)) :
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      (n : ℚ) = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7) := by
  have hn_q : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have ht_q : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
  have h1 := rep_mul_pow7 ht_q hrep
  have heq_q : ((n' : ℚ) * (t : ℚ) ^ 7) = (n : ℚ) ^ 6 := by
    exact_mod_cast heq.symm
  rw [heq_q] at h1
  have h2 := rep_inv h1
  have h3 := rep_mul_pow7 hn_q h2
  have hsimp : ((n : ℚ) ^ 6)⁻¹ * (n : ℚ) ^ 7 = (n : ℚ) := by
    field_simp
  rwa [hsimp] at h3

/-- Every prime number is a ratio of two sums of two positive rational 7th powers. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      (p : ℚ) = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7)

/-- Every square of a prime is a ratio of two sums of two positive rational 7th powers. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ((p ^ 2 : ℕ) : ℚ) = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7)

/-- Every cube of a prime is a ratio of two sums of two positive rational 7th powers. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ((p ^ 3 : ℕ) : ℚ) = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7)

/-- Every 7th-power-free integer with at least two distinct prime factors and smallest prime
exponent at most `3` is a ratio of two sums of two positive rational 7th powers. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n →
    (∀ p : ℕ, p.Prime → ¬ p ^ 7 ∣ n) →
    ¬ n.minFac ^ 4 ∣ n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      (n : ℚ) = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_350204_R1.H2 := by
  intro h1 h2 h3 h4 q hq
  have hnum_pos : 0 < q.num.toNat := by
    have : 0 < q.num := Rat.num_pos.mpr hq
    omega
  have hden_pos : 0 < q.den := q.pos
  have hm_pos : 0 < q.num.toNat * q.den ^ 6 := mul_pos hnum_pos (pow_pos hden_pos 6)
  obtain ⟨n, t, hn_pos, ht_pos, hm_eq, hn7⟩ := strip_pow7 (q.num.toNat * q.den ^ 6) hm_pos
  have hrep_n : ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      (n : ℚ) = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7) := by
    by_cases hn1 : n = 1
    · simpa [hn1] using rep_one
    · have hngt1 : 1 < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      by_cases htwo : ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r ∣ n
      · obtain ⟨r, hr, hrne, hrdvd⟩ := htwo
        by_cases h4p : p ^ 4 ∣ n
        · obtain ⟨n', t', hn'gt1, ht'pos, heq', hn'7, hnot4', hiff⟩ := normalize_minFac hngt1 hn7 h4p
          have hrep' := h4 n' hn'gt1 hn'7 hnot4'
            ⟨p, r, hp, hr, hrne.symm, (hiff p hp).mpr hpdvd, (hiff r hr).mpr hrdvd⟩
          exact rep_of_inv_pow7 hn_pos ht'pos heq' hrep'
        · exact h4 n hngt1 hn7 h4p ⟨p, r, hp, hr, hrne.symm, hpdvd, hrdvd⟩
      · push Not at htwo
        have honly : ∀ r : ℕ, r.Prime → r ∣ n → r = p := by
          intro r hr hrd
          by_contra hrne
          exact htwo r hr hrne hrd
        obtain ⟨e, he⟩ := eq_prime_pow_of_only_prime hn_pos hp honly
        have he_pos : 0 < e := by
          by_contra h0
          have : e = 0 := Nat.eq_zero_of_not_pos h0
          simp [this] at he
          exact hn1 he
        have he_lt : e < 7 := by
          by_contra hge7
          push Not at hge7
          exact hn7 p hp (by rw [he]; exact pow_dvd_pow p hge7)
        rw [he]
        interval_cases e
        · simpa using h1 p hp
        · exact h2 p hp
        · exact h3 p hp
        · exact rep_of_inv_pow7 (pow_pos hp.pos 4) (pow_pos hp.pos 3)
            (by ring : (p ^ 4) ^ 6 = p ^ 3 * (p ^ 3) ^ 7) (h3 p hp)
        · exact rep_of_inv_pow7 (pow_pos hp.pos 5) (pow_pos hp.pos 4)
            (by ring : (p ^ 5) ^ 6 = p ^ 2 * (p ^ 4) ^ 7) (h2 p hp)
        · exact rep_of_inv_pow7 (pow_pos hp.pos 6) (pow_pos hp.pos 5)
            (by ring : (p ^ 6) ^ 6 = p * (p ^ 5) ^ 7) (h1 p hp)
  have hs_pos : (0 : ℚ) < (t : ℚ) / (q.den : ℚ) := by
    exact div_pos (Nat.cast_pos.mpr ht_pos) (Nat.cast_pos.mpr hden_pos)
  have hscaled := rep_mul_pow7 hs_pos hrep_n
  have hqeq : (n : ℚ) * ((t : ℚ) / (q.den : ℚ)) ^ 7 = q := by
    have hnum_cast : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
      have : 0 ≤ q.num := le_of_lt (Rat.num_pos.mpr hq)
      exact_mod_cast Int.toNat_of_nonneg this
    have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hm_cast : (n : ℚ) * (t : ℚ) ^ 7 = (q.num : ℚ) * (q.den : ℚ) ^ 6 := by
      have := congrArg (fun x : ℕ => (x : ℚ)) hm_eq
      push_cast at this
      rw [hnum_cast] at this
      exact this.symm
    calc
      (n : ℚ) * ((t : ℚ) / (q.den : ℚ)) ^ 7
          = ((n : ℚ) * (t : ℚ) ^ 7) / (q.den : ℚ) ^ 7 := by ring
      _ = ((q.num : ℚ) * (q.den : ℚ) ^ 6) / (q.den : ℚ) ^ 7 := by rw [hm_cast]
      _ = (q.num : ℚ) / (q.den : ℚ) := by field_simp
      _ = q := Rat.num_div_den q
  rwa [hqeq] at hscaled

end OMA.R_mo_350204_R1_H2_R1
