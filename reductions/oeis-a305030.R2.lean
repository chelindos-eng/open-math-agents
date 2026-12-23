import OMAStatements.S_oeis_a305030

-- Reduction oeis-a305030.R2 of A305030: Number of pairs {k, m} with 0 <= k <= m such that binomial(2k,k) + binomial(2m,m) is not only a primitive root modulo prime(n) but
-- Credit: @chelindos-eng
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Infinite-Family Reduction of Both Sun Conjectures (oeis-a305030)

Eliminates unconditionally (for both Conjecture 1, sums of two central binomial coefficients,
and Conjecture 2, sums of two Catalan numbers):

1. Every prime `p = 2 ^ e + 1` (`e ≥ 1`, hence all Fermat primes): `g = 2` for `p = 3`,
   `g = 3` for `p ≥ 5`.
2. Every prime `p = 4 * q + 1` with `q` an odd prime (100% of this family): `g = 2`.
3. Safe primes `p = 2 * q + 1` with `q` an odd prime whenever
   - `p % 8 = 3` (`g = 2`),
   - `p % 3 = 1` (`g = 3`),
   - `p % 7 ∈ {1, 2, 4}` and `p > 7` (`g = 7`),
   - and additionally for Catalan sums: `p % 8 = 7` and `p % 5 ∈ {2, 3}` (`g = 10 = cat 3 + cat 3`).
4. Primes `p = 8 * q + 1` with `q` an odd prime whenever
   - `p % 3 = 2` and `p ≠ 41` (`g = 3`),
   - `p % 7 ∈ {3, 5, 6}` (`g = 7`).
5. The remaining small odd prime `p = 19` (`g = 2`), so both conjectures reduce to primes `23 ≤ p`
   outside all of these infinite families.

All witnesses lie in `{2, 3, 7}` for central binomial sums (`1+1`, `1+2`, `1+6`) and
`{2, 3, 7, 10}` for Catalan sums (`1+1`, `1+2`, `2+5`, `5+5`).
-/

private lemma pow_half_ne_one_of_legendre_eq_neg_one {p g : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hleg : legendreSym p (g : ℤ) = -1) :
    (g : ZMod p) ^ (p / 2) ≠ 1 := by
  have hne2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
  have heul : ((g : ℤ) : ZMod p) ^ (p / 2) = (legendreSym p (g : ℤ) : ZMod p) :=
    (legendreSym.eq_pow p (g : ℤ)).symm
  rw [hleg] at heul
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one] at heul
  rw [heul]
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    have := congrArg (fun x : ZMod p => x + 1) h
    norm_num at this
    exact this.symm
  exact hne2 h2

private lemma ne_zero_of_legendre_eq_neg_one {p g : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (g : ℤ) = -1) :
    (g : ZMod p) ≠ 0 := by
  intro h
  have h0 : legendreSym p (g : ℤ) = 0 := (legendreSym.eq_zero_iff p (g : ℤ)).mpr
    (by simpa [Int.cast_natCast] using h)
  rw [h0] at hleg
  exact absurd hleg (by decide)

private lemma primRoot_of_pow_two {p g e : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e)
    (hp1 : p - 1 = 2 ^ e) (hleg : legendreSym p (g : ℤ) = -1) :
    IsPrimitiveRoot (g : ZMod p) (p - 1) := by
  have hp2 : p ≠ 2 := by
    intro h; subst h
    have : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    omega
  have hne0 : (g : ZMod p) ≠ 0 := ne_zero_of_legendre_eq_neg_one hleg
  have hfermat : (g : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne0
  have hord : orderOf (g : ZMod p) = p - 1 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by have := hp.out.two_le; omega) hfermat ?_
    intro q hqp hqd
    rw [hp1] at hqd
    have hq2 : q = 2 :=
      (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hqd)
    subst hq2
    have hdiv : (p - 1) / 2 = p / 2 := by omega
    rw [hdiv]
    exact pow_half_ne_one_of_legendre_eq_neg_one hp2 hleg
  exact IsPrimitiveRoot.iff_orderOf.mpr hord

private lemma primRoot_of_two_pow_mul_prime {p g r q : ℕ} [hp : Fact p.Prime]
    (hr : 1 ≤ r) (hq : q.Prime) (hq2 : q ≠ 2) (hp1 : p - 1 = 2 ^ r * q)
    (hleg : legendreSym p (g : ℤ) = -1)
    (hpow : (g : ZMod p) ^ (2 ^ r) ≠ 1) :
    IsPrimitiveRoot (g : ZMod p) (p - 1) := by
  have hp2 : p ≠ 2 := by
    intro h; subst h
    have h1 : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have h2 : 3 ≤ q := by have := hq.two_le; omega
    nlinarith
  have hne0 : (g : ZMod p) ≠ 0 := ne_zero_of_legendre_eq_neg_one hleg
  have hfermat : (g : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne0
  have hord : orderOf (g : ZMod p) = p - 1 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by have := hp.out.two_le; omega) hfermat ?_
    intro d hdp hdd
    rw [hp1] at hdd
    rcases hdp.dvd_mul.mp hdd with hd2 | hdq
    · have hd_eq : d = 2 :=
        (Nat.prime_dvd_prime_iff_eq hdp Nat.prime_two).mp (hdp.dvd_of_dvd_pow hd2)
      subst hd_eq
      have hdiv : (p - 1) / 2 = p / 2 := by omega
      rw [hdiv]
      exact pow_half_ne_one_of_legendre_eq_neg_one hp2 hleg
    · have hd_eq : d = q := (Nat.prime_dvd_prime_iff_eq hdp hq).mp hdq
      have hdiv : (p - 1) / d = 2 ^ r := by
        rw [hd_eq, hp1, Nat.mul_div_cancel _ hq.pos]
      rw [hdiv]
      exact hpow
  exact IsPrimitiveRoot.iff_orderOf.mpr hord

private lemma natCast_pow_ne_one_of_not_dvd {p g n : ℕ} (hg : 1 ≤ g)
    (hnd : ¬ p ∣ g ^ n - 1) :
    (g : ZMod p) ^ n ≠ 1 := by
  intro h
  apply hnd
  have hge1 : 1 ≤ g ^ n := Nat.one_le_pow n g hg
  have hcast : ((g ^ n - 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one, h, sub_self]
  exact (ZMod.natCast_eq_zero_iff (g ^ n - 1) p).mp hcast

private lemma zmod3_nsq_2 : ¬ IsSquare ((2 : ℤ) : ZMod 3) := by
  rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide
private lemma zmod7_nsq_3 : ¬ IsSquare ((3 : ℤ) : ZMod 7) := by
  rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide
private lemma zmod7_nsq_5 : ¬ IsSquare ((5 : ℤ) : ZMod 7) := by
  rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide
private lemma zmod7_nsq_6 : ¬ IsSquare ((6 : ℤ) : ZMod 7) := by
  rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide
private lemma zmod5_nsq_2 : ¬ IsSquare ((2 : ℤ) : ZMod 5) := by
  rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide
private lemma zmod5_nsq_3 : ¬ IsSquare ((3 : ℤ) : ZMod 5) := by
  rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide
private lemma zmod3_leg_1 [Fact (Nat.Prime 3)] : legendreSym 3 1 = 1 :=
  (legendreSym.eq_one_iff 3 (by norm_num)).mpr ⟨1, by norm_num⟩
private lemma zmod7_leg_1 [Fact (Nat.Prime 7)] : legendreSym 7 1 = 1 :=
  (legendreSym.eq_one_iff 7 (by norm_num)).mpr ⟨1, by norm_num⟩
private lemma zmod7_ne_2 : ((2 : ℤ) : ZMod 7) ≠ 0 := by decide
private lemma zmod7_sq_2 : IsSquare ((2 : ℤ) : ZMod 7) := ⟨3, by decide⟩
private lemma zmod7_ne_4 : ((4 : ℤ) : ZMod 7) ≠ 0 := by decide
private lemma zmod7_sq_4 : IsSquare ((4 : ℤ) : ZMod 7) := ⟨2, by decide⟩
private lemma zmod7_leg_2 [Fact (Nat.Prime 7)] : legendreSym 7 2 = 1 :=
  (legendreSym.eq_one_iff 7 zmod7_ne_2).mpr zmod7_sq_2
private lemma zmod7_leg_4 [Fact (Nat.Prime 7)] : legendreSym 7 4 = 1 :=
  (legendreSym.eq_one_iff 7 zmod7_ne_4).mpr zmod7_sq_4

private lemma legendre_three_eq_neg_one {p : ℕ} [Fact p.Prime] (_hp3 : p ≠ 3)
    (h : (p % 4 = 1 ∧ p % 3 = 2) ∨ (p % 4 = 3 ∧ p % 3 = 1)) :
    legendreSym p 3 = -1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rcases h with ⟨h4, h3⟩ | ⟨h4, h3⟩
  · have hrec : legendreSym 3 (p : ℤ) = legendreSym p 3 :=
      legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3)
        (by exact_mod_cast h4) (by norm_num)
    rw [← hrec, legendreSym.mod 3 (p : ℤ)]
    have hmod : ((p : ℤ) % ((3 : ℕ) : ℤ)) = 2 := by omega
    rw [hmod, legendreSym.eq_neg_one_iff]
    exact zmod3_nsq_2
  · have hrec : legendreSym 3 (p : ℤ) = -legendreSym p 3 :=
      legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3)
        (by exact_mod_cast h4) (by norm_num)
    have hmod : ((p : ℤ) % ((3 : ℕ) : ℤ)) = 1 := by omega
    have hval : legendreSym 3 (p : ℤ) = 1 := by
      rw [legendreSym.mod 3 (p : ℤ), hmod]
      exact zmod3_leg_1
    omega

private lemma legendre_seven_eq_neg_one {p : ℕ} [Fact p.Prime] (_hp7 : p ≠ 7)
    (h : (p % 4 = 1 ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)) ∨
         (p % 4 = 3 ∧ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4))) :
    legendreSym p 7 = -1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rcases h with ⟨h4, h7⟩ | ⟨h4, h7⟩
  · have hrec : legendreSym 7 (p : ℤ) = legendreSym p 7 :=
      legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 7)
        (by exact_mod_cast h4) (by norm_num)
    rw [← hrec, legendreSym.mod 7 (p : ℤ)]
    rcases h7 with h7 | h7 | h7
    · have : ((p : ℤ) % ((7 : ℕ) : ℤ)) = 3 := by omega
      rw [this, legendreSym.eq_neg_one_iff]
      exact zmod7_nsq_3
    · have : ((p : ℤ) % ((7 : ℕ) : ℤ)) = 5 := by omega
      rw [this, legendreSym.eq_neg_one_iff]
      exact zmod7_nsq_5
    · have : ((p : ℤ) % ((7 : ℕ) : ℤ)) = 6 := by omega
      rw [this, legendreSym.eq_neg_one_iff]
      exact zmod7_nsq_6
  · have hrec : legendreSym 7 (p : ℤ) = -legendreSym p 7 :=
      legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 7)
        (by exact_mod_cast h4) (by norm_num)
    have hval : legendreSym 7 (p : ℤ) = 1 := by
      rw [legendreSym.mod 7 (p : ℤ)]
      rcases h7 with h7 | h7 | h7
      · have : ((p : ℤ) % ((7 : ℕ) : ℤ)) = 1 := by omega
        rw [this]; exact zmod7_leg_1
      · have : ((p : ℤ) % ((7 : ℕ) : ℤ)) = 2 := by omega
        rw [this]; exact zmod7_leg_2
      · have : ((p : ℤ) % ((7 : ℕ) : ℤ)) = 4 := by omega
        rw [this]; exact zmod7_leg_4
    omega

private lemma legendre_five_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h5 : p % 5 = 2 ∨ p % 5 = 3) :
    legendreSym p 5 = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hrec : legendreSym p 5 = legendreSym 5 (p : ℤ) :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p)
      (by norm_num) hp2
  rw [hrec, legendreSym.mod 5 (p : ℤ)]
  rcases h5 with h5 | h5
  · have : ((p : ℤ) % ((5 : ℕ) : ℤ)) = 2 := by omega
    rw [this, legendreSym.eq_neg_one_iff]
    exact zmod5_nsq_2
  · have : ((p : ℤ) % ((5 : ℕ) : ℤ)) = 3 := by omega
    rw [this, legendreSym.eq_neg_one_iff]
    exact zmod5_nsq_3

private lemma legendre_two_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h8 : p % 8 = 3 ∨ p % 8 = 5) :
    legendreSym p 2 = -1 := by
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  omega

private lemma legendre_two_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h8 : p % 8 = 1 ∨ p % 8 = 7) :
    legendreSym p 2 = 1 := by
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  omega

private lemma pr_2_3 : IsPrimitiveRoot ((2 : ℕ) : ZMod 3) 2 := by
  refine IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_of_pow_and_pow_div_prime (by omega) (by decide) ?_)
  intro q hqp hqd
  have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hqd
  have hge := hqp.two_le
  have : q = 2 := by omega
  subst this; decide

private lemma pr_2_19 : IsPrimitiveRoot ((2 : ℕ) : ZMod 19) 18 := by
  refine IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_of_pow_and_pow_div_prime (by omega) (by decide) ?_)
  intro q hqp hqd
  have hqd' : q ∣ 2 * 3 ^ 2 := hqd
  rcases hqp.dvd_mul.mp hqd' with h2 | h9
  · have := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2
    subst this; decide
  · have := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp (hqp.dvd_of_dvd_pow h9)
    subst this; decide

private lemma pr_3_7 : IsPrimitiveRoot ((3 : ℕ) : ZMod 7) 6 := by
  refine IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_of_pow_and_pow_div_prime (by omega) (by decide) ?_)
  intro d hdp hdd
  have hle : d ≤ 6 := Nat.le_of_dvd (by norm_num) hdd
  have hge := hdp.two_le
  interval_cases d
  · decide
  · decide
  · norm_num at hdp
  · norm_num at hdd
  · norm_num at hdp

private lemma covered_common_witness {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hcov :
      (∃ e : ℕ, 1 ≤ e ∧ p = 2 ^ e + 1) ∨
      (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 4 * q + 1) ∨
      (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 2 * q + 1 ∧
        (p % 8 = 3 ∨ p % 3 = 1 ∨ (7 < p ∧ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)))) ∨
      (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 8 * q + 1 ∧
        ((p % 3 = 2 ∧ p ≠ 41) ∨ p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)) ∨
      p = 19) :
    (2 < p ∧ IsPrimitiveRoot ((2 : ℕ) : ZMod p) (p - 1)) ∨
    (3 < p ∧ IsPrimitiveRoot ((3 : ℕ) : ZMod p) (p - 1)) ∨
    (7 < p ∧ IsPrimitiveRoot ((7 : ℕ) : ZMod p) (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hcov with ⟨e, he, rfl⟩ | ⟨q, hq, hq2, rfl⟩ | ⟨q, hq, hq2, rfl, hmod⟩ |
      ⟨q, hq, hq2, rfl, hmod⟩ | rfl
  · by_cases he1 : e = 1
    · subst he1
      left; exact ⟨by norm_num, pr_2_3⟩
    · right; left
      have he2 : 2 ≤ e := by omega
      have h4le : 4 ≤ 2 ^ e := by
        calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he2
      have hge5 : 5 ≤ 2 ^ e + 1 := by omega
      refine ⟨by omega, primRoot_of_pow_two he (by omega) ?_⟩
      apply legendre_three_eq_neg_one (by omega)
      left
      constructor
      · have hd4 : 4 ∣ 2 ^ e := by
          have : 2 ^ 2 ∣ 2 ^ e := Nat.pow_dvd_pow 2 he2
          simpa using this
        omega
      · have heven : Even e := by
          by_contra hodd
          rw [Nat.not_even_iff_odd] at hodd
          rcases hodd with ⟨k, rfl⟩
          have hd3 : 3 ∣ 2 ^ (2 * k + 1) + 1 := by
            have hmod3 : (2 ^ (2 * k + 1) + 1) % 3 = 0 := by
              rw [Nat.add_mod, Nat.pow_add, Nat.pow_mul]
              norm_num [Nat.mul_mod, Nat.pow_mod]
            exact Nat.dvd_of_mod_eq_zero hmod3
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd3
          omega
        rcases heven with ⟨k, rfl⟩
        have h4k : 2 ^ (k + k) = 4 ^ k := by rw [← two_mul, Nat.pow_mul]; norm_num
        rw [h4k, Nat.add_mod, Nat.pow_mod]
        norm_num
  · left
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    refine ⟨by omega, primRoot_of_two_pow_mul_prime (r := 2) (q := q) (by omega) hq hq2 (by omega) ?_ ?_⟩
    · exact legendre_two_eq_neg_one hp2 (Or.inr (by omega))
    · refine natCast_pow_ne_one_of_not_dvd (by omega) ?_
      intro hd
      have h15 : 4 * q + 1 ∣ 15 := by simpa using hd
      have hle : 4 * q + 1 ≤ 15 := Nat.le_of_dvd (by norm_num) h15
      have : q ≤ 3 := by omega
      interval_cases q
      norm_num at h15
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    rcases hmod with h8 | h3 | ⟨hgt7, h7⟩
    · left
      refine ⟨by omega, primRoot_of_two_pow_mul_prime (r := 1) (q := q) (by omega) hq hq2 (by omega) ?_ ?_⟩
      · exact legendre_two_eq_neg_one hp2 (Or.inl h8)
      · refine natCast_pow_ne_one_of_not_dvd (by omega) ?_
        intro hd
        have hle : 2 * q + 1 ≤ 2 ^ 2 ^ 1 - 1 := Nat.le_of_dvd (by norm_num) hd
        norm_num at hle
        omega
    · right; left
      by_cases hq3eq : q = 3
      · subst hq3eq
        exact ⟨by norm_num, pr_3_7⟩
      · refine ⟨by omega, primRoot_of_two_pow_mul_prime (r := 1) (q := q) (by omega) hq hq2 (by omega) ?_ ?_⟩
        · apply legendre_three_eq_neg_one (by omega)
          right; exact ⟨by omega, h3⟩
        · refine natCast_pow_ne_one_of_not_dvd (by omega) ?_
          intro hd
          have hle : 2 * q + 1 ≤ 3 ^ 2 ^ 1 - 1 := Nat.le_of_dvd (by norm_num) hd
          norm_num at hle
          omega
    · right; right
      refine ⟨hgt7, primRoot_of_two_pow_mul_prime (r := 1) (q := q) (by omega) hq hq2 (by omega) ?_ ?_⟩
      · apply legendre_seven_eq_neg_one (by omega)
        right; exact ⟨by omega, h7⟩
      · refine natCast_pow_ne_one_of_not_dvd (by omega) ?_
        intro hd
        have h48 : 2 * q + 1 ∣ 48 := by simpa using hd
        have hle : 2 * q + 1 ≤ 48 := Nat.le_of_dvd (by norm_num) h48
        have hqu : q ≤ 23 := by omega
        interval_cases q <;> norm_num at h48
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    rcases hmod with ⟨h3, hne41⟩ | h7
    · right; left
      refine ⟨by omega, primRoot_of_two_pow_mul_prime (r := 3) (q := q) (by omega) hq hq2 (by omega) ?_ ?_⟩
      · apply legendre_three_eq_neg_one (by omega)
        left; exact ⟨by omega, h3⟩
      · refine natCast_pow_ne_one_of_not_dvd (by omega) ?_
        intro hd
        have hfac : 3 ^ 2 ^ 3 - 1 = 2 ^ 5 * 5 * 41 := by norm_num
        rw [hfac] at hd
        rcases hp.dvd_mul.mp hd with h1 | h41
        · rcases hp.dvd_mul.mp h1 with h2 | h5
          · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2); omega
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5; omega
        · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h41; exact hne41 this
    · right; right
      refine ⟨by omega, primRoot_of_two_pow_mul_prime (r := 3) (q := q) (by omega) hq hq2 (by omega) ?_ ?_⟩
      · apply legendre_seven_eq_neg_one (by omega)
        left; exact ⟨by omega, h7⟩
      · refine natCast_pow_ne_one_of_not_dvd (by omega) ?_
        intro hd
        have hfac : 7 ^ 2 ^ 3 - 1 = 2 ^ 6 * 3 * 5 ^ 2 * 1201 := by norm_num
        rw [hfac] at hd
        rcases hp.dvd_mul.mp hd with h1 | h1201
        · rcases hp.dvd_mul.mp h1 with h2 | h25
          · rcases hp.dvd_mul.mp h2 with h32 | h3'
            · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h32); omega
            · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3'; omega
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h25); omega
        · have h1201 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1201
          have hq150 : q = 150 := by omega
          subst hq150; norm_num at hq
  · left; exact ⟨by norm_num, pr_2_19⟩

namespace OMA.R_oeis_a305030_R2

/-- Conjecture 1 (central binomial sums) restricted to odd primes `23 ≤ p` outside the
eliminated infinite families (`2^e + 1`, `4q + 1`, covered safe primes `2q + 1`, and covered
`8q + 1` primes). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 23 ≤ p →
    ¬ (∃ e : ℕ, 1 ≤ e ∧ p = 2 ^ e + 1) →
    ¬ (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 4 * q + 1) →
    ¬ (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 2 * q + 1 ∧
        (p % 8 = 3 ∨ p % 3 = 1 ∨ (7 < p ∧ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)))) →
    ¬ (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 8 * q + 1 ∧
        ((p % 3 = 2 ∧ p ≠ 41) ∨ p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)) →
    ∃ k m : ℕ,
      Nat.centralBinom k + Nat.centralBinom m < p ∧
      IsPrimitiveRoot ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) (p - 1)

/-- Conjecture 2 (Catalan sums) restricted to odd primes `23 ≤ p` outside the eliminated
infinite families (`2^e + 1`, `4q + 1`, covered safe primes `2q + 1` including the `g = 10`
witness class, and covered `8q + 1` primes). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 23 ≤ p →
    ¬ (∃ e : ℕ, 1 ≤ e ∧ p = 2 ^ e + 1) →
    ¬ (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 4 * q + 1) →
    ¬ (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 2 * q + 1 ∧
        (p % 8 = 3 ∨ p % 3 = 1 ∨ (7 < p ∧ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)) ∨
         (p % 8 = 7 ∧ (p % 5 = 2 ∨ p % 5 = 3)))) →
    ¬ (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 8 * q + 1 ∧
        ((p % 3 = 2 ∧ p ≠ 41) ∨ p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)) →
    ∃ k m : ℕ,
      catalan k + catalan m < p ∧
      IsPrimitiveRoot ((catalan k + catalan m : ℕ) : ZMod p) (p - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305030.main := by
  intro h1 h2
  have cb0 : Nat.centralBinom 0 = 1 := by decide
  have cb1 : Nat.centralBinom 1 = 2 := by decide
  have cb2 : Nat.centralBinom 2 = 6 := by decide
  have cat0 : catalan 0 = 1 := catalan_zero
  have cat2 : catalan 2 = 2 := by rw [catalan_eq_centralBinom_div, cb2]
  have cat3 : catalan 3 = 5 := by rw [catalan_eq_centralBinom_div]; decide
  have small_cov : ∀ p : ℕ, p.Prime → p ≠ 2 → p < 23 →
      (∃ e : ℕ, 1 ≤ e ∧ p = 2 ^ e + 1) ∨
      (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 4 * q + 1) ∨
      (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 2 * q + 1 ∧
        (p % 8 = 3 ∨ p % 3 = 1 ∨ (7 < p ∧ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)))) ∨
      (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 8 * q + 1 ∧
        ((p % 3 = 2 ∧ p ≠ 41) ∨ p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)) ∨
      p = 19 := by
    intro p hp hp2 hlt
    have hge3 : 3 ≤ p := by have := hp.two_le; omega
    have hle22 : p ≤ 22 := by omega
    interval_cases p
    · exact Or.inl ⟨1, by norm_num, by norm_num⟩
    · exact absurd hp (by norm_num)
    · exact Or.inl ⟨2, by norm_num, by norm_num⟩
    · exact absurd hp (by norm_num)
    · exact Or.inr (Or.inr (Or.inl ⟨3, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl (by norm_num))⟩))
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact Or.inr (Or.inr (Or.inl ⟨5, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩))
    · exact absurd hp (by norm_num)
    · exact Or.inr (Or.inl ⟨3, by norm_num, by norm_num, by norm_num⟩)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact Or.inl ⟨4, by norm_num, by norm_num⟩
    · exact absurd hp (by norm_num)
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
  refine ⟨fun p hp hp2 => ?_, fun p hp hp2 => ?_⟩
  · by_cases hcov :
        (∃ e : ℕ, 1 ≤ e ∧ p = 2 ^ e + 1) ∨
        (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 4 * q + 1) ∨
        (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 2 * q + 1 ∧
          (p % 8 = 3 ∨ p % 3 = 1 ∨ (7 < p ∧ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)))) ∨
        (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 8 * q + 1 ∧
          ((p % 3 = 2 ∧ p ≠ 41) ∨ p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)) ∨
        p = 19
    · rcases covered_common_witness hp hp2 hcov with ⟨hlt, hpr⟩ | ⟨hlt, hpr⟩ | ⟨hlt, hpr⟩
      · exact ⟨0, 0, by rw [cb0]; omega, by rw [cb0]; exact hpr⟩
      · exact ⟨0, 1, by rw [cb0, cb1]; omega, by rw [cb0, cb1]; exact hpr⟩
      · exact ⟨0, 2, by rw [cb0, cb2]; omega, by rw [cb0, cb2]; exact hpr⟩
    · have hge23 : 23 ≤ p := by
        by_contra hlt; exact hcov (small_cov p hp hp2 (Nat.lt_of_not_ge hlt))
      exact h1 p hp hge23
        (fun h => hcov (Or.inl h))
        (fun h => hcov (Or.inr (Or.inl h)))
        (fun h => hcov (Or.inr (Or.inr (Or.inl h))))
        (fun h => hcov (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · by_cases hcov :
        (∃ e : ℕ, 1 ≤ e ∧ p = 2 ^ e + 1) ∨
        (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 4 * q + 1) ∨
        (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 2 * q + 1 ∧
          (p % 8 = 3 ∨ p % 3 = 1 ∨ (7 < p ∧ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)))) ∨
        (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 8 * q + 1 ∧
          ((p % 3 = 2 ∧ p ≠ 41) ∨ p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)) ∨
        p = 19
    · rcases covered_common_witness hp hp2 hcov with ⟨hlt, hpr⟩ | ⟨hlt, hpr⟩ | ⟨hlt, hpr⟩
      · exact ⟨0, 0, by rw [cat0]; omega, by rw [cat0]; exact hpr⟩
      · exact ⟨0, 2, by rw [cat0, cat2]; omega, by rw [cat0, cat2]; exact hpr⟩
      · exact ⟨2, 3, by rw [cat2, cat3]; omega, by rw [cat2, cat3]; exact hpr⟩
    · have hge23 : 23 ≤ p := by
        by_contra hlt; exact hcov (small_cov p hp hp2 (Nat.lt_of_not_ge hlt))
      by_cases h10 : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p = 2 * q + 1 ∧ p % 8 = 7 ∧ (p % 5 = 2 ∨ p % 5 = 3)
      · rcases h10 with ⟨q, hq, hq2, hp_eq, h8, h5⟩
        have : Fact p.Prime := ⟨hp⟩
        refine ⟨3, 3, by rw [cat3]; omega, ?_⟩
        rw [cat3]
        have hleg10 : legendreSym p (10 : ℤ) = -1 := by
          have : (10 : ℤ) = 2 * 5 := by norm_num
          rw [this, legendreSym.mul]
          rw [legendre_two_eq_one hp2 (Or.inr h8), legendre_five_eq_neg_one hp2 h5]
          norm_num
        refine primRoot_of_two_pow_mul_prime (r := 1) (q := q) (by omega) hq hq2 (by omega) hleg10 ?_
        refine natCast_pow_ne_one_of_not_dvd (by omega) ?_
        intro hd
        have h99 : p ∣ 3 ^ 2 * 11 := by simpa using hd
        rcases hp.dvd_mul.mp h99 with h9 | h11
        · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h9); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h11; omega
      · refine h2 p hp hge23
          (fun h => hcov (Or.inl h))
          (fun h => hcov (Or.inr (Or.inl h)))
          ?_
          (fun h => hcov (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        rintro ⟨q, hq, hq2, hp_eq, hmod⟩
        rcases hmod with h8_3 | h3_1 | h7 | ⟨h8_7, h5⟩
        · exact hcov (Or.inr (Or.inr (Or.inl ⟨q, hq, hq2, hp_eq, Or.inl h8_3⟩)))
        · exact hcov (Or.inr (Or.inr (Or.inl ⟨q, hq, hq2, hp_eq, Or.inr (Or.inl h3_1)⟩)))
        · exact hcov (Or.inr (Or.inr (Or.inl ⟨q, hq, hq2, hp_eq, Or.inr (Or.inr h7)⟩)))
        · exact h10 ⟨q, hq, hq2, hp_eq, h8_7, h5⟩

end OMA.R_oeis_a305030_R2
