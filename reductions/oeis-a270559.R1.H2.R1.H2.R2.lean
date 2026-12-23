import OMAReductions.R_oeis_a270559_R1_H2_R1
import Mathlib

/-!
# OEIS A270559 (> 450): eliminating x ∈ {-1, 1, -2, 2} via a² + 2b²

This reduction proves the complete classical characterization of odd integers `N > 1`
representable as `a² + 2b²` with `a ≥ 3` (via quadratic reciprocity for `-2`, Thue's
pigeonhole argument for primes `p ≡ 1, 3 (mod 8)`, Brahmagupta's composition identity,
and strong induction on `N`), together with the equivalence between
`8m + 1 = a² + 2b²` (`a ≥ 3`) and `m = y² + z(z+1)/2` (`z > 0`).

Using this theorem directly for the four quartic shifts `x ∈ {-1, 1, -2, 2}`
(giving `x⁴ + x³ ∈ {0, 2, 8, 24}`), `main` solves every `n > 450` for which at least
one `m = n - s` (`s ∈ {0, 2, 8, 24}`) has all prime factors `p ≡ 5, 7 (mod 8)` of
`8m + 1` occurring to even exponents and is not a square with `8m + 1` prime.
For the excluded square-prime case `8k² + 1` prime (`k > 20`), reducing mod 3 forces
`3 ∣ k`, leaving `n = 9j² + s` with `72j² + 1` prime.

The two remaining hypotheses isolate:
* `H1`: the thin family `n = 9j² + s` (`s ∈ {0, 2, 8, 24}`, `n > 450`, `72j² + 1` prime).
* `H2`: integers `n > 450` for which all four shifted values `8(n - s) + 1`
  (`s ∈ {0, 2, 8, 24}`) have some prime factor `p ≡ 5, 7 (mod 8)` to an odd exponent.
-/

namespace OMA.R_oeis_a270559_R1_H2_R1_H2_R2

/-- Every prime `p ≡ 1, 3 (mod 8)` has `-2` as a square modulo `p`. -/
private theorem isSquare_neg_two_zmod {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 1 ∨ p % 8 = 3) : IsSquare (-2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have h2 : p % 2 = 1 := by omega
  have hleg : legendreSym p (-2) = 1 := by
    rw [show (-2 : ℤ) = (-1) * 2 by ring, legendreSym.mul,
      legendreSym.at_neg_one hp2, legendreSym.at_two hp2]
    rcases hmod with h1 | h3
    · have h4 : p % 4 = 1 := by omega
      rw [ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [h4, h1, h2]
    · have h4 : p % 4 = 3 := by omega
      rw [ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [h4, h3, h2]
  have hne : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := by
      have : (p : ℤ) ∣ -2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h0
      exact Int.natCast_dvd_natCast.mp (by simpa using this.neg_right)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 2 ≤ p := hp.two_le
    omega
  have hsq : IsSquare ((-2 : ℤ) : ZMod p) := (legendreSym.eq_one_iff p hne).mp hleg
  simpa using hsq

/-- Thue's lemma: every prime `p ≡ 1, 3 (mod 8)` is of the form `a² + 2b²`. -/
private theorem prime_eq_sq_add_two_sq {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 1 ∨ p % 8 = 3) : ∃ a b : ℕ, p = a ^ 2 + 2 * b ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := isSquare_neg_two_zmod hp hmod
  let m := Nat.sqrt p
  let f : Fin (m + 1) × Fin (m + 1) → ZMod p :=
    fun uv => (uv.1.val : ZMod p) + (uv.2.val : ZMod p) * r
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    have hlt : p < (m + 1) * (m + 1) := Nat.lt_succ_sqrt p
    exact hlt
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := (u.1.val : ℤ) - (v.1.val : ℤ)
  let y : ℤ := (u.2.val : ℤ) - (v.2.val : ℤ)
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply huv
    apply Prod.ext <;> apply Fin.ext <;> omega
  have hdiv_lin : (x : ZMod p) + (y : ZMod p) * r = 0 := by
    have : (u.1.val : ZMod p) + (u.2.val : ZMod p) * r =
        (v.1.val : ZMod p) + (v.2.val : ZMod p) * r := heq
    have : ((u.1.val : ZMod p) - (v.1.val : ZMod p)) +
        ((u.2.val : ZMod p) - (v.2.val : ZMod p)) * r = 0 := by linear_combination this
    simpa [x, y] using this
  have hdiv_q : ((x ^ 2 + 2 * y ^ 2 : ℤ) : ZMod p) = 0 := by
    have hr2 : r * r = (-2 : ZMod p) := hr.symm
    have hprod : ((x : ZMod p) + (y : ZMod p) * r) * ((x : ZMod p) - (y : ZMod p) * r) = 0 := by
      rw [hdiv_lin, zero_mul]
    have hcalc : ((x : ZMod p) + (y : ZMod p) * r) * ((x : ZMod p) - (y : ZMod p) * r) =
        (x : ZMod p) ^ 2 + 2 * (y : ZMod p) ^ 2 := by
      calc ((x : ZMod p) + (y : ZMod p) * r) * ((x : ZMod p) - (y : ZMod p) * r)
          = (x : ZMod p) ^ 2 - (y : ZMod p) ^ 2 * (r * r) := by ring
        _ = (x : ZMod p) ^ 2 - (y : ZMod p) ^ 2 * (-2) := by rw [hr2]
        _ = (x : ZMod p) ^ 2 + 2 * (y : ZMod p) ^ 2 := by ring
    push_cast
    rw [← hcalc, hprod]
  have hdvd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hdiv_q
  let a : ℕ := x.natAbs
  let b : ℕ := y.natAbs
  have ha_le : a ≤ m := by
    have h1 := u.1.isLt
    have h2 := v.1.isLt
    omega
  have hb_le : b ≤ m := by
    have h1 := u.2.isLt
    have h2 := v.2.isLt
    omega
  have hnat_eq : (a ^ 2 + 2 * b ^ 2 : ℤ) = x ^ 2 + 2 * y ^ 2 := by
    simp only [a, b]
    push_cast
    rw [sq_abs, sq_abs]
  have hdvd_nat : p ∣ a ^ 2 + 2 * b ^ 2 := by
    have h1 : (p : ℤ) ∣ (a ^ 2 + 2 * b ^ 2 : ℕ) := by
      push_cast
      rw [hnat_eq]
      exact hdvd
    exact Int.natCast_dvd_natCast.mp h1
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    rcases hxy_ne with hx | hy
    · have : 0 < a := Int.natAbs_pos.mpr hx
      nlinarith
    · have : 0 < b := Int.natAbs_pos.mpr hy
      nlinarith
  have hlt3 : a ^ 2 + 2 * b ^ 2 < 3 * p := by
    have hm2 : m * m ≤ p := Nat.sqrt_le p
    have hbound : a ^ 2 + 2 * b ^ 2 ≤ 3 * (m * m) := by nlinarith
    have hp_pos : 0 < p := hp.pos
    by_cases hsq : m * m = p
    · have : False := by
        have hp_sq : p = m ^ 2 := by rw [← hsq]; ring
        have hm1 : m = 1 := by
          have : m.Prime ∨ ¬ m.Prime := em _
          by_contra hne
          have h0 : m ≠ 0 := by intro h; rw [h] at hp_sq; norm_num at hp_sq; exact hp.ne_zero hp_sq
          have h2 : 1 < m := by omega
          have hd : m ∣ p := ⟨m, by rw [hp_sq]; ring⟩
          rcases hp.eq_one_or_self_of_dvd m hd with h1 | hm_eq
          · omega
          · nlinarith
        rw [hm1] at hp_sq
        norm_num at hp_sq
        exact hp.ne_one hp_sq
      exact this.elim
    · omega
  obtain ⟨k, hk⟩ := hdvd_nat
  have hk_cases : k = 1 ∨ k = 2 := by
    have hk_pos : 0 < k := by
      by_contra h
      have : k = 0 := by omega
      simp [this] at hk
      omega
    have hk_lt3 : k < 3 := by nlinarith
    omega
  rcases hk_cases with rfl | rfl
  · exact ⟨a, b, by omega⟩
  · have ha_even : Even a := by
      have hbp : b ^ 2 ≤ p := by nlinarith
      have : Even (a ^ 2) := ⟨p - b ^ 2, by omega⟩
      exact (Nat.even_pow.mp this).1
    obtain ⟨c, hc⟩ := ha_even
    rw [hc] at hk
    have h4 : (c + c) ^ 2 = 4 * c ^ 2 := by ring
    exact ⟨b, c, by nlinarith [hk, h4]⟩

/-- Composition identity for `a² + 2b²`. -/
private theorem mul_eq_sq_add_two_sq {m n a b c d : ℕ}
    (hm : m = a ^ 2 + 2 * b ^ 2) (hn : n = c ^ 2 + 2 * d ^ 2) :
    m * n = (a * c + 2 * b * d) ^ 2 + 2 * (Int.natAbs ((a : ℤ) * d - (b : ℤ) * c)) ^ 2 := by
  have h1 : (m * n : ℤ) =
      ((a * c + 2 * b * d : ℤ)) ^ 2 + 2 * ((a : ℤ) * d - (b : ℤ) * c) ^ 2 := by
    rw [hm, hn]
    push_cast
    ring
  have h2 : ((Int.natAbs ((a : ℤ) * d - (b : ℤ) * c) : ℤ)) ^ 2 =
      ((a : ℤ) * d - (b : ℤ) * c) ^ 2 := by
    simp [sq_abs]
  exact_mod_cast (by
    push_cast
    rw [sq_abs]
    exact h1 :
      ((m * n : ℕ) : ℤ) =
        (((a * c + 2 * b * d) ^ 2 + 2 * (Int.natAbs ((a : ℤ) * d - (b : ℤ) * c)) ^ 2 : ℕ) : ℤ))

/-- If `m = a² + 2b²` is odd, then `a` is odd. -/
private theorem odd_of_sq_add_two_sq {m a b : ℕ} (hodd : m % 2 = 1) (hm : m = a ^ 2 + 2 * b ^ 2) :
    a % 2 = 1 := by
  by_contra h
  have ha : a % 2 = 0 := by omega
  have h0 : m % 2 = 0 := by
    rw [hm]
    simp [Nat.add_mod, Nat.pow_mod, ha]
  omega

/-- If `m = p * k` is odd and `p` is odd, then `k` is odd. -/
private theorem odd_of_mul_odd {m p k : ℕ} (hodd : m % 2 = 1) (hm : m = p * k) (hp : p % 2 = 1) :
    k % 2 = 1 := by
  rw [hm, Nat.mul_mod, hp, one_mul, Nat.mod_mod] at hodd
  exact hodd

/-- Product of two odd integers `> 1` representable by `a² + 2b²` has a representation with `a ≥ 3`. -/
private theorem mul_eq_sq_add_two_sq_ge_three {m n : ℕ}
    (hm1 : 1 < m) (hn1 : 1 < n) (hm_odd : m % 2 = 1) (hn_odd : n % 2 = 1)
    (hm_rep : ∃ a b : ℕ, m = a ^ 2 + 2 * b ^ 2)
    (hn_rep : ∃ c d : ℕ, n = c ^ 2 + 2 * d ^ 2) :
    ∃ a b : ℕ, 3 ≤ a ∧ m * n = a ^ 2 + 2 * b ^ 2 := by
  obtain ⟨a, b, ha⟩ := hm_rep
  obtain ⟨c, d, hc⟩ := hn_rep
  have ha_odd : a % 2 = 1 := odd_of_sq_add_two_sq hm_odd ha
  have hc_odd : c % 2 = 1 := odd_of_sq_add_two_sq hn_odd hc
  have ha_pos : 1 ≤ a := by omega
  have hc_pos : 1 ≤ c := by omega
  have hge3 : 3 ≤ a * c + 2 * b * d := by
    by_cases hb : b = 0
    · have ha3 : 3 ≤ a := by
        rw [hb] at ha
        by_contra hlt
        have ha1 : a = 1 := by omega
        rw [ha1] at ha
        omega
      nlinarith
    · by_cases hd : d = 0
      · have hc3 : 3 ≤ c := by
          rw [hd] at hc
          by_contra hlt
          have hc1 : c = 1 := by omega
          rw [hc1] at hc
          omega
        nlinarith
      · have hb1 : 1 ≤ b := by omega
        have hd1 : 1 ≤ d := by omega
        nlinarith
  exact ⟨a * c + 2 * b * d, Int.natAbs ((a : ℤ) * d - (b : ℤ) * c),
    hge3, mul_eq_sq_add_two_sq ha hc⟩

/-- Every odd `N` whose prime factors `p ≡ 5, 7 (mod 8)` all have even exponent is `a² + 2b²`. -/
private theorem odd_eq_sq_add_two_sq :
    ∀ N : ℕ, 0 < N → N % 2 = 1 →
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (N.factorization p)) →
      ∃ a b : ℕ, N = a ^ 2 + 2 * b ^ 2 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hpos hodd hfac
    by_cases h1 : N = 1
    · exact ⟨1, 0, by omega⟩
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
      have hp_odd : p % 2 = 1 := by
        have h2 : p ≠ 2 := by
          intro h
          rw [h] at hpdvd
          omega
        rcases hp.eq_two_or_odd with rfl | h
        · contradiction
        · exact h
      have hp_mod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      rcases hp_mod with h13 | h13 | h57 | h57
      · obtain ⟨k, hk⟩ := hpdvd
        have hk_pos : 0 < k := by
          by_contra h
          have : k = 0 := by omega
          simp [this] at hk
          omega
        have hk_lt : k < N := by
          have : 2 ≤ p := hp.two_le
          nlinarith
        have hk_odd : k % 2 = 1 := odd_of_mul_odd hodd hk hp_odd
        have hk_fac : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (k.factorization q) := by
          intro q hq hq57
          have hqp : q ≠ p := by omega
          have hfq := hfac q hq hq57
          rw [hk, Nat.factorization_mul hp.ne_zero hk_pos.ne', Finsupp.add_apply,
            hp.factorization, Finsupp.single_eq_of_ne hqp, zero_add] at hfq
          exact hfq
        obtain ⟨a, b, ha⟩ := prime_eq_sq_add_two_sq hp (Or.inl h13)
        obtain ⟨c, d, hc⟩ := ih k hk_lt hk_pos hk_odd hk_fac
        exact ⟨_, _, by rw [hk]; exact mul_eq_sq_add_two_sq ha hc⟩
      · obtain ⟨k, hk⟩ := hpdvd
        have hk_pos : 0 < k := by
          by_contra h
          have : k = 0 := by omega
          simp [this] at hk
          omega
        have hk_lt : k < N := by
          have : 2 ≤ p := hp.two_le
          nlinarith
        have hk_odd : k % 2 = 1 := odd_of_mul_odd hodd hk hp_odd
        have hk_fac : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (k.factorization q) := by
          intro q hq hq57
          have hqp : q ≠ p := by omega
          have hfq := hfac q hq hq57
          rw [hk, Nat.factorization_mul hp.ne_zero hk_pos.ne', Finsupp.add_apply,
            hp.factorization, Finsupp.single_eq_of_ne hqp, zero_add] at hfq
          exact hfq
        obtain ⟨a, b, ha⟩ := prime_eq_sq_add_two_sq hp (Or.inr h13)
        obtain ⟨c, d, hc⟩ := ih k hk_lt hk_pos hk_odd hk_fac
        exact ⟨_, _, by rw [hk]; exact mul_eq_sq_add_two_sq ha hc⟩
      · have hev := hfac p hp (Or.inl h57)
        have hvp_ge1 : 1 ≤ N.factorization p := by
          rw [← hp.pow_dvd_iff_le_factorization hpos.ne', pow_one]
          exact hpdvd
        have hvp_ge2 : 2 ≤ N.factorization p := by
          obtain ⟨t, ht⟩ := hev
          omega
        have hp2_dvd : p ^ 2 ∣ N := by
          exact (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hvp_ge2
        obtain ⟨k, hk⟩ := hp2_dvd
        have hk_pos : 0 < k := by
          by_contra h
          have : k = 0 := by omega
          simp [this] at hk
          omega
        have hk_lt : k < N := by
          have : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
          nlinarith
        have hk_odd : k % 2 = 1 :=
          odd_of_mul_odd hodd hk (by simp [Nat.pow_mod, hp_odd])
        have hk_fac : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (k.factorization q) := by
          intro q hq hq57
          have hfq := hfac q hq hq57
          rw [hk, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hk_pos.ne',
            Finsupp.add_apply, hp.factorization_pow, Finsupp.single_apply] at hfq
          by_cases hqp : p = q
          · subst hqp
            simp only [ite_true] at hfq
            obtain ⟨t, ht⟩ := hfq
            exact ⟨t - 1, by omega⟩
          · simp only [hqp, ite_false, zero_add] at hfq
            exact hfq
        obtain ⟨c, d, hc⟩ := ih k hk_lt hk_pos hk_odd hk_fac
        have hp2_rep : p ^ 2 = p ^ 2 + 2 * 0 ^ 2 := by ring
        exact ⟨_, _, by rw [hk]; exact mul_eq_sq_add_two_sq hp2_rep hc⟩
      · have hev := hfac p hp (Or.inr h57)
        have hvp_ge1 : 1 ≤ N.factorization p := by
          rw [← hp.pow_dvd_iff_le_factorization hpos.ne', pow_one]
          exact hpdvd
        have hvp_ge2 : 2 ≤ N.factorization p := by
          obtain ⟨t, ht⟩ := hev
          omega
        have hp2_dvd : p ^ 2 ∣ N :=
          (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hvp_ge2
        obtain ⟨k, hk⟩ := hp2_dvd
        have hk_pos : 0 < k := by
          by_contra h
          have : k = 0 := by omega
          simp [this] at hk
          omega
        have hk_lt : k < N := by
          have : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
          nlinarith
        have hk_odd : k % 2 = 1 :=
          odd_of_mul_odd hodd hk (by simp [Nat.pow_mod, hp_odd])
        have hk_fac : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (k.factorization q) := by
          intro q hq hq57
          have hfq := hfac q hq hq57
          rw [hk, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hk_pos.ne',
            Finsupp.add_apply, hp.factorization_pow, Finsupp.single_apply] at hfq
          by_cases hqp : p = q
          · subst hqp
            simp only [ite_true] at hfq
            obtain ⟨t, ht⟩ := hfq
            exact ⟨t - 1, by omega⟩
          · simp only [hqp, ite_false, zero_add] at hfq
            exact hfq
        obtain ⟨c, d, hc⟩ := ih k hk_lt hk_pos hk_odd hk_fac
        have hp2_rep : p ^ 2 = p ^ 2 + 2 * 0 ^ 2 := by ring
        exact ⟨_, _, by rw [hk]; exact mul_eq_sq_add_two_sq hp2_rep hc⟩

/-- Characterization of odd `N > 1` representable as `a² + 2b²` with `a ≥ 3`. -/
private theorem odd_eq_sq_add_two_sq_ge_three {N : ℕ} (hN : 1 < N) (hodd : N % 2 = 1)
    (hfac : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (N.factorization p))
    (hnot : N.Prime → ∀ b : ℕ, N ≠ 1 + 2 * b ^ 2) :
    ∃ a b : ℕ, 3 ≤ a ∧ N = a ^ 2 + 2 * b ^ 2 := by
  by_cases hpr : N.Prime
  · obtain ⟨a, b, hab⟩ := odd_eq_sq_add_two_sq N (by omega) hodd hfac
    have ha_odd : a % 2 = 1 := odd_of_sq_add_two_sq hodd hab
    by_cases ha1 : a = 1
    · exfalso
      exact hnot hpr b (by rw [hab, ha1]; ring)
    · exact ⟨a, b, by omega, hab⟩
  · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have hp_mod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hp_mod with h13 | h13 | h57 | h57
    · obtain ⟨k, hk⟩ := hpdvd
      have hk1 : 1 < k := by
        have hk_ne1 : k ≠ 1 := by
          intro h1
          rw [h1, mul_one] at hk
          rw [hk] at hpr
          exact hpr hp
        have hk_ne0 : k ≠ 0 := by
          intro h0
          simp [h0] at hk
          omega
        omega
      have hk_odd : k % 2 = 1 := odd_of_mul_odd hodd hk hp_odd
      have hk_fac : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (k.factorization q) := by
        intro q hq hq57
        have hqp : q ≠ p := by omega
        have hfq := hfac q hq hq57
        rw [hk, Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
          hp.factorization, Finsupp.single_eq_of_ne hqp, zero_add] at hfq
        exact hfq
      rw [hk]
      exact mul_eq_sq_add_two_sq_ge_three hp.one_lt hk1 hp_odd hk_odd
        (prime_eq_sq_add_two_sq hp (Or.inl h13))
        (odd_eq_sq_add_two_sq k (by omega) hk_odd hk_fac)
    · obtain ⟨k, hk⟩ := hpdvd
      have hk1 : 1 < k := by
        have hk_ne1 : k ≠ 1 := by
          intro h1
          rw [h1, mul_one] at hk
          rw [hk] at hpr
          exact hpr hp
        have hk_ne0 : k ≠ 0 := by
          intro h0
          simp [h0] at hk
          omega
        omega
      have hk_odd : k % 2 = 1 := odd_of_mul_odd hodd hk hp_odd
      have hk_fac : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (k.factorization q) := by
        intro q hq hq57
        have hqp : q ≠ p := by omega
        have hfq := hfac q hq hq57
        rw [hk, Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
          hp.factorization, Finsupp.single_eq_of_ne hqp, zero_add] at hfq
        exact hfq
      rw [hk]
      exact mul_eq_sq_add_two_sq_ge_three hp.one_lt hk1 hp_odd hk_odd
        (prime_eq_sq_add_two_sq hp (Or.inr h13))
        (odd_eq_sq_add_two_sq k (by omega) hk_odd hk_fac)
    · have hev := hfac p hp (Or.inl h57)
      have hvp_ge1 : 1 ≤ N.factorization p := by
        rw [← hp.pow_dvd_iff_le_factorization (by omega), pow_one]
        exact hpdvd
      have hvp_ge2 : 2 ≤ N.factorization p := by
        obtain ⟨t, ht⟩ := hev
        omega
      obtain ⟨k, hk⟩ := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hvp_ge2
      have hp_ge5 : 5 ≤ p := by omega
      by_cases hk1 : k = 1
      · exact ⟨p, 0, by omega, by rw [hk, hk1]; ring⟩
      · have hk_gt1 : 1 < k := by
          have hk0 : k ≠ 0 := by intro h; simp [h] at hk; omega
          omega
        have hk_odd : k % 2 = 1 :=
          odd_of_mul_odd hodd hk (by simp [Nat.pow_mod, hp_odd])
        have hk_fac : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (k.factorization q) := by
          intro q hq hq57
          have hfq := hfac q hq hq57
          rw [hk, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) (by omega),
            Finsupp.add_apply, hp.factorization_pow, Finsupp.single_apply] at hfq
          by_cases hqp : p = q
          · subst hqp
            simp only [ite_true] at hfq
            obtain ⟨t, ht⟩ := hfq
            exact ⟨t - 1, by omega⟩
          · simp only [hqp, ite_false, zero_add] at hfq
            exact hfq
        rw [hk]
        exact mul_eq_sq_add_two_sq_ge_three (by nlinarith) hk_gt1
          (by simp [Nat.pow_mod, hp_odd]) hk_odd
          ⟨p, 0, by ring⟩
          (odd_eq_sq_add_two_sq k (by omega) hk_odd hk_fac)
    · have hev := hfac p hp (Or.inr h57)
      have hvp_ge1 : 1 ≤ N.factorization p := by
        rw [← hp.pow_dvd_iff_le_factorization (by omega), pow_one]
        exact hpdvd
      have hvp_ge2 : 2 ≤ N.factorization p := by
        obtain ⟨t, ht⟩ := hev
        omega
      obtain ⟨k, hk⟩ := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hvp_ge2
      have hp_ge7 : 7 ≤ p := by omega
      by_cases hk1 : k = 1
      · exact ⟨p, 0, by omega, by rw [hk, hk1]; ring⟩
      · have hk_gt1 : 1 < k := by
          have hk0 : k ≠ 0 := by intro h; simp [h] at hk; omega
          omega
        have hk_odd : k % 2 = 1 :=
          odd_of_mul_odd hodd hk (by simp [Nat.pow_mod, hp_odd])
        have hk_fac : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (k.factorization q) := by
          intro q hq hq57
          have hfq := hfac q hq hq57
          rw [hk, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) (by omega),
            Finsupp.add_apply, hp.factorization_pow, Finsupp.single_apply] at hfq
          by_cases hqp : p = q
          · subst hqp
            simp only [ite_true] at hfq
            obtain ⟨t, ht⟩ := hfq
            exact ⟨t - 1, by omega⟩
          · simp only [hqp, ite_false, zero_add] at hfq
            exact hfq
        rw [hk]
        exact mul_eq_sq_add_two_sq_ge_three (by nlinarith) hk_gt1
          (by simp [Nat.pow_mod, hp_odd]) hk_odd
          ⟨p, 0, by ring⟩
          (odd_eq_sq_add_two_sq k (by omega) hk_odd hk_fac)

/-- Decode `8m + 1 = a² + 2b²` (`a ≥ 3`) into `m = y² + z(z+1)/2` with `z > 0`. -/
private theorem sq_add_tri_of_good {m : ℕ} (hm : 0 < m)
    (hfac : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * m + 1).factorization p))
    (hsq : (8 * m + 1).Prime → ¬ IsSquare m) :
    ∃ y z : ℕ, 0 < z ∧ m = y ^ 2 + z * (z + 1) / 2 := by
  have hnot : (8 * m + 1).Prime → ∀ b : ℕ, 8 * m + 1 ≠ 1 + 2 * b ^ 2 := by
    intro hp b hb
    have hb2 : Even (b ^ 2) := ⟨2 * m, by omega⟩
    obtain ⟨d, rfl⟩ := (Nat.even_pow.mp hb2).1
    exact hsq hp ⟨d, by nlinarith [hb]⟩
  obtain ⟨a, b, ha, hab⟩ :=
    odd_eq_sq_add_two_sq_ge_three (by omega) (by omega) hfac hnot
  obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' a
  · exfalso
    have h2 : 8 * m + 1 = 2 * (2 * c ^ 2 + b ^ 2) := by rw [hab]; ring
    omega
  · obtain ⟨t, ht⟩ := Nat.even_mul_succ_self c
    have h1 : 8 * t + 2 * b ^ 2 = 8 * m := by nlinarith [hab, ht]
    have hb : Even (b ^ 2) := ⟨2 * m - 2 * t, by omega⟩
    obtain ⟨y, rfl⟩ := (Nat.even_pow.mp hb).1
    have hdiv : c * (c + 1) / 2 = t := by omega
    refine ⟨y, c, by omega, ?_⟩
    rw [hdiv]
    nlinarith [h1]

/-- If `8k² + 1` is prime with `k > 2`, then `3 ∣ k`. -/
private theorem three_dvd_of_prime_eight_sq_add_one {k : ℕ} (hk : 2 < k)
    (hp : (8 * k ^ 2 + 1).Prime) : 3 ∣ k := by
  by_contra h3
  have hk_mod : k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hdvd : 3 ∣ 8 * k ^ 2 + 1 := by
    rcases hk_mod with h | h <;>
    · have : (8 * k ^ 2 + 1) % 3 = 0 := by simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
      exact Nat.dvd_of_mod_eq_zero this
  rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h3eq
  · omega
  · nlinarith

/-- Thin square-prime family left uncovered by the four shifts `s ∈ {0, 2, 8, 24}`. -/
def H1 : Prop :=
  ∀ s j : ℕ, (s = 0 ∨ s = 2 ∨ s = 8 ∨ s = 24) → 450 < 9 * j ^ 2 + s →
    (72 * j ^ 2 + 1).Prime →
    ∃ x : ℤ, x ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ (9 * j ^ 2 + s : ℤ) = x ^ 4 + x ^ 3 + (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * m + 1).factorization p)) ∧
      ((8 * m + 1).Prime → ¬ IsSquare m)

/-- Remaining integers where all four shifts `s ∈ {0, 2, 8, 24}` hit an odd inert prime exponent. -/
def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    (∀ s : ℕ, (s = 0 ∨ s = 2 ∨ s = 8 ∨ s = 24) →
      ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ Odd ((8 * (n - s) + 1).factorization p)) →
    ∃ x : ℤ, x ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * m + 1).factorization p)) ∧
      ((8 * m + 1).Prime → ¬ IsSquare m)

theorem main : H1 → H2 → OMA.R_oeis_a270559_R1_H2_R1.H2 := by
  intro h1 h2 n hn _
  have close_of_good :
      ∀ {x : ℤ} {m : ℕ}, x ≠ 0 → 0 < m → (n : ℤ) = x ^ 4 + x ^ 3 + (m : ℤ) →
        (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * m + 1).factorization p)) →
        ((8 * m + 1).Prime → ¬ IsSquare m) →
        ∃ x' : ℤ, x' ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
          (n : ℤ) = x' ^ 4 + x' ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
    intro x m hx hm hnm hfac hsq
    obtain ⟨y, z, hz, hmyz⟩ := sq_add_tri_of_good hm hfac hsq
    refine ⟨x, hx, y, z, hz, ?_⟩
    rw [hnm, hmyz]
    push_cast
    ring
  have try_shift :
      ∀ (x : ℤ) (s : ℕ), x ≠ 0 → (s = 0 ∨ s = 2 ∨ s = 8 ∨ s = 24) →
        x ^ 4 + x ^ 3 = (s : ℤ) →
        (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * (n - s) + 1).factorization p)) →
        ∃ x' : ℤ, x' ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
          (n : ℤ) = x' ^ 4 + x' ^ 3 + (y : ℤ) ^ 2 + (z * (z + 1) / 2 : ℕ) := by
    intro x s hx hs hxs hfac
    have hsn : s ≤ n := by omega
    have hm_pos : 0 < n - s := by omega
    by_cases hbad : (8 * (n - s) + 1).Prime ∧ IsSquare (n - s)
    · obtain ⟨hp, ⟨k, hk⟩⟩ := hbad
      have hns_eq : n - s = k ^ 2 := by rw [hk]; ring
      have hns_ge : 426 < n - s := by omega
      have hk_gt2 : 2 < k := by nlinarith
      have h3 : 3 ∣ k := three_dvd_of_prime_eight_sq_add_one hk_gt2 (by rwa [← hns_eq])
      obtain ⟨j, rfl⟩ := h3
      have h9 : (3 * j) ^ 2 = 9 * j ^ 2 := by ring
      have hn_eq : 9 * j ^ 2 + s = n := by omega
      have h72 : (72 * j ^ 2 + 1).Prime := by
        have : 8 * (n - s) + 1 = 72 * j ^ 2 + 1 := by rw [hns_eq]; ring
        rwa [← this]
      obtain ⟨x', hx', m, hm, hnm, hfm, hsm⟩ := h1 s j hs (by omega) h72
      have hcast : (n : ℤ) = (9 * j ^ 2 + s : ℤ) := by exact_mod_cast hn_eq.symm
      exact close_of_good hx' hm (by rw [hcast]; exact hnm) hfm hsm
    · push Not at hbad
      exact close_of_good hx hm_pos (by rw [hxs]; omega) hfac hbad
  by_cases h0 : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * (n - 0) + 1).factorization p)
  · exact try_shift (-1) 0 (by decide) (Or.inl rfl) (by decide) h0
  by_cases h2s : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * (n - 2) + 1).factorization p)
  · exact try_shift 1 2 (by decide) (Or.inr (Or.inl rfl)) (by decide) h2s
  by_cases h8s : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * (n - 8) + 1).factorization p)
  · exact try_shift (-2) 8 (by decide) (Or.inr (Or.inr (Or.inl rfl))) (by decide) h8s
  by_cases h24s : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * (n - 24) + 1).factorization p)
  · exact try_shift 2 24 (by decide) (Or.inr (Or.inr (Or.inr rfl))) (by decide) h24s
  have hall : ∀ s : ℕ, (s = 0 ∨ s = 2 ∨ s = 8 ∨ s = 24) →
      ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ Odd ((8 * (n - s) + 1).factorization p) := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl
    · push Not at h0
      obtain ⟨p, hp, h57, hne⟩ := h0
      exact ⟨p, hp, h57, Nat.not_even_iff_odd.mp hne⟩
    · push Not at h2s
      obtain ⟨p, hp, h57, hne⟩ := h2s
      exact ⟨p, hp, h57, Nat.not_even_iff_odd.mp hne⟩
    · push Not at h8s
      obtain ⟨p, hp, h57, hne⟩ := h8s
      exact ⟨p, hp, h57, Nat.not_even_iff_odd.mp hne⟩
    · push Not at h24s
      obtain ⟨p, hp, h57, hne⟩ := h24s
      exact ⟨p, hp, h57, Nat.not_even_iff_odd.mp hne⟩
  obtain ⟨x, hx, m, hm, hnm, hfm, hsm⟩ := h2 n hn hall
  exact close_of_good hx hm hnm hfm hsm

end OMA.R_oeis_a270559_R1_H2_R1_H2_R2
