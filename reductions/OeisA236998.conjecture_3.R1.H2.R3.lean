import OMAReductions.R_OeisA236998_conjecture_3_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

-- Reduction OeisA236998.conjecture_3.R1.H2.R3 of OeisA236998.conjecture_3.R1.H2
-- Credit: @chelindos-eng

/-!
# OeisA236998.conjecture_3.R1.H2: family elimination, squarefree-totient form, and Jacobi barrier

Every witness  < k < n with k * φ(n - k) a square corresponds to a squarefree-totient
additive decomposition 
 = m + s * t ^ 2, φ(m) = s * y ^ 2 ( < m < n, Squarefree s).

Unconditionally proved families eliminated before the residual split:
* Cototient-square multiples: 
 = m + c ^ 2 * φ(m) (m, c > 0), which subsumes 
 = 2 ^ a * 3 ^ b
  ( ≥ 3) and 
 = p ^ j * (p * q + (p - 1) * φ(q)) (p prime, p ∤ q).
* Quarter-totient-square multiples: 
 = m + c ^ 2 * (φ(m) / 4) whenever 4 ∣ φ(m) (m, c > 0).
* Power-of-two shifted squares: 
 = t ^ 2 + 2 ^ (2 * j + 1) and 
 = 2 * t ^ 2 + 2 ^ (2 * (j + 1)).
* Prime-linear witnesses: 
 = 1 + (a ^ 2 + b ^ 2) * t whenever 1 + b ^ 2 * t is prime.
* (Also proved for reference: general radical-preserving scaling d * n from 
, and the exact
  Jacobi-symbol B-smooth barrier for 
 ≡ 7 (mod 8) with all odd primes q ≤ B dividing 
 + 1.)

The residual integers 
 > 401 outside these four families are partitioned by 
 mod 8:
* H1: 
 % 4 ≠ 3 (even integers and 
 ≡ 1 (mod 4)).
* H2: 
 % 8 = 3.
* H3: 
 % 8 = 7, retaining the automatic prime-factor lower bound ∃ p > B, p.Prime ∧ p ∣ m
  whenever every odd prime q ≤ B divides 
 + 1 (proved unconditionally by smooth_barrier).
-/

namespace OMA.R_OeisA236998_conjecture_3_R1_H2_R3

private theorem totient_mul_of_prime_dvd {d m : ℕ} (hd : 0 < d)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ m) :
    (d * m).totient = d * m.totient := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · subst h1; simp
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨q, rfl⟩ := hpd
    have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hd
    have hq_lt : q < p * q := lt_mul_of_one_lt_left hq_pos hp.one_lt
    have hq_supp : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ m := fun r hr hrq =>
      hsupp r hr (dvd_mul_of_dvd_right hrq p)
    have hpm : p ∣ q * m := dvd_mul_of_dvd_right (hsupp p hp (dvd_mul_right p q)) q
    calc
      ((p * q) * m).totient = (p * (q * m)).totient := by rw [mul_assoc]
      _ = p * (q * m).totient := Nat.totient_mul_of_prime_of_dvd hp hpm
      _ = p * (q * m.totient) := by rw [ih q hq_lt hq_pos hq_supp]
      _ = (p * q) * m.totient := by ring

private theorem of_add_sq_mul_totient {n m c : ℕ} (hm : 0 < m) (hc : 0 < c)
    (hn : n = m + c ^ 2 * m.totient) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k * (n - k).totient) := by
  subst hn
  have hphi_pos : 0 < m.totient := Nat.totient_pos.mpr hm
  refine ⟨c ^ 2 * m.totient, Nat.mul_pos (pow_pos hc 2) hphi_pos,
    Nat.lt_add_of_pos_left hm, c * m.totient, ?_⟩
  rw [Nat.add_sub_cancel]
  ring

private theorem of_add_sq_mul_totient_div_four {n m c : ℕ} (hm : 0 < m) (hc : 0 < c)
    (h4 : 4 ∣ m.totient) (hn : n = m + c ^ 2 * (m.totient / 4)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k * (n - k).totient) := by
  obtain ⟨q, hq⟩ := h4
  have hdiv : m.totient / 4 = q := by rw [hq]; omega
  have hq_pos : 0 < q := by
    have := Nat.totient_pos.mpr hm
    omega
  refine ⟨c ^ 2 * q, Nat.mul_pos (pow_pos hc 2) hq_pos, ?_, 2 * c * q, ?_⟩
  · rw [hn, hdiv]; omega
  · have hsub : n - c ^ 2 * q = m := by rw [hn, hdiv]; omega
    rw [hsub, hq]; ring

private theorem of_two_pow_mul_three_pow {a b : ℕ} (ha : 3 ≤ a) :
    ∃ k : ℕ, 0 < k ∧ k < 2 ^ a * 3 ^ b ∧ IsSquare (k * (2 ^ a * 3 ^ b - k).totient) := by
  let m := 2 ^ (a - 2) * 3 ^ (b + 1)
  have hm : 0 < m := by positivity
  have hcop : Nat.Coprime (2 ^ (a - 2)) (3 ^ (b + 1)) :=
    ((by decide : Nat.Coprime 2 3).pow_left (a - 2)).pow_right (b + 1)
  have hphi : m.totient = 2 ^ (a - 3) * (2 * 3 ^ b) := by
    dsimp [m]
    rw [Nat.totient_mul hcop,
      Nat.totient_prime_pow Nat.prime_two (by omega : 0 < a - 2),
      Nat.totient_prime_pow (by decide : Nat.Prime 3) (Nat.succ_pos b)]
    norm_num
    rw [show a - 2 - 1 = a - 3 by omega]
    ring
  have hsum : 2 ^ a * 3 ^ b = m + 1 ^ 2 * m.totient := by
    rw [hphi]
    dsimp [m]
    have ha2 : a = (a - 3) + 3 := by omega
    have ha1 : a - 2 = (a - 3) + 1 := by omega
    conv_lhs => rw [ha2]
    rw [ha1, pow_add, pow_succ, pow_succ]
    ring
  exact of_add_sq_mul_totient hm (by decide) hsum

private theorem of_prime_pow_scale {p j q : ℕ} (hp : p.Prime) (hq : 0 < q) (hd : ¬ p ∣ q) :
    let n := p ^ j * (p * q + (p - 1) * q.totient)
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k * (n - k).totient) := by
  let m := p ^ (j + 1) * q
  have hm : 0 < m := Nat.mul_pos (pow_pos hp.pos (j + 1)) hq
  have hcop : Nat.Coprime (p ^ (j + 1)) q :=
    (hp.coprime_iff_not_dvd.mpr hd).pow_left (j + 1)
  have hphi : m.totient = p ^ j * (p - 1) * q.totient := by
    dsimp [m]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (Nat.succ_pos j)]
    simp [mul_assoc]
  have hsum : p ^ j * (p * q + (p - 1) * q.totient) = m + 1 ^ 2 * m.totient := by
    rw [hphi]
    dsimp [m]
    rw [pow_succ]
    ring
  exact of_add_sq_mul_totient hm (by decide) hsum

private theorem of_two_pow_add_sq_odd {n t j : ℕ} (ht : 0 < t)
    (hn : n = t ^ 2 + 2 ^ (2 * j + 1)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k * (n - k).totient) := by
  subst hn
  have hphi : (2 ^ (2 * j + 1)).totient = 2 ^ (2 * j) := by
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos (2 * j))]
    norm_num
  refine ⟨t ^ 2, pow_pos ht 2, Nat.lt_add_of_pos_right (pow_pos (by decide) _), t * 2 ^ j, ?_⟩
  rw [Nat.add_sub_cancel_left, hphi, show 2 * j = j + j by omega, pow_add]
  ring

private theorem of_two_pow_add_sq_even {n t j : ℕ} (ht : 0 < t)
    (hn : n = 2 * t ^ 2 + 2 ^ (2 * (j + 1))) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k * (n - k).totient) := by
  subst hn
  have hphi : (2 ^ (2 * (j + 1))).totient = 2 ^ (2 * j + 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < 2 * (j + 1))]
    norm_num; ring
  refine ⟨2 * t ^ 2, Nat.mul_pos (by decide) (pow_pos ht 2),
    Nat.lt_add_of_pos_right (pow_pos (by decide) _), 2 * t * 2 ^ j, ?_⟩
  rw [Nat.add_sub_cancel_left, hphi, show 2 * j + 1 = 1 + (j + j) by omega, pow_add, pow_add]
  ring

private theorem of_prime_linear {n a b t : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hp : (1 + b ^ 2 * t).Prime) (hn : n = 1 + (a ^ 2 + b ^ 2) * t) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k * (n - k).totient) := by
  subst hn
  have hk_pos : 0 < a ^ 2 * t := Nat.mul_pos (pow_pos ha 2) ht
  have hsub : 1 + (a ^ 2 + b ^ 2) * t - a ^ 2 * t = 1 + b ^ 2 * t := by
    calc
      1 + (a ^ 2 + b ^ 2) * t - a ^ 2 * t = (1 + b ^ 2 * t + a ^ 2 * t) - a ^ 2 * t := by
        congr 1; ring
      _ = 1 + b ^ 2 * t := Nat.add_sub_cancel _ _
  have hlt : a ^ 2 * t < 1 + (a ^ 2 + b ^ 2) * t := by
    have : 0 < 1 + b ^ 2 * t := by positivity
    omega
  refine ⟨a ^ 2 * t, hk_pos, hlt, a * b * t, ?_⟩
  rw [hsub, Nat.totient_prime hp, Nat.add_sub_cancel_left]
  ring

private theorem of_radical_scale {d n k : ℕ} (hd : 0 < d) (hk : 0 < k) (hlt : k < n)
    (hs : IsSquare (k * (n - k).totient))
    (hsub : d.primeFactors ⊆ (n - k).primeFactors) :
    ∃ k' : ℕ, 0 < k' ∧ k' < d * n ∧ IsSquare (k' * (d * n - k').totient) := by
  have hsupp : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ (n - k) := fun p hp hpd =>
    (Nat.mem_primeFactors.mp (hsub (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩))).2.1
  obtain ⟨z, hz⟩ := hs
  refine ⟨d * k, Nat.mul_pos hd hk, Nat.mul_lt_mul_of_pos_left hlt hd, d * z, ?_⟩
  rw [← Nat.mul_sub_left_distrib, totient_mul_of_prime_dvd hd hsupp]
  calc
    d * k * (d * (n - k).totient) = d * d * (k * (n - k).totient) := by ring
    _ = d * d * (z * z) := by rw [hz]
    _ = d * z * (d * z) := by ring

private theorem of_squarefree_totient_rep {n m s t y : ℕ}
    (hm : 0 < m) (hlt : m < n) (hs : 0 < s) (ht : 0 < t) (hy : 0 < y)
    (hn : n = m + s * t ^ 2) (hphi : m.totient = s * y ^ 2) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k * (n - k).totient) := by
  have _ := hlt
  have _ := hy
  have hk_pos : 0 < s * t ^ 2 := by positivity
  have hsub : n - s * t ^ 2 = m := by omega
  refine ⟨s * t ^ 2, hk_pos, by omega, s * t * y, ?_⟩
  rw [hsub, hphi]
  ring

private theorem jacobi_obstruction {n m : ℕ} (hn_odd : Odd n) (hn : 1 < n)
    (hm : 0 < m) (hlt : m < n)
    (hs : IsSquare ((n - m) * m.totient))
    (hcop : n.Coprime (m * m.totient)) :
    jacobiSym (-(↑(m * m.totient) : ℤ)) n = 1 := by
  have _ := hn_odd
  have _ := hn
  have _ := hm
  obtain ⟨z, hz⟩ := hs
  have hcast : ((n : ℤ) - (m : ℤ)) * (m.totient : ℤ) = (z : ℤ) ^ 2 := by
    have h1 : (((n - m) * m.totient : ℕ) : ℤ) = ((z * z : ℕ) : ℤ) := by rw [hz]
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hlt), Nat.cast_mul, ← pow_two] at h1
    exact h1
  have heq : (z : ℤ) ^ 2 - (-(↑(m * m.totient) : ℤ)) = (n : ℤ) * (m.totient : ℤ) := by
    rw [← hcast]
    push_cast
    ring
  have hdvd : (n : ℤ) ∣ (z : ℤ) ^ 2 - (-(↑(m * m.totient) : ℤ)) := ⟨m.totient, heq⟩
  have hmod : (-(↑(m * m.totient) : ℤ)) % (n : ℤ) = ((z : ℤ) ^ 2) % (n : ℤ) :=
    (Int.modEq_iff_dvd.mpr hdvd : -(↑(m * m.totient) : ℤ) ≡ (z : ℤ) ^ 2 [ZMOD n])
  have hjac : jacobiSym (-(↑(m * m.totient) : ℤ)) n = jacobiSym ((z : ℤ) ^ 2) n := by
    rw [jacobiSym.mod_left (-(↑(m * m.totient) : ℤ)) n, jacobiSym.mod_left ((z : ℤ) ^ 2) n, hmod]
  rw [hjac]
  have hcop_zn : z.Coprime n := by
    refine Nat.coprime_of_dvd fun p hp hpz hpn => ?_
    have hpz_sq : (p : ℤ) ∣ (z : ℤ) ^ 2 :=
      dvd_pow (Int.natCast_dvd_natCast.mpr hpz) (by decide : 2 ≠ 0)
    have hpn_z : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hpn
    have hpm_z : (p : ℤ) ∣ (m * m.totient : ℕ) := by
      have h1 : (p : ℤ) ∣ (n : ℤ) * (m.totient : ℤ) := dvd_mul_of_dvd_left hpn_z _
      have h2 : (p : ℤ) ∣ -(↑(m * m.totient) : ℤ) := by
        have := dvd_sub hpz_sq h1
        rwa [show (z : ℤ) ^ 2 - (n : ℤ) * (m.totient : ℤ) = -(↑(m * m.totient) : ℤ) by linarith] at this
      exact dvd_neg.mp h2
    have hpm : p ∣ m * m.totient := Int.natCast_dvd_natCast.mp hpm_z
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn hpm)
  have hgcd : Int.gcd (z : ℤ) (n : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop_zn.gcd_eq_one
  exact jacobiSym.sq_one' hgcd

private theorem totient_prime_le {B : ℕ} :
    ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ B) →
      ∀ q : ℕ, q.Prime → q ∣ m.totient → q ≤ B := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hsmooth q hq hq_dvd
    by_cases h1 : m = 1
    · subst h1
      simp at hq_dvd
      exact absurd hq_dvd hq.ne_one
    have hp : m.minFac.Prime := Nat.minFac_prime h1
    set p := m.minFac
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp_le : p ≤ B := hsmooth p hp hp_dvd
    set a := m.factorization p
    have ha_pos : 0 < a := hp.factorization_pos_of_dvd (by omega) hp_dvd
    set m' := m / p ^ a
    have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
    have hmul : p ^ a * m' = m := Nat.mul_div_cancel' hpa_dvd
    have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hpa_dvd) (pow_pos hp.pos a)
    have hm'_lt : m' < m := by
      have hgt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
      nlinarith
    have hndvd : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp (by omega)
    have hcop : (p ^ a).Coprime m' := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left a
    have hphi : m.totient = (p ^ a).totient * m'.totient := by
      rw [← hmul, Nat.totient_mul hcop]
    rw [hphi] at hq_dvd
    rcases hq.dvd_mul.mp hq_dvd with hq1 | hq2
    · rw [Nat.totient_prime_pow hp ha_pos] at hq1
      rcases hq.dvd_mul.mp hq1 with hqp | hqpm1
      · have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
        omega
      · have hle : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hqpm1
        omega
    · have hsmooth' : ∀ r : ℕ, r.Prime → r ∣ m' → r ≤ B := fun r hr hr_dvd =>
        hsmooth r hr (hr_dvd.trans ⟨p ^ a, by rw [← hmul, mul_comm]⟩)
      exact ih m' hm'_lt hm'_pos hsmooth' q hq hq2

private theorem jacobiSym_prime_eq_one {n q : ℕ} (hn8 : n % 8 = 7)
    (hq : q.Prime) (hdvd : q ≠ 2 → q ∣ n + 1) :
    jacobiSym (q : ℤ) n = 1 := by
  have hn_odd : Odd n := by rw [Nat.odd_iff]; omega
  by_cases h2 : q = 2
  · subst h2
    rw [Nat.cast_ofNat, jacobiSym.at_two hn_odd, ZMod.χ₈_nat_mod_eight, hn8]
    decide
  · have hq_odd : Odd q := hq.odd_of_ne_two h2
    have hqn : q ∣ n + 1 := hdvd h2
    have hmod : (n : ℤ) % (q : ℤ) = (-1 : ℤ) % (q : ℤ) := by
      have h : (q : ℤ) ∣ (n : ℤ) - (-1 : ℤ) := by
        have := Int.natCast_dvd_natCast.mpr hqn
        simpa [sub_neg_eq_add] using this
      exact (Int.modEq_iff_dvd.mpr h : (-1 : ℤ) ≡ (n : ℤ) [ZMOD q]).symm
    have hnq : jacobiSym (n : ℤ) q = jacobiSym (-1 : ℤ) q := by
      rw [jacobiSym.mod_left (n : ℤ) q, jacobiSym.mod_left (-1 : ℤ) q, hmod]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hq_odd) with hq1 | hq3
    · have hsym := jacobiSym.quadratic_reciprocity_one_mod_four hq1 hn_odd
      rw [hsym, hnq, jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_mod_four, hq1]
      decide
    · have hsym := jacobiSym.quadratic_reciprocity_three_mod_four (by omega : n % 4 = 3) hq3
      have hqn_eq : jacobiSym (q : ℤ) n = -jacobiSym (n : ℤ) q := by linarith
      rw [hqn_eq, hnq, jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_mod_four, hq3]
      decide

private theorem smooth_barrier {n m B : ℕ}
    (hn8 : n % 8 = 7)
    (hdiv : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ B → q ∣ n + 1)
    (hm : 0 < m) (hlt : m < n)
    (hs : IsSquare ((n - m) * m.totient)) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ m := by
  by_contra hno
  have hsmooth_m : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ B := by
    intro p hp hd
    by_contra hgt
    exact hno ⟨p, hp, by omega, hd⟩
  have hsmooth_phi : ∀ q : ℕ, q.Prime → q ∣ m.totient → q ≤ B :=
    totient_prime_le m hm hsmooth_m
  have hsmooth_prod : ∀ q : ℕ, q.Prime → q ∣ m * m.totient → q ≤ B := by
    intro q hq hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact hsmooth_m q hq h1
    · exact hsmooth_phi q hq h2
  have hcop : n.Coprime (m * m.totient) := by
    refine Nat.coprime_of_dvd fun q hq hqn hqm => ?_
    have hq_le : q ≤ B := hsmooth_prod q hq hqm
    by_cases h2 : q = 2
    · subst h2; omega
    · have hq1 : q ∣ n + 1 := hdiv q hq h2 hq_le
      have h1 : q ∣ 1 := (Nat.dvd_add_right hqn).mp hq1
      exact hq.not_dvd_one h1
  have hpos_prod : 0 < m * m.totient := Nat.mul_pos hm (Nat.totient_pos.mpr hm)
  have hjac_pos : ∀ x : ℕ, 0 < x → (∀ q : ℕ, q.Prime → q ∣ x → q ≤ B) →
      jacobiSym (x : ℤ) n = 1 := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx hsm
      by_cases h1 : x = 1
      · subst h1; simp
      set q := x.minFac
      have hq : q.Prime := Nat.minFac_prime h1
      have hqd : q ∣ x := Nat.minFac_dvd x
      set y := x / q
      have hxy : q * y = x := Nat.mul_div_cancel' hqd
      have hy_pos : 0 < y := Nat.div_pos (Nat.le_of_dvd hx hqd) hq.pos
      have hy_lt : y < x := Nat.div_lt_self hx hq.one_lt
      have hsm_y : ∀ r : ℕ, r.Prime → r ∣ y → r ≤ B := fun r hr hrd =>
        hsm r hr (hrd.trans ⟨q, by rw [← hxy, mul_comm]⟩)
      have hq_one : jacobiSym (q : ℤ) n = 1 :=
        jacobiSym_prime_eq_one hn8 hq (fun hne => hdiv q hq hne (hsm q hq hqd))
      have hy_one : jacobiSym (y : ℤ) n = 1 := ih y hy_lt hy_pos hsm_y
      rw [← hxy, Nat.cast_mul, jacobiSym.mul_left, hq_one, hy_one, mul_one]
  have hprod_one : jacobiSym (↑(m * m.totient) : ℤ) n = 1 :=
    hjac_pos (m * m.totient) hpos_prod hsmooth_prod
  have hn_odd : Odd n := by rw [Nat.odd_iff]; omega
  have hneg_one : jacobiSym (-(↑(m * m.totient) : ℤ)) n = -1 := by
    rw [show -(↑(m * m.totient) : ℤ) = (-1 : ℤ) * ↑(m * m.totient) by ring,
      jacobiSym.mul_left, hprod_one, mul_one, jacobiSym.at_neg_one hn_odd,
      ZMod.χ₄_nat_mod_four, show n % 4 = 3 by omega]
    decide
  have hobs : jacobiSym (-(↑(m * m.totient) : ℤ)) n = 1 :=
    jacobi_obstruction hn_odd (by omega) hm hlt hs hcop
  omega

/-- Residual 
 % 4 ≠ 3 outside the cototient, quarter-totient, power-of-two, and prime-linear families. -/
def H1 : Prop :=
  ∀ n : ℕ, 401 < n → n % 4 ≠ 3 →
    (∀ m c : ℕ, 0 < m → 0 < c → n ≠ m + c ^ 2 * m.totient) →
    (∀ m c : ℕ, 0 < m → 0 < c → 4 ∣ m.totient → n ≠ m + c ^ 2 * (m.totient / 4)) →
    (∀ t j : ℕ, 0 < t → n ≠ t ^ 2 + 2 ^ (2 * j + 1) ∧ n ≠ 2 * t ^ 2 + 2 ^ (2 * (j + 1))) →
    (∀ a b t : ℕ, 0 < a → 0 < b → 0 < t → (1 + b ^ 2 * t).Prime → n ≠ 1 + (a ^ 2 + b ^ 2) * t) →
    ∃ m s t y : ℕ, 0 < m ∧ m < n ∧ 0 < s ∧ Squarefree s ∧ 0 < t ∧ 0 < y ∧
      n = m + s * t ^ 2 ∧ m.totient = s * y ^ 2

/-- Residual 
 % 8 = 3 outside the cototient, quarter-totient, power-of-two, and prime-linear families. -/
def H2 : Prop :=
  ∀ n : ℕ, 401 < n → n % 8 = 3 →
    (∀ m c : ℕ, 0 < m → 0 < c → n ≠ m + c ^ 2 * m.totient) →
    (∀ m c : ℕ, 0 < m → 0 < c → 4 ∣ m.totient → n ≠ m + c ^ 2 * (m.totient / 4)) →
    (∀ t j : ℕ, 0 < t → n ≠ t ^ 2 + 2 ^ (2 * j + 1) ∧ n ≠ 2 * t ^ 2 + 2 ^ (2 * (j + 1))) →
    (∀ a b t : ℕ, 0 < a → 0 < b → 0 < t → (1 + b ^ 2 * t).Prime → n ≠ 1 + (a ^ 2 + b ^ 2) * t) →
    ∃ m s t y : ℕ, 0 < m ∧ m < n ∧ 0 < s ∧ Squarefree s ∧ 0 < t ∧ 0 < y ∧
      n = m + s * t ^ 2 ∧ m.totient = s * y ^ 2

/-- Residual 
 % 8 = 7 outside the same four families, with the automatic B-smooth prime-factor lower bound. -/
def H3 : Prop :=
  ∀ n : ℕ, 401 < n → n % 8 = 7 →
    (∀ m c : ℕ, 0 < m → 0 < c → n ≠ m + c ^ 2 * m.totient) →
    (∀ m c : ℕ, 0 < m → 0 < c → 4 ∣ m.totient → n ≠ m + c ^ 2 * (m.totient / 4)) →
    (∀ t j : ℕ, 0 < t → n ≠ t ^ 2 + 2 ^ (2 * j + 1) ∧ n ≠ 2 * t ^ 2 + 2 ^ (2 * (j + 1))) →
    (∀ a b t : ℕ, 0 < a → 0 < b → 0 < t → (1 + b ^ 2 * t).Prime → n ≠ 1 + (a ^ 2 + b ^ 2) * t) →
    ∀ B : ℕ, (∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ B → q ∣ n + 1) →
      ∃ m s t y : ℕ, 0 < m ∧ m < n ∧ 0 < s ∧ Squarefree s ∧ 0 < t ∧ 0 < y ∧
        n = m + s * t ^ 2 ∧ m.totient = s * y ^ 2 ∧ ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ m

theorem main : H1 → H2 → H3 → OMA.R_OeisA236998_conjecture_3_R1.H2 := by
  intro h1 h2 h3 n _ _ _ _ _ _ hn
  by_cases hc1 : ∃ m c : ℕ, 0 < m ∧ 0 < c ∧ n = m + c ^ 2 * m.totient
  · obtain ⟨m, c, hm, hc, heq⟩ := hc1
    exact of_add_sq_mul_totient hm hc heq
  push_neg at hc1
  by_cases hc4 : ∃ m c : ℕ, 0 < m ∧ 0 < c ∧ 4 ∣ m.totient ∧ n = m + c ^ 2 * (m.totient / 4)
  · obtain ⟨m, c, hm, hc, h4, heq⟩ := hc4
    exact of_add_sq_mul_totient_div_four hm hc h4 heq
  push_neg at hc4
  by_cases h2p : ∃ t j : ℕ, 0 < t ∧ (n = t ^ 2 + 2 ^ (2 * j + 1) ∨ n = 2 * t ^ 2 + 2 ^ (2 * (j + 1)))
  · obtain ⟨t, j, ht, hodd | heven⟩ := h2p
    · exact of_two_pow_add_sq_odd ht hodd
    · exact of_two_pow_add_sq_even ht heven
  push_neg at h2p
  by_cases hpl : ∃ a b t : ℕ, 0 < a ∧ 0 < b ∧ 0 < t ∧ (1 + b ^ 2 * t).Prime ∧ n = 1 + (a ^ 2 + b ^ 2) * t
  · obtain ⟨a, b, t, ha, hb, ht, hp, heq⟩ := hpl
    exact of_prime_linear ha hb ht hp heq
  push_neg at hpl
  by_cases hm4 : n % 4 ≠ 3
  · obtain ⟨m, s, t, y, hm, hlt, hs, _, ht, hy, hrep, hphi⟩ := h1 n hn hm4 hc1 hc4 h2p hpl
    exact of_squarefree_totient_rep hm hlt hs ht hy hrep hphi
  have hm8 : n % 8 = 3 ∨ n % 8 = 7 := by omega
  rcases hm8 with h83 | h87
  · obtain ⟨m, s, t, y, hm, hlt, hs, _, ht, hy, hrep, hphi⟩ := h2 n hn h83 hc1 hc4 h2p hpl
    exact of_squarefree_totient_rep hm hlt hs ht hy hrep hphi
  · have hdiv1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ 1 → q ∣ n + 1 := fun q hq _ hle => by
      have := hq.two_le; omega
    obtain ⟨m, s, t, y, hm, hlt, hs, _, ht, hy, hrep, hphi, _⟩ := h3 n hn h87 hc1 hc4 h2p hpl 1 hdiv1
    exact of_squarefree_totient_rep hm hlt hs ht hy hrep hphi

end OMA.R_OeisA236998_conjecture_3_R1_H2_R3
