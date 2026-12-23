import OMAReductions.R_OeisA255916_conjecture_1_R1_H1_R3

/-
# Euler's convenient number 385 as a binary sublattice

Reduction of OeisA255916.conjecture_1.R1.H1.R3.H1.

Since 385 = 35 * (3^2 + 2 * 1^2), every integer represented by x^2 + 385*y^2
is immediately represented by x^2 + 35*y^2 + 70*z^2 via (x, 3y, y).

The discriminant -4 * 385 = -1540 is one of Euler's convenient numbers: its
principal genus contains only the form x^2 + 385*y^2. For any squarefree
d ≡ 1 (mod 210) with d ≡ 1 (mod 4) and 11 ∤ d, if J(-385 | p) ≠ -1 for every
prime factor p of d, then:
* -385 is a square modulo d (by CRT over the distinct prime factors);
* quadratic reciprocity and d ≡ 1 (mod 4) force J(d | 11) = 1;
* Gauss reduction of the binary form d*x^2 + 2*b*x*y + c*y^2 produces a
  positive k ≤ 22 with k ∣ r^2 + 385 and d*k = u^2 + 385*v^2;
* local checks modulo 4, 5, 7, 9, 11, and 49 eliminate every 2 ≤ k ≤ 22,
  forcing k = 1 and hence d = u^2 + 385*v^2 = u^2 + 35*(3*v)^2 + 70*v^2.

The residual hypothesis records the resulting necessary prime obstruction
for g = 385 in the progression d ≡ 1 (mod 4) away from multiples of 11.
-/

namespace OMA.R_OeisA255916_conjecture_1_R1_H1_R3_H1_R1

open scoped NumberTheorySymbols

private theorem combine_mod {a : ℤ} {m : ℕ} (sf : Squarefree m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → J(a | p) ≠ -1) :
    ∃ t : ZMod m, t ^ 2 = (a : ZMod m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m ≤ 1
    · have hm0 : m ≠ 0 := sf.ne_zero
      have heq : m = 1 := by omega
      subst heq
      exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    obtain ⟨n, rfl⟩ := hpm
    have hcp : p.Coprime n := Nat.coprime_of_squarefree_mul sf
    have hsfn : Squarefree n := sf.of_mul_right
    have hlt : n < p * n := by
      have hn : 0 < n := Nat.pos_of_ne_zero hsfn.ne_zero
      nlinarith [hp.one_lt]
    obtain ⟨tn, htn⟩ := ih n hlt hsfn (fun q hq hqn => h q hq (dvd_mul_of_dvd_right hqn p))
    have htp : ∃ tp : ZMod p, tp ^ 2 = (a : ZMod p) := by
      have : Fact p.Prime := ⟨hp⟩
      rcases jacobiSym.trichotomy a p with hj | hj | hj
      · have hzero : ((a : ℤ) : ZMod p) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hg : a.gcd (p : ℕ) ≠ 1 := by
            by_contra hc
            rcases jacobiSym.eq_one_or_neg_one hc with h1 | h1
            · rw [h1] at hj; norm_num at hj
            · rw [h1] at hj; norm_num at hj
          have hd : (p : ℤ) ∣ a := by
            have := Nat.gcd_dvd_right a.natAbs p
            rcases (Nat.dvd_prime hp).mp this with h1 | h1
            · exact absurd (by rw [Int.gcd]; exact h1) hg
            · have : p ∣ a.natAbs := h1 ▸ Nat.gcd_dvd_left a.natAbs p
              exact Int.natCast_dvd.mpr this
          exact hd
        exact ⟨0, by rw [zero_pow (by decide), hzero]⟩
      · obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
        exact ⟨r, by rw [sq, ← hr]⟩
      · exact (h p hp (dvd_mul_right p n) hj).elim
    obtain ⟨tp, htp⟩ := htp
    let e := ZMod.chineseRemainder hcp
    refine ⟨e.symm (tp, tn), ?_⟩
    apply e.injective
    rw [map_pow, RingEquiv.apply_symm_apply]
    ext
    · simpa [Prod.pow_def] using htp
    · simpa [Prod.pow_def] using htn

private theorem sqrt_of_no_neg_one {d : ℕ} (sf : Squarefree d)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → J(-385 | p) ≠ -1) :
    ∃ b c : ℤ, b ^ 2 + 385 = (d : ℤ) * c := by
  obtain ⟨t, ht⟩ := combine_mod sf h
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective t
  have hz : ((b ^ 2 + 385 : ℤ) : ZMod d) = 0 := by
    push_cast at ht ⊢
    rw [ht]; ring
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hz
  exact ⟨b, c, hc⟩

private theorem jacobi_eq_one_of_primes {a : ℤ} {d : ℕ} (sf : Squarefree d)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → J(a | p) = 1) : J(a | d) = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d ≤ 1
    · have heq : d = 1 := by have := sf.ne_zero; omega
      subst heq
      simp
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    obtain ⟨n, rfl⟩ := hpd
    have hsfn : Squarefree n := sf.of_mul_right
    have hlt : n < p * n := by
      have hn : 0 < n := Nat.pos_of_ne_zero hsfn.ne_zero
      nlinarith [hp.one_lt]
    rw [jacobiSym.mul_right' a hp.ne_zero (fun u => sf.ne_zero (by rw [u, mul_zero])),
      h p hp (dvd_mul_right p n), one_mul]
    exact ih n hlt hsfn (fun q hq hqn => h q hq (dvd_mul_of_dvd_right hqn p))

private theorem reduce_bin {m g a b c : ℤ} (hg : 0 < g) (ha : 0 < a)
    (e : b ^ 2 + g = a * c)
    (f : ∀ x y : ℤ, ∃ u v : ℤ, m * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) = u ^ 2 + g * v ^ 2) :
    ∃ k u v r : ℤ, 0 < k ∧ 3 * k ^ 2 ≤ 4 * g ∧ m * k = u ^ 2 + g * v ^ 2 ∧ k ∣ r ^ 2 + g := by
  generalize hr : a.toNat = r
  induction r using Nat.strong_induction_on generalizing a b c with
  | h r ih =>
    by_cases hc : 3 * a ^ 2 ≤ 4 * g
    · obtain ⟨u, v, h⟩ := f 1 0
      exact ⟨a, u, v, b, ha, hc, by simpa using h, c, e⟩
    let t := (b + a / 2) / a
    let z := b - a * t
    let w := a * t ^ 2 - 2 * b * t + c
    have h : z ^ 2 + g = a * w := by unfold z w; linear_combination e
    have hw : 0 < w := pos_of_mul_pos_right (h ▸ (by positivity : 0 < z ^ 2 + g)) ha.le
    have hz : -a ≤ 2 * z ∧ 2 * z ≤ a := by
      have eu := Int.emod_add_mul_ediv (b + a / 2) a
      have low := Int.emod_nonneg (b + a / 2) ha.ne'
      have high := Int.emod_lt_of_pos (b + a / 2) ha
      unfold z t; omega
    have lt : w < a := by
      by_contra! hn
      nlinarith only [hc, h, mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ a + 2 * z by omega),
        mul_le_mul_of_nonneg_left hn ha.le]
    refine ih w.toNat (by omega) hw (by rw [mul_comm w]; exact h) ?_ rfl
    intro x y
    obtain ⟨u, v, hv⟩ := f (y - t * x) x
    exact ⟨u, v, by unfold w z; linear_combination hv⟩

private theorem sq_mod4 (u : ℤ) : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  rcases (show u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 by omega) with h | h | h | h <;>
    rw [h] <;> decide

private theorem sq_mod5 (u : ℤ) : u ^ 2 % 5 = 0 ∨ u ^ 2 % 5 = 1 ∨ u ^ 2 % 5 = 4 := by
  rw [sq, Int.mul_emod]
  rcases (show u % 5 = 0 ∨ u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 by omega) with
    h | h | h | h | h <;> rw [h] <;> decide

private theorem sq_mod7 (u : ℤ) :
    u ^ 2 % 7 = 0 ∨ u ^ 2 % 7 = 1 ∨ u ^ 2 % 7 = 2 ∨ u ^ 2 % 7 = 4 := by
  rw [sq, Int.mul_emod]
  rcases (show u % 7 = 0 ∨ u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 3 ∨ u % 7 = 4 ∨
      u % 7 = 5 ∨ u % 7 = 6 by omega) with h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem sq_mod9 (u : ℤ) :
    u ^ 2 % 9 = 0 ∨ u ^ 2 % 9 = 1 ∨ u ^ 2 % 9 = 4 ∨ u ^ 2 % 9 = 7 := by
  rw [sq, Int.mul_emod]
  rcases (show u % 9 = 0 ∨ u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 3 ∨ u % 9 = 4 ∨
      u % 9 = 5 ∨ u % 9 = 6 ∨ u % 9 = 7 ∨ u % 9 = 8 by omega) with
    h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem sq_mod11 (u : ℤ) :
    u ^ 2 % 11 = 0 ∨ u ^ 2 % 11 = 1 ∨ u ^ 2 % 11 = 3 ∨ u ^ 2 % 11 = 4 ∨
    u ^ 2 % 11 = 5 ∨ u ^ 2 % 11 = 9 := by
  rw [sq, Int.mul_emod]
  rcases (show u % 11 = 0 ∨ u % 11 = 1 ∨ u % 11 = 2 ∨ u % 11 = 3 ∨ u % 11 = 4 ∨
      u % 11 = 5 ∨ u % 11 = 6 ∨ u % 11 = 7 ∨ u % 11 = 8 ∨ u % 11 = 9 ∨ u % 11 = 10 by omega) with
    h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

set_option maxHeartbeats 800000 in
private theorem rep_385 {d : ℕ} (hd210 : d % 210 = 1) (hd4 : d % 4 = 1) (hsf : Squarefree d)
    (h11 : ¬11 ∣ d) (hobs : ∀ p : ℕ, p.Prime → p ∣ d → J(-385 | p) ≠ -1) :
    ∃ x y z : ℤ, x ^ 2 + 35 * y ^ 2 + 70 * z ^ 2 = d := by
  have hd_pos : 0 < d := by omega
  have hco385 : d.Coprime 385 := by
    refine Nat.coprime_of_dvd' fun p hp hpd hp385 => ?_
    have : p = 5 ∨ p = 7 ∨ p = 11 := by
      have : p ∣ 5 * 7 * 11 := hp385
      rcases hp.dvd_mul.mp this with h1 | h1
      · rcases hp.dvd_mul.mp h1 with h2 | h2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h1))
    rcases this with rfl | rfl | rfl
    · omega
    · omega
    · exact (h11 hpd).elim
  have hjac_p : ∀ p : ℕ, p.Prime → p ∣ d → J(-385 | p) = 1 := by
    intro p hp hpd
    have hcop_p : p.Coprime 385 := hco385.of_dvd_left hpd
    have hne : (-385 : ℤ).gcd (p : ℕ) = 1 := by
      rw [Int.gcd, show (-385 : ℤ).natAbs = 385 by decide]
      exact hcop_p.symm.gcd_eq_one
    rcases jacobiSym.eq_one_or_neg_one hne with h1 | h1
    · exact h1
    · exact (hobs p hp hpd h1).elim
  have hjac_d : J(-385 | d) = 1 := jacobi_eq_one_of_primes hsf hjac_p
  have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
  have hjd385 : J((d : ℤ) | 385) = 1 := by
    rw [show (-385 : ℤ) = -((385 : ℕ) : ℤ) by decide, jacobiSym.neg _ hd_odd,
      ZMod.χ₄_nat_one_mod_four hd4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 385) hd4] at hjac_d
    exact hjac_d
  have hjd35 : J((d : ℤ) | 35) = 1 := by
    have : J((d : ℤ) | 35) = J(1 | 35) := by
      apply jacobiSym.mod_left'
      show (d : ℤ) % 35 = 1 % 35
      omega
    simpa using this
  have hjd11 : J((d : ℤ) | 11) = 1 := by
    rw [show (385 : ℕ) = 35 * 11 by decide, jacobiSym.mul_right, hjd35, one_mul] at hjd385
    exact hjd385
  have hd11_sq : (d : ℤ) % 11 = 1 ∨ (d : ℤ) % 11 = 3 ∨ (d : ℤ) % 11 = 4 ∨
      (d : ℤ) % 11 = 5 ∨ (d : ℤ) % 11 = 9 := by
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hjd11
    obtain ⟨s, rfl⟩ := ZMod.intCast_surjective r
    have hmod : (s ^ 2 : ℤ) ≡ (d : ℤ) [ZMOD 11] := by
      have hcast : ((s ^ 2 : ℤ) : ZMod 11) = ((d : ℤ) : ZMod 11) := by
        push_cast at hr ⊢
        rw [sq, ← hr]
      exact (ZMod.intCast_eq_intCast_iff (s ^ 2) (d : ℤ) 11).mp hcast
    have hsq := sq_mod11 s
    have hneq : (d : ℤ) % 11 ≠ 0 := by
      intro h0
      exact h11 (Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero h0))
    rw [show s ^ 2 % 11 = (d : ℤ) % 11 from hmod] at hsq
    clear * - hsq hneq
    omega
  obtain ⟨b, c, hbc⟩ := sqrt_of_no_neg_one hsf hobs
  obtain ⟨k, u, v, r, hk, hbound, heq, hr⟩ :=
    reduce_bin (m := (d : ℤ)) (g := 385) (a := (d : ℤ)) (b := b) (c := c)
      (by decide) (by omega) hbc (by
        intro x y
        refine ⟨(d : ℤ) * x + b * y, y, ?_⟩
        linear_combination -(y ^ 2) * hbc)
  have hk_le : k ≤ 22 := by
    by_contra! h
    have : (23 : ℤ) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by decide) (by omega) 2
    linarith
  have hk4_ne0 : k % 4 ≠ 0 := by
    intro h0
    have h4 : (4 : ℤ) ∣ r ^ 2 + 385 := (Int.dvd_of_emod_eq_zero h0).trans hr
    have := sq_mod4 r
    omega
  have hk4_ne3 : k % 4 ≠ 3 := by
    intro h3
    have hu4 := sq_mod4 u
    have hv4 := sq_mod4 v
    have hm : ((d : ℤ) * k) % 4 = (u ^ 2 + 385 * v ^ 2) % 4 := congrArg (· % 4) heq
    rw [Int.mul_emod, show (d : ℤ) % 4 = 1 by omega, one_mul, Int.emod_emod, h3] at hm
    omega
  have hk5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 4 := by
    have hu5 := sq_mod5 u
    have hm : ((d : ℤ) * k) % 5 = (u ^ 2 + 385 * v ^ 2) % 5 := congrArg (· % 5) heq
    rw [Int.mul_emod, show (d : ℤ) % 5 = 1 by omega, one_mul, Int.emod_emod] at hm
    omega
  have hk7 : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 4 := by
    have hu7 := sq_mod7 u
    have hm : ((d : ℤ) * k) % 7 = (u ^ 2 + 385 * v ^ 2) % 7 := congrArg (· % 7) heq
    rw [Int.mul_emod, show (d : ℤ) % 7 = 1 by omega, one_mul, Int.emod_emod] at hm
    omega
  have hk9 : k ≠ 9 := by
    rintro rfl
    have := sq_mod9 r
    have h9 : (9 : ℤ) ∣ r ^ 2 + 385 := hr
    omega
  have hk14 : k ≠ 14 := by
    rintro rfl
    have h7u : (7 : ℤ) ∣ u ^ 2 := by
      have : (7 : ℤ) ∣ (d : ℤ) * 14 - 385 * v ^ 2 :=
        dvd_sub (dvd_mul_of_dvd_right (by decide) _) (dvd_mul_of_dvd_left (by decide) _)
      rwa [show (d : ℤ) * 14 - 385 * v ^ 2 = u ^ 2 by linarith] at this
    obtain ⟨w, rfl⟩ := (Int.prime_iff_natAbs_prime.mpr (by decide)).dvd_of_dvd_pow h7u
    have hdiv : 2 * (d : ℤ) = 7 * w ^ 2 + 55 * v ^ 2 := by linarith
    have hv7 := sq_mod7 v
    have hm7 : (2 * (d : ℤ)) % 7 = (7 * w ^ 2 + 55 * v ^ 2) % 7 := congrArg (· % 7) hdiv
    have hd7 : (d : ℤ) % 7 = 1 := by omega
    rw [Int.mul_emod, hd7] at hm7
    omega
  have hk11 : ((d : ℤ) * k) % 11 = 0 ∨ ((d : ℤ) * k) % 11 = 1 ∨ ((d : ℤ) * k) % 11 = 3 ∨
      ((d : ℤ) * k) % 11 = 4 ∨ ((d : ℤ) * k) % 11 = 5 ∨ ((d : ℤ) * k) % 11 = 9 := by
    have hu11 := sq_mod11 u
    have hm : ((d : ℤ) * k) % 11 = (u ^ 2 + 385 * v ^ 2) % 11 := congrArg (· % 11) heq
    omega
  have hk_not_11 : ∀ a : ℤ,
      a % 11 = 2 ∨ a % 11 = 6 ∨ a % 11 = 7 ∨ a % 11 = 8 ∨ a % 11 = 10 →
      ¬(((d : ℤ) * a) % 11 = 0 ∨ ((d : ℤ) * a) % 11 = 1 ∨ ((d : ℤ) * a) % 11 = 3 ∨
        ((d : ℤ) * a) % 11 = 4 ∨ ((d : ℤ) * a) % 11 = 5 ∨ ((d : ℤ) * a) % 11 = 9) := by
    intro a ha hk'
    rw [Int.mul_emod] at hk'
    rcases hd11_sq with h | h | h | h | h <;> rw [h] at hk' <;>
      rcases ha with ha | ha | ha | ha | ha <;> rw [ha] at hk' <;> omega
  have hk1 : k = 1 := by
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 10 ∨ k = 13 ∨
        k = 14 ∨ k = 17 ∨ k = 18 ∨ k = 21 ∨ k = 22 := by
      clear * - hk hk_le hk4_ne0 hk4_ne3
      omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · clear * - hk5; omega
    · clear * - hk7; omega
    · clear * - hk7; omega
    · exact (hk9 rfl).elim
    · clear * - hk7; omega
    · exact (hk_not_11 13 (by decide) hk11).elim
    · exact (hk14 rfl).elim
    · clear * - hk5; omega
    · clear * - hk5; omega
    · exact (hk_not_11 21 (by decide) hk11).elim
    · clear * - hk5; omega
  rw [hk1, mul_one] at heq
  exact ⟨u, 3 * v, v, by linarith⟩

private theorem not_k14 {a u v : ℤ} (ha : a % 7 = 1 ∨ a % 7 = 2)
    (heq : a * 14 = u ^ 2 + 385 * v ^ 2) : False := by
  have h7u : (7 : ℤ) ∣ u ^ 2 := by
    have : (7 : ℤ) ∣ a * 14 - 385 * v ^ 2 :=
      dvd_sub (dvd_mul_of_dvd_right (by decide) _) (dvd_mul_of_dvd_left (by decide) _)
    rwa [show a * 14 - 385 * v ^ 2 = u ^ 2 by linarith only [heq]] at this
  obtain ⟨w, rfl⟩ := (Int.prime_iff_natAbs_prime.mpr (by decide)).dvd_of_dvd_pow h7u
  have hdiv : 2 * a = 7 * w ^ 2 + 55 * v ^ 2 := by linarith only [heq]
  have hv7 := sq_mod7 v
  have hm7' : (2 * a) % 7 = (7 * w ^ 2 + 55 * v ^ 2) % 7 := congrArg (· % 7) hdiv
  rw [Int.mul_emod] at hm7'
  rcases ha with h | h <;> rw [h] at hm7' <;> omega

set_option maxHeartbeats 1200000 in
private theorem rep_385_div11 {d : ℕ} (hd210 : d % 210 = 1) (hd4 : d % 4 = 1) (hsf : Squarefree d)
    (h11 : 11 ∣ d) (hobs : ∀ p : ℕ, p.Prime → p ∣ d → J(-385 | p) ≠ -1) :
    ∃ x y z : ℤ, x ^ 2 + 35 * y ^ 2 + 70 * z ^ 2 = d := by
  obtain ⟨m, rfl⟩ := h11
  have hm_sf : Squarefree m := hsf.of_mul_right
  have hm11 : ¬11 ∣ m := fun hm11 => by
    have hcp : (11 : ℕ).Coprime m := Nat.coprime_of_squarefree_mul hsf
    have h11_1 : 11 ∣ 1 := hcp.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 11) hm11
    exact absurd (Nat.le_of_dvd (by decide) h11_1) (by decide)
  have hm4 : m % 4 = 3 := by
    have h := hd4
    rw [Nat.mul_mod] at h
    clear * - h
    omega
  have hm35 : m % 35 = 16 := by
    have h : (11 * m) % 35 = 1 := by
      have : (11 * m) % 210 % 35 = 1 % 35 := congrArg (· % 35) hd210
      rwa [Nat.mod_mod_of_dvd _ (by decide : 35 ∣ 210)] at this
    rw [Nat.mul_mod] at h
    clear * - h
    omega
  have hm_odd : Odd m := Nat.odd_iff.mpr (by clear * - hm4; omega)
  have hco385 : m.Coprime 385 := by
    refine Nat.coprime_of_dvd' fun p hp hpm hp385 => ?_
    have : p = 5 ∨ p = 7 ∨ p = 11 := by
      have : p ∣ 5 * 7 * 11 := hp385
      rcases hp.dvd_mul.mp this with h1 | h1
      · rcases hp.dvd_mul.mp h1 with h2 | h2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h1))
    rcases this with rfl | rfl | rfl
    · omega
    · omega
    · exact (hm11 hpm).elim
  have hobs_m : ∀ p : ℕ, p.Prime → p ∣ m → J(-385 | p) ≠ -1 :=
    fun p hp hpm => hobs p hp (dvd_mul_of_dvd_right hpm 11)
  have hjac_p : ∀ p : ℕ, p.Prime → p ∣ m → J(-385 | p) = 1 := by
    intro p hp hpm
    have hcop_p : p.Coprime 385 := hco385.of_dvd_left hpm
    have hne : (-385 : ℤ).gcd (p : ℕ) = 1 := by
      rw [Int.gcd, show (-385 : ℤ).natAbs = 385 by decide]
      exact hcop_p.symm.gcd_eq_one
    rcases jacobiSym.eq_one_or_neg_one hne with h1 | h1
    · exact h1
    · exact (hobs_m p hp hpm h1).elim
  have hjac_m : J(-385 | m) = 1 := jacobi_eq_one_of_primes hm_sf hjac_p
  have hjm35 : J((m : ℤ) | 35) = 1 := by
    have : J((m : ℤ) | 35) = J(16 | 35) := by
      apply jacobiSym.mod_left'
      show (m : ℤ) % 35 = 16 % 35
      have : (m : ℤ) % 35 = 16 := by exact_mod_cast hm35
      omega
    rw [this]; norm_num
  have hjm11 : J((m : ℤ) | 11) = -1 := by
    rw [show (-385 : ℤ) = -((385 : ℕ) : ℤ) by decide, jacobiSym.neg _ hm_odd,
      ZMod.χ₄_nat_three_mod_four hm4, show (385 : ℕ) = 35 * 11 by decide,
      Nat.cast_mul, jacobiSym.mul_left,
      jacobiSym.quadratic_reciprocity_three_mod_four (by decide) hm4,
      jacobiSym.quadratic_reciprocity_three_mod_four (by decide) hm4, hjm35] at hjac_m
    omega
  have hm11_nsq : (m : ℤ) % 11 = 2 ∨ (m : ℤ) % 11 = 6 ∨ (m : ℤ) % 11 = 7 ∨
      (m : ℤ) % 11 = 8 ∨ (m : ℤ) % 11 = 10 := by
    have hne0 : (m : ℤ) % 11 ≠ 0 := by
      intro h0
      exact hm11 (Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero h0))
    have hnot_sq : ∀ t : ℤ, t ^ 2 % 11 ≠ (m : ℤ) % 11 := by
      intro t ht
      have h1 : J((m : ℤ) | 11) = J(t ^ 2 | 11) := by
        apply jacobiSym.mod_left'
        exact ht.symm
      have hg : t.gcd (11 : ℕ) = 1 := by
        by_contra h
        have hd : (11 : ℤ) ∣ t := by
          have := Nat.gcd_dvd_right t.natAbs 11
          rcases (Nat.dvd_prime (by decide)).mp this with h1' | h1'
          · exact absurd (by rw [Int.gcd]; exact h1') h
          · exact Int.natCast_dvd.mpr (by have := Nat.gcd_dvd_left t.natAbs 11; rwa [h1'] at this)
        have h0 : t ^ 2 % 11 = 0 := by
          rw [sq, Int.mul_emod, Int.emod_eq_zero_of_dvd hd]; norm_num
        omega
      rw [h1, jacobiSym.sq_one' hg] at hjm11
      omega
    have hcases : (m : ℤ) % 11 = 1 ∨ (m : ℤ) % 11 = 2 ∨ (m : ℤ) % 11 = 3 ∨
        (m : ℤ) % 11 = 4 ∨ (m : ℤ) % 11 = 5 ∨ (m : ℤ) % 11 = 6 ∨ (m : ℤ) % 11 = 7 ∨
        (m : ℤ) % 11 = 8 ∨ (m : ℤ) % 11 = 9 ∨ (m : ℤ) % 11 = 10 := by
      clear * - hne0
      omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h
    · exfalso; exact hnot_sq 1 (by rw [h]; norm_num)
    · exact Or.inl h
    · exfalso; exact hnot_sq 5 (by rw [h]; norm_num)
    · exfalso; exact hnot_sq 2 (by rw [h]; norm_num)
    · exfalso; exact hnot_sq 4 (by rw [h]; norm_num)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exfalso; exact hnot_sq 3 (by rw [h]; norm_num)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨b, c, hbc⟩ := sqrt_of_no_neg_one hm_sf hobs_m
  obtain ⟨k, u, v, r, hk, hbound, heq, hr⟩ :=
    reduce_bin (m := (m : ℤ)) (g := 385) (a := (m : ℤ)) (b := b) (c := c)
      (by decide) (by omega) hbc (by
        intro x y
        refine ⟨(m : ℤ) * x + b * y, y, ?_⟩
        linear_combination -(y ^ 2) * hbc)
  have hk_le : k ≤ 22 := by
    by_contra! h
    have : (23 : ℤ) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by decide) (by omega) 2
    linarith
  have hk4_ne0 : k % 4 ≠ 0 := by
    intro h0
    have h4 : (4 : ℤ) ∣ r ^ 2 + 385 := (Int.dvd_of_emod_eq_zero h0).trans hr
    have := sq_mod4 r
    omega
  have hk4_ne1 : k % 4 ≠ 1 := by
    intro h1
    have hu4 := sq_mod4 u
    have hv4 := sq_mod4 v
    have hm' : ((m : ℤ) * k) % 4 = (u ^ 2 + 385 * v ^ 2) % 4 := congrArg (· % 4) heq
    have hm4z : (m : ℤ) % 4 = 3 := by exact_mod_cast hm4
    rw [Int.mul_emod, hm4z, h1] at hm'
    clear * - hu4 hv4 hm'
    omega
  have hk5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 4 := by
    have hu5 := sq_mod5 u
    have hm' : ((m : ℤ) * k) % 5 = (u ^ 2 + 385 * v ^ 2) % 5 := congrArg (· % 5) heq
    have hm5z : (m : ℤ) % 5 = 1 := by
      have : m % 5 = 1 := by clear * - hm35; omega
      exact_mod_cast this
    rw [Int.mul_emod, hm5z, one_mul, Int.emod_emod] at hm'
    clear * - hu5 hm'
    omega
  have hk7 : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 4 := by
    have hu7 := sq_mod7 u
    have hm' : ((m : ℤ) * k) % 7 = (u ^ 2 + 385 * v ^ 2) % 7 := congrArg (· % 7) heq
    have hm7z : (m : ℤ) % 7 = 2 := by
      have : m % 7 = 2 := by clear * - hm35; omega
      exact_mod_cast this
    rw [Int.mul_emod, hm7z] at hm'
    clear * - hu7 hm'
    omega
  have hk14 : k ≠ 14 := by
    rintro rfl
    exact not_k14 (Or.inr (by exact_mod_cast (by clear * - hm35; omega : m % 7 = 2))) heq
  have hk11_mod : ((m : ℤ) * k) % 11 = 0 ∨ ((m : ℤ) * k) % 11 = 1 ∨ ((m : ℤ) * k) % 11 = 3 ∨
      ((m : ℤ) * k) % 11 = 4 ∨ ((m : ℤ) * k) % 11 = 5 ∨ ((m : ℤ) * k) % 11 = 9 := by
    have hu11 := sq_mod11 u
    have hm' : ((m : ℤ) * k) % 11 = (u ^ 2 + 385 * v ^ 2) % 11 := congrArg (· % 11) heq
    clear * - hu11 hm'
    omega
  have hk11 : k = 11 := by
    have hk_cases : k = 11 ∨ k = 14 ∨ k = 15 := by
      clear * - hk hk_le hk4_ne0 hk4_ne1 hk5 hk7
      omega
    rcases hk_cases with rfl | rfl | rfl
    · rfl
    · exact (hk14 rfl).elim
    · exfalso
      rw [Int.mul_emod] at hk11_mod
      rcases hm11_nsq with h | h | h | h | h <;> rw [h] at hk11_mod <;> (clear * - hk11_mod; omega)
  rw [hk11] at heq
  push_cast
  exact ⟨u, 3 * v, v, by linarith only [heq]⟩

/-- Residual case d ≡ 1 (mod 4) after removing numbers with no prime obstruction
to -385 (which are represented by x^2 + 385*y^2 = x^2 + 35*(3y)^2 + 70*y^2). -/
def H1 : Prop :=
  ∀ d : ℕ, d%210=1 → d%4=1 → 210000000211<d → Squarefree d → ¬23∣d →
    (∀ q ∈ [13,17,19,23,29,37,41,47,83,101,107,109],
      ¬∃ t : ZMod q, t≠0 ∧ t^2= -2*(d:ℤ)) →
    (∀ g : ℤ, g=70 ∨ g=105 ∨ g=210 →
      ∃ p : ℕ, p.Prime ∧ p∣d ∧ J(-g | p)= -1) →
    (∃ p : ℕ, p.Prime ∧ p∣d ∧ J(-385 | p)= -1) →
    (∃ p q : ℕ, p≠q ∧ (p.Prime ∧ p∣d ∧ J(-35 | p)= -1) ∧
      (q.Prime ∧ q∣d ∧ J(-35 | q)= -1)) →
    ∃ x y z : ℤ, x^2+35*y^2+70*z^2=d

/-- Residual case d ≡ 3 (mod 4). -/
def H2 : Prop :=
  ∀ d : ℕ, d%210=1 → d%4=3 → 210000000211<d → Squarefree d → ¬23∣d →
    (∀ q ∈ [13,17,19,23,29,37,41,47,83,101,107,109],
      ¬∃ t : ZMod q, t≠0 ∧ t^2= -2*(d:ℤ)) →
    (∀ g : ℤ, g=70 ∨ g=105 ∨ g=210 →
      ∃ p : ℕ, p.Prime ∧ p∣d ∧ J(-g | p)= -1) →
    (∃ p q : ℕ, p≠q ∧ (p.Prime ∧ p∣d ∧ J(-35 | p)= -1) ∧
      (q.Prime ∧ q∣d ∧ J(-35 | q)= -1)) →
    ∃ x y z : ℤ, x^2+35*y^2+70*z^2=d

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R1_H1_R3.H1 := by
  intro h1 h2 d hd210 hlarge hsf h23 hq hg h35
  rcases (show d % 4 = 1 ∨ d % 4 = 3 by omega) with hd4 | hd4
  · by_cases hall : ∀ p : ℕ, p.Prime → p ∣ d → J(-385 | p) ≠ -1
    · by_cases h11 : 11 ∣ d
      · exact rep_385_div11 hd210 hd4 hsf h11 hall
      · exact rep_385 hd210 hd4 hsf h11 hall
    push Not at hall
    exact h1 d hd210 hd4 hlarge hsf h23 hq hg hall h35
  · exact h2 d hd210 hd4 hlarge hsf h23 hq hg h35

end OMA.R_OeisA255916_conjecture_1_R1_H1_R3_H1_R1
