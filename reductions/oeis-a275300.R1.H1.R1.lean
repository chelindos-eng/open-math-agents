import OMAReductions.R_oeis_a275300_R1

-- Reduction oeis-a275300.R1.H1.R1 of step oeis-a275300.R1.H1
-- Credit: @chelindos-eng
-- Source (lift_eisenstein / key / pick / reorder):
--   https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a275300.R2.H1.lean (via LTS Wiki)
-- Source (finite_reps):
--   https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a275300.R2.lean (via LTS Wiki)

/-!
# Reduction oeis-a275300.R1.H1.R1: Eisenstein-norm reduction of A275300 positivity

For any `n, w, s : ℕ` and `M : ℕ` with `2 * M + s ^ 4 + 3 * w ^ 3 = 3 * n`, if every prime
`p ≡ 2 (mod 3)` divides `M` to an even power, then `M = u ^ 2 + u * v + v ^ 2` for some integers
`u, v`, which lifts to a valid A275300 representation `(x, y, z, w)` with `x + y + z = s ^ 2`.

Moreover, taking `s = 2` turns `3 * (n - 5) = 2 * M + 1 + 3 * w ^ 3` into
`3 * n = 2 * M + 2 ^ 4 + 3 * w ^ 3` (since `2 ^ 4 - 1 ^ 4 = 15 = 3 * 5`), so the `s = 1`
representation problem on even integers `m` automatically eliminates the entire congruence class
`n ≡ 7 (mod 8)` as well (via `m = n - 5 ≡ 2 (mod 8)`).

Handling the 32 exceptional values directly leaves two purely arithmetic `s = 1` hypotheses:
* `H1`: odd `m` with `m % 8 ≠ 7` and `m ≠ 155`.
* `H2`: even `m` outside the 26 exceptional values (max `4912`).
-/

namespace OMA.R_oeis_a275300_R1_H1_R1

open OMA.S_oeis_a275300

private theorem eisenstein_mul (u v x y : ℤ) :
    ∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = (u ^ 2 + u * v + v ^ 2) * (x ^ 2 + x * y + y ^ 2) :=
  ⟨u * x + u * y + v * y, v * x - u * y, by ring⟩

private theorem eisenstein_prime (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) :
    ∃ u v : ℤ, u ^ 2 + u * v + v ^ 2 = p := by
  have hp7 : 7 ≤ p := by
    by_contra h
    have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · omega
    · omega
    · exact absurd hp (by decide)
    · omega
    · exact absurd hp (by decide)
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsq : IsSquare (-3 : ZMod p) := by
    have hne : ((-3 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hd : (p : ℤ) ∣ 3 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (-3) p).mp (by simpa using h0)
        simpa using this
      have hd' : p ∣ 3 := by exact_mod_cast hd
      exact absurd (Nat.le_of_dvd (by decide) hd') (by omega)
    rw [show (-3 : ZMod p) = ((-3 : ℤ) : ZMod p) by norm_num]
    rw [← legendreSym.eq_one_iff p hne]
    rw [show (-3 : ℤ) = (-1) * 3 by norm_num, legendreSym.mul, legendreSym.at_neg_one hp2]
    have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (3 : ℕ) ≠ 2) hp3
    have h3p : legendreSym 3 (p : ℤ) = 1 := by
      rw [legendreSym.mod, show (p : ℤ) % (3 : ℕ) = 1 by push_cast; omega]
      exact legendreSym.at_one 3
    rw [h3p, one_mul] at hqr
    have hp_odd : p % 2 = 1 := by
      have := hp.eq_two_or_odd
      omega
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    have hchi : ZMod.χ₄ (p : ℕ) = (-1) ^ (p / 2) := by
      rcases hmod4 with h4 | h4
      · have h1 : Even (p / 2) := ⟨p / 4, by omega⟩
        rw [ZMod.χ₄_nat_one_mod_four h4, h1.neg_one_pow]
      · have h1 : Odd (p / 2) := ⟨p / 4, by omega⟩
        rw [ZMod.χ₄_nat_three_mod_four h4, h1.neg_one_pow]
    rw [show (3 : ℕ) / 2 = 1 by norm_num, mul_one] at hqr
    have hqr' : legendreSym p (3 : ℤ) = (-1) ^ (p / 2) := by simpa using hqr
    have hchi' : ZMod.χ₄ ((p : ℕ) : ZMod 4) = (-1) ^ (p / 2) := hchi
    calc ZMod.χ₄ (p : ZMod 4) * legendreSym p 3
        = (-1) ^ (p / 2) * (-1) ^ (p / 2) := by rw [hchi', hqr']
      _ = (-1) ^ (2 * (p / 2)) := by rw [← pow_add, show p / 2 + p / 2 = 2 * (p / 2) by ring]
      _ = 1 := by rw [pow_mul]; norm_num
  obtain ⟨r0, hr0⟩ := hsq
  have hdvd_r : (p : ℤ) ∣ r0.val ^ 2 + 3 := by
    have hz : ((r0.val ^ 2 + 3 : ℤ) : ZMod p) = 0 := by
      push_cast
      have hr0' : ((r0.val : ℕ) : ZMod p) = r0 := ZMod.natCast_zmod_val r0
      have hsq' : r0 * r0 = -3 := hr0.symm
      simpa [pow_two, hr0'] using add_eq_zero_iff_eq_neg.mpr hsq'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  obtain ⟨r, hrodd, hdvd_r'⟩ : ∃ r : ℤ, r % 2 = 1 ∧ (p : ℤ) ∣ r ^ 2 + 3 := by
    by_cases he : (r0.val : ℤ) % 2 = 1
    · exact ⟨r0.val, he, hdvd_r⟩
    · refine ⟨(r0.val : ℤ) + p, ?_, ?_⟩
      · have hpodd : (p : ℤ) % 2 = 1 := by
          have := hp.eq_two_or_odd
          omega
        omega
      · obtain ⟨t, ht⟩ := hdvd_r
        exact ⟨t + 2 * r0.val + p, by linarith⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 + a + 1 := by
    let a0 : ℤ := (r - 1) / 2
    have hr_eq : r = 2 * a0 + 1 := by omega
    have h4 : (p : ℤ) ∣ 4 * (a0 ^ 2 + a0 + 1) := by
      rw [show 4 * (a0 ^ 2 + a0 + 1) = r ^ 2 + 3 by rw [hr_eq]; ring]
      exact hdvd_r'
    have hcop : IsCoprime (p : ℤ) 4 := by
      have : Nat.Coprime p 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact (hp.coprime_iff_not_dvd.mpr (by
          intro hd
          exact absurd (Nat.le_of_dvd (by decide) hd) (by omega))).pow_right 2
      exact_mod_cast this
    exact ⟨a0, hcop.dvd_of_dvd_mul_left h4⟩
  let a1 : ℤ := a % p
  have ha1_lo : 0 ≤ a1 := Int.emod_nonneg a (by omega)
  have ha1_hi : a1 < p := Int.emod_lt_of_pos a (by omega)
  have ha1_dvd : (p : ℤ) ∣ a1 ^ 2 + a1 + 1 := by
    obtain ⟨t, ht⟩ := ha
    have hdiff : (p : ℤ) ∣ a1 - a := by
      have : a1 = a - (p : ℤ) * (a / p) := by
        have := Int.mul_ediv_add_emod a p
        linarith
      exact ⟨-(a / p), by linarith⟩
    obtain ⟨s, hs⟩ := hdiff
    refine ⟨t + s * (a1 + a + 1), by linear_combination ht + (a1 + a + 1) * hs⟩
  obtain ⟨k0, hk0⟩ := ha1_dvd
  have hk0_pos : 0 < k0 := by nlinarith
  have hk0_lt : k0 < p := by nlinarith
  let P : ℕ → Prop := fun k => 0 < k ∧ ∃ u v : ℤ, u ^ 2 + u * v + v ^ 2 = (k : ℤ) * p
  have hP : ∃ k, P k := ⟨k0.toNat, by omega, a1, 1, by
    have : (k0.toNat : ℤ) = k0 := Int.toNat_of_nonneg (by omega)
    rw [this]; linarith⟩
  classical
  let k : ℕ := Nat.find hP
  obtain ⟨hk_pos, u, v, huv⟩ := Nat.find_spec hP
  have hk_le : k ≤ k0.toNat := Nat.find_min' hP ⟨by omega, a1, 1, by
    have : (k0.toNat : ℤ) = k0 := Int.toNat_of_nonneg (by omega)
    rw [this]; linarith⟩
  have hk_lt_p : k < p := by omega
  have hk_eq_one : k = 1 := by
    by_contra hne
    have hk_gt : 1 < k := by omega
    let x : ℤ := if 2 * (u % k) ≤ k then u % k else u % k - k
    let y : ℤ := if 2 * (v % k) ≤ k then v % k else v % k - k
    have hx_bd : -(k : ℤ) ≤ 2 * x ∧ 2 * x ≤ k := by
      have h0 : 0 ≤ u % k := Int.emod_nonneg u (by omega)
      have h1 : u % k < k := Int.emod_lt_of_pos u (by omega)
      dsimp only [x]
      split_ifs with h <;> omega
    have hy_bd : -(k : ℤ) ≤ 2 * y ∧ 2 * y ≤ k := by
      have h0 : 0 ≤ v % k := Int.emod_nonneg v (by omega)
      have h1 : v % k < k := Int.emod_lt_of_pos v (by omega)
      dsimp only [y]
      split_ifs with h <;> omega
    have hxu : (k : ℤ) ∣ x - u := by
      dsimp only [x]
      have h := Int.mul_ediv_add_emod u k
      split_ifs
      · exact ⟨-(u / k), by linarith⟩
      · exact ⟨-(u / k) - 1, by linarith⟩
    have hyv : (k : ℤ) ∣ y - v := by
      dsimp only [y]
      have h := Int.mul_ediv_add_emod v k
      split_ifs
      · exact ⟨-(v / k), by linarith⟩
      · exact ⟨-(v / k) - 1, by linarith⟩
    have hxy_nn : 0 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hxy_lt : x ^ 2 + x * y + y ^ 2 < (k : ℤ) ^ 2 := by
      have hx2 : (2 * x) ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [hx_bd.1, hx_bd.2]
      have hy2 : (2 * y) ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [hy_bd.1, hy_bd.2]
      have hxy : 2 * x * (2 * y) ≤ (k : ℤ) ^ 2 := by
        nlinarith [hx_bd.1, hx_bd.2, hy_bd.1, hy_bd.2, sq_nonneg (2 * x - 2 * y)]
      have hk2 : 0 < (k : ℤ) ^ 2 := by positivity
      nlinarith
    have hxy_dvd : (k : ℤ) ∣ x ^ 2 + x * y + y ^ 2 := by
      obtain ⟨sx, hsx⟩ := hxu
      obtain ⟨sy, hsy⟩ := hyv
      refine ⟨(p : ℤ) + sx * (x + u + y) + sy * (u + y + v), by
        linear_combination huv + (x + u + y) * hsx + (u + y + v) * hsy⟩
    obtain ⟨mz, hmz⟩ := hxy_dvd
    have hmz_nn : 0 ≤ mz := by nlinarith
    have hmz_lt : mz < k := by nlinarith
    have hmz_pos : 0 < mz := by
      by_contra h0
      have hmz0 : mz = 0 := by omega
      have hsum0 : (2 * x + y) ^ 2 + 3 * y ^ 2 = 0 := by
        rw [hmz0, mul_zero] at hmz
        linear_combination 4 * hmz
      have hy0 : y = 0 := by
        have h1 : 0 ≤ (2 * x + y) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ y ^ 2 := sq_nonneg _
        have h3 : y ^ 2 = 0 := by linarith only [hsum0, h1, h2]
        exact sq_eq_zero_iff.mp h3
      have hx0 : x = 0 := by
        have h3 : (2 * x) ^ 2 = 0 := by
          rw [hy0] at hsum0
          linear_combination hsum0
        have h4 : 2 * x = 0 := sq_eq_zero_iff.mp h3
        omega
      have hku : (k : ℤ) ∣ u := by
        obtain ⟨sx, hsx⟩ := hxu
        exact ⟨-sx, by linarith only [hsx, hx0]⟩
      have hkv : (k : ℤ) ∣ v := by
        obtain ⟨sy, hsy⟩ := hyv
        exact ⟨-sy, by linarith only [hsy, hy0]⟩
      obtain ⟨u1, hu1⟩ := hku
      obtain ⟨v1, hv1⟩ := hkv
      have hkp : (k : ℤ) ∣ (p : ℤ) :=
        ⟨u1 ^ 2 + u1 * v1 + v1 ^ 2, by
          have hk_ne : (k : ℤ) ≠ 0 := by omega
          have h1 : (k : ℤ) * (k * (u1 ^ 2 + u1 * v1 + v1 ^ 2)) = (k : ℤ) * p := by
            calc (k : ℤ) * (k * (u1 ^ 2 + u1 * v1 + v1 ^ 2))
                = (k * u1) ^ 2 + (k * u1) * (k * v1) + (k * v1) ^ 2 := by ring
              _ = u ^ 2 + u * v + v ^ 2 := by rw [← hu1, ← hv1]
              _ = (k : ℤ) * p := huv
          exact mul_left_cancel₀ hk_ne h1.symm⟩
      have hkp_nat : k ∣ p := by exact_mod_cast hkp
      rcases hp.eq_one_or_self_of_dvd k hkp_nat with h1 | hself <;> omega
    let A : ℤ := u * x + u * y + v * y
    let B : ℤ := v * x - u * y
    have hAB : A ^ 2 + A * B + B ^ 2 = (u ^ 2 + u * v + v ^ 2) * (x ^ 2 + x * y + y ^ 2) := by
      dsimp only [A, B]; ring
    have hA_dvd : (k : ℤ) ∣ A := by
      obtain ⟨sx, hsx⟩ := hxu
      obtain ⟨sy, hsy⟩ := hyv
      refine ⟨(p : ℤ) + u * sx + (u + v) * sy, by
        dsimp only [A]; linear_combination huv + u * hsx + (u + v) * hsy⟩
    have hB_dvd : (k : ℤ) ∣ B := by
      obtain ⟨sx, hsx⟩ := hxu
      obtain ⟨sy, hsy⟩ := hyv
      refine ⟨v * sx - u * sy, by
        dsimp only [B]; linear_combination v * hsx - u * hsy⟩
    obtain ⟨a', ha'⟩ := hA_dvd
    obtain ⟨b', hb'⟩ := hB_dvd
    have hab' : a' ^ 2 + a' * b' + b' ^ 2 = (mz.toNat : ℤ) * p := by
      have hm_eq : (mz.toNat : ℤ) = mz := Int.toNat_of_nonneg hmz_nn
      rw [hm_eq]
      have hk2_eq : (k : ℤ) ^ 2 * (a' ^ 2 + a' * b' + b' ^ 2) = (k : ℤ) ^ 2 * (mz * p) := by
        calc (k : ℤ) ^ 2 * (a' ^ 2 + a' * b' + b' ^ 2)
            = A ^ 2 + A * B + B ^ 2 := by rw [ha', hb']; ring
          _ = (u ^ 2 + u * v + v ^ 2) * (x ^ 2 + x * y + y ^ 2) := hAB
          _ = (k : ℤ) * p * ((k : ℤ) * mz) := by rw [huv, hmz]
          _ = (k : ℤ) ^ 2 * (mz * p) := by ring
      have hk2_ne : (k : ℤ) ^ 2 ≠ 0 := by positivity
      exact mul_left_cancel₀ hk2_ne hk2_eq
    exact Nat.find_min hP (show mz.toNat < k by omega) ⟨by omega, a', b', hab'⟩
  refine ⟨u, v, ?_⟩
  change k = 1 at hk_eq_one
  change u ^ 2 + u * v + v ^ 2 = (k : ℤ) * p at huv
  rw [hk_eq_one] at huv
  simpa using huv

private theorem eisenstein_of_even_padicVal :
    ∀ M : ℕ, (∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p M)) →
      ∃ u v : ℤ, u ^ 2 + u * v + v ^ 2 = M := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hval
    by_cases hM0 : M = 0
    · exact ⟨0, 0, by simp [hM0]⟩
    by_cases hM1 : M = 1
    · exact ⟨1, 0, by simp [hM1]⟩
    have hM2 : 2 ≤ M := by omega
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    have hq_mod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hq_mod with hq0 | hq1 | hq2
    · have hq3 : q = 3 := by
        have hd3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero hq0
        exact ((Nat.prime_dvd_prime_iff_eq (by decide) hq_prime).mp hd3).symm
      subst hq3
      obtain ⟨N, hN⟩ := hq_dvd
      have hN_pos : 0 < N := by nlinarith
      have hN_lt : N < M := by nlinarith
      have hvalN : ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p N) := by
        intro p hp hp2
        have : Fact p.Prime := ⟨hp⟩
        have hne : p ≠ 3 := by omega
        have heq : padicValNat p M = padicValNat p N := by
          rw [hN, padicValNat.mul (by decide) (by omega)]
          have h0 : padicValNat p 3 = 0 := padicValNat.eq_zero_of_not_dvd (by
            intro hd
            exact hne ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd))
          omega
        rw [← heq]
        exact hval p hp hp2
      obtain ⟨x, y, hxy⟩ := ih N hN_lt hvalN
      obtain ⟨u, v, huv⟩ := eisenstein_mul 1 1 x y
      exact ⟨u, v, by rw [huv, hxy, hN]; push_cast; ring⟩
    · obtain ⟨N, hN⟩ := hq_dvd
      have hN_pos : 0 < N := by nlinarith [hq_prime.two_le]
      have hN_lt : N < M := by nlinarith [hq_prime.two_le]
      have hvalN : ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p N) := by
        intro p hp hp2
        have : Fact p.Prime := ⟨hp⟩
        have hne : p ≠ q := by omega
        have heq : padicValNat p M = padicValNat p N := by
          rw [hN, padicValNat.mul hq_prime.ne_zero (by omega)]
          have hnd : ¬ p ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hd)
          simp [padicValNat.eq_zero_of_not_dvd hnd]
        rw [← heq]
        exact hval p hp hp2
      obtain ⟨a, b, hab⟩ := eisenstein_prime q hq_prime hq1
      obtain ⟨x, y, hxy⟩ := ih N hN_lt hvalN
      obtain ⟨u, v, huv⟩ := eisenstein_mul a b x y
      exact ⟨u, v, by rw [huv, hab, hxy, hN]; push_cast; ring⟩
    · have : Fact q.Prime := ⟨hq_prime⟩
      have heven : Even (padicValNat q M) := hval q hq_prime hq2
      have hpos : 0 < padicValNat q M := by
        exact Nat.pos_of_ne_zero (by
          intro h0
          exact (padicValNat.eq_zero_iff.mp h0).resolve_left hq_prime.ne_one
            |>.resolve_left hM0 hq_dvd)
      have hge2 : 2 ≤ padicValNat q M := by
        obtain ⟨c, hc⟩ := heven
        omega
      have hq2_dvd : q ^ 2 ∣ M :=
        dvd_trans (Nat.pow_dvd_pow q hge2) (pow_padicValNat_dvd)
      obtain ⟨N, hN⟩ := hq2_dvd
      have hq2_ge4 : 4 ≤ q ^ 2 := by nlinarith [hq_prime.two_le]
      have hN_pos : 0 < N := by nlinarith
      have hN_lt : N < M := by nlinarith
      have hvalN : ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p N) := by
        intro p hp hp2
        have : Fact p.Prime := ⟨hp⟩
        by_cases hpq : p = q
        · subst hpq
          have heq : padicValNat p M = 2 + padicValNat p N := by
            rw [hN, padicValNat.mul (pow_ne_zero 2 hq_prime.ne_zero) (by omega),
              padicValNat.prime_pow]
          obtain ⟨c, hc⟩ := hval p hp hp2
          refine ⟨c - 1, by omega⟩
        · have heq : padicValNat p M = padicValNat p N := by
            rw [hN, padicValNat.mul (pow_ne_zero 2 hq_prime.ne_zero) (by omega)]
            have hnd : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hd)
            have hnd2 : ¬ p ∣ q ^ 2 := fun hd => hnd (hp.dvd_of_dvd_pow hd)
            have h0 : padicValNat p (q ^ 2) = 0 := padicValNat.eq_zero_of_not_dvd hnd2
            omega
          rw [← heq]
          exact hval p hp hp2
      obtain ⟨x, y, hxy⟩ := ih N hN_lt hvalN
      exact ⟨(q : ℤ) * x, (q : ℤ) * y, by
        rw [hN]; push_cast; linear_combination (q : ℤ) ^ 2 * hxy⟩

private theorem key (y α β : ℤ) (h1 : |y| ≤ |α|) (h2 : |y| ≤ |β|) (h3 : β ≤ α)
    (h4 : 0 ≤ α + β + y) : |y| ≤ α := by
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rcases abs_cases α with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases abs_cases β with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rw [hy, ha] at h1 <;> rw [hy, hb] at h2 <;> rw [hy] <;> linarith

private theorem pick (y α β : ℤ) (h1 : |y| ≤ |α|) (h2 : |y| ≤ |β|) (h4 : 0 ≤ α + β + y) :
    ∃ x z : ℤ, x + z = α + β ∧ x ^ 2 + z ^ 2 = α ^ 2 + β ^ 2 ∧ |y| ≤ x ∧ |y| ≤ |z| := by
  rcases le_total β α with h3 | h3
  · exact ⟨α, β, rfl, rfl, key y α β h1 h2 h3 h4, h2⟩
  · exact ⟨β, α, by ring, by ring, key y β α h2 h1 h3 (by linarith), h1⟩

private theorem reorder (p q r : ℤ) (h : 0 ≤ p + q + r) :
    ∃ x y z : ℤ, x + y + z = p + q + r ∧ x ^ 2 + y ^ 2 + z ^ 2 = p ^ 2 + q ^ 2 + r ^ 2 ∧
      |y| ≤ x ∧ |y| ≤ |z| := by
  by_cases hp : |p| ≤ |q| ∧ |p| ≤ |r|
  · obtain ⟨x, z, e1, e2, h3, h4⟩ := pick p q r hp.1 hp.2 (by linarith)
    exact ⟨x, p, z, by linarith, by linarith, h3, h4⟩
  by_cases hq : |q| ≤ |p| ∧ |q| ≤ |r|
  · obtain ⟨x, z, e1, e2, h3, h4⟩ := pick q p r hq.1 hq.2 (by linarith)
    exact ⟨x, q, z, by linarith, by linarith, h3, h4⟩
  have hr : |r| ≤ |p| ∧ |r| ≤ |q| := by
    rw [not_and_or, not_le, not_le] at hp hq
    constructor <;> rcases hp with h' | h' <;> rcases hq with h'' | h'' <;> linarith
  obtain ⟨x, z, e1, e2, h3, h4⟩ := pick r p q hr.1 hr.2 (by linarith)
  exact ⟨x, r, z, by linarith, by linarith, h3, h4⟩

private theorem lift_eisenstein (n w s : ℕ) (u v : ℤ)
    (h : 3 * (n : ℤ) = 2 * (u ^ 2 + u * v + v ^ 2) + (s : ℤ) ^ 4 + 3 * (w : ℤ) ^ 3) :
    ∃ x y z : ℤ, P n x y z w := by
  have hdiv : (3 : ℤ) ∣ ((s : ℤ) ^ 2 - u + v) * ((s : ℤ) ^ 2 + u - v) :=
    ⟨(n : ℤ) - (w : ℤ) ^ 3 - (u ^ 2 + v ^ 2), by linear_combination (-1 : ℤ) * h⟩
  obtain ⟨a, b, hab, h3⟩ : ∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = u ^ 2 + u * v + v ^ 2 ∧
      (3 : ℤ) ∣ (s : ℤ) ^ 2 - a + b := by
    rcases Int.prime_three.dvd_or_dvd hdiv with h1 | h1
    · exact ⟨u, v, rfl, h1⟩
    · exact ⟨-u, -v, by ring,
        by rw [show (s : ℤ) ^ 2 - -u + -v = (s : ℤ) ^ 2 + u - v by ring]; exact h1⟩
  obtain ⟨y0, hy0⟩ := h3
  have hsum : (y0 + a) + y0 + (y0 - b) = (s : ℤ) ^ 2 := by linear_combination (-1 : ℤ) * hy0
  have h3G : 3 * ((y0 + a) ^ 2 + y0 ^ 2 + (y0 - b) ^ 2 + (w : ℤ) ^ 3) = 3 * (n : ℤ) := by
    linear_combination (-1 : ℤ) * h + 2 * hab - (3 * y0 + a - b + (s : ℤ) ^ 2) * hy0
  have hG : (y0 + a) ^ 2 + y0 ^ 2 + (y0 - b) ^ 2 + (w : ℤ) ^ 3 = (n : ℤ) := by linarith
  obtain ⟨x, y, z, e1, e2, hy, hz⟩ :=
    reorder (y0 + a) y0 (y0 - b) (by rw [hsum]; positivity)
  exact ⟨x, y, z, ⟨by linarith, hy, hz, ⟨(s : ℤ), by rw [e1, hsum]; ring⟩⟩⟩

private theorem finite_reps (n : ℕ) :
    {p : ℤ × ℤ × ℤ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2}.Finite := by
  apply (Set.finite_Icc (-(n : ℤ), -(n : ℤ), -(n : ℤ), 0) ((n : ℤ), (n : ℤ), (n : ℤ), n)).subset
  rintro ⟨x, y, z, w⟩ h
  have e : x ^ 2 + y ^ 2 + z ^ 2 + (w : ℤ) ^ 3 = n := h.1
  have hw : (w : ℤ) ≤ n := by
    have : (w : ℤ) ≤ (w : ℤ) ^ 3 := by
      exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) w
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have b : (0 : ℤ) ≤ (w : ℤ) ^ 3 := by positivity
  have bound (t : ℤ) (ht : t ^ 2 ≤ n) : -(n : ℤ) ≤ t ∧ t ≤ n := by
    constructor <;> nlinarith
  have bx := bound x (by nlinarith [sq_nonneg y, sq_nonneg z])
  have by' := bound y (by nlinarith [sq_nonneg x, sq_nonneg z])
  have bz := bound z (by nlinarith [sq_nonneg x, sq_nonneg y])
  exact ⟨⟨bx.1, by'.1, bz.1, Nat.zero_le w⟩, bx.2, by'.2, bz.2, by exact_mod_cast hw⟩

private theorem pos_of_witness {n : ℕ} (x y z : ℤ) (w s : ℕ)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 + (w : ℤ) ^ 3 = n)
    (hy : |y| ≤ x) (hz : |y| ≤ |z|) (hs : x + y + z = (s : ℤ) ^ 2) : 0 < a n :=
  (Set.ncard_pos (finite_reps n)).mpr ⟨(x, y, z, w), heq, hy, hz, ⟨s, by rw [hs]; ring⟩⟩

private theorem pos_of_eisenstein {n w s M : ℕ}
    (heq : 2 * M + s ^ 4 + 3 * w ^ 3 = 3 * n)
    (hval : ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p M)) : 0 < a n := by
  obtain ⟨u, v, huv⟩ := eisenstein_of_even_padicVal M hval
  have heqZ : 3 * (n : ℤ) = 2 * (u ^ 2 + u * v + v ^ 2) + (s : ℤ) ^ 4 + 3 * (w : ℤ) ^ 3 := by
    rw [huv]
    exact_mod_cast heq.symm
  obtain ⟨x, y, z, hp⟩ := lift_eisenstein n w s u v heqZ
  exact (Set.ncard_pos (finite_reps n)).mpr ⟨(x, y, z, w), hp⟩

/-- Step H1: `s = 1` Eisenstein-norm representation for odd `m ≢ 7 (mod 8)` outside `{155}`. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 2 = 1 → m % 8 ≠ 7 → m ≠ 155 →
    ∃ w M : ℕ, 2 * M + 1 + 3 * w ^ 3 = 3 * m ∧
      ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p M)

/-- Step H2: `s = 1` Eisenstein-norm representation for even `m` outside the 26 exceptions. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 2 = 0 →
    m ∉ ({0, 8, 16, 24, 58, 64, 98, 104, 124, 152, 184, 262, 284, 338, 604, 658, 722, 1064,
          1240, 1304, 1984, 2628, 3188, 3224, 4126, 4912} : Finset ℕ) →
    ∃ w M : ℕ, 2 * M + 1 + 3 * w ^ 3 = 3 * m ∧
      ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p M)

theorem main : H1 → H2 → OMA.R_oeis_a275300_R1.H1 := by
  intro h1 h2 n
  by_cases hex : n ∈ ({0, 8, 16, 24, 58, 63, 64, 98, 103, 104, 124, 152, 155, 184, 262, 284,
      338, 343, 604, 658, 663, 722, 727, 1064, 1240, 1304, 1984, 2628, 3188, 3224, 4126,
      4912} : Finset ℕ)
  · fin_cases hex
    · exact pos_of_witness 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 2 0 (-2) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 0 0 4 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 2 2 (-4) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 7 0 (-3) 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 5 1 (-6) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 4 2 (-6) 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 5 3 (-8) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 7 2 7 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 6 2 (-8) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 7 (-5) 7 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 6 4 (-10) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 11 3 (-5) 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 12 (-2) (-6) 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 12 6 (-9) 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 7 3 15 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 8 7 (-15) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 9 6 (-15) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 7 (-5) 23 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 24 1 (-9) 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 11 10 (-21) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 16 5 (-21) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 11 11 (-22) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 18 8 (-26) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 30 (-12) (-14) 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 22 6 (-28) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 22 14 (-36) 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 33 13 (-37) 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 39 21 (-35) 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 28 18 (-46) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 30 25 (-51) 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pos_of_witness 36 4 60 0 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hmod2 : n % 2 = 1
  · by_cases hmod8 : n % 8 = 7
    · have hm_ge : 5 ≤ n := by omega
      obtain ⟨w, M, heq, hval⟩ := h2 (n - 5) (by omega) (by simp at hex ⊢; omega)
      exact pos_of_eisenstein (w := w) (s := 2) (by omega) hval
    · obtain ⟨w, M, heq, hval⟩ := h1 n hmod2 hmod8 (by simp at hex; omega)
      exact pos_of_eisenstein (s := 1) (by simpa using heq) hval
  · obtain ⟨w, M, heq, hval⟩ := h2 n (by omega) (by simp at hex ⊢; omega)
    exact pos_of_eisenstein (s := 1) (by simpa using heq) hval

end OMA.R_oeis_a275300_R1_H1_R1
