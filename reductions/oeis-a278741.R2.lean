import OMAStatements.S_oeis_a278741

-- Reduction oeis-a278741.R2 of A278741: Odd numbers k such that tau(k-1) is a prime.
-- Credit: @chelindos-eng
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here:
1. Structural characterization: every odd prime `p` with `τ(p - 1)` prime satisfies `p = 2 ^ a + 1`
   with `a + 1` prime and `σ(p - 1) = 2 ^ (a + 1) - 1`. Either `a = 1` (giving `σ(2) = 3`, prime)
   or `a = 2 ^ 2 ^ i`, so `τ(p - 1) = F i` and `p = F (2 ^ i)` are both Fermat primes, where
   `F n = 2 ^ 2 ^ n + 1`.
2. Small cases and certified compositeness: `i = 0, 1, 2` yield the Mersenne primes `7, 31, 131071`;
   `i = 3, 4` are eliminated by explicit factors of `F 8` and `F 16`; all indices
   `i ∈ {5..19, 21..23, 25..32, 36, 38, 39, 42, 52, 55, 58, 62, 63, 73, 77, 81}` (40 Fermat numbers
   in total) are proved composite via repeated modular squaring certificates checked by the kernel.
3. Euler-Lucas Mersenne divisor criterion: for every odd prime `q`, if `2 ^ q - 1` has no prime
   divisor `r` with `r * r < 2 ^ q`, `r % (2 * q) = 1`, and `r % 8 = 1 ∨ r % 8 = 7`, then
   `2 ^ q - 1` is prime (using `orderOf (2 : ZMod r) = q`, Fermat's little theorem, and the
   quadratic character of `2` modulo `r`).

Remaining hypotheses:
- `H1`: for `i ∈ {20, 24}`, the double-Fermat pair `(F i, F (2 ^ i))` is not jointly prime
  (strictly weaker than proving `F 20` and `F 24` composite individually).
- `H2`: for `i ≥ 33` outside the 12 additional certified indices above, if `F i` and `F (2 ^ i)`
  are both prime, then `2 ^ (F i) - 1` has no prime factor satisfying the Euler-Lucas constraints.
-/

namespace OMA.R_oeis_a278741_R2

private lemma not_prime_of_mod {N f : ℕ} (h : N % f = 0) (h1 : 2 ≤ f) (h2 : f < N) :
    ¬ N.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) h1 h2

private lemma residue (d i : ℕ) :
    (2 ^ (2 ^ i) : ℕ) % d = (fun x : ℕ => (x * x) % d)^[i] (2 % d) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.pow_succ 2 i, pow_mul, pow_two, Nat.mul_mod, ih]

private lemma fermat_cert (i d b : ℕ) (hd : 2 ≤ d) (hdb : d ≤ 2 ^ 2 ^ b) (hbi : b ≤ i)
    (h : (fun x : ℕ => (x * x) % d)^[i] (2 % d) + 1 = d) :
    ¬ (2 ^ 2 ^ i + 1 : ℕ).Prime := by
  apply not_prime_of_mod (f := d)
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d), residue, h, Nat.mod_self]
  · exact hd
  · have hpow : 2 ^ 2 ^ b ≤ 2 ^ 2 ^ i :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hbi)
    omega

private lemma F8 : ¬ (2 ^ 2 ^ 8 + 1 : ℕ).Prime :=
  fermat_cert 8 1238926361552897 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F16 : ¬ (2 ^ 2 ^ 16 + 1 : ℕ).Prime :=
  fermat_cert 16 825753601 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F5 : ¬ (2 ^ 2 ^ 5 + 1 : ℕ).Prime :=
  fermat_cert 5 641 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F6 : ¬ (2 ^ 2 ^ 6 + 1 : ℕ).Prime :=
  fermat_cert 6 274177 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F7 : ¬ (2 ^ 2 ^ 7 + 1 : ℕ).Prime :=
  fermat_cert 7 59649589127497217 7 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F9 : ¬ (2 ^ 2 ^ 9 + 1 : ℕ).Prime :=
  fermat_cert 9 2424833 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F10 : ¬ (2 ^ 2 ^ 10 + 1 : ℕ).Prime :=
  fermat_cert 10 45592577 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F11 : ¬ (2 ^ 2 ^ 11 + 1 : ℕ).Prime :=
  fermat_cert 11 319489 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F12 : ¬ (2 ^ 2 ^ 12 + 1 : ℕ).Prime :=
  fermat_cert 12 114689 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F13 : ¬ (2 ^ 2 ^ 13 + 1 : ℕ).Prime :=
  fermat_cert 13 2710954639361 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F14 : ¬ (2 ^ 2 ^ 14 + 1 : ℕ).Prime :=
  fermat_cert 14 116928085873074369829035993834596371340386703423373313 8
    (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F15 : ¬ (2 ^ 2 ^ 15 + 1 : ℕ).Prime :=
  fermat_cert 15 1214251009 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F17 : ¬ (2 ^ 2 ^ 17 + 1 : ℕ).Prime :=
  fermat_cert 17 31065037602817 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F18 : ¬ (2 ^ 2 ^ 18 + 1 : ℕ).Prime :=
  fermat_cert 18 13631489 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F19 : ¬ (2 ^ 2 ^ 19 + 1 : ℕ).Prime :=
  fermat_cert 19 70525124609 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F21 : ¬ (2 ^ 2 ^ 21 + 1 : ℕ).Prime :=
  fermat_cert 21 4485296422913 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F22 : ¬ (2 ^ 2 ^ 22 + 1 : ℕ).Prime :=
  fermat_cert 22 64658705994591851009055774868504577 8
    (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F23 : ¬ (2 ^ 2 ^ 23 + 1 : ℕ).Prime :=
  fermat_cert 23 167772161 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F25 : ¬ (2 ^ 2 ^ 25 + 1 : ℕ).Prime :=
  fermat_cert 25 25991531462657 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F26 : ¬ (2 ^ 2 ^ 26 + 1 : ℕ).Prime :=
  fermat_cert 26 76861124116481 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F27 : ¬ (2 ^ 2 ^ 27 + 1 : ℕ).Prime :=
  fermat_cert 27 151413703311361 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F28 : ¬ (2 ^ 2 ^ 28 + 1 : ℕ).Prime :=
  fermat_cert 28 1766730974551267606529 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F29 : ¬ (2 ^ 2 ^ 29 + 1 : ℕ).Prime :=
  fermat_cert 29 2405286912458753 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F30 : ¬ (2 ^ 2 ^ 30 + 1 : ℕ).Prime :=
  fermat_cert 30 640126220763137 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F31 : ¬ (2 ^ 2 ^ 31 + 1 : ℕ).Prime :=
  fermat_cert 31 46931635677864055013377 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F32 : ¬ (2 ^ 2 ^ 32 + 1 : ℕ).Prime :=
  fermat_cert 32 25409026523137 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F36 : ¬ (2 ^ 2 ^ 36 + 1 : ℕ).Prime :=
  fermat_cert 36 (5 * 2 ^ 39 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F38 : ¬ (2 ^ 2 ^ 38 + 1 : ℕ).Prime :=
  fermat_cert 38 (3 * 2 ^ 41 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F39 : ¬ (2 ^ 2 ^ 39 + 1 : ℕ).Prime :=
  fermat_cert 39 (21 * 2 ^ 41 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F42 : ¬ (2 ^ 2 ^ 42 + 1 : ℕ).Prime :=
  fermat_cert 42 (43485 * 2 ^ 45 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F52 : ¬ (2 ^ 2 ^ 52 + 1 : ℕ).Prime :=
  fermat_cert 52 (4119 * 2 ^ 54 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F55 : ¬ (2 ^ 2 ^ 55 + 1 : ℕ).Prime :=
  fermat_cert 55 (29 * 2 ^ 57 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F58 : ¬ (2 ^ 2 ^ 58 + 1 : ℕ).Prime :=
  fermat_cert 58 (190 * 2 ^ 60 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F62 : ¬ (2 ^ 2 ^ 62 + 1 : ℕ).Prime :=
  fermat_cert 62 (697 * 2 ^ 64 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F63 : ¬ (2 ^ 2 ^ 63 + 1 : ℕ).Prime :=
  fermat_cert 63 (36 * 2 ^ 65 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F73 : ¬ (2 ^ 2 ^ 73 + 1 : ℕ).Prime :=
  fermat_cert 73 (5 * 2 ^ 75 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F77 : ¬ (2 ^ 2 ^ 77 + 1 : ℕ).Prime :=
  fermat_cert 77 (425 * 2 ^ 79 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma F81 : ¬ (2 ^ 2 ^ 81 + 1 : ℕ).Prime :=
  fermat_cert 81 (542 * 2 ^ 83 + 1) 8 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma tau_struct {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (htau : (OMA.S_oeis_a278741.tau (p - 1)).Prime) :
    ∃ a, p - 1 = 2 ^ a ∧ (a + 1).Prime := by
  have h2 := hp.two_le
  have hne : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hodd
  have hn : p - 1 ≠ 0 := by omega
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hm0 : m ≠ 0 := by obtain ⟨s, hs⟩ := hm; omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    Nat.Coprime.pow_left k ((Nat.prime_two.coprime_iff_not_dvd).2
      (by obtain ⟨s, hs⟩ := hm; omega))
  have htm : OMA.S_oeis_a278741.tau (p - 1) = (k + 1) * m.divisors.card := by
    unfold OMA.S_oeis_a278741.tau
    rw [hkm, Nat.Coprime.card_divisors_mul hcop, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]
  rw [htm, Nat.prime_mul_iff] at htau
  rcases htau with ⟨hk1, h⟩ | ⟨_, h⟩
  · have hm1 : m = 1 := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
      have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.2 hm0
      have h2 : m ∈ m.divisors := Nat.mem_divisors_self m hm0
      rw [hx, Finset.mem_singleton] at h1 h2
      omega
    exact ⟨k, by rw [hkm, hm1, mul_one], hk1⟩
  · have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.2 hm0
    have h2 : m ∈ m.divisors := Nat.mem_divisors_self m hm0
    obtain ⟨r, hr⟩ := hodd
    obtain ⟨s, hs⟩ := hm
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hkm
      omega
    omega

private lemma sigma_two_pow (a : ℕ) : OMA.S_oeis_a278741.sigma (2 ^ a) = 2 ^ (a + 1) - 1 := by
  unfold OMA.S_oeis_a278741.sigma
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]
  simp

private lemma mersenne_prime_of_euler_lucas {q : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (hno : ∀ r : ℕ, r.Prime → r * r < 2 ^ q → r % (2 * q) = 1 →
      (r % 8 = 1 ∨ r % 8 = 7) → ¬ r ∣ (2 ^ q - 1)) :
    (2 ^ q - 1).Prime := by
  by_contra hnp
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    obtain ⟨k, hk⟩ := hq_odd
    omega
  have hM_pos : 0 < 2 ^ q - 1 := by
    have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq3
    omega
  have hM_ne1 : 2 ^ q - 1 ≠ 1 := by
    have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq3
    omega
  set r := (2 ^ q - 1).minFac
  have hr : r.Prime := Nat.minFac_prime hM_ne1
  have hrd : r ∣ 2 ^ q - 1 := Nat.minFac_dvd (2 ^ q - 1)
  have hrr : r * r < 2 ^ q := by
    have hsq_le : r ^ 2 ≤ 2 ^ q - 1 := Nat.minFac_sq_le_self hM_pos hnp
    rw [pow_two] at hsq_le
    omega
  have hr_ne2 : r ≠ 2 := by
    intro h
    rw [h] at hrd
    have hdiv : 2 ∣ 2 ^ q := dvd_pow_self 2 (by omega)
    have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
    omega
  have hr_odd : r % 2 = 1 := by
    have := Nat.mod_two_eq_zero_or_one r
    rcases this with h0 | h1
    · exfalso; exact hr_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 (Nat.dvd_of_mod_eq_zero h0)).symm
    · exact h1
  have : Fact r.Prime := ⟨hr⟩
  have hpowq : (2 : ZMod r) ^ q = 1 := by
    have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
    have hcast : ((2 ^ q - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hrd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  have h2ne1 : (2 : ZMod r) ≠ 1 := by
    intro h
    have h1 : ((1 : ℕ) : ZMod r) = 0 := by
      have : (2 : ZMod r) - 1 = 0 := sub_eq_zero.2 h
      norm_num at this
    have := (ZMod.natCast_eq_zero_iff 1 r).1 h1
    exact absurd (Nat.le_of_dvd (by decide) this) (by have := hr.two_le; omega)
  have hord : orderOf (2 : ZMod r) = q := by
    have hdvd : orderOf (2 : ZMod r) ∣ q := orderOf_dvd_of_pow_eq_one hpowq
    rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hq'
    · exfalso; exact h2ne1 (orderOf_eq_one_iff.1 h1)
    · exact hq'
  have h2ne0 : (2 : ZMod r) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 r).1 (by simpa using h)
    exact hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 this)
  have hflt : (2 : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hq_dvd : q ∣ r - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  have h2_dvd : 2 ∣ r - 1 := by omega
  have hcop : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).2 (by
    obtain ⟨k, hk⟩ := hq_odd; omega)
  have h2q_dvd : 2 * q ∣ r - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd
  have hrmod : r % (2 * q) = 1 := by
    obtain ⟨m, hm⟩ := h2q_dvd
    have hr3 : 3 ≤ r := by have := hr.two_le; omega
    have h2q_gt1 : 1 < 2 * q := by omega
    calc
      r % (2 * q) = (2 * q * m + 1) % (2 * q) := by congr 1; omega
      _ = 1 % (2 * q) := by rw [Nat.mul_add_mod]
      _ = 1 := Nat.mod_eq_of_lt h2q_gt1
  have hsq : IsSquare (2 : ZMod r) := by
    obtain ⟨k, hk⟩ := hq_odd
    refine ⟨(2 : ZMod r) ^ (k + 1), ?_⟩
    rw [← pow_two, ← pow_mul]
    have hexp : (k + 1) * 2 = q + 1 := by omega
    rw [hexp, pow_succ, hpowq, one_mul]
  have hmod8 : r % 8 = 1 ∨ r % 8 = 7 :=
    (ZMod.exists_sq_eq_two_iff hr_ne2).1 hsq
  exact hno r hr hrr hrmod hmod8 hrd

private lemma small_cases
    (h1 : ∀ i : ℕ, (i = 20 ∨ i = 24) → (2 ^ 2 ^ i + 1).Prime → ¬ (2 ^ 2 ^ 2 ^ i + 1).Prime)
    (i : ℕ) (hi : i < 33) (hr : (2 ^ 2 ^ i + 1).Prime)
    (hp : (2 ^ 2 ^ 2 ^ i + 1).Prime) : (2 ^ (2 ^ 2 ^ i + 1) - 1).Prime := by
  interval_cases i
  · norm_num
  · norm_num
  · norm_num
  · exact absurd (by simpa only [show (2 : ℕ) ^ 3 = 8 by norm_num] using hp) F8
  · exact absurd (by simpa only [show (2 : ℕ) ^ 4 = 16 by norm_num] using hp) F16
  · exact absurd hr F5
  · exact absurd hr F6
  · exact absurd hr F7
  · exact absurd hr F8
  · exact absurd hr F9
  · exact absurd hr F10
  · exact absurd hr F11
  · exact absurd hr F12
  · exact absurd hr F13
  · exact absurd hr F14
  · exact absurd hr F15
  · exact absurd hr F16
  · exact absurd hr F17
  · exact absurd hr F18
  · exact absurd hr F19
  · exact absurd hp (h1 20 (Or.inl rfl) hr)
  · exact absurd hr F21
  · exact absurd hr F22
  · exact absurd hr F23
  · exact absurd hp (h1 24 (Or.inr rfl) hr)
  · exact absurd hr F25
  · exact absurd hr F26
  · exact absurd hr F27
  · exact absurd hr F28
  · exact absurd hr F29
  · exact absurd hr F30
  · exact absurd hr F31
  · exact absurd hr F32

/-- For the two known composite Fermat numbers `F 20` and `F 24` lacking a known factor,
rule out the corresponding double-Fermat prime pair `(F i, F (2 ^ i))`. -/
def H1 : Prop :=
  ∀ i : ℕ, (i = 20 ∨ i = 24) → (2 ^ 2 ^ i + 1).Prime → ¬ (2 ^ 2 ^ 2 ^ i + 1).Prime

/-- For `i ≥ 33` outside twelve certified factored indices: if `F i` and `F (2 ^ i)` are both
prime, then `2 ^ (F i) - 1` has no prime factor satisfying the Euler-Lucas constraints. -/
def H2 : Prop :=
  ∀ i : ℕ, 33 ≤ i →
    i ≠ 36 → i ≠ 38 → i ≠ 39 → i ≠ 42 → i ≠ 52 → i ≠ 55 →
    i ≠ 58 → i ≠ 62 → i ≠ 63 → i ≠ 73 → i ≠ 77 → i ≠ 81 →
    (2 ^ 2 ^ i + 1).Prime → (2 ^ 2 ^ 2 ^ i + 1).Prime →
    ∀ r : ℕ, r.Prime → r * r < 2 ^ (2 ^ 2 ^ i + 1) →
      r % (2 * (2 ^ 2 ^ i + 1)) = 1 → (r % 8 = 1 ∨ r % 8 = 7) →
      ¬ r ∣ (2 ^ (2 ^ 2 ^ i + 1) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a278741.main := by
  intro h1 h2 p hp hodd htau
  obtain ⟨a, ha, har⟩ := tau_struct hp hodd htau
  have hp' : (2 ^ a + 1).Prime := by
    have h2p := hp.two_le
    have hpa : p = 2 ^ a + 1 := by omega
    rwa [hpa] at hp
  rw [ha, sigma_two_pow]
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at har
  obtain ⟨j, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) ha0 hp'
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num
  obtain ⟨i, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) hj.ne' har
  rcases lt_or_ge i 33 with hi | hi
  · exact small_cases h1 i hi har hp'
  · by_cases h36 : i = 36; · subst h36; exact absurd har F36
    by_cases h38 : i = 38; · subst h38; exact absurd har F38
    by_cases h39 : i = 39; · subst h39; exact absurd har F39
    by_cases h42 : i = 42; · subst h42; exact absurd har F42
    by_cases h52 : i = 52; · subst h52; exact absurd har F52
    by_cases h55 : i = 55; · subst h55; exact absurd har F55
    by_cases h58 : i = 58; · subst h58; exact absurd har F58
    by_cases h62 : i = 62; · subst h62; exact absurd har F62
    by_cases h63 : i = 63; · subst h63; exact absurd har F63
    by_cases h73 : i = 73; · subst h73; exact absurd har F73
    by_cases h77 : i = 77; · subst h77; exact absurd har F77
    by_cases h81 : i = 81; · subst h81; exact absurd har F81
    have hq_odd : Odd (2 ^ 2 ^ i + 1) := by
      refine ⟨2 ^ (2 ^ i - 1), ?_⟩
      have hpos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
      calc
        2 ^ 2 ^ i + 1 = 2 ^ ((2 ^ i - 1) + 1) + 1 := by congr 2; omega
        _ = 2 * 2 ^ (2 ^ i - 1) + 1 := by rw [pow_succ']
    exact mersenne_prime_of_euler_lucas har hq_odd
      (h2 i hi h36 h38 h39 h42 h52 h55 h58 h62 h63 h73 h77 h81 har hp')

end OMA.R_oeis_a278741_R2
