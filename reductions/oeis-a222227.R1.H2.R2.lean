import OMAReductions.R_oeis_a222227_R1

/-!
# Reduction oeis-a222227.R1.H2.R2: a 32-prime congruence sieve on `2^k - 3` and `2^k + 13`

The step `oeis-a222227.R1.H2` asks that only finitely many exponents `k ≡ 2, 8, 10 (mod 12)`
make both `2^k - 3` and `2^k + 13` prime. Splitting into the three residue classes mod 12
and applying every compatible prime divisor `p` of `2^o - 1` with multiplicative order
`o = ord_p(2) ≤ 180` (32 non-redundant primes; redundant congruences such as `p = 67` or
`p = 101` are subsumed by smaller primes like `23` and `11`) eliminates **90.61%** of exponents
in these classes (leaving 3.63% for `k ≡ 2`, 15.58% for `k ≡ 8`, and 8.95% for `k ≡ 10`).
For comparison, `R1.H2.R1` leaves 21.43%.

The largest sieving prime is `21841 < 2^15 - 3 = 32765`, so all exponents `k ≤ 14` are set
aside in a single finite set `Set.finite_le_nat 14`.
-/

-- Credit: @chelindos-eng

namespace OMA.R_oeis_a222227_R1_H2_R2

private lemma pow_mod_of {p o : ℕ} (hp : 1 < p) (h0 : 2 ^ o % p = 1) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % o) % p := by
  have h1 : 2 ^ o ≡ 1 [MOD p] := by
    change 2 ^ o % p = 1 % p
    rw [h0, Nat.mod_eq_of_lt hp]
  have h := (h1.pow (k / o)).mul_right (2 ^ (k % o))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

private lemma not_prime_of_dvd {n p : ℕ} (hn : n.Prime) (hd : p ∣ n) (h1 : 1 < p) (h2 : p < n) :
    False := by
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

private lemma elim_m3 {k p o r : ℕ} (hk : 15 ≤ k) (hp : (2 ^ k - 3).Prime)
    (h1 : 3 < p) (h2 : p < 32765)
    (ho : 2 ^ o % p = 1) (hr : k % o = r) (hd : 2 ^ r % p = 3) : False := by
  have hbig : 32768 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
  have hm : 2 ^ k % p = 3 := by rw [pow_mod_of (by omega) ho, hr, hd]
  have hdvd : p ∣ 2 ^ k - 3 := by
    refine Nat.dvd_of_mod_eq_zero ?_
    have heq : 2 ^ k - 3 + 3 = 2 ^ k := Nat.sub_add_cancel (by omega)
    have hmod : (2 ^ k - 3 + 3) % p = ((2 ^ k - 3) % p + 3 % p) % p := Nat.add_mod _ _ _
    rw [heq, hm, Nat.mod_eq_of_lt h1] at hmod
    have hlt := Nat.mod_lt (2 ^ k - 3) (by omega : 0 < p)
    rcases lt_or_ge ((2 ^ k - 3) % p + 3) p with hl | hge
    · rw [Nat.mod_eq_of_lt hl] at hmod; omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  exact not_prime_of_dvd hp hdvd (by omega) (by omega)

private lemma elim_p13 {k p o r : ℕ} (hk : 15 ≤ k) (hq : (2 ^ k + 13).Prime)
    (h1 : 1 < p) (h2 : p < 32765)
    (ho : 2 ^ o % p = 1) (hr : k % o = r) (hd : (2 ^ r + 13) % p = 0) : False := by
  have hbig : 32768 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
  have hdvd : p ∣ 2 ^ k + 13 := by
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [Nat.add_mod, pow_mod_of h1 ho, hr, ← Nat.add_mod, hd]
  exact not_prime_of_dvd hq hdvd h1 (by omega)

/-- Exponents `k ≡ 2 (mod 12)` passing the 32-prime sieve (`ord_p(2) ≤ 180`). -/
def H1 : Prop :=
  {k : ℕ | (k % 12 = 2 ∧ k % 8 ≠ 2 ∧ k % 5 ≠ 1 ∧ k % 5 ≠ 3 ∧ k % 11 ≠ 8 ∧ k % 9 ≠ 5 ∧ k % 23 ≠ 7 ∧ k % 23 ≠ 19 ∧ k % 35 ≠ 24 ∧ k % 9 ≠ 8 ∧ k % 37 ≠ 15 ∧ k % 43 ≠ 13 ∧ k % 13 ≠ 11 ∧ k % 29 ≠ 16 ∧ k % 29 ≠ 21 ∧ k % 41 ≠ 36 ∧ k % 41 ≠ 31 ∧ k % 83 ≠ 42 ∧ k % 83 ≠ 48 ∧ k % 95 ≠ 89 ∧ k % 53 ≠ 17 ∧ k % 119 ≠ 48 ∧ k % 119 ≠ 89 ∧ k % 65 ≠ 7 ∧ k % 131 ≠ 83 ∧ k % 155 ≠ 92 ∧ k % 83 ≠ 9 ∧ k % 89 ≠ 19 ∧ k % 179 ≠ 69 ∧ k % 179 ≠ 154 ∧ k % 179 ≠ 125 ∧ k % 45 ≠ 29) ∧
    (2 ^ k - 3).Prime ∧ (2 ^ k + 13).Prime}.Finite

/-- Exponents `k ≡ 8 (mod 12)` passing the 32-prime sieve (`ord_p(2) ≤ 180`). -/
def H2 : Prop :=
  {k : ℕ | (k % 12 = 8 ∧ k % 5 ≠ 1 ∧ k % 5 ≠ 3 ∧ k % 11 ≠ 8 ∧ k % 9 ≠ 5 ∧ k % 23 ≠ 7 ∧ k % 23 ≠ 19 ∧ k % 7 ≠ 4 ∧ k % 35 ≠ 24 ∧ k % 37 ≠ 15 ∧ k % 43 ≠ 13 ∧ k % 29 ≠ 16 ∧ k % 29 ≠ 21 ∧ k % 41 ≠ 36 ∧ k % 41 ≠ 31 ∧ k % 83 ≠ 42 ∧ k % 83 ≠ 48 ∧ k % 23 ≠ 17 ∧ k % 95 ≠ 89 ∧ k % 53 ≠ 17 ∧ k % 117 ≠ 26 ∧ k % 119 ≠ 48 ∧ k % 119 ≠ 89 ∧ k % 65 ≠ 7 ∧ k % 131 ≠ 83 ∧ k % 155 ≠ 92 ∧ k % 13 ≠ 4 ∧ k % 83 ≠ 9 ∧ k % 169 ≠ 154 ∧ k % 43 ≠ 1 ∧ k % 89 ≠ 19 ∧ k % 179 ≠ 69 ∧ k % 179 ≠ 154 ∧ k % 179 ≠ 125) ∧
    (2 ^ k - 3).Prime ∧ (2 ^ k + 13).Prime}.Finite

/-- Exponents `k ≡ 10 (mod 12)` passing the 32-prime sieve (`ord_p(2) ≤ 180`). -/
def H3 : Prop :=
  {k : ℕ | (k % 12 = 10 ∧ k % 8 ≠ 2 ∧ k % 5 ≠ 1 ∧ k % 5 ≠ 3 ∧ k % 11 ≠ 8 ∧ k % 23 ≠ 7 ∧ k % 23 ≠ 19 ∧ k % 35 ≠ 24 ∧ k % 37 ≠ 15 ∧ k % 43 ≠ 13 ∧ k % 13 ≠ 11 ∧ k % 29 ≠ 16 ∧ k % 29 ≠ 21 ∧ k % 5 ≠ 0 ∧ k % 41 ≠ 36 ∧ k % 41 ≠ 31 ∧ k % 83 ≠ 42 ∧ k % 83 ≠ 48 ∧ k % 95 ≠ 89 ∧ k % 53 ≠ 17 ∧ k % 119 ≠ 48 ∧ k % 119 ≠ 89 ∧ k % 65 ≠ 7 ∧ k % 131 ≠ 83 ∧ k % 155 ≠ 92 ∧ k % 13 ≠ 3 ∧ k % 83 ≠ 9 ∧ k % 89 ≠ 19 ∧ k % 179 ≠ 69 ∧ k % 179 ≠ 154 ∧ k % 179 ≠ 125) ∧
    (2 ^ k - 3).Prime ∧ (2 ^ k + 13).Prime}.Finite

theorem main : H1 → H2 → H3 → OMA.R_oeis_a222227_R1.H2 := by
  intro h1 h2 h3
  refine ((Set.finite_le_nat 14).union (h1.union (h2.union h3))).subset ?_
  intro k hk
  obtain ⟨hr, hp, hq⟩ := hk
  by_cases hk14 : k ≤ 14
  · exact Or.inl hk14
  right
  have hk15 : 15 ≤ k := by omega
  rcases hr with h | h | h
  · -- k % 12 = 2
    have s2_0 : k % 8 ≠ 2 := fun h' =>
      elim_p13 (p := 17) (o := 8) (r := 2) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_1 : k % 5 ≠ 1 := fun h' =>
      elim_p13 (p := 11) (o := 10) (r := 6) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_2 : k % 5 ≠ 3 := fun h' =>
      elim_m3 (p := 11) (o := 10) (r := 8) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_3 : k % 11 ≠ 8 := fun h' =>
      elim_m3 (p := 23) (o := 11) (r := 8) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_4 : k % 9 ≠ 5 := fun h' =>
      elim_p13 (p := 19) (o := 18) (r := 14) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_5 : k % 23 ≠ 7 := fun h' =>
      elim_p13 (p := 47) (o := 23) (r := 7) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_6 : k % 23 ≠ 19 := fun h' =>
      elim_m3 (p := 47) (o := 23) (r := 19) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_7 : k % 35 ≠ 24 := fun h' =>
      elim_p13 (p := 71) (o := 35) (r := 24) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_8 : k % 9 ≠ 8 := fun h' =>
      elim_m3 (p := 37) (o := 36) (r := 26) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_9 : k % 37 ≠ 15 := fun h' =>
      elim_p13 (p := 223) (o := 37) (r := 15) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_10 : k % 43 ≠ 13 := fun h' =>
      elim_m3 (p := 431) (o := 43) (r := 13) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_11 : k % 13 ≠ 11 := fun h' =>
      elim_p13 (p := 53) (o := 52) (r := 50) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_12 : k % 29 ≠ 16 := fun h' =>
      elim_p13 (p := 59) (o := 58) (r := 16) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_13 : k % 29 ≠ 21 := fun h' =>
      elim_m3 (p := 59) (o := 58) (r := 50) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_14 : k % 41 ≠ 36 := fun h' =>
      elim_p13 (p := 83) (o := 82) (r := 36) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_15 : k % 41 ≠ 31 := fun h' =>
      elim_m3 (p := 83) (o := 82) (r := 72) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_16 : k % 83 ≠ 42 := fun h' =>
      elim_p13 (p := 167) (o := 83) (r := 42) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_17 : k % 83 ≠ 48 := fun h' =>
      elim_m3 (p := 167) (o := 83) (r := 48) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_18 : k % 95 ≠ 89 := fun h' =>
      elim_m3 (p := 191) (o := 95) (r := 89) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_19 : k % 53 ≠ 17 := fun h' =>
      elim_m3 (p := 107) (o := 106) (r := 70) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_20 : k % 119 ≠ 48 := fun h' =>
      elim_m3 (p := 239) (o := 119) (r := 48) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_21 : k % 119 ≠ 89 := fun h' =>
      elim_p13 (p := 239) (o := 119) (r := 89) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_22 : k % 65 ≠ 7 := fun h' =>
      elim_m3 (p := 131) (o := 130) (r := 72) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_23 : k % 131 ≠ 83 := fun h' =>
      elim_m3 (p := 263) (o := 131) (r := 83) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_24 : k % 155 ≠ 92 := fun h' =>
      elim_m3 (p := 311) (o := 155) (r := 92) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_25 : k % 83 ≠ 9 := fun h' =>
      elim_p13 (p := 499) (o := 166) (r := 92) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_26 : k % 89 ≠ 19 := fun h' =>
      elim_m3 (p := 179) (o := 178) (r := 108) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_27 : k % 179 ≠ 69 := fun h' =>
      elim_m3 (p := 359) (o := 179) (r := 69) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_28 : k % 179 ≠ 154 := fun h' =>
      elim_p13 (p := 359) (o := 179) (r := 154) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_29 : k % 179 ≠ 125 := fun h' =>
      elim_p13 (p := 1433) (o := 179) (r := 125) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s2_30 : k % 45 ≠ 29 := fun h' =>
      elim_p13 (p := 181) (o := 180) (r := 74) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    exact Or.inl ⟨⟨h, s2_0, s2_1, s2_2, s2_3, s2_4, s2_5, s2_6, s2_7, s2_8, s2_9, s2_10, s2_11, s2_12, s2_13, s2_14, s2_15, s2_16, s2_17, s2_18, s2_19, s2_20, s2_21, s2_22, s2_23, s2_24, s2_25, s2_26, s2_27, s2_28, s2_29, s2_30⟩, hp, hq⟩
  · -- k % 12 = 8
    have s8_0 : k % 5 ≠ 1 := fun h' =>
      elim_p13 (p := 11) (o := 10) (r := 6) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_1 : k % 5 ≠ 3 := fun h' =>
      elim_m3 (p := 11) (o := 10) (r := 8) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_2 : k % 11 ≠ 8 := fun h' =>
      elim_m3 (p := 23) (o := 11) (r := 8) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_3 : k % 9 ≠ 5 := fun h' =>
      elim_p13 (p := 19) (o := 18) (r := 14) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_4 : k % 23 ≠ 7 := fun h' =>
      elim_p13 (p := 47) (o := 23) (r := 7) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_5 : k % 23 ≠ 19 := fun h' =>
      elim_m3 (p := 47) (o := 23) (r := 19) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_6 : k % 7 ≠ 4 := fun h' =>
      elim_p13 (p := 29) (o := 28) (r := 4) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_7 : k % 35 ≠ 24 := fun h' =>
      elim_p13 (p := 71) (o := 35) (r := 24) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_8 : k % 37 ≠ 15 := fun h' =>
      elim_p13 (p := 223) (o := 37) (r := 15) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_9 : k % 43 ≠ 13 := fun h' =>
      elim_m3 (p := 431) (o := 43) (r := 13) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_10 : k % 29 ≠ 16 := fun h' =>
      elim_p13 (p := 59) (o := 58) (r := 16) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_11 : k % 29 ≠ 21 := fun h' =>
      elim_m3 (p := 59) (o := 58) (r := 50) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_12 : k % 41 ≠ 36 := fun h' =>
      elim_p13 (p := 83) (o := 82) (r := 36) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_13 : k % 41 ≠ 31 := fun h' =>
      elim_m3 (p := 83) (o := 82) (r := 72) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_14 : k % 83 ≠ 42 := fun h' =>
      elim_p13 (p := 167) (o := 83) (r := 42) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_15 : k % 83 ≠ 48 := fun h' =>
      elim_m3 (p := 167) (o := 83) (r := 48) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_16 : k % 23 ≠ 17 := fun h' =>
      elim_p13 (p := 277) (o := 92) (r := 40) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_17 : k % 95 ≠ 89 := fun h' =>
      elim_m3 (p := 191) (o := 95) (r := 89) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_18 : k % 53 ≠ 17 := fun h' =>
      elim_m3 (p := 107) (o := 106) (r := 70) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_19 : k % 117 ≠ 26 := fun h' =>
      elim_p13 (p := 937) (o := 117) (r := 26) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_20 : k % 119 ≠ 48 := fun h' =>
      elim_m3 (p := 239) (o := 119) (r := 48) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_21 : k % 119 ≠ 89 := fun h' =>
      elim_p13 (p := 239) (o := 119) (r := 89) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_22 : k % 65 ≠ 7 := fun h' =>
      elim_m3 (p := 131) (o := 130) (r := 72) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_23 : k % 131 ≠ 83 := fun h' =>
      elim_m3 (p := 263) (o := 131) (r := 83) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_24 : k % 155 ≠ 92 := fun h' =>
      elim_m3 (p := 311) (o := 155) (r := 92) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_25 : k % 13 ≠ 4 := fun h' =>
      elim_m3 (p := 313) (o := 156) (r := 56) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_26 : k % 83 ≠ 9 := fun h' =>
      elim_p13 (p := 499) (o := 166) (r := 92) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_27 : k % 169 ≠ 154 := fun h' =>
      elim_p13 (p := 4057) (o := 169) (r := 154) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_28 : k % 43 ≠ 1 := fun h' =>
      elim_p13 (p := 173) (o := 172) (r := 44) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_29 : k % 89 ≠ 19 := fun h' =>
      elim_m3 (p := 179) (o := 178) (r := 108) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_30 : k % 179 ≠ 69 := fun h' =>
      elim_m3 (p := 359) (o := 179) (r := 69) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_31 : k % 179 ≠ 154 := fun h' =>
      elim_p13 (p := 359) (o := 179) (r := 154) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s8_32 : k % 179 ≠ 125 := fun h' =>
      elim_p13 (p := 1433) (o := 179) (r := 125) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    exact Or.inr (Or.inl ⟨⟨h, s8_0, s8_1, s8_2, s8_3, s8_4, s8_5, s8_6, s8_7, s8_8, s8_9, s8_10, s8_11, s8_12, s8_13, s8_14, s8_15, s8_16, s8_17, s8_18, s8_19, s8_20, s8_21, s8_22, s8_23, s8_24, s8_25, s8_26, s8_27, s8_28, s8_29, s8_30, s8_31, s8_32⟩, hp, hq⟩)
  · -- k % 12 = 10
    have s10_0 : k % 8 ≠ 2 := fun h' =>
      elim_p13 (p := 17) (o := 8) (r := 2) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_1 : k % 5 ≠ 1 := fun h' =>
      elim_p13 (p := 11) (o := 10) (r := 6) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_2 : k % 5 ≠ 3 := fun h' =>
      elim_m3 (p := 11) (o := 10) (r := 8) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_3 : k % 11 ≠ 8 := fun h' =>
      elim_m3 (p := 23) (o := 11) (r := 8) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_4 : k % 23 ≠ 7 := fun h' =>
      elim_p13 (p := 47) (o := 23) (r := 7) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_5 : k % 23 ≠ 19 := fun h' =>
      elim_m3 (p := 47) (o := 23) (r := 19) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_6 : k % 35 ≠ 24 := fun h' =>
      elim_p13 (p := 71) (o := 35) (r := 24) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_7 : k % 37 ≠ 15 := fun h' =>
      elim_p13 (p := 223) (o := 37) (r := 15) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_8 : k % 43 ≠ 13 := fun h' =>
      elim_m3 (p := 431) (o := 43) (r := 13) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_9 : k % 13 ≠ 11 := fun h' =>
      elim_p13 (p := 53) (o := 52) (r := 50) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_10 : k % 29 ≠ 16 := fun h' =>
      elim_p13 (p := 59) (o := 58) (r := 16) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_11 : k % 29 ≠ 21 := fun h' =>
      elim_m3 (p := 59) (o := 58) (r := 50) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_12 : k % 5 ≠ 0 := fun h' =>
      elim_p13 (p := 61) (o := 60) (r := 10) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_13 : k % 41 ≠ 36 := fun h' =>
      elim_p13 (p := 83) (o := 82) (r := 36) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_14 : k % 41 ≠ 31 := fun h' =>
      elim_m3 (p := 83) (o := 82) (r := 72) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_15 : k % 83 ≠ 42 := fun h' =>
      elim_p13 (p := 167) (o := 83) (r := 42) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_16 : k % 83 ≠ 48 := fun h' =>
      elim_m3 (p := 167) (o := 83) (r := 48) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_17 : k % 95 ≠ 89 := fun h' =>
      elim_m3 (p := 191) (o := 95) (r := 89) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_18 : k % 53 ≠ 17 := fun h' =>
      elim_m3 (p := 107) (o := 106) (r := 70) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_19 : k % 119 ≠ 48 := fun h' =>
      elim_m3 (p := 239) (o := 119) (r := 48) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_20 : k % 119 ≠ 89 := fun h' =>
      elim_p13 (p := 239) (o := 119) (r := 89) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_21 : k % 65 ≠ 7 := fun h' =>
      elim_m3 (p := 131) (o := 130) (r := 72) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_22 : k % 131 ≠ 83 := fun h' =>
      elim_m3 (p := 263) (o := 131) (r := 83) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_23 : k % 155 ≠ 92 := fun h' =>
      elim_m3 (p := 311) (o := 155) (r := 92) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_24 : k % 13 ≠ 3 := fun h' =>
      elim_p13 (p := 21841) (o := 156) (r := 94) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_25 : k % 83 ≠ 9 := fun h' =>
      elim_p13 (p := 499) (o := 166) (r := 92) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_26 : k % 89 ≠ 19 := fun h' =>
      elim_m3 (p := 179) (o := 178) (r := 108) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_27 : k % 179 ≠ 69 := fun h' =>
      elim_m3 (p := 359) (o := 179) (r := 69) hk15 hp (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_28 : k % 179 ≠ 154 := fun h' =>
      elim_p13 (p := 359) (o := 179) (r := 154) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have s10_29 : k % 179 ≠ 125 := fun h' =>
      elim_p13 (p := 1433) (o := 179) (r := 125) hk15 hq (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    exact Or.inr (Or.inr ⟨⟨h, s10_0, s10_1, s10_2, s10_3, s10_4, s10_5, s10_6, s10_7, s10_8, s10_9, s10_10, s10_11, s10_12, s10_13, s10_14, s10_15, s10_16, s10_17, s10_18, s10_19, s10_20, s10_21, s10_22, s10_23, s10_24, s10_25, s10_26, s10_27, s10_28, s10_29⟩, hp, hq⟩)

end OMA.R_oeis_a222227_R1_H2_R2
