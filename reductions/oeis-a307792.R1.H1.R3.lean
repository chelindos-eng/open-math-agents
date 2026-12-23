import OMAReductions.R_oeis_a307792_R1

-- Reduction oeis-a307792.R1.H1.R3 of step oeis-a307792.R1.H1
-- Credit: @chelindos-eng
--
-- Splits the 5-free 7-smooth branch n = 2^u * 3^v * 7^w into three strictly
-- constrained families while proving completely:
-- 1. No nontrivial solution exists below 1000.
-- 2. All pure powers 3^v (v >= 1) and 7^w (w >= 1) are impossible.
-- 3. For 3-free indices (v = 0, n = 2^u * 7^w > 1), u <= 3 is impossible;
--    every remaining solution has u >= 4, (u + w) % 4 = 1, n = 80*a + 32,
--    T(n) = 100 * (2*a + 1) * (16*a + 5) + 28, and reduces via digit peeling to
--    (Nat.digits 10 ((2*a + 1) * (16*a + 5))).prod = 5*a + 2 with digits in {1,2,4,7,8}.
-- 4. For odd indices (u = 0, n = 3^v * 7^w > 1), v >= 1, w >= 1, v % 2 = 1,
--    v % 4 = w % 4, n % 200 in {21, 61, 141, 181}, T(n) % 100 in {11, 31, 71, 91},
--    all digits lie in {1, 3, 7, 9}, and peeling the last two digits leaves
--    ((T(n) / 10) % 10) * (Nat.digits 10 (T(n) / 100)).prod = n.
-- 5. For multiples of 6 (u >= 1, v >= 1), n % 40 in {6, 8, 16, 18, 28, 32, 36},
--    T(n) % 10 in {1, 6, 8} (excluding n = 2 mod 20 whose tens digit is 0 or 5),
--    no digit is 0 or 5, and w = 0 forbids digit 7.

namespace OMA.R_oeis_a307792_R1_H1_R3

private lemma list_dvd_prod {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ∣ l.prod := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h') _

private lemma digit_dvd_of_mem {m n d : ℕ} (hprod : (Nat.digits 10 m).prod = n)
    (hd : d ∈ Nat.digits 10 m) : d ∣ n :=
  hprod ▸ list_dvd_prod hd

private lemma digit_ne_zero {m n d : ℕ} (hprod : (Nat.digits 10 m).prod = n)
    (hn : n ≠ 0) (hd : d ∈ Nat.digits 10 m) : d ≠ 0 := by
  rintro rfl
  exact hn (zero_dvd_iff.mp (digit_dvd_of_mem hprod hd))

private lemma prime_not_dvd_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ p ∣ q ^ k := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

private lemma not_dvd_five (u v w : ℕ) : ¬ 5 ∣ 2 ^ u * 3 ^ v * 7 ^ w := by
  have h5 : Nat.Prime 5 := by decide
  intro h
  rcases h5.dvd_mul.mp h with h12 | h7
  · rcases h5.dvd_mul.mp h12 with h2 | h3
    · exact prime_not_dvd_pow h5 Nat.prime_two (by decide) h2
    · exact prime_not_dvd_pow h5 Nat.prime_three (by decide) h3
  · exact prime_not_dvd_pow h5 (by decide : Nat.Prime 7) (by decide) h7

private lemma not_dvd_two_37 (v w : ℕ) : ¬ 2 ∣ 3 ^ v * 7 ^ w := by
  intro h
  rcases Nat.prime_two.dvd_mul.mp h with h3 | h7
  · exact prime_not_dvd_pow Nat.prime_two Nat.prime_three (by decide) h3
  · exact prime_not_dvd_pow Nat.prime_two (by decide : Nat.Prime 7) (by decide) h7

private lemma not_dvd_three_27 (u w : ℕ) : ¬ 3 ∣ 2 ^ u * 7 ^ w := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with h2 | h7
  · exact prime_not_dvd_pow Nat.prime_three Nat.prime_two (by decide) h2
  · exact prime_not_dvd_pow Nat.prime_three (by decide : Nat.Prime 7) (by decide) h7

private lemma not_dvd_seven_23 (u v : ℕ) : ¬ 7 ∣ 2 ^ u * 3 ^ v := by
  have h7 : Nat.Prime 7 := by decide
  intro h
  rcases h7.dvd_mul.mp h with h2 | h3
  · exact prime_not_dvd_pow h7 Nat.prime_two (by decide) h2
  · exact prime_not_dvd_pow h7 Nat.prime_three (by decide) h3

private lemma digit_not_dvd {p m n d : ℕ} (hprod : (Nat.digits 10 m).prod = n)
    (hnd : ¬ p ∣ n) (hd : d ∈ Nat.digits 10 m) : ¬ p ∣ d := by
  intro hpd
  exact hnd (dvd_trans hpd (digit_dvd_of_mem hprod hd))

private lemma digits_lt_ten {m d : ℕ} (hd : d ∈ Nat.digits 10 m) : d < 10 :=
  Nat.digits_lt_base (by decide : 1 < 10) hd

private lemma last_digits_mem {m : ℕ} (hm : 10 ≤ m) :
    m % 10 ∈ Nat.digits 10 m ∧ (m / 10) % 10 ∈ Nat.digits 10 m := by
  have h1 : Nat.digits 10 m = m % 10 :: Nat.digits 10 (m / 10) :=
    Nat.digits_def' (by decide : 1 < 10) (by omega)
  have h2 : Nat.digits 10 (m / 10) = (m / 10) % 10 :: Nat.digits 10 (m / 10 / 10) :=
    Nat.digits_def' (by decide : 1 < 10) (by omega)
  rw [h1, h2]
  simp

private lemma mem_digits_div_100 {m d : ℕ} (hm : 10 ≤ m)
    (hd : d ∈ Nat.digits 10 (m / 100)) : d ∈ Nat.digits 10 m := by
  have h1 : Nat.digits 10 m = m % 10 :: Nat.digits 10 (m / 10) :=
    Nat.digits_def' (by decide : 1 < 10) (by omega)
  have h2 : Nat.digits 10 (m / 10) = (m / 10) % 10 :: Nat.digits 10 (m / 10 / 10) :=
    Nat.digits_def' (by decide : 1 < 10) (by omega)
  have hdiv : m / 10 / 10 = m / 100 := by rw [Nat.div_div_eq_div_mul]
  rw [h1, h2, hdiv]
  simp [hd]

private lemma digits_prod_two_peel {m : ℕ} (hm : 10 ≤ m) :
    (Nat.digits 10 m).prod =
      (m % 10) * ((m / 10) % 10) * (Nat.digits 10 (m / 100)).prod := by
  have h1 : Nat.digits 10 m = m % 10 :: Nat.digits 10 (m / 10) :=
    Nat.digits_def' (by decide : 1 < 10) (by omega)
  have h2 : Nat.digits 10 (m / 10) = (m / 10) % 10 :: Nat.digits 10 (m / 10 / 10) :=
    Nat.digits_def' (by decide : 1 < 10) (by omega)
  have hdiv : m / 10 / 10 = m / 100 := by rw [Nat.div_div_eq_div_mul]
  rw [h1, h2, hdiv, List.prod_cons, List.prod_cons]
  ring

private lemma two_digits_dvd_prod {m n : ℕ} (hm : 10 ≤ m)
    (hprod : (Nat.digits 10 m).prod = n) :
    (m % 10) * ((m / 10) % 10) ∣ n := by
  rw [← hprod, digits_prod_two_peel hm]
  exact dvd_mul_right _ _

private lemma tri_ge_ten {n : ℕ} (hn : 4 ≤ n) : 10 ≤ n * (n + 1) / 2 := by
  have h : 20 ≤ n * (n + 1) := by nlinarith
  omega

private lemma tri_mod_100 (n : ℕ) :
    (n * (n + 1) / 2) % 100 = ((n % 200) * (n % 200 + 1) / 2) % 100 := by
  have hdiv : n = 200 * (n / 200) + n % 200 := (Nat.div_add_mod n 200).symm
  obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self (n % 200)).two_dvd
  have hprod : n * (n + 1) =
      2 * (100 * ((n / 200) * (200 * (n / 200) + 2 * (n % 200) + 1)) + k) := by
    conv_lhs => rw [hdiv]
    have hsplit : (200 * (n / 200) + n % 200) * (200 * (n / 200) + n % 200 + 1) =
        2 * (100 * ((n / 200) * (200 * (n / 200) + 2 * (n % 200) + 1))) +
          (n % 200) * (n % 200 + 1) := by ring
    rw [hsplit, hk]
    ring
  rw [hprod, hk, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_add_mod]

private lemma pow_mod_period {a p M : ℕ} (_hp : 0 < p) (ha : a ^ p % M = 1 % M) (k : ℕ) :
    a ^ k % M = a ^ (k % p) % M := by
  have h : a ^ k = (a ^ p) ^ (k / p) * a ^ (k % p) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h, Nat.mul_mod, Nat.pow_mod, ha, ← Nat.pow_mod, one_pow, ← Nat.mul_mod, one_mul]

private lemma pow_two_mod_200_ge3 {u : ℕ} (hu : 3 ≤ u) :
    2 ^ u % 200 = 2 ^ (3 + (u - 3) % 20) % 200 := by
  have hsub : u = 3 + (u - 3) := by omega
  have hper : 2 ^ (u - 3) % 25 = 2 ^ ((u - 3) % 20) % 25 :=
    pow_mod_period (by decide : 0 < 20) (by decide : 2 ^ 20 % 25 = 1 % 25) (u - 3)
  have hmul : (8 * 2 ^ (u - 3)) % (8 * 25) = (8 * 2 ^ ((u - 3) % 20)) % (8 * 25) := by
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hper]
  conv_lhs => rw [hsub, pow_add]
  rw [pow_add]
  simpa only [show (2 : ℕ) ^ 3 = 8 by decide, show 8 * 25 = 200 by decide] using hmul

private lemma pow_three_mod_200 (v : ℕ) : 3 ^ v % 200 = 3 ^ (v % 20) % 200 :=
  pow_mod_period (by decide : 0 < 20) (by decide : 3 ^ 20 % 200 = 1 % 200) v

private lemma pow_seven_mod_200 (w : ℕ) : 7 ^ w % 200 = 7 ^ (w % 4) % 200 :=
  pow_mod_period (by decide : 0 < 4) (by decide : 7 ^ 4 % 200 = 1 % 200) w

private lemma pow_two_mod_5 (k : ℕ) : 2 ^ k % 5 = 2 ^ (k % 4) % 5 :=
  pow_mod_period (by decide : 0 < 4) (by decide : 2 ^ 4 % 5 = 1 % 5) k

private lemma pow_seven_mod_5 (k : ℕ) : 7 ^ k % 5 = 2 ^ (k % 4) % 5 := by
  have h : 7 ^ k % 5 = 2 ^ k % 5 := by rw [Nat.pow_mod, Nat.pow_mod]
  rw [h, pow_two_mod_5]

private lemma small_check_1000 : ∀ n : Fin 1000, 1 < n.val → n.val ≠ 5 →
    (Nat.digits 10 (n.val * (n.val + 1) / 2)).prod ≠ n.val := by
  intro ⟨n, hn⟩ h1 h5
  have aux : ∀ b : ℕ, b < 10 → ∀ k : Fin 100,
      let m := 100 * b + k.val
      1 < m → m ≠ 5 → (Nat.digits 10 (m * (m + 1) / 2)).prod ≠ m := by
    intro b hb
    interval_cases b <;> decide
  have hq : n / 100 < 10 := by omega
  have hr : n % 100 < 100 := Nat.mod_lt _ (by decide)
  have h := aux (n / 100) hq ⟨n % 100, hr⟩
  dsimp only at h
  have heq : 100 * (n / 100) + n % 100 = n := Nat.div_add_mod n 100
  rw [heq] at h
  exact h h1 h5

private lemma ge_1000_of_sol {n : ℕ} (h1 : 1 < n) (h5 : ¬ 5 ∣ n)
    (hprod : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : 1000 ≤ n := by
  by_contra hlt
  have hne5 : n ≠ 5 := by rintro rfl; exact h5 (dvd_refl 5)
  exact small_check_1000 ⟨n, by omega⟩ h1 hne5 hprod

private lemma not_two_pow_succ_dvd_mul_odd (u m : ℕ) (hm : ¬ 2 ∣ m) :
    ¬ 2 ^ (u + 1) ∣ 2 ^ u * m := by
  intro h
  rw [pow_succ] at h
  exact hm ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ u)).mp h)

private lemma v0_u_lt_4_check :
    ∀ u : Fin 4, ∀ w : Fin 4,
      let r := (2 ^ u.val * 7 ^ w.val) % 200
      let t := (r * (r + 1) / 2) % 100
      let d0 := t % 10
      let d1 := (t / 10) % 10
      d0 ≠ 0 → d0 ≠ 5 → d0 % 3 ≠ 0 →
      d1 ≠ 0 → d1 ≠ 5 → d1 % 3 ≠ 0 →
      (d0 * d1) % 2 ^ (u.val + 1) = 0 := by
  intro ⟨u, hu⟩ ⟨w, hw⟩
  interval_cases u <;> interval_cases w <;> (dsimp only; decide)

private lemma pow_two_mod_200_ge4 {u : ℕ} (hu : 4 ≤ u) :
    2 ^ u % 200 = 2 ^ (4 + (u - 4) % 20) % 200 := by
  have hper : 2 ^ (u - 4) % 25 = 2 ^ ((u - 4) % 20) % 25 :=
    pow_mod_period (by decide : 0 < 20) (by decide : 2 ^ 20 % 25 = 1 % 25) (u - 4)
  have hmul : (8 * (2 * 2 ^ (u - 4))) % (8 * 25) = (8 * (2 * 2 ^ ((u - 4) % 20))) % (8 * 25) := by
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    congr 1
    rw [Nat.mul_mod, hper, ← Nat.mul_mod]
  have h1 : u = 4 + (u - 4) := by omega
  conv_lhs => rw [h1, pow_add]
  rw [pow_add]
  simpa only [show (2 : ℕ) ^ 4 = 8 * 2 by decide, mul_assoc, show 8 * 25 = 200 by decide] using hmul

private lemma v0_u_ge_4_check :
    ∀ i : Fin 20, ∀ w : Fin 4,
      let r := (2 ^ (4 + i.val) * 7 ^ w.val) % 200
      let t := (r * (r + 1) / 2) % 100
      let d0 := t % 10
      let d1 := (t / 10) % 10
      d0 ≠ 0 → d0 ≠ 5 → d0 % 3 ≠ 0 →
      d1 ≠ 0 → d1 ≠ 5 → d1 % 3 ≠ 0 →
      r % 40 = 32 ∧ t = 28 := by
  decide

private lemma v0_mod_5_check :
    ∀ a : Fin 4, ∀ b : Fin 4,
      (2 ^ a.val * 2 ^ b.val) % 5 = 2 → (a.val + b.val) % 4 = 1 := by
  decide

private lemma digit_in_27 {d : ℕ} (hlt : d < 10) (h0 : d ≠ 0) (h5 : d ≠ 5) (h3 : d % 3 ≠ 0) :
    d ∈ ([1, 2, 4, 7, 8] : List ℕ) := by
  interval_cases d <;> simp_all

private lemma digit_in_37 {d : ℕ} (hlt : d < 10) (h0 : d ≠ 0) (h5 : d ≠ 5) (h2 : d % 2 ≠ 0) :
    d ∈ ([1, 3, 7, 9] : List ℕ) := by
  interval_cases d <;> simp_all

private lemma u0_mod_200_check :
    ∀ v : Fin 20, ∀ w : Fin 4,
      let r := (3 ^ v.val * 7 ^ w.val) % 200
      let t := (r * (r + 1) / 2) % 100
      let d0 := t % 10
      let d1 := (t / 10) % 10
      d0 ≠ 0 → d0 ≠ 5 → d0 % 2 ≠ 0 →
      d1 ≠ 0 → d1 ≠ 5 → d1 % 2 ≠ 0 →
      v.val % 2 = 1 ∧ v.val % 4 = w.val % 4 ∧
      r ∈ ([21, 61, 141, 181] : List ℕ) ∧
      t ∈ ([11, 31, 71, 91] : List ℕ) := by
  decide

private lemma h3_mod_40_lt3_check :
    ∀ u : Fin 3, ∀ j : Fin 20, ∀ w : Fin 4,
      let r := (2 ^ u.val * 3 ^ (1 + j.val) * 7 ^ w.val) % 200
      let t := (r * (r + 1) / 2) % 100
      let d0 := t % 10
      let d1 := (t / 10) % 10
      1 ≤ u.val →
      d0 ≠ 0 → d0 ≠ 5 →
      d1 ≠ 0 → d1 ≠ 5 →
      (d0 * d1) % 2 ^ (u.val + 1) ≠ 0 →
      r % 40 ∈ ([6, 8, 16, 18, 28, 32, 36] : List ℕ) ∧
      t % 10 ∈ ([1, 6, 8] : List ℕ) := by
  decide

private lemma h3_mod_40_ge3_check :
    ∀ i : Fin 20, ∀ j : Fin 20, ∀ w : Fin 4,
      let r := (2 ^ (3 + i.val) * 3 ^ (1 + j.val) * 7 ^ w.val) % 200
      let t := (r * (r + 1) / 2) % 100
      let d0 := t % 10
      let d1 := (t / 10) % 10
      d0 ≠ 0 → d0 ≠ 5 →
      d1 ≠ 0 → d1 ≠ 5 →
      r % 40 ∈ ([6, 8, 16, 18, 28, 32, 36] : List ℕ) ∧
      t % 10 ∈ ([1, 6, 8] : List ℕ) := by
  decide

/-- 3-free branch (`v = 0`): forces `u ≥ 4`, `(u + w) % 4 = 1`, `n = 80*a + 32 ≥ 1000`,
and after peeling the trailing digits `28` of `T(n)`, asks for a solution to
`(Nat.digits 10 ((2*a + 1)*(16*a + 5))).prod = 5*a + 2` with all digits in `{1, 2, 4, 7, 8}`. -/
def H1 : Prop :=
  ∀ u w a : ℕ,
    2 ^ (u + 4) * 7 ^ w = 80 * a + 32 →
    (u + w) % 4 = 1 →
    1000 ≤ 80 * a + 32 →
    (∀ d ∈ Nat.digits 10 ((2 * a + 1) * (16 * a + 5)),
      d ∈ ([1, 2, 4, 7, 8] : List ℕ)) →
    (Nat.digits 10 ((2 * a + 1) * (16 * a + 5))).prod ≠ 5 * a + 2

/-- Odd branch (`u = 0`): forces `v, w ≥ 1`, `v % 2 = 1`, `v % 4 = w % 4`,
`n % 200 ∈ {21, 61, 141, 181}`, `T(n) % 100 ∈ {11, 31, 71, 91}`, all digits in `{1, 3, 7, 9}`,
and the peeled digit product `((T(n) / 10) % 10) * (Nat.digits 10 (T(n) / 100)).prod = n`. -/
def H2 : Prop :=
  ∀ v w : ℕ, let n := 3 ^ (v + 1) * 7 ^ (w + 1)
    1000 ≤ n →
    (v + 1) % 2 = 1 →
    (v + 1) % 4 = (w + 1) % 4 →
    n % 200 ∈ ([21, 61, 141, 181] : List ℕ) →
    (n * (n + 1) / 2) % 100 ∈ ([11, 31, 71, 91] : List ℕ) →
    (∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d ∈ ([1, 3, 7, 9] : List ℕ)) →
    (((n * (n + 1) / 2) / 10) % 10) * (Nat.digits 10 ((n * (n + 1) / 2) / 100)).prod ≠ n

/-- Multiples of 6 (`u ≥ 1, v ≥ 1`): forces `n ≥ 1000`,
`n % 40 ∈ {6, 8, 16, 18, 28, 32, 36}`, `T(n) % 10 ∈ {1, 6, 8}`,
no digit is `0` or `5`, and `w = 0` forbids digit `7`. -/
def H3 : Prop :=
  ∀ u v w : ℕ, let n := 2 ^ (u + 1) * 3 ^ (v + 1) * 7 ^ w
    1000 ≤ n →
    n % 40 ∈ ([6, 8, 16, 18, 28, 32, 36] : List ℕ) →
    (n * (n + 1) / 2) % 10 ∈ ([1, 6, 8] : List ℕ) →
    (∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d ≠ 0 ∧ d ≠ 5) →
    (w = 0 → ∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d ≠ 7) →
    (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a307792_R1.H1 := by
  intro h1 h2 h3 u v w
  dsimp only
  intro hprod
  by_cases h_one : 2 ^ u * 3 ^ v * 7 ^ w = 1
  · exact h_one
  have hn_pos : 0 < 2 ^ u * 3 ^ v * 7 ^ w := by positivity
  have hn5 : ¬ 5 ∣ 2 ^ u * 3 ^ v * 7 ^ w := not_dvd_five u v w
  have hge1000 : 1000 ≤ 2 ^ u * 3 ^ v * 7 ^ w := ge_1000_of_sol (by omega) hn5 hprod
  have hm10 : 10 ≤ (2 ^ u * 3 ^ v * 7 ^ w) * (2 ^ u * 3 ^ v * 7 ^ w + 1) / 2 :=
    tri_ge_ten (by omega)
  have ⟨hd0_mem, hd1_mem⟩ := last_digits_mem hm10
  have hd0_ne0 : ((2 ^ u * 3 ^ v * 7 ^ w) * (2 ^ u * 3 ^ v * 7 ^ w + 1) / 2) % 10 ≠ 0 :=
    digit_ne_zero hprod (by omega) hd0_mem
  have hd1_ne0 : (((2 ^ u * 3 ^ v * 7 ^ w) * (2 ^ u * 3 ^ v * 7 ^ w + 1) / 2) / 10) % 10 ≠ 0 :=
    digit_ne_zero hprod (by omega) hd1_mem
  have hd0_n5 : ¬ 5 ∣ ((2 ^ u * 3 ^ v * 7 ^ w) * (2 ^ u * 3 ^ v * 7 ^ w + 1) / 2) % 10 :=
    digit_not_dvd hprod hn5 hd0_mem
  have hd1_n5 : ¬ 5 ∣ (((2 ^ u * 3 ^ v * 7 ^ w) * (2 ^ u * 3 ^ v * 7 ^ w + 1) / 2) / 10) % 10 :=
    digit_not_dvd hprod hn5 hd1_mem
  have hd0_ne5 : ((2 ^ u * 3 ^ v * 7 ^ w) * (2 ^ u * 3 ^ v * 7 ^ w + 1) / 2) % 10 ≠ 5 := by omega
  have hd1_ne5 : (((2 ^ u * 3 ^ v * 7 ^ w) * (2 ^ u * 3 ^ v * 7 ^ w + 1) / 2) / 10) % 10 ≠ 5 := by
    omega
  cases u with
  | zero =>
    -- Odd branch: n = 3^v * 7^w
    simp only [pow_zero, one_mul] at hprod h_one hge1000 hm10 hd0_mem hd1_mem hd0_ne0 hd1_ne0 hd0_ne5 hd1_ne5
    have hn2 : ¬ 2 ∣ 3 ^ v * 7 ^ w := not_dvd_two_37 v w
    have hd0_n2 : ¬ 2 ∣ ((3 ^ v * 7 ^ w) * (3 ^ v * 7 ^ w + 1) / 2) % 10 :=
      digit_not_dvd hprod hn2 hd0_mem
    have hd1_n2 : ¬ 2 ∣ (((3 ^ v * 7 ^ w) * (3 ^ v * 7 ^ w + 1) / 2) / 10) % 10 :=
      digit_not_dvd hprod hn2 hd1_mem
    have hmod10 : ∀ x : ℕ, x % 10 = (x % 100) % 10 := fun x => by omega
    have hdiv10 : ∀ x : ℕ, (x / 10) % 10 = ((x % 100) / 10) % 10 := fun x => by omega
    have hn_mod : (3 ^ v * 7 ^ w) % 200 = (3 ^ (v % 20) * 7 ^ (w % 4)) % 200 := by
      rw [Nat.mul_mod, pow_three_mod_200, pow_seven_mod_200, ← Nat.mul_mod]
    have ht_mod : ((3 ^ v * 7 ^ w) * (3 ^ v * 7 ^ w + 1) / 2) % 100 =
        (((3 ^ (v % 20) * 7 ^ (w % 4)) % 200) *
          ((3 ^ (v % 20) * 7 ^ (w % 4)) % 200 + 1) / 2) % 100 := by
      rw [tri_mod_100, hn_mod]
    have hchk := u0_mod_200_check ⟨v % 20, Nat.mod_lt _ (by decide)⟩
      ⟨w % 4, Nat.mod_lt _ (by decide)⟩
      (by dsimp only; rw [← ht_mod, ← hmod10]; exact hd0_ne0)
      (by dsimp only; rw [← ht_mod, ← hmod10]; exact hd0_ne5)
      (by dsimp only; rw [← ht_mod, ← hmod10]; exact fun h => hd0_n2 (Nat.dvd_of_mod_eq_zero h))
      (by dsimp only; rw [← ht_mod, ← hdiv10]; exact hd1_ne0)
      (by dsimp only; rw [← ht_mod, ← hdiv10]; exact hd1_ne5)
      (by dsimp only; rw [← ht_mod, ← hdiv10]; exact fun h => hd1_n2 (Nat.dvd_of_mod_eq_zero h))
    dsimp only at hchk
    obtain ⟨hv_odd, hvw, hrmem, htmem⟩ := hchk
    have hv_mod : v % 2 = 1 := by omega
    have hvw_mod : v % 4 = w % 4 := by omega
    have hv_pos : 1 ≤ v := by omega
    have hw_pos : 1 ≤ w := by omega
    obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le' hv_pos
    obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le' hw_pos
    have hpeel :
        (((3 ^ (v' + 1) * 7 ^ (w' + 1)) * (3 ^ (v' + 1) * 7 ^ (w' + 1) + 1) / 2) / 10) % 10 *
        (Nat.digits 10 (((3 ^ (v' + 1) * 7 ^ (w' + 1)) *
          (3 ^ (v' + 1) * 7 ^ (w' + 1) + 1) / 2) / 100)).prod =
        3 ^ (v' + 1) * 7 ^ (w' + 1) := by
      have hp := digits_prod_two_peel hm10
      have hunit :
          ((3 ^ (v' + 1) * 7 ^ (w' + 1)) * (3 ^ (v' + 1) * 7 ^ (w' + 1) + 1) / 2) % 10 = 1 := by
        rw [show ((3 ^ (v' + 1) * 7 ^ (w' + 1)) * (3 ^ (v' + 1) * 7 ^ (w' + 1) + 1) / 2) % 10 =
          (((3 ^ (v' + 1) * 7 ^ (w' + 1)) * (3 ^ (v' + 1) * 7 ^ (w' + 1) + 1) / 2) % 100) % 10
          by omega, ht_mod]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htmem
        rcases htmem with h | h | h | h <;> rw [h]
      rw [hp, hunit, one_mul] at hprod
      exact hprod
    have hall : ∀ d ∈ Nat.digits 10
        ((3 ^ (v' + 1) * 7 ^ (w' + 1)) * (3 ^ (v' + 1) * 7 ^ (w' + 1) + 1) / 2),
        d ∈ ([1, 3, 7, 9] : List ℕ) := by
      intro d hd
      have hlt := digits_lt_ten hd
      have h0 : d ≠ 0 := digit_ne_zero hprod (by omega) hd
      have h5d : ¬ 5 ∣ d := digit_not_dvd hprod (by simpa using hn5) hd
      have h2d : ¬ 2 ∣ d := digit_not_dvd hprod hn2 hd
      exact digit_in_37 hlt h0 (by omega) (by omega)
    exact (h2 v' w' hge1000 hv_mod hvw_mod (hn_mod ▸ hrmem) (ht_mod ▸ htmem) hall hpeel).elim
  | succ u' =>
    cases v with
    | zero =>
      -- 3-free branch: n = 2^(u'+1) * 7^w
      simp only [pow_zero, mul_one] at hprod h_one hge1000 hm10 hd0_mem hd1_mem hd0_ne0 hd1_ne0 hd0_ne5 hd1_ne5
      have hn3 : ¬ 3 ∣ 2 ^ (u' + 1) * 7 ^ w := not_dvd_three_27 (u' + 1) w
      have hd0_n3 : ¬ 3 ∣ ((2 ^ (u' + 1) * 7 ^ w) * (2 ^ (u' + 1) * 7 ^ w + 1) / 2) % 10 :=
        digit_not_dvd hprod hn3 hd0_mem
      have hd1_n3 : ¬ 3 ∣ (((2 ^ (u' + 1) * 7 ^ w) * (2 ^ (u' + 1) * 7 ^ w + 1) / 2) / 10) % 10 :=
        digit_not_dvd hprod hn3 hd1_mem
      have hmod10 : ∀ x : ℕ, x % 10 = (x % 100) % 10 := fun x => by omega
      have hdiv10 : ∀ x : ℕ, (x / 10) % 10 = ((x % 100) / 10) % 10 := fun x => by omega
      have hu_ge4_and_mod :
          4 ≤ u' + 1 ∧
          (2 ^ (u' + 1) * 7 ^ w) % 40 = 32 ∧
          ((2 ^ (u' + 1) * 7 ^ w) * (2 ^ (u' + 1) * 7 ^ w + 1) / 2) % 100 = 28 := by
        by_cases hlt4 : u' + 1 < 4
        · exfalso
          have hn_mod : (2 ^ (u' + 1) * 7 ^ w) % 200 = (2 ^ (u' + 1) * 7 ^ (w % 4)) % 200 := by
            rw [Nat.mul_mod, pow_seven_mod_200, ← Nat.mul_mod]
          have ht_mod : ((2 ^ (u' + 1) * 7 ^ w) * (2 ^ (u' + 1) * 7 ^ w + 1) / 2) % 100 =
              (((2 ^ (u' + 1) * 7 ^ (w % 4)) % 200) *
                ((2 ^ (u' + 1) * 7 ^ (w % 4)) % 200 + 1) / 2) % 100 := by
            rw [tri_mod_100, hn_mod]
          have hdvd_bad := v0_u_lt_4_check ⟨u' + 1, hlt4⟩ ⟨w % 4, Nat.mod_lt _ (by decide)⟩
            (by dsimp only; rw [← ht_mod, ← hmod10]; exact hd0_ne0)
            (by dsimp only; rw [← ht_mod, ← hmod10]; exact hd0_ne5)
            (by dsimp only; rw [← ht_mod, ← hmod10]; exact fun h => hd0_n3 (Nat.dvd_of_mod_eq_zero h))
            (by dsimp only; rw [← ht_mod, ← hdiv10]; exact hd1_ne0)
            (by dsimp only; rw [← ht_mod, ← hdiv10]; exact hd1_ne5)
            (by dsimp only; rw [← ht_mod, ← hdiv10]; exact fun h => hd1_n3 (Nat.dvd_of_mod_eq_zero h))
          dsimp only at hdvd_bad
          have hdvd_prod := two_digits_dvd_prod hm10 hprod
          have heq_mul :
              (((2 ^ (u' + 1) * 7 ^ w) * (2 ^ (u' + 1) * 7 ^ w + 1) / 2) % 10) *
              ((((2 ^ (u' + 1) * 7 ^ w) * (2 ^ (u' + 1) * 7 ^ w + 1) / 2) / 10) % 10) =
              ((((2 ^ (u' + 1) * 7 ^ (w % 4)) % 200) *
                ((2 ^ (u' + 1) * 7 ^ (w % 4)) % 200 + 1) / 2) % 100 % 10) *
              ((((2 ^ (u' + 1) * 7 ^ (w % 4)) % 200) *
                ((2 ^ (u' + 1) * 7 ^ (w % 4)) % 200 + 1) / 2) % 100 / 10 % 10) := by
            congr 1
            · rw [hmod10, ht_mod]
            · rw [hdiv10, ht_mod]
          rw [heq_mul] at hdvd_prod
          exact not_two_pow_succ_dvd_mul_odd (u' + 1) (7 ^ w)
            (prime_not_dvd_pow Nat.prime_two (by decide : Nat.Prime 7) (by decide))
            (dvd_trans (Nat.dvd_of_mod_eq_zero hdvd_bad) hdvd_prod)
        · have hge4 : 4 ≤ u' + 1 := by omega
          have hn_mod : (2 ^ (u' + 1) * 7 ^ w) % 200 =
              (2 ^ (4 + (u' + 1 - 4) % 20) * 7 ^ (w % 4)) % 200 := by
            rw [Nat.mul_mod, pow_two_mod_200_ge4 hge4, pow_seven_mod_200, ← Nat.mul_mod]
          have ht_mod : ((2 ^ (u' + 1) * 7 ^ w) * (2 ^ (u' + 1) * 7 ^ w + 1) / 2) % 100 =
              (((2 ^ (4 + (u' + 1 - 4) % 20) * 7 ^ (w % 4)) % 200) *
                ((2 ^ (4 + (u' + 1 - 4) % 20) * 7 ^ (w % 4)) % 200 + 1) / 2) % 100 := by
            rw [tri_mod_100, hn_mod]
          have hchk := v0_u_ge_4_check ⟨(u' + 1 - 4) % 20, Nat.mod_lt _ (by decide)⟩
            ⟨w % 4, Nat.mod_lt _ (by decide)⟩
            (by dsimp only; rw [← ht_mod, ← hmod10]; exact hd0_ne0)
            (by dsimp only; rw [← ht_mod, ← hmod10]; exact hd0_ne5)
            (by dsimp only; rw [← ht_mod, ← hmod10]; exact fun h => hd0_n3 (Nat.dvd_of_mod_eq_zero h))
            (by dsimp only; rw [← ht_mod, ← hdiv10]; exact hd1_ne0)
            (by dsimp only; rw [← ht_mod, ← hdiv10]; exact hd1_ne5)
            (by dsimp only; rw [← ht_mod, ← hdiv10]; exact fun h => hd1_n3 (Nat.dvd_of_mod_eq_zero h))
          dsimp only at hchk
          refine ⟨hge4, ?_, ht_mod.trans hchk.2⟩
          rw [show (2 ^ (u' + 1) * 7 ^ w) % 40 = ((2 ^ (u' + 1) * 7 ^ w) % 200) % 40 by omega,
            hn_mod, hchk.1]
      obtain ⟨hu4, hmod40, ht28⟩ := hu_ge4_and_mod
      obtain ⟨u0, hu0⟩ := Nat.exists_eq_add_of_le' hu4
      have hmod40' : (2 ^ (u0 + 4) * 7 ^ w) % 40 = 32 := by rwa [← hu0]
      have h16 : 16 ∣ 2 ^ (u0 + 4) * 7 ^ w := ⟨2 ^ u0 * 7 ^ w, by ring⟩
      have ha_eq : ∃ a : ℕ, 2 ^ (u0 + 4) * 7 ^ w = 80 * a + 32 := by
        obtain ⟨k, hk⟩ := h16
        refine ⟨k / 5, by omega⟩
      obtain ⟨a, ha⟩ := ha_eq
      have h5eq : (2 ^ (u0 % 4) * 2 ^ (w % 4)) % 5 = 2 := by
        have hmod5 : (2 ^ (u0 + 4) * 7 ^ w) % 5 = 2 := by omega
        rw [Nat.mul_mod, pow_two_mod_5, pow_seven_mod_5, show (u0 + 4) % 4 = u0 % 4 by omega,
          ← Nat.mul_mod] at hmod5
        exact hmod5
      have huw4 : (u0 + w) % 4 = 1 := by
        have := v0_mod_5_check ⟨u0 % 4, Nat.mod_lt _ (by decide)⟩
          ⟨w % 4, Nat.mod_lt _ (by decide)⟩ h5eq
        dsimp only at this
        omega
      have htri_id : (80 * a + 32) * (80 * a + 32 + 1) / 2 = 100 * ((2 * a + 1) * (16 * a + 5)) + 28 := by
        have : (80 * a + 32) * (80 * a + 32 + 1) =
            2 * (100 * ((2 * a + 1) * (16 * a + 5)) + 28) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      have hq_div : ((80 * a + 32) * (80 * a + 32 + 1) / 2) / 100 = (2 * a + 1) * (16 * a + 5) := by
        rw [htri_id]; omega
      have hpeel : (Nat.digits 10 ((2 * a + 1) * (16 * a + 5))).prod = 5 * a + 2 := by
        have hprod' : (Nat.digits 10 ((80 * a + 32) * (80 * a + 32 + 1) / 2)).prod = 80 * a + 32 := by
          simpa [← ha, ← hu0] using hprod
        have hm10' : 10 ≤ (80 * a + 32) * (80 * a + 32 + 1) / 2 := by rw [htri_id]; omega
        rw [digits_prod_two_peel hm10', hq_div, htri_id] at hprod'
        have h16 : (100 * ((2 * a + 1) * (16 * a + 5)) + 28) % 10 *
            ((100 * ((2 * a + 1) * (16 * a + 5)) + 28) / 10 % 10) = 16 := by
          rw [show (100 * ((2 * a + 1) * (16 * a + 5)) + 28) % 10 = 8 by omega,
              show (100 * ((2 * a + 1) * (16 * a + 5)) + 28) / 10 % 10 = 2 by omega]
        rw [h16] at hprod'
        omega
      have hall : ∀ d ∈ Nat.digits 10 ((2 * a + 1) * (16 * a + 5)),
          d ∈ ([1, 2, 4, 7, 8] : List ℕ) := by
        intro d hd
        have hm10' : 10 ≤ (80 * a + 32) * (80 * a + 32 + 1) / 2 := by rw [htri_id]; omega
        have hd_m : d ∈ Nat.digits 10 ((80 * a + 32) * (80 * a + 32 + 1) / 2) :=
          mem_digits_div_100 hm10' (hq_div ▸ hd)
        have hprod' : (Nat.digits 10 ((80 * a + 32) * (80 * a + 32 + 1) / 2)).prod = 80 * a + 32 := by
          simpa [← ha, ← hu0] using hprod
        have hlt := digits_lt_ten hd_m
        have h0 : d ≠ 0 := digit_ne_zero hprod' (by omega) hd_m
        have h5d : ¬ 5 ∣ d := digit_not_dvd hprod' (by rw [← ha, ← hu0]; simpa using hn5) hd_m
        have h3d : ¬ 3 ∣ d := digit_not_dvd hprod' (by rw [← ha, ← hu0]; exact hn3) hd_m
        exact digit_in_27 hlt h0 (by omega) (by omega)
      have hge' : 1000 ≤ 80 * a + 32 := by rwa [← ha, ← hu0]
      exact (h1 u0 w a ha huw4 hge' hall hpeel).elim
    | succ v' =>
      -- Multiples of 6: n = 2^(u'+1) * 3^(v'+1) * 7^w
      have pow_three_succ_mod : 3 ^ (v' + 1) % 200 = 3 ^ (1 + v' % 20) % 200 := by
        rw [pow_succ, Nat.mul_mod, pow_three_mod_200, ← Nat.mul_mod,
          show 1 + v' % 20 = v' % 20 + 1 by omega, pow_succ]
      have hmod :
          (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) % 40 ∈ ([6, 8, 16, 18, 28, 32, 36] : List ℕ) ∧
          ((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) *
            (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w + 1) / 2) % 10 ∈ ([1, 6, 8] : List ℕ) := by
        by_cases hlt3 : u' + 1 < 3
        · have hn_mod : (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) % 200 =
              (2 ^ (u' + 1) * 3 ^ (1 + v' % 20) * 7 ^ (w % 4)) % 200 := by
            have h3m : 3 ^ (v' + 1) ≡ 3 ^ (1 + v' % 20) [MOD 200] := pow_three_succ_mod
            have h7m : 7 ^ w ≡ 7 ^ (w % 4) [MOD 200] := pow_seven_mod_200 w
            exact (Nat.ModEq.mul (Nat.ModEq.mul rfl h3m) h7m)
          have ht_mod : ((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) *
              (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w + 1) / 2) % 100 =
              (((2 ^ (u' + 1) * 3 ^ (1 + v' % 20) * 7 ^ (w % 4)) % 200) *
                ((2 ^ (u' + 1) * 3 ^ (1 + v' % 20) * 7 ^ (w % 4)) % 200 + 1) / 2) % 100 := by
            rw [tri_mod_100, hn_mod]
          let r := (2 ^ (u' + 1) * 3 ^ (1 + v' % 20) * 7 ^ (w % 4)) % 200
          let t := (r * (r + 1) / 2) % 100
          have hmod10 : ∀ x : ℕ, x % 10 = (x % 100) % 10 := fun x => by omega
          have hdiv10 : ∀ x : ℕ, (x / 10) % 10 = ((x % 100) / 10) % 10 := fun x => by omega
          have hndvd_mod : ((t % 10) * ((t / 10) % 10)) % 2 ^ (u' + 1 + 1) ≠ 0 := by
            intro h0
            have hdvd_prod := two_digits_dvd_prod hm10 hprod
            have heq_mul :
                (((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) *
                  (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w + 1) / 2) % 10) *
                ((((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) *
                  (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w + 1) / 2) / 10) % 10) =
                (t % 10) * ((t / 10) % 10) := by
              congr 1
              · rw [hmod10, ht_mod]
              · rw [hdiv10, ht_mod]
            rw [heq_mul] at hdvd_prod
            have hassoc : 2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w =
                2 ^ (u' + 1) * (3 ^ (v' + 1) * 7 ^ w) := by ring
            rw [hassoc] at hdvd_prod
            exact not_two_pow_succ_dvd_mul_odd (u' + 1) (3 ^ (v' + 1) * 7 ^ w)
              (not_dvd_two_37 (v' + 1) w) (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd_prod)
          have hchk := h3_mod_40_lt3_check ⟨u' + 1, hlt3⟩ ⟨v' % 20, Nat.mod_lt _ (by decide)⟩
            ⟨w % 4, Nat.mod_lt _ (by decide)⟩ (Nat.succ_pos u')
            (by dsimp only; rw [← ht_mod, ← hmod10]; exact hd0_ne0)
            (by dsimp only; rw [← ht_mod, ← hmod10]; exact hd0_ne5)
            (by dsimp only; rw [← ht_mod, ← hdiv10]; exact hd1_ne0)
            (by dsimp only; rw [← ht_mod, ← hdiv10]; exact hd1_ne5)
            (by dsimp only; exact hndvd_mod)
          dsimp only at hchk
          constructor
          · rw [show (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) % 40 =
              ((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) % 200) % 40 by omega, hn_mod]
            exact hchk.1
          · rw [show ((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) *
                (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w + 1) / 2) % 10 =
              (((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) *
                (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w + 1) / 2) % 100) % 10 by omega, ht_mod]
            exact hchk.2
        · have hge3 : 3 ≤ u' + 1 := by omega
          have hn_mod : (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) % 200 =
              (2 ^ (3 + (u' + 1 - 3) % 20) * 3 ^ (1 + v' % 20) * 7 ^ (w % 4)) % 200 := by
            have h2m : 2 ^ (u' + 1) ≡ 2 ^ (3 + (u' + 1 - 3) % 20) [MOD 200] :=
              pow_two_mod_200_ge3 hge3
            have h3m : 3 ^ (v' + 1) ≡ 3 ^ (1 + v' % 20) [MOD 200] := pow_three_succ_mod
            have h7m : 7 ^ w ≡ 7 ^ (w % 4) [MOD 200] := pow_seven_mod_200 w
            exact (Nat.ModEq.mul (Nat.ModEq.mul h2m h3m) h7m)
          have ht_mod : ((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) *
              (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w + 1) / 2) % 100 =
              (((2 ^ (3 + (u' + 1 - 3) % 20) * 3 ^ (1 + v' % 20) * 7 ^ (w % 4)) % 200) *
                ((2 ^ (3 + (u' + 1 - 3) % 20) * 3 ^ (1 + v' % 20) * 7 ^ (w % 4)) % 200 + 1) / 2) % 100 := by
            rw [tri_mod_100, hn_mod]
          have hmod10 : ∀ x : ℕ, x % 10 = (x % 100) % 10 := fun x => by omega
          have hdiv10 : ∀ x : ℕ, (x / 10) % 10 = ((x % 100) / 10) % 10 := fun x => by omega
          have hchk := h3_mod_40_ge3_check ⟨(u' + 1 - 3) % 20, Nat.mod_lt _ (by decide)⟩
            ⟨v' % 20, Nat.mod_lt _ (by decide)⟩
            ⟨w % 4, Nat.mod_lt _ (by decide)⟩
            (by dsimp only; rw [← ht_mod, ← hmod10]; exact hd0_ne0)
            (by dsimp only; rw [← ht_mod, ← hmod10]; exact hd0_ne5)
            (by dsimp only; rw [← ht_mod, ← hdiv10]; exact hd1_ne0)
            (by dsimp only; rw [← ht_mod, ← hdiv10]; exact hd1_ne5)
          dsimp only at hchk
          constructor
          · rw [show (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) % 40 =
              ((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) % 200) % 40 by omega, hn_mod]
            exact hchk.1
          · rw [show ((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) *
                (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w + 1) / 2) % 10 =
              (((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) *
                (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w + 1) / 2) % 100) % 10 by omega, ht_mod]
            exact hchk.2
      have hno05 : ∀ d ∈ Nat.digits 10
          ((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) *
            (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w + 1) / 2), d ≠ 0 ∧ d ≠ 5 := by
        intro d hd
        have h0 : d ≠ 0 := digit_ne_zero hprod (by omega) hd
        have h5d : ¬ 5 ∣ d := digit_not_dvd hprod hn5 hd
        exact ⟨h0, by omega⟩
      have hno7 : w = 0 → ∀ d ∈ Nat.digits 10
          ((2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w) *
            (2 ^ (u' + 1) * 3 ^ (v' + 1) * 7 ^ w + 1) / 2), d ≠ 7 := by
        intro hw0 d hd hd7
        subst hw0
        subst hd7
        simp only [pow_zero, mul_one] at hprod hd
        exact not_dvd_seven_23 (u' + 1) (v' + 1) (digit_dvd_of_mem hprod hd)
      exact (h3 u' v' w hge1000 hmod.1 hmod.2 hno05 hno7 hprod).elim

end OMA.R_oeis_a307792_R1_H1_R3
