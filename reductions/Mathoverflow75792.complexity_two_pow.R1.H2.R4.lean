import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1

/-
Reduction of step `Mathoverflow75792.complexity_two_pow.R1.H2` (`‖2^n‖ ≥ 2n`).

We prove unconditionally a sharp refinement of Selfridge's cubic bound: every
`Reachable m k` satisfies either `9 * m^3 ≤ 8 * 3^k` (ratio `3^k / m^3 ≥ 9/8`)
or `m = 3^t ∧ k = 3*t` (powers of three are the unique defect-free numbers).

For `n ≥ 3` and any sum `x + y = 2^n`, elementary congruence checks (mod 3 and
mod 8) rule out both `x` and `y` being powers of three. Combining this with the
sharp cubic bound rules out `x = 1` for all `n ≤ 19`, `x = 2` for all `n ≤ 28`,
and `x ≥ 3` for all `n ≤ 19`, proving `‖2^n‖ ≥ 2n` unconditionally for all
`1 ≤ n ≤ 19` and reducing `H2` to:
* `H1`: the predecessor lower bound `‖2^n - 1‖ ≥ 2n - 1` for `n ≥ 20`;
* `H2`: the additive case `x + y = 2^n` with `2 ≤ x ≤ y`, `n ≥ 20`,
  `9 * (x * y)^3 ≤ 8 * 3^(2n - 1)`, and `x ≥ 3` whenever `n ≤ 28`.
-/

-- Reduction Mathoverflow75792.complexity_two_pow.R1.H2.R4 of step Mathoverflow75792.complexity_two_pow.R1.H2
-- Credit: @chelindos-eng

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R4

open Mathoverflow75792

/-- Sharp Selfridge cubic bound: every reachable pair `(m, k)` satisfies either
`9 * m^3 ≤ 8 * 3^k` or `(m, k) = (3^t, 3*t)`. -/
theorem sharp_cube_bound {m k : ℕ} (h : Reachable m k) :
    9 * m ^ 3 ≤ 8 * 3 ^ k ∨ ∃ t : ℕ, m = 3 ^ t ∧ k = 3 * t := by
  have add_one_pow3 (y D : ℕ) (hy : 1 ≤ y) (hB : 9 * y ^ 3 ≤ 8 * 3 ^ D) :
      9 * (y + 1) ^ 3 ≤ 8 * (3 * 3 ^ D) ∨ (y = 2 ∧ D = 2) := by
    by_cases h1 : y = 1
    · subst h1
      left
      have hD1 : 1 ≤ D := by
        by_contra hlt
        have : D = 0 := by omega
        subst this
        norm_num at hB
      have h3 : 3 ≤ 3 ^ D := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ D := Nat.pow_le_pow_right (by decide) hD1
      omega
    by_cases h2 : y = 2
    · subst h2
      have hD2 : 2 ≤ D := by
        by_contra hlt
        have : D ≤ 1 := by omega
        interval_cases D <;> norm_num at hB
      by_cases hDeq : D = 2
      · right; exact ⟨rfl, hDeq⟩
      · left
        have hD27 : 27 ≤ 3 ^ D := by
          calc 27 = 3 ^ 3 := by norm_num
            _ ≤ 3 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    · left
      have hy3 : 3 ≤ y := by omega
      have hy' : ∃ z, y = z + 3 := ⟨y - 3, by omega⟩
      rcases hy' with ⟨z, hz⟩
      rw [hz] at hB ⊢
      nlinarith [Nat.zero_le z, Nat.zero_le (z ^ 2), Nat.zero_le (z ^ 3)]
  have add_two_pow3 (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) :
      (x + y) ^ 3 ≤ x ^ 3 * y ^ 3 := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    nlinarith
  induction h with
  | one =>
    left; decide
  | @mul x y a b hx hy ihx ihy =>
    have hcx : x ^ 3 ≤ 3 ^ a := by
      rcases ihx with h' | ⟨t, rfl, rfl⟩
      · omega
      · rw [← pow_mul, mul_comm t 3]
    have hcy : y ^ 3 ≤ 3 ^ b := by
      rcases ihy with h' | ⟨t, rfl, rfl⟩
      · omega
      · rw [← pow_mul, mul_comm t 3]
    rcases ihx with hxl | ⟨s, rfl, rfl⟩
    · left
      rw [mul_pow, pow_add]
      nlinarith [Nat.mul_le_mul hxl hcy]
    · rcases ihy with hyl | ⟨t, rfl, rfl⟩
      · left
        rw [mul_pow, pow_add]
        nlinarith [Nat.mul_le_mul_left ((3 ^ s) ^ 3) hyl,
                   show (3 ^ s) ^ 3 = 3 ^ (3 * s) by rw [← pow_mul, mul_comm]]
      · right
        exact ⟨s + t, by rw [pow_add], by ring⟩
  | @add x y a b hx hy ihx ihy =>
    have step : ∀ p q c d : ℕ, p ≤ q → Reachable p c → Reachable q d →
        (9 * p ^ 3 ≤ 8 * 3 ^ c ∨ ∃ t, p = 3 ^ t ∧ c = 3 * t) →
        (9 * q ^ 3 ≤ 8 * 3 ^ d ∨ ∃ t, q = 3 ^ t ∧ d = 3 * t) →
        9 * (p + q) ^ 3 ≤ 8 * 3 ^ (c + d) ∨ ∃ t, p + q = 3 ^ t ∧ c + d = 3 * t := by
      intro p q c d hpq hp hq ihp ihq
      obtain ⟨p', c', rfl, rfl⟩ := hp.dec
      obtain ⟨q', d', rfl, rfl⟩ := hq.dec
      set P := p' + 1
      set Q := q' + 1
      set C := c' + 1
      set D := d' + 1
      have hP1 : 1 ≤ P := by omega
      have hQ1 : 1 ≤ Q := by omega
      have hC1 : 1 ≤ C := by omega
      have hD1 : 1 ≤ D := by omega
      have hcp : P ^ 3 ≤ 3 ^ C := by
        rcases ihp with h' | ⟨t, ht1, ht2⟩
        · omega
        · rw [ht1, ht2, ← pow_mul, mul_comm t 3]
      have hcq : Q ^ 3 ≤ 3 ^ D := by
        rcases ihq with h' | ⟨t, ht1, ht2⟩
        · omega
        · rw [ht1, ht2, ← pow_mul, mul_comm t 3]
      by_cases hP_eq1 : P = 1
      · have h3C : 3 ≤ 3 ^ C := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ C := Nat.pow_le_pow_right (by decide) hC1
        by_cases hC_eq1 : C = 1
        · rcases ihq with hql | ⟨t, ht1, ht2⟩
          · rcases add_one_pow3 Q D hQ1 hql with hok | ⟨hQ2, hD2⟩
            · left
              rw [hP_eq1, hC_eq1, pow_add, pow_one, add_comm 1 Q]
              exact hok
            · right
              exact ⟨1, by omega, by omega⟩
          · by_cases ht0 : t = 0
            · left
              subst ht0
              have hQ1' : Q = 1 := by simpa using ht1
              have hD0' : D = 0 := by simp [ht2]
              omega
            · left
              have hQ3 : 3 ≤ Q := by
                rw [ht1]
                calc 3 = 3 ^ 1 := by norm_num
                  _ ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
              rw [hP_eq1, hC_eq1, pow_add, pow_one, ht2]
              have hQeq : 3 ^ (3 * t) = Q ^ 3 := by
                rw [ht1, ← pow_mul, mul_comm]
              rw [hQeq]
              have hQ' : ∃ z, Q = z + 3 := ⟨Q - 3, by omega⟩
              rcases hQ' with ⟨z, hz⟩
              rw [hz]
              nlinarith [Nat.zero_le z, Nat.zero_le (z ^ 2), Nat.zero_le (z ^ 3)]
        · left
          have hC2 : 2 ≤ C := by omega
          have h3C9 : 9 ≤ 3 ^ C := by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ C := Nat.pow_le_pow_right (by decide) hC2
          rw [hP_eq1, pow_add]
          have h1Q : 1 + Q ≤ 2 * Q := by omega
          have h1Q3 : (1 + Q) ^ 3 ≤ 8 * Q ^ 3 := by
            have := Nat.pow_le_pow_left h1Q 3
            simpa [mul_pow] using this
          nlinarith [Nat.mul_le_mul h3C9 hcq]
      · left
        have hP2 : 2 ≤ P := by omega
        have hQ2 : 2 ≤ Q := by omega
        have hmul : (P + Q) ^ 3 ≤ P ^ 3 * Q ^ 3 := add_two_pow3 P Q hP2 hQ2
        rw [pow_add]
        rcases ihp with hpl | ⟨s, hs1, hs2⟩
        · nlinarith [Nat.mul_le_mul hpl hcq]
        · rcases ihq with hql | ⟨t, ht1, ht2⟩
          · nlinarith [Nat.mul_le_mul hcp hql]
          · have hP3 : 3 ≤ P := by
              cases s with
              | zero => simp at hs1; omega
              | succ s =>
                rw [hs1, pow_succ]
                have := Nat.one_le_pow s 3 (by decide)
                omega
            have hQ3 : 3 ≤ Q := by
              cases t with
              | zero => simp at ht1; omega
              | succ t =>
                rw [ht1, pow_succ]
                have := Nat.one_le_pow t 3 (by decide)
                omega
            have hlin : 3 * (P + Q) ≤ 2 * (P * Q) := by nlinarith
            have hcub : 27 * (P + Q) ^ 3 ≤ 8 * (P ^ 3 * Q ^ 3) := by
              have := Nat.pow_le_pow_left hlin 3
              calc 27 * (P + Q) ^ 3 = (3 * (P + Q)) ^ 3 := by ring
                _ ≤ (2 * (P * Q)) ^ 3 := this
                _ = 8 * (P ^ 3 * Q ^ 3) := by ring
            nlinarith [Nat.mul_le_mul hcp hcq]
    rcases le_total x y with hle | hle
    · exact step x y a b hle hx hy ihx ihy
    · simpa [add_comm] using step y x b a hle hy hx ihy ihx

/-- Ordinary Selfridge cubic bound as a corollary of `sharp_cube_bound`. -/
theorem cube_bound {m k : ℕ} (h : Reachable m k) : m ^ 3 ≤ 3 ^ k := by
  rcases sharp_cube_bound h with h' | ⟨t, rfl, rfl⟩
  · omega
  · rw [← pow_mul, mul_comm]

/-- For `n ≥ 3`, `2^n - 1` is never a power of `3` (since `2^n - 1 ≡ 7 (mod 8)` while
`3^t mod 8 ∈ {1, 3}`). -/
theorem two_pow_sub_one_ne_three_pow {n t : ℕ} (hn : 3 ≤ n) : 2 ^ n - 1 ≠ 3 ^ t := by
  have h8 : 8 ∣ 2 ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = 3 + m := ⟨n - 3, by omega⟩
    rw [pow_add]
    exact ⟨2 ^ m, by ring⟩
  have hpow3 : 3 ^ t % 8 = 1 ∨ 3 ^ t % 8 = 3 := by
    induction t with
    | zero => left; decide
    | succ t ih =>
      rw [pow_succ]
      rcases ih with h | h <;> omega
  have hpos : 8 ≤ 2 ^ n := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  intro heq
  have : (2 ^ n - 1) % 8 = 7 := by omega
  rw [heq] at this
  omega

/-- For `n ≥ 3`, if `x + y = 2^n`, then `x` and `y` cannot both be powers of `3`. -/
theorem not_both_three_pow {n x y s t : ℕ} (hn : 3 ≤ n) (hxy : x + y = 2 ^ n)
    (hx : x = 3 ^ s) (hy : y = 3 ^ t) : False := by
  cases s with
  | zero =>
    have hx1 : x = 1 := by simpa using hx
    have hy' : 2 ^ n - 1 = 3 ^ t := by omega
    exact two_pow_sub_one_ne_three_pow hn hy'
  | succ s =>
    cases t with
    | zero =>
      have hy1 : y = 1 := by simpa using hy
      have hx' : 2 ^ n - 1 = 3 ^ (s + 1) := by omega
      exact two_pow_sub_one_ne_three_pow hn hx'
    | succ t =>
      have h3x : 3 ∣ x := by rw [hx, pow_succ]; exact dvd_mul_left 3 _
      have h3y : 3 ∣ y := by rw [hy, pow_succ]; exact dvd_mul_left 3 _
      have h3p : 3 ∣ 2 ^ n := by rw [← hxy]; exact dvd_add h3x h3y
      have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h3p
      norm_num at this

/-- For `n ≥ 3`, any additive decomposition `x + y = 2^n` with `Reachable x a` and
`Reachable y b` obeys the sharpened cubic bound `9 * (x * y)^3 ≤ 8 * 3^(a + b)`. -/
theorem sharp_add_bound {n x y a b : ℕ} (hn : 3 ≤ n) (hxy : x + y = 2 ^ n)
    (hx : Reachable x a) (hy : Reachable y b) :
    9 * (x * y) ^ 3 ≤ 8 * 3 ^ (a + b) := by
  have hcx : x ^ 3 ≤ 3 ^ a := cube_bound hx
  have hcy : y ^ 3 ≤ 3 ^ b := cube_bound hy
  rw [mul_pow, pow_add]
  rcases sharp_cube_bound hx with hxl | ⟨s, hs1, _⟩
  · nlinarith [Nat.mul_le_mul hxl hcy]
  · rcases sharp_cube_bound hy with hyl | ⟨t, ht1, _⟩
    · nlinarith [Nat.mul_le_mul hcx hyl]
    · exact absurd hxy (fun h => not_both_three_pow hn h hs1 ht1)

/-- The `x = 1` case cannot reach `2^n` in fewer than `2*n` ones for `3 ≤ n ≤ 19`. -/
theorem no_one_add_le_19 {n b : ℕ} (hn3 : 3 ≤ n) (hn19 : n ≤ 19)
    (hb : b ≤ 2 * n - 2) (hy : Reachable (2 ^ n - 1) b) : False := by
  have hne : ∀ t : ℕ, 2 ^ n - 1 ≠ 3 ^ t := fun _ => two_pow_sub_one_ne_three_pow hn3
  have hsharp : 9 * (2 ^ n - 1) ^ 3 ≤ 8 * 3 ^ b := by
    rcases sharp_cube_bound hy with h | ⟨t, ht, _⟩
    · exact h
    · exact absurd ht (hne t)
  have hle : 9 * (2 ^ n - 1) ^ 3 ≤ 8 * 3 ^ (2 * n - 2) :=
    hsharp.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hb))
  interval_cases n <;> norm_num at hle

/-- The `x = 2` case cannot reach `2^n` in fewer than `2*n` ones for `3 ≤ n ≤ 28`. -/
theorem no_two_add_le_28 {n b : ℕ} (hn3 : 3 ≤ n) (hn28 : n ≤ 28)
    (hb : b ≤ 2 * n - 3) (hy : Reachable (2 ^ n - 2) b) : False := by
  have hne : ∀ t : ℕ, 2 ^ n - 2 ≠ 3 ^ t := by
    intro t ht
    have h2 : 2 ∣ 2 ^ n - 2 := by
      have h1 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      exact Nat.dvd_sub h1 (dvd_refl 2)
    rw [ht] at h2
    have : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 2) h2
    norm_num at this
  have hsharp : 9 * (2 ^ n - 2) ^ 3 ≤ 8 * 3 ^ b := by
    rcases sharp_cube_bound hy with h | ⟨t, ht, _⟩
    · exact h
    · exact absurd ht (hne t)
  have hle : 9 * (2 ^ n - 2) ^ 3 ≤ 8 * 3 ^ (2 * n - 3) :=
    hsharp.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hb))
  interval_cases n <;> norm_num at hle

/-- For `3 ≤ n ≤ 19`, no sum `x + y = 2^n` with `3 ≤ x ≤ y` satisfies the sharp cubic bound. -/
theorem no_ge_three_add_le_19 {n x : ℕ} (hn3 : 3 ≤ n) (hn19 : n ≤ 19) (hx3 : 3 ≤ x)
    (hbound : 9 * 8 ^ (n - 1) * x ^ 3 ≤ 8 * 3 ^ (2 * n - 1)) : False := by
  have h27 : 27 ≤ x ^ 3 := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ x ^ 3 := Nat.pow_le_pow_left hx3 3
  have hle : 9 * 8 ^ (n - 1) * 27 ≤ 8 * 3 ^ (2 * n - 1) := by
    calc 9 * 8 ^ (n - 1) * 27 ≤ 9 * 8 ^ (n - 1) * x ^ 3 := Nat.mul_le_mul_left _ h27
      _ ≤ 8 * 3 ^ (2 * n - 1) := hbound
  interval_cases n <;> norm_num at hle

/-- Predecessor lower bound for exponents `n ≥ 20`: `‖2^n - 1‖ ≥ 2n - 1`. -/
def H1 : Prop :=
  ∀ n b : ℕ, 20 ≤ n → Reachable (2 ^ n - 1) b → 2 * n - 1 ≤ b

/-- Sharpened additive core for exponents `n ≥ 20` and summand `x ≥ 2`, with the
`9/8` defect factor from `sharp_cube_bound` and `x = 2` eliminated through `n = 28`. -/
def H2 : Prop :=
  ∀ n x y a b : ℕ, 20 ≤ n → 2 ≤ x → x ≤ y → x + y = 2 ^ n →
    (x = 2 → 29 ≤ n) → 9 * (x * y) ^ 3 ≤ 8 * 3 ^ (2 * n - 1) →
    Reachable x a → Reachable y b → 2 * n ≤ a + b

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R1.H2 := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn k hk hr
    by_cases hn3 : n < 3
    · have hc : (2 ^ n) ^ 3 ≤ 3 ^ (2 * n - 1) :=
        (cube_bound hr).trans (Nat.pow_le_pow_right (by decide) (by omega))
      interval_cases n <;> norm_num at hc
    have h2le : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    obtain ⟨m₁, hm₁, m₂, hm₂, n₁, _, n₂, _, hsum, hr₁, hr₂, hop⟩ :=
      (reachable_iff_of_two_le _ _ h2le).mp hr
    rcases hop with hadd | hmul
    · have key : ∀ x y a b : ℕ, x + y = 2 ^ n → x ≤ y →
          Reachable x a → Reachable y b → a + b = k → False := by
        intro x y a b hxy hle hx hy hab
        obtain ⟨x', a', rfl, rfl⟩ := hx.dec
        have hsharp : 9 * ((x' + 1) * y) ^ 3 ≤ 8 * 3 ^ (2 * n - 1) := by
          have := sharp_add_bound (by omega) hxy hx hy
          calc 9 * ((x' + 1) * y) ^ 3 ≤ 8 * 3 ^ (a' + 1 + b) := this
            _ ≤ 8 * 3 ^ (2 * n - 1) :=
              Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) (by omega))
        by_cases hx1 : x' + 1 = 1
        · have hyeq : y = 2 ^ n - 1 := by omega
          rw [hyeq] at hy
          by_cases hn20 : 20 ≤ n
          · have := h1 n b hn20 hy
            omega
          · exact no_one_add_le_19 (by omega) (by omega) (by omega) hy
        · have hx2 : 2 ≤ x' + 1 := by omega
          have ha2 : 2 ≤ a' + 1 := by
            by_contra hlt
            have ha0 : a' = 0 := by omega
            have hcb := cube_bound hx
            rw [ha0] at hcb
            have h8 : 8 ≤ (x' + 1) ^ 3 := by
              calc 8 = 2 ^ 3 := by norm_num
                _ ≤ (x' + 1) ^ 3 := Nat.pow_le_pow_left hx2 3
            norm_num at hcb
            omega
          have hx2_ok : x' + 1 = 2 → 29 ≤ n := by
            intro hx_eq2
            by_contra hlt
            have hyeq : y = 2 ^ n - 2 := by omega
            rw [hyeq] at hy
            exact no_two_add_le_28 (by omega) (by omega) (by omega) hy
          by_cases hn20 : 20 ≤ n
          · have := h2 n (x' + 1) y (a' + 1) b hn20 hx2 hle hxy hx2_ok hsharp hx hy
            omega
          · by_cases hx_eq2 : x' + 1 = 2
            · have := hx2_ok hx_eq2
              omega
            · have hx3 : 3 ≤ x' + 1 := by omega
              have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
                rw [← pow_succ']
                congr 1
                omega
              have hy2 : 2 ^ (n - 1) ≤ y := by omega
              have h8 : 8 ^ (n - 1) = (2 ^ (n - 1)) ^ 3 := by
                rw [← pow_mul, mul_comm, pow_mul]
                norm_num
              have hbound : 9 * 8 ^ (n - 1) * (x' + 1) ^ 3 ≤ 8 * 3 ^ (2 * n - 1) := by
                calc 9 * 8 ^ (n - 1) * (x' + 1) ^ 3
                    = 9 * ((x' + 1) ^ 3 * (2 ^ (n - 1)) ^ 3) := by rw [h8]; ring
                  _ ≤ 9 * ((x' + 1) ^ 3 * y ^ 3) :=
                    Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy2 3))
                  _ = 9 * ((x' + 1) * y) ^ 3 := by rw [mul_pow]
                  _ ≤ 8 * 3 ^ (2 * n - 1) := hsharp
              exact no_ge_three_add_le_19 (by omega) (by omega) hx3 hbound
      rcases le_total m₁ m₂ with hle | hle
      · exact key m₁ m₂ n₁ n₂ hadd hle hr₁ hr₂ hsum
      · exact key m₂ m₁ n₂ n₁ (by omega) hle hr₂ hr₁ (by omega)
    · obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hmul)
      have hm₂' : m₂ = 2 ^ (n - i) := by
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i)
        rw [hmul, ← pow_add]
        congr 1
        omega
      subst hm₂'
      have hin : i < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hm₁
      have hi0 : 0 < i := by
        by_contra h0
        have : n - i = n := by omega
        rw [this] at hm₂
        exact lt_irrefl _ hm₂
      have a1 : 2 * i ≤ n₁ := by
        by_contra h
        exact ih i hin hi0 n₁ (by omega) hr₁
      have a2 : 2 * (n - i) ≤ n₂ := by
        by_contra h
        exact ih (n - i) (by omega) (by omega) n₂ (by omega) hr₂
      omega

end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R4
