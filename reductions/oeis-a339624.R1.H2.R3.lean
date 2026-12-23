import OMAReductions.R_oeis_a339624_R1

-- Reduction oeis-a339624.R1.H2.R3 of step oeis-a339624.R1.H2
-- Credit: @chelindos-eng

/-!
# Base-10 digit symmetry, residue split, and the family `(10^m + 1)^5`

For any base-10 palindrome `m` with `m ≥ 1000`, every digit mirrors across the
center (`pal_digit_eq`), forcing the top three digits to equal the reversal of
the bottom three digits (`pal_mirror_3`). Combined with divisibility by 10 and
a direct digit mismatch for `(10^m + 1)^5`, this reduction:

1. Eliminates all bases divisible by `10` (`not_pal_of_ten_dvd`).
2. Eliminates the infinite family `n = 10^m + 1` (`m ≥ 1`) at exponent `k = 5`
   (`not_pal_pow_five_ten_pow_add_one`), since for `m ≥ 2` digit `2m - 1` is `0`
   while its mirror digit `3m + 1` is `1`.
3. Splits the remaining bases by residue mod 10 into three disjoint families,
   each carrying its proved divisibility and top-three-digit constraints:
   * `H1`: `n % 10 = 5`, where `3125 ∣ n^k`, `n^k % 1000 ∈ {125, 375, 625, 875}`,
     and the top three digits lie in `{521, 573, 526, 578}`.
   * `H2`: even `n` with `10 ∤ n`, where `32 ∣ n^k`, `n^k % 10 ∈ {2, 4, 6, 8}`,
     and the top three digits mirror the bottom three.
   * `H3`: `Nat.Coprime n 10` excluding `(k = 5 ∧ ∃ m ≥ 1, n = 10^m + 1)`,
     with the top three digits mirroring the bottom three.
-/

namespace OMA.R_oeis_a339624_R1_H2_R3

open OMA.S_oeis_a339624

private lemma digits_len_eq {m : ℕ} (hm : 0 < m) :
    10 ^ ((Nat.digits 10 m).length - 1) ≤ m ∧ m < 10 ^ (Nat.digits 10 m).length := by
  have hlen : (Nat.digits 10 m).length = Nat.log 10 m + 1 :=
    Nat.length_digits 10 m (by norm_num) hm.ne'
  rw [hlen, Nat.add_sub_cancel]
  exact ⟨Nat.pow_log_le_self 10 hm.ne', Nat.lt_pow_succ_log_self (by norm_num) m⟩

private lemma getElem_digits_ten : ∀ (i m : ℕ) (hi : i < (Nat.digits 10 m).length),
    (Nat.digits 10 m)[i] = (m / 10 ^ i) % 10
  | 0, m, hi => by
    have hm : m ≠ 0 := by intro h; simp [h] at hi
    have hdef : Nat.digits 10 m = (m % 10) :: Nat.digits 10 (m / 10) :=
      Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm)
    simp [hdef]
  | i + 1, m, hi => by
    have hm : m ≠ 0 := by intro h; simp [h] at hi
    have hdef : Nat.digits 10 m = (m % 10) :: Nat.digits 10 (m / 10) :=
      Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm)
    have hi' : i < (Nat.digits 10 (m / 10)).length := by
      have : (Nat.digits 10 m).length = (Nat.digits 10 (m / 10)).length + 1 := by
        rw [hdef]; rfl
      omega
    have hstep : (Nat.digits 10 m)[i + 1]'hi = (Nat.digits 10 (m / 10))[i]'hi' := by
      simp [hdef]
    rw [hstep, getElem_digits_ten i (m / 10) hi', Nat.div_div_eq_div_mul,
      show 10 * 10 ^ i = 10 ^ (i + 1) by rw [pow_succ']]

private lemma pal_digit_eq {m i : ℕ} (hpal : Pal m)
    (hi : i < (Nat.digits 10 m).length) :
    (m / 10 ^ i) % 10 = (m / 10 ^ ((Nat.digits 10 m).length - 1 - i)) % 10 := by
  have hrev : (Nat.digits 10 m).reverse = Nat.digits 10 m := hpal
  have hj : (Nat.digits 10 m).length - 1 - i < (Nat.digits 10 m).length := by omega
  have h1 : (Nat.digits 10 m).reverse[i]'(by simpa using hi) = (Nat.digits 10 m)[i]'hi := by
    simp [hrev]
  rw [List.getElem_reverse] at h1
  rw [getElem_digits_ten _ m hj, getElem_digits_ten _ m hi] at h1
  exact h1.symm

private lemma not_pal_of_ten_dvd {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (h10 : 10 ∣ n) :
    ¬ Pal (n ^ k) := by
  intro hpal
  have hm : 0 < n ^ k := pow_pos hn k
  have hdvd : 10 ∣ n ^ k := dvd_pow h10 hk.ne'
  have hlen : 0 < (Nat.digits 10 (n ^ k)).length := by
    rw [Nat.length_digits 10 (n ^ k) (by norm_num) hm.ne']
    omega
  have hdig := pal_digit_eq hpal hlen
  simp only [pow_zero, Nat.div_one, Nat.sub_zero] at hdig
  have hlo : n ^ k % 10 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have ⟨hge, hlt⟩ := digits_len_eq hm
  set L := (Nat.digits 10 (n ^ k)).length - 1
  have hlen_eq : (Nat.digits 10 (n ^ k)).length = L + 1 := by omega
  have hpow : 10 ^ (Nat.digits 10 (n ^ k)).length = 10 ^ L * 10 := by
    rw [hlen_eq, pow_succ]
  have hqpos : 0 < n ^ k / 10 ^ L := Nat.div_pos hge (by positivity)
  have hqlt : n ^ k / 10 ^ L < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    linarith [hlt, hpow]
  have hhi : (n ^ k / 10 ^ L) % 10 ≠ 0 := by omega
  exact hhi (hdig.symm.trans hlo)

private lemma pal_mirror_3 {m : ℕ} (hm : 1000 ≤ m) (hpal : Pal m) :
    ∃ L : ℕ, 1 ≤ L ∧
      m / 10 ^ L = 100 * (m % 10) + 10 * ((m / 10) % 10) + (m / 100) % 10 := by
  have hmpos : 0 < m := by omega
  have hlen_eq : (Nat.digits 10 m).length = Nat.log 10 m + 1 :=
    Nat.length_digits 10 m (by norm_num) hmpos.ne'
  have hlog : 3 ≤ Nat.log 10 m := by
    apply Nat.le_log_of_pow_le (by norm_num)
    norm_num; omega
  have hlen4 : 4 ≤ (Nat.digits 10 m).length := by omega
  set len := (Nat.digits 10 m).length
  set L := len - 3
  refine ⟨L, by omega, ?_⟩
  have ⟨_, hlt⟩ := digits_len_eq hmpos
  have hpow3 : 10 ^ len = 1000 * 10 ^ L := by
    have : len = 3 + L := by omega
    rw [this, pow_add]; norm_num
  have hqlt : m / 10 ^ L < 1000 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    linarith [hlt, hpow3]
  have hd0 := pal_digit_eq hpal (show 0 < len by omega)
  have hd1 := pal_digit_eq hpal (show 1 < len by omega)
  have hd2 := pal_digit_eq hpal (show 2 < len by omega)
  simp only [pow_zero, Nat.div_one, pow_one] at hd0 hd1
  have h100 : (10 : ℕ) ^ 2 = 100 := by norm_num
  rw [h100] at hd2
  have he0 : len - 1 - 0 = L + 2 := by omega
  have he1 : len - 1 - 1 = L + 1 := by omega
  have he2 : len - 1 - 2 = L := by omega
  rw [he0] at hd0
  rw [he1] at hd1
  rw [he2] at hd2
  have hq0 : m / 10 ^ L % 10 = (m / 100) % 10 := hd2.symm
  have hq1 : (m / 10 ^ L) / 10 % 10 = (m / 10) % 10 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hd1.symm
  have hq2 : (m / 10 ^ L) / 100 % 10 = m % 10 := by
    rw [Nat.div_div_eq_div_mul, show (10 : ℕ) ^ L * 100 = 10 ^ (L + 2) by rw [pow_add]; norm_num]
    exact hd0.symm
  have hq_div : (m / 10 ^ L) / 10 / 10 = (m / 10 ^ L) / 100 := by
    rw [Nat.div_div_eq_div_mul]
  have hq_lt10 : (m / 10 ^ L) / 100 < 10 := by
    have := Nat.div_lt_of_lt_mul (show m / 10 ^ L < 100 * 10 by omega)
    exact this
  have hq2' : (m / 10 ^ L) / 100 = m % 10 := by
    rw [Nat.mod_eq_of_lt hq_lt10] at hq2
    exact hq2
  set q := m / 10 ^ L
  have hdecomp : q = 100 * (q / 100) + 10 * ((q / 10) % 10) + q % 10 := by omega
  rw [hdecomp, hq2', hq1, hq0]

private lemma not_pal_pow_five_ten_pow_add_one {m : ℕ} (hm : 1 ≤ m) :
    ¬ Pal ((10 ^ m + 1) ^ 5) := by
  by_cases hm1 : m = 1
  · subst hm1; unfold Pal; decide
  have hm2 : 2 ≤ m := by omega
  intro hpal
  set x := (10 ^ m + 1) ^ 5
  have hx_eq : x = 10 ^ (5 * m) + 5 * 10 ^ (4 * m) + 10 ^ (3 * m + 1)
      + 10 ^ (2 * m + 1) + 5 * 10 ^ m + 1 := by
    simp only [x]
    have h1 : 10 ^ (5 * m) = (10 ^ m) ^ 5 := by rw [← pow_mul, Nat.mul_comm]
    have h2 : 10 ^ (4 * m) = (10 ^ m) ^ 4 := by rw [← pow_mul, Nat.mul_comm]
    have h3 : 10 ^ (3 * m + 1) = 10 * (10 ^ m) ^ 3 := by
      rw [pow_succ, ← pow_mul, Nat.mul_comm m 3, Nat.mul_comm]
    have h4 : 10 ^ (2 * m + 1) = 10 * (10 ^ m) ^ 2 := by
      rw [pow_succ, ← pow_mul, Nat.mul_comm m 2, Nat.mul_comm]
    rw [h1, h2, h3, h4]
    ring
  have hbound : 10 ^ (5 * m) ≤ x ∧ x < 10 ^ (5 * m + 1) := by
    constructor
    · rw [hx_eq]
      exact (Nat.le_add_right (10 ^ (5 * m)) _).trans <|
        (Nat.le_add_right _ _).trans <|
        (Nat.le_add_right _ _).trans <|
        (Nat.le_add_right _ _).trans <|
        Nat.le_add_right _ _
    · rw [hx_eq]
      have p1 : 10 ^ (5 * m + 1) = 10 * 10 ^ (5 * m) := by rw [pow_succ]; ring
      have h45 : 10 * 10 ^ (4 * m) ≤ 10 ^ (5 * m) := by
        have : 10 ^ (4 * m + 1) ≤ 10 ^ (5 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rwa [pow_succ, Nat.mul_comm] at this
      have h34 : 10 ^ (3 * m + 1) ≤ 10 ^ (4 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h23 : 10 ^ (2 * m + 1) ≤ 10 ^ (3 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h12 : 10 ^ m ≤ 10 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h01 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
      have hpos : 0 < 10 ^ (5 * m) := by positivity
      linarith
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hbound.1
  have hlog : Nat.log 10 x = 5 * m := by
    apply Nat.log_eq_iff (Or.inr ⟨by norm_num, hxpos.ne'⟩) |>.mpr
    exact hbound
  have hlen : (Nat.digits 10 x).length = 5 * m + 1 := by
    rw [Nat.length_digits 10 x (by norm_num) hxpos.ne', hlog]
  have hdig := pal_digit_eq hpal (show 2 * m - 1 < (Nat.digits 10 x).length by omega)
  have hidx : (Nat.digits 10 x).length - 1 - (2 * m - 1) = 3 * m + 1 := by omega
  rw [hidx] at hdig
  have hlo : (x / 10 ^ (2 * m - 1)) % 10 = 0 := by
    have hsplit : x = 10 ^ (2 * m - 1) * (10 ^ (3 * m + 1) + 5 * 10 ^ (2 * m + 1)
        + 10 ^ (m + 2) + 100) + (5 * 10 ^ m + 1) := by
      rw [hx_eq]
      have e1 : 10 ^ (5 * m) = 10 ^ (2 * m - 1) * 10 ^ (3 * m + 1) := by
        rw [← pow_add]; congr 1; omega
      have e2 : 10 ^ (4 * m) = 10 ^ (2 * m - 1) * 10 ^ (2 * m + 1) := by
        rw [← pow_add]; congr 1; omega
      have e3 : 10 ^ (3 * m + 1) = 10 ^ (2 * m - 1) * 10 ^ (m + 2) := by
        rw [← pow_add]; congr 1; omega
      have e4 : 10 ^ (2 * m + 1) = 10 ^ (2 * m - 1) * 100 := by
        have : (100 : ℕ) = 10 ^ 2 := by norm_num
        rw [this, ← pow_add]; congr 1; omega
      rw [e1, e2, e3, e4]; ring
    have hrem : 5 * 10 ^ m + 1 < 10 ^ (2 * m - 1) := by
      have h1 : 10 ^ (m + 1) ≤ 10 ^ (2 * m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 10 ^ (m + 1) = 10 * 10 ^ m := by rw [pow_succ]; ring
      have h3 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hdiv : x / 10 ^ (2 * m - 1) = 10 ^ (3 * m + 1) + 5 * 10 ^ (2 * m + 1)
        + 10 ^ (m + 2) + 100 := by
      rw [hsplit, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem, Nat.add_zero]
    rw [hdiv]
    have d1 : 10 ∣ 10 ^ (3 * m + 1) := dvd_pow_self 10 (by omega)
    have d2 : 10 ∣ 10 ^ (2 * m + 1) := dvd_pow_self 10 (by omega)
    have d3 : 10 ∣ 10 ^ (m + 2) := dvd_pow_self 10 (by omega)
    omega
  have hhi : (x / 10 ^ (3 * m + 1)) % 10 = 1 := by
    have hsplit : x = 10 ^ (3 * m + 1) * (10 ^ (2 * m - 1) + 5 * 10 ^ (m - 1) + 1)
        + (10 ^ (2 * m + 1) + 5 * 10 ^ m + 1) := by
      rw [hx_eq]
      have e1 : 10 ^ (5 * m) = 10 ^ (3 * m + 1) * 10 ^ (2 * m - 1) := by
        rw [← pow_add]; congr 1; omega
      have e2 : 10 ^ (4 * m) = 10 ^ (3 * m + 1) * 10 ^ (m - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [e1, e2]; ring
    have hrem : 10 ^ (2 * m + 1) + 5 * 10 ^ m + 1 < 10 ^ (3 * m + 1) := by
      have h1 : 10 ^ (2 * m + 2) ≤ 10 ^ (3 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 10 ^ (2 * m + 2) = 10 * 10 ^ (2 * m + 1) := by rw [pow_succ]; ring
      have h3 : 10 ^ m ≤ 10 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hdiv : x / 10 ^ (3 * m + 1) = 10 ^ (2 * m - 1) + 5 * 10 ^ (m - 1) + 1 := by
      rw [hsplit, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem, Nat.add_zero]
    rw [hdiv]
    have d1 : 10 ∣ 10 ^ (2 * m - 1) := dvd_pow_self 10 (by omega)
    have d2 : 10 ∣ 10 ^ (m - 1) := dvd_pow_self 10 (by omega)
    omega
  omega

private lemma pow_ge_thousand {n k : ℕ} (hn : 1 < n) (hk : 5 ≤ k)
    (hrest : 25 < n ∨ 12 < k) : 1000 ≤ n ^ k := by
  rcases hrest with hn25 | hk12
  · calc (1000 : ℕ) ≤ 26 ^ 5 := by norm_num
      _ ≤ n ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
  · calc (1000 : ℕ) ≤ 2 ^ 13 := by norm_num
      _ ≤ n ^ 13 := Nat.pow_le_pow_left (by omega) 13
      _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) (by omega)

private lemma mod1000_of_125_dvd_odd (m : ℕ) (h125 : 125 ∣ m) (hodd : m % 2 = 1) :
    m % 1000 = 125 ∨ m % 1000 = 375 ∨ m % 1000 = 625 ∨ m % 1000 = 875 := by
  omega

private lemma rev3_of_mod1000 (m : ℕ)
    (hm : m % 1000 = 125 ∨ m % 1000 = 375 ∨ m % 1000 = 625 ∨ m % 1000 = 875) :
    let v := 100 * (m % 10) + 10 * ((m / 10) % 10) + (m / 100) % 10
    v = 521 ∨ v = 573 ∨ v = 526 ∨ v = 578 := by
  dsimp only
  omega

private lemma mod10_of_even_not_five (m : ℕ) (h2 : 2 ∣ m) (h5 : ¬ (5 ∣ m)) :
    m % 10 = 2 ∨ m % 10 = 4 ∨ m % 10 = 6 ∨ m % 10 = 8 := by
  omega

/-- Odd multiples of 5 outside the finite box, carrying 5-adic divisibility and
the forced leading three digits `{521, 573, 526, 578}`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → 5 ≤ k → (25 < n ∨ 12 < k) → n % 10 = 5 →
    3125 ∣ n ^ k →
    (n ^ k % 1000 = 125 ∨ n ^ k % 1000 = 375 ∨ n ^ k % 1000 = 625 ∨ n ^ k % 1000 = 875) →
    (∃ L : ℕ, 1 ≤ L ∧ (n ^ k / 10 ^ L = 521 ∨ n ^ k / 10 ^ L = 573 ∨
      n ^ k / 10 ^ L = 526 ∨ n ^ k / 10 ^ L = 578)) →
    ¬ Pal (n ^ k)

/-- Even bases not divisible by 10, carrying 2-adic divisibility, allowed last
digit, and the mirrored top three digits. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → 5 ≤ k → (25 < n ∨ 12 < k) → n % 2 = 0 → ¬ (10 ∣ n) →
    32 ∣ n ^ k →
    (n ^ k % 10 = 2 ∨ n ^ k % 10 = 4 ∨ n ^ k % 10 = 6 ∨ n ^ k % 10 = 8) →
    (∃ L : ℕ, 1 ≤ L ∧
      n ^ k / 10 ^ L = 100 * (n ^ k % 10) + 10 * ((n ^ k / 10) % 10) + (n ^ k / 100) % 10) →
    ¬ Pal (n ^ k)

/-- Bases coprime to 10 (excluding `k = 5, n = 10^m + 1`), carrying the
mirrored top three digits. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 < n → 5 ≤ k → (25 < n ∨ 12 < k) → Nat.Coprime n 10 →
    ¬ (k = 5 ∧ ∃ m : ℕ, 1 ≤ m ∧ n = 10 ^ m + 1) →
    (∃ L : ℕ, 1 ≤ L ∧
      n ^ k / 10 ^ L = 100 * (n ^ k % 10) + 10 * ((n ^ k / 10) % 10) + (n ^ k / 100) % 10) →
    ¬ Pal (n ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a339624_R1.H2 := by
  intro h1 h2 h3 n k hn hk hrest hpal
  by_cases h10 : 10 ∣ n
  · exact not_pal_of_ten_dvd (by omega) (by omega) h10 hpal
  have h1000 : 1000 ≤ n ^ k := pow_ge_thousand hn hk hrest
  have hmir := pal_mirror_3 h1000 hpal
  by_cases h5 : n % 10 = 5
  · have hd5 : 5 ∣ n := by omega
    have h3125 : 3125 ∣ n ^ k := by
      have : (3125 : ℕ) = 5 ^ 5 := by norm_num
      rw [this]
      exact dvd_trans (Nat.pow_dvd_pow 5 hk) (pow_dvd_pow_of_dvd hd5 k)
    have h125 : 125 ∣ n ^ k := dvd_trans (by norm_num : (125 : ℕ) ∣ 3125) h3125
    have hodd : n ^ k % 2 = 1 := by
      have : Odd n := Nat.odd_iff.mpr (by omega)
      exact Nat.odd_iff.mp (this.pow)
    have hmod1000 : n ^ k % 1000 = 125 ∨ n ^ k % 1000 = 375 ∨
        n ^ k % 1000 = 625 ∨ n ^ k % 1000 = 875 :=
      mod1000_of_125_dvd_odd (n ^ k) h125 hodd
    obtain ⟨L, hL, htop⟩ := hmir
    have htop5 : n ^ k / 10 ^ L = 521 ∨ n ^ k / 10 ^ L = 573 ∨
        n ^ k / 10 ^ L = 526 ∨ n ^ k / 10 ^ L = 578 := by
      rw [htop]
      exact rev3_of_mod1000 (n ^ k) hmod1000
    exact h1 n k hn hk hrest h5 h3125 hmod1000 ⟨L, hL, htop5⟩ hpal
  · by_cases heven : n % 2 = 0
    · have hd2 : 2 ∣ n := by omega
      have h32 : 32 ∣ n ^ k := by
        have : (32 : ℕ) = 2 ^ 5 := by norm_num
        rw [this]
        exact dvd_trans (Nat.pow_dvd_pow 2 hk) (pow_dvd_pow_of_dvd hd2 k)
      have hnot5 : ¬ (5 ∣ n) := by omega
      have hnot5k : ¬ (5 ∣ n ^ k) := fun hd => hnot5 (Nat.prime_five.dvd_of_dvd_pow hd)
      have hmod10 : n ^ k % 10 = 2 ∨ n ^ k % 10 = 4 ∨
          n ^ k % 10 = 6 ∨ n ^ k % 10 = 8 :=
        mod10_of_even_not_five (n ^ k) (dvd_pow hd2 (by omega)) hnot5k
      exact h2 n k hn hk hrest heven h10 h32 hmod10 hmir hpal
    · have hcop : Nat.Coprime n 10 := by
        have hg : Nat.gcd n 10 = 1 := by
          have h2 : ¬ (2 ∣ n) := by omega
          have h5' : ¬ (5 ∣ n) := by omega
          have hd := Nat.gcd_dvd_right n 10
          have hdl := Nat.gcd_dvd_left n 10
          have hle : Nat.gcd n 10 ≤ 10 := Nat.le_of_dvd (by norm_num) hd
          have hpos : 0 < Nat.gcd n 10 := Nat.gcd_pos_of_pos_right n (by norm_num)
          interval_cases hg : Nat.gcd n 10 <;>
            first
            | rfl
            | exact False.elim (h2 hdl)
            | exact False.elim (h5' hdl)
            | exact False.elim (h2 (dvd_trans (by norm_num : (2 : ℕ) ∣ 10) hdl))
            | norm_num at hd
        exact hg
      by_cases hfam : k = 5 ∧ ∃ m : ℕ, 1 ≤ m ∧ n = 10 ^ m + 1
      · rcases hfam with ⟨rfl, m, hm, rfl⟩
        exact not_pal_pow_five_ten_pow_add_one hm hpal
      · exact h3 n k hn hk hrest hcop hfam hmir hpal

end OMA.R_oeis_a339624_R1_H2_R3
