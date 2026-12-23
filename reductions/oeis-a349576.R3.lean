import OMAStatements.S_oeis_a349576

-- Reduction oeis-a349576.R3 of A349576: Recurrence a(1) = 1, a(2) = 5; a(n) = (a(n-1) + a(n-2))/GCD(a(n-1),a(n-2)) + 1.
-- Credit: @chelindos-eng
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Strengthens oeis-a349576.R2 by proving directly (with no open hypotheses):
--   1. The exact 6-state mod-8 automaton for (pair n) and its step-phase parity law:
--      every eventual period p satisfies 3 ∣ p and
--      (p / 3) % 2 = (#{i < p : (N + i) % 3 = 0 ∧ gcd(pair (N+i)) % 4 = 3}) % 2.
--   2. No eventual period p ≤ 3 exists (so p ≥ 6).
--   3. The period gcd-product budget 2 ^ p < ∏ i < p, gcd(pair (N+i)).
--      (Adapted from oeis-a349576.R1 by @GearoidDC.)
--   4. The uniform effective cycle height bound: every term on a periodic tail of length p ≥ 2
--      satisfies a n ≤ (6 * 9 ^ p) ^ (2 ^ R), where R is the number of nontrivial gcds per period.
--      (Formalizing the affine-determinant cutoff bound noted on the desk by @Ho2ru.)
--
-- Splits the remaining problem into two disjoint parity cases (H1: even p ≥ 6; H2: odd p ≥ 9),
-- each carrying the exact mod-8 shortcut parity, gcd-product budget, and effective height bound.

namespace OMA.R_oeis_a349576_R3

open Finset OMA.S_oeis_a349576

/-! ### 1. Exact 6-state mod-8 automaton and shortcut parity -/

private lemma pair_mod8 (n : ℕ) :
    ((pair n).1 % 8 = 1 ∧ (pair n).2 % 8 = 5 ∧ n % 3 = 0) ∨
    ((pair n).1 % 8 = 5 ∧ (pair n).2 % 8 = 7 ∧ n % 3 = 1) ∨
    ((pair n).1 % 8 = 7 ∧ (pair n).2 % 8 = 5 ∧ n % 3 = 2) ∨
    ((pair n).1 % 8 = 5 ∧ (pair n).2 % 8 = 5 ∧ n % 3 = 0) ∨
    ((pair n).1 % 8 = 5 ∧ (pair n).2 % 8 = 3 ∧ n % 3 = 1) ∨
    ((pair n).1 % 8 = 3 ∧ (pair n).2 % 8 = 1 ∧ n % 3 = 2) := by
  induction n with
  | zero => left; decide
  | succ n ih =>
    let x := (pair n).1
    let y := (pair n).2
    let g := y.gcd x
    let q := (y + x) / g
    have hdvd : g ∣ y + x := Nat.dvd_add (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right y x)
    have hmul : q * g = y + x := Nat.div_mul_cancel hdvd
    have hgdvd : g ∣ y := Nat.gcd_dvd_left y x
    have hyodd : y % 2 = 1 := by
      rcases ih with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
    have hgodd : g % 2 = 1 := by
      by_contra hne
      have h2g : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
      have h2y : 2 ∣ y := Nat.dvd_trans h2g hgdvd
      omega
    have hmul8 : (q % 8) * (g % 8) % 8 = (y + x) % 8 := by
      rw [← Nat.mul_mod, hmul]
    have hg8 : g % 8 = 1 ∨ g % 8 = 3 ∨ g % 8 = 5 ∨ g % 8 = 7 := by omega
    change (y % 8 = 1 ∧ (q + 1) % 8 = 5 ∧ (n + 1) % 3 = 0) ∨
           (y % 8 = 5 ∧ (q + 1) % 8 = 7 ∧ (n + 1) % 3 = 1) ∨
           (y % 8 = 7 ∧ (q + 1) % 8 = 5 ∧ (n + 1) % 3 = 2) ∨
           (y % 8 = 5 ∧ (q + 1) % 8 = 5 ∧ (n + 1) % 3 = 0) ∨
           (y % 8 = 5 ∧ (q + 1) % 8 = 3 ∧ (n + 1) % 3 = 1) ∨
           (y % 8 = 3 ∧ (q + 1) % 8 = 1 ∧ (n + 1) % 3 = 2)
    rcases ih with ⟨hx, hy, hn⟩ | ⟨hx, hy, hn⟩ | ⟨hx, hy, hn⟩ |
                   ⟨hx, hy, hn⟩ | ⟨hx, hy, hn⟩ | ⟨hx, hy, hn⟩
    · have hs : (y + x) % 8 = 6 := by omega
      rw [hs] at hmul8
      rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8
      · right; left; exact ⟨hy, by omega, by omega⟩
      · right; right; right; right; left; exact ⟨hy, by omega, by omega⟩
      · right; left; exact ⟨hy, by omega, by omega⟩
      · right; right; right; right; left; exact ⟨hy, by omega, by omega⟩
    · have hs : (y + x) % 8 = 4 := by omega
      rw [hs] at hmul8
      have hq : q % 8 = 4 := by rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8 <;> omega
      right; right; left; exact ⟨hy, by omega, by omega⟩
    · have hs : (y + x) % 8 = 4 := by omega
      rw [hs] at hmul8
      have hq : q % 8 = 4 := by rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8 <;> omega
      right; right; right; left; exact ⟨hy, by omega, by omega⟩
    · have hs : (y + x) % 8 = 2 := by omega
      rw [hs] at hmul8
      rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8
      · right; right; right; right; left; exact ⟨hy, by omega, by omega⟩
      · right; left; exact ⟨hy, by omega, by omega⟩
      · right; right; right; right; left; exact ⟨hy, by omega, by omega⟩
      · right; left; exact ⟨hy, by omega, by omega⟩
    · have hs : (y + x) % 8 = 0 := by omega
      rw [hs] at hmul8
      have hq : q % 8 = 0 := by rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8 <;> omega
      right; right; right; right; right; exact ⟨hy, by omega, by omega⟩
    · have hs : (y + x) % 8 = 4 := by omega
      rw [hs] at hmul8
      have hq : q % 8 = 4 := by rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8 <;> omega
      left; exact ⟨hy, by omega, by omega⟩

private lemma pair_pos (n : ℕ) : 0 < (pair n).1 ∧ 0 < (pair n).2 := by
  rcases pair_mod8 n with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
                       ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega

private lemma pair_odd (n : ℕ) : (pair n).1 % 2 = 1 ∧ (pair n).2 % 2 = 1 := by
  rcases pair_mod8 n with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
                       ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega

private lemma pair_not_three_three (n : ℕ) : ¬ ((pair n).1 = 3 ∧ (pair n).2 = 3) := by
  rintro ⟨h1, h2⟩
  rcases pair_mod8 n with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ |
                       ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> omega

private lemma state_phase_step (n : ℕ) :
    let idx (p : ℕ × ℕ) : ℕ :=
      if p.1 % 8 = 1 then 0
      else if p.1 % 8 = 7 then 2
      else if p.1 % 8 = 3 then 5
      else if p.2 % 8 = 7 then 1
      else if p.2 % 8 = 5 then 3
      else 4
    idx (pair (n + 1)) % 6 =
      (idx (pair n) + 1 +
        if n % 3 = 0 ∧ (pair n).2.gcd (pair n).1 % 4 = 3 then 3 else 0) % 6 := by
  intro idx
  let x := (pair n).1
  let y := (pair n).2
  let g := y.gcd x
  let q := (y + x) / g
  have hdvd : g ∣ y + x := Nat.dvd_add (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right y x)
  have hmul : q * g = y + x := Nat.div_mul_cancel hdvd
  have hgdvd : g ∣ y := Nat.gcd_dvd_left y x
  have hyodd : y % 2 = 1 := (pair_odd n).2
  have hgodd : g % 2 = 1 := by
    by_contra hne
    have h2g : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
    have h2y : 2 ∣ y := Nat.dvd_trans h2g hgdvd
    omega
  have hmul8 : (q % 8) * (g % 8) % 8 = (y + x) % 8 := by
    rw [← Nat.mul_mod, hmul]
  have hg8 : g % 8 = 1 ∨ g % 8 = 3 ∨ g % 8 = 5 ∨ g % 8 = 7 := by omega
  have hmod8 := pair_mod8 n
  dsimp only [idx]
  change (if y % 8 = 1 then 0 else if y % 8 = 7 then 2 else if y % 8 = 3 then 5
          else if (q + 1) % 8 = 7 then 1 else if (q + 1) % 8 = 5 then 3 else 4) % 6 =
         ((if x % 8 = 1 then 0 else if x % 8 = 7 then 2 else if x % 8 = 3 then 5
           else if y % 8 = 7 then 1 else if y % 8 = 5 then 3 else 4) + 1 +
           if n % 3 = 0 ∧ g % 4 = 3 then 3 else 0) % 6
  rcases hmod8 with ⟨hx, hy, hn⟩ | ⟨hx, hy, hn⟩ | ⟨hx, hy, hn⟩ |
                    ⟨hx, hy, hn⟩ | ⟨hx, hy, hn⟩ | ⟨hx, hy, hn⟩
  · have hx' : x % 8 = 1 := hx; have hy' : y % 8 = 5 := hy
    have hs : (y + x) % 8 = 6 := by omega
    rw [hs] at hmul8
    rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8
    · have hq : q % 8 = 6 := by omega
      have hq1 : (q + 1) % 8 = 7 := by omega
      have hg4 : ¬ g % 4 = 3 := by omega
      simp only [hx', hy', hn, hq1, hg4, and_false, if_true, if_false]; decide
    · have hq : q % 8 = 2 := by omega
      have hq1 : (q + 1) % 8 = 3 := by omega
      have hg4 : g % 4 = 3 := by omega
      simp only [hx', hy', hn, hq1, hg4, and_self, if_true]; decide
    · have hq : q % 8 = 6 := by omega
      have hq1 : (q + 1) % 8 = 7 := by omega
      have hg4 : ¬ g % 4 = 3 := by omega
      simp only [hx', hy', hn, hq1, hg4, and_false, if_true, if_false]; decide
    · have hq : q % 8 = 2 := by omega
      have hq1 : (q + 1) % 8 = 3 := by omega
      have hg4 : g % 4 = 3 := by omega
      simp only [hx', hy', hn, hq1, hg4, and_self, if_true]; decide
  · have hx' : x % 8 = 5 := hx; have hy' : y % 8 = 7 := hy
    have hs : (y + x) % 8 = 4 := by omega
    rw [hs] at hmul8
    have hq : q % 8 = 4 := by rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8 <;> omega
    have hq1 : (q + 1) % 8 = 5 := by omega
    simp [hx', hy', hn, hq1]
  · have hx' : x % 8 = 7 := hx; have hy' : y % 8 = 5 := hy
    have hs : (y + x) % 8 = 4 := by omega
    rw [hs] at hmul8
    have hq : q % 8 = 4 := by rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8 <;> omega
    have hq1 : (q + 1) % 8 = 5 := by omega
    simp [hx', hy', hn, hq1]
  · have hx' : x % 8 = 5 := hx; have hy' : y % 8 = 5 := hy
    have hs : (y + x) % 8 = 2 := by omega
    rw [hs] at hmul8
    rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8
    · have hq : q % 8 = 2 := by omega
      have hq1 : (q + 1) % 8 = 3 := by omega
      have hg4 : ¬ g % 4 = 3 := by omega
      simp only [hx', hy', hn, hq1, hg4, and_false, if_true, if_false]; decide
    · have hq : q % 8 = 6 := by omega
      have hq1 : (q + 1) % 8 = 7 := by omega
      have hg4 : g % 4 = 3 := by omega
      simp only [hx', hy', hn, hq1, hg4, and_self, if_true]; decide
    · have hq : q % 8 = 2 := by omega
      have hq1 : (q + 1) % 8 = 3 := by omega
      have hg4 : ¬ g % 4 = 3 := by omega
      simp only [hx', hy', hn, hq1, hg4, and_false, if_true, if_false]; decide
    · have hq : q % 8 = 6 := by omega
      have hq1 : (q + 1) % 8 = 7 := by omega
      have hg4 : g % 4 = 3 := by omega
      simp only [hx', hy', hn, hq1, hg4, and_self, if_true]; decide
  · have hx' : x % 8 = 5 := hx; have hy' : y % 8 = 3 := hy
    have hs : (y + x) % 8 = 0 := by omega
    rw [hs] at hmul8
    have hq : q % 8 = 0 := by rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8 <;> omega
    have hq1 : (q + 1) % 8 = 1 := by omega
    simp [hx', hy', hn, hq1]
  · have hx' : x % 8 = 3 := hx; have hy' : y % 8 = 1 := hy
    have hs : (y + x) % 8 = 4 := by omega
    rw [hs] at hmul8
    have hq : q % 8 = 4 := by rcases hg8 with hg | hg | hg | hg <;> rw [hg] at hmul8 <;> omega
    have hq1 : (q + 1) % 8 = 5 := by omega
    simp [hx', hy', hn, hq1]

private lemma period_phase_parity {N p : ℕ} (hper : pair (N + p) = pair N) :
    3 ∣ p ∧
    (p / 3) % 2 =
      ((range p).filter (fun i => (N + i) % 3 = 0 ∧
        (pair (N + i)).2.gcd (pair (N + i)).1 % 4 = 3)).card % 2 := by
  let idx (q : ℕ × ℕ) : ℕ :=
    if q.1 % 8 = 1 then 0
    else if q.1 % 8 = 7 then 2
    else if q.1 % 8 = 3 then 5
    else if q.2 % 8 = 7 then 1
    else if q.2 % 8 = 5 then 3
    else 4
  have hacc : ∀ k : ℕ,
      idx (pair (N + k)) % 6 =
        (idx (pair N) + k +
          3 * ((range k).filter (fun i => (N + i) % 3 = 0 ∧
            (pair (N + i)).2.gcd (pair (N + i)).1 % 4 = 3)).card) % 6 := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hstep : idx (pair (N + (k + 1))) % 6 =
          (idx (pair (N + k)) + 1 +
            if (N + k) % 3 = 0 ∧ (pair (N + k)).2.gcd (pair (N + k)).1 % 4 = 3
            then 3 else 0) % 6 := by
        simpa [Nat.add_assoc, idx] using state_phase_step (N + k)
      rw [hstep, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hcond
      · rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · omega
  have h0 := hacc p
  rw [hper] at h0
  constructor <;> omega

/-! ### 2. Elimination of periods p ≤ 3 -/

private lemma no_odd_3cycle_ord {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hox : x % 2 = 1) (hoy : y % 2 = 1) (hoz : z % 2 = 1)
    (hnot : ¬ (x = 3 ∧ y = 3 ∧ z = 3))
    (hyz : y ≤ z) (hzx : z ≤ x)
    (h0 : y.gcd x * (z - 1) = x + y)
    (h1 : z.gcd y * (x - 1) = y + z)
    (h2 : x.gcd z * (y - 1) = z + x) : False := by
  set d0 := y.gcd x
  set d1 := z.gcd y
  set d2 := x.gcd z
  have hd0_pos : 0 < d0 := Nat.gcd_pos_of_pos_left _ hy
  have hd1_pos : 0 < d1 := Nat.gcd_pos_of_pos_left _ hz
  have hd2_pos : 0 < d2 := Nat.gcd_pos_of_pos_left _ hx
  have hd0_odd : d0 % 2 = 1 := by
    by_contra h
    have h2y : 2 ∣ y := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.gcd_dvd_left y x)
    omega
  have hd1_odd : d1 % 2 = 1 := by
    by_contra h
    have h2z : 2 ∣ z := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.gcd_dvd_left z y)
    omega
  have hd2_odd : d2 % 2 = 1 := by
    by_contra h
    have h2x : 2 ∣ x := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.gcd_dvd_left x z)
    omega
  have hd1_eq : d1 = 1 := by
    by_contra hne
    have hd1_ge : 3 ≤ d1 := by omega
    have hle : 3 * (x - 1) ≤ y + z := by nlinarith
    have hx3 : x = 3 := by
      by_cases hx1 : x = 1
      · rw [hx1] at h1; simp at h1; omega
      · omega
    subst hx3
    have hy3 : y = 3 := by nlinarith
    have hz3 : z = 3 := by nlinarith
    exact hnot ⟨rfl, hy3, hz3⟩
  have hx_eq : x = y + z + 1 := by rw [hd1_eq, Nat.one_mul] at h1; omega
  have hd0_ge : 3 ≤ d0 := by
    by_contra h
    have : d0 = 1 := by omega
    rw [this, Nat.one_mul] at h0
    omega
  have hd2_ge : 3 ≤ d2 := by
    by_contra h
    have : d2 = 1 := by omega
    rw [this, Nat.one_mul] at h2
    omega
  have hd0_dvd_z1 : d0 ∣ z + 1 := by
    have hdy : d0 ∣ y := Nat.gcd_dvd_left y x
    have hdx : d0 ∣ x := Nat.gcd_dvd_right y x
    rw [hx_eq] at hdx
    have : d0 ∣ y + (z + 1) := by simpa [Nat.add_assoc] using hdx
    exact (Nat.dvd_add_right hdy).mp this
  have hd2_dvd_y1 : d2 ∣ y + 1 := by
    have hdz : d2 ∣ z := Nat.gcd_dvd_right x z
    have hdx : d2 ∣ x := Nat.gcd_dvd_left x z
    rw [hx_eq] at hdx
    have : d2 ∣ z + (y + 1) := by
      rw [show z + (y + 1) = y + z + 1 by omega]; exact hdx
    exact (Nat.dvd_add_right hdz).mp this
  have hz_ge : d0 ≤ z + 1 := Nat.le_of_dvd (by omega) hd0_dvd_z1
  have hy_ge : d2 ≤ y + 1 := Nat.le_of_dvd (by omega) hd2_dvd_y1
  have h0' : d0 * z = 2 * y + z + 1 + d0 := by
    have : d0 * (z - 1) + d0 = d0 * z := by
      calc d0 * (z - 1) + d0 = d0 * (z - 1 + 1) := by ring
        _ = d0 * z := by congr 1; omega
    omega
  have hd0_eq : d0 = 3 := by
    by_contra hne
    have hd0_5 : 5 ≤ d0 := by omega
    nlinarith
  have hz_eq : z = y + 2 := by rw [hd0_eq] at h0'; omega
  have h2' : d2 * y = 3 * y + 5 + d2 := by
    have : d2 * (y - 1) + d2 = d2 * y := by
      calc d2 * (y - 1) + d2 = d2 * (y - 1 + 1) := by ring
        _ = d2 * y := by congr 1; omega
    omega
  have hd2_le : d2 ≤ 5 := by nlinarith
  have hd2_cases : d2 = 3 ∨ d2 = 5 := by omega
  rcases hd2_cases with h | h
  · rw [h] at h2'; omega
  · rw [h] at h2'
    have hy5 : y = 5 := by omega
    have h3y : 3 ∣ y := by rw [← hd0_eq]; exact Nat.gcd_dvd_left y x
    omega

private lemma no_odd_3cycle {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hox : x % 2 = 1) (hoy : y % 2 = 1) (hoz : z % 2 = 1)
    (hnot : ¬ (x = 3 ∧ y = 3 ∧ z = 3))
    (h0 : y.gcd x * (z - 1) = x + y)
    (h1 : z.gcd y * (x - 1) = y + z)
    (h2 : x.gcd z * (y - 1) = z + x) : False := by
  have sym : ∀ {a b c : ℕ}, 0 < a → 0 < b → 0 < c →
      a % 2 = 1 → b % 2 = 1 → c % 2 = 1 →
      ¬ (a = 3 ∧ b = 3 ∧ c = 3) → b ≤ a → c ≤ a →
      b.gcd a * (c - 1) = a + b →
      c.gcd b * (a - 1) = b + c →
      a.gcd c * (b - 1) = c + a → False := by
    intro a b c ha hb hc hoa hob hoc hnt hba hca e0 e1 e2
    rcases le_total b c with hbc | hcb
    · exact no_odd_3cycle_ord ha hb hc hoa hob hoc hnt hbc hca e0 e1 e2
    · exact no_odd_3cycle_ord ha hc hb hoa hoc hob
        (fun ⟨p, q, r⟩ => hnt ⟨p, r, q⟩) hcb hba
        (by rw [Nat.gcd_comm, Nat.add_comm]; exact e2)
        (by rw [Nat.gcd_comm, Nat.add_comm]; exact e1)
        (by rw [Nat.gcd_comm, Nat.add_comm]; exact e0)
  by_cases hxy : y ≤ x
  · by_cases hxz : z ≤ x
    · exact sym hx hy hz hox hoy hoz hnot hxy hxz h0 h1 h2
    · exact sym hz hx hy hoz hox hoy (fun ⟨a, b, c⟩ => hnot ⟨b, c, a⟩)
        (by omega) (by omega) h2 h0 h1
  · by_cases hyz : z ≤ y
    · exact sym hy hz hx hoy hoz hox (fun ⟨a, b, c⟩ => hnot ⟨c, a, b⟩)
        hyz (by omega) h1 h2 h0
    · exact sym hz hx hy hoz hox hoy (fun ⟨a, b, c⟩ => hnot ⟨b, c, a⟩)
        (by omega) (by omega) h2 h0 h1

private lemma no_period_three {N : ℕ} (hper : pair (N + 3) = pair N) : False := by
  let x := (pair N).1
  let y := (pair N).2
  let z := (pair (N + 1)).2
  let w := (pair (N + 2)).2
  have hw : w = x := by
    exact congrArg Prod.fst hper
  have hu : (pair (N + 3)).2 = y := by
    exact congrArg Prod.snd hper
  have eq0 : y.gcd x * (z - 1) = x + y := by
    have hmul : ((y + x) / y.gcd x) * y.gcd x = y + x :=
      Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right y x))
    have hz_eq : z = (y + x) / y.gcd x + 1 := rfl
    rw [hz_eq, Nat.add_sub_cancel, Nat.mul_comm, hmul, Nat.add_comm]
  have eq1 : z.gcd y * (x - 1) = y + z := by
    have hmul : ((z + y) / z.gcd y) * z.gcd y = z + y :=
      Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left z y) (Nat.gcd_dvd_right z y))
    have hw_eq : x = (z + y) / z.gcd y + 1 := by
      rw [← hw]; rfl
    rw [hw_eq, Nat.add_sub_cancel, Nat.mul_comm, hmul, Nat.add_comm]
  have eq2 : x.gcd z * (y - 1) = z + x := by
    have hmul : ((w + z) / w.gcd z) * w.gcd z = w + z :=
      Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left w z) (Nat.gcd_dvd_right w z))
    have hu_eq : y = (w + z) / w.gcd z + 1 := by
      rw [← hu]; rfl
    rw [hu_eq, Nat.add_sub_cancel, Nat.mul_comm, ← hw, hmul, Nat.add_comm]
  have hpx := pair_pos N
  have hpy := pair_pos (N + 1)
  have hox := pair_odd N
  have hoy := pair_odd (N + 1)
  have hnt : ¬ (x = 3 ∧ y = 3 ∧ z = 3) := fun ⟨a, b, _⟩ => pair_not_three_three N ⟨a, b⟩
  exact no_odd_3cycle hpx.1 hpx.2 hpy.2 hox.1 hox.2 hoy.2 hnt eq0 eq1 eq2

/-! ### 3. Period gcd-product budget (adapted from oeis-a349576.R1 by @GearoidDC) -/

private lemma growth_step (i : ℕ) :
    4 * ((pair i).1 * (pair i).2 ^ 2) <
      ((pair (i + 1)).1 * (pair (i + 1)).2 ^ 2) * ((pair i).2.gcd (pair i).1) ^ 2 := by
  let x := (pair i).1
  let y := (pair i).2
  let g := y.gcd x
  let z := (y + x) / g + 1
  have hy : 0 < y := (pair_pos i).2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hy
  have dvd : g ∣ y + x := Nat.dvd_add (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right y x)
  have recover : z * g = y + x + g := by
    dsimp [z]
    rw [Nat.add_mul, Nat.div_mul_cancel dvd, Nat.one_mul]
  have hsum : y + x < z * g := by omega
  have hs : 4 * x * y < (z * g) ^ 2 :=
    (by simpa [add_comm, mul_assoc] using four_mul_le_sq_add x y :
      4 * x * y ≤ (y + x) ^ 2).trans_lt (Nat.pow_lt_pow_left hsum (by decide))
  change 4 * (x * y ^ 2) < (y * z ^ 2) * g ^ 2
  calc
    4 * (x * y ^ 2) = (4 * x * y) * y := by ring
    _ < (z * g) ^ 2 * y := Nat.mul_lt_mul_of_pos_right hs hy
    _ = _ := by ring

private lemma segment (s k : ℕ) :
    4 ^ k * ((pair s).1 * (pair s).2 ^ 2) ≤
      ((pair (s + k)).1 * (pair (s + k)).2 ^ 2) *
        (∏ j ∈ range k, (pair (s + j)).2.gcd (pair (s + j)).1) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_pow, pow_succ]
    have hs := Nat.mul_le_mul_right ((∏ j ∈ range k, (pair (s + j)).2.gcd (pair (s + j)).1) ^ 2)
      (growth_step (s + k)).le
    calc
      _ = 4 * (4 ^ k * ((pair s).1 * (pair s).2 ^ 2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 ih
      _ = _ := by ac_rfl
      _ ≤ _ := hs
      _ = _ := by simp only [Nat.add_assoc]; ring

private lemma period_budget {s p : ℕ} (hp : 0 < p) (h : pair (s + p) = pair s) :
    2 ^ p < ∏ j ∈ range p, (pair (s + j)).2.gcd (pair (s + j)).1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let V (j : ℕ) := (pair j).1 * (pair j).2 ^ 2
  let P := ∏ j ∈ range k, (pair (s + j)).2.gcd (pair (s + j)).1
  let g := (pair (s + k)).2.gcd (pair (s + k)).1
  have hP : 0 < P := Finset.prod_pos fun i _ =>
    Nat.gcd_pos_of_pos_left _ (pair_pos (s + i)).2
  have h0 : 4 ^ k * V s ≤ V (s + k) * P ^ 2 := segment s k
  have h1 : 4 * V (s + k) < V s * g ^ 2 := by
    have e := growth_step (s + k)
    rw [show s + k + 1 = s + (k + 1) by omega, h] at e
    exact e
  have final : (2 ^ (k + 1)) ^ 2 * V s < (P * g) ^ 2 * V s := calc
    _ = 4 * (4 ^ k * V s) := by rw [pow_right_comm]; norm_num; ring
    _ ≤ 4 * (V (s + k) * P ^ 2) := Nat.mul_le_mul_left _ h0
    _ = (4 * V (s + k)) * P ^ 2 := by ring
    _ < (V s * g ^ 2) * P ^ 2 := Nat.mul_lt_mul_of_pos_right h1 (pow_pos hP _)
    _ = _ := by ring
  rw [Finset.prod_range_succ]
  change 2 ^ (k + 1) < P * g
  by_contra! hle
  exact final.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2))

/-! ### 4. Uniform effective cycle height bound -/

private lemma pair_periodic_shift {s p : ℕ} (hper : pair (s + p) = pair s) :
    ∀ k : ℕ, pair (s + k + p) = pair (s + k) := by
  intro k
  induction k with
  | zero => simpa using hper
  | succ k ih =>
    rw [show s + (k + 1) + p = (s + k + p) + 1 by omega,
        show s + (k + 1) = (s + k) + 1 by omega]
    show ((pair (s + k + p)).2,
      ((pair (s + k + p)).2 + (pair (s + k + p)).1) / Nat.gcd (pair (s + k + p)).2 (pair (s + k + p)).1 + 1) =
      ((pair (s + k)).2,
      ((pair (s + k)).2 + (pair (s + k)).1) / Nat.gcd (pair (s + k)).2 (pair (s + k)).1 + 1)
    rw [ih]

private lemma affine_cutoff_exists {s M q : ℕ}
    (hmax : ∀ j : ℕ, (pair (s + j)).1 ≤ M)
    (hq1 : 1 ≤ q) (_hqM : q ≤ M) :
    ∀ k : ℕ,
      let E := 1 + (2 * M) / q
      let D := ∏ j ∈ (range k).filter (fun j => (pair (s + j)).2.gcd (pair (s + j)).1 < q),
                 (pair (s + j)).2.gcd (pair (s + j)).1
      ∃ a b e c d z : ℕ,
        D * (pair (s + k)).1 = a * (pair s).1 + b * (pair s).2 + e ∧
        D * (pair (s + k)).2 = c * (pair s).1 + d * (pair s).2 + z ∧
        a ≤ D * 3 ^ k ∧ b ≤ D * 3 ^ k ∧ c ≤ D * 3 ^ k ∧ d ≤ D * 3 ^ k ∧
        e ≤ D * 3 ^ k * E ∧ z ≤ D * 3 ^ k * E ∧
        (1 ≤ k → 0 < z) ∧ (2 ≤ k → 0 < e) ∧
        ((a : ℤ) * d - (b : ℤ) * c = 0 ∨
         (a : ℤ) * d - (b : ℤ) * c = (D : ℤ) ∨
         (a : ℤ) * d - (b : ℤ) * c = -(D : ℤ)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, 0, 0, 0, 1, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · right; left; simp
  | succ k ih =>
    intro E D'
    set D := ∏ j ∈ (range k).filter (fun j => (pair (s + j)).2.gcd (pair (s + j)).1 < q),
               (pair (s + j)).2.gcd (pair (s + j)).1
    set g := (pair (s + k)).2.gcd (pair (s + k)).1
    obtain ⟨a, b, e, c, d, z, h1, h2, ha, hb, hc, hd, he, hz, hzpos, hepos, hdet⟩ := ih
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (pair_pos (s + k)).2
    have hD_pos : 0 < D := Finset.prod_pos fun j _ =>
      Nat.gcd_pos_of_pos_left _ (pair_pos (s + j)).2
    have hE_pos : 1 ≤ E := Nat.le_add_right 1 _
    have hpow : 0 < 3 ^ k := by positivity
    have hx_eq : (pair (s + (k + 1))).1 = (pair (s + k)).2 := rfl
    have hy_eq : (pair (s + (k + 1))).2 =
        ((pair (s + k)).2 + (pair (s + k)).1) / g + 1 := rfl
    by_cases hlt : g < q
    · have hD' : D' = D * g := by
        dsimp [D']
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hlt,
            Finset.prod_insert (by simp)]
        ring
      have hdiv : g ∣ (pair (s + k)).2 + (pair (s + k)).1 :=
        Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hmul : (pair (s + (k + 1))).2 * g = (pair (s + k)).2 + (pair (s + k)).1 + g := by
        rw [hy_eq, Nat.add_mul, Nat.div_mul_cancel hdiv, Nat.one_mul]
      refine ⟨g * c, g * d, g * z, a + c, b + d, e + z + D * g, ?_, ?_,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hD', hx_eq]
        calc D * g * (pair (s + k)).2
            = g * (D * (pair (s + k)).2) := by ring
          _ = g * (c * (pair s).1 + d * (pair s).2 + z) := by rw [h2]
          _ = g * c * (pair s).1 + g * d * (pair s).2 + g * z := by ring
      · rw [hD']
        calc D * g * (pair (s + (k + 1))).2
            = D * ((pair (s + (k + 1))).2 * g) := by ring
          _ = D * ((pair (s + k)).2 + (pair (s + k)).1 + g) := by rw [hmul]
          _ = D * (pair (s + k)).1 + D * (pair (s + k)).2 + D * g := by ring
          _ = (a * (pair s).1 + b * (pair s).2 + e) +
              (c * (pair s).1 + d * (pair s).2 + z) + D * g := by rw [h1, h2]
          _ = (a + c) * (pair s).1 + (b + d) * (pair s).2 + (e + z + D * g) := by ring
      · rw [hD', pow_succ]
        calc g * c ≤ g * (D * 3 ^ k) := Nat.mul_le_mul_left g hc
          _ = D * g * 3 ^ k * 1 := by ring
          _ ≤ D * g * 3 ^ k * 3 := Nat.mul_le_mul_left _ (by decide)
          _ = D * g * (3 ^ k * 3) := by ring
      · rw [hD', pow_succ]
        calc g * d ≤ g * (D * 3 ^ k) := Nat.mul_le_mul_left g hd
          _ = D * g * 3 ^ k * 1 := by ring
          _ ≤ D * g * 3 ^ k * 3 := Nat.mul_le_mul_left _ (by decide)
          _ = D * g * (3 ^ k * 3) := by ring
      · rw [hD', pow_succ]
        calc a + c ≤ D * 3 ^ k + D * 3 ^ k := Nat.add_le_add ha hc
          _ = 2 * (D * 3 ^ k) := by ring
          _ ≤ (3 * g) * (D * 3 ^ k) := Nat.mul_le_mul_right _ (by omega)
          _ = D * g * (3 ^ k * 3) := by ring
      · rw [hD', pow_succ]
        calc b + d ≤ D * 3 ^ k + D * 3 ^ k := Nat.add_le_add hb hd
          _ = 2 * (D * 3 ^ k) := by ring
          _ ≤ (3 * g) * (D * 3 ^ k) := Nat.mul_le_mul_right _ (by omega)
          _ = D * g * (3 ^ k * 3) := by ring
      · rw [hD', pow_succ]
        calc g * z ≤ g * (D * 3 ^ k * E) := Nat.mul_le_mul_left g hz
          _ = D * g * 3 ^ k * E * 1 := by ring
          _ ≤ D * g * 3 ^ k * E * 3 := Nat.mul_le_mul_left _ (by decide)
          _ = D * g * (3 ^ k * 3) * E := by ring
      · rw [hD', pow_succ]
        have hDg_le : D * g ≤ D * g * 3 ^ k * E := by
          have h1' : 1 ≤ 3 ^ k * E := Nat.mul_pos hpow hE_pos
          calc D * g = D * g * 1 := by ring
            _ ≤ D * g * (3 ^ k * E) := Nat.mul_le_mul_left _ h1'
            _ = D * g * 3 ^ k * E := by ring
        calc e + z + D * g
            ≤ D * 3 ^ k * E + D * 3 ^ k * E + D * g * 3 ^ k * E :=
              Nat.add_le_add (Nat.add_le_add he hz) hDg_le
          _ ≤ D * g * 3 ^ k * E + D * g * 3 ^ k * E + D * g * 3 ^ k * E := by
              have hle : D * 3 ^ k * E ≤ D * g * 3 ^ k * E := by
                calc D * 3 ^ k * E = (D * 3 ^ k * E) * 1 := by ring
                  _ ≤ (D * 3 ^ k * E) * g := Nat.mul_le_mul_left _ hg_pos
                  _ = D * g * 3 ^ k * E := by ring
              exact Nat.add_le_add_right (Nat.add_le_add hle hle) _
          _ = D * g * (3 ^ k * 3) * E := by ring
      · intro _
        exact Nat.add_pos_right _ (Nat.mul_pos hD_pos hg_pos)
      · intro hk; exact Nat.mul_pos hg_pos (hzpos (by omega))
      · have hdet' : ((g * c : ℕ) : ℤ) * ((b + d : ℕ) : ℤ) -
            ((g * d : ℕ) : ℤ) * ((a + c : ℕ) : ℤ) =
            -(g : ℤ) * ((a : ℤ) * d - (b : ℤ) * c) := by push_cast; ring
        rw [hD', hdet']
        rcases hdet with h0 | hpos | hneg
        · left; rw [h0]; ring
        · right; right; rw [hpos]; push_cast; ring
        · right; left; rw [hneg]; push_cast; ring
    · have hge : q ≤ g := Nat.le_of_not_lt hlt
      have hD' : D' = D := by
        dsimp [D']
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hlt]
      set v := (pair (s + (k + 1))).2
      have hv_pos : 0 < v := (pair_pos (s + (k + 1))).2
      have hv_le : v ≤ E := by
        have h1M : (pair (s + k)).1 ≤ M := hmax k
        have h2M : (pair (s + k)).2 ≤ M := hmax (k + 1)
        have hsum : (pair (s + k)).2 + (pair (s + k)).1 ≤ 2 * M := by omega
        have hdiv : ((pair (s + k)).2 + (pair (s + k)).1) / g ≤ (2 * M) / q := by
          calc ((pair (s + k)).2 + (pair (s + k)).1) / g
              ≤ (2 * M) / g := Nat.div_le_div_right hsum
            _ ≤ (2 * M) / q := Nat.div_le_div_left hge (by omega)
        change ((pair (s + k)).2 + (pair (s + k)).1) / g + 1 ≤ 1 + (2 * M) / q
        rw [Nat.add_comm]
        exact Nat.add_le_add_left hdiv 1
      refine ⟨c, d, z, 0, 0, D * v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hD', hx_eq]; exact h2
      · rw [hD']; simp [v]
      · rw [hD', pow_succ]
        calc c ≤ D * 3 ^ k := hc
          _ = D * 3 ^ k * 1 := by ring
          _ ≤ D * 3 ^ k * 3 := Nat.mul_le_mul_left _ (by decide)
          _ = D * (3 ^ k * 3) := by ring
      · rw [hD', pow_succ]
        calc d ≤ D * 3 ^ k := hd
          _ = D * 3 ^ k * 1 := by ring
          _ ≤ D * 3 ^ k * 3 := Nat.mul_le_mul_left _ (by decide)
          _ = D * (3 ^ k * 3) := by ring
      · simp
      · simp
      · rw [hD', pow_succ]
        calc z ≤ D * 3 ^ k * E := hz
          _ = D * 3 ^ k * E * 1 := by ring
          _ ≤ D * 3 ^ k * E * 3 := Nat.mul_le_mul_left _ (by decide)
          _ = D * (3 ^ k * 3) * E := by ring
      · rw [hD', pow_succ]
        have h1' : 1 ≤ 3 ^ k * 3 := Nat.mul_pos hpow (by decide)
        calc D * v ≤ D * E := Nat.mul_le_mul_left D hv_le
          _ = D * E * 1 := by ring
          _ ≤ D * E * (3 ^ k * 3) := Nat.mul_le_mul_left _ h1'
          _ = D * (3 ^ k * 3) * E := by ring
      · intro _; exact Nat.mul_pos hD_pos hv_pos
      · intro hk; exact hzpos (by omega)
      · left; simp

private lemma cycle_cutoff_bound {s p M q : ℕ}
    (hp : 2 ≤ p) (hper : pair (s + p) = pair s)
    (hsM : (pair s).1 = M)
    (hmax : ∀ j : ℕ, (pair (s + j)).1 ≤ M)
    (hq1 : 1 ≤ q) (hqM : q ≤ M) :
    q ≤ (6 * 9 ^ p) *
      ∏ j ∈ (range p).filter (fun j => (pair (s + j)).2.gcd (pair (s + j)).1 < q),
        (pair (s + j)).2.gcd (pair (s + j)).1 := by
  set E := 1 + (2 * M) / q
  set D := ∏ j ∈ (range p).filter (fun j => (pair (s + j)).2.gcd (pair (s + j)).1 < q),
             (pair (s + j)).2.gcd (pair (s + j)).1
  have hM_pos : 0 < M := by rw [← hsM]; exact (pair_pos s).1
  have hD_pos : 0 < D := Finset.prod_pos fun j _ =>
    Nat.gcd_pos_of_pos_left _ (pair_pos (s + j)).2
  obtain ⟨a, b, e, c, d, z, h1, h2, ha, hb, hc, hd, he, hz, hzpos, hepos, hdet⟩ :=
    affine_cutoff_exists hmax hq1 hqM p
  rw [hper] at h1 h2
  have he_p : 0 < e := hepos hp
  have hz_p : 0 < z := hzpos (by omega)
  have hx0 : 0 < (pair s).1 := (pair_pos s).1
  have hy0 : 0 < (pair s).2 := (pair_pos s).2
  have ha_lt : a < D := by
    have h1' : a * (pair s).1 < D * (pair s).1 := by
      rw [h1, Nat.add_assoc]; exact Nat.lt_add_of_pos_right (Nat.add_pos_right _ he_p)
    exact Nat.lt_of_mul_lt_mul_right h1'
  have hd_lt : d < D := by
    have h2' : d * (pair s).2 < D * (pair s).2 := by
      rw [h2, Nat.add_comm (c * (pair s).1), Nat.add_assoc]
      exact Nat.lt_add_of_pos_right (Nat.add_pos_right _ hz_p)
    exact Nat.lt_of_mul_lt_mul_right h2'
  set A := D - a
  set F := D - d
  have hA_pos : 0 < A := Nat.sub_pos_of_lt ha_lt
  have hF_pos : 0 < F := Nat.sub_pos_of_lt hd_lt
  have eA : A * (pair s).1 = b * (pair s).2 + e := by
    have hsum : A * (pair s).1 + a * (pair s).1 = D * (pair s).1 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ha_lt.le]
    have : a * (pair s).1 + (A * (pair s).1) = a * (pair s).1 + (b * (pair s).2 + e) := by
      rw [Nat.add_comm, hsum, h1, Nat.add_assoc]
    exact Nat.add_left_cancel this
  have eF : F * (pair s).2 = c * (pair s).1 + z := by
    have hsum : F * (pair s).2 + d * (pair s).2 = D * (pair s).2 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hd_lt.le]
    have : d * (pair s).2 + (F * (pair s).2) = d * (pair s).2 + (c * (pair s).1 + z) := by
      rw [Nat.add_comm, hsum, h2]; ring
    exact Nat.add_left_cancel this
  have hcomb : (A * F) * (pair s).1 = (b * c) * (pair s).1 + (F * e + b * z) := by
    calc (A * F) * (pair s).1 = F * (A * (pair s).1) := by ring
      _ = F * (b * (pair s).2 + e) := by rw [eA]
      _ = b * (F * (pair s).2) + F * e := by ring
      _ = b * (c * (pair s).1 + z) + F * e := by rw [eF]
      _ = (b * c) * (pair s).1 + (F * e + b * z) := by ring
  have hpos_rhs : 0 < F * e + b * z := Nat.add_pos_left (Nat.mul_pos hF_pos he_p) _
  have hbc_lt : b * c < A * F := by
    have hlt_mul : (b * c) * (pair s).1 < (A * F) * (pair s).1 := by
      rw [hcomb]; exact Nat.lt_add_of_pos_right hpos_rhs
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hdelta_z : ((A * F - b * c : ℕ) : ℤ) =
      (D : ℤ) * ((D : ℤ) - (a : ℤ) - (d : ℤ)) + ((a : ℤ) * d - (b : ℤ) * c) := by
    have hA_z : (A : ℤ) = (D : ℤ) - (a : ℤ) := Nat.cast_sub ha_lt.le
    have hF_z : (F : ℤ) = (D : ℤ) - (d : ℤ) := Nat.cast_sub hd_lt.le
    rw [Nat.cast_sub hbc_lt.le, Nat.cast_mul, Nat.cast_mul, hA_z, hF_z]
    ring
  have hdvd_delta : (D : ℤ) ∣ ((A * F - b * c : ℕ) : ℤ) := by
    rw [hdelta_z]
    refine dvd_add (dvd_mul_right _ _) ?_
    rcases hdet with h0 | hpos | hneg
    · rw [h0]; exact dvd_zero _
    · rw [hpos]
    · rw [hneg]; exact dvd_neg.mpr dvd_rfl
  have hD_le_delta : D ≤ A * F - b * c :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hbc_lt) (Int.natCast_dvd_natCast.mp hdvd_delta)
  have hDx0 : D * M ≤ F * e + b * z := by
    have hsub : (A * F - b * c) * (pair s).1 = F * e + b * z := by
      have hsum : (b * c) * (pair s).1 + (A * F - b * c) * (pair s).1 =
          (A * F) * (pair s).1 := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hbc_lt.le]
      exact Nat.add_left_cancel (hsum.trans hcomb)
    calc D * M = D * (pair s).1 := by rw [hsM]
      _ ≤ (A * F - b * c) * (pair s).1 := Nat.mul_le_mul_right _ hD_le_delta
      _ = F * e + b * z := hsub
  have hF_le : F ≤ D := Nat.sub_le D d
  have hupper : F * e + b * z ≤ 2 * D ^ 2 * 9 ^ p * E := by
    have h9 : 3 ^ p * 3 ^ p = 9 ^ p := by rw [← mul_pow]; norm_num
    have h1' : F * e ≤ D ^ 2 * 9 ^ p * E := by
      have h39 : 3 ^ p ≤ 9 ^ p := Nat.pow_le_pow_left (by decide) p
      calc F * e ≤ D * (D * 3 ^ p * E) := Nat.mul_le_mul hF_le he
        _ = D ^ 2 * E * 3 ^ p := by ring
        _ ≤ D ^ 2 * E * 9 ^ p := Nat.mul_le_mul_left _ h39
        _ = D ^ 2 * 9 ^ p * E := by ring
    have h2' : b * z ≤ D ^ 2 * 9 ^ p * E := by
      calc b * z ≤ (D * 3 ^ p) * (D * 3 ^ p * E) := Nat.mul_le_mul hb hz
        _ = D ^ 2 * (3 ^ p * 3 ^ p) * E := by ring
        _ = D ^ 2 * 9 ^ p * E := by rw [h9]
    calc F * e + b * z ≤ D ^ 2 * 9 ^ p * E + D ^ 2 * 9 ^ p * E := Nat.add_le_add h1' h2'
      _ = 2 * D ^ 2 * 9 ^ p * E := by ring
  have hM_bound : M ≤ 2 * D * 9 ^ p * E := by
    have : D * M ≤ D * (2 * D * 9 ^ p * E) := by
      calc D * M ≤ F * e + b * z := hDx0
        _ ≤ 2 * D ^ 2 * 9 ^ p * E := hupper
        _ = D * (2 * D * 9 ^ p * E) := by ring
    exact Nat.le_of_mul_le_mul_left this hD_pos
  have hqE : q * E ≤ 3 * M := by
    have hdm : q * ((2 * M) / q) ≤ 2 * M := Nat.mul_div_le (2 * M) q
    dsimp [E]
    calc q * (1 + (2 * M) / q) = q + q * ((2 * M) / q) := by ring
      _ ≤ M + 2 * M := Nat.add_le_add hqM hdm
      _ = 3 * M := by ring
  have hfinal : q * M ≤ (6 * 9 ^ p * D) * M := by
    calc q * M ≤ q * (2 * D * 9 ^ p * E) := Nat.mul_le_mul_left q hM_bound
      _ = (2 * D * 9 ^ p) * (q * E) := by ring
      _ ≤ (2 * D * 9 ^ p) * (3 * M) := Nat.mul_le_mul_left _ hqE
      _ = (6 * 9 ^ p * D) * M := by ring
  exact Nat.le_of_mul_le_mul_right hfinal hM_pos

private lemma cycle_height_bound {N p : ℕ} (hp : 2 ≤ p) (hper : pair (N + p) = pair N) :
    ∀ k : ℕ, (pair (N + k)).1 ≤
      (6 * 9 ^ p) ^ (2 ^ ((range p).filter (fun j => 1 < (pair (N + j)).2.gcd (pair (N + j)).1)).card) := by
  let gfun (j : ℕ) := (pair (N + j)).2.gcd (pair (N + j)).1
  have hper_all := pair_periodic_shift hper
  have hper_mod : ∀ j : ℕ, pair (N + j) = pair (N + j % p) := by
    intro j
    have hdiv : ∀ q r : ℕ, pair (N + (r + q * p)) = pair (N + r) := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show r + (q + 1) * p = (r + q * p) + p by ring,
            show N + (r + q * p + p) = N + (r + q * p) + p by ring,
            hper_all (r + q * p), ih]
    have := hdiv (j / p) (j % p)
    rwa [show j % p + j / p * p = j by rw [Nat.mul_comm]; exact Nat.mod_add_div j p] at this
  have hne : (range p).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨j0, hj0_mem, hj0_max⟩ :=
    Finset.exists_max_image (range p) (fun j => (pair (N + j)).1) hne
  set M := (pair (N + j0)).1
  set s := N + j0
  have hmax : ∀ j : ℕ, (pair (s + j)).1 ≤ M := by
    intro j
    have h1 : pair (s + j) = pair (N + (j0 + j)) := by rw [show s + j = N + (j0 + j) by omega]
    rw [h1, hper_mod (j0 + j)]
    exact hj0_max ((j0 + j) % p) (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hper_s : pair (s + p) = pair s := hper_all j0
  have hgs_eq : ∀ j : ℕ, (pair (s + j)).2.gcd (pair (s + j)).1 = gfun ((j0 + j) % p) := by
    intro j
    have : pair (s + j) = pair (N + (j0 + j) % p) := by
      rw [show s + j = N + (j0 + j) by omega, hper_mod (j0 + j)]
    dsimp [gfun]
    rw [this]
  set B := 6 * 9 ^ p
  have hB_pos : 1 ≤ B := Nat.succ_le_of_lt (by positivity)
  have hcut : ∀ q : ℕ, 1 ≤ q → q ≤ M →
      q ≤ B * ∏ j ∈ (range p).filter (fun j => gfun j < q), gfun j := by
    intro q hq1 hqM
    have hcb := cycle_cutoff_bound hp hper_s rfl hmax hq1 hqM
    have hprod_eq :
        ∏ j ∈ (range p).filter (fun j => (pair (s + j)).2.gcd (pair (s + j)).1 < q),
          (pair (s + j)).2.gcd (pair (s + j)).1 =
        ∏ j ∈ (range p).filter (fun j => gfun j < q), gfun j := by
      refine Finset.prod_bij (fun j _ => (j0 + j) % p) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact ⟨Nat.mod_lt _ (by omega), by rw [← hgs_eq j]; exact hj.2⟩
      · intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
        have h1 : (j0 % p + j1) % p = (j0 % p + j2) % p := by
          simpa [Nat.add_mod] using heq
        have hj0m : j0 % p < p := Nat.mod_lt _ (by omega)
        have : j0 % p + j1 = j0 % p + j2 ∨
               j0 % p + j1 + p = j0 % p + j2 ∨
               j0 % p + j2 + p = j0 % p + j1 := by
          have e1 : (j0 % p + j1) % p = if j0 % p + j1 < p then j0 % p + j1 else j0 % p + j1 - p := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · calc (j0 % p + j1) % p
                  = ((j0 % p + j1 - p) + p) % p := by congr 1; omega
                _ = (j0 % p + j1 - p) % p := Nat.add_mod_right _ _
                _ = j0 % p + j1 - p := Nat.mod_eq_of_lt (by omega)
          have e2 : (j0 % p + j2) % p = if j0 % p + j2 < p then j0 % p + j2 else j0 % p + j2 - p := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · calc (j0 % p + j2) % p
                  = ((j0 % p + j2 - p) + p) % p := by congr 1; omega
                _ = (j0 % p + j2 - p) % p := Nat.add_mod_right _ _
                _ = j0 % p + j2 - p := Nat.mod_eq_of_lt (by omega)
          rw [e1, e2] at h1
          split_ifs at h1 <;> omega
        omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hj0m : j0 % p < p := Nat.mod_lt _ (by omega)
        have hm : (j0 + (k + p - j0 % p) % p) % p = k := by
          calc (j0 + (k + p - j0 % p) % p) % p
              = (j0 % p + (k + p - j0 % p) % p % p) % p := by rw [Nat.add_mod]
            _ = (j0 % p + (k + p - j0 % p) % p) % p := by rw [Nat.mod_mod]
            _ = (j0 % p % p + (k + p - j0 % p) % p) % p := by rw [Nat.mod_mod]
            _ = (j0 % p + (k + p - j0 % p)) % p := (Nat.add_mod _ _ _).symm
            _ = (k + p) % p := by congr 1; omega
            _ = k := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk.1]
        refine ⟨(k + p - j0 % p) % p, ?_, hm⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ (by omega), by rw [hgs_eq, hm]; exact hk.2⟩
      · intro j _
        exact hgs_eq j
    rwa [hprod_eq] at hcb
  set T := (range p).filter (fun j => 1 < gfun j)
  have hprod_T : ∀ q : ℕ, 1 ≤ q → q ≤ M →
      q ≤ B * ∏ j ∈ T.filter (fun j => gfun j < q), gfun j := by
    intro q hq1 hqM
    have h1 := hcut q hq1 hqM
    have heq : ∏ j ∈ (range p).filter (fun j => gfun j < q), gfun j =
               ∏ j ∈ T.filter (fun j => gfun j < q), gfun j := by
      symm
      refine Finset.prod_subset ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, T] at hj ⊢
        exact ⟨hj.1.1, hj.2⟩
      · intro j hj hnot
        simp only [Finset.mem_filter, T] at hj hnot
        have hpos : 0 < gfun j := Nat.gcd_pos_of_pos_left _ (pair_pos (N + j)).2
        have : ¬ 1 < gfun j := fun hgt => hnot ⟨⟨hj.1, hgt⟩, hj.2⟩
        omega
    rwa [← heq]
  have hbound_S : ∀ S : Finset ℕ, S ⊆ T →
      (∀ x ∈ T, ∀ y ∈ S, gfun x < gfun y → x ∈ S) →
      B * ∏ j ∈ S, gfun j ≤ B ^ (2 ^ S.card) := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | h n ih =>
      intro hST hdown
      by_cases hneS : S.Nonempty
      · obtain ⟨jmax, hjmax_mem, hjmax_ge⟩ := Finset.exists_max_image S gfun hneS
        set S' := S.erase jmax
        have hS'_sub : S' ⊆ T := (Finset.erase_subset jmax S).trans hST
        have hS'_down : ∀ x ∈ T, ∀ y ∈ S', gfun x < gfun y → x ∈ S' := by
          intro x hx y hy hlt
          have hyS : y ∈ S := Finset.mem_of_mem_erase hy
          have hxS : x ∈ S := hdown x hx y hyS hlt
          have hne_j : x ≠ jmax := by
            intro heq
            have hle : gfun y ≤ gfun jmax := hjmax_ge y hyS
            rw [heq] at hlt
            omega
          exact Finset.mem_erase.mpr ⟨hne_j, hxS⟩
        have hcard_S' : S'.card = n - 1 := by
          rw [Finset.card_erase_of_mem hjmax_mem, hcard]
        have hlt_n : S'.card < n := by
          have : 0 < S.card := Finset.card_pos.mpr hneS
          omega
        have hih := ih S'.card hlt_n S' rfl hS'_sub hS'_down
        have hgj_pos : 1 ≤ gfun jmax :=
          Nat.gcd_pos_of_pos_left _ (pair_pos (N + jmax)).2
        have hgj_le_M : gfun jmax ≤ M := by
          have hdvd : gfun jmax ∣ (pair (N + jmax)).1 := Nat.gcd_dvd_right _ _
          have hle1 : gfun jmax ≤ (pair (N + jmax)).1 :=
            Nat.le_of_dvd (pair_pos (N + jmax)).1 hdvd
          have hmem : jmax ∈ range p := (Finset.mem_filter.mp (hST hjmax_mem)).1
          exact hle1.trans (hj0_max jmax hmem)
        have hsub_flt : T.filter (fun j => gfun j < gfun jmax) ⊆ S' := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxT, hxlt⟩
          have hxS : x ∈ S := hdown x hxT jmax hjmax_mem hxlt
          have hne_j : x ≠ jmax := by
            intro heq; rw [heq] at hxlt; omega
          exact Finset.mem_erase.mpr ⟨hne_j, hxS⟩
        have hstep_g : gfun jmax ≤ B * ∏ j ∈ S', gfun j := by
          have h0 := hprod_T (gfun jmax) hgj_pos hgj_le_M
          exact h0.trans (Nat.mul_le_mul_left B (Finset.prod_le_prod_of_subset_of_one_le' hsub_flt
            (fun j _ _ => Nat.gcd_pos_of_pos_left _ (pair_pos (N + j)).2)))
        have hprod_S : ∏ j ∈ S, gfun j = gfun jmax * ∏ j ∈ S', gfun j := by
          rw [← Finset.mul_prod_erase S gfun hjmax_mem]
        calc B * ∏ j ∈ S, gfun j
            = B * (gfun jmax * ∏ j ∈ S', gfun j) := by rw [hprod_S]
          _ ≤ B * ((B * ∏ j ∈ S', gfun j) * ∏ j ∈ S', gfun j) :=
              Nat.mul_le_mul_left B (Nat.mul_le_mul_right _ hstep_g)
          _ = (B * ∏ j ∈ S', gfun j) ^ 2 := by ring
          _ ≤ (B ^ (2 ^ S'.card)) ^ 2 := Nat.pow_le_pow_left hih 2
          _ = B ^ (2 ^ (S'.card + 1)) := by rw [← pow_mul, pow_succ]
          _ = B ^ (2 ^ n) := by
              have : 0 < S.card := Finset.card_pos.mpr hneS
              rw [show S'.card + 1 = n by omega]
      · have hS_emp := Finset.not_nonempty_iff_eq_empty.mp hneS
        rw [hS_emp] at hcard ⊢
        simp at hcard
        rw [← hcard]
        simp
  intro k
  have hM_le : M ≤ B * ∏ j ∈ T, gfun j := by
    have h0 := hprod_T M (pair_pos s).1 le_rfl
    have hsub : T.filter (fun j => gfun j < M) ⊆ T := Finset.filter_subset _ _
    exact h0.trans (Nat.mul_le_mul_left B (Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun j _ _ => Nat.gcd_pos_of_pos_left _ (pair_pos (N + j)).2)))
  have hTM : B * ∏ j ∈ T, gfun j ≤ B ^ (2 ^ T.card) :=
    hbound_S T Subset.rfl (fun _ hx _ _ _ => hx)
  calc (pair (N + k)).1 = (pair (N + k % p)).1 := by rw [hper_mod k]
    _ ≤ M := hj0_max (k % p) (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    _ ≤ B * ∏ j ∈ T, gfun j := hM_le
    _ ≤ B ^ (2 ^ T.card) := hTM

/-! ### 5. Reduction hypotheses -/

/-- No eventual even period p ≥ 6 divisible by 6 with the required mod-8 shortcut parity,
gcd-product budget, and effective cycle height bound. -/
def H1 : Prop :=
  ¬ ∃ N p : ℕ, 6 ≤ p ∧ 6 ∣ p ∧
    pair (N + p) = pair N ∧
    2 ^ p < ∏ j ∈ range p, (pair (N + j)).2.gcd (pair (N + j)).1 ∧
    ((range p).filter (fun i => (N + i) % 3 = 0 ∧
      (pair (N + i)).2.gcd (pair (N + i)).1 % 4 = 3)).card % 2 = 0 ∧
    (∀ k : ℕ, (pair (N + k)).1 ≤
      (6 * 9 ^ p) ^ (2 ^ ((range p).filter (fun j => 1 < (pair (N + j)).2.gcd (pair (N + j)).1)).card))

/-- No eventual odd period p ≥ 9 divisible by 3 with the required mod-8 shortcut parity,
gcd-product budget, and effective cycle height bound. -/
def H2 : Prop :=
  ¬ ∃ N p : ℕ, 9 ≤ p ∧ 3 ∣ p ∧ p % 2 = 1 ∧
    pair (N + p) = pair N ∧
    2 ^ p < ∏ j ∈ range p, (pair (N + j)).2.gcd (pair (N + j)).1 ∧
    ((range p).filter (fun i => (N + i) % 3 = 0 ∧
      (pair (N + i)).2.gcd (pair (N + i)).1 % 4 = 3)).card % 2 = 1 ∧
    (∀ k : ℕ, (pair (N + k)).1 ≤
      (6 * 9 ^ p) ^ (2 ^ ((range p).filter (fun j => 1 < (pair (N + j)).2.gcd (pair (N + j)).1)).card))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349576.main := by
  intro h1 h2 ⟨N, p, hp, hper⟩
  have hpN : pair (N + p) = pair N := by
    apply Prod.ext
    · simpa [a, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hper (N + 1) (by omega)
    · have h := hper (N + 2) (by omega)
      have e1 : a (N + 2 + p) = (pair (N + p)).2 := by
        show (pair (N + 2 + p - 1)).1 = _
        rw [show N + 2 + p - 1 = (N + p) + 1 by omega]
        rfl
      have e2 : a (N + 2) = (pair N).2 := by
        show (pair (N + 2 - 1)).1 = _
        rw [show N + 2 - 1 = N + 1 by omega]
        rfl
      rwa [e1, e2] at h
  obtain ⟨h3, hpar⟩ := period_phase_parity hpN
  have hp_ge6 : 6 ≤ p := by
    by_contra hlt
    have hp3 : p = 3 := by omega
    subst hp3
    exact no_period_three hpN
  have hbud := period_budget hp hpN
  have hht := cycle_height_bound (by omega : 2 ≤ p) hpN
  by_cases heven : p % 2 = 0
  · apply h1
    refine ⟨N, p, hp_ge6, by omega, hpN, hbud, ?_, hht⟩
    omega
  · apply h2
    refine ⟨N, p, by omega, h3, by omega, hpN, hbud, ?_, hht⟩
    omega

end OMA.R_oeis_a349576_R3
