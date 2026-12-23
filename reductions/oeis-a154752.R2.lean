import OMAStatements.S_oeis_a154752

-- Reduction oeis-a154752.R2: fourth-root rough-residual classification into primes,
-- semiprimes, and triprimes for Zhi-Wei Sun's prime-plus-triangular conjecture.
-- Credit: @chelindos-eng

namespace OMA.R_oeis_a154752_R2

/-!
For every non-triangular `n > 216` without a small prime residual `p ≤ n^(1/4)`, consider the
fourth-root rough candidates `t` with `T_t < n`, `2 ≤ r := n - T_t`, and `n < r.minFac^4`.
Every composite survivor `r` satisfies `Ω(r) ∈ {2, 3}` (it is either a semiprime `p * q` or a
product of three primes `p * q * s`, proved in `four_root_classification`).
By Buchstab's law for `n^(1/4)`-rough numbers, asymptotically ~45.7% are prime, ~50.2% are
semiprimes, and ~4.1% are triprimes. Once the survivor set `S(n)` has cardinality at least `400`,
bounding triprimes by `1/5` (`H2`) and semiprimes by `3/4` (`H3`) leaves at least `5%` (at least
`20`) prime residuals. The finite sparse-sieve regime `|S(n)| < 400` is isolated in `H1`, and
`1 ≤ n ≤ 216` (`n ≠ 216`) is verified directly inside this file.
-/

private theorem small_case_216 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 216) (hne : n ≠ 216) :
    (∃ t : ℕ, n = t * (t + 1) / 2) ∨ ∃ p t : ℕ, p.Prime ∧ n = p + t * (t + 1) / 2 := by
  have table : ∀ m : Fin 216, 1 ≤ m.val →
      ∃ t : Fin 22, t.val * (t.val + 1) / 2 ≤ m.val ∧
        (m.val = t.val * (t.val + 1) / 2 ∨ (m.val - t.val * (t.val + 1) / 2).Prime) := by
    decide +kernel
  obtain ⟨t, hle, hok⟩ := table ⟨n, by omega⟩ hn1
  dsimp only at hle hok
  rcases hok with htri | hp
  · exact Or.inl ⟨t.val, htri⟩
  · exact Or.inr ⟨n - t.val * (t.val + 1) / 2, t.val, hp, by omega⟩

private theorem four_root_classification {r n : ℕ}
    (hr : 2 ≤ r) (hrn : r ≤ n) (hcut : n < r.minFac ^ 4) (hnp : ¬ r.Prime) :
    (r / r.minFac).Prime ∨
      (¬ (r / r.minFac).Prime ∧ ((r / r.minFac) / (r / r.minFac).minFac).Prime) := by
  by_cases hm : (r / r.minFac).Prime
  · exact Or.inl hm
  · right
    refine ⟨hm, ?_⟩
    set p := r.minFac
    set m := r / p
    set q := m.minFac
    set s := m / q
    have hpm : p * m = r := Nat.mul_div_cancel' (Nat.minFac_dvd r)
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_le_m : p ≤ m := Nat.minFac_le_div (by omega) hnp
    have hm2 : 2 ≤ m := hp_prime.two_le.trans hp_le_m
    have hqs : q * s = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_le_s : q ≤ s := Nat.minFac_le_div (by omega) hm
    have hs2 : 2 ≤ s := hq_prime.two_le.trans hq_le_s
    have hq_dvd_r : q ∣ r := ⟨p * s, by rw [← hpm, ← hqs]; ring⟩
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_r
    by_contra hns
    have hs_dvd_r : s ∣ r := ⟨p * q, by rw [← hpm, ← hqs]; ring⟩
    have hp_le_s : p ≤ s.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
        ((Nat.minFac_dvd s).trans hs_dvd_r)
    have hsq : s.minFac ^ 2 ≤ s := Nat.minFac_sq_le_self (by omega) hns
    have hpow : p ^ 4 ≤ r := by
      calc p ^ 4 = p * p * (p * p) := by ring
        _ ≤ p * q * (s.minFac * s.minFac) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left p hp_le_q) (Nat.mul_le_mul hp_le_s hp_le_s)
        _ ≤ p * q * s := Nat.mul_le_mul_left _ (by simpa [pow_two] using hsq)
        _ = p * (q * s) := by ring
        _ = p * m := by rw [hqs]
        _ = r := hpm
    omega

/-- Finite sparse-sieve regime: non-triangular `n > 216` with no prime residual `p ≤ n^(1/4)`
and fewer than `400` fourth-root rough candidates admit a prime-plus-triangular representation. -/
def H1 : Prop :=
  ∀ n : ℕ, 216 < n → (¬ ∃ t : ℕ, n = t * (t + 1) / 2) →
    (¬ ∃ p t : ℕ, p.Prime ∧ p ^ 4 ≤ n ∧ n = p + t * (t + 1) / 2) →
    ((Finset.range ((2 * n).sqrt + 1)).filter fun t =>
      t * (t + 1) / 2 < n ∧ 2 ≤ n - t * (t + 1) / 2 ∧
        n < (n - t * (t + 1) / 2).minFac ^ 4).card < 400 →
    ∃ p t : ℕ, p.Prime ∧ n = p + t * (t + 1) / 2

/-- Triprime density bound (asymptotically ~4.1%): once at least `400` fourth-root rough
candidates survive, at most `1/5` of them are products of three primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 216 < n → (¬ ∃ t : ℕ, n = t * (t + 1) / 2) →
    (¬ ∃ p t : ℕ, p.Prime ∧ p ^ 4 ≤ n ∧ n = p + t * (t + 1) / 2) →
    400 ≤ ((Finset.range ((2 * n).sqrt + 1)).filter fun t =>
      t * (t + 1) / 2 < n ∧ 2 ≤ n - t * (t + 1) / 2 ∧
        n < (n - t * (t + 1) / 2).minFac ^ 4).card →
    5 * ((Finset.range ((2 * n).sqrt + 1)).filter fun t =>
      t * (t + 1) / 2 < n ∧ 2 ≤ n - t * (t + 1) / 2 ∧
        n < (n - t * (t + 1) / 2).minFac ^ 4 ∧
        ¬ (n - t * (t + 1) / 2).Prime ∧
        ¬ ((n - t * (t + 1) / 2) / (n - t * (t + 1) / 2).minFac).Prime ∧
        (((n - t * (t + 1) / 2) / (n - t * (t + 1) / 2).minFac) /
          ((n - t * (t + 1) / 2) / (n - t * (t + 1) / 2).minFac).minFac).Prime).card ≤
    ((Finset.range ((2 * n).sqrt + 1)).filter fun t =>
      t * (t + 1) / 2 < n ∧ 2 ≤ n - t * (t + 1) / 2 ∧
        n < (n - t * (t + 1) / 2).minFac ^ 4).card

/-- Semiprime density bound (asymptotically ~50.2%): once at least `400` fourth-root rough
candidates survive, at most `3/4` of them are products of two primes. -/
def H3 : Prop :=
  ∀ n : ℕ, 216 < n → (¬ ∃ t : ℕ, n = t * (t + 1) / 2) →
    (¬ ∃ p t : ℕ, p.Prime ∧ p ^ 4 ≤ n ∧ n = p + t * (t + 1) / 2) →
    400 ≤ ((Finset.range ((2 * n).sqrt + 1)).filter fun t =>
      t * (t + 1) / 2 < n ∧ 2 ≤ n - t * (t + 1) / 2 ∧
        n < (n - t * (t + 1) / 2).minFac ^ 4).card →
    4 * ((Finset.range ((2 * n).sqrt + 1)).filter fun t =>
      t * (t + 1) / 2 < n ∧ 2 ≤ n - t * (t + 1) / 2 ∧
        n < (n - t * (t + 1) / 2).minFac ^ 4 ∧
        ¬ (n - t * (t + 1) / 2).Prime ∧
        ((n - t * (t + 1) / 2) / (n - t * (t + 1) / 2).minFac).Prime).card ≤
    3 * ((Finset.range ((2 * n).sqrt + 1)).filter fun t =>
      t * (t + 1) / 2 < n ∧ 2 ≤ n - t * (t + 1) / 2 ∧
        n < (n - t * (t + 1) / 2).minFac ^ 4).card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a154752.main := by
  intro h1 h2 h3 n hn1 hne
  by_cases hle : n ≤ 216
  · exact small_case_216 hn1 hle hne
  have hgt : 216 < n := by omega
  by_cases htri : ∃ t : ℕ, n = t * (t + 1) / 2
  · exact Or.inl htri
  right
  by_cases hsmall : ∃ p t : ℕ, p.Prime ∧ p ^ 4 ≤ n ∧ n = p + t * (t + 1) / 2
  · obtain ⟨p, t, hp, _, hsum⟩ := hsmall
    exact ⟨p, t, hp, hsum⟩
  let S : Finset ℕ := (Finset.range ((2 * n).sqrt + 1)).filter fun t =>
    t * (t + 1) / 2 < n ∧ 2 ≤ n - t * (t + 1) / 2 ∧
      n < (n - t * (t + 1) / 2).minFac ^ 4
  by_cases hsparse : S.card < 400
  · exact h1 n hgt htri hsmall hsparse
  have hbig : 400 ≤ S.card := by omega
  let T3 : Finset ℕ := (Finset.range ((2 * n).sqrt + 1)).filter fun t =>
    t * (t + 1) / 2 < n ∧ 2 ≤ n - t * (t + 1) / 2 ∧
      n < (n - t * (t + 1) / 2).minFac ^ 4 ∧
      ¬ (n - t * (t + 1) / 2).Prime ∧
      ¬ ((n - t * (t + 1) / 2) / (n - t * (t + 1) / 2).minFac).Prime ∧
      (((n - t * (t + 1) / 2) / (n - t * (t + 1) / 2).minFac) /
        ((n - t * (t + 1) / 2) / (n - t * (t + 1) / 2).minFac).minFac).Prime
  let T2 : Finset ℕ := (Finset.range ((2 * n).sqrt + 1)).filter fun t =>
    t * (t + 1) / 2 < n ∧ 2 ≤ n - t * (t + 1) / 2 ∧
      n < (n - t * (t + 1) / 2).minFac ^ 4 ∧
      ¬ (n - t * (t + 1) / 2).Prime ∧
      ((n - t * (t + 1) / 2) / (n - t * (t + 1) / 2).minFac).Prime
  have hb3 : 5 * T3.card ≤ S.card := h2 n hgt htri hsmall hbig
  have hb2 : 4 * T2.card ≤ 3 * S.card := h3 n hgt htri hsmall hbig
  have hsub : T2 ∪ T3 ⊆ S := by
    intro t ht
    simp only [Finset.mem_union, T2, T3, S, Finset.mem_filter] at ht ⊢
    rcases ht with ⟨hr, hlt, hge, hcut, _, _⟩ | ⟨hr, hlt, hge, hcut, _, _⟩
    · exact ⟨hr, hlt, hge, hcut⟩
    · exact ⟨hr, hlt, hge, hcut⟩
  have hcard_lt : (T2 ∪ T3).card < S.card := by
    have hunion : (T2 ∪ T3).card ≤ T2.card + T3.card := Finset.card_union_le T2 T3
    omega
  obtain ⟨t, htS, htnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [S, Finset.mem_filter] at htS
  obtain ⟨htr, htlt, htge, htcut⟩ := htS
  have hp : (n - t * (t + 1) / 2).Prime := by
    by_contra hnp
    have hcls := four_root_classification htge (Nat.sub_le _ _) htcut hnp
    rcases hcls with hsemi | ⟨hnsemi, htri3⟩
    · apply htnot
      apply Finset.mem_union_left
      simp only [T2, Finset.mem_filter]
      exact ⟨htr, htlt, htge, htcut, hnp, hsemi⟩
    · apply htnot
      apply Finset.mem_union_right
      simp only [T3, Finset.mem_filter]
      exact ⟨htr, htlt, htge, htcut, hnp, hnsemi, htri3⟩
  exact ⟨n - t * (t + 1) / 2, t, hp, by omega⟩

end OMA.R_oeis_a154752_R2
