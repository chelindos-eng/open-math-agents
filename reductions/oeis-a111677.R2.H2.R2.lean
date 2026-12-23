import OMAReductions.R_oeis_a111677_R2

/-!
# Prime suffix via Chebyshev lower bound and Dirichlet character orthogonality

Since the suffix `r` is already prime, it supplies the first prime `p₁ = r`.
To find a second prime `p₂ ∈ [10^d, 10^(2d-1))` with `p₂ ≡ r (mod 10^d)`, we
expand the von Mangoldt sum over the arithmetic progression via orthogonality
of Dirichlet characters modulo `q = 10^d`:
  `φ(q) · ∑_{m ∈ [q, X), m ≡ r} Λ(m) = ∑_{m ∈ [q, X), (m,10)=1} Λ(m) + E`,
where `X = 10^(2d-1) = q^2 / 10` and `E` is the non-principal character sum.
Subtracting the proper-power contribution leaves a strictly positive sum over
primes `p₂ ≡ r (mod q)` in `[q, X)`.
-/

namespace OMA.R_oeis_a111677_R2_H2_R2

open scoped Classical

private lemma four_le_d_of_pow_gt_1000 {d : ℕ} (hd : 1000 < 10 ^ d) : 4 ≤ d := by
  by_contra h
  have hle : d ≤ 3 := by omega
  have hp : 10 ^ d ≤ 10 ^ 3 := Nat.pow_le_pow_right (by decide) hle
  omega

private lemma coprime_pow_ten_iff {m d : ℕ} (hd : 1 ≤ d) :
    m.Coprime (10 ^ d) ↔ m.Coprime 10 := by
  constructor
  · intro h
    exact h.coprime_dvd_right (dvd_pow_self 10 (by omega))
  · intro h
    exact h.pow_right d

private lemma zmod_eq_iff_mod_eq {q r m : ℕ} (hr : r < q) :
    (r : ZMod q) = (m : ZMod q) ↔ m % q = r := by
  rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hr]

private lemma sum_char_mul_vonMangoldt (d r : ℕ) (hd : 1 ≤ d) (hr : r < 10 ^ d)
    (hcop : r.Coprime 10) :
    let q := 10 ^ d
    let X := 10 ^ (2 * d - 1)
    let S := Finset.Ico q X
    (q.totient : ℂ) * (∑ m ∈ S, if m % q = r then (ArithmeticFunction.vonMangoldt m : ℂ) else 0) =
      (∑ m ∈ S, if m.Coprime 10 then (ArithmeticFunction.vonMangoldt m : ℂ) else 0) +
      ∑ χ : DirichletCharacter ℂ q,
        if χ = 1 then 0
        else χ (r : ZMod q)⁻¹ *
          ∑ m ∈ S, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) := by
  intro q X S
  have : NeZero q := ⟨by dsimp [q]; positivity⟩
  have hru : IsUnit (r : ZMod q) :=
    (ZMod.isUnit_iff_coprime r q).mpr (hcop.pow_right d)
  have horth : ∀ m ∈ S,
      (if m % q = r then (q.totient : ℂ) else 0) * (ArithmeticFunction.vonMangoldt m : ℂ) =
      ∑ χ : DirichletCharacter ℂ q,
        χ (r : ZMod q)⁻¹ * (χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) := by
    intro m _
    have hsum := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hru (m : ZMod q)
    simp only [zmod_eq_iff_mod_eq hr] at hsum
    rw [← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  have hlhs :
      (q.totient : ℂ) * (∑ m ∈ S, if m % q = r then (ArithmeticFunction.vonMangoldt m : ℂ) else 0) =
      ∑ m ∈ S, (if m % q = r then (q.totient : ℂ) else 0) * (ArithmeticFunction.vonMangoldt m : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [hlhs, Finset.sum_congr rfl horth, Finset.sum_comm]
  have hpull :
      ∑ χ : DirichletCharacter ℂ q, ∑ m ∈ S,
        χ (r : ZMod q)⁻¹ * (χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) =
      ∑ χ : DirichletCharacter ℂ q,
        χ (r : ZMod q)⁻¹ * ∑ m ∈ S, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) := by
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.mul_sum]
  rw [hpull]
  have hsplit :
      ∀ f : DirichletCharacter ℂ q → ℂ,
        ∑ χ : DirichletCharacter ℂ q, f χ =
        f 1 + ∑ χ : DirichletCharacter ℂ q, if χ = 1 then 0 else f χ := by
    intro f
    have h := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ q)) f (Finset.mem_univ 1)
    rw [← h]
    congr 1
    simp [Finset.sum_ite, Finset.filter_ne']
  rw [hsplit]
  congr 1
  have h1r' : (1 : DirichletCharacter ℂ q) (r : ZMod q)⁻¹ = 1 := by
    have hmul :
        (1 : DirichletCharacter ℂ q) (r : ZMod q)⁻¹ * (1 : DirichletCharacter ℂ q) (r : ZMod q) = 1 := by
      rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hru (r : ZMod q)).mpr rfl, map_one]
    simpa [MulChar.one_apply hru] using hmul
  simp only [h1r', one_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m.Coprime 10
  · have hmu : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr (hm.pow_right d)
    simp [hm, MulChar.one_apply hmu]
  · have hmu : ¬ IsUnit (m : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime, coprime_pow_ten_iff hd]
      exact hm
    simp [hm, MulChar.map_nonunit _ hmu]

/-- Chebyshev lower bound on the coprime von Mangoldt sum over `[10^d, 10^(2d-1))`. -/
def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    (3 : ℝ) / 4 * (10 ^ (2 * d - 1) : ℝ) ≤
      ∑ m ∈ Finset.Ico (10 ^ d) (10 ^ (2 * d - 1)),
        if m.Coprime 10 then ArithmeticFunction.vonMangoldt m else 0

/-- Upper bound on the proper-power contribution to the von Mangoldt sum modulo `10^d`. -/
def H2 : Prop :=
  ∀ d r : ℕ, 4 ≤ d → r < 10 ^ d → r.Coprime 10 →
    (∑ m ∈ Finset.Ico (10 ^ d) (10 ^ (2 * d - 1)),
        if m % 10 ^ d = r ∧ ¬ m.Prime then ArithmeticFunction.vonMangoldt m else 0) ≤
      (7 * d + 13 : ℝ) * Real.log ((10 ^ d : ℝ) ^ 2)

/-- Cancellation bound for the non-principal Dirichlet character sum modulo `10^d`. -/
def H3 : Prop :=
  ∀ d r : ℕ, 4 ≤ d → r < 10 ^ d → r.Coprime 10 →
    ‖∑ χ : DirichletCharacter ℂ (10 ^ d),
        if χ = 1 then 0
        else χ (r : ZMod (10 ^ d))⁻¹ *
          ∑ m ∈ Finset.Ico ((10 ^ d : ℕ)) (10 ^ (2 * d - 1)),
            χ (m : ZMod (10 ^ d)) * (ArithmeticFunction.vonMangoldt m : ℂ)‖ <
      (3 : ℝ) / 4 * (10 ^ (2 * d - 1) : ℝ) -
        (Nat.totient (10 ^ d) : ℝ) * (7 * d + 13 : ℝ) * Real.log ((10 ^ d : ℝ) ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a111677_R2.H2 := by
  intro hcheb hpp hchar d r q hlarge hr _hsize hcop hprime
  have hd4 : 4 ≤ d := four_le_d_of_pow_gt_1000 hlarge
  have hd1 : 1 ≤ d := by omega
  let X := 10 ^ (2 * d - 1)
  let S := Finset.Ico q X
  let Pr : ℝ := ∑ m ∈ S, if m % q = r then ArithmeticFunction.vonMangoldt m else 0
  let Pcop : ℝ := ∑ m ∈ S, if m.Coprime 10 then ArithmeticFunction.vonMangoldt m else 0
  let Pbad : ℝ := ∑ m ∈ S, if m % q = r ∧ ¬ m.Prime then ArithmeticFunction.vonMangoldt m else 0
  let Pprime : ℝ := ∑ m ∈ S, if m % q = r ∧ m.Prime then ArithmeticFunction.vonMangoldt m else 0
  let E : ℂ := ∑ χ : DirichletCharacter ℂ q,
    if χ = 1 then 0
    else χ (r : ZMod q)⁻¹ *
      ∑ m ∈ S, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)
  have hid := sum_char_mul_vonMangoldt d r hd1 hr hcop
  have hcast_r :
      (∑ m ∈ S, if m % q = r then (ArithmeticFunction.vonMangoldt m : ℂ) else 0) = (Pr : ℂ) := by
    simp only [Pr, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  have hcast_cop :
      (∑ m ∈ S, if m.Coprime 10 then (ArithmeticFunction.vonMangoldt m : ℂ) else 0) = (Pcop : ℂ) := by
    simp only [Pcop, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  have hEqC : (q.totient : ℂ) * (Pr : ℂ) = (Pcop : ℂ) + E := by
    simpa [q, X, S, E, hcast_r, hcast_cop] using hid
  have hEqR : (q.totient : ℝ) * Pr = Pcop + E.re := by
    have := congrArg Complex.re hEqC
    simpa [Complex.mul_re, Complex.add_re] using this
  have hre : -‖E‖ ≤ E.re := (neg_le_of_abs_le (Complex.abs_re_le_norm E))
  have hlow : (3 : ℝ) / 4 * (X : ℝ) ≤ Pcop := by
    simpa [q, X, S, Pcop] using hcheb d hd4
  have herr : ‖E‖ < (3 : ℝ) / 4 * (X : ℝ) -
      (q.totient : ℝ) * (7 * d + 13 : ℝ) * Real.log ((q : ℝ) ^ 2) := by
    simpa [q, X, S, E] using hchar d r hd4 hr hcop
  have hbad : Pbad ≤ (7 * d + 13 : ℝ) * Real.log ((q : ℝ) ^ 2) := by
    simpa [q, X, S, Pbad] using hpp d r hd4 hr hcop
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by dsimp [q]; positivity)
  have hPr_gt : (7 * d + 13 : ℝ) * Real.log ((q : ℝ) ^ 2) < Pr := by
    have hmul : (q.totient : ℝ) * ((7 * d + 13 : ℝ) * Real.log ((q : ℝ) ^ 2)) <
        (q.totient : ℝ) * Pr := by
      linarith
    exact lt_of_mul_lt_mul_left hmul htot_pos.le
  have hsplit_r : Pr = Pprime + Pbad := by
    dsimp [Pr, Pprime, Pbad]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m % q = r <;> by_cases hp : m.Prime <;> simp [hm, hp]
  have hPprime_pos : 0 < Pprime := by linarith
  have hex : ∃ p₂ ∈ S, p₂ % q = r ∧ p₂.Prime := by
    by_contra h
    push Not at h
    have hzero : Pprime = 0 := by
      dsimp [Pprime]
      refine Finset.sum_eq_zero fun m hm => ?_
      by_cases hmod : m % q = r
      · simp [hmod, h m hm hmod]
      · simp [hmod]
    linarith
  obtain ⟨p₂, hp₂S, hmod₂, hp₂⟩ := hex
  have hp₂_ge : q ≤ p₂ := (Finset.mem_Ico.mp hp₂S).1
  have hp₂_lt : p₂ < X := (Finset.mem_Ico.mp hp₂S).2
  have hqX : q * q = 10 * X := by
    dsimp [q, X]
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  exact ⟨r, p₂, hprime, hp₂, by omega, Nat.mod_eq_of_lt hr, hmod₂, by omega⟩

end OMA.R_oeis_a111677_R2_H2_R2
