import OMAStatements.S_oeis_a133123

-- Reduction oeis-a133123.R1 of A133123: Double Sophie Germain semiprimes: semiprimes s such that s1=2s+1 and s2=2s1+1 are also semiprimes.
-- Credit: @chelindos-eng
-- Reduces the infinitude of double Sophie Germain semiprimes to (H1) the existence of a locally
-- admissible triple of positive linear forms with prime multipliers matching the recurrence
-- (s, 2s+1, 2(2s+1)+1), and (H2) Dickson's conjecture for three linear forms.

namespace OMA.R_oeis_a133123_R1

private lemma cardFactors_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ArithmeticFunction.cardFactors (p * q) = 2 := by
  rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp,
    ArithmeticFunction.cardFactors_apply_prime hq]

/-- Existence of three prime multipliers and positive linear forms producing a chain
`(s, 2s + 1, 2(2s + 1) + 1)` such that the three linear forms are locally admissible
(for every prime `p`, some `k : ℕ` avoids divisibility of all three forms by `p`). -/
def H1 : Prop :=
  ∃ q a b : Fin 3 → ℕ,
    (∀ i, (q i).Prime ∧ 0 < a i) ∧
    (∀ k : ℕ,
      q 1 * (a 1 * k + b 1) = 2 * (q 0 * (a 0 * k + b 0)) + 1 ∧
      q 2 * (a 2 * k + b 2) = 2 * (q 1 * (a 1 * k + b 1)) + 1) ∧
    (∀ p : ℕ, p.Prime → ∃ k : ℕ, ∀ i, ¬ p ∣ a i * k + b i)

/-- Dickson's conjecture for three linear forms over `ℕ`: every locally admissible triple
of linear forms with positive leading coefficients simultaneously takes prime values for
infinitely many `k : ℕ`. -/
def H2 : Prop :=
  ∀ a b : Fin 3 → ℕ,
    (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ k : ℕ, ∀ i, ¬ p ∣ a i * k + b i) →
    {k : ℕ | ∀ i, (a i * k + b i).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133123.main := by
  intro h1 h2
  obtain ⟨q, a, b, hqa, hrec, hadm⟩ := h1
  have hinf := h2 a b (fun i => (hqa i).2) hadm
  let f : ℕ → ℕ := fun k => q 0 * (a 0 * k + b 0)
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hq0 : 0 < q 0 := (hqa 0).1.pos
    have ha0 : 0 < a 0 := (hqa 0).2
    have h1' : a 0 * x + b 0 = a 0 * y + b 0 := Nat.eq_of_mul_eq_mul_left hq0 hxy
    have h2' : a 0 * x = a 0 * y := Nat.add_right_cancel h1'
    exact Nat.eq_of_mul_eq_mul_left ha0 h2'
  refine (hinf.image hfinj.injOn).mono ?_
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨hs1, hs2⟩ := hrec k
  refine ⟨?_, ?_, ?_⟩
  · exact cardFactors_mul_prime (hqa 0).1 (hk 0)
  · rw [show 2 * f k + 1 = q 1 * (a 1 * k + b 1) from hs1.symm]
    exact cardFactors_mul_prime (hqa 1).1 (hk 1)
  · rw [show 2 * f k + 1 = q 1 * (a 1 * k + b 1) from hs1.symm,
      show 2 * (q 1 * (a 1 * k + b 1)) + 1 = q 2 * (a 2 * k + b 2) from hs2.symm]
    exact cardFactors_mul_prime (hqa 2).1 (hk 2)

end OMA.R_oeis_a133123_R1
