import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H1_R1
import Mathlib

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R2.H1.R1.H3.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R2.H1.R1.H3
-- Credit: @chelindos-eng
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-
# Reduction of `C_{5/1}` via the rank-3 Mordell–Weil basis of `E_{5/1}`

Let `E : v² = u³ - u² - 408 u + 6912` over `ℚ` (discriminant `Δ = -15477120000 ≠ 0`),
with rational points `G₁ = (12, 60)`, `G₂ = (-18, 90)`, `G₃ = (22, 90)`.

This reduction splits `Erdos677.erdos_677.R2.H2.R1.H2.R2.H1.R1.H3` into three steps:
* `H1`: Mordell–Weil generation — every affine rational point on `E(ℚ)` is an integer
  combination `m₁ • G₁ + m₂ • G₂ + m₃ • G₃`.
* `H2`: Effective height bound — every solution `(m, n)` with `10 ≤ n` and `n + 6 ≤ m`
  maps to a point with `|m₁|, |m₂|, |m₃| ≤ 10`.
* `H3`: Remaining finite box — no integer combination in `[-10, 10]³ \ [-1, 1]³` whose
  `u`-coordinate lies in `(25, 29)` arises from a solution `(m, n)` with `10 ≤ n`, `n + 6 ≤ m`.

Inside `main`, we prove unconditionally:
1. `E` is nonsingular and `G₁, G₂, G₃` as well as every image point `(u/d², v/d³)` are
   valid affine points on `E(ℚ)`.
2. For all `m, n : ℕ` with `10 ≤ n`, `n + 6 ≤ m` on `C_{5/1}`, the ratio
   `t = (Y - 1)/(X - 1)` satisfies `58/100 < t < 59/100`, forcing `25 < u/d² < 29`.
   (In particular `u/d² ≠ 117/4`, avoiding the single pole of the inverse birational map.)
3. All 27 combinations `m₁ • G₁ + m₂ • G₂ + m₃ • G₃` with `|m₁|, |m₂|, |m₃| ≤ 1` are either
   the point at infinity or have `u`-coordinate outside `(25, 29)`, eliminating the entire
   cube `[-1, 1]³` directly inside `main`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H1_R1_H3_R1

open WeierstrassCurve.Affine

private lemma curve_nonsingular {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 - x ^ 2 - 408 * x + 6912) :
    (⟨0, -1, 0, -408, 6912⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    dsimp
    linarith
  · by_cases hy : y = 0
    · left
      have hf : x ^ 3 - x ^ 2 - 408 * x + 6912 = 0 := by rw [hy] at heq; linarith
      intro hdf
      have hg : 3 * x ^ 2 - 2 * x - 408 = 0 := by dsimp at hdf; linarith
      have hbez : (147 * x + 3610) * (x ^ 3 - x ^ 2 - 408 * x + 6912) +
          (-49 * x ^ 2 - 1187 * x + 13740) * (3 * x ^ 2 - 2 * x - 408) = 19346400 := by ring
      rw [hf, hg] at hbez
      norm_num at hbez
    · right
      dsimp
      intro h0
      apply hy
      linarith

private lemma hu_rational (d t : ℚ) (hd : d ≠ 0) :
    (1092 + 291 * (d + 1) - 33 * (d + 1) ^ 2 + (-1515 + 15 * (d + 1)) * (t * d + 1) +
      150 * (t * d + 1) ^ 2) / d ^ 2 =
    -33 + 15 * t + 150 * t ^ 2 + 240 * (1 - 5 * t) / d := by
  field_simp
  ring

private lemma u_in_25_29 {m n : ℕ} (hn : 10 ≤ n) (hgap : n + 6 ≤ m)
    (hC : ((2 * (m : ℤ) + 7) ^ 2 - 1) * ((2 * (m : ℤ) + 7) ^ 2 - 9) *
            ((2 * (m : ℤ) + 7) ^ 2 - 25) =
          5 * ((2 * (n : ℤ) + 7) ^ 2 - 1) * ((2 * (n : ℤ) + 7) ^ 2 - 9) *
            ((2 * (n : ℤ) + 7) ^ 2 - 25)) :
    let X : ℤ := (2 * (m : ℤ) + 7) ^ 2
    let Y : ℤ := (2 * (n : ℤ) + 7) ^ 2
    let d : ℤ := X - 1
    let u : ℤ := 1092 + 291 * X - 33 * X ^ 2 + (-1515 + 15 * X) * Y + 150 * Y ^ 2
    (25 : ℚ) < (u : ℚ) / (d : ℚ) ^ 2 ∧ (u : ℚ) / (d : ℚ) ^ 2 < 29 := by
  dsimp only
  set X : ℚ := (2 * (m : ℚ) + 7) ^ 2
  set Y : ℚ := (2 * (n : ℚ) + 7) ^ 2
  set d : ℚ := X - 1
  set y₀ : ℚ := Y - 1
  have hm : (16 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show 16 ≤ m by omega)
  have hn' : (10 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hX : (1521 : ℚ) ≤ X := by
    have : (39 : ℚ) ≤ 2 * (m : ℚ) + 7 := by linarith
    nlinarith
  have hd : (1520 : ℚ) ≤ d := by linarith
  have hd_pos : 0 < d := by linarith
  have hY : (729 : ℚ) ≤ Y := by
    have : (27 : ℚ) ≤ 2 * (n : ℚ) + 7 := by linarith
    nlinarith
  have hy₀_pos : 0 < y₀ := by linarith
  have hCq : d * (d - 8) * (d - 24) = 5 * y₀ * (y₀ - 8) * (y₀ - 24) := by
    have hC' : (X - 1) * (X - 9) * (X - 25) = 5 * (Y - 1) * (Y - 9) * (Y - 25) := by
      have hc := congrArg (Int.cast (R := ℚ)) hC
      push_cast at hc
      exact hc
    calc d * (d - 8) * (d - 24)
        = (X - 1) * (X - 9) * (X - 25) := by dsimp [d]; ring
      _ = 5 * (Y - 1) * (Y - 9) * (Y - 25) := hC'
      _ = 5 * y₀ * (y₀ - 8) * (y₀ - 24) := by dsimp [y₀]; ring
  set t : ℚ := y₀ / d
  have hy₀_eq : y₀ = t * d := by
    dsimp [t]
    field_simp
  have hquad : (1 - 5 * t ^ 3) * d ^ 2 + (160 * t ^ 2 - 32) * d + 192 * (1 - 5 * t) = 0 := by
    have hsub' : d * (d - 8) * (d - 24) - 5 * (t * d) * (t * d - 8) * (t * d - 24) = 0 := by
      rw [← hy₀_eq]; linarith
    have hsub : d * ((1 - 5 * t ^ 3) * d ^ 2 + (160 * t ^ 2 - 32) * d + 192 * (1 - 5 * t)) = 0 := by
      calc d * ((1 - 5 * t ^ 3) * d ^ 2 + (160 * t ^ 2 - 32) * d + 192 * (1 - 5 * t))
          = d * (d - 8) * (d - 24) - 5 * (t * d) * (t * d - 8) * (t * d - 24) := by ring
        _ = 0 := hsub'
    exact (mul_eq_zero.mp hsub).resolve_left (ne_of_gt hd_pos)
  have ht_pos : 0 < t := div_pos hy₀_pos hd_pos
  have ht_lo : (58 : ℚ) / 100 < t := by
    by_contra hle
    push Not at hle
    have h5t3 : 5 * t ^ 3 ≤ 5 * ((58 : ℚ) / 100) ^ 3 := by
      have h1 : t ^ 2 ≤ ((58 : ℚ) / 100) ^ 2 := by nlinarith
      have h2 : t * t ^ 2 ≤ ((58 : ℚ) / 100) * ((58 : ℚ) / 100) ^ 2 := by nlinarith
      linarith [show t ^ 3 = t * t ^ 2 by ring,
                show ((58 : ℚ) / 100) ^ 3 = ((58 : ℚ) / 100) * ((58 : ℚ) / 100) ^ 2 by ring]
    have hval_pos : 0 < (1 - 5 * t ^ 3) * d ^ 2 + (160 * t ^ 2 - 32) * d + 192 * (1 - 5 * t) := by
      have h32 : -32 * d ≤ (160 * t ^ 2 - 32) * d := by nlinarith [sq_nonneg t]
      have h5t : -365 < 192 * (1 - 5 * t) := by linarith
      have hd2 : ((24 : ℚ) / 1000) * d ^ 2 ≤ (1 - 5 * t ^ 3) * d ^ 2 := by
        have hc : (24 : ℚ) / 1000 ≤ 1 - 5 * t ^ 3 := by norm_num at h5t3 ⊢; linarith
        nlinarith [sq_nonneg d]
      have hlin : (4 : ℚ) * d ≤ ((24 : ℚ) / 1000) * d ^ 2 - 32 * d := by nlinarith
      linarith
    linarith
  have ht_hi : t < (59 : ℚ) / 100 := by
    by_contra hge
    push Not at hge
    have hval0 : (1 - 5 * ((59 : ℚ) / 100) ^ 3) * d + (160 * ((59 : ℚ) / 100) ^ 2 - 32) < 0 := by
      norm_num
      linarith
    have h_lin : (1 - 5 * t ^ 3) * d + (160 * t ^ 2 - 32) < 0 := by
      have hderiv : (1 - 5 * t ^ 3) * d + (160 * t ^ 2 - 32) ≤
          (1 - 5 * ((59 : ℚ) / 100) ^ 3) * d + (160 * ((59 : ℚ) / 100) ^ 2 - 32) := by
        have hfact :
            ((1 - 5 * ((59 : ℚ) / 100) ^ 3) * d + (160 * ((59 : ℚ) / 100) ^ 2 - 32)) -
            ((1 - 5 * t ^ 3) * d + (160 * t ^ 2 - 32)) =
            (t - (59 : ℚ) / 100) * (5 * d * (t ^ 2 + (59 : ℚ) / 100 * t + ((59 : ℚ) / 100) ^ 2) -
              160 * (t + (59 : ℚ) / 100)) := by ring
        have hquad_lo : ((59 : ℚ) / 100) * (t + (59 : ℚ) / 100) ≤
            t ^ 2 + (59 : ℚ) / 100 * t + ((59 : ℚ) / 100) ^ 2 := by nlinarith
        have hpos_fac : 0 ≤ 5 * d * (t ^ 2 + (59 : ℚ) / 100 * t + ((59 : ℚ) / 100) ^ 2) -
            160 * (t + (59 : ℚ) / 100) := by
          have h1 : 5 * d * (((59 : ℚ) / 100) * (t + (59 : ℚ) / 100)) ≤
              5 * d * (t ^ 2 + (59 : ℚ) / 100 * t + ((59 : ℚ) / 100) ^ 2) := by nlinarith
          have h2 : 160 * (t + (59 : ℚ) / 100) ≤
              5 * d * (((59 : ℚ) / 100) * (t + (59 : ℚ) / 100)) := by nlinarith
          linarith
        have hprod : 0 ≤ (t - (59 : ℚ) / 100) * (5 * d * (t ^ 2 + (59 : ℚ) / 100 * t + ((59 : ℚ) / 100) ^ 2) -
              160 * (t + (59 : ℚ) / 100)) := mul_nonneg (by linarith) hpos_fac
        linarith
      linarith
    have hconst : 192 * (1 - 5 * t) < 0 := by linarith
    have hval_neg : (1 - 5 * t ^ 3) * d ^ 2 + (160 * t ^ 2 - 32) * d + 192 * (1 - 5 * t) < 0 := by
      nlinarith
    linarith
  have hu_eq : ((1092 + 291 * ((2 * (m : ℤ) + 7) ^ 2) - 33 * ((2 * (m : ℤ) + 7) ^ 2) ^ 2 +
      (-1515 + 15 * ((2 * (m : ℤ) + 7) ^ 2)) * ((2 * (n : ℤ) + 7) ^ 2) +
      150 * ((2 * (n : ℤ) + 7) ^ 2) ^ 2 : ℤ) : ℚ) / (((2 * (m : ℤ) + 7) ^ 2 - 1 : ℤ) : ℚ) ^ 2 =
      -33 + 15 * t + 150 * t ^ 2 + 240 * (1 - 5 * t) / d := by
    have hXcast : (2 * (m : ℚ) + 7) ^ 2 = d + 1 := by dsimp [d, X]; ring
    have hYcast : (2 * (n : ℚ) + 7) ^ 2 = t * d + 1 := by rw [← hy₀_eq]; dsimp [y₀, Y]; ring
    have hcast : ((1092 + 291 * ((2 * (m : ℤ) + 7) ^ 2) - 33 * ((2 * (m : ℤ) + 7) ^ 2) ^ 2 +
        (-1515 + 15 * ((2 * (m : ℤ) + 7) ^ 2)) * ((2 * (n : ℤ) + 7) ^ 2) +
        150 * ((2 * (n : ℤ) + 7) ^ 2) ^ 2 : ℤ) : ℚ) / (((2 * (m : ℤ) + 7) ^ 2 - 1 : ℤ) : ℚ) ^ 2 =
        (1092 + 291 * (d + 1) - 33 * (d + 1) ^ 2 + (-1515 + 15 * (d + 1)) * (t * d + 1) +
          150 * (t * d + 1) ^ 2) / d ^ 2 := by
      push_cast
      rw [hXcast, hYcast]
      congr 1
      ring
    rw [hcast]
    exact hu_rational d t (ne_of_gt hd_pos)
  rw [hu_eq]
  constructor
  · have hrem : -1 / 2 ≤ 240 * (1 - 5 * t) / d := by
      rw [le_div_iff₀ hd_pos]
      linarith only [ht_hi, hd]
    have ht2_lo : ((58 : ℚ) / 100) ^ 2 < t ^ 2 := by
      nlinarith only [ht_lo, ht_pos]
    norm_num at ht2_lo
    linarith only [ht_lo, ht2_lo, hrem]
  · have hrem : 240 * (1 - 5 * t) / d < 0 := by
      apply div_neg_of_neg_of_pos _ hd_pos
      linarith only [ht_lo]
    have ht2_hi : t ^ 2 < ((59 : ℚ) / 100) ^ 2 := by
      nlinarith only [ht_hi, ht_pos]
    norm_num at ht2_hi
    linarith only [ht_hi, ht2_hi, hrem]

private lemma not_in_unit_cube {x y : ℚ}
    (hxlo : 25 < x) (hxhi : x < 29)
    (hxy : (⟨0, -1, 0, -408, 6912⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular x y)
    (h1 : (⟨0, -1, 0, -408, 6912⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular 12 60)
    (h2 : (⟨0, -1, 0, -408, 6912⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular (-18) 90)
    (h3 : (⟨0, -1, 0, -408, 6912⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular 22 90)
    (m1 m2 m3 : ℤ) (hm1 : |m1| ≤ 1) (hm2 : |m2| ≤ 1) (hm3 : |m3| ≤ 1) :
    Point.some x y hxy ≠
      m1 • Point.some 12 60 h1 +
      m2 • Point.some (-18) 90 h2 +
      m3 • Point.some 22 90 h3 := by
  let E : WeierstrassCurve ℚ := ⟨0, -1, 0, -408, 6912⟩
  set G1 : E.toAffine.Point := Point.some 12 60 h1
  set G2 : E.toAffine.Point := Point.some (-18) 90 h2
  set G3 : E.toAffine.Point := Point.some 22 90 h3
  have hcheck_pair : ∀ (x₀ y₀ : ℚ) (h₀ : E.toAffine.Nonsingular x₀ y₀),
      (x₀ ≤ 25 ∨ 29 ≤ x₀) →
      Point.some x y hxy ≠ Point.some x₀ y₀ h₀ ∧
      Point.some x y hxy ≠ -Point.some x₀ y₀ h₀ := by
    intro x₀ y₀ h₀ hbad
    constructor
    · intro heq
      have hx_eq : x = x₀ := (Point.some.inj heq).1
      rcases hbad with hle | hge <;> linarith
    · intro heq
      have hneg : -Point.some x₀ y₀ h₀ = Point.some x₀ (E.toAffine.negY x₀ y₀)
          ((WeierstrassCurve.Affine.nonsingular_neg x₀ y₀).mpr h₀) := rfl
      rw [hneg] at heq
      have hx_eq : x = x₀ := (Point.some.inj heq).1
      rcases hbad with hle | hge <;> linarith
  have hadd_eq : ∀ {xa ya xb yb xc yc : ℚ}
      (ha : E.toAffine.Nonsingular xa ya) (hb : E.toAffine.Nonsingular xb yb)
      (hc : E.toAffine.Nonsingular xc yc),
      xa ≠ xb →
      let L := (ya - yb) / (xa - xb)
      xc = L ^ 2 - (-1) - xa - xb →
      yc = -(L * (xc - xa) + ya) →
      Point.some xa ya ha + Point.some xb yb hb = Point.some xc yc hc := by
    intro xa ya xb yb xc yc ha hb hc hne L hxc hyc
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne]
    congr 1
    · simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hne,
        E, L] at hxc ⊢
      linarith
    · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hne,
        WeierstrassCurve.Affine.negY, E, L] at hxc hyc ⊢
      rw [hyc, hxc]
      ring
  have hsub_eq : ∀ {xa ya xb yb xc yc : ℚ}
      (ha : E.toAffine.Nonsingular xa ya) (hb : E.toAffine.Nonsingular xb yb)
      (hc : E.toAffine.Nonsingular xc yc),
      xa ≠ xb →
      let L := (ya + yb) / (xa - xb)
      xc = L ^ 2 - (-1) - xa - xb →
      yc = -(L * (xc - xa) + ya) →
      Point.some xa ya ha + (-Point.some xb yb hb) = Point.some xc yc hc := by
    intro xa ya xb yb xc yc ha hb hc hne L hxc hyc
    have hnb : E.toAffine.Nonsingular xb (-yb) := by
      apply curve_nonsingular
      have heq := hb.1
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      dsimp [E] at heq
      linarith
    have hnegb : -Point.some xb yb hb = Point.some xb (-yb) hnb := by
      change Point.some xb (E.toAffine.negY xb yb) _ = Point.some xb (-yb) hnb
      congr 1; simp [WeierstrassCurve.Affine.negY, E]
    rw [hnegb]
    exact hadd_eq ha hnb hc hne (by simpa [sub_neg_eq_add] using hxc)
      (by simpa [sub_neg_eq_add] using hyc)
  -- Precompute the 10 nontrivial sums beyond G1, G2, G3 (all with x ∉ (25, 29)):
  have hG12 : E.toAffine.Nonsingular 8 (-64) := curve_nonsingular (by norm_num)
  have eG12 : G1 + G2 = Point.some 8 (-64) hG12 :=
    hadd_eq h1 h2 hG12 (by norm_num) (by norm_num) (by norm_num)
  have hG1m2 : E.toAffine.Nonsingular 32 (-160) := curve_nonsingular (by norm_num)
  have eG1m2 : G1 + -G2 = Point.some 32 (-160) hG1m2 :=
    hsub_eq h1 h2 hG1m2 (by norm_num) (by norm_num) (by norm_num)
  have hG13 : E.toAffine.Nonsingular (-24) 48 := curve_nonsingular (by norm_num)
  have eG13 : G1 + G3 = Point.some (-24) 48 hG13 :=
    hadd_eq h1 h3 hG13 (by norm_num) (by norm_num) (by norm_num)
  have hG1m3 : E.toAffine.Nonsingular 192 2640 := curve_nonsingular (by norm_num)
  have eG1m3 : G1 + -G3 = Point.some 192 2640 hG1m3 :=
    hsub_eq h1 h3 hG1m3 (by norm_num) (by norm_num) (by norm_num)
  have hG23 : E.toAffine.Nonsingular (-3) (-90) := curve_nonsingular (by norm_num)
  have eG23 : G2 + G3 = Point.some (-3) (-90) hG23 :=
    hadd_eq h2 h3 hG23 (by norm_num) (by norm_num) (by norm_num)
  have hG2m3 : E.toAffine.Nonsingular (69 / 4) (549 / 8) := curve_nonsingular (by norm_num)
  have eG2m3 : G2 + -G3 = Point.some (69 / 4) (549 / 8) hG2m3 :=
    hsub_eq h2 h3 hG2m3 (by norm_num) (by norm_num) (by norm_num)
  have hG123 : E.toAffine.Nonsingular 92 (-860) := curve_nonsingular (by norm_num)
  have eG123 : G1 + G2 + G3 = Point.some 92 (-860) hG123 := by
    rw [eG12]; exact hadd_eq hG12 h3 hG123 (by norm_num) (by norm_num) (by norm_num)
  have hG12m3 : E.toAffine.Nonsingular (-1252 / 49) (580 / 343) := curve_nonsingular (by norm_num)
  have eG12m3 : G1 + G2 + -G3 = Point.some (-1252 / 49) (580 / 343) hG12m3 := by
    rw [eG12]; exact hsub_eq hG12 h3 hG12m3 (by norm_num) (by norm_num) (by norm_num)
  have hG1m23 : E.toAffine.Nonsingular (-4) (-92) := curve_nonsingular (by norm_num)
  have eG1m23 : G1 + -G2 + -G3 = Point.some (-4) (-92) hG1m23 := by
    rw [eG1m2]; exact hsub_eq hG1m2 h3 hG1m23 (by norm_num) (by norm_num) (by norm_num)
  have hG1m2p3 : E.toAffine.Nonsingular 572 13660 := curve_nonsingular (by norm_num)
  have eG1m2p3 : G1 + -G2 + G3 = Point.some 572 13660 hG1m2p3 := by
    rw [eG1m2]; exact hadd_eq hG1m2 h3 hG1m2p3 (by norm_num) (by norm_num) (by norm_num)
  have hm1_cases : m1 = -1 ∨ m1 = 0 ∨ m1 = 1 := by
    have := abs_le.mp hm1; omega
  have hm2_cases : m2 = -1 ∨ m2 = 0 ∨ m2 = 1 := by
    have := abs_le.mp hm2; omega
  have hm3_cases : m3 = -1 ∨ m3 = 0 ∨ m3 = 1 := by
    have := abs_le.mp hm3; omega
  rcases hm1_cases with rfl | rfl | rfl <;>
    rcases hm2_cases with rfl | rfl | rfl <;>
    rcases hm3_cases with rfl | rfl | rfl
  all_goals
    simp only [one_zsmul, neg_one_zsmul, zero_zsmul, zero_add, add_zero]
  · -- (-1,-1,-1) = -(G1+G2+G3)
    have : -G1 + -G2 + -G3 = -(G1 + G2 + G3) := by abel
    rw [this, eG123]; exact (hcheck_pair _ _ hG123 (by norm_num)).2
  · -- (-1,-1,0) = -(G1+G2)
    have : -G1 + -G2 = -(G1 + G2) := by abel
    rw [this, eG12]; exact (hcheck_pair _ _ hG12 (by norm_num)).2
  · -- (-1,-1,1) = -(G1+G2-G3)
    have : -G1 + -G2 + G3 = -(G1 + G2 + -G3) := by abel
    rw [this, eG12m3]; exact (hcheck_pair _ _ hG12m3 (by norm_num)).2
  · -- (-1,0,-1) = -(G1+G3)
    have : -G1 + -G3 = -(G1 + G3) := by abel
    rw [this, eG13]; exact (hcheck_pair _ _ hG13 (by norm_num)).2
  · -- (-1,0,0) = -G1
    exact (hcheck_pair _ _ h1 (by norm_num)).2
  · -- (-1,0,1) = -(G1-G3)
    have : -G1 + G3 = -(G1 + -G3) := by abel
    rw [this, eG1m3]; exact (hcheck_pair _ _ hG1m3 (by norm_num)).2
  · -- (-1,1,-1) = -(G1-G2+G3)
    have : -G1 + G2 + -G3 = -(G1 + -G2 + G3) := by abel
    rw [this, eG1m2p3]; exact (hcheck_pair _ _ hG1m2p3 (by norm_num)).2
  · -- (-1,1,0) = -(G1-G2)
    have : -G1 + G2 = -(G1 + -G2) := by abel
    rw [this, eG1m2]; exact (hcheck_pair _ _ hG1m2 (by norm_num)).2
  · -- (-1,1,1) = -(G1-G2-G3)
    have : -G1 + G2 + G3 = -(G1 + -G2 + -G3) := by abel
    rw [this, eG1m23]; exact (hcheck_pair _ _ hG1m23 (by norm_num)).2
  · -- (0,-1,-1) = -(G2+G3)
    have : -G2 + -G3 = -(G2 + G3) := by abel
    rw [this, eG23]; exact (hcheck_pair _ _ hG23 (by norm_num)).2
  · -- (0,-1,0) = -G2
    exact (hcheck_pair _ _ h2 (by norm_num)).2
  · -- (0,-1,1) = -(G2-G3)
    have : -G2 + G3 = -(G2 + -G3) := by abel
    rw [this, eG2m3]; exact (hcheck_pair _ _ hG2m3 (by norm_num)).2
  · -- (0,0,-1) = -G3
    exact (hcheck_pair _ _ h3 (by norm_num)).2
  · -- (0,0,0) = 0
    exact by simp
  · -- (0,0,1) = G3
    exact (hcheck_pair _ _ h3 (by norm_num)).1
  · -- (0,1,-1) = G2-G3
    rw [eG2m3]; exact (hcheck_pair _ _ hG2m3 (by norm_num)).1
  · -- (0,1,0) = G2
    exact (hcheck_pair _ _ h2 (by norm_num)).1
  · -- (0,1,1) = G2+G3
    rw [eG23]; exact (hcheck_pair _ _ hG23 (by norm_num)).1
  · -- (1,-1,-1) = G1-G2-G3
    rw [eG1m23]; exact (hcheck_pair _ _ hG1m23 (by norm_num)).1
  · -- (1,-1,0) = G1-G2
    rw [eG1m2]; exact (hcheck_pair _ _ hG1m2 (by norm_num)).1
  · -- (1,-1,1) = G1-G2+G3
    rw [eG1m2p3]; exact (hcheck_pair _ _ hG1m2p3 (by norm_num)).1
  · -- (1,0,-1) = G1-G3
    rw [eG1m3]; exact (hcheck_pair _ _ hG1m3 (by norm_num)).1
  · -- (1,0,0) = G1
    exact (hcheck_pair _ _ h1 (by norm_num)).1
  · -- (1,0,1) = G1+G3
    rw [eG13]; exact (hcheck_pair _ _ hG13 (by norm_num)).1
  · -- (1,1,-1) = G1+G2-G3
    rw [eG12m3]; exact (hcheck_pair _ _ hG12m3 (by norm_num)).1
  · -- (1,1,0) = G1+G2
    rw [eG12]; exact (hcheck_pair _ _ hG12 (by norm_num)).1
  · -- (1,1,1) = G1+G2+G3
    rw [eG123]; exact (hcheck_pair _ _ hG123 (by norm_num)).1

/-- Mordell–Weil generation: `E_{5/1}(ℚ)` is generated by `G₁ = (12, 60)`, `G₂ = (-18, 90)`,
`G₃ = (22, 90)` (rank 3, trivial torsion). -/
def H1 : Prop :=
  let E : WeierstrassCurve ℚ := ⟨0, -1, 0, -408, 6912⟩
  ∀ (h1 : E.toAffine.Nonsingular 12 60) (h2 : E.toAffine.Nonsingular (-18) 90)
    (h3 : E.toAffine.Nonsingular 22 90) (x y : ℚ) (hxy : E.toAffine.Nonsingular x y),
    ∃ m1 m2 m3 : ℤ,
      Point.some x y hxy =
        m1 • Point.some 12 60 h1 +
        m2 • Point.some (-18) 90 h2 +
        m3 • Point.some 22 90 h3

/-- Effective elliptic-logarithm and LLL height bound: every solution `(m, n)` with `10 ≤ n`,
`n + 6 ≤ m` on `C_{5/1}` maps to a point `m₁ • G₁ + m₂ • G₂ + m₃ • G₃` with `|mᵢ| ≤ 10`. -/
def H2 : Prop :=
  let E : WeierstrassCurve ℚ := ⟨0, -1, 0, -408, 6912⟩
  ∀ (h1 : E.toAffine.Nonsingular 12 60) (h2 : E.toAffine.Nonsingular (-18) 90)
    (h3 : E.toAffine.Nonsingular 22 90) (m n : ℕ), 10 ≤ n → n + 6 ≤ m →
    let X : ℤ := (2 * (m : ℤ) + 7) ^ 2
    let Y : ℤ := (2 * (n : ℤ) + 7) ^ 2
    let d : ℤ := X - 1
    let u : ℤ := 1092 + 291 * X - 33 * X ^ 2 + (-1515 + 15 * X) * Y + 150 * Y ^ 2
    let v : ℤ := -257640 - 75690 * X + 9675 * X ^ 2 - 345 * X ^ 3 +
      (360450 - 1050 * X + 600 * X ^ 2) * Y + (-35625 - 375 * X) * Y ^ 2
    (X - 1) * (X - 9) * (X - 25) = 5 * (Y - 1) * (Y - 9) * (Y - 25) →
    ∀ (hxy : E.toAffine.Nonsingular ((u : ℚ) / (d : ℚ) ^ 2) ((v : ℚ) / (d : ℚ) ^ 3))
      (m1 m2 m3 : ℤ),
      Point.some ((u : ℚ) / (d : ℚ) ^ 2) ((v : ℚ) / (d : ℚ) ^ 3) hxy =
        m1 • Point.some 12 60 h1 +
        m2 • Point.some (-18) 90 h2 +
        m3 • Point.some 22 90 h3 →
      |m1| ≤ 10 ∧ |m2| ≤ 10 ∧ |m3| ≤ 10

/-- Remaining finite box check: no combination `m₁ • G₁ + m₂ • G₂ + m₃ • G₃` with
`|mᵢ| ≤ 10`, `max |mᵢ| ≥ 2`, and `25 < u/d² < 29` arises from a solution `(m, n)` with
`10 ≤ n`, `n + 6 ≤ m` on `C_{5/1}`. -/
def H3 : Prop :=
  let E : WeierstrassCurve ℚ := ⟨0, -1, 0, -408, 6912⟩
  ∀ (h1 : E.toAffine.Nonsingular 12 60) (h2 : E.toAffine.Nonsingular (-18) 90)
    (h3 : E.toAffine.Nonsingular 22 90) (m1 m2 m3 : ℤ),
    |m1| ≤ 10 → |m2| ≤ 10 → |m3| ≤ 10 →
    (2 ≤ |m1| ∨ 2 ≤ |m2| ∨ 2 ≤ |m3|) →
    ∀ (m n : ℕ), 10 ≤ n → n + 6 ≤ m →
    let X : ℤ := (2 * (m : ℤ) + 7) ^ 2
    let Y : ℤ := (2 * (n : ℤ) + 7) ^ 2
    let d : ℤ := X - 1
    let u : ℤ := 1092 + 291 * X - 33 * X ^ 2 + (-1515 + 15 * X) * Y + 150 * Y ^ 2
    let v : ℤ := -257640 - 75690 * X + 9675 * X ^ 2 - 345 * X ^ 3 +
      (360450 - 1050 * X + 600 * X ^ 2) * Y + (-35625 - 375 * X) * Y ^ 2
    (X - 1) * (X - 9) * (X - 25) = 5 * (Y - 1) * (Y - 9) * (Y - 25) →
    (25 : ℚ) < (u : ℚ) / (d : ℚ) ^ 2 →
    (u : ℚ) / (d : ℚ) ^ 2 < 29 →
    ∀ (hxy : E.toAffine.Nonsingular ((u : ℚ) / (d : ℚ) ^ 2) ((v : ℚ) / (d : ℚ) ^ 3)),
      Point.some ((u : ℚ) / (d : ℚ) ^ 2) ((v : ℚ) / (d : ℚ) ^ 3) hxy ≠
        m1 • Point.some 12 60 h1 +
        m2 • Point.some (-18) 90 h2 +
        m3 • Point.some 22 90 h3

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H1_R1.H3 := by
  intro hh1 hh2 hh3 m n hn hgap
  dsimp only
  rintro ⟨hd_ne, hC, hW⟩
  let E : WeierstrassCurve ℚ := ⟨0, -1, 0, -408, 6912⟩
  set X : ℤ := (2 * (m : ℤ) + 7) ^ 2
  set Y : ℤ := (2 * (n : ℤ) + 7) ^ 2
  set d : ℤ := X - 1
  set u : ℤ := 1092 + 291 * X - 33 * X ^ 2 + (-1515 + 15 * X) * Y + 150 * Y ^ 2
  set v : ℤ := -257640 - 75690 * X + 9675 * X ^ 2 - 345 * X ^ 3 +
    (360450 - 1050 * X + 600 * X ^ 2) * Y + (-35625 - 375 * X) * Y ^ 2
  have h1 : E.toAffine.Nonsingular 12 60 := curve_nonsingular (by norm_num)
  have h2 : E.toAffine.Nonsingular (-18) 90 := curve_nonsingular (by norm_num)
  have h3 : E.toAffine.Nonsingular 22 90 := curve_nonsingular (by norm_num)
  have hWq : ((v : ℚ) / (d : ℚ) ^ 3) ^ 2 =
      ((u : ℚ) / (d : ℚ) ^ 2) ^ 3 - ((u : ℚ) / (d : ℚ) ^ 2) ^ 2 -
      408 * ((u : ℚ) / (d : ℚ) ^ 2) + 6912 := by
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd_ne
    have hW' : (v : ℚ) ^ 2 = (u : ℚ) ^ 3 - (u : ℚ) ^ 2 * (d : ℚ) ^ 2 -
        408 * (u : ℚ) * (d : ℚ) ^ 4 + 6912 * (d : ℚ) ^ 6 := by
      exact_mod_cast hW
    field_simp
    linarith
  have hxy : E.toAffine.Nonsingular ((u : ℚ) / (d : ℚ) ^ 2) ((v : ℚ) / (d : ℚ) ^ 3) :=
    curve_nonsingular hWq
  have ⟨hxlo, hxhi⟩ := u_in_25_29 hn hgap hC
  obtain ⟨m1, m2, m3, hP⟩ := hh1 h1 h2 h3 ((u : ℚ) / (d : ℚ) ^ 2) ((v : ℚ) / (d : ℚ) ^ 3) hxy
  obtain ⟨hm1, hm2, hm3⟩ := hh2 h1 h2 h3 m n hn hgap hC hxy m1 m2 m3 hP
  by_cases hbig : 2 ≤ |m1| ∨ 2 ≤ |m2| ∨ 2 ≤ |m3|
  · exact hh3 h1 h2 h3 m1 m2 m3 hm1 hm2 hm3 hbig m n hn hgap hC hxlo hxhi hxy hP
  · push Not at hbig
    have hb1 : |m1| ≤ 1 := by omega
    have hb2 : |m2| ≤ 1 := by omega
    have hb3 : |m3| ≤ 1 := by omega
    exact not_in_unit_cube hxlo hxhi hxy h1 h2 h3 m1 m2 m3 hb1 hb2 hb3 hP

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H1_R1_H3_R1
