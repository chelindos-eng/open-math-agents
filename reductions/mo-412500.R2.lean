import OMAStatements.S_mo_412500

namespace OMA.R_mo_412500_R2

open OMA.S_mo_412500 (sigma linkedCount)

private lemma sigma_prime_pow (p k : ℕ) (hp : Nat.Prime p) :
    sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  simp only [sigma, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigma_prime_pow_mul_sub (p k : ℕ) (hp : Nat.Prime p) :
    sigma (p ^ k) * (p - 1) = p ^ (k + 1) - 1 := by
  rw [sigma_prime_pow p k hp]
  have hp1 : 1 ≤ p := hp.one_le
  have h := mul_geom_sum (p : ℤ) (k + 1)
  have hle : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
  zify [hp1, hle]
  rw [show (∑ i ∈ Finset.range (k + 1), (p : ℤ) ^ i) * ((p : ℤ) - 1) =
      (p - 1) * ∑ i ∈ Finset.range (k + 1), (p : ℤ) ^ i by ring]
  exact h

private lemma geom_sum_mul_sub (x n : ℕ) (hx : 1 ≤ x) :
    (∑ i ∈ Finset.range n, x ^ i) * (x - 1) = x ^ n - 1 := by
  have h := mul_geom_sum (x : ℤ) n
  have hle : 1 ≤ x ^ n := Nat.one_le_pow _ _ (by omega)
  zify [hx, hle]
  linarith

private lemma geom_sum_eq_div (x n : ℕ) (hx : 2 ≤ x) :
    ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := by
  have h := geom_sum_mul_sub x n (by omega)
  rw [← h, Nat.mul_div_cancel _ (by omega)]

private lemma alt_geom_sum_mul_add (x : ℤ) (q : ℕ) (hq : Odd q) :
    (∑ i ∈ Finset.range q, (-1 : ℤ) ^ i * x ^ i) * (x + 1) = x ^ q + 1 := by
  have h := mul_geom_sum (-x) q
  have heq : ∑ i ∈ Finset.range q, (-x) ^ i = ∑ i ∈ Finset.range q, (-1 : ℤ) ^ i * x ^ i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [heq] at h
  have hodd : (-x) ^ q = -x ^ q := hq.neg_pow x
  rw [hodd] at h
  linarith

private lemma isSquare_nat_iff_int (n : ℕ) : IsSquare n ↔ IsSquare (n : ℤ) := by
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩
  · rintro ⟨r, hr⟩
    refine ⟨r.natAbs, ?_⟩
    have : (n : ℤ) = (r.natAbs : ℤ) * (r.natAbs : ℤ) := by
      rw [hr]
      have : r.natAbs * r.natAbs = (r * r).natAbs := (Int.natAbs_mul r r).symm
      rw [← Int.natCast_mul, this]
      exact (Int.natAbs_of_nonneg (mul_self_nonneg r)).symm
    exact_mod_cast this

private lemma isSquare_of_mul_coprime_left {a b : ℕ} (hcop : Nat.Coprime a b)
    (hsq : IsSquare (a * b)) : IsSquare a := by
  rw [isSquare_iff_exists_sq] at hsq ⊢
  obtain ⟨c, hc⟩ := hsq
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  by_cases hb : b = 0
  · simp [hb] at hcop; exact ⟨1, by simp [hcop]⟩
  have hfac : ∀ p : ℕ, Even (a.factorization p) := by
    intro p
    by_cases hp : p.Prime
    · have hmul : (a * b).factorization p = a.factorization p + b.factorization p := by
        rw [Nat.factorization_mul ha hb]; rfl
      have hc2 : (a * b).factorization p = 2 * c.factorization p := by
        rw [hc, Nat.factorization_pow]; simp
      by_cases hpa : a.factorization p = 0
      · simp [hpa]
      · have hpa_dvd : p ∣ a := by
          by_contra hd
          exact hpa (Nat.factorization_eq_zero_of_not_dvd hd)
        have hpb_ndvd : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa_dvd hpb)
        have hpb : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb_ndvd
        rw [hmul, hpb, add_zero] at hc2
        exact ⟨c.factorization p, by omega⟩
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  refine ⟨a.factorization.prod (fun p e => p ^ (e / 2)), ?_⟩
  have hsq_eq : (a.factorization.prod (fun p e => p ^ (e / 2))) ^ 2 =
      a.factorization.prod (fun p e => p ^ e) := by
    rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← pow_mul]
    congr 1
    obtain ⟨t, ht⟩ := hfac p
    omega
  rw [hsq_eq, Nat.prod_factorization_pow_eq_self ha]

private lemma isSquare_of_mul_coprime_right {a b : ℕ} (hcop : Nat.Coprime a b)
    (hsq : IsSquare (a * b)) : IsSquare b :=
  isSquare_of_mul_coprime_left hcop.symm (by rwa [mul_comm])

private lemma mod_four_of_odd_sq {n : ℕ} (hn : Odd n) (hsq : IsSquare n) : n % 4 = 1 := by
  obtain ⟨r, rfl⟩ := hsq
  have hr : Odd r := by
    by_contra hev
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
    obtain ⟨k, hk⟩ := hn
    rw [ht] at hk
    have : 2 ∣ 2 * k + 1 := ⟨2 * t * t, by rw [← hk]; ring⟩
    omega
  obtain ⟨t, rfl⟩ := hr
  have : (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1 := by ring
  omega

private lemma no_sq_squeeze {P A D : ℤ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h1 : A ^ 2 < D ^ 2 * P) (h2 : D ^ 2 * P < (A + 1) ^ 2) : ¬ IsSquare P := by
  rintro ⟨r, rfl⟩
  have hsq : D ^ 2 * (r * r) = (D * |r|) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  rw [hsq] at h1 h2
  have hdr : 0 ≤ D * |r| := mul_nonneg hD (abs_nonneg r)
  have hlt1 : A < D * |r| := by nlinarith
  have hlt2 : D * |r| < A + 1 := by nlinarith
  omega

private lemma not_isSquare_of_mod_int {n : ℤ} {m : ℕ} (hm : 0 < m)
    (h : ∀ r ∈ Finset.range m, ((r : ℤ) * (r : ℤ)) % (m : ℤ) ≠ n % (m : ℤ)) :
    ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have hmod : (r % (m : ℤ)).toNat ∈ Finset.range m := by
    rw [Finset.mem_range]
    have hnn : 0 ≤ r % (m : ℤ) := Int.emod_nonneg r (by omega)
    have hlt : r % (m : ℤ) < m := Int.emod_lt_of_pos r (by omega)
    omega
  have heq : ((r % (m : ℤ)).toNat : ℤ) = r % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg r (by omega))
  apply h _ hmod
  rw [heq]
  have h1 : (r % (m : ℤ) * (r % (m : ℤ))) % (m : ℤ) = (r * r) % (m : ℤ) :=
    (Int.mul_emod r r (m : ℤ)).symm
  exact h1

private lemma not_sq_phi3 {x : ℤ} (hx : 2 ≤ x) :
    ¬ IsSquare (x ^ 2 + x + 1) := by
  set y : ℤ := x - 2 with hy_def
  have hy : 0 ≤ y := by omega
  have hxeq : x = y + 2 := by omega
  apply no_sq_squeeze (A := x) (D := 1)
  · rw [show (x) = y + 2 by rw [hxeq]]; positivity
  · norm_num
  · have : (1 : ℤ) ^ 2 * (x ^ 2 + x + 1) - (x) ^ 2 = y + 3 := by rw [hxeq]; ring
    have : 0 < y + 3 := by positivity
    linarith
  · have : (x + 1) ^ 2 - (1 : ℤ) ^ 2 * (x ^ 2 + x + 1) = y + 2 := by rw [hxeq]; ring
    have : 0 < y + 2 := by positivity
    linarith

private lemma not_sq_phi6 {x : ℤ} (hx : 2 ≤ x) :
    ¬ IsSquare (x ^ 2 - 1 * x + 1) := by
  set y : ℤ := x - 2 with hy_def
  have hy : 0 ≤ y := by omega
  have hxeq : x = y + 2 := by omega
  apply no_sq_squeeze (A := x - 1) (D := 1)
  · rw [show (x - 1) = y + 1 by rw [hxeq]; ring]; positivity
  · norm_num
  · have : (1 : ℤ) ^ 2 * (x ^ 2 - 1 * x + 1) - (x - 1) ^ 2 = y + 2 := by rw [hxeq]; ring
    have : 0 < y + 2 := by positivity
    linarith
  · have : (x - 1 + 1) ^ 2 - (1 : ℤ) ^ 2 * (x ^ 2 - 1 * x + 1) = y + 1 := by rw [hxeq]; ring
    have : 0 < y + 1 := by positivity
    linarith

private lemma not_sq_phi5 {x : ℤ} (hx : 4 ≤ x) :
    ¬ IsSquare (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  set y : ℤ := x - 4 with hy_def
  have hy : 0 ≤ y := by omega
  have hxeq : x = y + 4 := by omega
  apply no_sq_squeeze (A := 2 * x ^ 2 + x) (D := 2)
  · rw [show (2 * x ^ 2 + x) = 2 * y ^ 2 + 17 * y + 36 by rw [hxeq]; ring]; positivity
  · norm_num
  · have : (2 : ℤ) ^ 2 * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) - (2 * x ^ 2 + x) ^ 2 = 3 * y ^ 2 + 28 * y + 68 := by rw [hxeq]; ring
    have : 0 < 3 * y ^ 2 + 28 * y + 68 := by positivity
    linarith
  · have : (2 * x ^ 2 + x + 1) ^ 2 - (2 : ℤ) ^ 2 * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) = y ^ 2 + 6 * y + 5 := by rw [hxeq]; ring
    have : 0 < y ^ 2 + 6 * y + 5 := by positivity
    linarith

private lemma not_sq_phi10 {x : ℤ} (hx : 2 ≤ x) :
    ¬ IsSquare (x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) := by
  set y : ℤ := x - 2 with hy_def
  have hy : 0 ≤ y := by omega
  have hxeq : x = y + 2 := by omega
  apply no_sq_squeeze (A := 2 * x ^ 2 - 1 * x) (D := 2)
  · rw [show (2 * x ^ 2 - 1 * x) = 2 * y ^ 2 + 7 * y + 6 by rw [hxeq]; ring]; positivity
  · norm_num
  · have : (2 : ℤ) ^ 2 * (x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) - (2 * x ^ 2 - 1 * x) ^ 2 = 3 * y ^ 2 + 8 * y + 8 := by rw [hxeq]; ring
    have : 0 < 3 * y ^ 2 + 8 * y + 8 := by positivity
    linarith
  · have : (2 * x ^ 2 - 1 * x + 1) ^ 2 - (2 : ℤ) ^ 2 * (x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) = y ^ 2 + 6 * y + 5 := by rw [hxeq]; ring
    have : 0 < y ^ 2 + 6 * y + 5 := by positivity
    linarith

private lemma not_sq_phi7 {x : ℤ} (hx : 6 ≤ x) :
    ¬ IsSquare (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  set y : ℤ := x - 6 with hy_def
  have hy : 0 ≤ y := by omega
  have hxeq : x = y + 6 := by omega
  apply no_sq_squeeze (A := 8 * x ^ 3 + 4 * x ^ 2 + 3 * x + 2) (D := 8)
  · rw [show (8 * x ^ 3 + 4 * x ^ 2 + 3 * x + 2) = 8 * y ^ 3 + 148 * y ^ 2 + 915 * y + 1892 by rw [hxeq]; ring]; positivity
  · norm_num
  · have : (8 : ℤ) ^ 2 * (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) - (8 * x ^ 3 + 4 * x ^ 2 + 3 * x + 2) ^ 2 = 8 * y ^ 3 + 183 * y ^ 2 + 1384 * y + 3504 := by rw [hxeq]; ring
    have : 0 < 8 * y ^ 3 + 183 * y ^ 2 + 1384 * y + 3504 := by positivity
    linarith
  · have : (8 * x ^ 3 + 4 * x ^ 2 + 3 * x + 2 + 1) ^ 2 - (8 : ℤ) ^ 2 * (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) = 8 * y ^ 3 + 113 * y ^ 2 + 446 * y + 281 := by rw [hxeq]; ring
    have : 0 < 8 * y ^ 3 + 113 * y ^ 2 + 446 * y + 281 := by positivity
    linarith

private lemma not_sq_phi14 {x : ℤ} (hx : 4 ≤ x) :
    ¬ IsSquare (x ^ 6 - 1 * x ^ 5 + x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) := by
  set y : ℤ := x - 4 with hy_def
  have hy : 0 ≤ y := by omega
  have hxeq : x = y + 4 := by omega
  apply no_sq_squeeze (A := 8 * x ^ 3 - 4 * x ^ 2 + 3 * x - 3) (D := 8)
  · rw [show (8 * x ^ 3 - 4 * x ^ 2 + 3 * x - 3) = 8 * y ^ 3 + 92 * y ^ 2 + 355 * y + 457 by rw [hxeq]; ring]; positivity
  · norm_num
  · have : (8 : ℤ) ^ 2 * (x ^ 6 - 1 * x ^ 5 + x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) - (8 * x ^ 3 - 4 * x ^ 2 + 3 * x - 3) ^ 2 = 8 * y ^ 3 + 127 * y ^ 2 + 586 * y + 879 := by rw [hxeq]; ring
    have : 0 < 8 * y ^ 3 + 127 * y ^ 2 + 586 * y + 879 := by positivity
    linarith
  · have : (8 * x ^ 3 - 4 * x ^ 2 + 3 * x - 3 + 1) ^ 2 - (8 : ℤ) ^ 2 * (x ^ 6 - 1 * x ^ 5 + x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) = 8 * y ^ 3 + 57 * y ^ 2 + 124 * y + 36 := by rw [hxeq]; ring
    have : 0 < 8 * y ^ 3 + 57 * y ^ 2 + 124 * y + 36 := by positivity
    linarith

private lemma not_sq_phi11 {x : ℤ} (hx : 59 ≤ x) :
    ¬ IsSquare (x ^ 10 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  set y : ℤ := x - 59 with hy_def
  have hy : 0 ≤ y := by omega
  have hxeq : x = y + 59 := by omega
  apply no_sq_squeeze (A := 128 * x ^ 5 + 64 * x ^ 4 + 48 * x ^ 3 + 40 * x ^ 2 + 35 * x + 31) (D := 128)
  · rw [show (128 * x ^ 5 + 64 * x ^ 4 + 48 * x ^ 3 + 40 * x ^ 2 + 35 * x + 31) = 128 * y ^ 5 + 37824 * y ^ 4 + 4470832 * y ^ 3 + 264230360 * y ^ 2 + 7808194083 * y + 92295820904 by rw [hxeq]; ring]; positivity
  · norm_num
  · have : (128 : ℤ) ^ 2 * (x ^ 10 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) - (128 * x ^ 5 + 64 * x ^ 4 + 48 * x ^ 3 + 40 * x ^ 2 + 35 * x + 31) ^ 2 = 128 * y ^ 5 + 45216 * y ^ 4 + 6225904 * y ^ 3 + 420501431 * y ^ 2 + 13992624016 * y + 184081003968 := by rw [hxeq]; ring
    have : 0 < 128 * y ^ 5 + 45216 * y ^ 4 + 6225904 * y ^ 3 + 420501431 * y ^ 2 + 13992624016 * y + 184081003968 := by positivity
    linarith
  · have : (128 * x ^ 5 + 64 * x ^ 4 + 48 * x ^ 3 + 40 * x ^ 2 + 35 * x + 31 + 1) ^ 2 - (128 : ℤ) ^ 2 * (x ^ 10 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) = 128 * y ^ 5 + 30432 * y ^ 4 + 2715760 * y ^ 3 + 107959289 * y ^ 2 + 1623764150 * y + 510637841 := by rw [hxeq]; ring
    have : 0 < 128 * y ^ 5 + 30432 * y ^ 4 + 2715760 * y ^ 3 + 107959289 * y ^ 2 + 1623764150 * y + 510637841 := by positivity
    linarith

private lemma not_sq_phi22 {x : ℤ} (hx : 57 ≤ x) :
    ¬ IsSquare (x ^ 10 - 1 * x ^ 9 + x ^ 8 - 1 * x ^ 7 + x ^ 6 - 1 * x ^ 5 + x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) := by
  set y : ℤ := x - 57 with hy_def
  have hy : 0 ≤ y := by omega
  have hxeq : x = y + 57 := by omega
  apply no_sq_squeeze (A := 128 * x ^ 5 - 64 * x ^ 4 + 48 * x ^ 3 - 40 * x ^ 2 + 35 * x - 32) (D := 128)
  · rw [show (128 * x ^ 5 - 64 * x ^ 4 + 48 * x ^ 3 - 40 * x ^ 2 + 35 * x - 32) = 128 * y ^ 5 + 36416 * y ^ 4 + 4144176 * y ^ 3 + 235807592 * y ^ 2 + 6708894563 * y + 76349760499 by rw [hxeq]; ring]; positivity
  · norm_num
  · have : (128 : ℤ) ^ 2 * (x ^ 10 - 1 * x ^ 9 + x ^ 8 - 1 * x ^ 7 + x ^ 6 - 1 * x ^ 5 + x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) - (128 * x ^ 5 - 64 * x ^ 4 + 48 * x ^ 3 - 40 * x ^ 2 + 35 * x - 32) ^ 2 = 128 * y ^ 5 + 43808 * y ^ 4 + 5818992 * y ^ 3 + 378114119 * y ^ 2 + 12083179534 * y + 152464353111 := by rw [hxeq]; ring
    have : 0 < 128 * y ^ 5 + 43808 * y ^ 4 + 5818992 * y ^ 3 + 378114119 * y ^ 2 + 12083179534 * y + 152464353111 := by positivity
    linarith
  · have : (128 * x ^ 5 - 64 * x ^ 4 + 48 * x ^ 3 - 40 * x ^ 2 + 35 * x - 32 + 1) ^ 2 - (128 : ℤ) ^ 2 * (x ^ 10 - 1 * x ^ 9 + x ^ 8 - 1 * x ^ 7 + x ^ 6 - 1 * x ^ 5 + x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) = 128 * y ^ 5 + 29024 * y ^ 4 + 2469360 * y ^ 3 + 93501065 * y ^ 2 + 1334609592 * y + 235167888 := by rw [hxeq]; ring
    have : 0 < 128 * y ^ 5 + 29024 * y ^ 4 + 2469360 * y ^ 3 + 93501065 * y ^ 2 + 1334609592 * y + 235167888 := by positivity
    linarith

private lemma not_sq_phi13 {x : ℤ} (hx : 216 ≤ x) :
    ¬ IsSquare (x ^ 12 + x ^ 11 + x ^ 10 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  set y : ℤ := x - 216 with hy_def
  have hy : 0 ≤ y := by omega
  have hxeq : x = y + 216 := by omega
  apply no_sq_squeeze (A := 256 * x ^ 6 + 128 * x ^ 5 + 96 * x ^ 4 + 80 * x ^ 3 + 70 * x ^ 2 + 63 * x + 57) (D := 256)
  · rw [show (256 * x ^ 6 + 128 * x ^ 5 + 96 * x ^ 4 + 80 * x ^ 3 + 70 * x ^ 2 + 63 * x + 57) = 256 * y ^ 6 + 331904 * y ^ 5 + 179297376 * y ^ 4 + 51657606224 * y ^ 3 + 8371770546886 * y ^ 2 + 723601158066783 * y + 26059742365739745 by rw [hxeq]; ring]; positivity
  · norm_num
  · have : (256 : ℤ) ^ 2 * (x ^ 12 + x ^ 11 + x ^ 10 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) - (256 * x ^ 6 + 128 * x ^ 5 + 96 * x ^ 4 + 80 * x ^ 3 + 70 * x ^ 2 + 63 * x + 57) ^ 2 = 384 * y ^ 6 + 525312 * y ^ 5 + 298638012 * y ^ 4 + 90330428524 * y ^ 3 + 15335667366067 * y ^ 2 + 1385828070492418 * y + 52085406686963263 := by rw [hxeq]; ring
    have : 0 < 384 * y ^ 6 + 525312 * y ^ 5 + 298638012 * y ^ 4 + 90330428524 * y ^ 3 + 15335667366067 * y ^ 2 + 1385828070492418 * y + 52085406686963263 := by positivity
    linarith
  · have : (256 * x ^ 6 + 128 * x ^ 5 + 96 * x ^ 4 + 80 * x ^ 3 + 70 * x ^ 2 + 63 * x + 57 + 1) ^ 2 - (256 : ℤ) ^ 2 * (x ^ 12 + x ^ 11 + x ^ 10 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) = 128 * y ^ 6 + 138496 * y ^ 5 + 59956740 * y ^ 4 + 12984783924 * y ^ 3 + 1407873727705 * y ^ 2 + 61374245641148 * y + 34078044516228 := by rw [hxeq]; ring
    have : 0 < 128 * y ^ 6 + 138496 * y ^ 5 + 59956740 * y ^ 4 + 12984783924 * y ^ 3 + 1407873727705 * y ^ 2 + 61374245641148 * y + 34078044516228 := by positivity
    linarith

private lemma not_sq_phi26 {x : ℤ} (hx : 71 ≤ x) :
    ¬ IsSquare (x ^ 12 - 1 * x ^ 11 + x ^ 10 - 1 * x ^ 9 + x ^ 8 - 1 * x ^ 7 + x ^ 6 - 1 * x ^ 5 + x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) := by
  set y : ℤ := x - 71 with hy_def
  have hy : 0 ≤ y := by omega
  have hxeq : x = y + 71 := by omega
  apply no_sq_squeeze (A := 256 * x ^ 6 - 128 * x ^ 5 + 96 * x ^ 4 - 80 * x ^ 3 + 70 * x ^ 2 - 63 * x + 57) (D := 256)
  · rw [show (256 * x ^ 6 - 128 * x ^ 5 + 96 * x ^ 4 - 80 * x ^ 3 + 70 * x ^ 2 - 63 * x + 57) = 256 * y ^ 6 + 108928 * y ^ 5 + 19312096 * y ^ 4 + 1826079024 * y ^ 3 + 97125615606 * y ^ 2 + 2755169045157 * y + 32565142563798 by rw [hxeq]; ring]; positivity
  · norm_num
  · have : (256 : ℤ) ^ 2 * (x ^ 12 - 1 * x ^ 11 + x ^ 10 - 1 * x ^ 9 + x ^ 8 - 1 * x ^ 7 + x ^ 6 - 1 * x ^ 5 + x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) - (256 * x ^ 6 - 128 * x ^ 5 + 96 * x ^ 4 - 80 * x ^ 3 + 70 * x ^ 2 - 63 * x + 57) ^ 2 = 384 * y ^ 6 + 135936 * y ^ 5 + 19260732 * y ^ 4 + 1366223012 * y ^ 3 + 48604069471 * y ^ 2 + 700031682084 * y + 297014356252 := by rw [hxeq]; ring
    have : 0 < 384 * y ^ 6 + 135936 * y ^ 5 + 19260732 * y ^ 4 + 1366223012 * y ^ 3 + 48604069471 * y ^ 2 + 700031682084 * y + 297014356252 := by positivity
    linarith
  · have : (256 * x ^ 6 - 128 * x ^ 5 + 96 * x ^ 4 - 80 * x ^ 3 + 70 * x ^ 2 - 63 * x + 57 + 1) ^ 2 - (256 : ℤ) ^ 2 * (x ^ 12 - 1 * x ^ 11 + x ^ 10 - 1 * x ^ 9 + x ^ 8 - 1 * x ^ 7 + x ^ 6 - 1 * x ^ 5 + x ^ 4 - 1 * x ^ 3 + x ^ 2 - 1 * x + 1) = 128 * y ^ 6 + 81920 * y ^ 5 + 19363460 * y ^ 4 + 2285935036 * y ^ 3 + 145647161741 * y ^ 2 + 4810306408230 * y + 64833270771345 := by rw [hxeq]; ring
    have : 0 < 128 * y ^ 6 + 81920 * y ^ 5 + 19363460 * y ^ 4 + 2285935036 * y ^ 3 + 145647161741 * y ^ 2 + 4810306408230 * y + 64833270771345 := by positivity
    linarith


private lemma not_both_sq_of_prime_dvd {p r q : ℕ}
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : Odd r) (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (hqr : q ∣ r)
    (hP : ∀ s : ℕ, Odd s → 1 ≤ s → ¬ IsSquare (∑ i ∈ Finset.range q, ((p ^ s : ℕ) : ℤ) ^ i))
    (hQ : ∀ s : ℕ, Odd s → 1 ≤ s → ¬ IsSquare (∑ i ∈ Finset.range q, (-1 : ℤ) ^ i * ((p ^ s : ℕ) : ℤ) ^ i)) :
    ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2)) := by
  rintro ⟨hsq1, hsq2⟩
  obtain ⟨s, rfl⟩ := hqr
  have hs_odd : Odd s := by
    by_contra hev
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
    obtain ⟨t, ht⟩ := hr
    rw [hu] at ht
    have : 2 ∣ 2 * t + 1 := ⟨q * u, by rw [← ht]; ring⟩
    omega
  have hs_pos : 1 ≤ s := by obtain ⟨t, ht⟩ := hs_odd; omega
  have hq_odd : Odd q := by
    by_contra hev
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
    obtain ⟨t, ht⟩ := hr
    rw [hu] at ht
    have : 2 ∣ 2 * t + 1 := ⟨u * s, by rw [← ht]; ring⟩
    omega
  set x : ℕ := p ^ s with hx_def
  have hx2 : 2 ≤ x := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hx_odd : Odd x := hp_odd.pow
  have hp2 : 2 ≤ p := hp.two_le
  set A1 : ℕ := (x - 1) / (p - 1) with hA1_def
  set Pq : ℕ := ∑ i ∈ Finset.range q, x ^ i with hPq_def
  have hPq_mul : Pq * (x - 1) = x ^ q - 1 := geom_sum_mul_sub x q (by omega)
  have hA1_mul : A1 * (p - 1) = x - 1 := by
    have : ∑ i ∈ Finset.range s, p ^ i = A1 := geom_sum_eq_div p s hp2
    rw [← this]
    exact geom_sum_mul_sub p s (by omega)
  have hfac1 : (p ^ (q * s) - 1) / (p - 1) = A1 * Pq := by
    have h1 : p ^ (q * s) = x ^ q := by rw [hx_def, ← pow_mul, mul_comm]
    rw [h1, ← hPq_mul, ← hA1_mul]
    have : Pq * (A1 * (p - 1)) = A1 * Pq * (p - 1) := by ring
    rw [this, Nat.mul_div_cancel _ (by omega)]
  set A2 : ℕ := (x + 1) / 2 with hA2_def
  have hA2_mul : 2 * A2 = x + 1 := by
    obtain ⟨t, ht⟩ := hx_odd
    omega
  set Qq_int : ℤ := ∑ i ∈ Finset.range q, (-1 : ℤ) ^ i * (x : ℤ) ^ i with hQq_int_def
  have hQq_mul_int : Qq_int * ((x : ℤ) + 1) = (x : ℤ) ^ q + 1 :=
    alt_geom_sum_mul_add (x : ℤ) q hq_odd
  have hQq_pos : 0 < Qq_int := by
    have hxp : (0 : ℤ) < (x : ℤ) + 1 := by omega
    have hrhs : (0 : ℤ) < (x : ℤ) ^ q + 1 := by positivity
    nlinarith
  set Qq : ℕ := Qq_int.toNat with hQq_def
  have hQq_cast : (Qq : ℤ) = Qq_int := Int.toNat_of_nonneg hQq_pos.le
  have hfac2 : (p ^ (q * s) + 1) / 2 = A2 * Qq := by
    have h1 : p ^ (q * s) = x ^ q := by rw [hx_def, ← pow_mul, mul_comm]
    have hmul_int : ((x : ℤ) ^ q + 1) = 2 * ((A2 : ℤ) * (Qq : ℤ)) := by
      rw [← hQq_mul_int, hQq_cast]
      have : ((x : ℤ) + 1) = 2 * (A2 : ℤ) := by exact_mod_cast hA2_mul.symm
      rw [this]; ring
    have hmul_nat : x ^ q + 1 = 2 * (A2 * Qq) := by exact_mod_cast hmul_int
    rw [h1, hmul_nat, Nat.mul_div_cancel_left _ (by omega)]
  have hd1_not_cop : ¬ Nat.Coprime A1 Pq := by
    intro hcop
    rw [hfac1] at hsq1
    have hsqP : IsSquare Pq := isSquare_of_mul_coprime_right hcop hsq1
    rw [isSquare_nat_iff_int] at hsqP
    have hcast : (Pq : ℤ) = ∑ i ∈ Finset.range q, (x : ℤ) ^ i := by simp [hPq_def]
    rw [hcast] at hsqP
    exact hP s hs_odd hs_pos hsqP
  have hq_dvd_xm1 : q ∣ x - 1 := by
    set d := Nat.gcd A1 Pq with hd_def
    have hd_ne1 : d ≠ 1 := fun h1 => hd1_not_cop h1
    have hd_dvd_xm1 : d ∣ x - 1 := dvd_trans (Nat.gcd_dvd_left A1 Pq) ⟨p - 1, hA1_mul.symm⟩
    have hd_dvd_q : d ∣ q := by
      have hmod : (x : ℤ) ≡ 1 [ZMOD (d : ℤ)] := by
        have hsub : (d : ℤ) ∣ (x : ℤ) - 1 := by
          have := Int.natCast_dvd_natCast.mpr hd_dvd_xm1
          rwa [Int.ofNat_sub (by omega : 1 ≤ x)] at this
        exact (Int.modEq_iff_dvd.mpr hsub).symm
      have hPq_mod : (Pq : ℤ) % (d : ℤ) = (q : ℤ) % (d : ℤ) := by
        have hcast : (Pq : ℤ) = ∑ i ∈ Finset.range q, (x : ℤ) ^ i := by simp [hPq_def]
        rw [hcast, Finset.sum_int_mod]
        have hterm : ∀ i ∈ Finset.range q, (x : ℤ) ^ i % (d : ℤ) = 1 % (d : ℤ) := by
          intro i _
          simpa [Int.ModEq] using hmod.pow i
        rw [Finset.sum_congr rfl hterm]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_one]
      have hd_dvd_Pq : (d : ℤ) ∣ (Pq : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right A1 Pq)
      have h0 : (Pq : ℤ) % (d : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd_dvd_Pq
      have hq0 : (q : ℤ) % (d : ℤ) = 0 := by omega
      exact Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero hq0)
    have hdeq : d = q := (hq.eq_one_or_self_of_dvd d hd_dvd_q).resolve_left hd_ne1
    rwa [← hdeq]
  have hd2_not_cop : ¬ Nat.Coprime A2 Qq := by
    intro hcop
    rw [hfac2] at hsq2
    have hsqQ : IsSquare Qq := isSquare_of_mul_coprime_right hcop hsq2
    rw [isSquare_nat_iff_int, hQq_cast] at hsqQ
    exact hQ s hs_odd hs_pos hsqQ
  have hq_dvd_xp1 : q ∣ x + 1 := by
    set d := Nat.gcd A2 Qq with hd_def
    have hd_ne1 : d ≠ 1 := fun h1 => hd2_not_cop h1
    have hd_dvd_xp1 : d ∣ x + 1 := dvd_trans (Nat.gcd_dvd_left A2 Qq) ⟨2, by omega⟩
    have hd_dvd_q : d ∣ q := by
      have hmod : (-(x : ℤ)) ≡ 1 [ZMOD (d : ℤ)] := by
        have hadd : (d : ℤ) ∣ (x : ℤ) + 1 := by exact_mod_cast hd_dvd_xp1
        exact (Int.modEq_iff_dvd.mpr (by
          rw [show (-(x : ℤ)) - 1 = -((x : ℤ) + 1) by ring]
          exact dvd_neg.mpr hadd)).symm
      have hQq_mod : (Qq : ℤ) % (d : ℤ) = (q : ℤ) % (d : ℤ) := by
        rw [hQq_cast, hQq_int_def, Finset.sum_int_mod]
        have hterm : ∀ i ∈ Finset.range q, ((-1 : ℤ) ^ i * (x : ℤ) ^ i) % (d : ℤ) = 1 % (d : ℤ) := by
          intro i _
          have : (-1 : ℤ) ^ i * (x : ℤ) ^ i = (-(x : ℤ)) ^ i := by rw [← mul_pow]; ring_nf
          rw [this]
          simpa [Int.ModEq] using hmod.pow i
        rw [Finset.sum_congr rfl hterm]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_one]
      have hd_dvd_Qq : (d : ℤ) ∣ (Qq : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right A2 Qq)
      have h0 : (Qq : ℤ) % (d : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd_dvd_Qq
      have hq0 : (q : ℤ) % (d : ℤ) = 0 := by omega
      exact Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero hq0)
    have hdeq : d = q := (hq.eq_one_or_self_of_dvd d hd_dvd_q).resolve_left hd_ne1
    rwa [← hdeq]
  have hq2 : q ∣ 2 := by
    have hsub := Nat.dvd_sub hq_dvd_xp1 hq_dvd_xm1
    have : (x + 1) - (x - 1) = 2 := by omega
    rwa [this] at hsub
  have := Nat.le_of_dvd (by norm_num) hq2
  omega

private lemma prime_mod_eight_eq_one_ge_17 {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 1) :
    17 ≤ p := by
  by_contra hlt
  interval_cases p <;> first | omega | (norm_num at hp)

private lemma small_pow_eq_self {p s : ℕ} (hp : 17 ≤ p) (hs : Odd s)
    (hlt : p ^ s < 216) : s = 1 := by
  by_contra hne
  have hs3 : 3 ≤ s := by obtain ⟨t, rfl⟩ := hs; omega
  have h1 : 17 ^ 3 ≤ p ^ s :=
    le_trans (Nat.pow_le_pow_left hp 3) (Nat.pow_le_pow_right (by omega) hs3)
  norm_num at h1
  omega

private lemma not_both_sq_dvd_3 {p r : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 1) (hr : Odd r)
    (h : 3 ∣ r) : ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2)) := by
  have hp17 : 17 ≤ p := prime_mod_eight_eq_one_ge_17 hp hp8
  apply not_both_sq_of_prime_dvd hp (Nat.odd_iff.mpr (by omega)) hr (by decide) (by decide) h
  · intro s _ hs1
    have hx : (2 : ℤ) ≤ ((p ^ s : ℕ) : ℤ) := by
      have : 17 ≤ p ^ s := le_trans hp17 (Nat.le_self_pow (by omega) p); omega
    have hns := not_sq_phi3 hx
    convert hns using 2
    simp [Finset.sum_range_succ]; ring
  · intro s _ hs1
    have hx : (2 : ℤ) ≤ ((p ^ s : ℕ) : ℤ) := by
      have : 17 ≤ p ^ s := le_trans hp17 (Nat.le_self_pow (by omega) p); omega
    have hns := not_sq_phi6 hx
    convert hns using 2
    simp [Finset.sum_range_succ]; ring

private lemma not_both_sq_dvd_5 {p r : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 1) (hr : Odd r)
    (h : 5 ∣ r) : ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2)) := by
  have hp17 : 17 ≤ p := prime_mod_eight_eq_one_ge_17 hp hp8
  apply not_both_sq_of_prime_dvd hp (Nat.odd_iff.mpr (by omega)) hr (by decide) (by decide) h
  · intro s _ hs1
    have hx : (4 : ℤ) ≤ ((p ^ s : ℕ) : ℤ) := by
      have : 17 ≤ p ^ s := le_trans hp17 (Nat.le_self_pow (by omega) p); omega
    have hns := not_sq_phi5 hx
    convert hns using 2
    simp [Finset.sum_range_succ]; ring
  · intro s _ hs1
    have hx : (2 : ℤ) ≤ ((p ^ s : ℕ) : ℤ) := by
      have : 17 ≤ p ^ s := le_trans hp17 (Nat.le_self_pow (by omega) p); omega
    have hns := not_sq_phi10 hx
    convert hns using 2
    simp [Finset.sum_range_succ]; ring

private lemma not_both_sq_dvd_7 {p r : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 1) (hr : Odd r)
    (h : 7 ∣ r) : ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2)) := by
  have hp17 : 17 ≤ p := prime_mod_eight_eq_one_ge_17 hp hp8
  apply not_both_sq_of_prime_dvd hp (Nat.odd_iff.mpr (by omega)) hr (by decide) (by decide) h
  · intro s _ hs1
    have hx : (6 : ℤ) ≤ ((p ^ s : ℕ) : ℤ) := by
      have : 17 ≤ p ^ s := le_trans hp17 (Nat.le_self_pow (by omega) p); omega
    have hns := not_sq_phi7 hx
    convert hns using 2
    simp [Finset.sum_range_succ]; ring
  · intro s _ hs1
    have hx : (4 : ℤ) ≤ ((p ^ s : ℕ) : ℤ) := by
      have : 17 ≤ p ^ s := le_trans hp17 (Nat.le_self_pow (by omega) p); omega
    have hns := not_sq_phi14 hx
    convert hns using 2
    simp [Finset.sum_range_succ]; ring

private lemma not_both_sq_dvd_11 {p r : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 1) (hr : Odd r)
    (h : 11 ∣ r) : ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2)) := by
  have hp17 : 17 ≤ p := prime_mod_eight_eq_one_ge_17 hp hp8
  apply not_both_sq_of_prime_dvd hp (Nat.odd_iff.mpr (by omega)) hr (by decide) (by decide) h
  · intro s hs hs1
    by_cases hge : 59 ≤ p ^ s
    · have hns := not_sq_phi11 (x := ((p ^ s : ℕ) : ℤ)) (by omega)
      convert hns using 2
      simp [Finset.sum_range_succ]; ring
    · push Not at hge
      have hs_eq : s = 1 := small_pow_eq_self hp17 hs (by omega)
      subst hs_eq; simp only [pow_one] at hge ⊢
      have hp_cases : p = 17 ∨ p = 41 := by
        have hp_eq : p = 8 * (p / 8) + 1 := by omega
        set m := p / 8
        have hm_lo : 2 ≤ m := by omega
        have hm_hi : m ≤ 8 := by omega
        interval_cases m <;> (try omega) <;> (rw [hp_eq] at hp; norm_num at hp)
      rcases hp_cases with rfl | rfl
      · exact not_isSquare_of_mod_int (m := 5) (by norm_num) (by decide)
      · exact not_isSquare_of_mod_int (m := 13) (by norm_num) (by decide)
  · intro s hs hs1
    by_cases hge : 57 ≤ p ^ s
    · have hns := not_sq_phi22 (x := ((p ^ s : ℕ) : ℤ)) (by omega)
      convert hns using 2
      simp [Finset.sum_range_succ]; ring
    · push Not at hge
      have hs_eq : s = 1 := small_pow_eq_self hp17 hs (by omega)
      subst hs_eq; simp only [pow_one] at hge ⊢
      have hp_cases : p = 17 ∨ p = 41 := by
        have hp_eq : p = 8 * (p / 8) + 1 := by omega
        set m := p / 8
        have hm_lo : 2 ≤ m := by omega
        have hm_hi : m ≤ 8 := by omega
        interval_cases m <;> (try omega) <;> (rw [hp_eq] at hp; norm_num at hp)
      rcases hp_cases with rfl | rfl
      · exact not_isSquare_of_mod_int (m := 3) (by norm_num) (by decide)
      · exact not_isSquare_of_mod_int (m := 3) (by norm_num) (by decide)

private lemma not_both_sq_dvd_13 {p r : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 1) (hr : Odd r)
    (h : 13 ∣ r) : ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2)) := by
  have hp17 : 17 ≤ p := prime_mod_eight_eq_one_ge_17 hp hp8
  apply not_both_sq_of_prime_dvd hp (Nat.odd_iff.mpr (by omega)) hr (by decide) (by decide) h
  · intro s hs hs1
    by_cases hge : 216 ≤ p ^ s
    · have hns := not_sq_phi13 (x := ((p ^ s : ℕ) : ℤ)) (by omega)
      convert hns using 2
      simp [Finset.sum_range_succ]; ring
    · push Not at hge
      have hs_eq : s = 1 := small_pow_eq_self hp17 hs hge
      subst hs_eq; simp only [pow_one] at hge ⊢
      have hp_cases : p = 17 ∨ p = 41 ∨ p = 73 ∨ p = 89 ∨
          p = 97 ∨ p = 113 ∨ p = 137 ∨ p = 193 := by
        have hp_eq : p = 8 * (p / 8) + 1 := by omega
        set m := p / 8
        have hm_lo : 2 ≤ m := by omega
        have hm_hi : m ≤ 26 := by omega
        interval_cases m <;> (try omega) <;> (rw [hp_eq] at hp; norm_num at hp)
      rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact not_isSquare_of_mod_int (m := 11) (by norm_num) (by decide)
      · exact not_isSquare_of_mod_int (m := 5) (by norm_num) (by decide)
      · exact not_isSquare_of_mod_int (m := 11) (by norm_num) (by decide)
      · exact not_isSquare_of_mod_int (m := 11) (by norm_num) (by decide)
      · exact not_isSquare_of_mod_int (m := 17) (by norm_num) (by decide)
      · exact not_isSquare_of_mod_int (m := 7) (by norm_num) (by decide)
      · exact not_isSquare_of_mod_int (m := 29) (by norm_num) (by decide)
      · exact not_isSquare_of_mod_int (m := 11) (by norm_num) (by decide)
  · intro s hs hs1
    by_cases hge : 71 ≤ p ^ s
    · have hns := not_sq_phi26 (x := ((p ^ s : ℕ) : ℤ)) (by omega)
      convert hns using 2
      simp [Finset.sum_range_succ]; ring
    · push Not at hge
      have hs_eq : s = 1 := small_pow_eq_self hp17 hs (by omega)
      subst hs_eq; simp only [pow_one] at hge ⊢
      have hp_cases : p = 17 ∨ p = 41 := by
        have hp_eq : p = 8 * (p / 8) + 1 := by omega
        set m := p / 8
        have hm_lo : 2 ≤ m := by omega
        have hm_hi : m ≤ 8 := by omega
        interval_cases m <;> (try omega) <;> (rw [hp_eq] at hp; norm_num at hp)
      rcases hp_cases with rfl | rfl
      · exact not_isSquare_of_mod_int (m := 19) (by norm_num) (by decide)
      · exact not_isSquare_of_mod_int (m := 7) (by norm_num) (by decide)

-- Case k = 1: completely stripped of Fin v, Real.log, linkedCount, and the OPN wrapper.
-- (When k = 1 and gcd(sigma p, sigma a^2) = 1, we have p = 2*y^2 - 1, a = y*t with y,t odd coprime,
--  and sigma(y^2)*sigma(t^2) = p*t^2; moreover linkedCount = v automatically in this case.)
def H1 : Prop :=
  ∀ (y t : ℕ), 3 ≤ y → Odd y → Odd t → Nat.Coprime y t →
    Nat.Prime (2 * y ^ 2 - 1) → Nat.Coprime (2 * y ^ 2 - 1) t →
    sigma (y ^ 2) * sigma (t ^ 2) ≠ (2 * y ^ 2 - 1) * t ^ 2

-- Case k > 1: pure Nagell-Ljunggren system with p = 1 (mod 8), r = (k+1)/2 = 1 (mod 4), r >= 17,
-- and 3, 5, 7, 11, 13 not dividing r (no sigma, no Fin v, no Real.log, no linkedCount).
def H2 : Prop :=
  ∀ (p r : ℕ), Nat.Prime p → p % 8 = 1 → r % 4 = 1 →
    17 ≤ r → ¬ (3 ∣ r) → ¬ (5 ∣ r) → ¬ (7 ∣ r) → ¬ (11 ∣ r) → ¬ (13 ∣ r) →
    ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2))

theorem main : H1 → H2 → type_of% @OMA.S_mo_412500.main := by
  intro h1 h2 v p k prime exponent hp hp4 hk4 _hinj hpr
  dsimp only
  intro hperfect _hlink
  by_contra hng
  have hsig_pk_pos : 0 < sigma (p ^ k) := by
    rw [sigma_prime_pow p k hp]
    exact Finset.sum_pos (fun i _ => pow_pos hp.pos i) (Finset.nonempty_range_iff.mpr (by omega))
  have hgcd1 : Nat.gcd (sigma (p ^ k)) (sigma (∏ i : Fin v, prime i ^ (2 * exponent i))) = 1 := by
    have hpos := Nat.gcd_pos_of_pos_left (sigma (∏ i : Fin v, prime i ^ (2 * exponent i))) hsig_pk_pos
    omega
  set a : ℕ := ∏ i : Fin v, prime i ^ exponent i with ha_def
  have hsq_eq : (∏ i : Fin v, prime i ^ (2 * exponent i)) = a ^ 2 := by
    rw [ha_def, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, Nat.mul_comm 2]
  rw [hsq_eq] at hperfect hgcd1
  have hcop_pa : Nat.Coprime p a := by
    rw [ha_def]
    apply Nat.Coprime.prod_right
    intro i _
    apply Nat.Coprime.pow_right
    exact hp.coprime_iff_not_dvd.mpr fun hd =>
      (hpr i).2.2.1 ((Nat.prime_dvd_prime_iff_eq hp (hpr i).1).mp hd).symm
  have hcop_pk_a2 : Nat.Coprime (p ^ k) (a ^ 2) := (hcop_pa.pow_left k).pow_right 2
  have ha_odd : Odd a := by
    rw [ha_def]
    have : ∀ (S : Finset (Fin v)), Odd (∏ i ∈ S, prime i ^ exponent i) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons i S hi ih =>
        rw [Finset.prod_cons]
        exact ((hpr i).2.1.pow).mul ih
    exact this Finset.univ
  have hmul : sigma (p ^ k) * sigma (a ^ 2) = 2 * (p ^ k * a ^ 2) := by
    have hsum : sigma (p ^ k * a ^ 2) = sigma (p ^ k) * sigma (a ^ 2) :=
      hcop_pk_a2.sum_divisors_mul
    rw [← hsum]
    exact hperfect
  have hsig_pk_mod4 : sigma (p ^ k) % 4 = 2 := by
    rw [sigma_prime_pow p k hp, Finset.sum_nat_mod]
    have hterm : ∀ i, p ^ i % 4 = 1 := fun i => by
      rw [Nat.pow_mod, hp4, one_pow, Nat.one_mod]
    simp only [hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  set s : ℕ := sigma (p ^ k) / 2 with hs_def
  have hsig_pk_eq : sigma (p ^ k) = 2 * s := by omega
  have hcop_s_sig : Nat.Coprime s (sigma (a ^ 2)) :=
    Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hgcd1
  have hsig_eq : s * sigma (a ^ 2) = p ^ k * a ^ 2 := by
    rw [hsig_pk_eq] at hmul
    have h2 : 2 * (s * sigma (a ^ 2)) = 2 * (p ^ k * a ^ 2) := by
      rw [← mul_assoc]; exact hmul
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2
  have hcop_sig_p : Nat.Coprime (sigma (p ^ k)) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    rw [sigma_prime_pow p k hp] at hdvd
    have hsum : ∑ i ∈ Finset.range (k + 1), p ^ i = 1 + ∑ i ∈ Finset.range k, p ^ (i + 1) := by
      rw [Finset.sum_range_succ']
      ring
    rw [hsum] at hdvd
    have hdvd2 : p ∣ ∑ i ∈ Finset.range k, p ^ (i + 1) :=
      Finset.dvd_sum fun i _ => dvd_pow_self p (by omega)
    exact hp.not_dvd_one ((Nat.dvd_add_left hdvd2).mp hdvd)
  have hcop_s_pk : Nat.Coprime s (p ^ k) :=
    (Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hcop_sig_p).pow_right k
  have hs_dvd_a2 : s ∣ a ^ 2 :=
    hcop_s_pk.dvd_of_dvd_mul_left ⟨sigma (a ^ 2), hsig_eq.symm⟩
  obtain ⟨w, hw⟩ := hs_dvd_a2
  have hs_pos : 0 < s := by omega
  have hsig_a2_eq : sigma (a ^ 2) = p ^ k * w := by
    have : s * sigma (a ^ 2) = s * (p ^ k * w) := by rw [hsig_eq, hw]; ring
    exact Nat.eq_of_mul_eq_mul_left hs_pos this
  have hcop_sw : Nat.Coprime s w :=
    Nat.Coprime.coprime_dvd_right ⟨p ^ k, by rw [hsig_a2_eq]; ring⟩ hcop_s_sig
  have hsq_s : IsSquare s := isSquare_of_mul_coprime_left hcop_sw ⟨a, by rw [← hw]; ring⟩
  have hsq_w : IsSquare w := isSquare_of_mul_coprime_right hcop_sw ⟨a, by rw [← hw]; ring⟩
  obtain ⟨y, hy⟩ := hsq_s
  obtain ⟨t, ht⟩ := hsq_w
  rw [← sq] at hy ht
  have hcop_yt : Nat.Coprime y t := by
    have hsw := hcop_sw
    rw [hy, ht] at hsw
    exact (hsw.coprime_dvd_left ⟨y, sq y⟩).coprime_dvd_right ⟨t, sq t⟩
  have ha_yt : a = y * t := by
    have : a ^ 2 = (y * t) ^ 2 := by rw [hw, hy, ht]; ring
    have := congrArg Nat.sqrt this
    simp at this
    exact this
  have hy_odd : Odd y := by
    rw [ha_yt] at ha_odd
    exact (Nat.odd_mul.mp ha_odd).1
  have ht_odd : Odd t := by
    rw [ha_yt] at ha_odd
    exact (Nat.odd_mul.mp ha_odd).2
  have hcop_pt : Nat.Coprime p t := by
    rw [ha_yt] at hcop_pa; exact hcop_pa.coprime_dvd_right ⟨y, mul_comm y t⟩
  set r : ℕ := (k + 1) / 2 with hr_def
  have hk_eq : k + 1 = 2 * r := by omega
  have hr_odd : Odd r := Nat.odd_iff.mpr (by omega)
  have hr_pos : 1 ≤ r := by omega
  have hprod_y2 : ((p ^ r - 1) / (p - 1)) * ((p ^ r + 1) / 2) = y ^ 2 := by
    have hsig_sub := sigma_prime_pow_mul_sub p k hp
    rw [hsig_pk_eq, hy, hk_eq] at hsig_sub
    have hpow_mul : p ^ (2 * r) = p ^ r * p ^ r := by rw [← pow_add, ← two_mul]
    have hdiff_sq : p ^ (2 * r) - 1 = (p ^ r - 1) * (p ^ r + 1) := by
      have h1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
      have h2 : 1 ≤ p ^ r * p ^ r := Nat.mul_pos h1 h1
      rw [hpow_mul]
      zify [h1, h2]
      ring
    have hpr_odd : Odd (p ^ r) := (Nat.odd_iff.mpr (by omega)).pow
    have h2div : p ^ r + 1 = 2 * ((p ^ r + 1) / 2) := by obtain ⟨u, hu⟩ := hpr_odd; omega
    have hpm1_div : p ^ r - 1 = ((p ^ r - 1) / (p - 1)) * (p - 1) := by
      rw [← geom_sum_eq_div p r hp.two_le]
      exact (geom_sum_mul_sub p r hp.one_le).symm
    rw [hdiff_sq, h2div, hpm1_div] at hsig_sub
    have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
    have : 2 * (p - 1) * (((p ^ r - 1) / (p - 1)) * ((p ^ r + 1) / 2)) =
        2 * (p - 1) * y ^ 2 := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hcop_r : Nat.Coprime ((p ^ r - 1) / (p - 1)) ((p ^ r + 1) / 2) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd ((p ^ r - 1) / (p - 1)) ((p ^ r + 1) / 2)
    have hd1 : d ∣ p ^ r - 1 := dvd_trans (Nat.gcd_dvd_left _ _) ⟨p - 1, by
      rw [← geom_sum_eq_div p r hp.two_le]; exact (geom_sum_mul_sub p r hp.one_le).symm⟩
    have hd2 : d ∣ p ^ r + 1 := dvd_trans (Nat.gcd_dvd_right _ _) ⟨2, by
      have hpr_odd : Odd (p ^ r) := (Nat.odd_iff.mpr (by omega)).pow
      obtain ⟨u, hu⟩ := hpr_odd; omega⟩
    have hd_dvd2 : d ∣ 2 := by
      have hsub := Nat.dvd_sub hd2 hd1
      have h1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
      have : (p ^ r + 1) - (p ^ r - 1) = 2 := by omega
      rwa [this] at hsub
    have hodd_fac : Odd ((p ^ r - 1) / (p - 1)) := by
      rw [← geom_sum_eq_div p r hp.two_le, Nat.odd_iff, Finset.sum_nat_mod]
      have hqi : ∀ i, p ^ i % 2 = 1 := fun i => by
        rw [← Nat.odd_iff]; exact (Nat.odd_iff.mpr (by omega)).pow
      simp only [hqi, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      obtain ⟨u, hu⟩ := hr_odd; omega
    have hd_odd : Odd d := by
      obtain ⟨c, hc⟩ := Nat.gcd_dvd_left ((p ^ r - 1) / (p - 1)) ((p ^ r + 1) / 2)
      rw [hc] at hodd_fac; exact (Nat.odd_mul.mp hodd_fac).1
    have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd_dvd2
    obtain ⟨u, hu⟩ := hd_odd; omega
  have hsq1 : IsSquare ((p ^ r - 1) / (p - 1)) :=
    isSquare_of_mul_coprime_left hcop_r ⟨y, by rw [hprod_y2]; ring⟩
  have hsq2 : IsSquare ((p ^ r + 1) / 2) :=
    isSquare_of_mul_coprime_right hcop_r ⟨y, by rw [hprod_y2]; ring⟩
  have hp8 : p % 8 = 1 := by
    by_contra hne
    have hp8_5 : p % 8 = 5 := by omega
    have hpr_mod8 : p ^ r % 8 = 5 := by
      obtain ⟨u, hu⟩ := hr_odd
      have hp2_8 : p ^ 2 % 8 = 1 := by rw [Nat.pow_mod, hp8_5]
      rw [hu, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), hp2_8, hp8_5]
      norm_num
    have hodd2 : Odd ((p ^ r + 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hmod4 := mod_four_of_odd_sq hodd2 hsq2
    omega
  have hr4 : r % 4 = 1 := by
    have hodd1 : Odd ((p ^ r - 1) / (p - 1)) := by
      rw [← geom_sum_eq_div p r hp.two_le, Nat.odd_iff, Finset.sum_nat_mod]
      have hqi : ∀ i, p ^ i % 2 = 1 := fun i => by
        rw [← Nat.odd_iff]; exact (Nat.odd_iff.mpr (by omega)).pow
      simp only [hqi, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      obtain ⟨u, hu⟩ := hr_odd; omega
    have hmod4 := mod_four_of_odd_sq hodd1 hsq1
    rw [← geom_sum_eq_div p r hp.two_le, Finset.sum_nat_mod] at hmod4
    have hterm : ∀ i, p ^ i % 4 = 1 := fun i => by
      rw [Nat.pow_mod, hp4, one_pow, Nat.one_mod]
    simp only [hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hmod4
    exact hmod4
  by_cases hr1 : r = 1
  · have hk1 : k = 1 := by omega
    subst hk1
    have hp_eq : p = 2 * y ^ 2 - 1 := by
      have hsp : sigma (p ^ 1) = p + 1 := by
        rw [sigma_prime_pow p 1 hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        ring
      rw [hsp, hy] at hsig_pk_eq
      omega
    have hp17 : 17 ≤ p := prime_mod_eight_eq_one_ge_17 hp hp8
    have hy3 : 3 ≤ y := by
      by_contra hlt
      have : y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp_eq <;> omega
    have hsig_yt : sigma (y ^ 2) * sigma (t ^ 2) = p * t ^ 2 := by
      have hmul_yt : sigma (y ^ 2 * t ^ 2) = sigma (y ^ 2) * sigma (t ^ 2) :=
        ((hcop_yt.pow_left 2).pow_right 2).sum_divisors_mul
      rw [ha_yt, mul_pow, hmul_yt, pow_one, ht] at hsig_a2_eq
      exact hsig_a2_eq
    have hp' : Nat.Prime (2 * y ^ 2 - 1) := hp_eq ▸ hp
    have hcop_pt' : Nat.Coprime (2 * y ^ 2 - 1) t := hp_eq ▸ hcop_pt
    have hsig_yt' : sigma (y ^ 2) * sigma (t ^ 2) = (2 * y ^ 2 - 1) * t ^ 2 := hp_eq ▸ hsig_yt
    exact h1 y t hy3 hy_odd ht_odd hcop_yt hp' hcop_pt' hsig_yt'
  · have hnd3 : ¬ (3 ∣ r) := fun hd => not_both_sq_dvd_3 hp hp8 hr_odd hd ⟨hsq1, hsq2⟩
    have hnd5 : ¬ (5 ∣ r) := fun hd => not_both_sq_dvd_5 hp hp8 hr_odd hd ⟨hsq1, hsq2⟩
    have hnd7 : ¬ (7 ∣ r) := fun hd => not_both_sq_dvd_7 hp hp8 hr_odd hd ⟨hsq1, hsq2⟩
    have hnd11 : ¬ (11 ∣ r) := fun hd => not_both_sq_dvd_11 hp hp8 hr_odd hd ⟨hsq1, hsq2⟩
    have hnd13 : ¬ (13 ∣ r) := fun hd => not_both_sq_dvd_13 hp hp8 hr_odd hd ⟨hsq1, hsq2⟩
    have hr17 : 17 ≤ r := by
      by_contra hlt
      have : r = 5 ∨ r = 9 ∨ r = 13 := by omega
      rcases this with h | h | h
      · exact hnd5 (by rw [h])
      · exact hnd3 (by rw [h]; decide)
      · exact hnd13 (by rw [h])
    exact h2 p r hp hp8 hr4 hr17 hnd3 hnd5 hnd7 hnd11 hnd13 ⟨hsq1, hsq2⟩

end OMA.R_mo_412500_R2
