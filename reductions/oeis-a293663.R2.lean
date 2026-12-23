import OMAStatements.S_oeis_a293663

-- Reduction oeis-a293663.R2 of A293663: Circular primes that are not repunits.
-- Credit: @chelindos-eng
-- Builds on the absolute/proper split structure and Mavlo's Lemma 5 (documented by @perturbedmuffin
-- in reductions/oeis-a293663.R1.lean and project notes). Proves inside main:
--   1. Digit restriction to {1, 3, 7, 9} and mod-3 non-divisibility for circular primes >= 10.
--   2. Aperiodicity of digit words for non-repunit circular primes >= 10.
--   3. Elimination of 6 of the 12 ordered one-exception digit pairs when 11088 | m:
--        - (1,7), (7,1), (3,9), (9,3) by divisibility by 3;
--        - (9,7) at j = m/3 via (10^(m/3) + 1) * (10^(2m/3) - 10^(m/3) - 1);
--        - (9,1) at j = 0 via (10^(m/2) - 3) * (10^(m/2) + 3).
--   4. Mavlo's Lemma 5: every prime 10 < p <= m with 10 primitive mod p satisfies p - 1 | m.

namespace OMA.R_oeis_a293663_R2

open OMA.S_oeis_a293663

private lemma near_perm {n m a b : ℕ}
    (hp : (Nat.digits 10 n).Perm (b :: List.replicate (m - 1) a))
    (j : ℕ) (hj : j < m) :
    (List.replicate j a ++ b :: List.replicate (m - 1 - j) a).Perm (Nat.digits 10 n) := by
  apply List.Perm.trans List.perm_middle
  rw [← List.replicate_add, show j + (m - 1 - j) = m - 1 by omega]
  exact hp.symm

private lemma repdigit_sum (a n : ℕ) :
    Nat.ofDigits 10 (List.replicate n a) = a * ∑ i ∈ Finset.range n, 10 ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', Nat.ofDigits_append, List.length_replicate,
        Nat.ofDigits_singleton, ih, Finset.sum_range_succ]
    ring

private lemma one_exception_sum_aux (a b j r : ℕ) :
    Nat.ofDigits 10 (List.replicate j a ++ b :: List.replicate r a) =
      a * (∑ i ∈ (Finset.range (j + 1 + r)).erase j, 10 ^ i) + b * 10 ^ j := by
  induction r with
  | zero =>
    simp [Nat.ofDigits_append, repdigit_sum, Finset.range_add_one, mul_comm]
  | succ r ih =>
    have hj : j ≠ j + 1 + r := by omega
    have hm : j + 1 + r ∉ (Finset.range (j + 1 + r)).erase j := by simp
    rw [List.replicate_succ', ← List.cons_append, ← List.append_assoc,
      Nat.ofDigits_append, ih, Nat.ofDigits_singleton]
    simp only [List.length_append, List.length_replicate, List.length_cons]
    rw [show j + 1 + (r + 1) = (j + 1 + r) + 1 by omega, Finset.range_add_one,
      Finset.erase_insert_of_ne hj.symm, Finset.sum_insert hm]
    rw [show j + (r + 1) = j + 1 + r by omega]
    ring

private lemma one_exception_sum (a b m j : ℕ) (hj : j < m) :
    Nat.ofDigits 10 (List.replicate j a ++ b :: List.replicate (m - 1 - j) a) =
      a * (∑ i ∈ (Finset.range m).erase j, 10 ^ i) + b * 10 ^ j := by
  simpa only [show j + 1 + (m - 1 - j) = m by omega] using
    one_exception_sum_aux a b j (m - 1 - j)

private lemma uniform_formula (d s : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate s d) + d = d * 10 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    linear_combination 10 * ih

private lemma near_formula (a b j t : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate j a ++ b :: List.replicate t a) + a +
        9 * a * 10 ^ j = a * 10 ^ (j + 1 + t) + 9 * b * 10 ^ j := by
  rw [Nat.ofDigits_append]
  simp only [List.length_replicate, Nat.ofDigits_cons]
  have h1 := uniform_formula a j
  have h2 := uniform_formula a t
  rw [pow_add, pow_succ]
  linear_combination h1 + 10 * 10 ^ j * h2

private lemma length_le_value (l : List ℕ) (h : ∀ d ∈ l, 0 < d) :
    l.length ≤ Nat.ofDigits 10 l := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd := h d (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, Nat.ofDigits_cons]
    omega

private lemma length_lt_value (l : List ℕ) (hl : 2 ≤ l.length) (h : ∀ d ∈ l, 0 < d) :
    l.length < Nat.ofDigits 10 l := by
  cases l with
  | nil => simp at hl
  | cons d l =>
    have hd := h d (by simp)
    have ht := length_le_value l (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, Nat.ofDigits_cons] at *
    omega

private lemma geom_sum_mul_nine (m : ℕ) :
    9 * (∑ i ∈ Finset.range m, 10 ^ i) + 1 = 10 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma nine_mul_near_eq {m a b j : ℕ} (hj : j < m) :
    9 * (a * (∑ i ∈ (Finset.range m).erase j, 10 ^ i) + b * 10 ^ j) + a +
        9 * a * 10 ^ j = a * 10 ^ m + 9 * b * 10 ^ j := by
  rw [← one_exception_sum a b m j hj]
  simpa only [show j + 1 + (m - 1 - j) = m by omega] using
    near_formula a b j (m - 1 - j)

private lemma mod3_ofDigits_sum (l : List ℕ) :
    Nat.ofDigits 10 l % 3 = l.sum % 3 := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [Nat.ofDigits_cons, List.sum_cons]
    omega

private lemma mod3_near_elim {m a b j : ℕ} (hm : 3 ≤ m) (h3 : 3 ∣ m) (hj : j < m)
    (ha : 0 < a) (hb : 0 < b) (hab : a % 3 = b % 3) :
    ¬ (a * (∑ i ∈ (Finset.range m).erase j, 10 ^ i) + b * 10 ^ j).Prime := by
  rw [← one_exception_sum a b m j hj]
  set l := List.replicate j a ++ b :: List.replicate (m - 1 - j) a
  have hlen : l.length = m := by simp [l]; omega
  have hpos : ∀ d ∈ l, 0 < d := by
    intro d hd
    simp only [l, List.mem_append, List.mem_cons, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> assumption
  have hgt3 : 3 < Nat.ofDigits 10 l := by
    have hlt := length_lt_value l (by omega) hpos
    omega
  have hsum : l.sum = j * a + (b + (m - 1 - j) * a) := by
    simp [l, List.sum_append, List.sum_replicate]
  have hsum3 : 3 ∣ l.sum := by
    obtain ⟨k, rfl⟩ := h3
    have h1 : l.sum = (3 * k - 1) * a + b := by
      rw [hsum]
      have hadd : j + (3 * k - 1 - j) = 3 * k - 1 := by omega
      rw [show (3 * k - 1) * a = (j + (3 * k - 1 - j)) * a by rw [hadd], Nat.add_mul]
      ring
    rw [h1]
    have hsub : 3 * k - 1 = 3 * (k - 1) + 2 := by omega
    rw [hsub]
    have hlin : (3 * (k - 1) + 2) * a + b = 3 * ((k - 1) * a) + (2 * a + b) := by ring
    rw [hlin]
    exact dvd_add ⟨(k - 1) * a, rfl⟩ (by omega : 3 ∣ 2 * a + b)
  have hdvd : 3 ∣ Nat.ofDigits 10 l := by
    have := mod3_ofDigits_sum l
    omega
  intro hp
  have := hp.eq_one_or_self_of_dvd 3 hdvd
  omega

private lemma pair_9_7_elim {m : ℕ} (hm : 3 ≤ m) (h3 : 3 ∣ m) :
    ∃ j < m, ¬ (9 * (∑ i ∈ (Finset.range m).erase j, 10 ^ i) + 7 * 10 ^ j).Prime := by
  obtain ⟨k, rfl⟩ := h3
  have hk : 1 ≤ k := by omega
  refine ⟨k, by omega, ?_⟩
  have h9 := nine_mul_near_eq (m := 3 * k) (a := 9) (b := 7) (j := k) (by omega)
  set N := 9 * (∑ i ∈ (Finset.range (3 * k)).erase k, 10 ^ i) + 7 * 10 ^ k
  set X := 10 ^ k
  have hX : 10 ≤ X := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hX3 : 10 ^ (3 * k) = X ^ 3 := by
    simp only [X, ← pow_mul, mul_comm]
  have hNeq : N = X ^ 3 - 1 - 2 * X := by
    rw [hX3] at h9
    omega
  have hX2 : X + 2 < X ^ 2 := by nlinarith
  have hX3ge : 2 * X + 1 ≤ X ^ 3 := by nlinarith
  have hfac : N = (X + 1) * (X ^ 2 - X - 1) := by
    have hq : (X + 1) * (X ^ 2 - X - 1) + 2 * X + 1 = X ^ 3 := by
      zify [show X ≤ X ^ 2 by omega, show 1 ≤ X ^ 2 - X by omega]
      ring
    omega
  intro hp
  have h1 : 1 < X + 1 := by omega
  have h2 : 1 < X ^ 2 - X - 1 := by omega
  have hdvd : X + 1 ∣ N := ⟨X ^ 2 - X - 1, hfac⟩
  rcases hp.eq_one_or_self_of_dvd (X + 1) hdvd with h | h
  · omega
  · have : X + 1 < N := by rw [hfac]; nlinarith
    omega

private lemma pair_9_1_elim {m : ℕ} (hm : 2 ≤ m) (h2 : 2 ∣ m) :
    ∃ j < m, ¬ (9 * (∑ i ∈ (Finset.range m).erase j, 10 ^ i) + 1 * 10 ^ j).Prime := by
  obtain ⟨k, rfl⟩ := h2
  have hk : 1 ≤ k := by omega
  refine ⟨0, by omega, ?_⟩
  have h9 := nine_mul_near_eq (m := 2 * k) (a := 9) (b := 1) (j := 0) (by omega)
  set N := 9 * (∑ i ∈ (Finset.range (2 * k)).erase 0, 10 ^ i) + 1 * 10 ^ 0
  set Y := 10 ^ k
  have hY : 10 ≤ Y := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hY2 : 10 ^ (2 * k) = Y ^ 2 := by
    simp only [Y, ← pow_mul, mul_comm]
  have hNeq : N = Y ^ 2 - 9 := by
    rw [hY2] at h9
    norm_num at h9
    omega
  have hfac : N = (Y - 3) * (Y + 3) := by
    rw [hNeq]
    zify [show 9 ≤ Y ^ 2 by nlinarith, show 3 ≤ Y by omega]
    ring
  intro hp
  have hdvd : Y - 3 ∣ N := ⟨Y + 3, hfac⟩
  rcases hp.eq_one_or_self_of_dvd (Y - 3) hdvd with h | h
  · omega
  · have : Y - 3 < N := by rw [hfac]; nlinarith
    omega

private lemma mavlo_lemma5 {p m a b : ℕ} (hp : p.Prime) (hp0 : 10 < p) (hm : p ≤ m)
    (hprim : IsPrimitiveRoot (10 : ZMod p) (p - 1))
    (ha : 0 < a) (ha1 : a < 10) (hb : 0 < b) (hb1 : b < 10) (hab : b ≠ a)
    (hprime : ∀ j < m, (a * (∑ i ∈ (Finset.range m).erase j, 10 ^ i) + b * 10 ^ j).Prime) :
    p - 1 ∣ m := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p - 1) := ⟨by omega⟩
  have hanz : (a : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd ha hd; omega
  have h9 : (9 : ZMod p) ≠ 0 := by
    change ((9 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide : 0 < 9) hd; omega
  have hd : (b : ZMod p) - a ≠ 0 := by
    rw [sub_ne_zero, ne_eq, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (by omega : b < p), Nat.mod_eq_of_lt (by omega : a < p)]
    exact hab
  apply hprim.dvd_of_pow_eq_one
  by_contra hh
  let t : ZMod p := -((a : ZMod p) * (10 ^ m - 1)) / (9 * ((b : ZMod p) - a))
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hanz (sub_ne_zero.mpr hh)))
    (mul_ne_zero h9 hd)
  obtain ⟨j, hj, hj'⟩ := hprim.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ht)
  have hjm : j < m := by omega
  let l := List.replicate j a ++ b :: List.replicate (m - 1 - j) a
  have hlen : l.length = m := by simp [l]; omega
  have hval := length_lt_value l (by omega) (by
    intro d hd'
    simp only [l, List.mem_append, List.mem_cons, List.mem_replicate] at hd'
    rcases hd' with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> assumption)
  have he0 := near_formula a b j (m - 1 - j)
  rw [show j + 1 + (m - 1 - j) = m by omega] at he0
  have he : 9 * ((Nat.ofDigits 10 l : ℕ) : ZMod p) + a + 9 * a * 10 ^ j =
      a * 10 ^ m + 9 * b * 10 ^ j := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : ZMod p)) he0
  have ht' : (10 : ZMod p) ^ j * (9 * ((b : ZMod p) - a)) =
      -((a : ZMod p) * (10 ^ m - 1)) := (eq_div_iff (mul_ne_zero h9 hd)).mp hj'
  have hv0 : (9 : ZMod p) * ((Nat.ofDigits 10 l : ℕ) : ZMod p) = 0 := by
    linear_combination he + ht'
  have hv := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hv0).resolve_left h9)
  have hpl : (Nat.ofDigits 10 l).Prime := by
    rw [one_exception_sum a b m j hjm]; exact hprime j hjm
  have := hpl.eq_one_or_self_of_dvd p hv
  omega

private lemma ofDigits_pos_of_mem_pos {l : List ℕ} (hl : l ≠ []) (h : ∀ d ∈ l, 0 < d) :
    0 < Nat.ofDigits 10 l := by
  have := length_le_value l h
  have : 0 < l.length := List.length_pos_of_ne_nil hl
  omega

private lemma ofDigits_eq_zero_of_all_zero {l : List ℕ} (h : Nat.ofDigits 10 l = 0) :
    ∀ d ∈ l, d = 0 := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [Nat.ofDigits_cons] at h
    have hd : d = 0 := by omega
    have hl : Nat.ofDigits 10 l = 0 := by omega
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hd
    · exact ih hl x hx

private lemma circular_digits_mem {n : ℕ} (hc : IsCircularPrime n) (hn : 10 ≤ n) :
    ∀ d ∈ Nat.digits 10 n, d ∈ ({1, 3, 7, 9} : Finset ℕ) := by
  set L := Nat.digits 10 n
  have hLlen : 2 ≤ L.length := by
    by_contra h
    have : L.length ≤ 1 := by omega
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mp this
    omega
  have hno0 : 0 ∉ L := by
    intro h0
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem h0
    set R := L.rotate i
    have hRlen : R.length = L.length := by simp [R]
    have hR0 : R[0]'(by omega) = 0 := by
      simp [R, List.getElem_rotate, Nat.mod_eq_of_lt hi]
      exact hLi
    have hRne : R ≠ [] := by intro h; simp [h] at hRlen; omega
    obtain ⟨hd0, t, ht⟩ := List.exists_cons_of_ne_nil hRne
    have hteq : R = 0 :: t := by
      simp only [ht, List.getElem_cons_zero] at hR0
      rw [ht, hR0]
    have hlast_ne : L.getLast (by intro h; simp [h] at hLlen) ≠ 0 :=
      Nat.getLast_digit_ne_zero 10 (by omega)
    have hlast_mem : L.getLast (by intro h; simp [h] at hLlen) ∈ L :=
      List.getLast_mem _
    have hlast_R : L.getLast (by intro h; simp [h] at hLlen) ∈ R :=
      (List.mem_rotate).mpr hlast_mem
    rw [hteq] at hlast_R
    have hlast_t : L.getLast (by intro h; simp [h] at hLlen) ∈ t := by
      rcases List.mem_cons.mp hlast_R with h | h
      · exact (hlast_ne h).elim
      · exact h
    have ht_pos : 0 < Nat.ofDigits 10 t := by
      have hmem_le : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ Nat.ofDigits 10 l := by
        intro l x hx
        induction l with
        | nil => simp at hx
        | cons d tl ih =>
          simp only [Nat.ofDigits_cons]
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := ih hx; omega
      have := hmem_le t _ hlast_t
      omega
    have hpr : (Nat.ofDigits 10 R).Prime := hc i
    rw [hteq, Nat.ofDigits_cons] at hpr
    have hdvd : 2 ∣ 0 + 10 * Nat.ofDigits 10 t := ⟨5 * Nat.ofDigits 10 t, by ring⟩
    have := hpr.eq_one_or_self_of_dvd 2 hdvd
    omega
  intro d hd
  obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hd
  have hd_lt : d < 10 := Nat.digits_lt_base (by decide : 1 < 10) hd
  have hd_pos : 0 < d := by
    by_contra h
    have : d = 0 := by omega
    subst this
    exact hno0 hd
  set R := L.rotate i
  have hRlen : R.length = L.length := by simp [R]
  have hR0 : R[0]'(by omega) = d := by
    simp [R, List.getElem_rotate, Nat.mod_eq_of_lt hi]
    exact hLi
  have hRne : R ≠ [] := by intro h; simp [h] at hRlen; omega
  obtain ⟨hd0, t, ht⟩ := List.exists_cons_of_ne_nil hRne
  have hteq : R = d :: t := by
    simp only [ht, List.getElem_cons_zero] at hR0
    rw [ht, hR0]
  have ht_pos : ∀ x ∈ t, 0 < x := by
    intro x hx
    have hxR : x ∈ R := by rw [hteq]; exact List.mem_cons_of_mem d hx
    have hxL : x ∈ L := (List.mem_rotate).mp hxR
    have : x ≠ 0 := fun h => hno0 (h ▸ hxL)
    omega
  have ht_ne : t ≠ [] := by
    intro h
    have : R.length = 1 := by simp [hteq, h]
    omega
  have hval_ge : 10 ≤ Nat.ofDigits 10 R := by
    rw [hteq, Nat.ofDigits_cons]
    have := ofDigits_pos_of_mem_pos ht_ne ht_pos
    omega
  have hpr : (Nat.ofDigits 10 R).Prime := hc i
  rw [hteq, Nat.ofDigits_cons] at hpr
  have hnot2 : ¬ 2 ∣ d := by
    intro h2
    have hdvd : 2 ∣ d + 10 * Nat.ofDigits 10 t := by
      obtain ⟨q, rfl⟩ := h2
      exact ⟨q + 5 * Nat.ofDigits 10 t, by ring⟩
    have := hpr.eq_one_or_self_of_dvd 2 hdvd
    rw [hteq, Nat.ofDigits_cons] at hval_ge
    omega
  have hnot5 : ¬ 5 ∣ d := by
    intro h5
    have hdvd : 5 ∣ d + 10 * Nat.ofDigits 10 t := by
      obtain ⟨q, rfl⟩ := h5
      exact ⟨q + 2 * Nat.ofDigits 10 t, by ring⟩
    have := hpr.eq_one_or_self_of_dvd 5 hdvd
    rw [hteq, Nat.ofDigits_cons] at hval_ge
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma rotate_mul_eq {α : Type*} {L : List α} {b : ℕ} (h : L.rotate b = L) (q : ℕ) :
    L.rotate (b * q) = L := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← List.rotate_rotate, ih, h]

private lemma rotate_gcd_eq {α : Type*} {L : List α} {a b : ℕ}
    (ha : L.rotate a = L) (hb : L.rotate b = L) : L.rotate (Nat.gcd a b) = L := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb0 : b = 0
    · simpa [hb0] using ha
    · have hmod : L.rotate (a % b) = L := by
        have hdiv := Nat.div_add_mod a b
        have := congrArg (fun k => L.rotate k) hdiv
        rw [← List.rotate_rotate, rotate_mul_eq hb (a / b), ha] at this
        exact this
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih (a % b) (Nat.mod_lt a (by omega)) hb hmod

private lemma ofDigits_flatten_replicate (B : List ℕ) (k : ℕ) :
    Nat.ofDigits 10 (List.replicate k B).flatten =
      Nat.ofDigits 10 B * ∑ t ∈ Finset.range k, 10 ^ (t * B.length) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, ih, Finset.sum_range_succ']
    simp only [zero_mul, pow_zero]
    have hmul : 10 ^ B.length * (Nat.ofDigits 10 B * ∑ t ∈ Finset.range k, 10 ^ (t * B.length)) =
        Nat.ofDigits 10 B * ∑ t ∈ Finset.range k, 10 ^ ((t + 1) * B.length) := by
      rw [← mul_assoc, mul_comm (10 ^ B.length), mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      rw [← pow_add]
      congr 1
      ring
    rw [hmul]
    ring

private lemma take_replicate_of_rotate {α : Type*} {L : List α} {g : ℕ}
    (hg : 0 < g) (hLpos : 0 < L.length) (hdvd : g ∣ L.length) (hrot : L.rotate g = L) :
    L = (List.replicate (L.length / g) (L.take g)).flatten := by
  set k := L.length / g
  have hg_le : g ≤ L.length := Nat.le_of_dvd hLpos hdvd
  have hlen_eq : L.length = k * g := (Nat.div_mul_cancel hdvd).symm
  have hget_shift : ∀ (i : ℕ) (hi : i < L.length) (q : ℕ),
      L[i]'hi = L[(i + g * q) % L.length]'(Nat.mod_lt _ hLpos) := by
    intro i hi q
    have hq := rotate_mul_eq hrot q
    have := congrArg (fun M : List α => M.getD i (L[i]'hi)) hq
    simp only [List.getD_eq_getElem _ _ hi] at this
    have hlt' : i < (L.rotate (g * q)).length := by simp [hi]
    rw [List.getD_eq_getElem _ _ hlt', List.getElem_rotate] at this
    exact this.symm
  have htake_len : (L.take g).length = g := List.length_take_of_le hg_le
  apply List.ext_getElem
  · simp [List.length_flatten, htake_len, hlen_eq]
  · intro i hi1 hi2
    have hmod_lt : i % g < g := Nat.mod_lt i hg
    have hmod_L : i % g < L.length := lt_of_lt_of_le hmod_lt hg_le
    have hL_eq : L[i]'hi1 = L[i % g]'hmod_L := by
      have hdiv := Nat.div_add_mod i g
      have hsh := hget_shift (i % g) hmod_L (i / g)
      have heq_idx : (i % g + g * (i / g)) % L.length = i := by
        rw [add_comm, hdiv, Nat.mod_eq_of_lt hi1]
      simpa only [heq_idx] using hsh.symm
    have hflat_get : ∀ (r : ℕ) (j : ℕ) (hj : j < r * g),
        ((List.replicate r (L.take g)).flatten)[j]'(by
          simp [List.length_flatten, htake_len, hj]) =
        (L.take g)[j % g]'(by rw [htake_len]; exact Nat.mod_lt j hg) := by
      intro r
      induction r with
      | zero => intro j hj; omega
      | succ r ihr =>
        intro j hj
        simp only [List.replicate_succ, List.flatten_cons]
        by_cases hjg : j < g
        · rw [List.getElem_append_left (by rw [htake_len]; exact hjg)]
          simp [Nat.mod_eq_of_lt hjg]
        · rw [List.getElem_append_right (by rw [htake_len]; omega)]
          have hsub : j - (L.take g).length = j - g := by rw [htake_len]
          simp only [hsub]
          rw [ihr (j - g) (by rw [Nat.succ_mul] at hj; omega)]
          congr 1
          conv_rhs => rw [show j = (j - g) + g by omega, Nat.add_mod_right]
    rw [hL_eq, hflat_get k i (by rw [← hlen_eq]; exact hi1)]
    simp [List.getElem_take]

private lemma circular_aperiodic {n : ℕ} (hc : IsCircularPrime n) (hn : 10 ≤ n)
    (hnonrep : ¬ IsRepunit n) :
    ∀ d, 0 < d → d < (Nat.digits 10 n).length →
      (Nat.digits 10 n).rotate d ≠ Nat.digits 10 n := by
  intro d hd0 hdm hrot
  set L := Nat.digits 10 n
  set m := L.length
  set g := Nat.gcd d m
  have hrot_m : L.rotate m = L := List.rotate_length L
  have hrot_g : L.rotate g = L := rotate_gcd_eq hrot hrot_m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hd0
  have hg_dvd : g ∣ m := Nat.gcd_dvd_right d m
  have hg_lt : g < m := lt_of_le_of_lt (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d m)) hdm
  set k := m / g
  have hk_ge2 : 2 ≤ k := by
    have hmul : k * g = m := Nat.div_mul_cancel hg_dvd
    nlinarith
  set B := L.take g
  have hBlen : B.length = g := List.length_take_of_le (le_of_lt hg_lt)
  have hLflat : L = (List.replicate k B).flatten :=
    take_replicate_of_rotate hg_pos (by omega) hg_dvd hrot_g
  have hfac : n = Nat.ofDigits 10 B * ∑ t ∈ Finset.range k, 10 ^ (t * g) := by
    have := ofDigits_flatten_replicate B k
    rw [← hLflat, hBlen, Nat.ofDigits_digits] at this
    exact this
  have hsum_gt1 : 1 < ∑ t ∈ Finset.range k, 10 ^ (t * g) := by
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range k := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun t => 10 ^ (t * g)) hsub
    simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), zero_mul, pow_zero, one_mul] at hle
    have : 10 ≤ 10 ^ g := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ g := Nat.pow_le_pow_right (by norm_num) hg_pos
    omega
  have hdigs : ∀ x ∈ L, x ∈ ({1, 3, 7, 9} : Finset ℕ) := circular_digits_mem hc hn
  have hB_pos : ∀ x ∈ B, 0 < x := by
    intro x hx
    have hxL : x ∈ L := List.mem_of_mem_take hx
    have := hdigs x hxL
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  have hB_gt1 : 1 < Nat.ofDigits 10 B := by
    by_cases hg2 : 2 ≤ g
    · have := length_le_value B hB_pos
      omega
    · have hg1 : g = 1 := by omega
      have hBlen1 : B.length = 1 := by rw [hBlen, hg1]
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hBlen1
      rw [ha, Nat.ofDigits_singleton]
      have ha_mem : a ∈ L := List.mem_of_mem_take (show a ∈ B by rw [ha]; exact List.mem_singleton_self a)
      have ha_set := hdigs a ha_mem
      by_contra hle
      have ha1 : a = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_set
        omega
      apply hnonrep
      refine ⟨by omega, ?_⟩
      intro x hx
      change x ∈ L at hx
      rw [hLflat, ha, ha1] at hx
      simp only [List.mem_flatten, List.mem_replicate] at hx
      obtain ⟨l, ⟨_, rfl⟩, hxl⟩ := hx
      exact List.mem_singleton.mp hxl
  have hpr : n.Prime := by
    simpa [Nat.ofDigits_digits] using hc 0
  have hdvd_fac : Nat.ofDigits 10 B ∣ n := ⟨∑ t ∈ Finset.range k, 10 ^ (t * g), hfac⟩
  rcases hpr.eq_one_or_self_of_dvd (Nat.ofDigits 10 B) hdvd_fac with h | h
  · omega
  · have : Nat.ofDigits 10 B < n := by rw [hfac]; nlinarith
    omega

-- Mavlo, Absolute prime numbers (1995), Theorems 1 and 2 (same classification as R1.H1).
def H1 : Prop := ∀ n : ℕ, 999 < n → ¬ IsRepunit n →
    (∀ w : List ℕ, w.Perm (Nat.digits 10 n) → (Nat.ofDigits 10 w).Prime) →
    let m := (Nat.digits 10 n).length
    11088 ∣ m ∧ ∃ a b : ℕ, a ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
      b ∈ ({1, 3, 7, 9} : Finset ℕ) ∧ a ≠ b ∧
      (Nat.digits 10 n).Perm (b :: List.replicate (m - 1) a)

-- One-exception obstruction reduced to the 6 surviving digit pairs and strengthened with
-- Mavlo's Lemma 5 primitive-root divisibility condition.
def H2 : Prop := ∃ M : ℕ, ∀ m a b : ℕ, M < m → 11088 ∣ m →
    (a, b) ∈ ({(1, 3), (1, 9), (3, 1), (3, 7), (7, 3), (7, 9)} : Finset (ℕ × ℕ)) →
    (∀ p : ℕ, p.Prime → 10 < p → p ≤ m → IsPrimitiveRoot (10 : ZMod p) (p - 1) → p - 1 ∣ m) →
    ∃ j < m, ¬ (a * (∑ i ∈ (Finset.range m).erase j, 10 ^ i) + b * 10 ^ j).Prime

-- Proper circular primes (OEIS A204844) restricted to digits in {1,3,7,9}, digit sum
-- not divisible by 3, and aperiodic decimal digit word.
def H3 : Prop := {n : ℕ | IsCircularPrime n ∧ 999 < n ∧
    (∀ d ∈ Nat.digits 10 n, d ∈ ({1, 3, 7, 9} : Finset ℕ)) ∧
    ¬ (3 ∣ (Nat.digits 10 n).sum) ∧
    (∀ d, 0 < d → d < (Nat.digits 10 n).length →
      (Nat.digits 10 n).rotate d ≠ Nat.digits 10 n) ∧
    ∃ w : List ℕ, w.Perm (Nat.digits 10 n) ∧ ¬ (Nat.ofDigits 10 w).Prime}.Finite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a293663.main := by
  classical
  intro hshape hcomposite hproper
  obtain ⟨M, hM⟩ := hcomposite
  apply ((Set.finite_Iic (max 999 (10 ^ M) : ℕ)).union hproper).subset
  intro n hn
  obtain ⟨hc, hnonrep⟩ := hn
  by_cases hnsmall : n ≤ 999
  · left
    exact hnsmall.trans (Nat.le_max_left _ _)
  have hn999 : 999 < n := by omega
  by_cases hall : ∀ w : List ℕ, w.Perm (Nat.digits 10 n) → (Nat.ofDigits 10 w).Prime
  · left
    change n ≤ max 999 (10 ^ M)
    obtain ⟨hdiv, a, b, ha, hb, hab, hperm⟩ := hshape n hn999 hnonrep hall
    have hlen : (Nat.digits 10 n).length ≤ M := by
      by_contra! hlong
      set m := (Nat.digits 10 n).length
      have hdiv2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 11088) hdiv
      have hdiv3 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 11088) hdiv
      have hm_ge4 : 4 ≤ m := by
        by_contra h
        have hm_le3 : m ≤ 3 := by omega
        have := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mp hm_le3
        omega
      have hall_near : ∀ j < m,
          (a * (∑ i ∈ (Finset.range m).erase j, 10 ^ i) + b * 10 ^ j).Prime := by
        intro j hj
        have hpr := hall _ (near_perm hperm j hj)
        rwa [one_exception_sum a b m j hj] at hpr
      have ha_pos : 0 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha; omega
      have hb_pos : 0 < b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb; omega
      have ha_lt : a < 10 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha; omega
      have hb_lt : b < 10 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb; omega
      have hpair : (a, b) ∈
          ({(1, 3), (1, 9), (3, 1), (3, 7), (7, 3), (7, 9)} : Finset (ℕ × ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact (hab rfl).elim
        · simp
        · exact (mod3_near_elim (by omega) hdiv3 (j := 0) (by omega)
            (by decide) (by decide) (by decide) (hall_near 0 (by omega))).elim
        · simp
        · simp
        · exact (hab rfl).elim
        · simp
        · exact (mod3_near_elim (by omega) hdiv3 (j := 0) (by omega)
            (by decide) (by decide) (by decide) (hall_near 0 (by omega))).elim
        · exact (mod3_near_elim (by omega) hdiv3 (j := 0) (by omega)
            (by decide) (by decide) (by decide) (hall_near 0 (by omega))).elim
        · simp
        · exact (hab rfl).elim
        · simp
        · obtain ⟨j, hj, hnp⟩ := pair_9_1_elim (by omega) hdiv2
          exact (hnp (hall_near j hj)).elim
        · exact (mod3_near_elim (by omega) hdiv3 (j := 0) (by omega)
            (by decide) (by decide) (by decide) (hall_near 0 (by omega))).elim
        · obtain ⟨j, hj, hnp⟩ := pair_9_7_elim (by omega) hdiv3
          exact (hnp (hall_near j hj)).elim
        · exact (hab rfl).elim
      have hmavlo : ∀ p : ℕ, p.Prime → 10 < p → p ≤ m →
          IsPrimitiveRoot (10 : ZMod p) (p - 1) → p - 1 ∣ m :=
        fun p hp hp10 hpm hprim =>
          mavlo_lemma5 hp hp10 hpm hprim ha_pos ha_lt hb_pos hb_lt hab.symm hall_near
      obtain ⟨j, hj, hbad⟩ := hM m a b hlong hdiv hpair hmavlo
      exact hbad (hall_near j hj)
    exact ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mp hlen).le.trans
      (Nat.le_max_right _ _)
  · right
    push Not at hall
    have hdigs := circular_digits_mem hc (by omega)
    have hsum3 : ¬ (3 ∣ (Nat.digits 10 n).sum) := by
      intro h3
      have hdvd : 3 ∣ n := by
        have h := mod3_ofDigits_sum (Nat.digits 10 n)
        rw [Nat.ofDigits_digits] at h
        omega
      have hpr : n.Prime := by simpa [Nat.ofDigits_digits] using hc 0
      have := hpr.eq_one_or_self_of_dvd 3 hdvd
      omega
    have haper := circular_aperiodic hc (by omega) hnonrep
    exact ⟨hc, hn999, hdigs, hsum3, haper, hall⟩

end OMA.R_oeis_a293663_R2
