import OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R3
import Mathlib

-- Reduction opg-wide-partition-conjecture.R2.H1.R3.H1.R1 of step opg-wide-partition-conjecture.R2.H1.R3.H1
-- Credit: @chelindos-eng

/-!
# Reduction of `opg-wide-partition-conjecture.R2.H1.R3.H1`: maximum-only-repeated and divisible-block families

Step `opg-wide-partition-conjecture.R2.H1.R3.H1` asks to show that a wide partition is Latin when
some part occurs at least three times and the partition lies outside the even-shift family `F_k`
proved in `R2.H1.R3`.

This reduction proves two further infinite families outright, with explicit tableaux and no gaps:

1. **Maximum-only-repeated family (`isLatin_of_max_only_rep`).** Every wide partition whose only
   repeated part is its largest part `a = m.sup` (occurring `k ≥ 1` times, with every smaller part
   simple) is Latin. By wideness at `μ = m` and prefix length `1`, we have `m.card ≤ a`, so at
   least `k - 1` integers in `{1, …, a - 1}` are absent from `m`. Picking `k - 1` distinct absent
   values `t_1, …, t_{k-1}` and setting shifts `s_0 = 0`, `s_i = a - t_i`, the tableau
   `T i j = a - ((j + s_i) % a)` on the `k` rows of length `a` and `T i j = rowLen m i - j` on
   every shorter row is Latin. This subsumes the even-shift family `F_k` of `R2.H1.R3` (dropping
   both `2k - 1 ≤ a` and the parity gap condition), the all-equal family of `R2.H1.R1`, and the
   one-short-row family of `R2.H1.R4`.

2. **Divisible-block family (`isLatin_of_div_and_count_le`).** Every multiset `m` for which there
   exists `g ≥ 1` dividing every part and satisfying `m.count p ≤ g` for all `p ∈ m` is Latin
   (without even assuming wideness). Writing each row length as `q * g` and indexing copies of the
   same length by `r = ((sortedParts m).take i).count (rowLen m i) < g`, the tableau
   `T i j = (q - 1 - j / g) * g + ((j % g + r) % g) + 1` reverses blocks of size `g` (separating
   distinct row lengths) and cyclically shifts inside each block (separating equal row lengths).

The remaining wide partitions necessarily have at least one repeated part strictly below `m.sup`
and fail the divisible-block condition; they are split into the two-value shapes (`H1`, exactly two
distinct part sizes) and the shapes with at least three distinct part sizes (`H2`).
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H1_R3_H1_R1

open OMA.S_opg_wide_partition_conjecture

/-! ## Elementary facts about `sortedParts` and `rowLen` -/

private lemma sortedParts_pairwise (m : Multiset ℕ) : (sortedParts m).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort m (· ≥ ·)

private lemma sortedParts_mem (m : Multiset ℕ) (p : ℕ) : p ∈ sortedParts m ↔ p ∈ m :=
  Multiset.mem_sort (· ≥ ·)

private lemma sortedParts_count (m : Multiset ℕ) (p : ℕ) :
    (sortedParts m).count p = m.count p := by
  have h := Multiset.coe_count p (m.sort (· ≥ ·))
  rw [Multiset.sort_eq] at h
  simpa [sortedParts] using h.symm

private lemma getElem_le_getElem {m : Multiset ℕ} {i j : ℕ} (hij : i ≤ j)
    (hj : j < (sortedParts m).length) : (sortedParts m)[j] ≤ (sortedParts m)[i] := by
  have hi : i < (sortedParts m).length := Nat.lt_of_le_of_lt hij hj
  rcases Nat.lt_or_eq_of_le hij with h | h
  · exact List.pairwise_iff_getElem.mp (sortedParts_pairwise m) i j hi hj h
  · subst h; exact le_rfl

private lemma rowLen_eq_zero_of_length_le {m : Multiset ℕ} {i : ℕ}
    (h : (sortedParts m).length ≤ i) : rowLen m i = 0 :=
  List.getD_eq_default _ 0 h

private lemma lt_length_of_rowLen_pos {m : Multiset ℕ} {i : ℕ} (h : 0 < rowLen m i) :
    i < (sortedParts m).length := by
  by_contra hcon
  rw [rowLen_eq_zero_of_length_le (by omega : (sortedParts m).length ≤ i)] at h
  exact lt_irrefl 0 h

private lemma rowLen_mem_of_pos {m : Multiset ℕ} {i : ℕ} (h : 0 < rowLen m i) :
    rowLen m i ∈ m := by
  have hi := lt_length_of_rowLen_pos h
  rw [show rowLen m i = (sortedParts m)[i] from List.getD_eq_getElem _ 0 hi]
  exact (sortedParts_mem m _).mp (List.getElem_mem hi)

private lemma rowLen_le_a {m : Multiset ℕ} {a : ℕ} (hmax : ∀ p ∈ m, p ≤ a) (i : ℕ) :
    rowLen m i ≤ a := by
  by_cases h : 0 < rowLen m i
  · exact hmax _ (rowLen_mem_of_pos h)
  · omega

private lemma getElem_le_a {m : Multiset ℕ} {a : ℕ} (hmax : ∀ p ∈ m, p ≤ a)
    (i : ℕ) (hi : i < (sortedParts m).length) : (sortedParts m)[i] ≤ a := by
  have h := rowLen_le_a (m := m) (a := a) hmax i
  rwa [show rowLen m i = (sortedParts m)[i] from List.getD_eq_getElem _ 0 hi] at h

private lemma sup_mem_of_ne_zero {m : Multiset ℕ} (hm : m ≠ 0) : m.sup ∈ m := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hm
  | cons a s ih =>
    rw [Multiset.sup_cons]
    by_cases hs : s = 0
    · subst hs; simp
    · have hmem : s.sup ∈ s := ih hs
      rcases le_total a s.sup with hle | hle
      · rw [sup_eq_right.mpr hle]; exact Multiset.mem_cons_of_mem hmem
      · rw [sup_eq_left.mpr hle]; exact Multiset.mem_cons_self a s

private lemma card_le_sup_of_isWide {m : Multiset ℕ} (hpos : ∀ p ∈ m, 0 < p) (hw : IsWide m) :
    m.card ≤ m.sup := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm; simp
  · have hmem : m.sup ∈ m := sup_mem_of_ne_zero hm
    have hsup : 0 < m.sup := hpos _ hmem
    have hd := hw m le_rfl 1
    have h1 : ((conjugate m).take 1).sum = m.card := by
      obtain ⟨k, hk⟩ : ∃ k, m.sup = k + 1 := ⟨m.sup - 1, by omega⟩
      have h0 : (List.range (k + 1)).take 1 = [0] := by simp
      have hc : (conjugate m).take 1 = [m.countP (fun p => 0 < p)] := by
        simp only [conjugate, hk]
        rw [← List.map_take, h0]
        simp
      rw [hc, List.sum_singleton]
      exact Multiset.countP_eq_card.mpr hpos
    have h2 : ((sortedParts m).take 1).sum = m.sup := by
      have hle : ∀ b ∈ m.erase m.sup, b ≤ m.sup := fun b hb =>
        Multiset.le_sup (Multiset.mem_of_mem_erase hb)
      have hcons : m = m.sup ::ₘ m.erase m.sup := (Multiset.cons_erase hmem).symm
      have hs : sortedParts m = m.sup :: sortedParts (m.erase m.sup) := by
        simp only [sortedParts]
        conv_lhs => rw [hcons]
        exact Multiset.sort_cons (a := m.sup) (s := m.erase m.sup) (r := (· ≥ ·)) hle
      rw [hs]; simp
    rw [h1, h2] at hd
    exact hd

/-! ## Family 1: widest part is the only repeated part -/

private lemma rowLen_eq_a_imp_lt_k {m : Multiset ℕ} {a k : ℕ}
    (ha0 : 0 < a) (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = k) {i : ℕ}
    (h : rowLen m i = a) : i < k := by
  have hlcnt : (sortedParts m).count a = k := by rw [sortedParts_count, hcount]
  have hi : i < (sortedParts m).length := lt_length_of_rowLen_pos (by omega)
  have hgeti : (sortedParts m)[i] = a := by
    rw [← show rowLen m i = (sortedParts m)[i] from List.getD_eq_getElem _ 0 hi]
    exact h
  have htake : (sortedParts m).take (i + 1) = List.replicate (i + 1) a := by
    refine List.ext_getElem ?_ ?_
    · rw [List.length_take, List.length_replicate, Nat.min_eq_left (by omega)]
    · intro t ht _
      have htlen : t < (sortedParts m).length := by
        rw [List.length_take] at ht
        exact Nat.lt_of_lt_of_le ht (Nat.min_le_right _ _)
      have ht' : t < i + 1 := by
        rw [List.length_take] at ht
        exact Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
      have hta : (sortedParts m)[t] = a := by
        have h1 : (sortedParts m)[i] ≤ (sortedParts m)[t] :=
          getElem_le_getElem (by omega) hi
        rw [hgeti] at h1
        exact le_antisymm (getElem_le_a hmax t htlen) h1
      rw [List.getElem_take, List.getElem_replicate]
      exact hta
  have hle : i + 1 ≤ (sortedParts m).count a := by
    have hmono := List.Sublist.count_le a (List.take_sublist (i + 1) (sortedParts m))
    rw [htake, List.count_replicate] at hmono
    simpa using hmono
  omega

private lemma two_le_count_of_lt {m : Multiset ℕ} {i i' : ℕ} (hlt : i < i')
    (heq : rowLen m i = rowLen m i') (hpos : 0 < rowLen m i) :
    2 ≤ m.count (rowLen m i) := by
  set L := rowLen m i
  have hi : i < (sortedParts m).length := lt_length_of_rowLen_pos hpos
  have hi' : i' < (sortedParts m).length := lt_length_of_rowLen_pos (by rw [← heq]; exact hpos)
  have hgeti : (sortedParts m)[i] = L := (List.getD_eq_getElem _ 0 hi).symm
  have hgeti' : (sortedParts m)[i'] = L := by
    rw [heq]; exact (List.getD_eq_getElem _ 0 hi').symm
  have hcnt : (sortedParts m).count L =
      ((sortedParts m).take (i + 1)).count L + ((sortedParts m).drop (i + 1)).count L := by
    have hsplit := List.count_append (a := L)
      (l₁ := (sortedParts m).take (i + 1)) (l₂ := (sortedParts m).drop (i + 1))
    rw [List.take_append_drop] at hsplit
    omega
  have h1 : 1 ≤ ((sortedParts m).take (i + 1)).count L := by
    rw [List.one_le_count_iff]
    have hlen : i < ((sortedParts m).take (i + 1)).length := by
      rw [List.length_take]; omega
    have hge : ((sortedParts m).take (i + 1))[i] = L := by
      rw [List.getElem_take]; exact hgeti
    exact hge ▸ List.getElem_mem hlen
  have h2 : 1 ≤ ((sortedParts m).drop (i + 1)).count L := by
    rw [List.one_le_count_iff]
    have h0 : (sortedParts m)[i'] ∈ (sortedParts m).drop i' := by
      rw [List.drop_eq_getElem_cons hi']
      exact List.mem_cons_self ..
    rw [hgeti'] at h0
    have hdrop : (sortedParts m).drop i' =
        ((sortedParts m).drop (i + 1)).drop (i' - (i + 1)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hdrop] at h0
    exact List.mem_of_mem_drop h0
  rw [← sortedParts_count]
  omega

private lemma two_le_count_of_rowLen_eq {m : Multiset ℕ} {i i' : ℕ} (hii' : i ≠ i')
    (heq : rowLen m i = rowLen m i') (hpos : 0 < rowLen m i) :
    2 ≤ m.count (rowLen m i) := by
  rcases Nat.lt_or_gt_of_ne hii' with h | h
  · exact two_le_count_of_lt h heq hpos
  · rw [heq]; exact two_le_count_of_lt h heq.symm (by rw [← heq]; exact hpos)

private def fillShift (m : Multiset ℕ) (a : ℕ) (shift : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if rowLen m i = a then a - ((j + shift i) % a) else rowLen m i - j

private lemma ne_shifted_of_missing {m : Multiset ℕ} {a L j s : ℕ}
    (hLa : L < a) (hj : j < L) (hs : s < a) (hmiss : s = 0 ∨ a - s ∉ m) (hLmem : L ∈ m) :
    L - j ≠ a - ((j + s) % a) := by
  intro heq
  have hr : (j + s) % a < a := Nat.mod_lt _ (by omega)
  let q := (j + s) / a
  have hq : a * q + (j + s) % a = j + s := by
    simpa [q, Nat.mul_comm] using Nat.div_add_mod (j + s) a
  have hq1 : q ≤ 1 := by
    have hdiv : (j + s) / a < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq1 with hq0 | hq1'
  · have hmod : (j + s) % a = j + s := by rw [hq0] at hq; simpa using hq
    have hL : L = a - s := by omega
    rcases hmiss with hs0 | hnotmem
    · omega
    · exact hnotmem (hL ▸ hLmem)
  · rw [hq1'] at hq
    simp only [Nat.mul_one] at hq
    omega

private lemma isLatin_of_max_only_rep {m : Multiset ℕ}
    (hpos : ∀ p ∈ m, 0 < p) (hw : IsWide m)
    (honly : ∀ p ∈ m, p ≠ m.sup → m.count p = 1) : IsLatin m := by
  classical
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro i
      constructor
      · intro j hj; simp [rowLen, sortedParts] at hj
      · intro x hx; simp [rowLen, sortedParts] at hx
    · intro i _ j _ hji _; simp [rowLen, sortedParts] at hji
  set a := m.sup with ha_def
  set k := m.count a with hk_def
  have hamem : a ∈ m := sup_mem_of_ne_zero hm
  have ha0 : 0 < a := hpos a hamem
  have hmax : ∀ p ∈ m, p ≤ a := fun p hp => Multiset.le_sup hp
  have hcard_le : m.card ≤ a := card_le_sup_of_isWide hpos hw
  have hkpos : 1 ≤ k := by
    rw [hk_def]; exact Multiset.one_le_count_iff_mem.mpr hamem
  set S : Finset ℕ := m.toFinset.filter (· < a) with hS_def
  set F : Finset ℕ := Finset.Ico 1 a \ S with hF_def
  have hS_sub : S ⊆ Finset.Ico 1 a := by
    intro p hp
    simp only [hS_def, Finset.mem_filter, Multiset.mem_toFinset] at hp
    rw [Finset.mem_Ico]
    exact ⟨hpos p hp.1, hp.2⟩
  have htoFinset_eq : m.toFinset = insert a S := by
    ext p
    simp only [hS_def, Finset.mem_insert, Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · intro hp
      rcases eq_or_lt_of_le (hmax p hp) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hp, hlt⟩
    · rintro (rfl | ⟨hp, _⟩)
      · exact hamem
      · exact hp
  have ha_not_S : a ∉ S := by
    simp [hS_def]
  have hcard_eq : m.card = k + S.card := by
    have hsum : ∑ p ∈ m.toFinset, m.count p = m.card := m.toFinset_sum_count_eq
    rw [htoFinset_eq, Finset.sum_insert ha_not_S] at hsum
    have hSsum : ∑ p ∈ S, m.count p = S.card := by
      calc ∑ p ∈ S, m.count p = ∑ _p ∈ S, 1 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            simp only [hS_def, Finset.mem_filter, Multiset.mem_toFinset] at hp
            exact honly p hp.1 (ne_of_lt hp.2)
        _ = S.card := by simp
    rw [hSsum] at hsum
    exact hsum.symm
  have hF_card : k - 1 ≤ F.card := by
    rw [hF_def, Finset.card_sdiff_of_subset hS_sub, Nat.card_Ico]
    omega
  set fl : List ℕ := F.toList with hfl_def
  have hfl_nodup : fl.Nodup := Finset.nodup_toList F
  have hfl_len : k - 1 ≤ fl.length := by rw [hfl_def, Finset.length_toList]; exact hF_card
  have hfl_prop : ∀ t : ℕ, t < k - 1 → 1 ≤ fl.getD t 0 ∧ fl.getD t 0 < a ∧ fl.getD t 0 ∉ m := by
    intro t ht
    have htl : t < fl.length := lt_of_lt_of_le ht hfl_len
    rw [List.getD_eq_getElem _ 0 htl]
    have hmem : fl[t] ∈ F := (Finset.mem_toList).mp (List.getElem_mem htl)
    simp only [hF_def, hS_def, Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_filter,
      Multiset.mem_toFinset, not_and] at hmem
    exact ⟨hmem.1.1, hmem.1.2, fun hm' => hmem.2 hm' hmem.1.2⟩
  let shift : ℕ → ℕ := fun i => if i = 0 then 0 else a - fl.getD (i - 1) 0
  have hshift_lt : ∀ i : ℕ, i < k → shift i < a := by
    intro i hi
    by_cases h0 : i = 0
    · simp [shift, h0, ha0]
    · simp only [shift, if_neg h0]
      have hp := hfl_prop (i - 1) (by omega)
      omega
  have hshift_miss : ∀ i : ℕ, i < k → shift i = 0 ∨ a - shift i ∉ m := by
    intro i hi
    by_cases h0 : i = 0
    · exact Or.inl (by simp [shift, h0])
    · right
      simp only [shift, if_neg h0]
      have hp := hfl_prop (i - 1) (by omega)
      have hsub : a - (a - fl.getD (i - 1) 0) = fl.getD (i - 1) 0 := by omega
      rw [hsub]
      exact hp.2.2
  have hshift_inj : ∀ i i' : ℕ, i < k → i' < k → shift i = shift i' → i = i' := by
    intro i i' hi hi' heq
    by_cases h0 : i = 0
    · by_cases h0' : i' = 0
      · omega
      · simp only [shift, if_pos h0, if_neg h0'] at heq
        have hp' := hfl_prop (i' - 1) (by omega)
        omega
    · by_cases h0' : i' = 0
      · simp only [shift, if_neg h0, if_pos h0'] at heq
        have hp := hfl_prop (i - 1) (by omega)
        omega
      · simp only [shift, if_neg h0, if_neg h0'] at heq
        have hp := hfl_prop (i - 1) (by omega)
        have hp' := hfl_prop (i' - 1) (by omega)
        have hg : fl.getD (i - 1) 0 = fl.getD (i' - 1) 0 := by omega
        have hl1 : i - 1 < fl.length := by omega
        have hl2 : i' - 1 < fl.length := by omega
        rw [List.getD_eq_getElem _ 0 hl1, List.getD_eq_getElem _ 0 hl2] at hg
        have hinj := List.nodup_iff_injective_getElem.mp hfl_nodup
          (a₁ := ⟨i - 1, hl1⟩) (a₂ := ⟨i' - 1, hl2⟩) hg
        have : i - 1 = i' - 1 := congrArg Fin.val hinj
        omega
  refine ⟨fillShift m a shift, ?_, ?_⟩
  · intro i
    constructor
    · intro j hj
      rw [Finset.mem_Icc]
      by_cases h : rowLen m i = a
      · simp only [fillShift, if_pos h]
        have hr : (j + shift i) % a < a := Nat.mod_lt _ ha0
        omega
      · simp only [fillShift, if_neg h]
        omega
    · intro j hj j' hj' heq
      rw [Set.mem_Iio] at hj hj'
      by_cases h : rowLen m i = a
      · simp only [fillShift, if_pos h] at heq
        have hr : (j + shift i) % a < a := Nat.mod_lt _ ha0
        have hr' : (j' + shift i) % a < a := Nat.mod_lt _ ha0
        have hmod : (j + shift i) % a = (j' + shift i) % a := by omega
        have hme : j ≡ j' [MOD a] := Nat.ModEq.add_right_cancel' (shift i) hmod
        have hme' : j % a = j' % a := hme
        rw [Nat.mod_eq_of_lt (by omega : j < a), Nat.mod_eq_of_lt (by omega : j' < a)] at hme'
        exact hme'
      · simp only [fillShift, if_neg h] at heq
        omega
  · intro i i' j hii' hji hji'
    by_cases h : rowLen m i = a
    · by_cases h' : rowLen m i' = a
      · simp only [fillShift, if_pos h, if_pos h']
        intro heq
        have hik : i < k := rowLen_eq_a_imp_lt_k ha0 hmax rfl h
        have hi'k : i' < k := rowLen_eq_a_imp_lt_k ha0 hmax rfl h'
        have hr : (j + shift i) % a < a := Nat.mod_lt _ ha0
        have hr' : (j + shift i') % a < a := Nat.mod_lt _ ha0
        have hmod : (j + shift i) % a = (j + shift i') % a := by omega
        have hme : shift i ≡ shift i' [MOD a] := Nat.ModEq.add_left_cancel' j hmod
        have hme' : shift i % a = shift i' % a := hme
        rw [Nat.mod_eq_of_lt (hshift_lt i hik), Nat.mod_eq_of_lt (hshift_lt i' hi'k)] at hme'
        exact hii' (hshift_inj i i' hik hi'k hme')
      · simp only [fillShift, if_pos h, if_neg h']
        have hik : i < k := rowLen_eq_a_imp_lt_k ha0 hmax rfl h
        have hmem' : rowLen m i' ∈ m := rowLen_mem_of_pos (by omega)
        have hlt' : rowLen m i' < a := lt_of_le_of_ne (hmax _ hmem') h'
        exact Ne.symm (ne_shifted_of_missing hlt' hji' (hshift_lt i hik)
          (hshift_miss i hik) hmem')
    · by_cases h' : rowLen m i' = a
      · simp only [fillShift, if_neg h, if_pos h']
        have hi'k : i' < k := rowLen_eq_a_imp_lt_k ha0 hmax rfl h'
        have hmem : rowLen m i ∈ m := rowLen_mem_of_pos (by omega)
        have hlt : rowLen m i < a := lt_of_le_of_ne (hmax _ hmem) h
        exact ne_shifted_of_missing hlt hji (hshift_lt i' hi'k)
          (hshift_miss i' hi'k) hmem
      · simp only [fillShift, if_neg h, if_neg h']
        intro heq
        have heqL : rowLen m i = rowLen m i' := by omega
        have hposL : 0 < rowLen m i := by omega
        have h2 := two_le_count_of_rowLen_eq hii' heqL hposL
        have h1 := honly _ (rowLen_mem_of_pos hposL) h
        omega

/-! ## Family 2: all parts divisible by `g` and all multiplicities at most `g` -/

private def copyIdx (m : Multiset ℕ) (i : ℕ) : ℕ :=
  ((sortedParts m).take i).count (rowLen m i)

private lemma copyIdx_lt_count {m : Multiset ℕ} {i : ℕ} (hpos : 0 < rowLen m i) :
    copyIdx m i < m.count (rowLen m i) := by
  set L := rowLen m i
  have hi : i < (sortedParts m).length := lt_length_of_rowLen_pos hpos
  have hgeti : (sortedParts m)[i] = L := (List.getD_eq_getElem _ 0 hi).symm
  have hsplit := List.count_append (a := L)
    (l₁ := (sortedParts m).take i) (l₂ := (sortedParts m).drop i)
  rw [List.take_append_drop] at hsplit
  have hdrop : 1 ≤ ((sortedParts m).drop i).count L := by
    rw [List.one_le_count_iff, List.drop_eq_getElem_cons hi, hgeti]
    exact List.mem_cons_self ..
  rw [← sortedParts_count]
  unfold copyIdx
  change ((sortedParts m).take i).count L < (sortedParts m).count L
  omega

private lemma copyIdx_lt_of_lt {m : Multiset ℕ} {i i' : ℕ} (hlt : i < i')
    (heq : rowLen m i = rowLen m i') (hpos : 0 < rowLen m i) :
    copyIdx m i < copyIdx m i' := by
  set L := rowLen m i
  have hi : i < (sortedParts m).length := lt_length_of_rowLen_pos hpos
  have hgeti : (sortedParts m)[i] = L := (List.getD_eq_getElem _ 0 hi).symm
  have htake : (sortedParts m).take i' =
      (sortedParts m).take i ++ ((sortedParts m).drop i).take (i' - i) := by
    have hsplit : (sortedParts m).take (i + (i' - i)) =
        (sortedParts m).take i ++ ((sortedParts m).drop i).take (i' - i) :=
      List.take_add
    have : i + (i' - i) = i' := by omega
    rwa [this] at hsplit
  have hmid : 1 ≤ (((sortedParts m).drop i).take (i' - i)).count L := by
    rw [List.one_le_count_iff]
    have hd : (sortedParts m).drop i = (sortedParts m)[i] :: (sortedParts m).drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    obtain ⟨t, ht⟩ : ∃ t, i' - i = t + 1 := ⟨i' - i - 1, by omega⟩
    rw [hd, ht, hgeti, List.take_succ_cons]
    exact List.mem_cons_self ..
  have hcnt : ((sortedParts m).take i').count L =
      ((sortedParts m).take i).count L + (((sortedParts m).drop i).take (i' - i)).count L := by
    rw [htake, List.count_append]
  unfold copyIdx
  rw [← heq]
  change ((sortedParts m).take i).count L < ((sortedParts m).take i').count L
  omega

private def fillBlock (m : Multiset ℕ) (g i j : ℕ) : ℕ :=
  (rowLen m i / g - 1 - j / g) * g + ((j % g + copyIdx m i) % g) + 1

private lemma div_mod_eq_of_block_eq {g b1 b2 c1 c2 : ℕ} (hc1 : c1 < g) (hc2 : c2 < g)
    (heq : b1 * g + c1 = b2 * g + c2) : b1 = b2 ∧ c1 = c2 := by
  have hg : 0 < g := by omega
  have h1 : (b1 * g + c1) / g = b1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hc1, Nat.zero_add]
  have h2 : (b2 * g + c2) / g = b2 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hc2, Nat.zero_add]
  have hb : b1 = b2 := by rw [← h1, ← h2, heq]
  exact ⟨hb, by rw [hb] at heq; omega⟩

private lemma isLatin_of_div_and_count_le {m : Multiset ℕ} {g : ℕ}
    (hg : 1 ≤ g) (hdiv : ∀ p ∈ m, g ∣ p) (hcnt : ∀ p ∈ m, m.count p ≤ g) : IsLatin m := by
  have hg0 : 0 < g := hg
  refine ⟨fillBlock m g, ?_, ?_⟩
  · intro i
    constructor
    · intro j hj
      set L := rowLen m i
      have hLmem : L ∈ m := rowLen_mem_of_pos (by omega)
      have hLq : L = L / g * g := (Nat.div_mul_cancel (hdiv L hLmem)).symm
      have hjq : j / g < L / g := by
        rw [Nat.div_lt_iff_lt_mul hg0]
        omega
      have hc : (j % g + copyIdx m i) % g < g := Nat.mod_lt _ hg0
      rw [Finset.mem_Icc]
      unfold fillBlock
      change 1 ≤ (L / g - 1 - j / g) * g + ((j % g + copyIdx m i) % g) + 1 ∧
             (L / g - 1 - j / g) * g + ((j % g + copyIdx m i) % g) + 1 ≤ L
      constructor
      · omega
      · have hmul : (L / g - 1 - j / g) * g ≤ (L / g - 1) * g :=
          Nat.mul_le_mul_right g (Nat.sub_le _ _)
        have hqpos : 0 < L / g := lt_of_le_of_lt (Nat.zero_le _) hjq
        have hadd : (L / g - 1) * g + g = L := by
          have : (L / g - 1) + 1 = L / g := Nat.sub_add_cancel hqpos
          calc (L / g - 1) * g + g = ((L / g - 1) + 1) * g := by ring
            _ = L / g * g := by rw [this]
            _ = L := hLq.symm
        omega
    · intro j hj j' hj' heq
      rw [Set.mem_Iio] at hj hj'
      set L := rowLen m i
      have hLmem : L ∈ m := rowLen_mem_of_pos (by omega)
      have hLq : L = L / g * g := (Nat.div_mul_cancel (hdiv L hLmem)).symm
      have hjq : j / g < L / g := (Nat.div_lt_iff_lt_mul hg0).mpr (by omega)
      have hjq' : j' / g < L / g := (Nat.div_lt_iff_lt_mul hg0).mpr (by omega)
      unfold fillBlock at heq
      have hbe : (L / g - 1 - j / g) * g + (j % g + copyIdx m i) % g =
          (L / g - 1 - j' / g) * g + (j' % g + copyIdx m i) % g :=
        Nat.succ.inj (by simpa [L] using heq)
      obtain ⟨hb, hc⟩ := div_mod_eq_of_block_eq (Nat.mod_lt _ hg0) (Nat.mod_lt _ hg0) hbe
      have hdiv_eq : j / g = j' / g := by omega
      have hme : j % g ≡ j' % g [MOD g] := Nat.ModEq.add_right_cancel' (copyIdx m i) hc
      have hmod_eq : j % g = j' % g := by
        have hme' : (j % g) % g = (j' % g) % g := hme
        rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hg0), Nat.mod_eq_of_lt (Nat.mod_lt _ hg0)] at hme'
        exact hme'
      rw [← Nat.div_add_mod j g, ← Nat.div_add_mod j' g, hdiv_eq, hmod_eq]
  · intro i i' j hii' hji hji' heq
    set L := rowLen m i
    set L' := rowLen m i'
    have hLmem : L ∈ m := rowLen_mem_of_pos (by omega)
    have hLmem' : L' ∈ m := rowLen_mem_of_pos (by omega)
    have hLq : L = L / g * g := (Nat.div_mul_cancel (hdiv L hLmem)).symm
    have hLq' : L' = L' / g * g := (Nat.div_mul_cancel (hdiv L' hLmem')).symm
    have hjq : j / g < L / g := (Nat.div_lt_iff_lt_mul hg0).mpr (by omega)
    have hjq' : j / g < L' / g := (Nat.div_lt_iff_lt_mul hg0).mpr (by omega)
    unfold fillBlock at heq
    have hbe : (L / g - 1 - j / g) * g + (j % g + copyIdx m i) % g =
        (L' / g - 1 - j / g) * g + (j % g + copyIdx m i') % g :=
      Nat.succ.inj (by simpa [L, L'] using heq)
    obtain ⟨hb, hc⟩ := div_mod_eq_of_block_eq (Nat.mod_lt _ hg0) (Nat.mod_lt _ hg0) hbe
    have hqeq : L / g = L' / g := by omega
    have hLeq : L = L' := by rw [hLq, hLq', hqeq]
    have hr1 : copyIdx m i < g := lt_of_lt_of_le (copyIdx_lt_count (by omega)) (hcnt L hLmem)
    have hr2 : copyIdx m i' < g := lt_of_lt_of_le (copyIdx_lt_count (by omega)) (hcnt L' hLmem')
    have hme : copyIdx m i ≡ copyIdx m i' [MOD g] := Nat.ModEq.add_left_cancel' (j % g) hc
    have hreq : copyIdx m i = copyIdx m i' := by
      have hme' : copyIdx m i % g = copyIdx m i' % g := hme
      rw [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hme'
      exact hme'
    rcases Nat.lt_or_gt_of_ne hii' with hlt | hgt
    · have := copyIdx_lt_of_lt hlt hLeq (by omega); omega
    · have := copyIdx_lt_of_lt hgt hLeq.symm (by omega); omega

/-! ## Residual hypotheses -/

/-- Two-value wide partitions `a^i b^l` (`b < a`, `2 ≤ l`, `3 ≤ max i l`) not covered by the
divisible-block family. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (∃ a, 3 ≤ lam.parts.count a) →
    (∃ b, b < lam.parts.sup ∧ 2 ≤ lam.parts.count b) →
    ¬ (∃ g, 1 ≤ g ∧ ∀ p ∈ lam.parts, g ∣ p ∧ lam.parts.count p ≤ g) →
    lam.parts.toFinset.card = 2 →
    IsWide lam.parts → IsLatin lam.parts

/-- Wide partitions with at least three distinct part sizes, some part occurring at least three
times, some repeated part strictly below the maximum, and not covered by the divisible-block
family. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (∃ a, 3 ≤ lam.parts.count a) →
    (∃ b, b < lam.parts.sup ∧ 2 ≤ lam.parts.count b) →
    ¬ (∃ g, 1 ≤ g ∧ ∀ p ∈ lam.parts, g ∣ p ∧ lam.parts.count p ≤ g) →
    3 ≤ lam.parts.toFinset.card →
    IsWide lam.parts → IsLatin lam.parts

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2_H1_R3.H1 := by
  intro h1 h2 n lam hthree _hnotF hw
  have hpos : ∀ p ∈ lam.parts, 0 < p := fun p hp => lam.parts_pos hp
  by_cases hsub : ∃ b, b < lam.parts.sup ∧ 2 ≤ lam.parts.count b
  · by_cases hdiv : ∃ g, 1 ≤ g ∧ ∀ p ∈ lam.parts, g ∣ p ∧ lam.parts.count p ≤ g
    · obtain ⟨g, hg, hdg⟩ := hdiv
      exact isLatin_of_div_and_count_le hg (fun p hp => (hdg p hp).1) (fun p hp => (hdg p hp).2)
    · obtain ⟨b, hblt, hbcnt⟩ := hsub
      have hbmem : b ∈ lam.parts := Multiset.one_le_count_iff_mem.mp (by omega)
      have hne0 : lam.parts ≠ 0 := fun h0 => by rw [h0] at hbmem; simp at hbmem
      have hsupmem : lam.parts.sup ∈ lam.parts := sup_mem_of_ne_zero hne0
      have htwo : 2 ≤ lam.parts.toFinset.card := by
        have hsubf : ({b, lam.parts.sup} : Finset ℕ) ⊆ lam.parts.toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Multiset.mem_toFinset]
          rcases hx with rfl | rfl
          · exact hbmem
          · exact hsupmem
        have hcard2 : ({b, lam.parts.sup} : Finset ℕ).card = 2 :=
          Finset.card_pair (ne_of_lt hblt)
        calc 2 = ({b, lam.parts.sup} : Finset ℕ).card := hcard2.symm
          _ ≤ lam.parts.toFinset.card := Finset.card_le_card hsubf
      by_cases hc2 : lam.parts.toFinset.card = 2
      · exact h1 n lam hthree ⟨b, hblt, hbcnt⟩ hdiv hc2 hw
      · exact h2 n lam hthree ⟨b, hblt, hbcnt⟩ hdiv (by omega) hw
  · refine isLatin_of_max_only_rep hpos hw ?_
    intro p hp hne
    have hlt : p < lam.parts.sup := lt_of_le_of_ne (Multiset.le_sup hp) hne
    have hge1 : 1 ≤ lam.parts.count p := Multiset.one_le_count_iff_mem.mpr hp
    by_contra hne1
    exact hsub ⟨p, hlt, by omega⟩

end OMA.R_opg_wide_partition_conjecture_R2_H1_R3_H1_R1
