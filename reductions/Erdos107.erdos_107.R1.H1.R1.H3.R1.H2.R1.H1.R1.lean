import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H2_R1

-- Reduction Erdos107.erdos_107.R1.H1.R1.H3.R1.H2.R1.H1.R1 of step Erdos107.erdos_107.R1.H1.R1.H3.R1.H2.R1.H1
-- Credit: @chelindos-eng

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H2_R1_H1_R1

private lemma det_eq_slope_diff {N : ℕ} (X Y : Fin N → ℝ) (a b c : Fin N)
    (hXab : X a < X b) (hXbc : X b < X c) :
    ((X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)) =
      (X b - X a) * (X c - X b) *
        ((Y c - Y b) / (X c - X b) - (Y b - Y a) / (X b - X a)) := by
  have h1 : X b - X a ≠ 0 := sub_ne_zero.mpr hXab.ne'
  have h2 : X c - X b ≠ 0 := sub_ne_zero.mpr hXbc.ne'
  field_simp [h1, h2]
  ring

private lemma slope_lt_iff_true {N : ℕ} [NeZero N]
    {g : Fin N → Fin N → Fin N → Bool} {X Y : Fin N → ℝ}
    (hX : ∀ i j, 0 < i → i < j → X i < X j)
    (hg : ∀ a b c, 0 < a → a < b → b < c →
      let delta := (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)
      delta ≠ 0 ∧ g a b c = decide (0 < delta))
    {a b c : Fin N} (ha : 0 < a) (ab : a < b) (bc : b < c) :
    g a b c = true ↔ (Y b - Y a) / (X b - X a) < (Y c - Y b) / (X c - X b) := by
  have h1 : 0 < X b - X a := sub_pos.mpr (hX a b ha ab)
  have h2 : 0 < X c - X b := sub_pos.mpr (hX b c (ha.trans ab) bc)
  have hdet := (hg a b c ha ab bc).2
  rw [hdet, decide_eq_true_eq, det_eq_slope_diff X Y a b c (hX a b ha ab) (hX b c (ha.trans ab) bc)]
  rw [mul_pos_iff_of_pos_left (mul_pos h1 h2), sub_pos]

private lemma slope_gt_iff_false {N : ℕ} [NeZero N]
    {g : Fin N → Fin N → Fin N → Bool} {X Y : Fin N → ℝ}
    (hX : ∀ i j, 0 < i → i < j → X i < X j)
    (hg : ∀ a b c, 0 < a → a < b → b < c →
      let delta := (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)
      delta ≠ 0 ∧ g a b c = decide (0 < delta))
    {a b c : Fin N} (ha : 0 < a) (ab : a < b) (bc : b < c) :
    g a b c = false ↔ (Y c - Y b) / (X c - X b) < (Y b - Y a) / (X b - X a) := by
  have h1 : 0 < X b - X a := sub_pos.mpr (hX a b ha ab)
  have h2 : 0 < X c - X b := sub_pos.mpr (hX b c (ha.trans ab) bc)
  obtain ⟨hne, hdet⟩ := hg a b c ha ab bc
  rw [hdet, decide_eq_false_iff_not, not_lt]
  constructor
  · intro hle
    have hlt : (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a) < 0 :=
      lt_of_le_of_ne hle hne
    rw [det_eq_slope_diff X Y a b c (hX a b ha ab) (hX b c (ha.trans ab) bc)] at hlt
    nlinarith [mul_pos h1 h2]
  · intro hgt
    have : (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a) < 0 := by
      rw [det_eq_slope_diff X Y a b c (hX a b ha ab) (hX b c (ha.trans ab) bc)]
      nlinarith [mul_pos h1 h2]
    exact this.le

private lemma slope_between {N : ℕ} (X Y : Fin N → ℝ) (a b c : Fin N)
    (hXab : X a < X b) (hXbc : X b < X c) :
    min ((Y b - Y a) / (X b - X a)) ((Y c - Y b) / (X c - X b)) ≤
      (Y c - Y a) / (X c - X a) ∧
    (Y c - Y a) / (X c - X a) ≤
      max ((Y b - Y a) / (X b - X a)) ((Y c - Y b) / (X c - X b)) := by
  have h1 : 0 < X b - X a := sub_pos.mpr hXab
  have h2 : 0 < X c - X b := sub_pos.mpr hXbc
  have h3 : 0 < X c - X a := by linarith
  have hcomb : (Y c - Y a) / (X c - X a) =
      ((X b - X a) * ((Y b - Y a) / (X b - X a)) +
       (X c - X b) * ((Y c - Y b) / (X c - X b))) / (X c - X a) := by
    field_simp [h1.ne', h2.ne', h3.ne']
    ring
  rw [hcomb]
  constructor
  · rw [le_div_iff₀ h3]
    have hm1 := min_le_left ((Y b - Y a) / (X b - X a)) ((Y c - Y b) / (X c - X b))
    have hm2 := min_le_right ((Y b - Y a) / (X b - X a)) ((Y c - Y b) / (X c - X b))
    nlinarith
  · rw [div_le_iff₀ h3]
    have hM1 := le_max_left ((Y b - Y a) / (X b - X a)) ((Y c - Y b) / (X c - X b))
    have hM2 := le_max_right ((Y b - Y a) / (X b - X a)) ((Y c - Y b) / (X c - X b))
    nlinarith

private lemma cup_pair_slope_lt {N : ℕ} [NeZero N]
    {g : Fin N → Fin N → Fin N → Bool} {X Y : Fin N → ℝ}
    (hX : ∀ i j, 0 < i → i < j → X i < X j)
    (hg : ∀ a b c, 0 < a → a < b → b < c →
      let delta := (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)
      delta ≠ 0 ∧ g a b c = decide (0 < delta))
    {U : Finset (Fin N)} (hU0 : 0 ∉ U)
    (hcup : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true)
    {a b c d : Fin N} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (ab : a < b) (bc : b ≤ c) (cd : c < d) :
    (Y b - Y a) / (X b - X a) < (Y d - Y c) / (X d - X c) := by
  have oa : 0 < a := Fin.pos_iff_ne_zero.mpr fun h => hU0 (h ▸ ha)
  rcases bc.eq_or_lt with rfl | hbc
  · exact (slope_lt_iff_true hX hg oa ab cd).mp (hcup a ha b hb d hd ab cd)
  · have h1 := (slope_lt_iff_true hX hg oa ab hbc).mp (hcup a ha b hb c hc ab hbc)
    have h2 := (slope_lt_iff_true hX hg (oa.trans ab) hbc cd).mp (hcup b hb c hc d hd hbc cd)
    exact h1.trans h2

private lemma cap_pair_slope_gt {N : ℕ} [NeZero N]
    {g : Fin N → Fin N → Fin N → Bool} {X Y : Fin N → ℝ}
    (hX : ∀ i j, 0 < i → i < j → X i < X j)
    (hg : ∀ a b c, 0 < a → a < b → b < c →
      let delta := (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)
      delta ≠ 0 ∧ g a b c = decide (0 < delta))
    {C : Finset (Fin N)} (hC0 : 0 ∉ C)
    (hcap : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → g a b c = false)
    {a b c d : Fin N} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (ab : a < b) (bc : b ≤ c) (cd : c < d) :
    (Y d - Y c) / (X d - X c) < (Y b - Y a) / (X b - X a) := by
  have oa : 0 < a := Fin.pos_iff_ne_zero.mpr fun h => hC0 (h ▸ ha)
  rcases bc.eq_or_lt with rfl | hbc
  · exact (slope_gt_iff_false hX hg oa ab cd).mp (hcap a ha b hb d hd ab cd)
  · have h1 := (slope_gt_iff_false hX hg oa ab hbc).mp (hcap a ha b hb c hc ab hbc)
    have h2 := (slope_gt_iff_false hX hg (oa.trans ab) hbc cd).mp (hcap b hb c hc d hd hbc cd)
    exact h2.trans h1

private lemma cup_insert_max {N : ℕ} [NeZero N]
    {g : Fin N → Fin N → Fin N → Bool} {X Y : Fin N → ℝ}
    (hX : ∀ i j, 0 < i → i < j → X i < X j)
    (hg : ∀ a b c, 0 < a → a < b → b < c →
      let delta := (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)
      delta ≠ 0 ∧ g a b c = decide (0 < delta))
    {U : Finset (Fin N)} (hU0 : 0 ∉ U)
    (hcup : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true)
    {u p q : Fin N} (hu : u ∈ U) (hp : p ∈ U) (hup : u < p)
    (hmax : ∀ x ∈ U, x ≤ p) (hprev : ∀ x ∈ U, x < p → x ≤ u)
    (hpq : p < q) (hgupq : g u p q = true) :
    ∀ a ∈ insert q U, ∀ b ∈ insert q U, ∀ c ∈ insert q U,
      a < b → b < c → g a b c = true := by
  have op : 0 < p := Fin.pos_iff_ne_zero.mpr fun h => hU0 (h ▸ hp)
  have ou : 0 < u := Fin.pos_iff_ne_zero.mpr fun h => hU0 (h ▸ hu)
  have hslope_upq : (Y p - Y u) / (X p - X u) < (Y q - Y p) / (X q - X p) :=
    (slope_lt_iff_true hX hg ou hup hpq).mp hgupq
  -- For any a < b in U, slope(a, b) ≤ slope(u, p).
  have hle_up : ∀ a ∈ U, ∀ b ∈ U, a < b →
      (Y b - Y a) / (X b - X a) ≤ (Y p - Y u) / (X p - X u) := by
    intro a ha b hb ab
    have hbp : b ≤ p := hmax b hb
    rcases hbp.eq_or_lt with rfl | hb_lt
    · have hau : a ≤ u := hprev a ha ab
      rcases hau.eq_or_lt with rfl | ha_lt
      · exact le_rfl
      · -- slope(a, u) < slope(u, b) implies slope(a, b) < slope(u, b)
        have h1 := (slope_lt_iff_true hX hg (Fin.pos_iff_ne_zero.mpr fun h => hU0 (h ▸ ha)) ha_lt hup).mp
          (hcup a ha u hu b hb ha_lt hup)
        have hbet := (slope_between X Y a u b (hX a u (Fin.pos_iff_ne_zero.mpr fun h => hU0 (h ▸ ha)) ha_lt) (hX u b ou hup)).2
        rw [max_eq_right h1.le] at hbet
        exact hbet
    · have hau : a ≤ u := by
        have := hprev b hb hb_lt
        exact ab.le.trans this
      rcases hau.eq_or_lt with rfl | ha_lt
      · have hbu : b ≤ a := hprev b hb hb_lt
        exact absurd hbu (not_le_of_gt ab)
      · have hbu : b ≤ u := hprev b hb hb_lt
        exact (cup_pair_slope_lt hX hg hU0 hcup ha hb hu hp ab hbu hup).le
  intro a ha b hb c hc ab bc
  have hc_cases := Finset.mem_insert.mp hc
  have haU : a ∈ U := (Finset.mem_insert.mp ha).resolve_left fun h =>
    not_lt_of_ge (by subst h; rcases hc_cases with rfl | hcU; exact le_rfl; exact (hmax c hcU).trans hpq.le) (ab.trans bc)
  have hbU : b ∈ U := (Finset.mem_insert.mp hb).resolve_left fun h =>
    not_lt_of_ge (by subst h; rcases hc_cases with rfl | hcU; exact le_rfl; exact (hmax c hcU).trans hpq.le) bc
  rcases hc_cases with rfl | hcU
  · have oa : 0 < a := Fin.pos_iff_ne_zero.mpr fun h => hU0 (h ▸ haU)
    have hbp : b ≤ p := hmax b hbU
    apply (slope_lt_iff_true hX hg oa ab bc).mpr
    rcases hbp.eq_or_lt with rfl | hb_lt
    · exact (hle_up a haU b hbU ab).trans_lt hslope_upq
    · have hbet := (slope_between X Y b p c (hX b p (Fin.pos_iff_ne_zero.mpr fun h => hU0 (h ▸ hbU)) hb_lt) (hX p c op hpq)).1
      have hbp_le_up : (Y p - Y b) / (X p - X b) ≤ (Y p - Y u) / (X p - X u) :=
        hle_up b hbU p hp hb_lt
      have hbp_lt_pq : (Y p - Y b) / (X p - X b) < (Y c - Y p) / (X c - X p) :=
        hbp_le_up.trans_lt hslope_upq
      rw [min_eq_left hbp_lt_pq.le] at hbet
      have h1_lt : (Y b - Y a) / (X b - X a) < (Y p - Y b) / (X p - X b) :=
        cup_pair_slope_lt hX hg hU0 hcup haU hbU hbU hp ab le_rfl hb_lt
      exact h1_lt.trans_le hbet
  · exact hcup a haU b hbU c hcU ab bc

private lemma cap_insert_min {N : ℕ} [NeZero N]
    {g : Fin N → Fin N → Fin N → Bool} {X Y : Fin N → ℝ}
    (hX : ∀ i j, 0 < i → i < j → X i < X j)
    (hg : ∀ a b c, 0 < a → a < b → b < c →
      let delta := (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)
      delta ≠ 0 ∧ g a b c = decide (0 < delta))
    {C : Finset (Fin N)} (hC0 : 0 ∉ C)
    (hcap : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → g a b c = false)
    {u p q : Fin N} (hu0 : 0 < u) (hp : p ∈ C) (hq : q ∈ C) (hup : u < p) (hpq : p < q)
    (hmin : ∀ x ∈ C, p ≤ x) (hnext : ∀ x ∈ C, p < x → q ≤ x)
    (hgupq : g u p q = false) :
    ∀ a ∈ insert u C, ∀ b ∈ insert u C, ∀ c ∈ insert u C,
      a < b → b < c → g a b c = false := by
  have op : 0 < p := Fin.pos_iff_ne_zero.mpr fun h => hC0 (h ▸ hp)
  have oq : 0 < q := Fin.pos_iff_ne_zero.mpr fun h => hC0 (h ▸ hq)
  have hslope_upq : (Y q - Y p) / (X q - X p) < (Y p - Y u) / (X p - X u) :=
    (slope_gt_iff_false hX hg hu0 hup hpq).mp hgupq
  have hle_pq : ∀ b ∈ C, ∀ c ∈ C, b < c →
      (Y c - Y b) / (X c - X b) ≤ (Y q - Y p) / (X q - X p) := by
    intro b hb c hc bc
    have hpb : p ≤ b := hmin b hb
    rcases hpb.eq_or_lt with rfl | hpb_lt
    · have hqc : q ≤ c := hnext c hc bc
      rcases hqc.eq_or_lt with rfl | hqc_lt
      · exact le_rfl
      · have h1 := (slope_gt_iff_false hX hg op hpq hqc_lt).mp
          (hcap p hp q hq c hc hpq hqc_lt)
        have hbet := (slope_between X Y p q c (hX p q op hpq) (hX q c oq hqc_lt)).2
        rw [max_eq_left h1.le] at hbet
        exact hbet
    · have hqb : q ≤ b := hnext b hb hpb_lt
      exact (cap_pair_slope_gt hX hg hC0 hcap hp hq hb hc hpq hqb bc).le
  intro a ha b hb c hc ab bc
  have ha_cases := Finset.mem_insert.mp ha
  have hcC : c ∈ C := (Finset.mem_insert.mp hc).resolve_left fun h =>
    not_lt_of_ge (by subst h; rcases ha_cases with rfl | haC; exact le_rfl; exact hup.le.trans (hmin a haC)) (ab.trans bc)
  have hbC : b ∈ C := (Finset.mem_insert.mp hb).resolve_left fun h =>
    not_lt_of_ge (by subst h; rcases ha_cases with rfl | haC; exact le_rfl; exact hup.le.trans (hmin a haC)) ab
  rcases ha_cases with rfl | haC
  · apply (slope_gt_iff_false hX hg hu0 ab bc).mpr
    have hpb : p ≤ b := hmin b hbC
    rcases hpb.eq_or_lt with rfl | hpb_lt
    · exact (hle_pq p hp c hcC bc).trans_lt hslope_upq
    · have hbc_le : (Y c - Y b) / (X c - X b) < (Y b - Y p) / (X b - X p) :=
        cap_pair_slope_gt hX hg hC0 hcap hp hbC hbC hcC hpb_lt le_rfl bc
      have hpb_le : (Y b - Y p) / (X b - X p) ≤ (Y q - Y p) / (X q - X p) :=
        hle_pq p hp b hbC hpb_lt
      have hpb_lt_up : (Y b - Y p) / (X b - X p) < (Y p - Y a) / (X p - X a) :=
        hpb_le.trans_lt hslope_upq
      have hbet := (slope_between X Y a p b (hX a p hu0 hup) (hX p b op hpb_lt)).1
      rw [min_eq_right hpb_lt_up.le] at hbet
      exact hbc_le.trans_le hbet
  · exact hcap a haC b hbC c hcC ab bc

private lemma cup_is_polygon {N : ℕ} (g : Fin N → Fin N → Fin N → Bool)
    {S : Finset (Fin N)}
    (hcup : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d := by
  intro a ha b hb c hc d hd ab bc cd
  exact ⟨(hcup a ha b hb c hc ab bc).trans (hcup a ha b hb d hd ab (bc.trans cd)).symm,
    (hcup a ha c hc d hd (ab.trans bc) cd).trans (hcup b hb c hc d hd bc cd).symm⟩

private lemma cap_is_polygon {N : ℕ} (g : Fin N → Fin N → Fin N → Bool)
    {S : Finset (Fin N)}
    (hcap : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = false) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d := by
  intro a ha b hb c hc d hd ab bc cd
  exact ⟨(hcap a ha b hb c hc ab bc).trans (hcap a ha b hb d hd ab (bc.trans cd)).symm,
    (hcap a ha c hc d hd (ab.trans bc) cd).trans (hcap b hb c hc d hd bc cd).symm⟩

private lemma cup_cap_step {N : ℕ} [NeZero N]
    {g : Fin N → Fin N → Fin N → Bool} {X Y : Fin N → ℝ}
    (hX : ∀ i j, 0 < i → i < j → X i < X j)
    (hg : ∀ a b c, 0 < a → a < b → b < c →
      let delta := (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)
      delta ≠ 0 ∧ g a b c = decide (0 < delta))
    (S : Finset (Fin N)) (hS0 : 0 ∉ S) (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hnoCup : ¬ ∃ U ⊆ S, U.card = k + 1 ∧
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true)
    (hnoCap : ¬ ∃ C ⊆ S, C.card = l + 1 ∧
      ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → g a b c = false) :
    ∃ E ⊆ S,
      (∀ p ∈ E, ∃ U ⊆ S, U.card = k ∧ p ∈ U ∧ (∀ x ∈ U, x ≤ p) ∧
        ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true) ∧
      (¬ ∃ C ⊆ E, C.card = l ∧
        ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → g a b c = false) ∧
      (¬ ∃ U ⊆ S \ E, U.card = k ∧
        ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true) := by
  classical
  let E : Finset (Fin N) := S.filter fun p =>
    ∃ U ⊆ S, U.card = k ∧ p ∈ U ∧ (∀ x ∈ U, x ≤ p) ∧
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true
  refine ⟨E, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · rintro ⟨C, hCE, hCcard, hCcap⟩
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    let p := C.min' hCne
    have hpC : p ∈ C := Finset.min'_mem C hCne
    have hmin : ∀ x ∈ C, p ≤ x := fun x hx => Finset.min'_le C x hx
    have hC'ne : (C.erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hpC, hCcard]
      omega
    let q := (C.erase p).min' hC'ne
    have hqE : q ∈ C.erase p := Finset.min'_mem _ hC'ne
    have hpq : p < q := lt_of_le_of_ne (hmin q (Finset.mem_of_mem_erase hqE))
      (Finset.ne_of_mem_erase hqE).symm
    have hqC : q ∈ C := Finset.mem_of_mem_erase hqE
    have hnext : ∀ x ∈ C, p < x → q ≤ x := fun x hx hpx =>
      Finset.min'_le (C.erase p) x (Finset.mem_erase.mpr ⟨hpx.ne', hx⟩)
    have hpE : p ∈ E := hCE hpC
    obtain ⟨U, hUS, hUcard, hpU, hmax, hUcup⟩ := (Finset.mem_filter.mp hpE).2
    have hU'ne : (U.erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hpU, hUcard]
      omega
    let u := (U.erase p).max' hU'ne
    have huE : u ∈ U.erase p := Finset.max'_mem _ hU'ne
    have huU : u ∈ U := Finset.mem_of_mem_erase huE
    have hup : u < p := lt_of_le_of_ne (hmax u huU) (Finset.ne_of_mem_erase huE)
    have hprev : ∀ x ∈ U, x < p → x ≤ u := fun x hx hxp =>
      Finset.le_max' (U.erase p) x (Finset.mem_erase.mpr ⟨hxp.ne, hx⟩)
    have hU0 : 0 ∉ U := fun h => hS0 (hUS h)
    have hCS : C ⊆ S := hCE.trans (Finset.filter_subset _ _)
    have hC0 : 0 ∉ C := fun h => hS0 (hCS h)
    have ou : 0 < u := Fin.pos_iff_ne_zero.mpr fun h => hU0 (h ▸ huU)
    cases hval : g u p q
    · apply hnoCap
      have hu_not_C : u ∉ C := fun h => not_lt_of_ge (hmin u h) hup
      refine ⟨insert u C, Finset.insert_subset (hUS huU) hCS, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hu_not_C, hCcard]
      · exact cap_insert_min hX hg hC0 hCcap ou hpC hqC hup hpq hmin hnext hval
    · apply hnoCup
      have hq_not_U : q ∉ U := fun h => not_lt_of_ge (hmax q h) hpq
      refine ⟨insert q U, Finset.insert_subset (hCS hqC) hUS, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hq_not_U, hUcard]
      · exact cup_insert_max hX hg hU0 hUcup huU hpU hup hmax hprev hpq hval
  · rintro ⟨U, hUsub, hUcard, hUcup⟩
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    let p := U.max' hUne
    have hpU : p ∈ U := Finset.max'_mem U hUne
    have hpSE : p ∈ S \ E := hUsub hpU
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hpSE).1
    have hpNotE : p ∉ E := (Finset.mem_sdiff.mp hpSE).2
    apply hpNotE
    exact Finset.mem_filter.mpr ⟨hpS, U, hUsub.trans Finset.sdiff_subset,
      hUcard, hpU, fun x hx => Finset.le_max' U x hx, hUcup⟩

private lemma erdos_szekeres_cup_cap {N : ℕ} [NeZero N]
    {g : Fin N → Fin N → Fin N → Bool} {X Y : Fin N → ℝ}
    (hX : ∀ i j, 0 < i → i < j → X i < X j)
    (hg : ∀ a b c, 0 < a → a < b → b < c →
      let delta := (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)
      delta ≠ 0 ∧ g a b c = decide (0 < delta)) :
    ∀ k l : ℕ, 2 ≤ k → 2 ≤ l →
      ∀ S : Finset (Fin N), 0 ∉ S → Nat.choose (k + l - 4) (k - 2) < S.card →
        (∃ U ⊆ S, U.card = k ∧
          ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true) ∨
        (∃ C ⊆ S, C.card = l ∧
          ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → g a b c = false) := by
  intro k l hk hl
  have hsum : ∀ s : ℕ, ∀ k l : ℕ, k + l = s → 2 ≤ k → 2 ≤ l →
      ∀ S : Finset (Fin N), 0 ∉ S → Nat.choose (k + l - 4) (k - 2) < S.card →
        (∃ U ⊆ S, U.card = k ∧
          ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true) ∨
        (∃ C ⊆ S, C.card = l ∧
          ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → g a b c = false) := by
    intro s
    induction s with
    | zero => intro k l hs hk hl; omega
    | succ s ih =>
      intro k l hs hk hl S hS0 hcard
      by_cases hk2 : k = 2
      · subst hk2
        left
        have h2 : 2 ≤ S.card := by simp at hcard; omega
        obtain ⟨U, hUS, hUcard⟩ := Finset.exists_subset_card_eq h2
        refine ⟨U, hUS, hUcard, ?_⟩
        intro a ha b hb c hc ab bc
        have hle : ({a, b, c} : Finset (Fin N)).card ≤ U.card :=
          Finset.card_le_card (by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption)
        have h3 : ({a, b, c} : Finset (Fin N)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [bc.ne]
          · simp [ab.ne, (ab.trans bc).ne]
        omega
      · by_cases hl2 : l = 2
        · subst hl2
          right
          have h2 : 2 ≤ S.card := by simp at hcard; omega
          obtain ⟨C, hCS, hCcard⟩ := Finset.exists_subset_card_eq h2
          refine ⟨C, hCS, hCcard, ?_⟩
          intro a ha b hb c hc ab bc
          have hle : ({a, b, c} : Finset (Fin N)).card ≤ C.card :=
            Finset.card_le_card (by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption)
          have h3 : ({a, b, c} : Finset (Fin N)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [bc.ne]
            · simp [ab.ne, (ab.trans bc).ne]
          omega
        · by_contra hcontra
          push Not at hcontra
          have hk' : 2 ≤ k - 1 := by omega
          have hl' : 2 ≤ l - 1 := by omega
          have hnoCup : ¬ ∃ U ⊆ S, U.card = (k - 1) + 1 ∧
              ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true := by
            rw [Nat.sub_add_cancel (by omega)]
            rintro ⟨U, hUS, hUc, hU⟩
            exact hcontra.1 U hUS hUc |> fun ⟨a, ha, b, hb, c, hc, ab, bc, hne⟩ =>
              hne (hU a ha b hb c hc ab bc)
          have hnoCap : ¬ ∃ C ⊆ S, C.card = (l - 1) + 1 ∧
              ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → g a b c = false := by
            rw [Nat.sub_add_cancel (by omega)]
            rintro ⟨C, hCS, hCc, hC⟩
            exact hcontra.2 C hCS hCc |> fun ⟨a, ha, b, hb, c, hc, ab, bc, hne⟩ =>
              hne (hC a ha b hb c hc ab bc)
          obtain ⟨E, hES, _, hEnoCap, hSEnoCup⟩ :=
            cup_cap_step hX hg S hS0 (k - 1) (l - 1) hk' hl' hnoCup hnoCap
          have hpascal : Nat.choose (k + l - 4) (k - 2) =
              Nat.choose ((k - 1) + l - 4) ((k - 1) - 2) +
              Nat.choose (k + (l - 1) - 4) (k - 2) := by
            have heq1 : k + l - 4 = (k + l - 5) + 1 := by omega
            have heq2 : k - 2 = (k - 3) + 1 := by omega
            have heq3 : (k - 1) + l - 4 = k + l - 5 := by omega
            have heq4 : (k - 1) - 2 = k - 3 := by omega
            have heq5 : k + (l - 1) - 4 = k + l - 5 := by omega
            rw [heq1, heq2, heq3, heq4, heq5, Nat.choose_succ_succ]
          have hsplit : E.card + (S \ E).card = S.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hES]
            have := Finset.card_le_card hES
            omega
          by_cases hEbig : Nat.choose (k + (l - 1) - 4) (k - 2) < E.card
          · rcases ih k (l - 1) (by omega) hk hl' E (fun h => hS0 (hES h)) hEbig with
              ⟨U, hUE, hUc, hU⟩ | ⟨C, hCE, hCc, hC⟩
            · exact hnoCup ⟨U, hUE.trans hES, by omega, hU⟩
            · exact hEnoCap ⟨C, hCE, hCc, hC⟩
          · have hSEbig : Nat.choose ((k - 1) + l - 4) ((k - 1) - 2) < (S \ E).card := by
              omega
            rcases ih (k - 1) l (by omega) hk' hl (S \ E)
                (fun h => hS0 (Finset.mem_sdiff.mp h).1) hSEbig with
              ⟨U, hUSE, hUc, hU⟩ | ⟨C, hCSE, hCc, hC⟩
            · exact hSEnoCup ⟨U, hUSE, hUc, hU⟩
            · exact hnoCap ⟨C, hCSE.trans Finset.sdiff_subset, by omega, hC⟩
  exact hsum (k + l) k l rfl hk hl

private lemma choose_r_add_two_le_pow : ∀ r : ℕ, 6 ≤ r → Nat.choose (r + 2) 2 ≤ 2 ^ (r - 1) := by
  have hlin : ∀ s : ℕ, 6 ≤ s → s + 2 ≤ 2 ^ (s - 1) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ s hs ihr =>
      rw [show s + 1 - 1 = (s - 1) + 1 by omega, pow_succ]
      omega
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr6 ih =>
    have hch : Nat.choose (r + 1 + 2) 2 = Nat.choose (r + 2) 2 + (r + 2) := by
      show Nat.choose ((r + 2) + 1) (1 + 1) = Nat.choose (r + 2) 2 + (r + 2)
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hrl := hlin r hr6
    rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ, hch]
    omega

/-- Case where the set E of rightmost points of r-cups has size at least m = 2^(r-1):
E is simultaneously (r+1)-cup-free and (r+1)-cap-free, and every m-subset of P
contains a convex (r+1)-gon, while P has no convex (r+2)-gon, no (r+1)-cup, and no (r+2)-cap. -/
def H1 : Prop :=
  ∀ r : ℕ, 6 ≤ r →
  let N := 2^r + 1
  let m := 2^(r-1)
  let C := Fin N → Fin N → Fin N → Bool
  let polygon (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let cup (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  let cap (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = false
  ∀ g : C,
    (∃ X Y : Fin N → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta)) →
    (∀ S : Finset (Fin N), 0 ∉ S → S.card = m →
      ∃ T ⊆ S, T.card = r+1 ∧ polygon g T) →
    (¬ ∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+2 ∧ polygon g T) →
    (¬ ∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+1 ∧ cup g T) →
    (¬ ∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+2 ∧ cap g T) →
    (∃ E : Finset (Fin N), 0 ∉ E ∧ m ≤ E.card ∧
      (∀ p ∈ E, ∃ U : Finset (Fin N), 0 ∉ U ∧ U.card = r ∧ p ∈ U ∧
        (∀ x ∈ U, x ≤ p) ∧ cup g U) ∧
      (¬ ∃ K ⊆ E, K.card = r+1 ∧ cap g K)) →
    False

/-- Case where fewer than m = 2^(r-1) points end an r-cup.
By the Erdős–Szekeres cup-cap theorem, at least m points end a 4-cup (since
choose (r+2) 2 ≤ 2^(r-1) for r ≥ 6), so there is a threshold 4 ≤ k < r such that
at least m points end a k-cup (forming a set E with no (r+1)-cap) while the
complement F of points ending a (k+1)-cup has size ≥ m + 1 and contains no (k+1)-cup. -/
def H2 : Prop :=
  ∀ r : ℕ, 6 ≤ r →
  let N := 2^r + 1
  let m := 2^(r-1)
  let C := Fin N → Fin N → Fin N → Bool
  let polygon (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let cup (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  let cap (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = false
  ∀ g : C,
    (∃ X Y : Fin N → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta)) →
    (∀ S : Finset (Fin N), 0 ∉ S → S.card = m →
      ∃ T ⊆ S, T.card = r+1 ∧ polygon g T) →
    (¬ ∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+2 ∧ polygon g T) →
    (¬ ∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+1 ∧ cup g T) →
    (¬ ∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+2 ∧ cap g T) →
    (∃ k : ℕ, 4 ≤ k ∧ k < r ∧
      ∃ E F : Finset (Fin N), 0 ∉ E ∧ 0 ∉ F ∧ m ≤ E.card ∧ m + 1 ≤ F.card ∧
        (∀ p ∈ E, ∃ U : Finset (Fin N), 0 ∉ U ∧ U.card = k ∧ p ∈ U ∧
          (∀ x ∈ U, x ≤ p) ∧ cup g U) ∧
        (¬ ∃ K ⊆ E ∩ F, K.card = r+1 ∧ cap g K) ∧
        (¬ ∃ U ⊆ F, U.card = k+1 ∧ cup g U)) →
    False

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro h1 h2 r hr
  let N := 2^r + 1
  let m := 2^(r-1)
  let C := Fin N → Fin N → Fin N → Bool
  let polygon (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let cup (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  let cap (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = false
  intro _N _m _C _polygon _cup g hreal hrich
  by_contra hnone
  rw [not_or] at hnone
  obtain ⟨hnoPoly, hnoCup⟩ := hnone
  obtain ⟨X, Y, hX, hg⟩ := hreal
  have : NeZero N := ⟨by dsimp [N]; positivity⟩
  have hnoCap : ¬ ∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+2 ∧ cap g T := by
    rintro ⟨T, hT0, hTcard, hTcap⟩
    exact hnoPoly ⟨T, hT0, hTcard, cap_is_polygon g hTcap⟩
  have hnoCupP (S : Finset (Fin N)) (hS0 : 0 ∉ S) (k : ℕ) (hk : r + 1 ≤ k) :
      ¬ ∃ U ⊆ S, U.card = k ∧ cup g U := by
    rintro ⟨U, hUS, hUc, hUcup⟩
    obtain ⟨U', hU'U, hU'c⟩ := Finset.exists_subset_card_eq (show r + 1 ≤ U.card by omega)
    exact hnoCup ⟨U', fun h => hS0 (hUS (hU'U h)), hU'c,
      fun a ha b hb c hc => hUcup a (hU'U ha) b (hU'U hb) c (hU'U hc)⟩
  have hnoCapP (S : Finset (Fin N)) (hS0 : 0 ∉ S) :
      ¬ ∃ K ⊆ S, K.card = r + 2 ∧ cap g K := by
    rintro ⟨K, hKS, hKc, hKcap⟩
    exact hnoCap ⟨K, fun h => hS0 (hKS h), hKc, hKcap⟩
  let P : Finset (Fin N) := Finset.univ.erase 0
  have hP0 : 0 ∉ P := Finset.notMem_erase 0 Finset.univ
  have hPcard : P.card = 2^r := by
    simp [P, N]
  have h2m : 2 * m = 2^r := by
    dsimp [m]
    conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  -- Define endset E k := points in P ending a k-cup in P.
  let E (k : ℕ) : Finset (Fin N) := P.filter fun p =>
    ∃ U ⊆ P, U.card = k ∧ p ∈ U ∧ (∀ x ∈ U, x ≤ p) ∧ cup g U
  have hE_sub (k : ℕ) : E k ⊆ P := Finset.filter_subset _ _
  have hE0 (k : ℕ) : 0 ∉ E k := fun h => hP0 (hE_sub k h)
  have hLayer_noCap (k : ℕ) (hk : 2 ≤ k) :
      ¬ ∃ K ⊆ E k \ E (k + 1), K.card = r + 1 ∧ cap g K := by
    rintro ⟨K, hKsub, hKcard, hKcap⟩
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    let p := K.min' hKne
    have hpK : p ∈ K := Finset.min'_mem K hKne
    have hmin : ∀ x ∈ K, p ≤ x := fun x hx => Finset.min'_le K x hx
    have hK'ne : (K.erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hpK, hKcard]
      omega
    let q := (K.erase p).min' hK'ne
    have hqE : q ∈ K.erase p := Finset.min'_mem _ hK'ne
    have hqK : q ∈ K := Finset.mem_of_mem_erase hqE
    have hpq : p < q := lt_of_le_of_ne (hmin q hqK) (Finset.ne_of_mem_erase hqE).symm
    have hnext : ∀ x ∈ K, p < x → q ≤ x := fun x hx hpx =>
      Finset.min'_le (K.erase p) x (Finset.mem_erase.mpr ⟨hpx.ne', hx⟩)
    have hpEk : p ∈ E k := (Finset.mem_sdiff.mp (hKsub hpK)).1
    have hqNotEk1 : q ∉ E (k + 1) := (Finset.mem_sdiff.mp (hKsub hqK)).2
    have hqP : q ∈ P := hE_sub k (Finset.mem_sdiff.mp (hKsub hqK)).1
    obtain ⟨U, hUP, hUc, hpU, hmax, hUcup⟩ := (Finset.mem_filter.mp hpEk).2
    have hU'ne : (U.erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hpU, hUc]
      omega
    let u := (U.erase p).max' hU'ne
    have huE : u ∈ U.erase p := Finset.max'_mem _ hU'ne
    have huU : u ∈ U := Finset.mem_of_mem_erase huE
    have hup : u < p := lt_of_le_of_ne (hmax u huU) (Finset.ne_of_mem_erase huE)
    have hprev : ∀ x ∈ U, x < p → x ≤ u := fun x hx hxp =>
      Finset.le_max' (U.erase p) x (Finset.mem_erase.mpr ⟨hxp.ne, hx⟩)
    have hU0 : 0 ∉ U := fun h => hP0 (hUP h)
    have hKP : K ⊆ P := hKsub.trans (Finset.sdiff_subset.trans (hE_sub k))
    have hK0 : 0 ∉ K := fun h => hP0 (hKP h)
    have ou : 0 < u := Fin.pos_iff_ne_zero.mpr fun h => hU0 (h ▸ huU)
    cases hval : g u p q
    · apply hnoCap
      have hu_not_K : u ∉ K := fun h => not_lt_of_ge (hmin u h) hup
      refine ⟨insert u K, fun h => (Finset.mem_insert.mp h).elim (fun e => hU0 (e ▸ huU)) hK0, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hu_not_K, hKcard]
      · exact cap_insert_min hX hg hK0 hKcap ou hpK hqK hup hpq hmin hnext hval
    · apply hqNotEk1
      have hq_not_U : q ∉ U := fun h => not_lt_of_ge (hmax q h) hpq
      refine Finset.mem_filter.mpr ⟨hqP, insert q U, Finset.insert_subset hqP hUP, ?_,
        Finset.mem_insert_self _ _, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hq_not_U, hUc]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact le_rfl
        · exact (hmax x hxU).trans hpq.le
      · exact cup_insert_max hX hg hU0 hUcup huU hpU hup hmax hprev hpq hval
  have hnoCup_sdiff' (k : ℕ) (hk : 1 ≤ k) : ¬ ∃ U ⊆ P \ E k, U.card = k ∧ cup g U := by
    rintro ⟨U, hUs, hUc, hUcup⟩
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    let p := U.max' hUne
    have hpU : p ∈ U := Finset.max'_mem U hUne
    have hpS : p ∈ P \ E k := hUs hpU
    exact (Finset.mem_sdiff.mp hpS).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hpS).1, U, hUs.trans Finset.sdiff_subset, hUc, hpU,
        fun x hx => Finset.le_max' U x hx, hUcup⟩)
  -- Check E (r + 1) = ∅
  have hEr1_empty : E (r + 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨U, hUP, hUc, _, _, hUcup⟩ := (Finset.mem_filter.mp hp).2
    exact hnoCupP P hP0 (r + 1) le_rfl ⟨U, hUP, hUc, hUcup⟩
  -- Check m ≤ (E 4).card using Erdős–Szekeres cup-cap theorem
  have hE4_big : m ≤ (E 4).card := by
    have hcomp_le : (P \ E 4).card ≤ Nat.choose (r + 2) 2 := by
      by_contra hgt
      push Not at hgt
      have hgt' : Nat.choose (4 + (r + 2) - 4) (4 - 2) < (P \ E 4).card := by
        simpa [show 4 + (r + 2) - 4 = r + 2 by omega] using hgt
      rcases erdos_szekeres_cup_cap hX hg 4 (r + 2) (by omega) (by omega)
          (P \ E 4) (fun h => hP0 (Finset.mem_sdiff.mp h).1) hgt' with hU | hK
      · exact hnoCup_sdiff' 4 (by omega) hU
      · exact hnoCapP (P \ E 4) (fun h => hP0 (Finset.mem_sdiff.mp h).1) hK
    have hpow_le : Nat.choose (r + 2) 2 ≤ m := choose_r_add_two_le_pow r hr
    have hsplit : (E 4).card + (P \ E 4).card = P.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hE_sub 4)]
      have := Finset.card_le_card (hE_sub 4)
      omega
    omega
  -- Split on whether m ≤ (E r).card.
  by_cases hEr_big : m ≤ (E r).card
  · apply h1 r hr g ⟨X, Y, hX, hg⟩ hrich hnoPoly hnoCup hnoCap
    refine ⟨E r, hE0 r, hEr_big, ?_, ?_⟩
    · intro p hp
      obtain ⟨U, hUP, hUc, hpU, hmax, hUcup⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨U, fun h => hP0 (hUP h), hUc, hpU, hmax, hUcup⟩
    · have hEq : E r \ E (r + 1) = E r := by rw [hEr1_empty, Finset.sdiff_empty]
      rw [← hEq]
      exact hLayer_noCap r (by omega)
  · -- Find largest k in [4, r-1] with m ≤ (E k).card and (E (k+1)).card < m.
    have hex : ∃ k, 4 ≤ k ∧ k < r ∧ m ≤ (E k).card ∧ (E (k + 1)).card < m := by
      have up : ∀ j : ℕ, 4 ≤ j → j ≤ r → m ≤ (E j).card →
          ∃ k, j ≤ k ∧ k < r ∧ m ≤ (E k).card ∧ (E (k + 1)).card < m := by
        intro j
        have hstep : ∀ t : ℕ, ∀ j : ℕ, r - j = t → 4 ≤ j → j ≤ r → m ≤ (E j).card →
            ∃ k, j ≤ k ∧ k < r ∧ m ≤ (E k).card ∧ (E (k + 1)).card < m := by
          intro t
          induction t with
          | zero =>
            intro j ht hj hjr hm
            have : j = r := by omega
            subst this
            exact absurd hm hEr_big
          | succ t iht =>
            intro j ht hj hjr hm
            by_cases hnext : m ≤ (E (j + 1)).card
            · obtain ⟨k, hjk, hkr, hk1, hk2⟩ := iht (j + 1) (by omega) (by omega) (by omega) hnext
              exact ⟨k, by omega, hkr, hk1, hk2⟩
            · exact ⟨j, le_rfl, by omega, hm, by omega⟩
        exact fun hj hjr hm => hstep (r - j) j rfl hj hjr hm
      exact up 4 le_rfl (by omega) hE4_big
    obtain ⟨k, hk4, hkr, hEk_big, hEk1_small⟩ := hex
    let F := P \ E (k + 1)
    have hF0 : 0 ∉ F := fun h => hP0 (Finset.mem_sdiff.mp h).1
    have hF_big : m + 1 ≤ F.card := by
      have hsplit : (E (k + 1)).card + F.card = P.card := by
        dsimp [F]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hE_sub (k + 1))]
        have := Finset.card_le_card (hE_sub (k + 1))
        omega
      omega
    have hEF_eq : E k ∩ F = E k \ E (k + 1) := by
      ext x
      simp only [F, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxE, _, hxNot⟩; exact ⟨hxE, hxNot⟩
      · rintro ⟨hxE, hxNot⟩; exact ⟨hxE, hE_sub k hxE, hxNot⟩
    apply h2 r hr g ⟨X, Y, hX, hg⟩ hrich hnoPoly hnoCup hnoCap
    refine ⟨k, hk4, hkr, E k, F, hE0 k, hF0, hEk_big, hF_big, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨U, hUP, hUc, hpU, hmax, hUcup⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨U, fun h => hP0 (hUP h), hUc, hpU, hmax, hUcup⟩
    · rw [hEF_eq]
      exact hLayer_noCap k (by omega)
    · exact hnoCup_sdiff' (k + 1) (by omega)

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H2_R1_H1_R1