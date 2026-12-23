import OMAReductions.R_Erdos461_erdos_461_R2

/-
# Reduction of `Erdos461.erdos_461.R2.H2` by exact periodicity and smooth-component density

This reduction establishes that `f n t` is **exactly periodic** in `n` with period
`P(t) = ∏_{p < t prime} p ^ (Nat.log p (t - 1) + 1)` (exponentially smaller than `(t - 1)!`):
for every prime `p < t`, `p ^ (Nat.log p (t - 1) + 1) ≥ t`, so whenever `n ≡ n' [MOD P(t)]` and
`i ∈ [1, t]`, we have `t ≤ s_t(n + i) ↔ t ≤ s_t(n' + i)`, and when `s_t(n + i) < t` we have
`s_t(n + i) = s_t(n' + i)` exactly. Since `s_t` is injective on window elements with `s_t(m) ≥ t`,
it follows that `f n t = f n' t`.

In particular, the height condition `t ^ 200 < n ^ 100` (equivalently `t ^ 2 < n`) reduces without
loss of generality to the finite range `0 ≤ r < P(t)` (in fact, `R2.H2` is equivalent to the
unrestricted large-`t` bound `∃ c > 0, ∀ᶠ t, ∀ n, c * t ≤ f n t`).

We then partition the finite set of residues `r < P(t)` according to whether at least `t / 4`
elements of the window `[r + 1, r + t]` satisfy `t ≤ 4 * s_t(m)`:

* `H1` is the extreme small-component case `4 * #{m ∈ [r+1, r+t] : t ≤ 4 * s_t(m)} < t` on
  `r < P(t)`.
* `H2` is the complementary regular case `t ≤ 4 * #{m ∈ [r+1, r+t] : t ≤ 4 * s_t(m)}` on
  `r < P(t)`, which holds outright with `c = 1 / 16` because `s_t` is at most `4`-to-`1` on
  elements with `t ≤ 4 * s_t(m)`.
-/

-- Reduction Erdos461.erdos_461.R2.H2.R2 of step Erdos461.erdos_461.R2.H2
-- Credit: @chelindos-eng

namespace OMA.R_Erdos461_erdos_461_R2_H2_R2

open Filter Finset Erdos461

private def periodTight (t : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range t).filter Nat.Prime, p ^ (Nat.log p (t - 1) + 1)

private lemma periodTight_pos (t : ℕ) : 0 < periodTight t :=
  Finset.prod_pos fun _ hp => pow_pos (Finset.mem_filter.mp hp).2.pos _

private lemma prime_pow_dvd_periodTight {t p : ℕ} (hp : p.Prime) (hpt : p < t) :
    p ^ (Nat.log p (t - 1) + 1) ∣ periodTight t :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpt, hp⟩)

private lemma smoothComponent_dvd_self {t m : ℕ} (hm : 0 < m) :
    smoothComponent t m ∣ m := by
  have h := (List.filter_sublist (p := fun p : ℕ => decide (p < t))
    (l := m.primeFactorsList)).prod_dvd_prod
  rwa [Nat.prod_primeFactorsList hm.ne'] at h

private lemma dvd_smoothComponent_of_dvd {t d m : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (hsmall : ∀ p ∈ d.primeFactorsList, p < t) :
    d ∣ smoothComponent t m := by
  have hd0 : d ≠ 0 := by
    intro h; subst h; exact hm.ne' (by simpa using hd)
  have hs := (Nat.primeFactorsList_sublist_of_dvd hd hm.ne').filter (fun p => decide (p < t))
  have he : d.primeFactorsList.filter (fun p => decide (p < t)) = d.primeFactorsList :=
    List.filter_eq_self.mpr fun p hp => decide_eq_true (hsmall p hp)
  rw [he] at hs
  have hh := hs.prod_dvd_prod
  rwa [Nat.prod_primeFactorsList hd0] at hh

private lemma smoothComponent_pos (t m : ℕ) : 0 < smoothComponent t m :=
  OMA.R_Erdos461_erdos_461_R2.prod_pos_of_forall_prime _ fun _ hx =>
    Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hx)

private lemma prime_pow_le_smoothComponent {t m p k : ℕ} (hm : 0 < m) (hp : p.Prime) (hpt : p < t)
    (hdvd : p ^ k ∣ m) : p ^ k ≤ smoothComponent t m := by
  have hsmall : ∀ q ∈ (p ^ k).primeFactorsList, q < t := by
    intro q hq
    have hq_eq : q = p := by
      rw [hp.primeFactorsList_pow] at hq
      exact List.eq_of_mem_replicate hq
    rw [hq_eq]
    exact hpt
  exact Nat.le_of_dvd (smoothComponent_pos t m) (dvd_smoothComponent_of_dvd hm hdvd hsmall)

private lemma smoothComponent_injOn_ge_t (n t : ℕ) :
    Set.InjOn (smoothComponent t)
      (((Finset.Icc (n + 1) (n + t)).filter (fun m => t ≤ smoothComponent t m) : Finset ℕ) : Set ℕ) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
  have hdx : smoothComponent t x ∣ x := smoothComponent_dvd_self (by omega)
  have hdy : smoothComponent t x ∣ y := hxy ▸ smoothComponent_dvd_self (by omega)
  rcases lt_trichotomy x y with h | h | h
  · have hle := Nat.le_of_dvd (by omega : 0 < y - x) (Nat.dvd_sub hdy hdx)
    omega
  · exact h
  · have hle := Nat.le_of_dvd (by omega : 0 < x - y) (Nat.dvd_sub hdx hdy)
    omega

private lemma f_eq_card_ge_add_card_lt (n t : ℕ) :
    f n t =
      ((Finset.Icc (n + 1) (n + t)).filter (fun m => t ≤ smoothComponent t m)).card +
      (((Finset.Icc (n + 1) (n + t)).filter (fun m => smoothComponent t m < t)).image
        (smoothComponent t)).card := by
  set W := Finset.Icc (n + 1) (n + t)
  set Wge := W.filter (fun m => t ≤ smoothComponent t m)
  set Wlt := W.filter (fun m => smoothComponent t m < t)
  have hunion : W.image (smoothComponent t) = Wge.image (smoothComponent t) ∪ Wlt.image (smoothComponent t) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_union, Wge, Wlt, Finset.mem_filter]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases le_or_gt t (smoothComponent t m) with h | h
      · exact Or.inl ⟨m, ⟨hm, h⟩, rfl⟩
      · exact Or.inr ⟨m, ⟨hm, h⟩, rfl⟩
    · rintro (⟨m, ⟨hm, _⟩, rfl⟩ | ⟨m, ⟨hm, _⟩, rfl⟩) <;> exact ⟨m, hm, rfl⟩
  have hdisj : Disjoint (Wge.image (smoothComponent t)) (Wlt.image (smoothComponent t)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_image, Wge, Wlt, Finset.mem_filter] at hv1 hv2
    obtain ⟨m1, ⟨_, h1⟩, rfl⟩ := hv1
    obtain ⟨m2, ⟨_, h2⟩, heq⟩ := hv2
    omega
  change (W.image (smoothComponent t)).card = Wge.card + (Wlt.image (smoothComponent t)).card
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn (smoothComponent_injOn_ge_t n t)]

private lemma factorization_eq_of_mod_eq {x y p k : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hy : y ≠ 0) (hmod : x ≡ y [MOD p ^ k])
    (hlt : x.factorization p < k) :
    x.factorization p = y.factorization p := by
  have hdvd_iff : ∀ j ≤ k, p ^ j ∣ x ↔ p ^ j ∣ y := by
    intro j hj
    have hmodj : x ≡ y [MOD p ^ j] := hmod.of_dvd (Nat.pow_dvd_pow p hj)
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => hmodj.symm.trans h, fun h => hmodj.trans h⟩
  have hx_dvd : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
  have hx_ndvd : ¬ p ^ (x.factorization p + 1) ∣ x := by
    intro h
    have := (hp.pow_dvd_iff_le_factorization hx).mp h
    omega
  have hy_dvd : p ^ x.factorization p ∣ y := (hdvd_iff _ (by omega)).mp hx_dvd
  have hy_ndvd : ¬ p ^ (x.factorization p + 1) ∣ y := fun h => hx_ndvd ((hdvd_iff _ (by omega)).mpr h)
  have hle : x.factorization p ≤ y.factorization p := (hp.pow_dvd_iff_le_factorization hy).mp hy_dvd
  have hlt' : y.factorization p < x.factorization p + 1 := by
    by_contra hc
    push Not at hc
    exact hy_ndvd ((hp.pow_dvd_iff_le_factorization hy).mpr hc)
  omega

private lemma smoothComponent_shift_iff {t n n' i : ℕ} (ht : 0 < t) (hi : 0 < i)
    (hmod : n ≡ n' [MOD periodTight t]) :
    (t ≤ smoothComponent t (n + i) ↔ t ≤ smoothComponent t (n' + i)) ∧
    (smoothComponent t (n + i) < t → smoothComponent t (n + i) = smoothComponent t (n' + i)) := by
  have hmod_i : n + i ≡ n' + i [MOD periodTight t] := hmod.add_right i
  have hkey : ∀ a b : ℕ, 0 < a → 0 < b → a ≡ b [MOD periodTight t] →
      smoothComponent t a < t → smoothComponent t a = smoothComponent t b := by
    intro a b ha hb hab hlt
    have hfac : ∀ p : ℕ, (smoothComponent t a).factorization p = (smoothComponent t b).factorization p := by
      intro p
      by_cases hp : p.Prime
      · rw [OMA.R_Erdos461_erdos_461_R2.smoothComponent_factorization hp,
            OMA.R_Erdos461_erdos_461_R2.smoothComponent_factorization hp]
        by_cases hpt : p < t
        · rw [if_pos hpt, if_pos hpt]
          have hpow_ge : t ≤ p ^ (Nat.log p (t - 1) + 1) := by
            have hlt_pow := Nat.lt_pow_succ_log_self hp.one_lt (t - 1)
            rw [Nat.succ_eq_add_one] at hlt_pow
            omega
          have hlt_exp : a.factorization p < Nat.log p (t - 1) + 1 := by
            by_contra hc
            push Not at hc
            have hd : p ^ (Nat.log p (t - 1) + 1) ∣ a := (hp.pow_dvd_iff_le_factorization ha.ne').mpr hc
            have := prime_pow_le_smoothComponent ha hp hpt hd
            omega
          exact factorization_eq_of_mod_eq hp ha.ne' hb.ne'
            (hab.of_dvd (prime_pow_dvd_periodTight hp hpt)) hlt_exp
        · rw [if_neg hpt, if_neg hpt]
      · rw [(Nat.factorization_eq_zero_iff _ _).2 (Or.inl hp),
            (Nat.factorization_eq_zero_iff _ _).2 (Or.inl hp)]
    have hExt : (smoothComponent t a).factorization = (smoothComponent t b).factorization :=
      Finsupp.ext hfac
    exact Nat.eq_of_factorization_eq (smoothComponent_pos t a).ne' (smoothComponent_pos t b).ne'
      (fun p => congr_arg (fun f => f p) hExt)
  have h1 : smoothComponent t (n + i) < t → smoothComponent t (n + i) = smoothComponent t (n' + i) :=
    hkey (n + i) (n' + i) (by omega) (by omega) hmod_i
  have h2 : smoothComponent t (n' + i) < t → smoothComponent t (n' + i) = smoothComponent t (n + i) :=
    hkey (n' + i) (n + i) (by omega) (by omega) hmod_i.symm
  refine ⟨?_, h1⟩
  constructor
  · intro hge
    by_contra hc
    push Not at hc
    have := h2 hc
    omega
  · intro hge
    by_contra hc
    push Not at hc
    have := h1 hc
    omega

private lemma f_periodic {t n n' : ℕ} (ht : 0 < t) (hmod : n ≡ n' [MOD periodTight t]) :
    f n t = f n' t := by
  rw [f_eq_card_ge_add_card_lt n t, f_eq_card_ge_add_card_lt n' t]
  have hshift_card_ge :
      ((Finset.Icc (n + 1) (n + t)).filter (fun m => t ≤ smoothComponent t m)).card =
      ((Finset.Icc 1 t).filter (fun i => t ≤ smoothComponent t (n + i))).card := by
    refine Finset.card_bij (fun m _ => m - n) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show n + (m - n) = m by omega]; exact hm.2
    · intro x hx y hy hxy
      rw [Finset.mem_filter, Finset.mem_Icc] at hx hy
      omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact ⟨n + i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hi.2⟩, by omega⟩
  have hshift_card_ge' :
      ((Finset.Icc (n' + 1) (n' + t)).filter (fun m => t ≤ smoothComponent t m)).card =
      ((Finset.Icc 1 t).filter (fun i => t ≤ smoothComponent t (n' + i))).card := by
    refine Finset.card_bij (fun m _ => m - n') ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show n' + (m - n') = m by omega]; exact hm.2
    · intro x hx y hy hxy
      rw [Finset.mem_filter, Finset.mem_Icc] at hx hy
      omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact ⟨n' + i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hi.2⟩, by omega⟩
  have hge_eq :
      ((Finset.Icc 1 t).filter (fun i => t ≤ smoothComponent t (n + i))) =
      ((Finset.Icc 1 t).filter (fun i => t ≤ smoothComponent t (n' + i))) := by
    refine Finset.filter_congr fun i hi => ?_
    exact (smoothComponent_shift_iff ht (Finset.mem_Icc.mp hi).1 hmod).1
  have hlt_img_eq :
      ((Finset.Icc (n + 1) (n + t)).filter (fun m => smoothComponent t m < t)).image (smoothComponent t) =
      ((Finset.Icc (n' + 1) (n' + t)).filter (fun m => smoothComponent t m < t)).image (smoothComponent t) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨m, ⟨⟨h1, h2⟩, hlt⟩, rfl⟩
      set i := m - n
      have hi : 0 < i := by omega
      have hmn : m = n + i := by omega
      rw [hmn] at hlt ⊢
      have heq := (smoothComponent_shift_iff ht hi hmod).2 hlt
      exact ⟨n' + i, ⟨⟨by omega, by omega⟩, by omega⟩, heq.symm⟩
    · rintro ⟨m, ⟨⟨h1, h2⟩, hlt⟩, rfl⟩
      set i := m - n'
      have hi : 0 < i := by omega
      have hmn : m = n' + i := by omega
      rw [hmn] at hlt ⊢
      have heq := (smoothComponent_shift_iff ht hi hmod.symm).2 hlt
      exact ⟨n + i, ⟨⟨by omega, by omega⟩, by omega⟩, heq.symm⟩
  rw [hshift_card_ge, hshift_card_ge', hge_eq, hlt_img_eq]

/-- Extreme small-component residues modulo the exact period `P(t) = ∏_{p < t} p^(⌊log_p(t-1)⌋ + 1)`:
those `r < P(t)` for which strictly fewer than `t / 4` elements of `[r + 1, r + t]` have
`s_t(m) ≥ t / 4`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ,
    r < ∏ p ∈ (Finset.range t).filter Nat.Prime, p ^ (Nat.log p (t - 1) + 1) →
    4 * ((Finset.Icc (r + 1) (r + t)).filter (fun m => t ≤ 4 * smoothComponent t m)).card < t →
    c * (t : ℝ) ≤ (f r t : ℝ)

/-- Regular residues modulo `P(t)`: those `r < P(t)` for which at least `t / 4` elements of
`[r + 1, r + t]` have `s_t(m) ≥ t / 4` (provable directly with `c = 1 / 16` by multiplicity). -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ,
    r < ∏ p ∈ (Finset.range t).filter Nat.Prime, p ^ (Nat.log p (t - 1) + 1) →
    t ≤ 4 * ((Finset.Icc (r + 1) (r + t)).filter (fun m => t ≤ 4 * smoothComponent t m)).card →
    c * (t : ℝ) ≤ (f r t : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos461_erdos_461_R2.H2 := by
  rintro ⟨c₁, hc₁, ev₁⟩ ⟨c₂, hc₂, ev₂⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [ev₁, ev₂, eventually_ge_atTop 1] with t h₁ h₂ ht n _
  set P := periodTight t
  set r := n % P
  have hr : r < P := Nat.mod_lt n (periodTight_pos t)
  have hmod : n ≡ r [MOD P] := by
    change n % P = (n % P) % P
    exact (Nat.mod_mod n P).symm
  rw [f_periodic ht hmod]
  rcases lt_or_ge
      (4 * ((Finset.Icc (r + 1) (r + t)).filter (fun m => t ≤ 4 * smoothComponent t m)).card) t
    with hsmall | hreg
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg t)).trans (h₁ r hr hsmall)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg t)).trans (h₂ r hr hreg)

end OMA.R_Erdos461_erdos_461_R2_H2_R2
