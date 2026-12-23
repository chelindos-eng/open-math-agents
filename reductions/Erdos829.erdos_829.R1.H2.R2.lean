import OMAReductions.R_Erdos829_erdos_829_R1

-- Reduction Erdos829.erdos_829.R1.H2.R2
-- Credit: @chelindos-eng
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Factoring a^3 + b^3 = (a + b)(a^2 - a*b + b^2) maps every strict positive representation
-- 0 < a < b, a^3 + b^3 = n injectively to a divisor d = a + b of n in the short interval
-- n < d^3 < 4*n satisfying d^2 + 3*k^2 = 4*(n/d) for some k ≥ 1.
-- This reduction proves away:
--   * boundary and diagonal terms (a = 0, b = 0, a = b), and
--   * divisors d with Ω(d) ≤ 2 or Ω(n/d) ≤ 2 (bounded by O((log_2 n)^2) unconditionally),
-- and splits the remaining conic divisors into:
--   * H1: primitive representations (gcd(d, n/d) ∣ 3), and
--   * H2: imprimitive representations (some g ≥ 2 with g^3 ∣ n, g ∣ d, g^2 ∣ n/d; vacuous on cubefree n).

namespace OMA.R_Erdos829_erdos_829_R1_H2_R2

open scoped Classical

private theorem card_primeFactors_le_log {n : ℕ} (hn : 1 ≤ n) :
    n.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2 ^ n.primeFactors.card
      = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := by
      have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := by
        have hsub : n.primeFactors.val ≤ (n.primeFactorsList : Multiset ℕ) := by
          rw [Multiset.le_iff_subset (Finset.nodup _)]
          intro p hp
          have hp' := Nat.mem_primeFactors.mp hp
          exact (Nat.mem_primeFactorsList (by omega : n ≠ 0)).mpr ⟨hp'.1, hp'.2.1⟩
        have h := Multiset.prod_dvd_prod_of_le hsub
        rw [Multiset.prod_coe, Nat.prod_primeFactorsList (by omega : n ≠ 0)] at h
        simpa [Finset.prod_val] using h
      exact Nat.le_of_dvd (by omega) hdvd

private theorem card_divisors_length_le_succ (n c : ℕ) (hn : 1 ≤ n) :
    (n.divisors.filter fun d => d.primeFactorsList.length ≤ c + 1).card ≤
      1 + n.primeFactors.card *
        (n.divisors.filter fun d => d.primeFactorsList.length ≤ c).card := by
  let S := n.divisors.filter fun d => d.primeFactorsList.length ≤ c
  let T := n.divisors.filter fun d => d.primeFactorsList.length ≤ c + 1
  have hsub : T ⊆ insert 1 ((n.primeFactors ×ˢ S).image fun x => x.1 * x.2) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨hd_div, hd_len⟩ := hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
    by_cases hd1 : d = 1
    · simp [hd1]
    · apply Finset.mem_insert_of_mem
      set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      let d' := d / p
      have hmul : p * d' = d := Nat.mul_div_cancel' hpd
      have hd'_pos : 0 < d' :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      have hp_mem : p ∈ n.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨hp, dvd_trans hpd (Nat.dvd_of_mem_divisors hd_div), by omega⟩
      have hd'_div : d' ∈ n.divisors := by
        rw [Nat.mem_divisors]
        refine ⟨dvd_trans ⟨p, by rw [← hmul, mul_comm]⟩ (Nat.dvd_of_mem_divisors hd_div), by omega⟩
      have hlen : d'.primeFactorsList.length ≤ c := by
        have hperm := Nat.perm_primeFactorsList_mul (hp.ne_zero) (by omega : d' ≠ 0)
        rw [hmul] at hperm
        have hlen_eq : d.primeFactorsList.length =
            p.primeFactorsList.length + d'.primeFactorsList.length := by
          rw [hperm.length_eq, List.length_append]
        have hp_len : p.primeFactorsList.length = 1 := by
          have hprod : p.primeFactorsList.prod = p := Nat.prod_primeFactorsList hp.ne_zero
          have hmem_p : ∀ q ∈ p.primeFactorsList, q = p := fun q hq => by
            have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
            have hqd : q ∣ p := Nat.dvd_of_mem_primeFactorsList hq
            exact (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqd
          match hl : p.primeFactorsList with
          | [] => rw [hl, List.prod_nil] at hprod; exact (hp.ne_one hprod.symm).elim
          | [_] => rfl
          | q₁ :: q₂ :: rest =>
            have h1 : q₁ = p := hmem_p q₁ (by simp [hl])
            have h2 : q₂ = p := hmem_p q₂ (by simp [hl])
            have hr : 1 ≤ rest.prod := by
              have haux : ∀ l : List ℕ, (∀ r ∈ l, 1 ≤ r) → 1 ≤ l.prod := by
                intro l hl'
                induction l with
                | nil => simp
                | cons x xs ih =>
                  simp only [List.prod_cons]
                  exact Nat.mul_pos (hl' x (by simp))
                    (ih fun y hy => hl' y (by simp [hy]))
              exact haux rest fun r hr =>
                (Nat.prime_of_mem_primeFactorsList
                  (show r ∈ p.primeFactorsList by rw [hl]; simp [hr])).one_le
            have hge : p * p ≤ p.primeFactorsList.prod := by
              rw [hl, h1, h2, List.prod_cons, List.prod_cons]
              calc
                p * p = p * (p * 1) := by ring
                _ ≤ p * (p * rest.prod) := Nat.mul_le_mul_left p (Nat.mul_le_mul_left p hr)
            rw [hprod] at hge
            nlinarith [hp.two_le]
        omega
      exact Finset.mem_image.mpr ⟨(p, d'), Finset.mem_product.mpr ⟨hp_mem,
        Finset.mem_filter.mpr ⟨hd'_div, hlen⟩⟩, hmul⟩
  calc
    T.card ≤ (insert 1 ((n.primeFactors ×ˢ S).image fun x => x.1 * x.2)).card :=
      Finset.card_le_card hsub
    _ ≤ 1 + ((n.primeFactors ×ˢ S).image fun x => x.1 * x.2).card := by
      have := Finset.card_insert_le 1 ((n.primeFactors ×ˢ S).image fun x => x.1 * x.2)
      omega
    _ ≤ 1 + (n.primeFactors ×ˢ S).card := Nat.add_le_add_left Finset.card_image_le 1
    _ = 1 + n.primeFactors.card * S.card := by rw [Finset.card_product]

private theorem card_divisors_length_le (n c : ℕ) (hn : 2 ≤ n) :
    (n.divisors.filter fun d => d.primeFactorsList.length ≤ c).card ≤
      (Nat.log 2 n + 1) ^ c := by
  have hlog : n.primeFactors.card ≤ Nat.log 2 n := card_primeFactors_le_log (by omega)
  induction c with
  | zero =>
    simp only [Nat.le_zero, pow_zero]
    have hsub : (n.divisors.filter fun d => d.primeFactorsList.length = 0) ⊆ {1} := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd.1
      have hnil : d.primeFactorsList = [] := List.eq_nil_of_length_eq_zero hd.2
      have := Nat.prod_primeFactorsList (by omega : d ≠ 0)
      rw [hnil, List.prod_nil] at this
      exact Finset.mem_singleton.mpr this.symm
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ c ih =>
    have hstep := card_divisors_length_le_succ n c (by omega)
    have hpow : 1 ≤ (Nat.log 2 n + 1) ^ c := Nat.one_le_pow c _ (by omega)
    calc
      (n.divisors.filter fun d => d.primeFactorsList.length ≤ c + 1).card
        ≤ 1 + n.primeFactors.card *
            (n.divisors.filter fun d => d.primeFactorsList.length ≤ c).card := hstep
      _ ≤ (Nat.log 2 n + 1) ^ c + Nat.log 2 n * (Nat.log 2 n + 1) ^ c :=
        Nat.add_le_add hpow (Nat.mul_le_mul hlog ih)
      _ = (Nat.log 2 n + 1) ^ (c + 1) := by ring

private theorem card_divisors_cofactor_length_le (n c : ℕ) (hn : 2 ≤ n) :
    (n.divisors.filter fun d => (n / d).primeFactorsList.length ≤ c).card ≤
      (Nat.log 2 n + 1) ^ c := by
  have hi : (n.divisors.filter fun d => (n / d).primeFactorsList.length ≤ c).card ≤
      (n.divisors.filter fun q => q.primeFactorsList.length ≤ c).card := by
    apply Finset.card_le_card_of_injOn (fun d => n / d)
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter] at hd ⊢
      refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1), by omega⟩, hd.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
      have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁.1)
      have h2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂.1)
      have hq_pos : 0 < n / d₂ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd₂.1))
        (Nat.pos_of_mem_divisors hd₂.1)
      dsimp only at heq
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
  exact hi.trans (card_divisors_length_le n c hn)

private theorem sum_cubes_conic_data {n a b : ℕ} (ha : 0 < a) (hab : a < b)
    (heq : a ^ 3 + b ^ 3 = n) :
    let d := a + b
    let k := b - a
    d ∈ n.divisors ∧
    n < d ^ 3 ∧ d ^ 3 < 4 * n ∧
    1 ≤ k ∧ d ^ 2 + 3 * k ^ 2 = 4 * (n / d) ∧
    (Nat.Coprime a b → Nat.gcd d (n / d) ∣ 3) := by
  intro d k
  have hn : 1 ≤ n := by
    have : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a (by omega)
    omega
  have hd_pos : 0 < d := by dsimp [d]; omega
  have hq_eq : a ^ 2 + b ^ 2 - a * b = n / d := by
    have hmul : d * (a ^ 2 + b ^ 2 - a * b) = n := by
      rw [← heq]
      dsimp [d]
      have hsub : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith
      zify [hsub]
      ring
    rw [← hmul, Nat.mul_div_right _ hd_pos]
  have hd_dvd : d ∣ n := by
    refine ⟨a ^ 2 + b ^ 2 - a * b, ?_⟩
    rw [← heq]
    dsimp [d]
    have hsub : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith
    zify [hsub]
    ring
  have hlt1 : n < d ^ 3 := by
    dsimp [d]
    calc
      n = a ^ 3 + b ^ 3 := heq.symm
      _ < a ^ 3 + b ^ 3 + 3 * a * b * (a + b) := by
        have hb0 : 0 < b := by omega
        have : 0 < 3 * a * b * (a + b) := by positivity
        omega
      _ = (a + b) ^ 3 := by ring
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hconic : d ^ 2 + 3 * k ^ 2 = 4 * (n / d) := by
    rw [← hq_eq]
    have hb_eq : b = a + k := by dsimp [k]; omega
    have hsub : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith
    dsimp [d]
    zify [hsub]
    have hb_z : (b : ℤ) = (a : ℤ) + (k : ℤ) := by exact_mod_cast hb_eq
    rw [hb_z]
    ring
  have hlt2 : d ^ 3 < 4 * n := by
    have hmul : d * (d ^ 2 + 3 * k ^ 2) = 4 * n := by
      rw [hconic]
      have := Nat.mul_div_cancel' hd_dvd
      calc
        d * (4 * (n / d)) = 4 * (d * (n / d)) := by ring
        _ = 4 * n := by rw [this]
    have : 0 < 3 * d * k ^ 2 := by positivity
    nlinarith
  have hcop : Nat.Coprime a b → Nat.gcd d (n / d) ∣ 3 := by
    intro hab_cop
    set g := Nat.gcd d (n / d)
    have hgd : g ∣ a + b := Nat.gcd_dvd_left d (n / d)
    have hgq : g ∣ n / d := Nat.gcd_dvd_right d (n / d)
    have h3ab : g ∣ 3 * a * b := by
      have hrel : 3 * a * b + n / d = (a + b) ^ 2 := by
        rw [← hq_eq]
        have hsub : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith
        zify [hsub]
        ring
      have hgd2 : g ∣ (a + b) ^ 2 := dvd_trans hgd (dvd_pow_self _ (by decide))
      exact (Nat.dvd_add_left hgq).mp (hrel ▸ hgd2)
    have hg_cop_a : Nat.Coprime g a := by
      refine Nat.coprime_of_dvd fun p hp hpg hpa => ?_
      have hpb : p ∣ b := (Nat.dvd_add_right hpa).mp (dvd_trans hpg hgd)
      exact hp.not_dvd_one (hab_cop ▸ Nat.dvd_gcd hpa hpb)
    have hg_cop_b : Nat.Coprime g b := by
      refine Nat.coprime_of_dvd fun p hp hpg hpb => ?_
      have hpa : p ∣ a := (Nat.dvd_add_left hpb).mp (dvd_trans hpg hgd)
      exact hp.not_dvd_one (hab_cop ▸ Nat.dvd_gcd hpa hpb)
    have h3a : g ∣ 3 * a := hg_cop_b.dvd_of_dvd_mul_right h3ab
    exact hg_cop_a.dvd_of_dvd_mul_right h3a
  exact ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, hlt1, hlt2, hk_pos, hconic, hcop⟩

private theorem sum_cubes_inj_of_sum_eq {n a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 0 < a₁) (h₁ : a₁ < b₁) (heq₁ : a₁ ^ 3 + b₁ ^ 3 = n)
    (ha₂ : 0 < a₂) (h₂ : a₂ < b₂) (heq₂ : a₂ ^ 3 + b₂ ^ 3 = n)
    (hsum : a₁ + b₁ = a₂ + b₂) : a₁ = a₂ := by
  have hd₁ := (sum_cubes_conic_data ha₁ h₁ heq₁).2.2.2.2.1
  have hd₂ := (sum_cubes_conic_data ha₂ h₂ heq₂).2.2.2.2.1
  rw [hsum] at hd₁
  have hk_sq : (b₁ - a₁) ^ 2 = (b₂ - a₂) ^ 2 := by omega
  have hk_eq : b₁ - a₁ = b₂ - a₂ := by
    nlinarith
  omega

/-- Primitive conic divisors of `n`: divisors `d` with `n < d^3 < 4*n`, both `d` and `n/d`
having at least 2 prime factors (with multiplicity), `gcd(d, n/d) ∣ 3`, and
`d^2 + 3*k^2 = 4*(n/d)` for some `k ≥ 1`. -/
def H1 : Prop :=
  ∃ C K N : ℕ, ∀ n : ℕ, N ≤ n →
    (n.divisors.filter fun d =>
      n < d ^ 3 ∧ d ^ 3 < 4 * n ∧
      2 ≤ d.primeFactorsList.length ∧ 2 ≤ (n / d).primeFactorsList.length ∧
      Nat.gcd d (n / d) ∣ 3 ∧
      ∃ k : ℕ, 1 ≤ k ∧ d ^ 2 + 3 * k ^ 2 = 4 * (n / d)).card ≤
      K * (Nat.log 2 n) ^ C

/-- Imprimitive conic divisors of `n`: divisors `d` with `n < d^3 < 4*n`, a common factor `g ≥ 2`
with `g^3 ∣ n`, `g ∣ d`, and `g^2 ∣ n/d`, and `d^2 + 3*k^2 = 4*(n/d)` for some `k ≥ 1`.
Note that this set is empty for all cubefree `n`. -/
def H2 : Prop :=
  ∃ C K N : ℕ, ∀ n : ℕ, N ≤ n →
    (n.divisors.filter fun d =>
      n < d ^ 3 ∧ d ^ 3 < 4 * n ∧
      (∃ g : ℕ, 2 ≤ g ∧ g ^ 3 ∣ n ∧ g ∣ d ∧ g ^ 2 ∣ n / d) ∧
      ∃ k : ℕ, 1 ≤ k ∧ d ^ 2 + 3 * k ^ 2 = 4 * (n / d)).card ≤
      K * (Nat.log 2 n) ^ C

theorem main : H1 → H2 → OMA.R_Erdos829_erdos_829_R1.H2 := by
  intro h1 h2
  obtain ⟨C₁, K₁, N₁, hb₁⟩ := h1
  obtain ⟨C₂, K₂, N₂, hb₂⟩ := h2
  let C := max (max C₁ C₂) 2
  refine ⟨C, 2 * K₁ + 2 * K₂ + 11, max (max N₁ N₂) 2, ?_⟩
  intro n hn
  have hN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hN₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have htwo : 2 ≤ n := le_trans (le_max_right _ _) hn
  set L := Nat.log 2 n
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by simpa using htwo)
  have hLpow1 : 1 ≤ L ^ C := Nat.one_le_pow C L (by omega)
  have hLpowC₁ : L ^ C₁ ≤ L ^ C := Nat.pow_le_pow_right hL (le_trans (le_max_left _ _) (le_max_left _ _))
  have hLpowC₂ : L ^ C₂ ≤ L ^ C := Nat.pow_le_pow_right hL (le_trans (le_max_right _ _) (le_max_left _ _))
  let A := (Finset.range (n + 1)).filter fun a => ∃ b : ℕ, a ^ 3 + b ^ 3 = n
  let S_strict := (Finset.range (n + 1)).filter fun a => ∃ b : ℕ, 0 < a ∧ a < b ∧ a ^ 3 + b ^ 3 = n
  let S_cop := (Finset.range (n + 1)).filter fun a =>
    ∃ b : ℕ, 0 < a ∧ a < b ∧ Nat.Coprime a b ∧ a ^ 3 + b ^ 3 = n
  let S_imp := (Finset.range (n + 1)).filter fun a =>
    ∃ b : ℕ, 0 < a ∧ a < b ∧ 2 ≤ Nat.gcd a b ∧ a ^ 3 + b ^ 3 = n
  let D_small_d := n.divisors.filter fun d => d.primeFactorsList.length ≤ 1
  let D_small_q := n.divisors.filter fun d => (n / d).primeFactorsList.length ≤ 1
  let D_prim := n.divisors.filter fun d =>
    n < d ^ 3 ∧ d ^ 3 < 4 * n ∧
    2 ≤ d.primeFactorsList.length ∧ 2 ≤ (n / d).primeFactorsList.length ∧
    Nat.gcd d (n / d) ∣ 3 ∧
    ∃ k : ℕ, 1 ≤ k ∧ d ^ 2 + 3 * k ^ 2 = 4 * (n / d)
  let D_imp := n.divisors.filter fun d =>
    n < d ^ 3 ∧ d ^ 3 < 4 * n ∧
    (∃ g : ℕ, 2 ≤ g ∧ g ^ 3 ∣ n ∧ g ∣ d ∧ g ^ 2 ∣ n / d) ∧
    ∃ k : ℕ, 1 ≤ k ∧ d ^ 2 + 3 * k ^ 2 = 4 * (n / d)
  -- Bound S_cop by D_small_d ∪ D_small_q ∪ D_prim
  have hS_cop_bound : S_cop.card ≤ D_small_d.card + D_small_q.card + D_prim.card := by
    have hchoose : ∀ a ∈ S_cop, ∃ b : ℕ, 0 < a ∧ a < b ∧ Nat.Coprime a b ∧ a ^ 3 + b ^ 3 = n :=
      fun _ ha => (Finset.mem_filter.mp ha).2
    choose! b hb using hchoose
    have hi : S_cop.card ≤ (D_small_d ∪ D_small_q ∪ D_prim).card := by
      apply Finset.card_le_card_of_injOn (fun a => a + b a)
      · intro a ha
        obtain ⟨ha0, hab, hcop, heq⟩ := hb a ha
        obtain ⟨hd_mem, hlt1, hlt2, hk_pos, hconic, hgcd⟩ := sum_cubes_conic_data ha0 hab heq
        by_cases h1len : (a + b a).primeFactorsList.length ≤ 1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd_mem, h1len⟩))
        · by_cases h2len : (n / (a + b a)).primeFactorsList.length ≤ 1
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd_mem, h2len⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨hd_mem, hlt1, hlt2, by dsimp only; omega, by dsimp only; omega, hgcd hcop, b a - a, hk_pos, hconic⟩)
      · intro a₁ ha₁ a₂ ha₂ heq_sum
        obtain ⟨h1a, h1ab, _, h1eq⟩ := hb a₁ ha₁
        obtain ⟨h2a, h2ab, _, h2eq⟩ := hb a₂ ha₂
        exact sum_cubes_inj_of_sum_eq h1a h1ab h1eq h2a h2ab h2eq heq_sum
    calc
      S_cop.card ≤ (D_small_d ∪ D_small_q ∪ D_prim).card := hi
      _ ≤ (D_small_d ∪ D_small_q).card + D_prim.card := Finset.card_union_le _ _
      _ ≤ D_small_d.card + D_small_q.card + D_prim.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
  -- Bound S_imp by D_imp
  have hS_imp_bound : S_imp.card ≤ D_imp.card := by
    have hchoose : ∀ a ∈ S_imp, ∃ b : ℕ, 0 < a ∧ a < b ∧ 2 ≤ Nat.gcd a b ∧ a ^ 3 + b ^ 3 = n :=
      fun _ ha => (Finset.mem_filter.mp ha).2
    choose! b hb using hchoose
    apply Finset.card_le_card_of_injOn (fun a => a + b a)
    · intro a ha
      obtain ⟨ha0, hab, hg2, heq⟩ := hb a ha
      obtain ⟨hd_mem, hlt1, hlt2, hk_pos, hconic, _⟩ := sum_cubes_conic_data ha0 hab heq
      set g := Nat.gcd a (b a)
      obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a (b a)
      obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a (b a)
      have hgd : g ∣ a + b a := ⟨a' + b', by
        calc
          a + b a = g * a' + g * b' := congrArg₂ (· + ·) ha' hb'
          _ = g * (a' + b') := by ring⟩
      have hd_pos : 0 < a + b a := by omega
      have hq_eq : n / (a + b a) = a ^ 2 + b a ^ 2 - a * b a := by
        have hmul : (a + b a) * (a ^ 2 + b a ^ 2 - a * b a) = n := by
          rw [← heq]
          have hsub : a * b a ≤ a ^ 2 + b a ^ 2 := by nlinarith
          zify [hsub]
          ring
        rw [← hmul, Nat.mul_div_right _ hd_pos]
      have hg2q : g ^ 2 ∣ n / (a + b a) := by
        rw [hq_eq]
        have hsub : a' * b' ≤ a' ^ 2 + b' ^ 2 := by nlinarith
        refine ⟨a' ^ 2 + b' ^ 2 - a' * b', ?_⟩
        have hsub2 : a * b a ≤ a ^ 2 + b a ^ 2 := by nlinarith
        zify [hsub, hsub2]
        rw [show (a : ℤ) = g * a' by exact_mod_cast ha', show (b a : ℤ) = g * b' by exact_mod_cast hb']
        ring
      have hg3n : g ^ 3 ∣ n := by
        refine ⟨a' ^ 3 + b' ^ 3, ?_⟩
        calc
          n = a ^ 3 + (b a) ^ 3 := heq.symm
          _ = (g * a') ^ 3 + (g * b') ^ 3 := by
            rw [← ha', ← hb']
          _ = g ^ 3 * (a' ^ 3 + b' ^ 3) := by ring
      exact Finset.mem_filter.mpr
        ⟨hd_mem, hlt1, hlt2, ⟨g, hg2, hg3n, hgd, hg2q⟩, b a - a, hk_pos, hconic⟩
    · intro a₁ ha₁ a₂ ha₂ heq_sum
      obtain ⟨h1a, h1ab, _, h1eq⟩ := hb a₁ ha₁
      obtain ⟨h2a, h2ab, _, h2eq⟩ := hb a₂ ha₂
      exact sum_cubes_inj_of_sum_eq h1a h1ab h1eq h2a h2ab h2eq heq_sum
  -- Bound S_strict by S_cop + S_imp
  have hS_strict_bound : S_strict.card ≤ S_cop.card + S_imp.card := by
    have hsub : S_strict ⊆ S_cop ∪ S_imp := by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨ha_r, b, ha0, hab, heq⟩ := ha
      by_cases hg : Nat.gcd a b = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha_r, b, ha0, hab, hg, heq⟩)
      · have hg0 : Nat.gcd a b ≠ 0 := by intro h0; exact ha0.ne' (Nat.eq_zero_of_gcd_eq_zero_left h0)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha_r, b, ha0, hab, by omega, heq⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Bound A by 2 * S_strict + 3
  have hA_bound : A.card ≤ 2 * S_strict.card + 3 := by
    let S_gt := (Finset.range (n + 1)).filter fun a => ∃ b : ℕ, 0 < b ∧ b < a ∧ a ^ 3 + b ^ 3 = n
    let S_eq := (Finset.range (n + 1)).filter fun a => 2 * a ^ 3 = n
    let S_b0 := (Finset.range (n + 1)).filter fun a => a ^ 3 = n
    have hsub : A ⊆ insert 0 (S_eq ∪ S_b0 ∪ S_strict ∪ S_gt) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨ha_r, b, heq⟩ := ha
      by_cases ha0 : a = 0
      · simp [ha0]
      · apply Finset.mem_insert_of_mem
        by_cases hb0 : b = 0
        · rw [hb0] at heq
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨ha_r, by simpa using heq⟩)))
        · rcases lt_trichotomy a b with hlt | heq_ab | hgt
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨ha_r, b, by omega, hlt, heq⟩))
          · subst heq_ab
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨ha_r, by linarith⟩)))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨ha_r, b, by omega, hgt, heq⟩)
    have hgt_card : S_gt.card ≤ S_strict.card := by
      have hchoose : ∀ a ∈ S_gt, ∃ b : ℕ, 0 < b ∧ b < a ∧ a ^ 3 + b ^ 3 = n :=
        fun _ ha => (Finset.mem_filter.mp ha).2
      choose! b hb using hchoose
      apply Finset.card_le_card_of_injOn b
      · intro a ha
        obtain ⟨hb0, hba, heq⟩ := hb a ha
        have hb3 : b a ≤ (b a) ^ 3 := Nat.le_self_pow (by decide) (b a)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), a, hb0, hba, by omega⟩
      · intro a₁ ha₁ a₂ ha₂ heq_b
        obtain ⟨_, _, h1eq⟩ := hb a₁ ha₁
        obtain ⟨_, _, h2eq⟩ := hb a₂ ha₂
        rw [heq_b] at h1eq
        have hcube : a₁ ^ 3 = a₂ ^ 3 := by omega
        exact Nat.pow_left_injective (by decide : 3 ≠ 0) hcube
    have hSeq_card : S_eq.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a₁ ha₁ a₂ ha₂
      rw [Finset.mem_filter] at ha₁ ha₂
      have hcube : a₁ ^ 3 = a₂ ^ 3 := by omega
      exact Nat.pow_left_injective (by decide : 3 ≠ 0) hcube
    have hSb0_card : S_b0.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a₁ ha₁ a₂ ha₂
      rw [Finset.mem_filter] at ha₁ ha₂
      exact Nat.pow_left_injective (by decide : 3 ≠ 0) (ha₁.2.trans ha₂.2.symm)
    calc
      A.card ≤ (insert 0 (S_eq ∪ S_b0 ∪ S_strict ∪ S_gt)).card := Finset.card_le_card hsub
      _ ≤ 1 + (S_eq ∪ S_b0 ∪ S_strict ∪ S_gt).card := by
        have := Finset.card_insert_le 0 (S_eq ∪ S_b0 ∪ S_strict ∪ S_gt); omega
      _ ≤ 1 + ((S_eq ∪ S_b0 ∪ S_strict).card + S_gt.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) 1
      _ ≤ 1 + ((S_eq ∪ S_b0).card + S_strict.card + S_gt.card) := by
        have := Finset.card_union_le (S_eq ∪ S_b0) S_strict; omega
      _ ≤ 1 + (S_eq.card + S_b0.card + S_strict.card + S_gt.card) := by
        have := Finset.card_union_le S_eq S_b0; omega
      _ ≤ 2 * S_strict.card + 3 := by omega
  have hsd : D_small_d.card ≤ 2 * L := by
    have hcard : D_small_d.card ≤ (L + 1) ^ 1 := card_divisors_length_le n 1 htwo
    rw [pow_one] at hcard
    omega
  have hsq : D_small_q.card ≤ 2 * L := by
    have hcard : D_small_q.card ≤ (L + 1) ^ 1 := card_divisors_cofactor_length_le n 1 htwo
    rw [pow_one] at hcard
    omega
  have hp : D_prim.card ≤ K₁ * L ^ C :=
    (hb₁ n hN₁).trans (Nat.mul_le_mul_left K₁ hLpowC₁)
  have hi : D_imp.card ≤ K₂ * L ^ C :=
    (hb₂ n hN₂).trans (Nat.mul_le_mul_left K₂ hLpowC₂)
  have hL_le : L ≤ L ^ C := by
    calc
      L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ C := Nat.pow_le_pow_right hL (by omega)
  calc
    A.card ≤ 2 * S_strict.card + 3 := hA_bound
    _ ≤ 2 * (S_cop.card + S_imp.card) + 3 := by omega
    _ ≤ 2 * (D_small_d.card + D_small_q.card + D_prim.card + D_imp.card) + 3 := by omega
    _ ≤ 2 * (2 * L + 2 * L + K₁ * L ^ C + K₂ * L ^ C) + 3 := by omega
    _ ≤ 2 * (2 * L ^ C + 2 * L ^ C + K₁ * L ^ C + K₂ * L ^ C) + 3 * L ^ C := by omega
    _ = (2 * K₁ + 2 * K₂ + 11) * L ^ C := by ring

end OMA.R_Erdos829_erdos_829_R1_H2_R2
