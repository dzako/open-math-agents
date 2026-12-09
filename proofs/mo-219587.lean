import OMAStatements.S_mo_219587
import Mathlib

open Filter Topology

namespace P219587

open OMA.S_mo_219587 (sigmaA beta gamma)

/-! ## basic bounds -/

lemma sigma_le (a : ℝ) (n : ℕ) (α : ℝ) : sigmaA a n α ≤ n.divisors.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

lemma beta_le (n : ℕ) (α : ℝ) : beta n α ≤ n.divisors.card := by
  unfold beta
  rcases Set.eq_empty_or_nonempty {k : ℕ | ∃ a : ℝ, 1 < a ∧ a < (n : ℝ) - (n : ℝ) ^ (1 / α) ∧
      k = sigmaA a n α} with h | h
  · rw [h, csSup_empty]; exact bot_le
  · apply csSup_le h
    rintro k ⟨a, -, -, rfl⟩
    exact sigma_le a n α

lemma beta_ge (n : ℕ) (α a : ℝ) (h1 : 1 < a) (h2 : a < (n : ℝ) - (n : ℝ) ^ (1 / α)) :
    sigmaA a n α ≤ beta n α := by
  unfold beta
  apply le_csSup
  · refine ⟨n.divisors.card, ?_⟩
    rintro k ⟨a, -, -, rfl⟩
    exact sigma_le a n α
  · exact ⟨a, h1, h2, rfl⟩

lemma gamma_le (N : ℕ) (α : ℝ) (B : ℕ) (h : ∀ n < N, n.divisors.card ≤ B) : gamma N α ≤ B := by
  unfold gamma
  apply Finset.sup_le
  intro n hn
  exact (beta_le n α).trans (h n (Finset.mem_range.1 hn))

lemma gamma_ge (N n : ℕ) (hn : n < N) (α : ℝ) : beta n α ≤ gamma N α := by
  unfold gamma
  exact Finset.le_sup (f := fun n => beta n α) (Finset.mem_range.2 hn)

/-! ## divisor bound -/

lemma log_card_divisors (n : ℕ) (hn : n ≠ 0) (y : ℝ) (hy : 1 < y) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ p ∈ n.primeFactors, (n.factorization p : ℝ) + 1 ≤ B) :
    Real.log (n.divisors.card) ≤ Real.log n * Real.log 2 / Real.log y + (y + 1) * Real.log B := by
  classical
  rw [Nat.card_divisors hn]
  push_cast
  rw [Real.log_prod (fun p _ => by positivity)]
  rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p : ℕ => (p : ℝ) < y)]
  have hly : 0 < Real.log y := Real.log_pos hy
  have hsmall : ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y), Real.log ((n.factorization p : ℝ) + 1)
      ≤ (y + 1) * Real.log B := by
    have hcard : ((n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card : ℝ) ≤ y + 1 := by
      have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) ⊆ Finset.range ⌈y⌉₊ := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_range]
        exact Nat.lt_ceil.2 hp.2
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      have h2 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
      have h3 : ((n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card : ℝ) ≤ ⌈y⌉₊ := by
        exact_mod_cast this
      linarith
    calc ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y), Real.log ((n.factorization p : ℝ) + 1)
        ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y), Real.log B := by
          apply Finset.sum_le_sum
          intro p hp
          exact Real.log_le_log (by positivity) (hB p (Finset.mem_filter.1 hp).1)
      _ = ((n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card : ℝ) * Real.log B := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (y + 1) * Real.log B :=
          mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hB1)
  have hlarge : ∑ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < y), Real.log ((n.factorization p : ℝ) + 1)
      ≤ Real.log n * Real.log 2 / Real.log y := by
    have hlogn : Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    calc ∑ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < y), Real.log ((n.factorization p : ℝ) + 1)
        ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < y),
            (n.factorization p : ℝ) * Real.log p * (Real.log 2 / Real.log y) := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_filter] at hp
          have hpy : y ≤ p := not_lt.1 hp.2
          have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by linarith) hpy
          have h1 : Real.log ((n.factorization p : ℝ) + 1) ≤ (n.factorization p : ℝ) * Real.log 2 := by
            rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
            apply Real.log_le_log (by positivity)
            have : n.factorization p + 1 ≤ 2 ^ n.factorization p := Nat.lt_two_pow_self
            rw [Real.rpow_natCast]
            exact_mod_cast this
          have h2 : Real.log y ≤ Real.log p := Real.log_le_log (by linarith) hpy
          have h3 : (n.factorization p : ℝ) * Real.log 2 ≤
              (n.factorization p : ℝ) * Real.log p * (Real.log 2 / Real.log y) := by
            rw [mul_assoc]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            rw [mul_div_assoc', le_div_iff₀ hly]
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
            nlinarith
          linarith
      _ ≤ ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p * (Real.log 2 / Real.log y) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p hp _
          have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
          have := Real.log_nonneg this
          have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          positivity
      _ = Real.log n * Real.log 2 / Real.log y := by
          rw [← Finset.sum_mul, ← hlogn]; ring
  linarith

lemma fact_bound (n N : ℕ) (hn : n ≠ 0) (hnN : n ≤ N) (p : ℕ) (hp : p ∈ n.primeFactors) :
    (n.factorization p : ℝ) + 1 ≤ Real.log N / Real.log 2 + 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have h1 : 2 ^ n.factorization p ≤ N :=
    le_trans (Nat.pow_le_pow_left hpp.two_le _) (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hnN)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : (n.factorization p : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h1
  have : (n.factorization p : ℝ) ≤ Real.log N / Real.log 2 := by
    rw [le_div_iff₀ hl2]; exact h2
  linarith

/-! ## eventual inequalities in `L = log N` -/

lemma ev_sq_log (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 ≤ ε * x := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  simp only [one_mul, add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with x hx hx0
  rw [div_lt_iff₀ hx0] at hx
  linarith

lemma ev_log (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε * x := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [one_mul, add_zero, pow_one] at h
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with x hx hx0
  rw [div_lt_iff₀ hx0] at hx
  linarith

/-- the upper bound: `log d(n) ≤ 5 L / log L` for all `1 ≤ n ≤ N`, `N` large. -/
lemma upper_ev : ∀ᶠ L : ℝ in atTop, ∀ (N n : ℕ), Real.log N = L → n ≠ 0 → n ≤ N →
    Real.log (n.divisors.card) ≤ 5 * L / Real.log L := by
  have hLL : Tendsto (fun L : ℝ => Real.log L) atTop atTop := Real.tendsto_log_atTop
  filter_upwards [ev_sq_log (1 / 4) (by norm_num), hLL.eventually (ev_log 0.32 (by norm_num)),
    hLL.eventually (eventually_ge_atTop 3), eventually_ge_atTop 1] with L h1 h2 h3 h4
  intro N n hN hn hnN
  set LL := Real.log L with hLLdef
  have hL0 : 0 < L := by linarith
  have hLL0 : 0 < LL := by linarith
  set y := L / LL ^ 2 with hy
  have hy1 : 4 ≤ y := by
    rw [hy, le_div_iff₀ (by positivity)]
    linarith
  have hlogy : Real.log y = LL - 2 * Real.log LL := by
    rw [hy, Real.log_div hL0.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hlogy' : 0.36 * LL ≤ Real.log y := by rw [hlogy]; linarith
  have hlogn : Real.log n ≤ L := by
    rw [← hN]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (by exact_mod_cast hnN)
  have hlogn0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hl2 : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B := 3 * L with hB
  have hBL : Real.log N / Real.log 2 + 1 ≤ B := by
    rw [hN, hB]
    have : L / Real.log 2 ≤ 2 * L := by
      have := Real.log_two_gt_d9
      rw [div_le_iff₀ hl20]; nlinarith
    linarith
  have key := log_card_divisors n hn y (by linarith) B (by linarith)
    (fun p hp => (fact_bound n N hn hnN p hp).trans hBL)
  have t1 : Real.log n * Real.log 2 / Real.log y ≤ 2 * L / LL := by
    rw [div_le_div_iff₀ (by linarith) hLL0]
    have : Real.log n * Real.log 2 ≤ L * 0.6932 := by nlinarith
    nlinarith
  have hlogB : Real.log B = Real.log 3 + LL := by
    rw [hB, Real.log_mul (by norm_num) hL0.ne']
  have hl3 : Real.log 3 ≤ LL := by
    have : Real.log 3 < 1.0987 := by
      have := Real.log_three_lt_d9; linarith
    linarith
  have t2 : (y + 1) * Real.log B ≤ 3 * L / LL := by
    rw [hlogB, le_div_iff₀ hLL0]
    have e1 : y * LL ^ 2 = L := by rw [hy]; field_simp
    nlinarith
  calc Real.log (n.divisors.card) ≤ Real.log n * Real.log 2 / Real.log y + (y + 1) * Real.log B := key
    _ ≤ 2 * L / LL + 3 * L / LL := add_le_add t1 t2
    _ = 5 * L / LL := by ring


/-! ## lower bound -/

lemma card_div_primorial (t : ℕ) : 2 ^ (Nat.primeCounting t) ≤ (primorial t).divisors.card := by
  rw [Nat.card_divisors (primorial_ne_zero t), primeFactors_primorial,
    ← Nat.primesLE_card_eq_primeCounting, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have hpp := (Nat.mem_primesLE.1 hp).2
  have : 1 ≤ (primorial t).factorization p :=
    (Nat.Prime.dvd_iff_one_le_factorization hpp (primorial_ne_zero t)).1
      ((Nat.Prime.dvd_primorial_iff hpp).2 (Nat.mem_primesLE.1 hp).1)
  omega

lemma pi_lower (t : ℕ) :
    (t : ℝ) * Real.log 2 - Real.log ((t : ℝ) + 1) ≤ (Nat.primeCounting t : ℝ) * Real.log t := by
  have h1 := Chebyshev.psi_le_primeCounting_mul_log t
  rw [Chebyshev.psi_eq_log_lcmUpto] at h1
  have h2 := Chebyshev.two_pow_le_mul_lcmUpto t
  have hl : (0 : ℝ) < Nat.lcmUpto t := by exact_mod_cast Nat.lcmUpto_pos t
  have h3 : (t : ℝ) * Real.log 2 ≤ Real.log ((t : ℝ) + 1) + Real.log (Nat.lcmUpto t) := by
    rw [← Real.log_mul (by positivity) hl.ne', ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h2
  linarith

lemma beta_big (α : ℝ) (hα : 2 ≤ α) (m : ℕ) (hm : 2 ≤ m) :
    m.divisors.card - 1 ≤ beta (m ^ ⌈α⌉₊) α := by
  set K := ⌈α⌉₊ with hKdef
  have hK : α ≤ K := Nat.le_ceil α
  have hK2 : 2 ≤ K := by
    have : (2 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  set n := m ^ K with hn
  have hn4 : 4 ≤ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      _ ≤ m ^ K := Nat.pow_le_pow_right (by omega) hK2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hα0 : 0 < α := by linarith
  have hroot : (m : ℝ) ≤ (n : ℝ) ^ (1 / α) := by
    have e : (n : ℝ) ^ (1 / α) = (m : ℝ) ^ ((K : ℝ) * (1 / α)) := by
      rw [hn, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    rw [e]
    calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ ((K : ℝ) * (1 / α)) := by
          apply Real.rpow_le_rpow_of_exponent_le hm1
          rw [mul_one_div, le_div_iff₀ hα0]; linarith
  have hsq : (n : ℝ) ^ (1 / α) ≤ (n : ℝ) / 2 := by
    have h1 : (n : ℝ) ^ (1 / α) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hn1
      rw [div_le_div_iff₀ hα0 (by norm_num)]; linarith
    have h2 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hs0 : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hs2 : 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
    nlinarith
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hcond : (3 / 2 : ℝ) < (n : ℝ) - (n : ℝ) ^ (1 / α) := by linarith
  have hsig : m.divisors.card - 1 ≤ sigmaA (3 / 2) n α := by
    rw [← Finset.card_erase_of_mem (Nat.one_mem_divisors.2 (by omega))]
    apply Finset.card_le_card
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨hd1, hdm, -⟩ := hd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hdm; omega
    have hd2 : 2 ≤ d := by omega
    have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdm
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨dvd_trans hdm (dvd_pow_self m (by omega)), by omega⟩, ?_, ?_⟩
    · have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    · have : (d : ℝ) ≤ m := by exact_mod_cast hdle
      linarith
  exact hsig.trans (beta_ge n α (3 / 2) (by norm_num) hcond)

/-- `π t ≥ t log 2 / (2 log t)` for large `t`. -/
lemma pi_ev : ∃ T0 : ℕ, ∀ t : ℕ, T0 ≤ t →
    (t : ℝ) * Real.log 2 / 2 ≤ (Nat.primeCounting t : ℝ) * Real.log t := by
  have hev : ∀ᶠ x : ℝ in atTop, Real.log (x + 1) ≤ x * Real.log 2 / 2 := by
    have h1 := (tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually (ev_log 0.3 (by norm_num))
    filter_upwards [h1, eventually_ge_atTop 20] with x hx hx20
    have := Real.log_two_gt_d9
    simp only [id] at hx
    nlinarith
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  refine ⟨⌈X⌉₊, fun t ht => ?_⟩
  have htX : X ≤ t := (Nat.ceil_le.1 ht)
  have := hX t htX
  have := pi_lower t
  linarith

end P219587

theorem OMA.solution : type_of% @OMA.S_mo_219587.main := by
  intro α hα
  set K := ⌈α⌉₊ with hKdef
  have hK2 : 2 ≤ K := by
    have : α ≤ K := Nat.le_ceil α
    have : (2 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  obtain ⟨T0, hT0⟩ := P219587.pi_ev
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  set D := 2 * (K : ℝ) * Real.log 4 with hD
  have hDpos : 0 < D := by rw [hD, hl4]; positivity
  have hD1 : 1 ≤ D := by
    have := Real.log_two_gt_d9
    rw [hD, hl4]; nlinarith
  refine ⟨Real.log 2 / (32 * K), 5, by positivity, by norm_num, ?_⟩
  have hLL : Tendsto (fun L : ℝ => Real.log L) atTop atTop := Real.tendsto_log_atTop
  have evL : ∀ᶠ L : ℝ in atTop,
      ((T0 : ℝ) + 2 ≤ L / D ∧ 4 ≤ L / D ∧ 1 ≤ Real.log L ∧ 32 * K * Real.log L ≤ L ∧ 1 ≤ L) ∧
      (∀ (N n : ℕ), Real.log N = L → n ≠ 0 → n ≤ N →
        Real.log (n.divisors.card) ≤ 5 * L / Real.log L) := by
    have e1 : ∀ᶠ L : ℝ in atTop, ((T0 : ℝ) + 2) * D ≤ L := eventually_ge_atTop _
    have e2 : ∀ᶠ L : ℝ in atTop, 4 * D ≤ L := eventually_ge_atTop _
    have e3 := hLL.eventually (eventually_ge_atTop (1 : ℝ))
    have e4 : ∀ᶠ L : ℝ in atTop, Real.log L ≤ 1 / (32 * K) * L :=
      P219587.ev_log _ (by positivity)
    filter_upwards [e1, e2, e3, e4, P219587.upper_ev, eventually_ge_atTop (1 : ℝ)]
      with L h1 h2 h3 h4 h5 h6
    refine ⟨⟨by rw [le_div_iff₀ hDpos]; linarith, by rw [le_div_iff₀ hDpos]; linarith, h3, ?_, h6⟩, h5⟩
    have : 32 * (K : ℝ) * (1 / (32 * K) * L) = L := by field_simp
    have hK0 : (0 : ℝ) < 32 * K := by positivity
    nlinarith
  have hNt : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hNt.eventually evL)
  refine ⟨max N₁ 2, fun N hN => ?_⟩
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, hU⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  set L := Real.log N with hLdef
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLL0 : 0 < Real.log L := by linarith
  have hL0 : 0 < L := by linarith
  constructor
  · -- lower bound
    set x := L / D with hx
    set t := ⌊x⌋₊ with ht
    have ht1 : x - 1 < t := Nat.sub_one_lt_floor x
    have ht2 : (t : ℝ) ≤ x := Nat.floor_le (by linarith)
    have htT0 : T0 ≤ t := by
      have : (T0 : ℝ) < t := by linarith
      exact_mod_cast this.le
    have ht2' : 2 ≤ t := by
      have : (2 : ℝ) < t := by linarith
      exact_mod_cast this.le
    have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2'
    have hpi := hT0 t htT0
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have hxL : x ≤ L := by rw [hx, div_le_iff₀ hDpos]; nlinarith
    have hlogtL : Real.log t ≤ Real.log L := Real.log_le_log (by linarith) (by linarith)
    set P := (Nat.primeCounting t : ℝ) with hP
    have hP0 : 0 ≤ P := Nat.cast_nonneg _
    have hPL : L / (16 * K) ≤ P * Real.log L := by
      have h1 : (t : ℝ) * Real.log 2 / 2 ≤ P * Real.log L :=
        hpi.trans (mul_le_mul_of_nonneg_left hlogtL hP0)
      have h2 : x / 2 ≤ t := by linarith
      have h3 : x * Real.log 2 = L / (4 * K) := by
        rw [hx, hD, hl4]; field_simp; ring
      have h4 : x / 2 * Real.log 2 / 2 ≤ (t : ℝ) * Real.log 2 / 2 := by
        have := mul_le_mul_of_nonneg_right h2 hl2.le
        linarith
      have h5 : x / 2 * Real.log 2 / 2 = L / (16 * K) := by
        rw [show x / 2 * Real.log 2 / 2 = x * Real.log 2 / 4 by ring, h3]; field_simp; ring
      linarith
    -- the witness
    set m := primorial t with hm
    have hm2 : 2 ≤ m := by
      have := primorial_mono ht2'
      rw [primorial_two] at this; exact this
    set n := m ^ K with hn
    have hm4 : (m : ℝ) ≤ 4 ^ t := by exact_mod_cast primorial_le_four_pow t
    have hnN : n < N := by
      have h1 : (n : ℝ) ≤ (4 : ℝ) ^ (t * K) := by
        rw [hn, Nat.cast_pow, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hm4 K
      have h2 : (4 : ℝ) ^ (t * K) = Real.exp ((t * K : ℕ) * Real.log 4) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
      have h3 : ((t * K : ℕ) : ℝ) * Real.log 4 ≤ L / 2 := by
        push_cast
        have : (t : ℝ) * K * Real.log 4 ≤ x * K * Real.log 4 := by
          have := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
          have hK0 : (0 : ℝ) ≤ K := by positivity
          nlinarith
        have h5 : x * K * Real.log 4 = L / 2 := by rw [hx, hD]; field_simp
        linarith
      have h4 : (n : ℝ) < N := by
        calc (n : ℝ) ≤ Real.exp (L / 2) := by rw [h2] at h1; exact h1.trans (Real.exp_le_exp.2 h3)
          _ < Real.exp L := Real.exp_lt_exp.2 (by linarith)
          _ = N := by rw [hLdef, Real.exp_log hNpos]
      exact_mod_cast h4
    have hb : m.divisors.card - 1 ≤ OMA.S_mo_219587.beta n α := P219587.beta_big α hα m hm2
    have hg := P219587.gamma_ge N n hnN α
    have hd := P219587.card_div_primorial t
    have hnat : 2 ^ (Nat.primeCounting t) ≤ OMA.S_mo_219587.gamma N α + 1 := by
      rw [← hm] at hd
      omega
    have hreal : (2 : ℝ) ^ (Nat.primeCounting t) ≤ (OMA.S_mo_219587.gamma N α : ℝ) + 1 := by
      exact_mod_cast hnat
    have hPpos : 1 ≤ Nat.primeCounting t := by
      by_contra hc
      push Not at hc
      have : Nat.primeCounting t = 0 := by omega
      have hP00 : P = 0 := by rw [hP, this]; simp
      rw [hP00, zero_mul] at hPL
      have : 0 < L / (16 * K) := by positivity
      linarith
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (Nat.primeCounting t) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Nat.primeCounting t) := pow_le_pow_right₀ (by norm_num) hPpos
    have hhalf : (2 : ℝ) ^ (Nat.primeCounting t) / 2 ≤ (OMA.S_mo_219587.gamma N α : ℝ) := by
      linarith
    refine le_trans ?_ hhalf
    rw [Real.rpow_def_of_pos hNpos]
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_div (by positivity) (by norm_num),
      Real.log_pow]
    -- goal: L * (log 2 / (32 K) / log L) ≤ π * log 2 - log 2
    have hKpos : (0 : ℝ) < K := by positivity
    rw [show L * (Real.log 2 / (32 * K) / Real.log L) = Real.log 2 * (L / (32 * K) / Real.log L) by
      field_simp]
    rw [show (Nat.primeCounting t : ℝ) * Real.log 2 - Real.log 2 =
      Real.log 2 * ((Nat.primeCounting t : ℝ) - 1) by ring]
    apply mul_le_mul_of_nonneg_left _ hl2.le
    rw [div_le_iff₀ hLL0]
    have h32 : Real.log L ≤ L / (32 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
    have : L / (16 * K) = 2 * (L / (32 * K)) := by field_simp; ring
    nlinarith
  · -- upper bound
    have hb : ∀ n < N, n.divisors.card ≤ ⌊(N : ℝ) ^ ((5 : ℝ) / Real.log L)⌋₊ := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h0 | hn0
      · subst h0; simp
      · apply Nat.le_floor
        have h := hU N n rfl hn0.ne' hn.le
        have hd0 : (0 : ℝ) < n.divisors.card := by
          exact_mod_cast Finset.card_pos.2 (Nat.nonempty_divisors.2 hn0.ne')
        rw [Real.rpow_def_of_pos hNpos]
        calc (n.divisors.card : ℝ) = Real.exp (Real.log n.divisors.card) := (Real.exp_log hd0).symm
          _ ≤ Real.exp (Real.log N * (5 / Real.log L)) := by
              apply Real.exp_le_exp.2
              rw [show Real.log N * (5 / Real.log L) = 5 * L / Real.log L by rw [hLdef]; ring]
              exact h
    have := P219587.gamma_le N α _ hb
    calc (OMA.S_mo_219587.gamma N α : ℝ) ≤ (⌊(N : ℝ) ^ ((5 : ℝ) / Real.log L)⌋₊ : ℝ) := by
          exact_mod_cast this
      _ ≤ (N : ℝ) ^ ((5 : ℝ) / Real.log L) := Nat.floor_le (by positivity)
