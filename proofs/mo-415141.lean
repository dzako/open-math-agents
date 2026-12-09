import OMAStatements.S_mo_415141
import Mathlib

open Filter

namespace OMA.P_mo_415141

open OMA.S_mo_415141

theorem coeff_summand (n k : ℕ) (hkn : k ≤ n) :
    PowerSeries.coeff n (summand k) = term n k := by
  simp only [summand, term]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos hkn,
    PowerSeries.coeff_rescale, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk, show k + (n - k) = n by omega]
  ring

theorem term_nonneg (n k : ℕ) : 0 ≤ term n k := by
  have h : (2:ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold term
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (pow_nonneg (by linarith) _)

theorem term_pos (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < term n k := by
  have h : (2:ℝ)⁻¹ ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hc : (0:ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  unfold term
  exact mul_pos (mul_pos hc (by positivity)) (pow_pos (by linarith) _)

theorem tendsto_cutoff : Tendsto cutoff atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro T
  refine ⟨T * 2 ^ T + T, fun n hn => ?_⟩
  unfold cutoff
  exact Nat.le_findGreatest (le_trans (Nat.le_add_left _ _) hn)
    (le_trans (Nat.le_add_right _ _) hn)

theorem cutoff_spec (n : ℕ) (hn : 1 ≤ n) :
    cutoff n * 2 ^ (cutoff n) ≤ n ∧ cutoff n + 1 ≤ n ∧
      n < (cutoff n + 1) * 2 ^ (cutoff n + 1) := by
  have h1 : cutoff n * 2 ^ (cutoff n) ≤ n :=
    Nat.findGreatest_spec (P := fun k => k * 2 ^ k ≤ n) (m := 0) (Nat.zero_le n) (by simp)
  have h2 : cutoff n ≤ n := Nat.findGreatest_le n
  have h3 : cutoff n + 1 ≤ n := by
    rcases Nat.lt_or_ge (cutoff n) n with h | h
    · omega
    · exfalso
      have he : cutoff n = n := le_antisymm h2 h
      rw [he] at h1
      have h22 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      nlinarith
  refine ⟨h1, h3, ?_⟩
  by_contra hc
  exact Nat.findGreatest_is_greatest (P := fun k => k * 2 ^ k ≤ n) (Nat.lt_succ_self _) h3
    (not_lt.mp hc)

theorem up (n t k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) (htk : t + 1 ≤ k)
    (hn : n < (t + 1) * 2 ^ (t + 1)) :
    term n (k + 1) ≤ Real.exp 1 * (Real.exp (1 / 2) / 2) ^ (t + 1) * term n k := by
  obtain ⟨N, rfl⟩ : ∃ N, n = k + 1 + N := ⟨n - (k + 1), by omega⟩
  have hnat : (k + 1 + N).choose (k + 1) * 2 ^ (t + 2) ≤
      (k + 1 + N).choose k * 2 ^ (2 * k + 1) := by
    have hch := Nat.choose_succ_right_eq (k + 1 + N) k
    rw [show k + 1 + N - k = N + 1 by omega] at hch
    have hN : N + 1 ≤ (t + 1) * 2 ^ (t + 1) := le_trans (by omega) hn.le
    have hp : 2 ^ (t + 1) * 2 ^ (t + 2) ≤ 2 ^ (2 * k + 1) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (N + 1) * 2 ^ (t + 2) ≤ (k + 1) * 2 ^ (2 * k + 1) :=
      calc (N + 1) * 2 ^ (t + 2) ≤ ((t + 1) * 2 ^ (t + 1)) * 2 ^ (t + 2) :=
            Nat.mul_le_mul_right _ hN
        _ = (t + 1) * (2 ^ (t + 1) * 2 ^ (t + 2)) := by ring
        _ ≤ (k + 1) * 2 ^ (2 * k + 1) := Nat.mul_le_mul (by omega) hp
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
    calc (k + 1 + N).choose (k + 1) * 2 ^ (t + 2) * (k + 1)
        = (k + 1 + N).choose (k + 1) * (k + 1) * 2 ^ (t + 2) := by ring
      _ = (k + 1 + N).choose k * ((N + 1) * 2 ^ (t + 2)) := by rw [hch]; ring
      _ ≤ (k + 1 + N).choose k * ((k + 1) * 2 ^ (2 * k + 1)) := Nat.mul_le_mul_left _ h3
      _ = (k + 1 + N).choose k * 2 ^ (2 * k + 1) * (k + 1) := by ring
  have hnatR : ((k + 1 + N).choose (k + 1) : ℝ) * 2 ^ (t + 2) ≤
      ((k + 1 + N).choose k : ℝ) * 2 ^ (2 * k + 1) := by exact_mod_cast hnat
  have hNle : (N : ℝ) ≤ ((k + 1 + N : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k + 1 + N)
  have hnR : ((k + 1 + N : ℕ) : ℝ) ≤ ((t : ℝ) + 1) * 2 ^ k := by
    have : k + 1 + N ≤ (t + 1) * 2 ^ k :=
      le_trans hn.le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) htk))
    exact_mod_cast this
  have htpow : ((t : ℝ) + 1) ≤ 2 ^ (t + 1) := by
    have : t + 1 ≤ 2 ^ (t + 1) := (Nat.lt_two_pow_self).le
    exact_mod_cast this
  simp only [term]
  rw [show ((2:ℝ)⁻¹ ^ (k + 1)) ^ (k + 1) = ((2:ℝ)⁻¹ ^ k) ^ k * (2:ℝ)⁻¹ ^ (2 * k + 1) by ring,
    show k + 1 + N - (k + 1) = N by omega, show k + 1 + N - k = N + 1 by omega,
    show (2:ℝ)⁻¹ ^ (k + 1) = (2:ℝ)⁻¹ ^ k / 2 by rw [pow_succ]; ring]
  generalize hc1 : ((k + 1 + N).choose (k + 1) : ℝ) = c1 at hnatR ⊢
  generalize hc : ((k + 1 + N).choose k : ℝ) = c at hnatR ⊢
  have hc0 : 0 ≤ c := by rw [← hc]; exact Nat.cast_nonneg _
  have hc10 : 0 ≤ c1 := by rw [← hc1]; exact Nat.cast_nonneg _
  have p1 : (0:ℝ) ≤ (2:ℝ)⁻¹ ^ (t + 2) := by positivity
  have p2 : (0:ℝ) ≤ (2:ℝ)⁻¹ ^ (2 * k + 1) := by positivity
  have hh : c1 * (2:ℝ)⁻¹ ^ (2 * k + 1) ≤ c * (2:ℝ)⁻¹ ^ (t + 2) := by
    have e1 : (2:ℝ) ^ (t + 2) * (2:ℝ)⁻¹ ^ (t + 2) = 1 := by rw [← mul_pow]; norm_num
    have e2 : (2:ℝ) ^ (2 * k + 1) * (2:ℝ)⁻¹ ^ (2 * k + 1) = 1 := by rw [← mul_pow]; norm_num
    calc c1 * (2:ℝ)⁻¹ ^ (2 * k + 1)
        = (c1 * 2 ^ (t + 2)) * ((2:ℝ)⁻¹ ^ (t + 2) * (2:ℝ)⁻¹ ^ (2 * k + 1)) := by
          linear_combination (-(c1 * (2:ℝ)⁻¹ ^ (2 * k + 1))) * e1
      _ ≤ (c * 2 ^ (2 * k + 1)) * ((2:ℝ)⁻¹ ^ (t + 2) * (2:ℝ)⁻¹ ^ (2 * k + 1)) :=
          mul_le_mul_of_nonneg_right hnatR (mul_nonneg p1 p2)
      _ = c * (2:ℝ)⁻¹ ^ (t + 2) := by linear_combination (c * (2:ℝ)⁻¹ ^ (t + 2)) * e2
  have h2q : (2:ℝ) ^ k * (2:ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
  have hq_t : (2:ℝ)⁻¹ ^ k ≤ (2:ℝ)⁻¹ ^ (t + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) htk
  have hq1' : (2:ℝ)⁻¹ ^ k ≤ (2:ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
  have e3 : (2:ℝ) ^ (t + 1) * (2:ℝ)⁻¹ ^ (t + 1) = 1 := by rw [← mul_pow]; norm_num
  have p3 : (0:ℝ) < (2:ℝ)⁻¹ ^ (t + 1) := by positivity
  generalize hq : (2:ℝ)⁻¹ ^ k = q at h2q hq_t hq1' ⊢
  have hq0 : 0 < q := by rw [← hq]; positivity
  have hq1 : q ≤ 1 / 2 := by norm_num at hq1'; linarith
  have hnq : ((k + 1 + N : ℕ) : ℝ) * q ≤ t + 1 := by
    calc ((k + 1 + N : ℕ) : ℝ) * q ≤ ((t : ℝ) + 1) * 2 ^ k * q :=
          mul_le_mul_of_nonneg_right hnR hq0.le
      _ = t + 1 := by rw [mul_assoc, h2q, mul_one]
  have ht2 : ((t : ℝ) + 1) * (2:ℝ)⁻¹ ^ (t + 1) ≤ 1 := by
    nlinarith
  have hnq2 : ((k + 1 + N : ℕ) : ℝ) * q ^ 2 ≤ 1 := by
    calc ((k + 1 + N : ℕ) : ℝ) * q ^ 2 = (((k + 1 + N : ℕ) : ℝ) * q) * q := by ring
      _ ≤ ((t : ℝ) + 1) * (2:ℝ)⁻¹ ^ (t + 1) := mul_le_mul hnq hq_t hq0.le (by positivity)
      _ ≤ 1 := ht2
  have hx0 : 0 ≤ q / 2 + q ^ 2 := by positivity
  have hstep : 1 - q / 2 ≤ (1 - q) * Real.exp (q / 2 + q ^ 2) := by
    have h1 : 1 - q / 2 ≤ (1 - q) * (1 + (q / 2 + q ^ 2)) := by
      nlinarith [mul_nonneg (sq_nonneg q) (by linarith : (0:ℝ) ≤ 1 / 2 - q)]
    have h2 : 1 + (q / 2 + q ^ 2) ≤ Real.exp (q / 2 + q ^ 2) := by
      linarith [Real.add_one_le_exp (q / 2 + q ^ 2)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hpowN : (1 - q / 2) ^ N ≤ (1 - q) ^ N * Real.exp (N * (q / 2 + q ^ 2)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hstep N
  have hNx : (N : ℝ) * (q / 2 + q ^ 2) ≤ 1 + (((t + 1 : ℕ) : ℝ) * (1 / 2)) := by
    have : (N : ℝ) * (q / 2 + q ^ 2) ≤ ((k + 1 + N : ℕ) : ℝ) * (q / 2 + q ^ 2) :=
      mul_le_mul_of_nonneg_right hNle hx0
    have e4 : ((k + 1 + N : ℕ) : ℝ) * (q / 2 + q ^ 2) =
        ((k + 1 + N : ℕ) : ℝ) * q / 2 + ((k + 1 + N : ℕ) : ℝ) * q ^ 2 := by ring
    push_cast at this e4 hnq hnq2 ⊢
    linarith
  have hE : Real.exp (N * (q / 2 + q ^ 2)) ≤ Real.exp 1 * Real.exp (1 / 2) ^ (t + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 hNx
  have hX0 : 0 ≤ (1 - q) ^ N := pow_nonneg (by linarith) N
  have hP0 : 0 ≤ q ^ k := pow_nonneg hq0.le k
  have hE0 : 0 ≤ Real.exp 1 * Real.exp (1 / 2) ^ (t + 1) := by positivity
  calc c1 * (q ^ k * (2:ℝ)⁻¹ ^ (2 * k + 1)) * (1 - q / 2) ^ N
      ≤ c1 * (q ^ k * (2:ℝ)⁻¹ ^ (2 * k + 1)) *
          ((1 - q) ^ N * (Real.exp 1 * Real.exp (1 / 2) ^ (t + 1))) :=
        mul_le_mul_of_nonneg_left (hpowN.trans (mul_le_mul_of_nonneg_left hE hX0))
          (mul_nonneg hc10 (mul_nonneg hP0 p2))
    _ = (c1 * (2:ℝ)⁻¹ ^ (2 * k + 1)) *
          (q ^ k * (1 - q) ^ N * (Real.exp 1 * Real.exp (1 / 2) ^ (t + 1))) := by ring
    _ ≤ (c * (2:ℝ)⁻¹ ^ (t + 2)) *
          (q ^ k * (1 - q) ^ N * (Real.exp 1 * Real.exp (1 / 2) ^ (t + 1))) :=
        mul_le_mul_of_nonneg_right hh (mul_nonneg (mul_nonneg hP0 hX0) hE0)
    _ = (c * q ^ k * (1 - q) ^ N * (Real.exp 1 * (Real.exp (1 / 2) / 2) ^ (t + 1))) * (1 / 2) := by
        ring
    _ ≤ (c * q ^ k * (1 - q) ^ N * (Real.exp 1 * (Real.exp (1 / 2) / 2) ^ (t + 1))) * (1 - q) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (mul_nonneg (mul_nonneg hc0 hP0) hX0) (by positivity))
    _ = Real.exp 1 * (Real.exp (1 / 2) / 2) ^ (t + 1) * (c * q ^ k * (1 - q) ^ (N + 1)) := by
        ring

theorem down (n t k : ℕ) (hk1 : 1 ≤ k) (hkt : k + 1 ≤ t) (ht : t * 2 ^ t ≤ n) :
    term n k ≤ Real.exp 1 * (2 / Real.exp 1) ^ t * term n (k + 1) := by
  have htt : t ≤ t * 2 ^ t := Nat.le_mul_of_pos_right t (by positivity)
  obtain ⟨N, rfl⟩ : ∃ N, n = k + 1 + N := ⟨n - (k + 1), by omega⟩
  have hnat : (k + 1 + N).choose k * 2 ^ (2 * k + 1) ≤ 2 ^ t * (k + 1 + N).choose (k + 1) := by
    have hch := Nat.choose_succ_right_eq (k + 1 + N) k
    rw [show k + 1 + N - k = N + 1 by omega] at hch
    have h22 : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hM : 2 * t ≤ t * 2 ^ t := by
      calc 2 * t = t * 2 := by ring
        _ ≤ t * 2 ^ t := Nat.mul_le_mul_left t h22
    have hN2 : t * 2 ^ t ≤ 2 * (N + 1) := by
      generalize t * 2 ^ t = M at hM ht ⊢
      omega
    have h3 : (k + 1) * 2 ^ (2 * k + 1) ≤ 2 ^ t * (N + 1) := by
      have hp : 2 ^ (2 * k + 2) ≤ 2 ^ t * 2 ^ t := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 * ((k + 1) * 2 ^ (2 * k + 1)) ≤ 2 * (2 ^ t * (N + 1)) := by
        calc 2 * ((k + 1) * 2 ^ (2 * k + 1)) = (k + 1) * 2 ^ (2 * k + 2) := by ring
          _ ≤ t * (2 ^ t * 2 ^ t) := Nat.mul_le_mul (by omega) hp
          _ = 2 ^ t * (t * 2 ^ t) := by ring
          _ ≤ 2 ^ t * (2 * (N + 1)) := Nat.mul_le_mul_left _ hN2
          _ = 2 * (2 ^ t * (N + 1)) := by ring
      exact Nat.le_of_mul_le_mul_left this (by norm_num)
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
    calc (k + 1 + N).choose k * 2 ^ (2 * k + 1) * (k + 1)
        = (k + 1 + N).choose k * ((k + 1) * 2 ^ (2 * k + 1)) := by ring
      _ ≤ (k + 1 + N).choose k * (2 ^ t * (N + 1)) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ t * ((k + 1 + N).choose k * (N + 1)) := by ring
      _ = 2 ^ t * (k + 1 + N).choose (k + 1) * (k + 1) := by rw [← hch]; ring
  have hnatR : ((k + 1 + N).choose k : ℝ) * 2 ^ (2 * k + 1) ≤
      2 ^ t * ((k + 1 + N).choose (k + 1) : ℝ) := by exact_mod_cast hnat
  have hnR : (t : ℝ) * 2 ^ (k + 1) ≤ ((k + 1 + N : ℕ) : ℝ) := by
    have : t * 2 ^ (k + 1) ≤ k + 1 + N :=
      le_trans (Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by norm_num) hkt)) ht
    exact_mod_cast this
  have hk2 : (k : ℝ) ≤ 2 ^ k := by
    have : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
    exact_mod_cast this
  simp only [term]
  rw [show ((2:ℝ)⁻¹ ^ (k + 1)) ^ (k + 1) = ((2:ℝ)⁻¹ ^ k) ^ k * (2:ℝ)⁻¹ ^ (2 * k + 1) by ring,
    show k + 1 + N - (k + 1) = N by omega, show k + 1 + N - k = N + 1 by omega,
    show (2:ℝ)⁻¹ ^ (k + 1) = (2:ℝ)⁻¹ ^ k / 2 by rw [pow_succ]; ring]
  generalize hc1 : ((k + 1 + N).choose (k + 1) : ℝ) = c1 at hnatR ⊢
  generalize hc : ((k + 1 + N).choose k : ℝ) = c at hnatR ⊢
  have hc0 : 0 ≤ c := by rw [← hc]; exact Nat.cast_nonneg _
  have hc10 : 0 ≤ c1 := by rw [← hc1]; exact Nat.cast_nonneg _
  have p2 : (0:ℝ) ≤ (2:ℝ)⁻¹ ^ (2 * k + 1) := by positivity
  have hh : c ≤ 2 ^ t * c1 * (2:ℝ)⁻¹ ^ (2 * k + 1) := by
    have e2 : (2:ℝ) ^ (2 * k + 1) * (2:ℝ)⁻¹ ^ (2 * k + 1) = 1 := by rw [← mul_pow]; norm_num
    calc c = c * 2 ^ (2 * k + 1) * (2:ℝ)⁻¹ ^ (2 * k + 1) := by linear_combination (-c) * e2
      _ ≤ 2 ^ t * c1 * (2:ℝ)⁻¹ ^ (2 * k + 1) := mul_le_mul_of_nonneg_right hnatR p2
  have h2q : (2:ℝ) ^ k * (2:ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
  have hq1' : (2:ℝ)⁻¹ ^ k ≤ (2:ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
  generalize hq : (2:ℝ)⁻¹ ^ k = q at h2q hq1' ⊢
  have hq0 : 0 < q := by rw [← hq]; positivity
  have hq1 : q ≤ 1 / 2 := by norm_num at hq1'; linarith
  have hA : 2 * (t : ℝ) ≤ ((k + 1 + N : ℕ) : ℝ) * q := by
    calc 2 * (t : ℝ) = t * 2 ^ (k + 1) * q := by
          rw [pow_succ]; linear_combination (-(2 * (t : ℝ))) * h2q
      _ ≤ ((k + 1 + N : ℕ) : ℝ) * q := mul_le_mul_of_nonneg_right hnR hq0.le
  have hB : (k : ℝ) * q ≤ 1 := by
    calc (k : ℝ) * q ≤ 2 ^ k * q := mul_le_mul_of_nonneg_right hk2 hq0.le
      _ = 1 := h2q
  have hexp : ((N + 2 : ℕ) : ℝ) * -(q / 2) ≤ 1 + -(t : ℝ) := by
    have e5 : ((N + 2 : ℕ) : ℝ) * -(q / 2) =
        -((((k + 1 + N : ℕ) : ℝ) * q) - (k : ℝ) * q + q) / 2 := by push_cast; ring
    rw [e5]
    linarith
  have hsq : 1 - q ≤ (1 - q / 2) ^ 2 := by nlinarith
  have hY0 : 0 ≤ (1 - q / 2) ^ N := pow_nonneg (by linarith) N
  have hbound : (1 - q) ^ (N + 1) ≤ (1 - q / 2) ^ N * (Real.exp 1 * Real.exp (-(t : ℝ))) := by
    have h1 : (1 - q) ^ (N + 1) ≤ ((1 - q / 2) ^ 2) ^ (N + 1) :=
      pow_le_pow_left₀ (by linarith) hsq _
    have h2 : ((1 - q / 2) ^ 2) ^ (N + 1) = (1 - q / 2) ^ N * (1 - q / 2) ^ (N + 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have h3 : (1 - q / 2) ^ (N + 2) ≤ Real.exp (-(q / 2)) ^ (N + 2) :=
      pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg (q / 2)) _
    rw [← Real.exp_nat_mul] at h3
    have h4 : Real.exp (((N + 2 : ℕ) : ℝ) * -(q / 2)) ≤ Real.exp 1 * Real.exp (-(t : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 hexp
    calc (1 - q) ^ (N + 1) ≤ ((1 - q / 2) ^ 2) ^ (N + 1) := h1
      _ = (1 - q / 2) ^ N * (1 - q / 2) ^ (N + 2) := h2
      _ ≤ (1 - q / 2) ^ N * (Real.exp 1 * Real.exp (-(t : ℝ))) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) hY0
  have hP0 : 0 ≤ q ^ k := pow_nonneg hq0.le k
  have hdiv : (2 / Real.exp 1) ^ t = 2 ^ t * Real.exp (-(t : ℝ)) := by
    rw [div_pow, Real.exp_one_pow, Real.exp_neg, div_eq_mul_inv]
  rw [hdiv]
  calc c * q ^ k * (1 - q) ^ (N + 1)
      ≤ c * q ^ k * ((1 - q / 2) ^ N * (Real.exp 1 * Real.exp (-(t : ℝ)))) :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg hc0 hP0)
    _ ≤ (2 ^ t * c1 * (2:ℝ)⁻¹ ^ (2 * k + 1)) * q ^ k *
          ((1 - q / 2) ^ N * (Real.exp 1 * Real.exp (-(t : ℝ)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hP0)
          (mul_nonneg hY0 (by positivity))
    _ = Real.exp 1 * (2 ^ t * Real.exp (-(t : ℝ))) *
          (c1 * (q ^ k * (2:ℝ)⁻¹ ^ (2 * k + 1)) * (1 - q / 2) ^ N) := by ring

theorem lower (f : ℕ → ℝ) (r : ℝ) (t : ℕ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hf0 : ∀ k, 0 ≤ f k) (hd : ∀ k, 1 ≤ k → k + 1 ≤ t → f k ≤ r * f (k + 1)) :
    ∀ j, j + 1 ≤ t → ∑ k ∈ Finset.Ico 1 (j + 1), f k ≤ 2 * r * f (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [zero_add, Finset.Ico_self, Finset.sum_empty]
    have := hf0 1
    positivity
  | succ j ih =>
    intro hj
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1)]
    have h0 := ih (by omega)
    have h1 := hd (j + 1) (by omega) (by omega)
    have a1 := hf0 (j + 1)
    have a2 := hf0 (j + 1 + 1)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 + 2 * r),
      mul_nonneg (mul_nonneg hr0 a2) (by linarith : (0:ℝ) ≤ 1 - 2 * r)]

theorem upper (f : ℕ → ℝ) (r : ℝ) (t n : ℕ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hf0 : ∀ k, 0 ≤ f k) (hu : ∀ k, t + 1 ≤ k → k + 1 ≤ n → f (k + 1) ≤ r * f k) :
    ∀ i, t + 1 + i ≤ n → f (t + 1 + i) ≤ r ^ i * f (t + 1) ∧
      ∑ j ∈ Finset.range i, f (t + 2 + j) ≤ (2 * r - 2 * r ^ (i + 1)) * f (t + 1) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := hu (t + 1 + i) (by omega) (by omega)
    have hF := hf0 (t + 1)
    have hpi : 0 ≤ r ^ (i + 1) := pow_nonneg hr0 _
    have e1 : t + 1 + (i + 1) = t + 1 + i + 1 := by omega
    have e2 : t + 2 + i = t + 1 + i + 1 := by omega
    have hnext : f (t + 1 + i + 1) ≤ r ^ (i + 1) * f (t + 1) := by
      calc f (t + 1 + i + 1) ≤ r * f (t + 1 + i) := h3
        _ ≤ r * (r ^ i * f (t + 1)) := mul_le_mul_of_nonneg_left h1 hr0
        _ = r ^ (i + 1) * f (t + 1) := by ring
    refine ⟨by rw [e1]; exact hnext, ?_⟩
    rw [Finset.sum_range_succ, e2]
    have e3 : r ^ (i + 1 + 1) = r * r ^ (i + 1) := by ring
    rw [e3]
    nlinarith [mul_nonneg (mul_nonneg hpi hF) (by linarith : (0:ℝ) ≤ 1 - 2 * r)]

theorem key (n t : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (ht1 : 1 ≤ t) (htn : t + 1 ≤ n)
    (hd : ∀ k, 1 ≤ k → k + 1 ≤ t → term n k ≤ r * term n (k + 1))
    (hu : ∀ k, t + 1 ≤ k → k + 1 ≤ n → term n (k + 1) ≤ r * term n k) :
    1 ≤ coefficient n / (term n t + term n (t + 1)) ∧
      coefficient n / (term n t + term n (t + 1)) ≤ 1 + 2 * r := by
  have hcoef : coefficient n = ∑ k ∈ Finset.Icc 1 n, term n k :=
    Finset.sum_congr rfl (fun k hk => coeff_summand n k (Finset.mem_Icc.1 hk).2)
  have hsplit : ∑ k ∈ Finset.Icc 1 n, term n k =
      ∑ k ∈ Finset.Ico 1 t, term n k + (term n t + (term n (t + 1) +
        ∑ j ∈ Finset.range (n - t - 1), term n (t + 2 + j))) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_consecutive _ ht1 (by omega : t ≤ n + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : t < n + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : t + 1 < n + 1),
      Finset.sum_Ico_eq_sum_range (term n) (t + 1 + 1) (n + 1),
      show n + 1 - (t + 1 + 1) = n - t - 1 by omega]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hA := lower (term n) r (s + 1) hr0 hr (term_nonneg n) hd s le_rfl
  have hB := (upper (term n) r (s + 1) n hr0 hr (term_nonneg n) hu (n - (s + 1) - 1)
    (by omega)).2
  have hA0 : 0 ≤ ∑ k ∈ Finset.Ico 1 (s + 1), term n k :=
    Finset.sum_nonneg (fun k _ => term_nonneg n k)
  have hB0 : 0 ≤ ∑ j ∈ Finset.range (n - (s + 1) - 1), term n (s + 1 + 2 + j) :=
    Finset.sum_nonneg (fun k _ => term_nonneg n _)
  have hpos := term_pos n (s + 1) (by omega) (by omega)
  have hpos2 := term_nonneg n (s + 1 + 1)
  have hD : 0 < term n (s + 1) + term n (s + 1 + 1) := by linarith
  have hpw : 0 ≤ 2 * r ^ (n - (s + 1) - 1 + 1) * term n (s + 1 + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr0 _)) hpos2
  rw [hcoef, hsplit]
  constructor
  · rw [le_div_iff₀ hD]; linarith
  · rw [div_le_iff₀ hD]; nlinarith

end OMA.P_mo_415141

open OMA.P_mo_415141 in
theorem OMA.solution : type_of% @OMA.S_mo_415141.main := by
  have ha0 : 0 < Real.exp (1 / 2) / 2 := by positivity
  have ha1 : Real.exp (1 / 2) / 2 < 1 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    have h3 : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have hb0 : 0 < 2 / Real.exp 1 := by positivity
  have hb1 : 2 / Real.exp 1 < 1 := by
    rw [div_lt_one (Real.exp_pos 1)]
    have := Real.exp_one_gt_d9
    linarith
  set a := Real.exp (1 / 2) / 2 with ha
  set b := 2 / Real.exp 1 with hb
  have hcut := OMA.P_mo_415141.tendsto_cutoff
  have hr : Tendsto (fun n => Real.exp 1 * (a ^ (OMA.S_mo_415141.cutoff n) +
      b ^ (OMA.S_mo_415141.cutoff n))) atTop (nhds 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).comp hcut).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb1).comp hcut)
    simpa using h.const_mul (Real.exp 1)
  have hup : Tendsto (fun n => 1 + 2 * (Real.exp 1 * (a ^ (OMA.S_mo_415141.cutoff n) +
      b ^ (OMA.S_mo_415141.cutoff n)))) atTop (nhds 1) := by
    simpa using (hr.const_mul 2).const_add 1
  have hev1 : ∀ᶠ n in atTop, Real.exp 1 * (a ^ (OMA.S_mo_415141.cutoff n) +
      b ^ (OMA.S_mo_415141.cutoff n)) ≤ 1 / 2 :=
    hr.eventually (Iic_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ n in atTop, 1 ≤ OMA.S_mo_415141.cutoff n := hcut.eventually_ge_atTop 1
  have hev3 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hmain : ∀ᶠ n : ℕ in atTop,
      1 ≤ OMA.S_mo_415141.coefficient n / (OMA.S_mo_415141.term n (OMA.S_mo_415141.cutoff n) +
        OMA.S_mo_415141.term n (OMA.S_mo_415141.cutoff n + 1)) ∧
      OMA.S_mo_415141.coefficient n / (OMA.S_mo_415141.term n (OMA.S_mo_415141.cutoff n) +
        OMA.S_mo_415141.term n (OMA.S_mo_415141.cutoff n + 1)) ≤
        1 + 2 * (Real.exp 1 * (a ^ (OMA.S_mo_415141.cutoff n) +
          b ^ (OMA.S_mo_415141.cutoff n))) := by
    filter_upwards [hev1, hev2, hev3] with n h1 h2 h3
    obtain ⟨s1, s2, s3⟩ := OMA.P_mo_415141.cutoff_spec n h3
    set t := OMA.S_mo_415141.cutoff n
    have hat : 0 ≤ a ^ t := pow_nonneg ha0.le t
    have hbt : 0 ≤ b ^ t := pow_nonneg hb0.le t
    have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    refine OMA.P_mo_415141.key n t _ (by positivity) h1 h2 s2 ?_ ?_
    · intro k hk1 hkt
      have := OMA.P_mo_415141.down n t k hk1 hkt s1
      have hT := OMA.P_mo_415141.term_nonneg n (k + 1)
      calc OMA.S_mo_415141.term n k ≤ Real.exp 1 * b ^ t * OMA.S_mo_415141.term n (k + 1) := this
        _ ≤ Real.exp 1 * (a ^ t + b ^ t) * OMA.S_mo_415141.term n (k + 1) := by
          apply mul_le_mul_of_nonneg_right _ hT
          exact mul_le_mul_of_nonneg_left (by linarith) he
    · intro k hk hkn
      have := OMA.P_mo_415141.up n t k (by omega) hkn hk s3
      have hT := OMA.P_mo_415141.term_nonneg n k
      have hle : a ^ (t + 1) ≤ a ^ t := pow_le_pow_of_le_one ha0.le ha1.le (by omega)
      calc OMA.S_mo_415141.term n (k + 1) ≤ Real.exp 1 * a ^ (t + 1) * OMA.S_mo_415141.term n k :=
            this
        _ ≤ Real.exp 1 * (a ^ t + b ^ t) * OMA.S_mo_415141.term n k := by
          apply mul_le_mul_of_nonneg_right _ hT
          exact mul_le_mul_of_nonneg_left (by linarith) he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hmain.mono fun n h => h.1) (hmain.mono fun n h => h.2)
