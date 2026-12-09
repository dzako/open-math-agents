import OMAReductions.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos408.erdos_408.parts.ii.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos408.erdos_408.parts.ii.R1.H2.R1.H2.R1
-- Credit: @illya-naumov

open Filter Finset

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1.H1]
  rintro ⟨M, N, hN16, hbound⟩
  refine ⟨32 * (M : ℝ), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  set n : ℕ := ⌊x⌋₊
  have hN_le_n : N ≤ n := Nat.le_floor hx
  have h16_le_n : 16 ≤ n := le_trans hN16 hN_le_n
  have h16_le_nr : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h16_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx_nonneg : (0 : ℝ) ≤ x := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx_le_sq : x ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlogn_le_logx : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hn_le_x
  have hlogx_le_two : Real.log x ≤ 2 * Real.log (n : ℝ) := by
    calc
      Real.log x ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hx_pos hx_le_sq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog16 : (2 : ℝ) ≤ Real.log (16 : ℝ) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have h2_le_logn : (2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog16.trans (Real.log_le_log (by norm_num) h16_le_nr)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hlogx_pos : (0 : ℝ) < Real.log x := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le_loglogn : Real.log 2 ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by norm_num) h2_le_logn
  have hloglogn_pos : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := by linarith
  have hloglogx_pos : (0 : ℝ) < Real.log (Real.log x) :=
    lt_of_lt_of_le hloglogn_pos (Real.log_le_log hlogn_pos hlogn_le_logx)
  have hloglogx_le : Real.log (Real.log x) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    calc
      Real.log (Real.log x) ≤ Real.log (2 * Real.log (n : ℝ)) :=
        Real.log_le_log hlogx_pos hlogx_le_two
      _ = Real.log 2 + Real.log (Real.log (n : ℝ)) :=
        Real.log_mul (by norm_num) (ne_of_gt hlogn_pos)
      _ ≤ 2 * Real.log (Real.log (n : ℝ)) := by linarith
  have hpow_le : Real.log (Real.log x) ^ 5 ≤ 32 * Real.log (Real.log (n : ℝ)) ^ 5 := by
    have h5 : Real.log (Real.log x) ^ 5 ≤ (2 * Real.log (Real.log (n : ℝ))) ^ 5 :=
      pow_le_pow_left₀ hloglogx_pos.le hloglogx_le 5
    linarith [show (2 * Real.log (Real.log (n : ℝ))) ^ 5 =
      32 * Real.log (Real.log (n : ℝ)) ^ 5 by ring]
  have hbn := hbound n hN_le_n
  set S : ℝ :=
    ∑ p ∈ Nat.primesLE n,
      (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
        ((((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log (p : ℝ) -
          (∑ q ∈ Nat.primesLE n,
            (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
              (((if q = 2 then 1 else Erdos408.f q - 1 : ℕ) : ℝ) / Real.log (q : ℝ))) /
            ∑ q ∈ Nat.primesLE n, Real.log (q : ℝ) / ((q : ℝ) - 1)) ^ 2)
  change S * Real.log (Real.log (n : ℝ)) ^ 5 ≤ (M : ℝ) * Real.log (n : ℝ) at hbn
  change S ≤ 32 * (M : ℝ) * Real.log x / Real.log (Real.log x) ^ 5
  have hsum_nonneg : 0 ≤ S := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact mul_nonneg (div_nonneg hlogp hden.le) (sq_nonneg _)
  rw [le_div_iff₀ (pow_pos hloglogx_pos 5)]
  calc
    S * Real.log (Real.log x) ^ 5 ≤ S * (32 * Real.log (Real.log (n : ℝ)) ^ 5) :=
      mul_le_mul_of_nonneg_left hpow_le hsum_nonneg
    _ = 32 * (S * Real.log (Real.log (n : ℝ)) ^ 5) := by ring
    _ ≤ 32 * ((M : ℝ) * Real.log (n : ℝ)) := by linarith [hbn]
    _ ≤ 32 * (M : ℝ) * Real.log x := by
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
