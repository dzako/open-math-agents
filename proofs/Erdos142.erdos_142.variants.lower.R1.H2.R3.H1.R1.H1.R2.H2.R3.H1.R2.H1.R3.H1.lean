import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3
import Mathlib

/-! Test proof of the elementary logarithmic arithmetic hypothesis. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro N s C B hC hB hs hsN h
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hsNR : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hdiv1 : (1 : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
    rw [one_le_div hsR]
    exact hsNR
  have hlognn : 0 ≤ Real.log ((N : ℝ) / (s : ℝ)) := Real.log_nonneg hdiv1
  have hbase2 : (2 : ℝ) ≤ 2 + Real.log ((N : ℝ) / (s : ℝ)) := by linarith
  have hpowbase : (2 : ℝ) ^ B ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B :=
    pow_le_pow_left₀ (by norm_num) hbase2 B
  have hB1 : 1 ≤ B := by omega
  have h2pow1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB1
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ B := by simpa using h2pow1
  have hmul : 3 * (2 : ℝ) ^ B ≤ C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B :=
    mul_le_mul hC hpowbase (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) B) (by linarith)
  have h32 : (6 : ℝ) ≤ 3 * (2 : ℝ) ^ B := by nlinarith
  have hX6 : (6 : ℝ) ≤ C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := h32.trans hmul
  have hlogN6 : (6 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hbaseexp : (1 + 6 / 20 : ℝ) ≤ Real.exp (6 / 20 : ℝ) := by
    simpa [add_comm] using Real.add_one_le_exp (6 / 20 : ℝ)
  have hpowexp : (1 + 6 / 20 : ℝ) ^ 20 ≤ (Real.exp (6 / 20 : ℝ)) ^ 20 :=
    pow_le_pow_left₀ (by norm_num) hbaseexp 20
  have hexp6eq : (Real.exp (6 / 20 : ℝ)) ^ 20 = Real.exp 6 := by
    rw [← Real.exp_nat_mul (6 / 20 : ℝ) 20]
    norm_num
  have hnum : (128 : ℝ) ≤ (1 + 6 / 20 : ℝ) ^ 20 := by norm_num
  have h128exp : (128 : ℝ) ≤ Real.exp 6 := by
    calc (128 : ℝ) ≤ (1 + 6 / 20 : ℝ) ^ 20 := hnum
      _ ≤ (Real.exp (6 / 20 : ℝ)) ^ 20 := hpowexp
      _ = Real.exp 6 := hexp6eq
  have hexpN : Real.exp 6 ≤ (N : ℝ) := (Real.le_log_iff_exp_le hNR).mp hlogN6
  have hN128R : (128 : ℝ) ≤ (N : ℝ) := h128exp.trans hexpN
  have hN128 : 128 ≤ N := by exact_mod_cast hN128R
  constructor
  · exact hN128
  · have hNle : N ≤ 4 * (N / 4) + 3 := by
      have hdm := Nat.div_add_mod N 4
      have hm : N % 4 < 4 := Nat.mod_lt _ (by norm_num)
      omega
    have hNleR : (N : ℝ) ≤ 4 * ((N / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hNle
    have hfloor : (N : ℝ) / 8 ≤ ((N / 4 : ℕ) : ℝ) := by nlinarith
    have hqposnat : 0 < N / 4 := by omega
    have hqpos : (0 : ℝ) < ((N / 4 : ℕ) : ℝ) := by exact_mod_cast hqposnat
    have hlogfloor : Real.log ((N : ℝ) / 8) ≤ Real.log (((N / 4 : ℕ) : ℝ)) :=
      Real.log_le_log (by positivity) hfloor
    have hlogdiv : Real.log ((N : ℝ) / 8) = Real.log (N : ℝ) - Real.log 8 :=
      Real.log_div (ne_of_gt hNR) (by norm_num)
    have hlog2le : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog8eq : Real.log 8 = 3 * Real.log 2 := by
      have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [h8, Real.log_pow]
      norm_num
    have hlog8le : Real.log 8 ≤ 3 := by linarith
    linarith
