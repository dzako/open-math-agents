import OMAStatements.S_mo_89325
import Mathlib

open Filter Topology Set in
theorem OMA.solution : type_of% @OMA.S_mo_89325.main := by
  intro b hint
  have hii : IntervalIntegrable (OMA.S_mo_89325.integrand 0 b) MeasureTheory.volume (-1) 1 :=
    hint.intervalIntegrable
  have hnorm : ∀ x : ℝ, ‖OMA.S_mo_89325.integrand 0 b x‖ =
      |x|⁻¹ * Real.exp (-(x ^ 2) / 2) := by
    intro x
    unfold OMA.S_mo_89325.integrand
    have hexp : -(x : ℂ) ^ 2 / 2 + Complex.I * x * b =
        ((-(x ^ 2) / 2 : ℝ) : ℂ) + ((x * b : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, hexp, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (((-(x ^ 2) / 2 : ℝ) : ℂ) + ((x * b : ℝ) : ℂ) * Complex.I).re =
        -(x ^ 2) / 2 := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero]
    rw [hre]
    have hsq : Real.sqrt (x ^ 2 + 0 ^ 2) = |x| := by
      rw [show x ^ 2 + (0 : ℝ) ^ 2 = x ^ 2 by ring, Real.sqrt_sq_eq_abs]
    rw [hsq, abs_inv, abs_abs]
  have hO : (fun x : ℝ => (x - 0)⁻¹) =O[𝓝[≠] (0 : ℝ)] (OMA.S_mo_89325.integrand 0 b) := by
    apply Asymptotics.IsBigO.of_bound (Real.exp (1 / 2))
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with x hx
    have h1 : (1 : ℝ) ≤ Real.exp (1 / 2) * Real.exp (-(x ^ 2) / 2) := by
      rw [← Real.exp_add]
      have h0 : (0 : ℝ) ≤ 1 / 2 + -(x ^ 2) / 2 := by nlinarith [hx.1, hx.2]
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ _ := Real.exp_le_exp.mpr h0
    have h2 : (0 : ℝ) ≤ |x|⁻¹ := inv_nonneg.mpr (abs_nonneg x)
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    rw [sub_zero, norm_inv, Real.norm_eq_abs, hnorm]
    calc |x|⁻¹ = |x|⁻¹ * 1 := (mul_one _).symm
      _ ≤ |x|⁻¹ * (Real.exp (1 / 2) * Real.exp (-(x ^ 2) / 2)) := h3
      _ = Real.exp (1 / 2) * (|x|⁻¹ * Real.exp (-(x ^ 2) / 2)) := by ring
  have hmem : (0 : ℝ) ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.mem_uIcc]
    left
    constructor <;> norm_num
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured hO (by norm_num) hmem hii
