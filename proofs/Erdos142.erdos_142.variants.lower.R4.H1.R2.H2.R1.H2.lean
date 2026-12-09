import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1.H2 := by
  intro B C
  have hK : (0 : ℝ) < (2 * (B + 1)) ^ C := by positivity
  have hc : (0 : ℝ) < 1 / (2 * (B + 1)) ^ C := one_div_pos.mpr hK
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := C)).bound hc
  have hx : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually hlo,
    hx.eventually (Filter.eventually_ge_atTop (Real.exp 1))] with N h1 h2
  obtain ⟨x, hxe⟩ : ∃ x, x = Real.log (N : ℝ) := ⟨_, rfl⟩
  rw [← hxe] at h1 h2 ⊢
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) h2
  have hx1 : 1 ≤ Real.log x := by
    have h3 := Real.log_le_log (Real.exp_pos 1) h2
    rwa [Real.log_exp] at h3
  have hxge1 : (1 : ℝ) ≤ x := by linarith [Real.exp_pos 1, Real.add_one_le_exp (1 : ℝ)]
  have hxge2 : (2 : ℝ) ≤ x := by
    have he2 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hz1 : (1 : ℝ) ≤ x ^ B := one_le_pow₀ hxge1
  have hz : x ^ B + 1 ≤ x ^ (B + 1) := by
    rw [pow_succ]
    nlinarith
  have hlogle : Real.log (x ^ B + 1) ≤ (B + 1) * Real.log x := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < x ^ B + 1) hz
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlognn : 0 ≤ Real.log (x ^ B + 1) := Real.log_nonneg (by linarith)
  have hbase : 1 + Real.log (x ^ B + 1) ≤ (2 * (B + 1)) * Real.log x := by
    nlinarith
  have hbase0 : 0 ≤ 1 + Real.log (x ^ B + 1) := by linarith
  have hL0 : 0 ≤ Real.log x ^ C := pow_nonneg (by linarith) C
  simp only [id_eq, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg hL0, abs_of_pos hxpos] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hK.le
  have h4 : (2 * (B + 1)) ^ C * (1 / (2 * (B + 1)) ^ C * x) = x := by
    field_simp
  rw [h4] at h3
  calc (1 + Real.log (x ^ B + 1)) ^ C
      ≤ ((2 * (B + 1)) * Real.log x) ^ C := pow_le_pow_left₀ hbase0 hbase C
    _ = (2 * (B + 1)) ^ C * Real.log x ^ C := by rw [mul_pow]
    _ ≤ x := h3
