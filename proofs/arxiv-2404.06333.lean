import OMAStatements.S_arxiv_2404_06333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333.main := by
  intro Δ k a hΔ ι C
  have hΔ1 : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = 1 := by
    rw [mul_assoc, ← zpow_add₀ hΔ]
    norm_num
    exact mul_inv_cancel₀ hΔ
  have e : C (1 / 2) * Δ * C (k : ℚ) * Δ ^ (-16 : ℤ) *
      ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) * C 8 * Δ ^ (15 : ℤ) =
      ι (PowerSeries.C ((1 / 2) * (k : ℚ) * 8) * (PowerSeries.C (1 / 12) + PowerSeries.X * a)) := by
    calc _ = (C (1 / 2) * C (k : ℚ) * C 8 * ι (PowerSeries.C (1 / 12) + PowerSeries.X * a)) *
          (Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ)) := by ring
      _ = _ := by
          rw [hΔ1, mul_one]
          simp only [C, RingHom.coe_comp, Function.comp_apply, ← map_mul]
  rw [e]
  have h0 : ((0 : ℕ) : ℤ) = 0 := rfl
  rw [← h0, HahnSeries.ofPowerSeries_apply_coeff]
  simp
  ring
