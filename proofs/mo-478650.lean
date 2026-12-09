import OMAStatements.S_mo_478650
import Mathlib

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, h⟩
  have h0 := h 0 le_rfl
  have h1 := h 1 zero_le_one
  have eg : (fun y : ℝ => Real.exp (-(0 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) =
      fun y => Real.exp (-1 * y ^ 2) := by
    funext y; rw [← Real.exp_add]; congr 1; ring
  have ek : (fun y : ℝ => Real.exp (-(1 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) =
      fun y => Real.exp (-1 / 2) * Real.exp (-y - y ^ 2) := by
    funext y; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [eg] at h0
  rw [ek, integral_const_mul] at h1
  simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, mul_one] at h0
  have hk : ∫ y in Ioi (0 : ℝ), Real.exp (-y - y ^ 2) = μ := by
    have hp : (0 : ℝ) < Real.exp (-1 / 2) := Real.exp_pos _
    have : Real.exp (-1 / 2) * ∫ y in Ioi (0 : ℝ), Real.exp (-y - y ^ 2) =
        Real.exp (-1 / 2) * μ := by
      rw [h1]; norm_num; ring
    exact mul_left_cancel₀ hp.ne' this
  have hgi : Integrable (fun y : ℝ => Real.exp (-1 * y ^ 2)) (volume.restrict (Ioi 0)) :=
    (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hki : Integrable (fun y : ℝ => Real.exp (-y - y ^ 2)) (volume.restrict (Ioi 0)) := by
    refine Integrable.mono' hgi (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have : 0 < y := hy
    nlinarith
  have hd : ∫ y in Ioi (0 : ℝ), (Real.exp (-1 * y ^ 2) - Real.exp (-y - y ^ 2)) = 0 := by
    rw [integral_sub hgi hki, h0, hk, sub_self]
  have hpos : 0 < ∫ y in Ioi (0 : ℝ), (Real.exp (-1 * y ^ 2) - Real.exp (-y - y ^ 2)) := by
    have hlt : ∀ y : ℝ, 0 < y → Real.exp (-y - y ^ 2) < Real.exp (-1 * y ^ 2) := by
      intro y hy
      apply Real.exp_lt_exp.mpr
      linarith
    rw [integral_pos_iff_support_of_nonneg_ae]
    · rw [Measure.restrict_apply' measurableSet_Ioi]
      have hs : Function.support (fun y : ℝ => Real.exp (-1 * y ^ 2) - Real.exp (-y - y ^ 2)) ∩
          Ioi 0 = Ioi 0 := by
        ext y
        simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
        intro hy
        exact (sub_pos.mpr (hlt y hy)).ne'
      rw [hs, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
      exact (sub_pos.mpr (hlt y hy)).le
    · exact hgi.sub hki
  linarith
