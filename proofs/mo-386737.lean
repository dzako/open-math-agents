import OMAStatements.S_mo_386737
import Mathlib

/-!
Restrict to (0,1]. There the continuous positive factor (v+1)^ν (2v+1)^k exp(-pv) is at least its
minimum M > 0 on [0,1], and v^α ≥ v⁻¹ since v ≤ 1 and α ≤ -1. So v⁻¹ is bounded by M⁻¹ times the
integrand, and integrability would make v⁻¹ integrable on (0,1], which it is not.
-/

theorem OMA.solution : type_of% @OMA.S_mo_386737.main := by
  intro ν k α p hα h
  have h1 : ContinuousOn (fun v : ℝ => v + 1) (Set.Icc 0 1) :=
    (continuous_id.add continuous_const).continuousOn
  have h2 : ContinuousOn (fun v : ℝ => 2 * v + 1) (Set.Icc 0 1) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hgc : ContinuousOn (fun v : ℝ => (v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v))
      (Set.Icc 0 1) :=
    ((h1.zpow₀ ν fun v hv => Or.inl (by linarith [hv.1] : (0 : ℝ) < v + 1).ne').mul
      (h2.zpow₀ k fun v hv => Or.inl (by linarith [hv.1] : (0 : ℝ) < 2 * v + 1).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hgc
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (x0 + 1) ^ ν * (2 * x0 + 1) ^ k * Real.exp (-p * x0) :=
    ⟨_, rfl⟩
  have hM : 0 < M := by
    rw [hMdef]
    exact mul_pos (mul_pos (zpow_pos (by linarith [hx0.1]) _) (zpow_pos (by linarith [hx0.1]) _))
      (Real.exp_pos _)
  have hI : MeasureTheory.IntegrableOn (fun v : ℝ => v⁻¹) (Set.Ioc 0 1) := by
    have h' := MeasureTheory.Integrable.const_mul (h.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0)) M⁻¹
    refine MeasureTheory.Integrable.mono' h' measurable_inv.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun v hv => ?_)
    show ‖v⁻¹‖ ≤ M⁻¹ * ((v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v))
    have hv0 : 0 < v := hv.1
    have hv1 : v ≤ 1 := hv.2
    have hb : M ≤ (v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v) := by
      rw [hMdef]
      exact isMinOn_iff.mp hmin v ⟨hv0.le, hv1⟩
    have hz : v⁻¹ ≤ v ^ α := by
      rw [← zpow_neg_one]
      exact zpow_le_zpow_right_of_le_one₀ hv0 hv1 hα
    have hprod : M * v⁻¹ ≤ (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v) :=
      calc M * v⁻¹ ≤ ((v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v)) * v ^ α :=
            mul_le_mul hb hz (inv_pos.2 hv0).le (hM.le.trans hb)
        _ = (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v) := by ring
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv0)]
    calc v⁻¹ = M⁻¹ * (M * v⁻¹) := (inv_mul_cancel_left₀ hM.ne' _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (inv_nonneg.2 hM.le)
  rcases intervalIntegrable_inv_iff.1
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hI) with h0 | h0
  · exact zero_ne_one h0
  · exact h0 Set.left_mem_uIcc
