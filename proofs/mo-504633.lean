import OMAStatements.S_mo_504633
import Mathlib

open MeasureTheory Metric
open scoped Pointwise

theorem OMA.aux_hom_mo_504633 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ) (ha : 0 ≤ a)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    volume (AffineMap.homothety x a '' s) = ENNReal.ofReal (a ^ n) * volume s := by
  rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg ha n)]

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hK hconv c d r ρ R hr hρ hR hball hsub
  intro V W
  have hVf : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hWf : volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
    (hK.add (isCompact_closedBall _ _)).measure_lt_top.ne
  -- lower bound
  have hlow : (1 + r / R) ^ n * V ≤ W := by
    have hs : 0 ≤ r / R := div_nonneg hr hR.le
    have hsub' : AffineMap.homothety d (1 + r / R) '' K ⊆
        K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      rintro _ ⟨k, hk, rfl⟩
      refine Set.mem_add.2 ⟨k, hk, (r / R) • (k - d), ?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
        have hkd : ‖k - d‖ ≤ R := by
          have := hsub hk
          rwa [mem_closedBall, dist_eq_norm] at this
        calc r / R * ‖k - d‖ ≤ r / R * R := mul_le_mul_of_nonneg_left hkd hs
          _ = r := by field_simp
      · rw [AffineMap.homothety_apply]
        simp only [vsub_eq_sub, vadd_eq_add]
        module
    have h1 := measure_mono (μ := volume) hsub'
    rw [OMA.aux_hom_mo_504633 d _ (by linarith)] at h1
    have h2 := ENNReal.toReal_mono hWf h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)] at h2
    exact h2
  -- upper bound
  have hup : W ≤ (1 + r / ρ) ^ n * V := by
    rcases hr.eq_or_lt with hr0 | hr0
    · subst hr0
      have : K + closedBall (0 : EuclideanSpace ℝ (Fin n)) 0 = K := by
        rw [closedBall_zero, Set.add_singleton]
        simp
      show (volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) 0)).toReal ≤ _
      rw [this]
      simp [V]
    · set t := r / ρ with ht
      have htpos : 0 < t := div_pos hr0 hρ
      have hsub' : K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆
          AffineMap.homothety c (1 + t) '' K := by
        rintro _ ⟨k, hk, b, hb, rfl⟩
        rw [mem_closedBall, dist_zero_right] at hb
        set w := c + (ρ / r) • b with hw
        have hwK : w ∈ K := by
          apply hball
          rw [mem_closedBall, dist_eq_norm, hw, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (div_pos hρ hr0)]
          calc ρ / r * ‖b‖ ≤ ρ / r * r := mul_le_mul_of_nonneg_left hb (div_pos hρ hr0).le
            _ = ρ := by field_simp
        have h1t : (0 : ℝ) < 1 + t := by linarith
        have hzK : (1 + t)⁻¹ • k + (t * (1 + t)⁻¹) • w ∈ K := by
          apply hconv hk hwK (inv_nonneg.2 h1t.le) (mul_nonneg htpos.le (inv_nonneg.2 h1t.le))
          field_simp
        refine ⟨_, hzK, ?_⟩
        rw [AffineMap.homothety_apply]
        simp only [vsub_eq_sub, vadd_eq_add, hw, ht]
        match_scalars <;> field_simp <;> ring
      have h1 := measure_mono (μ := volume) hsub'
      rw [OMA.aux_hom_mo_504633 c _ (by linarith)] at h1
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVf) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)] at h2
      exact h2
  constructor <;> linarith
