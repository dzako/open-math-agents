import OMAStatements.S_mo_412115
import Mathlib

namespace OMA.Aux412115
open MeasureTheory

lemma pt1 (A B w z p q F : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hz : |z| ≤ w) (hp : |p| ≤ A)
    (hq : |q| ≤ B) (hF : 0 ≤ F) (hw : F ≠ 0 → 1 ≤ w) :
    |(z * q + p ^ 2) * F| ≤ (A ^ 2 + B) * (w ^ 2 * F) := by
  by_cases hF0 : F = 0
  · simp [hF0]
  · have hw1 := hw hF0
    rw [abs_mul, abs_of_nonneg hF]
    have h1 : |z * q + p ^ 2| ≤ (A ^ 2 + B) * w ^ 2 := by
      have h2 : |z * q| ≤ w * B := by
        rw [abs_mul]
        exact mul_le_mul hz hq (abs_nonneg _) (by linarith)
      have h3 : p ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs p]
        exact pow_le_pow_left₀ (abs_nonneg _) hp 2
      have h4 : |z * q + p ^ 2| ≤ |z * q| + |p ^ 2| := abs_add_le _ _
      rw [abs_of_nonneg (sq_nonneg p)] at h4
      have h5 : 0 ≤ B * w * (w - 1) := mul_nonneg (mul_nonneg hB (by linarith)) (by linarith)
      have h6 : 0 ≤ A ^ 2 * (w ^ 2 - 1) := mul_nonneg (sq_nonneg A) (by nlinarith)
      nlinarith
    calc |z * q + p ^ 2| * F ≤ (A ^ 2 + B) * w ^ 2 * F := mul_le_mul_of_nonneg_right h1 hF
      _ = (A ^ 2 + B) * (w ^ 2 * F) := by ring

lemma pt2 (R A w nf G nD p : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hp : |p| ≤ A) (hnf : 0 ≤ nf)
    (hD0 : 0 ≤ nD) (hD : nD ≤ G) (hw : nf ≠ 0 → 1 ≤ w) :
    |p| * nf * nD ≤ (R / 2 * A ^ 2) * (w ^ 2 * nf ^ 2) + G ^ 2 / (2 * R) := by
  have hG : 0 ≤ G := le_trans hD0 hD
  have h1 : |p| * nf * nD ≤ A * nf * G := by
    calc |p| * nf * nD ≤ A * nf * nD := by gcongr
      _ ≤ A * nf * G := by gcongr
  have h2 : A * nf * G ≤ R / 2 * A ^ 2 * nf ^ 2 + G ^ 2 / (2 * R) := by
    have h3 : R / 2 * A ^ 2 * nf ^ 2 + G ^ 2 / (2 * R) - A * nf * G
        = (R * A * nf - G) ^ 2 / (2 * R) := by
      field_simp
      ring
    have h4 : 0 ≤ (R * A * nf - G) ^ 2 / (2 * R) := by positivity
    linarith
  have h5 : R / 2 * A ^ 2 * nf ^ 2 ≤ (R / 2 * A ^ 2) * (w ^ 2 * nf ^ 2) := by
    by_cases h0 : nf = 0
    · simp [h0]
    · have hw1 := hw h0
      have hw2 : 1 ≤ w ^ 2 := by nlinarith
      have h6 : nf ^ 2 ≤ w ^ 2 * nf ^ 2 := le_mul_of_one_le_left (sq_nonneg nf) hw2
      have hc : 0 ≤ R / 2 * A ^ 2 := by positivity
      nlinarith
  linarith

lemma fin (R α A B W Γ I3 n4 : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : max 1 (A ^ 2 + B) * R ^ 2 ≤ α) (hW : 0 ≤ W)
    (k1 : |I3| ≤ (A ^ 2 + B) * W) (k2 : n4 ≤ R / 2 * A ^ 2 * W + Γ / (2 * R)) :
    |2 * α * I3| + 8 * α / R * n4
      ≤ (16 * α ^ 3 / R ^ 4 * W + 8 * α / R ^ 2 * Γ) / 2 := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hmax : max 1 (A ^ 2 + B) ≤ α / R ^ 2 := by
    rw [le_div_iff₀ hR2]
    exact hα
  have ht1 : 1 ≤ α / R ^ 2 := le_trans (le_max_left _ _) hmax
  have ht2 : A ^ 2 + B ≤ α / R ^ 2 := le_trans (le_max_right _ _) hmax
  have hα0 : 0 < α := by
    have h0 : 0 < α / R ^ 2 := by linarith
    have h := mul_pos h0 hR2
    rwa [div_mul_cancel₀ _ hR2.ne'] at h
  have e1 : |2 * α * I3| = 2 * α * |I3| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * α)]
  rw [e1]
  have s1 : 2 * α * |I3| ≤ 2 * α * ((A ^ 2 + B) * W) :=
    mul_le_mul_of_nonneg_left k1 (by positivity)
  have s2 : 8 * α / R * n4 ≤ 8 * α / R * (R / 2 * A ^ 2 * W + Γ / (2 * R)) :=
    mul_le_mul_of_nonneg_left k2 (by positivity)
  have s3 : 8 * α / R * (R / 2 * A ^ 2 * W + Γ / (2 * R))
      = 4 * α * A ^ 2 * W + 8 * α / R ^ 2 * Γ / 2 := by
    field_simp
    ring
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = α / R ^ 2 := ⟨_, rfl⟩
  rw [← ht] at ht1 ht2
  have s4 : 16 * α ^ 3 / R ^ 4 * W = 16 * α * t ^ 2 * W := by
    rw [ht]
    field_simp
  have hA2 : A ^ 2 ≤ t := by linarith
  have hc : 2 * α * (A ^ 2 + B) + 4 * α * A ^ 2 ≤ 8 * α * t ^ 2 := by
    nlinarith [mul_nonneg hα0.le (sub_nonneg.2 ht2), mul_nonneg hα0.le (sub_nonneg.2 hA2),
      mul_nonneg hα0.le (mul_nonneg (by linarith : (0 : ℝ) ≤ t) (sub_nonneg.2 ht1)),
      mul_nonneg hα0.le (sq_nonneg t)]
  have s5 := mul_le_mul_of_nonneg_right hc hW
  rw [s4]
  linarith

end OMA.Aux412115

theorem OMA.solution : type_of% @OMA.S_mo_412115.main := by
  intro X _ μ R α A B w z p q G f D hR hA hB hα hpt hsupp hI1 hI2 hI3 hI4
  have hR2 : 0 < R ^ 2 := by positivity
  have hα0 : 0 ≤ α := by
    have h1 : (0 : ℝ) ≤ max 1 (A ^ 2 + B) := le_trans zero_le_one (le_max_left _ _)
    exact le_trans (mul_nonneg h1 hR2.le) hα
  have hW0 : 0 ≤ ∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg (fun x => by positivity)
  have k1 : |∫ x, (z x * q x + p x ^ 2) * ‖f x‖ ^ 2 ∂μ|
      ≤ (A ^ 2 + B) * ∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ := by
    calc |∫ x, (z x * q x + p x ^ 2) * ‖f x‖ ^ 2 ∂μ|
        ≤ ∫ x, |(z x * q x + p x ^ 2) * ‖f x‖ ^ 2| ∂μ :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ x, (A ^ 2 + B) * (w x ^ 2 * ‖f x‖ ^ 2) ∂μ := by
          apply MeasureTheory.integral_mono hI3.abs (hI1.const_mul _)
          intro x
          obtain ⟨hz, hp, hq, hD⟩ := hpt x
          exact OMA.Aux412115.pt1 A B (w x) (z x) (p x) (q x) (‖f x‖ ^ 2) hA hB hz hp hq
            (by positivity) (fun h => hsupp x (by
              intro h0
              apply h
              simp [h0]))
      _ = (A ^ 2 + B) * ∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ := MeasureTheory.integral_const_mul _ _
  have k2 : ‖∫ x, (p x : ℂ) * star (f x) * D x ∂μ‖
      ≤ R / 2 * A ^ 2 * (∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ) + (∫ x, G x ^ 2 ∂μ) / (2 * R) := by
    calc ‖∫ x, (p x : ℂ) * star (f x) * D x ∂μ‖
        ≤ ∫ x, ‖(p x : ℂ) * star (f x) * D x‖ ∂μ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x, ((R / 2 * A ^ 2) * (w x ^ 2 * ‖f x‖ ^ 2) + G x ^ 2 / (2 * R)) ∂μ := by
          apply MeasureTheory.integral_mono hI4.norm ((hI1.const_mul _).add (hI2.div_const _))
          intro x
          obtain ⟨hz, hp, hq, hD⟩ := hpt x
          have e : ‖(p x : ℂ) * star (f x) * D x‖ = |p x| * ‖f x‖ * ‖D x‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, norm_star, Real.norm_eq_abs]
          show ‖(p x : ℂ) * star (f x) * D x‖
            ≤ (R / 2 * A ^ 2) * (w x ^ 2 * ‖f x‖ ^ 2) + G x ^ 2 / (2 * R)
          rw [e]
          exact OMA.Aux412115.pt2 R A (w x) ‖f x‖ (G x) ‖D x‖ (p x) hR hA hp (norm_nonneg _)
            (norm_nonneg _) hD (fun h => hsupp x (by
              intro h0
              apply h
              simp [h0]))
      _ = R / 2 * A ^ 2 * (∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ) + (∫ x, G x ^ 2 ∂μ) / (2 * R) := by
          rw [MeasureTheory.integral_add (hI1.const_mul _) (hI2.div_const _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_div]
  have e2 : ‖(8 * α / R : ℝ) • (Complex.I * ∫ x, (p x : ℂ) * star (f x) * D x ∂μ)‖
      = 8 * α / R * ‖∫ x, (p x : ℂ) * star (f x) * D x ∂μ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * α / R),
      norm_mul, Complex.norm_I, one_mul]
  rw [e2]
  exact OMA.Aux412115.fin R α A B _ _ _ _ hR hA hB hα hW0 k1 k2
