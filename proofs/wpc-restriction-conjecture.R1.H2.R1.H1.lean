import OMAReductions.R_wpc_restriction_conjecture_R1_H2_R1

-- Step wpc-restriction-conjecture.R1.H2.R1.H1: L^∞ normalization and constant discretization
-- Credit: @ayame-aqua

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R1_H2_R1.H1 := by
  intro h n hn p hp
  obtain ⟨C, hC, hbound⟩ := h n hn p hp
  refine ⟨(C : ℝ), by positivity, ?_⟩
  intro g hg
  set σ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val
  by_cases h0 : eLpNorm g ⊤ σ = 0
  · have hgae : g =ᵐ[σ] 0 :=
      (eLpNorm_eq_zero_iff hg.aestronglyMeasurable (by simp)).mp h0
    have hint0 :
        (fun x : EuclideanSpace ℝ (Fin n) =>
          ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ) = 0 := by
      ext x
      have hprod :
          (fun w => Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w) =ᵐ[σ] 0 := by
        filter_upwards [hgae] with w hw
        simp [hw]
      simp [integral_eq_zero_of_ae hprod]
    rw [hint0, eLpNorm_zero]
    exact zero_le
  · have hntop : eLpNorm g ⊤ σ ≠ ⊤ := hg.eLpNorm_lt_top.ne
    set r : ℝ := (eLpNorm g ⊤ σ).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos h0 hntop
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_eq : ENNReal.ofReal r = eLpNorm g ⊤ σ := ENNReal.ofReal_toReal hntop
    set g' : EuclideanSpace ℝ (Fin n) → ℂ := fun w => ((r⁻¹ : ℝ) : ℂ) * g w
    have hg'_meas : AEStronglyMeasurable g' σ :=
      hg.aestronglyMeasurable.const_mul ((r⁻¹ : ℝ) : ℂ)
    have hg'_le : ∀ᵐ w ∂σ, ‖g' w‖ ≤ 1 := by
      have hae : ∀ᵐ w ∂σ, ‖g w‖ₑ ≤ eLpNorm g ⊤ σ := by
        simpa [eLpNorm_exponent_top] using (ae_le_eLpNormEssSup (f := g) (μ := σ))
      filter_upwards [hae] with w hw
      have hgw_le : ‖g w‖ ≤ r := by
        have h1 : ENNReal.ofReal ‖g w‖ ≤ ENNReal.ofReal r := by
          simpa [ofReal_norm, hr_eq] using hw
        exact (ENNReal.ofReal_le_ofReal_iff hr_pos.le).mp h1
      calc
        ‖g' w‖ = ‖((r⁻¹ : ℝ) : ℂ)‖ * ‖g w‖ := norm_mul _ _
        _ = r⁻¹ * ‖g w‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hgw_le (inv_nonneg.mpr hr_pos.le)
        _ = 1 := inv_mul_cancel₀ hr_ne
    have hstep := hbound g' hg'_meas hg'_le
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin n) =>
          ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ) =
        ((r : ℝ) : ℂ) •
          (fun x : EuclideanSpace ℝ (Fin n) =>
            ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g' w ∂σ) := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      ext w
      simp only [g']
      have hrc : ((r : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr_ne, Complex.ofReal_one]
      calc
        Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
            = Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * (1 * g w) := by ring
        _ = Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) *
              (((r : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * g w) := by rw [hrc]
        _ = ((r : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * (((r⁻¹ : ℝ) : ℂ) * g w)) := by
            ring
    rw [hfun, eLpNorm_const_smul]
    have hnorm_r : ‖((r : ℝ) : ℂ)‖ₑ = eLpNorm g ⊤ σ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hr_eq]
    rw [hnorm_r]
    calc
      eLpNorm g ⊤ σ *
          eLpNorm (fun x : EuclideanSpace ℝ (Fin n) =>
            ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g' w ∂σ)
            (ENNReal.ofReal p) volume
          ≤ eLpNorm g ⊤ σ * (C : ℝ≥0∞) := by gcongr
      _ = ENNReal.ofReal (C : ℝ) * eLpNorm g ⊤ σ := by
        rw [ENNReal.ofReal_natCast, mul_comm]
