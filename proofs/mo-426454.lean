import OMAStatements.S_mo_426454
import Mathlib

-- Problem: Show those PSH functions belongs to Sobolev space
-- Upstream: formal-conjectures statements/mo-426454.lean:0 (declaration OMA.S_mo_426454.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)

namespace OMA.P_mo_426454

open OMA.S_mo_426454 MeasureTheory

theorem normSq_ne_zero' (z : ℂ) (hz : z ≠ 0) : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
  have h := Complex.normSq_pos.mpr hz
  rw [Complex.normSq_apply] at h
  nlinarith

theorem deriv_re (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ => u (z + t)) (2 * z.re / Complex.normSq z) 0 := by
  have hfun : (fun t : ℝ => u (z + t)) = fun t => Real.log ((z.re + t) ^ 2 + z.im ^ 2) := by
    funext t
    simp only [u, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, add_zero]
    congr 1
    ring
  rw [hfun]
  have hg : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2 + z.im ^ 2) (2 * z.re) 0 := by
    have h1 := (((hasDerivAt_id' (0 : ℝ)).const_add z.re).pow 2).add_const (z.im ^ 2)
    refine h1.congr_deriv ?_
    norm_num
  have hne : (z.re + 0) ^ 2 + z.im ^ 2 ≠ 0 := by
    simpa using normSq_ne_zero' z hz
  convert hg.log hne using 1
  rw [Complex.normSq_apply]
  simp only [add_zero]
  ring

theorem deriv_im (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ => u (z + t * Complex.I)) (2 * z.im / Complex.normSq z) 0 := by
  have hfun : (fun t : ℝ => u (z + t * Complex.I)) =
      fun t => Real.log (z.re ^ 2 + (z.im + t) ^ 2) := by
    funext t
    simp only [u, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.mul_im]
    congr 1
    ring
  rw [hfun]
  have hg : HasDerivAt (fun t : ℝ => z.re ^ 2 + (z.im + t) ^ 2) (2 * z.im) 0 := by
    have h1 := (((hasDerivAt_id' (0 : ℝ)).const_add z.im).pow 2).const_add (z.re ^ 2)
    refine h1.congr_deriv ?_
    norm_num
  have hne : z.re ^ 2 + (z.im + 0) ^ 2 ≠ 0 := by
    simpa using normSq_ne_zero' z hz
  convert hg.log hne using 1
  rw [Complex.normSq_apply]
  simp only [add_zero]
  ring

theorem wirtinger (z : ℂ) (hz : z ≠ 0) :
    (((2 * z.re / Complex.normSq z : ℝ) : ℂ) - ((2 * z.im / Complex.normSq z : ℝ) : ℂ) *
      Complex.I) / 2 = z⁻¹ := by
  have hn : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  apply Complex.ext
  · simp [Complex.inv_re]
    field_simp
  · simp [Complex.inv_im]
    field_simp

theorem not_memLp (r : ℝ) (hr : 0 < r) :
    ¬ MemLp (fun z : ℂ => z⁻¹) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := by
  intro hmem
  have hint : IntegrableOn (fun z : ℂ => ‖z⁻¹‖ ^ 2) (Metric.ball (0 : ℂ) r) :=
    (memLp_two_iff_integrable_sq_norm hmem.1).mp hmem
  have hfun : (fun z : ℂ => ‖z⁻¹‖ ^ 2) = fun z : ℂ => (fun y : ℝ => (y ^ 2)⁻¹) ‖z‖ := by
    funext z
    simp [norm_inv, inv_pow]
  rw [hfun] at hint
  replace hint := (integrableOn_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun y : ℝ => (y ^ 2)⁻¹) (r := r)).mp hint
  rw [Complex.finrank_real_complex] at hint
  have h3 : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Set.Ioo 0 r) := by
    refine hint.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have hy0 : y ≠ 0 := hy.1.ne'
    simp only [smul_eq_mul, Real.rpow_neg_one]
    field_simp
    ring
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hr] at h3
  norm_num at h3

end OMA.P_mo_426454

open OMA.P_mo_426454 in
theorem OMA.solution : type_of% @OMA.S_mo_426454.main := by
  refine ⟨fun z hz => ⟨_, _, deriv_re z hz, deriv_im z hz, wirtinger z hz⟩, not_memLp⟩
