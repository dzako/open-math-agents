import OMAStatements.S_mo_438415
import Mathlib

namespace OMA.Aux438415

theorem tan_id (t : ℝ) (ht : Real.cos t ≠ 0) : 1 + Real.tan t ^ 2 = 1 / Real.cos t ^ 2 := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem d1 (a b C y : ℝ) (hb : b ≠ 0) (hy : Real.cos ((a + y) / (2 * b)) ≠ 0) :
    HasDerivAt (OMA.S_mo_438415.h a b C) (Real.tan ((a + y) / (2 * b)) / b) y := by
  have hθ : HasDerivAt (fun y : ℝ => (a + y) / (2 * b)) (1 / (2 * b)) y :=
    ((hasDerivAt_id' y).const_add a).div_const (2 * b)
  have hT0 := (Real.hasDerivAt_tan hy).comp y hθ
  have hT : HasDerivAt (fun y : ℝ => Real.tan ((a + y) / (2 * b)))
      (1 / Real.cos ((a + y) / (2 * b)) ^ 2 * (1 / (2 * b))) y := hT0
  have hP := (hT.pow 2).const_add 1
  have hpos : (1 : ℝ) + Real.tan ((a + y) / (2 * b)) ^ 2 ≠ 0 := by positivity
  have hL := (hP.log hpos).sub_const (Real.log (2 * C * b ^ 2))
  have hL' : HasDerivAt (OMA.S_mo_438415.h a b C)
      (((2 : ℕ) : ℝ) * Real.tan ((a + y) / (2 * b)) ^ (2 - 1)
          * (1 / Real.cos ((a + y) / (2 * b)) ^ 2 * (1 / (2 * b)))
        / (1 + Real.tan ((a + y) / (2 * b)) ^ 2)) y := hL
  have e : Real.tan ((a + y) / (2 * b)) / b
      = ((2 : ℕ) : ℝ) * Real.tan ((a + y) / (2 * b)) ^ (2 - 1)
          * (1 / Real.cos ((a + y) / (2 * b)) ^ 2 * (1 / (2 * b)))
        / (1 + Real.tan ((a + y) / (2 * b)) ^ 2) := by
    rw [tan_id _ hy]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp
  rw [e]
  exact hL'

end OMA.Aux438415

theorem OMA.solution : type_of% @OMA.S_mo_438415.main := by
  intro a b C hb hC x hx
  have hC' : C ≠ 0 := hC.ne'
  have hev : deriv (OMA.S_mo_438415.h a b C) =ᶠ[nhds x] fun y => Real.tan ((a + y) / (2 * b)) / b := by
    have hcont : ContinuousAt (fun y : ℝ => Real.cos ((a + y) / (2 * b))) x :=
      (Real.continuous_cos.comp ((continuous_const.add continuous_id).div_const _)).continuousAt
    filter_upwards [hcont.eventually_ne hx] with y hy
    exact (OMA.Aux438415.d1 a b C y hb hy).deriv
  rw [hev.deriv_eq]
  have hθ : HasDerivAt (fun y : ℝ => (a + y) / (2 * b)) (1 / (2 * b)) x :=
    ((hasDerivAt_id' x).const_add a).div_const (2 * b)
  have hT0 := (Real.hasDerivAt_tan hx).comp x hθ
  have hT : HasDerivAt (fun y : ℝ => Real.tan ((a + y) / (2 * b)))
      (1 / Real.cos ((a + x) / (2 * b)) ^ 2 * (1 / (2 * b))) x := hT0
  have h2 := hT.div_const b
  rw [h2.deriv]
  have hb2 : 0 < b ^ 2 := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hb))
  have hpos : 0 < 2 * C * b ^ 2 := by positivity
  have hexp : Real.exp (OMA.S_mo_438415.h a b C x)
      = (1 + Real.tan ((a + x) / (2 * b)) ^ 2) / (2 * C * b ^ 2) := by
    show Real.exp (Real.log (1 + Real.tan ((a + x) / (2 * b)) ^ 2) - Real.log (2 * C * b ^ 2)) = _
    rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log hpos]
  rw [hexp, OMA.Aux438415.tan_id _ hx]
  field_simp
  try ring
