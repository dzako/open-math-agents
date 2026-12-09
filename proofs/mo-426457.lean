import OMAStatements.S_mo_426457
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_426457.main := by
  refine ⟨fun x y => x^2 - y^2, ?_, ?_, ?_⟩
  · exact (contDiff_fst.pow 2).sub (contDiff_snd.pow 2)
  · intro x y
    have e1 : deriv (fun t : ℝ => t^2 - y^2) = fun t => 2 * t := by
      funext t
      have : HasDerivAt (fun t : ℝ => t^2 - y^2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).sub_const (y^2)
      exact this.deriv
    have e2 : deriv (fun t : ℝ => x^2 - t^2) = fun t => -2 * t := by
      funext t
      have : HasDerivAt (fun t : ℝ => x^2 - t^2) (-2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub (x^2)
      exact this.deriv
    have e3 : deriv (fun t : ℝ => 2 * t) x = 2 := by
      have : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2:ℝ)
      exact this.deriv
    have e4 : deriv (fun t : ℝ => -2 * t) y = -2 := by
      have : HasDerivAt (fun t : ℝ => -2 * t) (-2) y :=
        ((hasDerivAt_id y).const_mul (-2:ℝ)).congr_deriv (mul_one _)
      exact this.deriv
    show deriv (deriv (fun t : ℝ => t^2 - y^2)) x + deriv (deriv (fun t : ℝ => x^2 - t^2)) y = 0
    rw [e1, e2, e3, e4]
    ring
  · refine ⟨(1/2, 0), (-1/2, 0), ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
