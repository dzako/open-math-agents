import OMAStatements.S_mo_204369
import Mathlib

/-!
Complete the square: -t^2 - s t = s^2/4 - (t + s/2)^2. Translation invariance and the Gaussian
integral give sqrt(pi) exp(s^2/4). Hence the log of the transform is log(sqrt pi) + s^2/4, whose
derivatives are s/2, 1/2 and then 0, and every further derivative of 0 is 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204369.main := by
  have h1 : ∀ s, OMA.S_mo_204369.gaussianLaplace s =
      Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) := by
    intro s
    unfold OMA.S_mo_204369.gaussianLaplace
    calc ∫ t : ℝ, Real.exp (-t ^ 2 - s * t)
        = ∫ t : ℝ, Real.exp (s ^ 2 / 4) * Real.exp (-1 * (t + s / 2) ^ 2) := by
          congr 1
          funext t
          rw [← Real.exp_add]
          congr 1
          ring
      _ = Real.exp (s ^ 2 / 4) * ∫ t : ℝ, Real.exp (-1 * (t + s / 2) ^ 2) :=
          MeasureTheory.integral_const_mul _ _
      _ = Real.exp (s ^ 2 / 4) * Real.sqrt (Real.pi / 1) := by
          congr 1
          exact (MeasureTheory.integral_add_right_eq_self
            (fun t => Real.exp (-1 * t ^ 2)) (s / 2)).trans (integral_gaussian 1)
      _ = Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) := by
          rw [div_one, mul_comm]
  have hL : (fun x => Real.log (OMA.S_mo_204369.gaussianLaplace x)) =
      fun x => Real.log (Real.sqrt Real.pi) + x * x / 4 := by
    funext x
    rw [h1, Real.log_mul (Real.sqrt_ne_zero'.2 Real.pi_pos) (Real.exp_ne_zero _), Real.log_exp]
    ring
  have d1 : deriv (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x * x / 4) = fun x => x / 2 := by
    funext x
    have h : HasDerivAt (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x * x / 4)
        ((1 * x + x * 1) / 4) x := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 4).const_add
      (Real.log (Real.sqrt Real.pi))
    rw [h.deriv]
    ring
  have d2 : deriv (fun x : ℝ => x / 2) = fun _ => 1 / 2 := by
    funext x
    exact ((hasDerivAt_id' x).div_const 2).deriv
  have hD3 : deriv (deriv (deriv (fun x => Real.log (OMA.S_mo_204369.gaussianLaplace x)))) =
      fun _ => 0 := by
    rw [hL, d1, d2, deriv_const']
  refine ⟨h1, fun s => ?_, fun n => ?_⟩
  · rw [hD3]
  · rw [hD3]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, deriv_const', ih]
