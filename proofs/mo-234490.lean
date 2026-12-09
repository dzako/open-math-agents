import OMAStatements.S_mo_234490
import Mathlib

/-!
By the product rule the derivative is A θ v^(θ-1) H v + A v^θ H' v = 1. Multiplying by v and using
v^(θ-1) v = v^θ and A v^θ H v = v - I gives v A v^θ H' v = v - θ (v - I); multiplying by H v and
substituting A v^θ H v = v - I once more gives the identity (a linear combination).
-/

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH e1 hd
  have h1 : HasDerivAt (fun x : ℝ => x ^ θ) (θ * v ^ (θ - 1)) v :=
    Real.hasDerivAt_rpow_const (Or.inl hv.ne')
  have h2 : HasDerivAt (fun x : ℝ => A * x ^ θ * H x)
      (A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v) v :=
    (h1.const_mul A).mul hH.hasDerivAt
  rw [h2.deriv] at hd
  have e3 : v ^ (θ - 1) * v = v ^ θ := by
    rw [Real.rpow_sub_one hv.ne', div_mul_cancel₀ _ hv.ne']
  linear_combination (-v * deriv H v - θ * H v) * e1 + v * H v * hd - A * θ * H v * H v * e3
