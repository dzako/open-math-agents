import OMAStatements.S_mo_413328
import Mathlib

/-!
Direct computation: the norm is preserved by sin^2 + cos^2 = 1, the flow at times 0 and 1
is the identity by cos 0 = cos 2pi = 1 and sin 0 = sin 2pi = 0, and the second coordinate
of the orbit of (1,0) is sin (2 pi t), whose derivative at 0 is 2 pi.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨?_, ?_, ?_, mul_ne_zero two_ne_zero Real.pi_ne_zero⟩
  · intro t x y
    simp only [OMA.S_mo_413328.flow]
    linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  · intro x y
    simp [OMA.S_mo_413328.flow]
  · have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).sin
    have e : (fun t => (OMA.S_mo_413328.flow t 1 0).2) =
        fun t => Real.sin (2 * Real.pi * id t) := by
      funext t
      simp [OMA.S_mo_413328.flow]
    rw [e]
    convert h using 1
    simp
