import OMAStatements.S_mo_191179
import Mathlib

/-!
# Proof of `OMA.S_mo_191179.main`

For any real constants `A, B, C` with `A ≠ 0`, `u A C x y = C * x^2 - A * y^2` is continuous on
`ℝ × ℝ`, has first and second partial derivatives `2*C*x`, `-2*A*y`, `2*C`, `0`, `-2*A` satisfying
`A * (2*C) + 2*B*0 + C * (-2*A) = 0`, and violates linearity at `(0, 0), (0, 2), (0, 1)`.
-/

namespace OMA.P_mo_191179

private lemma solution_aux : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [OMA.S_mo_191179.u]
    fun_prop
  · intro x y
    constructor
    · dsimp [OMA.S_mo_191179.u]
      have h1 : HasDerivAt (fun t : ℝ => C * t ^ 2 - A * y ^ 2) (C * (↑2 * x ^ (2 - 1))) x :=
        ((hasDerivAt_pow 2 x).const_mul C).sub_const (A * y ^ 2)
      convert h1 using 1
      norm_num
      ring
    · dsimp [OMA.S_mo_191179.u]
      have h2 : HasDerivAt (fun t : ℝ => C * x ^ 2 - A * t ^ 2) (-(A * (↑2 * y ^ (2 - 1)))) y :=
        ((hasDerivAt_pow 2 y).const_mul A).const_sub (C * x ^ 2)
      convert h2 using 1
      norm_num
      ring
  · intro x y
    refine ⟨?_, hasDerivAt_const y (2 * C * x), ?_⟩
    · simpa using (hasDerivAt_id x).const_mul (2 * C)
    · simpa using (hasDerivAt_id y).const_mul (-2 * A)
  · ring
  · dsimp [OMA.S_mo_191179.u]
    intro h
    apply hA
    linarith

end OMA.P_mo_191179

theorem OMA.solution : type_of% @OMA.S_mo_191179.main := OMA.P_mo_191179.solution_aux
