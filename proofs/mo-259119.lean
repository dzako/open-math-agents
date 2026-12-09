import OMAStatements.S_mo_259119
import Mathlib

/-!
All four identities hold term by term: cos (k (t + 2π)) = cos (k t + k 2π) = cos (k t) for an
integer k, and cos (k (-t)) = cos (k t) since cos is even. Rewriting under the sums suffices.
-/

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y S
  have hp : ∀ (k : ℤ) (t : ℝ), Real.cos ((k : ℝ) * (t + 2 * Real.pi)) = Real.cos ((k : ℝ) * t) :=
    fun k t => by rw [mul_add, Real.cos_add_int_mul_two_pi]
  have hn : ∀ (k : ℤ) (t : ℝ), Real.cos ((k : ℝ) * (-t)) = Real.cos ((k : ℝ) * t) :=
    fun k t => by rw [mul_neg, Real.cos_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [S, hp]
  · simp only [S, hn]
  · simp only [S, hp]
  · simp only [S, hn]
