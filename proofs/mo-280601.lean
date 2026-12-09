import OMAStatements.S_mo_280601
import Mathlib

/-!
Each coordinate is ±1/s and (1/s)^2 = 1/3 since s^2 = 3, so every sum is a direct
computation: three equal-sign products on the diagonal, one plus two minus off it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s _ h3
  have key : s⁻¹ * s⁻¹ = 1 / 3 := by
    rw [← mul_inv, ← sq, h3, one_div]
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ <;> simp [OMA.S_mo_280601.p, Fin.sum_univ_three] <;>
      linear_combination 3 * key
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h <;> simp [OMA.S_mo_280601.p, Fin.sum_univ_three] at h ⊢ <;>
      linear_combination (-1) * key
