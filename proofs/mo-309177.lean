import OMAStatements.S_mo_309177
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  split_ifs with hx
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    nlinarith [sq_nonneg z]
  · push_neg at hx
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    have hnn : 0 ≤ x + 1 := by linarith
    have hsq : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt hnn
    have hsqnn : 0 ≤ Real.sqrt (x + 1) := Real.sqrt_nonneg _
    constructor
    · intro h
      have hz2 : z ^ 2 ≤ Real.sqrt (x + 1) ^ 2 := by linarith
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      nlinarith
