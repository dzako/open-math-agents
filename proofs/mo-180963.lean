import OMAStatements.S_mo_180963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · constructor
    · intro _
      have : (2 * m) ^ 2 + 1 = 4 * (m * m) + 1 := by ring
      rw [this]; omega
    · intro h; omega
  · constructor
    · intro h; omega
    · intro _
      have : (2 * m + 1) ^ 2 + 1 = 4 * (m * m + m) + 2 := by ring
      rw [this]; omega
