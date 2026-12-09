import OMAStatements.S_mo_381310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381310.main := by
  intro f g
  ext x
  simp only [Set.mem_setOf_eq, OMA.S_mo_381310.detector, Complex.ofReal_eq_zero]
  constructor
  · intro h
    have h1 := Complex.normSq_nonneg (f x)
    have h2 := Complex.normSq_nonneg (g x)
    exact ⟨Complex.normSq_eq_zero.mp (by linarith), Complex.normSq_eq_zero.mp (by linarith)⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]
