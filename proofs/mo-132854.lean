import OMAStatements.S_mo_132854
import Mathlib

/-!
Each summand is nonnegative (it vanishes at zero by linearity and is positive elsewhere), and the
summand of the nonzero component is positive. Invariance is a direct rewrite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η hω hη hJ hK
  have h1 : ∀ e, 0 ≤ ω e (J e) := fun e => by
    by_cases he : e = 0
    · simp [he]
    · exact (hω e he).le
  have h2 : ∀ f, 0 ≤ η f (K f) := fun f => by
    by_cases hf : f = 0
    · simp [hf]
    · exact (hη f hf).le
  refine ⟨fun e f h => ?_, fun e₁ e₂ f₁ f₂ => by rw [hJ, hK]⟩
  rcases h with he | hf
  · linarith [hω e he, h2 f]
  · linarith [hη f hf, h1 e]
