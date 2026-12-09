import OMAStatements.S_arxiv_2105_00737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_00737.main := by
  intro n m a b α κ t x y _ _ _ _ _ _
  have key : (fun modes : ℤ × ℤ =>
      OMA.S_arxiv_2105_00737.interaction n m a b α κ t x y m n modes -
      OMA.S_arxiv_2105_00737.interaction n m a b α κ t x y n m modes) = fun _ => 0 := by
    funext modes
    unfold OMA.S_arxiv_2105_00737.interaction
    simp only
    ring
  have key2 : ∀ modes : ℤ × ℤ,
      OMA.S_arxiv_2105_00737.interaction n m a b α κ t x y m n modes =
      OMA.S_arxiv_2105_00737.interaction n m a b α κ t x y n m modes := by
    intro modes
    have := congrFun key modes
    simpa [sub_eq_zero] using this
  intro first second
  refine ⟨?_, ?_⟩
  · simp only [first, second]
    rw [key]
    exact hasSum_zero
  · have : first = second := funext key2
    rw [this]; ring
