import OMAStatements.S_oeis_a037109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a037109.main := by
  refine ⟨fun n => OMA.S_oeis_a037109.a037109Step^[n] 3, ⟨rfl, fun n => ?_⟩, ?_⟩
  · exact Function.iterate_succ_apply' _ _ _
  · rintro b ⟨h0, hs⟩
    funext n
    induction n with
    | zero => exact h0
    | succ k ih => rw [hs k, ih]; exact (Function.iterate_succ_apply' _ _ _).symm
