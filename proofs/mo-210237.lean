import OMAStatements.S_mo_210237
import Mathlib

open Function OMA.S_mo_210237

theorem OMA.iter_fst {α : Type*} (z : α) (step : ℕ → α → α) (n : ℕ) :
    ((stepPair step)^[n] (0, z)).1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; simp only [stepPair, ih]

theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  refine ⟨fun α z step => ⟨rfl, OMA.iter_fst z step, ?_, ?_⟩, ?_⟩
  · intro n; rw [Function.iterate_succ_apply']; simp only [stepPair, OMA.iter_fst]
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; simp only [stepPair, OMA.iter_fst, ih]
  · intro α z step n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; simp only [ih]
