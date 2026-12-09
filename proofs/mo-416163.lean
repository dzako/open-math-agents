import OMAStatements.S_mo_416163
import Mathlib

open OMA.S_mo_416163 in
theorem OMA.h1 (g : Mat) (a : Tensor) :
    hyper (act1 g a) = (Matrix.det g) ^ 2 * hyper a := by
  rw [Matrix.det_fin_two]
  simp only [hyper, act1, Fin.sum_univ_two]
  ring

open OMA.S_mo_416163 in
theorem OMA.h2 (g : Mat) (a : Tensor) :
    hyper (act2 g a) = (Matrix.det g) ^ 2 * hyper a := by
  rw [Matrix.det_fin_two]
  simp only [hyper, act2, Fin.sum_univ_two]
  ring

open OMA.S_mo_416163 in
theorem OMA.h3 (g : Mat) (a : Tensor) :
    hyper (act3 g a) = (Matrix.det g) ^ 2 * hyper a := by
  rw [Matrix.det_fin_two]
  simp only [hyper, act3, Fin.sum_univ_two]
  ring

open OMA.S_mo_416163 in
theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  refine ⟨fun g a hg => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [OMA.h1, hg]; ring
    · rw [OMA.h2, hg]; ring
    · rw [OMA.h3, hg]; ring
  · refine ⟨fun _ _ _ => 0, fun i j k => if i = j ∧ j = k then 1 else 0, ?_⟩
    simp [hyper]
