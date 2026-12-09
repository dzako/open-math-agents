import OMAStatements.S_mo_295150
import Mathlib

open MvPolynomial OMA.S_mo_295150 in
theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  intro i j
  have h2 : ∀ k : Fin 7, pderiv k (2 : MvPolynomial (Fin 7) ℝ) = 0 := fun k => by
    rw [show (2 : MvPolynomial (Fin 7) ℝ) = C 2 from (map_ofNat C 2).symm]; exact pderiv_C
  fin_cases i <;> fin_cases j <;>
    simp [act, fields, invariants, Fin.sum_univ_seven, pderiv_X, Pi.single_apply, h2] <;> ring
