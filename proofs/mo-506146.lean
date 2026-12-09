import OMAStatements.S_mo_506146
import Mathlib
open OMA.S_mo_506146
private def pts : Fin 3 → ℂ := ![1,-1,Complex.I]
private def val : Fin 3 → M 1 := ![1,1,-1]
private lemma pn (k : Fin 3) : ‖pts k‖ = 1 := by fin_cases k <;> simp [pts]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506146.main) := by
  intro h
  obtain ⟨N,D,hu,hi⟩ := h 1 1 (by decide) pts (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [pts, Complex.ext_iff]) pn val
    (by intro k; fin_cases k <;> simp [val, Matrix.mem_unitaryGroup_iff])
  have he (k : Fin 3) : ev N (pts k) = val k * ev D (pts k) := by
    rw [← hi k, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hu _ (pn k)).1, Matrix.mul_one]
  have a := he 0
  have b := he 1
  simp [ev, Fin.sum_univ_two, pts, val] at a b
  have e0 : N 0 = D 0 := by linear_combination (norm := module) (2:ℂ)⁻¹ • a + (2:ℂ)⁻¹ • b
  have eq : N = D := by funext k; fin_cases k; exact e0; exact add_left_cancel (e0 ▸ a)
  have c := hi 2
  rw [eq, Matrix.mul_nonsing_inv _ (hu _ (pn 2)).1] at c
  change (1 : M 1) = -1 at c
  norm_num [← Matrix.ext_iff] at c
