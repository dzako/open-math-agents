import OMAStatements.S_mo_106899
import Mathlib

open OMA.S_mo_106899 in
theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by
  intro R _ n A B
  have hA : UnitUpper (liftA A) := by
    constructor
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
      simp only [liftA]
      rcases h with h | ⟨h1, h2⟩
      · have hne : p1 ≠ q1 := h.ne'
        rw [if_neg hne, if_neg]
        rintro ⟨rfl, rfl⟩
        exact absurd (show (1 : Fin 3) < 0 from h) (by decide)
      · have h1' : p1 = q1 := h1
        have hne : p2 ≠ q2 := h2.ne'
        rw [if_pos h1', if_neg hne]
    · intro p
      simp [liftA]
  have hB : UnitUpper (liftB B) := by
    constructor
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
      simp only [liftB]
      rcases h with h | ⟨h1, h2⟩
      · have hne : p1 ≠ q1 := h.ne'
        rw [if_neg hne, if_neg]
        rintro ⟨rfl, rfl⟩
        exact absurd (show (2 : Fin 3) < 1 from h) (by decide)
      · have h1' : p1 = q1 := h1
        have hne : p2 ≠ q2 := h2.ne'
        rw [if_pos h1', if_neg hne]
    · intro p
      simp [liftB]
  refine ⟨hA, hB, ?_⟩
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases p1 <;> fin_cases q1 <;>
    simp [liftA, liftB, Matrix.mul_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
