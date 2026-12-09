import OMAStatements.S_mo_75127
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75127.main) := by
  intro h
  let S : Submonoid OMA.S_mo_75127.Mat :=
    { carrier := {M | ((M 1 0 : ℤ) : ZMod 5) = 0 ∧
        (((M 0 0 : ℤ) : ZMod 5) = 1 ∨ ((M 0 0 : ℤ) : ZMod 5) = -1)}
      mul_mem' := by
        rintro M N ⟨hM1, hM2⟩ ⟨hN1, hN2⟩
        simp only [Set.mem_setOf_eq, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add,
          Int.cast_mul, hM1, hN1, mul_zero, zero_mul, add_zero, zero_add, true_and]
        rcases hM2 with h1 | h1 <;> rcases hN2 with h2 | h2 <;> simp [h1, h2]
      one_mem' := by simp }
  have hcl : Submonoid.closure OMA.S_mo_75127.elementary ≤ S := by
    rw [Submonoid.closure_le]
    intro M hM
    simp only [OMA.S_mo_75127.elementary, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S] <;> decide
  have hP := h !![2, -1; 5, -2] !![-2, 5; -1, 2]
    (by norm_num [Matrix.det_fin_two])
    (by norm_num [Matrix.det_fin_two])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_75127.smithForm, Matrix.mul_apply, Fin.sum_univ_two])
  have h2 := (hcl hP).2
  revert h2
  simp
  decide
