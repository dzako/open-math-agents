import OMAStatements.S_mo_311259
import Mathlib

open Matrix OMA.S_mo_311259

-- Use the displayed tridiagonal family in dimension two.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311259.main) := by
  intro h
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]
  let N := blockMatrix 2 2 B + 1
  let u : (Fin 2 ⊕ Fin 2) → ℂ := fun _ => 1
  let v : (Fin 2 ⊕ Fin 2) → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)
  have left_ne_right (i j : Fin 2) : (Sum.inl i : Fin 2 ⊕ Fin 2) ≠ Sum.inr j := by
    intro hij
    cases hij
  have right_ne_left (i j : Fin 2) : (Sum.inr i : Fin 2 ⊕ Fin 2) ≠ Sum.inl j := by
    intro hij
    cases hij
  have hu : N *ᵥ u = 0 := by
    funext i
    rcases i with i | i <;> fin_cases i <;>
      norm_num [N, B, u, blockMatrix, endpointMatrix, mulVec_apply_eq_sum,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply, Matrix.diagonal_apply]
    all_goals norm_num [left_ne_right, right_ne_left]
  have hv : N *ᵥ v = u := by
    funext i
    rcases i with i | i <;> fin_cases i <;>
      norm_num [N, B, u, v, blockMatrix, endpointMatrix, mulVec_apply_eq_sum,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply, Matrix.diagonal_apply]
    all_goals norm_num [left_ne_right, right_ne_left]
  obtain ⟨P, Q, e, hPQ, hQP, hM⟩ := h 2 (by decide) 2 (by norm_num) B
  have hN : Q * N = diagonal (fun i => e i + 1) * Q := by
    dsimp [N]
    rw [hM, mul_add, mul_one, ← mul_assoc, ← mul_assoc, hQP, one_mul]
    have he : diagonal (fun i => e i + 1) = diagonal e + 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [he, add_mul, one_mul]
  have hcoord (z : (Fin 2 ⊕ Fin 2) → ℂ) (i : Fin 2 ⊕ Fin 2) :
      (Q *ᵥ (N *ᵥ z)) i = (e i + 1) * (Q *ᵥ z) i := by
    rw [mulVec_mulVec, hN, ← mulVec_mulVec, mulVec_diagonal]
  have hzero : Q *ᵥ u = 0 := by
    funext i
    have h1 := hcoord u i
    rw [hu, mulVec_zero, Pi.zero_apply] at h1
    have h2 := hcoord v i
    rw [hv] at h2
    rcases mul_eq_zero.mp h1.symm with he | hi
    · simpa [he] using h2
    · exact hi
  have heq := congrArg (fun z => P *ᵥ z) hzero
  rw [mulVec_mulVec, hPQ, one_mulVec, mulVec_zero] at heq
  exact one_ne_zero (congrFun heq (Sum.inl 0))
