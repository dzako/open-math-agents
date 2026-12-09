import OMAStatements.S_mo_443809
import Mathlib

-- Counterexample: A = diag(1, -1). For every c the spectrum of 1 - cA contains 1 - c and 1 + c,
-- and |1 - c| + |1 + c| ≥ 2, so one of them has norm ≥ 1.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1] with hA
  have hAu : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, hA, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  obtain ⟨c, hc⟩ := h 2 A hAu
  have key : ∀ μ : ℂ, (μ - (1 - c)) * (μ - (1 + c)) = 0 → μ ∈ spectrum ℂ (1 - c • A) := by
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    have hM : algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ - (1 - c • A) =
        Matrix.diagonal ![μ - (1 - c), μ - (1 + c)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hA, Matrix.algebraMap_eq_diagonal, Matrix.one_apply] <;> ring
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hμ]
    exact not_isUnit_zero
  have h1 := hc (1 - c) (key _ (by ring))
  have h2 := hc (1 + c) (key _ (by ring))
  have h3 : ‖(1 - c) + (1 + c)‖ ≤ ‖1 - c‖ + ‖1 + c‖ := norm_add_le _ _
  rw [show (1 - c) + (1 + c) = (2:ℂ) by ring] at h3
  norm_num at h3
  linarith
