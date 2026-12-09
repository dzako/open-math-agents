import OMAStatements.S_mo_363141
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363141.main) := by
  intro h
  have c2 : (![1, 1, -1, -1] : Fin 4 → ℝ) 2 = -1 := by simp
  have c3 : (![1, 1, -1, -1] : Fin 4 → ℝ) 3 = -1 := by simp
  have d2 : (![2, 2, -2, -2] : Fin 4 → ℝ) 2 = -2 := by simp
  have d3 : (![2, 2, -2, -2] : Fin 4 → ℝ) 3 = -2 := by simp
  have hdet : (∑ i : Fin 4, Matrix.vecMulVec
      (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec
        (fun _ : Fin 1 => (![1, 1, -1, -1] : Fin 4 → ℝ) i))
      (((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec
        (fun _ : Fin 1 => (![2, 2, -2, -2] : Fin 4 → ℝ) i))).det = 1 := by
    rw [Matrix.det_fin_one]
    norm_num [Fin.sum_univ_four, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, c2, c3, d2, d3]
  obtain ⟨X, hX1, hX2, hX3⟩ := h 1 4 (fun i _ => (![1, 1, -1, -1] : Fin 4 → ℝ) i)
    (fun i _ => (![2, 2, -2, -2] : Fin 4 → ℝ) i)
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (by
      funext j
      norm_num [Fin.sum_univ_four, c2, c3, d2, d3])
    (by
      funext j
      norm_num [Fin.sum_univ_four, c2, c3, d2, d3])
    (by
      rw [Submodule.eq_top_iff']
      intro v
      have hv : v = (v 0) • (fun _ : Fin 1 => (1 : ℝ)) := by
        funext j
        fin_cases j
        simp
      rw [hv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, ?_⟩)
      funext j
      simp)
    (by
      rw [Submodule.eq_top_iff']
      intro v
      have hv : v = (v 0 / 2) • (fun _ : Fin 1 => (2 : ℝ)) := by
        funext j
        fin_cases j
        simp
      rw [hv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, ?_⟩)
      funext j
      simp)
    (Matrix.PosDef.one.smul (by norm_num))
    (Matrix.PosDef.one.smul (by norm_num))
    (by
      ext i j
      fin_cases i
      fin_cases j
      norm_num [Fin.sum_univ_four, Matrix.sum_apply, Matrix.vecMulVec_apply, c2, c3, d2, d3])
    (by
      ext i j
      fin_cases i
      fin_cases j
      norm_num [Fin.sum_univ_four, Matrix.sum_apply, Matrix.vecMulVec_apply, c2, c3, d2, d3])
    (Or.inl hdet)
  rw [hdet, Matrix.det_fin_one] at hX2
  have h0 := congrFun (hX3 0) 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hX2] at h0
