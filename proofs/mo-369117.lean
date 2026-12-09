import OMAStatements.S_mo_369117
import Mathlib

namespace OMA.H369117

noncomputable def T (x : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, x; 0, 1], by norm_num [Matrix.det_fin_two]⟩

lemma T_add (x y : ℝ) : T (x + y) = T x * T y := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  change (!![1, x + y; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] * !![1, y; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma T_zero : T 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T]

lemma T_neg (x : ℝ) : T (-x) = (T x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← T_add]; simp [T_zero]

end OMA.H369117

theorem OMA.solution : type_of% @OMA.S_mo_369117.main := by
  intro ε hε
  have hd : Dense (AddSubgroup.closure {(1:ℝ), √2} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    simpa using irrational_sqrt_two.inv
  obtain ⟨x, hx, hx0, hxε⟩ := hd.exists_between (show (0:ℝ) < ε from hε)
  refine ⟨OMA.H369117.T x, ?_, ?_, ?_⟩
  · have key : ∀ y ∈ (AddSubgroup.closure {(1:ℝ), √2}),
        OMA.H369117.T y ∈ Subgroup.closure
          ({⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩,
            ⟨!![1, √2; 0, 1], by norm_num [Matrix.det_fin_two]⟩} :
            Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)) := by
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem z hz =>
        rcases hz with rfl | rfl
        · exact Subgroup.subset_closure (Or.inl rfl)
        · exact Subgroup.subset_closure (Or.inr rfl)
      | zero => rw [OMA.H369117.T_zero]; exact one_mem _
      | add a b _ _ ha hb => rw [OMA.H369117.T_add]; exact mul_mem ha hb
      | neg a _ ha => rw [OMA.H369117.T_neg]; exact inv_mem ha
    exact key x hx
  · intro h
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
    simp [OMA.H369117.T] at this
    linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.H369117.T, abs_of_pos hx0, hε, hxε]
