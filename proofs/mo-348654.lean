import OMAStatements.S_mo_348654

theorem OMA.X_mo_348654.mul (a b : ℝ) :
    OMA.S_mo_348654.axisRotation a * OMA.S_mo_348654.axisRotation b =
      OMA.S_mo_348654.axisRotation (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_348654.axisRotation, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add,
      Real.sin_add] <;> ring

open Matrix in
theorem OMA.X_mo_348654.orth (a : ℝ) :
    (OMA.S_mo_348654.axisRotation a)ᵀ * OMA.S_mo_348654.axisRotation a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_348654.axisRotation, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    nlinarith [Real.sin_sq_add_cos_sq a]

theorem OMA.X_mo_348654.det (a : ℝ) : (OMA.S_mo_348654.axisRotation a).det = 1 := by
  simp [OMA.S_mo_348654.axisRotation, Matrix.det_fin_three]
  nlinarith [Real.sin_sq_add_cos_sq a]

theorem OMA.X_mo_348654.cont (α : ℝ) : Continuous (fun t : ℝ => OMA.S_mo_348654.axisRotation (t * α)) := by
  unfold OMA.S_mo_348654.axisRotation
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  intro α β
  refine ⟨OMA.X_mo_348654.cont α, OMA.X_mo_348654.cont β, ?_, fun t => ⟨OMA.X_mo_348654.orth _,
    OMA.X_mo_348654.det _, OMA.X_mo_348654.orth _, OMA.X_mo_348654.det _, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_348654.axisRotation]
  · rw [OMA.X_mo_348654.mul, OMA.X_mo_348654.mul, add_comm]
