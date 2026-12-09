import OMAStatements.S_mo_407314
import Mathlib

theorem m407314_fderiv (A : Matrix (Fin 2) (Fin 2) ℝ) (x η : Fin 2 → ℝ) :
    fderiv ℝ (fun z : Fin 2 → ℝ => Matrix.mulVec A z) x η = Matrix.mulVec A η := by
  have h : HasFDerivAt (fun z : Fin 2 → ℝ => Matrix.mulVec A z)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) x :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).hasFDerivAt
  rw [h.fderiv]
  rfl

noncomputable def m407314_g (t : ℝ) : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407314.main) := by
  rintro ⟨N, hdef, C, hC, hbound⟩
  let e1 : {x : Fin 2 → ℝ // x ≠ 0} := ⟨![1, 0], by
    intro h; have := congrFun h 0; simp at this⟩
  let v2 : Fin 2 → ℝ := ![0, 1]
  have hfix : ∀ t : ℝ, e1.1 = Matrix.mulVec (m407314_g t).1 e1.1 := by
    intro t
    ext i; fin_cases i <;> simp [e1, m407314_g, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmv : ∀ t : ℝ, Matrix.mulVec (m407314_g t).1 v2 = ![t, 1] := by
    intro t
    ext i; fin_cases i <;> simp [v2, m407314_g, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : ∀ t : ℝ, N e1 ![t, 1] ≤ C * N e1 v2 := by
    intro t
    have := hbound (m407314_g t) e1 e1 (hfix t) v2
    rwa [m407314_fderiv, hmv] at this
  have hpos : 0 < N e1 e1.1 := by
    rcases (apply_nonneg (N e1) e1.1).lt_or_eq with h | h
    · exact h
    · exact absurd (hdef e1 e1.1 h.symm) e1.2
  have hkey : ∀ t : ℝ, |t| * N e1 e1.1 ≤ (C + 1) * N e1 v2 := by
    intro t
    have hsplit : t • e1.1 = ![t, 1] - v2 := by
      ext i; fin_cases i <;> simp [e1, v2]
    have := map_sub_le_add (N e1) ![t, 1] v2
    rw [← hsplit, map_smul_eq_mul, Real.norm_eq_abs] at this
    linarith [h1 t]
  have hv2 : 0 ≤ N e1 v2 := apply_nonneg _ _
  have := hkey (((C + 1) * N e1 v2 + 1) / N e1 e1.1)
  rw [abs_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne'] at this
  linarith
