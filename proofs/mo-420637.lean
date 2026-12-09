import OMAStatements.S_mo_420637
import Mathlib

lemma OMA.Z420637.all (v : OMA.S_mo_420637.Mat) :
    v ∈ OMA.S_mo_420637.zariskiClosure (OMA.S_mo_420637.orbit 1) := by
  intro f hf
  let D : MvPolynomial (Fin 2 × Fin 2) ℂ :=
    MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)
  have hD : ∀ w : OMA.S_mo_420637.Mat,
      MvPolynomial.eval (fun ij => w ij.1 ij.2) D = w.det := by
    intro w
    simp [D, Matrix.det_fin_two]
  have hfD : f * D = 0 := by
    apply MvPolynomial.funext
    intro x
    let w : OMA.S_mo_420637.Mat := fun i j => x (i, j)
    have hx : x = fun ij => w ij.1 ij.2 := rfl
    rw [hx, map_mul, hD, map_zero]
    by_cases hdet : w.det = 0
    · rw [hdet, mul_zero]
    · have hmem : w ∈ OMA.S_mo_420637.orbit 1 :=
        ⟨Matrix.nonsingInvUnit w (isUnit_iff_ne_zero.mpr hdet), by simp; rfl⟩
      rw [hf w hmem, zero_mul]
  have hD0 : D ≠ 0 := by
    intro h
    have := hD 1
    rw [h, map_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hf0 : f = 0 := (mul_eq_zero.mp hfD).resolve_right hD0
  rw [hf0, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_420637.main := by
  refine ⟨OMA.Z420637.all 0, fun t => !![1, t; 0, 0], fun t => OMA.Z420637.all _, ?_⟩
  rintro s t ⟨g, hg⟩
  have h00 := congrFun (congrFun hg 0) 0
  have h01 := congrFun (congrFun hg 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  rw [h00] at h01
  simpa using h01
