import OMAStatements.S_mo_449465
import Mathlib

/-!
The matrix mulT squares to zero. For the first part take u = 1 and v = 2 • 1.
For the second part, gauge b * mulT = mulT while 2 • mulT * gauge a = 2 • mulT,
and the entries (1,0) would give 1 = 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_449465.main := by
  dsimp only
  refine ⟨⟨1, (2 : ℚ) • 1, isUnit_one,
    ⟨⟨(2 : ℚ) • 1, (1 / 2 : ℚ) • 1, by rw [smul_mul_smul_comm, one_mul]; norm_num,
      by rw [smul_mul_smul_comm, one_mul]; norm_num⟩, rfl⟩, by simp, by simp, by simp⟩, ?_⟩
  rintro ⟨a, b, h⟩
  have h10 := congrFun (congrFun h 1) 0
  norm_num [OMA.S_mo_449465.gauge, OMA.S_mo_449465.mulT, Matrix.mul_apply, Fin.sum_univ_two] at h10
