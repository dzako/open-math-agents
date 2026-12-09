import OMAStatements.S_mo_406533
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406533.main := by
  intro N _ hN a s z L P D
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not]
  have hPD : z • (1 : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) - (L + D) =
      P.updateRow a (P a + (-s) • Pi.single a 1) := by
    ext i j
    by_cases hi : i = a
    · subst hi
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, P, D,
        Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply, Pi.single_apply]
      by_cases hj : j = i
      · subst hj; simp; ring
      · simp [hj, Ne.symm hj]
    · simp only [Matrix.updateRow_ne hi, P, D, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
      simp [Ne.symm hi]
  rw [hPD, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    Matrix.adjugate_apply]
  constructor <;> intro h <;> linarith
