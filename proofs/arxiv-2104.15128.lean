import OMAStatements.S_arxiv_2104_15128
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  let P := OMA.S_arxiv_2104_15128.normPolynomial b T N
  have h_eq : P.eval 0 - 4 * (P.divX.eval (-4)) = P.eval (-4) := by
    have h1 := congr_arg (eval (-4)) (X_mul_divX_add P)
    simp only [eval_add, eval_mul, eval_X, eval_C] at h1
    rw [coeff_zero_eq_eval_zero] at h1
    linear_combination h1
  have h0 : P.eval 0 = Algebra.norm A T ^ 2 := by
    change (evalRingHom (0 : A)) ((Matrix.of fun i j =>
      X * C (Algebra.leftMulMatrix b N i j) + C (Algebra.leftMulMatrix b (T ^ 2) i j)).det) =
      Algebra.norm A T ^ 2
    rw [RingHom.map_det]
    have hm : (evalRingHom (0 : A)).mapMatrix (Matrix.of fun i j =>
        X * C (Algebra.leftMulMatrix b N i j) + C (Algebra.leftMulMatrix b (T ^ 2) i j)) =
        Algebra.leftMulMatrix b (T ^ 2) := by
      ext i j
      simp
    rw [hm, ← Algebra.norm_eq_matrix_det b, map_pow]
  have hm4 : P.eval (-4) = Algebra.norm A (T ^ 2 - 4 * N) := by
    change (evalRingHom (-4 : A)) ((Matrix.of fun i j =>
      X * C (Algebra.leftMulMatrix b N i j) + C (Algebra.leftMulMatrix b (T ^ 2) i j)).det) =
      Algebra.norm A (T ^ 2 - 4 * N)
    rw [RingHom.map_det]
    have hm : (evalRingHom (-4 : A)).mapMatrix (Matrix.of fun i j =>
        X * C (Algebra.leftMulMatrix b N i j) + C (Algebra.leftMulMatrix b (T ^ 2) i j)) =
        Algebra.leftMulMatrix b (T ^ 2 - 4 * N) := by
      have hmat : Algebra.leftMulMatrix b (T ^ 2 - 4 * N) =
          Algebra.leftMulMatrix b (T ^ 2) - (4 : A) • Algebra.leftMulMatrix b N := by
        rw [map_sub, show (4 : B) * N = (4 : A) • N by rw [Algebra.smul_def, map_ofNat], map_smul]
      rw [hmat]
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom,
        eval_add, eval_mul, eval_X, eval_C, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hm, ← Algebra.norm_eq_matrix_det b]
  rw [← h0, ← hm4]
  exact h_eq
