import OMAStatements.S_mo_435903
import Mathlib

open OMA.S_mo_435903

noncomputable def AA : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![Matrix.diagonal ![1, 0, 1], Matrix.diagonal ![0, 1, 1]]

noncomputable def BB : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, -1]

noncomputable def XT (T : ℝ) : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 1; -1 / T, 1 / T, 0]
noncomputable def YT (T : ℝ) : Matrix (Fin 3) (Fin 2) ℝ := !![1, -T; -1, -T; 0, T]

lemma entry3 (X : Matrix (Fin 2) (Fin 3) ℝ) (Y : Matrix (Fin 3) (Fin 2) ℝ) (d : Fin 3 → ℝ)
    (j k : Fin 2) : (X * Matrix.diagonal d * Y) j k =
      X j 0 * d 0 * Y 0 k + X j 1 * d 1 * Y 1 k + X j 2 * d 2 * Y 2 k := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_diagonal]

lemma loss_expand (X : Matrix (Fin 2) (Fin 3) ℝ) (Y : Matrix (Fin 3) (Fin 2) ℝ) :
    loss AA BB X Y =
      (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1) ^ 2 + (X 0 0 * Y 0 1 + X 0 2 * Y 2 1) ^ 2 + (X 1 0 * Y 0 0 + X 1 2 * Y 2 0) ^ 2 + (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1) ^ 2 +
      ((X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1) ^ 2 + (X 0 1 * Y 1 1 + X 0 2 * Y 2 1) ^ 2 + (X 1 1 * Y 1 0 + X 1 2 * Y 2 0) ^ 2 + (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1) ^ 2) := by
  unfold loss
  simp only [Fin.sum_univ_two, Matrix.sub_apply, AA, BB, Matrix.cons_val_zero, Matrix.cons_val_one,
    entry3, Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
    Matrix.tail_cons]
  ring

lemma loss_T (T : ℝ) (hT : 0 < T) : loss AA BB (XT T) (YT T) = 2 / T ^ 2 := by
  rw [loss_expand]
  simp [XT, YT]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_435903.main := by
  refine ⟨2, 3, 2, 2, AA, BB, ?_, ?_⟩
  · intro i j k hjk
    fin_cases i <;> simp [AA, Matrix.diagonal_apply_ne _ hjk]
  · rintro ⟨X, Y, hmin⟩
    have hL0 : 0 < loss AA BB X Y := by
      rw [loss_expand]
      by_contra hcon
      rw [not_lt] at hcon
      have e1 : X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by linarith [sq_nonneg (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1), sq_nonneg (X 0 0 * Y 0 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 0 * Y 0 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1), sq_nonneg (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1), sq_nonneg (X 0 1 * Y 1 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 1 * Y 1 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1)]) (sq_nonneg _))
      have e2 : X 0 0 * Y 0 1 + X 0 2 * Y 2 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by linarith [sq_nonneg (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1), sq_nonneg (X 0 0 * Y 0 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 0 * Y 0 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1), sq_nonneg (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1), sq_nonneg (X 0 1 * Y 1 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 1 * Y 1 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1)]) (sq_nonneg _))
      have e3 : X 1 0 * Y 0 0 + X 1 2 * Y 2 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by linarith [sq_nonneg (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1), sq_nonneg (X 0 0 * Y 0 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 0 * Y 0 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1), sq_nonneg (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1), sq_nonneg (X 0 1 * Y 1 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 1 * Y 1 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1)]) (sq_nonneg _))
      have e4 : X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by linarith [sq_nonneg (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1), sq_nonneg (X 0 0 * Y 0 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 0 * Y 0 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1), sq_nonneg (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1), sq_nonneg (X 0 1 * Y 1 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 1 * Y 1 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1)]) (sq_nonneg _))
      have f1 : X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by linarith [sq_nonneg (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1), sq_nonneg (X 0 0 * Y 0 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 0 * Y 0 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1), sq_nonneg (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1), sq_nonneg (X 0 1 * Y 1 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 1 * Y 1 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1)]) (sq_nonneg _))
      have f2 : X 0 1 * Y 1 1 + X 0 2 * Y 2 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by linarith [sq_nonneg (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1), sq_nonneg (X 0 0 * Y 0 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 0 * Y 0 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1), sq_nonneg (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1), sq_nonneg (X 0 1 * Y 1 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 1 * Y 1 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1)]) (sq_nonneg _))
      have f3 : X 1 1 * Y 1 0 + X 1 2 * Y 2 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by linarith [sq_nonneg (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1), sq_nonneg (X 0 0 * Y 0 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 0 * Y 0 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1), sq_nonneg (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1), sq_nonneg (X 0 1 * Y 1 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 1 * Y 1 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1)]) (sq_nonneg _))
      have f4 : X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by linarith [sq_nonneg (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1), sq_nonneg (X 0 0 * Y 0 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 0 * Y 0 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1), sq_nonneg (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1), sq_nonneg (X 0 1 * Y 1 1 + X 0 2 * Y 2 1), sq_nonneg (X 1 1 * Y 1 0 + X 1 2 * Y 2 0), sq_nonneg (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1)]) (sq_nonneg _))
      have hA : X 0 2 * Y 2 0 + X 1 2 * Y 2 1 = 1 := by
        linear_combination (X 1 0 * Y 0 1) * e1 + (1 - X 0 2 * Y 2 0) * e4 - (X 1 0 * Y 0 0) * e2
          + (X 0 2 * Y 2 1) * e3
      have hB : X 0 2 * Y 2 0 + X 1 2 * Y 2 1 = -1 := by
        linear_combination (-(X 1 1 * Y 1 1)) * f1 + (1 + X 0 2 * Y 2 0) * f4 + (X 1 1 * Y 1 0) * f2
          - (X 0 2 * Y 2 1) * f3
      linarith
    set L := loss AA BB X Y with hLd
    have hpos : 0 < 2 / L := by positivity
    set T : ℝ := 1 + 2 / L with hT
    have hT0 : 0 < T := by linarith
    have h1 := hmin (XT T) (YT T)
    rw [loss_T T hT0] at h1
    have h2 : 2 / T ^ 2 < L := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 : 2 / L < T := by linarith
      rw [div_lt_iff₀ hL0] at h3
      nlinarith
    linarith
