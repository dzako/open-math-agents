import OMAStatements.S_mo_436687
import Mathlib

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436687.main) := by
  intro h
  have hX : (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have hdeg : ∀ (i : Fin 3) (j : Fin 1),
      degreeOf j ((!![X 0 ^ 2; 1; 0] : Matrix (Fin 3) (Fin 1) (MvPolynomial (Fin 1) ℚ)) i 0) < 3 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      have := degreeOf_le_totalDegree (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℚ) 0
      rw [totalDegree_X_pow] at this
      omega
    · simp
    · simp
  obtain ⟨r, hr, a, b, hab, had⟩ := h ℚ 3 1 (by norm_num) _ hdeg
  interval_cases r
  · have h0 := congrFun (congrFun hab 0) 0
    simp [Matrix.mul_apply] at h0
    exact hX h0.symm
  · have h0 := congrFun (congrFun hab 0) 0
    have h1 := congrFun (congrFun hab 1) 0
    simp [Matrix.mul_apply] at h0 h1
    have ha1 : a 1 0 ≠ 0 := by intro e; rw [e, zero_mul] at h1; exact zero_ne_one h1
    have hb : b 0 0 ≠ 0 := by intro e; rw [e, mul_zero] at h1; exact zero_ne_one h1
    have ha0 : a 0 0 ≠ 0 := by intro e; rw [e, zero_mul] at h0; exact hX h0.symm
    have e1 := totalDegree_mul_of_isDomain ha1 hb
    rw [h1, totalDegree_one] at e1
    have e0 := totalDegree_mul_of_isDomain ha0 hb
    rw [h0, totalDegree_X_pow] at e0
    have := had 0 0
    omega
