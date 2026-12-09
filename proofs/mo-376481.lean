import OMAStatements.S_mo_376481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376481.main := by
  constructor
  · intro h
    have h1 := h 0 1 0 1 (by norm_num) (by norm_num)
      ((MvPolynomial.X 0 - MvPolynomial.C (1/2)) ^ 2)
    have hpos : ∀ x y : ℝ, (0:ℝ) ≤ x → x ≤ 1 → (0:ℝ) ≤ y → y ≤ 1 →
        0 ≤ MvPolynomial.eval ![x, y]
          ((MvPolynomial.X 0 - MvPolynomial.C (1/2)) ^ 2 : MvPolynomial (Fin 2) ℝ) := by
      intro x y _ _ _ _
      rw [map_pow]
      exact sq_nonneg _
    obtain ⟨S, co, hco, hrep⟩ := h1.mp hpos
    have hL : MvPolynomial.eval ![(1/2:ℝ), 1/2]
        ((MvPolynomial.X 0 - MvPolynomial.C (1/2)) ^ 2 : MvPolynomial (Fin 2) ℝ) = 0 := by
      simp
    have hZ : MvPolynomial.eval ![(0:ℝ), 0]
        ((MvPolynomial.X 0 - MvPolynomial.C (1/2)) ^ 2 : MvPolynomial (Fin 2) ℝ) = 1/4 := by
      simp only [map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Matrix.cons_val_zero]
      norm_num
    have hhalf := hrep (1/2) (1/2)
    have hzero := hrep 0 0
    rw [hL] at hhalf
    rw [hZ] at hzero
    have a1 : (0:ℝ) < 1/2 - 0 := by norm_num
    have a2 : (0:ℝ) < 1 - 1/2 := by norm_num
    have hnn : ∀ e ∈ S, 0 ≤ co e * ((1/2:ℝ) - 0) ^ e.1 * ((1:ℝ) - 1/2) ^ e.2.1 *
        ((1/2:ℝ) - 0) ^ e.2.2.1 * ((1:ℝ) - 1/2) ^ e.2.2.2 := by
      intro e he
      have hc : 0 ≤ co e := hco e he
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc (pow_pos a1 _).le)
        (pow_pos a2 _).le) (pow_pos a1 _).le) (pow_pos a2 _).le
    have hterm : ∀ e ∈ S, co e = 0 := by
      intro e he
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hhalf.symm e he
      by_contra hne
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hne (pow_pos a1 _).ne')
        (pow_pos a2 _).ne') (pow_pos a1 _).ne') (pow_pos a2 _).ne') h0
    have hs : ∑ e ∈ S, co e * ((0:ℝ) - 0) ^ e.1 * ((1:ℝ) - 0) ^ e.2.1 *
        ((0:ℝ) - 0) ^ e.2.2.1 * ((1:ℝ) - 0) ^ e.2.2.2 = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [hterm e he]
      simp
    rw [hs] at hzero
    norm_num at hzero
  · intro h
    have h1 := h 0 1 0 1 (by norm_num) (by norm_num) 0
    have hrep : OMA.S_mo_376481.Rep (fun t => 0 < t) 0 1 0 1 (0 : MvPolynomial (Fin 2) ℝ) := by
      refine ⟨∅, fun _ => 0, ?_, ?_⟩
      · intro e he
        simp at he
      · intro x y
        simp
    have h2 := h1.mpr hrep 0 0 le_rfl zero_le_one le_rfl zero_le_one
    simp at h2
