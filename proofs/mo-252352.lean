import OMAStatements.S_mo_252352
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have hfac : (X ^ 2 - C 1 : ℝ[X]) = (X - C 1) * (X - C (-1)) := by
    simp only [map_neg, map_one]
    ring
  have hdeg : (X ^ 2 - C 1 : ℝ[X]).natDegree = 2 := natDegree_X_pow_sub_C
  have hne : (X ^ 2 - C 1 : ℝ[X]) ≠ 0 := by
    intro h0
    rw [h0] at hdeg
    simp at hdeg
  have hroots : (X ^ 2 - C 1 : ℝ[X]).roots.card = 2 := by
    have hne' : ((X - C 1) * (X - C (-1)) : ℝ[X]) ≠ 0 := by
      rw [← hfac]
      exact hne
    rw [hfac, Polynomial.roots_mul hne', roots_X_sub_C, roots_X_sub_C]
    rfl
  obtain ⟨q, _, _, hq⟩ := h 1 (X ^ 2 - C 1) (by norm_num) (by rw [hdeg]) (by simp) (by rw [hroots, hdeg])
  have hev := congrArg (Polynomial.eval 0) hq
  simp at hev
  nlinarith [mul_self_nonneg (Polynomial.eval 0 q)]
