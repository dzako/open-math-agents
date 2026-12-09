import OMAStatements.S_mo_125500
import Mathlib

namespace MO125500P

open Real MeasureTheory Set

theorem odd_zero : ∫ y : ℝ, y * exp (-2 * y ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun y : ℝ => y * exp (-2 * y ^ 2)) volume
  have e : ∀ y : ℝ, (-y) * exp (-2 * (-y) ^ 2) = -(y * exp (-2 * y ^ 2)) := by
    intro y; ring_nf
  simp only [e, integral_neg] at h
  linarith

end MO125500P

open Real MeasureTheory Set MO125500P OMA.S_mo_125500 in
theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  set K : ℝ := 4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) with hK
  have h2 : (0 : ℝ) < 2 := by norm_num
  set φ : ℝ → ℝ := fun y => y * exp (-2 * y ^ 2) + l / 2 * exp (-2 * y ^ 2) with hφdef
  have hi1 : Integrable (fun y : ℝ => y * exp (-2 * y ^ 2)) := integrable_mul_exp_neg_mul_sq h2
  have hi2 : Integrable (fun y : ℝ => l / 2 * exp (-2 * y ^ 2)) :=
    (integrable_exp_neg_mul_sq h2).const_mul (l / 2)
  have hφi : Integrable φ := hi1.add hi2
  have hφ : ∫ y, φ y = l / 2 * √(π / 2) := by
    rw [hφdef, integral_add hi1 hi2, integral_const_mul, integral_gaussian, odd_zero, zero_add]
  set g : ℝ → ℝ := fun x => exp (l ^ 2 / 2) * φ (x - l / 2) with hgdef
  have hgi : Integrable g := (hφi.comp_sub_right (l / 2)).const_mul _
  have hg : ∫ x, g x = exp (l ^ 2 / 2) * (l / 2 * √(π / 2)) := by
    rw [hgdef, integral_const_mul, integral_sub_right_eq_self (fun y => φ y) (l / 2), hφ]
  have hfeq : ∀ x, f l x = K / 2 * (g x + g (-x)) := by
    intro x
    simp only [f, hK, hgdef, hφdef, Real.sinh_eq]
    have e1 : exp (l ^ 2 / 2) * exp (-2 * (x - l / 2) ^ 2) = exp (2 * l * x) * exp (-2 * x ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have e2 : exp (l ^ 2 / 2) * exp (-2 * (-x - l / 2) ^ 2) = exp (-(2 * l * x)) * exp (-2 * x ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination (4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) / 2) *
      ((-x) * e1 + x * e2)
  have hfun : f l = fun x => K / 2 * (g x + g (-x)) := funext hfeq
  have hfi : Integrable (f l) := by
    rw [hfun]
    exact (hgi.add hgi.comp_neg).const_mul _
  have hfull : ∫ x, f l x = K * ∫ x, g x := by
    rw [hfun, integral_const_mul, integral_add hgi hgi.comp_neg,
      integral_neg_eq_self (fun x => g x) volume]
    ring
  have heven : ∀ x, f l |x| = f l x := by
    intro x
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h]
      simp only [f, Real.sinh_neg, mul_neg, neg_mul, even_two, Even.neg_pow]
      ring
  have hhalf : ∫ x in Ioi (0 : ℝ), f l x = (1 / 2) * ∫ x, f l x := by
    have := integral_comp_abs (f := f l)
    simp_rw [heven] at this
    linarith
  refine ⟨?_, hfi.integrableOn, ?_⟩
  · intro x hx
    simp only [f]
    have hs : 0 < sinh (2 * l * x) := Real.sinh_pos_iff.mpr (by positivity)
    have : 0 < 4 * √2 / (l * √π) := by
      have : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
      positivity
    positivity
  · rw [hhalf, hfull, hg, hK]
    have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    have hs2 : 0 < √2 := Real.sqrt_pos.mpr h2
    have hsq : √(π / 2) = √π / √2 := Real.sqrt_div' π (by norm_num)
    have hexp : exp (-(l ^ 2 / 2)) * exp (l ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [hsq]
    field_simp
    linear_combination 4 * hexp
