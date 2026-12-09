import OMAStatements.S_mo_454369
import Mathlib

open OMA.S_mo_454369

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_454369.main := by
  have hq : Real.exp (-Real.pi * Real.sqrt 1) = Real.exp (-Real.pi) := by
    rw [Real.sqrt_one, mul_one]
  have hpow : ∀ x : ℝ, Real.exp (-Real.pi) ^ x = Real.exp (-Real.pi * x) := by
    intro x; rw [← Real.exp_mul]
  have hT : ∀ n : ℤ, (((-1 : ℝ) ^ n * Real.exp (-Real.pi) ^ ((n : ℝ) ^ 2) : ℝ) : ℂ) =
      jacobiTheta₂_term n (1 / 2) I := by
    intro n
    rw [hpow, jacobiTheta₂_term]
    have : 2 * (Real.pi : ℂ) * I * (n : ℂ) * (1 / 2) + (Real.pi : ℂ) * I * (n : ℂ) ^ 2 * I =
        (n : ℂ) * ((Real.pi : ℂ) * I) + (((-Real.pi * (n : ℝ) ^ 2 : ℝ)) : ℂ) := by
      push_cast
      linear_combination ((Real.pi : ℂ) * (n : ℂ) ^ 2) * Complex.I_mul_I
    rw [this, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    push_cast
    ring
  have hS : ∀ n : ℤ, ((Real.exp (-Real.pi) ^ ((((-n : ℤ) : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) =
      cexp (-(Real.pi : ℂ) / 4) * jacobiTheta₂_term n (-I / 2) I := by
    intro n
    rw [hpow, jacobiTheta₂_term, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination ((Real.pi : ℂ) * (n : ℂ) - (Real.pi : ℂ) * (n : ℂ) ^ 2) * Complex.I_mul_I
  have hsumS : Summable (fun n : ℤ => jacobiTheta₂_term n (-I / 2) I) :=
    (summable_jacobiTheta₂_term_iff _ _).2 (by simp)
  have hfe := jacobiTheta₂_functional_equation (1 / 2) I
  have e1 : (-I * I) = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have e2 : (1 / 2 : ℂ) / I = -I / 2 := by rw [div_eq_mul_inv, Complex.inv_I]; ring
  have e3 : (-1 : ℂ) / I = I := by rw [div_eq_mul_inv, Complex.inv_I]; ring
  have e4 : -(Real.pi : ℂ) * I * (1 / 2 : ℂ) ^ 2 / I = -(Real.pi : ℂ) / 4 := by
    rw [div_eq_mul_inv, Complex.inv_I]
    linear_combination ((Real.pi : ℂ) / 4) * Complex.I_mul_I
  rw [e1, e2, e3, e4, Complex.one_cpow, div_one, one_mul] at hfe
  have hθ4 : ((theta4 (Real.exp (-Real.pi * Real.sqrt 1)) : ℝ) : ℂ) = jacobiTheta₂ (1 / 2) I := by
    rw [hq, theta4, Complex.ofReal_tsum, jacobiTheta₂]
    congr 1
    funext n
    exact hT n
  have hθ2 : ((theta2 (Real.exp (-Real.pi * Real.sqrt 1)) : ℝ) : ℂ) =
      cexp (-(Real.pi : ℂ) / 4) * jacobiTheta₂ (-I / 2) I := by
    rw [hq, theta2, Complex.ofReal_tsum, jacobiTheta₂, ← tsum_mul_left]
    conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1
    funext n
    exact hS n
  have heq : theta4 (Real.exp (-Real.pi * Real.sqrt 1)) = theta2 (Real.exp (-Real.pi * Real.sqrt 1)) := by
    apply Complex.ofReal_injective
    rw [hθ4, hθ2, hfe]
  -- positivity of theta2
  set g : ℤ → ℝ := fun n => Real.exp (-Real.pi) ^ (((n : ℝ) + 1 / 2) ^ 2) with hg
  have hgc : Summable (fun n : ℤ => ((g (-n) : ℝ) : ℂ)) := by
    have := hsumS.mul_left (cexp (-(Real.pi : ℂ) / 4))
    refine this.congr (fun n => ?_)
    rw [← hS n]
  have hgs : Summable g := by
    have h1 : Summable (g ∘ (Equiv.neg ℤ)) := Complex.summable_ofReal.1 hgc
    exact (Equiv.summable_iff (Equiv.neg ℤ)).1 h1
  have hpos : 0 < theta2 (Real.exp (-Real.pi * Real.sqrt 1)) := by
    rw [hq, theta2]
    exact hgs.tsum_pos (fun n => (Real.rpow_pos_of_pos (Real.exp_pos _) _).le) 0
      (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  rw [heq, div_self hpos.ne', sub_self]
