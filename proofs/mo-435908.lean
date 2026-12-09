import OMAStatements.S_mo_435908
import Mathlib

namespace OMA.Aux435908

theorem dexp (c : ℂ) :
    deriv (fun t : ℝ => c * Complex.exp ((3 / 5 : ℂ) * (t : ℂ) * Complex.I))
      = fun t : ℝ => (c * ((3 / 5 : ℂ) * Complex.I)) * Complex.exp ((3 / 5 : ℂ) * (t : ℂ) * Complex.I) := by
  funext t
  have h : HasDerivAt (fun t : ℝ => c * Complex.exp ((3 / 5 : ℂ) * (t : ℂ) * Complex.I))
      (c * (Complex.exp ((3 / 5 : ℂ) * (t : ℂ) * Complex.I) * ((3 / 5 : ℂ) * ((1 : ℝ) : ℂ) * Complex.I))) t :=
    (((((hasDerivAt_id' t).ofReal_comp).const_mul (3 / 5 : ℂ)).mul_const Complex.I).cexp).const_mul c
  rw [h.deriv]
  push_cast
  ring

theorem hn (x : ℝ) : ‖(4 / 5 : ℂ) * Complex.exp ((3 / 5 : ℂ) * (x : ℂ) * Complex.I)‖ = 4 / 5 := by
  have e1 : (3 / 5 : ℂ) * (x : ℂ) * Complex.I = ((3 / 5 * x : ℝ) : ℂ) * Complex.I := by
    first
      | (push_cast; ring)
      | push_cast
  have e2 : (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) := by norm_num
  rw [norm_mul, e1, Complex.norm_exp_ofReal_mul_I, e2, Complex.norm_real, Real.norm_eq_abs, mul_one]
  exact abs_of_pos (by norm_num)

theorem hcd : ContDiff ℝ 2 (fun p : ℝ × ℝ => (4 / 5 : ℂ) * Complex.exp ((3 / 5 : ℂ) * (p.1 : ℂ) * Complex.I)) := by
  refine ContDiff.mul contDiff_const ?_
  refine ContDiff.cexp ?_
  refine ContDiff.mul (ContDiff.mul contDiff_const ?_) contDiff_const
  first
    | exact Complex.ofRealCLM.contDiff.comp contDiff_fst
    | fun_prop

end OMA.Aux435908

theorem OMA.solution : type_of% @OMA.S_mo_435908.main := by
  refine ⟨fun p : ℝ × ℝ => (4 / 5 : ℂ) * Complex.exp ((3 / 5 : ℂ) * (p.1 : ℂ) * Complex.I), ?_, ?_⟩
  · refine ⟨OMA.Aux435908.hcd, ?_⟩
    intro x y
    show -(deriv (deriv (fun t : ℝ => (4 / 5 : ℂ) * Complex.exp ((3 / 5 : ℂ) * (t : ℂ) * Complex.I))) x
        + deriv (deriv (fun _ : ℝ => (4 / 5 : ℂ) * Complex.exp ((3 / 5 : ℂ) * (x : ℂ) * Complex.I))) y)
      = (4 / 5 : ℂ) * Complex.exp ((3 / 5 : ℂ) * (x : ℂ) * Complex.I)
        * (1 - ((‖(4 / 5 : ℂ) * Complex.exp ((3 / 5 : ℂ) * (x : ℂ) * Complex.I)‖ : ℝ) : ℂ) ^ 2)
    rw [OMA.Aux435908.dexp, OMA.Aux435908.dexp, OMA.Aux435908.hn]
    simp only [deriv_const', deriv_const]
    push_cast
    linear_combination (-(36 / 125 : ℂ) * Complex.exp ((3 / 5 : ℂ) * (x : ℂ) * Complex.I)) * Complex.I_sq
  · rintro ⟨c, d, f, h⟩
    have key : ∀ r θ : ℝ, 0 ≤ r →
        (4 / 5 : ℂ) * Complex.exp ((3 / 5 : ℂ) * ((c.1 + r * Real.cos θ : ℝ) : ℂ) * Complex.I)
          = f r * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) := h
    have hR : (0 : ℝ) ≤ 5 * Real.pi / 3 := by positivity
    have a1 := key 0 0 le_rfl
    have a2 := key 0 (Real.pi / 2) le_rfl
    have a3 := key (5 * Real.pi / 3) 0 hR
    have a4 := key (5 * Real.pi / 3) (Real.pi / 2) hR
    simp only [zero_mul, add_zero, Real.cos_zero, mul_one, Real.cos_pi_div_two, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero] at a1 a2 a3 a4
    have hexp : Complex.exp ((3 / 5 : ℂ) * ((c.1 + 5 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
        = -Complex.exp ((3 / 5 : ℂ) * (c.1 : ℂ) * Complex.I) := by
      rw [show (3 / 5 : ℂ) * ((c.1 + 5 * Real.pi / 3 : ℝ) : ℂ) * Complex.I
          = (3 / 5 : ℂ) * (c.1 : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hexp] at a3
    obtain ⟨X, hX⟩ : ∃ X : ℂ, X = Complex.exp ((3 / 5 : ℂ) * (c.1 : ℂ) * Complex.I) := ⟨_, rfl⟩
    have hXne : X ≠ 0 := by
      rw [hX]
      exact Complex.exp_ne_zero _
    rw [← hX] at a1 a2 a3 a4
    obtain ⟨E, hE⟩ : ∃ E : ℂ, E = Complex.exp ((d : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
    rw [← hE] at a2 a4
    have h5 : X * (E - 1) = 0 := by linear_combination (5 / 4 : ℂ) * (E * a1 - a2)
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact hXne h6
    · have hE1 : E = 1 := by linear_combination h6
      rw [hE1, mul_one] at a4
      have h7 : X = 0 := by linear_combination (5 / 8 : ℂ) * (a4 - a3)
      exact hXne h7
