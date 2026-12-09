import OMAStatements.S_mo_369864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369864.main := by
  intro V φ η hV hφ hη hφ' hη' s t
  have hd : ∀ x, HasDerivAt (fun x => Real.cos (φ x) * Real.exp (-V (η x))) 0 x := by
    intro x
    have h1 : HasDerivAt φ (deriv φ x) x := (hφ x).hasDerivAt
    have h2 : HasDerivAt η (deriv η x) x := (hη x).hasDerivAt
    have h3 : HasDerivAt (fun y => V (η y)) (deriv V (η x) * deriv η x) x :=
      ((hV (η x)).hasDerivAt).comp x h2
    have h3' : HasDerivAt (fun y => -V (η y)) (-(deriv V (η x) * deriv η x)) x := h3.neg
    have h4 := (h1.cos).mul (h3'.exp)
    have h0 : -Real.sin (φ x) * deriv φ x * Real.exp (-V (η x)) +
        Real.cos (φ x) * (Real.exp (-V (η x)) * -(deriv V (η x) * deriv η x)) = 0 := by
      rw [hφ' x, hη' x]; ring
    exact h4.congr_deriv h0
  have hdiff : Differentiable ℝ (fun x => Real.cos (φ x) * Real.exp (-V (η x))) :=
    fun x => (hd x).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun x => (hd x).deriv) s t
