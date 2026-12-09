import OMAStatements.S_mo_239319
import Mathlib

theorem OMA.aux_g1 (t : ℝ) :
    HasDerivAt OMA.S_mo_239319.g (-t * OMA.S_mo_239319.g t) t := by
  have h0 : HasDerivAt (fun x : ℝ => -(x^2/2)) (-t) t := by
    have h00 := ((hasDerivAt_pow 2 t).div_const 2).fun_neg
    exact h00.congr_deriv (by norm_num)
  have h : HasDerivAt (fun x : ℝ => Real.exp (-(x^2/2)))
      (Real.exp (-(t^2/2)) * (-t)) t := h0.exp
  have e : OMA.S_mo_239319.g = fun x : ℝ => Real.exp (-(x^2/2)) := rfl
  rw [e]
  exact h.congr_deriv (by ring)

theorem OMA.aux_g2 (t : ℝ) :
    HasDerivAt (fun s : ℝ => -s * OMA.S_mo_239319.g s)
      ((t^2 - 1) * OMA.S_mo_239319.g t) t := by
  have h := (hasDerivAt_neg' t).fun_mul (OMA.aux_g1 t)
  exact h.congr_deriv (by ring)

theorem OMA.aux_dd (a b x : ℝ) :
    deriv (deriv (fun t => a * OMA.S_mo_239319.g t * b)) x
      = a * ((x^2 - 1) * OMA.S_mo_239319.g x) * b := by
  have h1 : deriv (fun t => a * OMA.S_mo_239319.g t * b)
      = fun t => a * (-t * OMA.S_mo_239319.g t) * b := by
    funext t
    exact (((OMA.aux_g1 t).const_mul a).mul_const b).deriv
  rw [h1]
  exact (((OMA.aux_g2 x).const_mul a).mul_const b).deriv

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have e1 : (fun t => OMA.S_mo_239319.F t y z)
      = fun t => 1 * OMA.S_mo_239319.g t * (OMA.S_mo_239319.g y * OMA.S_mo_239319.g z) := by
    funext t
    simp only [OMA.S_mo_239319.F]
    ring
  have e2 : (fun t => OMA.S_mo_239319.F x t z)
      = fun t => OMA.S_mo_239319.g x * OMA.S_mo_239319.g t * OMA.S_mo_239319.g z := by
    funext t
    simp only [OMA.S_mo_239319.F]
  have e3 : (fun t => OMA.S_mo_239319.F x y t)
      = fun t => (OMA.S_mo_239319.g x * OMA.S_mo_239319.g y) * OMA.S_mo_239319.g t * 1 := by
    funext t
    simp only [OMA.S_mo_239319.F]
    ring
  rw [e1, e2, e3, OMA.aux_dd, OMA.aux_dd, OMA.aux_dd]
  simp only [OMA.S_mo_239319.F]
  ring
