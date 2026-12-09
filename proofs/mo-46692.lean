import OMAStatements.S_mo_46692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  have h1 : ∀ c z : ℝ, deriv (fun t : ℝ => (t ^ 2 + c ^ 2) / 2) z = z := by
    intro c z
    have h := ((hasDerivAt_pow 2 z).add_const (c ^ 2)).div_const 2
    rw [h.deriv]
    ring
  have h2 : ∀ c z : ℝ, deriv (fun t : ℝ => (c ^ 2 + t ^ 2) / 2) z = z := by
    intro c z
    have h := ((hasDerivAt_pow 2 z).const_add (c ^ 2)).div_const 2
    rw [h.deriv]
    ring
  refine ⟨h1 y x, h2 x y, ?_, ?_⟩
  · rw [show (fun z : ℝ => deriv (fun t : ℝ => (t ^ 2 + y ^ 2) / 2) z) = fun z => z from
      funext (h1 y), deriv_id'']
  · rw [show (fun z : ℝ => deriv (fun t : ℝ => (x ^ 2 + t ^ 2) / 2) z) = fun z => z from
      funext (h2 x), deriv_id'']
