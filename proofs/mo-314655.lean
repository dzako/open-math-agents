import OMAStatements.S_mo_314655
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314655.main := by
  intro α s Φ Ψ U _ hU n
  induction n with
  | zero =>
    intro x
    simp
  | succ n ih =>
    intro x
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have e : x - ((n + 1 : ℕ) : ℝ) * α = x - (n : ℝ) * α - α := by
      push_cast
      ring
    rw [e]
    have h1 := ih x
    have h2 := hU (x - (n : ℝ) * α)
    rw [h1, h2]
    ring
