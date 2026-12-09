import OMAStatements.S_mo_282319
import Mathlib

/-!
Induction on N. The new term telescopes:
1/((N+2)^2-1) = 1/(2(N+1)) - 1/(2(N+3)), since (N+2)^2-1 = (N+1)(N+3).
-/

theorem OMA.solution : type_of% @OMA.S_mo_282319.main := by
  intro N
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (2*((n:ℝ)+1)) ≠ 0 := by positivity
    have h3 : (2*((n:ℝ)+3)) ≠ 0 := by positivity
    have h0 : ((n:ℝ)+2)^2-1 ≠ 0 := by
      have e : ((n:ℝ)+2)^2-1 = ((n:ℝ)+1)*((n:ℝ)+3) := by ring
      rw [e]
      positivity
    have key : (1:ℝ)/(((n:ℝ)+2)^2-1) = 1/(2*((n:ℝ)+1)) - 1/(2*((n:ℝ)+3)) := by
      rw [eq_sub_iff_add_eq, div_add_div _ _ h0 h3, div_eq_div_iff (mul_ne_zero h0 h3) h1]
      ring
    rw [key]
    push_cast
    ring
