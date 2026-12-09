import OMAStatements.S_mo_417156
import Mathlib

/-!
Chain rule: the derivative of x^2 + y^2 is 2 x dx + 2 y dy, the square root rule gives dr,
and the quotient rule gives the two derivatives. Unit length follows from r^2 = x^2 + y^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos r dr
  have hx2 : HasDerivAt (fun s => x s ^ 2) (2 * x t * dx) t :=
    (hx.fun_pow 2).congr_deriv (by norm_num)
  have hy2 : HasDerivAt (fun s => y s ^ 2) (2 * y t * dy) t :=
    (hy.fun_pow 2).congr_deriv (by norm_num)
  have hR := (hx2.add hy2).sqrt hpos.ne'
  have hr : Real.sqrt ((x t) ^ 2 + (y t) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  refine ⟨hx.fun_div hR hr, hy.fun_div hR hr, ?_⟩
  show (x t / Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) ^ 2
    + (y t / Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) ^ 2 = 1
  rw [div_pow, div_pow, Real.sq_sqrt hpos.le, ← add_div, div_self hpos.ne']
