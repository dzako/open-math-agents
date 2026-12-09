import OMAStatements.S_mo_327887
import Mathlib

/-! If the expression were differentiable at `1`, subtracting the term `exp (-|1 + y| / 4)` (smooth
near `1`) would make `y ↦ exp (-|1 - y| / 4)` differentiable at `1`; taking logarithms and composing
with `x ↦ 1 - x` would make `x ↦ |x|` differentiable at `0`, which is false. -/

theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro h
  have hg : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1 + y| / 4)) 1 := by
    have ha : DifferentiableAt ℝ (fun x : ℝ => |x|) (1 + 1) :=
      differentiableAt_abs (by norm_num)
    have hb : DifferentiableAt ℝ (fun y : ℝ => 1 + y) 1 :=
      (differentiableAt_const 1).add differentiableAt_id
    have h0 : DifferentiableAt ℝ (fun y : ℝ => |1 + y|) 1 :=
      DifferentiableAt.comp (g := fun x : ℝ => |x|) (f := fun y : ℝ => 1 + y) 1 ha hb
    exact (h0.neg.div_const 4).exp
  have hf : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1 - y| / 4)) 1 := by
    have e : (fun y : ℝ => Real.exp (-|1 - y| / 4)) =
        fun y => OMA.S_mo_327887.displayed y - Real.exp (-|1 + y| / 4) := by
      funext y
      rw [OMA.S_mo_327887.displayed]
      ring
    rw [e]
    exact h.sub hg
  have hl : DifferentiableAt ℝ (fun y : ℝ => -|1 - y| / 4) (1 - 0) := by
    have e : (fun y : ℝ => -|1 - y| / 4) = fun y => Real.log (Real.exp (-|1 - y| / 4)) := by
      funext y
      rw [Real.log_exp]
    rw [e, sub_zero]
    exact hf.log (Real.exp_pos _).ne'
  have hb : DifferentiableAt ℝ (fun x : ℝ => 1 - x) 0 :=
    (differentiableAt_const 1).sub differentiableAt_id
  have h4 := (DifferentiableAt.comp (g := fun y : ℝ => -|1 - y| / 4) (f := fun x : ℝ => 1 - x)
    0 hl hb).const_mul (-4)
  have e : (fun x : ℝ => |x|) = fun x => -4 * (-|1 - (1 - x)| / 4) := by
    funext x
    rw [sub_sub_cancel]
    ring
  have habs : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    rw [e]
    exact h4
  exact not_differentiableAt_abs_zero habs
