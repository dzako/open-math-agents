import OMAStatements.S_mo_450199
import Mathlib

/-- With `μ = 1, ν = 0, s₁ = 0, s₂ = 2` we get `v s = (1 - (s - 1)²) / 2`, so `v'' = -1` and at
`s = 1` the right side is `1 - 1/2 = 1/2 < 1 = μ`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro h
  have hv : OMA.S_mo_450199.v 1 0 0 2 = fun s => (1 - (s - 1) ^ 2) / 2 := by
    funext s; unfold OMA.S_mo_450199.v; ring
  have hd1 : deriv (fun s : ℝ => (1 - (s - 1) ^ 2) / 2) = fun s => -(s - 1) := by
    funext s
    have : HasDerivAt (fun s : ℝ => (1 - (s - 1) ^ 2) / 2) (-(s - 1)) s := by
      have h1 := ((hasDerivAt_id s).sub_const 1).fun_pow 2
      have h2 := (h1.const_sub 1).div_const 2
      exact h2.congr_deriv (by first | (simp; ring) | (norm_num; ring) | ring_nf)
    exact this.deriv
  have hd2 : deriv (fun s : ℝ => -(s - 1)) = fun _ => -1 := by
    funext s
    have : HasDerivAt (fun s : ℝ => -(s - 1)) (-1) s := by
      exact ((hasDerivAt_id s).sub_const 1).fun_neg
    exact this.deriv
  have := h 1 0 0 2 one_pos le_rfl (by norm_num) 1 ⟨by norm_num, by norm_num⟩
  rw [hv, hd1, hd2] at this
  norm_num at this
