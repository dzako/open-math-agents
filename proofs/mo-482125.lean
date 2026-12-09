import OMAStatements.S_mo_482125
import Mathlib

/-- For c = 1 the function L(θ) = 1/(1+θ) solves the equation with L 0 = 1 and L' 0 = -1. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro h
  apply h 1 one_pos
  have hd : ∀ θ : ℝ, 0 ≤ θ →
      HasDerivAt (fun x : ℝ => 1 / (1 + x)) (-(1 / (1 + θ) ^ 2)) θ := by
    intro θ hθ
    have hne : (1 + θ) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 θ := (hasDerivAt_id θ).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => 1 / (1 + x)) ((0 * (1 + θ) - 1 * 1) / (1 + θ) ^ 2) θ :=
      (hasDerivAt_const θ (1 : ℝ)).div h1 hne
    convert h2 using 1
    ring
  refine ⟨fun x => 1 / (1 + x), ?_, ?_, ?_⟩
  · intro θ hθ
    refine ⟨(hd θ hθ).differentiableAt, ?_⟩
    rw [(hd θ hθ).deriv]
    have hne : (1 + θ) ≠ 0 := by positivity
    field_simp
    ring
  · norm_num
  · rw [(hd 0 le_rfl).deriv]
    norm_num
