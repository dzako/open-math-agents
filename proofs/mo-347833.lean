import OMAStatements.S_mo_347833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347833.main := by
  intro ε hε hε1 φ₁ φ₂ K hsum hz1 hz2 hL
  have hm : -ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 : φ₁ ε = 0 := hz1 ε hp le_rfl
  have h2 : φ₂ (-ε) = 0 := hz2 (-ε) hm le_rfl
  have h3 : φ₁ (-ε) = 1 := by have := hsum (-ε) hm; linarith
  have hd := hL.dist_le_mul (-ε) hm ε hp
  rw [Real.dist_eq, Real.dist_eq, h1, h3] at hd
  have e1 : |(1:ℝ) - 0| = 1 := by norm_num
  have e2 : |-ε - ε| = 2 * ε := by
    rw [abs_of_neg (by linarith)]; ring
  rw [e1, e2] at hd
  rw [div_le_iff₀ (by positivity)]
  linarith
