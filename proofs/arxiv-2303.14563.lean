import OMAStatements.S_arxiv_2303_14563
import Mathlib

open MeasureTheory OMA.S_arxiv_2303_14563

private theorem timeIntegral (T l : ℝ) (hT : 0 < T) (hl : -1 < l) :
    ∫ t in (0 : ℝ)..T, (1 - t / T) ^ l = T / (l + 1) := by
  have h1 := intervalIntegral.integral_comp_div (fun s : ℝ => (1 - s) ^ l) hT.ne' (a := 0) (b := T)
  simp only [zero_div, div_self hT.ne', smul_eq_mul] at h1
  rw [h1]
  have h2 := intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ l) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at h2
  rw [h2, integral_rpow (Or.inl hl)]
  have hl1 : l + 1 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow hl1]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14563.main := by
  intro N _ α T R l k hα hT _ hl Ψ σ f _
  have hw : ∀ x : Boundary N, harmonicWeight α x = ((N : ℝ) - 2) / α := by
    intro x
    have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    simp only [harmonicWeight, h1, Real.one_rpow]
    field_simp
    ring
  have hin : ∀ t : ℝ, (∫ x, f x * ((1 - t / T) ^ l * (harmonicWeight α x * cutoff R k Ψ x)) ∂σ)
      = ((1 - t / T) ^ l * (((N : ℝ) - 2) / α)) * ∫ x, f x * cutoff R k Ψ x ∂σ := by
    intro t
    rw [← integral_const_mul]
    congr 1
    funext x
    rw [hw x]
    ring
  simp_rw [hin]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    timeIntegral T l hT hl]
  have hl1 : l + 1 ≠ 0 := by linarith
  field_simp
