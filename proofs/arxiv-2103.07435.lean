import OMAStatements.S_arxiv_2103_07435
import Mathlib

open Filter
open scoped InnerProductSpace Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07435.main := by
  intro H _ _ _ e he P hP hweak f
  set c := ⟪e, f⟫_ℝ with hcdef
  have key : ∀ j, ‖P j f - c • e‖ ^ 2 =
      ⟪f, (P j).adjoint (P j f)⟫_ℝ - 2 * c * ⟪e, (P j).adjoint (P j f)⟫_ℝ + c ^ 2 := by
    intro j
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, hP,
      real_inner_self_eq_norm_sq, real_inner_comm e (P j f)]
    ring
  have h1 := hweak f f
  have h2 := hweak e f
  have hlim : Tendsto (fun j => ‖P j f - c • e‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [key]
    have := (h1.sub (h2.const_mul (2 * c))).add_const (c ^ 2)
    convert this using 2
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      real_inner_comm e f, ← hcdef]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := hlim.sqrt
  simp only [Real.sqrt_zero] at this
  refine this.congr fun j => ?_
  rw [Real.sqrt_sq (norm_nonneg _)]
