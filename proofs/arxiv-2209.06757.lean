import OMAStatements.S_arxiv_2209_06757
import Mathlib

open scoped Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06757.main := by
  intro n A₀ Aτ τ hτ root ⟨v, hv0, hv⟩
  set M := OMA.S_arxiv_2209_06757.characteristicMatrix A₀ Aτ τ root
  set x : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm v with hxdef
  have h := M.l2_opNorm_mulVec x
  have hx : (EuclideanSpace.equiv (Fin n) ℂ).symm (M.mulVec x.ofLp) = root • x := by
    rw [hxdef]
    simp only [ContinuousLinearEquiv.symm_apply_apply, EuclideanSpace.equiv]
    first
      | simp [hv]
      | (simp; rw [hv]; rfl)
  rw [hx, norm_smul] at h
  have hxpos : 0 < ‖x‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hv0
    have := congrArg (EuclideanSpace.equiv (Fin n) ℂ) h0
    simpa [hxdef] using this
  exact le_of_mul_le_mul_right h hxpos
