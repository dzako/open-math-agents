import OMAStatements.S_mo_287826
import Mathlib

namespace OMA.Aux287826

theorem r1 (s al be : ℝ) (h : s = al - Real.exp s * be) :
    (al - s) * Real.exp (al - s) = be * Real.exp al := by
  have h1 : al - s = Real.exp s * be := by linarith
  rw [Real.exp_sub, h1]
  have := Real.exp_pos s
  field_simp

theorem r2 (w al be : ℝ) (hw : w * Real.exp w = be * Real.exp al) :
    Real.exp (al - w) * be = w := by
  rw [Real.exp_sub, div_mul_eq_mul_div, div_eq_iff (Real.exp_pos w).ne']
  linarith

end OMA.Aux287826

theorem OMA.solution : type_of% @OMA.S_mo_287826.main := by
  intro n a b θ C hC x
  have hinv1 : ∀ v : Fin n → ℝ, C⁻¹.mulVec (C.mulVec v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hC, Matrix.one_mulVec]
  have hinv2 : ∀ v : Fin n → ℝ, C.mulVec (C⁻¹.mulVec v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hC, Matrix.one_mulVec]
  have hdot : ∀ t : ℝ, θ ⬝ᵥ C⁻¹.mulVec (a - t • b) =
      θ ⬝ᵥ C⁻¹.mulVec a - t * (θ ⬝ᵥ C⁻¹.mulVec b) := by
    intro t
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  constructor
  · intro h
    have hCx : C.mulVec x = a - Real.exp (θ ⬝ᵥ x) • b := (sub_eq_zero.mp h).symm
    have hx : x = C⁻¹.mulVec (a - Real.exp (θ ⬝ᵥ x) • b) := by
      rw [← hCx, hinv1]
    have hs : θ ⬝ᵥ x = θ ⬝ᵥ C⁻¹.mulVec a - Real.exp (θ ⬝ᵥ x) * (θ ⬝ᵥ C⁻¹.mulVec b) :=
      calc θ ⬝ᵥ x = θ ⬝ᵥ C⁻¹.mulVec (a - Real.exp (θ ⬝ᵥ x) • b) :=
            congrArg (fun v => θ ⬝ᵥ v) hx
        _ = _ := hdot _
    refine ⟨θ ⬝ᵥ C⁻¹.mulVec a - θ ⬝ᵥ x, ?_, ?_⟩
    · exact OMA.Aux287826.r1 _ _ _ hs
    · rw [sub_sub_cancel]
      exact hx
  · rintro ⟨w, hw, hx⟩
    have hs : θ ⬝ᵥ x = θ ⬝ᵥ C⁻¹.mulVec a - w := by
      rw [hx, hdot, OMA.Aux287826.r2 w _ _ hw]
    rw [hs, hx, hinv2, sub_self]
