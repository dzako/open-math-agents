import OMAStatements.S_mo_295243
import Mathlib
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn h01 hrow
  have h1 : A *ᵥ (fun _ => (1 : ℤ)) = fun _ => (k : ℤ) := by
    funext i; simp [Matrix.mulVec, dotProduct, hrow i]
  have h2 := congrArg (fun v => (A.adjugate *ᵥ v) ⟨0, hn⟩) h1
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul] at h2
  have hd : (k : ℤ) ∣ A.det := by
    refine ⟨∑ j, A.adjugate ⟨0, hn⟩ j, ?_⟩
    have e1 : ((A.det • (1 : Matrix (Fin n) (Fin n) ℤ)) *ᵥ fun _ => (1 : ℤ)) ⟨0, hn⟩ = A.det := by
      simp [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← e1, h2]
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm]
  refine ⟨hd, fun h0 => ?_⟩
  obtain ⟨c, hc⟩ := hd
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact h0 hc
  rw [hc, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ k)]
  have : 1 ≤ |c| := Int.one_le_abs hc0
  nlinarith [(by positivity : (0 : ℤ) ≤ k)]
