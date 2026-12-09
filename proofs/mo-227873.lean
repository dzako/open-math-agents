import OMAStatements.S_mo_227873
import Mathlib

open scoped Matrix.Norms.Frobenius

theorem OMA.S_mo_227873.stab {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) 𝕜) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h : dist A B ≤ δ) :
    OMA.S_mo_227873.toleranceRank A (ε + δ) (add_nonneg hε hδ) ≤
      OMA.S_mo_227873.toleranceRank B ε hε := by
  classical
  unfold OMA.S_mo_227873.toleranceRank
  obtain ⟨C, hC, hr⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ C : Matrix (Fin m) (Fin n) 𝕜,
      dist B C ≤ ε ∧ C.rank = k from ⟨B.rank, B, by simpa using hε, rfl⟩)
  apply Nat.find_min'
  refine ⟨C, ?_, hr⟩
  calc dist A C ≤ dist A B + dist B C := dist_triangle _ _ _
    _ ≤ δ + ε := add_le_add h hC
    _ = ε + δ := add_comm _ _

theorem OMA.solution : type_of% @OMA.S_mo_227873.main := by
  intro 𝕜 _ m n A B ε δ hε hδ h
  refine ⟨?_, OMA.S_mo_227873.stab A B ε δ hε hδ h,
    OMA.S_mo_227873.stab B A ε δ hε hδ (by rwa [dist_comm])⟩
  classical
  unfold OMA.S_mo_227873.toleranceRank
  apply le_antisymm
  · apply Nat.find_min'
    exact ⟨A, by simp, rfl⟩
  · obtain ⟨C, hC, hr⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ C : Matrix (Fin m) (Fin n) 𝕜,
      dist A C ≤ 0 ∧ C.rank = k from ⟨A.rank, A, by simp, rfl⟩)
    have : A = C := dist_le_zero.mp hC
    subst this
    exact hr.le
