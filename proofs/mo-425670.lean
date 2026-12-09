import OMAStatements.S_mo_425670
import Mathlib
open OMA.S_mo_425670 in
theorem OMA.solution : type_of% @OMA.S_mo_425670.main := by
  intro k m A B
  have hev : ∀ (M : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) (i : Fin k),
      ((Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) M).mulVecLin v) (Sum.inl i) = v i := by
    intro M v i
    simp [Matrix.mulVecLin_apply, Matrix.fromRows_mulVec]
  have hev2 : ∀ (M : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) (i : Fin m),
      ((Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) M).mulVecLin v) (Sum.inr i) = (M.mulVec v) i := by
    intro M v i
    simp [Matrix.mulVecLin_apply, Matrix.fromRows_mulVec]
  have hinj : Function.Injective (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin := by
    intro v w hvw
    funext i
    rw [← hev A v i, ← hev A w i, hvw]
  refine ⟨?_, fun hAB => ?_⟩
  · unfold colSpace
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  · ext i j
    have hmem : (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin (Pi.single j 1) ∈ colSpace B := by
      rw [← hAB]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    have hwj : w = Pi.single j 1 := by
      funext l
      have := congrFun hw (Sum.inl l)
      rw [hev B w l, hev A _ l] at this
      exact this
    have := congrFun hw (Sum.inr i)
    rw [hev2 B w i, hev2 A _ i, hwj] at this
    simp [Matrix.mulVec_single_one] at this
    exact this.symm
