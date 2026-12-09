import OMAStatements.S_mo_150125
import Mathlib

/-!
Dilations are continuous linear maps, hence smooth; the norm scales by 2, which
transports the shell condition; the inverse equations are `smul_smul`; and a linear
isometry commutes with scalar multiplication.
-/

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  refine ⟨contDiff_id.const_smul _, contDiff_id.const_smul _, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  · intro x
    rw [smul_smul]
    norm_num
  · intro x
    rw [smul_smul]
    norm_num
  · intro x
    exact O.map_smul 2 x
