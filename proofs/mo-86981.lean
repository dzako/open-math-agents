import OMAStatements.S_mo_86981
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_86981.main := by
  intro n V
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_eq_zero]
    have h := Matrix.linearIndependent_cols_iff_isUnit (A := V)
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h
    constructor
    · intro hd hl; exact (h.mp hl) hd
    · intro hl; by_contra hd; exact hl (h.mpr hd)
  · intro C
    rw [det_mul, det_blockDiagonal, abs_mul, Finset.abs_prod]
  · intro U hU
    rw [det_mul, abs_mul]
    have : (U.map (Int.castRingHom ℝ)).det = ((U.det : ℤ) : ℝ) := by
      rw [show U.map (Int.castRingHom ℝ) = (Int.castRingHom ℝ).mapMatrix U from rfl,
        ← RingHom.map_det]; rfl
    rw [this]
    rcases Int.isUnit_iff.mp hU with h | h <;> rw [h] <;> simp
