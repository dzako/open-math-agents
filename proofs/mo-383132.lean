import OMAStatements.S_mo_383132
import Mathlib

namespace OMA.S_mo_383132

open Matrix Unitary
open scoped BigOperators

private lemma solution_aux :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
      (s : Finset (Fin n)), s.Nonempty →
      let h := hA.isHermitian
      let U := h.eigenvectorUnitary
      let d := pooled s h.eigenvalues
      let B := conjStarAlgAut ℝ _ U (diagonal d)
      B.PosDef ∧
        (∀ i ∈ s, ∀ j ∈ s, d i = d j) ∧
        ((B - A) * (B - A)).trace = ∑ i, (d i - h.eigenvalues i)^2 := by
  intro n A hA s hs
  dsimp only
  set h := hA.isHermitian
  set U := h.eigenvectorUnitary
  set d := pooled s h.eigenvalues
  set B := conjStarAlgAut ℝ _ U (diagonal d)
  have heig_pos : ∀ i : Fin n, 0 < h.eigenvalues i := hA.eigenvalues_pos
  have hd_pos : ∀ i : Fin n, 0 < d i := by
    intro i
    dsimp only [d, pooled]
    split_ifs with hi
    · have hsum_pos : 0 < ∑ j ∈ s, h.eigenvalues j :=
        Finset.sum_pos (fun j _ => heig_pos j) hs
      have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
      exact div_pos hsum_pos hcard_pos
    · exact heig_pos i
  have hdiag_pos : (diagonal d).PosDef := Matrix.posDef_diagonal_iff.mpr hd_pos
  have hB_pos : B.PosDef := by
    have hBeq : B = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal d *
        (U : Matrix (Fin n) (Fin n) ℝ)ᴴ := rfl
    have hB_herm : B.IsHermitian := by
      rw [Matrix.IsHermitian, hBeq]
      simp [Matrix.mul_assoc]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hB_herm, fun x hx => ?_⟩
    set y : Fin n → ℝ := (U : Matrix (Fin n) (Fin n) ℝ)ᴴ *ᵥ x
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      have h1 : (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y = 0 := by rw [hy0, mulVec_zero]
      rwa [mulVec_mulVec, show (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᴴ = 1
        from Unitary.coe_mul_star_self U, one_mulVec] at h1
    have hquad : star x ⬝ᵥ B *ᵥ x = star y ⬝ᵥ diagonal d *ᵥ y := by
      rw [hBeq]
      calc star x ⬝ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal d * (U : Matrix (Fin n) (Fin n) ℝ)ᴴ) *ᵥ x
          = star x ⬝ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ (diagonal d *ᵥ y)) := by
              simp only [y, ← mulVec_mulVec]
        _ = (star x ᵥ* (U : Matrix (Fin n) (Fin n) ℝ)) ⬝ᵥ (diagonal d *ᵥ y) := by
              rw [Matrix.dotProduct_mulVec]
        _ = star y ⬝ᵥ diagonal d *ᵥ y := by
              congr 1
              simp only [y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hquad]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hdiag_pos).2 hy_ne
  refine ⟨hB_pos, ?_, ?_⟩
  · intro i hi j hj
    simp [d, pooled, hi, hj]
  · have hA_spec : A = conjStarAlgAut ℝ _ U (diagonal h.eigenvalues) := by
      have hs := h.spectral_theorem
      simpa [conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hs
    have hBA : B - A = conjStarAlgAut ℝ _ U (diagonal (fun i => d i - h.eigenvalues i)) := by
      conv_lhs => rw [hA_spec]
      rw [← map_sub]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [diagonal, hij]
    have hsq : (B - A) * (B - A) =
        conjStarAlgAut ℝ _ U (diagonal (fun i => (d i - h.eigenvalues i) ^ 2)) := by
      rw [hBA, ← map_mul]
      congr 1
      rw [diagonal_mul_diagonal]
      congr 1; funext i; ring
    rw [hsq]
    change ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i => (d i - h.eigenvalues i) ^ 2) *
        star (U : Matrix (Fin n) (Fin n) ℝ)).trace = _
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self U, one_mul, Matrix.trace_diagonal]

end OMA.S_mo_383132

theorem OMA.solution : type_of% @OMA.S_mo_383132.main := OMA.S_mo_383132.solution_aux
