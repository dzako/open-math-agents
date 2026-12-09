import OMAStatements.S_mo_299949

namespace OMA.Aux_mo299949
open Matrix

lemma diag_entry {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℂ) (lam : Fin r → ℝ) (i : Fin n) :
    (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ) i i
      = ((∑ j : Fin r, lam j * Complex.normSq (W i j) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def]
  ring

end OMA.Aux_mo299949

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  constructor
  · rintro ⟨W, hW1, hW2, hd⟩
    have hBU : B * (Bᴴ * W) = W := by
      rw [← Matrix.mul_assoc]
      calc B * Bᴴ * W = W * Wᴴ * W := by rw [hW2]
        _ = W := by rw [Matrix.mul_assoc, hW1, Matrix.mul_one]
    have hU1 : (Bᴴ * W)ᴴ * (Bᴴ * W) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Wᴴ * B * (Bᴴ * W) = Wᴴ * (B * Bᴴ) * W := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [← hW2]; calc Wᴴ * (W * Wᴴ) * W = (Wᴴ * W) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
                                  _ = 1 := by rw [hW1, Matrix.mul_one]
    refine ⟨Bᴴ * W, hU1, (mul_eq_one_comm.mp hU1), fun i => ?_⟩
    rw [hBU]
    have := hd i
    rw [OMA.Aux_mo299949.diag_entry] at this
    exact_mod_cast this.symm
  · rintro ⟨U, hU1, hU2, hd⟩
    refine ⟨B * U, ?_, ?_, fun i => ?_⟩
    · rw [Matrix.conjTranspose_mul]
      calc Uᴴ * Bᴴ * (B * U) = Uᴴ * (Bᴴ * B) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.mul_one, hU1]
    · rw [Matrix.conjTranspose_mul]
      calc B * U * (Uᴴ * Bᴴ) = B * (U * Uᴴ) * Bᴴ := by simp only [Matrix.mul_assoc]
        _ = B * Bᴴ := by rw [hU2, Matrix.mul_one]
    · rw [OMA.Aux_mo299949.diag_entry, hd i]
