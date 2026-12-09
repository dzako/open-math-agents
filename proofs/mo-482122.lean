import OMAStatements.S_mo_482122
import Mathlib

namespace SUAux

theorem conj_mul_one (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  have h := Complex.conj_mul' z
  rw [hz] at h
  simpa using h

theorem mul_conj_one (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]; exact conj_mul_one z hz

theorem smul_unitary {n : ℕ} (w : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (hw : w ∈ Matrix.unitaryGroup (Fin n) ℂ) : c • w ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hw ⊢
  rw [star_smul, smul_mul_smul_comm, hw, mul_conj_one c hc, one_smul]

end SUAux

open OMA.S_mo_482122 in
theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro w z ⟨hw, _⟩ hz
    exact SUAux.smul_unitary w (star z) (by rw [Complex.star_def, Complex.norm_conj]; exact hz) hw
  · intro w w' z z'
    simp only [ψ, star_mul, smul_mul_smul_comm]
    rw [mul_comm (star z') (star z)]
  · intro U hU
    have hdet := Matrix.det_of_mem_unitary hU
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (star U.det) (by omega : 0 < n)
    have hdn : ‖U.det‖ = 1 := by
      have h1 : star U.det * U.det = 1 := by
        have := Unitary.star_mul_self_of_mem hdet
        exact this
      have h2 := Complex.conj_mul' U.det
      rw [← Complex.star_def] at h2
      rw [h1] at h2
      have h3 : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast h2.symm
      have h4 := norm_nonneg U.det
      nlinarith
    have hzn : ‖z‖ = 1 := by
      have h1 : ‖z‖ ^ n = 1 := by
        rw [← norm_pow, hz, Complex.star_def, Complex.norm_conj, hdn]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp h1
    refine ⟨z • U, z, ⟨SUAux.smul_unitary U z hzn hU, ?_⟩, hzn, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, hz]
      have h1 : star U.det * U.det = 1 := Unitary.star_mul_self_of_mem hdet
      exact h1
    · simp only [ψ, smul_smul, SUAux.conj_mul_one z hzn, one_smul]
  · rintro w z ⟨_, hdet⟩ hz
    simp only [ψ]
    constructor
    · intro h
      have hw : w = z • 1 := by
        have := congrArg (fun M => z • M) h
        simp only [smul_smul, SUAux.mul_conj_one z hz, one_smul] at this
        exact this
      refine ⟨?_, hw⟩
      rw [hw, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
      exact hdet
    · rintro ⟨_, hw⟩
      rw [hw, smul_smul, SUAux.conj_mul_one z hz, one_smul]
