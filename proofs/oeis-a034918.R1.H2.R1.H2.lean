import OMAReductions.R_oeis_a034918_R1_H2_R1
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

-- Step oeis-a034918.R1.H2.R1.H2: induction on k. If A (order 2^k) is persymmetric, Hadamard and
-- det A > 0, then A ⊗ B with B = [[1, 1], [-1, 1]], indexed by (i, b) ↦ 2i + b, is again persymmetric
-- (rev (2i + b) = 2 rev i + rev b), Hadamard (Kronecker products), and det = (det A)^2 · 2^(2^k) > 0.

open Matrix
open scoped Kronecker

namespace OMA.A034918

def B2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; -1, 1]

lemma B2_pers : OMA.S_oeis_a034918.IsPersymmetric B2 := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma B2_had : B2.IsHadamard := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [B2, Unitary.mem_iff]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B2, Matrix.mul_apply, Fin.sum_univ_two]

lemma B2_det : B2.det = 2 := by
  simp [B2, Matrix.det_fin_two_of]

def eqv (k : ℕ) : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 2 k).symm)

lemma eqv_rev (k : ℕ) (p : Fin (2 ^ k) × Fin 2) : (eqv k p).rev = eqv k (p.1.rev, p.2.rev) := by
  apply Fin.ext
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  simp only [eqv, Equiv.trans_apply, finCongr_apply, Fin.val_rev, Fin.val_cast,
    finProdFinEquiv_apply_val]
  omega

lemma base : ∃ A : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℤ,
    OMA.S_oeis_a034918.IsPersymmetric A ∧ A.IsHadamard ∧ 0 < A.det := by
  show ∃ A : Matrix (Fin 1) (Fin 1) ℤ, OMA.S_oeis_a034918.IsPersymmetric A ∧ A.IsHadamard ∧ 0 < A.det
  refine ⟨!![1], ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    fin_cases i; fin_cases j; rfl
  · intro i j
    fin_cases i; fin_cases j; simp
  · ext i j
    fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  · ext i j
    fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  · simp

lemma step (k : ℕ) (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ)
    (hp : OMA.S_oeis_a034918.IsPersymmetric A) (hh : A.IsHadamard) (hd : 0 < A.det) :
    ∃ A' : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℤ,
      OMA.S_oeis_a034918.IsPersymmetric A' ∧ A'.IsHadamard ∧ 0 < A'.det := by
  refine ⟨reindex (eqv k) (eqv k) (A ⊗ₖ B2), ?_, (hh.kronecker B2_had).reindex _ _, ?_⟩
  · intro x y
    obtain ⟨⟨i, b⟩, rfl⟩ := (eqv k).surjective x
    obtain ⟨⟨j, c⟩, rfl⟩ := (eqv k).surjective y
    rw [eqv_rev, eqv_rev]
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kronecker_apply]
    rw [hp i j, B2_pers b c]
  · rw [det_reindex_self, det_kronecker, B2_det]
    simp only [Fintype.card_fin]
    exact mul_pos (pow_pos hd 2) (by positivity)

lemma all (k : ℕ) : ∃ A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ,
    OMA.S_oeis_a034918.IsPersymmetric A ∧ A.IsHadamard ∧ 0 < A.det := by
  induction k with
  | zero => exact base
  | succ k ih =>
    obtain ⟨A, h1, h2, h3⟩ := ih
    exact step k A h1 h2 h3

end OMA.A034918

theorem OMA.solution : OMA.R_oeis_a034918_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a034918_R1_H2_R1.H2
  intro k _
  exact OMA.A034918.all k
