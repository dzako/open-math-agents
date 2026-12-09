import OMAStatements.S_mo_462624
import Mathlib

namespace OMA.Aux462624

def C (n : ℕ) (a : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) Unit ℝ :=
  Matrix.of fun i _ => Sum.elim a 0 i

def N (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 B 0 1

def J (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

lemma hNJ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (N n B).transpose * J n = Matrix.fromBlocks 0 (-1) 1 (-B.transpose) := by
  unfold N J
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp

lemma hNJN (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (N n B).transpose * J n * N n B = Matrix.fromBlocks 0 (-1) 1 (B - B.transpose) := by
  rw [hNJ]
  unfold N
  rw [Matrix.fromBlocks_multiply]
  simp [sub_eq_add_neg]

lemma hM (n : ℕ) (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    OMA.S_mo_462624.M n a B = Matrix.fromBlocks 1 0 (C n a) (N n B) := rfl

lemma hΩ (n : ℕ) : OMA.S_mo_462624.Ω n = Matrix.fromBlocks 0 0 0 (J n) := rfl

lemma hprod (n : ℕ) (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (OMA.S_mo_462624.M n a B).transpose * OMA.S_mo_462624.Ω n * OMA.S_mo_462624.M n a B
      = Matrix.fromBlocks
        ((C n a).transpose * J n * C n a) ((C n a).transpose * J n * N n B)
        ((N n B).transpose * J n * C n a) ((N n B).transpose * J n * N n B) := by
  rw [hM, hΩ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

end OMA.Aux462624

theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  rw [OMA.Aux462624.hprod, OMA.Aux462624.hΩ, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    constructor
    · funext i
      rw [OMA.Aux462624.hNJ] at h3
      have h5 := congr_fun (congr_fun h3 (Sum.inr i)) ()
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, OMA.Aux462624.C] using h5
    · rw [OMA.Aux462624.hNJN] at h4
      unfold OMA.Aux462624.J at h4
      rw [Matrix.fromBlocks_inj] at h4
      exact (sub_eq_zero.mp h4.2.2.2).symm
  · rintro ⟨rfl, hB⟩
    have hC : OMA.Aux462624.C n 0 = 0 := by
      ext i j
      cases i <;> simp [OMA.Aux462624.C]
    rw [hC, OMA.Aux462624.hNJN, hB]
    simp [OMA.Aux462624.J]
