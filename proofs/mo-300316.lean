import OMAStatements.S_mo_300316
import Mathlib

namespace OMA.Aux300316

lemma ident {n : ℕ} (X Y Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (c c1 c2 : ℂ) (h : c2 = -c1) :
    Z * (X * Y + Y * X - c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      - (X * Y + Y * X - c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * Z
    = ((Z * X - X * Z) * Y + Y * (Z * X - X * Z) - c1 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      + (X * (Z * Y - Y * Z) + (Z * Y - Y * Z) * X - c2 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
  rw [h]
  simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc, neg_smul]
  abel

end OMA.Aux300316

theorem OMA.solution : type_of% @OMA.S_mo_300316.main := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _
    constructor
    · unfold OMA.S_mo_300316.sprod
      rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
        Matrix.trace_mul_comm Y X, Fintype.card_fin]
      have hne : ((n : ℂ) + 1) ≠ 0 := by
        have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [this]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simp only [smul_eq_mul]
      push_cast
      field_simp
      ring
    · unfold OMA.S_mo_300316.sprod
      rw [Matrix.trace_mul_comm Y X, add_comm (X * Y) (Y * X)]
  · intro X Y Z
    unfold OMA.S_mo_300316.sprod
    apply OMA.Aux300316.ident
    have e : Matrix.trace (X * (Z * Y - Y * Z)) = -Matrix.trace ((Z * X - X * Z) * Y) := by
      simp only [mul_sub, sub_mul, Matrix.trace_sub]
      rw [Matrix.trace_mul_comm X (Y * Z), Matrix.mul_assoc Y Z X, Matrix.trace_mul_comm Y (Z * X),
        Matrix.mul_assoc Z X Y, Matrix.mul_assoc X Z Y]
      ring
    rw [e]
    ring
  · have h0 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h1 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h2 : (⟨2, by omega⟩ : Fin (n + 1)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    refine ⟨Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1, Matrix.single ⟨1, by omega⟩ ⟨2, by omega⟩ 1,
      Matrix.trace_single_eq_of_ne _ _ _ h0, Matrix.trace_single_eq_of_ne _ _ _ h1, ?_⟩
    unfold OMA.S_mo_300316.sprod
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := h2),
      Matrix.trace_single_eq_of_ne (h := h2.symm)]
    intro h
    have h3 := congrFun (congrFun h ⟨0, by omega⟩) ⟨2, by omega⟩
    simp [Matrix.single_apply_same] at h3
