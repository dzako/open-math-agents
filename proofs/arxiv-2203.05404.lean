import OMAStatements.S_arxiv_2203_05404
import Mathlib

namespace OMA.P_arxiv_2203_05404

open Matrix

lemma unit_aux {r : ℕ} {c : ℝ} (hc : 0 ≤ c) {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) : IsUnit (1 + c • (x * y)) := by
  have hy' : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit
  have h1 : (1 : Matrix (Fin r) (Fin r) ℝ) + c • (x * y) = (y⁻¹ + c • x) * y := by
    rw [add_mul, Matrix.nonsing_inv_mul y hy', smul_mul_assoc]
  rw [h1]
  have hM : (y⁻¹ + c • x).PosDef := hy.inv.add_posSemidef (hx.posSemidef.smul hc)
  exact hM.isUnit.mul hy.isUnit

lemma inv_mul_aux {r : ℕ} {P : Matrix (Fin r) (Fin r) ℝ} (h : IsUnit P) : P⁻¹ * P = 1 :=
  Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp h)

lemma mul_inv_aux {r : ℕ} {P : Matrix (Fin r) (Fin r) ℝ} (h : IsUnit P) : P * P⁻¹ = 1 :=
  Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp h)

lemma first_posDef {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef) (hy : y.PosDef) :
    (OMA.S_arxiv_2203_05404.F r α β x y).1.PosDef := by
  show (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))).PosDef
  have hP : IsUnit (1 + α • (x * y)) := unit_aux hα.le hx hy
  set P := 1 + α • (x * y) with hPdef
  set Q := 1 + β • (x * y) with hQdef
  have hPi : P⁻¹ * P = 1 := inv_mul_aux hP
  have hPi' : P * P⁻¹ = 1 := mul_inv_aux hP
  have hQP : Q * P = P * Q := by
    simp only [hPdef, hQdef, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, mul_comm α β]
    module
  have hxH : xᴴ = x := hx.isHermitian
  have hyH : yᴴ = y := hy.isHermitian
  have hG : (y + (α + β) • (yᴴ * x * y) + (α * β) • ((x * y)ᴴ * y * (x * y))).PosDef :=
    (hy.add_posSemidef ((hx.posSemidef.conjTranspose_mul_mul_same y).smul (by positivity))).add_posSemidef
      ((hy.posSemidef.conjTranspose_mul_mul_same (x * y)).smul (by positivity))
  have hPH : Pᴴ = 1 + α • (y * x) := by
    rw [hPdef, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, hxH,
      hyH, star_trivial]
  have key : Pᴴ * (y * P⁻¹ * Q) * P =
      y + (α + β) • (yᴴ * x * y) + (α * β) • ((x * y)ᴴ * y * (x * y)) := by
    have e1 : Pᴴ * (y * P⁻¹ * Q) * P = Pᴴ * y * Q := by
      calc Pᴴ * (y * P⁻¹ * Q) * P = Pᴴ * y * (P⁻¹ * (Q * P)) := by simp only [mul_assoc]
        _ = Pᴴ * y * Q := by rw [hQP, ← mul_assoc P⁻¹, hPi, one_mul]
    rw [e1, hPH, hQdef, conjTranspose_mul, hxH, hyH]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc, add_smul, smul_add, smul_smul]
    module
  have hs : star (P⁻¹) * Pᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, ← star_mul, hPi', star_one]
  have ha : y * P⁻¹ * Q = star (P⁻¹) *
      (y + (α + β) • (yᴴ * x * y) + (α * β) • ((x * y)ᴴ * y * (x * y))) * P⁻¹ := by
    rw [← key]
    calc y * P⁻¹ * Q = (star (P⁻¹) * Pᴴ) * (y * P⁻¹ * Q) * (P * P⁻¹) := by
          rw [hs, hPi', one_mul, mul_one]
      _ = star (P⁻¹) * (Pᴴ * (y * P⁻¹ * Q) * P) * P⁻¹ := by simp only [mul_assoc]
  rw [ha]
  have hPiU : IsUnit P⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hP
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hPiU).mpr hG

lemma ab_aux {A : Type*} [Ring A] (y x Pi P Q R Ri S : A) (h1 : Q * x = x * R) (h2 : R * Ri = 1)
    (h3 : x * S = P * x) (h4 : Pi * P = 1) : y * Pi * Q * (x * Ri * S) = y * x := by
  calc y * Pi * Q * (x * Ri * S) = y * Pi * ((Q * x) * Ri * S) := by simp only [mul_assoc]
    _ = y * Pi * (x * S) := by rw [h1, mul_assoc x R, h2, mul_one]
    _ = y * x := by rw [h3, ← mul_assoc, mul_assoc y Pi, h4, mul_one]

lemma back_aux {A : Type*} [Ring A] (x Ri S Si R : A) (h1 : S * Si = 1) (h2 : Ri * R = 1) :
    x * Ri * S * Si * R = x := by
  rw [mul_assoc (x * Ri) S, h1, mul_one, mul_assoc, h2, mul_one]

theorem solution_main : type_of% @OMA.S_arxiv_2203_05404.main := by
  intro r α β hα hβ _ x y hx hy
  have h1 := first_posDef hα hβ hx hy
  have h2 := first_posDef hβ hα hy hx
  refine ⟨h1, h2, ?_⟩
  have hP : IsUnit (1 + α • (x * y)) := unit_aux hα.le hx hy
  have hQ : IsUnit (1 + β • (x * y)) := unit_aux hβ.le hx hy
  have hR : IsUnit (1 + β • (y * x)) := unit_aux hβ.le hy hx
  have hS : IsUnit (1 + α • (y * x)) := unit_aux hα.le hy hx
  have eQx : (1 + β • (x * y)) * x = x * (1 + β • (y * x)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have exS : x * (1 + α • (y * x)) = (1 + α • (x * y)) * x := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have eyP : y * (1 + α • (x * y)) = (1 + α • (y * x)) * y := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have eRy : (1 + β • (y * x)) * y = y * (1 + β • (x * y)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have hab : (OMA.S_arxiv_2203_05404.F r α β x y).1 * (OMA.S_arxiv_2203_05404.F r α β x y).2
      = y * x :=
    ab_aux _ _ _ _ _ _ _ _ eQx (mul_inv_aux hR) exS (inv_mul_aux hP)
  have hba : (OMA.S_arxiv_2203_05404.F r α β x y).2 * (OMA.S_arxiv_2203_05404.F r α β x y).1
      = x * y :=
    ab_aux _ _ _ _ _ _ _ _ eyP.symm (mul_inv_aux hP) eRy.symm (inv_mul_aux hR)
  conv_lhs => rw [OMA.S_arxiv_2203_05404.F]
  rw [hab, hba]
  simp only [OMA.S_arxiv_2203_05404.F, Prod.mk.injEq]
  exact ⟨back_aux _ _ _ _ _ (mul_inv_aux hS) (inv_mul_aux hR),
    back_aux _ _ _ _ _ (mul_inv_aux hQ) (inv_mul_aux hP)⟩

end OMA.P_arxiv_2203_05404

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05404.main :=
  OMA.P_arxiv_2203_05404.solution_main
