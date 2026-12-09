import OMAStatements.S_mo_354645
import Mathlib

/-!
Pull the constant factors out of each inner integral (integral_const_mul needs no
integrability); both sides become a x * (∫ b z * c z) * (∫ d y * f y).
-/

theorem OMA.solution : type_of% @OMA.S_mo_354645.main := by
  intro a b c d f x _ _
  have e1 : ∀ z, (∫ y : ℝ, (c z * d y) * f y) = c z * ∫ y : ℝ, d y * f y := fun z => by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    ring
  have e2 : ∀ y, (∫ z : ℝ, (a x * b z) * (c z * d y)) = (a x * d y) * ∫ z : ℝ, b z * c z :=
    fun y => by
      rw [← MeasureTheory.integral_const_mul]
      congr 1
      funext z
      ring
  simp only [e1, e2]
  have e3 : (∫ z : ℝ, (a x * b z) * (c z * ∫ y : ℝ, d y * f y)) =
      (a x * ∫ y : ℝ, d y * f y) * ∫ z : ℝ, b z * c z := by
    rw [← MeasureTheory.integral_const_mul (a x * ∫ y : ℝ, d y * f y)]
    congr 1
    funext z
    ring
  have e4 : (∫ y : ℝ, (a x * d y * ∫ z : ℝ, b z * c z) * f y) =
      (a x * ∫ z : ℝ, b z * c z) * ∫ y : ℝ, d y * f y := by
    rw [← MeasureTheory.integral_const_mul (a x * ∫ z : ℝ, b z * c z)]
    congr 1
    funext y
    ring
  rw [e3, e4]
  ring
