import OMAStatements.S_mo_471711
import Mathlib

namespace OMA.P_mo_471711

private lemma first_eq {K : Type} [DivisionRing K] (x₁ y₁ z₁ x₂ y₂ z₂ : K)
    (hx₁ : x₁ ≠ 0) (hy₁ : y₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₂ : y₂ ≠ 0)
    (h1 : y₂⁻¹ * x₂ - y₁⁻¹ * x₁ ≠ 0) (h2 : x₂⁻¹ * y₂ - x₁⁻¹ * y₁ ≠ 0) :
    x₁ * (-((y₂⁻¹ * x₂ - y₁⁻¹ * x₁)⁻¹ * (y₂⁻¹ * z₂ - y₁⁻¹ * z₁))) +
    y₁ * (-((x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁))) +
    z₁ * 1 = 0 := by
  set a₁ : K := y₁⁻¹ * x₁
  set a₂ : K := y₂⁻¹ * x₂
  set b₁ : K := y₁⁻¹ * z₁
  set b₂ : K := y₂⁻¹ * z₂
  have ha₁ : a₁ ≠ 0 := mul_ne_zero (inv_ne_zero hy₁) hx₁
  have ha₂ : a₂ ≠ 0 := mul_ne_zero (inv_ne_zero hy₂) hx₂
  have ha₁_inv : x₁⁻¹ * y₁ = a₁⁻¹ := by simp [a₁, mul_inv_rev]
  have ha₂_inv : x₂⁻¹ * y₂ = a₂⁻¹ := by simp [a₂, mul_inv_rev]
  have hz₁ : x₁⁻¹ * z₁ = a₁⁻¹ * b₁ := by
    rw [← ha₁_inv, mul_assoc, ← mul_assoc y₁, mul_inv_cancel₀ hy₁, one_mul]
  have hz₂ : x₂⁻¹ * z₂ = a₂⁻¹ * b₂ := by
    rw [← ha₂_inv, mul_assoc, ← mul_assoc y₂, mul_inv_cancel₀ hy₂, one_mul]
  have hdiff_inv : (a₂⁻¹ - a₁⁻¹) = -(a₂⁻¹ * (a₂ - a₁) * a₁⁻¹) := by
    rw [mul_sub, sub_mul, inv_mul_cancel₀ ha₂, one_mul, mul_assoc,
      mul_inv_cancel₀ ha₁, mul_one, neg_sub]
  have hinv : (a₂⁻¹ - a₁⁻¹)⁻¹ = -(a₁ * (a₂ - a₁)⁻¹ * a₂) := by
    have hprod : (a₂⁻¹ - a₁⁻¹) * (-(a₁ * (a₂ - a₁)⁻¹ * a₂)) = 1 := by
      rw [hdiff_inv, neg_mul_neg]
      calc a₂⁻¹ * (a₂ - a₁) * a₁⁻¹ * (a₁ * (a₂ - a₁)⁻¹ * a₂)
          = a₂⁻¹ * (a₂ - a₁) * ((a₁⁻¹ * a₁) * (a₂ - a₁)⁻¹) * a₂ := by simp only [mul_assoc]
        _ = a₂⁻¹ * ((a₂ - a₁) * (a₂ - a₁)⁻¹) * a₂ := by
            rw [inv_mul_cancel₀ ha₁, one_mul]; simp only [mul_assoc]
        _ = a₂⁻¹ * a₂ := by rw [mul_inv_cancel₀ h1, mul_one]
        _ = 1 := inv_mul_cancel₀ ha₂
    exact inv_eq_of_mul_eq_one_right hprod
  suffices hred : y₁⁻¹ *
      (x₁ * (-((a₂ - a₁)⁻¹ * (b₂ - b₁))) +
       y₁ * (-((a₂⁻¹ - a₁⁻¹)⁻¹ * (a₂⁻¹ * b₂ - a₁⁻¹ * b₁))) + z₁) = 0 by
    have h0 := (mul_eq_zero.mp hred).resolve_left (inv_ne_zero hy₁)
    simpa [ha₁_inv, ha₂_inv, hz₁, hz₂] using h0
  rw [mul_add, mul_add, ← mul_assoc y₁⁻¹ x₁, ← mul_assoc y₁⁻¹ y₁, inv_mul_cancel₀ hy₁, one_mul]
  change a₁ * (-((a₂ - a₁)⁻¹ * (b₂ - b₁))) +
      (-((a₂⁻¹ - a₁⁻¹)⁻¹ * (a₂⁻¹ * b₂ - a₁⁻¹ * b₁))) + b₁ = 0
  rw [hinv, neg_mul, neg_neg]
  have hterm2 : a₁ * (a₂ - a₁)⁻¹ * a₂ * (a₂⁻¹ * b₂ - a₁⁻¹ * b₁) =
      a₁ * (a₂ - a₁)⁻¹ * (b₂ - a₂ * a₁⁻¹ * b₁) := by
    rw [mul_sub, mul_assoc (a₁ * (a₂ - a₁)⁻¹) a₂ (a₂⁻¹ * b₂), ← mul_assoc a₂ a₂⁻¹ b₂,
      mul_inv_cancel₀ ha₂, one_mul, mul_assoc (a₁ * (a₂ - a₁)⁻¹) a₂ (a₁⁻¹ * b₁),
      ← mul_assoc a₂ a₁⁻¹ b₁, ← mul_sub]
  rw [hterm2, mul_neg, ← mul_assoc, ← mul_neg, ← mul_add]
  have hinner : -((b₂ - b₁)) + (b₂ - a₂ * a₁⁻¹ * b₁) = -(a₂ - a₁) * (a₁⁻¹ * b₁) := by
    rw [neg_sub, neg_mul, sub_mul, ← mul_assoc a₁ a₁⁻¹ b₁, mul_inv_cancel₀ ha₁, one_mul,
      ← mul_assoc a₂ a₁⁻¹ b₁]
    abel
  rw [hinner]
  calc a₁ * (a₂ - a₁)⁻¹ * (-(a₂ - a₁) * (a₁⁻¹ * b₁)) + b₁
      = -(a₁ * ((a₂ - a₁)⁻¹ * (a₂ - a₁)) * a₁⁻¹ * b₁) + b₁ := by
          simp only [neg_mul, mul_neg, mul_assoc]
    _ = -(a₁ * a₁⁻¹ * b₁) + b₁ := by rw [inv_mul_cancel₀ h1, mul_one]
    _ = -b₁ + b₁ := by rw [mul_inv_cancel₀ ha₁, one_mul]
    _ = 0 := neg_add_cancel b₁

end OMA.P_mo_471711

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx₁ hy₁ hx₂ hy₂ h1 h2
  refine ⟨OMA.P_mo_471711.first_eq x₁ y₁ z₁ x₂ y₂ z₂ hx₁ hy₁ hx₂ hy₂ h1 h2, ?_⟩
  have h1' : y₁⁻¹ * x₁ - y₂⁻¹ * x₂ ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.mpr h1
  have h2' : x₁⁻¹ * y₁ - x₂⁻¹ * y₂ ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.mpr h2
  have hswap := OMA.P_mo_471711.first_eq x₂ y₂ z₂ x₁ y₁ z₁ hx₂ hy₂ hx₁ hy₁ h1' h2'
  have hu : (y₁⁻¹ * x₁ - y₂⁻¹ * x₂)⁻¹ * (y₁⁻¹ * z₁ - y₂⁻¹ * z₂) =
      (y₂⁻¹ * x₂ - y₁⁻¹ * x₁)⁻¹ * (y₂⁻¹ * z₂ - y₁⁻¹ * z₁) := by
    rw [← neg_sub (y₂⁻¹ * x₂), inv_neg, ← neg_sub (y₂⁻¹ * z₂), neg_mul_neg]
  have hv : (x₁⁻¹ * y₁ - x₂⁻¹ * y₂)⁻¹ * (x₁⁻¹ * z₁ - x₂⁻¹ * z₂) =
      (x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁) := by
    rw [← neg_sub (x₂⁻¹ * y₂), inv_neg, ← neg_sub (x₂⁻¹ * z₂), neg_mul_neg]
  simpa only [hu, hv] using hswap
