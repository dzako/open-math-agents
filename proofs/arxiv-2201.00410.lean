import OMAStatements.S_arxiv_2201_00410
import Mathlib

namespace OMA.P_arxiv_2201_00410

open Polynomial Polynomial.Chebyshev

theorem T_mul_U (m k : ℤ) : 2 * T ℝ k * U ℝ m = U ℝ (m + k) + U ℝ (m - k) := by
  induction k using Polynomial.Chebyshev.induct with
  | zero => simp [two_mul]
  | one =>
    have h := U_add_one ℝ m
    have h2 := U_sub_one ℝ m
    rw [T_one]; linear_combination (-1 : ℝ[X]) * h
  | add_two k ih1 ih2 =>
    have h₁ := U_add_two ℝ (m + k)
    have h₂ := U_sub_two ℝ (m - k)
    have h₃ := T_add_two ℝ k
    linear_combination (norm := ring_nf) 2 * U ℝ m * h₃ - h₂ - h₁ - ih2 + 2 * (X : ℝ[X]) * ih1
  | neg_add_one k ih1 ih2 =>
    have h₁ := U_add_two ℝ (m + (-k - 1))
    have h₂ := U_sub_two ℝ (m - (-k - 1))
    have h₃ := T_add_two ℝ (-k - 1)
    linear_combination (norm := ring_nf) 2 * U ℝ m * h₃ - h₂ - h₁ - ih2 + 2 * (X : ℝ[X]) * ih1

theorem U_mul_sub_one (k a : ℤ) :
    U ℝ (a * k - 1) = U ℝ (k - 1) * (U ℝ (a - 1)).comp (T ℝ k) := by
  induction a using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp
  | add_two a ih1 ih2 =>
    have h₁ := T_mul_U ((a + 1) * k - 1) k
    have h₂ := congr_arg (comp · (T ℝ k)) <| U_add_one ℝ a
    simp only [sub_comp, mul_comp, ofNat_comp, X_comp] at h₂
    push_cast at ih1 h₂ ⊢
    ring_nf at ih1 ih2 h₁ h₂ ⊢
    linear_combination (norm := ring_nf) -h₁ + 2 * T ℝ k * ih1 - ih2 - U ℝ (k - 1) * h₂
  | neg_add_one a ih1 ih2 =>
    have h₁ := T_mul_U ((-a) * k - 1) k
    have h₂ := congr_arg (comp · (T ℝ k)) <| U_add_one ℝ (-a - 1)
    simp only [sub_comp, mul_comp, ofNat_comp, X_comp] at h₂
    push_cast at ih1 h₂ ⊢
    ring_nf at ih1 ih2 h₁ h₂ ⊢
    linear_combination (norm := ring_nf) -h₁ + 2 * T ℝ k * ih1 - ih2 - U ℝ (k - 1) * h₂

theorem U_eval_mul (k a : ℤ) (x : ℝ) :
    (U ℝ (a * k - 1)).eval x = (U ℝ (k - 1)).eval x * (U ℝ (a - 1)).eval ((T ℝ k).eval x) := by
  rw [U_mul_sub_one, eval_mul, eval_comp]

theorem solution_main : type_of% @OMA.S_arxiv_2201_00410.main := by
  intro κ _ x y _ _
  simp only [U_eval_mul]
  constructor
  · intro h
    have h12 := h 1 2 le_rfl (by norm_num)
    norm_num [U_one] at h12
    have : (U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((κ : ℤ) - 1)).eval y *
        ((T ℝ κ).eval y - (T ℝ κ).eval x) = 0 := by linear_combination h12 / 2
    rcases mul_eq_zero.1 this with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h) α β _ _
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring

end OMA.P_arxiv_2201_00410

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410.main :=
  OMA.P_arxiv_2201_00410.solution_main
