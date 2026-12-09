import OMAStatements.S_mo_431657
import Mathlib

namespace P14J6M431657

def pp : Fin 7 → Fin 3 := ![0, 0, 1, 1, 1, 2, 2]
def qq : Fin 7 → Fin 3 := ![1, 2, 0, 1, 2, 0, 1]

noncomputable def A : Fin 7 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun i => Matrix.of fun a c => if a = pp i ∧ c = qq i then (1 : ℝ) else 0

def b : Fin 7 → ℝ := ![1, 0, 1, 0, 0, 0, 0]

theorem F_eq (u v : Fin 3 → ℝ) :
    (∑ i, (b i - dotProduct u (Matrix.mulVec (A i) v)) ^ 2) =
      (1 - u 0 * v 1) ^ 2 + (u 0 * v 2) ^ 2 + (1 - u 1 * v 0) ^ 2 + (u 1 * v 1) ^ 2 +
        (u 1 * v 2) ^ 2 + (u 2 * v 0) ^ 2 + (u 2 * v 1) ^ 2 := by
  simp [Fin.sum_univ_succ, Matrix.mulVec, dotProduct, A, b, pp, qq]
  ring

end P14J6M431657

open P14J6M431657 in
theorem OMA.solution : type_of% @OMA.S_mo_431657.main := by
  refine ⟨3, 3, 7, A, b, by norm_num, ?_⟩
  rintro ⟨x, y, h⟩
  have hF : ∀ u v : Fin 3 → ℝ, (∑ i, (b i - dotProduct x (Matrix.mulVec (A i) y)) ^ 2) ≤
      (∑ i, (b i - dotProduct u (Matrix.mulVec (A i) v)) ^ 2) := h
  set c : ℝ := ∑ i, (b i - dotProduct x (Matrix.mulVec (A i) y)) ^ 2 with hc
  have hcx := F_eq x y
  rw [← hc] at hcx
  have hcpos : 0 < c := by
    by_contra hle
    push Not at hle
    have h1 : (1 - x 0 * y 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x 0 * y 1), sq_nonneg (x 0 * y 2), sq_nonneg (1 - x 1 * y 0),
        sq_nonneg (x 1 * y 1), sq_nonneg (x 1 * y 2), sq_nonneg (x 2 * y 0), sq_nonneg (x 2 * y 1)]
    have h2 : (1 - x 1 * y 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x 0 * y 1), sq_nonneg (x 0 * y 2), sq_nonneg (1 - x 1 * y 0),
        sq_nonneg (x 1 * y 1), sq_nonneg (x 1 * y 2), sq_nonneg (x 2 * y 0), sq_nonneg (x 2 * y 1)]
    have h3 : (x 1 * y 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x 0 * y 1), sq_nonneg (x 0 * y 2), sq_nonneg (1 - x 1 * y 0),
        sq_nonneg (x 1 * y 1), sq_nonneg (x 1 * y 2), sq_nonneg (x 2 * y 0), sq_nonneg (x 2 * y 1)]
    have e1 : x 0 * y 1 = 1 := by nlinarith [pow_eq_zero_iff (n := 2) (a := 1 - x 0 * y 1) two_ne_zero |>.1 h1]
    have e2 : x 1 * y 0 = 1 := by nlinarith [pow_eq_zero_iff (n := 2) (a := 1 - x 1 * y 0) two_ne_zero |>.1 h2]
    have e3 : x 1 * y 1 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h3
    have : (x 0 * y 1) * (x 1 * y 0) = (x 1 * y 1) * (x 0 * y 0) := by ring
    rw [e1, e2, e3] at this
    norm_num at this
  set ε : ℝ := c / (c + 1) with hε
  have hεpos : 0 < ε := by positivity
  have hεlt : ε ^ 2 < c := by
    rw [hε, div_pow, div_lt_iff₀ (by positivity)]
    nlinarith
  have key := hF ![1, ε, 0] ![1 / ε, 1, 0]
  rw [F_eq] at key
  simp at key
  have : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hεpos.ne'
  nlinarith
