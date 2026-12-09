import OMAStatements.S_arxiv_2604_18894
import Mathlib

namespace OMA.Aux260418894

open Matrix OMA.S_arxiv_2604_18894

lemma inv_A (x : ℝ) : (A x)⁻¹ = !![1, -x; 0, 1] := by
  apply Matrix.inv_eq_right_inv
  unfold A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma c1 (x : ℝ) : (A x)⁻¹ * As1 * A x = !![0, -2 * x - 1; 0, 2] := by
  rw [inv_A]
  unfold As1 A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma c2 (x : ℝ) : (A x)⁻¹ * As2 * A x = !![1 - x, 1 - x ^ 2; 1, 1 + x] := by
  rw [inv_A]
  unfold As2 A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma feas (x : ℝ) : Feasible x ↔ -1 ≤ x ∧ x ≤ -1 / 2 := by
  unfold Feasible
  rw [c1, c2]
  constructor
  · rintro ⟨h1, h2⟩
    have a := h1 0 1
    have b := h2 1 1
    simp at a b
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h3 : 0 ≤ (1 - x) * (1 + x) := mul_nonneg (by linarith) (by linarith)
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;>
        first | linarith | (rw [abs_le]; constructor <;> linarith) | nlinarith

lemma fval (x : ℝ) : f x = 4 + 2 * x + 2 * x ^ 2 := by
  unfold f A G
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

lemma off01 (x : ℝ) : ((A x)ᵀ * G * A x) 0 1 = 2 * x + 1 := by
  unfold A G
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

lemma off10 (x : ℝ) : ((A x)ᵀ * G * A x) 1 0 = 2 * x + 1 := by
  unfold A G
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

end OMA.Aux260418894

open Matrix OMA.S_arxiv_2604_18894 OMA.Aux260418894 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18894.main := by
  refine ⟨fun x => ⟨c1 x, c2 x⟩, ?_, fval, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [feas, Set.mem_Icc]
  · refine ⟨(feas _).mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    intro x hx
    obtain ⟨h1, h2⟩ := (feas x).mp hx
    rw [fval, fval]
    have h3 : 0 ≤ (1 + x) * (-x) := mul_nonneg (by linarith) (by linarith)
    constructor
    · nlinarith
    · intro h
      have h4 : x * (x + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · linarith
      · linarith
  · refine ⟨(feas _).mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    intro x hx
    rw [fval, fval]
    constructor
    · nlinarith [sq_nonneg (x + 1 / 2)]
    · intro h
      have h3 : (x + 1 / 2) ^ 2 = 0 := by nlinarith
      have h4 := (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h3
      linarith
  · rw [c1, c2]
    constructor <;> norm_num
  · intro x
    constructor
    · intro h
      have h1 : ((A x)ᵀ * G * A x) 0 1 = 0 := h (by decide)
      rw [off01] at h1
      linarith
    · intro hx i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · show ((A x)ᵀ * G * A x) 0 1 = 0
        rw [off01]
        linarith
      · show ((A x)ᵀ * G * A x) 1 0 = 0
        rw [off10]
        linarith
      · exact absurd rfl hij
