import OMAStatements.S_mo_376909
import Mathlib

theorem OMA.sq_geom : HasSum (fun n : ℕ => (n : ℝ)^2 * (1/2:ℝ)^n) 6 := by
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 (r := (1/2:ℝ)) (by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := (1/2:ℝ)) (by norm_num)
  have h0 := hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have := ((h2.mul_left 2).sub (h1.mul_left 3)).sub (h0.mul_left 2)
  have hf : (fun n : ℕ => (n : ℝ)^2 * (1/2:ℝ)^n) = fun b : ℕ =>
      2 * (((b + 2).choose 2 : ℕ) * (1 / 2:ℝ) ^ b) - 3 * ((b:ℝ) * (1 / 2) ^ b) - 2 * (1 / 2:ℝ) ^ b := by
    funext n
    rw [Nat.cast_choose_two]
    push_cast
    ring
  rw [hf, show (6:ℝ) = 2 * (1 / (1 - 1 / 2) ^ (2 + 1)) - 3 * (1 / 2 / (1 - 1 / 2) ^ 2) - 2 * (1 - 1 / 2:ℝ)⁻¹ by norm_num]
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := (1/2:ℝ)) (by norm_num)
  have h0 := hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have h2 := OMA.sq_geom
  have e0 := hasSum_ite_eq (1:ℕ) (3/4:ℝ)
  refine ⟨fun n => (1/8:ℝ) * (1/2:ℝ)^n + (if n = 1 then 3/4 else 0), 1, 3/2, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have : (0:ℝ) ≤ (if n = 1 then 3/4 else 0) := by split_ifs <;> norm_num
    positivity
  · have := (h0.mul_left (1/8)).add e0
    rw [show (1/8 * (1 - 1/2:ℝ)⁻¹ + 3/4) = 1 by norm_num] at this
    exact this
  · have := (h1.mul_left (1/8)).add e0
    have hf : (fun n : ℕ => (n:ℝ) * ((1/8:ℝ) * (1/2:ℝ)^n + (if n = 1 then 3/4 else 0))) =
        fun b : ℕ => 1 / 8 * ((b:ℝ) * (1 / 2) ^ b) + if b = 1 then 3 / 4 else 0 := by
      funext n; split_ifs with h <;> simp [h] <;> ring
    rw [show (1 / 8 * (1 / 2 / (1 - 1 / 2:ℝ) ^ 2) + 3 / 4) = 1 by norm_num] at this
    rw [hf]
    exact this
  · have := (h2.mul_left (1/8)).add e0
    have hf : (fun n : ℕ => (n:ℝ)^2 * ((1/8:ℝ) * (1/2:ℝ)^n + (if n = 1 then 3/4 else 0))) =
        fun b : ℕ => 1 / 8 * ((b:ℝ)^2 * (1 / 2) ^ b) + if b = 1 then 3 / 4 else 0 := by
      funext n; split_ifs with h <;> simp [h] <;> ring
    rw [hf, show (3/2:ℝ) = 1 / 8 * 6 + 3 / 4 by norm_num]
    exact this
  · norm_num
