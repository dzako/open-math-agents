import OMAReductions.R_Erdos1210_erdos_1210_R1_H2_R1
import Mathlib

/-!
# Erdos1210.erdos_1210.R1.H2.R1.H1

Every `b ∈ B` divides `P = ∏ b ∈ B, b` and every prime `p < n` divides `Q`, so the natural-number
quotients are exact; casting to `ℚ` gives `P Q ∑ 1/b ≤ P Q (∑ 1/p + C)`, and `P Q > 0`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_R1_H2_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun n B hB hcop => ?_⟩
  have h := hC n B hB hcop
  dsimp only at h
  have hP : (0 : ℚ) < ((∏ b ∈ B, b : ℕ) : ℚ) := by
    have : 0 < ∏ b ∈ B, b := Finset.prod_pos fun b hb => by have := (hB b hb).1; omega
    exact_mod_cast this
  have hQ : (0 : ℚ) < ((∏ p ∈ (range n).filter Nat.Prime, p : ℕ) : ℚ) := by
    have : 0 < ∏ p ∈ (range n).filter Nat.Prime, p :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    exact_mod_cast this
  have hsB : ((∑ b ∈ B, (∏ b ∈ B, b) / b : ℕ) : ℚ)
      = ((∏ b ∈ B, b : ℕ) : ℚ) * ∑ b ∈ B, (1 : ℚ) / (b : ℚ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (hB b hb).1; omega)
    rw [Nat.cast_div (Finset.dvd_prod_of_mem (fun b => b) hb) hb0]
    ring
  have hsS : ((∑ p ∈ (range n).filter Nat.Prime, (∏ p ∈ (range n).filter Nat.Prime, p) / p : ℕ) : ℚ)
      = ((∏ p ∈ (range n).filter Nat.Prime, p : ℕ) : ℚ)
          * ∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (p : ℚ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    rw [Nat.cast_div (Finset.dvd_prod_of_mem (fun p => p) hp) hp0]
    ring
  have hq := (Nat.cast_le (α := ℚ)).mpr h
  push_cast only [Nat.cast_mul, Nat.cast_add] at hq
  rw [hsB, hsS] at hq
  generalize ((∏ b ∈ B, b : ℕ) : ℚ) = P at hP hq
  generalize ((∏ p ∈ (range n).filter Nat.Prime, p : ℕ) : ℚ) = Q at hQ hq
  generalize ∑ b ∈ B, (1 : ℚ) / (b : ℚ) = A at hq ⊢
  generalize ∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (p : ℚ) = D at hq ⊢
  have hPQ : 0 < P * Q := mul_pos hP hQ
  have : P * Q * A ≤ P * Q * (D + C) := by linarith
  exact le_of_mul_le_mul_left this hPQ
