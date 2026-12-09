import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R2_H2_R1.H1 := by
  intro p n j hp
  have hq : 0 < p ^ j := Nat.pow_pos hp
  generalize p ^ j = q at hq ⊢
  have hn : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have hr : n % q < q := Nat.mod_lt _ hq
  generalize n / q = a at hn ⊢
  generalize n % q = r at hn hr ⊢
  subst hn
  have h1 : (2 * (q * a + r)) = q * (2 * a) + 2 * r := by ring
  rw [h1]
  have h2 : (q * (2 * a) + 2 * r) / q = 2 * a + 2 * r / q := by
    rw [Nat.mul_add_div hq]
  rw [h2, Nat.add_sub_cancel_left]
  by_cases h : q ≤ 2 * r
  · have : 2 * r / q = 1 := by
      apply le_antisymm
      · rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
      · exact (Nat.le_div_iff_mul_le hq).2 (by omega)
    simp [h, this]
  · have : 2 * r / q = 0 := Nat.div_eq_of_lt (by omega)
    simp [h, this]
