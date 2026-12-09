import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1
import Mathlib

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro p n j hp
  have hq : 0 < p ^ j := pow_pos hp j
  generalize p ^ j = q at hq ⊢
  have e := Nat.div_add_mod n q
  have hr : n % q < q := Nat.mod_lt _ hq
  generalize n / q = a at e
  generalize n % q = r at e hr ⊢
  have h2 : 2 * n = 2 * r + q * (2 * a) := by rw [← e]; ring
  have h3 : (2 * n) / q = 2 * a + (2 * r) / q := by
    rw [h2, Nat.add_mul_div_left _ _ hq]; omega
  rw [h3]
  split_ifs with h
  · have : (2 * r) / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  · have : (2 * r) / q = 0 := Nat.div_eq_of_lt (by omega)
    omega
