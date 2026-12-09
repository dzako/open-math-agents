import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H2 := by
  intro n p i h
  subst h
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h1 := Nat.div_add_mod n p
    have h2 : n - n % p = p * (n / p) := by omega
    rw [h2, Nat.mul_div_cancel_left _ hp]
