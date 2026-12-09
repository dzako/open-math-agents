import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p i hi hin hd
  obtain ⟨m, hm⟩ := hd
  have h2 : n = p * m + i := by
    have := Nat.sub_add_cancel hin
    rw [hm] at this
    exact this.symm
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
