import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R2.H3 := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := by
    have : Even (2 ^ a) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    exact this.add_one
  refine ⟨?_, hodd⟩
  rw [add_comm]
  exact Nat.factorization_eq_zero_of_not_dvd (by
    intro h; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h))
