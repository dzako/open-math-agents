import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H2_R3.H1 := by
  intro n hn
  have hfac : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have hdvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [hfac]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.pos_iff_ne_zero.mp hn)).mpr le_rfl
  exact ⟨hdvd, Nat.le_of_dvd hn hdvd⟩
