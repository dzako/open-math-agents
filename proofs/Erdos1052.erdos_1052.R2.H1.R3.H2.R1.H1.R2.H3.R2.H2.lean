import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R2.H2 := by
  intro p e hp hp2 hp4 he
  obtain ⟨m, rfl⟩ := he
  have h1 : p ^ (2 * m + 1) % 4 = 3 := by
    rw [Nat.pow_mod, hp4, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h2 : (2:ℕ) ^ 2 ∣ 1 + p ^ (2 * m + 1) := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 h2
