import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3.H1 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := by
    by_contra hc
    have h2 : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  have h1 : p ^ e % 4 = 1 := by
    rcases h with ⟨m, rfl⟩ | h
    · rw [← two_mul, pow_mul, Nat.pow_mod]
      have : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      rw [this]; simp
    · rw [Nat.pow_mod, h]; simp
  have hne : 1 + p ^ e ≠ 0 := by positivity
  have a : (2:ℕ) ^ 1 ∣ 1 + p ^ e := by omega
  have b : ¬ (2:ℕ) ^ 2 ∣ 1 + p ^ e := by omega
  have a' := (Nat.prime_two.pow_dvd_iff_le_factorization hne).1 a
  have b' := mt (Nat.prime_two.pow_dvd_iff_le_factorization hne).2 b
  omega
