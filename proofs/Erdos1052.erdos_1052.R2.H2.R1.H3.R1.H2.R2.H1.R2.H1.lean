import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R2.H1 := by
  intro p e hp h2 he
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have hpe : p ^ e % 4 = 1 := by
    rcases he with ⟨t, rfl⟩ | h4
    · have hsq : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq]
      simp
    · rw [Nat.pow_mod, h4]
      simp
  generalize p ^ e = x at hpe ⊢
  have hx : 1 + x = 2 * ((x + 1) / 2) := by omega
  have hnd : ¬ 2 ∣ (x + 1) / 2 := by omega
  rw [hx, Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnd]
