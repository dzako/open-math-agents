import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H1_R3.H1 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  have h4 : p ^ e % 4 = 1 := by
    rcases h with ⟨r, hr⟩ | h
    · have hx : p ^ r % 2 = 1 := by
        rw [Nat.pow_mod, hodd]; simp
      have : p ^ e = p ^ r * p ^ r := by rw [hr, pow_add]
      rw [this, Nat.mul_mod]
      have : p ^ r % 4 = 1 ∨ p ^ r % 4 = 3 := by omega
      rcases this with h | h <;> rw [h]
    · rw [Nat.pow_mod, h]; simp
  obtain ⟨q, hq⟩ : ∃ q, 1 + p ^ e = 2 * (2 * q + 1) := ⟨p ^ e / 4, by omega⟩
  rw [hq, Nat.factorization_mul (by omega) (by omega)]
  have h0 : (2 * q + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  simp [h0, Nat.Prime.factorization_self Nat.prime_two]
