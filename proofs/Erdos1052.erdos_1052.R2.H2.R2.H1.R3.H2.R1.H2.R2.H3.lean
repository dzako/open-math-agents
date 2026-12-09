import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H2.R2
-- Credit: @tomo3141592653
-- H3 := ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)
-- Elementary residue arithmetic modulo 4 and modulo 3.

namespace OMA.E1052X

theorem t3 : ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  intro a ha
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  constructor
  · apply Nat.factorization_eq_zero_of_not_dvd
    rw [pow_succ]
    omega
  · exact ⟨2 ^ k, by ring⟩

end OMA.E1052X

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R2.H3 :=
  OMA.E1052X.t3
