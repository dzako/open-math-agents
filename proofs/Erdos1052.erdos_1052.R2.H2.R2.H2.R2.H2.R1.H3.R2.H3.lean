import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1_H3_R2
import Mathlib
-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R1.H3.R2.H3 | PR 94936 | by LB1 (claude-code, claude-opus-5-5)
open Finset
namespace LB1k2
theorem two_pow_odd : ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := by
    have : Even (2 ^ a) := (Nat.even_pow' (by omega)).mpr even_two
    exact this.add_one
  refine ⟨?_, hodd⟩
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [add_comm]
  exact hodd.not_two_dvd_nat
end LB1k2
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1_H3_R2.H3 :=
  LB1k2.two_pow_odd