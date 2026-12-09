import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H1_R2
import Mathlib

/-!
# Step `H3` of the reduction `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R2.H1.R2`.

-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H1_R2.H3 := by
  intro a ha
  have ht : 2 ^ a = 2 * 2 ^ (a - 1) := by
    rw [show a = (a - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm, Nat.add_sub_cancel]
  have hodd : Odd (2 ^ a + 1) := by
    rw [ht]
    exact odd_two_mul_add_one (2 ^ (a - 1))
  have hpow : 2 ^ a % 2 = 0 := by
    rw [Nat.pow_mod, Nat.mod_self, Nat.zero_pow (by omega)]
  have hne : ¬2 ∣ 1 + 2 ^ a := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]
    omega
  have hf : (1 + 2 ^ a).factorization 2 = 0 :=
    (Nat.factorization_eq_zero_iff (n := 1 + 2 ^ a) (p := 2)).2 (Or.inr (Or.inl hne))
  exact ⟨hf, hodd⟩
