import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R3.H3 := by
  intro n hn hprod
  have hn0 : n ≠ 0 := hn.ne'
  have h2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm]
  have hsum : n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [← h2n, ← hprod, Nat.factorization_prod (fun p _ => by positivity),
      Finsupp.finset_sum_apply]
  have hone : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨h2, hp'⟩ := Finset.mem_erase.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two h2).pow
    have hd : 2 ∣ 1 + p ^ n.factorization p := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) hd
  rw [hsum]
  calc (n.primeFactors.erase 2).card
      ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
        simpa using Finset.card_nsmul_le_sum _ _ 1 hone
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
