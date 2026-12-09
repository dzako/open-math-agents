import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R2
import Mathlib

theorem dvd3 (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h4 : (2 ^ (2 * k + 1)) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have h5 : p ^ (2 * k + 1) % 3 = 2 := by rw [Nat.pow_mod, hp]; exact h4
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R2.H3 := by
  intro P e
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := fun p _ => by positivity
  have hsum : (∏ p ∈ P, (1 + p ^ e p)).factorization 3 = ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
  rw [hsum]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter] at hp
        exact (Nat.prime_three.factorization_pos_of_dvd (by positivity) (dvd3 p (e p) hp.2.1 hp.2.2))
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
