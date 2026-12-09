import OMAStatements.S_oeis_a397307
import Mathlib

open OMA.S_oeis_a397307 in
theorem OMA.solution : type_of% @OMA.S_oeis_a397307.main := by
  intro n _
  classical
  unfold a exponents primeRepresentations
  apply Finset.card_bij (fun k _ => n - 2 ^ k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    obtain ⟨hk1, hk2, hp⟩ := hk
    have : 2 ^ k ≤ n := by
      by_contra h
      push_neg at h
      rw [Nat.sub_eq_zero_of_le h.le] at hp
      exact Nat.not_prime_zero hp
    exact ⟨Nat.lt_succ_of_le (Nat.sub_le _ _), hp, k, hk1, hk2, by omega⟩
  · intro k1 hk1 k2 hk2 h
    simp only [Finset.mem_filter, Finset.mem_range] at hk1 hk2
    have e1 : 2 ^ k1 ≤ n := by
      by_contra h
      push_neg at h
      have := hk1.2.2
      rw [Nat.sub_eq_zero_of_le h.le] at this
      exact Nat.not_prime_zero this
    have e2 : 2 ^ k2 ≤ n := by
      by_contra h
      push_neg at h
      have := hk2.2.2
      rw [Nat.sub_eq_zero_of_le h.le] at this
      exact Nat.not_prime_zero this
    have : 2 ^ k1 = 2 ^ k2 := by omega
    exact Nat.pow_right_injective le_rfl this
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_, hp, k, hk, hk1, hpk⟩ := hp
    refine ⟨k, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hk, hk1, by rwa [show n - 2 ^ k = p by omega]⟩
