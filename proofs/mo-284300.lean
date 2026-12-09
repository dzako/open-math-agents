import OMAStatements.S_mo_284300
import Mathlib

open OMA.S_mo_284300 in
theorem OMA.solution : type_of% @OMA.S_mo_284300.main := by
  classical
  intro n d m hn hnm hmd H hH hdim
  set S : Finset (V n) := (Finset.univ : Finset (V n)).erase 0 with hS
  have hmult : ∀ x, mult H x = ∑ i : Fin d, if x ∈ H i then 1 else 0 := by
    intro x
    simp only [mult, Finset.card_filter]
  have hcardH : ∀ i, (S.filter fun x => x ∈ H i).card = 2 ^ n - 1 := by
    intro i
    have h1 : Fintype.card (H i) = 2 ^ n := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := H i), ZMod.card, hdim i]
    have h2 : (Finset.univ.filter fun x => x ∈ H i).card = 2 ^ n := by
      rw [← h1, Fintype.card_subtype]
    rw [hS, Finset.filter_erase, Finset.card_erase_of_mem (by simp), h2]
  have hsum : ∑ x ∈ S, mult H x = d * (2 ^ n - 1) := by
    simp_rw [hmult]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, hcardH]
    simp
  have hle : m * (∑ k ∈ Finset.Icc m d, t H k) ≤ ∑ x ∈ S, mult H x := by
    have e1 : ∀ k, t H k = (S.filter fun x => mult H x = k).card := by
      intro k; simp only [t, hS]
    simp_rw [e1]
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc m d, m * (S.filter fun x => mult H x = k).card
        ≤ ∑ k ∈ Finset.Icc m d, ∑ x ∈ S.filter (fun x => mult H x = k), mult H x := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Icc] at hk
          rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_filter] at hx
          omega
      _ = ∑ x ∈ S.filter (fun x => mult H x ∈ Finset.Icc m d), mult H x :=
          Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ ≤ ∑ x ∈ S, mult H x :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [← hsum]
  exact hle
