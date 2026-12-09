import OMAStatements.S_oeis_a090825
import Mathlib

open OMA.S_oeis_a090825 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090825.main) := by
  intro h
  obtain ⟨z, hz⟩ := h 833 (by norm_num) (by norm_num) fun p hp hd => by
    have : p ∈ Nat.divisors 833 := by simp [hd]
    rw [show Nat.divisors 833 = {1, 7, 17, 49, 119, 833} by decide +kernel] at this
    simp at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hp <;> norm_num [InA053176]
  obtain ⟨t, ht⟩ := Bernoulli.vonStaudt_clausen 833
  rw [show (Finset.range 1668).filter (fun p => p.Prime ∧ (p - 1) ∣ 1666) = {2, 3, 239, 1667} by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hp, hd⟩ => ?_, by rintro (rfl | rfl | rfl | rfl) <;> norm_num⟩
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have : q ∈ Nat.divisors 1666 := by simp_all
    rw [show Nat.divisors 1666 = {1, 2, 7, 14, 17, 34, 49, 98, 119, 238, 833, 1666} by
      decide +kernel] at this
    simp at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert hp <;> norm_num] at ht
  have e : ((3 * 1667 * (3 ^ 833 + 1) * (t * 2390478 - 2003501) : ℤ) : ℚ) =
      (2 * 833 * 2390478 * z : ℤ) := by
    push_cast
    rw [ht, ← hz]
    norm_num [F]
    ring
  have := congrArg (Int.cast : ℤ → ZMod 239) (Int.cast_injective e)
  push_cast at this
  reduce_mod_char at this
  exact absurd this (by decide)
