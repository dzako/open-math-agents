import OMAStatements.S_mo_508213
import Mathlib

namespace P11j0B508213
open OMA.S_mo_508213

theorem pa_succ (l : List ℤ) (k : ℕ) : partialAlt l (k + 1) = l.getD k 0 - partialAlt l k := by
  unfold partialAlt
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
  rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
  ring

theorem total (l : List ℤ) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, (-1) ^ j * l.getD (j - 1) 0) = (-1) ^ n * partialAlt l n := by
  unfold partialAlt
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [← mul_assoc, ← pow_add]
  congr 1
  rw [show n + (n - j) = j + 2 * (n - j) by omega, pow_add, pow_mul]
  simp

theorem part1 : ∀ l : List ℤ, Valid l →
      ∀ i, i < l.length → l.getD i 0 = 1 → i = 0 ∨ i = l.length - 1 := by
  intro l ⟨ht, hp⟩ i hi h1
  by_contra hne
  push Not at hne
  have a1 := hp (i + 1) (by omega) (by omega)
  have a2 := hp i (by omega) (by omega)
  have := pa_succ l i
  rw [h1] at this
  linarith

end P11j0B508213

open OMA.S_mo_508213 in
theorem OMA.solution : type_of% @OMA.S_mo_508213.main := by
  refine ⟨fun l _ hv => P11j0B508213.part1 l hv, ?_⟩
  rintro ⟨l, hl, hv⟩
  have hlen : l.length = 6 := by simpa using hl.length_eq
  have hsum := hl.sum_eq
  have hmem : ∀ x ∈ l, x = 1 ∨ x = 2 := by
    intro x hx
    have := hl.subset hx
    simpa using this
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, l⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  have nb : b ≠ 1 := fun h => by have := P11j0B508213.part1 _ hv 1 (by simp) (by simp [h]); simp at this
  have nc : c ≠ 1 := fun h => by have := P11j0B508213.part1 _ hv 2 (by simp) (by simp [h]); simp at this
  have nd : d ≠ 1 := fun h => by have := P11j0B508213.part1 _ hv 3 (by simp) (by simp [h]); simp at this
  have ne : e ≠ 1 := fun h => by have := P11j0B508213.part1 _ hv 4 (by simp) (by simp [h]); simp at this
  have ha := hmem a (by simp)
  have hb := hmem b (by simp)
  have hc := hmem c (by simp)
  have hd := hmem d (by simp)
  have he := hmem e (by simp)
  have hf := hmem f (by simp)
  simp at hsum
  omega
