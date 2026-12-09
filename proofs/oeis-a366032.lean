import OMAStatements.S_oeis_a366032
import Mathlib

namespace OMA.A366032proof
open OMA.S_oeis_a366032

theorem hp : primePrefix 2 = [2, 3] := by
  simp [primePrefix, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

theorem rb (k : ℕ) : replacementBottom 3 k = Nat.dist (Nat.dist 2 3) (Nat.dist 3 k) := by
  show bottom 2 (primePrefix 2 ++ [k]) = _
  rw [hp]
  rfl

theorem pa2 : primeAt 2 = 3 := Nat.nth_prime_one_eq_three
theorem pa3 : primeAt 3 = 5 := Nat.nth_prime_two_eq_five

theorem least7 : IsLeast (replacements 3) 7 := by
  constructor
  · simp only [replacements, Set.mem_setOf_eq]
    refine ⟨?_, by decide, ?_⟩
    · show primeAt 2 < 7
      rw [pa2]; norm_num
    · rw [rb]; decide
  · intro k hk
    simp only [replacements, Set.mem_setOf_eq] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have h1' : primeAt 2 < k := h1
    rw [pa2] at h1'
    by_contra hlt
    push_neg at hlt
    interval_cases k
    all_goals first
      | exact absurd h2 (by decide)
      | exact h3 (by rw [rb]; decide)

theorem thm : type_of% @OMA.S_oeis_a366032.main := by
  refine ⟨?_, least7, ?_⟩
  · rintro n hn ⟨k, hk, hd⟩ hG
    have hk' : k = primeAt n := by omega
    have hm := hk.1
    simp only [replacements, Set.mem_setOf_eq] at hm
    apply hm.2.2
    rw [hk']
    exact hG n (by omega)
  · refine ⟨7, least7, ?_⟩
    rw [pa3]
    norm_num

end OMA.A366032proof

theorem OMA.solution : type_of% @OMA.S_oeis_a366032.main := OMA.A366032proof.thm
