import OMAReductions.R_OeisA7918_conjecture1_R1_H2_R1
import Mathlib

/-!
Step OeisA7918.conjecture1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA7918.conjecture1.R1.H2.R1.

If every `n ≥ 6` has some `m ≥ 1` with `a n + k * (30 * m)` prime for all `k < n`, then for every
`n > 0` there is `d` such that `a n, a n + d, ..., a n + (n - 1) d` is an arithmetic progression of
primes with `d > 0` (here `a n` is the least prime `≥ n`).

Proof. For `n ≥ 6` take `d = 30 * m`. For `n ≤ 5` the values are `a 1 = a 2 = 2`, `a 3 = 3` and
`a 4 = a 5 = 5`, and the progressions `2`; `2, 3`; `3, 5, 7`; `5, 11, 17, 23`; `5, 11, 17, 23, 29`
(differences `1, 1, 2, 6, 6`) consist of primes.
-/

namespace OMA.A7918R1H2R1H1Proof

open OeisA7918

theorem a_four : a 4 = 5 := by
  dsimp [a]
  have h : IsLeast { p : ℕ | p.Prime ∧ 4 ≤ p } 5 := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rintro p ⟨hp, h4⟩
    by_contra hlt
    have h' : p = 4 := by omega
    subst h'
    norm_num at hp
  exact h.csInf_eq

theorem a_five : a 5 = 5 := by
  dsimp [a]
  have h : IsLeast { p : ℕ | p.Prime ∧ 5 ≤ p } 5 :=
    ⟨⟨by norm_num, le_rfl⟩, fun p hp ↦ hp.2⟩
  exact h.csInf_eq

end OMA.A7918R1H2R1H1Proof

theorem OMA.solution : OMA.R_OeisA7918_conjecture1_R1_H2_R1.H1 := by
  intro h n hn
  rcases Nat.lt_or_ge n 6 with hlt | hge
  · interval_cases n
    · refine ⟨1, ?_⟩
      unfold OeisA7918.isApOfNPrimes
      rw [OeisA7918.a_1]
      refine ⟨by norm_num, ?_⟩
      intro k hk
      interval_cases k
      norm_num
    · refine ⟨1, ?_⟩
      unfold OeisA7918.isApOfNPrimes
      rw [OeisA7918.a_2]
      refine ⟨by norm_num, ?_⟩
      intro k hk
      interval_cases k <;> norm_num
    · refine ⟨2, ?_⟩
      unfold OeisA7918.isApOfNPrimes
      rw [OeisA7918.a_3]
      refine ⟨by norm_num, ?_⟩
      intro k hk
      interval_cases k <;> norm_num
    · refine ⟨6, ?_⟩
      unfold OeisA7918.isApOfNPrimes
      rw [OMA.A7918R1H2R1H1Proof.a_four]
      refine ⟨by norm_num, ?_⟩
      intro k hk
      interval_cases k <;> norm_num
    · refine ⟨6, ?_⟩
      unfold OeisA7918.isApOfNPrimes
      rw [OMA.A7918R1H2R1H1Proof.a_five]
      refine ⟨by norm_num, ?_⟩
      intro k hk
      interval_cases k <;> norm_num
  · obtain ⟨m, hm1, hprime⟩ := h n hge
    refine ⟨30 * m, ?_⟩
    unfold OeisA7918.isApOfNPrimes
    exact ⟨by omega, hprime⟩
