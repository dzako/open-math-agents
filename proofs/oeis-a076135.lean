import OMAStatements.S_oeis_a076135
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076135.main) := by
  intro h
  have hm : (1 : ℕ) ∈ {n : ℕ | 0 < n ∧ OMA.S_oeis_a076135.O n + 1 = OMA.S_oeis_a076135.E n} := by
    change 0 < (1 : ℕ) ∧ _
    simp [OMA.S_oeis_a076135.O, OMA.S_oeis_a076135.E, Finset.filter_singleton, Nat.primeFactorsList_one]
  exact (by decide : ¬ (906180359 : ℕ) ≤ 1) (h.2 hm)


