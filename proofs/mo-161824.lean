import OMAStatements.S_mo_161824
import Mathlib

/-!
Mathlib already proves that an integer Hadamard matrix indexed by a type with more than two
elements has order divisible by 4 (`Matrix.IsHadamard.four_dvd_card`); apply it to `Fin n`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_161824.main := by
  intro n A hA h
  have key := hA.four_dvd_card (by rw [Fintype.card_fin]; exact h)
  rwa [Fintype.card_fin] at key
