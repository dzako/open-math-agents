import OMAStatements.S_mo_198280
import Mathlib

open OMA.S_mo_198280 in
theorem OMA.solution : type_of% @OMA.S_mo_198280.main := by
  refine ⟨?_, ?_⟩
  · intro rows width _ _ _ _
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    generalize Fintype.card (tableaux rows) = m
    generalize Fintype.card (tableaux (width :: rows)) = n
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right m n), ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left m n), Nat.mul_comm]
  · intro h
    obtain ⟨k, ⟨e⟩⟩ := h [2, 1] 2 (by decide) (by decide) (by decide) (by decide)
    have hc := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin] at hc
    have h1 : Fintype.card (tableaux [2, 1]) = 2 := by decide
    have h2 : Fintype.card (tableaux [2, 2, 1]) = 5 := by
      set_option maxRecDepth 100000 in decide +kernel
    rw [h1, h2] at hc
    omega
