import OMAStatements.S_mo_363969
import Mathlib

open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_363969.main := by
  intro adjacent Word cyc prime trail
  have hnt : ¬ trail ⟨8, ![0,1,2,0,1,2,0,3,4]⟩ := by
    intro h
    have := @h 0 3 (by decide)
    exact absurd this (by decide)
  refine ⟨⟨8, ![0,1,2,0,1,2,0,3,4]⟩, by simp only [prime, adjacent, cyc]; decide, hnt, ?_⟩
  intro S hS z hz0 hz1
  have hp : (⟨8, ![0,1,2,0,1,2,0,3,4]⟩ : Word) ∉ S := fun h => hnt (hS _ h).2
  rw [Finset.prod_insert hp]
  have hpos : 0 < ∏ w ∈ S, (1 - z ^ (w.1 + 1))⁻¹ := by
    apply Finset.prod_pos
    intro w _
    have : z ^ (w.1 + 1) < 1 := pow_lt_one₀ hz0.le hz1 (by omega)
    exact inv_pos.mpr (by linarith)
  have h9 : 0 < z ^ (8 + 1) := pow_pos hz0 _
  have h9' : z ^ (8 + 1) < 1 := pow_lt_one₀ hz0.le hz1 (by omega)
  have hgt : 1 < (1 - z ^ (8 + 1))⁻¹ := by
    rw [one_lt_inv₀ (by linarith)]; linarith
  show _ < (1 - z ^ (8 + 1))⁻¹ * _
  nlinarith
