import OMAStatements.S_arxiv_2201_05175
import Mathlib

open OMA.S_arxiv_2201_05175 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175.main := by
  intro σ n j hS hA i
  obtain ⟨h0, h1, h2⟩ := hS i
  obtain ⟨a0, a1, a2⟩ := hA i
  obtain ⟨b0, b1, b2⟩ := hA (i - 1)
  obtain ⟨c0, c1, c2⟩ := hA (i + 1)
  obtain ⟨d0, -, -⟩ := hS (i + 1)
  simp only [sub_add_cancel] at b2
  simp only [update, add_sub_cancel_right]
  refine ⟨by omega, by omega, ?_⟩
  rw [← h2]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, j (i - 1) - j i = 2 * k := by
    rcases a0 with h | h <;> rcases b0 with hh | hh
    · exact ⟨0, by omega⟩
    · exact ⟨-1, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  have : n i + j (i - 1) - j i = n i + 2 * k := by omega
  rw [this]
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring
