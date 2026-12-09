import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2
import Mathlib

/-! Since every element of `S` is at least 1, the set `S ∩ [1, x]` is the coercion of the finset
`S.filter (· ≤ x)`, and `Set.ncard_coe_finset` gives the count. -/

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2.H2 := by
  intro S hS x
  have e : ((S : Set ℕ) ∩ Set.Icc 1 x) = ↑(S.filter (· ≤ x)) := by
    ext a
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hS a h1, h2⟩
  rw [e, Set.ncard_coe_finset]
