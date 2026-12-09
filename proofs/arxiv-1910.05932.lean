import OMAStatements.S_arxiv_1910_05932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := by
  intro Γ _ _ _ U hU
  by_cases h2 : ∃ γ : Γ, γ ∉ U ∧ γ + γ ∈ U
  · exact Or.inr (Or.inl h2)
  by_cases h3 : ∃ γ : Γ, γ + γ ∉ U ∧ γ ∈ U
  · exact Or.inr (Or.inr (Or.inl h3))
  push_neg at h2 h3
  have H : ∀ g : Γ, g ∈ U ↔ g + g ∈ U := by
    intro g
    constructor
    · intro hg
      by_contra hc
      exact h3 g hc hg
    · intro hg
      by_contra hc
      exact h2 g hc hg
  by_cases h0 : (0 : Γ) ∈ U
  · by_cases hneg : ∃ x ∈ U, x < 0
    · obtain ⟨x, hxU, hx0⟩ := hneg
      refine Or.inl ⟨x, hx0, fun u hu => ?_⟩
      have hm : min u x ∈ U := by
        rcases min_cases u x with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; exact hu
        · rw [h]; exact hxU
      have hle : min u x + min u x ≤ u + x := add_le_add (min_le_left u x) (min_le_right u x)
      exact hU hle ((H _).1 hm)
    · push_neg at hneg
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      ext u
      constructor
      · intro hu
        exact hneg u hu
      · intro hu
        exact hU hu h0
  · have hsub : ∀ u ∈ U, (0 : Γ) < u := by
      intro u hu
      exact lt_of_not_ge (fun h => h0 (hU h hu))
    by_cases hI : U = Set.Ioi 0
    · exact Or.inr (Or.inr (Or.inr (Or.inl hI)))
    have hy : ∃ y : Γ, 0 < y ∧ y ∉ U := by
      by_contra hc
      push_neg at hc
      apply hI
      ext u
      constructor
      · intro hu
        exact hsub u hu
      · intro hu
        exact hc u hu
    obtain ⟨y, hy0, hyU⟩ := hy
    refine Or.inl ⟨-y, neg_neg_iff_pos.mpr hy0, fun u hu => ?_⟩
    have hyy : y + y ∉ U := fun h => hyU ((H y).2 h)
    have hlt : y + y < u := lt_of_not_ge (fun h => hyy (hU h hu))
    have heq : (u + -y) + (u + -y) = u + (u - (y + y)) := by abel
    have hle : u ≤ (u + -y) + (u + -y) := by
      rw [heq]
      exact le_add_of_nonneg_right (sub_nonneg.mpr hlt.le)
    exact (H _).2 (hU hle hu)
