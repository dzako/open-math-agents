import OMAStatements.S_arxiv_2112_02247
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_02247.main := by
  intro a b γ hab hc hb hne t ht x y hxy
  by_contra hlt
  push Not at hlt
  have hxy' : x < y := by
    rcases lt_or_eq_of_le hxy with h | h
    · exact h
    · subst h; exact absurd hlt (lt_irrefl _)
  set F : ℝ → ℝ := fun s => γ y s - γ x s with hF
  have hcont : ContinuousOn F (Set.Icc t b) :=
    ((hc y).mono (Set.Icc_subset_Icc_left ht.1)).sub ((hc x).mono (Set.Icc_subset_Icc_left ht.1))
  have hFt : F t < 0 := by simp only [hF]; linarith
  have hFb : 0 < F b := by simp only [hF, hb]; linarith
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.2 hcont ⟨hFt.le, hFb.le⟩
  have hst : s ≠ t := by rintro rfl; linarith
  have hsb : s ≠ b := by rintro rfl; linarith
  have hsI : s ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt ht.1 (lt_of_le_of_ne hs.1 (Ne.symm hst)), lt_of_le_of_ne hs.2 hsb⟩
  exact hne y x (ne_of_gt hxy') s hsI (by simp only [hF] at hs0; linarith)
