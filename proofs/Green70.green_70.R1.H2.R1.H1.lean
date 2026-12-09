import OMAReductions.R_Green70_green_70_R1_H2_R1
import Mathlib

open Green70 in
theorem OMA.solution : OMA.R_Green70_green_70_R1_H2_R1.H1 := by
  intro h k ℓ _
  obtain ⟨n₀, hn⟩ := h (max k 4) (max ℓ 6) (le_max_right _ _) (le_max_right _ _)
  refine ⟨n₀, fun P hP => ?_⟩
  rcases hn P hP with ⟨S, hS, hc, hcol⟩ | ⟨S, hS, hc, hvis⟩
  · left
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show k ≤ S.card by rw [hc]; exact le_max_left _ _)
    exact ⟨T, hT.trans hS, hTc, hcol.subset (by exact_mod_cast hT)⟩
  · right
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show ℓ ≤ S.card by rw [hc]; exact le_max_left _ _)
    exact ⟨T, hT.trans hS, hTc, hvis.mono (by exact_mod_cast hT)⟩
