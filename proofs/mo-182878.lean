import OMAStatements.S_mo_182878
import Mathlib
open OMA.S_mo_182878 in
theorem OMA.solution : type_of% @OMA.S_mo_182878.main := by
  intro n B x
  have hit : ∀ z : Finset (Fin n), (∀ b ∈ B, ¬ b ⊆ z) ↔ ∀ b ∈ B, ∃ a ∈ b, a ∉ z := by
    intro z
    simp only [Finset.not_subset]
  have hc : ∀ z : Finset (Fin n), (∀ b ∈ B, ∃ a ∈ b, a ∉ z) → ∃ s ∈ candidates B, s ⊆ zᶜ := by
    intro z hz
    choose c hc1 hc2 using fun (b : B) => hz b.1 b.2
    refine ⟨B.attach.image c, ⟨c, hc1, rfl⟩, ?_⟩
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_compl.mpr (hc2 b)
  constructor
  · rintro ⟨h1, h2⟩
    rw [hit] at h1
    have crit : ∀ a, a ∉ x → ∃ b ∈ B, b ⊆ insert a x := by
      intro a ha
      by_contra hcon
      push Not at hcon
      have h3 := h2 (insert a x) (Finset.subset_insert a x) hcon
      exact ha (h3 ▸ Finset.mem_insert_self a x)
    have minimal : ∀ s ∈ candidates B, s ⊆ xᶜ → s = xᶜ := by
      rintro s ⟨c, hc1, rfl⟩ hs
      apply le_antisymm hs
      intro a ha
      have ha' : a ∉ x := Finset.mem_compl.mp ha
      obtain ⟨b, hb, hbs⟩ := crit a ha'
      have hcb : c ⟨b, hb⟩ ∈ B.attach.image c :=
        Finset.mem_image_of_mem c (Finset.mem_attach _ _)
      have h3 : c ⟨b, hb⟩ ∈ xᶜ := hs hcb
      have h4 : c ⟨b, hb⟩ ∈ insert a x := hbs (hc1 ⟨b, hb⟩)
      rcases Finset.mem_insert.mp h4 with h5 | h5
      · rw [← h5]
        exact hcb
      · exact absurd h5 (Finset.mem_compl.mp h3)
    obtain ⟨s, hs, hsx⟩ := hc x h1
    have hseq := minimal s hs hsx
    rw [hseq] at hs
    exact ⟨hs, minimal⟩
  · rintro ⟨⟨c, hc1, hcx⟩, hmin⟩
    have h1 : ∀ b ∈ B, ∃ a ∈ b, a ∉ x := by
      intro b hb
      refine ⟨c ⟨b, hb⟩, hc1 _, ?_⟩
      have h2 : c ⟨b, hb⟩ ∈ xᶜ := by
        rw [hcx]
        exact Finset.mem_image_of_mem c (Finset.mem_attach _ _)
      exact Finset.mem_compl.mp h2
    refine ⟨(hit x).mpr h1, fun y hxy hy => ?_⟩
    obtain ⟨s, hs, hsy⟩ := hc y ((hit y).mp hy)
    have hsx : s ⊆ xᶜ := hsy.trans (Finset.compl_subset_compl.mpr hxy)
    have hseq := hmin s hs hsx
    apply le_antisymm _ hxy
    intro a ha
    by_contra hax
    have hax' : a ∈ xᶜ := Finset.mem_compl.mpr hax
    rw [← hseq] at hax'
    exact Finset.mem_compl.mp (hsy hax') ha
