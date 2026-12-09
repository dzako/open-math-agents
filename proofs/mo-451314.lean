import OMAStatements.S_mo_451314
import Mathlib

namespace OMA.Aux451314

theorem sup_part {L : Type} [CompleteBooleanAlgebra L]
    (hccc : ∀ A : Set L, (⊥ : L) ∉ A → A.PairwiseDisjoint id → A.Countable) (S : Set L) :
    ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
  obtain ⟨A, hAmax⟩ := zorn_subset
    {A : Set L | (⊥ : L) ∉ A ∧ A.PairwiseDisjoint id ∧ ∀ a ∈ A, ∃ s ∈ S, a ≤ s} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro ⟨A, hA, hbot⟩
      exact (hc hA).1 hbot
    · rintro a ⟨A1, hA1, ha⟩ b ⟨A2, hA2, hb⟩ hab
      rcases hchain.total hA1 hA2 with h | h
      · exact (hc hA2).2.1 (h ha) hb hab
      · exact (hc hA1).2.1 ha (h hb) hab
    · rintro a ⟨A, hA, ha⟩
      exact (hc hA).2.2 a ha)
  obtain ⟨⟨hbot, hdisj, hle⟩, hmax⟩ := hAmax
  have hcount := hccc A hbot hdisj
  choose! f hf using hle
  refine ⟨f '' A, ?_, hcount.image f, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (hf a ha).1
  · apply le_antisymm
    · apply sSup_le_sSup
      rintro _ ⟨a, ha, rfl⟩
      exact (hf a ha).1
    · apply sSup_le
      intro s hs
      by_contra hns
      have hb : s \ sSup (f '' A) ≠ ⊥ := by
        rw [Ne, sdiff_eq_bot_iff]
        exact hns
      have hdis : ∀ a ∈ A, Disjoint (s \ sSup (f '' A)) a := by
        intro a ha
        have h1 : a ≤ sSup (f '' A) := le_trans (hf a ha).2 (le_sSup ⟨a, ha, rfl⟩)
        exact disjoint_sdiff_self_left.mono_right h1
      have hmem : insert (s \ sSup (f '' A)) A ∈
          {A : Set L | (⊥ : L) ∉ A ∧ A.PairwiseDisjoint id ∧ ∀ a ∈ A, ∃ s ∈ S, a ≤ s} := by
        refine ⟨?_, ?_, ?_⟩
        · rintro (h | h)
          · exact hb h.symm
          · exact hbot h
        · apply hdisj.insert
          intro a ha _
          exact hdis a ha
        · rintro a (rfl | ha)
          · exact ⟨s, hs, sdiff_le⟩
          · exact ⟨f a, (hf a ha).1, (hf a ha).2⟩
      have hsub := hmax hmem (Set.subset_insert _ _)
      have hbA : s \ sSup (f '' A) ∈ A := hsub (Set.mem_insert _ _)
      have hself := hdis _ hbA
      exact hb (disjoint_self.mp hself)

end OMA.Aux451314

open OMA.Aux451314 in
theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by
  intro L _
  constructor
  · intro h A hbot hdisj
    obtain ⟨C, hCA, hCc, hsup⟩ := (h A).1
    apply hCc.mono
    intro a ha
    by_contra haC
    have hd : Disjoint a (sSup C) := by
      rw [disjoint_sSup_iff]
      intro c hc
      exact hdisj ha (hCA hc) (fun h => haC (by rw [h]; exact hc))
    have hle : a ≤ sSup C := by
      rw [hsup]
      exact le_sSup ha
    have h0 : a = ⊥ := hd.eq_bot_of_le hle
    exact hbot (by rw [← h0]; exact ha)
  · intro hccc S
    refine ⟨sup_part hccc S, ?_⟩
    obtain ⟨C, hCS, hCc, hsup⟩ := sup_part hccc (compl '' S)
    refine ⟨compl '' C, ?_, hCc.image _, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hCS hc
      rw [compl_compl]
      exact hs
    · have h1 : sInf (compl '' C) = (sSup C)ᶜ := compl_sSup'.symm
      have h2 : sInf S = (sSup (compl '' S))ᶜ := by
        rw [compl_sSup', Set.image_image]
        simp
      rw [h1, h2, hsup]
