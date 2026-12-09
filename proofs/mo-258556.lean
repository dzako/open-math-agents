import OMAStatements.S_mo_258556
import Mathlib

namespace OMA.Aux258556

def Sep (n a b : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ F, S.card = a) ∧ (∀ S ∈ F, ∀ U ∈ F, S ≠ U → b ≤ (symmDiff S U).card)

end OMA.Aux258556

open OMA.Aux258556 in
theorem OMA.solution : type_of% @OMA.S_mo_258556.main := by
  intro n a b c ha han hb h
  classical
  have hne : (Finset.univ.filter (Sep n a b)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      constructor
      · intro S hS; exact absurd hS (Finset.notMem_empty S)
      · intro S hS; exact absurd hS (Finset.notMem_empty S)⟩⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (Sep n a b)) Finset.card hne
  have hFP : Sep n a b F := (Finset.mem_filter.mp hF).2
  refine ⟨F, hFP.1, hFP.2, ?_⟩
  intro T hT
  have hthr : (a + 1) / 2 + (b - 1) / 2 ≤ T.card :=
    le_trans (le_trans h (min_le_right _ _)) hT
  have ha' : (a + 1) / 2 + (b - 1) / 2 ≤ a := le_trans h (min_le_left _ _)
  obtain ⟨T0, hT0T, hT0card⟩ := Finset.exists_subset_card_eq hthr
  obtain ⟨S0, hT0S0, -, hS0card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T0)
    (by rw [hT0card]; exact ha' : T0.card ≤ a)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact han)
  have hex : ∃ S ∈ F, (symmDiff S S0).card < b ∨ S = S0 := by
    by_cases hS0 : S0 ∈ F
    · exact ⟨S0, hS0, Or.inr rfl⟩
    · have hnotP : ¬ Sep n a b (insert S0 F) := by
        intro hP
        have h1 := hmax (insert S0 F) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
        rw [Finset.card_insert_of_notMem hS0] at h1
        omega
      by_contra hcon
      push_neg at hcon
      apply hnotP
      refine ⟨?_, ?_⟩
      · intro S hS
        rcases Finset.mem_insert.mp hS with h1 | h1
        · rw [h1]; exact hS0card
        · exact hFP.1 S h1
      · intro S hS U hU hSU
        rcases Finset.mem_insert.mp hS with h1 | h1
        · rcases Finset.mem_insert.mp hU with h2 | h2
          · exact absurd (h1.trans h2.symm) hSU
          · rw [h1, symmDiff_comm]
            exact (hcon U h2).1
        · rcases Finset.mem_insert.mp hU with h2 | h2
          · rw [h2]
            exact (hcon S h1).1
          · exact hFP.2 S h1 U h2 hSU
  obtain ⟨S, hSF, hSd⟩ := hex
  refine ⟨S, hSF, ?_⟩
  have hScard : S.card = a := hFP.1 S hSF
  have hsub : T0 ⊆ (S ∩ T) ∪ (S0 \ S) := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxS, hT0T hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hT0S0 hx, hxS⟩)
  have h1 : T0.card ≤ (S ∩ T).card + (S0 \ S).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have h2 : 2 * (S0 \ S).card < b := by
    rcases hSd with hlt | heq
    · have e1 : (symmDiff S S0).card = (S \ S0).card + (S0 \ S).card := by
        rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      have e2 := Finset.card_sdiff_add_card_inter S S0
      have e3 := Finset.card_sdiff_add_card_inter S0 S
      rw [Finset.inter_comm] at e3
      omega
    · rw [heq, Finset.sdiff_self, Finset.card_empty]
      omega
  omega
