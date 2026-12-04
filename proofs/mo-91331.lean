import OMAStatements.S_mo_91331
import Mathlib

namespace OMA.P_mo_91331

open Finset OMA.S_mo_91331

private lemma packingRec_isGreatest {X : Type} [DecidableEq X] :
    ∀ (L : List (Finset X)), L.Nodup → ∀ (s : Finset X),
      IsGreatest {m : ℕ | ∃ P : Finset (Finset X), P.card = m ∧
        (∀ a ∈ P, a ∈ L ∧ a ⊆ s) ∧ (P : Set (Finset X)).PairwiseDisjoint id}
        (packingRec L s) := by
  intro L hnodup
  induction L with
  | nil =>
    intro s
    refine ⟨⟨∅, rfl, by simp, by simp⟩, ?_⟩
    rintro m ⟨P, rfl, hP, _⟩
    have hPe : P = ∅ := by
      ext a
      simp only [notMem_empty, iff_false]
      intro ha
      exact (List.not_mem_nil (hP a ha).1)
    simp [hPe, packingRec]
  | cons a rest ih =>
    intro s
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not, hrest_nodup⟩
    have ih_s := ih hrest_nodup s
    by_cases has : a ⊆ s
    · simp only [packingRec, if_pos has]
      have ih_diff := ih hrest_nodup (s \ a)
      constructor
      · rcases le_total (packingRec rest s) (packingRec rest (s \ a) + 1) with hle | hle
        · rw [max_eq_right hle]
          obtain ⟨P₂, hP₂_card, hP₂_mem, hP₂_disj⟩ := ih_diff.1
          have ha_not_P₂ : a ∉ P₂ := fun haP => ha_not (hP₂_mem a haP).1
          refine ⟨insert a P₂, ?_, ?_, ?_⟩
          · rw [card_insert_of_notMem ha_not_P₂, hP₂_card]
          · intro b hb
            rw [mem_insert] at hb
            rcases hb with rfl | hbP₂
            · exact ⟨List.mem_cons_self, has⟩
            · exact ⟨List.mem_cons_of_mem a (hP₂_mem b hbP₂).1,
                (hP₂_mem b hbP₂).2.trans sdiff_subset⟩
          · rw [coe_insert]
            refine hP₂_disj.insert fun b hbP₂ _ => ?_
            have hb_sub : b ⊆ s \ a := (hP₂_mem b hbP₂).2
            rw [Finset.disjoint_left]
            intro x hxa hxb
            exact (mem_sdiff.mp (hb_sub hxb)).2 hxa
        · rw [max_eq_left hle]
          obtain ⟨P₁, hP₁_card, hP₁_mem, hP₁_disj⟩ := ih_s.1
          exact ⟨P₁, hP₁_card, fun b hb => ⟨List.mem_cons_of_mem a (hP₁_mem b hb).1, (hP₁_mem b hb).2⟩,
            hP₁_disj⟩
      · rintro m ⟨P, rfl, hP_mem, hP_disj⟩
        by_cases haP : a ∈ P
        · let P' := P.erase a
          have hP'_valid : P'.card ∈ {m : ℕ | ∃ Q : Finset (Finset X), Q.card = m ∧
              (∀ b ∈ Q, b ∈ rest ∧ b ⊆ s \ a) ∧ (Q : Set (Finset X)).PairwiseDisjoint id} := by
            refine ⟨P', rfl, ?_, ?_⟩
            · intro b hb
              rw [mem_erase] at hb
              rcases hb with ⟨hba, hbP⟩
              have hb_mem := hP_mem b hbP
              have hb_rest : b ∈ rest := (List.mem_cons.mp hb_mem.1).resolve_left hba
              have hdisj : Disjoint b a := hP_disj hbP haP hba
              refine ⟨hb_rest, fun x hxb => mem_sdiff.mpr ⟨hb_mem.2 hxb, ?_⟩⟩
              exact fun hxa => Finset.disjoint_left.mp hdisj hxb hxa
            · exact hP_disj.subset (by simp [P'])
          have hle := ih_diff.2 hP'_valid
          have hcard : P.card = P'.card + 1 := (card_erase_add_one haP).symm
          exact le_trans (by omega) (le_max_right _ _)
        · have hP_valid : P.card ∈ {m : ℕ | ∃ Q : Finset (Finset X), Q.card = m ∧
              (∀ b ∈ Q, b ∈ rest ∧ b ⊆ s) ∧ (Q : Set (Finset X)).PairwiseDisjoint id} := by
            refine ⟨P, rfl, fun b hb => ?_, hP_disj⟩
            have hb_mem := hP_mem b hb
            have hba : b ≠ a := fun h => haP (h ▸ hb)
            exact ⟨(List.mem_cons.mp hb_mem.1).resolve_left hba, hb_mem.2⟩
          exact le_trans (ih_s.2 hP_valid) (le_max_left _ _)
    · simp only [packingRec, if_neg has]
      constructor
      · obtain ⟨P₁, hP₁_card, hP₁_mem, hP₁_disj⟩ := ih_s.1
        exact ⟨P₁, hP₁_card, fun b hb => ⟨List.mem_cons_of_mem a (hP₁_mem b hb).1, (hP₁_mem b hb).2⟩,
          hP₁_disj⟩
      · rintro m ⟨P, rfl, hP_mem, hP_disj⟩
        have hP_valid : P.card ∈ {m : ℕ | ∃ Q : Finset (Finset X), Q.card = m ∧
            (∀ b ∈ Q, b ∈ rest ∧ b ⊆ s) ∧ (Q : Set (Finset X)).PairwiseDisjoint id} := by
          refine ⟨P, rfl, fun b hb => ?_, hP_disj⟩
          have hb_mem := hP_mem b hb
          have hba : b ≠ a := fun h => has (h ▸ hb_mem.2)
          exact ⟨(List.mem_cons.mp hb_mem.1).resolve_left hba, hb_mem.2⟩
        exact ih_s.2 hP_valid

end OMA.P_mo_91331

open Finset OMA.S_mo_91331 OMA.P_mo_91331 in
theorem OMA.solution : type_of% @OMA.S_mo_91331.main := by
  intro X _ _ _ k α _ _ exactDiameter _
  have h := packingRec_isGreatest (candidates (X := X) k α exactDiameter).toList
    (Finset.nodup_toList _) univ
  convert h using 1
  ext m
  simp only [Set.mem_ofPred_eq, Finset.mem_toList, candidates, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.subset_univ, and_true]
