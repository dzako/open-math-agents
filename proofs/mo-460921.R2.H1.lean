import OMAReductions.R_mo_460921_R2

open Finset

theorem OMA.solution : OMA.R_mo_460921_R2.H1 := by
  intro n t pos B U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases small : ∀ v, (U.filter fun i => v ∈ B i).card < t
    · exact ⟨∅,U,Subset.rfl,small,by simp,fun i hi => Or.inl hi⟩
    push Not at small
    obtain ⟨v,hv⟩ := small
    let D := U.filter fun i => v ∈ B i
    have sub : D ⊆ U := filter_subset _ _
    have count : (U \ D).card + D.card = U.card := by
      exact card_sdiff_add_card_eq_card sub
    have many : t ≤ D.card := hv
    have lt : U \ D ⊂ U := ⟨sdiff_subset,by
      intro rev
      have := card_le_card rev
      omega⟩
    obtain ⟨Z,A,a,l,c,h⟩ := ih _ lt
    refine ⟨insert v Z,A,a.trans sdiff_subset,l,?_,?_⟩
    · calc
        _ ≤ t*(Z.card+1) := Nat.mul_le_mul_left _ (card_insert_le _ _)
        _ ≤ _ := by rw [Nat.mul_add,Nat.mul_one]; omega
    · intro i hi
      by_cases cover : v ∈ B i
      · exact Or.inr ⟨v,mem_insert_self _ _,cover⟩
      rcases h i (mem_sdiff.mpr ⟨hi,fun m => cover (mem_filter.mp m).2⟩) with a|⟨u,b,e⟩
      · exact Or.inl a
      exact Or.inr ⟨u,mem_insert_of_mem b,e⟩
