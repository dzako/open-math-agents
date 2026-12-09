import OMAStatements.S_mo_243647

namespace OMA.P_mo_243647

open OMA.S_mo_243647
open CategoryTheory CategoryTheory.Limits

/-- Equivalence between pullback-free test-object transitivity and composition via pullbacks,
and characterization of epimorphisms for set-valued span completeness. -/
theorem solution_main : type_of% @OMA.S_mo_243647.main := by
  constructor
  · intro C _ R B l r _
    constructor
    · intro htrans
      exact htrans (pullback r l) (pullback.fst r l) (pullback.snd r l) pullback.condition
    · rintro ⟨z, hzl, hzr⟩ T x y hxy
      refine ⟨pullback.lift x y hxy ≫ z, ?_, ?_⟩
      · rw [Category.assoc, hzl, ← Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, hzr, ← Category.assoc, pullback.lift_snd]
  · intro R B l r
    rw [CategoryTheory.ofHom_epi_iff_surjective]
    constructor
    · intro hsurj a b
      obtain ⟨x | x, hx⟩ := hsurj (a, b)
      · left
        exact ⟨x, Prod.ext_iff.mp hx⟩
      · right
        obtain ⟨hr, hl⟩ := Prod.ext_iff.mp hx
        exact ⟨x, hl, hr⟩
    · rintro h ⟨a, b⟩
      rcases h a b with ⟨x, hl, hr⟩ | ⟨x, hl, hr⟩
      · exact ⟨Sum.inl x, Prod.ext hl hr⟩
      · exact ⟨Sum.inr x, Prod.ext hr hl⟩

end OMA.P_mo_243647

theorem OMA.solution : type_of% @OMA.S_mo_243647.main :=
  OMA.P_mo_243647.solution_main
