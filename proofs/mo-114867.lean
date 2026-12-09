import OMAStatements.S_mo_114867


theorem OMA.solution : type_of% @OMA.S_mo_114867.main := by
  intro X _ A
  constructor
  · intro H U V hU hV hAU hAV
    by_contra h
    have hsub : A ⊆ Uᶜ ∪ Vᶜ := by
      rw [← Set.compl_inter]
      exact fun x hx hxUV => h ⟨x, ⟨hx, hxUV.1⟩, hxUV.2⟩
    cases H Uᶜ Vᶜ hU.isClosed_compl hV.isClosed_compl hsub with
    | inl hAUc => exact hAU.elim fun x hx => hAUc hx.1 hx.2
    | inr hAVc => exact hAV.elim fun x hx => hAVc hx.1 hx.2
  · intro H F1 F2 hF1 hF2 hsub
    by_contra h
    have hAU : (A ∩ F1ᶜ).Nonempty := Set.not_subset.mp fun h1 => h (Or.inl h1)
    have hAV : (A ∩ F2ᶜ).Nonempty := Set.not_subset.mp fun h2 => h (Or.inr h2)
    rcases H F1ᶜ F2ᶜ hF1.isOpen_compl hF2.isOpen_compl hAU hAV with ⟨x, hx⟩
    exact (hsub hx.1.1).elim hx.1.2 hx.2
