import OMAStatements.S_mo_295369

theorem OMA.solution : type_of% @OMA.S_mo_295369.main := by
  intro X _ _ _
  haveI : Filter.IsCountablyGenerated (uniformity Bool) := by
    rw [DiscreteUniformity.eq_principal_setRelId]
    exact Filter.isCountablyGenerated_principal _
  exact BaireSpace.of_completelyPseudoMetrizable
