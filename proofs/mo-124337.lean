import OMAStatements.S_mo_124337

theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  have h1 : ∀ S : Finset (ZMod 2 × ZMod 2),
      ((∀ u ∈ S, u.1*u.2 = 0) ∧ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.1*v.2 + u.2*v.1 ≠ 0)) →
      S.card ≤ 2 := by
    decide +kernel
  have h2 : ((∀ u ∈ ({(1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)), u.1*u.2 = 0) ∧
      (∀ u ∈ ({(1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)),
        ∀ v ∈ ({(1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)), u ≠ v → u.1*v.2 + u.2*v.1 ≠ 0)) ∧
      ({(1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)).card = 2 := by
    decide +kernel
  exact ⟨h1, _, h2⟩
