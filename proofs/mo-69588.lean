import OMAStatements.S_mo_69588

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    by_contra hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have : Real.arctan x < 0 := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono hlt
      nlinarith
    · have : 0 < Real.arctan x := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono hgt
      nlinarith
  · rintro rfl
    simp
