import OMAStatements.S_mo_225392

open OMA.S_mo_225392

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext m
    change (m.det = 1 ∧ m 1 0 = 0) ∧ (m.det = 1 ∧ m 0 1 = 0) ↔
      m.det = 1 ∧ m 1 0 = 0 ∧ m 0 1 = 0
    tauto
  · intro h
    have hu : (!![1, 1; 0, 1] : Mat) ∈ upper := by
      change (!![1, 1; 0, 1] : Mat).det = 1 ∧ (!![1, 1; 0, 1] : Mat) 1 0 = 0
      norm_num [Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h] at hu
    have bad : (1 : ℚ) = 0 := hu.2
    exact one_ne_zero bad
  · intro t ht
    have hd : (!![t, 0; 0, t⁻¹] : Mat).det = 1 := by
      simp [Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, ht]
    exact ⟨⟨hd, rfl⟩, ⟨hd, rfl⟩⟩
