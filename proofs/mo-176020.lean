import OMAStatements.S_mo_176020

open OMA.S_mo_176020

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [F, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simpa [F, Matrix.cons_val_zero] using
        (hasDerivAt_id (0 : ℂ)).mul_const (1 : ℂ)
    · simpa [F, Matrix.cons_val_one, Matrix.cons_val_zero] using
        (hasDerivAt_id (0 : ℂ)).mul_const t
    · simpa [F, Matrix.cons_val_one, Matrix.cons_val_zero] using
        (hasDerivAt_id (0 : ℂ)).mul_const (t^2)
  · intro u t
    change u * (u * t^2) = (u*t)^2
    ring
  · intro x y z
    refine ⟨(z-y)/2, x-z, (z+y)/2, ?_, ?_, ?_⟩ <;> ring
