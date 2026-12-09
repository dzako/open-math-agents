import OMAStatements.S_mo_155506

open OMA.S_mo_155506

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by
  intro h
  have h0 : (x₁ * x₂).coeff (y₁ * s₁) = (x₂ * x₁).coeff (y₁ * s₁) :=
    congrArg (fun f => f.coeff (y₁ * s₁)) h
  have hne1 : y₁ * y₂ ≠ y₁ * s₁ := by
    intro e
    have he := congrArg (fun p : Equiv.Perm ℤ => p 0) e
    simp [y₁, y₂, s₁] at he
  have hne2 : y₂ * y₁ ≠ y₁ * s₁ := by
    intro e
    have he := congrArg (fun p : Equiv.Perm ℤ => p 0) e
    simp [y₁, y₂, s₁] at he
  have hne3 : s₁ * y₁ ≠ y₁ * s₁ := by
    intro e
    have he := congrArg (fun p : Equiv.Perm ℤ => p 0) e
    simp [y₁, s₁] at he
  have h1 : (x₁ * x₂).coeff (y₁ * s₁) = 1 := by
    classical
    simp only [x₁, x₂, mul_add, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp [hne1]
  have h2 : (x₂ * x₁).coeff (y₁ * s₁) = 0 := by
    classical
    simp only [x₁, x₂, add_mul, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp [hne2, hne3]
  rw [h1, h2] at h0
  exact one_ne_zero h0
