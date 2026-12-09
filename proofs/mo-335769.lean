import OMAStatements.S_mo_335769

open OMA.S_mo_335769 Matrix Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_335769.main := by
  intro n m A D B h u hu
  let e := Polynomial.evalRingHom (0:ℝ)
  have ev (s : ℕ) (M : Matrix (Fin s) (Fin s) ℝ[X])
      (he : M.map e = 1) : M.det ≠ 0 := by
    intro hz
    have hh := e.map_det M
    change e M.det = (M.map e).det at hh
    rw [hz,map_zero,he,det_one] at hh
    norm_num at hh
  have h1 : full B ≠ 0 := by
    apply ev
    ext i j; by_cases h : i=j <;> simp [e,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,h]
  have h2 : reduced A D ≠ 0 := by
    apply ev
    ext i j; by_cases h : i=j <;> simp [e,Matrix.map_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,h]
  let V : ℝ[X] := 1-X^2
  have v0 : V ≠ 0 := by intro h; have := congrArg (Polynomial.eval (0:ℝ)) h; norm_num [V] at this
  have fact : V = C (-1)*(X-C (1:ℝ))*(X-C (-1:ℝ)) := by dsimp [V]; simp; ring
  have nz : C (-1:ℝ)*(X-C (1:ℝ)) ≠ 0 := mul_ne_zero (by simp) (X_sub_C_ne_zero _)
  have vu : rootMultiplicity u V = 1 := by
    rw [fact,rootMultiplicity_mul (mul_ne_zero nz (X_sub_C_ne_zero _)),rootMultiplicity_mul nz,
      rootMultiplicity_C,rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C]
    rcases hu with rfl|rfl <;> norm_num
  have pw (i : ℕ) : rootMultiplicity u (V^i) = i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ v0) v0),ih,vu]
  have eq := congrArg (rootMultiplicity u) h
  change rootMultiplicity u (V^n * full B) = rootMultiplicity u (V^m * reduced A D) at eq
  simpa only [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ v0) h1),
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ v0) h2),pw] using eq
