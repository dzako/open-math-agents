import OMAStatements.S_mo_289993

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  let x := ε / 2
  have hx : 0 < x := half_pos hε
  let a := 2 / (3*x)
  have h (y : ℝ) : HasDerivAt (fun z : ℝ => z^2 - a*z^3) (2*y - a*(3*y^2)) y := by
    simpa [Pi.sub_def] using ((hasDerivAt_pow 2 y).sub ((hasDerivAt_pow 3 y).const_mul a))
  refine ⟨a,x,hx,half_lt_self hε,by simpa using h 0,?_,?_⟩
  · have hz : 2*x - a*(3*x^2) = 0 := by dsimp [a]; field_simp [hx.ne']; ring
    simpa [hz] using h x
  · simpa [Pi.sub_def, id_def] using (((hasDerivAt_id (0:ℝ)).const_mul 2).sub ((hasDerivAt_pow 2 (0:ℝ)).const_mul (3*a)))
