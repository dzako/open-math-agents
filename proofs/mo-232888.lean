import OMAStatements.S_mo_232888

namespace OMA.P_mo_232888

/-- Evaluates the Gateaux derivative of `(u + ε v)(u' + ε v')` at `ε = 0` as `u v' + v u'`. -/
theorem solution_main : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have hfun : (fun ε : ℝ => (u x + ε * v x) * deriv (fun y => u y + ε * v y) x) =
      (fun ε : ℝ => (u x + ε * v x) * (deriv u x + ε * deriv v x)) := by
    funext ε
    have hderiv : deriv (fun y => u y + ε * v y) x = deriv u x + ε * deriv v x :=
      (hu.hasDerivAt.add (hv.hasDerivAt.const_mul ε)).deriv
    rw [hderiv]
  rw [hfun]
  have hf1 : HasDerivAt (fun ε : ℝ => u x + ε * v x) (v x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (u x)
  have hf2 : HasDerivAt (fun ε : ℝ => deriv u x + ε * deriv v x) (deriv v x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv v x)).const_add (deriv u x)
  have hprod := hf1.mul hf2
  rw [show (fun ε : ℝ => (u x + ε * v x) * (deriv u x + ε * deriv v x)) =
      (fun ε : ℝ => u x + ε * v x) * (fun ε : ℝ => deriv u x + ε * deriv v x) from rfl,
    hprod.deriv]
  ring

end OMA.P_mo_232888

theorem OMA.solution : type_of% @OMA.S_mo_232888.main :=
  OMA.P_mo_232888.solution_main
