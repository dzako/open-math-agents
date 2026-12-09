import OMAStatements.S_mo_458870

-- Term-mode CliffordAlgebra.induction and TensorProduct.induction_on; the scalar case uses hd 0
-- (algebraMap lands in exterior power 0 by simp), the add and mul steps rewrite and close by noncomm_ring.
theorem OMA.solution : type_of% @OMA.S_mo_458870.main := fun Q c e q A N d b L _ hA hpar hc hN hprod hd hb hL hv =>
  have H (a) : A*c a-c a*A = N a := a.induction (fun r => by simpa [hc, hN] using hd 0 ⟨_, by simp⟩) hv
    (fun x y hx hy => by simp only [map_mul, hprod, ← hx, ← hy]; noncomm_ring) fun x y hx hy => by simp only [map_add, ← hx, ← hy]; noncomm_ring
  ⟨hA, fun v => by simp [hpar], H, fun k x => x.induction_on (by simp) (fun w a => by rw [hb, hL, ← hd, ← H]; noncomm_ring)
    fun x y hx hy => by simp only [map_add, ← hx, ← hy]; noncomm_ring⟩
