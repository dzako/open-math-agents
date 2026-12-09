import OMAStatements.S_mo_489736
-- Induct on the set of switched vertices with Finset.piecewise, so each step is one rewrite chain via the invariant line.
theorem OMA.solution : type_of% @OMA.S_mo_489736.main := by
  intro V E _ _ _ _ _ _ p j R I b hb line A inv
  have H x (s : Finset V) : A (s.piecewise x b) = A b * ∏ v ∈ s, (I v (x v) / I v (b v)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      obtain ⟨c,hc⟩ := line v _ (inv v (s.piecewise x b))
      rw [Finset.piecewise_insert, hc, Finset.prod_insert hv, mul_left_comm, ← ih, ← Function.update_eq_self v (s.piecewise x b), hc, Finset.piecewise_eq_of_notMem _ _ _ hv]
      field_simp [hb v]
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, A x = C * ∏ v, I v (x v) := ⟨A b / ∏ v, I v (b v), fun x => by simpa [Finset.prod_div_distrib, div_mul_eq_mul_div, mul_div_assoc] using H x .univ⟩
  exact ⟨C, fun D => by simp only [hC]⟩
