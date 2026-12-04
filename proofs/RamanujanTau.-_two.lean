import FormalConjectures.Wikipedia.RamanujanTau

/-! Compute the finite product's first coefficient before taking the 24th power. -/

open RamanujanTau PowerSeries WithPiTopology Finset

theorem OMA.solution : type_of% @RamanujanTau.τ_two := by
  obtain ⟨s, hs⟩ := by
    simpa using ((continuous_coeff ℤ 1).tendsto _).comp multipliable.hasProd
  let f (i : ℕ+) : ℤ⟦X⟧ := 1 - X ^ (i : ℕ)
  have (t : Finset ℕ+) : coeff 1 (∏ i ∈ t, f i) = ∑ i ∈ t, coeff 1 (f i) := by
    induction t using Finset.induction_on <;> simp_all [f, coeff_one_mul, coeff_one, map_prod, add_comm, -coeff_X_pow]
  rw [τ, Δ, coeff_succ_X_mul 1, ← hs (insert 1 s) (by simp), prod_pow, coeff_one_pow, this]
  simp [f, coeff_X_pow, map_prod, @eq_comm ℕ 1]
