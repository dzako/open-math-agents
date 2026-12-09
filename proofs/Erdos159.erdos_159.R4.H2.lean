import OMAReductions.R_Erdos159_erdos_159_R4

-- Step Erdos159.erdos_159.R4.H2: hypothesis H2 of reduction Erdos159.erdos_159.R4
-- Credit: @lennyRug

/-! The Ramsey number is a natural number, so the finitely many values with `n < 4` are bounded
by their sum. -/

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R4.H2 := by
  refine ⟨((∑ i ∈ Finset.range 4, SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
    (SimpleGraph.completeGraph (Fin i)) : ℕ) : ℝ), Nat.cast_nonneg _, ?_⟩
  intro n _ hn
  have h := Finset.single_le_sum (f := fun i : ℕ => SimpleGraph.graphRamsey
    (SimpleGraph.cycleGraph 4) (SimpleGraph.completeGraph (Fin i)))
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
  exact_mod_cast h
