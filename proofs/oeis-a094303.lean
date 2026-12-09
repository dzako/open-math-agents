import OMAStatements.S_oeis_a094303
open OMA.S_oeis_a094303 in
theorem OMA.solution : type_of% @OMA.S_oeis_a094303.main := by
  have swap_state (k : ℕ) :
      state (k + 1) = ((companion (k + 2)).2, (companion (k + 2)).1) := by
    induction k <;> simp_all [state, companion, Nat.mul_comm]
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  change (state (k + 1)).1 = (companion (k + 2)).1 + (companion (k + 2)).2 -
    (companion (k + 2)).1
  simp [swap_state]
