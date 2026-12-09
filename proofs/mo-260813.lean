import OMAStatements.S_mo_260813

/-!
The statement is false: `245 * r ≤ 1213` forces `r ≤ 4`, i.e. `245 m ≡ r (mod 1213)` with
`r ≤ 4`, whose solutions are `m ∈ {203, 406, 708, 911}`; symmetrically `1188 m ≡ r` with
`r ≤ 4` has solutions `m ∈ {97, 194, 291, 388}`.  The two sets are disjoint, so no `m`
satisfies both.

Credit: @dashu-code
-/

set_option maxRecDepth 400000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  intro h
  obtain ⟨m, h1, h2, h3, h4⟩ := h
  have key : ∀ m : ℕ, 1 ≤ m → m < 1213 →
      ¬ (245 * (245 * m % 1213) ≤ 1213 ∧ 245 * (1188 * m % 1213) ≤ 1213) := by
    decide
  exact key m h1 h2 ⟨h3, h4⟩
