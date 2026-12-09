import OMAReductions.R_oeis_a253809_R1

theorem markoff_small : ∀ z : Fin 26, ∀ x : Fin 26, ∀ y : Fin 26,
    0 < x.val → x.val ≤ y.val → y.val ≤ z.val →
    x.val ^ 2 + y.val ^ 2 + z.val ^ 2 = 3 * x.val * y.val * z.val →
    (x.val = 1 ∧ y.val = 1 ∧ z.val = 1) ∨ (x.val = 1 ∧ y.val = 1 ∧ z.val = 2) ∨
    (x.val = 1 ∧ y.val = 2 ∧ z.val = 5) ∨ (x.val = 1 ∧ y.val = 5 ∧ z.val = 13) ∨
    (x.val = 2 ∧ y.val = 5 ∧ z.val = 29) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a253809_R1.H1 := by
  intro x y x' y' z hz h1 h2
  obtain ⟨hx, hxy, hyz, he⟩ := h1
  obtain ⟨hx', hxy', hyz', he'⟩ := h2
  have a := markoff_small ⟨z, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ hx hxy hyz he
  have b := markoff_small ⟨z, by omega⟩ ⟨x', by omega⟩ ⟨y', by omega⟩ hx' hxy' hyz' he'
  simp only at a b
  omega
