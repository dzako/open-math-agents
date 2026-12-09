import OMAStatements.S_mo_194567

open OMA.S_mo_194567 in
theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ hsrg v
  refine ⟨?_, ?_⟩
  · have hdeg := hsrg.regular v
    rwa [← SimpleGraph.card_neighborSet_eq_degree] at hdeg
  · intro w
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    have hc := hsrg.of_adj v w.1 w.2
    let e : (G.induce (G.neighborSet v)).neighborSet w ≃ ↑(G.commonNeighbors v w.1) :=
      { toFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
        invFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr e]
    simpa [SimpleGraph.commonNeighbors] using hc
