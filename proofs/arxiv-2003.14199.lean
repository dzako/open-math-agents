import OMAStatements.S_arxiv_2003_14199

open OMA.S_arxiv_2003_14199

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14199.main := by
  intro A N box pred distance localCost central consensus feasible x
  refine ⟨rfl, ?_⟩
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨⟨hx, rfl⟩, ?_⟩
    rintro ⟨y, z⟩ ⟨hy, hyz⟩
    dsimp only [consensus, central] at *
    rw [← hyz]
    exact hmin hy
  · rintro ⟨⟨hx, _⟩, hmin⟩
    refine ⟨hx, ?_⟩
    intro y hy
    have hy' : (y, positions y) ∈ feasible := ⟨hy, rfl⟩
    have h := hmin hy'
    dsimp only [central, consensus] at h ⊢
    exact h
