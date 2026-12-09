import OMAStatements.S_mo_419890

open OMA.S_mo_419890

theorem OMA.solution : type_of% @OMA.S_mo_419890.main := by
  constructor
  · intro A B
    refine ⟨classProd A B, fun z => Iff.rfl, ?_⟩
    intro C hC
    funext z
    exact propext (hC z)
  constructor
  · intro A B a b
    constructor
    · rintro ⟨x, hx, y, hy, h⟩
      have hxy : a = x ∧ b = y := by
        first | simpa only [ZFSet.pair_inj] using h | exact?
      obtain ⟨rfl, rfl⟩ := hxy
      exact ⟨hx, hy⟩
    · rintro ⟨ha, hb⟩
      exact ⟨a, ha, b, hb, rfl⟩
  · intro s t z
    unfold classProd
    first | exact ZFSet.mem_prod.symm | exact?
