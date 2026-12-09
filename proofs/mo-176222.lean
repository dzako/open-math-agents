import OMAStatements.S_mo_176222

open OMA.S_mo_176222

theorem OMA.solution : type_of% @OMA.S_mo_176222.main := by
  have hcount (n : ℕ) : rowCount n = 1 := by
    classical
    unfold rowCount
    letI : Unique { f : Fin n → Fin n // StrictMono f } :=
      ⟨⟨⟨id, fun _ _ h => h⟩⟩, fun f => Subtype.ext f.property.eq_id⟩
    exact Fintype.card_unique
  refine ⟨hcount, fun q hq => ?_⟩
  simpa only [hcount, Nat.cast_one, one_mul, one_div] using tsum_geometric_of_norm_lt_one hq
