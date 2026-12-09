import OMAStatements.S_mo_514107

open OMA.S_mo_514107

theorem OMA.solution : type_of% @OMA.S_mo_514107.main := by
  intro r q inst _ hq _ hm hsize
  classical
  let := Fintype.ofFinite (generated r q)
  set S := divisorClasses r q
  let T := S.map (Equiv.mulLeft (⟨-1, hm⟩ : generated r q)).toEmbedding
  have : T.card = S.card := Finset.card_map _
  have := Finset.card_union_add_card_inter S T
  have := (Finset.card_le_univ (S ∪ T)).trans_eq Nat.card_eq_fintype_card.symm
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (S ∩ T).card by omega)
  obtain ⟨hxS, hxT⟩ := Finset.mem_inter.mp hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxT
  obtain ⟨a, ha, hax⟩ := (Finset.mem_filter.mp hxS).2
  obtain ⟨b, hb, hby⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨c, hc⟩ := (Nat.mem_divisors.mp hb).1
  refine Finset.card_pos.mpr ⟨a*c, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by positivity⟩, ?_⟩⟩
  · simpa [pow_two] using Nat.mul_dvd_mul (Nat.mem_divisors.mp ha).1 ⟨b, by simpa [mul_comm] using hc⟩
  · rw [Nat.cast_mul, hax]
    change ((-1 : (ZMod r)ˣ) : ZMod r) * y.val * c = _
    simp [← hby, hc]
