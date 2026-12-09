import OMAStatements.S_arxiv_2609_20422

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422.main := by
  intro k hk M hM _ hcard
  have hlt : M.card < (Finset.Icc 1 k).card := by
    simp only [Nat.card_Icc]
    omega
  obtain ⟨z, hzI, hzM⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hz1 : 1 ≤ z ∧ z ≤ k := Finset.mem_Icc.mp hzI
  let f : ℕ → ℕ := fun i => if i < z then i else i - 1
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro i hi
    have hiI : 1 ≤ i ∧ i ≤ k := Finset.mem_Icc.mp (hM hi)
    have hiz : i ≠ z := fun h => hzM (h ▸ hi)
    simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc, f]
    split_ifs with hltz
    · exact ⟨⟨i, hi, Or.inr rfl⟩, hiI.1, by omega⟩
    · exact ⟨⟨i, hi, Or.inl rfl⟩, by omega, by omega⟩
  · intro i hi j hj hij
    have hiI : 1 ≤ i ∧ i ≤ k := Finset.mem_Icc.mp (hM hi)
    have hjI : 1 ≤ j ∧ j ≤ k := Finset.mem_Icc.mp (hM hj)
    have hiz : i ≠ z := fun h => hzM (h ▸ hi)
    have hjz : j ≠ z := fun h => hzM (h ▸ hj)
    dsimp only [f] at hij
    split_ifs at hij <;> omega
