import OMAReductions.R_oeis_a326410_R1

/-! Count prime neighbors using the given injective enumeration of the eight cells. -/

open OMA.S_oeis_a326410

theorem OMA.solution : OMA.R_oeis_a326410_R1.H3 := by
  intro n hn v hv hpos hbound hadj
  classical
  let indices := Finset.univ.filter fun i : Fin 8 => (v i).Prime
  have labels :
      (Finset.range (4 * n + 10)).filter (fun m => 1 ≤ m ∧ m.Prime ∧ adj m n) =
        indices.image v := by
    ext m
    constructor
    · intro hm
      obtain ⟨_, _, hp, ha⟩ := Finset.mem_filter.mp hm
      obtain ⟨i, rfl⟩ := (hadj m).mp ha
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
    · intro hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbound i), hpos i,
        (Finset.mem_filter.mp hi).2, (hadj _).mpr ⟨i, rfl⟩⟩
  simp only [a, if_neg hn, labels, Finset.card_image_of_injective _ hv, indices]
