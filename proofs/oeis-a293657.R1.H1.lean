import OMAReductions.R_oeis_a293657_R1

/-!
`1013` has base-4 digits `[1,1,3,3,3]` (least significant first). All of its digit rotations are prime,
and its digits are not all equal.
-/

theorem OMA.solution : OMA.R_oeis_a293657_R1.H1 := by
  unfold OMA.R_oeis_a293657_R1.H1 OMA.S_oeis_a293657.IsCircularPrime OMA.S_oeis_a293657.HasEqualDigits
  simp only [Set.mem_ofPred_eq]
  have hd : Nat.digits 4 1013 = [1,1,3,3,3] := by norm_num
  rw [hd]
  refine ⟨fun k => ?_, fun h => ?_⟩
  · rw [← List.rotate_mod]
    have hm : k % ([1,1,3,3,3] : List ℕ).length < 5 := Nat.mod_lt _ (by simp)
    generalize k % ([1,1,3,3,3] : List ℕ).length = m at hm ⊢
    interval_cases m <;> norm_num [List.rotate, Nat.ofDigits]
  · exact absurd (h 1 (by simp) 3 (by simp)) (by decide)
