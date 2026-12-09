import OMAReductions.R_oeis_a355150_R1

-- Step oeis-a355150.R1.H2: hypothesis H2 of reduction oeis-a355150.R1

private lemma fseqStep_cases (l : List ℕ) :
    OMA.S_oeis_a355150.fseqStep l = l ++ [1, 2] ∨
      OMA.S_oeis_a355150.fseqStep l = l ++ [1, 1, 1, 2] := by
  simp only [OMA.S_oeis_a355150.fseqStep]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fseqList_invariant (k : ℕ) :
    ∃ t : List ℕ, OMA.S_oeis_a355150.fseqList k = 0 :: t ∧
      k + 5 ≤ t.length ∧ ∀ x ∈ t, x = 1 ∨ x = 2 := by
  induction k with
  | zero =>
    refine ⟨[1, 1, 1, 1, 2], rfl, by decide, ?_⟩
    intro x hx
    simp at hx
    omega
  | succ k ih =>
    rcases ih with ⟨t, ht, hlen, hmem⟩
    dsimp only [OMA.S_oeis_a355150.fseqList]
    rcases fseqStep_cases (OMA.S_oeis_a355150.fseqList k) with h | h <;> rw [h, ht]
    · refine ⟨t ++ [1, 2], rfl, by simp; omega, ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact hmem x hx
      · omega
    · refine ⟨t ++ [1, 1, 1, 2], rfl, by simp; omega, ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact hmem x hx
      · omega

theorem OMA.solution : OMA.R_oeis_a355150_R1.H2 := by
  intro n hn
  rcases fseqList_invariant n with ⟨t, ht, hlen, hmem⟩
  cases n with
  | zero => omega
  | succ m =>
    have hm : m < t.length := by omega
    have hget : OMA.S_oeis_a355150.fseq (m + 1) = t[m] := by
      dsimp only [OMA.S_oeis_a355150.fseq]
      rw [ht, List.getD_cons_succ]
      exact (List.getElem_eq_getD (h := hm) 0).symm
    rw [hget]
    exact hmem t[m] (List.getElem_mem hm)
