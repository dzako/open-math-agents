import OMAStatements.S_arxiv_2312_16776
import Mathlib

namespace OMA.P_arxiv_2312_16776

open OMA.S_arxiv_2312_16776

lemma iter_none_of {n : ℕ} (i j : Fin n) (x : Option (Finset (Fin n))) (m : ℕ)
    (h : (step i j)^[m] x = none) : ∀ k, m ≤ k → (step i j)^[k] x = none := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply, h]
  exact Function.iterate_fixed (by rfl) d

lemma greatest_of {n : ℕ} (i j : Fin n) (x : Option (Finset (Fin n))) (m : ℕ)
    (h1 : (step i j)^[m] x ≠ none) (h2 : (step i j)^[m+1] x = none) :
    IsGreatest {k : ℕ | (step i j)^[k] x ≠ none} m := by
  refine ⟨h1, ?_⟩
  intro k hk
  by_contra hlt
  exact hk (iter_none_of i j x (m+1) h2 k (by omega))

theorem solution_main : type_of% @OMA.S_arxiv_2312_16776.main := by
  intro n i j hij S _hS
  have hne : i ≠ j := by
    intro h; rw [h] at hij; omega
  have hne' : j ≠ i := fun h => hne h.symm
  simp only
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · -- both in
    have e1 : step i j (some S) = some (S.erase j) := by simp [step, hi, hj]
    have e2 : step i j (some (S.erase j)) = none := by simp [step]
    have f1 : step j i (some S) = some (S.erase i) := by simp [step, hi, hj]
    have f2 : step j i (some (S.erase i)) = none := by simp [step]
    have hε : lengthUp i j S = 1 := by simp [lengthUp, hi, hj]
    have hφ : lengthUp j i S = 1 := by simp [lengthUp, hi, hj]
    rw [hε, hφ]
    refine ⟨greatest_of i j _ 1 (by simp [e1]) (by simp [e1, e2]),
      greatest_of j i _ 1 (by simp [f1]) (by simp [f1, f2]), by decide,
      by simp [weight, hi, hj], ?_, ?_⟩
    · intro C hC
      rw [e1, f1] at hC
      rcases hC with hC | hC <;> simp only [Option.some.injEq] at hC <;> subst hC
      · exact ⟨i, by simp [hi, hne]⟩
      · exact ⟨j, by simp [hj, hne']⟩
    · intro C
      rw [e1]
      constructor
      · constructor
        · intro h
          simp only [Option.some.injEq] at h
          subst h
          have : i ∈ S.erase j := by simp [hi, hne]
          simp [step, this, Finset.insert_erase hj]
        · intro h
          simp only [step] at h
          by_cases hCi : i ∈ C
          · rw [if_pos hCi] at h
            by_cases hCj : j ∈ C
            · rw [if_pos hCj] at h
              simp only [Option.some.injEq] at h
              subst h; simp_all
            · rw [if_neg hCj] at h
              simp only [Option.some.injEq] at h
              subst h
              simp [Finset.erase_insert hCj]
          · rw [if_neg hCi] at h; simp at h
      · intro h
        simp only [Option.some.injEq] at h
        subst h
        simp only [show ¬ Even 1 by decide, if_false]
        funext x
        by_cases hx : x = j
        · subst hx; simp [weight, hj]
        · simp [weight, hx]
  · -- i in, j out
    have e1 : step i j (some S) = none := by simp [step, hj]
    have f1 : step j i (some S) = some (insert j S) := by simp [step, hi, hj]
    have f2 : step j i (some (insert j S)) = some ((insert j S).erase i) := by
      simp [step, hi]
    have f3 : step j i (some ((insert j S).erase i)) = none := by simp [step]
    have hε : lengthUp i j S = 0 := by simp [lengthUp, hj]
    have hφ : lengthUp j i S = 2 := by simp [lengthUp, hi, hj]
    rw [hε, hφ]
    refine ⟨greatest_of i j _ 0 (by simp) (by simp [e1]),
      greatest_of j i _ 2 (by simp [f1, f2]) (by simp [f1, f2, f3]), by decide,
      by simp [weight, hi, hj], ?_, ?_⟩
    · intro C hC
      rw [e1, f1] at hC
      rcases hC with hC | hC
      · simp at hC
      · simp only [Option.some.injEq] at hC; subst hC; exact ⟨j, by simp⟩
    · intro C
      rw [e1]
      refine ⟨⟨fun h => by simp at h, ?_⟩, fun h => by simp at h⟩
      intro h
      simp only [step] at h
      by_cases hCi : i ∈ C
      · rw [if_pos hCi] at h
        by_cases hCj : j ∈ C
        · rw [if_pos hCj] at h
          simp only [Option.some.injEq] at h
          subst h; simp_all
        · rw [if_neg hCj] at h
          simp only [Option.some.injEq] at h
          subst h; simp_all
      · rw [if_neg hCi] at h; simp at h
  · -- i out, j in
    have e1 : step i j (some S) = some (insert i S) := by simp [step, hi, hj]
    have e2 : step i j (some (insert i S)) = some ((insert i S).erase j) := by
      simp [step, hj]
    have e3 : step i j (some ((insert i S).erase j)) = none := by simp [step]
    have f1 : step j i (some S) = none := by simp [step, hi]
    have hε : lengthUp i j S = 2 := by simp [lengthUp, hi, hj]
    have hφ : lengthUp j i S = 0 := by simp [lengthUp, hi]
    rw [hε, hφ]
    refine ⟨greatest_of i j _ 2 (by simp [e1, e2]) (by simp [e1, e2, e3]),
      greatest_of j i _ 0 (by simp) (by simp [f1]), by decide,
      by simp [weight, hi, hj], ?_, ?_⟩
    · intro C hC
      rw [e1, f1] at hC
      rcases hC with hC | hC
      · simp only [Option.some.injEq] at hC; subst hC; exact ⟨i, by simp⟩
      · simp at hC
    · intro C
      rw [e1]
      constructor
      · constructor
        · intro h
          simp only [Option.some.injEq] at h
          subst h
          have h1 : i ∈ insert i S := by simp
          have h2 : j ∈ insert i S := by simp [hj]
          simp [step, h1, h2, Finset.erase_insert hi]
        · intro h
          simp only [step] at h
          by_cases hCi : i ∈ C
          · rw [if_pos hCi] at h
            by_cases hCj : j ∈ C
            · rw [if_pos hCj] at h
              simp only [Option.some.injEq] at h
              subst h
              simp [Finset.insert_erase hCi]
            · rw [if_neg hCj] at h
              simp only [Option.some.injEq] at h
              subst h; simp_all
          · rw [if_neg hCi] at h; simp at h
      · intro h
        simp only [Option.some.injEq] at h
        subst h
        simp only [show Even 2 by decide, if_true]
        funext x
        by_cases hx : x = i
        · subst hx; simp [weight, hi]
        · simp [weight, hx]
  · -- neither
    have e1 : step i j (some S) = none := by simp [step, hj]
    have f1 : step j i (some S) = none := by simp [step, hi]
    have hε : lengthUp i j S = 0 := by simp [lengthUp, hj]
    have hφ : lengthUp j i S = 0 := by simp [lengthUp, hi]
    rw [hε, hφ]
    refine ⟨greatest_of i j _ 0 (by simp) (by simp [e1]),
      greatest_of j i _ 0 (by simp) (by simp [f1]), by decide,
      by simp [weight, hi, hj], ?_, ?_⟩
    · intro C hC
      rw [e1, f1] at hC
      simp at hC
    · intro C
      rw [e1]
      refine ⟨⟨fun h => by simp at h, ?_⟩, fun h => by simp at h⟩
      intro h
      simp only [step] at h
      by_cases hCi : i ∈ C
      · rw [if_pos hCi] at h
        by_cases hCj : j ∈ C
        · rw [if_pos hCj] at h
          simp only [Option.some.injEq] at h
          subst h; simp_all
        · rw [if_neg hCj] at h
          simp only [Option.some.injEq] at h
          subst h; simp_all
      · rw [if_neg hCi] at h; simp at h

end OMA.P_arxiv_2312_16776

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776.main :=
  OMA.P_arxiv_2312_16776.solution_main
