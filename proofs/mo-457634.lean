import OMAStatements.S_mo_457634
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  let x : Fin 8 → ℝ := fun i => if i = 0 then (-2 : ℝ) else 0
  have hxE8 : x ∈ OMA.S_mo_457634.E8 := by
    refine ⟨Or.inl ?_, -1, ?_⟩
    · intro i
      by_cases hi : i = 0
      · exact ⟨-2, by simp [x, hi]⟩
      · exact ⟨0, by simp [x, hi]⟩
    · simp [x]
  have hxnorm : ∑ i : Fin 8, x i ^ 2 ≤ 10 := by
    have hsum : ∑ i : Fin 8, x i ^ 2 = 4 := by
      simp [x]
      norm_num
    linarith
  have heven := h x hxE8 hxnorm
  have hfilt : Finset.univ.filter (fun i : Fin 8 => x i < 0) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x]
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  rw [hfilt, Finset.card_singleton] at heven
  exact Nat.not_even_one heven
