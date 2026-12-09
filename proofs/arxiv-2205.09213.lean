import OMAStatements.S_arxiv_2205_09213
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by
  intro h
  have hspec : spectrum ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) = {1} := by
    have := spectrum.scalar_eq (𝕜 := ℝ) (A := Matrix (Fin 1) (Fin 1) ℝ) (1 : ℝ)
    simpa using this
  have h1 : IsGreatest ((fun μ => |μ|) '' spectrum ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 := by
    rw [hspec]; simpa using isGreatest_singleton
  have hempty : {x : ℝ | ∃ i j : Fin 1, i ≠ j ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = x} = ∅ := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, j, hij, _⟩; exact hij (Subsingleton.elim i j)
  have h2 : IsGreatest (insert 0 {x : ℝ | ∃ i j : Fin 1, i ≠ j ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = x}) 0 := by
    rw [hempty]; simpa using isGreatest_singleton
  obtain ⟨_, hpd, _, _⟩ := h 1 1 1 0 Matrix.isSymm_one h1 one_pos h2
  have hz : OMA.S_arxiv_2205_09213.Bplus 1 1 0 - 1 = 0 := by
    simp [OMA.S_arxiv_2205_09213.Bplus]
  rw [hz] at hpd
  have := hpd.det_pos
  simp at this
