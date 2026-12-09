import OMAStatements.S_mo_220857
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220857.main := by
  intro n N K center p r R
  have key : ∀ i j : Fin N, i ≠ j →
      (Disjoint (Metric.closedBall (center i) (r : ℝ)) (Metric.closedBall (center j) (r : ℝ)) ↔
        ¬ (OMA.S_mo_220857.conflictGraph center r).Adj i j) := by
    intro i j hij
    refine (disjoint_closedBall_closedBall_iff (E := EuclideanSpace ℝ (Fin n))
      (x := center i) (y := center j) r.2 r.2).trans ?_
    show _ ↔ ¬ (i ≠ j ∧ dist (center i) (center j) ≤ 2 * (r : ℝ))
    rw [two_mul]
    constructor
    · intro h ⟨_, h2⟩
      exact absurd h2 (not_le.mpr h)
    · intro h
      by_contra h2
      exact h ⟨hij, not_lt.mp h2⟩
  constructor
  · rintro ⟨T, hT, hP, hS⟩
    refine ⟨T, hT.ge, ?_, ?_⟩
    · intro i hi j hj hij
      exact (key i j hij).mp (hP hi hj hij)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_trans (Finset.le_sup (f := fun i => nndist (center i) p) hi) hS
  · rintro ⟨U, hU, hI, hS⟩
    obtain ⟨T, hTU, hT⟩ := Finset.exists_subset_card_eq hU
    refine ⟨T, hT, ?_, ?_⟩
    · intro i hi j hj hij
      exact (key i j hij).mpr (hI (hTU hi) (hTU hj) hij)
    · apply Finset.sup_le
      intro i hi
      have := hS (hTU hi)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
