import OMAStatements.S_arxiv_2604_27615
import Mathlib

open Set Metric EMetric in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB h
  set C : Set (ℝ × Y) := flow ⁻¹' B with hC
  have hCc : IsClosed C := hB.isClosed.preimage hflow
  have hdisj : Disjoint (J ×ˢ A) C := by
    rw [Set.disjoint_left]
    rintro ⟨t, y⟩ ⟨ht, hy⟩ hz
    exact Set.disjoint_left.1 (h t ht) ⟨y, hy, rfl⟩ hz
  obtain ⟨δ, hδ, hsep⟩ := hdisj.exists_thickenings (hJ.prod hA) hCc
  refine ⟨δ, hδ, fun A' _ hH t ht => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y', hy', rfl⟩ hzB
  obtain ⟨y, hy, hyy⟩ := exists_edist_lt_of_hausdorffEDist_lt hy' hH
  have h1 : (t, y') ∈ thickening δ (J ×ˢ A) := by
    rw [mem_thickening_iff_exists_edist_lt]
    refine ⟨(t, y), ⟨ht, hy⟩, ?_⟩
    rw [Prod.edist_eq, edist_self]
    simpa using hyy
  have h2 : (t, y') ∈ thickening δ C := self_subset_thickening hδ C hzB
  exact Set.disjoint_left.1 hsep h1 h2
