import OMAStatements.S_mo_346952
import Mathlib

/-- The empty manifold is not homeomorphic to any double coset space `Γ \ G / H`, since a
group is nonempty and so is each of its double coset spaces. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346952.main) := by
  intro h
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ _
  obtain ⟨L, Γ, H, -, -, ⟨e⟩⟩ := h 0 Empty
  letI := L.group
  letI := L.topologicalSpace
  exact isEmptyElim (e.symm (Quotient.mk _ (1 : L.carrier)))
