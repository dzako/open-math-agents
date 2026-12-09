import OMAStatements.S_mo_476147
import Mathlib

open OMA.S_mo_476147 in
theorem OMA.solution : type_of% @OMA.S_mo_476147.main := by
  intro k hk
  rintro ⟨e⟩
  have h3 : PreconnectedSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have h4 : PreconnectedSpace (OrderSpace k) :=
    e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  have h5 : TotallyDisconnectedSpace (OrderSpace k) := inferInstance
  have h6 : Subsingleton (OrderSpace k) := subsingleton_of_preconnected_totallyDisconnected
  let i0 : Fin k := ⟨0, by omega⟩
  let v : EuclideanSpace ℝ (Fin k) := (1 / 2 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)
  have hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    rw [mem_closedBall_zero_iff]
    simp only [v, norm_smul, PiLp.norm_single]
    norm_num
  have h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    simp
  have hne : (⟨v, hv⟩ : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)) ≠ ⟨0, h0⟩ := by
    intro h
    have := congrArg (fun p : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) => (p.1) i0) h
    simp [v] at this
  exact hne (e.symm.injective (Subsingleton.elim _ _))
