import OMAStatements.S_arxiv_2610_02064
import Mathlib

open InnerProductSpace TopologicalSpace

namespace OMA.X261002064

theorem sep {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) : SecondCountableTopology (StrongDual ℝ H) := by
  have hsep : SeparableSpace H := by
    have h := ((Set.countable_range b).isSeparable.span (R := ℝ)).closure
    have e : closure (Submodule.span ℝ (Set.range b) : Set H) = Set.univ := by
      rw [← Submodule.topologicalClosure_coe, b.dense_span]; rfl
    rw [e] at h
    exact isSeparable_univ_iff.1 h
  haveI : SecondCountableTopology H :=
    UniformSpace.secondCountable_of_separable H
  exact (toDual ℝ H).toHomeomorph.symm.secondCountableTopology

end OMA.X261002064

open InnerProductSpace TopologicalSpace OMA.X261002064 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064.main := by
  intro H _ _ _ _ _ b
  have := sep b
  refine ⟨?_, fun φ => ?_⟩
  · apply Measurable.tsum
    intro i
    exact (continuous_id.smul continuous_const).measurable.comp (measurable_pi_apply i)
  · set v := (toDual ℝ H).symm φ with hv
    have h1 := (b.hasSum_repr v).map (toDual ℝ H) (toDual ℝ H).continuous
    have h2 : (toDual ℝ H) v = φ := by rw [hv]; simp
    rw [h2] at h1
    refine Eq.trans ?_ h1.tsum_eq
    congr 1
    ext1 i
    simp only [Function.comp_apply, map_smulₛₗ, starRingEnd_apply, star_trivial,
      HilbertBasis.repr_apply_apply]
    congr 1
    rw [← h2, toDual_apply_apply, real_inner_comm]
