import OMAStatements.S_mo_474658
import Mathlib

namespace OMA.H474658
open OMA.S_mo_474658 Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

lemma bridge_inj : Function.Injective bridgePath := by
  intro a b h
  have h01 : (0 : unitInterval) < 1 := by
    rw [← Subtype.coe_lt_coe]; simp
  have := congrArg (fun p : Paths => p.1 0) h
  change (if (0 : unitInterval) < 1 then a else 0) = (if (0 : unitInterval) < 1 then b else 0) at this
  rwa [if_pos h01, if_pos h01] at this

end OMA.H474658

open OMA.H474658 OMA.S_mo_474658 Set Filter MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_474658.main := by
  intro _ _ _ _ hm
  intro μ₀ K
  refine ⟨fun n => measurable_const, Eventually.of_forall fun s => tendsto_const_nhds, ?_⟩
  rintro ⟨Ω, m, Q, hQ, Y, B, Kstar, hY, hB, hKm, hK, hconv⟩
  let _ : MeasurableSpace (ProbabilityMeasure Paths) := borel _
  have _ : BorelSpace (ProbabilityMeasure Paths) := ⟨rfl⟩
  have hX : ∀ n, ∀ᵐ ω ∂Q, Kstar n (fun i => Y ω i.val) = μ₀ := by
    intro n
    have hms : MeasurableSet {x : ProbabilityMeasure Paths | x ≠ μ₀} :=
      (measurableSet_singleton μ₀).compl
    have h1 := (hK n).measure_eq hms
    rw [Measure.map_apply measurable_const hms] at h1
    have h2 : (fun s : ℕ → unitInterval => K n (fun i => s i.val)) ⁻¹' {x | x ≠ μ₀} = ∅ := by
      ext s; simp [K]
    rw [h2, measure_empty] at h1
    rw [ae_iff]
    simpa using h1
  have hall := ae_all_iff.2 hX
  have hconv' := ae_all_iff.2 fun k : ℕ => hconv (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨ω, hω1, hω2⟩ := (hall.and hconv').exists
  have hzero : ∀ k : ℕ, (μ₀ : Measure Paths) {f | 1 / ((k : ℝ) + 1) < dist f (B ω)} = 0 := by
    intro k
    have h := hω2 k
    simp only [hω1] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  have hne : (μ₀ : Measure Paths) {f | f ≠ B ω} = 0 := by
    have hU : {f | f ≠ B ω} = ⋃ k : ℕ, {f | 1 / ((k : ℝ) + 1) < dist f (B ω)} := by
      ext f
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hf
        exact exists_nat_one_div_lt (dist_pos.2 hf)
      · rintro ⟨k, hk⟩ e
        rw [e, dist_self] at hk
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    exact measure_iUnion_null hzero
  have hμ : (μ₀ : Measure Paths) = (gaussianReal 0 (1 / 4)).map bridgePath := by
    simp only [μ₀, bridgeLaw]
    rfl
  rw [hμ] at hne
  change (Measure.map bridgePath (gaussianReal 0 (1 / 4))) ({B ω}ᶜ) = 0 at hne
  rw [Measure.map_apply hm (measurableSet_singleton (B ω)).compl] at hne
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1 / 4) (by norm_num)
  have key : ∃ z0 : ℝ, univ ⊆ {z0} ∪ bridgePath ⁻¹' {f | f ≠ B ω} := by
    by_cases hb : ∃ z, bridgePath z = B ω
    · obtain ⟨z, hz⟩ := hb
      refine ⟨z, fun x _ => ?_⟩
      by_cases hx : x = z
      · exact Or.inl hx
      · right
        intro e
        exact hx (bridge_inj (e.trans hz.symm))
    · push Not at hb
      exact ⟨0, fun x _ => Or.inr (hb x)⟩
  obtain ⟨z0, hz0⟩ := key
  have := measure_mono (μ := gaussianReal 0 (1 / 4)) hz0
  rw [measure_univ] at this
  have h3 := (this.trans (measure_union_le _ _))
  rw [measure_singleton, zero_add] at h3
  have h4 : bridgePath ⁻¹' {f | f ≠ B ω} = bridgePath ⁻¹' {B ω}ᶜ := rfl
  rw [h4, hne] at h3
  exact absurd h3 (by simp)
