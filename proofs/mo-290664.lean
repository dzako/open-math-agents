import OMAStatements.S_mo_290664

/-!
# Proof for MO 290664

By independence (`ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map`), the joint
law `P.map (fun ω e => X e ω)` equals the product measure
`Measure.pi (fun e => P.map (X e)) = Measure.pi (fun _ => volume.restrict (Icc 0 1))`.
By `Measure.pi_restrict` and the definition of Lebesgue measure on a finite product
space, this coincides with `volume.restrict C` where `C` is the unit hypercube
`{z | ∀ e, z e ∈ Icc 0 1}`. Evaluating on the measurable polyhedral row-sum sets
`{z | ∀ i, row z i ≤ t}` and `{z | ∀ i, t ≤ row z i}` yields both identities.
-/

open MeasureTheory ProbabilityTheory Set

private lemma measurable_offDiag {n : ℕ} (i j : Fin n) :
    Measurable (fun z : OMA.S_mo_290664.Edges n → ℝ => OMA.S_mo_290664.offDiag z i j) := by
  by_cases hij : i < j
  · simp only [OMA.S_mo_290664.offDiag, hij, ↓reduceDIte]
    exact measurable_pi_apply _
  · by_cases hji : j < i
    · simp only [OMA.S_mo_290664.offDiag, hij, hji, ↓reduceDIte]
      exact measurable_pi_apply _
    · simp only [OMA.S_mo_290664.offDiag, hij, hji, ↓reduceDIte]
      exact measurable_const

theorem OMA.solution : type_of% @OMA.S_mo_290664.main := by
  intro Ω _ P _ n X hX hInd hUniform t
  dsimp only
  let C : Set (OMA.S_mo_290664.Edges n → ℝ) := {z | ∀ e, z e ∈ Icc (0 : ℝ) 1}
  let row (z : OMA.S_mo_290664.Edges n → ℝ) (i : Fin n) :=
    1 + ∑ j, OMA.S_mo_290664.offDiag z i j
  have hrow : ∀ i : Fin n, Measurable (fun z => row z i) := by
    intro i
    exact measurable_const.add (Finset.measurable_sum _ fun j _ => measurable_offDiag i j)
  have hS₁ : MeasurableSet {z | ∀ i, row z i ≤ t} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hrow i) measurable_const
  have hS₂ : MeasurableSet {z | ∀ i, t ≤ row z i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hrow i)
  have hmap_fun : Measurable (fun ω (e : OMA.S_mo_290664.Edges n) => X e ω) :=
    measurable_pi_lambda _ hX
  have hmap : P.map (fun ω e => X e ω) =
      Measure.pi (fun _ : OMA.S_mo_290664.Edges n => volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e => (hX e).aemeasurable)).mp hInd]
    congr 1
    funext e
    exact hUniform e
  have _instProb : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hvol : Measure.pi (fun _ : OMA.S_mo_290664.Edges n =>
      volume.restrict (Icc (0 : ℝ) 1)) = volume.restrict C := by
    refine Measure.pi_eq fun s hs => ?_
    have hpi_meas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    rw [Measure.restrict_apply hpi_meas]
    have hinter : Set.univ.pi s ∩ C = Set.univ.pi (fun e => s e ∩ Icc (0 : ℝ) 1) := by
      ext z
      simp [C, forall_and]
    rw [hinter]
    change (Measure.pi (fun _ : OMA.S_mo_290664.Edges n => (volume : Measure ℝ)))
      (Set.univ.pi (fun e => s e ∩ Icc (0 : ℝ) 1)) =
      ∏ e, (volume.restrict (Icc (0 : ℝ) 1)) (s e)
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun e _ => ?_
    exact (Measure.restrict_apply (hs e)).symm
  have hlaw : P.map (fun ω e => X e ω) = volume.restrict C := hmap.trans hvol
  constructor
  · have h1 := congrArg (fun μ : Measure (OMA.S_mo_290664.Edges n → ℝ) =>
        μ {z | ∀ i, row z i ≤ t}) hlaw
    rw [Measure.map_apply hmap_fun hS₁, Measure.restrict_apply hS₁] at h1
    exact h1
  · have h2 := congrArg (fun μ : Measure (OMA.S_mo_290664.Edges n → ℝ) =>
        μ {z | ∀ i, t ≤ row z i}) hlaw
    rw [Measure.map_apply hmap_fun hS₂, Measure.restrict_apply hS₂] at h2
    exact h2
