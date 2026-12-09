import OMAStatements.S_mo_501459

open MeasureTheory

namespace OMA.Aux_501459

theorem part1 (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))) (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → BoundedContinuousFunction ℝ ℝ) (hf : AEStronglyMeasurable f μ)
    (u : Lp ℝ 2 (volume.restrict D)) :
    ∃ y : Ω → Lp ℝ 2 (volume.restrict D),
      (∀ ω, (y ω : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict D]
        fun x => f ω (u x)) ∧ AEStronglyMeasurable y μ := by
  haveI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hmem : ∀ g : BoundedContinuousFunction ℝ ℝ,
      MemLp (fun x => g (u x)) 2 (volume.restrict D) := fun g =>
    MemLp.of_bound (g.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      ‖g‖ (Filter.Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (u x)))
  let G : BoundedContinuousFunction ℝ ℝ → Lp ℝ 2 (volume.restrict D) :=
    fun g => (hmem g).toLp _
  have hG : Continuous G := by
    have hL : LipschitzWith
        (((volume.restrict D) Set.univ ^ (2:ENNReal).toReal⁻¹).toNNReal) G := by
      refine LipschitzWith.of_dist_le_mul (fun g h => ?_)
      rw [dist_eq_norm, dist_eq_norm]
      show ‖(hmem g).toLp _ - (hmem h).toLp _‖ ≤ _
      rw [← MemLp.toLp_sub, Lp.norm_toLp]
      have hfin : (volume.restrict D) Set.univ ^ (2:ENNReal).toReal⁻¹ ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
      have := eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict D)
        (f := fun x => g (u x) - h (u x)) (C := ‖g - h‖)
        (Filter.Eventually.of_forall (fun x => by
          simpa [Real.norm_eq_abs] using (g - h).norm_coe_le_norm (u x)))
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) this
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
      exact h2
    exact hL.continuous
  refine ⟨fun ω => G (f ω), fun ω => MemLp.coeFn_toLp (hmem (f ω)), ?_⟩
  exact hG.comp_aestronglyMeasurable hf

noncomputable def sinB : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨Real.sin, Real.continuous_sin⟩ 2 (fun x y => by
    have := Real.abs_sin_le_one x
    have := Real.abs_sin_le_one y
    show |Real.sin x - Real.sin y| ≤ 2
    rw [abs_le] at *
    constructor <;> linarith)

theorem sinB_apply (x : ℝ) : sinB x = Real.sin x := rfl

theorem part2 : ¬ (∀ (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))), IsOpen D →
    Bornology.IsBounded D →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → BoundedContinuousFunction ℝ ℝ),
        AEStronglyMeasurable f μ →
        (∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ u v : Lp ℝ 2 (volume.restrict D),
          eLpNorm (fun x => f ω (u x) - f ω (v x)) 2 (volume.restrict D) ≤
            ENNReal.ofReal K * eLpNorm (fun x => u x - v x) 2 (volume.restrict D)) →
        ∀ᵐ ω ∂μ, ∃ (a : Lp ℝ 2 (volume.restrict D))
            (b : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] Lp ℝ 2 (volume.restrict D)),
          ∀ u : Lp ℝ 2 (volume.restrict D),
            (fun x => f ω (u x)) =ᵐ[volume.restrict D] fun x => a x + b u x) := by
  intro H
  set D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1 with hDdef
  have hD : IsOpen D := Metric.isOpen_ball
  have hb : Bornology.IsBounded D := Metric.isBounded_ball
  haveI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  haveI : (MeasureTheory.ae (volume.restrict D)).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) one_pos).ne'
  have key := H 1 D hD hb Unit (Measure.dirac ()) (fun _ => sinB) aestronglyMeasurable_const
    (by
      rw [ae_dirac_eq, Filter.eventually_pure]
      refine ⟨1, fun u v => ?_⟩
      rw [ENNReal.ofReal_one, one_mul]
      apply eLpNorm_mono_ae
      exact Filter.Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs, sinB_apply] using Real.abs_sin_sub_sin_le (u x) (v x)))
  rw [ae_dirac_eq, Filter.eventually_pure] at key
  obtain ⟨a, b, hab⟩ := key
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := fun r => (memLp_const r).toLp (fun _ => r)
  have hk : ∀ r, (k r : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict D] fun _ => r :=
    fun r => MemLp.coeFn_toLp _
  have h0 := hab 0
  have h0' : (fun x => sinB ((0 : Lp ℝ 2 (volume.restrict D)) x))
      =ᵐ[volume.restrict D] fun _ => (0:ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict D)] with x hx
    rw [sinB_apply, hx]; simp
  have hb0 : b 0 = 0 := map_zero b
  have ha : ∀ᵐ x ∂(volume.restrict D), a x = 0 := by
    filter_upwards [h0, h0', Lp.coeFn_zero ℝ 2 (volume.restrict D)] with x h1 h2 h3
    rw [hb0] at h1
    simp only [h3, Pi.zero_apply] at h1 h2 ⊢
    linarith
  have h1 := hab (k (Real.pi / 2))
  have h2 := hab (k Real.pi)
  have hk2 : k Real.pi = (2:ℝ) • k (Real.pi / 2) := by
    apply Lp.ext
    filter_upwards [hk Real.pi, hk (Real.pi / 2), Lp.coeFn_smul (2:ℝ) (k (Real.pi / 2))]
      with x e1 e2 e3
    rw [e3]; simp only [Pi.smul_apply, e1, e2, smul_eq_mul]; ring
  rw [hk2, map_smul] at h2
  have hF : ∀ᵐ x ∂(volume.restrict D), False := by
    filter_upwards [h1, h2, ha, hk (Real.pi / 2),
      Lp.coeFn_smul (2:ℝ) (k (Real.pi / 2)), Lp.coeFn_smul (2:ℝ) (b (k (Real.pi / 2)))]
      with x s1 s2 s3 e2 e3 e4
    have e5 : ((2:ℝ) • k (Real.pi / 2)) x = Real.pi := by
      rw [e3]; simp only [Pi.smul_apply, e2, smul_eq_mul]; ring
    have e6 : ((2:ℝ) • b (k (Real.pi / 2)) : Lp ℝ 2 (volume.restrict D)) x
        = 2 * b (k (Real.pi / 2)) x := by
      rw [e4]; simp
    rw [e2, sinB_apply, Real.sin_pi_div_two, s3, zero_add] at s1
    rw [e5, sinB_apply, Real.sin_pi, e6, s3, zero_add, ← s1] at s2
    norm_num at s2
  obtain ⟨_, hx⟩ := hF.exists
  exact hx

end OMA.Aux_501459

theorem OMA.solution : type_of% @OMA.S_mo_501459.main :=
  ⟨fun n D hD hb Ω _ μ f hf u => OMA.Aux_501459.part1 n D hD hb Ω μ f hf u, OMA.Aux_501459.part2⟩
