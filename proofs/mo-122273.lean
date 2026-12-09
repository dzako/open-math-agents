import OMAStatements.S_mo_122273
import Mathlib

-- Problem: Moment of Inertia of a Polygon
-- Upstream: formal-conjectures statements/mo-122273.lean:0 (declaration OMA.S_mo_122273.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)

open MeasureTheory

namespace OMA_mo_122273_Proof

open OMA.S_mo_122273

/-- The linear map `(s, t) ↦ s • P₁ + t • P₂`. -/
noncomputable def L (P₁ P₂ : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![P₁.1, P₂.1; P₁.2, P₂.2])

theorem L_apply (P₁ P₂ z : ℝ × ℝ) : L P₁ P₂ z = z.1 • P₁ + z.2 • P₂ := by
  rw [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLin_finTwoProd_apply]
  ext <;> simp <;> ring

theorem L_det (P₁ P₂ : ℝ × ℝ) : (L P₁ P₂).det = P₁.1 * P₂.2 - P₁.2 * P₂.1 := by
  rw [L, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem L_inj (P₁ P₂ : ℝ × ℝ) (hd : P₁.1 * P₂.2 - P₁.2 * P₂.1 ≠ 0) :
    Function.Injective (L P₁ P₂) := by
  intro z w h
  rw [L_apply, L_apply] at h
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at h
  obtain ⟨h1, h2⟩ := h
  have hu : (z.1 - w.1) * (P₁.1 * P₂.2 - P₁.2 * P₂.1) = 0 := by
    linear_combination P₂.2 * h1 - P₂.1 * h2
  have hv : (z.2 - w.2) * (P₁.1 * P₂.2 - P₁.2 * P₂.1) = 0 := by
    linear_combination P₁.1 * h2 - P₁.2 * h1
  have e1 := (mul_eq_zero.mp hu).resolve_right hd
  have e2 := (mul_eq_zero.mp hv).resolve_right hd
  exact Prod.ext (by linarith) (by linarith)

/-- The standard triangle with vertices `(0,0)`, `(1,0)`, `(0,1)`. -/
def T0 : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

theorem triangle_eq (P₁ P₂ : ℝ × ℝ) : triangle P₁ P₂ = L P₁ P₂ '' T0 := by
  ext x
  simp only [triangle, T0, Set.mem_setOf_eq, Set.mem_image, L_apply, Prod.exists]
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨s, t, ⟨hs, ht, hst⟩, rfl⟩
  · rintro ⟨s, t, ⟨hs, ht, hst⟩, rfl⟩
    exact ⟨s, t, hs, ht, hst, rfl⟩

theorem T0_closed : IsClosed T0 :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem T0_meas : MeasurableSet T0 := T0_closed.measurableSet

theorem mem_T0 (s t : ℝ) : (s, t) ∈ T0 ↔ 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 := Iff.rfl

theorem T0_sub : T0 ⊆ Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1) := by
  intro z hz
  obtain ⟨hs, ht, hst⟩ := hz
  simp only [Set.mem_Icc, Prod.le_def]
  exact ⟨⟨hs, ht⟩, by linarith, by linarith⟩

theorem int_quad (A B C u : ℝ) :
    ∫ t in (0 : ℝ)..u, (A + B * t + C * t ^ 2) = A * u + B * u ^ 2 / 2 + C * u ^ 3 / 3 := by
  have h1 : IntervalIntegrable (fun t : ℝ => A + B * t) volume 0 u :=
    (by fun_prop : Continuous fun t : ℝ => A + B * t).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => C * t ^ 2) volume 0 u :=
    (by fun_prop : Continuous fun t : ℝ => C * t ^ 2).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun _ : ℝ => A) volume 0 u := intervalIntegrable_const
  have h4 : IntervalIntegrable (fun t : ℝ => B * t) volume 0 u :=
    (by fun_prop : Continuous fun t : ℝ => B * t).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_add h3 h4,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  simp only [smul_eq_mul]
  norm_num <;> ring

theorem int_cubic (α β γ δ : ℝ) :
    ∫ s in (0 : ℝ)..1, (α + β * s + γ * s ^ 2 + δ * s ^ 3) = α + β / 2 + γ / 3 + δ / 4 := by
  have h1 : IntervalIntegrable (fun s : ℝ => α + β * s + γ * s ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ => α + β * s + γ * s ^ 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s : ℝ => δ * s ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ => δ * s ^ 3).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, int_quad, intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num <;> ring

theorem int_T0 (a b c : ℝ) :
    ∫ z in T0, (a * z.1 ^ 2 + b * (z.1 * z.2) + c * z.2 ^ 2) = a / 12 + b / 24 + c / 12 := by
  set F : ℝ × ℝ → ℝ := fun z => a * z.1 ^ 2 + b * (z.1 * z.2) + c * z.2 ^ 2 with hF
  have hFc : Continuous F := by fun_prop
  have hint : Integrable (T0.indicator F) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff T0_meas]
    exact (hFc.continuousOn.integrableOn_compact isCompact_Icc).mono_set T0_sub
  have inner : ∀ s : ℝ, ∫ t, T0.indicator F (s, t) =
      (Set.Icc (0 : ℝ) 1).indicator (fun s => ∫ t in (0 : ℝ)..(1 - s), F (s, t)) s := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have hfun : (fun t => T0.indicator F (s, t)) =
          (Set.Icc 0 (1 - s)).indicator (fun t => F (s, t)) := by
        ext t
        by_cases ht : 0 ≤ t ∧ t ≤ 1 - s
        · rw [Set.indicator_of_mem (show t ∈ Set.Icc 0 (1 - s) from ht),
            Set.indicator_of_mem ((mem_T0 s t).2 ⟨hs.1, ht.1, by linarith [ht.2]⟩)]
        · have hn : (s, t) ∉ T0 := fun h => ht ⟨((mem_T0 s t).1 h).2.1,
            by linarith [((mem_T0 s t).1 h).2.2]⟩
          rw [Set.indicator_of_notMem (show t ∉ Set.Icc 0 (1 - s) from ht),
            Set.indicator_of_notMem hn]
      rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by linarith [hs.2])]
    · rw [Set.indicator_of_notMem hs]
      have hfun : (fun t => T0.indicator F (s, t)) = fun _ => 0 := by
        ext t
        have hn : (s, t) ∉ T0 := fun h => hs ⟨((mem_T0 s t).1 h).1,
          by linarith [((mem_T0 s t).1 h).2.1, ((mem_T0 s t).1 h).2.2]⟩
        rw [Set.indicator_of_notMem hn]
      rw [hfun, integral_zero]
  rw [← integral_indicator T0_meas, Measure.volume_eq_prod, integral_prod _ hint]
  simp_rw [inner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∀ s : ℝ, ∫ t in (0 : ℝ)..(1 - s), F (s, t) =
      c / 3 + (b / 2 - c) * s + (a - b + c) * s ^ 2 + (-a + b / 2 - c / 3) * s ^ 3 := by
    intro s
    have hfs : (fun t => F (s, t)) = fun t => (a * s ^ 2) + (b * s) * t + c * t ^ 2 := by
      ext t
      simp only [hF]
      ring
    rw [show (∫ t in (0 : ℝ)..(1 - s), F (s, t)) =
        ∫ t in (0 : ℝ)..(1 - s), ((a * s ^ 2) + (b * s) * t + c * t ^ 2) by rw [hfs],
      int_quad]
    ring
  simp_rw [hcongr]
  rw [int_cubic]
  ring

end OMA_mo_122273_Proof

open OMA_mo_122273_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_122273.main := by
  intro P₁ P₂
  rw [triangle_eq]
  by_cases hd : P₁.1 * P₂.2 - P₁.2 * P₂.1 = 0
  · have hzero : (volume : Measure (ℝ × ℝ)) (L P₁ P₂ '' T0) = 0 := by
      have himg := MeasureTheory.Measure.addHaar_image_linearMap (volume : Measure (ℝ × ℝ))
        ((L P₁ P₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) T0
      have hdet : LinearMap.det ((L P₁ P₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 0 := by
        rw [← L_det] at hd
        exact hd
      rw [hdet] at himg
      simpa using himg
    rw [setIntegral_measure_zero _ hzero, hd]
    simp
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume T0_meas
      (fun x _ => (L P₁ P₂).hasFDerivAt.hasFDerivWithinAt) (L_inj P₁ P₂ hd).injOn]
    simp only [L_det, smul_eq_mul]
    have hcongr : ∀ z : ℝ × ℝ,
        |P₁.1 * P₂.2 - P₁.2 * P₂.1| * ((L P₁ P₂ z).1 ^ 2 + (L P₁ P₂ z).2 ^ 2) =
          |P₁.1 * P₂.2 - P₁.2 * P₂.1| * ((P₁.1 ^ 2 + P₁.2 ^ 2) * z.1 ^ 2 +
            (2 * (P₁.1 * P₂.1 + P₁.2 * P₂.2)) * (z.1 * z.2) +
              (P₂.1 ^ 2 + P₂.2 ^ 2) * z.2 ^ 2) := by
      intro z
      rw [L_apply]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    simp_rw [hcongr]
    rw [integral_const_mul, int_T0]
    ring
