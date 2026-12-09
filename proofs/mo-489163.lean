import OMAStatements.S_mo_489163
import Mathlib

/-!
Almost surely a X + b Y ≤ (a + b) max(X, Y) ≤ max(X, Y). Composing with the bounded increasing map
arctan, the two sides have equal integrals, so the nonnegative difference vanishes a.e. and
max(X, Y) = a X + b Y a.e. A pointwise computation then gives X = Y, and X = 0 when a + b < 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnn hid hab
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → max x y = a * x + b * y →
      x = y ∧ (a + b < 1 → x = 0) := by
    intro x y hx hy h
    have hxy : x = y := by
      rcases le_total x y with hxy | hxy
      · rw [max_eq_right hxy] at h
        nlinarith [mul_nonneg hy (sub_nonneg.2 hab)]
      · rw [max_eq_left hxy] at h
        nlinarith [mul_nonneg hx (sub_nonneg.2 hab)]
    refine ⟨hxy, fun hlt => ?_⟩
    subst hxy
    rw [max_self] at h
    nlinarith
  have hle : ∀ᵐ ω ∂μ, a * X ω + b * Y ω ≤ max (X ω) (Y ω) := by
    filter_upwards [hnn] with ω hω
    have h1 := le_max_left (X ω) (Y ω)
    have h2 := le_max_right (X ω) (Y ω)
    nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hb.le,
      mul_nonneg (hω.1.trans h1) (sub_nonneg.2 hab)]
  have hbd : ∀ x : ℝ, ‖Real.arctan x‖ ≤ Real.pi / 2 := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have h2 := hid.comp Real.measurable_arctan
  have hI1 := MeasureTheory.Integrable.of_bound h2.aemeasurable_fst.aestronglyMeasurable
    (Real.pi / 2) (Filter.Eventually.of_forall fun ω => hbd _)
  have hI2 := MeasureTheory.Integrable.of_bound h2.aemeasurable_snd.aestronglyMeasurable
    (Real.pi / 2) (Filter.Eventually.of_forall fun ω => hbd _)
  have hnn' : 0 ≤ᵐ[μ] (Real.arctan ∘ fun ω => max (X ω) (Y ω)) -
      (Real.arctan ∘ fun ω => a * X ω + b * Y ω) := by
    filter_upwards [hle] with ω h
    show (0 : ℝ) ≤ Real.arctan (max (X ω) (Y ω)) - Real.arctan (a * X ω + b * Y ω)
    exact sub_nonneg.2 (Real.arctan_mono h)
  have hg := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn' (hI1.sub hI2)).1
    (by rw [MeasureTheory.integral_sub' hI1 hI2, h2.integral_eq, sub_self])
  have hpt : ∀ᵐ ω ∂μ, X ω = Y ω ∧ (a + b < 1 → X ω = 0) := by
    filter_upwards [hg, hnn] with ω h hω
    have h' : Real.arctan (max (X ω) (Y ω)) = Real.arctan (a * X ω + b * Y ω) :=
      sub_eq_zero.1 h
    exact key _ _ hω.1 hω.2 (Real.arctan_injective h')
  refine ⟨?_, fun hlt => ?_⟩
  · filter_upwards [hpt] with ω h
    exact h.1
  · filter_upwards [hpt] with ω h
    exact h.2 hlt
