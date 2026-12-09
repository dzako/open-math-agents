import OMAStatements.S_mo_277956
import Mathlib

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_277956

private noncomputable def f (t : ℝ) : ℝ := Real.exp (-t) / t

private lemma integrableOn_f {a : ℝ} (ha : 0 < a) : IntegrableOn f (Ioi a) := by
  have hm : AEStronglyMeasurable f (volume.restrict (Ioi a)) := by
    have hcont : ContinuousOn f (Ioi a) := by
      refine ContinuousOn.div (by fun_prop) continuousOn_id fun t ht => ?_
      exact ne_of_gt (lt_trans ha ht)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi a).const_mul a⁻¹) hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans ha ht
  dsimp [f]
  rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le ht0.le)]
  rw [div_eq_mul_inv, mul_comm (a⁻¹)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ ha ht.le) (Real.exp_pos _).le

private lemma hasDerivAt_E1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt E1 (-f x) x := by
  set a : ℝ := x / 2
  have ha : 0 < a := by positivity
  have hax : a < x := by dsimp [a]; linarith
  have hint_a : IntegrableOn f (Ioi a) := integrableOn_f ha
  have hf_meas : StronglyMeasurable f := by
    refine Measurable.stronglyMeasurable ?_
    exact (Real.continuous_exp.measurable.comp measurable_neg).div measurable_id
  have hderiv_int : HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ hf_meas.stronglyMeasurableAtFilter ?_
    · refine ContinuousOn.intervalIntegrable_of_Icc hax.le ?_
      refine ContinuousOn.div (by fun_prop) continuousOn_id fun t ht => ?_
      exact ne_of_gt (lt_of_lt_of_le ha ht.1)
    · refine ContinuousAt.div (by fun_prop) continuousAt_id (ne_of_gt hx)
  have hderiv_sub : HasDerivAt (fun y => (∫ t in Ioi a, f t) - ∫ t in a..y, f t) (-f x) x := by
    have h := (hasDerivAt_const x (∫ t in Ioi a, f t)).sub hderiv_int
    rw [zero_sub] at h
    exact h
  refine hderiv_sub.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hax] with y hy
  have hsub := intervalIntegral.integral_Ioi_sub_Ioi hint_a (le_of_lt hy)
  change E1 y = (∫ t in Ioi a, f t) - ∫ t in a..y, f t
  have hE1 : E1 y = ∫ t in Ioi y, f t := rfl
  rw [hE1]
  linarith

private lemma E1_lt_exp_neg {x : ℝ} (hx : 1 ≤ x) : E1 x < Real.exp (-x) := by
  have hx0 : 0 < x := by linarith
  have hint_f : IntegrableOn f (Ioi x) := integrableOn_f hx0
  have hint_exp : IntegrableOn (fun t => Real.exp (-t)) (Ioi x) := integrableOn_exp_neg_Ioi x
  have hdiff_int : IntegrableOn (fun t => Real.exp (-t) - f t) (Ioi x) := hint_exp.sub hint_f
  have hpos_on : ∀ t ∈ Ioi x, 0 ≤ Real.exp (-t) - f t := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith [ht.out]
    have ht0 : 0 < t := by linarith
    dsimp [f]
    have hle : Real.exp (-t) / t ≤ Real.exp (-t) :=
      div_le_self (Real.exp_pos _).le ht1
    linarith
  have hsub_set : Ioc (x + 1) (x + 2) ⊆ Ioi x := fun t ht => by
    change x < t
    linarith [ht.1]
  have hmono_set : ∫ t in Ioc (x + 1) (x + 2), (Real.exp (-t) - f t) ≤
      ∫ t in Ioi x, (Real.exp (-t) - f t) :=
    setIntegral_mono_set hdiff_int (ae_restrict_of_forall_mem measurableSet_Ioi hpos_on)
      (Eventually.of_forall hsub_set)
  set c : ℝ := (1 / 2 : ℝ) * Real.exp (-(x + 2))
  have hc_pos : 0 < c := by positivity
  have hc_int : IntegrableOn (fun _ : ℝ => c) (Ioc (x + 1) (x + 2)) :=
    continuous_const.integrableOn_Ioc
  have hconst_le : ∫ t in Ioc (x + 1) (x + 2), c ≤
      ∫ t in Ioc (x + 1) (x + 2), (Real.exp (-t) - f t) := by
    refine setIntegral_mono_on hc_int (hdiff_int.mono_set hsub_set) measurableSet_Ioc fun t ht => ?_
    have ht1 : 2 ≤ t := by linarith [ht.1]
    have ht2 : t ≤ x + 2 := ht.2
    have ht0 : 0 < t := by linarith
    have hexp_le : Real.exp (-(x + 2)) ≤ Real.exp (-t) :=
      Real.exp_le_exp.mpr (by linarith)
    have hinv_le : (1 / 2 : ℝ) ≤ 1 - 1 / t := by
      have : 1 / t ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) ht1
      linarith
    have heq : Real.exp (-t) - f t = (1 - 1 / t) * Real.exp (-t) := by
      dsimp [f]
      ring
    rw [heq]
    exact mul_le_mul hinv_le hexp_le (Real.exp_pos _).le (by linarith)
  have hc_eval : ∫ _ in Ioc (x + 1) (x + 2), c = c := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
    ring
  have hD_pos : 0 < ∫ t in Ioi x, (Real.exp (-t) - f t) := by linarith
  have hD_eq : ∫ t in Ioi x, (Real.exp (-t) - f t) = Real.exp (-x) - E1 x := by
    rw [integral_sub hint_exp hint_f, integral_exp_neg_Ioi]
    rfl
  linarith

private lemma hasDerivAt_g {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => E1 t - Real.exp (-t)) (Real.exp (-x) * (1 - 1 / x)) x := by
  have hexp : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (hasDerivAt_neg x).exp
  refine ((hasDerivAt_E1 hx).sub hexp).congr_deriv ?_
  dsimp [f]
  field_simp [ne_of_gt hx]
  ring

private lemma g_strictAntiOn : StrictAntiOn (fun x => E1 x - Real.exp (-x)) (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_g hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_g hx.1).deriv]
    have h1x : 1 - 1 / x < 0 := by
      have : 1 < 1 / x := (one_lt_div hx.1).mpr hx.2
      linarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) h1x

end OMA.S_mo_277956

open OMA.S_mo_277956 in
theorem OMA.solution : type_of% @OMA.S_mo_277956.main := by
  refine ⟨?_, ?_⟩
  · intro x₀ hx₀ heq x hx
    have hx₀_lt : x₀ < 1 := by
      by_contra hge
      push_neg at hge
      exact absurd heq (ne_of_lt (E1_lt_exp_neg hge))
    have hderiv_h : ∀ y : ℝ, 0 < y → HasDerivAt (fun t => t * E1 t) (E1 y - Real.exp (-y)) y := by
      intro y hy
      refine ((hasDerivAt_id y).mul (hasDerivAt_E1 hy)).congr_deriv ?_
      dsimp [f]
      field_simp [ne_of_gt hy]
      ring
    rcases le_or_gt x x₀ with hle | hlt
    · have hmono : MonotoneOn (fun t => t * E1 t) (Ioc 0 x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 x₀) ?_ ?_ ?_
        · intro y hy
          exact (hderiv_h y hy.1).continuousAt.continuousWithinAt
        · intro y hy
          rw [interior_Ioc] at hy
          exact (hderiv_h y hy.1).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Ioc] at hy
          rw [(hderiv_h y hy.1).deriv]
          have hy_lt : E1 x₀ - Real.exp (-x₀) < E1 y - Real.exp (-y) :=
            g_strictAntiOn ⟨hy.1, le_of_lt (lt_trans hy.2 hx₀_lt)⟩ ⟨hx₀, le_of_lt hx₀_lt⟩ hy.2
          linarith
      exact hmono ⟨hx, hle⟩ ⟨hx₀, le_rfl⟩ hle
    · have hanti : AntitoneOn (fun t => t * E1 t) (Ici x₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) ?_ ?_ ?_
        · intro y hy
          exact (hderiv_h y (lt_of_lt_of_le hx₀ hy)).continuousAt.continuousWithinAt
        · intro y hy
          rw [interior_Ici] at hy
          exact (hderiv_h y (lt_trans hx₀ hy)).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Ici] at hy
          have hy0 : 0 < y := lt_trans hx₀ hy
          rw [(hderiv_h y hy0).deriv]
          by_cases hy1 : y ≤ 1
          · have hy_lt : E1 y - Real.exp (-y) < E1 x₀ - Real.exp (-x₀) :=
              g_strictAntiOn ⟨hx₀, le_of_lt hx₀_lt⟩ ⟨hy0, hy1⟩ hy
            linarith
          · push_neg at hy1
            exact le_of_lt (sub_neg.mpr (E1_lt_exp_neg (le_of_lt hy1)))
      exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_of_lt hlt)) (le_of_lt hlt)
  · intro x₀ x₁ hx₀ hx₁ heq₀ heq₁
    have hx₀_lt : x₀ < 1 := by
      by_contra hge
      push_neg at hge
      exact absurd heq₀ (ne_of_lt (E1_lt_exp_neg hge))
    have hx₁_lt : x₁ < 1 := by
      by_contra hge
      push_neg at hge
      exact absurd heq₁ (ne_of_lt (E1_lt_exp_neg hge))
    have hgeq : E1 x₀ - Real.exp (-x₀) = E1 x₁ - Real.exp (-x₁) := by linarith
    rcases lt_trichotomy x₀ x₁ with hlt | heq | hgt
    · exact absurd hgeq (ne_of_gt (g_strictAntiOn ⟨hx₀, le_of_lt hx₀_lt⟩ ⟨hx₁, le_of_lt hx₁_lt⟩ hlt))
    · exact heq
    · exact absurd hgeq (ne_of_lt (g_strictAntiOn ⟨hx₁, le_of_lt hx₁_lt⟩ ⟨hx₀, le_of_lt hx₀_lt⟩ hgt))
