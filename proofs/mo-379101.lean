import OMAStatements.S_mo_379101
import Mathlib

namespace OMA.P379101

lemma ftc_bound (t0 : ℝ) (ht0 : 1 ≤ t0) :
    ∫ t in (1 : ℝ)..t0, (1 / t ^ 2 + Real.exp (t - t0)) ≤ 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) t0,
      HasDerivAt (fun t => -t⁻¹ + Real.exp (t - t0)) (1 / x ^ 2 + Real.exp (x - t0)) x := by
    intro x hx
    rw [Set.uIcc_of_le ht0] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1 := (hasDerivAt_inv hx0).neg
    have h2 := ((hasDerivAt_id x).sub_const t0).exp
    exact (h1.add h2).congr_deriv (by simp [one_div])
  have hcont : ContinuousOn (fun x : ℝ => 1 / x ^ 2 + Real.exp (x - t0)) (Set.uIcc 1 t0) := by
    apply ContinuousOn.add
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      rw [Set.uIcc_of_le ht0] at hx
      have : (0 : ℝ) < x := by linarith [hx.1]
      positivity
    · fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [sub_self, Real.exp_zero, inv_one]
  have h1 : 0 < t0⁻¹ := by positivity
  have h2 : 0 < Real.exp (1 - t0) := Real.exp_pos _
  linarith

lemma pointwise (q t t0 : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : 1 ≤ t) (htt : t ≤ t0) :
    (q + Real.exp (-(t0 - t))) * ((q + Real.exp (-t)) / t ^ 2) ≤
      (3 * q + Real.exp (-t0)) * (1 / t ^ 2 + Real.exp (t - t0)) := by
  set E := Real.exp (t - t0) with hE
  have hE' : Real.exp (-(t0 - t)) = E := by rw [hE]; congr 1; ring
  set a := Real.exp (-t) with ha
  have h0 : Real.exp (-t0) = a * E := by rw [ha, hE, ← Real.exp_add]; congr 1; ring
  rw [hE', h0]
  set s := 1 / t ^ 2 with hs
  have hdiv : (q + a) / t ^ 2 = (q + a) * s := by rw [hs]; ring
  rw [hdiv]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    nlinarith
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := by rw [hE]; exact Real.exp_le_one_iff.2 (by linarith)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := by rw [ha]; exact Real.exp_le_one_iff.2 (by linarith)
  have k1 : q * q * s ≤ q * s := by
    have := mul_le_mul_of_nonneg_right hq1 (mul_nonneg hq0 hs0.le)
    nlinarith
  have k2 : q * a * s ≤ q * s := by
    have := mul_le_mul_of_nonneg_left ha1 (mul_nonneg hq0 hs0.le)
    nlinarith
  have k3 : q * E * s ≤ q * E := by
    have := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hq0 hE0.le)
    nlinarith
  have k4 : 0 ≤ q * s := mul_nonneg hq0 hs0.le
  have k5 : 0 ≤ q * E := mul_nonneg hq0 hE0.le
  have k6 : 0 ≤ a * E * E := by positivity
  nlinarith

theorem solution : type_of% @OMA.S_mo_379101.main := by
  intro C hC
  refine ⟨2 * C, by positivity, ?_⟩
  intro α hα0 hα1 Y hY hYnn hyp T hT
  set w : ℝ → ℝ := fun t => (α ^ 2 + Real.exp (-t)) / t ^ 2 with hw
  have wpos : ∀ t, 1 ≤ t → 0 < w t := fun t ht => by
    have : 0 < t := by linarith
    simp only [hw]; positivity
  have hfc : ContinuousOn (fun t => Y t / w t) (Set.Icc 1 T) := by
    apply ContinuousOn.div (hY.mono Set.Icc_subset_Ici_self) _ (fun t ht => (wpos t ht.1).ne')
    simp only [hw]
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have : 0 < t := by linarith [ht.1]
    positivity
  obtain ⟨t0, ht0, hmax⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T)).exists_isMaxOn
    ⟨1, le_refl 1, hT⟩ hfc
  set K := Y t0 / w t0 with hKdef
  have hw0 := wpos t0 ht0.1
  have hYK : ∀ t ∈ Set.Icc 1 T, Y t ≤ K * w t := by
    intro t ht
    have := hmax ht
    simp only [Set.mem_ofPred_eq] at this
    rwa [div_le_iff₀ (wpos t ht.1)] at this
  have hK0 : 0 ≤ K := div_nonneg (hYnn t0 ht0.1) hw0.le
  have hq0 : 0 ≤ α ^ 2 := by positivity
  have hq1 : α ^ 2 ≤ 1 := by nlinarith
  have hint : ∫ t in (1 : ℝ)..t0, (α ^ 2 + Real.exp (-(t0 - t))) * Y t ≤
      K * ((3 * α ^ 2 + Real.exp (-t0)) * 2) := by
    have hle1 : (1 : ℝ) ≤ t0 := ht0.1
    have hYc : ContinuousOn Y (Set.uIcc 1 t0) := by
      rw [Set.uIcc_of_le hle1]
      exact hY.mono (fun t ht => ht.1)
    have hi1 : IntervalIntegrable (fun t => (α ^ 2 + Real.exp (-(t0 - t))) * Y t)
        MeasureTheory.volume 1 t0 := by
      apply ContinuousOn.intervalIntegrable
      exact ContinuousOn.mul (by fun_prop) hYc
    have hi2 : IntervalIntegrable (fun t => K * ((3 * α ^ 2 + Real.exp (-t0)) *
        (1 / t ^ 2 + Real.exp (t - t0)))) MeasureTheory.volume 1 t0 := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.add
      · apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro x hx
        rw [Set.uIcc_of_le hle1] at hx
        have : (0 : ℝ) < x := by linarith [hx.1]
        positivity
      · fun_prop
    calc ∫ t in (1 : ℝ)..t0, (α ^ 2 + Real.exp (-(t0 - t))) * Y t
        ≤ ∫ t in (1 : ℝ)..t0, K * ((3 * α ^ 2 + Real.exp (-t0)) *
            (1 / t ^ 2 + Real.exp (t - t0))) := by
          apply intervalIntegral.integral_mono_on hle1 hi1 hi2
          intro t ht
          have htT : t ∈ Set.Icc 1 T := ⟨ht.1, ht.2.trans ht0.2⟩
          have h1 := mul_le_mul_of_nonneg_left (hYK t htT)
            (by positivity : (0 : ℝ) ≤ α ^ 2 + Real.exp (-(t0 - t)))
          have h2 := pointwise (α ^ 2) t t0 hq0 hq1 ht.1 ht.2
          have h3 := mul_le_mul_of_nonneg_left h2 hK0
          calc (α ^ 2 + Real.exp (-(t0 - t))) * Y t
              ≤ (α ^ 2 + Real.exp (-(t0 - t))) * (K * w t) := h1
            _ = K * ((α ^ 2 + Real.exp (-(t0 - t))) * ((α ^ 2 + Real.exp (-t)) / t ^ 2)) := by
              simp only [hw]; ring
            _ ≤ _ := h3
      _ = K * ((3 * α ^ 2 + Real.exp (-t0)) *
            ∫ t in (1 : ℝ)..t0, (1 / t ^ 2 + Real.exp (t - t0))) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ K * ((3 * α ^ 2 + Real.exp (-t0)) * 2) := by
          gcongr
          exact ftc_bound t0 hle1
  have hh := hyp t0 ht0.1
  have hY1 : 0 ≤ Y 1 := hYnn 1 le_rfl
  have hYt0 : Y t0 = K * w t0 := by rw [hKdef, div_mul_cancel₀ _ hw0.ne']
  have ht0pos : 0 < t0 := by linarith [ht0.1]
  have hsq : 0 < t0 ^ 2 := by positivity
  have hw0def : w t0 = (α ^ 2 + Real.exp (-t0)) / t0 ^ 2 := rfl
  have hexp0 : 0 < Real.exp (-t0) := Real.exp_pos _
  -- 1 / (100 t0^2) * integral ≤ 6/100 * K * w t0
  have hI : 1 / (100 * t0 ^ 2) * (∫ t in (1 : ℝ)..t0, (α ^ 2 + Real.exp (-(t0 - t))) * Y t) ≤
      6 / 100 * K * w t0 := by
    have hpos : 0 ≤ 1 / (100 * t0 ^ 2) := by positivity
    calc 1 / (100 * t0 ^ 2) * (∫ t in (1 : ℝ)..t0, (α ^ 2 + Real.exp (-(t0 - t))) * Y t)
        ≤ 1 / (100 * t0 ^ 2) * (K * ((3 * α ^ 2 + Real.exp (-t0)) * 2)) :=
          mul_le_mul_of_nonneg_left hint hpos
      _ ≤ 1 / (100 * t0 ^ 2) * (K * ((3 * (α ^ 2 + Real.exp (-t0))) * 2)) := by
          gcongr
          linarith
      _ = 6 / 100 * K * w t0 := by
          rw [hw0def]; field_simp; ring
  have hmain : K * w t0 ≤ C * w t0 * Y 1 + 6 / 100 * K * w t0 := by
    rw [← hYt0]
    have : C * ((α ^ 2 + Real.exp (-t0)) / t0 ^ 2) * Y 1 = C * w t0 * Y 1 := rfl
    linarith
  have hKb : K ≤ 2 * C * Y 1 := by
    have h1 : K * w t0 ≤ (C * Y 1 + 6 / 100 * K) * w t0 := by nlinarith
    have h2 := le_of_mul_le_mul_right h1 hw0
    nlinarith
  have hTT : T ∈ Set.Icc 1 T := ⟨hT, le_rfl⟩
  have hfin := hYK T hTT
  have hwT := wpos T hT
  calc Y T ≤ K * w T := hfin
    _ ≤ 2 * C * Y 1 * w T := mul_le_mul_of_nonneg_right hKb hwT.le
    _ = 2 * C * ((α ^ 2 + Real.exp (-T)) / T ^ 2) * Y 1 := by simp only [hw]; ring

end OMA.P379101

theorem OMA.solution : type_of% @OMA.S_mo_379101.main := OMA.P379101.solution
