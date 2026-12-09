import OMAStatements.S_mo_152319
import Mathlib

open Real MeasureTheory intervalIntegral

namespace OMA.P_mo_152319

private noncomputable def posPow (q : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ q else 0

private lemma continuous_posPow {q : ℝ} (hq : 0 < q) : Continuous (posPow q) := by
  have hcongr : posPow q = fun t : ℝ => (max 0 t) ^ q := by
    ext t
    simp only [posPow]
    split_ifs with h
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h), Real.zero_rpow hq.ne']
  rw [hcongr]
  exact (continuous_const.max continuous_id).rpow_const (fun _ => Or.inr hq.le)

private lemma hasDerivAt_posPow {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (posPow q) (q * posPow (q - 1) t) t := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : posPow q =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      simp [posPow, not_le.mpr hs]
    have h0 : q * posPow (q - 1) t = 0 := by simp [posPow, not_le.mpr ht]
    rw [h0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hval : posPow q 0 = 0 := by simp [posPow, Real.zero_rpow hq0.ne']
    have hder : q * posPow (q - 1) 0 = 0 := by simp [posPow, Real.zero_rpow hq1.ne']
    rw [hder, hasDerivAt_iff_tendsto_slope_zero]
    have htend : Filter.Tendsto (fun s : ℝ => posPow (q - 1) s) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc := (continuous_posPow hq1).continuousAt (x := (0 : ℝ))
      simp only [ContinuousAt, posPow, le_refl, ↓reduceIte, Real.zero_rpow hq1.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    simp only [zero_add, hval, sub_zero, smul_eq_mul]
    by_cases h : 0 ≤ s
    · have hsp : 0 < s := lt_of_le_of_ne h hs.symm
      simp only [posPow, if_pos h]
      rw [Real.rpow_sub hsp, Real.rpow_one, div_eq_inv_mul, mul_comm]
    · simp [posPow, h]
  · have hev : posPow q =ᶠ[nhds t] fun s => s ^ q := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      simp [posPow, hs.le]
    have hder : q * posPow (q - 1) t = q * t ^ (q - 1) := by simp [posPow, ht.le]
    rw [hder]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq hev

private lemma contDiff_posPow {q : ℝ} (hq : 1 < q) : ContDiff ℝ 1 (posPow q) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_posPow hq t).differentiableAt, ?_⟩
  have hder : deriv (posPow q) = fun t => q * posPow (q - 1) t :=
    funext fun t => (hasDerivAt_posPow hq t).deriv
  rw [hder]
  exact continuous_const.mul (continuous_posPow (sub_pos.mpr hq))

private lemma integral_posPow_sub_right {p : ℝ} (hp : 0 < p) {y x : ℝ} (hyx : y ≤ x) :
    (∫ s in y..x, posPow p (s - y)) = (x - y) ^ (p + 1) / (p + 1) := by
  have hp1 : 1 < p + 1 := by linarith
  have hp1_ne : p + 1 ≠ 0 := by linarith
  let F : ℝ → ℝ := fun s => posPow (p + 1) (s - y) / (p + 1)
  have hF : ∀ s ∈ Set.uIcc y x, HasDerivAt F (posPow p (s - y)) s := by
    intro s _
    have h1 : HasDerivAt (fun s => s - y) 1 s := (hasDerivAt_id s).sub_const y
    have h2 := (hasDerivAt_posPow hp1 (s - y)).comp s h1
    have h3 := h2.div_const (p + 1)
    have h4 : (p + 1) * posPow (p + 1 - 1) (s - y) * 1 / (p + 1) = posPow p (s - y) := by
      rw [add_sub_cancel_right, mul_one, mul_div_cancel_left₀ _ hp1_ne]
    exact h4 ▸ h3
  have hcont : Continuous (fun s => posPow p (s - y)) :=
    (continuous_posPow hp).comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable y x)]
  simp only [F, posPow, sub_self, le_refl, ↓reduceIte, Real.zero_rpow hp1_ne, zero_div, sub_zero]
  rw [if_pos (sub_nonneg.mpr hyx)]

private lemma integral_posPow_sub_left {p : ℝ} (hp : 0 < p) {y x : ℝ} (hyx : y ≤ x) :
    (∫ s in y..x, posPow p (x - s)) = (x - y) ^ (p + 1) / (p + 1) := by
  have hp1 : 1 < p + 1 := by linarith
  have hp1_ne : p + 1 ≠ 0 := by linarith
  let F : ℝ → ℝ := fun s => -(posPow (p + 1) (x - s) / (p + 1))
  have hF : ∀ s ∈ Set.uIcc y x, HasDerivAt F (posPow p (x - s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s => x - s) (-1) s := (hasDerivAt_id s).const_sub x
    have h2 := (hasDerivAt_posPow hp1 (x - s)).comp s h1
    have h3 := (h2.div_const (p + 1)).neg
    have h4 : -((p + 1) * posPow (p + 1 - 1) (x - s) * (-1) / (p + 1)) = posPow p (x - s) := by
      rw [add_sub_cancel_right]
      field_simp
    exact h4 ▸ h3
  have hcont : Continuous (fun s => posPow p (x - s)) :=
    (continuous_posPow hp).comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable y x)]
  simp only [F, posPow, sub_self, le_refl, ↓reduceIte, Real.zero_rpow hp1_ne, zero_div, neg_zero,
    zero_sub, neg_neg]
  rw [if_pos (sub_nonneg.mpr hyx)]

end OMA.P_mo_152319

theorem OMA.solution : type_of% @OMA.S_mo_152319.main := by
  intro a b ha hb
  let k : ℝ := a + b - 1
  have hk : 1 < k := by dsimp [k]; linarith
  have hk0 : 0 < k := lt_trans zero_lt_one hk
  have hk1 : 0 < k + 1 := by linarith
  have hab0 : a + b ≠ 0 := by linarith
  have hab1 : a + b + 1 ≠ 0 := by linarith
  let f : ℝ → ℝ → ℝ := fun x y => (b * x + a * y) * OMA.P_mo_152319.posPow k (x - y)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ => (b * p.1 + a * p.2) * OMA.P_mo_152319.posPow k (p.1 - p.2)) := by
      refine ContDiff.mul ?_ ((OMA.P_mo_152319.contDiff_posPow hk).comp (contDiff_fst.sub contDiff_snd))
      exact (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
    exact hcd.contDiffOn
  · intro x _ _
    simp [f, OMA.P_mo_152319.posPow, Real.zero_rpow hk0.ne']
  · intro x y hy hyx hx
    rcases eq_or_lt_of_le hyx with rfl | hyx_lt
    · simp [f, OMA.P_mo_152319.posPow, Real.zero_rpow hk0.ne']
    · have hxy_pos : 0 < x - y := sub_pos.mpr hyx_lt
      have hInt1 : (∫ s in y..x, f s y) =
          b * ((x - y) ^ (k + 2) / (k + 2)) + (a + b) * y * ((x - y) ^ (k + 1) / (k + 1)) := by
        have hcongr : Set.EqOn (fun s => f s y)
            (fun s => b * OMA.P_mo_152319.posPow (k + 1) (s - y) +
              (a + b) * y * OMA.P_mo_152319.posPow k (s - y)) (Set.uIcc y x) := by
          intro s hs
          rw [Set.uIcc_of_le hyx] at hs
          have hsy : 0 ≤ s - y := sub_nonneg.mpr hs.1
          simp only [f, OMA.P_mo_152319.posPow, hsy, ↓reduceIte]
          rw [Real.rpow_add' hsy hk1.ne', Real.rpow_one]
          ring
        rw [intervalIntegral.integral_congr hcongr]
        have hc1 : IntervalIntegrable (fun s => b * OMA.P_mo_152319.posPow (k + 1) (s - y)) volume y x :=
          (continuous_const.mul ((OMA.P_mo_152319.continuous_posPow hk1).comp (continuous_id.sub continuous_const))).intervalIntegrable y x
        have hc2 : IntervalIntegrable (fun s => (a + b) * y * OMA.P_mo_152319.posPow k (s - y)) volume y x :=
          (continuous_const.mul ((OMA.P_mo_152319.continuous_posPow hk0).comp (continuous_id.sub continuous_const))).intervalIntegrable y x
        rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          OMA.P_mo_152319.integral_posPow_sub_right hk1 hyx,
          OMA.P_mo_152319.integral_posPow_sub_right hk0 hyx]
        have hk11 : k + 1 + 1 = k + 2 := by ring
        rw [hk11]
      have hInt2 : (∫ s in y..x, f x s) =
          (a + b) * x * ((x - y) ^ (k + 1) / (k + 1)) - a * ((x - y) ^ (k + 2) / (k + 2)) := by
        have hcongr : Set.EqOn (fun s => f x s)
            (fun s => (a + b) * x * OMA.P_mo_152319.posPow k (x - s) -
              a * OMA.P_mo_152319.posPow (k + 1) (x - s)) (Set.uIcc y x) := by
          intro s hs
          rw [Set.uIcc_of_le hyx] at hs
          have hxs : 0 ≤ x - s := sub_nonneg.mpr hs.2
          simp only [f, OMA.P_mo_152319.posPow, hxs, ↓reduceIte]
          rw [Real.rpow_add' hxs hk1.ne', Real.rpow_one]
          ring
        rw [intervalIntegral.integral_congr hcongr]
        have hc1 : IntervalIntegrable (fun s => (a + b) * x * OMA.P_mo_152319.posPow k (x - s)) volume y x :=
          (continuous_const.mul ((OMA.P_mo_152319.continuous_posPow hk0).comp (continuous_const.sub continuous_id))).intervalIntegrable y x
        have hc2 : IntervalIntegrable (fun s => a * OMA.P_mo_152319.posPow (k + 1) (x - s)) volume y x :=
          (continuous_const.mul ((OMA.P_mo_152319.continuous_posPow hk1).comp (continuous_const.sub continuous_id))).intervalIntegrable y x
        rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          OMA.P_mo_152319.integral_posPow_sub_left hk0 hyx,
          OMA.P_mo_152319.integral_posPow_sub_left hk1 hyx]
        have hk11 : k + 1 + 1 = k + 2 := by ring
        rw [hk11]
      rw [hInt1, hInt2]
      have hr1 : (x - y) ^ (k + 1) = (x - y) ^ k * (x - y) := by
        rw [Real.rpow_add hxy_pos, Real.rpow_one]
      have hr2 : (x - y) ^ (k + 2) = (x - y) ^ k * (x - y) ^ 2 := by
        have : k + 2 = k + (2 : ℝ) := by ring
        rw [this, Real.rpow_add hxy_pos, Real.rpow_two]
      have hk1eq : k + 1 = a + b := by dsimp [k]; ring
      have hk2eq : k + 2 = a + b + 1 := by dsimp [k]; ring
      simp only [f, OMA.P_mo_152319.posPow, hxy_pos.le, ↓reduceIte]
      rw [hr1, hr2, hk1eq, hk2eq]
      have hxy0 : x - y ≠ 0 := hxy_pos.ne'
      field_simp
      ring
  · rintro ⟨C, hC⟩
    have h1 := hC 1 0 (by norm_num) (by norm_num) (by norm_num)
    have h2 := hC 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [f, OMA.P_mo_152319.posPow] at h1 h2
    have h10 : (0 : ℝ) ≤ 1 - 0 := by norm_num
    have h12 : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
    rw [if_pos h10, sub_zero, Real.one_rpow, mul_one, mul_zero, add_zero, mul_one] at h1
    rw [if_pos h12] at h2
    have hpos : (0 : ℝ) < (1 - 1 / 2 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
    have hC1 : b = C := by simpa using h1
    have hC2 : b * 1 + a * (1 / 2) = C := mul_right_cancel₀ hpos.ne' h2
    linarith
