import OMAStatements.S_mo_506221
import Mathlib

namespace OMA.X_mo_506221

open OMA.S_mo_506221 MeasureTheory Metric Set Complex
open scoped ENNReal ComplexConjugate

lemma isOpen_disk : IsOpen disk := isOpen_ball

lemma measurableSet_disk : MeasurableSet disk := isOpen_disk.measurableSet

lemma mem_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by simp [disk, mem_ball, dist_eq_norm]

lemma circle_derivative {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall c r)) :
    (2 : ℂ) * Real.circleAverage (fun z => (↑((g z).re) : ℂ) * (z - c)⁻¹) c r = deriv g c := by
  let F (z : ℂ) := g z * (z - c)⁻¹
  let G (z : ℂ) := conj (g z) * (z - c)⁻¹
  have hs : sphere c |r| ⊆ closedBall c r := by rw [abs_of_pos hr]; exact sphere_subset_closedBall
  have hne : ∀ z ∈ sphere c |r|, z - c ≠ 0 := by
    intro z hz
    have hz' : ‖z - c‖ = r := by simpa [mem_sphere, dist_eq_norm, abs_of_pos hr] using hz
    exact fun h => hr.ne' (by simpa [h] using hz'.symm)
  have hF : ContinuousOn F (sphere c |r|) :=
    (hg.continuousOn.mono hs).mul ((continuous_id.sub continuous_const).continuousOn.inv₀ hne)
  have hG : ContinuousOn G (sphere c |r|) :=
    (Complex.continuous_conj.comp_continuousOn (hg.continuousOn.mono hs)).mul
      ((continuous_id.sub continuous_const).continuousOn.inv₀ hne)
  have hsum : (2 : ℂ) * Real.circleAverage (fun z => (↑((g z).re) : ℂ) * (z - c)⁻¹) c r =
      Real.circleAverage F c r + Real.circleAverage G c r := by
    rw [← Real.circleAverage_fun_add (hF.circleIntegrable') (hG.circleIntegrable')]
    change (2 : ℂ) • Real.circleAverage (fun z => (↑((g z).re) : ℂ) * (z - c)⁻¹) c r = _
    rw [← Real.circleAverage_fun_smul]
    apply Real.circleAverage_congr_sphere
    intro z _
    have hreal : (2 : ℂ) * ↑((g z).re) = g z + conj (g z) := by
      apply Complex.ext <;> simp <;> ring
    simp only [F, G, smul_eq_mul, ← add_mul, ← mul_assoc, hreal]
  have h₁ : Real.circleAverage F c r = deriv g c := by
    rw [Real.circleAverage_eq_circleIntegral hr.ne']
    have he : (fun z : ℂ => (z - c)⁻¹ • F z) = fun z => (1 / (z - c) ^ 2) • g z := by
      funext z
      simp [F, smul_eq_mul, one_div, pow_two, mul_comm, mul_left_comm]
    rw [he, hg.deriv_eq_smul_circleIntegral hr, ← mul_smul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]
  have h₂ : Real.circleAverage G c r = 0 := by
    let H (z : ℂ) := g z * (z - c) / (r : ℂ) ^ 2
    have hH : DifferentiableOn ℂ H (closedBall c r) := by
      unfold H
      fun_prop
    have hEq : Real.circleAverage G c r = Real.circleAverage (conjCLE.toContinuousLinearMap ∘ H) c r := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz' : ‖z - c‖ = r := by simpa [mem_sphere, dist_eq_norm, abs_of_pos hr] using hz
      have hprod : (z - c) * conj (z - c) = (r : ℂ) ^ 2 := by rw [Complex.mul_conj', hz']
      change conj (g z) * (z - c)⁻¹ = conj (g z * (z - c) / (r : ℂ) ^ 2)
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have he : conj (z - c) / (r : ℂ) ^ 2 = (z - c)⁻¹ := by
        rw [div_eq_iff (pow_ne_zero _ hr'), ← hprod, ← mul_assoc, inv_mul_cancel₀ (hne z hz), one_mul]
      rw [map_div₀, map_mul, map_pow, Complex.conj_ofReal, mul_div_assoc, he]
    rw [hEq, ContinuousLinearMap.circleAverage_comp_comm _ ((hH.continuousOn.mono hs).circleIntegrable')]
    have he : Real.circleAverage H c r = H c := by
      have hdiff : DiffContOnCl ℂ H (ball c |r|) := by
        rw [abs_of_pos hr]
        exact (hH.mono closure_ball_subset_closedBall).diffContOnCl
      simpa using hdiff.circleAverage
    simp [he, H]
  rw [hsum, h₁, h₂, add_zero]

lemma circle_re_bound {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall c r)) :
    ‖deriv g c‖ * r ≤ 2 * Real.circleAverage (fun z => |(g z).re|) c r := by
  rw [← circle_derivative hr hg, norm_mul, Complex.norm_ofNat]
  unfold Real.circleAverage
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul]
  have hnorm (θ : ℝ) : ‖(↑((g (circleMap c r θ)).re) : ℂ) * (circleMap c r θ - c)⁻¹‖ =
      r⁻¹ * |(g (circleMap c r θ)).re| := by
    simp [circleMap_sub_center, abs_of_pos hr, mul_comm]
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun θ =>
    (↑((g (circleMap c r θ)).re) : ℂ) * (circleMap c r θ - c)⁻¹) Real.two_pi_pos.le
  simp_rw [hnorm, intervalIntegral.integral_const_mul] at h
  have hm := mul_le_mul_of_nonneg_right h hr.le
  have he (x : ℝ) : r⁻¹ * x * r = x := by
    rw [mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
  rw [he] at hm
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * (2 * Real.pi)⁻¹ by positivity)
  simpa only [mul_assoc] using hh

lemma angular_integral {f : ℂ → ℝ} (c : ℂ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (circleMap c r θ)) =
      (2 * Real.pi) * Real.circleAverage f c r := by
  have hper : (fun θ => f (circleMap c r θ)).Periodic (2 * Real.pi) :=
    fun θ => congrArg f (periodic_circleMap c r θ)
  have he := hper.intervalIntegral_add_eq (-Real.pi) 0
  simp only [zero_add] at he
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at he
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    he, Real.circleAverage, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

lemma polar_ball {f : ℂ → ℝ} {c : ℂ} {r : ℝ} (_hr : 0 < r)
    (hf : ContinuousOn f (closedBall c r)) :
    (∫ z in ball c r, f z) =
      ∫ s in Ioo 0 r, s * ((2 * Real.pi) * Real.circleAverage f c s) := by
  let F (z : ℂ) := (ball c r).indicator f (z + c)
  have hpol (p : ℝ × ℝ) : Complex.polarCoord.symm p + c = circleMap c p.1 p.2 := by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, add_comm]
  have hmem (p : ℝ × ℝ) (hp : 0 < p.1) :
      Complex.polarCoord.symm p + c ∈ ball c r ↔ p.1 < r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_polarCoord_symm, abs_of_pos hp]
  have hset : Complex.polarCoord.target ∩ {p : ℝ × ℝ | p.1 < r} =
      Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    rw [Complex.polarCoord_target]
    simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_ofPred_eq, mem_Ioo]
    tauto
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 < r} := measurableSet_lt measurable_fst measurable_const
  let K (p : ℝ × ℝ) := p.1 * f (circleMap c p.1 p.2)
  have hcont : ContinuousOn K (Icc 0 r ×ˢ Icc (-Real.pi) Real.pi) := by
    have hcircle : Continuous (fun p : ℝ × ℝ => circleMap c p.1 p.2) := by unfold circleMap; fun_prop
    exact continuous_fst.continuousOn.mul (hf.comp hcircle.continuousOn (fun p hp => by
      rw [← hpol, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right,
        Complex.norm_polarCoord_symm, abs_of_nonneg hp.1.1]
      exact hp.1.2))
  have hi : IntegrableOn K (Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hcont.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  calc
    (∫ z in ball c r, f z) = ∫ z, F z := by
      rw [← integral_indicator measurableSet_ball]
      exact (integral_add_right_eq_self _ c).symm
    _ = ∫ p in Complex.polarCoord.target, p.1 • F (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm F).symm
    _ = ∫ p in Complex.polarCoord.target, {p : ℝ × ℝ | p.1 < r}.indicator K p := by
      apply setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
      intro p hp
      have hp' : 0 < p.1 := by rw [Complex.polarCoord_target] at hp; exact hp.1
      by_cases h : p.1 < r
      · change p.1 * (ball c r).indicator f (Complex.polarCoord.symm p + c) = _
        rw [indicator_of_mem ((hmem p hp').mpr h), indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 < r} from h), hpol]
      · change p.1 * (ball c r).indicator f (Complex.polarCoord.symm p + c) = _
        rw [indicator_of_notMem (mt (hmem p hp').mp h),
          indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 < r} from h), mul_zero]
    _ = ∫ p in Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi, K p := by
      rw [integral_indicator hmeas, Measure.restrict_restrict hmeas, inter_comm, hset]
    _ = _ := by
      change Integrable K ((volume.prod volume).restrict (Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi)) at hi
      rw [← Measure.prod_restrict] at hi
      change (∫ p, K p ∂(volume.prod volume).restrict (Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi)) = _
      rw [← Measure.prod_restrict, integral_prod K hi]
      simp_rw [K, integral_const_mul, angular_integral]

lemma local_gradient {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall c r)) :
    ‖deriv g c‖ * r ^ 3 * Real.pi / 3 ≤ ∫ z in ball c r, |(g z).re| := by
  have hc : ContinuousOn (fun z => |(g z).re|) (closedBall c r) :=
    (continuous_re.comp_continuousOn hg.continuousOn).abs
  rw [polar_ball hr hc]
  have hpoly : (∫ s in Ioo 0 r, ‖deriv g c‖ * Real.pi * s ^ 2) =
      ‖deriv g c‖ * r ^ 3 * Real.pi / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hi : IntegrableOn (fun s : ℝ => ‖deriv g c‖ * Real.pi * s ^ 2) (Ioo 0 r) := by
    have h : Continuous (fun s : ℝ => ‖deriv g c‖ * Real.pi * s ^ 2) := by fun_prop
    exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn (fun s : ℝ => s * ((2 * Real.pi) *
      Real.circleAverage (fun z => |(g z).re|) c s)) (Ioo 0 r) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 * |(g (circleMap c p.1 p.2)).re|)
        (Icc 0 r ×ˢ Icc (-Real.pi) Real.pi) := by
      have hcircle : Continuous (fun p : ℝ × ℝ => circleMap c p.1 p.2) := by unfold circleMap; fun_prop
      refine continuous_fst.continuousOn.mul (hc.comp hcircle.continuousOn ?_)
      intro p hp
      exact closedBall_subset_closedBall hp.1.2
        (sphere_subset_closedBall (circleMap_mem_sphere c hp.1.1 p.2))
    have hI := (hcont.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    change Integrable _ ((volume.prod volume).restrict (Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi)) at hI
    rw [← Measure.prod_restrict] at hI
    have hA : (fun s : ℝ => s * ((2 * Real.pi) *
        Real.circleAverage (fun z => |(g z).re|) c s)) =
        (fun s : ℝ => s * ∫ θ in Ioo (-Real.pi) Real.pi, |(g (circleMap c s θ)).re|) := by
      funext s
      rw [angular_integral (f := fun z => |(g z).re|)]
    rw [hA]
    apply hI.integral_prod_left.congr
    exact ae_of_all _ (fun s => integral_const_mul s _)
  rw [← hpoly]
  apply setIntegral_mono_on hi hj measurableSet_Ioo
  intro s hs
  have hs' : closedBall c s ⊆ closedBall c r := closedBall_subset_closedBall hs.2.le
  have h := circle_re_bound hs.1 (hg.mono hs')
  have hm := mul_le_mul_of_nonneg_left h (mul_nonneg hs.1.le Real.pi_pos.le)
  convert hm using 1 <;> ring

noncomputable def depth (z : ℂ) : ℝ := 1 - ‖z‖

lemma depth_pos {z : ℂ} (hz : z ∈ disk) : 0 < depth z := sub_pos.mpr (mem_disk.mp hz)

lemma depth_lipschitz (z w : ℂ) : |depth z - depth w| ≤ dist z w := by
  simpa [depth, dist_eq_norm, abs_sub_comm, sub_sub_sub_cancel_left] using abs_norm_sub_norm_le z w

lemma disk_contains_ball {z : ℂ} {r : ℝ} (hr : r < depth z) : closedBall z r ⊆ disk := by
  intro w hw
  apply mem_disk.mpr
  have hw' : ‖w - z‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hw
  have h := norm_add_le (w - z) z
  rw [sub_add_cancel] at h
  unfold depth at hr
  linarith

noncomputable abbrev area : Measure ℂ := volume.restrict disk

lemma measure_area : area Set.univ = ENNReal.ofReal Real.pi := by
  rw [Measure.restrict_apply_univ, disk, Complex.volume_ball]
  simp [← NNReal.coe_real_pi]

noncomputable def diskValue (f : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  disk.indicator (fun w => ENNReal.ofReal (f w)) z

lemma measurable_diskValue {f : ℂ → ℝ} (hf : ContinuousOn f disk) :
    Measurable (diskValue f) := by
  classical
  have hm := hf.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_disk
  convert hm.ennreal_ofReal using 1
  funext z
  by_cases hz : z ∈ disk <;> simp [diskValue, Set.indicator, Set.piecewise, hz]

lemma diskValue_in {f : ℂ → ℝ} {z : ℂ} (hz : z ∈ disk) :
    diskValue f z = ENNReal.ofReal (f z) := indicator_of_mem hz _

lemma ae_disk : ∀ᵐ z ∂area, z ∈ disk := ae_restrict_mem measurableSet_disk

lemma lintegral_diskValue {f : ℂ → ℝ} (hf : Integrable f area) (hn : ∀ z, 0 ≤ f z) :
    (∫⁻ z, diskValue f z ∂area) = ENNReal.ofReal (∫ z in disk, f z) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hn)]
  apply lintegral_congr_ae
  filter_upwards [ae_disk] with z hz
  exact diskValue_in hz

lemma local_gradient_lintegral {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disk)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < depth z) :
    ENNReal.ofReal (‖deriv g z‖ * r ^ 3 * Real.pi / 3) ≤
      ∫⁻ w in ball z r, diskValue (fun w => |(g w).re|) w ∂area := by
  have hs := disk_contains_ball hr' (z := z)
  have hi : IntegrableOn (fun w => |(g w).re|) (ball z r) :=
    ((continuous_re.comp_continuousOn (hg.continuousOn.mono hs)).abs.integrableOn_compact
      (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr (ball_subset_closedBall.trans hs)]
  have hh := ENNReal.ofReal_le_ofReal (local_gradient hr (hg.mono hs))
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => abs_nonneg _)] at hh
  refine hh.trans_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with w hw
  exact (diskValue_in (f := fun w => |(g w).re|) (hs (ball_subset_closedBall hw))).symm

lemma weighted_gradient {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disk) :
    (∫⁻ z, ENNReal.ofReal (depth z * ‖deriv g z‖) ∂area) ≤
      54 * ∫⁻ w, diskValue (fun w => |(g w).re|) w ∂area := by
  let U := diskValue (fun w => |(g w).re|)
  have hU : Measurable U := measurable_diskValue (continuous_re.comp_continuousOn hg.continuousOn).abs
  let J (z w : ℂ) : ℝ≥0∞ := if dist w z < depth z / 2
    then ENNReal.ofReal (24 / (Real.pi * depth z ^ 2)) * U w else 0
  have hm : Measurable (Function.uncurry J) := by
    have hd : Continuous depth := continuous_const.sub continuous_norm
    apply Measurable.ite
    · exact measurableSet_lt (by fun_prop) (by fun_prop : Measurable (fun p : ℂ × ℂ => depth p.1 / 2))
    · exact (by fun_prop : Measurable (fun p : ℂ × ℂ => ENNReal.ofReal (24 / (Real.pi * depth p.1 ^ 2)) * U p.2))
    · exact measurable_const
  have hleft (z : ℂ) (hz : z ∈ disk) :
      ENNReal.ofReal (depth z * ‖deriv g z‖) ≤ ∫⁻ w, J z w ∂area := by
    have hd := depth_pos hz
    have hl := local_gradient_lintegral hg (by linarith : 0 < depth z / 2)
      (by linarith : depth z / 2 < depth z)
    have he : (fun w => J z w) = (ball z (depth z / 2)).indicator
      (fun w => ENNReal.ofReal (24 / (Real.pi * depth z ^ 2)) * U w) := by
      funext w
      rfl
    rw [he, lintegral_indicator measurableSet_ball, lintegral_const_mul _ hU]
    refine le_trans ?_ (mul_le_mul_right hl _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hp := Real.pi_pos
    field_simp
    ring_nf
    exact le_rfl
  have hright (w : ℂ) (hw : w ∈ disk) : (∫⁻ z, J z w ∂area) ≤ 54 * U w := by
    have hdw := depth_pos hw
    let C : ℝ≥0∞ := ENNReal.ofReal (54 / (Real.pi * depth w ^ 2))
    have hpoint (z : ℂ) (hz : z ∈ disk) :
        J z w ≤ (ball w (depth w)).indicator (fun _ => C * U w) z := by
      have hdz := depth_pos hz
      unfold J
      split_ifs with h
      · have hd := depth_lipschitz z w
        rw [dist_comm z w] at hd
        have hwz : dist w z < depth w := by linarith [(abs_le.mp hd).2]
        rw [indicator_of_mem (show z ∈ ball w (depth w) from by simpa [mem_ball, dist_comm] using hwz)]
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        have hineq : depth w ≤ (3 / 2) * depth z := by linarith [(abs_le.mp hd).1]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hdw.le hineq 2) Real.pi_pos.le]
      · exact zero_le
    calc
      (∫⁻ z, J z w ∂area) ≤ ∫⁻ z, (ball w (depth w)).indicator (fun _ => C * U w) z ∂area := by
        apply lintegral_mono_ae
        filter_upwards [ae_disk] with z hz using hpoint z hz
      _ = C * U w * area (ball w (depth w)) := by
        rw [lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ C * U w * volume (ball w (depth w)) :=
        mul_le_mul_right (Measure.restrict_le_self (s := disk) (μ := volume) (ball w (depth w))) _
      _ = 54 * U w := by
        rw [Complex.volume_ball, mul_right_comm C]
        have he : C * (ENNReal.ofReal (depth w ^ 2) * NNReal.pi) = 54 := by
          rw [show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi by simp [← NNReal.coe_real_pi]]
          unfold C
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          have h : 54 / (Real.pi * depth w ^ 2) * (depth w ^ 2 * Real.pi) = 54 := by
            field_simp [Real.pi_ne_zero, hdw.ne']
          rw [h]
          norm_num
        rw [← ENNReal.ofReal_pow hdw.le, he]
  calc
    _ ≤ ∫⁻ z, ∫⁻ w, J z w ∂area ∂area := by
      apply lintegral_mono_ae
      filter_upwards [ae_disk] with z hz using hleft z hz
    _ = ∫⁻ w, ∫⁻ z, J z w ∂area ∂area := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ w, 54 * U w ∂area := by
      apply lintegral_mono_ae
      filter_upwards [ae_disk] with w hw using hright w hw
    _ = _ := lintegral_const_mul _ hU

lemma smul_disk_integral {F : ℂ → ℝ≥0∞} (hF : Measurable F) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    (∫⁻ z, F (s • z) ∂area) = ENNReal.ofReal (s ^ 2)⁻¹ *
      ∫⁻ w in ball 0 s, F w ∂area := by
  have hmeas : Measurable (fun z : ℂ => s • z) := continuous_const_smul s |>.measurable
  have hpre : (fun z : ℂ => s • z) ⁻¹' ball 0 s = disk := by
    ext z
    simp only [mem_preimage, mem_disk, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    calc
      s * ‖z‖ < s ↔ s * ‖z‖ < s * 1 := by rw [mul_one]
      _ ↔ ‖z‖ < 1 := mul_lt_mul_iff_of_pos_left hs
  have hmap : Measure.map (fun z : ℂ => s • z) area =
      ENNReal.ofReal (s ^ 2)⁻¹ • volume.restrict (ball (0 : ℂ) s) := by
    change Measure.map _ (volume.restrict disk) = _
    rw [← hpre, ← Measure.restrict_map hmeas measurableSet_ball, Measure.map_addHaar_smul volume hs.ne',
      Complex.finrank_real_complex, abs_of_nonneg (by positivity : 0 ≤ (s ^ 2)⁻¹),
      Measure.restrict_smul]
  rw [← lintegral_map hF hmeas, hmap, lintegral_smul_measure, Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr (show ball 0 s ⊆ disk from ball_subset_ball hs'), smul_eq_mul]

lemma radial_integral_bound {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, (∫⁻ t in Ioo ((1 : ℝ) / 2) 1, F (t • z)) ∂area) ≤
      4 * ∫⁻ z, ENNReal.ofReal (depth z) * F z ∂area := by
  let J (t : ℝ) (w : ℂ) := (ball (0 : ℂ) t).indicator F w
  have hm : Measurable (Function.uncurry J) := by
    have he : Function.uncurry J = fun p : ℝ × ℂ => if ‖p.2‖ < p.1 then F p.2 else 0 := by
      funext p
      simp [Function.uncurry, J, Set.indicator, mem_ball]
    rw [he]
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_fst) (hF.comp measurable_snd) measurable_const
  have hscale (t : ℝ) (ht : t ∈ Ioo ((1 : ℝ) / 2) 1) :
      (∫⁻ z, F (t • z) ∂area) ≤ 4 * ∫⁻ w, J t w ∂area := by
    have ht₀ : 0 < t := by linarith [ht.1]
    rw [smul_disk_integral hF ht₀ ht.2.le]
    unfold J
    rw [lintegral_indicator measurableSet_ball]
    apply mul_le_mul_left
    rw [← show ENNReal.ofReal 4 = 4 by norm_num]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith [ht.1, sq_nonneg (t - 1 / 2)]
  have hlength (w : ℂ) : (∫⁻ t in Ioo ((1 : ℝ) / 2) 1, J t w) ≤ ENNReal.ofReal (depth w) * F w := by
    have he : (fun t : ℝ => J t w) = (Ioi ‖w‖).indicator (fun _ => F w) := by
      funext t
      simp [J, Set.indicator, mem_ball]
    rw [he, lintegral_indicator measurableSet_Ioi, lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply measurableSet_Ioi]
    have hsub : Ioi ‖w‖ ∩ Ioo ((1 : ℝ) / 2) 1 ⊆ Ioo ‖w‖ 1 := fun _ ht => ⟨ht.1, ht.2.2⟩
    unfold depth
    rw [mul_comm, ← Real.volume_Ioo]
    exact mul_le_mul_left (measure_mono hsub) _
  calc
    _ = ∫⁻ t in Ioo ((1 : ℝ) / 2) 1, ∫⁻ z, F (t • z) ∂area :=
      lintegral_lintegral_swap (show Measurable (fun p : ℂ × ℝ => F (p.2 • p.1)) from by fun_prop).aemeasurable
    _ ≤ ∫⁻ t in Ioo ((1 : ℝ) / 2) 1, 4 * ∫⁻ w, J t w ∂area := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht using hscale t ht
    _ = 4 * ∫⁻ w, (∫⁻ t in Ioo ((1 : ℝ) / 2) 1, J t w) ∂area := by
      have hM : Measurable (fun t : ℝ => ∫⁻ w, J t w ∂area) := hm.lintegral_prod_right'
      rw [lintegral_const_mul _ hM, lintegral_lintegral_swap hm.aemeasurable]
    _ ≤ _ := mul_le_mul_right (lintegral_mono hlength) _

lemma deriv_continuousOn {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disk) :
    ContinuousOn (deriv g) disk := (hg.analyticOnNhd isOpen_disk).deriv.continuousOn

lemma smul_mem_disk {t : ℝ} {z : ℂ} (hz : z ∈ disk) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t • z ∈ disk := by
  rw [mem_disk, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht₁).trans_lt (mem_disk.mp hz)

lemma radial_difference {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disk) {z : ℂ} (hz : z ∈ disk) :
    ENNReal.ofReal ‖g z - g (((1 : ℝ) / 2) • z)‖ ≤
      ∫⁻ t in Ioo ((1 : ℝ) / 2) 1, diskValue (fun w => ‖deriv g w‖) (t • z) := by
  let a : ℝ := 1 / 2
  have ha : a ≤ 1 := by norm_num [a]
  have htmem (t : ℝ) (ht : t ∈ Icc a 1) : t • z ∈ disk :=
    smul_mem_disk hz (by have h := ht.1; dsimp [a] at h; linarith) ht.2
  have hcont : ContinuousOn (fun t : ℝ => deriv g (t • z)) (Icc a 1) :=
    (deriv_continuousOn hg).comp (continuous_id.smul continuous_const).continuousOn htmem
  have hderiv (t : ℝ) (ht : t ∈ uIcc a 1) :
      HasDerivAt (fun t : ℝ => g (t • z)) (deriv g (t • z) * z) t := by
    rw [uIcc_of_le ha] at ht
    have hd := (hg.differentiableAt (isOpen_disk.mem_nhds (htmem t ht))).hasDerivAt
    have he := (hd.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const z)).comp_ofReal
    simpa only [Complex.real_smul, Function.comp_apply, id_eq, one_mul] using he
  have hcont' : ContinuousOn (fun t : ℝ => deriv g (t • z) * z) (uIcc a 1) := by
    rw [uIcc_of_le ha]
    exact hcont.mul continuousOn_const
  have hi := hcont'.intervalIntegrable (μ := volume)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
  simp only [one_smul] at hf
  have hab : ‖g z - g (a • z)‖ ≤ ∫ t in a..1, ‖deriv g (t • z)‖ := by
    rw [← hf]
    refine (intervalIntegral.norm_integral_le_integral_norm ha).trans ?_
    have hcont'' : ContinuousOn (fun t : ℝ => ‖deriv g (t • z)‖) (uIcc a 1) := by
      rw [uIcc_of_le ha]
      exact hcont.norm
    apply intervalIntegral.integral_mono_on ha hi.norm hcont''.intervalIntegrable
    intro t ht
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_disk.mp hz).le
  apply (ENNReal.ofReal_le_ofReal hab).trans_eq
  have hI : IntegrableOn (fun t : ℝ => ‖deriv g (t • z)‖) (Ioo a 1) :=
    (hcont.norm.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => norm_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := 1))] with t ht
  exact (diskValue_in (f := fun w => ‖deriv g w‖) (htmem t (Ioo_subset_Icc_self ht))).symm

lemma central_bound {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disk) (h₀ : g 0 = 0)
    (hi : Integrable (fun w => |(g w).re|) area) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖g w‖ ≤ (96 / Real.pi) * ∫ z in disk, |(g z).re| := by
  let U : ℝ := ∫ z in disk, |(g z).re|
  have hU : 0 ≤ U := integral_nonneg (fun _ => abs_nonneg _)
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ disk := by
    apply disk_contains_ball
    norm_num [depth]
  have hd (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (1 / 2)) : ‖deriv g z‖ ≤ (192 / Real.pi) * U := by
    have hz' : ‖z‖ ≤ 1 / 2 := by simpa [mem_closedBall] using hz
    have hdep : (1 / 4 : ℝ) < depth z := by unfold depth; linarith
    have h := local_gradient (show (0 : ℝ) < 1 / 4 by norm_num) (hg.mono (disk_contains_ball hdep))
    have hle : (∫ x in ball z (1 / 4), |(g x).re|) ≤ U :=
      setIntegral_mono_set hi (ae_of_all _ fun _ => abs_nonneg _)
        (ae_of_all _ fun _ hx => disk_contains_ball hdep (ball_subset_closedBall hx))
    have hh := h.trans hle
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith
  have hb := (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hg.differentiableAt (isOpen_disk.mem_nhds (hsub hz))) hd
    (show (0 : ℂ) ∈ closedBall 0 (1 / 2) by simp)
    (show w ∈ closedBall 0 (1 / 2) by simpa [mem_closedBall] using hw)
  rw [h₀, sub_zero, sub_zero] at hb
  calc
    _ ≤ ((192 / Real.pi) * U) * ‖w‖ := hb
    _ ≤ ((192 / Real.pi) * U) * (1 / 2) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

lemma real_part_controls_norm {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disk) (h₀ : g 0 = 0)
    (hi : Integrable (fun w => ‖g w‖) area) (hu : Integrable (fun w => |(g w).re|) area) :
    (∫ z in disk, ‖g z‖) ≤ 312 * ∫ z in disk, |(g z).re| := by
  let U : ℝ := ∫ z in disk, |(g z).re|
  have hU : 0 ≤ U := integral_nonneg (fun _ => abs_nonneg _)
  let D := diskValue (fun w => ‖deriv g w‖)
  have hD : Measurable D := measurable_diskValue (deriv_continuousOn hg).norm
  have hbudget : (∫⁻ w, ENNReal.ofReal (depth w) * D w ∂area) ≤ 54 * ENNReal.ofReal U := by
    have hEq : (∫⁻ w, ENNReal.ofReal (depth w) * D w ∂area) =
        ∫⁻ w, ENNReal.ofReal (depth w * ‖deriv g w‖) ∂area := by
      apply lintegral_congr_ae
      filter_upwards [ae_disk] with w hw
      change ENNReal.ofReal (depth w) * diskValue (fun w => ‖deriv g w‖) w = _
      rw [diskValue_in hw, ENNReal.ofReal_mul (depth_pos hw).le]
    rw [hEq]
    exact (weighted_gradient hg).trans_eq (congrArg (fun y : ℝ≥0∞ => 54 * y)
      (lintegral_diskValue hu (fun _ => abs_nonneg _)))
  have hpoint (z : ℂ) (hz : z ∈ disk) :
      ENNReal.ofReal ‖g z‖ ≤ ENNReal.ofReal ((96 / Real.pi) * U) +
        (∫⁻ t in Ioo ((1 : ℝ) / 2) 1, D (t • z)) := by
    have hs : ‖((1 : ℝ) / 2) • z‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_of_le_one_right (by norm_num) (mem_disk.mp hz).le
    have h := norm_add_le (g z - g (((1 : ℝ) / 2) • z)) (g (((1 : ℝ) / 2) • z))
    rw [sub_add_cancel] at h
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), add_comm]
    exact add_le_add (ENNReal.ofReal_le_ofReal (central_bound hg h₀ hu hs)) (radial_difference hg hz)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 312 * U)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal ((96 / Real.pi) * U) +
        (∫⁻ t in Ioo ((1 : ℝ) / 2) 1, D (t • z)) ∂area := by
      apply lintegral_mono_ae
      filter_upwards [ae_disk] with z hz using hpoint z hz
    _ = ENNReal.ofReal (96 * U) + (∫⁻ z, (∫⁻ t in Ioo ((1 : ℝ) / 2) 1, D (t • z)) ∂area) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_area, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp [Real.pi_ne_zero]
    _ ≤ ENNReal.ofReal (96 * U) + 4 * (54 * ENNReal.ofReal U) := by
      exact add_le_add_right ((radial_integral_bound hD).trans (mul_le_mul_right hbudget _)) _
    _ = ENNReal.ofReal (312 * U) := by
      rw [show 4 * (54 * ENNReal.ofReal U) = ENNReal.ofReal (216 * U) by
        rw [← mul_assoc, show (4 : ℝ≥0∞) * 54 = ENNReal.ofReal 216 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

lemma re_mean_zero {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disk) (h₀ : g 0 = 0)
    (hi : Integrable (fun w => (g w).re) area) :
    (∫ z in disk, (g z).re) = 0 := by
  have hball {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) : (∫ z in ball (0 : ℂ) r, (g z).re) = 0 := by
    have hg' : DifferentiableOn ℂ g (closedBall 0 r) := hg.mono (disk_contains_ball (by simpa [depth] using hr₁))
    rw [polar_ball (f := fun z => (g z).re) hr₀ (continuous_re.comp_continuousOn hg'.continuousOn)]
    refine (setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    intro s hs
    have hs₀ : 0 < s := hs.1
    have hgc : DifferentiableOn ℂ g (closedBall 0 s) := hg'.mono (closedBall_subset_closedBall hs.2.le)
    have hdev : DiffContOnCl ℂ g (ball 0 |s|) := by
      rw [abs_of_pos hs₀]
      exact (hgc.mono closure_ball_subset_closedBall).diffContOnCl
    have hcir := Complex.reCLM.circleAverage_comp_comm
      ((hgc.continuousOn.mono (by rw [abs_of_pos hs₀]; exact sphere_subset_closedBall)).circleIntegrable')
    change Real.circleAverage (fun z => (g z).re) 0 s =
      (Real.circleAverage g 0 s).re at hcir
    dsimp only
    rw [hcir, hdev.circleAverage, h₀]
    simp
  let r (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have hr₀ (n : ℕ) : 0 < r n := by
    unfold r
    rw [sub_pos, div_lt_one (by positivity)]
    have h : (0 : ℝ) ≤ n := by positivity
    linarith
  have hr₁ (n : ℕ) : r n < 1 := by unfold r; linarith [show 0 < (1 : ℝ) / ((n : ℝ) + 2) by positivity]
  have hm : Monotone r := by
    intro m n h
    have h' : (m : ℝ) ≤ n := by exact_mod_cast h
    unfold r
    gcongr
  have hcover : (⋃ n : ℕ, ball (0 : ℂ) (r n)) = disk := by
    ext z
    simp only [mem_iUnion, mem_ball, dist_zero_right, mem_disk]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans (hr₁ n)
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖z‖))
      refine ⟨n, ?_⟩
      unfold r
      have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
      have hlarge : (1 : ℝ) / (1 - ‖z‖) < (n : ℝ) + 2 := by linarith
      have h' : (1 : ℝ) / ((n : ℝ) + 2) < 1 - ‖z‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have h'' := (div_lt_iff₀ hpos).mp hlarge
        rwa [mul_comm]
      linarith
  have ht := tendsto_setIntegral_of_monotone (f := fun w => (g w).re) (μ := volume)
    (s := fun n : ℕ => ball (0 : ℂ) (r n)) (fun _ => measurableSet_ball)
    (fun _ _ huv => ball_subset_ball (hm huv)) (hcover.symm ▸ hi)
  rw [hcover] at ht
  have he : (fun n : ℕ => ∫ z in ball (0 : ℂ) (r n), (g z).re) = fun _ => 0 := by
    funext n
    exact hball (hr₀ n) (hr₁ n)
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

lemma algebra_gap (a b c s : ℝ) (ha : 0 ≤ a) (hb : |b| ≤ a) (hc : 0 ≤ c)
    (hcsq : c ^ 2 = a * (a + b)) :
    c ≤ (1 + 3 * s ^ 2) * a + b / 2 - s * |b| := by
  have hb' := abs_le.mp hb
  rcases ha.eq_or_lt with ha | ha
  · have hb0 : b = 0 := by linarith
    rw [← ha, hb0] at hcsq ⊢
    nlinarith
  have hab : 0 ≤ a + b / 2 := by linarith
  have hc' : c ≤ a + b / 2 := (sq_le_sq₀ hc hab).mp (by nlinarith [sq_nonneg b])
  let d := a + b / 2 - c
  have hd : 0 ≤ d := sub_nonneg.mpr hc'
  have he : b ^ 2 = 4 * d * (a + b / 2 + c) := by dsimp [d]; nlinarith
  have hcap : a + b / 2 + c ≤ 3 * a := by linarith
  have hsq : b ^ 2 ≤ 12 * a * d := by nlinarith [mul_le_mul_of_nonneg_left hcap hd]
  have hk : (s * |b| - 3 * s ^ 2 * a) * (12 * a) ≤ b ^ 2 := by
    nlinarith [sq_nonneg (|b| - 6 * s * a), sq_abs b]
  have hgap : s * |b| - 3 * s ^ 2 * a ≤ d :=
    (mul_le_mul_iff_of_pos_right (show 0 < 12 * a by positivity)).mp (hk.trans (by linarith [hsq]))
  dsimp [d] at hgap
  linarith

lemma pointwise_gap (z : ℂ) (s : ℝ) :
    Real.sqrt 2 * (‖z‖ * |z.re|) ≤
      (1 + 3 * s ^ 2) * ‖z‖ ^ 2 + (z ^ 2).re / 2 - s * |(z ^ 2).re| := by
  apply algebra_gap _ _ _ _ (sq_nonneg _)
  · rw [← Complex.norm_pow]
    exact abs_re_le_norm _
  · positivity
  · have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      simpa [Complex.normSq_apply, pow_two] using (Complex.normSq_eq_norm_sq z).symm
    have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, hs, mul_pow, sq_abs, pow_two z, Complex.mul_re]
    nlinarith [congrArg (fun t : ℝ => t * ‖z‖ ^ 2) hsq]

lemma ratio_bound {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h disk) (h₀ : h 0 = 0)
    (hlp : MemLp h 2 area) (hne : ∃ z ∈ disk, h z ≠ 0) :
    ratio h ≤ 1 - 1 / (12 * (312 : ℝ) ^ 2) := by
  let g (z : ℂ) := h z ^ 2
  let a (z : ℂ) : ℝ := ‖h z‖ ^ 2
  let b (z : ℂ) : ℝ := (g z).re
  let p (z : ℂ) : ℝ := ‖h z‖ * |(h z).re|
  let A := ∫ z in disk, a z
  let B := ∫ z in disk, |b z|
  have hg : DifferentiableOn ℂ g disk := hh.pow 2
  have hg₀ : g 0 = 0 := by simp [g, h₀]
  have ha : Integrable a area := (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
  have hb : Integrable b area := by
    apply ha.mono'
    · exact (continuous_re.comp_continuousOn hg.continuousOn).aestronglyMeasurable measurableSet_disk
    · exact ae_of_all _ fun z => by simpa [b, g, a, Real.norm_eq_abs, norm_pow] using abs_re_le_norm (g z)
  have hp : Integrable p area := by
    apply ha.mono'
    · exact (hh.continuousOn.norm.mul (continuous_re.comp_continuousOn hh.continuousOn).abs).aestronglyMeasurable
        measurableSet_disk
    · exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [p]; positivity)]
        exact (mul_le_mul_of_nonneg_left (abs_re_le_norm (h z)) (norm_nonneg _)).trans_eq (by simp [a, pow_two])
  have hmean : (∫ z in disk, b z) = 0 := re_mean_zero hg hg₀ hb
  have hnorm : Integrable (fun z => ‖g z‖) area := by simpa only [g, norm_pow] using ha
  have hcomp : A ≤ 312 * B := by
    simpa only [A, B, a, b, g, norm_pow] using
      real_part_controls_norm hg hg₀ hnorm (by simpa [Real.norm_eq_abs, b] using hb.norm)
  have hA : 0 < A := by
    obtain ⟨w, hw, hw'⟩ := hne
    have hapos : 0 < a w := sq_pos_of_pos (norm_pos_iff.mpr hw')
    have hopen : IsOpen (disk ∩ {z | 0 < a z}) := by
      have hac : ContinuousOn a disk := hh.continuousOn.norm.pow 2
      obtain ⟨v, hv, hEq⟩ := continuousOn_iff'.mp hac (Ioi (0 : ℝ)) isOpen_Ioi
      change IsOpen (disk ∩ a ⁻¹' Ioi 0)
      rw [inter_comm, hEq]
      exact hv.inter isOpen_disk
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen w ⟨hw, hapos⟩
    refine (integral_pos_iff_support_of_nonneg (fun z => sq_nonneg _) ha).mpr ?_
    have hsub : ball w r ⊆ Function.support a := fun z hz => (hball hz).2.ne'
    have hv : 0 < area (ball w r) := by
      rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (hball.trans inter_subset_left),
        Complex.volume_ball]
      exact pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
        (by rw [show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi by simp [← NNReal.coe_real_pi]]; exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'))
    exact hv.trans_le (measure_mono hsub)
  let s : ℝ := 1 / (6 * 312)
  have hbabs : Integrable (fun z => |b z|) area := by simpa only [Real.norm_eq_abs] using hb.norm
  have hpt (z : ℂ) : Real.sqrt 2 * p z ≤ (1 + 3 * s ^ 2) * a z + (1 / 2) * b z - s * |b z| := by
    convert pointwise_gap (h z) s using 1 <;> simp [p, a, b, g, div_eq_mul_inv, mul_comm]
  have hbnd := integral_mono (hp.const_mul (Real.sqrt 2))
    (((ha.const_mul (1 + 3 * s ^ 2)).add (hb.const_mul (1 / 2))).sub (hbabs.const_mul s)) hpt
  rw [integral_sub' ((ha.const_mul (1 + 3 * s ^ 2)).add (hb.const_mul (1 / 2))) (hbabs.const_mul s),
    integral_add' (ha.const_mul (1 + 3 * s ^ 2)) (hb.const_mul (1 / 2))] at hbnd
  simp only [integral_const_mul, hmean, mul_zero, add_zero] at hbnd
  have hfinal : Real.sqrt 2 * (∫ z in disk, p z) ≤ (1 - 1 / (12 * (312 : ℝ) ^ 2)) * A := by
    unfold s at hbnd
    nlinarith
  unfold ratio normalizedAreaIntegral
  change Real.sqrt 2 * ((∫ z in disk, p z) / Real.pi) / (A / Real.pi) ≤ _
  have he : (Real.sqrt 2 * (∫ z in disk, p z)) / Real.pi / (A / Real.pi) =
      (Real.sqrt 2 * (∫ z in disk, p z)) / A := by
    field_simp [Real.pi_ne_zero, hA.ne']
  rw [← mul_div_assoc, he, div_le_iff₀ hA]
  exact hfinal

end OMA.X_mo_506221

open OMA.X_mo_506221 OMA.S_mo_506221 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506221.main) := by
  intro he
  let S : Set ℝ := {r : ℝ | ∃ h : ℂ → ℂ, DifferentiableOn ℂ h disk ∧ h 0 = 0 ∧
    MemLp h 2 (volume.restrict disk) ∧ (∃ z ∈ disk, h z ≠ 0) ∧ r = ratio h}
  change sSup S = 1 at he
  by_cases hne : S.Nonempty
  · have hle : sSup S ≤ 1 - 1 / (12 * (312 : ℝ) ^ 2) := by
      apply csSup_le hne
      rintro _ ⟨h, hh, h₀, hlp, hne, rfl⟩
      exact ratio_bound hh h₀ hlp hne
    rw [he] at hle
    norm_num at hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty] at he
    norm_num at he
