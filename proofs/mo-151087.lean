import OMAStatements.S_mo_151087
import Mathlib

open MeasureTheory Set

namespace OMA.P_mo_151087

noncomputable def ε : ℝ := 336 / 625

theorem ε_eq : ε = 336 / 625 := rfl

theorem mem_iff (r c : ℝ) (hr : 0 < r) (hc : |c| ≤ 1) :
    r ^ 3 - r ≤ ε * (r * c) ↔ r ≤ Real.sqrt (1 + ε * c) := by
  have h1 : 0 ≤ 1 + ε * c := by
    rw [ε_eq]; have := abs_le.mp hc; nlinarith
  rw [Real.le_sqrt hr.le h1]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    nlinarith
  · intro h
    nlinarith

theorem integral_phase (α β : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, (1 + ε * (α * Real.cos θ + β * Real.sin θ)) / 2 = Real.pi := by
  have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun θ => (θ + ε * (α * Real.sin θ - β * Real.cos θ)) / 2)
        ((1 + ε * (α * Real.cos θ + β * Real.sin θ)) / 2) θ := by
    intro θ _
    have h1 := ((((Real.hasDerivAt_sin θ).const_mul α).sub
      ((Real.hasDerivAt_cos θ).const_mul β)).const_mul ε)
    have h2 := ((hasDerivAt_id θ).add h1).div_const 2
    exact h2.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi, Real.cos_pi]
  ring

theorem vol (α β : ℝ) (hc : ∀ θ, |α * Real.cos θ + β * Real.sin θ| ≤ 1) :
    volume {z : ℂ | ‖z‖ ^ 3 - ‖z‖ ≤ ε * (α * z.re + β * z.im)} =
      ENNReal.ofReal Real.pi := by
  set R := {z : ℂ | ‖z‖ ^ 3 - ‖z‖ ≤ ε * (α * z.re + β * z.im)} with hRdef
  have hRm : MeasurableSet R := measurableSet_le (by fun_prop) (by fun_prop)
  set ρ : ℝ → ℝ := fun θ => Real.sqrt (1 + ε * (α * Real.cos θ + β * Real.sin θ)) with hρ
  have hρc : Continuous ρ := by rw [hρ]; fun_prop
  set G : ℝ × ℝ → ENNReal :=
    {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ ρ q.2}.indicator (fun q => ENNReal.ofReal q.1) with hG
  have hGm : Measurable G := by
    rw [hG]
    refine Measurable.indicator (by fun_prop) ?_
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (hρc.measurable.comp measurable_snd))
  have key : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • R.indicator 1 (Complex.polarCoord.symm p) = G p := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    simp only [mem_Ioi] at hr
    have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hre : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    have him : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    have hmem : Complex.polarCoord.symm (r, θ) ∈ R ↔ r ≤ ρ θ := by
      show ‖_‖ ^ 3 - ‖_‖ ≤ ε * (α * _ + β * _) ↔ _
      rw [hn, hre, him,
        show α * (r * Real.cos θ) + β * (r * Real.sin θ) =
          r * (α * Real.cos θ + β * Real.sin θ) by ring]
      exact mem_iff r _ hr (hc θ)
    by_cases h : r ≤ ρ θ
    · rw [indicator_of_mem (hmem.mpr h), hG, indicator_of_mem (show (r, θ) ∈
        {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ ρ q.2} from ⟨hr, h⟩)]
      simp
    · rw [indicator_of_notMem (fun h' => h (hmem.mp h')), hG, indicator_of_notMem (show (r, θ) ∉
        {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ ρ q.2} from fun h' => h h'.2)]
      simp
  rw [← lintegral_indicator_one hRm, ← Complex.lintegral_comp_polarCoord_symm,
    setLIntegral_congr_fun polarCoord.open_target.measurableSet key,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hGm.aemeasurable]
  have inner : ∀ θ, ∫⁻ r in Ioi (0 : ℝ), G (r, θ) =
      ENNReal.ofReal ((1 + ε * (α * Real.cos θ + β * Real.sin θ)) / 2) := by
    intro θ
    have h1 : 0 ≤ 1 + ε * (α * Real.cos θ + β * Real.sin θ) := by
      rw [ε_eq]; have := abs_le.mp (hc θ); nlinarith
    have hρ0 : 0 ≤ ρ θ := Real.sqrt_nonneg _
    have hfun : (fun r => G (r, θ)) = (Ioc 0 (ρ θ)).indicator (fun r => ENNReal.ofReal r) := by
      funext r
      rw [hG]
      by_cases h : r ∈ Ioc 0 (ρ θ)
      · rw [indicator_of_mem h, indicator_of_mem (show (r, θ) ∈
          {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ ρ q.2} from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show (r, θ) ∉
          {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ ρ q.2} from h)]
    rw [show (∫⁻ r in Ioi (0 : ℝ), G (r, θ)) = ∫⁻ r in Ioi (0 : ℝ), (fun r => G (r, θ)) r from rfl,
      hfun, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Ioc_subset_Ioi_self,
      ← ofReal_integral_eq_lintegral_ofReal
        (by exact (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact hr.1.le),
      ← intervalIntegral.integral_of_le hρ0, integral_id]
    congr 1
    rw [hρ]
    simp only
    rw [Real.sq_sqrt h1]
    ring
  simp_rw [inner]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos]), integral_phase]
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  · filter_upwards with θ
    have := abs_le.mp (hc θ)
    rw [ε_eq]
    show (0 : ℝ) ≤ _
    nlinarith


abbrev E3 := EuclideanSpace ℝ (Fin 3)

def S : Set E3 := {x | ‖x‖ ^ 3 - ‖x‖ ≤ ε * x 0}

theorem coord_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs] using this

theorem key_ineq (u v w a b x0 y0 z0 : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : u ^ 3 - u ≤ ε * x0) (hy : v ^ 3 - v ≤ ε * y0) (hwm : w ≤ a * u + b * v)
    (hz : z0 = a * x0 + b * y0) (hzw : -w ≤ z0) :
    w ^ 3 - w ≤ ε * z0 := by
  obtain rfl : b = 1 - a := by linarith
  have hm3 : (a * u + (1 - a) * v) ^ 3 ≤ a * u ^ 3 + (1 - a) * v ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg (sq_nonneg (u - v))
      (add_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + a) hu)
        (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + (1 - a)) hv)))]
  have hε : ε = 336 / 625 := ε_eq
  have hA : (a * u + (1 - a) * v) ^ 3 - (a * u + (1 - a) * v) ≤ ε * z0 := by
    rw [hz]; nlinarith
  by_cases hw2 : w ^ 2 ≤ 1 - ε
  · have h1 : w ^ 3 - w ≤ -ε * w := by nlinarith
    have h2 : -ε * w ≤ ε * z0 := by rw [hε] at *; nlinarith
    linarith
  · push Not at hw2
    rw [hε] at hw2
    have hmw : 0 ≤ a * u + (1 - a) * v - w := by linarith
    have h3 : 1 < (a * u + (1 - a) * v) ^ 2 + (a * u + (1 - a) * v) * w + w ^ 2 := by
      nlinarith
    have : w ^ 3 - w ≤ (a * u + (1 - a) * v) ^ 3 - (a * u + (1 - a) * v) := by
      nlinarith [mul_nonneg hmw (le_of_lt (sub_pos.mpr h3))]
    linarith

theorem S_convex : Convex ℝ S := by
  intro x hx y hy a b ha hb hab
  have hz0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  have hw : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hzw := (abs_le.mp (coord_le (a • x + b • y) 0)).1
  exact key_ineq ‖x‖ ‖y‖ _ a b (x 0) (y 0) _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    ha hb hab hx hy hw hz0 hzw

theorem S_closed : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)

theorem S_sub : S ⊆ Metric.closedBall 0 2 := by
  intro x hx
  have hx' : ‖x‖ ^ 3 - ‖x‖ ≤ ε * x 0 := hx
  have h0 := (abs_le.mp (coord_le x 0)).2
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [ε_eq] at hx'
  by_contra h
  push Not at h
  nlinarith [mul_pos (by linarith : (0:ℝ) < ‖x‖) (by nlinarith : (0:ℝ) < ‖x‖ ^ 2 - 961 / 625)]

theorem S_compact : IsCompact S :=
  Metric.isCompact_of_isClosed_isBounded S_closed (Metric.isBounded_closedBall.subset S_sub)

theorem zero_mem_interior : (0 : E3) ∈ interior S := by
  refine mem_interior.mpr ⟨Metric.ball 0 (1 / 2), fun x hx => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h0 := (abs_le.mp (coord_le x 0)).1
  show ‖x‖ ^ 3 - ‖x‖ ≤ ε * x 0
  rw [ε_eq]
  nlinarith [mul_nonneg (norm_nonneg x) (by nlinarith [norm_nonneg x] : (0:ℝ) ≤ 289 / 625 - ‖x‖ ^ 2)]

theorem zero_mem_S : (0 : E3) ∈ S := by
  show ‖(0 : E3)‖ ^ 3 - ‖(0 : E3)‖ ≤ ε * (0 : E3) 0
  simp

theorem not_ball : ∀ (c : E3) (r : ℝ), S ≠ Metric.closedBall c r := by
  intro c r h
  have m1 : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ S := by
    show ‖_‖ ^ 3 - ‖_‖ ≤ ε * _
    simp
  have m2 : EuclideanSpace.single (1 : Fin 3) (-1 : ℝ) ∈ S := by
    show ‖_‖ ^ 3 - ‖_‖ ≤ ε * _
    simp
  have m3 : EuclideanSpace.single (0 : Fin 3) (32 / 25 : ℝ) ∉ S := by
    show ¬ (‖_‖ ^ 3 - ‖_‖ ≤ ε * _)
    rw [PiLp.norm_single, ε_eq]
    norm_num
  have m4 : EuclideanSpace.single (0 : Fin 3) (-18 / 25 : ℝ) ∉ S := by
    show ¬ (‖_‖ ^ 3 - ‖_‖ ≤ ε * _)
    rw [PiLp.norm_single, ε_eq]
    norm_num
  rw [h, Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff] at m1 m2
  rw [h, Metric.mem_closedBall, EuclideanSpace.dist_eq, not_le, Real.lt_sqrt m1.1] at m3 m4
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  simp only [Fin.sum_univ_three, PiLp.single_apply, Real.dist_eq, sq_abs, if_neg h21,
    if_neg h20, if_neg h10, if_neg h10.symm, if_true] at m1 m2 m3 m4
  nlinarith [m1.2, m2.2]

theorem plane_area (P : AffineSubspace ℝ E3) (h0 : (0 : E3) ∈ P)
    (h2 : Module.finrank ℝ P.direction = 2) :
    μHE[2] (S ∩ (P : Set E3)) = ENNReal.ofReal Real.pi := by
  let b : OrthonormalBasis (Fin 2) ℝ P.direction :=
    (stdOrthonormalBasis ℝ P.direction).reindex (finCongr h2)
  set u : E3 := (b 0 : E3) with hudef
  set v : E3 := (b 1 : E3) with hvdef
  have hu : ‖u‖ = 1 := b.orthonormal.1 0
  have hv : ‖v‖ = 1 := b.orthonormal.1 1
  have huv : inner ℝ u v = 0 := by
    rw [hudef, hvdef, ← Submodule.coe_inner]
    exact b.orthonormal.2 (by decide)
  let f : ℂ → E3 := fun z => z.re • u + z.im • v
  have hnorm : ∀ z, ‖f z‖ = ‖z‖ := by
    intro z
    have hsq : ‖f z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      show ‖z.re • u + z.im • v‖ ^ 2 = _
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        huv, hu, hv, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [sq_abs z.re, sq_abs z.im]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  have hsub : ∀ z w, f z - f w = f (z - w) := by
    intro z w
    simp only [f, Complex.sub_re, Complex.sub_im, sub_smul]
    abel
  have hiso : Isometry f := Isometry.of_dist_eq (fun z w => by
    rw [dist_eq_norm, dist_eq_norm, hsub, hnorm])
  have hrange : Set.range f = (P : Set E3) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      have hW : f z ∈ P.direction :=
        P.direction.add_mem (P.direction.smul_mem _ (b 0).2) (P.direction.smul_mem _ (b 1).2)
      have := (AffineSubspace.vsub_right_mem_direction_iff_mem h0 (f z)).mp
        (by rw [vsub_eq_sub, sub_zero]; exact hW)
      exact this
    · intro hx
      have hW : x ∈ P.direction := by
        have := (AffineSubspace.vsub_right_mem_direction_iff_mem h0 x).mpr hx
        rwa [vsub_eq_sub, sub_zero] at this
      refine ⟨⟨inner ℝ (b 0) (⟨x, hW⟩ : P.direction), inner ℝ (b 1) (⟨x, hW⟩ : P.direction)⟩, ?_⟩
      have hs := b.sum_repr' (⟨x, hW⟩ : P.direction)
      rw [Fin.sum_univ_two] at hs
      have hs' := congrArg (fun w : P.direction => (w : E3)) hs
      simp only [Submodule.coe_add, Submodule.coe_smul] at hs'
      exact hs'
  have hpre : f ⁻¹' S = {z : ℂ | ‖z‖ ^ 3 - ‖z‖ ≤ ε * (u 0 * z.re + v 0 * z.im)} := by
    ext z
    show ‖f z‖ ^ 3 - ‖f z‖ ≤ ε * (f z) 0 ↔ _
    rw [hnorm]
    have : (f z) 0 = u 0 * z.re + v 0 * z.im := by
      simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [this]
    rfl
  have hc : ∀ θ, |u 0 * Real.cos θ + v 0 * Real.sin θ| ≤ 1 := by
    intro θ
    have h1 := coord_le (f ⟨Real.cos θ, Real.sin θ⟩) 0
    rw [hnorm] at h1
    have h2 : ‖(⟨Real.cos θ, Real.sin θ⟩ : ℂ)‖ = 1 := by
      have : ‖(⟨Real.cos θ, Real.sin θ⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_mk]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      nlinarith [norm_nonneg (⟨Real.cos θ, Real.sin θ⟩ : ℂ)]
    have h3 : (f ⟨Real.cos θ, Real.sin θ⟩) 0 = u 0 * Real.cos θ + v 0 * Real.sin θ := by
      simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h2, h3] at h1
    exact h1
  have hvolC : (μHE[2] : Measure ℂ) = volume := by
    have := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ)
    rwa [Complex.finrank_real_complex] at this
  rw [← hrange, ← Set.image_preimage_eq_inter_range, hiso.euclideanHausdorffMeasure_image,
    hvolC, hpre]
  exact vol (u 0) (v 0) hc

end OMA.P_mo_151087

open MeasureTheory OMA.P_mo_151087 in
theorem OMA.solution : type_of% @OMA.S_mo_151087.main := by
  refine ⟨S, S_compact, S_convex, ⟨0, zero_mem_interior⟩,
    ⟨0, zero_mem_S, ENNReal.ofReal Real.pi, fun P hP hd => plane_area P hP hd⟩, not_ball⟩
