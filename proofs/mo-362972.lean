import OMAStatements.S_mo_362972
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set Filter Finset
open scoped BigOperators Real ComplexConjugate

namespace OMA.P_mo_362972

/-- Elementary bound `‖e^{i t} - 1‖² ≤ t²` for all real `t`. -/
private lemma norm_cexp_I_mul_sub_one_sq_le_sq (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 ≤ t ^ 2 := by
  have hnorm : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 =
      (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [mul_comm Complex.I (t : ℂ), hnorm]
  have htrig : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul' (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rw [h2] at this
      linarith
    have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rwa [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    rw [hcos, hsin]
    nlinarith [sq_nonneg (Real.sin (t / 2)), sq_nonneg (Real.cos (t / 2))]
  rw [htrig]
  have habs : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (t / 2)), sq_abs (t / 2), abs_nonneg (Real.sin (t / 2)),
      abs_nonneg (t / 2)]
  linarith

/-- Elementary bound `‖e^{i t} - 1‖² ≤ 4` for all real `t`. -/
private lemma norm_cexp_I_mul_sub_one_sq_le_four (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 ≤ 4 := by
  have h1 : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (t : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖Complex.exp ((t : ℂ) * Complex.I)‖ + 1 := by rw [mul_comm, norm_one]
      _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I]
      _ = 2 := by norm_num
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (t : ℂ)) - 1)]

/-- Integrability of the homogeneous reference kernel
`g(η) = ‖η‖^{-(n + 2α)} ‖e^{2π i ⟨e₀, η⟩} - 1‖²` on `ℝⁿ` for `n ≥ 1` and `0 < α < 1`. -/
private lemma integrable_ref_kernel {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (e₀ : EuclideanSpace ℝ (Fin n)) (he₀ : ‖e₀‖ = 1) :
    Integrable (fun η : EuclideanSpace ℝ (Fin n) =>
      ‖η‖ ^ (-((n : ℝ) + 2 * α)) *
        ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ)) - 1‖ ^ 2) volume := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun η =>
    ‖η‖ ^ (-((n : ℝ) + 2 * α)) *
      ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ)) - 1‖ ^ 2
  have hmeas : Measurable g := by
    have h1 : Measurable (fun η : EuclideanSpace ℝ (Fin n) => ‖η‖ ^ (-((n : ℝ) + 2 * α))) :=
      (continuous_norm.measurable.pow_const _)
    have h2 : Measurable (fun η : EuclideanSpace ℝ (Fin n) =>
        ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ)) - 1‖ ^ 2) := by
      have hc : Continuous (fun η : EuclideanSpace ℝ (Fin n) =>
          ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ)) - 1‖ ^ 2) := by
        refine Continuous.pow (Continuous.norm (Continuous.sub (Complex.continuous_exp.comp ?_)
          continuous_const)) 2
        exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))
      exact hc.measurable
    exact h1.mul h2
  have hgnn : ∀ η, 0 ≤ g η := fun η => by positivity
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by omega
  -- Part 1: Integrable on `ball 0 1`.
  have hball : IntegrableOn g (Metric.ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow hdim (C := 4 * Real.pi ^ 2)
      (α := (n : ℝ) + 2 * α - 2) (by rw [hfin]; linarith) ?_ hmeas.aestronglyMeasurable
    refine Eventually.of_forall fun η => ?_
    rw [Real.norm_of_nonneg (hgnn η)]
    by_cases hη : η = 0
    · subst hη
      simp [g]
      positivity
    · have hηpos : 0 < ‖η‖ := norm_pos_iff.mpr hη
      have hexp_eq : 2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ) =
          Complex.I * ((2 * Real.pi * inner ℝ e₀ η : ℝ) : ℂ) := by
        push_cast; ring
      have hb1 : ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ)) - 1‖ ^ 2 ≤
          (2 * Real.pi * inner ℝ e₀ η) ^ 2 := by
        rw [hexp_eq]
        exact norm_cexp_I_mul_sub_one_sq_le_sq _
      have hcs : |inner ℝ e₀ η| ≤ ‖η‖ := by
        simpa [he₀] using abs_real_inner_le_norm e₀ η
      have hb2 : (2 * Real.pi * inner ℝ e₀ η) ^ 2 ≤ 4 * Real.pi ^ 2 * ‖η‖ ^ 2 := by
        have hsq : (inner ℝ e₀ η) ^ 2 ≤ ‖η‖ ^ 2 := by
          nlinarith [sq_abs (inner ℝ e₀ η), abs_nonneg (inner ℝ e₀ η), norm_nonneg η]
        nlinarith [sq_nonneg Real.pi]
      have hpow : ‖η‖ ^ (-((n : ℝ) + 2 * α)) * ‖η‖ ^ 2 = ‖η‖ ^ (-((n : ℝ) + 2 * α - 2)) := by
        rw [← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_add hηpos]
        congr 1; push_cast; ring
      dsimp only [g]
      calc ‖η‖ ^ (-((n : ℝ) + 2 * α)) *
            ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ)) - 1‖ ^ 2
          ≤ ‖η‖ ^ (-((n : ℝ) + 2 * α)) * (4 * Real.pi ^ 2 * ‖η‖ ^ 2) := by
            gcongr; exact hb1.trans hb2
        _ = 4 * Real.pi ^ 2 * (‖η‖ ^ (-((n : ℝ) + 2 * α)) * ‖η‖ ^ 2) := by ring
        _ = 4 * Real.pi ^ 2 * ‖η‖ ^ (-((n : ℝ) + 2 * α - 2)) := by rw [hpow]
  -- Part 2: Integrable on `(ball 0 1)ᶜ`.
  have hcompl : IntegrableOn g (Metric.ball 0 1)ᶜ volume := by
    have hjb : Integrable (fun η : EuclideanSpace ℝ (Fin n) =>
        ((1 : ℝ) + ‖η‖ ^ 2) ^ (-((n : ℝ) + 2 * α) / 2)) volume :=
      integrable_rpow_neg_one_add_norm_sq (by rw [hfin]; linarith)
    refine (hjb.integrableOn.const_mul (4 * (2 : ℝ) ^ (((n : ℝ) + 2 * α) / 2))).mono'
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).mpr (Eventually.of_forall fun η hη => ?_)
    rw [Real.norm_of_nonneg (hgnn η)]
    have hηge : 1 ≤ ‖η‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hη
    have hηpos : 0 < ‖η‖ := lt_of_lt_of_le zero_lt_one hηge
    have hexp_eq : 2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ) =
        Complex.I * ((2 * Real.pi * inner ℝ e₀ η : ℝ) : ℂ) := by
      push_cast; ring
    have hb4 : ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ)) - 1‖ ^ 2 ≤ 4 := by
      rw [hexp_eq]; exact norm_cexp_I_mul_sub_one_sq_le_four _
    have h12 : 1 + ‖η‖ ^ 2 ≤ 2 * ‖η‖ ^ 2 := by nlinarith
    have hpow_le : ‖η‖ ^ (-((n : ℝ) + 2 * α)) ≤
        (2 : ℝ) ^ (((n : ℝ) + 2 * α) / 2) * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 2 * α) / 2) := by
      have hpos1 : 0 < 1 + ‖η‖ ^ 2 := by positivity
      have hpos2 : 0 < 2 * ‖η‖ ^ 2 := by positivity
      have hle_rpow : (2 * ‖η‖ ^ 2) ^ (-((n : ℝ) + 2 * α) / 2) ≤
          (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 2 * α) / 2) :=
        Real.rpow_le_rpow_of_nonpos hpos1 h12 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hmul : (2 * ‖η‖ ^ 2) ^ (-((n : ℝ) + 2 * α) / 2) =
          (2 : ℝ) ^ (-((n : ℝ) + 2 * α) / 2) * ‖η‖ ^ (-((n : ℝ) + 2 * α)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ‖η‖ 2,
          ← Real.rpow_mul hηpos.le]
        congr 2; push_cast; ring
      rw [hmul] at hle_rpow
      have h2pos : 0 < (2 : ℝ) ^ (((n : ℝ) + 2 * α) / 2) := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left hle_rpow h2pos.le
      have h2cancel : (2 : ℝ) ^ (((n : ℝ) + 2 * α) / 2) *
          (2 : ℝ) ^ (-((n : ℝ) + 2 * α) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
        have : ((n : ℝ) + 2 * α) / 2 + -((n : ℝ) + 2 * α) / 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      linarith [show (2 : ℝ) ^ (((n : ℝ) + 2 * α) / 2) *
          ((2 : ℝ) ^ (-((n : ℝ) + 2 * α) / 2) * ‖η‖ ^ (-((n : ℝ) + 2 * α))) =
          ‖η‖ ^ (-((n : ℝ) + 2 * α)) by rw [← mul_assoc, h2cancel, one_mul]]
    dsimp only [g]
    calc ‖η‖ ^ (-((n : ℝ) + 2 * α)) *
          ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ)) - 1‖ ^ 2
        ≤ ‖η‖ ^ (-((n : ℝ) + 2 * α)) * 4 := by gcongr
      _ ≤ (2 : ℝ) ^ (((n : ℝ) + 2 * α) / 2) * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 2 * α) / 2) * 4 := by
          gcongr
      _ = 4 * (2 : ℝ) ^ (((n : ℝ) + 2 * α) / 2) * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 2 * α) / 2) := by
          ring
  have hunion := hball.union hcompl
  rw [union_compl_self, integrableOn_univ] at hunion
  exact hunion

/-- Scaling bound: for `h > 0` and `s = n/2 + α`, the weighted oscillation integral
`∫ ξ, (1 + ‖ξ‖²)^{-s} ‖e^{2π i h ⟨e₀, ξ⟩} - 1‖² dξ` is bounded by `K * h^{2α}` where
`K = ∫ η, ‖η‖^{-(n+2α)} ‖e^{2π i ⟨e₀, η⟩} - 1‖² dη`. -/
private lemma integral_osc_weight_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (e₀ : EuclideanSpace ℝ (Fin n)) (he₀ : ‖e₀‖ = 1) {h : ℝ} (hh : 0 < h) :
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ =>
      (1 + ‖ξ‖ ^ 2) ^ (-((n : ℝ) / 2 + α)) *
        ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ ^ 2
    Integrable w volume ∧
    (∫ ξ, w ξ) ≤ (∫ η : EuclideanSpace ℝ (Fin n),
      ‖η‖ ^ (-((n : ℝ) + 2 * α)) *
        ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ)) - 1‖ ^ 2) *
      h ^ (2 * α) := by
  intro w
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun η =>
    ‖η‖ ^ (-((n : ℝ) + 2 * α)) *
      ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ)) - 1‖ ^ 2
  have hg_int : Integrable g volume := integrable_ref_kernel hn hα0 hα1 e₀ he₀
  have hcomp_int : Integrable (fun ξ => g (h • ξ)) volume := hg_int.comp_smul hh.ne'
  have hdom_int : Integrable (fun ξ => h ^ ((n : ℝ) + 2 * α) * g (h • ξ)) volume :=
    hcomp_int.const_mul _
  have hw_meas : Measurable w := by
    have h1 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (1 + ‖ξ‖ ^ 2) ^ (-((n : ℝ) / 2 + α))) :=
      ((continuous_const.add (continuous_norm.pow 2)).measurable.pow_const _)
    have h2 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) =>
        ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ ^ 2) := by
      have hc : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
          ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ ^ 2) := by
        refine Continuous.pow (Continuous.norm (Continuous.sub (Complex.continuous_exp.comp ?_)
          continuous_const)) 2
        exact continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.inner continuous_id)))
      exact hc.measurable
    exact h1.mul h2
  have hpoint : ∀ ξ : EuclideanSpace ℝ (Fin n), w ξ ≤ h ^ ((n : ℝ) + 2 * α) * g (h • ξ) := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      simp [w, g]
    · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hinner : inner ℝ e₀ (h • ξ) = h * inner ℝ e₀ ξ := real_inner_smul_right e₀ ξ h
      have hnorm_smul : ‖h • ξ‖ = h * ‖ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg hh.le]
      have hg_eq : h ^ ((n : ℝ) + 2 * α) * g (h • ξ) =
          ‖ξ‖ ^ (-((n : ℝ) + 2 * α)) *
            ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ ^ 2 := by
        simp only [g, hinner, hnorm_smul]
        rw [Real.mul_rpow hh.le hξpos.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hh]
        have h0 : (n : ℝ) + 2 * α + -((n : ℝ) + 2 * α) = 0 := by ring
        rw [h0, Real.rpow_zero, one_mul]
      rw [hg_eq]
      have hpow_le : (1 + ‖ξ‖ ^ 2) ^ (-((n : ℝ) / 2 + α)) ≤ ‖ξ‖ ^ (-((n : ℝ) + 2 * α)) := by
        have h1 : (1 + ‖ξ‖ ^ 2) ^ (-((n : ℝ) / 2 + α)) ≤ (‖ξ‖ ^ 2) ^ (-((n : ℝ) / 2 + α)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have h2 : (‖ξ‖ ^ 2) ^ (-((n : ℝ) / 2 + α)) = ‖ξ‖ ^ (-((n : ℝ) + 2 * α)) := by
          rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hξpos.le]
          congr 1; push_cast; ring
        rwa [h2] at h1
      dsimp only [w]
      gcongr
  have hw_int : Integrable w volume := by
    refine hdom_int.mono' hw_meas.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by dsimp only [w]; positivity)]
    exact hpoint ξ
  refine ⟨hw_int, ?_⟩
  have hint_le : (∫ ξ, w ξ) ≤ ∫ ξ, h ^ ((n : ℝ) + 2 * α) * g (h • ξ) :=
    integral_mono hw_int hdom_int hpoint
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg (μ := volume) (hR := hh.le)] at hint_le
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [hfin, smul_eq_mul] at hint_le
  have hcomb : h ^ ((n : ℝ) + 2 * α) * ((h ^ n)⁻¹ * ∫ η, g η) = (∫ η, g η) * h ^ (2 * α) := by
    have hpow_cancel : h ^ ((n : ℝ) + 2 * α) * (h ^ n)⁻¹ = h ^ (2 * α) := by
      rw [← Real.rpow_natCast h n, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
      congr 1; ring
    calc h ^ ((n : ℝ) + 2 * α) * ((h ^ n)⁻¹ * ∫ η, g η)
        = (h ^ ((n : ℝ) + 2 * α) * (h ^ n)⁻¹) * ∫ η, g η := by ring
      _ = h ^ (2 * α) * ∫ η, g η := by rw [hpow_cancel]
      _ = (∫ η, g η) * h ^ (2 * α) := by ring
  linarith

/-- Sign function `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
private def sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]
private lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]
private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]

/-- Rademacher orthogonality for `j ≠ k`: `∑ σ : Fin N → Bool, sgn (σ j) * sgn (σ k) = 0`. -/
private lemma sum_sgn_mul_eq_zero {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    ∑ σ : Fin N → Bool, sgn (σ j) * sgn (σ k) = 0 := by
  let flip : (Fin N → Bool) → (Fin N → Bool) := fun σ => Function.update σ j (!(σ j))
  have hflip_inv : Function.Involutive flip := by
    intro σ
    ext i
    by_cases hi : i = j
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hsum_eq : ∑ σ : Fin N → Bool, sgn (σ j) * sgn (σ k) =
      ∑ σ : Fin N → Bool, sgn (flip σ j) * sgn (flip σ k) := by
    refine Fintype.sum_equiv hflip_inv.toPerm _ _ (fun _ => rfl) |>.symm
  have hneg : ∀ σ : Fin N → Bool,
      sgn (flip σ j) * sgn (flip σ k) = -(sgn (σ j) * sgn (σ k)) := by
    intro σ
    simp only [flip, Function.update_self, Function.update_of_ne hjk.symm, sgn_not, neg_mul]
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
  linarith

/-- Exact Rademacher `L²` identity: for any unit-modulus vectors `z : Fin N → ℂ`,
`∑ σ : Fin N → Bool, ‖∑ j, sgn (σ j) * z j‖² = 2^N * N`. -/
private lemma rademacher_sq_sum {N : ℕ} (z : Fin N → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    ∑ σ : Fin N → Bool, ‖∑ j : Fin N, (sgn (σ j) : ℂ) * z j‖ ^ 2 = (2 : ℝ) ^ N * (N : ℝ) := by
  have hexp : ∀ σ : Fin N → Bool,
      ‖∑ j : Fin N, (sgn (σ j) : ℂ) * z j‖ ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N, sgn (σ j) * sgn (σ k) * (z j * conj (z k)).re := by
    intro σ
    have hnorm_re : ∀ u : ℂ, ‖u‖ ^ 2 = (u * conj u).re := fun u => by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm_re, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    have hre : ((sgn (σ j) : ℂ) * z j * ((sgn (σ k) : ℂ) * conj (z k))).re =
        ((sgn (σ j) * sgn (σ k) : ℝ) : ℂ).re * (z j * conj (z k)).re -
        ((sgn (σ j) * sgn (σ k) : ℝ) : ℂ).im * (z j * conj (z k)).im := by
      have : (sgn (σ j) : ℂ) * z j * ((sgn (σ k) : ℂ) * conj (z k)) =
          ((sgn (σ j) * sgn (σ k) : ℝ) : ℂ) * (z j * conj (z k)) := by
        push_cast; ring
      rw [this, Complex.mul_re]
    simpa using hre
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  have hinner : ∀ j k : Fin N,
      (∑ σ : Fin N → Bool, sgn (σ j) * sgn (σ k) * (z j * conj (z k)).re) =
      if j = k then (2 : ℝ) ^ N else 0 := by
    intro j k
    rw [← Finset.sum_mul]
    by_cases hjk : j = k
    · subst hjk
      simp only [if_true, sgn_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      have hz1 : (z j * conj (z j)).re = 1 := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hz j, one_pow]
      rw [hz1, mul_one]
    · simp only [hjk, if_false, sum_sgn_mul_eq_zero hjk, zero_mul]
  simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Cauchy-Schwarz pairing contradiction for a single sign vector `σ₀` whose Rademacher
oscillation integral is bounded by `N * K * h^{2α}`. -/
private lemma pairing_contradiction
    {n N : ℕ} {α K C C₁ h : ℝ} (hα0 : 0 < α) (hK_nonneg : 0 ≤ K)
    (hC : 0 < C) (hC₁ : 0 < C₁) (hh_pos : 0 < h)
    (hN_gt : 16 * (K + 1) * C₁ ^ 2 / C ^ 2 + 1 < (N : ℝ))
    (e₀ : EuclideanSpace ℝ (Fin n))
    (p : Fin N → EuclideanSpace ℝ (Fin n)) (σ₀ : Fin N → Bool)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (uhat : EuclideanSpace ℝ (Fin n) → ℂ)
    (hS_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      ((1 + ‖ξ‖ ^ 2) ^ (-((n : ℝ) / 2 + α)) *
        ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ ^ 2) *
      ‖∑ j : Fin N, (sgn (σ₀ j) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ))‖ ^ 2) volume)
    (hσ₀_le : (∫ ξ : EuclideanSpace ℝ (Fin n),
      ((1 + ‖ξ‖ ^ 2) ^ (-((n : ℝ) / 2 + α)) *
        ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ ^ 2) *
      ‖∑ j : Fin N, (sgn (σ₀ j) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ))‖ ^ 2) ≤
      (N : ℝ) * K * h ^ (2 * α))
    (hu_q : ∀ j : Fin N, u (p j + h • e₀) = sgn (σ₀ j) * (C / 4 * h ^ α))
    (hu_p : ∀ j : Fin N, u (p j) = 0)
    (huhat_meas : AEStronglyMeasurable uhat volume)
    (huhat_int : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ ((n : ℝ) / 2 + α) * ‖uhat ξ‖ ^ 2) volume)
    (huhat_bound : (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ ((n : ℝ) / 2 + α) * ‖uhat ξ‖ ^ 2) ≤ C₁ ^ 2)
    (hu_fourier : ∀ x : EuclideanSpace ℝ (Fin n),
      (u x : ℂ) = ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * uhat ξ) :
    False := by
  let s : ℝ := (n : ℝ) / 2 + α
  let amp : ℝ := C / 4 * h ^ α
  let q : Fin N → EuclideanSpace ℝ (Fin n) := fun j => p j + h • e₀
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ =>
    (1 + ‖ξ‖ ^ 2) ^ (-s) *
      ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ ^ 2
  let Sξ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ =>
    ∑ j : Fin N, (sgn (σ₀ j) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ))
  have hN_pos : 0 < (N : ℝ) :=
    lt_trans (by positivity : (0 : ℝ) < 16 * (K + 1) * C₁ ^ 2 / C ^ 2 + 1) hN_gt
  have hamp_pos : 0 < amp := by positivity
  have hS_bound : ∀ ξ, ‖Sξ ξ‖ ≤ (N : ℝ) := fun ξ => by
    calc ‖Sξ ξ‖
        ≤ ∑ j : Fin N, ‖(sgn (σ₀ j) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _j : Fin N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sgn, one_mul]
          have heq : 2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ) =
              ((2 * Real.pi * inner ℝ (p j) ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
      _ = (N : ℝ) := by simp
  -- Prove uhat is integrable (since s = n/2 + α > n/2).
  have hjb : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) => (1 + ‖ξ‖ ^ 2) ^ (-s)) volume := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    have h1 := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
      (r := (n : ℝ) + 2 * α) (by rw [hfin]; linarith)
    convert h1 using 1
    ext ξ; congr 1; dsimp only [s]; ring
  have huhat_L1 : Integrable uhat volume := by
    refine ((hjb.add huhat_int).const_mul (1 / 2 : ℝ)).mono' huhat_meas
      (Eventually.of_forall fun ξ => ?_)
    have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    have hmul : (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) = 1 := by
      rw [← Real.rpow_add hpos]; have : -s / 2 + s / 2 = 0 := by ring
      rw [this, Real.rpow_zero]
    have hsq1 : ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ (-s) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
    have hsq2 : ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
    have ham : ‖uhat ξ‖ ≤
        (1 / 2 : ℝ) * (((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) ^ 2 + ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖uhat ξ‖) ^ 2) := by
      have hprod : ‖uhat ξ‖ = (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖uhat ξ‖) := by
        rw [← mul_assoc, hmul, one_mul]
      nth_rw 1 [hprod]
      nlinarith [sq_nonneg ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) - (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖uhat ξ‖)]
    simpa [mul_pow, hsq1, hsq2] using ham
  -- Pairing identity: N * amp = ∫ ξ, (e^{2πi h ⟨e₀, ξ⟩} - 1) * Sξ ξ * uhat ξ.
  have hpair_lhs : ((N : ℝ) * amp : ℂ) =
      ∑ j : Fin N, (sgn (σ₀ j) : ℂ) * ((u (q j) : ℂ) - (u (p j) : ℂ)) := by
    have hterm : ∀ j : Fin N,
        (sgn (σ₀ j) : ℂ) * ((u (q j) : ℂ) - (u (p j) : ℂ)) = (amp : ℂ) := fun j => by
      rw [show u (q j) = sgn (σ₀ j) * amp from hu_q j, hu_p j]
      push_cast
      have hsq : (sgn (σ₀ j) : ℂ) * (sgn (σ₀ j) : ℂ) = 1 := by
        exact_mod_cast sgn_sq (σ₀ j)
      calc (sgn (σ₀ j) : ℂ) * ((sgn (σ₀ j) : ℂ) * (amp : ℂ) - 0)
          = ((sgn (σ₀ j) : ℂ) * (sgn (σ₀ j) : ℂ)) * (amp : ℂ) := by ring
        _ = (amp : ℂ) := by rw [hsq, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp
  have hpair_int : ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun ξ => Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * uhat ξ)
        volume := fun x => by
    refine huhat_L1.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul huhat_meas
    · rw [norm_mul]
      have heq : 2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ) =
          ((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hpair_rhs :
      (∑ j : Fin N, (sgn (σ₀ j) : ℂ) * ((u (q j) : ℂ) - (u (p j) : ℂ))) =
      ∫ ξ, (Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1) *
        Sξ ξ * uhat ξ := by
    have hdiff : ∀ j : Fin N,
        (sgn (σ₀ j) : ℂ) * ((u (q j) : ℂ) - (u (p j) : ℂ)) =
        ∫ ξ, (Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1) *
          ((sgn (σ₀ j) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ))) *
          uhat ξ := fun j => by
      rw [hu_fourier (q j), hu_fourier (p j), ← integral_sub (hpair_int (q j)) (hpair_int (p j)),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hinner_q : inner ℝ (q j) ξ = inner ℝ (p j) ξ + h * inner ℝ e₀ ξ := by
        simp only [q, inner_add_left, real_inner_smul_left]
      have hexp_q : Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (q j) ξ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ)) := by
        rw [← Complex.exp_add, hinner_q]; congr 1; push_cast; ring
      rw [hexp_q]; ring
    simp_rw [hdiff]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Sξ, Finset.mul_sum, Finset.sum_mul]
    · intro j _
      have hint_j : Integrable (fun ξ => (sgn (σ₀ j) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (q j) ξ : ℂ)) * uhat ξ -
           Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ)) * uhat ξ)) volume :=
        ((hpair_int (q j)).sub (hpair_int (p j))).const_mul _
      refine hint_j.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hinner_q : inner ℝ (q j) ξ = inner ℝ (p j) ξ + h * inner ℝ e₀ ξ := by
        simp only [q, inner_add_left, real_inner_smul_left]
      have hexp_q : Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (q j) ξ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ)) := by
        rw [← Complex.exp_add, hinner_q]; congr 1; push_cast; ring
      rw [hexp_q]; ring
  -- AM-GM Cauchy-Schwarz bound with explicit positive parameter t = (C / 4) / ((K + 1) * h^α).
  let t : ℝ := (C / 4) / ((K + 1) * h ^ α)
  have ht_pos : 0 < t := by positivity
  have hnorm_le : (N : ℝ) * amp ≤
      ∫ ξ, ‖(Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1) *
        Sξ ξ * uhat ξ‖ := by
    have h1 : ‖((N : ℝ) * amp : ℂ)‖ = (N : ℝ) * amp := by
      have : ((N : ℝ) * amp : ℂ) = (((N : ℝ) * amp : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [← h1, hpair_lhs, hpair_rhs]
    exact norm_integral_le_integral_norm _
  have ham_pt : ∀ ξ : EuclideanSpace ℝ (Fin n),
      2 * ‖(Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1) *
        Sξ ξ * uhat ξ‖ ≤
      t * (w ξ * ‖Sξ ξ‖ ^ 2) + t⁻¹ * ((1 + ‖ξ‖ ^ 2) ^ s * ‖uhat ξ‖ ^ 2) := by
    intro ξ
    have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    let a : ℝ := (1 + ‖ξ‖ ^ 2) ^ (-s / 2) *
      ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ * ‖Sξ ξ‖
    let b : ℝ := (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖uhat ξ‖
    have hab : a * b = ‖(Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1) *
        Sξ ξ * uhat ξ‖ := by
      have hmul : (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) = 1 := by
        rw [← Real.rpow_add hpos]; have : -s / 2 + s / 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      simp only [a, b, norm_mul]
      calc (1 + ‖ξ‖ ^ 2) ^ (-s / 2) *
            ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ *
            ‖Sξ ξ‖ * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖uhat ξ‖)
          = ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ‖ ^ 2) ^ (s / 2)) *
            (‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ *
              ‖Sξ ξ‖ * ‖uhat ξ‖) := by ring
        _ = _ := by rw [hmul, one_mul]
    have ha_sq : a ^ 2 = w ξ * ‖Sξ ξ‖ ^ 2 := by
      have hsq : ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ (-s) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
      simp only [a, w, mul_pow, hsq]
    have hb_sq : b ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s * ‖uhat ξ‖ ^ 2 := by
      have hsq : ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
      simp only [b, mul_pow, hsq]
    rw [← hab, ← ha_sq, ← hb_sq]
    have hsq_nn : 0 ≤ (t * a - b) ^ 2 / t := by positivity
    have heq : t * a ^ 2 + t⁻¹ * b ^ 2 - 2 * (a * b) = (t * a - b) ^ 2 / t := by
      field_simp [ht_pos.ne']; ring
    linarith
  have hprod_int : Integrable (fun ξ =>
      ‖(Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1) *
        Sξ ξ * uhat ξ‖) volume := by
    have hmeas_prod : AEStronglyMeasurable (fun ξ =>
        (Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1) *
          Sξ ξ * uhat ξ) volume := by
      have hc1 : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1) * Sξ ξ) := by
        refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.inner continuous_id)))) |>.sub
          continuous_const).mul ?_
        exact continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id))))
      exact hc1.aestronglyMeasurable.mul huhat_meas
    refine ((huhat_L1.norm.const_mul (2 * (N : ℝ)))).mono' hmeas_prod.norm
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
    have hexp_le2 : ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ ≤ 2 := by
      have heq : 2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ) =
          ((2 * Real.pi * (h * inner ℝ e₀ ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      calc ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖
          ≤ ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ = 1 + 1 := by rw [heq, Complex.norm_exp_ofReal_mul_I, norm_one]
        _ = 2 := by norm_num
    have hS_le := hS_bound ξ
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hexp_le2 hS_le (norm_nonneg _) (by norm_num)) (norm_nonneg _)
  have hint_am : 2 * (∫ ξ, ‖(Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1) *
        Sξ ξ * uhat ξ‖) ≤
      t * (∫ ξ, w ξ * ‖Sξ ξ‖ ^ 2) + t⁻¹ * (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖uhat ξ‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hS_int).const_mul t) (huhat_int.const_mul t⁻¹)]
    exact integral_mono (hprod_int.const_mul 2)
      (((hS_int).const_mul t).add (huhat_int.const_mul t⁻¹)) ham_pt
  have h1 : 2 * ((N : ℝ) * amp) ≤ t * ((N : ℝ) * (K + 1) * h ^ (2 * α)) + t⁻¹ * C₁ ^ 2 := by
    have hK_le : (N : ℝ) * K * h ^ (2 * α) ≤ (N : ℝ) * (K + 1) * h ^ (2 * α) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : K ≤ K + 1) hN_pos.le) (by positivity)
    have ha_le : t * (∫ ξ, w ξ * ‖Sξ ξ‖ ^ 2) ≤ t * ((N : ℝ) * (K + 1) * h ^ (2 * α)) :=
      mul_le_mul_of_nonneg_left (hσ₀_le.trans hK_le) ht_pos.le
    have hb_le : t⁻¹ * (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖uhat ξ‖ ^ 2) ≤ t⁻¹ * C₁ ^ 2 :=
      mul_le_mul_of_nonneg_left huhat_bound (inv_nonneg.mpr ht_pos.le)
    calc 2 * ((N : ℝ) * amp)
        ≤ 2 * (∫ ξ, ‖(Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1) *
            Sξ ξ * uhat ξ‖) := mul_le_mul_of_nonneg_left hnorm_le (by norm_num)
      _ ≤ t * (∫ ξ, w ξ * ‖Sξ ξ‖ ^ 2) +
            t⁻¹ * (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖uhat ξ‖ ^ 2) := hint_am
      _ ≤ t * ((N : ℝ) * (K + 1) * h ^ (2 * α)) + t⁻¹ * C₁ ^ 2 := add_le_add ha_le hb_le
  have ht_mul : t * ((N : ℝ) * (K + 1) * h ^ (2 * α)) = (N : ℝ) * amp := by
    have hh2 : h ^ (2 * α) = h ^ α * h ^ α := by
      rw [← Real.rpow_add hh_pos]; congr 1; ring
    have hhα_ne : h ^ α ≠ 0 := (Real.rpow_pos_of_pos hh_pos α).ne'
    have hK1_ne : K + 1 ≠ 0 := by positivity
    dsimp only [t, amp]
    rw [hh2]
    field_simp [hhα_ne, hK1_ne]
  have ht_inv : t⁻¹ * C₁ ^ 2 = 4 * (K + 1) * h ^ α * C₁ ^ 2 / C := by
    dsimp only [t]
    field_simp [hC.ne']
  rw [ht_mul, ht_inv] at h1
  have h2 : (N : ℝ) * (C / 4 * h ^ α) ≤ 4 * (K + 1) * h ^ α * C₁ ^ 2 / C := by
    have h1' : (N : ℝ) * amp + (N : ℝ) * amp ≤
        (N : ℝ) * amp + 4 * (K + 1) * h ^ α * C₁ ^ 2 / C := by
      simpa only [two_mul] using h1
    exact le_of_add_le_add_left h1'
  have hhα_pos : 0 < h ^ α := Real.rpow_pos_of_pos hh_pos α
  have h3 : (N : ℝ) * (C / 4) ≤ 4 * (K + 1) * C₁ ^ 2 / C := by
    refine le_of_mul_le_mul_right ?_ hhα_pos
    have hL : (N : ℝ) * (C / 4) * h ^ α = (N : ℝ) * (C / 4 * h ^ α) := by ring
    have hR : 4 * (K + 1) * C₁ ^ 2 / C * h ^ α = 4 * (K + 1) * h ^ α * C₁ ^ 2 / C := by ring
    rw [hL, hR]
    exact h2
  have hN_le : (N : ℝ) ≤ 16 * (K + 1) * C₁ ^ 2 / C ^ 2 := by
    have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 4 / C by positivity)
    have hL : (N : ℝ) * (C / 4) * (4 / C) = (N : ℝ) := by field_simp [hC.ne']
    have hR : 4 * (K + 1) * C₁ ^ 2 / C * (4 / C) = 16 * (K + 1) * C₁ ^ 2 / C ^ 2 := by
      field_simp [hC.ne']; ring
    rw [hL, hR] at h4
    exact h4
  exact not_lt_of_ge hN_le (lt_trans (lt_add_one _) hN_gt)

/-- Universal non-existence of uniform `C^α(Y) → H^{n/2+α}(ℝⁿ)` extensions for EVERY
`n ≥ 1`, `0 < α < 1`, nonempty open `Ω ⊆ ℝⁿ`, `C > 0`, and `C₁ > 0`. -/
lemma no_uniform_extension
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {C C₁ : ℝ} (hC : 0 < C) (hC₁ : 0 < C₁) :
    ¬ ∀ (Y : Finset (EuclideanSpace ℝ (Fin n))), (↑Y : Set _) ⊆ Ω →
        ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
          OMA.S_mo_362972.HolderNormLe α Y f C →
          ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
            (∀ y ∈ Y, u y = f y) ∧
            OMA.S_mo_362972.HasSobolevNormLe ((n : ℝ) / 2 + α) C₁ u := by
  intro hExt
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  let r : ℝ := min r₀ 1
  have hr_pos : 0 < r := lt_min hr₀_pos zero_lt_one
  have hr_le1 : r ≤ 1 := min_le_right _ _
  have hr_sub : Metric.ball x₀ r ⊆ Ω :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
  -- Reference integral constant K ≥ 0 (opaque variable so linarith never unfolds the integral).
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = ∫ η : EuclideanSpace ℝ (Fin n),
      ‖η‖ ^ (-((n : ℝ) + 2 * α)) *
        ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ e₀ η : ℂ)) - 1‖ ^ 2 := ⟨_, rfl⟩
  have hK_nonneg : 0 ≤ K := hK_def ▸ integral_nonneg fun η => by positivity
  -- Choose N > 16 * (K + 1) * C₁² / C² + 1.
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (16 * (K + 1) * C₁ ^ 2 / C ^ 2 + 1)
  have hN_pos : 0 < (N : ℝ) :=
    lt_trans (by positivity : (0 : ℝ) < 16 * (K + 1) * C₁ ^ 2 / C ^ 2 + 1) hN_gt
  -- Step Δ and shift h.
  let Δ : ℝ := r / (4 * ((N : ℝ) + 1))
  let h : ℝ := Δ / 4
  have hΔ_pos : 0 < Δ := by positivity
  have hh_pos : 0 < h := by positivity
  have hh_lt1 : h < 1 := by
    have h1 : Δ < r / 4 := by
      have : (1 : ℝ) < (N : ℝ) + 1 := by linarith
      dsimp only [Δ]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    dsimp only [h]
    linarith
  -- Construct 2N well-separated points p j, q j = p j + h • e₀ inside ball x₀ r ⊆ Ω.
  let p : Fin N → EuclideanSpace ℝ (Fin n) := fun j => x₀ + ((j : ℝ) * Δ) • e₀
  let q : Fin N → EuclideanSpace ℝ (Fin n) := fun j => p j + h • e₀
  have hp_mem : ∀ j : Fin N, p j ∈ Ω := fun j => by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : p j - x₀ = ((j : ℝ) * Δ) • e₀ := by simp [p]
    rw [hsub, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
    have hjlt : (j : ℝ) < (N : ℝ) + 1 := by
      have : (j : ℕ) < N := j.isLt
      exact_mod_cast Nat.lt_succ_of_lt this
    calc (j : ℝ) * Δ < ((N : ℝ) + 1) * (r / (4 * ((N : ℝ) + 1))) := by gcongr
      _ = r / 4 := by field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
      _ < r := by linarith
  have hq_mem : ∀ j : Fin N, q j ∈ Ω := fun j => by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q j - x₀ = ((j : ℝ) * Δ + h) • e₀ := by
      dsimp only [q, p]; module
    rw [hsub, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
    have hjle : (j : ℝ) * Δ + h < ((N : ℝ) + 1) * Δ := by
      have hjlt : (j : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
      dsimp only [h]; nlinarith
    calc (j : ℝ) * Δ + h < ((N : ℝ) + 1) * (r / (4 * ((N : ℝ) + 1))) := hjle
      _ = r / 4 := by field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
      _ < r := by linarith
  let Y : Finset (EuclideanSpace ℝ (Fin n)) :=
    Finset.univ.image p ∪ Finset.univ.image q
  have hY_sub : (↑Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω := by
    intro y hy
    simp only [Y, Finset.coe_union, Finset.coe_image, Finset.coe_univ, image_univ,
      Set.mem_union, Set.mem_range] at hy
    rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hp_mem j
    · exact hq_mem j
  -- Separation: every pair of distinct points in Y is at distance ≥ h.
  have hdist_pp : ∀ j k : Fin N, j ≠ k → h ≤ ‖p j - p k‖ := by
    intro j k hjk
    have hsub : p j - p k = (((j : ℝ) - (k : ℝ)) * Δ) • e₀ := by
      dsimp only [p]; module
    rw [hsub, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hΔ_pos]
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hjk (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (j : ℕ) + 1 ≤ (k : ℕ) := hlt
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (k : ℕ) + 1 ≤ (j : ℕ) := hgt
        have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hle
        rw [abs_of_pos (by linarith)]; linarith
    dsimp only [h]; nlinarith
  have hdist_qq : ∀ j k : Fin N, j ≠ k → h ≤ ‖q j - q k‖ := by
    intro j k hjk
    have : q j - q k = p j - p k := by dsimp only [q]; module
    rw [this]; exact hdist_pp j k hjk
  have hdist_qp : ∀ j k : Fin N, h ≤ ‖q j - p k‖ := by
    intro j k
    have hsub : q j - p k = (((j : ℝ) - (k : ℝ)) * Δ + h) • e₀ := by
      dsimp only [q, p]; module
    rw [hsub, norm_smul, he₀, mul_one, Real.norm_eq_abs]
    by_cases hjk : j = k
    · subst hjk; simp [abs_of_pos hh_pos]
    · have h1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
        have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hjk (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have htri : |((j : ℝ) - (k : ℝ)) * Δ| - h ≤ |((j : ℝ) - (k : ℝ)) * Δ + h| := by
        have := abs_sub_abs_le_abs_sub (((j : ℝ) - (k : ℝ)) * Δ) (-h)
        have h2 : ((j : ℝ) - (k : ℝ)) * Δ - (-h) = ((j : ℝ) - (k : ℝ)) * Δ + h := by ring
        rw [h2, abs_neg, abs_of_pos hh_pos] at this
        linarith
      rw [abs_mul, abs_of_pos hΔ_pos] at htri
      dsimp only [h] at htri ⊢
      nlinarith
  have hY_sep : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → h ≤ ‖y - z‖ := by
    intro y hy z hz hyz
    simp only [Y, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy hz
    rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> rcases hz with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hdist_pp j k (fun h => hyz (congrArg p h))
    · rw [norm_sub_rev]; exact hdist_qp k j
    · exact hdist_qp j k
    · exact hdist_qq j k (fun h => hyz (congrArg q h))
  have hq_inj : Function.Injective q := fun j k hjk => by
    by_contra hne
    have := hdist_qq j k hne
    rw [hjk, sub_self, norm_zero] at this
    linarith
  have hq_ne_p : ∀ j k : Fin N, q j ≠ p k := fun j k hjk => by
    have := hdist_qp j k
    rw [hjk, sub_self, norm_zero] at this
    linarith
  -- Weighted oscillation kernel and Rademacher pigeonhole to pick σ₀ : Fin N → Bool.
  let s : ℝ := (n : ℝ) / 2 + α
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ =>
    (1 + ‖ξ‖ ^ 2) ^ (-s) *
      ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ ^ 2
  obtain ⟨hw_int, hw_bound'⟩ := integral_osc_weight_le hn hα0 hα1 e₀ he₀ hh_pos
  have hw_bound : (∫ ξ, w ξ) ≤ K * h ^ (2 * α) := by simpa only [← hK_def] using hw_bound'
  let S : (Fin N → Bool) → EuclideanSpace ℝ (Fin n) → ℂ := fun σ ξ =>
    ∑ j : Fin N, (sgn (σ j) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ))
  have hS_meas : ∀ σ, Measurable (fun ξ => w ξ * ‖S σ ξ‖ ^ 2) := fun σ => by
    have h1 : Measurable w := hw_int.1.measurable_mk.mono le_rfl le_rfl |> fun _ => by
      have hw1 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) => (1 + ‖ξ‖ ^ 2) ^ (-s)) :=
        (continuous_const.add (continuous_norm.pow 2)).measurable.pow_const _
      have hw2 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) =>
          ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ ^ 2) := by
        have hc : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
            ‖Complex.exp (2 * Real.pi * Complex.I * ((h * inner ℝ e₀ ξ : ℝ) : ℂ)) - 1‖ ^ 2) :=
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_const.inner continuous_id)))) |>.sub
            continuous_const).norm.pow 2
        exact hc.measurable
      exact hw1.mul hw2
    have h2 : Continuous (fun ξ => ‖S σ ξ‖ ^ 2) := by
      refine Continuous.pow (Continuous.norm (continuous_finsetSum _ fun j _ => ?_)) 2
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))))
    exact h1.mul h2.measurable
  have hS_bound : ∀ σ ξ, ‖S σ ξ‖ ≤ (N : ℝ) := fun σ ξ => by
    calc ‖S σ ξ‖
        ≤ ∑ j : Fin N, ‖(sgn (σ j) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _j : Fin N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sgn, one_mul]
          have heq : 2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ) =
              ((2 * Real.pi * inner ℝ (p j) ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
      _ = (N : ℝ) := by simp
  have hS_int : ∀ σ, Integrable (fun ξ => w ξ * ‖S σ ξ‖ ^ 2) volume := fun σ => by
    refine (hw_int.mul_const ((N : ℝ) ^ 2)).mono' (hS_meas σ).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    have hwnn : 0 ≤ w ξ := by dsimp only [w]; positivity
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : ‖S σ ξ‖ ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith [hS_bound σ ξ, norm_nonneg (S σ ξ)]
    exact mul_le_mul_of_nonneg_left hsq hwnn
  have hrad_sum : ∑ σ : Fin N → Bool, (∫ ξ, w ξ * ‖S σ ξ‖ ^ 2) ≤
      (2 : ℝ) ^ N * ((N : ℝ) * K * h ^ (2 * α)) := by
    rw [← integral_finsetSum _ (fun σ _ => hS_int σ)]
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n),
        (∑ σ : Fin N → Bool, w ξ * ‖S σ ξ‖ ^ 2) = (2 : ℝ) ^ N * (N : ℝ) * w ξ := by
      intro ξ
      rw [← Finset.mul_sum]
      have hz : ∀ j : Fin N,
          ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ))‖ = 1 := fun j => by
        have heq : 2 * Real.pi * Complex.I * (inner ℝ (p j) ξ : ℂ) =
            ((2 * Real.pi * inner ℝ (p j) ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [rademacher_sq_sum _ hz]
      ring
    simp_rw [hpt, integral_const_mul]
    have h2N_nonneg : 0 ≤ (2 : ℝ) ^ N * (N : ℝ) := by positivity
    calc (2 : ℝ) ^ N * (N : ℝ) * ∫ ξ, w ξ
        ≤ (2 : ℝ) ^ N * (N : ℝ) * (K * h ^ (2 * α)) :=
          mul_le_mul_of_nonneg_left hw_bound h2N_nonneg
      _ = (2 : ℝ) ^ N * ((N : ℝ) * K * h ^ (2 * α)) := by ring
  -- Pigeonhole over σ : Fin N → Bool to find σ₀ with ∫ w * ‖S σ₀‖² ≤ N * K * h^{2α}.
  have hex_σ₀ : ∃ σ₀ : Fin N → Bool, (∫ ξ, w ξ * ‖S σ₀ ξ‖ ^ 2) ≤ (N : ℝ) * K * h ^ (2 * α) := by
    by_contra hall
    simp only [not_exists, not_le] at hall
    have hgt : (2 : ℝ) ^ N * ((N : ℝ) * K * h ^ (2 * α)) <
        ∑ σ : Fin N → Bool, ∫ ξ, w ξ * ‖S σ ξ‖ ^ 2 := by
      have hcard : (Finset.univ : Finset (Fin N → Bool)).Nonempty :=
        ⟨fun _ => true, Finset.mem_univ _⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hcard (fun σ _ => hall σ)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using hlt
    linarith
  obtain ⟨σ₀, hσ₀_le⟩ := hex_σ₀
  -- Define f_σ₀ on ℝⁿ supported on {q j} with values sgn(σ₀ j) * (C / 4 * h^α).
  let amp : ℝ := C / 4 * h ^ α
  have hamp_pos : 0 < amp := by positivity
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    ∑ j : Fin N, if y = q j then sgn (σ₀ j) * amp else 0
  have hf_q : ∀ j : Fin N, f (q j) = sgn (σ₀ j) * amp := fun j => by
    simp only [f]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hq_inj.ne hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hf_p : ∀ j : Fin N, f (p j) = 0 := fun j => by
    simp only [f]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [(hq_ne_p k j).symm]
  have hf_abs : ∀ y ∈ Y, |f y| ≤ amp := fun y hy => by
    simp only [Y, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hf_p j, abs_zero]; exact hamp_pos.le
    · rw [hf_q j, abs_mul, abs_sgn, one_mul, abs_of_pos hamp_pos]
  have hf_holder : OMA.S_mo_362972.HolderNormLe α Y f C := by
    refine ⟨amp, C / 2, hamp_pos.le, by positivity, ?_, hf_abs, ?_⟩
    · have hhα_le1 : h ^ α ≤ 1 := Real.rpow_le_one hh_pos.le hh_lt1.le hα0.le
      dsimp only [amp]; nlinarith
    · intro y hy z hz hyz
      have hnum : |f y - f z| ≤ 2 * amp := by
        calc |f y - f z| ≤ |f y| + |f z| := abs_sub _ _
          _ ≤ amp + amp := add_le_add (hf_abs y hy) (hf_abs z hz)
          _ = 2 * amp := by ring
      have hsep : h ≤ ‖y - z‖ := hY_sep y hy z hz hyz
      have hden : h ^ α ≤ ‖y - z‖ ^ α := Real.rpow_le_rpow hh_pos.le hsep hα0.le
      have hden_pos : 0 < ‖y - z‖ ^ α := lt_of_lt_of_le (by positivity) hden
      rw [div_le_iff₀ hden_pos]
      have : 2 * amp = C / 2 * h ^ α := by dsimp only [amp]; ring
      nlinarith
  -- Apply the assumed extension operator to (Y, f) and invoke the pairing contradiction.
  obtain ⟨u, hu_ext, uhat, huhat_meas, huhat_int, huhat_bound, hu_fourier⟩ :=
    hExt Y hY_sub f hf_holder
  refine pairing_contradiction hα0 hK_nonneg hC hC₁ hh_pos hN_gt e₀ p σ₀ u uhat
    (hS_int σ₀) hσ₀_le ?_ ?_ huhat_meas huhat_int huhat_bound hu_fourier
  · intro j
    have hqjY : q j ∈ Y := Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ j))
    rw [show u (p j + h • e₀) = u (q j) from rfl, hu_ext (q j) hqjY, hf_q j]
  · intro j
    have hpjY : p j ∈ Y := Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ j))
    rw [hu_ext (p j) hpjY, hf_p j]

end OMA.P_mo_362972

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362972.main) := by
  intro hmain
  have hB_open : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := Metric.isOpen_ball
  have hB_ne : (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty :=
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hB_conn : IsConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).isConnected hB_ne
  have hB_bdd : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Metric.isBounded_ball
  obtain ⟨C₁, hC₁, hExt⟩ := hmain 1 le_rfl (1 / 2) (by norm_num) (by norm_num)
    (Metric.ball 0 1) hB_open hB_conn hB_bdd 1 zero_lt_one
  exact OMA.P_mo_362972.no_uniform_extension le_rfl (by norm_num) (by norm_num)
    hB_open hB_ne zero_lt_one hC₁ hExt
