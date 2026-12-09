import OMAStatements.S_mo_496970

/-!
# Proof for MathOverflow 496970

We establish the metric properties of `fourierDist` on `ProbabilityMeasure ℝ` using
boundedness `‖charFun μ t‖ ≤ 1` and uniqueness of characteristic functions
(`Measure.ext_of_charFun`), and prove `fourierDist μ ν ≤ C / n` under `TestBound (C / n) μ ν`
by testing against `f z = Complex.exp (Complex.I * t * z)` on `Metric.ball 0 2`.
-/

open MeasureTheory Complex

namespace OMA.S_mo_496970_Proof

private lemma norm_charFun_le_one' (μ : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t‖ ≤ 1 := by
  rw [charFun_apply_real]
  calc ‖∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂(μ : Measure ℝ)‖
      ≤ ∫ x : ℝ, ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ ∂(μ : Measure ℝ) :=
        norm_integral_le_integral_norm _
    _ = ∫ _x : ℝ, (1 : ℝ) ∂(μ : Measure ℝ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Complex.norm_exp]
        simp
    _ = 1 := by simp

private lemma bddAbove_fourierDist (μ ν : ProbabilityMeasure ℝ) :
    BddAbove (Set.range fun t : ℝ =>
      ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hexp : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  have hnum : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 2 := by
    calc ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖
        ≤ ‖charFun (μ : Measure ℝ) t‖ + ‖charFun (ν : Measure ℝ) t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one' μ t) (norm_charFun_le_one' ν t)
      _ = 2 := by norm_num
  calc ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)
      ≤ 2 / Real.exp (2 * |t|) := div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
    _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp
    _ = 2 := by norm_num

private lemma fourierDist_nonneg (μ ν : ProbabilityMeasure ℝ) :
    0 ≤ OMA.S_mo_496970.fourierDist μ ν := by
  unfold OMA.S_mo_496970.fourierDist
  refine le_trans ?_ (le_ciSup (bddAbove_fourierDist μ ν) 0)
  positivity

end OMA.S_mo_496970_Proof

theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_496970_Proof.fourierDist_nonneg
  · intro μ ν
    constructor
    · intro h0
      have := μ.prop
      have := ν.prop
      apply Subtype.ext
      apply Measure.ext_of_charFun
      ext t
      have hterm : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ /
          Real.exp (2 * |t|) ≤ 0 := by
        have hle := le_ciSup (OMA.S_mo_496970_Proof.bddAbove_fourierDist μ ν) t
        change ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤
          OMA.S_mo_496970.fourierDist μ ν at hle
        linarith
      have hnonneg : 0 ≤ ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ /
          Real.exp (2 * |t|) := by positivity
      have hzero : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ /
          Real.exp (2 * |t|) = 0 := le_antisymm hterm hnonneg
      rw [div_eq_zero_iff] at hzero
      rcases hzero with hn | he
      · exact sub_eq_zero.mp (norm_eq_zero.mp hn)
      · exact absurd he (Real.exp_pos _).ne'
    · intro hEq
      subst hEq
      simp [OMA.S_mo_496970.fourierDist]
  · intro μ ν
    simp [OMA.S_mo_496970.fourierDist, norm_sub_rev]
  · intro μ ν ξ
    unfold OMA.S_mo_496970.fourierDist
    refine ciSup_le fun t => ?_
    have htri : ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ ≤
        ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ +
        ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ := by
      calc ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖
          = ‖(charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t) +
              (charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h1 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤
        ⨆ s : ℝ, ‖charFun (μ : Measure ℝ) s - charFun (ν : Measure ℝ) s‖ / Real.exp (2 * |s|) :=
      le_ciSup (OMA.S_mo_496970_Proof.bddAbove_fourierDist μ ν) t
    have h2 : ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤
        ⨆ s : ℝ, ‖charFun (ν : Measure ℝ) s - charFun (ξ : Measure ℝ) s‖ / Real.exp (2 * |s|) :=
      le_ciSup (OMA.S_mo_496970_Proof.bddAbove_fourierDist ν ξ) t
    calc ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|)
        ≤ (‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ +
            ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖) / Real.exp (2 * |t|) :=
          div_le_div_of_nonneg_right htri (Real.exp_pos _).le
      _ = ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) +
            ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|) :=
          add_div _ _ _
      _ ≤ _ := add_le_add h1 h2
  · intro n C μ ν hn hC _ _ htb
    unfold OMA.S_mo_496970.fourierDist
    refine ciSup_le fun t => ?_
    rw [div_le_iff₀ (Real.exp_pos _)]
    let f : ℂ → ℂ := fun z => Complex.exp (Complex.I * (t : ℂ) * z)
    have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 2) := by
      refine Differentiable.differentiableOn ?_
      exact ((differentiable_const (Complex.I * (t : ℂ))).mul differentiable_id).cexp
    have hf_bd : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ Real.exp (2 * |t|) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have him : |z.im| ≤ 2 := (Complex.abs_im_le_norm z).trans hz.le
      have hre : (Complex.I * (t : ℂ) * z).re ≤ 2 * |t| := by
        have hcalc : (Complex.I * (t : ℂ) * z).re = -t * z.im := by
          simp [mul_assoc]
        rw [hcalc]
        calc -t * z.im ≤ |-t * z.im| := le_abs_self _
          _ = |t| * |z.im| := by rw [abs_mul, abs_neg]
          _ ≤ |t| * 2 := mul_le_mul_of_nonneg_left him (abs_nonneg t)
          _ = 2 * |t| := by ring
      simpa [f, Complex.norm_exp] using Real.exp_le_exp.mpr hre
    have hbound := htb f (Real.exp (2 * |t|)) hf_diff hf_bd
    have hch_eq : ∀ (ρ : ProbabilityMeasure ℝ),
        ∫ x : ℝ, f x ∂(ρ : Measure ℝ) = charFun (ρ : Measure ℝ) t := by
      intro ρ
      rw [charFun_apply_real]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [f, mul_comm, mul_left_comm]
    rwa [hch_eq μ, hch_eq ν] at hbound
