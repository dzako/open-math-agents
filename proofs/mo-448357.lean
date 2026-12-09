import OMAStatements.S_mo_448357

-- Disproof of MathOverflow 448357:
-- Optimal survival time of a 2D runner choosing signs of random unit steps.
-- Shows log(optTime r) grows at least like (1/4) r^2 log(r^2 + 2) - O(1),
-- refuting the O(r^2) upper bound via the greedy inward strategy and an
-- explicit super-Gaussian Lyapunov function in ENNReal lintegral.

namespace MO448357Proof

open MeasureTheory Set Filter Real
open scoped ENNReal BigOperators
open OMA.S_mo_448357

/-! ### Section 1: Uniform angle measure properties and rotation invariance -/

private lemma unifAngle_univ : unifAngle univ = 1 := by
  rw [unifAngle, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico,
    sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [one_div_mul_cancel hpi.ne', ENNReal.ofReal_one]

private instance instIsProbabilityMeasureUnifAngle : IsProbabilityMeasure unifAngle :=
  ⟨unifAngle_univ⟩

private lemma unifAngle_apply (s : Set ℝ) :
    unifAngle s = ENNReal.ofReal (1 / (2 * Real.pi)) * volume (s ∩ Ico 0 (2 * Real.pi)) := by
  rw [unifAngle, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ico]

private lemma lintegral_unifAngle_eq (f : ℝ → ℝ≥0∞) :
    ∫⁻ θ, f θ ∂unifAngle =
      ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ θ in Ico 0 (2 * Real.pi), f θ := by
  rw [unifAngle, lintegral_smul_measure, smul_eq_mul]

private lemma lintegral_Ico_periodic_sub {g : ℝ → ℝ≥0∞}
    (hper : ∀ θ, g (θ + 2 * Real.pi) = g θ) (α : ℝ) :
    ∫⁻ θ in Ico 0 (2 * Real.pi), g (θ - α) = ∫⁻ θ in Ico 0 (2 * Real.pi), g θ := by
  have hper_int : ∀ (k : ℤ) (θ : ℝ), g (θ + (k : ℝ) * (2 * Real.pi)) = g θ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      push_cast at ih ⊢
      have hrew : θ + ((n : ℝ) + 1) * (2 * Real.pi) = (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [hrew, hper, ih]
    | pred n ih =>
      intro θ
      push_cast at ih ⊢
      have hrew : θ + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = θ + (-(n : ℝ)) * (2 * Real.pi) := by ring
      rw [← hper (θ + (-(n : ℝ) - 1) * (2 * Real.pi)), hrew, ih]
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  set k : ℤ := ⌊α / (2 * Real.pi)⌋
  set β : ℝ := α - (k : ℝ) * (2 * Real.pi)
  have hβ0 : 0 ≤ β := by
    have hk : (k : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi).mp hk
    linarith
  have hβ2 : β < 2 * Real.pi := by
    have hk : α / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi).mp hk
    linarith
  have hshift : ∀ θ, g (θ - α) = g (θ - β) := by
    intro θ
    have hrew : θ - α = (θ - β) + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [β, Int.cast_neg]; ring
    rw [hrew, hper_int]
  simp_rw [hshift]
  have hunion1 : Ico 0 (2 * Real.pi) = Ico 0 β ∪ Ico β (2 * Real.pi) :=
    (Ico_union_Ico_eq_Ico hβ0 hβ2.le).symm
  have hdisj1 : Disjoint (Ico 0 β) (Ico β (2 * Real.pi)) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2.1 h1.2)
  have hunion2 : Ico 0 (2 * Real.pi) = Ico 0 (2 * Real.pi - β) ∪ Ico (2 * Real.pi - β) (2 * Real.pi) :=
    (Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have hdisj2 : Disjoint (Ico 0 (2 * Real.pi - β)) (Ico (2 * Real.pi - β) (2 * Real.pi)) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2.1 h1.2)
  have hpart1 : ∫⁻ θ in Ico β (2 * Real.pi), g (θ - β) = ∫⁻ u in Ico 0 (2 * Real.pi - β), g u := by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
    rw [← lintegral_add_right_eq_self (fun u => (Ico β (2 * Real.pi)).indicator (fun θ => g (θ - β)) u) β]
    refine lintegral_congr (fun u => ?_)
    by_cases hu : u ∈ Ico 0 (2 * Real.pi - β)
    · have hu' : u + β ∈ Ico β (2 * Real.pi) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp [hu, hu']
    · have hu' : u + β ∉ Ico β (2 * Real.pi) := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hu, hu']
  have hpart2 : ∫⁻ θ in Ico 0 β, g (θ - β) = ∫⁻ u in Ico (2 * Real.pi - β) (2 * Real.pi), g u := by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
    rw [← lintegral_add_right_eq_self (fun u => (Ico 0 β).indicator (fun θ => g (θ - β)) u) (β - 2 * Real.pi)]
    refine lintegral_congr (fun u => ?_)
    by_cases hu : u ∈ Ico (2 * Real.pi - β) (2 * Real.pi)
    · have hu' : u + (β - 2 * Real.pi) ∈ Ico 0 β := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only [indicator_of_mem hu, indicator_of_mem hu']
      have hrew : u + (β - 2 * Real.pi) - β + 2 * Real.pi = u := by ring
      rw [← hper (u + (β - 2 * Real.pi) - β), hrew]
    · have hu' : u + (β - 2 * Real.pi) ∉ Ico 0 β := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hu, hu']
  conv_lhs => rw [hunion1]
  rw [lintegral_union measurableSet_Ico hdisj1, hpart1, hpart2, add_comm]
  conv_rhs => rw [hunion2]
  rw [lintegral_union measurableSet_Ico hdisj2]

private lemma lintegral_unifAngle_periodic_sub {g : ℝ → ℝ≥0∞}
    (hper : ∀ θ, g (θ + 2 * Real.pi) = g θ) (α : ℝ) :
    ∫⁻ θ, g (θ - α) ∂unifAngle = ∫⁻ θ, g θ ∂unifAngle := by
  rw [lintegral_unifAngle_eq, lintegral_unifAngle_eq, lintegral_Ico_periodic_sub hper α]

/-! ### Section 2: Measure bounds for small |cos θ| zones -/

private lemma unifAngle_abs_cos_lt_le {δ : ℝ} (hδ : 0 ≤ δ) :
    unifAngle {θ : ℝ | |Real.cos θ| < δ} ≤ ENNReal.ofReal δ := by
  rw [unifAngle_apply]
  set I₁ := Icc (Real.pi / 2 - (Real.pi / 2) * δ) (Real.pi / 2 + (Real.pi / 2) * δ)
  set I₂ := Icc (3 * Real.pi / 2 - (Real.pi / 2) * δ) (3 * Real.pi / 2 + (Real.pi / 2) * δ)
  have hsub : {θ : ℝ | |Real.cos θ| < δ} ∩ Ico 0 (2 * Real.pi) ⊆ I₁ ∪ I₂ := by
    rintro θ ⟨hcos, h0, h2pi⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    by_cases hle : θ ≤ Real.pi
    · left
      by_cases hhalf : θ ≤ Real.pi / 2
      · have ht0 : 0 ≤ Real.pi / 2 - θ := by linarith
        have ht1 : Real.pi / 2 - θ ≤ Real.pi / 2 := by linarith
        have hsin : Real.sin (Real.pi / 2 - θ) = |Real.cos θ| := by
          rw [Real.sin_pi_div_two_sub, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hhalf⟩)]
        have hbd := Real.mul_le_sin ht0 ht1
        rw [hsin] at hbd
        have hlt : 2 / Real.pi * (Real.pi / 2 - θ) < δ := lt_of_le_of_lt hbd hcos
        have hdiff : Real.pi / 2 - θ < (Real.pi / 2) * δ := by
          have : Real.pi / 2 * (2 / Real.pi * (Real.pi / 2 - θ)) < Real.pi / 2 * δ :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          have hcancel : Real.pi / 2 * (2 / Real.pi * (Real.pi / 2 - θ)) = Real.pi / 2 - θ := by
            field_simp [hpi.ne']
          linarith
        exact ⟨by linarith, by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2) hδ]⟩
      · push Not at hhalf
        have ht0 : 0 ≤ θ - Real.pi / 2 := by linarith
        have ht1 : θ - Real.pi / 2 ≤ Real.pi / 2 := by linarith
        have hsin : Real.sin (θ - Real.pi / 2) = |Real.cos θ| := by
          have h1 : Real.sin (θ - Real.pi / 2) = -Real.cos θ := by
            rw [← neg_sub, Real.sin_neg, Real.sin_pi_div_two_sub]
          have hneg : Real.cos θ ≤ 0 := by
            have := Real.cos_nonpos_of_pi_div_two_le_of_le hhalf.le (by linarith)
            exact this
          rw [h1, abs_of_nonpos hneg]
        have hbd := Real.mul_le_sin ht0 ht1
        rw [hsin] at hbd
        have hlt : 2 / Real.pi * (θ - Real.pi / 2) < δ := lt_of_le_of_lt hbd hcos
        have hdiff : θ - Real.pi / 2 < (Real.pi / 2) * δ := by
          have : Real.pi / 2 * (2 / Real.pi * (θ - Real.pi / 2)) < Real.pi / 2 * δ :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          have hcancel : Real.pi / 2 * (2 / Real.pi * (θ - Real.pi / 2)) = θ - Real.pi / 2 := by
            field_simp [hpi.ne']
          linarith
        exact ⟨by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2) hδ], by linarith⟩
    · right
      push Not at hle
      by_cases h32 : θ ≤ 3 * Real.pi / 2
      · have ht0 : 0 ≤ 3 * Real.pi / 2 - θ := by linarith
        have ht1 : 3 * Real.pi / 2 - θ ≤ Real.pi / 2 := by linarith
        have hsin : Real.sin (3 * Real.pi / 2 - θ) = |Real.cos θ| := by
          have h1 : Real.sin (3 * Real.pi / 2 - θ) = -Real.cos θ := by
            have : 3 * Real.pi / 2 - θ = (Real.pi / 2 - θ) + Real.pi := by ring
            rw [this, Real.sin_add_pi, Real.sin_pi_div_two_sub]
          have hneg : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
          rw [h1, abs_of_nonpos hneg]
        have hbd := Real.mul_le_sin ht0 ht1
        rw [hsin] at hbd
        have hlt : 2 / Real.pi * (3 * Real.pi / 2 - θ) < δ := lt_of_le_of_lt hbd hcos
        have hdiff : 3 * Real.pi / 2 - θ < (Real.pi / 2) * δ := by
          have : Real.pi / 2 * (2 / Real.pi * (3 * Real.pi / 2 - θ)) < Real.pi / 2 * δ :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          have hcancel : Real.pi / 2 * (2 / Real.pi * (3 * Real.pi / 2 - θ)) = 3 * Real.pi / 2 - θ := by
            field_simp [hpi.ne']
          linarith
        exact ⟨by linarith, by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2) hδ]⟩
      · push Not at h32
        have ht0 : 0 ≤ θ - 3 * Real.pi / 2 := by linarith
        have ht1 : θ - 3 * Real.pi / 2 ≤ Real.pi / 2 := by linarith
        have hsin : Real.sin (θ - 3 * Real.pi / 2) = |Real.cos θ| := by
          have h1 : Real.sin (θ - 3 * Real.pi / 2) = Real.cos θ := by
            have : θ - 3 * Real.pi / 2 = (θ - 2 * Real.pi) + Real.pi / 2 := by ring
            rw [this, Real.sin_add_pi_div_two, Real.cos_sub_two_pi]
          have hpos : 0 ≤ Real.cos θ := by
            rw [← Real.cos_sub_two_pi θ]
            exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          rw [h1, abs_of_nonneg hpos]
        have hbd := Real.mul_le_sin ht0 ht1
        rw [hsin] at hbd
        have hlt : 2 / Real.pi * (θ - 3 * Real.pi / 2) < δ := lt_of_le_of_lt hbd hcos
        have hdiff : θ - 3 * Real.pi / 2 < (Real.pi / 2) * δ := by
          have : Real.pi / 2 * (2 / Real.pi * (θ - 3 * Real.pi / 2)) < Real.pi / 2 * δ :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          have hcancel : Real.pi / 2 * (2 / Real.pi * (θ - 3 * Real.pi / 2)) = θ - 3 * Real.pi / 2 := by
            field_simp [hpi.ne']
          linarith
        exact ⟨by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2) hδ], by linarith⟩
  have hvol : volume ({θ : ℝ | |Real.cos θ| < δ} ∩ Ico 0 (2 * Real.pi)) ≤
      ENNReal.ofReal (2 * Real.pi * δ) := by
    calc
      volume ({θ : ℝ | |Real.cos θ| < δ} ∩ Ico 0 (2 * Real.pi))
          ≤ volume (I₁ ∪ I₂) := measure_mono hsub
      _ ≤ volume I₁ + volume I₂ := measure_union_le I₁ I₂
      _ = ENNReal.ofReal (Real.pi * δ) + ENNReal.ofReal (Real.pi * δ) := by
            rw [Real.volume_Icc, Real.volume_Icc]
            congr 2 <;> ring
      _ = ENNReal.ofReal (2 * Real.pi * δ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  calc
    ENNReal.ofReal (1 / (2 * Real.pi)) * volume ({θ : ℝ | |Real.cos θ| < δ} ∩ Ico 0 (2 * Real.pi))
        ≤ ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal (2 * Real.pi * δ) := by gcongr
    _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
          field_simp [h2pi]

private lemma unifAngle_abs_cos_lt_half :
    unifAngle {θ : ℝ | |Real.cos θ| < 1 / 2} ≤ ENNReal.ofReal (1 / 3) := by
  rw [unifAngle_apply]
  set I₁ := Icc (Real.pi / 3) (2 * Real.pi / 3)
  set I₂ := Icc (4 * Real.pi / 3) (5 * Real.pi / 3)
  have hsub : {θ : ℝ | |Real.cos θ| < 1 / 2} ∩ Ico 0 (2 * Real.pi) ⊆ I₁ ∪ I₂ := by
    rintro θ ⟨hcos, h0, h2pi⟩
    change |Real.cos θ| < 1 / 2 at hcos
    have hpi : 0 < Real.pi := Real.pi_pos
    by_cases h1 : θ < Real.pi / 3
    · exfalso
      have hge : 1 / 2 ≤ Real.cos θ := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h1.le
      have := (abs_lt.mp hcos).2
      linarith
    · push Not at h1
      by_cases h2 : θ ≤ 2 * Real.pi / 3
      · exact Or.inl ⟨h1, h2⟩
      · push Not at h2
        by_cases h3 : θ < 4 * Real.pi / 3
        · exfalso
          by_cases hpi_le : θ ≤ Real.pi
          · have hle : Real.cos θ ≤ -(1 / 2) := by
              have hval : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
                have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
                rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
              rw [← hval]
              exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hpi_le⟩ h2.le
            have := (abs_lt.mp hcos).1
            linarith
          · push Not at hpi_le
            have hle : Real.cos θ ≤ -(1 / 2) := by
              have hsym : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
                rw [Real.cos_two_pi_sub]
              have hval : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
                have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
                rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
              rw [hsym, ← hval]
              exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
            have := (abs_lt.mp hcos).1
            linarith
        · push Not at h3
          by_cases h4 : θ ≤ 5 * Real.pi / 3
          · exact Or.inr ⟨h3, h4⟩
          · push Not at h4
            exfalso
            have hge : 1 / 2 ≤ Real.cos θ := by
              have hsym : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
                rw [Real.cos_two_pi_sub]
              rw [hsym, ← Real.cos_pi_div_three]
              exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
            have := (abs_lt.mp hcos).2
            linarith
  have hvol : volume ({θ : ℝ | |Real.cos θ| < 1 / 2} ∩ Ico 0 (2 * Real.pi)) ≤
      ENNReal.ofReal (2 * Real.pi / 3) := by
    calc
      volume ({θ : ℝ | |Real.cos θ| < 1 / 2} ∩ Ico 0 (2 * Real.pi))
          ≤ volume (I₁ ∪ I₂) := measure_mono hsub
      _ ≤ volume I₁ + volume I₂ := measure_union_le I₁ I₂
      _ = ENNReal.ofReal (Real.pi / 3) + ENNReal.ofReal (Real.pi / 3) := by
            rw [Real.volume_Icc, Real.volume_Icc]
            congr 2 <;> ring
      _ = ENNReal.ofReal (2 * Real.pi / 3) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  calc
    ENNReal.ofReal (1 / (2 * Real.pi)) * volume ({θ : ℝ | |Real.cos θ| < 1 / 2} ∩ Ico 0 (2 * Real.pi))
        ≤ ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal (2 * Real.pi / 3) := by gcongr
    _ = ENNReal.ofReal (1 / 3) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
          field_simp [h2pi]

/-! ### Section 3: Super-Gaussian Lyapunov function and one-step contraction -/

private noncomputable def Phi (u : ℝ) : ℝ :=
  Real.exp ((1 / 4) * u * Real.log (u + 2))

private lemma Phi_pos (u : ℝ) : 0 < Phi u := Real.exp_pos _

private lemma Phi_zero : Phi 0 = 1 := by simp [Phi]

private lemma Phi_mono {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (h : u₁ ≤ u₂) : Phi u₁ ≤ Phi u₂ := by
  refine Real.exp_le_exp.mpr ?_
  have hlog_nonneg : 0 ≤ Real.log (u₁ + 2) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (u₁ + 2) ≤ Real.log (u₂ + 2) := Real.log_le_log (by linarith) (by linarith)
  have h1 : (1 / 4) * u₁ * Real.log (u₁ + 2) ≤ (1 / 4) * u₂ * Real.log (u₁ + 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg
  have h2 : (1 / 4) * u₂ * Real.log (u₁ + 2) ≤ (1 / 4) * u₂ * Real.log (u₂ + 2) :=
    mul_le_mul_of_nonneg_left hlog_le (by linarith)
  exact h1.trans h2

private lemma measurable_Phi : Measurable Phi := by
  unfold Phi
  fun_prop

private lemma Phi_step_up {R : ℝ} (hR : 64 ≤ R) :
    Phi (R ^ 2 + 1) ≤ (2 * Real.sqrt R) * Phi (R ^ 2) := by
  set u := R ^ 2
  have hu : 4096 ≤ u := by simp only [u]; nlinarith
  have hsqrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr (by linarith)
  have hdiv_nonneg : 0 ≤ Phi (u + 1) / Phi u := div_nonneg (Phi_pos _).le (Phi_pos _).le
  have hpow : (Phi (u + 1) / Phi u) ^ 4 ≤ (2 * Real.sqrt R) ^ 4 := by
    have h1 : (Phi (u + 1) / Phi u) ^ 4 =
        Real.exp ((u + 1) * Real.log (u + 3) - u * Real.log (u + 2)) := by
      simp only [Phi, ← Real.exp_sub, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [h1]
    have hlog_diff : Real.log (u + 3) - Real.log (u + 2) ≤ 1 / (u + 2) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < (u + 3) / (u + 2))
      have hrew : (u + 3) / (u + 2) - 1 = 1 / (u + 2) := by
        have hne : u + 2 ≠ 0 := by linarith
        field_simp [hne]; ring
      linarith
    have hexp_le : (u + 1) * Real.log (u + 3) - u * Real.log (u + 2) ≤ Real.log (u + 3) + 1 := by
      have hu_mul : u * (Real.log (u + 3) - Real.log (u + 2)) ≤ u * (1 / (u + 2)) :=
        mul_le_mul_of_nonneg_left hlog_diff (by linarith)
      have hu_le1 : u * (1 / (u + 2)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by linarith)]; linarith
      linarith
    have h2 : Real.exp ((u + 1) * Real.log (u + 3) - u * Real.log (u + 2)) ≤ (u + 3) * Real.exp 1 := by
      calc
        Real.exp ((u + 1) * Real.log (u + 3) - u * Real.log (u + 2))
            ≤ Real.exp (Real.log (u + 3) + 1) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp (Real.log (u + 3)) * Real.exp 1 := Real.exp_add _ _
        _ = (u + 3) * Real.exp 1 := by rw [Real.exp_log (by linarith)]
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h4 : (2 * Real.sqrt R) ^ 4 = 16 * u := by
      have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt (by linarith)
      calc
        (2 * Real.sqrt R) ^ 4 = 16 * (Real.sqrt R ^ 2) ^ 2 := by ring
        _ = 16 * u := by rw [hsq]
    rw [h4]
    nlinarith
  have hle : Phi (u + 1) / Phi u ≤ 2 * Real.sqrt R :=
    (pow_le_pow_iff_left₀ hdiv_nonneg (by positivity) (by norm_num : 4 ≠ 0)).mp hpow
  exact (div_le_iff₀ (Phi_pos u)).mp hle

private lemma Phi_step_down {R u' : ℝ} (hR : 64 ≤ R) (hu'0 : 0 ≤ u') (hu' : u' ≤ R ^ 2 - R + 1) :
    Phi u' ≤ (1 / 16) * Phi (R ^ 2) := by
  set u := R ^ 2
  have hu : 4096 ≤ u := by simp only [u]; nlinarith
  have hlog_ge1 : 1 ≤ Real.log (u + 2) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlog_le : Real.log (u' + 2) ≤ Real.log (u + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hdiff : (1 / 4) * u' * Real.log (u' + 2) ≤ (1 / 4) * u * Real.log (u + 2) - 4 := by
    have h1 : (1 / 4) * u' * Real.log (u' + 2) ≤ (1 / 4) * u' * Real.log (u + 2) :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith)
    have h2 : (1 / 4) * u' * Real.log (u + 2) ≤ (1 / 4) * (u - (R - 1)) * Real.log (u + 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : 4 ≤ (1 / 4) * (R - 1) * Real.log (u + 2) := by nlinarith
    linarith
  have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
    rw [← Real.exp_nat_mul] at h4
    norm_num at h4 ⊢
    exact h4
  have hexp_neg4 : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp4
  calc
    Phi u' ≤ Real.exp ((1 / 4) * u * Real.log (u + 2) - 4) := Real.exp_le_exp.mpr hdiff
    _ = Real.exp ((1 / 4) * u * Real.log (u + 2)) * Real.exp (-4) := by rw [sub_eq_add_neg, Real.exp_add]
    _ = Real.exp (-4) * Phi u := by rw [mul_comm]; rfl
    _ ≤ (1 / 16) * Phi u := mul_le_mul_of_nonneg_right hexp_neg4 (Phi_pos u).le

private lemma exists_polar {x : ℝ × ℝ} (hpos : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) :
    ∃ α₀ : ℝ, x.1 = Real.sqrt (x.1 ^ 2 + x.2 ^ 2) * Real.cos α₀ ∧
              x.2 = Real.sqrt (x.1 ^ 2 + x.2 ^ 2) * Real.sin α₀ := by
  set R := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
  have hR2 : R ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt (by positivity)
  have h1le : |x.1 / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    have : x.1 ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg x.2]
    exact (sq_le_sq.mp this).trans (le_of_eq (abs_of_pos hpos))
  have hbounds := abs_le.mp h1le
  set a := Real.arccos (x.1 / R)
  have hcos_a : Real.cos a = x.1 / R := Real.cos_arccos hbounds.1 hbounds.2
  have hsin_a : Real.sin a = |x.2| / R := by
    rw [Real.sin_arccos]
    have hrew : 1 - (x.1 / R) ^ 2 = (|x.2| / R) ^ 2 := by
      have hne : R ≠ 0 := hpos.ne'
      rw [div_pow, div_pow, sq_abs]
      field_simp [hne]
      linarith
    rw [hrew, Real.sqrt_sq (by positivity)]
  by_cases hx2 : 0 ≤ x.2
  · refine ⟨a, ?_, ?_⟩
    · rw [hcos_a, mul_div_cancel₀ _ hpos.ne']
    · rw [hsin_a, abs_of_nonneg hx2, mul_div_cancel₀ _ hpos.ne']
  · push Not at hx2
    refine ⟨-a, ?_, ?_⟩
    · rw [Real.cos_neg, hcos_a, mul_div_cancel₀ _ hpos.ne']
    · rw [Real.sin_neg, hsin_a, abs_of_neg hx2]
      have hne : R ≠ 0 := hpos.ne'
      field_simp [hne]

private noncomputable def M0 : ℝ := Phi (65 ^ 2)

private lemma M0_pos : 0 < M0 := Phi_pos _

private noncomputable def greedyStep (x : ℝ × ℝ) (θ : ℝ) : ℝ × ℝ :=
  let s : ℝ := if x.1 * Real.cos θ + x.2 * Real.sin θ ≤ 0 then 1 else -1
  (x.1 + s * Real.cos θ, x.2 + s * Real.sin θ)

private lemma greedyStep_normSq (x : ℝ × ℝ) (θ : ℝ) :
    (greedyStep x θ).1 ^ 2 + (greedyStep x θ).2 ^ 2 =
      x.1 ^ 2 + x.2 ^ 2 + 1 - 2 * |x.1 * Real.cos θ + x.2 * Real.sin θ| := by
  simp only [greedyStep]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  split_ifs with h
  · rw [abs_of_nonpos h]
    nlinarith [hsc]
  · push Not at h
    rw [abs_of_pos h]
    nlinarith [hsc]

private lemma one_step_drift (x : ℝ × ℝ) :
    ∫⁻ θ, ENNReal.ofReal (Phi ((greedyStep x θ).1 ^ 2 + (greedyStep x θ).2 ^ 2)) ∂unifAngle ≤
      ENNReal.ofReal (2 / 3) * ENNReal.ofReal (Phi (x.1 ^ 2 + x.2 ^ 2)) + ENNReal.ofReal M0 := by
  set u := x.1 ^ 2 + x.2 ^ 2
  set R := Real.sqrt u
  have hu0 : 0 ≤ u := by positivity
  have hR2 : R ^ 2 = u := Real.sq_sqrt hu0
  by_cases hR : 64 ≤ R
  · have hRpos : 0 < R := by linarith
    obtain ⟨α₀, hx1, hx2⟩ := exists_polar hRpos
    have hx1' : x.1 = R * Real.cos α₀ := hx1
    have hx2' : x.2 = R * Real.sin α₀ := hx2
    have hdot : ∀ θ, x.1 * Real.cos θ + x.2 * Real.sin θ = R * Real.cos (θ - α₀) := by
      intro θ
      calc
        x.1 * Real.cos θ + x.2 * Real.sin θ
            = (R * Real.cos α₀) * Real.cos θ + (R * Real.sin α₀) * Real.sin θ := by rw [hx1', hx2']
        _ = R * Real.cos (θ - α₀) := by rw [Real.cos_sub]; ring
    have hnorm : ∀ θ, (greedyStep x θ).1 ^ 2 + (greedyStep x θ).2 ^ 2 =
        R ^ 2 + 1 - 2 * R * |Real.cos (θ - α₀)| := by
      intro θ
      rw [greedyStep_normSq, hR2, hdot, abs_mul, abs_of_pos hRpos]
      ring
    simp_rw [hnorm]
    set g : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal (Phi (R ^ 2 + 1 - 2 * R * |Real.cos θ|))
    have hper : ∀ θ, g (θ + 2 * Real.pi) = g θ := by
      intro θ; simp only [g, Real.cos_add_two_pi]
    change ∫⁻ θ, g (θ - α₀) ∂unifAngle ≤ _
    rw [lintegral_unifAngle_periodic_sub hper α₀]
    set S₁ : Set ℝ := {θ : ℝ | |Real.cos θ| < 1 / (2 * R)}
    set S₂ : Set ℝ := {θ : ℝ | |Real.cos θ| < 1 / 2}
    have hS₁ : MeasurableSet S₁ := measurableSet_lt (Real.measurable_cos.abs) measurable_const
    have hS₂ : MeasurableSet S₂ := measurableSet_lt (Real.measurable_cos.abs) measurable_const
    set c₁ : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.sqrt R) * Phi u)
    set c₂ : ℝ≥0∞ := ENNReal.ofReal (Phi u)
    set c₃ : ℝ≥0∞ := ENNReal.ofReal ((1 / 16) * Phi u)
    have hPhi_pos : 0 < Phi u := Phi_pos u
    have hpt : ∀ θ, g θ ≤ S₁.indicator (fun _ => c₁) θ + S₂.indicator (fun _ => c₂) θ + c₃ := by
      intro θ
      have hu'0 : 0 ≤ R ^ 2 + 1 - 2 * R * |Real.cos θ| := by
        have h1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        nlinarith
      by_cases h1 : θ ∈ S₁
      · have hle : Phi (R ^ 2 + 1 - 2 * R * |Real.cos θ|) ≤ (2 * Real.sqrt R) * Phi u := by
          have hstep : R ^ 2 + 1 - 2 * R * |Real.cos θ| ≤ R ^ 2 + 1 := by
            nlinarith [abs_nonneg (Real.cos θ)]
          exact (Phi_mono hu'0 hstep).trans (hR2 ▸ Phi_step_up hR)
        calc
          g θ ≤ c₁ := ENNReal.ofReal_le_ofReal hle
          _ = S₁.indicator (fun _ => c₁) θ := (indicator_of_mem h1 (fun _ => c₁)).symm
          _ ≤ S₁.indicator (fun _ => c₁) θ + S₂.indicator (fun _ => c₂) θ + c₃ := by
                exact le_trans le_self_add le_self_add
      · by_cases h2 : θ ∈ S₂
        · have hge : 1 / (2 * R) ≤ |Real.cos θ| := not_lt.mp h1
          have hstep : R ^ 2 + 1 - 2 * R * |Real.cos θ| ≤ u := by
            have hmul : 1 ≤ 2 * R * |Real.cos θ| := by
              have := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 2 * R)
              rwa [mul_one_div_cancel (by positivity : 2 * R ≠ 0)] at this
            linarith
          have hle : Phi (R ^ 2 + 1 - 2 * R * |Real.cos θ|) ≤ Phi u := Phi_mono hu'0 hstep
          calc
            g θ ≤ c₂ := ENNReal.ofReal_le_ofReal hle
            _ = S₂.indicator (fun _ => c₂) θ := (indicator_of_mem h2 (fun _ => c₂)).symm
            _ ≤ S₁.indicator (fun _ => c₁) θ + S₂.indicator (fun _ => c₂) θ + c₃ := by
                  exact le_trans le_add_self le_self_add
        · have hge : 1 / 2 ≤ |Real.cos θ| := not_lt.mp h2
          have hstep : R ^ 2 + 1 - 2 * R * |Real.cos θ| ≤ R ^ 2 - R + 1 := by nlinarith
          have hle : Phi (R ^ 2 + 1 - 2 * R * |Real.cos θ|) ≤ (1 / 16) * Phi u :=
            hR2 ▸ Phi_step_down hR hu'0 hstep
          calc
            g θ ≤ c₃ := ENNReal.ofReal_le_ofReal hle
            _ ≤ S₁.indicator (fun _ => c₁) θ + S₂.indicator (fun _ => c₂) θ + c₃ := le_add_self
    have hm₁ : Measurable (S₁.indicator (fun _ => c₁)) := measurable_const.indicator hS₁
    have hm₂ : Measurable (S₂.indicator (fun _ => c₂)) := measurable_const.indicator hS₂
    have hm12 : Measurable (fun θ => S₁.indicator (fun _ => c₁) θ + S₂.indicator (fun _ => c₂) θ) :=
      hm₁.add hm₂
    have hint_le : ∫⁻ θ, g θ ∂unifAngle ≤ c₁ * unifAngle S₁ + c₂ * unifAngle S₂ + c₃ := by
      calc
        ∫⁻ θ, g θ ∂unifAngle
            ≤ ∫⁻ θ, (S₁.indicator (fun _ => c₁) θ + S₂.indicator (fun _ => c₂) θ + c₃) ∂unifAngle :=
              lintegral_mono hpt
        _ = (∫⁻ θ, S₁.indicator (fun _ => c₁) θ ∂unifAngle +
              ∫⁻ θ, S₂.indicator (fun _ => c₂) θ ∂unifAngle) +
              ∫⁻ _θ, c₃ ∂unifAngle := by
              rw [lintegral_add_left hm12, lintegral_add_left hm₁]
        _ = c₁ * unifAngle S₁ + c₂ * unifAngle S₂ + c₃ := by
              rw [lintegral_indicator_const hS₁, lintegral_indicator_const hS₂,
                lintegral_const, unifAngle_univ, mul_one]
    have hterm1 : c₁ * unifAngle S₁ ≤ ENNReal.ofReal ((1 / 8) * Phi u) := by
      calc
        c₁ * unifAngle S₁ ≤ c₁ * ENNReal.ofReal (1 / (2 * R)) := by
          have hS1_le := unifAngle_abs_cos_lt_le (by positivity : (0 : ℝ) ≤ 1 / (2 * R))
          gcongr
        _ = ENNReal.ofReal (((2 * Real.sqrt R) * Phi u) * (1 / (2 * R))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((1 / 8) * Phi u) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hsq8 : (8 : ℝ) ≤ Real.sqrt R := by
                rw [show (8 : ℝ) = Real.sqrt 64 by norm_num]
                exact Real.sqrt_le_sqrt hR
              have hrew : (2 * Real.sqrt R) * Phi u * (1 / (2 * R)) =
                  (1 / Real.sqrt R) * Phi u := by
                have hsr : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
                calc
                  (2 * Real.sqrt R) * Phi u * (1 / (2 * R))
                      = (2 * Real.sqrt R) * Phi u * (1 / (2 * (Real.sqrt R * Real.sqrt R))) := by
                          rw [Real.mul_self_sqrt hRpos.le]
                  _ = (1 / Real.sqrt R) * Phi u := by field_simp [hsr]
              rw [hrew]
              have hinv : 1 / Real.sqrt R ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hsq8
              exact mul_le_mul_of_nonneg_right hinv hPhi_pos.le
    have hterm2 : c₂ * unifAngle S₂ ≤ ENNReal.ofReal ((1 / 3) * Phi u) := by
      calc
        c₂ * unifAngle S₂ ≤ c₂ * ENNReal.ofReal (1 / 3) := by
          have hS2_le := unifAngle_abs_cos_lt_half
          gcongr
        _ = ENNReal.ofReal ((1 / 3) * Phi u) := by
              rw [← ENNReal.ofReal_mul hPhi_pos.le, mul_comm]
    have hsum : c₁ * unifAngle S₁ + c₂ * unifAngle S₂ + c₃ ≤
        ENNReal.ofReal (2 / 3) * ENNReal.ofReal (Phi u) := by
      calc
        c₁ * unifAngle S₁ + c₂ * unifAngle S₂ + c₃
            ≤ ENNReal.ofReal ((1 / 8) * Phi u) + ENNReal.ofReal ((1 / 3) * Phi u) +
                ENNReal.ofReal ((1 / 16) * Phi u) := by gcongr
        _ = ENNReal.ofReal (((1 / 8) + (1 / 3) + (1 / 16)) * Phi u) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
        _ ≤ ENNReal.ofReal ((2 / 3) * Phi u) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hP := (Phi_pos u).le
              linarith
        _ = ENNReal.ofReal (2 / 3) * ENNReal.ofReal (Phi u) :=
              ENNReal.ofReal_mul (by norm_num)
    exact (hint_le.trans hsum).trans le_self_add
  · push Not at hR
    have hpt : ∀ θ, ENNReal.ofReal (Phi ((greedyStep x θ).1 ^ 2 + (greedyStep x θ).2 ^ 2)) ≤
        ENNReal.ofReal M0 := by
      intro θ
      refine ENNReal.ofReal_le_ofReal (Phi_mono (by positivity) ?_)
      rw [greedyStep_normSq]
      have hu_lt : u < 64 ^ 2 := by
        rw [← hR2]
        exact pow_lt_pow_left₀ hR (Real.sqrt_nonneg _) (by norm_num)
      have habs : 0 ≤ |x.1 * Real.cos θ + x.2 * Real.sin θ| := abs_nonneg _
      linarith
    calc
      ∫⁻ θ, ENNReal.ofReal (Phi ((greedyStep x θ).1 ^ 2 + (greedyStep x θ).2 ^ 2)) ∂unifAngle
          ≤ ∫⁻ _θ, ENNReal.ofReal M0 ∂unifAngle := lintegral_mono hpt
      _ = ENNReal.ofReal M0 := by rw [lintegral_const, unifAngle_univ, mul_one]
      _ ≤ ENNReal.ofReal (2 / 3) * ENNReal.ofReal (Phi u) + ENNReal.ofReal M0 := le_add_self

/-! ### Section 4: Greedy Strategy, Fubini Lyapunov Bound, and Markov Union Bound -/

private noncomputable def greedyPos : (k : ℕ) → (Fin k → ℝ) → ℝ × ℝ
  | 0, _ => (0, 0)
  | k + 1, θ => greedyStep (greedyPos k (fun i => θ i.castSucc)) (θ (Fin.last k))

private lemma measurable_greedyStep : Measurable (fun p : (ℝ × ℝ) × ℝ => greedyStep p.1 p.2) := by
  unfold greedyStep
  have hdot : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1 * Real.cos p.2 + p.1.2 * Real.sin p.2) := by
    fun_prop
  have hcond : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.1 * Real.cos p.2 + p.1.2 * Real.sin p.2 ≤ 0} :=
    measurableSet_le hdot measurable_const
  have hs : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      if p.1.1 * Real.cos p.2 + p.1.2 * Real.sin p.2 ≤ 0 then (1 : ℝ) else -1) :=
    Measurable.ite hcond measurable_const measurable_const
  exact Measurable.prodMk
    ((measurable_fst.comp measurable_fst).add (hs.mul (Real.measurable_cos.comp measurable_snd)))
    ((measurable_snd.comp measurable_fst).add (hs.mul (Real.measurable_sin.comp measurable_snd)))

private lemma measurable_greedyPos : ∀ k : ℕ, Measurable (greedyPos k)
  | 0 => measurable_const
  | k + 1 => by
    have hprev : Measurable (fun θ : Fin (k + 1) → ℝ => greedyPos k (fun i => θ i.castSucc)) :=
      (measurable_greedyPos k).comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.castSucc))
    have hlast : Measurable (fun θ : Fin (k + 1) → ℝ => θ (Fin.last k)) :=
      measurable_pi_apply (Fin.last k)
    exact measurable_greedyStep.comp (hprev.prodMk hlast)

open scoped Classical in
private noncomputable def greedyStrategy : Strategy where
  choice k θ :=
    let x := greedyPos k (fun i => θ i.castSucc)
    decide (x.1 * Real.cos (θ (Fin.last k)) + x.2 * Real.sin (θ (Fin.last k)) ≤ 0)
  meas k := by
    have hprev : Measurable (fun θ : Fin (k + 1) → ℝ => greedyPos k (fun i => θ i.castSucc)) :=
      (measurable_greedyPos k).comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.castSucc))
    have hlast : Measurable (fun θ : Fin (k + 1) → ℝ => θ (Fin.last k)) :=
      measurable_pi_apply (Fin.last k)
    have hdot : Measurable (fun θ : Fin (k + 1) → ℝ =>
        (greedyPos k (fun i => θ i.castSucc)).1 * Real.cos (θ (Fin.last k)) +
        (greedyPos k (fun i => θ i.castSucc)).2 * Real.sin (θ (Fin.last k))) := by
      exact ((measurable_fst.comp hprev).mul (Real.measurable_cos.comp hlast)).add
        ((measurable_snd.comp hprev).mul (Real.measurable_sin.comp hlast))
    have hset : MeasurableSet {θ : Fin (k + 1) → ℝ |
        (greedyPos k (fun i => θ i.castSucc)).1 * Real.cos (θ (Fin.last k)) +
        (greedyPos k (fun i => θ i.castSucc)).2 * Real.sin (θ (Fin.last k)) ≤ 0} :=
      measurableSet_le hdot measurable_const
    have heq : (fun θ : Fin (k + 1) → ℝ =>
        decide ((greedyPos k (fun i => θ i.castSucc)).1 * Real.cos (θ (Fin.last k)) +
          (greedyPos k (fun i => θ i.castSucc)).2 * Real.sin (θ (Fin.last k)) ≤ 0)) =
        fun θ => if (greedyPos k (fun i => θ i.castSucc)).1 * Real.cos (θ (Fin.last k)) +
          (greedyPos k (fun i => θ i.castSucc)).2 * Real.sin (θ (Fin.last k)) ≤ 0 then true else false := by
      ext θ; by_cases h : (greedyPos k (fun i => θ i.castSucc)).1 * Real.cos (θ (Fin.last k)) +
          (greedyPos k (fun i => θ i.castSucc)).2 * Real.sin (θ (Fin.last k)) ≤ 0 <;> simp [h]
    rw [heq]
    exact Measurable.ite hset measurable_const measurable_const

private lemma pos_greedyStrategy (θ : ℕ → ℝ) :
    ∀ k : ℕ, pos greedyStrategy θ k = greedyPos k (fun i => θ i)
  | 0 => rfl
  | k + 1 => by
    rw [pos, pos_greedyStrategy θ k]
    simp only [greedyPos, greedyStrategy, greedyStep]
    have hcast : (fun i : Fin k => θ (i.castSucc : Fin (k + 1))) = fun i : Fin k => θ i := rfl
    have hlast : θ ((Fin.last k : Fin (k + 1)) : ℕ) = θ k := rfl
    simp only [hcast, hlast, decide_eq_true_eq]

private noncomputable def prodUnif (t : ℕ) : Measure (Fin t → ℝ) :=
  Measure.pi fun _ : Fin t => unifAngle

private instance (t : ℕ) : IsProbabilityMeasure (prodUnif t) := by
  unfold prodUnif
  infer_instance

private lemma prodUnif_univ (t : ℕ) : prodUnif t univ = 1 := by
  simp [prodUnif]

private lemma measurable_Phi_greedyPos (k : ℕ) :
    Measurable (fun θ : Fin k → ℝ =>
      ENNReal.ofReal (Phi ((greedyPos k θ).1 ^ 2 + (greedyPos k θ).2 ^ 2))) := by
  have hm := measurable_greedyPos k
  have hnorm : Measurable (fun θ : Fin k → ℝ => (greedyPos k θ).1 ^ 2 + (greedyPos k θ).2 ^ 2) :=
    ((measurable_fst.comp hm).pow_const 2).add ((measurable_snd.comp hm).pow_const 2)
  exact ENNReal.measurable_ofReal.comp (measurable_Phi.comp hnorm)

private lemma lintegral_Phi_bound :
    ∀ k : ℕ, ∫⁻ θ, ENNReal.ofReal (Phi ((greedyPos k θ).1 ^ 2 + (greedyPos k θ).2 ^ 2)) ∂(prodUnif k) ≤
      ENNReal.ofReal (3 * M0)
  | 0 => by
    have hM0_ge1 : 1 ≤ M0 := by
      rw [← Phi_zero]
      exact Phi_mono le_rfl (by norm_num)
    simp only [greedyPos, zero_pow (by norm_num : 2 ≠ 0), add_zero, Phi_zero]
    rw [lintegral_const, prodUnif_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  | k + 1 => by
    have ih := lintegral_Phi_bound k
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
    have hmp : MeasurePreserving e (prodUnif (k + 1)) (unifAngle.prod (prodUnif k)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ => unifAngle) (Fin.last k)
    have hmp_symm : MeasurePreserving e.symm (unifAngle.prod (prodUnif k)) (prodUnif (k + 1)) :=
      hmp.symm
    set F : (Fin (k + 1) → ℝ) → ℝ≥0∞ :=
      fun θ => ENNReal.ofReal (Phi ((greedyPos (k + 1) θ).1 ^ 2 + (greedyPos (k + 1) θ).2 ^ 2))
    have hF_meas : Measurable F := measurable_Phi_greedyPos (k + 1)
    have hcomp : ∫⁻ θ, F θ ∂(prodUnif (k + 1)) =
        ∫⁻ p, F (e.symm p) ∂(unifAngle.prod (prodUnif k)) :=
      (hmp_symm.lintegral_comp hF_meas).symm
    have hsymm_eq : ∀ (α : ℝ) (φ : Fin k → ℝ),
        F (e.symm (α, φ)) =
          ENNReal.ofReal (Phi ((greedyStep (greedyPos k φ) α).1 ^ 2 + (greedyStep (greedyPos k φ) α).2 ^ 2)) := by
      intro α φ
      have hpair : e (e.symm (α, φ)) = (α, φ) := e.apply_symm_apply (α, φ)
      have h1 : (fun i : Fin k => e.symm (α, φ) i.castSucc) = φ := by
        have h1' : (fun i : Fin k => e.symm (α, φ) ((Fin.last k).succAbove i)) = φ :=
          congrArg Prod.snd hpair
        ext i
        have hi : (Fin.last k).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
        rw [← hi]
        exact congrFun h1' i
      have h2 : e.symm (α, φ) (Fin.last k) = α := congrArg Prod.fst hpair
      simp only [F, greedyPos, h1, h2]
    have hFub : ∫⁻ p, F (e.symm p) ∂(unifAngle.prod (prodUnif k)) =
        ∫⁻ φ, (∫⁻ α, F (e.symm (α, φ)) ∂unifAngle) ∂(prodUnif k) :=
      lintegral_prod_symm (fun p => F (e.symm p)) (hF_meas.comp e.symm.measurable).aemeasurable
    rw [hcomp, hFub]
    have hM0 : 0 < M0 := M0_pos
    calc
      ∫⁻ φ, (∫⁻ α, F (e.symm (α, φ)) ∂unifAngle) ∂(prodUnif k)
          = ∫⁻ φ, (∫⁻ α, ENNReal.ofReal (Phi ((greedyStep (greedyPos k φ) α).1 ^ 2 +
              (greedyStep (greedyPos k φ) α).2 ^ 2)) ∂unifAngle) ∂(prodUnif k) := by
            refine lintegral_congr (fun φ => lintegral_congr (fun α => hsymm_eq α φ))
      _ ≤ ∫⁻ φ, (ENNReal.ofReal (2 / 3) *
            ENNReal.ofReal (Phi ((greedyPos k φ).1 ^ 2 + (greedyPos k φ).2 ^ 2)) +
            ENNReal.ofReal M0) ∂(prodUnif k) :=
          lintegral_mono (fun φ => one_step_drift (greedyPos k φ))
      _ = ENNReal.ofReal (2 / 3) *
            (∫⁻ φ, ENNReal.ofReal (Phi ((greedyPos k φ).1 ^ 2 + (greedyPos k φ).2 ^ 2)) ∂(prodUnif k)) +
            ENNReal.ofReal M0 := by
          rw [lintegral_add_left ((measurable_Phi_greedyPos k).const_mul _),
            lintegral_const_mul _ (measurable_Phi_greedyPos k),
            lintegral_const, prodUnif_univ, mul_one]
      _ ≤ ENNReal.ofReal (2 / 3) * ENNReal.ofReal (3 * M0) + ENNReal.ofReal M0 := by gcongr
      _ = ENNReal.ofReal (3 * M0) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) hM0.le]
          congr 1; ring

private lemma prodUnif_prefix_proj {k t : ℕ} (hkt : k ≤ t) {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    prodUnif t {θ : Fin t → ℝ | (fun i : Fin k => θ ⟨i.1, lt_of_lt_of_le i.2 hkt⟩) ∈ A} =
      prodUnif k A := by
  induction t with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hkt
    subst hk0
    congr 1
  | succ t ih =>
    rcases eq_or_lt_of_le hkt with rfl | hlt
    · congr 1
    · have hle : k ≤ t := Nat.lt_succ_iff.mp hlt
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => ℝ) (Fin.last t)
      have hmp : MeasurePreserving e (prodUnif (t + 1)) (unifAngle.prod (prodUnif t)) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ => unifAngle) (Fin.last t)
      set B : Set (Fin t → ℝ) := {φ : Fin t → ℝ | (fun i : Fin k => φ ⟨i.1, lt_of_lt_of_le i.2 hle⟩) ∈ A}
      have hB : MeasurableSet B :=
        hA.preimage (measurable_pi_lambda _ (fun i =>
          measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 hle⟩ : Fin t)))
      have hpre : e ⁻¹' (univ ×ˢ B) =
          {θ : Fin (t + 1) → ℝ | (fun i : Fin k => θ ⟨i.1, lt_of_lt_of_le i.2 hkt⟩) ∈ A} := by
        ext θ
        simp only [mem_preimage, mem_prod, mem_univ, true_and, B]
        have hfun : (fun i : Fin k => (e θ).2 ⟨i.1, lt_of_lt_of_le i.2 hle⟩) =
            (fun i : Fin k => θ ⟨i.1, lt_of_lt_of_le i.2 hkt⟩) := by
          ext i
          change θ ((Fin.last t).succAbove ⟨i.1, lt_of_lt_of_le i.2 hle⟩) = _
          rw [Fin.succAbove_last]
          rfl
        change (fun i : Fin k => (e θ).2 ⟨i.1, lt_of_lt_of_le i.2 hle⟩) ∈ A ↔ _
        rw [hfun]
        rfl
      rw [← hpre, hmp.measure_preimage (MeasurableSet.univ.prod hB).nullMeasurableSet,
        Measure.prod_prod, unifAngle_univ, one_mul]
      exact ih hle

private lemma greedy_survives_prob {r : ℝ} (_hr : 0 < r) {t : ℕ}
    (ht : ((t + 1 : ℕ) : ℝ) * (6 * M0) ≤ Phi (r ^ 2)) :
    ENNReal.ofReal (1 / 2) ≤ prodUnif t {θ | Survives greedyStrategy r t θ} := by
  set S := {θ : Fin t → ℝ | Survives greedyStrategy r t θ}
  let badAt (k : ℕ) (hk : k ≤ t) : Set (Fin t → ℝ) :=
    {θ : Fin t → ℝ |
      ENNReal.ofReal (Phi (r ^ 2)) ≤
        ENNReal.ofReal (Phi ((greedyPos k (fun i => θ ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).1 ^ 2 +
          (greedyPos k (fun i => θ ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).2 ^ 2))}
  have hS_compl_sub : Sᶜ ⊆ ⋃ k : Fin (t + 1), badAt k.1 (Nat.lt_succ_iff.mp k.2) := by
    intro θ hθ
    change ¬ Survives greedyStrategy r t θ at hθ
    simp only [Survives, not_forall, not_lt] at hθ
    rcases hθ with ⟨k, hkt, hge⟩
    refine mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hkt⟩, ?_⟩
    change ENNReal.ofReal (Phi (r ^ 2)) ≤ _
    have hpos_eq : pos greedyStrategy (fun j => if h : j < t then θ ⟨j, h⟩ else 0) k =
        greedyPos k (fun i => θ ⟨i.1, lt_of_lt_of_le i.2 hkt⟩) := by
      rw [pos_greedyStrategy]
      congr 1
      ext i
      have hi : i.1 < t := lt_of_lt_of_le i.2 hkt
      simp [hi]
    rw [← hpos_eq]
    exact ENNReal.ofReal_le_ofReal (Phi_mono (sq_nonneg r) hge)
  have hS_meas : MeasurableSet S := by
    have hEq : S = ⋂ k : Fin (t + 1),
        {θ : Fin t → ℝ |
          (greedyPos k.1 (fun i => θ ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp k.2)⟩)).1 ^ 2 +
          (greedyPos k.1 (fun i => θ ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp k.2)⟩)).2 ^ 2 < r ^ 2} := by
      ext θ
      simp only [S, mem_iInter]
      change Survives greedyStrategy r t θ ↔ _
      simp only [Survives]
      constructor
      · intro h k
        have hkt : k.1 ≤ t := Nat.lt_succ_iff.mp k.2
        have hpos_eq : pos greedyStrategy (fun j => if h : j < t then θ ⟨j, h⟩ else 0) k.1 =
            greedyPos k.1 (fun i => θ ⟨i.1, lt_of_lt_of_le i.2 hkt⟩) := by
          rw [pos_greedyStrategy]; congr 1; ext i; simp [lt_of_lt_of_le i.2 hkt]
        change _ < r ^ 2
        rw [← hpos_eq]
        exact h k.1 hkt
      · intro h k hkt
        have hpos_eq : pos greedyStrategy (fun j => if h : j < t then θ ⟨j, h⟩ else 0) k =
            greedyPos k (fun i => θ ⟨i.1, lt_of_lt_of_le i.2 hkt⟩) := by
          rw [pos_greedyStrategy]; congr 1; ext i; simp [lt_of_lt_of_le i.2 hkt]
        rw [hpos_eq]
        exact h ⟨k, Nat.lt_succ_of_le hkt⟩
    rw [hEq]
    refine MeasurableSet.iInter (fun k => ?_)
    have hkt : k.1 ≤ t := Nat.lt_succ_iff.mp k.2
    have hproj : Measurable (fun θ : Fin t → ℝ => (fun i : Fin k.1 => θ ⟨i.1, lt_of_lt_of_le i.2 hkt⟩)) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 hkt⟩ : Fin t))
    have hposm := (measurable_greedyPos k.1).comp hproj
    exact measurableSet_lt (((measurable_fst.comp hposm).pow_const 2).add ((measurable_snd.comp hposm).pow_const 2))
      measurable_const
  have hbad_each : ∀ k : Fin (t + 1),
      prodUnif t (badAt k.1 (Nat.lt_succ_iff.mp k.2)) ≤
        ENNReal.ofReal (3 * M0 / Phi (r ^ 2)) := by
    intro k
    have hkt : k.1 ≤ t := Nat.lt_succ_iff.mp k.2
    set Ak : Set (Fin k.1 → ℝ) :=
      {φ | ENNReal.ofReal (Phi (r ^ 2)) ≤
        ENNReal.ofReal (Phi ((greedyPos k.1 φ).1 ^ 2 + (greedyPos k.1 φ).2 ^ 2))}
    have hAk_meas : MeasurableSet Ak := measurableSet_le measurable_const (measurable_Phi_greedyPos k.1)
    have hproj_eq : prodUnif t (badAt k.1 hkt) = prodUnif k.1 Ak :=
      prodUnif_prefix_proj hkt hAk_meas
    rw [hproj_eq]
    have hmarkov := mul_meas_ge_le_lintegral (μ := prodUnif k.1) (measurable_Phi_greedyPos k.1) (ENNReal.ofReal (Phi (r ^ 2)))
    have hbd := hmarkov.trans (lintegral_Phi_bound k.1)
    have hPhi_ne0 : ENNReal.ofReal (Phi (r ^ 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Phi_pos (r ^ 2))).ne'
    have hPhi_netop : ENNReal.ofReal (Phi (r ^ 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hbd' : prodUnif k.1 Ak * ENNReal.ofReal (Phi (r ^ 2)) ≤ ENNReal.ofReal (3 * M0) := by
      rw [mul_comm]
      exact hbd
    have hdiv : prodUnif k.1 Ak ≤ ENNReal.ofReal (3 * M0) / ENNReal.ofReal (Phi (r ^ 2)) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hPhi_ne0) (Or.inl hPhi_netop)).mpr hbd'
    refine hdiv.trans ?_
    rw [ENNReal.ofReal_div_of_pos (Phi_pos (r ^ 2))]
  have hbad_sum : prodUnif t Sᶜ ≤ ENNReal.ofReal (1 / 2) := by
    calc
      prodUnif t Sᶜ
          ≤ prodUnif t (⋃ k : Fin (t + 1), badAt k.1 (Nat.lt_succ_iff.mp k.2)) :=
            measure_mono hS_compl_sub
      _ ≤ ∑ k : Fin (t + 1), prodUnif t (badAt k.1 (Nat.lt_succ_iff.mp k.2)) :=
            measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : Fin (t + 1), ENNReal.ofReal (3 * M0 / Phi (r ^ 2)) :=
            Finset.sum_le_sum (fun k _ => hbad_each k)
      _ = ((t + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * M0 / Phi (r ^ 2)) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = ENNReal.ofReal (((t + 1 : ℕ) : ℝ) * (3 * M0 / Phi (r ^ 2))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (1 / 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hPhi : 0 < Phi (r ^ 2) := Phi_pos (r ^ 2)
            rw [mul_div_assoc', div_le_iff₀ hPhi]
            linarith
  have hadd : prodUnif t S + prodUnif t Sᶜ = 1 := by
    rw [measure_add_measure_compl hS_meas, prodUnif_univ]
  have h1 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hle : ENNReal.ofReal (1 / 2) + prodUnif t Sᶜ ≤ prodUnif t S + prodUnif t Sᶜ := by
    rw [hadd]
    calc
      ENNReal.ofReal (1 / 2) + prodUnif t Sᶜ
          ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by gcongr
      _ = 1 := h1
  exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbad_sum)).mp hle

private lemma expectedExit_greedy_lower {r : ℝ} (hr : 0 < r) (hbig : 12 * M0 ≤ Phi (r ^ 2)) :
    ENNReal.ofReal (Phi (r ^ 2) / (24 * M0)) ≤ expectedExit greedyStrategy r := by
  have hM0 : 0 < M0 := M0_pos
  have hPhi : 0 < Phi (r ^ 2) := Phi_pos (r ^ 2)
  set T : ℕ := Nat.floor (Phi (r ^ 2) / (6 * M0))
  have hT_gt : Phi (r ^ 2) / (6 * M0) - 1 < (T : ℝ) := by
    have := Nat.lt_floor_add_one (Phi (r ^ 2) / (6 * M0))
    linarith
  have hsum_le : ∑ t ∈ Finset.range T, ENNReal.ofReal (1 / 2) ≤ expectedExit greedyStrategy r := by
    calc
      ∑ t ∈ Finset.range T, ENNReal.ofReal (1 / 2)
          ≤ ∑ t ∈ Finset.range T, prodUnif t {θ | Survives greedyStrategy r t θ} := by
            refine Finset.sum_le_sum (fun t ht => ?_)
            have ht_lt : t < T := Finset.mem_range.mp ht
            have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht_lt
            have hT_le : (T : ℝ) ≤ Phi (r ^ 2) / (6 * M0) :=
              Nat.floor_le (div_nonneg hPhi.le (by positivity))
            have hcond : ((t + 1 : ℕ) : ℝ) * (6 * M0) ≤ Phi (r ^ 2) := by
              have := le_trans ht1_le hT_le
              exact (le_div_iff₀ (by positivity : 0 < 6 * M0)).mp this
            exact greedy_survives_prob hr hcond
      _ ≤ ∑' t : ℕ, prodUnif t {θ | Survives greedyStrategy r t θ} :=
            ENNReal.sum_le_tsum (Finset.range T)
      _ = expectedExit greedyStrategy r := rfl
  refine le_trans ?_ hsum_le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hhalf : Phi (r ^ 2) / (12 * M0) ≤ Phi (r ^ 2) / (6 * M0) - 1 := by
    have h1 : 1 ≤ Phi (r ^ 2) / (12 * M0) := (one_le_div (by positivity)).mpr hbig
    have h2 : Phi (r ^ 2) / (6 * M0) = 2 * (Phi (r ^ 2) / (12 * M0)) := by ring
    linarith
  have h24 : Phi (r ^ 2) / (24 * M0) = (Phi (r ^ 2) / (12 * M0)) * (1 / 2) := by ring
  linarith

/-! ### Section 5: Assemble the disproof -/

private lemma disproof_main :
    ¬ (∃ c C R : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ R ∧
      ∀ r : ℝ, R < r → c * r ^ 2 ≤ Real.log (optTime r) ∧ Real.log (optTime r) ≤ C * r ^ 2) := by
  rintro ⟨c, C, R, hc, hC, hR1, hbound⟩
  have hM0 := M0_pos
  set r : ℝ := max (R + 1) (max (Real.exp (4 * C + 4)) (Real.sqrt (Real.log (24 * M0) + 1) + 2))
  have hrR : R < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr1 : 1 < r := lt_of_le_of_lt hR1 hrR
  have hr_pos : 0 < r := by linarith
  have hr_exp : Real.exp (4 * C + 4) ≤ r :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hr_sq : Real.sqrt (Real.log (24 * M0) + 1) + 2 ≤ r :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hlog_r2 : 4 * C + 4 < Real.log (r ^ 2 + 2) := by
    have h1 : Real.exp (4 * C + 4) < r ^ 2 + 2 := by
      have : r ≤ r ^ 2 := by nlinarith
      linarith
    rw [← Real.log_exp (4 * C + 4)]
    exact Real.log_lt_log (Real.exp_pos _) h1
  have hr2_gt_log : Real.log (24 * M0) + 1 ≤ r ^ 2 := by
    by_cases hneg : Real.log (24 * M0) + 1 ≤ 0
    · nlinarith
    · push Not at hneg
      have hsq_le : Real.sqrt (Real.log (24 * M0) + 1) ≤ r := by linarith
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
      rwa [Real.sq_sqrt hneg.le] at this
  have hPhi_big : 12 * M0 ≤ Phi (r ^ 2) := by
    have hlog_ge4 : 4 < Real.log (r ^ 2 + 2) := by linarith
    have hexp_ge : Real.log (24 * M0) ≤ (1 / 4) * r ^ 2 * Real.log (r ^ 2 + 2) := by
      nlinarith
    calc
      12 * M0 ≤ 24 * M0 := by linarith
      _ = Real.exp (Real.log (24 * M0)) := (Real.exp_log (by positivity)).symm
      _ ≤ Phi (r ^ 2) := Real.exp_le_exp.mpr hexp_ge
  obtain ⟨hlow, hhigh⟩ := hbound r hrR
  set S : ℝ≥0∞ := ⨆ σ : Strategy, expectedExit σ r
  by_cases htop : S = ⊤
  · have hopt0 : optTime r = 0 := by simp [optTime, S, htop]
    rw [hopt0, Real.log_zero] at hlow
    have : 0 < c * r ^ 2 := by positivity
    linarith
  · have hPhi_pos : 0 < Phi (r ^ 2) := Phi_pos (r ^ 2)
    have hle_S : ENNReal.ofReal (Phi (r ^ 2) / (24 * M0)) ≤ S :=
      (expectedExit_greedy_lower hr_pos hPhi_big).trans (le_iSup (fun σ => expectedExit σ r) greedyStrategy)
    have hopt_ge : Phi (r ^ 2) / (24 * M0) ≤ optTime r := by
      have hto := ENNReal.toReal_mono htop hle_S
      rwa [ENNReal.toReal_ofReal (by positivity)] at hto
    have hlog_ge : Real.log (Phi (r ^ 2) / (24 * M0)) ≤ Real.log (optTime r) :=
      Real.log_le_log (by positivity) hopt_ge
    have hlog_eval : Real.log (Phi (r ^ 2) / (24 * M0)) =
        (1 / 4) * r ^ 2 * Real.log (r ^ 2 + 2) - Real.log (24 * M0) := by
      rw [Real.log_div (Phi_pos _).ne' (by positivity), Phi, Real.log_exp]
    rw [hlog_eval] at hlog_ge
    have hgt : C * r ^ 2 < (1 / 4) * r ^ 2 * Real.log (r ^ 2 + 2) - Real.log (24 * M0) := by
      have h1 : (C + 1) * r ^ 2 < (1 / 4) * r ^ 2 * Real.log (r ^ 2 + 2) := by
        have hr2pos : 0 < r ^ 2 := by positivity
        nlinarith
      linarith
    linarith

end MO448357Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448357.main) :=
  MO448357Proof.disproof_main
