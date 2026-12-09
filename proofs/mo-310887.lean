import OMAStatements.S_mo_310887
import Mathlib

namespace OMA.P255b

theorem ray {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (p : E → E →L[ℝ] ℝ) (α β : ℝ) (hp0 : p 0 = 0)
    (H : ∀ x y, f x + p x (y - x) + α / 2 * ‖y - x‖ ^ 2 ≤ f y ∧
        f y ≤ f x + p x (y - x) + β / 2 * ‖y - x‖ ^ 2)
    (y : E) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    f (r • y) - f 0 ≤ (f y - f 0) * r - α * ‖y‖ ^ 2 * r * (1 - r) / 2 ∧
    (f y - f 0) * r - β * ‖y‖ ^ 2 * r * (1 - r) / 2 ≤ f (r • y) - f 0 ∧
    α * ‖y‖ ^ 2 / 2 ≤ f y - f 0 ∧ f y - f 0 ≤ β * ‖y‖ ^ 2 / 2 ∧
    α * ‖y‖ ^ 2 * r ^ 2 / 2 ≤ f (r • y) - f 0 ∧ f (r • y) - f 0 ≤ β * ‖y‖ ^ 2 * r ^ 2 / 2 := by
  have h1 := H 0 y
  have h2 := H 0 (r • y)
  have h3 := H (r • y) 0
  have h4 := H (r • y) y
  have e3 : (0 : E) - r • y = (-r) • y := by rw [zero_sub, neg_smul]
  have e4 : y - r • y = (1 - r) • y := by rw [sub_smul, one_smul]
  rw [e3] at h3
  rw [e4] at h4
  simp only [sub_zero, hp0, ContinuousLinearMap.zero_apply, add_zero, map_smul, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1 h2 h3 h4
  set P := p (r • y) y
  set u := ‖y‖
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h3.1 (sub_nonneg.2 hr1), mul_le_mul_of_nonneg_left h4.1 hr0]
  · nlinarith [mul_le_mul_of_nonneg_left h3.2 (sub_nonneg.2 hr1), mul_le_mul_of_nonneg_left h4.2 hr0]
  · linarith [h1.1]
  · linarith [h1.2]
  · linarith [h2.1]
  · linarith [h2.2]

theorem core (α β ℓ μ u₁ u₂ r₁ r₂ : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (hr₁ : 0 ≤ r₁) (hr₁' : r₁ ≤ 1) (hr₂ : 0 ≤ r₂) (hr₂' : r₂ ≤ 1)
    (a1 : μ ≤ ℓ * r₁ - α * u₁ ^ 2 * r₁ * (1 - r₁) / 2)
    (a3 : ℓ ≤ β * u₁ ^ 2 / 2) (a4 : μ ≤ β * u₁ ^ 2 * r₁ ^ 2 / 2)
    (b2 : ℓ * r₂ - β * u₂ ^ 2 * r₂ * (1 - r₂) / 2 ≤ μ)
    (b3 : α * u₂ ^ 2 / 2 ≤ ℓ) (b4 : α * u₂ ^ 2 * r₂ ^ 2 / 2 ≤ μ) (hμ : 0 ≤ μ) (hℓpos : 0 < ℓ) :
    α * (1 - r₁) ≤ β * (1 - r₂) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hu1 : 0 ≤ u₁ ^ 2 := sq_nonneg _
  have hu2 : 0 ≤ u₂ ^ 2 := sq_nonneg _
  have hℓ : 0 ≤ ℓ := le_trans (by positivity) b3
  have hμℓ : μ ≤ ℓ := by nlinarith [mul_nonneg (mul_nonneg hα.le hu1) (mul_nonneg hr₁ (sub_nonneg.2 hr₁'))]
  set w := Real.sqrt (ℓ * μ)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = ℓ * μ := Real.sq_sqrt (mul_nonneg hℓ hμ)
  have hwℓ : w ≤ ℓ := by nlinarith [mul_le_mul_of_nonneg_left hμℓ hℓ]
  -- ray 1
  have hA1 : 2 * w ≤ β * u₁ ^ 2 * r₁ := by
    have hp : 0 ≤ β * u₁ ^ 2 * r₁ := by positivity
    have : (2 * w) ^ 2 ≤ (β * u₁ ^ 2 * r₁) ^ 2 := by
      have := mul_le_mul a3 a4 hμ (by positivity)
      nlinarith
    nlinarith
  have hA : (1 - r₁) * (β * ℓ + α * w) ≤ β * (ℓ - μ) := by
    have : α * w * (1 - r₁) * 2 ≤ α * (β * u₁ ^ 2 * r₁) * (1 - r₁) :=
      by nlinarith [mul_le_mul_of_nonneg_left hA1 (mul_nonneg hα.le (sub_nonneg.2 hr₁'))]
    nlinarith [mul_le_mul_of_nonneg_left a1 hβ.le]
  -- ray 2
  have hB1 : α * u₂ ^ 2 * r₂ ≤ 2 * w := by
    have hp : 0 ≤ α * u₂ ^ 2 * r₂ := by positivity
    have : (α * u₂ ^ 2 * r₂) ^ 2 ≤ (2 * w) ^ 2 := by
      have := mul_le_mul b3 b4 (by positivity) hℓ
      nlinarith
    nlinarith
  have hB : α * (ℓ - μ) ≤ (1 - r₂) * (α * ℓ + β * w) := by
    have : β * (α * u₂ ^ 2 * r₂) * (1 - r₂) ≤ β * (2 * w) * (1 - r₂) :=
      by nlinarith [mul_le_mul_of_nonneg_left hB1 (mul_nonneg hβ.le (sub_nonneg.2 hr₂'))]
    nlinarith [mul_le_mul_of_nonneg_left b2 hα.le]
  by_contra hc
  push Not at hc
  have hg2 : 0 ≤ 1 - r₂ := sub_nonneg.2 hr₂'
  have hpos : 0 < β * ℓ + α * w := by
    have := hℓpos
    positivity
  have key1 : β * (1 - r₂) * (β * ℓ + α * w) < α * (1 - r₁) * (β * ℓ + α * w) :=
    mul_lt_mul_of_pos_right hc hpos
  have key2 : β * (1 - r₂) * (α * ℓ + β * w) ≤ β * (1 - r₂) * (β * ℓ + α * w) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hβ.le hg2)
    nlinarith only [mul_nonneg (sub_nonneg.2 hαβ) (sub_nonneg.2 hwℓ)]
  nlinarith only [mul_le_mul_of_nonneg_left hA hα.le, mul_le_mul_of_nonneg_left hB hβ.le, key1, key2]

end OMA.P255b

open OMA.P255b in
theorem OMA.solution : type_of% @OMA.S_mo_310887.main := by
  intro E _ _ f p α β hα hαβ hmin hder H y₁ y₂ r₁ r₂ hy₁ hy₂ hr₁ hr₂ hM hL
  have hp0 : p 0 = 0 := by
    have hlm : IsLocalMin f 0 := Filter.Eventually.of_forall hmin
    exact hlm.hasFDerivAt_eq_zero (hder 0)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := ray f p α β hp0 H y₁ r₁ hr₁.1 hr₁.2
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := ray f p α β hp0 H y₂ r₂ hr₂.1 hr₂.2
  have hg : ∀ (y : E) (r : ℝ), y ≠ 0 → r ≤ 1 → ‖y - r • y‖ / ‖y‖ = 1 - r := by
    intro y r hy hr
    have : y - r • y = (1 - r) • y := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hr),
      mul_div_assoc, div_self (norm_ne_zero_iff.2 hy), mul_one]
  simp only
  rw [hg y₁ r₁ hy₁ hr₁.2, hg y₂ r₂ hy₂ hr₂.2, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ hα, le_div_iff₀ hα]
  have hμ : 0 ≤ f (r₁ • y₁) - f 0 := sub_nonneg.2 (hmin _)
  have hℓ : 0 < f y₁ - f 0 := by
    have : 0 < ‖y₁‖ := norm_pos_iff.2 hy₁
    have : 0 < α * ‖y₁‖ ^ 2 / 2 := by positivity
    linarith
  rw [← hL] at d1 d2 d3 d4
  rw [← hM] at d1 d2 d5 d6
  constructor
  · have := core α β (f y₁ - f 0) (f (r₁ • y₁) - f 0) ‖y₁‖ ‖y₂‖ r₁ r₂ hα hαβ hr₁.1 hr₁.2
      hr₂.1 hr₂.2 c1 c4 c6 d2 d3 d5 hμ hℓ
    linarith
  · have := core α β (f y₁ - f 0) (f (r₁ • y₁) - f 0) ‖y₂‖ ‖y₁‖ r₂ r₁ hα hαβ hr₂.1 hr₂.2
      hr₁.1 hr₁.2 d1 d4 d6 c2 c3 c5 hμ hℓ
    linarith
