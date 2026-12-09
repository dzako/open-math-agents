import OMAStatements.S_mo_159654
import Mathlib

namespace MO159654P

open MeasureTheory ProbabilityTheory Real

theorem pdf_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) : 0 ≤ betaPDFReal α β x := by
  unfold betaPDFReal
  split_ifs with h
  · have hb := beta_pos hα hβ
    exact mul_nonneg (mul_nonneg (by positivity) (rpow_nonneg h.1.le _))
      (rpow_nonneg (by linarith [h.2]) _)
  · exact le_rfl

theorem integral_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (g : ℝ → ℝ) :
    ∫ x, g x ∂betaMeasure α β = ∫ x, betaPDFReal α β x * g x := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul]
  · congr 1
    ext x
    rw [betaPDF, ENNReal.toReal_ofReal (pdf_nonneg hα hβ x), smul_eq_mul]
  · exact (measurable_betaPDFReal α β).ennreal_ofReal
  · exact Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top

theorem integral_pdf {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : ∫ x, betaPDFReal α β x = 1 := by
  have h := lintegral_betaPDF_eq_one hα hβ
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (pdf_nonneg hα hβ))
    (measurable_betaPDFReal α β).aestronglyMeasurable]
  have e : (fun x => ENNReal.ofReal (betaPDFReal α β x)) = betaPDF α β := rfl
  rw [e, h]
  simp

theorem integrable_pdf {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : Integrable (betaPDFReal α β) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_pdf hα hβ]
  exact one_ne_zero

theorem pdf_mul_pow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (x : ℝ) :
    betaPDFReal α β x * (1 - x) ^ k =
      (beta α (β + k) / beta α β) * betaPDFReal α (β + k) x := by
  unfold betaPDFReal
  split_ifs with h
  · have hb := beta_pos hα hβ
    have hb' := beta_pos hα (show 0 < β + k by positivity)
    have h1 : 0 < 1 - x := by linarith [h.2]
    have e : (1 - x) ^ (β + (k : ℝ) - 1) = (1 - x) ^ (β - 1) * (1 - x) ^ k := by
      rw [show β + (k : ℝ) - 1 = (β - 1) + (k : ℝ) by ring, rpow_add h1, rpow_natCast]
    rw [e]
    field_simp
  · simp

theorem moment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ∫ x, betaPDFReal α β x * (1 - x) ^ k = beta α (β + k) / beta α β := by
  simp_rw [pdf_mul_pow hα hβ k]
  rw [integral_const_mul, integral_pdf hα (by positivity), mul_one]

theorem integrable_moment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    Integrable (fun x => betaPDFReal α β x * (1 - x) ^ k) := by
  have e : (fun x => betaPDFReal α β x * (1 - x) ^ k) =
      fun x => (beta α (β + k) / beta α β) * betaPDFReal α (β + k) x :=
    funext (pdf_mul_pow hα hβ k)
  rw [e]
  exact (integrable_pdf hα (by positivity)).const_mul _

theorem moment_le_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    beta α (β + k) / beta α β ≤ 1 := by
  have key := integral_mono (integrable_moment hα hβ k) (integrable_pdf hα hβ) ?_
  · rw [moment hα hβ k, integral_pdf hα hβ] at key
    exact key
  intro x
  by_cases h : 0 < x ∧ x < 1
  · have h0 := pdf_nonneg hα hβ x
    have h1 : (1 - x) ^ k ≤ 1 := pow_le_one₀ (by linarith [h.2]) (by linarith [h.1])
    simp only
    nlinarith
  · simp [betaPDFReal, h]

end MO159654P

open MeasureTheory ProbabilityTheory Real MO159654P in
theorem OMA.solution : type_of% @OMA.S_mo_159654.main := by
  intro α β a hα hβ ha
  have ha1 : 0 < a + 1 := by linarith
  set r : ℝ := 1 / (a + 1) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one ha1]; linarith
  let F : ℕ → ℝ → ℝ := fun n x => betaPDFReal α β x * (((1 - x) / (a + 1)) ^ (n + 1) / (n + 1))
  let S : ℝ → ℝ := fun x => betaPDFReal α β x * (log (a + 1) - log (x + a))
  have hFeq : ∀ n, F n = fun x => (r ^ (n + 1) / (n + 1)) * (betaPDFReal α β x * (1 - x) ^ (n + 1)) := by
    intro n
    funext x
    simp only [F, hr, div_pow]
    field_simp
    simp
  have hFint : ∀ n, ∫ x, F n x = beta α (β + n + 1) / beta α β / (n + 1) * r ^ (n + 1) := by
    intro n
    rw [hFeq n, integral_const_mul, moment hα hβ (n + 1)]
    push_cast
    rw [← add_assoc]
    ring
  have hFi : ∀ n, Integrable (F n) := by
    intro n
    rw [hFeq n]
    exact (integrable_moment hα hβ (n + 1)).const_mul _
  have hFnn : ∀ n x, 0 ≤ F n x := by
    intro n x
    by_cases h : 0 < x ∧ x < 1
    · have h1 : 0 ≤ 1 - x := by linarith [h.2]
      exact mul_nonneg (pdf_nonneg hα hβ x) (by positivity)
    · simp [F, betaPDFReal, h]
  have hsum : ∀ x, HasSum (fun n => F n x) (S x) := by
    intro x
    by_cases h : 0 < x ∧ x < 1
    · have hu0 : 0 ≤ (1 - x) / (a + 1) := div_nonneg (by linarith [h.2]) ha1.le
      have hu1 : (1 - x) / (a + 1) < 1 := by rw [div_lt_one ha1]; linarith [h.1]
      have hh := hasSum_pow_div_log_of_abs_lt_one (x := (1 - x) / (a + 1))
        (by rw [abs_of_nonneg hu0]; exact hu1)
      have e : -log (1 - (1 - x) / (a + 1)) = log (a + 1) - log (x + a) := by
        have : 1 - (1 - x) / (a + 1) = (x + a) / (a + 1) := by field_simp; ring
        rw [this, log_div (by linarith [h.1]) ha1.ne']
        ring
      rw [e] at hh
      exact hh.mul_left (betaPDFReal α β x)
    · have : ∀ n, F n x = 0 := by intro n; simp [F, betaPDFReal, h]
      simp only [this, S, betaPDFReal, if_neg h, zero_mul]
      exact hasSum_zero
  have hSumm : Summable fun n => ∫ x, ‖F n x‖ := by
    have e : ∀ n, (∫ x, ‖F n x‖) = ∫ x, F n x := by
      intro n
      congr 1
      funext x
      rw [Real.norm_eq_abs, abs_of_nonneg (hFnn n x)]
    simp_rw [e, hFint]
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left r)
    · have hb := beta_pos hα hβ
      have hb' := beta_pos hα (show 0 < β + n + 1 by positivity)
      positivity
    · have hm := moment_le_one hα hβ (n + 1)
      push_cast at hm
      rw [← add_assoc] at hm
      have hb := beta_pos hα hβ
      have hb' := beta_pos hα (show 0 < β + n + 1 by positivity)
      have h1 : beta α (β + n + 1) / beta α β / (n + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ n + 1 := by have := n.cast_nonneg (α := ℝ); linarith
        linarith
      rw [pow_succ', mul_comm r]
      have hp : 0 ≤ r ^ n * r := by positivity
      calc beta α (β + n + 1) / beta α β / (n + 1) * (r ^ n * r)
          ≤ 1 * (r ^ n * r) := mul_le_mul_of_nonneg_right h1 hp
        _ = r * r ^ n := by ring
        _ ≤ r ^ n * r := le_of_eq (mul_comm _ _)
  have hIS : ∫ x, S x = ∑' n, ∫ x, F n x := by
    rw [integral_tsum_of_summable_integral_norm hFi hSumm]
    congr 1
    funext x
    exact (hsum x).tsum_eq.symm
  have hSi : Integrable S := by
    refine Integrable.mono' ((integrable_pdf hα hβ).mul_const (log (a + 1) - log a)) ?_ ?_
    · have : Measurable S := by
        simp only [S]
        exact (measurable_betaPDFReal α β).mul
          (measurable_const.sub ((measurable_id.add_const a).log))
      exact this.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases h : 0 < x ∧ x < 1
      · have h0 := pdf_nonneg hα hβ x
        have l1 : log (x + a) ≤ log (a + 1) := log_le_log (by linarith [h.1]) (by linarith [h.2])
        have l2 : log a ≤ log (x + a) := log_le_log ha (by linarith [h.1])
        simp only [S, Real.norm_eq_abs]
        rw [abs_of_nonneg (mul_nonneg h0 (by linarith))]
        exact mul_le_mul_of_nonneg_left (by linarith) h0
      · simp [S, betaPDFReal, h]
  rw [integral_beta hα hβ]
  have e : (fun x => betaPDFReal α β x * log (x + a)) =
      fun x => betaPDFReal α β x * log (a + 1) - S x := by
    funext x
    simp only [S]
    ring
  rw [e, integral_sub ((integrable_pdf hα hβ).mul_const _) hSi, integral_mul_const,
    integral_pdf hα hβ, one_mul, hIS]
  congr 1
  refine tsum_congr fun n => ?_
  rw [hFint n]
