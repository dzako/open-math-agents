import OMAStatements.S_arxiv_1904_10858
import Mathlib

open MeasureTheory OMA.S_arxiv_1904_10858
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10858.main := by
  intro E _ _ _ μ p q hpq f a b hf hMf ha hb r₁ r₂ c₁ c₂ h1 h2 x
  have hinner : ∀ t, ∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁ ≤ maximal μ p f (x - t) * c₁ := by
    intro t
    calc ∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁
        ≤ (∫⁻ s, f (x - t - s) ^ p ∂ballAverage μ r₁) ^ (1 / p) *
            (∫⁻ s, a s ^ q ∂ballAverage μ r₁) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq
            (hf.comp (measurable_id.const_sub (x - t))).aemeasurable ha.aemeasurable
      _ ≤ maximal μ p f (x - t) * c₁ :=
          mul_le_mul' (le_iSup (fun r : Set.Ioi (0 : ℝ) =>
            (∫⁻ s, f (x - t - s) ^ p ∂ballAverage μ r) ^ (1 / p)) r₁) h1
  have hMt : Measurable fun t => maximal μ p f (x - t) := hMf.comp (measurable_id.const_sub x)
  calc ∫⁻ t, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t ∂ballAverage μ r₂
      ≤ ∫⁻ t, c₁ * (maximal μ p f (x - t) * b t) ∂ballAverage μ r₂ := by
        apply lintegral_mono
        intro t
        calc (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t
            ≤ (maximal μ p f (x - t) * c₁) * b t := mul_le_mul' (hinner t) le_rfl
          _ = c₁ * (maximal μ p f (x - t) * b t) := by ring
    _ = c₁ * ∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂ :=
        lintegral_const_mul _ (hMt.mul hb)
    _ ≤ c₁ * ((∫⁻ t, maximal μ p f (x - t) ^ p ∂ballAverage μ r₂) ^ (1 / p) *
          (∫⁻ t, b t ^ q ∂ballAverage μ r₂) ^ (1 / q)) :=
        mul_le_mul' le_rfl (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hMt.aemeasurable
          hb.aemeasurable)
    _ ≤ c₁ * (maximal μ p (maximal μ p f) x * c₂) :=
        mul_le_mul' le_rfl (mul_le_mul' (le_iSup (fun r : Set.Ioi (0 : ℝ) =>
          (∫⁻ s, maximal μ p f (x - s) ^ p ∂ballAverage μ r) ^ (1 / p)) r₂) h2)
    _ = c₁ * c₂ * maximal μ p (maximal μ p f) x := by ring
