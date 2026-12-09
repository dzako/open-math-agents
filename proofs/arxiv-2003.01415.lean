import OMAStatements.S_arxiv_2003_01415
import Mathlib

namespace OMA.P_arxiv_2003_01415

open MeasureTheory Set OMA.S_arxiv_2003_01415

theorem stage_bound {X : Type} [MeasurableSpace X] (c : X × X → ℝ) (μ : Measure X)
    [IsProbabilityMeasure μ] (g : X → ℝ) (a b C : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hc0 : ∀ p, 0 ≤ c p) (hcC : ∀ p, c p ≤ C)
    (hg1 : ∀ y, -a ≤ g y) (hg2 : ∀ y, g y ≤ b) (x : X) :
    -b ≤ softTransform c μ g x ∧ softTransform c μ g x ≤ a + C := by
  unfold softTransform
  by_cases hI : Integrable (fun y => Real.exp (g y - c (x, y))) μ
  · have hlo : Real.exp (-a - C) ≤ ∫ y, Real.exp (g y - c (x, y)) ∂μ := by
      have h := integral_mono (integrable_const (Real.exp (-a - C))) hI
        (fun y => Real.exp_le_exp.mpr (by linarith [hg1 y, hcC (x, y)]))
      simpa using h
    have hhi : ∫ y, Real.exp (g y - c (x, y)) ∂μ ≤ Real.exp b := by
      have h := integral_mono hI (integrable_const (Real.exp b))
        (fun y => Real.exp_le_exp.mpr (by linarith [hg2 y, hc0 (x, y)]))
      simpa using h
    have hpos : 0 < ∫ y, Real.exp (g y - c (x, y)) ∂μ := lt_of_lt_of_le (Real.exp_pos _) hlo
    have h1 := Real.log_le_log (Real.exp_pos _) hlo
    have h2 := Real.log_le_log hpos hhi
    rw [Real.log_exp] at h1 h2
    constructor <;> linarith
  · rw [integral_undef hI, Real.log_zero]
    constructor <;> linarith

theorem solution_main : type_of% @OMA.S_arxiv_2003_01415.main := by
  intro X _ _ _ _ c hc μ ν _ _ f x
  have hbdd : BddAbove (range c) := (isCompact_range c.continuous).bddAbove
  have hcC : ∀ p, c p ≤ sSup (range c) := fun p => le_csSup hbdd ⟨p, rfl⟩
  have hC : 0 ≤ sSup (range c) := le_trans (hc (x, x)) (hcC (x, x))
  have hn : 0 ≤ ‖f‖ := norm_nonneg _
  have hf : ∀ y, |f y| ≤ ‖f‖ := fun y => by
    have := ContinuousMap.norm_coe_le_norm f y
    rwa [Real.norm_eq_abs] at this
  have s1 : ∀ y, -‖f‖ ≤ softTransform c μ f y ∧ softTransform c μ f y ≤ ‖f‖ + sSup (range c) :=
    fun y => stage_bound c μ f ‖f‖ ‖f‖ _ hn hn hC hc hcC
      (fun z => (abs_le.mp (hf z)).1) (fun z => (abs_le.mp (hf z)).2) y
  have s2 := stage_bound c ν (softTransform c μ f) ‖f‖ (‖f‖ + sSup (range c)) (sSup (range c))
    hn (by linarith) hC hc hcC (fun z => (s1 z).1) (fun z => (s1 z).2) x
  rw [abs_le]
  constructor <;> linarith [s2.1, s2.2]

end OMA.P_arxiv_2003_01415

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415.main :=
  OMA.P_arxiv_2003_01415.solution_main
