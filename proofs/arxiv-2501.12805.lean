import OMAStatements.S_arxiv_2501_12805
import Mathlib

/-!
In current Mathlib `ContDiff ℝ ⊤ φ` means that `φ` is real analytic (`⊤ = ω`). An analytic
function on `ℝ` whose topological support lies in the bounded interval `(1/4, 4)` vanishes near
`0`, hence everywhere by the identity theorem. So every localized half-wave operator is zero, the
left side of the estimate is `0`, and the estimate holds with `C = 1`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12805.main := by
  intro d hd φ hφ hsupp E hE p q s hp hpq hpq' hs
  have hφ0 : ∀ x, φ x = 0 := by
    have ha : AnalyticOnNhd ℝ φ Set.univ := hφ.analyticOnNhd
    have h0 : (0 : ℝ) ∉ tsupport φ := fun h => by
      have := hsupp h
      norm_num at this
    have hev : φ =ᶠ[nhds 0] 0 := notMem_tsupport_iff_eventuallyEq.mp h0
    intro x
    exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hev (Set.mem_univ x)
  refine ⟨1, one_pos, ?_⟩
  intro j hj F hF f
  have hzero : ∀ t, OMA.S_arxiv_2501_12805.localizedHalfWave φ j t f = 0 := by
    intro t
    funext x
    simp [OMA.S_arxiv_2501_12805.localizedHalfWave, hφ0]
  have hq : 0 < q := by linarith
  have h1 : ∀ t ∈ F, ENNReal.rpow (eLpNorm (OMA.S_arxiv_2501_12805.localizedHalfWave φ j t f)
      (ENNReal.ofReal q) volume) q = 0 := by
    intro t _
    rw [hzero t, eLpNorm_zero]
    exact ENNReal.zero_rpow_of_pos hq
  rw [Finset.sum_eq_zero h1]
  have h2 : ENNReal.rpow 0 (1 / q) = 0 := ENNReal.zero_rpow_of_pos (by positivity)
  rw [h2]
  exact zero_le
