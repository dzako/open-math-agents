import OMAStatements.S_mo_336907
import Mathlib

/-!
From `4 tr ≤ n l` we get `√(tr/n) ≤ √l / 2`, so the threshold `√l · 3/4 - √(tr/n)` is at least
`√l / 4 ≥ 0`. Above the threshold, `s ω ≥ √l / 4` hence `s ω ^ 2 ≥ l / 16`. The second part
follows by monotonicity of the measure, using the contrapositive of the first part.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω _ μ s l tr n p hl htr hn h4 hμ
  have hsl := Real.sq_sqrt hl.le
  have hs0 := Real.sqrt_nonneg l
  have hq : tr / n ≤ l / 4 := by
    rw [div_le_iff₀ hn]
    linarith
  have hsq : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have part1 : ∀ ω, Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω → l / 16 ≤ (s ω) ^ 2 := by
    intro ω hω
    have hge : Real.sqrt l / 4 ≤ s ω := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) hge 2
    nlinarith
  refine ⟨part1, le_trans (MeasureTheory.measure_mono ?_) hμ⟩
  intro ω hω
  have hω' : s ω ^ 2 < l / 16 := hω
  by_contra hc
  have hc' : ¬ s ω ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) := hc
  exact absurd (part1 ω (le_of_lt (not_le.1 hc'))) (not_le.2 hω')
