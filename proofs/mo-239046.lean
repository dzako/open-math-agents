import OMAStatements.S_mo_239046
import Mathlib

/-!
For r > 0, sinh r = 2 sinh(r/2) cosh(r/2) with sinh(r/2) > 0, so the base equals
1/cosh(r/2). Since cosh(r/2) ≥ exp(r/2)/2 ≥ r/4, it tends to infinity, so its
inverse tends to 0, and so does the fourth power.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have hb : ∀ r : ℝ, r / 4 ≤ Real.cosh (r / 2) := by
    intro r
    rw [Real.cosh_eq]
    have h1 := Real.add_one_le_exp (r / 2)
    have h2 := Real.exp_pos (-(r / 2))
    linarith
  have hc : Tendsto (fun r : ℝ => Real.cosh (r / 2)) atTop atTop :=
    tendsto_atTop_mono hb (tendsto_id.atTop_div_const (by norm_num))
  have hi : Tendsto (fun r : ℝ => (Real.cosh (r / 2))⁻¹) atTop (𝓝 0) := hc.inv_tendsto_atTop
  have hp : Tendsto (fun r : ℝ => ((Real.cosh (r / 2))⁻¹) ^ 4) atTop (𝓝 0) := by
    have := hi.pow 4
    rwa [zero_pow (by norm_num)] at this
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hs : 0 < Real.sinh (r / 2) := Real.sinh_pos_iff.2 (by linarith)
  have hc0 := Real.cosh_pos (r / 2)
  have he : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
    rw [← Real.sinh_two_mul]
    congr 1
    ring
  have hq : (Real.cosh (r / 2))⁻¹ = 2 * Real.sinh (r / 2) / Real.sinh r := by
    rw [he, eq_div_iff (by positivity)]
    linear_combination (2 * Real.sinh (r / 2)) * (mul_inv_cancel₀ hc0.ne')
  rw [hq]
