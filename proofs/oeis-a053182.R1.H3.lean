import OMAReductions.R_oeis_a053182_R1
import Mathlib

/-!
Step oeis-a053182.R1.H3: `∫_2^x dt / log(t)^2 ~ x / log(x)^2` as `x → ∞`.

Proof. Let `G x = x / log(x)^2`; then `G' = 1/log^2 - 2/log^3`, so by the fundamental theorem of
calculus `∫_2^x dt / log(t)^2 = G x - G 2 + 2 H x` with `H x = ∫_2^x dt / log(t)^3 ≥ 0`.
Split `H` at `√x`: on `[2, √x]` the integrand is at most `1 / log(2)^3`, on `[√x, x]` at most
`8 / log(x)^3` (as `log t ≥ log(x)/2`). So `H x ≤ √x / log(2)^3 + 8 x / log(x)^3`, and
`(2 H x - G 2) / G x` is squeezed between `-G 2 / G x → 0` and
`2 log(x)^2 / (√x log(2)^3) + 16 / log x → 0`. Hence the ratio of the two sides tends to `1`.
-/

open Real Filter Asymptotics intervalIntegral MeasureTheory Set
open scoped Topology

namespace OMA.A053182R1H3Proof

/-- `∫_2^x dt / log(t)^2`. -/
noncomputable def F (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2

/-- `∫_2^x dt / log(t)^3`. -/
noncomputable def H (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 3

theorem log_pos_of_two_le {t : ℝ} (ht : 2 ≤ t) : 0 < Real.log t :=
  Real.log_pos (by linarith)

theorem contOn (k : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ContinuousOn (fun t => 1 / Real.log t ^ k) (uIcc a b) := by
  have h2 : ∀ t ∈ uIcc a b, 2 ≤ t := fun t ht => le_trans (le_inf ha hb) ht.1
  apply ContinuousOn.div continuousOn_const
  · apply ContinuousOn.pow
    apply Real.continuousOn_log.mono
    intro t ht
    have := h2 t ht
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith
  · intro t ht
    exact pow_ne_zero _ (log_pos_of_two_le (h2 t ht)).ne'

theorem intble (k : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t => 1 / Real.log t ^ k) volume a b :=
  (contOn k ha hb).intervalIntegrable

theorem hasDerivAt_G {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (fun t => t / Real.log t ^ 2)
      (1 / Real.log x ^ 2 - 2 * (1 / Real.log x ^ 3)) x := by
  have hl : Real.log x ≠ 0 := (log_pos_of_two_le hx).ne'
  have hx0 : x ≠ 0 := by linarith
  have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have h2 := h1.pow 2
  have h3 := (hasDerivAt_id' x).div h2 (pow_ne_zero 2 hl)
  refine h3.congr_deriv ?_
  norm_num
  field_simp

theorem F_eq {x : ℝ} (hx : 2 ≤ x) :
    F x = x / Real.log x ^ 2 - 2 / Real.log 2 ^ 2 + 2 * H x := by
  have hG : ∫ t in (2 : ℝ)..x, (1 / Real.log t ^ 2 - 2 * (1 / Real.log t ^ 3)) =
      x / Real.log x ^ 2 - 2 / Real.log 2 ^ 2 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t => t / Real.log t ^ 2)
      (fun t ht => hasDerivAt_G (le_trans (le_inf le_rfl hx) ht.1))
      ((intble 2 le_rfl hx).sub ((intble 3 le_rfl hx).const_mul 2))]
  have hsplit : F x = (∫ t in (2 : ℝ)..x, (1 / Real.log t ^ 2 - 2 * (1 / Real.log t ^ 3))) +
      2 * H x := by
    unfold F H
    rw [integral_sub (intble 2 le_rfl hx) ((intble 3 le_rfl hx).const_mul 2),
      intervalIntegral.integral_const_mul]
    ring
  rw [hsplit, hG]

theorem H_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ H x := by
  unfold H
  apply integral_nonneg hx
  intro t ht
  have := log_pos_of_two_le ht.1
  positivity

theorem H_le {x : ℝ} (hx : 4 ≤ x) :
    H x ≤ Real.sqrt x / Real.log 2 ^ 3 + 8 * x / Real.log x ^ 3 := by
  have hs2 : 2 ≤ Real.sqrt x := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsx : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  unfold H
  rw [← integral_add_adjacent_intervals (intble 3 le_rfl hs2) (intble 3 hs2 (by linarith))]
  have b1 : ∫ t in (2 : ℝ)..Real.sqrt x, 1 / Real.log t ^ 3 ≤
      ∫ t in (2 : ℝ)..Real.sqrt x, 1 / Real.log 2 ^ 3 := by
    apply integral_mono_on hs2 (intble 3 le_rfl hs2) intervalIntegrable_const
    intro t ht
    have h1 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
    gcongr
  have b2 : ∫ t in Real.sqrt x..x, 1 / Real.log t ^ 3 ≤
      ∫ t in Real.sqrt x..x, 8 / Real.log x ^ 3 := by
    apply integral_mono_on hsx (intble 3 hs2 (by linarith)) intervalIntegrable_const
    intro t ht
    have h0 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
    have h1 : Real.log x / 2 ≤ Real.log t := by
      rw [← h0]
      exact Real.log_le_log (by positivity) ht.1
    have h2 : 0 < Real.log x / 2 := by positivity
    calc 1 / Real.log t ^ 3 ≤ 1 / (Real.log x / 2) ^ 3 := by gcongr
      _ = 8 / Real.log x ^ 3 := by field_simp; ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at b1
  rw [intervalIntegral.integral_const, smul_eq_mul] at b2
  have c1 : (Real.sqrt x - 2) * (1 / Real.log 2 ^ 3) ≤ Real.sqrt x / Real.log 2 ^ 3 := by
    rw [mul_one_div]
    gcongr
    linarith
  have c2 : (x - Real.sqrt x) * (8 / Real.log x ^ 3) ≤ 8 * x / Real.log x ^ 3 := by
    rw [mul_div_assoc', mul_comm (x - Real.sqrt x) 8]
    gcongr
    linarith [Real.sqrt_nonneg x]
  linarith

/-- `log(x)^2 / √x → 0`. -/
theorem tendsto_log_sq_div_sqrt :
    Tendsto (fun x : ℝ => Real.log x ^ 2 / Real.sqrt x) atTop (𝓝 0) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp Real.tendsto_sqrt_atTop
  have h4 := h.const_mul 4
  rw [mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_def, one_mul, add_zero]
  rw [Real.log_sqrt hx.le]
  ring

/-- `x / log(x)^2 → ∞`. -/
theorem tendsto_G : Tendsto (fun x : ℝ => x / Real.log x ^ 2) atTop atTop := by
  have h0 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have := Real.log_pos hx
      show 0 < Real.log x ^ 2 / x
      positivity
  refine h0.inv_tendsto_nhdsGT_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [Pi.inv_apply, inv_div]

theorem alg (s L l : ℝ) (hs : 0 < s) (hL : 0 < L) (hl : 0 < l) :
    (2 * (L ^ 2 / s) / l ^ 3 + 16 / L) * (s ^ 2 / L ^ 2) =
      2 * (s / l ^ 3 + 8 * s ^ 2 / L ^ 3) := by
  field_simp
  ring

theorem equiv : (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2) ~[atTop]
    (fun x : ℝ => x / (Real.log x) ^ 2) := by
  apply isEquivalent_of_tendsto_one
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ 2 / Real.log 2 ^ 2 := by positivity
  have he : Tendsto (fun x => (2 * H x - 2 / Real.log 2 ^ 2) / (x / Real.log x ^ 2)) atTop
      (𝓝 0) := by
    have hlow : Tendsto (fun x => -(2 / Real.log 2 ^ 2) / (x / Real.log x ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_G
    have hup : Tendsto (fun x => 2 * (Real.log x ^ 2 / Real.sqrt x) / Real.log 2 ^ 3 +
        16 / Real.log x) atTop (𝓝 0) := by
      have h1 := (tendsto_log_sq_div_sqrt.const_mul 2).div_const (Real.log 2 ^ 3)
      have h2 := (tendsto_const_nhds (x := (16 : ℝ))).div_atTop Real.tendsto_log_atTop
      simpa using h1.add h2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have := log_pos_of_two_le hx
      have hG : 0 < x / Real.log x ^ 2 := by positivity
      apply div_le_div_of_nonneg_right _ hG.le
      linarith [H_nonneg hx]
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have hH := H_le hx
      have hlx : 0 < Real.log x := Real.log_pos (by linarith)
      have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have hG : 0 < x / Real.log x ^ 2 := by positivity
      have hx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
      have e1 := alg (Real.sqrt x) (Real.log x) (Real.log 2) hsq hlx hl2
      rw [hx2] at e1
      rw [div_le_iff₀ hG, e1]
      linarith
  have hq : ∀ᶠ x in atTop, 1 + (2 * H x - 2 / Real.log 2 ^ 2) / (x / Real.log x ^ 2) =
      (((fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2) /
        (fun x : ℝ => x / (Real.log x) ^ 2) : ℝ → ℝ) x) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have := log_pos_of_two_le hx
    have hG : 0 < x / Real.log x ^ 2 := by positivity
    have hF := F_eq hx
    unfold F at hF
    simp only [Pi.div_apply]
    rw [hF]
    field_simp
    ring
  have h1 := he.const_add 1
  rw [add_zero] at h1
  exact h1.congr' hq

end OMA.A053182R1H3Proof

theorem OMA.solution : OMA.R_oeis_a053182_R1.H3 := OMA.A053182R1H3Proof.equiv
