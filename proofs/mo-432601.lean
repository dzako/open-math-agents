import OMAStatements.S_mo_432601
import Mathlib

open scoped Topology
open Asymptotics Filter

private lemma contDiff_norm_sq_euclidean (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) := by
  have h : (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) = fun x => @inner ℝ _ _ x x := by
    ext x
    exact (real_inner_self_eq_norm_sq x).symm
  rw [h]
  exact ContDiff.inner ℝ contDiff_id contDiff_id

theorem OMA.solution : type_of% @OMA.S_mo_432601.main := by
  intro n k
  refine ⟨fun x => (‖x‖ ^ 2) ^ (k + 1), fun x => -((‖x‖ ^ 2) ^ (k + 1)), ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_norm_sq_euclidean n).pow (k + 1)
  · exact ((contDiff_norm_sq_euclidean n).pow (k + 1)).neg
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < min (1 : ℝ) (c / 2) := lt_min one_pos (half_pos hc)
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : (‖x‖ ^ 2) ^ (k + 1) - -((‖x‖ ^ 2) ^ (k + 1)) = 2 * (‖x‖ ^ (k + 2) * ‖x‖ ^ k) := by
      ring
    rw [h1, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : ‖x‖ ^ (k + 2) ≤ min (1 : ℝ) (c / 2) := by
      have hle : ‖x‖ ^ (k + 2) ≤ ‖x‖ ^ 1 :=
        pow_le_pow_of_le_one (norm_nonneg x) (hx.le.trans (min_le_left _ _)) (by omega)
      rw [pow_one] at hle
      exact hle.trans hx.le
    calc 2 * (‖x‖ ^ (k + 2) * ‖x‖ ^ k)
        = (2 * ‖x‖ ^ (k + 2)) * ‖x‖ ^ k := by ring
      _ ≤ (2 * min (1 : ℝ) (c / 2)) * ‖x‖ ^ k := by gcongr
      _ ≤ c * ‖x‖ ^ k := by
          gcongr
          linarith [min_le_right (1 : ℝ) (c / 2)]
  · intro x hx
    dsimp only
    rw [norm_zero, zero_pow (by positivity), zero_pow (by positivity)]
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  · intro x hx
    dsimp only
    rw [norm_zero, zero_pow (by positivity), zero_pow (by positivity), neg_zero]
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have : 0 < (‖x‖ ^ 2) ^ (k + 1) := by positivity
    linarith
