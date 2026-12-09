import OMAStatements.S_mo_360638
import Mathlib

/-!
# Proof of MO 360638

We prove `OMA.S_mo_360638.main`: for `0 < a < 1` and any `x : ℝ`, the one-dimensional semilinear
orbit `orbit a x n` satisfies `|orbit a x n| ≤ a ^ n * |x|` for every `n : ℕ` (by induction from
`|step a y| ≤ a * |y|`), and consequently converges to `0` as `n → ∞` by the squeeze theorem
and `tendsto_pow_atTop_nhds_zero_of_lt_one`.
-/

namespace OMA.P_mo_360638

open OMA.S_mo_360638

private lemma abs_step_le {a y : ℝ} (ha : 0 < a) :
    |step a y| ≤ a * |y| := by
  unfold step
  split_ifs with h
  · rw [abs_zero]
    exact mul_nonneg ha.le (abs_nonneg y)
  · rw [abs_mul, abs_of_pos ha]

private lemma orbit_bound {a x : ℝ} (ha : 0 < a) (n : ℕ) :
    |orbit a x n| ≤ a ^ n * |x| := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    calc
      |orbit a x (n + 1)| = |step a (orbit a x n)| := rfl
      _ ≤ a * |orbit a x n| := abs_step_le ha
      _ ≤ a * (a ^ n * |x|) := mul_le_mul_of_nonneg_left ih ha.le
      _ = a ^ (n + 1) * |x| := by rw [pow_succ']; ring

private lemma main_aux : ∀ a x : ℝ, 0 < a → a < 1 →
    (∀ n, |orbit a x n| ≤ a ^ n * |x|) ∧
    Filter.Tendsto (orbit a x) Filter.atTop (nhds 0) := by
  intro a x ha0 ha1
  refine ⟨orbit_bound ha0, ?_⟩
  have hpow : Filter.Tendsto (fun n : ℕ => a ^ n * |x|) Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1
    simpa using h0.mul_const |x|
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact orbit_bound ha0 n) hpow)

end OMA.P_mo_360638

theorem OMA.solution : type_of% @OMA.S_mo_360638.main := OMA.P_mo_360638.main_aux
