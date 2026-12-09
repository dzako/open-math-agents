import OMAStatements.S_mo_437442
import Mathlib

/-! With `s = sqrt (e * p) > 1` one has `-log (1 - 1 / s) ≥ 1 / s ≥ 1 / (e * p) ≥ 1 / (3 * p)` and
`log p ≥ log 2 ≥ 1 / 2`, so every term is at least `1 / (6 * p)`. Summability would then make the
sum of the reciprocals of the primes converge, which is false. -/

theorem OMA.solution : type_of% @OMA.S_mo_437442.main := by
  intro hs
  have key : ∀ p : Nat.Primes, (1 / 6 : ℝ) * (1 / (p : ℝ)) ≤
      -Real.log (1 - 1 / Real.sqrt (Real.exp 1 * (p : ℝ))) * Real.log (p : ℝ) := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.exp 1 * (p : ℝ) := ⟨_, rfl⟩
    have hy2 : 2 ≤ y := by
      rw [hy]
      nlinarith [mul_nonneg (sub_nonneg.2 he1) (sub_nonneg.2 hp2)]
    have hy3 : y ≤ 3 * (p : ℝ) := by
      rw [hy]
      exact mul_le_mul_of_nonneg_right he3 (by linarith)
    obtain ⟨s, hs'⟩ : ∃ s : ℝ, s = Real.sqrt y := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by
      rw [hs']
      exact Real.sqrt_nonneg y
    have hss : s * s = y := by
      rw [hs']
      exact Real.mul_self_sqrt (by linarith)
    have hs1 : 1 < s := by
      by_contra hcon
      nlinarith [mul_nonneg hs0 (sub_nonneg.2 (not_lt.1 hcon))]
    have hsy : s ≤ y := by
      nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1.le)]
    have hsp : 0 < s := by linarith
    have hx1 : 1 / s < 1 := by
      rw [div_lt_one hsp]
      exact hs1
    have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 1 / s by linarith)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := by
      have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp2
      linarith [Real.log_two_gt_d9]
    have h3 : 1 / (3 * (p : ℝ)) ≤ 1 / s := one_div_le_one_div_of_le hsp (by linarith)
    have ha : (1 / 3 : ℝ) * (1 / (p : ℝ)) ≤ -Real.log (1 - 1 / s) := by
      have h4 : 1 / (3 * (p : ℝ)) = (1 / 3) * (1 / (p : ℝ)) := by ring
      linarith
    have hc : (0 : ℝ) ≤ 1 / 3 * (1 / (p : ℝ)) := by positivity
    have hm := mul_le_mul ha hlog2 (by norm_num) (le_trans hc ha)
    rw [← hy, ← hs']
    calc (1 / 6 : ℝ) * (1 / (p : ℝ)) = 1 / 3 * (1 / (p : ℝ)) * (1 / 2) := by ring
      _ ≤ _ := hm
  have h1 : Summable (fun p : Nat.Primes => (1 / 6 : ℝ) * (1 / (p : ℝ))) :=
    Summable.of_nonneg_of_le (fun p => by positivity) key hs
  have h2 := h1.mul_left 6
  have e : (fun p : Nat.Primes => (6 : ℝ) * ((1 / 6 : ℝ) * (1 / (p : ℝ)))) =
      fun p : Nat.Primes => (1 / (p : ℝ)) := by
    funext p
    ring
  rw [e] at h2
  exact Nat.Primes.not_summable_one_div h2
