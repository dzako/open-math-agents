import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R3

-- Credit: @eltociear
-- √X = X^(1/2) for X ≥ 0; for X ≥ e, log(log X) ≤ log X - 1 < log X, and log X = o(X^(1/8)) (isLittleO_log_rpow_atTop), so log log X = O(X^(1/8)); multiplying, √X·log log X = O(X^(1/2)·X^(1/8)) = O(X^(5/8)).

namespace EltQ_PartitionParity_bellaiche_nicolas_even_R3

open Asymptotics Filter in
theorem keyP : (fun X : ℝ => Real.sqrt X * Real.log (Real.log X)) =O[atTop]
    fun X : ℝ => X ^ (5 / 8 : ℝ) := by
  have h1 : (fun X : ℝ => Real.sqrt X) =O[atTop] fun X : ℝ => X ^ (1 / 2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 0] with X hX
    rw [Real.sqrt_eq_rpow, one_mul]
  have h2 : (fun X : ℝ => Real.log (Real.log X)) =O[atTop] fun X : ℝ => X ^ (1 / 8 : ℝ) := by
    have hl : (fun X : ℝ => Real.log X) =O[atTop] fun X : ℝ => X ^ (1 / 8 : ℝ) :=
      (isLittleO_log_rpow_atTop (by norm_num)).isBigO
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hl
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
    have hlX : 1 ≤ Real.log X := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hX
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hlX),
      abs_of_nonneg (by linarith)]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  refine (h1.mul h2).congr' (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [← Real.rpow_add hX]; norm_num

end EltQ_PartitionParity_bellaiche_nicolas_even_R3

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_R3.H2 := EltQ_PartitionParity_bellaiche_nicolas_even_R3.keyP
