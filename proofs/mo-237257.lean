import OMAStatements.S_mo_237257
import Mathlib

/-!
Pull the constant out with `variance_const_mul`, then use that the variance of a finite sum of
pairwise independent square-integrable variables is the sum of the variances (Mathlib proves this
for an arbitrary measure), which here is n v.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_237257.main := by
  intro Ω _ μ n X c v hX hind hv
  have h1 : (fun ω => c * ∑ i, X i ω) = fun ω => c * (∑ i, X i) ω := by
    funext ω
    rw [Finset.sum_apply]
  rw [h1, variance_const_mul c (∑ i, X i) μ,
    IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hind i j hij)]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
