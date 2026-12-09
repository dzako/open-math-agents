import OMAReductions.R_oeis_a183712_R1
import Mathlib

/-! The cubic `x ^ 3 - 3 * x ^ 2 - x + 1` has finitely many real roots (it is a nonzero polynomial) and at least one
(intermediate value theorem on `[0, 1]`, where it changes sign), so the largest root exists. -/

theorem OMA.solution : OMA.R_oeis_a183712_R1.H1 := by
  unfold OMA.R_oeis_a183712_R1.H1
  have hp : (Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 1 : Polynomial ℝ) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num at this
  have hfin : {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    linarith
  have hne : {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0}.Nonempty := by
    have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - 3 * x ^ 2 - x + 1) (Set.Icc 0 1) := by fun_prop
    obtain ⟨c, -, hc⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hcont
      (show (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - 3 * x ^ 2 - x + 1) 1) ((fun x : ℝ => x ^ 3 - 3 * x ^ 2 - x + 1) 0) by norm_num)
    exact ⟨c, hc⟩
  exact ⟨sSup _, hne.csSup_mem hfin, fun x hx => le_csSup hfin.bddAbove hx⟩
