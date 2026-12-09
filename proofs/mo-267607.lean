import OMAStatements.S_mo_267607
import Mathlib

-- Problem: When is a 2D homogenous potential essentially self-adjoint? What about the potential $V(x,y)=x^4+y^4-\lambda x^2y^2$?
-- Upstream: formal-conjectures statements/mo-267607.lean:0 (declaration OMA.S_mo_267607.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  refine ⟨⟨fun h => ?_, fun hl x y => ?_⟩, fun hl M => ?_⟩
  · have := h 1 1
    simp only [OMA.S_mo_267607.V] at this
    linarith
  · simp only [OMA.S_mo_267607.V]
    nlinarith [sq_nonneg (x^2 - y^2), mul_nonneg (sq_nonneg x) (sq_nonneg y), mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg y)) (sub_nonneg.mpr hl)]
  · have hl' : 0 < lam - 2 := by linarith
    set s : ℝ := (|M| + 1) / (lam - 2) + 1 with hs
    have hs1 : 1 ≤ s := by
      have : 0 ≤ (|M| + 1) / (lam - 2) := div_nonneg (by positivity) hl'.le
      linarith
    have hs2 : (|M| + 1) ≤ (lam - 2) * s := by
      rw [hs, mul_add, mul_div_cancel₀ _ hl'.ne']
      linarith
    refine ⟨Real.sqrt s, Real.sqrt s, ?_⟩
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
    have h4 : Real.sqrt s ^ 4 = s ^ 2 := by rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    simp only [OMA.S_mo_267607.V]
    have hx : Real.sqrt s ^ 2 * Real.sqrt s ^ 2 = s ^ 2 := by rw [hsq]; ring
    have hM : -M ≤ |M| := neg_le_abs M
    nlinarith [mul_le_mul_of_nonneg_left hs1 (le_of_lt (mul_pos hl' (by linarith : (0:ℝ) < s)))]

