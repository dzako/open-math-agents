import OMAStatements.S_mo_416285
import Mathlib

-- Problem: Solutions of the vector field $D=A\frac{\partial}{\partial X}+B\frac{\partial}{\partial Y}$ with $A,B\in k[[X,Y]]$
-- Upstream: formal-conjectures statements/mo-416285.lean:0 (declaration OMA.S_mo_416285.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  have hne : (false : Bool) ≠ true := by decide
  have hne' : (true : Bool) ≠ false := by decide
  have hX0 : OMA.S_mo_416285.X ≠ 0 := by
    intro h
    have := congrArg (fun f : MvPowerSeries Bool ℚ => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv ℚ false f)) h
    simp [OMA.S_mo_416285.X, MvPowerSeries.pderiv_X_self] at this
  have hY0 : OMA.S_mo_416285.Y ≠ 0 := by
    intro h
    have := congrArg (fun f : MvPowerSeries Bool ℚ => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv ℚ true f)) h
    simp [OMA.S_mo_416285.Y, MvPowerSeries.pderiv_X_self] at this
  have hXu : ¬ IsUnit OMA.S_mo_416285.X := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp [OMA.S_mo_416285.X]
  have hYu : ¬ IsUnit OMA.S_mo_416285.Y := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp [OMA.S_mo_416285.Y]
  have dX0 : MvPowerSeries.pderiv ℚ false OMA.S_mo_416285.X = 1 := MvPowerSeries.pderiv_X_self
  have dX1 : MvPowerSeries.pderiv ℚ true OMA.S_mo_416285.X = 0 := MvPowerSeries.pderiv_X_of_ne hne
  have dY0 : MvPowerSeries.pderiv ℚ false OMA.S_mo_416285.Y = 0 := MvPowerSeries.pderiv_X_of_ne hne'
  have dY1 : MvPowerSeries.pderiv ℚ true OMA.S_mo_416285.Y = 1 := MvPowerSeries.pderiv_X_self
  refine ⟨⟨hX0, hXu, ?_⟩, ⟨hY0, hYu, ?_⟩, ⟨mul_ne_zero hX0 hY0, ?_, ?_⟩⟩
  · unfold OMA.S_mo_416285.D
    rw [dX0, dX1]
    exact ⟨OMA.S_mo_416285.Y + OMA.S_mo_416285.X ^ 2, by ring⟩
  · unfold OMA.S_mo_416285.D
    rw [dY0, dY1]
    exact ⟨OMA.S_mo_416285.Y * (1 + OMA.S_mo_416285.Y), by ring⟩
  · rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp [OMA.S_mo_416285.X, OMA.S_mo_416285.Y]
  · unfold OMA.S_mo_416285.D
    rw [Derivation.leibniz, Derivation.leibniz, dX0, dX1, dY0, dY1]
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    exact ⟨(OMA.S_mo_416285.Y + OMA.S_mo_416285.X ^ 2) + OMA.S_mo_416285.Y * (1 + OMA.S_mo_416285.Y), by ring⟩

