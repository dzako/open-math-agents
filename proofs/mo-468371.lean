import OMAStatements.S_mo_468371
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

-- Credit: @nithinlw
-- Refutes OMA.S_mo_468371.main: for f(x, y) = x (entire on C^2),
-- U (V f) (0, 0) = 1 while V (U f) (0, 0) = -1, so U and V do not commute.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  rintro ⟨hcomm, _⟩
  let f : ℂ × ℂ → ℂ := Prod.fst
  have hf : Differentiable ℂ f := differentiable_fst
  have hEq : OMA.S_mo_468371.U (OMA.S_mo_468371.V f) (0, 0) =
      OMA.S_mo_468371.V (OMA.S_mo_468371.U f) (0, 0) :=
    congrFun (hcomm f hf) (0, 0)
  have hU_f : OMA.S_mo_468371.U f = fun p : ℂ × ℂ => Complex.exp p.2 := by
    ext p
    simp [OMA.S_mo_468371.U, OMA.S_mo_468371.dx, f]
  have hV_f : OMA.S_mo_468371.V f = fun p : ℂ × ℂ => p.1 * Complex.exp p.2 := by
    ext p
    simp [OMA.S_mo_468371.V, OMA.S_mo_468371.dx, OMA.S_mo_468371.dy, f]
  have hUV : OMA.S_mo_468371.U (OMA.S_mo_468371.V f) (0, 0) = 1 := by
    rw [hV_f]
    simp [OMA.S_mo_468371.U, OMA.S_mo_468371.dx]
  have hVU : OMA.S_mo_468371.V (OMA.S_mo_468371.U f) (0, 0) = -1 := by
    rw [hU_f]
    simp [OMA.S_mo_468371.V, OMA.S_mo_468371.dx, OMA.S_mo_468371.dy, Complex.deriv_exp]
  rw [hUV, hVU] at hEq
  norm_num at hEq
