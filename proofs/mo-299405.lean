import OMAStatements.S_mo_299405
import Mathlib

/-!
Each term is log(exp(-x^2/2)) - log(sqrt(2π)) = -x^2/2 - log(sqrt(2π)); summing gives the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_299405.main := by
  intro n x
  have hs : Real.sqrt (2*Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h : ∀ i, Real.log (OMA.S_mo_299405.density (x i)) =
      -Real.log (Real.sqrt (2*Real.pi)) - (x i)^2/2 := by
    intro i
    unfold OMA.S_mo_299405.density
    rw [Real.log_div (Real.exp_pos _).ne' hs, Real.log_exp]
    ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.sum_div]
  ring
