import OMAStatements.S_mo_99052
import Mathlib

/-!
# Proof of coordinatewise squaring image of `x + y + z = 0` (`mo-99052`)

If `x + y + z = 0` and `(x^2, y^2, z^2) = (X, Y, Z)`, then `Z = (x + y)^2 = X + Y + 2 x y`,
so `(X + Y - Z)^2 = 4 x^2 y^2 = 4 X Y`.
Conversely, if `(X + Y - Z)^2 = 4 X Y`, picking complex square roots `x^2 = X` and
`y^2 = Y` gives `X + Y - Z = ±2 x y`, realized by `(x, -y, y - x)` or `(x, y, -(x + y))`.
-/

namespace OMA.P_mo_99052

private lemma exists_csqrt (w : ℂ) : ∃ r : ℂ, r ^ 2 = w := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C w : Polynomial ℂ).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num) w]
    norm_num
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨r, ?_⟩
  simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
  exact hr

private lemma solve_main : ∀ X Y Z : ℂ,
    (∃ x y z : ℂ, x+y+z=0 ∧ x^2=X ∧ y^2=Y ∧ z^2=Z) ↔
      (X+Y-Z)^2=4*X*Y := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, hsum, rfl, rfl, rfl⟩
    have hz : z = -(x + y) := by linear_combination hsum
    rw [hz]
    ring
  · intro h
    obtain ⟨x, rfl⟩ := exists_csqrt X
    obtain ⟨y, rfl⟩ := exists_csqrt Y
    have hsq : (x ^ 2 + y ^ 2 - Z) ^ 2 = (2 * x * y) ^ 2 := by
      calc
        (x ^ 2 + y ^ 2 - Z) ^ 2 = 4 * x ^ 2 * y ^ 2 := h
        _ = (2 * x * y) ^ 2 := by ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · refine ⟨x, -y, y - x, by ring, rfl, by ring, ?_⟩
      linear_combination hpos
    · refine ⟨x, y, -(x + y), by ring, rfl, rfl, ?_⟩
      linear_combination hneg

end OMA.P_mo_99052

theorem OMA.solution : type_of% @OMA.S_mo_99052.main :=
  OMA.P_mo_99052.solve_main
