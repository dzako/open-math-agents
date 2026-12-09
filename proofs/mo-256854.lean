import OMAStatements.S_mo_256854
import Mathlib

/-!
(3y)^2 equals the integer m = 9x^5 - 54x^3 + 2x^2 - 27x, so the denominator of 3y squares to 1 and
3y is an integer k with k^2 = m. Modulo 3 this reads k^2 = 2x^2, which forces x = 0 mod 3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_256854.main := by
  intro x y h
  have hz : (3 * y) ^ 2 = (((9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x : ℤ)) : ℚ) := by
    push_cast
    linear_combination 9 * h
  have hden0 : ∀ (q : ℚ) (m : ℤ), q ^ 2 = (m : ℚ) → q.den = 1 := by
    intro q m hq
    have h1 := congrArg Rat.den hq
    simpa using h1
  have hden : (3 * y).den = 1 := hden0 _ _ hz
  have hk : (((3 * y).num : ℤ) : ℚ) = 3 * y := Rat.coe_int_num_of_den_eq_one hden
  have hk2 : (3 * y).num ^ 2 = 9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x := by
    have h3 : (((3 * y).num : ℤ) : ℚ) ^ 2 = (((9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x : ℤ)) : ℚ) := by
      rw [hk]
      exact hz
    exact_mod_cast h3
  have key : ∀ a b : ZMod 3, a ^ 2 = 9 * b ^ 5 - 54 * b ^ 3 + 2 * b ^ 2 - 27 * b → b = 0 := by
    decide
  have h4 := key ((3 * y).num : ZMod 3) (x : ZMod 3) (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hk2)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 h4
