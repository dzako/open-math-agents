import OMAStatements.S_mo_239731
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239731.main := by
  intro a b c h
  have e : Nat.gcd (2 * b) c = Nat.gcd 2 c := Nat.Coprime.gcd_mul_right_cancel 2 h
  have this : Nat.gcd (Nat.gcd a (2 * b)) c = Nat.gcd a (Nat.gcd 2 c) := by
    rw [Nat.gcd_assoc, e]
  refine ⟨this, fun h2 => ?_⟩
  rw [this, h2.gcd_eq_one, Nat.gcd_one_right]
