import OMAStatements.S_mo_234651
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk hps
  rw [show (k*p)*(k*s)-(k*q)*(k*r) = k^2*(p*s-q*r) by ring]
  rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hk) hps)) (pow_ne_zero 2 hps)]
  unfold OMA.S_mo_234651.quartic
  ring
