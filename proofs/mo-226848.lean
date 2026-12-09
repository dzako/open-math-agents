import OMAStatements.S_mo_226848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226848.main := by
  refine ⟨fun x y z _ _ _ h => ?_, fun y z => ⟨1 - y * z, by ring⟩⟩
  have h1 : ((Int.gcd (x + y) z : ℕ) : ℤ) ∣ x + y := Int.gcd_dvd_left ..
  have h2 : ((Int.gcd (x + y) z : ℕ) : ℤ) ∣ z := Int.gcd_dvd_right ..
  have h3 : ((Int.gcd (x + y) z : ℕ) : ℤ) ∣ 1 - x * y * z := (dvd_add h1 h2).trans h
  have h4 : ((Int.gcd (x + y) z : ℕ) : ℤ) ∣ x * y * z := Dvd.dvd.mul_left h2 _
  have h5 : ((Int.gcd (x + y) z : ℕ) : ℤ) ∣ 1 := by
    have h6 := dvd_add h3 h4
    simpa using h6
  exact Nat.dvd_one.mp (by exact_mod_cast h5)
