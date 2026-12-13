import OMAReductions.R_oeis_a121082_R2
import Mathlib

-- The reflection approach follows @JohannesDav on A121087.R1.H1.

theorem OMA.solution : OMA.R_oeis_a121082_R2.H3 := by
  intro x y z eq
  let d := Nat.gcd (Nat.gcd x y) z
  have dx : d ∣ x := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have dy : d ∣ y := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have dz : d ∣ z := Nat.gcd_dvd_right _ _
  have hs : d ∣ x^2+y^2 := dvd_add (dvd_pow dx (by decide)) (dvd_pow dy (by decide))
  have ht : d ∣ x^2+y^2+1 := eq.symm ▸ dvd_pow dz (by decide : 2 ≠ 0)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hs).mp ht)
