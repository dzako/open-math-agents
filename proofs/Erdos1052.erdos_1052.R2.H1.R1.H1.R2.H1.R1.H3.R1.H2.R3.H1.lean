import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3.H1 := by
  intro s p hp hd
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : ¬ (2 ∣ 2 ^ (2 ^ s) + 1) := by
      have : 2 ∣ 2 ^ (2 ^ s) := dvd_pow_self 2 (by positivity)
      omega
    exact this hd
  have h0 : ((2 ^ (2 ^ s) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hneg : (2 : ZMod p) ^ (2 ^ s) = -1 := eq_neg_of_add_eq_zero_left h0
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast; linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hneg
    have : (1 : ZMod p) = 0 := by linear_combination hneg
    exact one_ne_zero this
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf (2 : ZMod p) = 2 ^ (s + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hneg]; exact hne
    · rw [pow_succ, pow_mul, hneg]; norm_num
  have hdvd := ZMod.orderOf_dvd_card_sub_one h2ne
  rw [hord] at hdvd
  have := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
  have h3 : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
  omega
