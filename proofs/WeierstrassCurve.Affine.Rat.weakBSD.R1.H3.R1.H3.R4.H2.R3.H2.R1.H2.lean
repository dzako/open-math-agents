import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1.H2 := by
  intro A _ hA x hx hdiv
  have := Fintype.ofFinite A
  obtain ⟨y, hy⟩ := hdiv (Fintype.card A)
  have h1 : addOrderOf y ∣ Fintype.card A := addOrderOf_dvd_card
  have h2 : addOrderOf y ∣ 2 ^ (Fintype.card A + 1) := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, pow_succ, mul_comm, mul_smul, hy, hx]
  obtain ⟨e, he, hd⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2
  have hpos : 0 < Fintype.card A := Fintype.card_pos
  have h3 : 2 ^ e ≤ Fintype.card A := by
    rw [← hd]; exact Nat.le_of_dvd hpos h1
  have h4 : e ≤ Fintype.card A := by
    have := Nat.lt_two_pow_self (n := Fintype.card A)
    have h5 : 2 ^ e < 2 ^ Fintype.card A := lt_of_le_of_lt h3 this
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h5 |>.le
  have h6 : addOrderOf y ∣ 2 ^ Fintype.card A := by
    rw [hd]; exact pow_dvd_pow 2 h4
  rw [addOrderOf_dvd_iff_nsmul_eq_zero] at h6
  rw [← hy]; exact h6
