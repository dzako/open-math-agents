import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2.H1 := by
  intro p a hp h3 hj hdvd
  have : Fact p.Prime := ⟨hp⟩
  set j := (p + 1).log2 with hjdef
  have hodd : Odd j := by
    rcases Nat.even_or_odd j with ⟨t, ht⟩ | h
    · exfalso
      have h4' : (p + 1) = 4 ^ t := by
        rw [hj, ht, ← two_mul, pow_mul]; norm_num
      have h4 : (4 : ℕ) ^ t % 3 = 1 := by
        rw [Nat.pow_mod]; norm_num
      omega
    · exact h
  have h2j : (2 : ZMod p) ^ j = 1 := by
    have : ((2 ^ j : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [← hj]
    simpa using this
  have h2a : (2 : ZMod p) ^ a = -1 := by
    have : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have h22a : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [pow_mul', h2a]; simp
  have hg := pow_gcd_eq_one.mpr ⟨h22a, h2j⟩
  have hgcd : Nat.gcd (2 * a) j = Nat.gcd a j := by
    have : Nat.Coprime 2 j := (Nat.coprime_two_left.mpr hodd)
    exact Nat.Coprime.gcd_mul_left_cancel a this
  rw [hgcd] at hg
  have h1 : (2 : ZMod p) ^ a = 1 := by
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left a j
    rw [hc, pow_mul, hg, one_pow]
  rw [h2a] at h1
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    have : (2 : ZMod p) = 0 := by linear_combination (-1 : ZMod p) * h1
    simpa using this
  have h5 := (ZMod.natCast_eq_zero_iff _ _).mp h2
  have h6 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h5
  omega
