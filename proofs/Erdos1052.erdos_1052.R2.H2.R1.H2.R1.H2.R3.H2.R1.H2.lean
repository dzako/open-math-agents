import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro p e hp hp2 hc
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hm : (1 + p ^ e) % 4 = 2 := by
    rcases hc with he | h4
    · obtain ⟨k, rfl⟩ := he
      have : p ^ (k + k) = (p ^ k) ^ 2 := by ring
      rw [this]
      have hk : p ^ k % 2 = 1 := by
        rw [Nat.pow_mod, hodd]; simp
      have : (p ^ k) ^ 2 % 4 = 1 := by
        obtain ⟨t, ht⟩ : ∃ t, p ^ k = 2 * t + 1 := ⟨p ^ k / 2, by omega⟩
        rw [ht]; ring_nf; omega
      omega
    · have : p ^ e % 4 = 1 := by
        rw [Nat.pow_mod, h4]; simp
      omega
  have hne : 1 + p ^ e ≠ 0 := by positivity
  have h2 : 2 ∣ 1 + p ^ e := by omega
  have h4 : ¬ 4 ∣ 1 + p ^ e := by omega
  rw [Nat.factorization_def _ Nat.prime_two]
  have a1 : 1 ≤ padicValNat 2 (1 + p ^ e) := (padicValNat_dvd_iff_le hne).mp (by simpa using h2)
  have a2 : ¬ 2 ≤ padicValNat 2 (1 + p ^ e) := by
    intro h
    apply h4
    have := (padicValNat_dvd_iff_le (p := 2) hne).mpr h
    simpa using this
  omega
