import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3.H3 := by
  intro k n p m hp hkn hkp hv
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i0, hi0, hd0⟩ := hex
    rw [Finset.sum_eq_single i0]
    · exact hv i0 (by simpa [Nat.lt_succ_iff] using hi0) hd0
    · intro i hi hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
      have hi0' : i0 ≤ k := by simpa [Nat.lt_succ_iff] using hi0
      rcases lt_or_gt_of_ne hne with h | h
      · have : p ∣ (n - i) - (n - i0) := Nat.dvd_sub hd hd0
        have e : (n - i) - (n - i0) = i0 - i := by omega
        rw [e] at this
        have := Nat.le_of_dvd (by omega) this
        omega
      · have : p ∣ (n - i0) - (n - i) := Nat.dvd_sub hd0 hd
        have e : (n - i0) - (n - i) = i - i0 := by omega
        rw [e] at this
        have := Nat.le_of_dvd (by omega) this
        omega
    · intro h; exact absurd hi0 h
  · push_neg at hex
    have : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 := fun i hi =>
      padicValNat.eq_zero_of_not_dvd (hex i hi)
    rw [Finset.sum_eq_zero this]
    exact Nat.zero_le _
