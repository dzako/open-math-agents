import OMAReductions.R_oeis_a401268_R1
import Mathlib

/-!
# Step oeis-a401268.R1.H1: arithmetic of a lesser twin prime p > 3

A lesser twin prime p > 3 satisfies p % 3 = 2 (otherwise 3 divides p or p + 2), and then every
listed identity is linear arithmetic in k = (p + 1) / 3, closed by omega.
-/

open OMA.S_oeis_a401268

theorem OMA.solution : OMA.R_oeis_a401268_R1.H1 := by
  intro p hp h3
  obtain ⟨hp1, hp2⟩ := hp
  have hmod : p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := by
      intro h
      have := (Nat.Prime.eq_one_or_self_of_dvd hp1 3 (Nat.dvd_of_mod_eq_zero h))
      omega
    have h1 : p % 3 ≠ 1 := by
      intro h
      have := (Nat.Prime.eq_one_or_self_of_dvd hp2 3 (by omega))
      omega
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
