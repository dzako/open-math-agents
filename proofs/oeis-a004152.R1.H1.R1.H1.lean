import OMAReductions.R_oeis_a004152_R1_H1_R1

/-!
# Proof of `OMA.R_oeis_a004152_R1_H1_R1.H1`

We derive the `ℝ`-valued asymptotic upper bound
`(a n : ℝ) - 9 / 2 * ((Nat.digits 10 n.factorial).length - padicValNat 5 n.factorial) ≤ C * Real.log n`
from the `ℕ`-discrepancy hypothesis
`∃ K N : ℕ, ∀ n ≥ N, 2 * a n + 9 * padicValNat 5 n.factorial ≤ 9 * (Nat.digits 10 n.factorial).length + K * Nat.log 2 n`
by taking `C = K / (2 * Real.log 2)` for `n ≥ max N 2` and using `2 ^ Nat.log 2 n ≤ n`.
-/

namespace OMA.P_oeis_a004152_R1_H1_R1_H1

private theorem h1_proof : OMA.R_oeis_a004152_R1_H1_R1.H1 := by
  rintro ⟨K, N, hK⟩
  refine ⟨(K : ℝ) / (2 * Real.log 2), Filter.eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩⟩
  have hN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnat : 2 * OMA.S_oeis_a004152.a n + 9 * padicValNat 5 n.factorial ≤
      9 * (Nat.digits 10 n.factorial).length + K * Nat.log 2 n := hK n hN
  have hreal : (2 : ℝ) * (OMA.S_oeis_a004152.a n : ℝ) + 9 * (padicValNat 5 n.factorial : ℝ) ≤
      9 * ((Nat.digits 10 n.factorial).length : ℝ) + (K : ℝ) * (Nat.log 2 n : ℝ) := by
    exact_mod_cast hnat
  have hpow : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (pow_pos (by norm_num) _) hpow
    rwa [Real.log_pow] at h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKlog : (K : ℝ) * (Nat.log 2 n : ℝ) ≤ ((K : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
    have hle : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
    calc
      (K : ℝ) * (Nat.log 2 n : ℝ) ≤ (K : ℝ) * (Real.log (n : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = ((K : ℝ) / Real.log 2) * Real.log (n : ℝ) := by ring
  have hC : ((K : ℝ) / (2 * Real.log 2)) * Real.log (n : ℝ) =
      (((K : ℝ) / Real.log 2) * Real.log (n : ℝ)) / 2 := by ring
  linarith

end OMA.P_oeis_a004152_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a004152_R1_H1_R1.H1 :=
  OMA.P_oeis_a004152_R1_H1_R1_H1.h1_proof
