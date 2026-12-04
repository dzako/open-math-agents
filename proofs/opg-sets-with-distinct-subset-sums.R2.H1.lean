import OMAReductions.R_opg_sets_with_distinct_subset_sums_R2
import Mathlib

open OMA.S_opg_sets_with_distinct_subset_sums

/-! The powers of two in `[1, n]` are `2^0, …, 2^⌊log₂ n⌋`, so `|S| ≤ ⌊log₂ n⌋ + 1 ≤ log₂ n + 1`. -/

theorem OMA.solution : OMA.R_opg_sets_with_distinct_subset_sums_R2.H1 := by
  refine ⟨1, fun n S hS _ hpow => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : S.card = 0 := by
      have := Finset.card_le_card hS
      simpa using this
    rw [h0]
    simp
  · have hsub : S ⊆ (Finset.range (Nat.log 2 n + 1)).image (fun i => 2 ^ i) := by
      intro x hx
      obtain ⟨i, rfl⟩ := hpow x hx
      have hle : 2 ^ i ≤ n := (Finset.mem_Icc.mp (hS hx)).2
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hle)), rfl⟩
    have hcard : S.card ≤ Nat.log 2 n + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hlog : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
      have h2 : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hl2]
      have := Real.log_le_log (by positivity) h2
      rwa [Real.log_pow] at this
    have : (S.card : ℝ) ≤ Nat.log 2 n + 1 := by exact_mod_cast hcard
    linarith
