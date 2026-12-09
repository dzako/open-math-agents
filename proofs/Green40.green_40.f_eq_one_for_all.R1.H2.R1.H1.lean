import OMAReductions.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1
import Mathlib

open Filter
open scoped ENNReal

theorem OMA.solution : OMA.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1.H1 := by
  intro hyp r hr
  unfold Green40.f
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by exact_mod_cast hε.ne')
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hkE0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk0
  have hkEt : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hfreq : ∃ᶠ n in atTop, Green40.minDensity n r ≤ 1 + (ε : ℝ≥0∞) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, V, hN, hV, hineq⟩ := hyp r k N hr hk1
    refine ⟨n, hN, ?_⟩
    have h1 : Green40.minDensity n r ≤
        (Nat.card V : ℝ≥0∞) * (Nat.card (Green40.hammingBall n r) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
      unfold Green40.minDensity
      exact iInf₂_le V hV
    refine h1.trans ?_
    have h0 : (2 ^ n : ℝ≥0∞) ≠ 0 := by positivity
    have ht : (2 ^ n : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [ENNReal.div_le_iff h0 ht]
    have hc : (Nat.card V : ℝ≥0∞) * (Nat.card (Green40.hammingBall n r) : ℝ≥0∞) * k
        ≤ ((k : ℝ≥0∞) + 1) * 2 ^ n := by
      have := hineq
      have h' : ((k * (Nat.card V * Nat.card (Green40.hammingBall n r)) : ℕ) : ℝ≥0∞)
          ≤ (((k + 1) * 2 ^ n : ℕ) : ℝ≥0∞) := by exact_mod_cast hineq
      push_cast at h'
      calc (Nat.card V : ℝ≥0∞) * (Nat.card (Green40.hammingBall n r) : ℝ≥0∞) * k
          = (k : ℝ≥0∞) * ((Nat.card V : ℝ≥0∞) * (Nat.card (Green40.hammingBall n r) : ℝ≥0∞)) := by
            ring
        _ ≤ _ := h'
    have hc2 : (Nat.card V : ℝ≥0∞) * (Nat.card (Green40.hammingBall n r) : ℝ≥0∞)
        ≤ ((k : ℝ≥0∞) + 1) * 2 ^ n / k := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hkE0) (Or.inl hkEt)]
      exact hc
    refine hc2.trans ?_
    rw [ENNReal.div_le_iff hkE0 hkEt]
    calc ((k : ℝ≥0∞) + 1) * 2 ^ n = (k : ℝ≥0∞) * 2 ^ n + 1 * 2 ^ n := by ring
      _ ≤ (k : ℝ≥0∞) * 2 ^ n + (ε : ℝ≥0∞) * k * 2 ^ n := by
          gcongr
          calc (1 : ℝ≥0∞) = (k : ℝ≥0∞)⁻¹ * k := (ENNReal.inv_mul_cancel hkE0 hkEt).symm
            _ ≤ (ε : ℝ≥0∞) * k := by gcongr
      _ = (1 + (ε : ℝ≥0∞)) * 2 ^ n * k := by ring
  exact Filter.liminf_le_of_frequently_le' hfreq
