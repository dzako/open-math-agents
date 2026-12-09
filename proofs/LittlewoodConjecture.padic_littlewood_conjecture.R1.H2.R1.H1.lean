import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1
import Mathlib

namespace PadicLittlewoodR1H2R1H1

open Filter

private theorem solve_H1 :
    OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H1 := by
  intro hcore α p hp hbad
  haveI : Fact p.Prime := ⟨hp⟩
  rcases hbad with ⟨ε, hε_pos, hev⟩
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε_pos
  let m : ℕ := m₀ + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos m₀
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hbad_nat : ∃ m' N' : ℕ, 1 ≤ m' ∧ ∀ n : ℕ, N' ≤ n →
      1 ≤ (m' : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) := by
    refine ⟨m, N₀, hm_pos, fun n hn => ?_⟩
    have h1 := hN₀ n hn
    have h2 : (1 : ℝ) / (m : ℝ) < ε := by simpa [m] using hm₀
    have h3 : (1 : ℝ) / (m : ℝ) ≤ (n : ℝ) * distToNearestInt (n * α) := le_trans h2.le h1
    have h4 := mul_le_mul_of_nonneg_left h3 hm_rpos.le
    rw [mul_one_div_cancel hm_rpos.ne'] at h4
    exact h4
  have hcore' := hcore α p hp hbad_nat
  let f : ℕ → ℝ := fun n => (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    dsimp only [f]
    have h1 : (0 : ℝ) ≤ (padicNorm p n : ℝ) := by exact_mod_cast padicNorm.nonneg (p := p) (n : ℚ)
    have h2 : (0 : ℝ) ≤ distToNearestInt (n * α) := by
      unfold distToNearestInt
      exact abs_nonneg _
    positivity
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hf_nn)⟩
  have hfreq_le : ∀ k : ℕ, 1 ≤ k → ∃ᶠ n in atTop, f n ≤ 1 / (k : ℝ) := by
    intro k hk
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hlt⟩ := hcore' k (max N 1) hk
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    refine ⟨n, hnN, ?_⟩
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpn : (padicNorm p (n : ℚ) : ℝ) = ((p : ℝ) ^ (padicValNat p n))⁻¹ := by
      rw [padicNorm.eq_zpow_of_nonzero hn_ne]
      push_cast
      rw [zpow_neg, padicValRat.of_nat, zpow_natCast]
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ (padicValNat p n) := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      positivity
    have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    dsimp only [f]
    rw [hpn, show (n : ℝ) * ((p : ℝ) ^ padicValNat p n)⁻¹ * distToNearestInt (n * α) =
        ((n : ℝ) * distToNearestInt (n * α)) / (p : ℝ) ^ padicValNat p n by ring]
    rw [div_le_div_iff₀ hp_pos hk_rpos]
    linarith
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop f := by
    refine ⟨1, fun a ha => ?_⟩
    have hboth := (hfreq_le 1 (le_refl 1)).and_eventually ha
    obtain ⟨n, hn1, hna⟩ := hboth.exists
    have hna' : a ≤ f n := hna
    have hn1' : f n ≤ 1 := by simpa using hn1
    linarith
  have hlim_ge : 0 ≤ atTop.liminf f :=
    Filter.le_liminf_of_le hcobdd (Filter.Eventually.of_forall hf_nn)
  have hlim_le : ∀ k : ℕ, 1 ≤ k → atTop.liminf f ≤ 1 / (k : ℝ) :=
    fun k hk => Filter.liminf_le_of_frequently_le (hfreq_le k hk) hbdd_below
  have hlim_le0 : atTop.liminf f ≤ 0 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨m1, hm1⟩ := exists_nat_one_div_lt hgt
    have h1 := hlim_le (m1 + 1) (Nat.succ_pos m1)
    push_cast at h1
    linarith
  exact le_antisymm hlim_le0 hlim_ge

end PadicLittlewoodR1H2R1H1

theorem OMA.solution :
    OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H1 :=
  PadicLittlewoodR1H2R1H1.solve_H1
