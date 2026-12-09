import OMAReductions.R_Kakeya_kakeya_set_conjecture_R4_H2_R1
import Mathlib

-- Step Kakeya.kakeya_set_conjecture.R4.H2.R1.H1
-- Credit: @YevhenDiachenko0
-- Proof: with m = floor(1/(2 delta)), the m+1 balls of radius delta centred at x + t_i w,
-- t_i = -1/2 + 2 delta i, lie in the tube and are pairwise disjoint (centres 2 delta apart).
-- Their total volume is (m+1) delta^n vol(B(0,1)) >= (1/2) vol(B(0,1)) delta^(n-1).

namespace OMA.P_KakeyaR4H2R1H1

open MeasureTheory Filter Metric
open scoped ENNReal

theorem h1 : OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1.H1 := by
  intro n hn
  set V1 := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hV1
  have hV1pos : 0 < V1 := Metric.measure_ball_pos volume 0 one_pos
  have hV1top : V1 ≠ ∞ := measure_ball_lt_top.ne
  have hV1r : 0 < V1.toReal := ENNReal.toReal_pos hV1pos.ne' hV1top
  refine ⟨V1.toReal / 2, by positivity, ?_⟩
  intro δ hδ hδ1 ω x hω
  set m := ⌊1 / (2 * δ)⌋₊ with hm
  have hm1 : (m : ℝ) ≤ 1 / (2 * δ) := Nat.floor_le (by positivity)
  have hm2 : 1 / (2 * δ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2δm : 2 * δ * m ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hm1; linarith
  have h2δm' : 1 < 2 * δ * ((m : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hm2; linarith
  let ctr : ℕ → EuclideanSpace ℝ (Fin n) := fun i => x + (-(1 / 2) + 2 * δ * i) • ω
  have hsub : (⋃ i ∈ Finset.range (m + 1), Metric.ball (ctr i) δ) ⊆
      ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ := by
    intro y hy
    simp only [Set.mem_iUnion, Finset.mem_range] at hy ⊢
    obtain ⟨i, hi, hy⟩ := hy
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hi
    refine ⟨-(1 / 2) + 2 * δ * i, ⟨?_, ?_⟩, hy⟩
    · have : 0 ≤ 2 * δ * (i : ℝ) := by positivity
      linarith
    · have : 2 * δ * (i : ℝ) ≤ 2 * δ * m := by gcongr
      linarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ)
      (fun i => Metric.ball (ctr i) δ) := by
    intro i _ j _ hij
    apply Metric.ball_disjoint_ball
    have hd : dist (ctr i) (ctr j) = 2 * δ * |(i : ℝ) - j| := by
      simp only [ctr, dist_eq_norm]
      rw [show x + (-(1 / 2) + 2 * δ * (i : ℝ)) • ω - (x + (-(1 / 2) + 2 * δ * (j : ℝ)) • ω) =
        ((-(1 / 2) + 2 * δ * (i : ℝ)) - (-(1 / 2) + 2 * δ * (j : ℝ))) • ω by rw [sub_smul]; abel,
        show (-(1 / 2) + 2 * δ * (i : ℝ)) - (-(1 / 2) + 2 * δ * (j : ℝ)) = 2 * δ * ((i : ℝ) - j) by ring]
      rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * δ)]
    rw [hd]
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]
        linarith
      · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]
        linarith
    nlinarith
  have hball : ∀ i, volume (Metric.ball (ctr i) δ) = ENNReal.ofReal (δ ^ n) * V1 := by
    intro i
    rw [Measure.addHaar_ball_of_pos volume (ctr i) hδ, finrank_euclideanSpace_fin]
  have hreal : V1.toReal / 2 * δ ^ (n - 1) ≤ ((m : ℝ) + 1) * δ ^ n * V1.toReal := by
    have hpow : δ ^ n = δ ^ (n - 1) * δ := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow]
    have hp : 0 ≤ δ ^ (n - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2δm'.le (mul_nonneg hp hV1r.le)]
  calc ENNReal.ofReal (V1.toReal / 2 * δ ^ (n - 1))
      ≤ ENNReal.ofReal (((m : ℝ) + 1) * δ ^ n * V1.toReal) := ENNReal.ofReal_le_ofReal hreal
    _ = ∑ i ∈ Finset.range (m + 1), volume (Metric.ball (ctr i) δ) := by
        simp only [hball, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hV1top]
        rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast,
          mul_assoc]
    _ = volume (⋃ i ∈ Finset.range (m + 1), Metric.ball (ctr i) δ) :=
        (measure_biUnion_finset hdisj (fun i _ => measurableSet_ball)).symm
    _ ≤ _ := measure_mono hsub

end OMA.P_KakeyaR4H2R1H1

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1.H1 :=
  OMA.P_KakeyaR4H2R1H1.h1
