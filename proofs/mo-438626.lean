import OMAStatements.S_mo_438626
import Mathlib

namespace OMA.S_mo_438626

private lemma norm_sq_euc (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma norm_le_two_of_mem_T {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ T) : ‖p‖ ≤ 2 := by
  rcases hp with ⟨h1, h2, h3⟩
  have hsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_sq_euc]
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hprod : 0 ≤ (2 - p 1 - Real.sqrt 3 * p 0) * (2 - p 1 + Real.sqrt 3 * p 0) :=
      mul_nonneg (by linarith) (by linarith)
    have hexp : (2 - p 1 - Real.sqrt 3 * p 0) * (2 - p 1 + Real.sqrt 3 * p 0) =
        (2 - p 1) ^ 2 - 3 * (p 0) ^ 2 := by
      nlinarith [hs3]
    have h3x : 3 * (p 0) ^ 2 ≤ (2 - p 1) ^ 2 := by linarith
    have hy : (p 1 + 1) * (p 1 - 2) ≤ 0 := by
      have hp1_le : p 1 ≤ 2 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  nlinarith [norm_nonneg p]

private lemma mem_T_of_norm_le_one {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 1) : p ∈ T := by
  have hsq : (p 0) ^ 2 + (p 1) ^ 2 ≤ 1 := by
    rw [← norm_sq_euc]
    nlinarith [norm_nonneg p]
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : -1 ≤ p 1 := by nlinarith [sq_nonneg (p 0)]
  have hcs1 : (Real.sqrt 3 * p 0 + p 1) ^ 2 ≤ 4 * ((p 0) ^ 2 + (p 1) ^ 2) := by
    have hnn : 0 ≤ (p 0 - Real.sqrt 3 * p 1) ^ 2 := sq_nonneg _
    nlinarith [hs3]
  have hcs2 : (-(Real.sqrt 3 * p 0) + p 1) ^ 2 ≤ 4 * ((p 0) ^ 2 + (p 1) ^ 2) := by
    have hnn : 0 ≤ (p 0 + Real.sqrt 3 * p 1) ^ 2 := sq_nonneg _
    nlinarith [hs3]
  refine ⟨h1, ?_, ?_⟩
  · nlinarith
  · nlinarith

private lemma zero_mem_T : (0 : EuclideanSpace ℝ (Fin 2)) ∈ T := by
  apply mem_T_of_norm_le_one
  simp

private lemma top_vertex_mem_T : (WithLp.toLp 2 ![0, 2] : EuclideanSpace ℝ (Fin 2)) ∈ T := by
  refine ⟨?_, ?_, ?_⟩ <;> simp
  norm_num

private lemma rho0_val : ρ₀ = (1 + Real.sqrt 3) / 2 := by
  unfold ρ₀
  have harg : Real.pi / 3 / 2 = Real.pi / 6 := by ring
  rw [harg, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

private lemma hausdorff_three_halves_le :
    Metric.hausdorffDist T (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)) ≤ 1 / 2 := by
  refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_
  · intro x hx
    by_cases hle : ‖x‖ ≤ 3 / 2
    · exact ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, by simp⟩
    · push Not at hle
      have hpos : 0 < ‖x‖ := by linarith
      have hx2 : ‖x‖ ≤ 2 := norm_le_two_of_mem_T hx
      let y : EuclideanSpace ℝ (Fin 2) := ((3 / 2) / ‖x‖) • x
      refine ⟨y, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
      · rw [dist_eq_norm]
        have hdiff : x - y = (1 - (3 / 2) / ‖x‖) • x := by
          dsimp only [y]
          rw [sub_smul, one_smul]
        rw [hdiff, norm_smul]
        have hcoeff_nn : 0 ≤ 1 - (3 / 2) / ‖x‖ := by
          rw [sub_nonneg, div_le_one hpos]; linarith
        rw [Real.norm_of_nonneg hcoeff_nn, sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
        linarith
  · intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    by_cases hle : ‖y‖ ≤ 1
    · exact ⟨y, mem_T_of_norm_le_one hle, by simp⟩
    · push Not at hle
      have hpos : 0 < ‖y‖ := by linarith
      let x : EuclideanSpace ℝ (Fin 2) := (1 / ‖y‖) • y
      refine ⟨x, ?_, ?_⟩
      · apply mem_T_of_norm_le_one
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ (ne_of_gt hpos)]
      · rw [dist_eq_norm]
        have hdiff : y - x = (1 - 1 / ‖y‖) • y := by
          dsimp only [x]
          rw [sub_smul, one_smul]
        rw [hdiff, norm_smul]
        have hcoeff_nn : 0 ≤ 1 - 1 / ‖y‖ := by
          rw [sub_nonneg, div_le_one hpos]; linarith
        rw [Real.norm_of_nonneg hcoeff_nn, sub_mul, one_mul, one_div, inv_mul_cancel₀ (ne_of_gt hpos)]
        linarith

private lemma hausdorff_rho0_gt :
    (1 / 2 : ℝ) < Metric.hausdorffDist T (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀) := by
  have hρ0_pos : 0 ≤ ρ₀ := by
    rw [rho0_val]
    have : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    linarith
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  have hv_norm : ‖v‖ = 2 := by
    have hsq : ‖v‖ ^ 2 = 4 := by
      rw [norm_sq_euc]
      simp [v]
      norm_num
    nlinarith [norm_nonneg v]
  have hT_bdd : Bornology.IsBounded T :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
      fun p hp => by simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_two_of_mem_T hp
  have hfin : Metric.hausdorffEDist T (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨0, zero_mem_T⟩
      ⟨0, Metric.mem_closedBall_self hρ0_pos⟩ hT_bdd Metric.isBounded_closedBall
  have hinf_le : Metric.infDist v (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀) ≤
      Metric.hausdorffDist T (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀) :=
    Metric.infDist_le_hausdorffDist_of_mem top_vertex_mem_T hfin
  have hinf_ge : 2 - ρ₀ ≤ Metric.infDist v (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀) := by
    refine (Metric.le_infDist ⟨0, Metric.mem_closedBall_self hρ0_pos⟩).mpr fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have htri : ‖v‖ - ‖y‖ ≤ ‖v - y‖ := norm_sub_norm_le v y
    rw [dist_eq_norm]
    linarith
  have hsqrt3 : Real.sqrt 3 < 2 := by
    have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by norm_num
    linarith
  have hgap : (1 / 2 : ℝ) < 2 - ρ₀ := by
    rw [rho0_val]
    linarith
  linarith

private lemma not_main : ¬ (∀ ρ : ℝ, 0 ≤ ρ →
    Metric.hausdorffDist T (Metric.closedBall 0 ρ₀) ≤
      Metric.hausdorffDist T (Metric.closedBall 0 ρ)) := by
  intro h
  have hle := h (3 / 2) (by norm_num)
  linarith [hausdorff_three_halves_le, hausdorff_rho0_gt]

end OMA.S_mo_438626

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438626.main) :=
  OMA.S_mo_438626.not_main
