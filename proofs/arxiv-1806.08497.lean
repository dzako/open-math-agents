import OMAStatements.S_arxiv_1806_08497
import Mathlib

open OMA.S_arxiv_1806_08497

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08497.main := by
  constructor
  · intro t l ht hl hcond
    let r : ℝ := Real.exp l * (1 - Real.exp (-t))
    have h1_sub_nn : 0 ≤ 1 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hr_nn : 0 ≤ r := mul_nonneg (Real.exp_pos l).le h1_sub_nn
    have hr_lt1 : r < 1 := by
      rcases hcond with rfl | hlt
      · simp [r]
      · have ht_pos : 0 < t := by
          by_contra hnot
          have ht0 : t = 0 := by linarith
          subst ht0
          simp at hlt
          linarith
        have h1_sub_pos : 0 < 1 - Real.exp (-t) := by
          have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          linarith
        have hexp_lt : Real.exp l < Real.exp (-Real.log (1 - Real.exp (-t))) :=
          Real.exp_lt_exp.mpr hlt
        rw [Real.exp_neg, Real.exp_log h1_sub_pos] at hexp_lt
        dsimp only [r]
        calc Real.exp l * (1 - Real.exp (-t))
            < (1 - Real.exp (-t))⁻¹ * (1 - Real.exp (-t)) :=
              mul_lt_mul_of_pos_right hexp_lt h1_sub_pos
          _ = 1 := inv_mul_cancel₀ h1_sub_pos.ne'
    have hgeom : HasSum (fun k : ℕ => r ^ k) (1 - r)⁻¹ :=
      hasSum_geometric_of_lt_one hr_nn hr_lt1
    have hmul := hgeom.mul_left (Real.exp l * Real.exp (-t))
    have hfun : (fun k : ℕ => Real.exp l * Real.exp (-t) * r ^ k) =
        fun k : ℕ => Real.exp (l * (k + 1)) * law t k := by
      ext k
      dsimp only [law, r]
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp : Real.exp (l * ((k : ℝ) + 1)) = Real.exp l * Real.exp ((k : ℝ) * l) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      ring
    rw [hfun] at hmul
    have hsum_eq : Real.exp l * Real.exp (-t) * (1 - r)⁻¹ =
        (1 + Real.exp (t - l) - Real.exp t)⁻¹ := by
      have hden_eq : (1 - r) * (Real.exp (-l) * Real.exp t) = 1 + Real.exp (t - l) - Real.exp t := by
        dsimp only [r]
        rw [Real.exp_sub]
        have h1 : Real.exp l * Real.exp (-l) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have h3 : Real.exp t / Real.exp l = Real.exp (-l) * Real.exp t := by
          rw [div_eq_mul_inv, Real.exp_neg, mul_comm]
        rw [h3]
        calc (1 - Real.exp l * (1 - Real.exp (-t))) * (Real.exp (-l) * Real.exp t)
            = Real.exp (-l) * Real.exp t - (Real.exp l * Real.exp (-l)) * Real.exp t +
              (Real.exp l * Real.exp (-l)) * (Real.exp (-t) * Real.exp t) := by ring
          _ = Real.exp (-l) * Real.exp t - 1 * Real.exp t + 1 * 1 := by rw [h1, h2]
          _ = 1 + Real.exp (-l) * Real.exp t - Real.exp t := by ring
      have hinv_eq : (Real.exp l * Real.exp (-t))⁻¹ = Real.exp (-l) * Real.exp t := by
        rw [mul_inv, ← Real.exp_neg, ← Real.exp_neg, neg_neg]
      rw [← hden_eq, mul_inv, ← hinv_eq, inv_inv, mul_comm]
    rwa [hsum_eq] at hmul
  · let q : ℝ := 1 - Real.exp (-2)
    have hq_pos : 0 < q := by
      have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hq_lt1 : q < 1 := by
      have : 0 < Real.exp (-2) := Real.exp_pos _
      linarith
    refine ⟨q⁻¹, fun m => ⟨q ^ m, ?_, ?_⟩⟩
    · have hgeom : HasSum (fun k : ℕ => q ^ k) (1 - q)⁻¹ :=
        hasSum_geometric_of_lt_one hq_pos.le hq_lt1
      have hmul := hgeom.mul_left (Real.exp (-2) * q ^ m)
      have hfun : (fun k : ℕ => Real.exp (-2) * q ^ m * q ^ k) =
          fun k : ℕ => law 2 (m + k) := by
        ext k
        dsimp only [law, q]
        rw [pow_add, mul_assoc]
      rw [hfun] at hmul
      have hsum_eq : Real.exp (-2) * q ^ m * (1 - q)⁻¹ = q ^ m := by
        have h1q : 1 - q = Real.exp (-2) := by dsimp only [q]; ring
        rw [h1q, mul_comm (Real.exp (-2)), mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
      rwa [hsum_eq] at hmul
    · have hexp_eq : Real.exp (-(-Real.log q / 2) * ((m : ℝ) + 1)) =
          (Real.sqrt q) ^ (m + 1) := by
        have h1 : -(-Real.log q / 2) * ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) * (Real.log q / 2) := by
          push_cast; ring
        rw [h1, Real.exp_nat_mul]
        congr 1
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq_pos]
        congr 1
        ring
      change q ^ m ≤ q⁻¹ * Real.exp (-(-Real.log q / 2) * ((m : ℝ) + 1))
      rw [hexp_eq]
      have hq_le_sqrt : q ≤ Real.sqrt q := by
        have hsq : q ^ 2 ≤ q := by nlinarith
        calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq hq_pos.le).symm
          _ ≤ Real.sqrt q := Real.sqrt_le_sqrt hsq
      have hpow : q ^ (m + 1) ≤ (Real.sqrt q) ^ (m + 1) :=
        pow_le_pow_left₀ hq_pos.le hq_le_sqrt (m + 1)
      calc q ^ m = q⁻¹ * q ^ (m + 1) := by
            rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
        _ ≤ q⁻¹ * (Real.sqrt q) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hq_pos.le)
