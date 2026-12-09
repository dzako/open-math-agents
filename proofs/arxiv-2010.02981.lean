import OMAStatements.S_arxiv_2010_02981
import Mathlib

namespace OMA.P_arxiv_2010_02981

open MeasureTheory Set

theorem realBeta (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h1 := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa)
  have h2 : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    push_cast
    rw [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (by linarith [hx.2])]
    push_cast
    rfl
  rw [h2, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h1
  have h3 : (∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
    exact_mod_cast h1
  rw [← h3, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem radialPart (d : ℕ) (γ : ℝ) (hd : 0 < d) (hγ : 0 ≤ γ) :
    ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • OMA.S_arxiv_2010_02981.negativeMoment γ (y ^ 2) =
      (1 / 2) * (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (γ + 1) /
        Real.Gamma ((d : ℝ) / 2 + (γ + 1))) := by
  set g : ℝ → ℝ := fun u => u ^ ((d : ℝ) / 2 - 1) * OMA.S_arxiv_2010_02981.negativeMoment γ u
    with hg
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) (p := 2) two_pos
  have hleft : ∫ x in Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) =
      2 * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • OMA.S_arxiv_2010_02981.negativeMoment γ (y ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 < x := hx
    simp only [hg, smul_eq_mul]
    rw [Real.rpow_two]
    have e1 : (x ^ 2) ^ ((d : ℝ) / 2 - 1) = x ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    have e2 : x ^ (d - 1) = x ^ ((2 : ℝ) - 1) * x ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e1, e2]
    ring
  have hright : ∫ y in Ioi (0 : ℝ), g y =
      ∫ x in Ioo (0 : ℝ) 1, x ^ ((d : ℝ) / 2 - 1) * (1 - x) ^ ((γ + 1) - 1) := by
    have : g = (Iio (1 : ℝ)).indicator
        (fun x => x ^ ((d : ℝ) / 2 - 1) * (1 - x) ^ ((γ + 1) - 1)) := by
      funext x
      simp only [hg, OMA.S_arxiv_2010_02981.negativeMoment, indicator, mem_Iio]
      split_ifs <;> simp
    rw [this, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  rw [hleft, hright, realBeta _ _ (by positivity) (by linarith)] at hsub
  linarith

theorem solution_main : type_of% @OMA.S_arxiv_2010_02981.main := by
  intro d γ hd hγ _ _
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [integral_fun_norm_addHaar volume
    (fun t => OMA.S_arxiv_2010_02981.negativeMoment γ (t ^ 2))]
  rw [finrank_euclideanSpace_fin, radialPart d γ hd hγ]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin]
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hvol]
  have hpi : Real.pi ^ ((d : ℝ) / 2) = Real.sqrt Real.pi ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  have hpi2 : Real.pi ^ d = (Real.sqrt Real.pi ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) = (d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one hd2.ne'
  have hS : (0 : ℝ) < Real.sqrt Real.pi ^ d := by positivity
  have hGd : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd2
  have hGg : 0 < Real.Gamma (γ + (d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have harg : (d : ℝ) / 2 + (γ + 1) = γ + (d : ℝ) / 2 + 1 := by ring
  rw [hpi, mul_pow, hpi2, hG, harg, nsmul_eq_mul, smul_eq_mul]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp

end OMA.P_arxiv_2010_02981

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main :=
  OMA.P_arxiv_2010_02981.solution_main
