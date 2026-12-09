import OMAStatements.S_arxiv_2008_01654
import Mathlib

namespace OMA.P_arxiv_2008_01654

open Set MeasureTheory

lemma deriv_eq (d u : ℝ) (hd : 0 < d) (hu : 0 < u) (hud : u < d) :
    1 / Real.sqrt (1 - ((2 / d) * u - 1) ^ 2) * ((2 / d) * 1) =
      u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) := by
  have hdu : 0 < d - u := by linarith
  have e1 : 1 - ((2 / d) * u - 1) ^ 2 = (2 / d) ^ 2 * (u * (d - u)) := by
    field_simp
    ring
  have hp : 0 < u * (d - u) := mul_pos hu hdu
  rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    ← Real.mul_rpow hu.le hdu.le, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
  have hs : 0 < Real.sqrt (u * (d - u)) := Real.sqrt_pos.2 hp
  field_simp

lemma main_int (d : ℝ) (hd : 0 < d) :
    (∫ u in Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) = Real.pi := by
  set g : ℝ → ℝ := fun u => Real.arcsin ((2 / d) * u - 1) with hg
  set f : ℝ → ℝ := fun u => u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) with hf
  have hcont : ContinuousOn g (Icc 0 d) :=
    (Real.continuous_arcsin.comp ((continuous_const.mul continuous_id).sub
      continuous_const)).continuousOn
  have hderiv : ∀ u ∈ Ioo 0 d, HasDerivAt g (f u) u := by
    intro u hu
    have h1 : (2 / d) * u - 1 ≠ -1 := by
      intro h
      have : (2 / d) * u = 0 := by linarith
      have : u = 0 := by
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' (by positivity)
        · exact h'
      linarith [hu.1]
    have h2 : (2 / d) * u - 1 ≠ 1 := by
      intro h
      have : (2 / d) * u = 2 := by linarith
      have : u = d := by field_simp at this; linarith
      linarith [hu.2]
    have hlin : HasDerivAt (fun u : ℝ => (2 / d) * u - 1) ((2 / d) * 1) u :=
      ((hasDerivAt_id u).const_mul (2 / d)).sub_const 1
    exact ((Real.hasDerivAt_arcsin h1 h2).comp u hlin).congr_deriv
      (deriv_eq d u hd hu.1 hu.2)
  have hnn : ∀ u ∈ Ioo 0 d, 0 ≤ f u := fun u hu =>
    mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (by linarith [hu.2]) _)
  have hint : IntegrableOn f (Ioc 0 d) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnn
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).2 hint)]
  simp only [hg]
  rw [show (2 / d) * d - 1 = 1 by field_simp; ring, mul_zero, zero_sub, Real.arcsin_one,
    Real.arcsin_neg_one]
  ring

lemma half_val (d : ℝ) :
    OMA.S_arxiv_2008_01654.halfSpikeIntegral d = if 0 < d then Real.sqrt Real.pi else 0 := by
  unfold OMA.S_arxiv_2008_01654.halfSpikeIntegral
  split_ifs with hd
  · rw [main_int d hd, Real.Gamma_one_half_eq]
    have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    field_simp
    rw [Real.sq_sqrt Real.pi_pos.le]
  · have : Ioo (0 : ℝ) d = ∅ := Ioo_eq_empty (by linarith [not_lt.1 hd])
    rw [this, Measure.restrict_empty, integral_zero_measure, zero_div]

end OMA.P_arxiv_2008_01654

open OMA.P_arxiv_2008_01654 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  intro c x t
  rw [half_val, half_val]
  constructor
  · by_cases h : c + t < x
    · rw [if_pos (by linarith), if_pos h]
    · rw [if_neg (by linarith), if_neg h]
  · by_cases h : x < c + t
    · rw [if_pos (by linarith), if_pos h]
    · rw [if_neg (by linarith), if_neg h]
