import OMAStatements.S_arxiv_1905_02045
import Mathlib

namespace OMA.P02045

open Complex

theorem slit (ω : ℂ) (hω : ∀ x : ℝ, x ≤ 1 → ω ≠ (x : ℂ)) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - ω⁻¹ * (s : ℂ)) ∈ slitPlane := by
  have hω0 : ω ≠ 0 := fun h => hω 0 (by norm_num) (by simp [h])
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨hre, him⟩ := h
  generalize hr : (1 - ω⁻¹ * (s : ℂ)).re = r at hre him
  have hz : (1 - ω⁻¹ * (s : ℂ)) = (r : ℂ) :=
    Complex.ext (by rw [Complex.ofReal_re, hr]) (by rw [Complex.ofReal_im]; exact him)
  have e1 : ω⁻¹ * (s : ℂ) = 1 - (r : ℂ) := by linear_combination -hz
  have hne : (1 : ℂ) - (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact_mod_cast (by linarith : (0 : ℝ) < 1 - r).ne'
  have hm : (s : ℂ) = ω * (1 - (r : ℂ)) := by
    rw [← e1, ← mul_assoc, mul_inv_cancel₀ hω0, one_mul]
  have hωe : ω = (s : ℂ) / (1 - (r : ℂ)) := eq_div_of_mul_eq hne hm.symm
  apply hω (s / (1 - r))
  · rw [div_le_one (by linarith)]; linarith
  · rw [hωe]; push_cast; ring

theorem deriv1 (ω : ℂ) (hω : ∀ x : ℝ, x ≤ 1 → ω ≠ (x : ℂ)) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun t : ℝ => (1 / (2 * (Real.pi : ℂ))) *
        Complex.log (1 - ω⁻¹ * ((Real.exp (-(2 * Real.pi * t)) : ℝ) : ℂ)))
      (1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1)) t := by
  have hω0 : ω ≠ 0 := fun h => hω 0 (by norm_num) (by simp [h])
  have hs0 : 0 < Real.exp (-(2 * Real.pi * t)) := Real.exp_pos _
  have hs1 : Real.exp (-(2 * Real.pi * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hsl := slit ω hω _ hs0 hs1
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(2 * Real.pi * x)))
      (Real.exp (-(2 * Real.pi * t)) * -(2 * Real.pi * 1)) t :=
    ((hasDerivAt_id' t).const_mul (2 * Real.pi)).neg.exp
  have h3 := (h1.ofReal_comp.const_mul ω⁻¹).const_sub 1
  have h5 := (h3.clog_real hsl).const_mul (1 / (2 * (Real.pi : ℂ)))
  refine h5.congr_deriv ?_
  have he : Real.exp (-(2 * Real.pi * t)) = (Real.exp (2 * Real.pi * t))⁻¹ := Real.exp_neg _
  have hE : (Real.exp (2 * Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hg := Complex.slitPlane_ne_zero hsl
  rw [he] at hg ⊢
  generalize Real.exp (2 * Real.pi * t) = E at hg hE ⊢
  push_cast at hg ⊢
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd : ω * (E : ℂ) - 1 ≠ 0 := by
    intro h0
    apply hg
    field_simp
    linear_combination h0
  field_simp
  try ring

end OMA.P02045

open OMA.P02045 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02045.main := by
  intro ω hω
  have hω0 : ω ≠ 0 := fun h => hω 0 (by norm_num) (by simp [h])
  -- lower bound on the distance from ω to [0,1]
  obtain ⟨s0, hs0, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_isMinOn
    (Set.nonempty_Icc.2 zero_le_one)
    ((continuous_const.sub Complex.continuous_ofReal).norm.continuousOn :
      ContinuousOn (fun s : ℝ => ‖ω - (s : ℂ)‖) _)
  have hc : 0 < ‖ω - (s0 : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 (hω s0 hs0.2))
  set c := ‖ω - (s0 : ℂ)‖ with hcdef
  have hbound : ∀ t : ℝ, 0 ≤ t →
      ‖1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1)‖ ≤ c⁻¹ * Real.exp (-(2 * Real.pi) * t) := by
    intro t ht
    set e := Real.exp (2 * Real.pi * t) with hedef
    have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
    have he0 : 0 < e := by linarith
    have hs : Real.exp (-(2 * Real.pi) * t) = e⁻¹ := by rw [neg_mul, Real.exp_neg]
    have hmem : e⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ he1⟩
    have hle : c ≤ ‖ω - ((e⁻¹ : ℝ) : ℂ)‖ := hmin hmem
    have hee : (e : ℂ) * ((e⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ he0.ne', Complex.ofReal_one]
    have key : ω * (e : ℂ) - 1 = (e : ℂ) * (ω - ((e⁻¹ : ℝ) : ℂ)) := by
      linear_combination hee
    have hn : ‖ω * (e : ℂ) - 1‖ = e * ‖ω - ((e⁻¹ : ℝ) : ℂ)‖ := by
      rw [key, norm_mul, Complex.norm_of_nonneg he0.le]
    rw [hs, norm_div, norm_one, hn]
    rw [one_div, ← mul_inv, mul_comm c e]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hle he0.le)
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => 1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1)) (Set.Ioi 0) := by
    refine MeasureTheory.Integrable.mono'
      ((exp_neg_integrableOn_Ioi 0 (by positivity : (0 : ℝ) < 2 * Real.pi)).const_mul c⁻¹)
      ?_ ?_
    · exact (by fun_prop : Measurable
        (fun t : ℝ => 1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1))).aestronglyMeasurable
    · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi
        (fun t ht => hbound t (le_of_lt ht))
  have hlim : Filter.Tendsto (fun t : ℝ => (1 / (2 * (Real.pi : ℂ))) *
        Complex.log (1 - ω⁻¹ * ((Real.exp (-(2 * Real.pi * t)) : ℝ) : ℂ)))
      Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi * t))) Filter.atTop
        (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop (by positivity))
    have hc1 : Filter.Tendsto (fun t : ℝ => 1 - ω⁻¹ * ((Real.exp (-(2 * Real.pi * t)) : ℝ) : ℂ))
        Filter.atTop (nhds 1) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp hexp).const_mul ω⁻¹ |>.const_sub 1
      simpa using this
    have hl := ((continuousAt_clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp
      hc1).const_mul (1 / (2 * (Real.pi : ℂ)))
    simpa using hl
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (deriv1 ω hω 0 le_rfl).continuousAt.continuousWithinAt
    (fun t ht => deriv1 ω hω t (le_of_lt ht)) hint hlim]
  simp
  ring
