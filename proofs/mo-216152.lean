import OMAStatements.S_mo_216152
import Mathlib

open MeasureTheory Set Complex

theorem OMA.solution : type_of% @OMA.S_mo_216152.main := by
  intro a c ha
  let b : ℝ := a ^ (-c)
  have hb : 0 < b := Real.rpow_pos_of_pos ha (-c)
  let f : ℝ → ℝ := fun x => b * Real.exp (-b * x)
  have hbase_int : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi (0 : ℝ)) := by
    have h := Real.GammaIntegral_convergent (s := (1 : ℝ)) zero_lt_one
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp [Real.rpow_zero]
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(b * x))) (Ioi (0 : ℝ)) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x)) 0 hb).mpr (by
        simpa [mul_zero] using hbase_int)
      simpa using this
    have h2 : IntegrableOn (fun x : ℝ => b * Real.exp (-(b * x))) (Ioi (0 : ℝ)) :=
      h1.const_mul b
    refine h2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [f, neg_mul]
  have hf_mass : ∫ x in Ioi (0 : ℝ), f x = 1 := by
    have h1 : ∫ x in Ioi (0 : ℝ), Real.exp (-x) = 1 := by
      have hG := Real.Gamma_eq_integral (s := (1 : ℝ)) zero_lt_one
      rw [Real.Gamma_one] at hG
      rw [hG]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      simp [Real.rpow_zero]
    have h2 : ∫ x in Ioi (0 : ℝ), f x = b * ∫ x in Ioi (0 : ℝ), Real.exp (-(b * x)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp [f, neg_mul]
    rw [h2, MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) 0 hb,
      mul_zero, smul_eq_mul, h1, mul_one, mul_inv_cancel₀ hb.ne']
  refine ⟨f, ⟨by unfold f; fun_prop, fun x _ => by unfold f; positivity, hf_int, hf_mass⟩, ?_⟩
  intro s hs
  have hmc0 : MellinConvergent (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) s := by
    have h := Complex.GammaIntegral_convergent hs
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp [smul_eq_mul, mul_comm]
  have hmc1 : MellinConvergent (fun x : ℝ => ((Real.exp (-(b * x)) : ℝ) : ℂ)) s :=
    (MellinConvergent.comp_mul_left (f := fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) hb).mpr hmc0
  have hmc2 : MellinConvergent (fun x : ℝ => (b : ℂ) • ((Real.exp (-(b * x)) : ℝ) : ℂ)) s :=
    hmc1.const_smul (b : ℂ)
  have hf_eq : (fun x : ℝ => (f x : ℂ)) = fun x : ℝ => (b : ℂ) • ((Real.exp (-(b * x)) : ℝ) : ℂ) := by
    ext x
    simp [f, smul_eq_mul, neg_mul]
  constructor
  · rw [hf_eq]; exact hmc2
  · rw [hf_eq, mellin_const_smul, mellin_comp_mul_left (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) s hb]
    have hmG : mellin (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) s = Complex.Gamma s := by
      rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral_eq_mellin]
    rw [hmG, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    congr 1
    have hpow : (b : ℂ) * (b : ℂ) ^ (-s) = (b : ℂ) ^ ((1 : ℂ) - s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hb.ne'), Complex.cpow_one]
    rw [hpow]
    dsimp only [b]
    rw [← Complex.cpow_mul_ofReal_nonneg ha.le]
    congr 1
    push_cast
    ring
