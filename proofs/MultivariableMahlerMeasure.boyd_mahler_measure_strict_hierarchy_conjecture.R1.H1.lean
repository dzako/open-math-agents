import OMAReductions.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1

/-!
# Effective Logarithmic Integration by Finite Rational Moments (`MultivariableMahlerMeasure.R1.H1`)

Credit: @longvvy
-/

namespace OMA.P_MultivariableMahlerMeasure_R1_H1

open MvPolynomial MultivariableMahlerMeasure MeasureTheory Finset
open scoped BigOperators

/- ### Module 1: Parseval's Identity on the Unit Torus & Integral Representation of `approx` -/

lemma integral_exp_two_pi_I_mul_int (m : ℤ) :
    (∫ t in Set.Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)) =
      if m = 0 then (1 : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm]
    set c : ℂ := 2 * Real.pi * (m : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) Complex.I_ne_zero
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hm
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.div_const c
      have hmul : Complex.exp (c * (t : ℂ)) * c / c =
          Complex.exp (2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I) := by
        rw [mul_div_cancel_right₀ _ hc]
        congr 1; dsimp [c]; ring
      simpa [hmul] using h2
    have hcont : Continuous (fun t : ℝ => Complex.exp (2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp c = 1 := by
      have heq : c = (m : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [c]; ring
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]

lemma integral_torus_prod_exp : ∀ {d : ℕ} (m : Fin d → ℤ),
    (∫ x in Set.Icc (0 : Fin d → ℝ) 1,
        ∏ j : Fin d, Complex.exp (2 * Real.pi * (m j : ℂ) * (x j : ℂ) * Complex.I)) =
      if m = 0 then (1 : ℂ) else 0
  | 0, m => by
    have hm : m = 0 := Subsingleton.elim m 0
    subst hm
    simp [Measure.real]
  | d + 1, m => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let s := Set.Icc (0 : ℝ) 1
    let u := Set.Icc (0 : Fin d → ℝ) 1
    have hpre : e ⁻¹' (s ×ˢ u) = Set.Icc (0 : Fin (d + 1) → ℝ) 1 := by
      ext x
      change ((0 ≤ x 0 ∧ x 0 ≤ 1) ∧
        (∀ j, 0 ≤ x ((0 : Fin (d + 1)).succAbove j)) ∧
        (∀ j, x ((0 : Fin (d + 1)).succAbove j) ≤ 1)) ↔
        (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ 1)
      rw [(0 : Fin (d + 1)).forall_iff_succAbove (P := fun j => 0 ≤ x j),
        (0 : Fin (d + 1)).forall_iff_succAbove (P := fun j => x j ≤ 1)]
      tauto
    let f1 : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * (m 0 : ℂ) * (t : ℂ) * Complex.I)
    let f2 : (Fin d → ℝ) → ℂ := fun y =>
      ∏ j : Fin d, Complex.exp (2 * Real.pi * (m j.succ : ℂ) * (y j : ℂ) * Complex.I)
    have hfun : ∀ x : Fin (d + 1) → ℝ,
        (∏ j : Fin (d + 1), Complex.exp (2 * Real.pi * (m j : ℂ) * (x j : ℂ) * Complex.I)) =
          f1 (e x).1 * f2 (e x).2 := by
      intro x
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hfun]
    rw [← hpre,
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).setIntegral_preimage_emb
        e.measurableEmbedding (fun z => f1 z.1 * f2 z.2) (s ×ˢ u)]
    change (∫ z in s ×ˢ u, f1 z.1 * f2 z.2 ∂(volume.prod volume)) = _
    rw [← Measure.prod_restrict, MeasureTheory.integral_prod_mul f1 f2]
    rw [integral_exp_two_pi_I_mul_int (m 0), integral_torus_prod_exp (fun j : Fin d => m j.succ)]
    by_cases hm : m = 0
    · subst hm; simp; rfl
    · rw [if_neg hm]
      by_cases h0 : m 0 = 0
      · have hrest : (fun j : Fin d => m j.succ) ≠ 0 := by
          intro h
          apply hm
          ext j
          refine Fin.cases h0 (fun k => congr_fun h k) j
        rw [if_pos h0, if_neg hrest, mul_zero]
      · rw [if_neg h0, zero_mul]

lemma continuous_eval_torusPoint {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Continuous (fun x : Fin d → ℝ => eval (torusPoint x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact continuous_const
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f i ih =>
    simp only [map_mul, eval_X]
    refine ih.mul ?_
    unfold torusPoint
    fun_prop

lemma parseval_torus {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) :
    (∫ x in Set.Icc (0 : Fin d → ℝ) 1,
        ‖eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) Q)‖ ^ 2) =
      ∑ a ∈ Q.support, ((Q.coeff a : ℤ) : ℝ) ^ 2 := by
  set Qℂ := MvPolynomial.map (Int.castRingHom ℂ) Q
  have hnorm_sq : ∀ x : Fin d → ℝ,
      ((‖eval (torusPoint x) Qℂ‖ ^ 2 : ℝ) : ℂ) =
        eval (torusPoint x) Qℂ * starRingEnd ℂ (eval (torusPoint x) Qℂ) := by
    intro x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hexpand : ∀ x : Fin d → ℝ,
      ((‖eval (torusPoint x) Qℂ‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ Q.support, ∑ b ∈ Q.support,
          (((Q.coeff a : ℤ) : ℂ) * ((Q.coeff b : ℤ) : ℂ)) *
            ∏ j : Fin d, Complex.exp (2 * Real.pi * (((a j : ℤ) - (b j : ℤ)) : ℂ) * (x j : ℂ) * Complex.I) := by
    intro x
    rw [hnorm_sq x]
    have heval : eval (torusPoint x) Qℂ =
        ∑ a ∈ Q.support, ((Q.coeff a : ℤ) : ℂ) *
          ∏ j : Fin d, Complex.exp (2 * Real.pi * ((a j : ℕ) : ℂ) * (x j : ℂ) * Complex.I) := by
      conv_lhs => dsimp only [Qℂ]; rw [Q.as_sum]
      simp only [map_sum, map_monomial, eval_monomial, Int.coe_castRingHom]
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ a.support) _ (fun _ _ => pow_zero _)]
      apply Finset.prod_congr rfl
      intro j _
      unfold torusPoint
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    have hconj : starRingEnd ℂ (eval (torusPoint x) Qℂ) =
        ∑ b ∈ Q.support, ((Q.coeff b : ℤ) : ℂ) *
          ∏ j : Fin d, Complex.exp (-(2 * Real.pi * ((b j : ℕ) : ℂ) * (x j : ℂ) * Complex.I)) := by
      rw [heval, map_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [map_mul, map_intCast, map_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_natCast, Complex.conj_I]
      ring
    rw [hconj, heval, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hprod :
        (∏ j : Fin d, Complex.exp (2 * Real.pi * ((a j : ℕ) : ℂ) * (x j : ℂ) * Complex.I)) *
          (∏ j : Fin d, Complex.exp (-(2 * Real.pi * ((b j : ℕ) : ℂ) * (x j : ℂ) * Complex.I))) =
        ∏ j : Fin d, Complex.exp (2 * Real.pi * (((a j : ℤ) - (b j : ℤ)) : ℂ) * (x j : ℂ) * Complex.I) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_mul_mul_comm, hprod]
  have hcomp : ((∫ x in Set.Icc (0 : Fin d → ℝ) 1, ‖eval (torusPoint x) Qℂ‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ Q.support, (((Q.coeff a : ℤ) : ℂ) ^ 2) := by
    have hofReal : ((∫ x in Set.Icc (0 : Fin d → ℝ) 1, ‖eval (torusPoint x) Qℂ‖ ^ 2 : ℝ) : ℂ) =
        ∫ x in Set.Icc (0 : Fin d → ℝ) 1, ((‖eval (torusPoint x) Qℂ‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (f := fun x : Fin d → ℝ => ‖eval (torusPoint x) Qℂ‖ ^ 2)
        (μ := volume.restrict (Set.Icc (0 : Fin d → ℝ) 1))).symm
    rw [hofReal]
    simp_rw [hexpand]
    have hint_term : ∀ a b : Fin d →₀ ℕ,
        IntegrableOn (fun x : Fin d → ℝ =>
          (((Q.coeff a : ℤ) : ℂ) * ((Q.coeff b : ℤ) : ℂ)) *
            ∏ j : Fin d, Complex.exp (2 * Real.pi * (((a j : ℤ) - (b j : ℤ)) : ℂ) * (x j : ℂ) * Complex.I))
          (Set.Icc (0 : Fin d → ℝ) 1) volume := by
      intro a b
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      have hcont : Continuous (fun x : Fin d → ℝ =>
          (((Q.coeff a : ℤ) : ℂ) * ((Q.coeff b : ℤ) : ℂ)) *
            ∏ j : Fin d, Complex.exp (2 * Real.pi * (((a j : ℤ) - (b j : ℤ)) : ℂ) * (x j : ℂ) * Complex.I)) := by
        fun_prop
      exact hcont.continuousOn
    rw [MeasureTheory.integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hint_term a b))]
    apply Finset.sum_congr rfl
    intro a ha
    rw [MeasureTheory.integral_finsetSum _ (fun b _ => hint_term a b)]
    have hinner : ∀ b ∈ Q.support,
        (∫ x in Set.Icc (0 : Fin d → ℝ) 1,
          (((Q.coeff a : ℤ) : ℂ) * ((Q.coeff b : ℤ) : ℂ)) *
            ∏ j : Fin d, Complex.exp (2 * Real.pi * (((a j : ℤ) - (b j : ℤ)) : ℂ) * (x j : ℂ) * Complex.I)) =
        if b = a then (((Q.coeff a : ℤ) : ℂ) ^ 2) else 0 := by
      intro b _
      rw [MeasureTheory.integral_const_mul]
      have hm := integral_torus_prod_exp (fun j : Fin d => (a j : ℤ) - (b j : ℤ))
      simp only [Int.cast_sub] at hm
      rw [hm]
      have heq_iff : (fun j : Fin d => (a j : ℤ) - (b j : ℤ)) = 0 ↔ b = a := by
        constructor
        · intro h; ext j
          have hj := congr_fun h j
          dsimp at hj; omega
        · rintro rfl; ext j; simp
      by_cases hba : b = a
      · subst hba
        rw [if_pos (heq_iff.mpr rfl), if_pos rfl, mul_one, sq]
      · rw [if_neg (mt heq_iff.mp hba), if_neg hba, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ a, if_pos ha]
  have hre := congrArg Complex.re hcomp
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  apply Finset.sum_congr rfl
  intro a _
  norm_cast

lemma norm_eval_torus_le {d : ℕ} (P : MvPolynomial (Fin d) ℤ) (x : Fin d → ℝ) :
    ‖eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) P)‖ ≤
      ∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ) := by
  set Pℂ := MvPolynomial.map (Int.castRingHom ℂ) P
  have heval : eval (torusPoint x) Pℂ =
      ∑ a ∈ P.support, ((P.coeff a : ℤ) : ℂ) * a.prod (fun j k => (torusPoint x j) ^ k) := by
    conv_lhs => dsimp only [Pℂ]; rw [P.as_sum]
    simp only [map_sum, map_monomial, eval_monomial, Int.coe_castRingHom]
  rw [heval]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, Finsupp.prod, norm_prod]
  have hprod1 : ∏ j ∈ a.support, ‖(torusPoint x j) ^ (a j)‖ = 1 :=
    Finset.prod_eq_one fun j _ => by rw [norm_pow, norm_torusPoint, one_pow]
  rw [hprod1, mul_one, Complex.norm_intCast]
  simp [Int.cast_abs]

lemma approx_eq_integral {d : ℕ} (P : MvPolynomial (Fin d) ℤ) (B K : ℕ) :
    ((∑ j ∈ Finset.range K, (1 / (j + 1 : ℚ)) *
        ∑ h ∈ Finset.range (j + 2),
          ((j + 1).choose h : ℚ) * (-1 : ℚ) ^ h / (B : ℚ) ^ (2 * h) *
            ∑ a ∈ (P ^ h).support, (((P ^ h).coeff a : ℤ) : ℚ) ^ 2 : ℚ) : ℝ) =
      ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
        ∑ j ∈ Finset.range K,
          (1 - ‖eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) P)‖ ^ 2 / (B : ℝ) ^ 2) ^ (j + 1) /
            (j + 1 : ℝ) := by
  set Pℂ := MvPolynomial.map (Int.castRingHom ℂ) P
  set u : (Fin d → ℝ) → ℝ := fun x => ‖eval (torusPoint x) Pℂ‖ ^ 2 / (B : ℝ) ^ 2
  have hu_cont : Continuous u := by
    dsimp [u]
    exact ((continuous_eval_torusPoint Pℂ).norm.pow 2).div_const _
  have hint_j : ∀ j : ℕ,
      IntegrableOn (fun x : Fin d → ℝ => (1 - u x) ^ (j + 1) / (j + 1 : ℝ))
        (Set.Icc (0 : Fin d → ℝ) 1) volume := fun j =>
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  rw [MeasureTheory.integral_finsetSum _ (fun j _ => hint_j j)]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  have hbinom : ∀ x : Fin d → ℝ,
      (1 - u x) ^ (j + 1) / (j + 1 : ℝ) =
        (1 / (j + 1 : ℝ)) *
          ∑ h ∈ Finset.range (j + 2),
            (((j + 1).choose h : ℝ) * (-1 : ℝ) ^ h / (B : ℝ) ^ (2 * h)) *
              ‖eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) (P ^ h))‖ ^ 2 := by
    intro x
    rw [sub_eq_add_neg, add_comm 1, add_pow, div_eq_inv_mul, one_div]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    rw [one_pow, mul_one, map_pow, map_pow, norm_pow]
    dsimp [u]
    rw [neg_eq_neg_one_mul, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm 2 h]
    ring
  simp_rw [hbinom]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hint_h : ∀ h : ℕ,
      IntegrableOn (fun x : Fin d → ℝ =>
        (((j + 1).choose h : ℝ) * (-1 : ℝ) ^ h / (B : ℝ) ^ (2 * h)) *
          ‖eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) (P ^ h))‖ ^ 2)
        (Set.Icc (0 : Fin d → ℝ) 1) volume := fun h =>
    (Continuous.continuousOn (by
      exact continuous_const.mul ((continuous_eval_torusPoint _).norm.pow 2))).integrableOn_compact isCompact_Icc
  rw [MeasureTheory.integral_finsetSum _ (fun h _ => hint_h h)]
  apply Finset.sum_congr rfl
  intro h _
  rw [MeasureTheory.integral_const_mul, parseval_torus (P ^ h)]

/- ### Module 2: Cartan's Lemma on `S¹` and `d`-Dimensional Torus Sublevel Bound -/

lemma two_mul_le_sin_pi_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 ≤ Real.pi * x := by positivity
  have h2 : Real.pi * x ≤ Real.pi / 2 := by nlinarith
  have hsin := Real.mul_le_sin h1 h2
  have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
  linarith

lemma norm_exp_sub_exp_eq (θ θ₀ : ℝ) :
    ‖Complex.exp (2 * Real.pi * θ * Complex.I) - Complex.exp (2 * Real.pi * θ₀ * Complex.I)‖ =
      2 * |Real.sin (Real.pi * (θ - θ₀))| := by
  have hfac :
      Complex.exp (2 * Real.pi * θ * Complex.I) - Complex.exp (2 * Real.pi * θ₀ * Complex.I) =
        Complex.exp (Real.pi * (θ + θ₀) * Complex.I) *
          (Complex.exp (Real.pi * (θ - θ₀) * Complex.I) -
            Complex.exp (-(Real.pi * (θ - θ₀) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> (congr 1; ring)
  rw [hfac, norm_mul]
  have hnorm1 : ‖Complex.exp (Real.pi * (θ + θ₀) * Complex.I)‖ = 1 := by
    have h := Complex.norm_exp_ofReal_mul_I (Real.pi * (θ + θ₀))
    push_cast at h; exact h
  rw [hnorm1, one_mul]
  have hsin : Complex.exp (Real.pi * (θ - θ₀) * Complex.I) -
      Complex.exp (-(Real.pi * (θ - θ₀) * Complex.I)) =
      2 * Complex.I * Complex.sin (Real.pi * (θ - θ₀)) := by
    rw [Complex.sin]
    have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      show (Real.pi : ℂ) * ((θ : ℂ) - (θ₀ : ℂ)) = ((Real.pi * (θ - θ₀) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]

lemma circle_disk_measure_le (a : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume ({θ ∈ Set.Icc (0 : ℝ) 1 | ‖Complex.exp (2 * Real.pi * θ * Complex.I) - a‖ ≤ ρ}) ≤
      ENNReal.ofReal ρ := by
  set S := {θ ∈ Set.Icc (0 : ℝ) 1 | ‖Complex.exp (2 * Real.pi * θ * Complex.I) - a‖ ≤ ρ}
  by_cases hρ1 : 1 ≤ ρ
  · calc volume S ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono (fun _ hx => hx.1)
      _ = ENNReal.ofReal (1 - 0) := Real.volume_Icc
      _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hρ1
    by_cases hne : S.Nonempty
    · obtain ⟨θ₀, hθ₀_Icc, hθ₀_d⟩ := hne
      have hsub_u : ∀ θ ∈ S,
          θ ∈ Set.Icc (0 : ℝ) (θ₀ - 1 + ρ / 2) ∪
              Set.Icc (θ₀ - ρ / 2) (θ₀ + ρ / 2) ∪
              Set.Icc (θ₀ + 1 - ρ / 2) 1 := by
        intro θ ⟨hθ_Icc, hθ_d⟩
        have htri : ‖Complex.exp (2 * Real.pi * θ * Complex.I) -
            Complex.exp (2 * Real.pi * θ₀ * Complex.I)‖ ≤ 2 * ρ := by
          calc _ = ‖(Complex.exp (2 * Real.pi * θ * Complex.I) - a) -
                    (Complex.exp (2 * Real.pi * θ₀ * Complex.I) - a)‖ := by ring_nf
            _ ≤ ‖Complex.exp (2 * Real.pi * θ * Complex.I) - a‖ +
                ‖Complex.exp (2 * Real.pi * θ₀ * Complex.I) - a‖ := norm_sub_le _ _
            _ ≤ ρ + ρ := add_le_add hθ_d hθ₀_d
            _ = 2 * ρ := by ring
        rw [norm_exp_sub_exp_eq] at htri
        have hsin_le : |Real.sin (Real.pi * (θ - θ₀))| ≤ ρ := by linarith
        set u := θ - θ₀
        have hu_lo : -1 ≤ u := by linarith [hθ_Icc.1, hθ₀_Icc.2]
        have hu_hi : u ≤ 1 := by linarith [hθ_Icc.2, hθ₀_Icc.1]
        by_cases h1 : |u| ≤ 1 / 2
        · have habs : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
            have hle := two_mul_le_sin_pi_mul (abs_nonneg u) h1
            have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
              rcases le_total 0 u with hu | hu
              · rw [abs_of_nonneg hu, abs_of_nonneg]
                exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, h1, abs_of_nonneg hu])
              · have hneg : 0 ≤ Real.sin (Real.pi * (-u)) :=
                  Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
                    (by nlinarith [Real.pi_pos, h1, abs_of_nonpos hu])
                rw [abs_of_nonpos hu, ← abs_neg (Real.sin (Real.pi * u)), ← Real.sin_neg,
                    show -(Real.pi * u) = Real.pi * (-u) by ring, abs_of_nonneg hneg]
            linarith
          have hu_small : |u| ≤ ρ / 2 := by linarith
          rw [abs_le] at hu_small
          exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
        · push Not at h1
          rcases le_total 0 u with hu | hu
          · have hu_gt : 1 / 2 < u := by rwa [abs_of_nonneg hu] at h1
            have hcomp : 2 * (1 - u) ≤ |Real.sin (Real.pi * u)| := by
              have hle := two_mul_le_sin_pi_mul (by linarith : 0 ≤ 1 - u) (by linarith : 1 - u ≤ 1 / 2)
              have hsin_eq : Real.sin (Real.pi * (1 - u)) = Real.sin (Real.pi * u) := by
                rw [mul_sub, mul_one, Real.sin_pi_sub]
              rw [hsin_eq] at hle
              exact hle.trans (le_abs_self _)
            have hu_near1 : 1 - ρ / 2 ≤ u := by linarith
            exact Or.inr ⟨by linarith, hθ_Icc.2⟩
          · have hu_lt : u < -(1 / 2) := by
              have := abs_of_nonpos hu; linarith
            have hcomp : 2 * (1 + u) ≤ |Real.sin (Real.pi * u)| := by
              have hle := two_mul_le_sin_pi_mul (by linarith : 0 ≤ 1 + u) (by linarith : 1 + u ≤ 1 / 2)
              have hsin_eq : Real.sin (Real.pi * (1 + u)) = -Real.sin (Real.pi * u) := by
                rw [mul_add, mul_one, add_comm, Real.sin_add_pi]
              rw [hsin_eq] at hle
              exact hle.trans (neg_le_abs _)
            have hu_nearm1 : u ≤ -1 + ρ / 2 := by linarith
            exact Or.inl (Or.inl ⟨hθ_Icc.1, by linarith⟩)
      -- Intersect with [0, 1] and sum the 3 interval lengths
      have hsub_inter : S ⊆
          Set.Icc (0 : ℝ) (θ₀ - 1 + ρ / 2) ∪
          Set.Icc (max 0 (θ₀ - ρ / 2)) (min 1 (θ₀ + ρ / 2)) ∪
          Set.Icc (θ₀ + 1 - ρ / 2) 1 := by
        intro θ hθ
        rcases hsub_u θ hθ with (hA | hB) | hC
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr ⟨max_le hθ.1.1 hB.1, le_min hθ.1.2 hB.2⟩)
        · exact Or.inr hC
      have hvol : volume S ≤
          ENNReal.ofReal (θ₀ - 1 + ρ / 2 - 0) +
          ENNReal.ofReal (min 1 (θ₀ + ρ / 2) - max 0 (θ₀ - ρ / 2)) +
          ENNReal.ofReal (1 - (θ₀ + 1 - ρ / 2)) := by
        calc volume S
            ≤ volume (Set.Icc (0 : ℝ) (θ₀ - 1 + ρ / 2) ∪
                Set.Icc (max 0 (θ₀ - ρ / 2)) (min 1 (θ₀ + ρ / 2)) ∪
                Set.Icc (θ₀ + 1 - ρ / 2) 1) := measure_mono hsub_inter
          _ ≤ volume (Set.Icc (0 : ℝ) (θ₀ - 1 + ρ / 2) ∪
                Set.Icc (max 0 (θ₀ - ρ / 2)) (min 1 (θ₀ + ρ / 2))) +
              volume (Set.Icc (θ₀ + 1 - ρ / 2) 1) := measure_union_le _ _
          _ ≤ volume (Set.Icc (0 : ℝ) (θ₀ - 1 + ρ / 2)) +
              volume (Set.Icc (max 0 (θ₀ - ρ / 2)) (min 1 (θ₀ + ρ / 2))) +
              volume (Set.Icc (θ₀ + 1 - ρ / 2) 1) := add_le_add (measure_union_le _ _) le_rfl
          _ = _ := by rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
      refine hvol.trans ?_
      have hlen : max 0 (θ₀ - 1 + ρ / 2 - 0) +
          max 0 (min 1 (θ₀ + ρ / 2) - max 0 (θ₀ - ρ / 2)) +
          max 0 (1 - (θ₀ + 1 - ρ / 2)) ≤ ρ := by
        have h0 : 0 ≤ θ₀ := hθ₀_Icc.1
        have h1 : θ₀ ≤ 1 := hθ₀_Icc.2
        rcases le_total θ₀ (ρ / 2) with ha | ha
        · -- θ₀ ≤ ρ/2 < 1/2
          have hm1 : θ₀ - 1 + ρ / 2 - 0 ≤ 0 := by linarith
          have hm2 : θ₀ + ρ / 2 ≤ 1 := by linarith
          have hm3 : θ₀ - ρ / 2 ≤ 0 := by linarith
          rw [max_eq_left hm1, min_eq_right hm2, max_eq_left hm3]
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]
          linarith
        · rcases le_total (1 - ρ / 2) θ₀ with hb | hb
          · -- θ₀ ≥ 1 - ρ/2 > 1/2
            have hm1 : 1 - (θ₀ + 1 - ρ / 2) ≤ 0 := by linarith
            have hm2 : 1 ≤ θ₀ + ρ / 2 := by linarith
            have hm3 : 0 ≤ θ₀ - ρ / 2 := by linarith
            rw [max_eq_left hm1, min_eq_left hm2, max_eq_right hm3]
            rw [max_eq_right (by linarith), max_eq_right (by linarith)]
            linarith
          · -- ρ/2 ≤ θ₀ ≤ 1 - ρ/2
            have hm1 : θ₀ - 1 + ρ / 2 - 0 ≤ 0 := by linarith
            have hm2 : 1 - (θ₀ + 1 - ρ / 2) ≤ 0 := by linarith
            have hm3 : θ₀ + ρ / 2 ≤ 1 := by linarith
            have hm4 : 0 ≤ θ₀ - ρ / 2 := by linarith
            rw [max_eq_left hm1, max_eq_left hm2, min_eq_right hm3, max_eq_right hm4]
            rw [max_eq_right (by linarith)]
            linarith
      have hofmax : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max 0 x) := fun x => by
        rcases le_total 0 x with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      calc ENNReal.ofReal (θ₀ - 1 + ρ / 2 - 0) +
            ENNReal.ofReal (min 1 (θ₀ + ρ / 2) - max 0 (θ₀ - ρ / 2)) +
            ENNReal.ofReal (1 - (θ₀ + 1 - ρ / 2))
          = ENNReal.ofReal (max 0 (θ₀ - 1 + ρ / 2 - 0)) +
            ENNReal.ofReal (max 0 (min 1 (θ₀ + ρ / 2) - max 0 (θ₀ - ρ / 2))) +
            ENNReal.ofReal (max 0 (1 - (θ₀ + 1 - ρ / 2))) := by
              rw [hofmax, hofmax (min _ _ - _), hofmax (1 - _)]
        _ = ENNReal.ofReal (max 0 (θ₀ - 1 + ρ / 2 - 0) +
              max 0 (min 1 (θ₀ + ρ / 2) - max 0 (θ₀ - ρ / 2)) +
              max 0 (1 - (θ₀ + 1 - ρ / 2))) := by
              rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _),
                  ← ENNReal.ofReal_add (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)]
        _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal hlen
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact zero_le

/-- Greedy disk-covering step of Cartan's Lemma. -/
lemma cartan_greedy (h : ℝ) (hh : 0 < h) :
    ∀ n : ℕ, ∀ S : Multiset ℂ, S.card = n →
      ∃ disks : List (ℂ × ℝ),
        (∀ d ∈ disks, 0 ≤ d.2) ∧
        (disks.map Prod.snd).sum ≤ 2 * (n : ℝ) * h ∧
        ∀ z : ℂ, (∀ d ∈ disks, d.2 < ‖z - d.1‖) →
          ∀ k : ℕ, 1 ≤ k → (S.filter (fun r => ‖z - r‖ ≤ (k : ℝ) * h)).card < k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard
    by_cases hn0 : n = 0
    · subst hn0
      have hS0 : S = 0 := Multiset.card_eq_zero.mp hScard
      refine ⟨[], by simp, by simp, fun z _ k hk => by simp [hS0]; omega⟩
    · classical
      let P_k : ℕ → Prop := fun k =>
        ∃ a : ℂ, k ≤ (S.filter (fun r => ‖r - a‖ ≤ (k : ℝ) * h)).card
      let Kset : Finset ℕ := (Finset.Icc 1 n).filter P_k
      have h1_mem : 1 ∈ Kset := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨le_rfl, by omega⟩, ?_⟩
        obtain ⟨a₀, ha₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < S.card)
        refine ⟨a₀, ?_⟩
        have hmem : a₀ ∈ S.filter (fun r => ‖r - a₀‖ ≤ ((1 : ℕ) : ℝ) * h) := by
          rw [Multiset.mem_filter]; refine ⟨ha₀, ?_⟩; simp; linarith
        exact Multiset.card_pos_iff_exists_mem.mpr ⟨a₀, hmem⟩
      have hK_ne : Kset.Nonempty := ⟨1, h1_mem⟩
      let m := Kset.max' hK_ne
      have hm_mem : m ∈ Kset := Finset.max'_mem Kset hK_ne
      have hm_Icc : 1 ≤ m ∧ m ≤ n := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
      obtain ⟨a, ha_cnt⟩ := (Finset.mem_filter.mp hm_mem).2
      have hm_max : ∀ k : ℕ, 1 ≤ k → k ≤ n → P_k k → k ≤ m := fun k hk1 hkn hPk =>
        Finset.le_max' Kset k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, hPk⟩)
      let S_in := S.filter (fun r => ‖r - a‖ ≤ (m : ℝ) * h)
      let S_rem := S.filter (fun r => ¬ (‖r - a‖ ≤ (m : ℝ) * h))
      have hSin_ge : m ≤ S_in.card := ha_cnt
      have hS_split : S = S_in + S_rem := (Multiset.filter_add_not _ S).symm
      have hcard_sum : S_in.card + S_rem.card = n := by
        rw [← Multiset.card_add, ← hS_split, hScard]
      have hSrem_lt : S_rem.card < n := by omega
      obtain ⟨disks_rem, hpos_rem, hsum_rem, hgood_rem⟩ := ih S_rem.card hSrem_lt S_rem rfl
      refine ⟨(a, 2 * (m : ℝ) * h) :: disks_rem, ?_, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · dsimp; positivity
        · exact hpos_rem d hd'
      · simp only [List.map_cons, List.sum_cons]
        have hSrem_le : (S_rem.card : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
          have : S_rem.card + m ≤ n := by omega
          have hcast : (S_rem.card : ℝ) + (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        nlinarith
      · intro z hz k hk1
        have hz_a : 2 * (m : ℝ) * h < ‖z - a‖ := hz (a, 2 * (m : ℝ) * h) (List.mem_cons_self ..)
        have hz_rem : ∀ d ∈ disks_rem, d.2 < ‖z - d.1‖ := fun d hd =>
          hz d (List.mem_cons_of_mem _ hd)
        by_cases hkn : n < k
        · have hle : (S.filter (fun r => ‖z - r‖ ≤ (k : ℝ) * h)).card ≤ S.card :=
            Multiset.card_le_card (Multiset.filter_le _ _)
          omega
        · push Not at hkn
          by_contra hge
          push Not at hge
          -- Suppose at least k points of S lie in B(z, k*h).
          have hPk_z : P_k k := by
            refine ⟨z, ?_⟩
            have hsym : S.filter (fun r => ‖r - z‖ ≤ (k : ℝ) * h) =
                S.filter (fun r => ‖z - r‖ ≤ (k : ℝ) * h) := by
              congr 1; ext r; rw [norm_sub_rev]
            rw [hsym]; exact hge
          have hkm : k ≤ m := hm_max k hk1 hkn hPk_z
          -- Can any of those points belong to S_in?
          have hdisj : S_in.filter (fun r => ‖z - r‖ ≤ (k : ℝ) * h) = 0 := by
            rw [Multiset.eq_zero_iff_forall_notMem]
            intro r hr
            rw [Multiset.mem_filter] at hr
            have hra : ‖r - a‖ ≤ (m : ℝ) * h := (Multiset.mem_filter.mp hr.1).2
            have hzr : ‖z - r‖ ≤ (k : ℝ) * h := hr.2
            have hza : ‖z - a‖ ≤ (k : ℝ) * h + (m : ℝ) * h := by
              calc ‖z - a‖ = ‖(z - r) + (r - a)‖ := by ring_nf
                _ ≤ ‖z - r‖ + ‖r - a‖ := norm_add_le _ _
                _ ≤ (k : ℝ) * h + (m : ℝ) * h := add_le_add hzr hra
            have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
            nlinarith
          have hfilt_eq : S.filter (fun r => ‖z - r‖ ≤ (k : ℝ) * h) =
              S_rem.filter (fun r => ‖z - r‖ ≤ (k : ℝ) * h) := by
            conv_lhs => rw [hS_split, Multiset.filter_add, hdisj, zero_add]
          have hlt := hgood_rem z hz_rem k hk1
          rw [← hfilt_eq] at hlt
          omega

lemma nat_factorial_ge_div_exp (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
    have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hterm.trans hsum
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hexp_pow : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at hexp
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) n)]
  rw [div_le_iff₀ hfac_pos] at hexp
  linarith

lemma cartan_prod_lower {S : Multiset ℂ} {h : ℝ} (hh : 0 < h) (hS : 1 ≤ S.card) (z : ℂ)
    (hgood : ∀ k : ℕ, 1 ≤ k → (S.filter (fun r => ‖z - r‖ ≤ (k : ℝ) * h)).card < k) :
    ((S.card : ℝ) * h / Real.exp 1) ^ S.card < (S.map (fun r => ‖z - r‖)).prod := by
  set n := S.card
  set L : List ℝ := (S.map (fun r => ‖z - r‖)).sort (· ≤ ·)
  have hLlen : L.length = n := by
    dsimp [L, n]; rw [Multiset.length_sort, Multiset.card_map]
  have hLperm : (L : Multiset ℝ) = S.map (fun r => ‖z - r‖) := Multiset.sort_eq _ _
  have hLprod : (S.map (fun r => ‖z - r‖)).prod = L.prod := by
    rw [← hLperm]; simp
  have hLsorted : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLi : ∀ i : Fin n, ((i.val + 1 : ℕ) : ℝ) * h < L[i.val]'(by omega) := by
    intro i
    by_contra hle
    push Not at hle
    have hcnt : i.val + 1 ≤ (L.filter (fun x => decide (x ≤ ((i.val + 1 : ℕ) : ℝ) * h))).length := by
      have htake : (L.take (i.val + 1)).length = i.val + 1 := by
        rw [List.length_take]; omega
      have hsub : ∀ j (hj : j < i.val + 1),
          (L.take (i.val + 1))[j]'(by rw [htake]; exact hj) ≤ ((i.val + 1 : ℕ) : ℝ) * h := by
        intro j hj
        rw [List.getElem_take]
        by_cases hji : j = i.val
        · subst hji; exact hle
        · have hjlt : j < i.val := by omega
          exact (List.pairwise_iff_getElem.mp hLsorted j i.val (by omega) (by omega) hjlt).trans hle
      have hfilt_take : (L.take (i.val + 1)).filter (fun x => decide (x ≤ ((i.val + 1 : ℕ) : ℝ) * h)) =
          L.take (i.val + 1) := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        simp only [decide_eq_true_eq]
        exact hsub j (by rw [htake] at hj; exact hj)
      have hle_len : ((L.take (i.val + 1)).filter (fun x => decide (x ≤ ((i.val + 1 : ℕ) : ℝ) * h))).length ≤
          (L.filter (fun x => decide (x ≤ ((i.val + 1 : ℕ) : ℝ) * h))).length := by
        have hdrop := List.take_append_drop (i.val + 1) L
        conv_rhs => rw [← hdrop, List.filter_append, List.length_append]
        omega
      rw [hfilt_take, htake] at hle_len
      exact hle_len
    have hcard_eq : (L.filter (fun x => decide (x ≤ ((i.val + 1 : ℕ) : ℝ) * h))).length =
        (S.filter (fun r => ‖z - r‖ ≤ ((i.val + 1 : ℕ) : ℝ) * h)).card := by
      have h1 : (L.filter (fun x => decide (x ≤ ((i.val + 1 : ℕ) : ℝ) * h))).length =
          ((L : Multiset ℝ).filter (fun x => x ≤ ((i.val + 1 : ℕ) : ℝ) * h)).card := by
        rw [Multiset.filter_coe, Multiset.coe_card]
      rw [h1, hLperm, Multiset.filter_map, Multiset.card_map]
      rfl
    have hlt := hgood (i.val + 1) (by omega)
    omega
  rw [hLprod]
  have hprod_fin : L.prod = ∏ i : Fin n, L[i.val]'(by omega) := by
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_getElem (by rw [List.length_ofFn, hLlen])
    intro i hi1 hi2
    simp
  rw [hprod_fin]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hprod_gt : (∏ i : Fin n, ((i.val + 1 : ℕ) : ℝ) * h) < ∏ i : Fin n, L[i.val]'(by omega) :=
    Finset.prod_lt_prod_of_nonempty (fun i _ => by positivity) (fun i _ => hLi i) hne
  have hfac_prod : (∏ i : Fin n, ((i.val + 1 : ℕ) : ℝ) * h) = (n.factorial : ℝ) * h ^ n := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Nat.cast_prod]
    congr 1
    rw [Fin.prod_univ_eq_prod_range (fun k => k + 1) n]
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
  calc ((n : ℝ) * h / Real.exp 1) ^ n
      = ((n : ℝ) / Real.exp 1) ^ n * h ^ n := by rw [mul_div_right_comm, mul_pow]
    _ ≤ (n.factorial : ℝ) * h ^ n := mul_le_mul_of_nonneg_right (nat_factorial_ge_div_exp n) (by positivity)
    _ = ∏ i : Fin n, ((i.val + 1 : ℕ) : ℝ) * h := hfac_prod.symm
    _ < ∏ i : Fin n, L[i.val]'(by omega) := hprod_gt

lemma monic_poly_circle_sublevel (p : Polynomial ℂ) (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    (δ : ℝ) (hδ : 0 < δ) :
    volume ({θ ∈ Set.Icc (0 : ℝ) 1 |
        ‖p.eval (Complex.exp (2 * Real.pi * θ * Complex.I))‖ ≤ δ}) ≤
      ENNReal.ofReal (2 * Real.exp 1 * δ ^ (1 / (p.natDegree : ℝ))) := by
  set k := p.natDegree
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hroots_card : p.roots.card = k := IsAlgClosed.card_roots_eq_natDegree
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := fun s =>
    Multiset.induction_on s (by simp) (fun a t ih => by simp [ih])
  have hprod_eval : ∀ z : ℂ, ‖p.eval z‖ = (p.roots.map (fun r => ‖z - r‖)).prod := by
    intro z
    have hp_eq := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hroots_card
    conv_lhs => rw [← hp_eq]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, hnorm_mprod, Multiset.map_map]
    congr 1
    ext r
    simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  set H : ℝ := Real.exp 1 * δ ^ (1 / (k : ℝ))
  have hH_pos : 0 < H := by dsimp [H]; positivity
  set h : ℝ := H / (k : ℝ)
  have hh_pos : 0 < h := div_pos hH_pos hk_pos
  obtain ⟨disks, hpos, hsum, hgood⟩ := cartan_greedy h hh_pos k p.roots hroots_card
  have hcover : {θ ∈ Set.Icc (0 : ℝ) 1 |
      ‖p.eval (Complex.exp (2 * Real.pi * θ * Complex.I))‖ ≤ δ} ⊆
      ⋃ d ∈ disks, {θ ∈ Set.Icc (0 : ℝ) 1 |
        ‖Complex.exp (2 * Real.pi * θ * Complex.I) - d.1‖ ≤ d.2} := by
    intro θ ⟨hθ_Icc, hθ_le⟩
    rw [Set.mem_iUnion₂]
    by_contra hnot
    push Not at hnot
    have hout : ∀ d ∈ disks, d.2 < ‖Complex.exp (2 * Real.pi * θ * Complex.I) - d.1‖ := by
      intro d hd
      have h1 := hnot d hd
      simp only [Set.mem_ofPred_eq, not_and, not_le] at h1
      exact h1 hθ_Icc
    have hlt := cartan_prod_lower hh_pos (by omega : 1 ≤ p.roots.card)
      (Complex.exp (2 * Real.pi * θ * Complex.I)) (hgood _ hout)
    rw [← hprod_eval, hroots_card] at hlt
    have hval : ((k : ℝ) * h / Real.exp 1) ^ k = δ := by
      have hkh : (k : ℝ) * h / Real.exp 1 = δ ^ (1 / (k : ℝ)) := by
        dsimp [h, H]
        have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        field_simp [hk_pos.ne', he]
      rw [hkh, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    rw [hval] at hlt
    linarith
  have hlist_vol : ∀ (L : List (ℂ × ℝ)), (∀ d ∈ L, 0 ≤ d.2) →
      volume (⋃ d ∈ L, {θ ∈ Set.Icc (0 : ℝ) 1 |
        ‖Complex.exp (2 * Real.pi * θ * Complex.I) - d.1‖ ≤ d.2}) ≤
        ENNReal.ofReal (L.map Prod.snd).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons d L ih =>
      intro hL
      have hd0 : 0 ≤ d.2 := hL d (List.mem_cons_self ..)
      have hL' : ∀ x ∈ L, 0 ≤ x.2 := fun x hx => hL x (List.mem_cons_of_mem _ hx)
      have hsum_nn : 0 ≤ (L.map Prod.snd).sum := List.sum_nonneg (by
        intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hL' x hx)
      have hunion : (⋃ x ∈ d :: L, {θ ∈ Set.Icc (0 : ℝ) 1 |
            ‖Complex.exp (2 * Real.pi * θ * Complex.I) - x.1‖ ≤ x.2}) =
          {θ ∈ Set.Icc (0 : ℝ) 1 | ‖Complex.exp (2 * Real.pi * θ * Complex.I) - d.1‖ ≤ d.2} ∪
          ⋃ x ∈ L, {θ ∈ Set.Icc (0 : ℝ) 1 |
            ‖Complex.exp (2 * Real.pi * θ * Complex.I) - x.1‖ ≤ x.2} := by
        ext θ; simp
      rw [hunion, List.map_cons, List.sum_cons, ENNReal.ofReal_add hd0 hsum_nn]
      exact (measure_union_le _ _).trans (add_le_add (circle_disk_measure_le d.1 d.2 hd0) (ih hL'))
  have hsum_le : (disks.map Prod.snd).sum ≤ 2 * Real.exp 1 * δ ^ (1 / (k : ℝ)) := by
    have hkh : 2 * (k : ℝ) * h = 2 * H := by
      dsimp [h]; field_simp [hk_pos.ne']
    linarith [hsum]
  exact (measure_mono hcover).trans ((hlist_vol disks hpos).trans (ENNReal.ofReal_le_ofReal hsum_le))

lemma eval_finSuccEquiv_torus {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ)
    (t : ℝ) (y : Fin d → ℝ) :
    let p : Polynomial (MvPolynomial (Fin d) ℤ) := MvPolynomial.finSuccEquiv ℤ d P
    let φ : MvPolynomial (Fin d) ℤ →+* ℂ :=
      (MvPolynomial.eval (torusPoint y)).comp (MvPolynomial.map (Int.castRingHom ℂ))
    (p.map φ).eval (Complex.exp (2 * Real.pi * t * Complex.I)) =
      eval (torusPoint (Fin.cons t y)) (MvPolynomial.map (Int.castRingHom ℂ) P) := by
  intro p φ
  have htor : torusPoint (Fin.cons t y) =
      Fin.cons (Complex.exp (2 * Real.pi * t * Complex.I)) (torusPoint y) := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [torusPoint]
    · intro i; simp [torusPoint]
  rw [htor]
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [p, φ, MvPolynomial.finSuccEquiv_apply]
  | add f g hf hg =>
    simp only [p, map_add, Polynomial.map_add, Polynomial.eval_add] at hf hg ⊢
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [p, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at ih ⊢
    rw [ih]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [φ, MvPolynomial.finSuccEquiv_X_zero]
    · intro j; simp [φ, MvPolynomial.finSuccEquiv_X_succ]

lemma finSuccEquiv_degree_add_totalDegree_le {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ)
    (hP : P ≠ 0) :
    let p := MvPolynomial.finSuccEquiv ℤ d P
    p.natDegree + p.leadingCoeff.totalDegree ≤ P.totalDegree := by
  intro p
  set k := p.natDegree
  set Q := p.leadingCoeff
  have hp0 : p ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv ℤ d).injective (by simpa [p] using h))
  have hQ0 : Q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hQsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ0
  obtain ⟨b, hb, hmax⟩ := Finset.exists_mem_eq_sup Q.support hQsupp (fun s => s.sum (fun _ e => e))
  have hQdeg : Q.totalDegree = b.sum (fun _ e => e) := hmax
  rw [hQdeg]
  have hcoeff : P.coeff (Finsupp.cons k b) = Q.coeff b :=
    (MvPolynomial.finSuccEquiv_coeff_coeff b P k).symm
  have hmem : Finsupp.cons k b ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact MvPolynomial.mem_support_iff.mp hb
  have hsum : (Finsupp.cons k b).sum (fun _ e => e) = k + b.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ,
        Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [Finsupp.cons_zero, Finsupp.cons_succ]
  rw [← hsum]
  exact Finset.le_sup (f := fun s : Fin (d + 1) →₀ ℕ => s.sum (fun _ e => e)) hmem

lemma totalDegree_eq_zero_norm_ge_one {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (hQ : Q ≠ 0)
    (hdeg : Q.totalDegree = 0) (y : Fin d → ℝ) :
    (1 : ℝ) ≤ ‖eval (torusPoint y) (MvPolynomial.map (Int.castRingHom ℂ) Q)‖ := by
  have hQeq : Q = MvPolynomial.C (Q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hc0 : Q.coeff 0 ≠ 0 := by
    intro h
    apply hQ
    rw [hQeq, h, map_zero]
  rw [hQeq, MvPolynomial.map_C, MvPolynomial.eval_C, Int.coe_castRingHom, Complex.norm_intCast]
  have habs : (1 : ℤ) ≤ |Q.coeff 0| := Int.one_le_abs hc0
  exact_mod_cast habs

lemma rpow_inv_mono_of_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    δ ^ (1 / (a : ℝ)) ≤ δ ^ (1 / (b : ℝ)) := by
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hle : 1 / (b : ℝ) ≤ 1 / (a : ℝ) := one_div_le_one_div_of_le ha' (by exact_mod_cast hab)
  exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hle

lemma torus_sublevel_measure : ∀ {d : ℕ} (_hd : 1 ≤ d) (P : MvPolynomial (Fin d) ℤ),
    P ≠ 0 → ∀ D : ℕ, P.totalDegree ≤ D → 1 ≤ D → ∀ δ : ℝ, 0 < δ →
    volume ({x ∈ Set.Icc (0 : Fin d → ℝ) 1 |
        ‖eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) P)‖ ≤ δ}) ≤
      ENNReal.ofReal (2 * Real.exp 1 * (d : ℝ) * δ ^ (1 / (D : ℝ)))
  | 0, hd, _, _, _, _, _, _, _ => by omega
  | d + 1, _, P, hP, D, hD, hDpos, δ, hδ => by
    by_cases hδ1 : 1 ≤ δ
    · have h01 : (0 : Fin (d + 1) → ℝ) ≤ 1 := fun _ => zero_le_one
      have hvol1 : volume (Set.Icc (0 : Fin (d + 1) → ℝ) 1) = 1 := by
        rw [Real.volume_Icc_pi]; simp
      have hge1 : (1 : ℝ) ≤ 2 * Real.exp 1 * ((d + 1 : ℕ) : ℝ) * δ ^ (1 / (D : ℝ)) := by
        have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
        have hpow : (1 : ℝ) ≤ δ ^ (1 / (D : ℝ)) := Real.one_le_rpow hδ1 (by positivity)
        nlinarith [mul_le_mul he hd1 (by positivity) (by positivity)]
      calc volume ({x ∈ Set.Icc (0 : Fin (d + 1) → ℝ) 1 |
              ‖eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) P)‖ ≤ δ})
          ≤ volume (Set.Icc (0 : Fin (d + 1) → ℝ) 1) := measure_mono (fun _ hx => hx.1)
        _ = 1 := hvol1
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (2 * Real.exp 1 * ((d + 1 : ℕ) : ℝ) * δ ^ (1 / (D : ℝ))) :=
            ENNReal.ofReal_le_ofReal hge1
    · push Not at hδ1
      -- Now 0 < δ < 1. Split off coordinate 0 using finSuccEquiv and piFinSuccAbove.
      set p := MvPolynomial.finSuccEquiv ℤ d P
      set k := p.natDegree
      set Q := p.leadingCoeff
      set m := Q.totalDegree
      have hp0 : p ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv ℤ d).injective (by simpa [p] using h))
      have hQ0 : Q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hkm_le : k + m ≤ D := (finSuccEquiv_degree_add_totalDegree_le P hP).trans hD
      set E : Set (Fin (d + 1) → ℝ) :=
        {x ∈ Set.Icc (0 : Fin (d + 1) → ℝ) 1 |
          ‖eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) P)‖ ≤ δ}
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
      let s := Set.Icc (0 : ℝ) 1
      let u := Set.Icc (0 : Fin d → ℝ) 1
      -- Express volume E as ∫⁻ y in u, volume {t ∈ s | ‖P(t, y)‖ ≤ δ}
      let E' : Set (ℝ × (Fin d → ℝ)) :=
        {z | z.1 ∈ s ∧ z.2 ∈ u ∧
          ‖eval (torusPoint (Fin.cons z.1 z.2)) (MvPolynomial.map (Int.castRingHom ℂ) P)‖ ≤ δ}
      have he_symm : ∀ z : ℝ × (Fin d → ℝ), e.symm z = Fin.cons z.1 z.2 := by
        intro z; ext j
        refine Fin.cases ?_ ?_ j
        · simp [e]
        · intro i; simp [e]
      have hpreE : e ⁻¹' E' = E := by
        ext x
        have hcons : Fin.cons (e x).1 (e x).2 = x := by
          rw [← he_symm (e x), MeasurableEquiv.symm_apply_apply]
        simp only [Set.mem_preimage, E', E, Set.mem_ofPred_eq, hcons, s, u, Set.mem_Icc]
        have hiff : ((0 ≤ x 0 ∧ x 0 ≤ 1) ∧
            (∀ j, 0 ≤ x ((0 : Fin (d + 1)).succAbove j)) ∧
            (∀ j, x ((0 : Fin (d + 1)).succAbove j) ≤ 1)) ↔
            (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ 1) := by
          rw [(0 : Fin (d + 1)).forall_iff_succAbove (P := fun j => 0 ≤ x j),
              (0 : Fin (d + 1)).forall_iff_succAbove (P := fun j => x j ≤ 1)]
          tauto
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
          have ⟨hlo, hhi⟩ := hiff.mp ⟨⟨h1, h2⟩, h3, h4⟩
          exact ⟨⟨hlo, hhi⟩, h5⟩
        · rintro ⟨⟨hlo, hhi⟩, h5⟩
          have ⟨⟨h1, h2⟩, h3, h4⟩ := hiff.mpr ⟨hlo, hhi⟩
          exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      have hE'_meas : MeasurableSet E' := by
        have hcont : Continuous (fun z : ℝ × (Fin d → ℝ) =>
            ‖eval (torusPoint (e.symm z)) (MvPolynomial.map (Int.castRingHom ℂ) P)‖) := by
          have h1 : Continuous (e.symm : ℝ × (Fin d → ℝ) → Fin (d + 1) → ℝ) := by
            rw [continuous_pi_iff]
            intro j
            simp_rw [he_symm]
            refine Fin.cases ?_ ?_ j
            · exact continuous_fst
            · intro i; exact (continuous_apply i).comp continuous_snd
          exact (continuous_eval_torusPoint _).norm.comp h1
        have hE'_eq : E' = (s ×ˢ u) ∩ {z | ‖eval (torusPoint (e.symm z))
            (MvPolynomial.map (Int.castRingHom ℂ) P)‖ ≤ δ} := by
          ext z; simp [E', he_symm, and_assoc]
        rw [hE'_eq]
        exact (measurableSet_Icc.prod measurableSet_Icc).inter
          (isClosed_le hcont continuous_const).measurableSet
      have hvolE : volume E = ∫⁻ y : Fin d → ℝ,
          volume {t : ℝ | (t, y) ∈ E'} := by
        rw [← hpreE, (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).measure_preimage
          hE'_meas.nullMeasurableSet]
        exact Measure.prod_apply_symm hE'_meas
      have hslice_bound : ∀ (y : Fin d → ℝ) (η : ℝ), 0 < η → 1 ≤ k →
          η ≤ ‖eval (torusPoint y) (MvPolynomial.map (Int.castRingHom ℂ) Q)‖ →
          volume {t : ℝ | (t, y) ∈ E'} ≤
            ENNReal.ofReal (2 * Real.exp 1 * (δ / η) ^ (1 / (k : ℝ))) := by
        intro y η hη hk1 hQge
        set φ : MvPolynomial (Fin d) ℤ →+* ℂ :=
          (MvPolynomial.eval (torusPoint y)).comp (MvPolynomial.map (Int.castRingHom ℂ))
        set py : Polynomial ℂ := p.map φ
        have hlc_ne : φ Q ≠ 0 := by
          intro h0
          have hnorm0 : ‖eval (torusPoint y) (MvPolynomial.map (Int.castRingHom ℂ) Q)‖ = 0 := by
            simpa [φ] using congrArg norm h0
          linarith
        have hpy_deg : py.natDegree = k := by
          apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero Polynomial.natDegree_map_le
          rw [Polynomial.coeff_map]
          exact hlc_ne
        have hpy_lc : py.leadingCoeff = φ Q := by
          rw [Polynomial.leadingCoeff, hpy_deg, Polynomial.coeff_map]; rfl
        set qy : Polynomial ℂ := Polynomial.C (φ Q)⁻¹ * py
        have hqy_monic : qy.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              hpy_lc, inv_mul_cancel₀ hlc_ne]
        have hqy_deg : qy.natDegree = k := by
          rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), hpy_deg]
        have hsub : {t : ℝ | (t, y) ∈ E'} ⊆
            {t ∈ Set.Icc (0 : ℝ) 1 |
              ‖qy.eval (Complex.exp (2 * Real.pi * t * Complex.I))‖ ≤ δ / η} := by
          intro t ht
          refine ⟨ht.1, ?_⟩
          have hev := eval_finSuccEquiv_torus P t y
          have hpy_le : ‖py.eval (Complex.exp (2 * Real.pi * t * Complex.I))‖ ≤ δ := by
            simpa [py, φ, p] using (hev ▸ ht.2.2)
          rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv]
          have hinv_le : ‖φ Q‖⁻¹ ≤ η⁻¹ := inv_anti₀ hη (by simpa [φ] using hQge)
          calc ‖φ Q‖⁻¹ * ‖py.eval (Complex.exp (2 * Real.pi * t * Complex.I))‖
              ≤ η⁻¹ * δ := mul_le_mul hinv_le hpy_le (norm_nonneg _) (by positivity)
            _ = δ / η := by rw [div_eq_inv_mul]
        calc volume {t : ℝ | (t, y) ∈ E'}
            ≤ volume {t ∈ Set.Icc (0 : ℝ) 1 |
                ‖qy.eval (Complex.exp (2 * Real.pi * t * Complex.I))‖ ≤ δ / η} := measure_mono hsub
          _ ≤ ENNReal.ofReal (2 * Real.exp 1 * (δ / η) ^ (1 / (qy.natDegree : ℝ))) :=
              monic_poly_circle_sublevel qy hqy_monic (by omega) (δ / η) (div_pos hδ hη)
          _ = ENNReal.ofReal (2 * Real.exp 1 * (δ / η) ^ (1 / (k : ℝ))) := by rw [hqy_deg]
      have hu_vol : volume u = 1 := by
        dsimp [u]; rw [Real.volume_Icc_pi]; simp
      by_cases hm0 : m = 0
      · -- Leading coeff Q is a nonzero integer constant, so ‖Q(y)‖ ≥ 1 everywhere!
        by_cases hk0 : k = 0
        · -- P itself has totalDegree 0, so ‖P(x)‖ ≥ 1 > δ everywhere → E = ∅!
          have hQeq : Q = p.coeff 0 := by
            dsimp [Q]; rw [Polynomial.leadingCoeff, show p.natDegree = 0 from hk0]
          have hp_eq : p = Polynomial.C Q := hQeq.symm ▸ Polynomial.eq_C_of_natDegree_eq_zero hk0
          have hE_empty : E = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro x hx
            have h1 := eval_finSuccEquiv_torus P (e x).1 (e x).2
            have hcons : Fin.cons (e x).1 (e x).2 = x := by
              rw [← he_symm (e x), MeasurableEquiv.symm_apply_apply]
            rw [hcons] at h1
            have hval : eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) P) =
                eval (torusPoint (e x).2) (MvPolynomial.map (Int.castRingHom ℂ) Q) := by
              rw [← h1]
              change Polynomial.eval _ (Polynomial.map _ p) = _
              rw [hp_eq, Polynomial.map_C, Polynomial.eval_C]; rfl
            have hge := totalDegree_eq_zero_norm_ge_one Q hQ0 hm0 (e x).2
            have hle := hx.2
            rw [hval] at hle
            linarith
          rw [hE_empty, measure_empty]; exact zero_le
        · -- k ≥ 1 and m = 0: every slice has measure ≤ 2e * δ^(1/k)
          have hle_const : ∀ y : Fin d → ℝ,
              volume {t : ℝ | (t, y) ∈ E'} ≤
                u.indicator (fun _ => ENNReal.ofReal (2 * Real.exp 1 * δ ^ (1 / (k : ℝ)))) y := by
            intro y
            by_cases hy : y ∈ u
            · rw [Set.indicator_of_mem hy]
              have h := hslice_bound y 1 one_pos (by omega)
                (totalDegree_eq_zero_norm_ge_one Q hQ0 hm0 y)
              simpa [div_one] using h
            · rw [Set.indicator_of_notMem hy]
              have hempty : {t : ℝ | (t, y) ∈ E'} = ∅ := by
                ext t; simp [E', hy]
              rw [hempty, measure_empty]
          rw [hvolE]
          calc ∫⁻ y, volume {t : ℝ | (t, y) ∈ E'}
              ≤ ∫⁻ y, u.indicator (fun _ => ENNReal.ofReal (2 * Real.exp 1 * δ ^ (1 / (k : ℝ)))) y :=
                lintegral_mono hle_const
            _ = ENNReal.ofReal (2 * Real.exp 1 * δ ^ (1 / (k : ℝ))) * volume u := by
                rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
            _ = ENNReal.ofReal (2 * Real.exp 1 * δ ^ (1 / (k : ℝ))) := by rw [hu_vol, mul_one]
            _ ≤ ENNReal.ofReal (2 * Real.exp 1 * ((d + 1 : ℕ) : ℝ) * δ ^ (1 / (D : ℝ))) := by
                apply ENNReal.ofReal_le_ofReal
                have hpow := rpow_inv_mono_of_lt_one hδ hδ1.le (by omega : 1 ≤ k) (by omega : k ≤ D)
                have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
                have h2e : (0 : ℝ) ≤ 2 * Real.exp 1 := by positivity
                have hpow_nn : (0 : ℝ) ≤ δ ^ (1 / (D : ℝ)) := Real.rpow_nonneg hδ.le _
                calc 2 * Real.exp 1 * δ ^ (1 / (k : ℝ))
                    ≤ 2 * Real.exp 1 * δ ^ (1 / (D : ℝ)) := mul_le_mul_of_nonneg_left hpow h2e
                  _ = 2 * Real.exp 1 * 1 * δ ^ (1 / (D : ℝ)) := by ring
                  _ ≤ 2 * Real.exp 1 * ((d + 1 : ℕ) : ℝ) * δ ^ (1 / (D : ℝ)) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 h2e) hpow_nn
      · -- 1 ≤ m, hence 1 ≤ d (since Fin 0 polynomials have totalDegree 0)
        have hd1 : 1 ≤ d := by
          by_contra hd0
          have hd_eq : d = 0 := by omega
          subst hd_eq
          have hdeg0 : Q.totalDegree ≤ 0 := by
            rw [MvPolynomial.totalDegree]
            exact Finset.sup_le fun s _ => by simp [Finsupp.sum_fintype]
          omega
        by_cases hk0 : k = 0
        · -- P doesn't depend on x 0: ‖P(t, y)‖ = ‖Q(y)‖
          have hQeq : Q = p.coeff 0 := by
            dsimp [Q]; rw [Polynomial.leadingCoeff, show p.natDegree = 0 from hk0]
          have hp_eq : p = Polynomial.C Q := hQeq.symm ▸ Polynomial.eq_C_of_natDegree_eq_zero hk0
          set F : Set (Fin d → ℝ) :=
            {y ∈ u | ‖eval (torusPoint y) (MvPolynomial.map (Int.castRingHom ℂ) Q)‖ ≤ δ}
          have hF_meas : MeasurableSet F :=
            measurableSet_Icc.inter
              (isClosed_le (continuous_eval_torusPoint _).norm continuous_const).measurableSet
          have hslice : ∀ y : Fin d → ℝ,
              volume {t : ℝ | (t, y) ∈ E'} ≤ F.indicator (fun _ => (1 : ENNReal)) y := by
            intro y
            by_cases hyF : y ∈ F
            · rw [Set.indicator_of_mem hyF]
              calc volume {t : ℝ | (t, y) ∈ E'} ≤ volume s := measure_mono (fun _ ht => ht.1)
                _ = 1 := by simp [s]
            · rw [Set.indicator_of_notMem hyF]
              have hempty : {t : ℝ | (t, y) ∈ E'} = ∅ := by
                rw [Set.eq_empty_iff_forall_notMem]
                intro t ht
                apply hyF
                refine ⟨ht.2.1, ?_⟩
                have h1 := eval_finSuccEquiv_torus P t y
                have hval : eval (torusPoint (Fin.cons t y)) (MvPolynomial.map (Int.castRingHom ℂ) P) =
                    eval (torusPoint y) (MvPolynomial.map (Int.castRingHom ℂ) Q) := by
                  rw [← h1]
                  change Polynomial.eval _ (Polynomial.map _ p) = _
                  rw [hp_eq, Polynomial.map_C, Polynomial.eval_C]; rfl
                simpa [hval] using ht.2.2
              rw [hempty, measure_empty]
          have hIH := torus_sublevel_measure hd1 Q hQ0 D (by omega : Q.totalDegree ≤ D) hDpos δ hδ
          rw [hvolE]
          calc ∫⁻ y, volume {t : ℝ | (t, y) ∈ E'}
              ≤ ∫⁻ y, F.indicator (fun _ => (1 : ENNReal)) y := lintegral_mono hslice
            _ = volume F := by rw [lintegral_indicator hF_meas, setLIntegral_const, one_mul]
            _ ≤ ENNReal.ofReal (2 * Real.exp 1 * (d : ℝ) * δ ^ (1 / (D : ℝ))) := hIH
            _ ≤ ENNReal.ofReal (2 * Real.exp 1 * ((d + 1 : ℕ) : ℝ) * δ ^ (1 / (D : ℝ))) := by
                apply ENNReal.ofReal_le_ofReal
                have hle_d : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ d + 1)
                have h2e : (0 : ℝ) ≤ 2 * Real.exp 1 := by positivity
                have hpow : (0 : ℝ) ≤ δ ^ (1 / (D : ℝ)) := Real.rpow_nonneg hδ.le _
                nlinarith [mul_le_mul_of_nonneg_left hle_d h2e]
        · -- Both 1 ≤ m and 1 ≤ k! Optimal split δ₁ = δ^(m/(m+k)), δ₂ = δ^(k/(m+k))!
          have hm1 : 1 ≤ m := by omega
          have hk1 : 1 ≤ k := by omega
          set δ₁ : ℝ := δ ^ ((m : ℝ) / ((m + k : ℕ) : ℝ))
          set δ₂ : ℝ := δ ^ ((k : ℝ) / ((m + k : ℕ) : ℝ))
          have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos hδ _
          have hδ₂_pos : 0 < δ₂ := Real.rpow_pos_of_pos hδ _
          have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hprod_δ : δ / δ₁ = δ₂ := by
            rw [div_eq_iff hδ₁_pos.ne']
            dsimp [δ₁, δ₂]
            rw [← Real.rpow_add hδ]
            have hexp : (k : ℝ) / ((m + k : ℕ) : ℝ) + (m : ℝ) / ((m + k : ℕ) : ℝ) = 1 := by
              push_cast; field_simp [hmk_pos.ne']; ring
            rw [hexp, Real.rpow_one]
          have hpow1 : δ₁ ^ (1 / (m : ℝ)) = δ ^ (1 / ((m + k : ℕ) : ℝ)) := by
            dsimp [δ₁]; rw [← Real.rpow_mul hδ.le]
            congr 1; field_simp [hm_pos.ne', hmk_pos.ne']
          have hpow2 : δ₂ ^ (1 / (k : ℝ)) = δ ^ (1 / ((m + k : ℕ) : ℝ)) := by
            dsimp [δ₂]; rw [← Real.rpow_mul hδ.le]
            congr 1; field_simp [hk_pos.ne', hmk_pos.ne']
          set F : Set (Fin d → ℝ) :=
            {y ∈ u | ‖eval (torusPoint y) (MvPolynomial.map (Int.castRingHom ℂ) Q)‖ ≤ δ₁}
          have hF_meas : MeasurableSet F :=
            measurableSet_Icc.inter
              (isClosed_le (continuous_eval_torusPoint _).norm continuous_const).measurableSet
          have hslice : ∀ y : Fin d → ℝ,
              volume {t : ℝ | (t, y) ∈ E'} ≤
                F.indicator (fun _ => (1 : ENNReal)) y +
                u.indicator (fun _ => ENNReal.ofReal (2 * Real.exp 1 * δ₂ ^ (1 / (k : ℝ)))) y := by
            intro y
            by_cases hyu : y ∈ u
            · by_cases hyF : y ∈ F
              · rw [Set.indicator_of_mem hyF]
                calc volume {t : ℝ | (t, y) ∈ E'} ≤ volume s := measure_mono (fun _ ht => ht.1)
                  _ = 1 := by simp [s]
                  _ ≤ 1 + _ := le_self_add
              · rw [Set.indicator_of_notMem hyF, Set.indicator_of_mem hyu, zero_add]
                have hQgt : δ₁ ≤ ‖eval (torusPoint y) (MvPolynomial.map (Int.castRingHom ℂ) Q)‖ := by
                  have hnot : ¬ ‖eval (torusPoint y) (MvPolynomial.map (Int.castRingHom ℂ) Q)‖ ≤ δ₁ :=
                    fun hle => hyF ⟨hyu, hle⟩
                  linarith
                have hsb := hslice_bound y δ₁ hδ₁_pos hk1 hQgt
                rwa [hprod_δ] at hsb
            · have hyF : y ∉ F := fun h => hyu h.1
              rw [Set.indicator_of_notMem hyF, Set.indicator_of_notMem hyu, add_zero]
              have hempty : {t : ℝ | (t, y) ∈ E'} = ∅ := by ext t; simp [E', hyu]
              rw [hempty, measure_empty]
          have hIH := torus_sublevel_measure hd1 Q hQ0 m le_rfl hm1 δ₁ hδ₁_pos
          rw [hvolE]
          calc ∫⁻ y, volume {t : ℝ | (t, y) ∈ E'}
              ≤ ∫⁻ y, (F.indicator (fun _ => (1 : ENNReal)) y +
                  u.indicator (fun _ => ENNReal.ofReal (2 * Real.exp 1 * δ₂ ^ (1 / (k : ℝ)))) y) :=
                lintegral_mono hslice
            _ = (∫⁻ y, F.indicator (fun _ => (1 : ENNReal)) y) +
                  ∫⁻ y, u.indicator (fun _ => ENNReal.ofReal (2 * Real.exp 1 * δ₂ ^ (1 / (k : ℝ)))) y :=
                lintegral_add_left (measurable_const.indicator hF_meas) _
            _ = volume F + ENNReal.ofReal (2 * Real.exp 1 * δ₂ ^ (1 / (k : ℝ))) * volume u := by
                rw [lintegral_indicator hF_meas, setLIntegral_const, one_mul,
                    lintegral_indicator measurableSet_Icc, setLIntegral_const]
            _ ≤ ENNReal.ofReal (2 * Real.exp 1 * (d : ℝ) * δ₁ ^ (1 / (m : ℝ))) +
                  ENNReal.ofReal (2 * Real.exp 1 * δ₂ ^ (1 / (k : ℝ))) := by
                rw [hu_vol, mul_one]; exact add_le_add hIH le_rfl
            _ = ENNReal.ofReal (2 * Real.exp 1 * ((d + 1 : ℕ) : ℝ) * δ ^ (1 / ((m + k : ℕ) : ℝ))) := by
                rw [hpow1, hpow2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; push_cast; ring
            _ ≤ ENNReal.ofReal (2 * Real.exp 1 * ((d + 1 : ℕ) : ℝ) * δ ^ (1 / (D : ℝ))) := by
                apply ENNReal.ofReal_le_ofReal
                have hmono := rpow_inv_mono_of_lt_one hδ hδ1.le (by omega : 1 ≤ m + k) (by omega : m + k ≤ D)
                exact mul_le_mul_of_nonneg_left hmono (by positivity)

/- ### Module 3: Exact FTC Tail Formula, Beta Integral, Tonelli Bound, & Nonnegativity of `logMahlerMeasure` -/

lemma neg_log_sub_partial_sum (K : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    -Real.log u - ∑ j ∈ Finset.range K, (1 - u) ^ (j + 1) / (j + 1 : ℝ) =
      ∫ v in Set.Ioc u 1, (1 - v) ^ K / v := by
  let F : ℝ → ℝ := fun v => Real.log v + ∑ j ∈ Finset.range K, (1 - v) ^ (j + 1) / (j + 1 : ℝ)
  have hF1 : F 1 = 0 := by simp [F]
  have hderiv : ∀ v ∈ Set.uIcc u 1, HasDerivAt F ((1 - v) ^ K / v) v := by
    intro v hv
    rw [Set.uIcc_of_le hu1] at hv
    have hv_pos : 0 < v := lt_of_lt_of_le hu0 hv.1
    have hlog : HasDerivAt Real.log v⁻¹ v := Real.hasDerivAt_log hv_pos.ne'
    have hterm : ∀ j : ℕ,
        HasDerivAt (fun x : ℝ => (1 - x) ^ (j + 1) / (j + 1 : ℝ)) (-(1 - v) ^ j) v := by
      intro j
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
      have h2 := (h1.pow (j + 1)).div_const (j + 1 : ℝ)
      have hjne : (j + 1 : ℝ) ≠ 0 := by positivity
      rwa [mul_neg_one, neg_div, Nat.cast_add_one, mul_div_cancel_left₀ _ hjne] at h2
    have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range K, (1 - x) ^ (j + 1) / (j + 1 : ℝ))
        (∑ j ∈ Finset.range K, (-(1 - v) ^ j)) v := by
      simpa using HasDerivAt.fun_sum (u := Finset.range K) (fun j _ => hterm j)
    have hF : HasDerivAt F (v⁻¹ + ∑ j ∈ Finset.range K, (-(1 - v) ^ j)) v := hlog.add hsum
    have hgeom : v⁻¹ + ∑ j ∈ Finset.range K, (-(1 - v) ^ j) = (1 - v) ^ K / v := by
      have hg := geom_sum_mul (1 - v) K
      have hg' : (∑ j ∈ Finset.range K, (1 - v) ^ j) * (-v) = (1 - v) ^ K - 1 := by
        simpa [sub_sub_cancel_left] using hg
      rw [Finset.sum_neg_distrib]
      have hvne : v ≠ 0 := hv_pos.ne'
      field_simp [hvne]
      linarith
    rwa [hgeom] at hF
  have hcont : ContinuousOn (fun v : ℝ => (1 - v) ^ K / v) (Set.uIcc u 1) := by
    rw [Set.uIcc_of_le hu1]
    intro v hv
    have hv_ne : v ≠ 0 := (lt_of_lt_of_le hu0 hv.1).ne'
    exact ((continuous_const.sub continuous_id).pow K).continuousWithinAt.div
      continuous_id.continuousWithinAt hv_ne
  rw [← intervalIntegral.integral_of_le hu1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable),
      hF1]
  dsimp [F]
  ring

lemma rpow_sub_one_lintegral {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ v in Set.Ioc (0 : ℝ) a, ENNReal.ofReal (v ^ (α - 1)) = ENNReal.ofReal (a ^ α / α) := by
  have hint : IntegrableOn (fun v : ℝ => v ^ (α - 1)) (Set.Ioc 0 a) volume := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := a)
      (r := α - 1) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp h
  have hnn : ∀ᵐ v ∂(volume.restrict (Set.Ioc (0 : ℝ) a)), 0 ≤ v ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact Real.rpow_nonneg hv.1.le _
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le ha.le,
      integral_rpow (Or.inl (by linarith))]
  have hsub : α - 1 + 1 = α := by ring
  rw [hsub, Real.zero_rpow hα.ne', sub_zero]

lemma beta_tail_lintegral_le (K D : ℕ) (hK : 1 ≤ K) (hD : 1 ≤ D) :
    ∫⁻ v in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 - v) ^ K * v ^ ((1 : ℝ) / (2 * (D : ℝ)) - 1)) ≤
      ENNReal.ofReal ((2 * (D : ℝ) + 1) * (K : ℝ) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) := by
  set α : ℝ := 1 / (2 * (D : ℝ))
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  set c : ℝ := 1 / (K : ℝ)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le1 : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one hKpos]
    exact_mod_cast hK
  have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 c ∪ Set.Ioc c 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc hc_pos.le hc_le1).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) c) (Set.Ioc c 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
  rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
  -- Part 1: (0, 1/K]
  have hpart1 : ∫⁻ v in Set.Ioc (0 : ℝ) c, ENNReal.ofReal ((1 - v) ^ K * v ^ (α - 1)) ≤
      ENNReal.ofReal (2 * (D : ℝ) * (K : ℝ) ^ (-α)) := by
    calc ∫⁻ v in Set.Ioc (0 : ℝ) c, ENNReal.ofReal ((1 - v) ^ K * v ^ (α - 1))
        ≤ ∫⁻ v in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (v ^ (α - 1)) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro v hv
          apply ENNReal.ofReal_le_ofReal
          have h1v : (1 - v) ^ K ≤ 1 := pow_le_one₀ (by linarith [hv.2, hc_le1]) (by linarith [hv.1])
          have hvp : 0 ≤ v ^ (α - 1) := Real.rpow_nonneg hv.1.le _
          nlinarith
      _ = ENNReal.ofReal (c ^ α / α) := rpow_sub_one_lintegral hc_pos hα_pos
      _ = ENNReal.ofReal (2 * (D : ℝ) * (K : ℝ) ^ (-α)) := by
          congr 1
          dsimp [c, α]
          rw [one_div, Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le]
          field_simp [hDpos.ne']
  -- Part 2: (1/K, 1]
  have hpart2 : ∫⁻ v in Set.Ioc c 1, ENNReal.ofReal ((1 - v) ^ K * v ^ (α - 1)) ≤
      ENNReal.ofReal ((K : ℝ) ^ (-α)) := by
    have hpow_int : ∫ v in Set.Ioc c 1, (1 - v) ^ K = (1 - c) ^ (K + 1) / (K + 1 : ℝ) := by
      let G : ℝ → ℝ := fun v => -((1 - v) ^ (K + 1) / (K + 1 : ℝ))
      have hderiv : ∀ v ∈ Set.uIcc c 1, HasDerivAt G ((1 - v) ^ K) v := by
        intro v _
        have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
          simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
        have h2 := ((h1.pow (K + 1)).div_const (K + 1 : ℝ)).fun_neg
        have hKne : (K + 1 : ℝ) ≠ 0 := by positivity
        rwa [mul_neg_one, neg_div, neg_neg, Nat.cast_add_one, mul_div_cancel_left₀ _ hKne] at h2
      have hcont : Continuous (fun v : ℝ => (1 - v) ^ K) := by fun_prop
      rw [← intervalIntegral.integral_of_le hc_le1,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable c 1)]
      simp [G]
    have hpow_lint : ∫⁻ v in Set.Ioc c 1, ENNReal.ofReal ((1 - v) ^ K) =
        ENNReal.ofReal ((1 - c) ^ (K + 1) / (K + 1 : ℝ)) := by
      have hint : IntegrableOn (fun v : ℝ => (1 - v) ^ K) (Set.Ioc c 1) volume :=
        ((by fun_prop : Continuous (fun v : ℝ => (1 - v) ^ K)).continuousOn).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have hnn : ∀ᵐ v ∂(volume.restrict (Set.Ioc c 1)), 0 ≤ (1 - v) ^ K := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        exact pow_nonneg (by linarith [hv.2]) K
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn, hpow_int]
    calc ∫⁻ v in Set.Ioc c 1, ENNReal.ofReal ((1 - v) ^ K * v ^ (α - 1))
        ≤ ∫⁻ v in Set.Ioc c 1, ENNReal.ofReal (c ^ (α - 1)) * ENNReal.ofReal ((1 - v) ^ K) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro v hv
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _)]
          apply ENNReal.ofReal_le_ofReal
          have hv_le : v ^ (α - 1) ≤ c ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos hc_pos hv.1.le (by linarith)
          have h1v : 0 ≤ (1 - v) ^ K := pow_nonneg (by linarith [hv.2]) K
          rw [mul_comm ((1 - v) ^ K)]
          exact mul_le_mul_of_nonneg_right hv_le h1v
      _ = ENNReal.ofReal (c ^ (α - 1)) * ∫⁻ v in Set.Ioc c 1, ENNReal.ofReal ((1 - v) ^ K) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (c ^ (α - 1) * ((1 - c) ^ (K + 1) / (K + 1 : ℝ))) := by
          rw [hpow_lint, ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _)]
      _ ≤ ENNReal.ofReal ((K : ℝ) ^ (-α)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1c : (1 - c) ^ (K + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have hdiv : (1 - c) ^ (K + 1) / (K + 1 : ℝ) ≤ c := by
            dsimp [c]
            calc (1 - c) ^ (K + 1) / (K + 1 : ℝ)
                ≤ 1 / (K + 1 : ℝ) := div_le_div_of_nonneg_right h1c (by positivity)
              _ ≤ 1 / (K : ℝ) := one_div_le_one_div_of_le hKpos (by linarith)
          calc c ^ (α - 1) * ((1 - c) ^ (K + 1) / (K + 1 : ℝ))
              ≤ c ^ (α - 1) * c := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hc_pos.le _)
            _ = c ^ (α - 1) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = c ^ α := by rw [← Real.rpow_add hc_pos]; ring_nf
            _ = (K : ℝ) ^ (-α) := by
                dsimp [c]; rw [one_div, Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le]
  calc _ ≤ ENNReal.ofReal (2 * (D : ℝ) * (K : ℝ) ^ (-α)) + ENNReal.ofReal ((K : ℝ) ^ (-α)) :=
        add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((2 * (D : ℝ) + 1) * (K : ℝ) ^ (-α)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ = ENNReal.ofReal ((2 * (D : ℝ) + 1) * (K : ℝ) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) := by
        congr 2; dsimp [α]; ring

lemma ae_eval_torus_ne_zero {d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin d) ℤ) (hP : P ≠ 0) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)),
      eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) P) ≠ 0 := by
  set D := max P.totalDegree 1
  have hD : P.totalDegree ≤ D := le_max_left _ _
  have hDpos : 1 ≤ D := le_max_right _ _
  set Z : Set (Fin d → ℝ) :=
    {x ∈ Set.Icc (0 : Fin d → ℝ) 1 | eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) P) = 0}
  have hZ0 : volume Z = 0 := by
    apply le_antisymm _ zero_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    rw [zero_add]
    have hCpos : (0 : ℝ) < 2 * Real.exp 1 * (d : ℝ) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      positivity
    set δ : ℝ := ((ε : ℝ) / (2 * Real.exp 1 * (d : ℝ))) ^ D
    have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hsub : Z ⊆ {x ∈ Set.Icc (0 : Fin d → ℝ) 1 |
        ‖eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) P)‖ ≤ δ} := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      rw [hx.2, norm_zero]
      exact hδ_pos.le
    have hvol := (measure_mono hsub).trans (torus_sublevel_measure hd P hP D hD hDpos δ hδ_pos)
    have heq : 2 * Real.exp 1 * (d : ℝ) * δ ^ (1 / (D : ℝ)) = (ε : ℝ) := by
      dsimp [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
      rw [mul_one_div_cancel hDne, Real.rpow_one, mul_div_cancel₀ _ hCpos.ne']
    rw [heq, ENNReal.ofReal_coe_nnreal] at hvol
    exact hvol
  rw [ae_iff, Measure.restrict_apply']
  · have heq : {a | ¬ eval (torusPoint a) (MvPolynomial.map (Int.castRingHom ℂ) P) ≠ 0} ∩
        Set.Icc (0 : Fin d → ℝ) 1 = Z := by
      ext x; simp [Z, and_comm]
    rw [heq, hZ0]
  · exact measurableSet_Icc

/-- Tonelli bound on the nonnegative tail `2 * (log B - log ‖P(e^{2πix})‖) - partialSum_K`. -/
lemma tail_tonelli_bound {d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin d) ℤ) (hP : P ≠ 0)
    (B D K : ℕ) (hB : (∑ a ∈ P.support, (P.coeff a).natAbs) ≤ B) (hBpos : 0 < B)
    (hD : P.totalDegree ≤ D) (hDpos : 1 ≤ D) :
    let Pℂ := MvPolynomial.map (Int.castRingHom ℂ) P
    let u : (Fin d → ℝ) → ℝ := fun x => ‖eval (torusPoint x) Pℂ‖ ^ 2 / (B : ℝ) ^ 2
    ∫⁻ x in Set.Icc (0 : Fin d → ℝ) 1,
        ENNReal.ofReal (-Real.log (u x) - ∑ j ∈ Finset.range K, (1 - u x) ^ (j + 1) / (j + 1 : ℝ)) ≤
      ENNReal.ofReal (2 * Real.exp 1 * (d : ℝ) * (B : ℝ) ^ (1 / (D : ℝ))) *
        ∫⁻ v in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - v) ^ K * v ^ ((1 : ℝ) / (2 * (D : ℝ)) - 1)) := by
  intro Pℂ u
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
  have hu_le1 : ∀ x : Fin d → ℝ, u x ≤ 1 := by
    intro x
    dsimp [u]
    rw [div_le_one (by positivity)]
    have h1 := norm_eval_torus_le P x
    have h2 : (∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ)) ≤ (B : ℝ) := by exact_mod_cast hB
    have h3 : ‖eval (torusPoint x) Pℂ‖ ≤ (B : ℝ) := h1.trans h2
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hu_pos_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)), 0 < u x := by
    filter_upwards [ae_eval_torus_ne_zero hd P hP] with x hx
    dsimp [u]
    exact div_pos (pow_pos (norm_pos_iff.mpr hx) 2) (pow_pos hBposR 2)
  -- Rewrite LHS integrand via FTC for a.e. x using strict `<` so indicators match pointwise!
  let G : (Fin d → ℝ) → ℝ → ENNReal := fun x v =>
    if u x < v then ENNReal.ofReal ((1 - v) ^ K / v) else 0
  have hlhs_eq :
      ∫⁻ x in Set.Icc (0 : Fin d → ℝ) 1,
          ENNReal.ofReal (-Real.log (u x) - ∑ j ∈ Finset.range K, (1 - u x) ^ (j + 1) / (j + 1 : ℝ)) =
        ∫⁻ x in Set.Icc (0 : Fin d → ℝ) 1, ∫⁻ v in Set.Ioc (0 : ℝ) 1, G x v := by
    apply lintegral_congr_ae
    filter_upwards [hu_pos_ae] with x hux
    rw [neg_log_sub_partial_sum K hux (hu_le1 x)]
    have hint : IntegrableOn (fun v : ℝ => (1 - v) ^ K / v) (Set.Ioc (u x) 1) volume := by
      have hcont : ContinuousOn (fun v : ℝ => (1 - v) ^ K / v) (Set.Icc (u x) 1) := by
        intro v hv
        exact ((continuous_const.sub continuous_id).pow K).continuousWithinAt.div
          continuous_id.continuousWithinAt (lt_of_lt_of_le hux hv.1).ne'
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hnn : ∀ᵐ v ∂(volume.restrict (Set.Ioc (u x) 1)), 0 ≤ (1 - v) ^ K / v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact div_nonneg (pow_nonneg (by linarith [hv.2]) K) (lt_trans hux hv.1).le
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro v
    by_cases hv : v ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hv]
      by_cases hlt : u x < v
      · rw [Set.indicator_of_mem (show v ∈ Set.Ioc (u x) 1 from ⟨hlt, hv.2⟩)]; simp [G, hlt]
      · have hnm : v ∉ Set.Ioc (u x) 1 := fun h => hlt h.1
        rw [Set.indicator_of_notMem hnm]; simp [G, hlt]
    · have hnm : v ∉ Set.Ioc (u x) 1 := fun h => hv ⟨lt_trans hux h.1, h.2⟩
      rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hnm]
  have hG_meas : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet {p : (Fin d → ℝ) × ℝ | u p.1 < p.2} := by
      have hu_cont : Continuous u := ((continuous_eval_torusPoint Pℂ).norm.pow 2).div_const _
      exact isOpen_lt (hu_cont.comp continuous_fst) continuous_snd |>.measurableSet
    have hfn : Measurable (fun p : (Fin d → ℝ) × ℝ => ENNReal.ofReal ((1 - p.2) ^ K / p.2)) := by
      fun_prop
    exact Measurable.ite hset hfn measurable_const
  rw [hlhs_eq, lintegral_lintegral_swap hG_meas.aemeasurable]
  rw [← lintegral_const_mul _ (by fun_prop)]
  apply setLIntegral_mono' measurableSet_Ioc
  intro v hv
  have hv_pos : 0 < v := hv.1
  have hv_le1 : v ≤ 1 := hv.2
  have hinner :
      ∫⁻ x in Set.Icc (0 : Fin d → ℝ) 1, G x v =
        ENNReal.ofReal ((1 - v) ^ K / v) *
          volume ({x ∈ Set.Icc (0 : Fin d → ℝ) 1 | u x < v}) := by
    have hmeas_lt : MeasurableSet {x : Fin d → ℝ | u x < v} := by
      have hu_cont : Continuous u := ((continuous_eval_torusPoint Pℂ).norm.pow 2).div_const _
      exact (isOpen_lt hu_cont continuous_const).measurableSet
    have hG_ind : (fun x : Fin d → ℝ => G x v) =
        {x : Fin d → ℝ | u x < v}.indicator (fun _ => ENNReal.ofReal ((1 - v) ^ K / v)) := by
      ext x; by_cases h : u x < v <;> simp [G, h]
    rw [hG_ind, lintegral_indicator hmeas_lt, setLIntegral_const, Measure.restrict_apply hmeas_lt]
    have hset_eq : {x : Fin d → ℝ | u x < v} ∩ Set.Icc (0 : Fin d → ℝ) 1 =
        {x ∈ Set.Icc (0 : Fin d → ℝ) 1 | u x < v} := by
      ext x; simp [and_comm]
    rw [hset_eq]
  rw [hinner]
  have hsub_vol : {x ∈ Set.Icc (0 : Fin d → ℝ) 1 | u x < v} ⊆
      {x ∈ Set.Icc (0 : Fin d → ℝ) 1 | ‖eval (torusPoint x) Pℂ‖ ≤ (B : ℝ) * Real.sqrt v} := by
    intro x ⟨hx_Icc, hx_lt⟩
    refine ⟨hx_Icc, ?_⟩
    have hsq : ‖eval (torusPoint x) Pℂ‖ ^ 2 ≤ ((B : ℝ) * Real.sqrt v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hv_pos.le]
      have h1 : ‖eval (torusPoint x) Pℂ‖ ^ 2 / (B : ℝ) ^ 2 ≤ v := hx_lt.le
      exact (div_le_iff₀ (pow_pos hBposR 2)).mp h1 |> fun h => by linarith
    have hnonneg : 0 ≤ (B : ℝ) * Real.sqrt v := by positivity
    nlinarith [norm_nonneg (eval (torusPoint x) Pℂ), hsq]
  have hvol_le : volume ({x ∈ Set.Icc (0 : Fin d → ℝ) 1 | u x < v}) ≤
      ENNReal.ofReal (2 * Real.exp 1 * (d : ℝ) * ((B : ℝ) * Real.sqrt v) ^ (1 / (D : ℝ))) :=
    (measure_mono hsub_vol).trans
      (torus_sublevel_measure hd P hP D hD hDpos ((B : ℝ) * Real.sqrt v) (by positivity))
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hmul_eq :
      ((1 - v) ^ K / v) * (2 * Real.exp 1 * (d : ℝ) * ((B : ℝ) * Real.sqrt v) ^ (1 / (D : ℝ))) =
        (2 * Real.exp 1 * (d : ℝ) * (B : ℝ) ^ (1 / (D : ℝ))) *
          ((1 - v) ^ K * v ^ ((1 : ℝ) / (2 * (D : ℝ)) - 1)) := by
    rw [Real.mul_rpow hBposR.le (Real.sqrt_nonneg v), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hv_pos.le]
    have hexp : (1 / 2 : ℝ) * (1 / (D : ℝ)) = 1 / (2 * (D : ℝ)) := by ring
    rw [hexp, Real.rpow_sub hv_pos, Real.rpow_one]
    ring
  calc ENNReal.ofReal ((1 - v) ^ K / v) * volume ({x ∈ Set.Icc (0 : Fin d → ℝ) 1 | u x < v})
      ≤ ENNReal.ofReal ((1 - v) ^ K / v) *
          ENNReal.ofReal (2 * Real.exp 1 * (d : ℝ) * ((B : ℝ) * Real.sqrt v) ^ (1 / (D : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal (((1 - v) ^ K / v) *
          (2 * Real.exp 1 * (d : ℝ) * ((B : ℝ) * Real.sqrt v) ^ (1 / (D : ℝ)))) :=
        (ENNReal.ofReal_mul (div_nonneg (pow_nonneg (by linarith) K) hv_pos.le)).symm
    _ = ENNReal.ofReal ((2 * Real.exp 1 * (d : ℝ) * (B : ℝ) ^ (1 / (D : ℝ))) *
          ((1 - v) ^ K * v ^ ((1 : ℝ) / (2 * (D : ℝ)) - 1))) := by rw [hmul_eq]
    _ = ENNReal.ofReal (2 * Real.exp 1 * (d : ℝ) * (B : ℝ) ^ (1 / (D : ℝ))) *
          ENNReal.ofReal ((1 - v) ^ K * v ^ ((1 : ℝ) / (2 * (D : ℝ)) - 1)) :=
        ENNReal.ofReal_mul (by positivity)

lemma integrableOn_log_eval_torus {d : ℕ} (P : MvPolynomial (Fin d) ℤ) (hP : P ≠ 0) :
    IntegrableOn (fun x : Fin d → ℝ =>
      Real.log ‖eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) P)‖)
      (Set.Icc (0 : Fin d → ℝ) 1) volume := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    have hconst : ∀ x : Fin 0 → ℝ,
        Real.log ‖eval (torusPoint x) (MvPolynomial.map (Int.castRingHom ℂ) P)‖ =
          Real.log ‖eval (torusPoint 0) (MvPolynomial.map (Int.castRingHom ℂ) P)‖ := by
      intro x; rw [Subsingleton.elim x 0]
    simp_rw [hconst]
    exact continuousOn_const
  · have hd1 : 1 ≤ d := by omega
    set Pℂ := MvPolynomial.map (Int.castRingHom ℂ) P
    set B := max (∑ a ∈ P.support, (P.coeff a).natAbs) 1
    have hB : (∑ a ∈ P.support, (P.coeff a).natAbs) ≤ B := le_max_left _ _
    have hBpos : 0 < B := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
    set D := max P.totalDegree 1
    have hD : P.totalDegree ≤ D := le_max_left _ _
    have hDpos : 1 ≤ D := le_max_right _ _
    set u : (Fin d → ℝ) → ℝ := fun x => ‖eval (torusPoint x) Pℂ‖ ^ 2 / (B : ℝ) ^ 2
    have hK0 := tail_tonelli_bound hd1 P hP B D 0 hB hBpos hD hDpos
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul] at hK0
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hfin_v : ∫⁻ v in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (v ^ ((1 : ℝ) / (2 * (D : ℝ)) - 1)) < ⊤ := by
      rw [rpow_sub_one_lintegral one_pos (by positivity : (0 : ℝ) < 1 / (2 * (D : ℝ)))]
      exact ENNReal.ofReal_lt_top
    have hfin : ∫⁻ x in Set.Icc (0 : Fin d → ℝ) 1, ENNReal.ofReal (-Real.log (u x)) < ⊤ :=
      lt_of_le_of_lt hK0 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_v)
    have hu_le1 : ∀ x : Fin d → ℝ, u x ≤ 1 := by
      intro x; dsimp [u]; rw [div_le_one (by positivity)]
      have h1 := norm_eval_torus_le P x
      have h2 : (∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ)) ≤ (B : ℝ) := by exact_mod_cast hB
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    have hu_nn : ∀ x : Fin d → ℝ, 0 ≤ -Real.log (u x) := by
      intro x
      by_cases h0 : u x = 0
      · simp [h0]
      · have hpos : 0 < u x := lt_of_le_of_ne (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0)
        linarith [Real.log_nonpos hpos.le (hu_le1 x)]
    have hmeas_u : Measurable (fun x : Fin d → ℝ => -Real.log (u x)) := by
      have hu_cont : Continuous u := ((continuous_eval_torusPoint Pℂ).norm.pow 2).div_const _
      exact (Real.measurable_log.comp hu_cont.measurable).neg
    have hint_neglog : IntegrableOn (fun x : Fin d → ℝ => -Real.log (u x))
        (Set.Icc (0 : Fin d → ℝ) 1) volume := by
      refine ⟨hmeas_u.aestronglyMeasurable, ?_⟩
      have hlint : ∫⁻ x in Set.Icc (0 : Fin d → ℝ) 1, ‖-Real.log (u x)‖ₑ =
          ∫⁻ x in Set.Icc (0 : Fin d → ℝ) 1, ENNReal.ofReal (-Real.log (u x)) := by
        apply lintegral_congr
        intro x
        rw [Real.enorm_eq_ofReal (hu_nn x)]
      rw [hasFiniteIntegral_iff_enorm, hlint]
      exact hfin
    -- Express log ‖Pℂ(x)‖ = log B - (1/2) * (-log (u x)) for a.e. x
    have hae_eq : (fun x : Fin d → ℝ => Real.log ‖eval (torusPoint x) Pℂ‖) =ᵐ[volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)]
        (fun x : Fin d → ℝ => Real.log (B : ℝ) - (1 / 2 : ℝ) * (-Real.log (u x))) := by
      filter_upwards [ae_eval_torus_ne_zero hd1 P hP] with x hx
      have hnorm_pos : 0 < ‖eval (torusPoint x) Pℂ‖ := norm_pos_iff.mpr hx
      dsimp [u]
      rw [Real.log_div (pow_pos hnorm_pos 2).ne' (pow_pos hBposR 2).ne',
          Real.log_pow, Real.log_pow]
      push_cast; ring
    have hint_rhs : IntegrableOn (fun x : Fin d → ℝ => Real.log (B : ℝ) - (1 / 2 : ℝ) * (-Real.log (u x)))
        (Set.Icc (0 : Fin d → ℝ) 1) volume :=
      (integrableOn_const (by rw [Real.volume_Icc_pi]; simp)).sub (hint_neglog.const_mul (1 / 2))
    exact hint_rhs.congr_fun_ae hae_eq.symm

lemma logMahlerMeasure_int_nonneg : ∀ {d : ℕ} (P : MvPolynomial (Fin d) ℤ), P ≠ 0 →
    0 ≤ logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P)
  | 0, P, hP => by
    have hdeg0 : P.totalDegree = 0 := by
      have : P.totalDegree ≤ 0 := by
        rw [MvPolynomial.totalDegree]
        exact Finset.sup_le fun s _ => by simp [Finsupp.sum_fintype]
      omega
    have hPeq : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP (by rw [hPeq, h, map_zero])
    rw [hPeq, MvPolynomial.map_C, logMahlerMeasure_C, Int.coe_castRingHom, Complex.norm_intCast]
    apply Real.log_nonneg
    have habs : (1 : ℤ) ≤ |P.coeff 0| := Int.one_le_abs hc0
    exact_mod_cast habs
  | d + 1, P, hP => by
    set Pℂ := MvPolynomial.map (Int.castRingHom ℂ) P
    set p := MvPolynomial.finSuccEquiv ℤ d P
    set k := p.natDegree
    set Q := p.leadingCoeff
    have hp0 : p ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv ℤ d).injective (by simpa [p] using h))
    have hQ0 : Q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    set Qℂ := MvPolynomial.map (Int.castRingHom ℂ) Q
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let s := Set.Icc (0 : ℝ) 1
    let u := Set.Icc (0 : Fin d → ℝ) 1
    have he_symm : ∀ z : ℝ × (Fin d → ℝ), e.symm z = Fin.cons z.1 z.2 := by
      intro z; ext j; refine Fin.cases ?_ ?_ j <;> simp [e]
    have hpre : e ⁻¹' (s ×ˢ u) = Set.Icc (0 : Fin (d + 1) → ℝ) 1 := by
      ext x
      change ((0 ≤ x 0 ∧ x 0 ≤ 1) ∧
        (∀ j, 0 ≤ x ((0 : Fin (d + 1)).succAbove j)) ∧
        (∀ j, x ((0 : Fin (d + 1)).succAbove j) ≤ 1)) ↔
        (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ 1)
      rw [(0 : Fin (d + 1)).forall_iff_succAbove (P := fun j => 0 ≤ x j),
        (0 : Fin (d + 1)).forall_iff_succAbove (P := fun j => x j ≤ 1)]
      tauto
    have hint_prod : Integrable (fun z : ℝ × (Fin d → ℝ) =>
        Real.log ‖eval (torusPoint (Fin.cons z.1 z.2)) Pℂ‖)
        ((volume.restrict s).prod (volume.restrict u)) := by
      rw [Measure.prod_restrict]
      have hintP := integrableOn_log_eval_torus P hP
      have hcomp : IntegrableOn (fun z : ℝ × (Fin d → ℝ) =>
          Real.log ‖eval (torusPoint (e.symm z)) Pℂ‖) (s ×ˢ u) volume := by
        rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).integrableOn_comp_preimage
          e.measurableEmbedding]
        have hcomp_eq : (fun z : ℝ × (Fin d → ℝ) => Real.log ‖eval (torusPoint (e.symm z)) Pℂ‖) ∘ e =
            fun x : Fin (d + 1) → ℝ => Real.log ‖eval (torusPoint x) Pℂ‖ := by
          funext x; simp
        rw [hcomp_eq, hpre]
        exact hintP
      have heq_f : (fun z : ℝ × (Fin d → ℝ) => Real.log ‖eval (torusPoint (Fin.cons z.1 z.2)) Pℂ‖) =
          (fun z : ℝ × (Fin d → ℝ) => Real.log ‖eval (torusPoint (e.symm z)) Pℂ‖) := by
        funext z; rw [he_symm]
      rw [heq_f, ← Measure.volume_eq_prod]
      exact hcomp
    have hlog_eq : logMahlerMeasure Pℂ =
        ∫ y in u, ∫ t in s, Real.log ‖eval (torusPoint (Fin.cons t y)) Pℂ‖ := by
      unfold logMahlerMeasure
      have hfun : (fun x : Fin (d + 1) → ℝ => Real.log ‖eval (torusPoint x) Pℂ‖) =
          (fun x : Fin (d + 1) → ℝ => Real.log ‖eval (torusPoint (Fin.cons (e x).1 (e x).2)) Pℂ‖) := by
        funext x
        have hcons : Fin.cons (e x).1 (e x).2 = x := by
          rw [← he_symm (e x), MeasurableEquiv.symm_apply_apply]
        rw [hcons]
      rw [hfun, ← hpre,
        (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).setIntegral_preimage_emb
          e.measurableEmbedding (fun z => Real.log ‖eval (torusPoint (Fin.cons z.1 z.2)) Pℂ‖) (s ×ˢ u)]
      change (∫ z in s ×ˢ u, Real.log ‖eval (torusPoint (Fin.cons z.1 z.2)) Pℂ‖ ∂(volume.prod volume)) = _
      rw [← Measure.prod_restrict]
      exact MeasureTheory.integral_prod_symm _ hint_prod
    have hslice_ge : ∀ y : Fin d → ℝ, eval (torusPoint y) Qℂ ≠ 0 →
        Real.log ‖eval (torusPoint y) Qℂ‖ ≤
          ∫ t in s, Real.log ‖eval (torusPoint (Fin.cons t y)) Pℂ‖ := by
      intro y hy
      set φ : MvPolynomial (Fin d) ℤ →+* ℂ :=
        (MvPolynomial.eval (torusPoint y)).comp (MvPolynomial.map (Int.castRingHom ℂ))
      set py : Polynomial ℂ := p.map φ
      have hlc_ne : φ Q ≠ 0 := by simpa [φ, Qℂ] using hy
      have hpy_deg : py.natDegree = k := by
        apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero Polynomial.natDegree_map_le
        rw [Polynomial.coeff_map]; exact hlc_ne
      have hpy_lc : py.leadingCoeff = φ Q := by
        rw [Polynomial.leadingCoeff, hpy_deg, Polynomial.coeff_map]; rfl
      have hpy_ne : py ≠ 0 := by
        intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hpy_lc; exact hlc_ne hpy_lc.symm
      have hint_eq : (∫ t in s, Real.log ‖eval (torusPoint (Fin.cons t y)) Pℂ‖) = py.logMahlerMeasure := by
        have hcongr : ∀ t : ℝ, Real.log ‖eval (torusPoint (Fin.cons t y)) Pℂ‖ =
            Real.log ‖py.eval (circleMap 0 1 (2 * Real.pi * t))‖ := by
          intro t
          rw [← eval_finSuccEquiv_torus P t y]
          simp [py, φ, p, circleMap]
        simp_rw [hcongr]
        dsimp [s]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
            intervalIntegral.integral_comp_mul_left (fun x => Real.log ‖py.eval (circleMap 0 1 x)‖)
              (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
        simp [Polynomial.logMahlerMeasure_def, Real.circleAverage_def]
      rw [hint_eq, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
      have hlead := Polynomial.leadingCoeff_le_mahlerMeasure py
      rw [hpy_lc] at hlead
      exact Real.log_le_log (norm_pos_iff.mpr hlc_ne) hlead
    have hae_Q : ∀ᵐ y ∂(volume.restrict u), eval (torusPoint y) Qℂ ≠ 0 := by
      by_cases hd0 : d = 0
      · subst hd0
        filter_upwards with y
        have hdeg0 : Q.totalDegree = 0 := by
          have : Q.totalDegree ≤ 0 := by
            rw [MvPolynomial.totalDegree]
            exact Finset.sup_le fun s _ => by simp [Finsupp.sum_fintype]
          omega
        have hge := totalDegree_eq_zero_norm_ge_one Q hQ0 hdeg0 y
        intro h0; rw [h0, norm_zero] at hge; linarith
      · exact ae_eval_torus_ne_zero (by omega) Q hQ0
    have hint_Q : IntegrableOn (fun y : Fin d → ℝ => Real.log ‖eval (torusPoint y) Qℂ‖) u volume :=
      integrableOn_log_eval_torus Q hQ0
    have hint_inner : IntegrableOn (fun y : Fin d → ℝ =>
        ∫ t in s, Real.log ‖eval (torusPoint (Fin.cons t y)) Pℂ‖) u volume :=
      hint_prod.integral_prod_right
    have hge_Q : logMahlerMeasure Qℂ ≤ logMahlerMeasure Pℂ := by
      rw [hlog_eq]
      exact integral_mono_ae hint_Q hint_inner (hae_Q.mono fun y hy => hslice_ge y hy)
    exact (logMahlerMeasure_int_nonneg Q hQ0).trans hge_Q

/- ### Module 4: Final Bounds (`d = 0`, `t ≤ 2`, `t ≥ 3`) & Main Theorem -/

lemma nat_le_two_pow_sub_one (d : ℕ) (hd : 1 ≤ d) : d ≤ 2 ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hm := ih (by omega)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel] at hm ⊢
      omega

lemma two_mul_log_le_div_of_sq_gt_cube {B t : ℕ} (hB : 0 < B) (ht : 0 < t)
    (hgt : t ^ 3 < B ^ 2) :
    2 * Real.log (B : ℝ) ≤ 4 * (B : ℝ) / (t : ℝ) := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  set y : ℝ := (B : ℝ) ^ (1 / 3 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hBR _
  have hy3 : y ^ 3 = (B : ℝ) := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hBR.le]; norm_num
  have hlog_y : Real.log y ≤ y / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < y / 2)
    rw [Real.log_div hy_pos.ne' two_ne_zero] at h1
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp zero_lt_two]
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith
  have h2log : 2 * Real.log (B : ℝ) ≤ 3 * y := by
    rw [← hy3, Real.log_pow]; push_cast; linarith
  have hy2_gt_t : (t : ℝ) ≤ y ^ 2 := by
    have h1 : (t : ℝ) ^ 3 ≤ (y ^ 2) ^ 3 := by
      have hcast : (t : ℝ) ^ 3 ≤ (B : ℝ) ^ 2 := by exact_mod_cast hgt.le
      have hy6 : (y ^ 2) ^ 3 = (B : ℝ) ^ 2 := by
        calc (y ^ 2) ^ 3 = (y ^ 3) ^ 2 := by ring
          _ = (B : ℝ) ^ 2 := by rw [hy3]
      linarith
    by_contra hlt
    push Not at hlt
    have hpow : (y ^ 2) ^ 3 < (t : ℝ) ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by decide)
    linarith
  rw [le_div_iff₀ htR]
  calc 2 * Real.log (B : ℝ) * (t : ℝ)
      ≤ (3 * y) * (y ^ 2) := mul_le_mul h2log hy2_gt_t htR.le (by positivity)
    _ = 3 * y ^ 3 := by ring
    _ = 3 * (B : ℝ) := by rw [hy3]
    _ ≤ 4 * (B : ℝ) := by linarith

lemma main_bound (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (B D t : ℕ) (hP : P ≠ 0)
    (hB : (∑ a ∈ P.support, (P.coeff a).natAbs) ≤ B) (hBpos : 0 < B)
    (hD : P.totalDegree ≤ D) (hDpos : 0 < D) (htpos : 0 < t) :
    let approx (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (B K : ℕ) : ℚ :=
      ∑ j ∈ Finset.range K, (1 / (j + 1 : ℚ)) *
        ∑ h ∈ Finset.range (j + 2),
          ((j + 1).choose h : ℚ) * (-1 : ℚ) ^ h / (B : ℚ) ^ (2 * h) *
            ∑ a ∈ (P ^ h).support, (((P ^ h).coeff a : ℤ) : ℚ) ^ 2
    |(approx d P B (t ^ (4 * D)) : ℝ) -
      2 * (Real.log B - logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P))| ≤
      ((4 * D * 2 ^ d * B : ℚ) / t : ℚ) := by
  intro approx
  set K := t ^ (4 * D)
  have hKpos : 1 ≤ K := Nat.one_le_pow _ _ htpos
  set Pℂ := MvPolynomial.map (Int.castRingHom ℂ) P
  set u : (Fin d → ℝ) → ℝ := fun x => ‖eval (torusPoint x) Pℂ‖ ^ 2 / (B : ℝ) ^ 2
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have htposR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
  have happrox_eq : (approx d P B K : ℝ) =
      ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
        ∑ j ∈ Finset.range K, (1 - u x) ^ (j + 1) / (j + 1 : ℝ) :=
    approx_eq_integral P B K
  have hu_le1 : ∀ x : Fin d → ℝ, u x ≤ 1 := by
    intro x; dsimp [u]; rw [div_le_one (by positivity)]
    have h1 := norm_eval_torus_le P x
    have h2 : (∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ)) ≤ (B : ℝ) := by exact_mod_cast hB
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  have hrhs_cast : (((4 * D * 2 ^ d * B : ℚ) / t : ℚ) : ℝ) =
      4 * (D : ℝ) * (2 : ℝ) ^ d * (B : ℝ) / (t : ℝ) := by push_cast; ring
  rw [hrhs_cast]
  by_cases hd0 : d = 0
  · subst hd0
    -- Case d = 0: P is a nonzero constant integer c with 1 ≤ |c| ≤ B!
    have hdeg0 : P.totalDegree = 0 := by
      have : P.totalDegree ≤ 0 := by
        rw [MvPolynomial.totalDegree]
        exact Finset.sup_le fun s _ => by simp [Finsupp.sum_fintype]
      omega
    have hPeq : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP (by rw [hPeq, h, map_zero])
    have hPnorm_const : ∀ x : Fin 0 → ℝ, ‖eval (torusPoint x) Pℂ‖ = |((P.coeff 0 : ℤ) : ℝ)| := by
      intro x
      conv_lhs => dsimp only [Pℂ]; rw [hPeq]
      simp [Complex.norm_intCast]
    have hnorm_ge1 : (1 : ℝ) ≤ |((P.coeff 0 : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |P.coeff 0| := Int.one_le_abs hc0
      exact_mod_cast this
    set u₀ : ℝ := |((P.coeff 0 : ℤ) : ℝ)| ^ 2 / (B : ℝ) ^ 2
    have hu_const : ∀ x : Fin 0 → ℝ, u x = u₀ := fun x => by simp [u, u₀, hPnorm_const]
    have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
    have hu₀_le1 : u₀ ≤ 1 := by rw [← hu_const 0]; exact hu_le1 0
    have hu₀_ge : 1 / (B : ℝ) ^ 2 ≤ u₀ := by
      dsimp [u₀]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have happrox_val : (approx 0 P B K : ℝ) =
        ∑ j ∈ Finset.range K, (1 - u₀) ^ (j + 1) / (j + 1 : ℝ) := by
      rw [happrox_eq]
      simp_rw [hu_const]
      simp [Measure.real]
    have hmahler_val : 2 * (Real.log B - logMahlerMeasure Pℂ) = -Real.log u₀ := by
      have hm : logMahlerMeasure Pℂ = Real.log |((P.coeff 0 : ℤ) : ℝ)| := by
        conv_lhs => dsimp only [Pℂ]; rw [hPeq]
        rw [MvPolynomial.map_C, logMahlerMeasure_C, Int.coe_castRingHom, Complex.norm_intCast]
      rw [hm]
      dsimp [u₀]
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hdiff_eq : 2 * (Real.log B - logMahlerMeasure Pℂ) - (approx 0 P B K : ℝ) =
        ∫ v in Set.Ioc u₀ 1, (1 - v) ^ K / v := by
      rw [hmahler_val, happrox_val, neg_log_sub_partial_sum K hu₀_pos hu₀_le1]
    have hdiff_nn : 0 ≤ 2 * (Real.log B - logMahlerMeasure Pℂ) - (approx 0 P B K : ℝ) := by
      rw [hdiff_eq]
      apply setIntegral_nonneg measurableSet_Ioc
      intro v hv
      exact div_nonneg (pow_nonneg (by linarith [hv.2]) K) (lt_trans hu₀_pos hv.1).le
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn, pow_zero, mul_one]
    by_cases hBt : B ^ 2 ≤ t ^ (4 * D - 1)
    · -- Good bound: ∫_{u₀}^1 (1-v)^K / v ≤ (1/u₀) * ∫_{u₀}^1 (1-v)^K ≤ 1 / (K * u₀) ≤ B^2 / t^(4D) ≤ 1/t
      have hbound : ∫ v in Set.Ioc u₀ 1, (1 - v) ^ K / v ≤ 1 / ((K : ℝ) * u₀) := by
        have hint1 : IntegrableOn (fun v : ℝ => (1 - v) ^ K / v) (Set.Ioc u₀ 1) volume := by
          have hcont : ContinuousOn (fun v : ℝ => (1 - v) ^ K / v) (Set.Icc u₀ 1) := fun v hv =>
            ((continuous_const.sub continuous_id).pow K).continuousWithinAt.div
              continuous_id.continuousWithinAt (lt_of_lt_of_le hu₀_pos hv.1).ne'
          exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hint2 : IntegrableOn (fun v : ℝ => (1 - v) ^ K / u₀) (Set.Ioc u₀ 1) volume :=
          ((by fun_prop : Continuous (fun v : ℝ => (1 - v) ^ K / u₀)).continuousOn).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have hmono : ∫ v in Set.Ioc u₀ 1, (1 - v) ^ K / v ≤
            ∫ v in Set.Ioc u₀ 1, (1 - v) ^ K / u₀ := by
          apply setIntegral_mono_on hint1 hint2 measurableSet_Ioc
          intro v hv
          exact div_le_div_of_nonneg_left (pow_nonneg (by linarith [hv.2]) K) hu₀_pos hv.1.le
        have hpow_int : ∫ v in Set.Ioc u₀ 1, (1 - v) ^ K = (1 - u₀) ^ (K + 1) / (K + 1 : ℝ) := by
          let G : ℝ → ℝ := fun v => -((1 - v) ^ (K + 1) / (K + 1 : ℝ))
          have hderiv : ∀ v ∈ Set.uIcc u₀ 1, HasDerivAt G ((1 - v) ^ K) v := by
            intro v _
            have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
              simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
            have h2 := ((h1.pow (K + 1)).div_const (K + 1 : ℝ)).fun_neg
            have hKne : (K + 1 : ℝ) ≠ 0 := by positivity
            rwa [mul_neg_one, neg_div, neg_neg, Nat.cast_add_one, mul_div_cancel_left₀ _ hKne] at h2
          rw [← intervalIntegral.integral_of_le hu₀_le1,
              intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
                ((by fun_prop : Continuous (fun v : ℝ => (1 - v) ^ K)).intervalIntegrable u₀ 1)]
          simp [G]
        have hdiv_eq : ∫ v in Set.Ioc u₀ 1, (1 - v) ^ K / u₀ =
            (1 - u₀) ^ (K + 1) / ((K + 1 : ℝ) * u₀) := by
          simp_rw [div_eq_mul_inv]
          rw [integral_mul_const, hpow_int]
          have hKne : (K + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hKne, hu₀_pos.ne']
        have h1u : (1 - u₀) ^ (K + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hK1 : (K : ℝ) * u₀ ≤ (K + 1 : ℝ) * u₀ := by nlinarith
        calc ∫ v in Set.Ioc u₀ 1, (1 - v) ^ K / v
            ≤ (1 - u₀) ^ (K + 1) / ((K + 1 : ℝ) * u₀) := hmono.trans_eq hdiv_eq
          _ ≤ 1 / ((K + 1 : ℝ) * u₀) := div_le_div_of_nonneg_right h1u (by positivity)
          _ ≤ 1 / ((K : ℝ) * u₀) := one_div_le_one_div_of_le (by positivity) hK1
      rw [hdiff_eq]
      have hK_eq : (K : ℝ) = (t : ℝ) * (t : ℝ) ^ (4 * D - 1) := by
        have hKnat : K = t ^ (1 + (4 * D - 1)) := by dsimp [K]; congr 1; omega
        rw [hKnat, pow_add, pow_one]; push_cast; ring
      have hBtR : (B : ℝ) ^ 2 ≤ (t : ℝ) ^ (4 * D - 1) := by exact_mod_cast hBt
      have hinv : 1 / ((K : ℝ) * u₀) ≤ 1 / (t : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) htposR, one_mul, one_mul, hK_eq]
        have h1 : (t : ℝ) ≤ (t : ℝ) * ((t : ℝ) ^ (4 * D - 1) / (B : ℝ) ^ 2) := by
          have : (1 : ℝ) ≤ (t : ℝ) ^ (4 * D - 1) / (B : ℝ) ^ 2 := by
            rw [one_le_div (by positivity)]; exact hBtR
          nlinarith
        have h2 : (t : ℝ) ^ (4 * D - 1) / (B : ℝ) ^ 2 ≤ (t : ℝ) ^ (4 * D - 1) * u₀ := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hu₀_ge (by positivity)
        nlinarith
      have h1le : 1 / (t : ℝ) ≤ 4 * (D : ℝ) * (B : ℝ) / (t : ℝ) := by
        apply div_le_div_of_nonneg_right _ htposR.le
        have h1D : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
        have h1B : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBpos
        nlinarith
      exact hbound.trans (hinv.trans h1le)
    · -- Huge B: B^2 > t^(4D - 1) ≥ t^3, so error ≤ 2 log B ≤ 4 B / t ≤ 4 D B / t!
      push Not at hBt
      have hgt3 : t ^ 3 < B ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_right htpos (by omega)) hBt
      have hle_2log : 2 * (Real.log B - logMahlerMeasure Pℂ) - (approx 0 P B K : ℝ) ≤
          2 * Real.log (B : ℝ) := by
        have happ_nn : 0 ≤ (approx 0 P B K : ℝ) := by
          rw [happrox_val]
          exact Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg (by linarith) _) (by positivity)
        have hlog_nn : 0 ≤ logMahlerMeasure Pℂ := logMahlerMeasure_int_nonneg P hP
        linarith
      have h1D : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
      calc 2 * (Real.log B - logMahlerMeasure Pℂ) - (approx 0 P B K : ℝ)
          ≤ 2 * Real.log (B : ℝ) := hle_2log
        _ ≤ 4 * (B : ℝ) / (t : ℝ) := two_mul_log_le_div_of_sq_gt_cube hBpos htpos hgt3
        _ ≤ 4 * (D : ℝ) * (B : ℝ) / (t : ℝ) := by
            apply div_le_div_of_nonneg_right _ htposR.le
            nlinarith
  · -- Case d ≥ 1!
    have hd1 : 1 ≤ d := by omega
    have hint_log : IntegrableOn (fun x : Fin d → ℝ => Real.log ‖eval (torusPoint x) Pℂ‖)
        (Set.Icc (0 : Fin d → ℝ) 1) volume := integrableOn_log_eval_torus P hP
    have hint_app : IntegrableOn (fun x : Fin d → ℝ =>
        ∑ j ∈ Finset.range K, (1 - u x) ^ (j + 1) / (j + 1 : ℝ))
        (Set.Icc (0 : Fin d → ℝ) 1) volume :=
      (Continuous.continuousOn (by
        have hu_cont : Continuous u := ((continuous_eval_torusPoint Pℂ).norm.pow 2).div_const _
        exact continuous_finsetSum _ fun j _ => ((continuous_const.sub hu_cont).pow (j + 1)).div_const _
      )).integrableOn_compact isCompact_Icc
    -- Rewrite 2 * (log B - m(P)) - approx as ∫ x in Icc 0 1, tail(x)
    set tail : (Fin d → ℝ) → ℝ := fun x =>
      -Real.log (u x) - ∑ j ∈ Finset.range K, (1 - u x) ^ (j + 1) / (j + 1 : ℝ)
    have htail_ae : (fun x : Fin d → ℝ =>
        2 * Real.log (B : ℝ) - 2 * Real.log ‖eval (torusPoint x) Pℂ‖ -
          ∑ j ∈ Finset.range K, (1 - u x) ^ (j + 1) / (j + 1 : ℝ)) =ᵐ[volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)]
        tail := by
      filter_upwards [ae_eval_torus_ne_zero hd1 P hP] with x hx
      have hnp : 0 < ‖eval (torusPoint x) Pℂ‖ := norm_pos_iff.mpr hx
      dsimp [tail, u]
      rw [Real.log_div (pow_pos hnp 2).ne' (pow_pos hBposR 2).ne', Real.log_pow, Real.log_pow]
      push_cast; ring
    have hconst_int : IntegrableOn (fun _ : Fin d → ℝ => 2 * Real.log (B : ℝ))
        (Set.Icc (0 : Fin d → ℝ) 1) volume :=
      integrableOn_const (by rw [Real.volume_Icc_pi]; simp)
    have hint_2log : IntegrableOn (fun x : Fin d → ℝ =>
        2 * Real.log (B : ℝ) - 2 * Real.log ‖eval (torusPoint x) Pℂ‖)
        (Set.Icc (0 : Fin d → ℝ) 1) volume :=
      hconst_int.sub (hint_log.const_mul 2)
    have hint_tail : IntegrableOn tail (Set.Icc (0 : Fin d → ℝ) 1) volume :=
      (hint_2log.sub hint_app).congr_fun_ae htail_ae
    have hdiff_int : 2 * (Real.log B - logMahlerMeasure Pℂ) - (approx d P B K : ℝ) =
        ∫ x in Set.Icc (0 : Fin d → ℝ) 1, tail x := by
      rw [happrox_eq, ← integral_congr_ae htail_ae, integral_sub hint_2log hint_app]
      congr 1
      rw [integral_sub hconst_int (hint_log.const_mul 2),
          integral_const, integral_const_mul]
      have hvol1 : (volume (Set.Icc (0 : Fin d → ℝ) 1)).toReal = 1 := by
        rw [Real.volume_Icc_pi]; simp
      simp only [Measure.real, Measure.restrict_apply_univ, hvol1, one_smul, logMahlerMeasure]
      ring
    have htail_nn_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)), 0 ≤ tail x := by
      filter_upwards [ae_eval_torus_ne_zero hd1 P hP] with x hx
      have hux : 0 < u x := div_pos (pow_pos (norm_pos_iff.mpr hx) 2) (pow_pos hBposR 2)
      dsimp [tail]
      rw [neg_log_sub_partial_sum K hux (hu_le1 x)]
      apply setIntegral_nonneg measurableSet_Ioc
      intro v hv
      exact div_nonneg (pow_nonneg (by linarith [hv.2]) K) (lt_trans hux hv.1).le
    have hdiff_nn : 0 ≤ 2 * (Real.log B - logMahlerMeasure Pℂ) - (approx d P B K : ℝ) := by
      rw [hdiff_int]
      exact integral_nonneg_of_ae htail_nn_ae
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    by_cases ht2 : t ≤ 2
    · -- Case t ≤ 2: 0 ≤ error ≤ 2 * log B ≤ 2 * B ≤ 4 * D * 2^d * B / t!
      have happ_nn : 0 ≤ (approx d P B K : ℝ) := by
        rw [happrox_eq]
        apply setIntegral_nonneg measurableSet_Icc
        intro x _
        exact Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg (by linarith [hu_le1 x]) _) (by positivity)
      have hmahler_nn : 0 ≤ logMahlerMeasure Pℂ := logMahlerMeasure_int_nonneg P hP
      have hlogB : Real.log (B : ℝ) ≤ (B : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hBposR]
      have h2B : 2 * (B : ℝ) ≤ 4 * (D : ℝ) * (2 : ℝ) ^ d * (B : ℝ) / (t : ℝ) := by
        rw [le_div_iff₀ htposR]
        have htR2 : (t : ℝ) ≤ 2 := by exact_mod_cast ht2
        have h1D : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
        have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
          have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
          exact_mod_cast this
        nlinarith [mul_le_mul h1D h2d (by positivity) (by positivity)]
      linarith
    · -- Case t ≥ 3: Tonelli + Beta bound gives ≤ (2e * d) * B^(1/D) * (2D + 1) / t^2 ≤ 4 * D * 2^d * B / t!
      have ht3 : 3 ≤ t := by omega
      have hton := tail_tonelli_bound hd1 P hP B D K hB hBpos hD hDpos
      have hbeta := beta_tail_lintegral_le K D hKpos hDpos
      have hlint_le : ∫⁻ x in Set.Icc (0 : Fin d → ℝ) 1, ENNReal.ofReal (tail x) ≤
          ENNReal.ofReal ((2 * Real.exp 1 * (d : ℝ) * (B : ℝ) ^ (1 / (D : ℝ))) *
            ((2 * (D : ℝ) + 1) * (K : ℝ) ^ (-(1 : ℝ) / (2 * (D : ℝ))))) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        exact hton.trans (by gcongr)
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_tail htail_nn_ae,
          ← hdiff_int] at hlint_le
      have hreal_le : 2 * (Real.log B - logMahlerMeasure Pℂ) - (approx d P B K : ℝ) ≤
          (2 * Real.exp 1 * (d : ℝ) * (B : ℝ) ^ (1 / (D : ℝ))) *
            ((2 * (D : ℝ) + 1) * (K : ℝ) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) := by
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
      have hK_pow : (K : ℝ) ^ (-(1 : ℝ) / (2 * (D : ℝ))) = 1 / (t : ℝ) ^ 2 := by
        have hKcast : (K : ℝ) = (t : ℝ) ^ (4 * D) := by dsimp [K]; push_cast; rfl
        rw [hKcast, ← Real.rpow_natCast, ← Real.rpow_mul htposR.le]
        have hexp : ((4 * D : ℕ) : ℝ) * (-(1 : ℝ) / (2 * (D : ℝ))) = -2 := by
          push_cast; field_simp [hDposR.ne']; ring
        rw [hexp, Real.rpow_neg htposR.le, one_div]
        norm_cast
      have hB_pow : (B : ℝ) ^ (1 / (D : ℝ)) ≤ (B : ℝ) := by
        have h1B : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBpos
        have hinv : 1 / (D : ℝ) ≤ 1 := by
          rw [div_le_one hDposR]; exact_mod_cast hDpos
        calc (B : ℝ) ^ (1 / (D : ℝ)) ≤ (B : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1B hinv
          _ = (B : ℝ) := Real.rpow_one _
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h2D1 : 2 * (D : ℝ) + 1 ≤ 3 * (D : ℝ) := by
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
        linarith
      have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ d / 2 := by
        have hnat := nat_le_two_pow_sub_one d hd1
        have hpow : 2 * 2 ^ (d - 1) = 2 ^ d := by
          have : d = (d - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ, mul_comm]
        have hcast : 2 * (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (by omega : 2 * d ≤ 2 ^ d)
        linarith
      have ht3R : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
      calc 2 * (Real.log B - logMahlerMeasure Pℂ) - (approx d P B K : ℝ)
          ≤ (2 * Real.exp 1 * (d : ℝ) * (B : ℝ) ^ (1 / (D : ℝ))) *
              ((2 * (D : ℝ) + 1) * (K : ℝ) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) := hreal_le
        _ = (2 * Real.exp 1 * (d : ℝ) * (B : ℝ) ^ (1 / (D : ℝ))) *
              ((2 * (D : ℝ) + 1) * (1 / (t : ℝ) ^ 2)) := by rw [hK_pow]
        _ ≤ (6 * (d : ℝ) * (B : ℝ)) * ((3 * (D : ℝ)) * (1 / (t : ℝ) ^ 2)) := by
            have h1 : 2 * Real.exp 1 * (d : ℝ) * (B : ℝ) ^ (1 / (D : ℝ)) ≤ 6 * (d : ℝ) * (B : ℝ) := by
              have hA : 2 * Real.exp 1 * (d : ℝ) ≤ 6 * (d : ℝ) := by nlinarith
              exact mul_le_mul hA hB_pow (by positivity) (by positivity)
            have h2 : (2 * (D : ℝ) + 1) * (1 / (t : ℝ) ^ 2) ≤ 3 * (D : ℝ) * (1 / (t : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right h2D1 (by positivity)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 18 * (d : ℝ) * (D : ℝ) * (B : ℝ) / (t : ℝ) ^ 2 := by ring
        _ ≤ 9 * (2 : ℝ) ^ d * (D : ℝ) * (B : ℝ) / (t : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have h1 : 18 * (d : ℝ) ≤ 9 * (2 : ℝ) ^ d := by linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hDposR.le) hBposR.le
        _ ≤ 4 * (D : ℝ) * (2 : ℝ) ^ d * (B : ℝ) / (t : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) htposR]
            have hnum : (9 : ℝ) * (t : ℝ) ≤ 4 * (t : ℝ) ^ 2 := by nlinarith
            have hfac : 0 ≤ (2 : ℝ) ^ d * (D : ℝ) * (B : ℝ) := by positivity
            calc 9 * (2 : ℝ) ^ d * (D : ℝ) * (B : ℝ) * (t : ℝ)
                = (9 * (t : ℝ)) * ((2 : ℝ) ^ d * (D : ℝ) * (B : ℝ)) := by ring
              _ ≤ (4 * (t : ℝ) ^ 2) * ((2 : ℝ) ^ d * (D : ℝ) * (B : ℝ)) :=
                  mul_le_mul_of_nonneg_right hnum hfac
              _ = 4 * (D : ℝ) * (2 : ℝ) ^ d * (B : ℝ) * (t : ℝ) ^ 2 := by ring

end OMA.P_MultivariableMahlerMeasure_R1_H1

theorem OMA.solution :
    OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1.H1 :=
  OMA.P_MultivariableMahlerMeasure_R1_H1.main_bound
