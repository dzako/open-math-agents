import OMAStatements.S_mo_440419
import Mathlib

open MeasureTheory Filter Topology

/-- A uniform integrable bound for the stretched exponentials. -/
private lemma bl440419_bound (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ u : ℝ, 0 ≤ u →
      Real.exp (-t * u ^ (2 * s)) ≤ C * (1 + u) ^ (-((d : ℝ) + 1)) := by
  refine ⟨Real.exp (2 * t) * ((d + 1).factorial : ℝ) / t ^ (d + 1), by positivity, ?_⟩
  intro s hs u hu
  have h2s : 1 ≤ 2 * s := by linarith [hs.1]
  have hge : u - 1 ≤ u ^ (2 * s) := by
    rcases le_or_gt 1 u with h1 | h1
    · have : u ^ (1 : ℝ) ≤ u ^ (2 * s) := Real.rpow_le_rpow_of_exponent_le h1 h2s
      rw [Real.rpow_one] at this
      linarith
    · have : 0 ≤ u ^ (2 * s) := Real.rpow_nonneg hu _
      linarith
  have hpos : 0 < t * (1 + u) := by positivity
  have hfac := Real.pow_div_factorial_le_exp (t * (1 + u)) hpos.le (d + 1)
  have hexp : Real.exp (-t * u ^ (2 * s)) ≤ Real.exp (2 * t) * Real.exp (-(t * (1 + u))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hinv : Real.exp (-(t * (1 + u))) ≤ ((d + 1).factorial : ℝ) / (t * (1 + u)) ^ (d + 1) := by
    rw [Real.exp_neg]
    have hp : 0 < (t * (1 + u)) ^ (d + 1) := by positivity
    have hf : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact hfac
  have hr : (1 + u) ^ (-((d : ℝ) + 1)) = ((1 + u) ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    congr 1
    exact_mod_cast Real.rpow_natCast (1 + u) (d + 1)
  calc Real.exp (-t * u ^ (2 * s)) ≤ Real.exp (2 * t) * Real.exp (-(t * (1 + u))) := hexp
    _ ≤ Real.exp (2 * t) * (((d + 1).factorial : ℝ) / (t * (1 + u)) ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
    _ = Real.exp (2 * t) * ((d + 1).factorial : ℝ) / t ^ (d + 1) * (1 + u) ^ (-((d : ℝ) + 1)) := by
        rw [hr, mul_pow]
        field_simp

private lemma bl440419_cont (s : ℝ) (hs : 0 < s) (t : ℝ) (d : ℕ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => Real.exp (-t * ‖ξ‖ ^ (2 * s))) := by
  have : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ (2 * s)) :=
    continuous_norm.rpow_const (fun _ => Or.inr (by linarith))
  fun_prop

private lemma bl440419_integrable (d : ℕ) {t : ℝ} (_ht : 0 < t) (C : ℝ)
    (hC : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ u : ℝ, 0 ≤ u →
      Real.exp (-t * u ^ (2 * s)) ≤ C * (1 + u) ^ (-((d : ℝ) + 1)))
    (s : ℝ) (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => Real.exp (-t * ‖ξ‖ ^ (2 * s))) := by
  have hI : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (1 + ‖ξ‖) ^ (-((d : ℝ) + 1))) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
  refine (hI.const_mul C).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact (bl440419_cont s (by linarith [hs.1]) t d).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hC s hs ‖ξ‖ (norm_nonneg _)

private lemma bl440419_heat (d : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    OMA.S_mo_440419.P d 1 t x = ((OMA.S_mo_440419.heat d t x : ℝ) : ℂ) := by
  unfold OMA.S_mo_440419.P OMA.S_mo_440419.heat
  have hint : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        ((Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ))) : ℝ) : ℂ) =
      Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) := by
    intro ξ
    rw [mul_one, Real.rpow_two, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hint]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simpa using ht) Complex.I x,
    finrank_euclideanSpace_fin]
  have hπt : (0 : ℝ) ≤ Real.pi / t := by positivity
  have hc : ((Real.pi : ℂ) / (t : ℂ)) ^ ((d : ℂ) / 2) = (((Real.pi / t) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hπt]
    push_cast
    ring_nf
  have he : Complex.exp (Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (t : ℂ))) =
      ((Real.exp (-‖x‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Complex.I_sq]
    ring
  rw [hc, he]
  have hreal : ((2 * Real.pi)⁻¹) ^ d * (Real.pi / t) ^ ((d : ℝ) / 2) =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    have h1 : ((2 * Real.pi)⁻¹) ^ d = ((2 * Real.pi) ^ 2) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1
      ring
    have h2 : (Real.pi / t) ^ ((d : ℝ) / 2) = (t / Real.pi) ^ (-(d : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [h1, h2, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [← hreal]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_440419.main := by
  intro d t ht ε hε
  obtain ⟨C, hCpos, hC⟩ := bl440419_bound d ht
  set E := EuclideanSpace ℝ (Fin d)
  have hI : Integrable (fun ξ : E => (1 + ‖ξ‖) ^ (-((d : ℝ) + 1))) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
  have h1 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hIoo : Set.Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  -- dominated convergence for the difference of the stretched exponentials
  have hlim : Tendsto (fun s : ℝ => ∫ ξ : E,
      |Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))|)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have key := tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure E)) (l := 𝓝[<] (1 : ℝ))
      (F := fun s ξ => |Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))|)
      (f := fun _ => 0)
      (fun ξ => 2 * (C * (1 + ‖ξ‖) ^ (-((d : ℝ) + 1))))
      ?_ ?_ ((hI.const_mul C).const_mul 2) ?_
    · simpa using key
    · filter_upwards [hIoo] with s hs
      exact (((bl440419_cont s (by linarith [hs.1]) t d).sub
        (bl440419_cont 1 one_pos t d)).abs).aestronglyMeasurable
    · filter_upwards [hIoo] with s hs
      refine Eventually.of_forall fun ξ => ?_
      have hsI : s ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      have a1 := hC s hsI ‖ξ‖ (norm_nonneg _)
      have a2 := hC 1 h1 ‖ξ‖ (norm_nonneg _)
      have p1 := Real.exp_pos (-t * ‖ξ‖ ^ (2 * s))
      have p2 := Real.exp_pos (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith
    · refine Eventually.of_forall fun ξ => ?_
      have hc : ContinuousAt (fun s : ℝ => Real.exp (-t * ‖ξ‖ ^ (2 * s))) 1 := by
        have : ContinuousAt (fun s : ℝ => ‖ξ‖ ^ (2 * s)) 1 :=
          (Real.continuousAt_const_rpow' (by norm_num : (2 : ℝ) * 1 ≠ 0)).comp
            (continuous_const.mul continuous_id).continuousAt
        exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul this)
      have := (hc.tendsto.sub
        (tendsto_const_nhds (x := Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))))).abs
      simp only [sub_self, abs_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hpos : 0 < ε * (2 * Real.pi) ^ d := by positivity
  filter_upwards [hIoo, hlim.eventually (gt_mem_nhds hpos)] with s hs hsl x
  have hsI : s ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  rw [← bl440419_heat d ht x]
  unfold OMA.S_mo_440419.P
  set A : ℝ → E → ℂ := fun r ξ => Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
      ((Real.exp (-t * ‖ξ‖ ^ (2 * r)) : ℝ) : ℂ) with hA
  have hnorm : ∀ ξ : E, ‖Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))‖ = 1 := by
    intro ξ
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hAint : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1, Integrable (A r) := by
    intro r hr
    have hF := bl440419_integrable d ht C hC r hr
    refine hF.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have hcr := bl440419_cont r (by linarith [hr.1]) t d
      exact (by fun_prop : Continuous (fun ξ : E =>
        Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
          ((Real.exp (-t * ‖ξ‖ ^ (2 * r)) : ℝ) : ℂ))).aestronglyMeasurable
    · rw [hA]
      simp only
      rw [norm_mul, hnorm ξ, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
  rw [← mul_sub, ← integral_sub (hAint s hsI) (hAint 1 h1), norm_mul, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  calc ((2 * Real.pi)⁻¹) ^ d * ‖∫ ξ, (A s ξ - A 1 ξ)‖
      ≤ ((2 * Real.pi)⁻¹) ^ d * ∫ ξ : E,
          |Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))| := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only [hA]
        rw [← mul_sub, norm_mul, hnorm ξ, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
    _ < ((2 * Real.pi)⁻¹) ^ d * (ε * (2 * Real.pi) ^ d) :=
        mul_lt_mul_of_pos_left hsl (by positivity)
    _ = ε := by
        rw [inv_pow]
        field_simp
